import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203773452495) (lf 286739) (lf 286739)) (node (lf 126455515504802) (lf 3424633) (lf 126455515504802) (lf 126455515504802)) (lf 69823216705583) (lf 1117015867454554264)) (node (node (lf 810733705035423890) (lf 141304224751809) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12684992683) (lf 109963645616186) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 3227941) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447573) (lf 136354877866086) (lf 103916265447573) (lf 103916265447573)) (lf 119310502109321) (lf 59930162520133)) (node (node (lf 123705863938201) (lf 3244369) (lf 123705863938201) (lf 123705863938201)) (lf 11584834533905444192282) (lf 14027448523) (lf 136904835670185))) (node (node (node (lf 13423149193) (lf 141303956185273) (lf 13423149193) (lf 13423149193)) (node (lf 128104447402121) (lf 3408255) (lf 128104447402121) (lf 128104447402121)) (lf 1581121) (lf 14967070875)) (node (node (lf 10604445847) (lf 3350935) (lf 10604445847) (lf 10604445847)) (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (lf 125907571876035) (lf 123710025195679)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (lf 1396146674166186006) (lf 12175328513094859710530) (lf 129757943210148)) (node (node (lf 6644129827) (lf 3391835) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 1513262256791076940) (lf 13355938164705535279146))) (node (node (node (lf 1543675923) (lf 141304224653501) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 1245208) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421857) (lf 68725987057741)) (node (node (lf 119307817394325) (lf 3326221) (lf 119307817394325) (lf 119307817394325)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 1585320401457250336)) (node (node (lf 4228112407) (lf 3440955) (lf 4228112407) (lf 4228112407)) (lf 66524816023605) (lf 5436448843) (lf 13208364209916567142438)) (node (node (lf 10773348927599370608674) (lf 3424613) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139101174472891) (lf 51132995510293) (lf 68726792478797))) (node (node (node (lf 46730922074131) (lf 141304358887647) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 139103322218709)) (node (node (lf 50031738740763) (lf 3490073) (lf 50031738740763) (lf 50031738740763)) (node (lf 483379) (lf 139652607492186) (lf 483379) (lf 483379)) (lf 57729796874309) (lf 9445746397716005126304)) (node (node (lf 35736342749209) (lf 3293509) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 15906513101) (lf 66527500755017)) (node (node (lf 25841275035683) (lf 3309933) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808194401632412) (lf 22952001558) (lf 1135037413930401964)))) (node (node (node (node (lf 1335443) (lf 1076488969238724782) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 3539321) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405487) (lf 52233044189259)) (node (node (lf 954862087519273109) (lf 1157564759124410560) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15906250925) (lf 125356808634426) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 69825498701903)) (node (node (lf 4093878299) (lf 3309863) (lf 4093878299) (lf 4093878299)) (node (lf 103366442524820) (lf 136355146301546) (lf 103366442524820) (lf 103366442524820)) (lf 7969930299079227113608) (lf 57731139018789)) (node (node (lf 1008894837821505688) (lf 3391829) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 105015911211163) (lf 13893198023) (lf 1117020816129196200))) (node (node (node (lf 1417373) (lf 140754200363192) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 3539327) (lf 128104447385737) (lf 128104447385737)) (lf 35738356228129) (lf 53332555817045)) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (node (lf 91277957943850287122169894) (lf 138551351017536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 12684861589) (lf 3424565) (lf 12684861589) (lf 12684861589)) (lf 4362543157) (lf 129206509478091) (lf 1892455)) (node (node (lf 11476983971) (lf 3342685) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 123709085556937) (lf 131407546245291))) (node (node (node (lf 3422740499) (lf 140754468831420) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 98967321215016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 105180088500219139439820828)) (node (node (lf 101715631349897) (lf 3260687) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416605737) (lf 128657088397396) (lf 35737416605737) (lf 35737416605737)) (lf 6912860231) (lf 123710025179297)) (node (node (lf 10805829787) (lf 3277117) (lf 10805829787) (lf 10805829787)) (lf 35737953443865) (lf 5436448837) (lf 128108608413863)) (node (node (lf 99517413499043) (lf 3359079) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 1531274456545656852) (lf 13429720636300764741676))) (node (node (node (lf 46732801155093) (lf 140754603065566) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 109963242962996) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 139103053717709)) (node (node (lf 10404369013426501156891) (lf 3244315) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959840787) (lf 1835104) (lf 3959840787) (lf 3959840787)) (lf 12101532530700077006856) (lf 7181475939)) (node (node (lf 53328528777241) (lf 3227975) (lf 53328528777241) (lf 53328528777241)) (lf 1116994424494424216) (lf 8707854109071898132676) (lf 66527500738601)) (node (node (lf 56628003282983) (lf 3309935) (lf 56628003282983) (lf 56628003282983)) (lf 4362592315) (lf 123709622493385) (lf 61030076833839)))) (node (node (node (node (lf 1122313) (lf 24831082546) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 3391869) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117023) (lf 12765570287955624935450)) (node (node (lf 2080579607) (lf 3162371) (lf 2080579607) (lf 2080579607)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042021443) (lf 6376087583)) (node (node (lf 6241394717) (lf 3522857) (lf 6241394717) (lf 6241394717)) (node (lf 3825623063) (lf 2064508) (lf 3825623063) (lf 3825623063)) (lf 8560262142083443753096) (lf 13134550210374361710628)) (node (node (lf 1335331) (lf 3539285) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 16040714439) (lf 61030211084363))) (node (node (node (lf 385055) (lf 2072701) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 105563317338136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96716463925156082222497824) (lf 51133398294605)) (node (node (lf 10330428896601853558792) (lf 3211529) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040468655) (lf 123158724870216) (lf 16040468655) (lf 16040468655)) (lf 1026932878649893058) (lf 1144037465621381278)) (node (node (lf 1302559) (lf 3359031) (lf 1302559) (lf 1302559)) (lf 4362543145) (lf 120410416439491) (lf 57731273252903)) (node (node (lf 55528088969251) (lf 3375457) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 123159329734856) (lf 130857723322538))) (node (node (node (lf 10403094675) (lf 1153060608667254972) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 139103322218715)) (node (node (lf 7969714099905612644488) (lf 3522835) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751766697) (lf 139652204838996) (lf 106114751766697) (lf 106114751766697)) (lf 127007486189767) (lf 123709890961569)) (node (node (lf 10671579287) (lf 3408193) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 125905692598437) (lf 3506535) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472885) (lf 14832804037) (lf 130307900350637))) (node (node (node (lf 10182981059645553156114) (lf 140203706269886) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4094042157) (lf 125356405981236) (lf 4094042157) (lf 4094042157)) (lf 6644342851) (lf 9298167940976811344028)) (node (node (lf 120407060603027) (lf 3178785) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 126459138850916) (lf 29140480991253) (lf 29140480991253)) (lf 110514274869385) (lf 6913024067)) (node (node (lf 10625756950164884652056) (lf 3490121) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 33539064487963) (lf 6376005711) (lf 128108608659657)) (node (node (lf 10847144907794660253730) (lf 3391859) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 4362592303) (lf 119311307448473) (lf 69826438291503)))) (node (node (node (node (lf 145140367032329) (lf 25233924152) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104447402149) (lf 3506557) (lf 128104447402149) (lf 128104447402149)) (lf 1144019871287689390) (lf 14832853195)) (node (node (lf 253975) (lf 3227907) (lf 253975) (lf 253975)) (node (lf 4228259887) (lf 116561118134336) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 8523603999)) (node (node (lf 85837127663781805736280084) (lf 3309867) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3422871575) (lf 139654889193596) (lf 3422871575) (lf 3422871575)) (lf 58829979623499) (lf 130307766132901)) (node (node (lf 6644080675) (lf 3473751) (lf 6644080675) (lf 6644080675)) (lf 35738222026797) (lf 53331750412365) (lf 61030076801099))) (node (node (node (lf 1695903) (lf 208915598639164) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238511067168) (lf 68725718605853)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226791) (lf 1638472) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 53332555735073)) (node (node (lf 6375612447) (lf 3506487) (lf 6375612447) (lf 6375612447)) (lf 8120639529) (lf 981897982156300482) (lf 61029808136231)) (node (node (lf 55528894308389) (lf 3514795) (lf 55528894308389) (lf 55528894308389)) (lf 95509714816837451367415836) (lf 1794243) (lf 1941613))) (node (node (node (lf 1269907) (lf 210015244632126) (lf 1269907) (lf 1269907)) (node (lf 129204361715875) (lf 126455112319016) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 121510733455517)) (node (node (lf 7969822190145161560200) (lf 3277077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 434227) (lf 128657491050586) (lf 434227) (lf 434227)) (lf 126457663250626) (lf 141302345375905)) (node (node (lf 14966579351) (lf 3391811) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 14832738507) (lf 1908841)) (node (node (lf 1026915284316102818) (lf 3441003) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139100905971869) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 99516339658901) (lf 141304358969569) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315365933) (lf 136351522422836) (lf 7315365933) (lf 7315365933)) (lf 11880144576919061954627) (lf 1826911)) (node (node (lf 120409073901723) (lf 3293473) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 138553766936676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 119310502125705) (lf 106993846205060452603936802)) (node (node (lf 106113677910169) (lf 3260747) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051498) (lf 7449731147) (lf 128108608430249)) (node (node (lf 127005338427555) (lf 3539315) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956063) (lf 136904298930329) (lf 131407411994831))))) (node (node (node (node (node (lf 548883) (lf 140203773452463) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 3449251) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 1117012018828214424)) (node (node (lf 954848893111279762) (lf 141304224555201) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218155) (lf 116560715481146) (lf 15906218155) (lf 15906218155)) (lf 1630403) (lf 6510338127)) (node (node (lf 1286173) (lf 3309861) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 138553901154406) (lf 101716973625493) (lf 101716973625493)) (lf 128106595131529) (lf 59930162520101)) (node (node (lf 123708011454621) (lf 3260753) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559979) (lf 14027448519) (lf 1117020816129425608))) (node (node (node (lf 630813) (lf 141303956054201) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 3441023) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260921) (lf 14698504347)) (node (node (lf 10604437650) (lf 3416479) (lf 10604437650) (lf 10604437650)) (node (lf 4228243495) (lf 128655746220096) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 140202833862863)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (lf 1396149973103722518) (lf 12175328519692063703115) (lf 127558718357668)) (node (node (lf 87650737709102135901454371) (lf 3440987) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 114912858317001) (lf 13355929156955920744490))) (node (node (node (lf 1812111379) (lf 141304224522429) (lf 1812111379) (lf 1812111379)) (node (lf 58827026554915) (lf 136349643374616) (lf 58827026554915) (lf 58827026554915)) (lf 141300197744829) (lf 68725987057693)) (node (node (lf 101715094446217) (lf 3162383) (lf 101715094446217) (lf 101715094446217)) (node (lf 26941189365801) (lf 123159530176596) (lf 26941189365801) (lf 26941189365801)) (lf 6912811079) (lf 1585320401323032608)) (node (node (lf 6375596055) (lf 3506491) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 5167996997) (lf 13208364209366475784230)) (node (node (lf 95119098552483) (lf 3457381) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 186923151433796) (lf 68726792478765))) (node (node (node (lf 46732801122323) (lf 141304358887615) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064430763) (lf 139649252048936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545760) (lf 123709890928797)) (node (node (lf 50031738707987) (lf 3522841) (lf 50031738707987) (lf 50031738707987)) (node (lf 417827) (lf 125359358771296) (lf 417827) (lf 417827)) (lf 12101532530700077023300) (lf 9445746397715736690848)) (node (node (lf 53328528793625) (lf 3342661) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 14832738501) (lf 66527500754985)) (node (node (lf 2751782947) (lf 3342701) (lf 2751782947) (lf 2751782947)) (lf 9298010295745849426076) (lf 22951804950) (lf 1135037413527748780)))) (node (node (node (node (lf 1597587) (lf 1144045712696787118) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 3187075) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405471) (lf 52233044189211)) (node (node (lf 1237015) (lf 1157564759124213952) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 126456320278586) (lf 12684992677) (lf 12684992677)) (lf 55530236715075) (lf 69825498701855)) (node (node (lf 6241361947) (lf 3408169) (lf 6241361947) (lf 6241361947)) (node (lf 101167217803412) (lf 138554169589866) (lf 101167217803412) (lf 101167217803412)) (lf 8560226109437932765320) (lf 59930162274341)) (node (node (lf 1008911880453079196) (lf 3424597) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 104466222637226) (lf 14966972619) (lf 1117020815994978472))) (node (node (node (lf 1679517) (lf 140754200232120) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 92369177608216) (lf 128105521225897) (lf 128105521225897)) (lf 35738356162593) (lf 53332555817037)) (node (node (lf 31338296188951) (lf 3547567) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879702699) (lf 139650862661696) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 1144037465621479630)) (node (node (lf 14832345237) (lf 3473717) (lf 14832345237) (lf 14832345237)) (lf 3825639465) (lf 120410282221763) (lf 57731273482311)) (node (node (lf 93469629776035) (lf 3162463) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 114912791199944) (lf 130307900137643))) (node (node (node (lf 3422773267) (lf 140754468700348) (lf 3422773267) (lf 3422773267)) (node (lf 10994736874783114616866) (lf 102265856147496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 105181121531399715726917660)) (node (node (lf 119307817394313) (lf 3293455) (lf 119307817394313) (lf 119307817394313)) (node (lf 1369129474381430828) (lf 1736788) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 12027736546106405347394) (lf 141302345490641)) (node (node (lf 10805829783) (lf 3309885) (lf 10805829783) (lf 10805829783)) (lf 66524816023593) (lf 6241787981) (lf 131407143297191)) (node (node (lf 125905692565667) (lf 3408231) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 1531274456545656852) (lf 13429788191944845393964))) (node (node (node (lf 46732801187861) (lf 140754603065534) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009387) (lf 116560312827956) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 139103053717661)) (node (node (lf 102815008792731) (lf 3277083) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 53330676293661) (lf 3342663) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120665752) (lf 1695823) (lf 57731139051561)) (node (node (lf 6912548903) (lf 3342703) (lf 6912548903) (lf 6912548903)) (lf 35738356244527) (lf 136904298930389) (lf 69826438324303)))) (node (node (node (node (lf 40134926082057) (lf 2039929) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 3416479) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866543) (lf 1558296054712582170)) (node (node (lf 204823) (lf 3187075) (lf 204823) (lf 204823)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 46734412161093) (lf 69825364451407)) (node (node (lf 4093878293) (lf 3162411) (lf 4093878293) (lf 4093878293)) (node (lf 4228325399) (lf 2080894) (lf 4228325399) (lf 4228325399)) (lf 1663051) (lf 13134568224772871192612)) (node (node (lf 2617548835) (lf 3359063) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 16040845519) (lf 61030211084331))) (node (node (node (lf 647199) (lf 68726792364093) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 109961363914776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568176) (lf 68725718605909)) (node (node (lf 10330428900450345598984) (lf 3227913) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11745452199) (lf 125357748158536) (lf 11745452199) (lf 11745452199)) (lf 1026937276696404162) (lf 1144036915530023070)) (node (node (lf 2214846491) (lf 3408183) (lf 2214846491) (lf 2214846491)) (lf 4362543129) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 55528894275619) (lf 3408225) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 1794261) (lf 1071986469458493610))) (node (node (node (lf 1220755) (lf 2089087) (lf 1220755) (lf 1220755)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 123709890977949)) (node (node (lf 7969822190145161576596) (lf 3178773) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318457409704) (lf 123159932829786) (lf 97318457409704) (lf 97318457409704)) (lf 127007486173379) (lf 141302345474257)) (node (node (lf 12819095707) (lf 3440961) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 7315628109) (lf 127558852591782)) (node (node (lf 125906229469349) (lf 3539303) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472877) (lf 14832803989) (lf 139104127639757))) (node (node (node (lf 99516071190675) (lf 141304359002361) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 126455917625396) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 9298167940976811278492)) (node (node (lf 120409073885339) (lf 3211553) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 128658162139236) (lf 33538661720085) (lf 33538661720085)) (lf 119311039013063) (lf 6913024035)) (node (node (lf 10625756967207516225564) (lf 3162443) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 34638576115739) (lf 7449747535) (lf 128108608659625)) (node (node (lf 96218610196643) (lf 3424627) (lf 96218610196643) (lf 96218610196643)) (lf 4362592287) (lf 136903762026649) (lf 13503516619794991923246)))) (node (node (node (node (lf 110512261243017) (lf 206716307046456) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 3539325) (lf 128104984289447) (lf 128104984289447)) (lf 1144019871287689374) (lf 14832853147)) (node (node (lf 87421443301523) (lf 3260675) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449485359) (lf 119859653066816) (lf 7449485359) (lf 7449485359)) (lf 11953868503918762827842) (lf 105785658228184424664121374)) (node (node (lf 10805813403) (lf 3440941) (lf 10805813403) (lf 10805813403)) (lf 4228177943) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 2886000675) (lf 3490135) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 53331750412361) (lf 61030076801067))) (node (node (node (lf 1695919) (lf 1711436585126035516) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 125354526933016) (lf 1400875) (lf 1400875)) (lf 11806208974138999439392) (lf 53332555767885)) (node (node (lf 119307817394327) (lf 3244301) (lf 119307817394327) (lf 119307817394327)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (lf 4899528771) (lf 1585320401457348688)) (node (node (lf 2080595991) (lf 3522871) (lf 2080595991) (lf 2080595991)) (lf 8120639513) (lf 1053955576194228418) (lf 13208364209916567371846)) (node (node (lf 55528894341157) (lf 3342691) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 1794195) (lf 68726792478821))) (node (node (node (lf 1220629) (lf 210015244501054) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 141300197695649) (lf 139103053766861)) (node (node (lf 1269787) (lf 3326229) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 1785946) (lf 3959857203) (lf 3959857203)) (lf 1646665) (lf 9445746397716005191888)) (node (node (lf 14966841503) (lf 3490115) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 15906480331) (lf 66527500755045)) (node (node (lf 1026919682631049378) (lf 3457387) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 7084401006900703232156) (lf 990910679573102740) (lf 1135037413930598604))) (node (node (node (lf 117108525703317) (lf 141304358969537) (lf 117108525703317) (lf 117108525703317)) (node (lf 90673421238059478307651620) (lf 138550545711156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13356277955) (lf 6510338139)) (node (node (lf 120409073868947) (lf 3326241) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 139653278580836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 119311039013061) (lf 1876069)) (node (node (lf 123705863954585) (lf 3342667) (lf 123705863954585) (lf 123705863954585)) (lf 11584834534455804051482) (lf 6375989319) (lf 136904835899593)) (node (node (lf 95668787273890) (lf 3252619) (lf 95668787273890) (lf 95668787273890)) (lf 4228341807) (lf 136903761928345) (lf 131407411994799))))) (node (node (node (node (node (lf 548899) (lf 1144045712696983758) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 3473785) (lf 26940786663461) (lf 26940786663461)) (lf 8523341871) (lf 1117015867454455960)) (node (node (lf 954862087250813074) (lf 141303956119745) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879686309) (lf 119859250413626) (lf 11879686309) (lf 11879686309)) (lf 1663171) (lf 8523620447)) (node (node (lf 2214830107) (lf 3162407) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 128107668971721) (lf 55531981545509)) (node (node (lf 123708011454617) (lf 3342673) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559963) (lf 14966989007) (lf 1117020816129425576))) (node (node (node (lf 630829) (lf 136904835801273) (lf 630829) (lf 630829)) (node (lf 101716168319113) (lf 3473791) (lf 101716168319113) (lf 101716168319113)) (lf 35738356260913) (lf 999920078253801626)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 7449468967) (lf 1572928) (lf 7449468967) (lf 7449468967)) (lf 125908377182403) (lf 140202833862815)) (node (node (lf 12684894365) (lf 3375413) (lf 12684894365) (lf 12684894365)) (lf 1396149972701069334) (lf 113813212455107) (lf 129757741613220)) (node (node (lf 11208532131) (lf 3490139) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 123709085573325) (lf 13355938164155175485482))) (node (node (node (lf 3422724115) (lf 139104127525053) (lf 3422724115) (lf 3422724115)) (node (lf 58827831894059) (lf 138548666662936) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 68725718556749)) (node (node (lf 119307280490633) (lf 3211535) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737416622125) (lf 125358553464916) (lf 35737416622125) (lf 35737416622125)) (lf 5302181955) (lf 123710025212113)) (node (node (lf 6375858207) (lf 3522875) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 6241755211) (lf 131407277777095)) (node (node (lf 99517145063587) (lf 3506533) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 186923151433748) (lf 68726792429645))) (node (node (node (lf 29139004497941) (lf 141304358756543) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 139103322218701)) (node (node (lf 10404224882845128286226) (lf 3162395) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 417811) (lf 126458870415456) (lf 417811) (lf 417811)) (lf 12101532526851584983048) (lf 9445746396616225063072)) (node (node (lf 53330676293663) (lf 3162439) (lf 53330676293663) (lf 53330676293663)) (lf 864792845361676440) (lf 15906480325) (lf 57731273269289)) (node (node (lf 56627600613411) (lf 3162479) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 188022797156374) (lf 1957999)))) (node (node (node (node (lf 1597603) (lf 1144045712428351662) (lf 1597603) (lf 1597603)) (node (lf 89464347790445215167578120) (lf 3219847) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117051) (lf 1558297154291458122)) (node (node (lf 1677910035) (lf 1157564758855778496) (lf 1677910035) (lf 1677910035)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 6376087631)) (node (node (lf 2214830101) (lf 3424553) (lf 2214830101) (lf 2214830101)) (node (lf 103366241058964) (lf 139653681234026) (lf 103366241058964) (lf 103366241058964)) (lf 8560262138234951729288) (lf 13134568226422340206660)) (node (node (lf 1008911880453079192) (lf 3473749) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 104466222637210) (lf 16040714443) (lf 1925227))) (node (node (node (lf 1679533) (lf 136904768684216) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 98966247473176) (lf 128104984289417) (lf 128104984289417)) (lf 35738222010401) (lf 68725987057755)) (node (node (lf 31338296188949) (lf 3383707) (lf 31338296188949) (lf 31338296188949)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 1008928926708908190)) (node (node (lf 14832607389) (lf 3506485) (lf 14832607389) (lf 14832607389)) (lf 3825639449) (lf 129206375243971) (lf 61029942616135)) (node (node (lf 1351717) (lf 3318163) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 123159329751244) (lf 131407411765419))) (node (node (node (lf 10109040946669330530323) (lf 1153060608667254972) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 102816082665643) (lf 105564391079976) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 123709890978005)) (node (node (lf 119309428072601) (lf 3326223) (lf 119309428072601) (lf 119309428072601)) (node (lf 106114751783085) (lf 136353669906516) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 123710025113761)) (node (node (lf 12819112095) (lf 3350935) (lf 12819112095) (lf 12819112095)) (lf 66524816023577) (lf 7315529805) (lf 130857454854342)) (node (node (lf 125906229436579) (lf 3424615) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138605) (lf 14564368581) (lf 139104127639781))) (node (node (node (lf 10182836931263069331474) (lf 140754602934462) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 9298167940976811344076)) (node (node (lf 120407194837147) (lf 3490077) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 138553498501216) (lf 33538661834789) (lf 33538661834789)) (lf 119310502125765) (lf 6778806307)) (node (node (lf 53330676293657) (lf 3408201) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 5436465227) (lf 66527500509225)) (node (node (lf 6912532515) (lf 3482023) (lf 6912532515) (lf 6912532515)) (lf 35738356244511) (lf 123709622493337) (lf 69826438324271)))) (node (node (node (node (lf 145138219417609) (lf 25233924200) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824421) (lf 3441021) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866527) (lf 1558297154224209946)) (node (node (lf 2080563219) (lf 3195139) (lf 2080563219) (lf 2080563219)) (node (lf 3288719403) (lf 139650460008506) (lf 3288719403) (lf 3288719403)) (lf 55530505183301) (lf 69825364451359)) (node (node (lf 6241361941) (lf 3244331) (lf 6241361941) (lf 6241361941)) (node (lf 3825524759) (lf 138555109113976) (lf 3825524759) (lf 3825524759)) (lf 50033081294923) (lf 13134568226422339960868)) (node (node (lf 2885984291) (lf 3408215) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 8781650092566125297862) (lf 59930565173323))) (node (node (node (lf 148439304618014) (lf 208915598770268) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 116558433779736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568160) (lf 51133398294557)) (node (node (lf 10330428900450345582600) (lf 3326217) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819226795) (lf 126457259802696) (lf 12819226795) (lf 12819226795)) (lf 1026937276964839618) (lf 1843297)) (node (node (lf 2214846487) (lf 3424567) (lf 2214846487) (lf 2214846487)) (lf 8120705081) (lf 129207314800843) (lf 61029808365607)) (node (node (lf 29140078370853) (lf 3440993) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 1745091) (lf 129758144315562))) (node (node (node (lf 10403111059) (lf 69826438225983) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 123156577386536) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 121510733455565)) (node (node (lf 7969822186296669536392) (lf 3195157) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105564995961004) (lf 125358956118106) (lf 105564995961004) (lf 105564995961004)) (lf 113263121064130) (lf 141302345474209)) (node (node (lf 14966579355) (lf 3522881) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 14027432139) (lf 1071984270166769830)) (node (node (lf 125906229502117) (lf 3359083) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472861) (lf 121510599237829) (lf 139104127639725))) (node (node (node (lf 99516339626131) (lf 141304359002337) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 128654940913716) (lf 4094009381) (lf 4094009381)) (lf 6644359235) (lf 9298154428528259072156)) (node (node (lf 102815008776339) (lf 3244321) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 1867876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 114912455614601) (lf 7181459523)) (node (node (lf 106113677910173) (lf 3195211) (lf 106113677910173) (lf 106113677910173)) (lf 32439015923739) (lf 5302214727) (lf 136904835915977)) (node (node (lf 127004935774371) (lf 3473779) (lf 127004935774371) (lf 127004935774371)) (lf 8523358271) (lf 136904298930377) (lf 13503584176538449985582)))) (node (node (node (node (lf 11275534473) (lf 206716307046456) (lf 11275534473) (lf 11275534473)) (node (lf 101716168335497) (lf 3359103) (lf 101716168335497) (lf 101716168335497)) (lf 1144019871287591070) (lf 121510733373595)) (node (node (lf 86871620378770) (lf 3293443) (lf 86871620378770) (lf 86871620378770)) (node (lf 3154468903) (lf 123158187999296) (lf 3154468903) (lf 3154468903)) (lf 11953940561512800755778) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3457325) (lf 10537361557) (lf 10537361557)) (lf 1396149973103820838) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 3422871587) (lf 3539287) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 53331750395977) (lf 13355938164705535475786))) (node (node (node (lf 13825851550) (lf 1711436585126035516) (lf 13825851550) (lf 13825851550)) (node (lf 58827026571307) (lf 126454038577176) (lf 58827026571307) (lf 58827026571307)) (lf 106115691421881) (lf 68725987057749)) (node (node (lf 88520954912905) (lf 3260685) (lf 88520954912905) (lf 88520954912905)) (node (lf 16040583343) (lf 138551887888456) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 12986944728738600452128)) (node (node (lf 4228112411) (lf 3359035) (lf 4228112411) (lf 4228112411)) (lf 35737953542185) (lf 1053962173398212802) (lf 13208364209916567371814)) (node (node (lf 10773132750418941878306) (lf 3375461) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557187757) (lf 119860996096146) (lf 59930565189709))) (node (node (node (lf 15944596496403) (lf 1720444884026638398) (lf 15944596496403) (lf 15944596496403)) (node (lf 129205167022243) (lf 1376296) (lf 129205167022243) (lf 129205167022243)) (lf 141300197630113) (lf 139103053766813)) (node (node (lf 50029725442067) (lf 3375385) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187619) (lf 136354072559706) (lf 3557187619) (lf 3557187619)) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 8191210140627843104918) (lf 3178821) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 14027432133) (lf 57731273498697)) (node (node (lf 1026919682631073957) (lf 3178861) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808194401697964) (lf 6375923735) (lf 1135037413930598572))) (node (node (node (lf 117110136316053) (lf 141304358772929) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 53332690034767)) (node (node (lf 837756402579759250) (lf 3522851) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 128658296356966) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 128107132035269) (lf 59930430972003)) (node (node (lf 123708011454623) (lf 3178833) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455803985946) (lf 7449731143) (lf 136904835899561)) (node (node (lf 126455112851618) (lf 3375481) (lf 126455112851618) (lf 126455112851618)) (lf 4228341791) (lf 1117015867454554312) (lf 140203773485263))))) (node (node (node (node (node (lf 141841429446674) (lf 1144045712696983726) (lf 141841429446674) (lf 141841429446674)) (node (lf 57727112241161) (lf 3506553) (lf 57727112241161) (lf 57727112241161)) (lf 8523341855) (lf 1794139)) (node (node (lf 954862087519248530) (lf 1157564759124410592) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685025453) (lf 123157785346106) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 6510338079)) (node (node (lf 1946378261) (lf 3211559) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524836) (lf 1917034) (lf 103366442524836) (lf 103366442524836)) (lf 8560262142083443769540) (lf 59930430971973)) (node (node (lf 864779649745649816) (lf 3375445) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399583387) (lf 16040730831) (lf 1049465172316979368))) (node (node (node (lf 147339658756124) (lf 140754200363224) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160357) (lf 3506559) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260897) (lf 1810525)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (lf 117111747322053) (lf 140202699612367)) (node (node (lf 14832378013) (lf 3391797) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 123709085573321) (lf 131407546245323))) (node (node (node (lf 1812127763) (lf 140754468831452) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 139648178307096) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389089) (lf 68725718556701)) (node (node (lf 119309428007061) (lf 3244303) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737416622121) (lf 126458065109076) (lf 35737416622121) (lf 35737416622121)) (lf 6912794691) (lf 141302345490653)) (node (node (lf 86441664369572614550798358) (lf 3178813) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279119897) (lf 7315497035) (lf 131407277777063)) (node (node (lf 125905424130211) (lf 3539301) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 186922681532436) (lf 68726792429613))) (node (node (node (lf 46731190542357) (lf 140203773386943) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 105565196386356) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 139103322218653)) (node (node (lf 10404368998033204142098) (lf 3195163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840803) (lf 128657893703776) (lf 3959840803) (lf 3959840803)) (lf 12101532530700077023240) (lf 6913040483)) (node (node (lf 35736342732825) (lf 3211591) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120764072) (lf 15906611405) (lf 66527500738633)) (node (node (lf 3154452519) (lf 3285391) (lf 3154452519) (lf 3154452519)) (lf 1564735) (lf 188022797156374) (lf 69826438324327)))) (node (node (node (node (lf 13020446866) (lf 811059) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826474012186542088) (lf 3375485) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117039) (lf 1558297154291458074)) (node (node (lf 2080579607) (lf 1157563659344150720) (lf 2080579607) (lf 2080579607)) (node (lf 15906349229) (lf 1523770) (lf 15906349229) (lf 15906349229)) (lf 55530505150531) (lf 8523604059)) (node (node (lf 4093911069) (lf 3457321) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 2031736) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443769480) (lf 13134568226422340206628)) (node (node (lf 1008911880453062808) (lf 3490133) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 855787295844155546) (lf 14966972615) (lf 61030211084387))) (node (node (node (lf 13691617436) (lf 1153058409375531192) (lf 13691617436) (lf 13691617436)) (node (lf 6789194545579406164104) (lf 102264782405656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 53332555816989)) (node (node (lf 10330428900450345598996) (lf 3178761) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819243183) (lf 119860189937736) (lf 12819243183) (lf 12819243183)) (lf 954875284611965122) (lf 1144037465621479582)) (node (node (lf 8117414157133615939732) (lf 3522869) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639541) (lf 129207314784459) (lf 61029942616103)) (node (node (lf 29139809902627) (lf 3342687) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 123159329751240) (lf 130857723322570))) (node (node (node (lf 10134659219) (lf 139104060407996) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 109962437656616) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744801) (lf 123709890977997)) (node (node (lf 6789122479188201341064) (lf 3490067) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 138552693194836) (lf 106114751783081) (lf 106114751783081)) (lf 127007083520195) (lf 141302345490593)) (node (node (lf 14966595743) (lf 3375425) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 6241755205) (lf 130857454854310)) (node (node (lf 99517413531813) (lf 3457383) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 14564368533) (lf 130307900350669))) (node (node (node (lf 10182981046451145187346) (lf 1153061708313116862) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288703013) (lf 123157382692916) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 8265136760400524181660)) (node (node (lf 102814874558611) (lf 3408159) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 139653010145376) (lf 33538661834773) (lf 33538661834773)) (lf 128106595147973) (lf 7181492323)) (node (node (lf 10625612834976808796184) (lf 3457353) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 34638710399003) (lf 5436465223) (lf 136904835916005)) (node (node (lf 6912598055) (lf 3359091) (lf 6912598055) (lf 6912598055)) (lf 69823350956091) (lf 136903762026697) (lf 69826438291535)))) (node (node (node (node (lf 145140366901257) (lf 206716307046456) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335525) (lf 3473789) (lf 101716168335525) (lf 101716168335525)) (lf 864796144299262110) (lf 122610379350171)) (node (node (lf 188435) (lf 3219847) (lf 188435) (lf 188435)) (node (lf 3288719399) (lf 109964048269376) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 8523604047)) (node (node (lf 6241624093) (lf 3260715) (lf 6241624093) (lf 6241624093)) (node (lf 4228276247) (lf 139654620758136) (lf 4228276247) (lf 4228276247)) (lf 50032947060803) (lf 130307766132933)) (node (node (lf 3422855203) (lf 3424599) (lf 3422855203) (lf 3422855203)) (lf 35738222026805) (lf 1712209) (lf 59930565173291))) (node (node (node (lf 1433759) (lf 208915598770236) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 119856968712216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779502624) (lf 68725718605901)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452267) (lf 128656283091016) (lf 16040452267) (lf 16040452267)) (lf 1026937276964864197) (lf 53332690051105)) (node (node (lf 4228128799) (lf 3473719) (lf 4228128799) (lf 4228128799)) (lf 3825541145) (lf 129207314768067) (lf 56631493189671)) (node (node (lf 55528357437477) (lf 3490145) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 1745043) (lf 130857655943338))) (node (node (node (lf 1237139) (lf 210015244632158) (lf 1237139) (lf 1237139)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 139103053766869)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105564995944616) (lf 126458467762266) (lf 105564995944616) (lf 105564995944616)) (lf 126457260597442) (lf 141302345441441)) (node (node (lf 12819095703) (lf 3547567) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 13758980293) (lf 130857387475110)) (node (node (lf 810742502202319010) (lf 3391851) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100905971885) (lf 119311307415701) (lf 139104127590605))) (node (node (node (lf 117110136283283) (lf 141304359002305) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234853) (lf 1474612) (lf 7315234853) (lf 7315234853)) (lf 6644392003) (lf 9298167940976408625308)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 136354743648356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107668906183) (lf 7181459491)) (node (node (lf 123705863954589) (lf 3244363) (lf 123705863954589) (lf 123705863954589)) (lf 94902964506261946789871642) (lf 6375989323) (lf 136904835915945)) (node (node (lf 127005338443943) (lf 3506547) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956079) (lf 123709622395033) (lf 140203773485287)))) (node (node (node (node (lf 13423018121) (lf 141303956185305) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 3383707) (lf 128105521160359) (lf 128105521160359)) (lf 1144019321196232862) (lf 14967070923)) (node (node (lf 10201784466) (lf 3326211) (lf 10201784466) (lf 10201784466)) (node (lf 4228243499) (lf 125357211287616) (lf 4228243499) (lf 4228243499)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 12684861595) (lf 3440943) (lf 12684861595) (lf 12684861595)) (lf 1396149973103820822) (lf 12175256455500821782594) (lf 129757943210180)) (node (node (lf 6644097059) (lf 3359067) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 1513254010252525640) (lf 13355938164705535475754))) (node (node (node (lf 1204243) (lf 141304224653533) (lf 1204243) (lf 1204243)) (node (lf 58826892337187) (lf 128653061865496) (lf 58826892337187) (lf 58826892337187)) (lf 106115691421873) (lf 53332555767837)) (node (node (lf 101715631349909) (lf 3293453) (lf 101715631349909) (lf 101715631349909)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5302198343) (lf 1585320401457348640)) (node (node (lf 6375596059) (lf 3391803) (lf 6375596059) (lf 6375596059)) (lf 35737953542169) (lf 1679437) (lf 13208337187768711561254)) (node (node (lf 10773348923201055662114) (lf 3391845) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557187741) (lf 1744981) (lf 59930565189677))) (node (node (node (lf 29138736029715) (lf 1720444884026638398) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 123709890928845)) (node (node (lf 50031738724379) (lf 3424537) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 138553095848026) (lf 3557187603) (lf 3557187603)) (lf 40136939708425) (lf 9445746397716005191840)) (node (node (lf 1318945) (lf 3195205) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 14832771277) (lf 57731273498665)) (node (node (lf 1368103) (lf 3195245) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 22952001606) (lf 1067481769849749676))) (node (node (node (lf 117110136348821) (lf 141304224751841) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 1614019) (lf 69825498701915)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 1884262) (lf 103916265447589) (lf 103916265447589)) (lf 128107668906181) (lf 57731139264549)) (node (node (lf 106113677893785) (lf 3211601) (lf 106113677893785) (lf 106113677893785)) (lf 11584825526706189451290) (lf 7449862223) (lf 128108474212521)) (node (node (lf 126455515512999) (lf 3408249) (lf 126455515512999) (lf 126455515512999)) (lf 8523341883) (lf 1008925627771322520) (lf 140203773485231))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa418f4cb982da32e2692c63d1069348e3dd88369a431ba43de84990e19347e4988a1f11b9347617088109a3721cc4234d198972142c2ff4d17863a2f0449a4d158bc6137c0584895941a22525abcb570069344e25c85e29a23024c2f14d0f84ea09bc21d4d0d85b20c7a685c7e71931342603485c69a0f0d0416d839705e934160d687b9174d340e45b80269a0319e43704cff865e206267ec347103133ee1d5834119f333b441c4b35966a280267bc0690b8933d63b384970e1933ce65a870c96a72fcc386489391262d4a678c4c30bbd33be5038bf70b8933b650a88a5914a280440c4ceb875620e2674c06905ed339e24b8ce58e1a270c2e14ce3806a1fcc46589ad13d1090612082470c1e183406f80e319c3147428c8b4e92e7282c4b943df88fa155c25a43dd87be00a41ee4cdf915a287459f4bfd87aa2ff266ec5610aba1c7a66cccd90cca1f5c4234cd9983e336266dc1830cce1b7a66cc8471092199c5fe4cd7971a14e266ac86910da10445ce4cd38ac612ba668c5630969333e52e8ab90eca32ec57f4cc399862bd2666ccc90fae1f645af802f19970f544254cc9908e21241e98b5e998f0d0c662c0130169330e55c876b14b92d7e32e8b5e99830d740c280d6997f0f441844cbd89a21d3265dc80100792eee0f58bba99730fa421a4cb78682206265acb8b102932ce4ff8b249963288c657cc39102925be4f6896e995b1ee438f4cab83be1d5a654c67b0d7d329e25c8756994b198425585da9947077c18e4ca187fe314a64fc29b087132765f589fe9153263c40b88a9140d326e145802e99330fd442c4c9786b620aa64ac35b1051324e5f585ca992322b44c985de991f0c9c4144c8d906a322e5ef8a0e9913285441a4c87915a28746294c858d0a3202641c3ab17ad32061fa885a98ff1a146298c7d9786177a63dca03132d31e65b885de98ef287c4c94c75975a26f2639c5a50ad131c61eb884898df130c39d45738ae215ca4d5ca0b135523361dd8306914300d445088cc98db0e841bd4c6b8cf6183a4c4c989142626ca634c7ef10ad319e1e3884e98cb03ec1c94c6387a2212a488c8ab12212436501890c98c32f7c4de4c5f98b220e262ecbf31751316e255871e98b32ccc4944c579666262a62ac6e70e7d314e342885a98a320044344c4f97be26c2626c2b90079312e45289b498932d8c50e4c47924e25422b9c57310ad31164a383b698870d5441549279426249a620c761103526fe50989be987f281c470c9b911c12f065e08858987b1f9c3a14c3b9262253e50f894e9873229450048e59416239261bca011406254a61ac78117d130ce0ad841c9863216c2bf8858985f189c1ca884a985b00d407388c511cf28344734c2b8bbe15f442b4c29915a287442d4c278d3a14d43124c25878e0e32611c4ad005d243e1cd8838914f229c4874c219022249450f89ee983f1f640174c1d8eee306e1af8828983320e460bc9ff182b284c5084c138c5a228c5088838982322144134c0f97be2492606c3551051302e5a38924981310345a04c079146272a602c67f10b52eee5dd820e98070f1c4244bd3863a2f4c498492f915624ba600c92711462ffe4ff881897fb0f4c0174bfb93fe284c49382f897f3171c5fbc8a9131d2fd6440882a97e7171c4e1c9c313da26325f8c2f917df263c5f6c9b912592fae509898897d30d644164be796f624aa5f2c1d304612f8e42c8be193fa2f7e50f8a1c97bb1cec5edcbad13f92f665c5881a97af18b441c4bd5943a2f4e45689fd10312f461bc893d915a24f25e7c877108d2eee5dd890e979b1dbc4134971915225c25e5c7cd10912f262f78826978f13242ef857f0e752f1642f8bc3932e2f065018a2292d327ec4b44bbf8dde20425dec68d0992177a5ddc8a7140a206a5dcc8ad13fa206a5dbc81b17132e244934bb590ee0f444244bb391d6245e4f3891697630b6c1d082f4975f24945d6ca1f13912eae2b1802e9753125c3884ba78dce1c3a5d2c8790bf220aa5d1c30d17430f3c1e6802e971b15645c64b9f8e461c842b284ae973b16445c94b9b9006164401e4b9984ba1eda5cbc1f50eee1d4a5cac6e90f761e724eaca1f13a92e4e15e803c9723095c1c94b8f8bc2024c51c4b8d8ab6211a126c24d071d2e2e4df8b89942627fa5c3c099012e2e0a5c2c937139f27b44e74b8383da07bc59ccb39000d2e0602d85c496ff06b43924b7d88160e325bdc8a713852de6049831e96ef125c2e14b7583d60c725b9c4c3147217ec5584b7196c6264a5b7c5670f5d2db62618ab096d71ea4430884896d31aa45b3c6a700792d96451892705ed2d8e456898696c31c9438f877d03ad2d3600381bb16992d7e32d802e96bb0f2c5a14b5b87960f240174b598f621edc147855b005d2d5e4628897804e225c45c4b559126018c5a9c891000d2d4629b87b4969f001c5a6c0271122282c45b4b4b863a2d264fe8b47943e24c25a2c8c3141625f25a1c7d50fa600ba5a0c3bb07192cfe1ff8858967b0eac41b4b3b892e2ac259cc035112a28344624b37918a00d259ac8351667229450a4b3193de287c4fe4b2f88fa1eba596c33515492cae0fa8752965307141854b27954a2c9619a88189647074c3914b21963e2c8419c833503a62932590c327060e2c7e197833514cd2c765878af50eb62bfa58dc11d005d) (ReplayFast.packedGroup 6 0x287c49889930646077c689875491231b9c37886f3000e06fc4488a0b11fd3b8640782e3037a1c3a76fc27d05a93b763e787209db705b419f84349db304b433b8ed7805a0f9276ac01b01ad2efe29a87b493e3284c4f88bbe9da714d43d74ed1851211a2767c5350ff21eba766cd5714693b2e29a85949d930cb45bc4ec788f61d4a4edc9ed13b53b1675c88189d87101442c4ec18036036275fc4b90ea53af617a8929940624a2753c68f1581275e50989d6918b1a1474b48b99d561fac01a88c5141a22e475387c30f82009a75dc7cf0f5e155c38f4eb9942227fa75bc12107193ad60aa838c9d6709541c548c3918600d2758c28304c136862618da09d5f155c3924ead84ee0bd2755c6431d530ecc41c4ea7906e20d41d983b10c82009a752c2a7054a0c72751c4071d431a2c42d406580ca0ecc17b4e9f822a0bda74ec1a7071522fe01389ad117d3a6e34785de9d3318b45604e9785b2024c19683211aee179274ac8391d2730544ca4e9188c2118c14485671d1f049c0174e8d8dce2b1244ac895000d25864d6896092bf28344af4e8b87822122744c7811d0f17ec4174e858f0220a2740c7e510aa3a02741c051023a021a740c5e509721d4273fc1a703b539f600d80ce9cf706a41c54e79803617ec06b4e778c5a20d273ac093146939ce1ca8a119426284441b4e7184fe0e2a737c75303be0c82736c1ed0de61cf2735c5a90db939a63f388569ccf167c5a2cb45006937b633f8dec9ccb09741c54e638f0220b2730c1d31199397e0a4811b031139760be80f902b9396e3be88288fbb0e4c1c5811f16b11f6e3ed802d0fb9259650589649cb30b841ff837a9caf00ac01487de9cab2e340174e538cf629b220dc4d10ea5106620d80370831253e199816d1aae10d44a789929ca31d8426188151ada17926feca15136a190c6fe88389c9f101c726c69910b52f063a089cd97822732725c81917120bd2724c66b0cd200ba723c6650cce00ba722c227044a1442721c6830d8215bc2ef4e41805600b41ed4bdb8eb6205c5ed873e9c7f0c2c1838129010538f6546839b1545339e3738ce69c770cc471cc2e11c6f0fa418e4e3593e22042719c4dd0d7538c624b8aae9c5f071c3904e2d95062ddc5404e2b892e38a6408870d16f627d2712c1b91c4a3662713c625090a14ea6b8c6e70dd22bf268ecd1d1ae2355a461ca0b118538965f382f49c4711f429d4c758e7631d43864e21902235c42ef4e1f90e221a4206888e916f009c3f988b713cb282c4f24d959326287c6ca4e1d85b60bd270dc5c313861c4270ccbb90bbd385e5c2831c9c2b21cc4344e13991a350a708c7bb1069383e18187229c1b26546884e0b930e024c50f89930bc5382643d84169317280c4c54e078fee21a2702cb330e1d270650189c09c07266c4dc8a2710ad237e50188de9c0321ec4154dff86ca20b26fec10f0d7d37ee37787e71a7537e650a8935063d24ee4ab893a9bef1f943d84df586ba117a6f9c4c31be3177c39d8bb9939e26624e4cbb9139137be5f08856943b287442d4ded9962215a6f5cd8710ad265e41a8a151406265c2ef4de983ea1d3a6f3cc17102d37963b7874e9bc720546f0cc9d0b85359e1e88d6697db074c3b98722931f263c5f682f69bbf121c2e14ddd87de21626edc0930666355c1fa8d77063d16f6004800d0b7937665a389869baf0e544244dd58dd21c3a6e9c7730e3d0c6e18d87409ba30c7c5c3831c918f231c01a4dcf966a20526e6c0931b97130c2f14bdd97ba20526e4ca231406265c6ab4a1d977228726e3c67b1aad37161f3845e989f313c35f4dc387fe0b8442d8d89063d26de4dc89b69b83305c41e4dbf82da355c6decdb70d7d36ee1d088389147228c50888349b7333b441a4db798ee26c26dacc811b670eac6d54db1907206e46d7ca1b125e0bd26d6c07d01b136ae64588389b5320d46d3cc8b10ad36961d586bf1072368e60a89b29b431bbc39d4d9f85b20bd26cec3e70fca21aa213c4270d7d366e1b3807d06d536660dc8ba69b2f121c2844d9593fa20526c9c3f510b936463dc870c9b1f2eb44c34d8d82da1afa6c5c06905f1301e408873d180e27c26c4ca23126b280c49a4d879446361650189cc9b0706e417a8be7175136065138bf70b8535fe1ff885e9afb01a4677881a9af70d3440c4d79821a1afa6bbc99b137224e26bacd1d063a27c4509893293df27f416c88ad915a27bc4084d739a3a35c64ca8a1313e1312e26184970bbe2dc42e14a01869a05b440c86bf189628026b7c395107131e663c85c49ad301a46b44d6d98ee27f26b5c76d103535a62e28d599ab2261a6b1cd6305ed359e1e384169acb189c3704d6398ee24926b0c4b90a15357e630870e9abb26f46acc8ad1ab1356e18b85e09ab3264c6abc0930bc132d63b38cb5175135561ac88289aa7058c3604d5193fe206a6a7ccb50e1d35365c5870e96632044598881a9a9719444254d498d661b826a3c8ad143a3202602c7df109d30061f78c0492ab300417e48ab915625526a2c7e70e75350e34288569a8318f42e28c57107534fe45689ef1a392d8e40885c716c627ba69ec2e1063d34ee0f5873c96672ccc4e04d398eb6205269bc335103534d63ac88149a671f9c39e4d318ed20ce440d4d2f863a08142194d2d892a1c32695c48b09761392694c0931a4f)) (q (ReplayFast.packedGroup 6 0x323e16d8f21191e2b445628a51159e303c0dc8a9915823cfc4df893f128a1b9c37586ed0dd22b247ac86270c1e183407080e3112a22644bb8f5f0bbe23bc513885b10ae10042bc8b369ebf15d47a485210ed612542a387149eb3211c4258f5387aa2d0a647c2db1e42323c5718afb15aa18a479f8beb127e25142e185c50c1e1834238806900c603842a18f590bbe3d4c7aec5751eb712744ae896511261bcc2654f5991de31dc51389b110b610041f78f309ea7177c26e86bb13623d0e5ef8eec991f0b6c7908f431ea6295453186291e7e2fac4a285c30dce125c3828a59149e3cf43ba8c8e9eaf3bb47aac94514413d4e0dc8f211e962bbc5768f3f1e8b0b6c4df8beb124e251437386eb0dda2b947a7832710521d643ba8ab1092e3d127a8c7b9108d3d3e16d82f91c3a01ac0318395073a226442588bb0c4e3ce27a5c6291e9626544d985df0bc21aec35f8135065615bc0dc8f4f0dd61bb47a3898713222474497860f0c1a387406f80e30a823cd27a3c6ed0dd61b9c2e185c5092e018c7a34f4f83720b6c46888ed1022268c5fb892f0c1e18342e289f31c3a037c2a08069073a3d360b7889f11ed3d2e31482db17d6249c49f89450b8617144f9860f0c1a1b9c37586ed0dd2125c24c806b00d2018c0708f490bbe31dc4d886bb0d7e15b40b7852112b623da7a4c5751e8f132c003896a9e873c845708ad314a60cac7a14f458e2a170c3dc8627108d3d0e0dc8f419e7a3cfe5108eec9e7b0b6c5f58927128a0be470e86eb0dda01ac031839d1126340c79dc63b1e7312642e14ded90da37b279bca870cf62a12799ce5314dd3cbe561867b15813c0e57287f715cd37b67908f0d1bda2b345758a5f15ee2b745488a790c520b6c6078f0314462884513898b11a224fc4db8f330b8937b67868f211e6e2a1c5418a4b1512299454287690c5220546f689ff13fa281c5f5893f18ee2f7c4db85c50c1e18342f0885b0d7601ac0318f2e9e6f3c347908f269e1b3c8458b8afb15de298c54a8f0d15a22b8453e81b9102a18a41a282db13fe378c5f58927127e251424c84910b8a0bd430786ed0086041c79ac39d169d3cce37586ed0c1e1afc021810700d2224c07088f102dd3cc631486bb0d7e15cc45e88f702de0414086860f0b8a262c4d14c0f87de27cc607885a9e5f04ec072856d054e3cb64738b369e570d145358a6f14e229b43b48629102a37b44ff89fd140e2fac49f8c7717be26dc307885b01c210045358a6f14da18a42ef85c50d7e183c2f0857d021a010c0538b3711aa01b2794cf2906960d045244f29949a0d145334f279dda288c61c88191e4b0ce41978a4893e70e5c4f94f219e423c8e342868f15a53c86577867b15c13c7e170831c9e3b093c3d94f1b8b0a163c2874f1984ba1f7278bc5e1012628fa78ac07f079e0c22789c0930bc93c4619d833914553c3e577862d15c13c3657d876914c53c2e0a781889e1312b43924f07856e0aec0d54f0583f21d5a781ca911dda2c5a780c03b0b161edc4dd825e814305640504eff9dda28ba77ec5850b5d3bee2c784d89a671bbc6994ef995ce18b456c4ef39dda3bca77bcef7161a1eec57d4ef7961a3bc457d4ef59ae21eec3864ef3990229fa778c6e90e193bbe58387bb15e93bb61ff885a9dd7164c40686af806e1ac2355c6af00721aaa774cd7706413b8625385089dbf0cc41998a2a9c6b2b8c3168ad49c4b0acc01e4cd9812628da4d0c9a1106a20dc1d08a6f0c5a29b265cc2d3051209f43d84a1f80fa034a4fdc00913f5284e3738944941b1ebc4dd87e29373069c4dc4a0b864e0d6c65c8a40940706e45d849fb80ee27e61858309051607624d0c9a1106927de2f789f58eea20b24f9c2db067a06e417a49ed87d20cc421949e78bde277e3bd882c93771ebc14187b6937309fc0eb49ad987610ca4d2cb2f095a14e43d749a1950e18b4542499f836e2e9a4cdc2d91dc1260e3af8e2492f3220c66c494d85563b7a013c94d004d001e4a6800691f7253447d48b5929a22d246dc94d11b500d64d68034913b26b444e48f9935a23e245ec9e71179227e4f3889e9137279c44d497593ce260a4adc9e712f122664fd8898920327ec48048d793f6235a459c9fb1165256650689de92af28344ba48d5941a2352489ca0b12252416505890491a3280c4684945942638d223cca1308f124fe50989a0923f284c49f491d943e267a0d1c957034501364ab804c9237255c4a248e392ae238a465c9b9119504664dc8118918326e446048fd93722692477c9b9133509ee4f6827a902327e440848ed93ee2042468c9f31021233e4fa88108df326ec37c447992b211e2465c95b08f10aa648f82a884f7247413d48c9923609ea0d1c8fd0345051e4778146823323b408c404d91a20132460c8cf009900d64658034917b232401a40279182009a45dc8bb004d227e45e8026800f227c003489d913a001a44dc89b000d226644c80069dcf1d643b18a5d03a61d8455c8ee589561c8a3aac33b0ea93b8e3748e2a9b071dac6c14c758dce31d2673c75d19cd3a2e40c8aea9afb0d1c6be4bdb8dce2f6a61ec6ef18793a261b18e8888371dc420d4c1b8efa306a73cc3631cf136663af8d9899b7220c66d4e7f84fe39fa730c8811d15388e1aa88cc9a270d4473049938aae388a498c77d10591d56049881913fa) (ReplayFast.packedGroup 6 0x249447788fd126628844a086bb0d7e27cc2f0860f0c1a216c2b7854102be04d455580df01c611cc79f824106f20e541ce846308ca340c19382c11186224c75281e105513d9e0dc86e91ece19ac7ae885b1e7e2c3472489f316862494424891d0502183428987b49ebb1ba437686eb0dce288c51089c118f624fc7ae4f5f85b616fc7b888ad11da24944778f5f0bc13dc6315862f0c4e06e437586ed1ece2c646298c0f14462aa47b7892918f629142f08f358686023479a8e1c9ecf2c4c0dc8c53144624a442583951ecd3dbe2f98f4687d70dcc51f436f85b616fc1f588ad11da249447788fd0bc23d7c0dc860f06de3d9e1958e1c9ebf06e416d862f0c560cac6ab80971c3a0be4037839d1e97235c45d4f3d8282100442b857d117a230c46c88f71e96183c35f80df1e793d2e16d862f0c56340c1ce82fb1c3a01041a1806e87d70fac1ff8b1887d71ba41f5892713e60ffc79fcb0d06e62aaa79ec36f02de0d0c70e4f33808e18521f5c6e90dda1bac3738995136628842ef85e102823ccc35d856f1e7a2c341b98aab13e60fac4928b37123a2254023860e9e7b100467188569e671ba431383ff161a3d641f48aaa9e571dd44134f0d95de2bb452a8a6f181e0b6c54e837315ce25d63748f5686e73d64335866916862ff4424427b86e60f9c786827b150e2a0c5258a8914ca2a1454986290cf625d454883450ed220646f189ff13fa125c2488beb18ee171403580631e0724fc3078f670c1925d670a837512ea38b616c894492eb38541ba8a85150e19ec5418629132a26cc2ef85e10d761afc16c856f15062a145438629115a23b44c388fd1c5a170c30784db0932323c47589750b3d0dd637386e915161fdc546427b84f63cbc6f683751e663c0c79e8ad29e0719ec7af4ded95c619ec56a43759e660b6c1f38ded0cf6294c56f81b906e937b616d83e715da29546f68e15037224cc78188ad137a261c4928f2b0b86124479f427b84f63d2c5628af714ae2b8c5388ad51edb0d1416d8629103227fc4fe8a0717d6251463b8f69936e177c7b1cf4f0d753d2e7a58a5114d62b3416d8345103227fc4a28f4510d13d2e7af8f4b149229e45368769102a27fc4fe8a0717d631dc4db85df1ec617827a5cf4b1e7b294c56e81b9068a206479e89fe9e970b6c7a58a5f1ed222b44fe8cfe9ed33d2c7b488689ebf29545758a6f068a0b6c40c89ff128a3c0c434427b84f62bd27adc49d000e258a7a7c4750ade17142e1806309ba15247ad427b84f62b2a7a2c6e70dd22b1c3fb8ac884f70f9c13d8a5314da2b7c0dc82db06eb38541ba88ad102226f44c389251e56170c248832b1e9e078c49d831c86eb1b9c3748ad70fee2b6213dc3e71e8a3d7c5248a7b1c2a1f947b7827b05870b844a2427b8c5226544d989cb0bbe178435d86bf0ade04d47b68987131a2fdc48e860f0c1a037c07184730a8223b4173837106ea225444c8b3712ee22ec29082c3036e09ea7b7c6e70dd229cc3fb8a749edb17142e18041014e043424b8491145a01b453485fb11a6209c4b288930eb239b42654f5f8c520b6c7a58a611c2a3da44a288ed1c4224cc4d98bf70d7615bc7af4f698dce1ba452c87f714b53d7e2e285c300d2125c2488a2b149e17ec4158827064e1dd46e88a589e8b0f9c5768a5514de38540dc82db1bda24cc4ca85df1e0623b4467881117ee23f45bd892f1e5618342398f3f86560c740f18f4e9e57189c423884b0f720e5438985c105f53c0e37386e91e053c367908f3f1e8a3c3442d8a231442289c4c58c7b187226dc7af8f691eda177c2f08f6314a23cac5664f63927e18a42e2860d0b861afc086804108e6150c24b8f629edb2bdc7958a569ec73d8c7b08a491ed70b6c4a24f6994a62b74795cf2b10313d7e52a8aeb1e563a2a79fcf21150e2a0c54a8a8914ca2a14314885b1e7e288c5f5893f18f638b42e185c50c1e183426d849100d6018c7b34f459e423d145688ac514a22b045358acf10b606e460782db1446288454c89c118f6234449f86e70dd61bb43748ac91eb2189c7aec60f0c1a038c44c89771ebe177a7a2cf211e893d1e1b0882a9e8b3d145708ad315aa294c536885b037228841958f3c9e8b3d145718a7115f618a416d885b14462884513898b18f6234449f89b70b8617142ef84750c1a1aec2a184dd00c63d727a2cf4514fa2924537885b0c52288c5108a27131631ec49f89b70b8617142ef85e10c1a1afc24b8499092204340208f629e8b3d1442d8aef1e96298a7a2c2db144628844c58c7b11a224fc2ef8ded0c5218342ba8f469bdb2bb452a81b91e890dce6f6886d1e420dcc5438a83152a2a245328a850c523cfc5f5893f1c5a170c2e2860f0c1a136c248806b00c63d9c4778c77144e26c442d88570d7e04dc2bc82a71e5b3cb40724f678bbe17847b0813b128a039416e8f65913223a279fca83150e2a143148995136628842ef85e10d761afc42d88570ade04d415388a1117a26144758c8f0c1e268c4c58e2d0b86136c24c859e991f04d4023810501c909ee3df827a86e73c846478a7d14d629245378a7114da18a479f8beb127e170c307860d092e126424880e101be038c7b185df11de289c42d885708020dcc2bc8b37128a1bb444a4f63937e15d47b0894505ce22647a4897711761d7c29087bf133d3d8637386ed1e91))) (q (q (ReplayFast.packedGroup 6 0x3e8e3ec88489f4318ac2cec59d0d750826683820908653e7e391871f1f3b0a340eb4f9b944630e47ccc815161d3db61ce8f69836a0bd213dc27b10293d8e4b2895c9e6319fc5744cd78f9a335c793ce49108d335e3ec884905160a0439287b10f6a12942c68cd688eb25cc68141e19e42078437d8f2708ea2b3c56f8aed14f62c6431482db1dda2b665118a27131631ec7b488d088eb1bec790847515b22c5c5778a6315a22b847b68a7c95b311d47908ad9149229e47768a2318720ce440c4ad99e4211d456c8f3114aa2bac1a2827b1d152b6656c8a529e630b6c37d8eed1446289c4c58c7b187223444db85df1ec620641a28f3114a13d8e7988acc992332444fe4f318c523d8a4b3c84710922e344b3447588ea2c4a697c941134609041bc44758df63c847988f4308ea29d45358a6f14da18a47768a231442289c4c58c7b127e26dc2e285c30bbe1784306860f0d761afc020846d0a32037c26e80a7093a01b446d896288eb0b6c7a18f211a5e11d45738f7715ca20a47768a23126a31ec2ef84b90ea6077c1938f9787fe3c7a697c2db1582294c41483271a5e28dc0348eed1446262c49485c705f23e262438f79835a1c8a697c32705b60db41b08a9b1de60ffc1cb8a23145224a449a88ab1a5d11d616d8f431e4211d47bb8f8914b53d0e3e6884710921c7c2b18967825a19ba23acf211f2e136c7bc86fb1e860b6c2ef85e109723cf43a987e50576215c51188d108ea07ec15d8191034a025c39088950f9a259c405856b09953d0e7768f4318f93e5e7bc86fb0bbe12e47a18f3d0ea60aec7cac1fb1f1b00340d28b9e9e870b6c56386291f1a3bb2798ca7715b62ba43bd8f431e623e3c2ef4f31932a23bc5f58a2710b60fbc7988f9395963e4603486290b893e3e2618ab89f1b288c513898b11a226dc7b14f3191de31dc51389b110b6100c2008f3115953d0e3b78afe9e4f07847938f4316213e2e4558a289f133bb41ff832b03d63e2a7a1cb131e423d0c5248a6f1f1229b27c5cd891e3d3e267c48a6707de314c5118a27145231ec4db88ab0bbe17847c58827105217cc2f78327145a29a40b68091097e1afc21c84350c5e18ac13882c716ad3e2e3b7877b14e6130c5344f899dda288c63d8d571ede28b27a1cf4315d13e1e3bd8ab89f0b0d844174f439e423d0a7bfc32b16e93d0e16d85bf1e86294c7bf8a9b07de0cf41cb8c53144628845148929123e22ac7c1c2f706f63b6c21a8105008604cc073806f11ae23a27bfceed144631ec7bf4f8187fe0c7a7bfc5e11ede33627a1c2db0b7e3d0c7bf8a4d07de0e5c6298a23144228a44948c7b11a2247c45585df06f20dec76d84750342037c071889311a601bc19482f69eff3dbc5158f7d9b923bb27bbc6ef0fce251451088569e870b6c2df8f4307de0cf41cb8c5314462884514892918f6234448f88ab1c3a0bdc2ef85e106f63b6c0d7804108ea037c1544f7191a601ba7a1cf711e861dbc41385f31eed3dee2c884d49eef3ddc2ef8f7991de289c7764f7789723cf43f288571eeb288c63d8d5714813d0e7a186ef15fd3d0e16d8e21128a12e451088570fca3cf47a18f71960e0dcc5524f438fce2bfa79ec76f0e993c9e53b8b131e423cf47938a5e9e7b3c84799ceed144630e479f8b0e95b32b741a28799903209ee7a189fc83c33c84355836d04f6078457c8a5714e22bec56a82db0f322bdc7768a23145224a449a8c7b11562b6454f83ef067a0e5c697cd2f1c392b667b78d5714751e6616d8ae314ae16fc79f89ff13fa281c493893f128a31dc5ef89b70bbe178442d88570afa11d40a0840107de231c54f8f3d06e606bc57988990f323cca0f0c6ab06da09ec2df8f2103c22b6456f8aed14f62c545308b191e7e06e46078f7495b329dc7908ad91ee13dce201840116ad3dc616d88ad13fa3dc458b8f3f14c53dc616d8f569e7f0d1440c4ad99ee23c843748f3f1ee6294c56c8373181e2a6a79fcb1714c63cfc4f98b89196d3dce3748f7314be296c1b98f29149a20641f78c8713f93dce2df81b9181e3dcc553834510323dd64ff89fd140e249c49f8c7717be26dc2ef85e11e7a216a7b9c6e91eea0d1440c8be11ee53dd61b98b089ee7303c0dc86e90b7e0dcc42d8b09068a20644ff89fd140e249c49f8c77136e177c79e85e09ee30b6c7908aef14aa2bac6078345153a20641b989ff1ebb2b9c79ac6e91289078679081e09e1b029c35f41e183c22b845298a6d15be303c16d8a9b06e625d456c42a980de226c46c41e19e1a07841f382a914f6298458c82db0372303c6298aa9144624a463d88d10bc21bac3768f5d0c5e18ac79a8f6f14890aa653b83e705b60aa445688ed128a24944778a2110b6298c4f98aab1ede0fae6ab8a4685530fac1548a6287d71ba437686eb05b60f9c1f58f3f13e60cf41cb8925124e24f44a8837b06f210cc07182c70592226448a824a87d706e437686eb07ce0db46298a231eba24a463d862f0c56178479a84190dd23dbc1f541e183c229da7b3c3ff18a63d7e51182e111a10dbe0718b4e83c3078452e42a985b616fc37586ed0dd2296c1b98a4d07de0e5c6298a23144228a4494891f11560dec76d80df01c628ac44985f311a620ac037832705ed078616d81b906de3d7c0f08b1918a6288c7ae88d083c30b6c7b388ad11da25144688e211362) (ReplayFast.packedGroup 6 0x41be2c4853aa0db2a944408b10a0d7235c03750438c7a410a834c72520cf26e43da505b8c5e416a832cb090dd22bda831c3ef20c30e5c76d4209872e082282fd04d20be2c3a7c1c33d1f05417e52e8a2318723cfa82ec23b06f1416e06f860ea0b324fc30a4ca783be329a82bc16f20ab22f447b50538d82152c35f4f818eda004c7c05051823a0144040504f8ec607ac40b8b491e3d0e7e16d839ea09b32845744c2d85b60bdc1bd837900c604fc616504b8cfe2b6a74fc7cd109d0e7e1cf8e9ea093154c44b50478f9a1c92623c2db188d40c611d87b083c3078453b502d874620dc13683789fb3011c72c4f818ae615f42734f0f8f8e267a786c2e11f010df61bc837d05d2039a5a5c76303d62d2c40b4c878736145e0b6843483c307847ec8c8714c60cac53183a11e1e36ec507893d05b640c4570837b01be038c8168a19136e247450a893512522bbc70e8f6d05ee06bc79085171e1a0c7a28bc06f11a62364449889f0a2e1832818ca630656298c8168ad11e1e36ec50a8c3918f6206458b8f2107d60fa47b78aaaa05b40b45774c879fb20784818832b190d3a6631e8e98990f3f640f08c8720632954529902987fe411a643cfd905b607841d08c8715a60ffc8148925125e24f45ef8a1b06f6216c3058dbaa0530ffc81483a11c3a3db450181ad035e2b8c8188ad305b60e841b689a11b761ee42a9863911763c8442d8a231442234448f837b0e42038c3b788990de22b92814cad315d640a4818ca0f17be3c8442d502987420b6c6dd881913fe27f448f8bdf06f6182c42d4c879fb207841ff9029190e411c2df9030a0530b6c1d083ff208e2b0431e8dbb141e24f45ef837910b2216c61882a10d1640a2823c62d0cfe36ec822cc8b10b5011e09d804701cd410e6768dba9fb33f6458950258dce1d7c3884fd99fb22ba24d3c2db074236ec41b855317a21924085811506f60bdc49489408c93192444f89a69fb340940f083ff1fb216cc5285041865a28aa7ecc32b1fb24102818d0311fb30b6c1d08fd8a0834104643cc87141d4106303903185b60e846dd88370c822f44820885b1446288451388df1252247c4db82f706f6225c44f8043206225fc46c8033027604cc03786c10166004c2cf4fd99d5628545078929127a3f62820c6890d160b6c1d08dbb106e19045e88897117e2cdc4f0904110b2288c5108929123e40c41bd504185b60e843f682a106f21f244a0892914052f4616d8bd08b3b19042ce503f8082178281dc89720762cda81ec7e7160140ee3448fd30ae619047a686c0a0731e5c12550379c3a3db481ac1af169d40ce02385e0a0630b6c7b682f7113e010c47580e6a05f1a242b9816f0d8140960f0902515de298c816c32b0c7a36ec50a8c391252262c16d83a1103238747ef8f6d05ee280c58b81ad035e018c57d85c311a2121c238872311261dec6818493157d40960f083ff204a2ba2815c8e51a0540a616d83a1117a230c47590291b7620dc32286471a062f467b6826d17a22492814c2db142a283c494893d20420dea813c79b0495409631e8dbb141e2f7c42d86890d1621641d082db127a0de4150837b142a262c303901f117a23ac073902380d61712810c2db1fbe0bdc03180e6a03f018c2e2501d939e233a615c6971855406e2be85dea0331a5c63e8c689fa71a247e9448d9186123459b41e183c229da80bc6e914e9405642588490fb22d7a246cd03091a2252809c6ed0dd62252808c6850bc107860f08ae8a01f0cf41cb83ef05b624944968927127a2f7c5fb895106f60de442c885b086a10cc09f82a10afe041416488c311e2340c0b880690b8a153c2e341e183c22c42806cfbf19ed331e49688e117ee24ac4b780690026125c5bb8cc70d7213a27e6c8c3166e231c44c8d031f7e12327a0c1a904bd07867e68f4103c1402e45981e5002e083a804cfef168633227a0cf411625311e1cb8c46a00f17ec7f85005931e1712801c8ad137a1c3a800c0230b3d3ffe14d82a504153fe640c89ff17d63fe27fec47112893fee4618b371a063efc24c85ca9ff3230c4638b371a063efc24688991feb018c677448d891a170a7e9c5730d75245e47488eb1132245c7d7cfe704953d0652e832b14ba3ebc7fa86851e823f4a7fac68514ba3ebc7fa8a231dd93fde24b87149feb24a470e839715493fce42d83ef15493ebe7d78ca09767039c5d9824a9f5f06e47e98a291156288c7d78aa49fe31dec4134fef8cba332a7f6c3611d0d3fae2fd8f2a9fd33d3435f4faf925224d47d74fe78dea2342623c0691db6311c17b4fe584a61ec27f1c3971fc3059421a4fdf85b60e7c7eec06b05ed3f6e0a784649fb30bdc083837a9f3b1c8c38f81a51f393f5e3e887249fab004c2744fd3999a2bd27e8c1b90ed22edc70e4fcf83721c527e6cfcb03c13e0e51488ab1442247c511892905b60fbc1cb8f829f9716cc5654c2d854230b27e4cb4310913f1e4498fc592fa167a677ccef10313f0e3f688589f83262c24385c69f7f18fc31d88969f7b0d147b6c2db1ed93eee60589f29f73262c2e14bf180d22fc467b4fb7834e1c927dac63b0b393ece3148b769f6301a45154a1d87de0d2c50e47cb8f96009c4f14faf87de0e5c7d6c4331c3a081478f4fab902e337e66f89fc9f531f9c59f4fa78dea25127d2c1e903ca2ce26f7cdef102d)) (q (ReplayFast.packedGroup 6 0x43b62f190eb928a2652874ca15106d439e034898f0b8d439623d84d8a1c7189c41e50e1928a24ca86fc9cb0e79437618f8b6596ca24ca86dcaab07d22a5286cc38d05020e4a14ec29d0336092286bc38d07220ad475850d583a61c82868c3ab067a06e48684df987ea0b646fc8b3ca1a70c7c85d83f3118543464e089290e1e433e40782f4922f1984423884b051e245c01785610db61b9422890cd829e061a48bc1250252245a24dc5430935432e0e990c98fa21f3c183830b218f04a40174b4d83662d32862c3b10f8e20da861c6ed05ba2512860c3a10c66401285fc353119942f64008870a1770c7c1518320a17312ec2f150b780be0b7c17b50b58efe006c28650b38e321c6c2b450b18ed2205a857c18501b11a4e3498c689fa30d147e850ad8d26215a855c7691ba942a61048a5ca12f01a467e903797120bda7f3c19504d2092a7d7c4cb0bc53db60cc81be934f17846b68818841308244d3907c97a3042c32449e1910a3dba4d3d09707fe269c19583a105b6278450a8a0f125224f45ef8bb105ee3db41bc837b10b230c40d780631f5d27861d082db1b7620dc322864717a222fc44b89e11fce1f245018925127a2f7c1bc837b10b230c409f82a1166d3f9e16d879312523f9c17b8063206d1e4e4a08a230f25269e19583a105b61ad44d38a15141e24a449e8bdf17620bdc7b6837906f6216461881af00863ebe09f82a1118e00d444c89191f5d269e34789a6a14f02cc852c8e31339425e1d082db07fe216c5118a21182a247c6dd8837205a0dec195810b0aa622fc4f088bb12520e8416d8a0317620bdc3e481af00863f9c44c479386f21e4c42c507b941e2474306491b9236286a104c20914b9403e5fb88ec99d3061436f4975867e33a248bc87f0cc2176c37286df0b0a157441384fd0b550826104907d122e25d458882db0d6a2a941cb907b0bf217ac5208acb201e40a283dc87f0cf20db483d90958d1e2b6a83dc6510dbe211c42581251b070a3c1ed497592ea2c4250ecb37202622b24bac88505b6213458389750bf217ac2fa8a4115962ae41a1868f15b61944666884b15ea0e543748d8292eb22144268b070656287457a81b90dd2221416d882b06c2290461082db05f23874034839521462b2a48bc975122d3dd6240858909a9336e36f86e50b0a16aa48bc917154925d6104897520f9332e37b889897df2fbc2e3497992f2199c6654975962222144268b0705b6336c4ba8af49e6717ac4154cdb910a425c5838f7715fe1dbc41483611eea3bb2104c20914b921367ac866721490826104884d20f5307e3eb8c1e994b04d40b94a1d8cf2336c4bc4209a0fa21345888ca5161e426455283ef143a216c5118a2912520822426d09520fa213479950a59eb23f241e98e46a147198442550a19186427e4578016909b2c3c4268b1096ab084c1078297059521361a282db0d1e2b6c32885b3199a2b2c57a81b90ed23f4479f839513fe21344df8927128a1ee437586ed1f9e12645aa509d804e26125aac2db1eda3f7c17c8b551a05425e5e583d512f1425683e9097212a41ee84e909905b62c3c5528ab907de0e5c3b6881713fe27f4493891f17be3db468382f706f60de46188859035e04fc02182a1006a2cdc44a891920f542765878aa515721db450e509b8a5e16aa84bd07d212e42546528888a1330d1419e8aa6994b0b6c35a8b0f154a0d141f78397194a426440b89ff13fa2824493891f17be22ac17b837b06f230c442c8435021a04fc1509054a1332c3c55283ef213132965878345154a0e5c7e88af505b6426c40b89ff124e0bdc814805b159617a4652509b961e426679f8b0f068a27fc5048927041322ac1045097a12e216c5118a29125230e44558b1111062c3c1a28817068a082658782091549425e1f78aa5212b220c58850938c8642461d28838a11f26d46fe859d1a05423663d898b0bc2029c2e2508b84ee20da844c3a3106d421e3e1883683cb1bcc0f2873ca0fb41f453b451787de145a842c89702ca0b1c59b4ee58ef63b92841c8b31175420637a8898a0ff12ec2ef507d83c22c4a83cc2990421415682a817083c307845745039834240e283ac92905ed3f8e2fd89de9b47305449941e183c2368c1ff868510b6288460a8fe2a0bf1c84392877b095d316662c8dbaa0530d0c674502198b20bda7f1cdbb1f5b18f45654f838b663c826d1c1e10b6640a456d4c479b76368c35d4c0f8c5a36ea120c33f188d078652e905f03c23e0c1208b10922f0cf41f7839710b6288c5148929126a22ac7d642419102245c16d8acb15b62a9483c867f0c520fbc1cb8a21181e247c49f8af506f20904306823b160e144c3e687b4922f181c83a8a23144228a448f88ab122d27d62fd89f4922f24a416d8acb154a0fbc1cb833d1fc610cc17b8e1d06f60de47b682c7008606bc48b9020a0eb2a94836c3ef18a53e0e7c18b110b7e417c0f0888120ea41b45118a21145224a4455891f05b62a941f78397067a10d421982f71c3a0dec1bc8f6d02d60b1c02181af00de234c489889320f73e9c125506d83c241b482f507995b63004552507787de216a83ac1e120be22048368a291156418c55250738b0616b2836d0732096216a7c1cb1120da078482f88810c0e16fc6298f83154941b60f0906d20bd41ce1f7907191022a92836c3ef20d9) (ReplayFast.packedGroup 6 0x33ba93cc1df0ea532b62438cad106949de06b80d9009e028a93ac59f0d81439628790e50a2149ce1e3838aa4e32a546fd8a8ca4df002c041526d84ba1ed2932c30b060e04a4932526b860e49a61e183c5005d499e18583070e421c8c094856524cb0a3c01752638eee2fa2930c35906b6007292fc3bf01e604ba92ec5ff003a142a92dc8fd144d49662b3812d005d495e08d80fea4ab24fc306860f10b615e409e8043020e0a9c45e88c7166e23ac44c901301ca0b9c4a2525387922122796c6150c1a04f40858f2ca4a32d0c1ec884aa49f07dc3a74d2d8f8a34b2926c59d0d761afc2cd810f16ad492e208886ca49321dc923c803081e21aa922c87b1839490e67688390d6f1adc61b524190b230c409c829b166d48fe8e082e3113148f601389e30f9148ee38190cea47301dc03f80fe931301ac91a89890b89256e290895b11d545b616c916ca46f0b64194831ca46b05ac31f86bea1f3144487c850c810b014c0425233863a0c7c0f58093147948c618580531c7d48be23685dea01b01a40b691f9016a40344588018a45b04b4090838ea457159425852298d1e215a913c5570a710a1e14382d4a2670d348995225823e03f2911c6ef11a1488651183351149487e13f825ea43b049c0c4521b824203fa5dbc32f05b22eda90cc309061a0d640ec52178d320fe442e52158d0a1aea909c875108d48461d5883c969b12642488b4ca41f16a42b4520d8dce482c4cf8fff241948262f1857b0bc1267e5d3899f241148367d28b37041609cc44b4fff83d23ffc39e4d018bc23404057484d91062132905c1b7241306c45a752078b8e06e4902849105f20bf440782df229a1c3c44c8279117548160d982dd05f1480e04980aea40317d47954c9d993a171a8ffc06917dd316662c8bb0a3fb1fec8a04bf38fee21aa5f7c76b092e2fcc5f751fb8bea209a8fcc3a703760bf28fbc4c323eb19ec2ef51f381221a442f051f1859206dc10551ef87ce21b28f6c69510b547ae34b8c68a3d3220c6a54bef83722fbc4078ba8a3cf1f9c42c51e589161bac38851e38b2e142a8f0c68f0bc1477e0b680aea3bb15cc2d051db915e00527a8c6271ea147662f588791055475e1fc8b56a3ab1a3c42d51d38cf617828e8c63d0b85473e4408828a39b164c3d751cb8ffa1a9c4384139826e04e442d51c9855e0b528e3c17d0db90a5e1518296a38b06740c982f4852f0a5c21951c39aee178a8e0c2e5128946fe2b785a08ae31b0c2b8859ea37b01045a751bb89122d3a8dcc7b91d893f560098933126e24e45f5896f11c223bc2e18fd50166178431385971a03057c68051b79446024c49a8322a36b0f1c18651b38c6620e28d8c6330b8946be49a8a231909465e04591969ed30e9c7b451ad874e0bd4137c26f08650136031804ca35718f46dd51a9a10600528d3c57b0e75469615e841ca347096c2098392a3430eac1fa82d90652288c514919f925224d445582f5063a08148ce50458c661a3c8228ceaa33b0eac219519b85b20ca41f98099063d40d60da90349fbb0ea47ee4c37903230dc21a51998d2e12fc2ef519782be03428cac0151a55464e3bb882ca323124444c518f8756425a8c6cc171649462e37788eca30f0eac034863d230d345603490e705ee24944968c7711c234524c7c069131e33da8c4c82b104e1df41b24f519ea21c328c3c2f7125228546754d5999ee1a3c6ac4cc780d2331a86fc1eb21bd3a5e0f584c31d2d2fbe0dc8beea30b408441b518383f61d5a8c0c7eb118545fe2c48756a2fb101c18f814310b545ee3e28fcf22f3153c41a5177808603928bac81922e735b42f1470991da20444a28bf7125e27fc2e382f90e12206a8b8c67f10b6183c1f380db071945be1db8949913e25228b6c6e71c4142be2fc90aea2d70c2c21e830ca0870cbc821516988de147a8b3c93b0641449e25c9127127145961b08ba4a2c702642f05161913e25241da515f80d243028aec8ad13f9456e1dd838aa2b30ac41694ea188063a828abc87719a9455621c810f0865454e43a8868a2a315242a585c2a29f453421a8111021a17128a6c117022617128a5c69f10d94526441884aa28f0e84762514583760e9c17a5143880a3a9442c514184b61ec289fc3f5063944f660a913d106935363b48d4ca27b2fac4a287010b852ede5db82f49a9b0d140dc86e91a9944ee2fe80d49a9b353440b513982b605541c7513781b244d606a814b014544ce0b6843512a630e46bd5131910a310a897c6eb0dda224a663c1b9198e0be2896c23504720ab416a4bef892e2fbc17c512b86c620aa852d0a5016144a6370881f0db9449e4778d109ac701a46b18d56a24b3bec284512381b20354890c14b0315447e28690730a2144760b68cf72237262435f51198eea135288bc40d10f621b288ac49909222d3a889c63d107144464568a0ea21f1bbc6f8510d82a6105a885c18f030e1b240a6886ca213053c0c54dd583763752883c7d10f9e00ba882c1eb0de20c8404b8898a2070d6c880c07d061143fe1ca830ca1fb178c87dcbb90e7d10ae0f5809309861d940098d111332267445388e312760844059842b064543e6241858309b143de26384c9167143d61eb83d9005d2eae424884707ae0f645d550f39092211c390812d193543be1e483cb21dd43c6870831ea1df39240178565108d)))) (q (q (q (ReplayFast.packedGroup 6 0x29629f4caf90ed229829f3caeb0c522b729f2c27922c1486e1c8838b02a6486a9f1d15d10314f8613c82f4a7bf13443a853dd95be475458c46598dce1d6c38646558cb2195401753db8b6a16dc18581c5001d4f660929100a5271ba494941db8516076a9ebc33f216d4f5687a884927a70a3418653d18d5200f29e7c895112e0b747b453cd9c921f829e5c1d321aa1c8c2b29264a7932c4c1fa8aa4a78f2eb45a393a3101e0c829e2c1eb15c94f0e36f86e30abe16aa9e0cbd523a94efe147828d061d4ef603c8353061135f640a8a07136e27f45ef89ff182a1a1431e8d431d561afc6be8fd310b604e41539056a77718f470853b98eea142c28385fb00393ffe5a187b09d6b0f2c1e48385005e2d7c2978624988b104c1c582b710e124460ad8eb4884b0fd41ff8aa91c462a4a138c32b03d61d7c37381b90e2226f44e38bad168e244449792e70e7e0c741908fff04160bd417c857d028209c42128113118631129dbc2bb03f54ed632f8663005d4ece42e8d8725cd4ec63da87af056e097a9d7c3e9275b0cd46e853ab856a097a9d4c65b0cba43d47e45251a4a2211a9d3c88120114e96146802ea74707ac3b2873e8bcb2ee42f253a18b12120429c539f8eee1d3a9cec1c71e0d4e6e4018870a6bf05449af53998ee21d3a9cbc0f307214e563f38a74a727006c93b4905920a23fa9c8c09922e94e3e0c286e2a2ef184c306813f22ed4e363748b30a7171044207803ca7130b848ae4fb99f722852946c63d0d0a312c5118a21144e262c63d8c15136e170c2e285df106a20e490a8499022613243e3928ca70f0d8c760538594422cfa192c3ff05c20c929c1c5ab0db5012e02580e4a70308ec3cf537f9bba322c952537d83ea08d263ac49718e94dee4a28a2110bd4de66d38e10a6ef1a6442d81410bcd4dd69529373991641da9b8cbdf123a216c42b860d054e15e4671536f812643f29b6c53709a94dae24b84c318eb1d7463a536985c229929b3c67b0d75349e1948d26a6cb444441a536382ae105a9b0c0290ced4d7e02a80fca6bb299c5168a6526030ccc980535b8eba2ae29acc75f14b93a6674c8ac30c662b4a27ac4f109ea15a29abc6871f494d562c085550b59477e034833f23bd4d4e71088110992131c49d8dd0a6a308ec3db534f88221054554839715254d363fe8868a6971ffc4354d1f857a2022057c32905b2024c034816d16f2347c0574d0185b2024c034832d16f224cc49c8beb11c223bc2e286271a012d965b28b78a69330844f9534789b24d16286850f0aba12d29a1c7b90f5e3bba9a0c87910d14cfe00d8238a53f006c11b50a9857600f2104c2030411331e1a18cc6a12f0d1c84b4ef590a642a20f0c2eb03c13756199929e9ac70b646b148078f1a3bd2402c7bf1ba919c6402803b100d19b6336802b0ce148fe407923e8413214c1044cc78ed6331a215c3310855430616d90c0a1530bac85441e190a607828afc2db22bd463e1a6918e9bf30ca46fc4d63865a358a8c3c33f230d3da619e8f689e9311cc7a44f6188ee3d82780c5931e0135163778d449e1f1d7c78750398fee1d5a24dc46f093509b613690389e830acc7a0521f834e487a65eccbd00794cf64008b9b189a1d4a99dc63d2673306440e5337a0222c6299ac0af11c62642999ca1510714cc61e0884aa65f0b844f8532d8eb21c7a995c009039a38fa994c3ab264f0ca46cf532580b6172a763cec7095d4c8e3f28c98a643213c1ca8bb6a63f19fc31686baa63b121429c40818012020298dc98b191136e631e8db8a6330e848c2531780d20cb417b4d8b865a362a98ac68918d14c4e03e931186ae0c2a987c3a1106d4c360e98351060d4c2e13a82710415274e8b389d2a6131dbc416530790f63dba4a4c1a703b10ee64a483b8a60b09743d850e980fa0c3275cceb9102943461d590d121d134f61f48d3ca6070d5c2f8807d1d814c061f48c86a5ff103443552fd8f02144297dc48309b14bde00492f6a5f321dc63152f7834a38fa97ac00d09694bce16c8320811f023c05952f1875a20da977c6ed03261c3a151c7f110b20a8c97352ed8bb616d42584ec985b23b22975cdab10b1265e342863d132d4ba62a9854d0d854b9e373873ca5cb07740d552e38f761ba4691870f072a4b860d68306a5bf06940ec52dd869642c24e6c3f50dce1d7c0f589cd0e794b6e33f8c80a5b318f448752d78d0a2de46bb8f12a5ab044421a52d38d1e33c2968c1150c914b3e00480fca59b216c965c1410bc14b261f388589147228c4ca52c7875e4b163238838a587191424985c2a5830cd419152bf8e3e1c941138788a57b1dbc41452bba27a127295cc41d03520e4a95bc33300d20eac16c8b65253d4ad645089af0d354ace04886990bc1406e2bf901a985731dc5ef8c2aa563073418652af87ee1fc442c52ad944628844c58c15255732b42e152a998ae46c2953c6331b714a961cd8836a547020c18652a1875a10ca94fc3f516f14a763ab874d043e1e2a0b1c1630d7d4a6e1398432a53321d44255297902a2e2c388529581f60e42949c7bb0e1d1e46306879110ad379e6f38834a5230eac17b528f821a4a3684e859e815b02b435f528b8c6620d2944c9cf144a350a943c6791be54a160b68c4ea5072dec50b8834a503251493fc93316f13d567aa91d4a4fb39ec0fd527b80b6) (ReplayFast.packedGroup 6 0x2c1c57a87e7276552666b88af30dde2bc277bc5b32922121c3ac8ef70d3a52f4a634f9b9f36216a77bcef72922121c3ac94ab293e13fc27784fd0ee2530ca4c94c7a98e2c42a64caef23a22b42a63cacb161e2ba4a62c63d1bc5530e93686710b29527e38d9491001a12bca4f855724da189433883890e8e06aaa4cc6db0dba113ca4c54c196223bbc6a654bf8d0a2baa6a6cb0714ba2bd45878d4d14ed3bde2d98ef6a93b32c442d4ef7a922121c1ef926d293a19e434e8ef7297b213c42383c111193bde5888acb07ce1d6477b94bb8b8652e631e8ae8a93b121ca4883df001a49b43ac8625293a0e2433894af8e8e52bc0d554b78d0a2b8aa58c67915960f9ca5854b58c7a2b8aa59c307061a0d5c04154b196262bfc57a8ae9251a216aa57c1ad160e2bd4587949b8dd24a5a77bc987131a2f7c5bd885b1ded524601d800d0d4e52aca4d94910ef61c6c3b7877d03fe16cc0d584af0712155c31254918b66003435394ab293600ec2438759096a0f7c259855d0c4a527427f87750f020e24a4881ff035606b4a56cb1115fe2bd45658ae90dce18f470d54aba942149c9ff54a18c4a0e14427549b8b66526c38d86a7007600e4a508c5129561dfc0ff81ab071218942c68868a9571c6c206800d00120f9c3ac84af0f1200ac2ab855d24da18941c48385014606ac0ef821f04420c1c04394ab0dc2057c53b8b11161e2c8440a8a091156515455254ab8bfa035453b94a929562c04a018b08a95750bc40a89fd168e0b6418e54a18e361a9c206803b07ce1d64431888f293e13fc27e87710efe12a436e81ff02be06ac1c18251005e048c0c0830d14ee52845548b1516062984a53c34105b22d2aa50cb0f1e52205c5038a0911c222aca2a8a99146201a4901549f8e36003425785570aba18942ca838909ae1d240d5549b8d4e527c1c2949b0c49527e353840d00720f9c3ac949f18a21e143c1850309fa16cc27f86db2942003400484b507be00ac936818b010e028c0688a7729522c4477794a6a95324cc4ff88151d92290aa53cc15294b2cf441a8a99294718f454e54a1838a0f7c3128389060e087c0d5549f8d4e0034431949b293b16cc25a84b30aba13bc2ca549b8b660f7aa4cc527001a525e2d984b50ef64ffc4445495879600baa49c6a1029a1b72a48c2bd17261b7436d814d10c600f4338853524d9523e27d948d8aba12baa45c27916ad4e5e9349396a9130ae420e405582a2015405154878986138c4b888ec87c700ac01683e2a90b03644988020a90706e419e820e93931d6c4e492e6a9030fec1fe8b36a8ff074c1a8830ea8fb0d1c620547b83d21fa439e5479932a355aa3bc02f1742109aa3ac1c526f951ce00d85f701b151c617488aca8df1fdc438546d80b60362a35c74d0eae1dcc0fd54698ee6519e0e38b9ea8cb073c187546382d605b48d4436f8ee61d3a06fc0df06dd51861ef850aa8bf2ba43168ada9237246c1bd545d91ca0392a2dcbcf10960f5460f53df8ef24f7aa2cc6a322a5515e167822ea7bf20049ef50c180d229fc8608aa8a8ab0eac21a4b938b26056c5c9421384de0b241095453920222eaa28c53727614e069c0838a982704940c349518736321c6098950a89f04ac04151bf89ca46fc274544d846e08d414282d4a8971ff443854498056048c2d586dca88f00a40ec4c3f982a39da058c34f0026207461f80b0a88b0a1416954438b061352a20c1cd061550fe60b890ea87b200c01e51bd86160c244fc90b3174144ee010913aa33b075493287248daf008406a80cf0dae17f28c0c2ad05a53a3e2b388811d1e1194093802f22e70a0c1c54e8f8ace0a24017922d05560b4a627c35f08c2118c1688e8e885b1fb48c04429a2e62052213c0790611108e342863d085220e4211881913fa281c5ef89b7084e314a211c685084610b46278c52885318f43428a15141e286461c8bdf136e206462984290d7d41263198612920b18a4677420587560a5c21982f5235a08140f88905037d1cd61fa87350de246f2139c3ab12a62854511919d086a2cf4675827324820444824543b926a23443788dd0a8731edc4dd8f40a86f16e4a1ac5bb001d50ce64a8c970bf61e1aa18c3c91d654a663309298a85f0cec19a8a30a19b1b9486686daa85b307c38b81290bb550ae42488470cd243d28dec3ab06520b6442c8a23144228a44948935182a22ac18e831f19d62cf48d682f7238a04542a991bca8530a04131542798c60a342b387dea84b1dd48e75423838e1c8a6f5c7e71bd634caa10c88106e5507e3e7876f1e7a1d3c9d081a90f6d50760e283069ef71d3c7bd8752a83707343925419803a1422a0bc259007950563309212a82707241eb830ca82306a4131803b1e0e503e3ab874f0ee21352a06c80310d53c26a0683d707b23c22a06c30d2812174c60f884ea8170e440a980fea81301fc186540787160e4420a80fea80b0efc1de802ea8070b644f854018ee232f22e8c725095a17449ffcb5b109d4ff642588470796307a9fdc51916ad3c260178c1f1e114fe65cc87b116ba0a3c2ad87e29b370c1c6cd830ca7ef2004438858f0ead42f635190bca7eb1a3c6f953f390b230c4671529b84f24a6a137c27504dd078e19882e303c644fa9f8c91f1cb14fbe07f802f02a60f249f6c25107154fae9f58a570ec62bc29f5c75b0ed2)) (q (ReplayFast.packedGroup 6 0x56465318a7d2052291aac7caef15a229f4555911d148d5636329802e870716e41c1516ba2d62e840418353060d562e37782db201d5626095812d0619557601c955c870716cc1c15579812628baaafcba128fd0e0eaaf871b07061d64abc55879bc62a0aac2c44708921b8aac1c1ab001d56065418ad11dea29aaabfcb112afb20544ff8c152af729dc6dd8a8eaaf3158c82f95778c4e121cabad571161d55ce43b8ccc915322a42e155719bc62b2a9c7c87d271d55be4ff8beb0b931724565556d9a022912ab5c677161e04ac0968b11102a27fc5f58c1510720c342e1956994ee0e845414bbf84a62efc01e55678ffa00f2ab2c3a10736299aab1cf291dbe2a9a827ca9316062c548278a60aac3528441a8a1513821c3457a555f8b66555c1c1555d8076107aaadc9c516f62fdc50288150b862b32aacc2e11c51555e2dc8cd0aaab27fc60a88351621554e250800eaaa349a418651a194ba2a948d08a76aa9f1dd4406554baa82552c257554d867628eaaa5c02d276155266c391e6a993532458c51c5a38a0812aa3cb172a4e205aaa2cb0b160637ec5304fad9f5a20e2aa1d52d162549c65459271149555062ab847d095d54fe5498b1914c2082453d553d902a54ee5488b171dea29e2a9cd00f0b8554de58b8b0915762c048f384c31b0e3512a9acd57145d54ce1cd8aa4aa630b6c1cb837aaa5f1bbc9f1552d94ee3bd4547552ba0fa2a52a94c47d001d4e569ca8a72aa4f0cbc53e552580ee003a277c4ef2a41548e547931914ed548623d84d4aa3f2c2c3f38b02aa3b0d5c184551b8d3a00f28c1c777230554662dc800eaa2f2c7c1948aa6aa2b130c7104383870650daa75c05129d5544ea4c94e7961e20544ff89bf182a2c4477794e6aa233bbc41b44b789fa157425b550f805600b41f0549389de11ec2594e97944630e4a6d43838b660e0a403ca7715fe297455c8e9714810e0e1c1800d2926201c38d903d2a1a00f407c815b0c4a264c297825d095e1ec43b8880caa1b0ae4a85c257035540f62098f9b882a00f2403d493070600341f384870eb212d41ef84b3005600b493684ff0a0613bc81e815b007a313412b84131f36201c3c0950b18ce4b92a85c67929322c4ca79885b1446270438694a19dde2c42403c15b007a104c2048257189a19e4936800907ce1d644038c67010e06ac0d681dd044e028c06a8a7716265284a818aa714860b646ed5503a85e205aa50d49913fe27f44df8bdf0e22536442e4807a4da19e41f38759100e52745894f9b84ae19e43ac8775035606b47cd8afb161a526c58b503da4da0f9c3ac94a10c4a03e41c4803d189a0af420981ab1e0a06b481e8781162652b6a4c94ad29e7295c5788af323ce361c6fd54ad8e2226f45ef94a995fe479c58354938706540c27e850309fe121c3ac94ad0e361dc43bf84a90ef653cc4c99505007a524c0ad9505007a054c0a683e7295220343d88253005e1064a7694c52a12288c4c58c392a1641f4a6d8a90aa172e84183812f064e016c40e85c71599542677b885aa953541401e814d02ae0f9c20881ff0356094c3d6802f10d2223c42790f5072a04a453b80d129522fac4939509159a3424521550985b23ca4a6b82f7141222aca7c950900d22d2c5285509969628aaa83ca911506425c5175505857a0ad43d854ad8706540c27784ff001a121c25a83df2a0200aca79802d001200f407e82bd0c4a1ebca568f050d6254143c081dd22621062a82d505109e211c4418785038a3902a82c1ad07ce40f63ac9499100e4a5c81e4807900e2c5a81ed03d15f552b600480fd0c4a00f415e88650d3e3c1442381ad0eb252b2a81c00d096612bc38d855729e753cca80c15b02a61892a79c03d189a0ad40d554eb823a03f2a74d07d151d0e0e2d9838298db0b6c6364383870600ec01c800d090e1d64a74871b29d6149c29a858d0b16417c25784ff0a061dc43bf94f3083d327664e8814a9ff53dc56554fd81aa035c0918086a9f71bbc39e54f995ca2a2c5508a7320c228f2a7bca8f154a29dc5748241148153ce0ff94f2a9eb2b243778ac6a9e7105c0d58263050221a4224844f24ee0c1c58794f1902a27fc5f594eea78b4f1452a54ef959629dc6848a40a9d70e0c01d803929d6107aa76cbfd109d53aea74871b070600ec01c800d00121a9ca7280fd005600a425784ef09fa1dc43bf85950ffa098c9d954e9870600ec01c800d001212d41ef802b01fa539420f54e78e1a20d4a5ad4b5158953963538624a9c7288c42d54e1807600e420e54df95e62bc455994dd89863512a6dcf25102d53461a99100900f2c2457b8b01162a479c6308806a07b5264a6894d9252e40f458454d995e61f9c57854d79e522072a6ac85b1446262c61c8815159a474457554c5962e2c6456894c515dd534e40a8b00a9a3216451189c118721c44a67c81515ed35f65818ae516022b1c53984231af90e0e2d98382a99b0d64a0e54cb86b20c1a138c2d904e1527e58c868515d952463428ae49def2c4c3428ae887073bdca48800d0eb20e0c3bd876f095e527c2ab867924da443e5898aff160e3e3c3f3910ea9632c4c57f8deb160d52ae2ef8f8f9f1e2bfa9d9c1ff03550e0e77b9491001a0f9c3ac84b507be12cc016855d24da13bc3ba8781298619e434e94b11622319c42781dd070606ac0ef8b1315fe) (ReplayFast.packedGroup 6 0x3c5c4a286ef2caf355c51e5655890e1d6427f85030efe12a487a8b0f29ae27fc5f580a306ce53f4a77564f90e25794312564398c21c6c1c191cb2bae1ebc30f8870abaf58d401e541198c20a7c2d985bb109e55cc38d8383090e1d643549411001e21c4a3795d7095e1e247208b0f164e27f463b96132caa4c42b09ca411f1e3442aebc0370e36584aae4cac314de342451c429f98c21c6c1c19643006e1aa4a08946f0b6616ec4368871001e575c43e96132b91092e1bf837b053e092aae4cc610e3612bc3c495410056543c3da8625296608ec06d8b0f26d22c9c4ff891f2c9e5724549564f93fe247c9b48a8f2c4a55941bb55d7806e318438d888f2bae584e3bf84a927661eb63d682530c4a03b401755d798c21c6c24387590f1255043da86250476036c5888b0f102a27fc5f5891f2c264da4b2695d72c9d584eb09965580b6594e64e8acaaca3154c91e564f950e4744541564d94d6474453754118d5200dc01c871b0b6616ec438800f10121dc43a384af035600b4a0856438b66590ab25c3ab14fd5926b128a8ea87b1a9ca1e564782361192b22c4c32745590e630871b070658fc34f85bb10e258d4b2086250b1a00f2b20c0fd0056046c25784ff09fa1b72b1fc4872c7b1d64a63563b89861bbcb1cc2e11c4158de5638cf1155958d67839436ac6701d45d1563181e2003ab17c7ff007958aeaa09621ac1600f2a57cb111f5a2ba2630cc612b7216cc2dd8847109e12d425984b707be0e5401584ff0a06588401c80372c2252bc3d7962b111a20341e8845308b21de404380d926d241f4b16d50714c958aeb10803718c216cc1ef94af0f6a487c2dd800f035208ecadc84b50966140c427839529260e0c3ac86a91c4a2f3c31287851c820a1c06d822f064e0d5cb158a91154e290c17083e906ee2de449a8940ac572a3c1709629902a27fc48f962506ed589ea2981bcac4b0fa45525617993a04546f154af98c256e42dd85b3096e0f7c25a802b096613fcb109611001e52bc423884f0eb222341e896170ef252649b48b132c0e52fcb11d15d102952be01b802d04c600e41c184870eb21aa443894af101158862d984b5005a00ac1ef85bb18c256e4b1087af0f6a58349d8562198c216cc1ef95b90b7612d401580fd0c4a19e43ac96210d3e581ab10cc610b660f7cadc85bb096a00ac07e86250cf21d64b038c610b660f7cadc85bb096a00ac07e86250cf212cc28184ff109e211ca4986a7179e21840c58e412c3e2c3cb108083060249dab10c759102a27fc4fe8c770bc2022c068953529320b0ab0fc03d1e0a003ab0ec09721ed40de81b88169bb758745488b17154e290c1708ddaac3b58744fe9502ac3b2f7c63b95351fe60faa027c04f001d586e1f48a98ac330b841bf5617908e213cabec88d07a253a2630c383090e31842d985bb19a212d425984b707be00ac01684ff0a061ebc3da960b27625834abe96118d4257d2abec039243e08ec2dd85b30eb258443c2880d161e1aa44368625111e036c0a481512afa021c041835101ad55f640a89ff17d60344b0993692bf220544ff8c152af655f4a5a8f450dce585631e8ae4ac270d4418556118fca16cc3ac87f7298a583c5488b1529ab52fc1ff94d4ac1f20544fe8bdf1dee215ab06c0fd282e164c312560b8f5e0adc3da5609967e2a22b03cb0f2c062052b02d077151d580e4fe8bdf162658067768a8eabff3bb454555fd963e205a127c24f2bfa003a78ec7ff1e3957f60f981aaabf729dc19782f6abf32b3c53d8d09148955f640a89ff123e26fcabe94b50e1a2a3c419837eabef00dc40654cf8dce2bfa712d46f1d9e2fcc3548861207238943d84c61890e1d64a5085b30b76334425a84b3096e0f7ca49802b09fe31843bc949929ce57d433c869f299d57d631286dd029203f2630c5bb0b661d643c295f50cf257cc34f86a10d3a00f4a1b8f0516261f9442b8a231872205463055f3a94257caafad4a10c4a03f40a486dd2be72c3caba881513fe26fc58894b51de22c1aaf8c1cf060d57be44486e10292061aaf6c2cf08c157aea8b8a76abd34c3c53755e787fe2a3aa67cb132b5e215c51189c118721c34a6755e58b1a264aaf1cef71bdd546e350951aabc30c2c186950f08a61144372427b84f62a3aaefca95162e2aac40a82e107d227fcaeec91f06ed576e1fa8a7eabb32a5458c8a7d2baf0e841bf55d5a82e1ec2ae9c2530f6957460f589c8ab9f53ac18655cd9606572e6788abcab930dfc1c0956507d22aa29b4c2d926d1571e57395bb18a531865488af716122c543dd8eed18c23bc2ae2c3ff152544d606c89fb22692d265498b15148a0b841ff88151e222d245bc55c389fe13f436d4fa995262c0c7d48b0aab830b841ff8e59167e45f48168c31074a3a945ab55bf95120fbc54f55bd8fce3772addca8d07de2a8aadcc65719a1413e5498b1514c22aa419c83e9209d56de57b8ac5296a378aadacac926762b9aad9c3e9153d4d769ae8a6eab632bfc55c8da1160d56be57f87e7160d56b61aa8308ab571a742ca55a9856a0abc14855a7865e29c2ad2c2550f69568e60a8b112b4329dc6758aa4ab3f29ec7648a449d971a9c3fe8ecaab3b0944007559baa0a09543d887b50a6a2032accc157007955de3ac9576ab2f1ed4129800e9833306440a559586722d2aac9c8811999))) (q (q (ReplayFast.packedGroup 6 0x334c3bf956f161e1944a7486510cae158c313848717562e8c446556f98c203dc1ea865719a61dfc3b8871b090e1d64587957316be195c31393f12b0e2054ab78f2926d2378c5638a512c362d2aab7c3d7061a016c4ff89fd17d62d1c2e58ac71c762942ab5cc15053d0f5607b83d518c21dc42d98cd2a87b223c436886b0d5250f2a83c90f142a24d471d5373a6e6243aa75c64d16212e8e5d1805b2ade20529f8cde315310f561ea8b0e9c7707ac71d464d907255945328ceb14fd0f5607b8c6107aa193425585d90ac61d643c4862727e2557cabf53f18c4e20544ff8c1527e152feab2964b14c94fc614f8b108c9b158c313871b090e1d64ab543d581ee1d64587864d0c4e121cab8429f951e243c55240f798c20a7c07b8847109e0f543b9957d18c20f543b9829f01ee211c42795e31106577c1ca87592a822c3c5478b13102a27f45ef8aa520ee19e431280db102a4fc44ff43d587aa2c3a89dc7592a950f5614f83d50eb253aa1eacb0f2c823b3c6308773053e03dc423884f2bc60e543ac94bf111a53b41e883d307aa114c2ab84ad276258ac83e800926d22efc53280872276541aa5fc84f072a211c44194bf2bbf12b4af054bf9d9e5504b1587af0f6a1a843f2823b0c4a036ca5f95deac83318414f80f7109e578cb2d56198cf23fcaaf1c77f0952578687a95429f5355146c38fa8ab7b024c78655bb95ca2a1cade8a9cab6b2a041f78a9681fb18942dd80fcaa7b54f4a69881516122aec3f386ef1be554f64ff89fd17d62f7c42b95370fce2c0c56391d115c954de5858ae723a22b224a1d5b5161509ee42d95bb0fce560207bc0f712860a7c13d8c60a9d7552c58954c7967e576c42c427b8b6609ea8dec32f14ed09eeaf187592a6e121c3ac8b0f298e1d6458991bd0cf209ea8dec71b2bc62c4c257855d2a8254f431294eb2c820024a9695e1237a0d4c301553dabc61c6c3ac953d2a6f1dcca9b553d8b6612bc2ae950f161e54f458988892c865864a9656438cf220545f08ef2ac331b6c37086030182033418555e3961e1dc43bf8b132b5e1d6440a8a0513fa273caeccbdf167e49c2ae0ca93150e18f4541558195160fbc55040f792860a7c63083830b6603daa9bcb132a6e552ead794bf902a27f48e3cbdf26bd2efe0ac8bbe969352fc58b40f78072264c01b871b090e1d645a487730efe12bc016855d04c6552ca6386a102fa471c31280db01ee054400787590356180c10f821b0442033c22f805b072a2c4cac0953795220ffca9b5581902a32744ff93f115052efe0a88624969300e44c9871b090e2efc257855d2b0257643ac8b13110e00dc01682d3161e20544ff89fd182a247c5ef8b471692189433c814f10b63bb423295c5150e0e547d64b49910e00dc01682d30a7e036c0a4846508ce0e541f1832706a62d247d695c0abb31d6435091c71fca189406d81510c062c3c40a89ff123e2c4ca9683530dae0c1c02d8395193a396454155818eb2552e444950f1fca54f65878b211dee59625dfc4870eb213fc27e8771177e471ca64cb0f102a53144fe95af239b2f7c6a18ae8977f13f401c8993090e1d644448fe52991250e14f8c6107061d644a18bbf0ee21dcc76785b3239953563fd803ca39b121caa084af2a9658ac3d787b52ba615743f2915904764734a6a888708ca053c0a48624a9ab471c350817d0c06189422f80db06a64da4a9e89ff13fa247c5ef95d926bf2cfc54751cd91123f94a628b0f1642205c4ff89fd17d62f7c64c94109fcb1a8431281490dc12efe14f965b12860a7c630871b07061dfc254935f2b02221c7f285bb286a535401d8535239a2efc3d787b52c1a189416996469fcb00e401b880d197211940ba802f1fca50d2ac0d35f09fa13fc8e38c6109561c6c2dd943529aa14d434e96410c494d7e63084ab0efe0a7c243875926be5322a6ad4172c854d7e14f88892b861a8434e861f2c41473629a91cc9d171a145434c2787de2a3a4a1c29f18c20e0c3ac9581184e1dc43b98ecf12863a2c2568ba129d13a2e44384872a8212bcb1587af005a0f8c3f29159298a4d7c3128679029e215c2338a23064e0d4c4c58c391bde2d2474591d115994d7ea6288870292119c19383531692578ca6a8a9092873b3c2d98395090e5504257962b0f6a00ac2ae86a102fa471c11d86250dc2180c06d935f08a61b5c02d961915222b34170837f0b8e2fdc4a15619902a32744ff8a83123e5862613c29f184e596e2d9933aab8357045435655976e29da99dd541095e552c3d787b52c1600ac004960d00722032613d581053e318427f84fd2676471c38d85bb244a309cb2a5659903a27f45ef8ef316255606a8795810b6612baac0c29f11123184243875909561dfca6484fd09fe570c372812507c20a0430f87b4a6770e543ac84ab0efe12a45d0958120fa54eca9f8a4b150e29941a2933aacab590ca0b800eac871ec48549582a38f1a848e354c9961e20544ff8beb299220544ff8beb282227f45ef96432a120d2c1f78a4a989331248e85643903a27fc4fe8beb17be5424a0883ef15262a1c2118a82a8232a6455491d115393c5e5728c6f15610a7e630829f108e213cab9871b0706121c3ac85b30b765044b2192252c9e19e4353886109de587cb2a84af0f1239045878b2713fe27f463b9637193a016c988953505c2) (ReplayFast.packedGroup 6 0xe0c07b83e318ce16ec76584ff291e12cc257871b00564a8c5e0876f0bfa180cac390bd1112003c06686e10d3a575a066c0c1019a51025e0c0f707060f8c76584ff096616ec257802b0e364a8c63392710bfa1df45d194ad072a50dcab58bc0a4e33b2c27f84b30e3616ec93895d9904a17e471f52719d9613fc259871b090e49c299dc30d018e0c1a938c6030eb24cec3c44ecb81ee0e0c1f185bb18ce121c3ac9271096a12cc0158ecb0eea003c93695d9072a5264a508af50e1a2dec50b9511162157661c581a7174554de31e8ac8a9cf03e4354964ea87b3054a884ecba4e212d4016802b292612cc07b838307c616ec63384871d961de4aec943d110e003c93695f529ce0eec1c5825705a6118423283530311539ea5087592c1a2c3ca7388150dd227fc5f59536ac1b2bdc57c8ac514ae2a7c571834b1b7157d601c803701f2202c1c995e183521d5aa1ed2711d9603dc63395d9096a00aca49838307c616ec24387591c4a2c3ca5088152a2627fca1e92a3137e06b438a55d9a4e212cc76584b5005603dc633838307c616ecac390bd2bb2003c1dd838b0b76069c95155d99112570c34e800f2baf00f412b959c92872c245518a5b0696250aadbcd4315cd556ea898711252e556c5668b150c7a2baaa89d5b715f13b2e765927101ee319c1c183e30b76121c3ac800f24da544aacec62107253b2e07b838307c6561c93884b30a0612d4016802b292612dc2dd84870eb21e14765800f24da071433895ab2645561e07c86a10c494c8ea8581f300793b2e633869f0c4a1b7436d80f910fa21c40c38ecb2646534e0e29436a6475264a5083570fca58d498882d500b608bc0ef93230e1a26f45bd8bad140a4b9ca69532395ee32745624ecb9d965882938c0f707060f8c2dd8c670e3649c43b7877d0ef6417c711802b0aba2e8c1ca93232b0e553c5e0cb11162656bc5e093c51a86322c7d65587a95a50dcab5d3d12ad606aa9e8c38704ae593ca7293d0aad707fc0d48f070726188443854ad8b76553a991c5bb2a9e135c1ea86712b56388c99186a11782077ca859436a647388c1ea85bb0c4a0e1c5e081df2b052f063ac8b132b5e2f049919411a7922162991ca231b0a34cc57f4bc195462adc57e84c3178149c638d80f707060f8c2dd8c67295a1dc4257802b0aba4a8ca1e9561090e0f8c3b884af0b761c6c01592a3287a1d6458992710cf22c3c40a89ff13fa2fac5ef8c81282149c63b88b130b761c6c257802b2546157424387590c4a50dc07c8b0f102a27fc4fe8beb17be504427793230b2a1d240d5838724e20c32277c71b09dd558638d88890b761b6c7f2869d09df13bca9e550baa1600f2a9ed5d72c3d50f6a1e90bd8d3e42f4312939b2a5303e401e52a3877642fc95154ad81ee319c38d838307c616ec243875909621e242578d1300561574a5695292a9e2c4c77b953caa9f49b4007552991124cec86654af8f5e582c40654ad81ee0e0c2dd8c6709621e2438d84af005652cc1ca855d0eb252b4587881513fe3054a5754ad87060f8c3c4871b1a26121c3ac869f0c4a1b7407c818726774c44938c05b1f53594c58744b18e3612a4934955107160e34ace8b1a87c7155c1ef92690e360e2c1c6955101f62c6c128952881ef121c07b83e326763ea441895b9108e213c43f888124e2390425887810eea29dc83e8a89149609c454552718b663ea499d95b901ee213c1ec90f50aae0f5c423887f07c612cc3ba878116261d64a5694991dee58045118d8511a20b84938409d977e0272357c03b0d5d4b5e17092d6aa1f55ac7794fa98b663ea2a56d60b0f5e4ec43da85bb2a9e00e4b064fa99f5203dc99d84b30f0257827d4c0f7267612cc3ba87810a0613fc25a8cd107c61d64afa8487005a0f7ca56835516263ea418381d9034e1ed45479499294255641ff94f29f530e54a8794a11f5256bc41b8a15141e3614aec550f86aa582c3da85bb243e561c71f54ad805a00aca879507035a07640d387b529322c4c7d494ad2ac20ffcae055f581ee4cec25987750f0213fc25b83e3070657d427f9130abeb33441ef84b5005a00aca8782d72a0e07640d381a500121ed4b0895f50ce21a7415f803ca67716cc99d56159b1248da99dc0f70ef61dbc1f1875919a64cec5898a8f2b5e2cfc5118aff2bc736145838f8f1a892f061fa8bc0aad755ac51055e187c6550a96bc33725ad577eab88624ab0f0d5464b845924ee2efc06b557d8bf244c2ab8c679221d541e2dd8ba287c703dca8383e30ede1dd42d984b2aa0f03dc43985b3108e21242b18cd116be0a2c82f43e38b660f8aa75d5071549318633c880698870fa455043e3870603dc1ea84870eb253ac25a84b307be00ac01684ff0f02318443d8c4310da21ac1f186a922b21184232836103113186ab88c61159655f457c8b0314c229ec3738e1b8372386aabecfb90c993186ab8802d0b7631840d681d9034e1ed4a4c956115f2386c56754eb81ee0e0c38d877b29d621ec436886b0d521a9cb1a962b101153ae243838301ee1c6c82f877d0b763184abe94eb2aff170c56554eb93162854a75557d81ee0e0cab8c3d52adf2b2ca5cd4b91621452eb0a8b0298c300b40158ba32a1e21ec1aa8c4310d60c2c71f80c122b2119a5d1c30d060e0d6c04143d590f2452a07bc75918c21c6c07b83d50cae)) (q (ReplayFast.packedGroup 6 0x4dbe6ab8a30a66b0cd419c8a4ca4e30d84840ca77159655bc6b48a409f5355bc41a4e7f870e1ed26f5d5af10ad13be3ac825101ee0e2c0ef83bd161e52c458f8817140a27f461c89cf17be13bcad78859266a53ec1fa8aa289df2c1453e8b0d16324fb4a7d44b7807a12c607c83928707163c2c987568443542c0fc803c81ef09440d540cd81ee16cc2dd84ef07be553c27785b3096a033411084b30f02140c27f802b07be089c2dd80f706da121c258838310623984423882110fe37ac5df94fd096d37ae043818b01b212de57f84b72b5e3bdc42b8a23131653ba25bcafb14c609c453e4383890e16cc11084ef096612c46f58b110b76089c00794a1019a12d4016878103ba524c1ef84b701ee0e0c73f80f9071a18941ca8679162620dcad78da69cff52642d98e7f072a20dc50a898b11a20b64b264deb896216ec27785b30442089c259800f0ce212d401680cd0f020774015949307be12dc07b83832b0e56ac73f803d07ca095c44283930c42570a258c2210b6613bc25987810a0613fc25a802d0056089c07b80cd0706121ca738d1b07aa52640ee85b30b76021c3ac94a1001e12c4410887b15ea062c38680d91f522712277c5b3044216ec07b877b2a82553c11085b30e36417c01582270ef655043be85bb01ee03343ac84ef1cc2211c439881f104221fc58380872102062ca428cf315fe578c51193c923cd33ce5828a63157e2aac2158a4689df08842d9871b20be1574016802b044e1dec26b95410efa03dc0668383090e1d64a1a8cf30ce213bc5838deb210303e4aef4deb95fe2c4cab894c32a16077c77b8dea9cff0e3473d86212986542a277c5b32b0e56ac01e950b04ae077c73d8393072a0f9431088850dc206142778a6914e629d451684c30dde4dba277ce7f1592296c51f832b09dd39fe16c8e7f11da3ea65fb94ee9cff0b64a7a86ef14b228f419590e699e716cc2dd80870ef61c6c1ea94e70962207c410887b031652143bd877d15fe2ae452e8aa508562902271c3ab154912c6436886b0d4e3c1c40442278ede1dd4259422181ee16cc11083df0b76553c25882210f0a03dc27185b329260f7c25b85bb019a0e0c0078227297a19c4ac395ab264600f473f822304320afa113c487019a16ec11084b101ee138c0078785109e0f041ca85b3096a00ac04384b309fe0f7c1c1875924264f44a73818b1f5206ac0d682271d8229dca8b8bb719e53ea63c28759043e3b0453b951729e233ce5668a4309df0b6487344e3896216cc11084b30a0613fca4983df096e16ec06680f70706121c3ac878509c6003caa786712be6561cad5803d2646095c0f98223057d138e2d983df0b76553c2d984b5005a00ac24394e7286a52642d984e3264600ec353886d161e52842778cf32a2513be43e83e505aa39ec1178327102e27bc53b44e38b6606b473f955b07161a7c1f2887d0db512c62d98221096a00b4a4983df096e12cc07b80cd0ef20774271884f096213bca5e4e25a3fa00f24a1c1b9176d13beac385bb001e49c4a9e44e3844216cc06684b30ef20f7c2dd80f72a9e5302258c0cd0b6612d401684b30ef20774a4983df0b7603dc1c18e250962003a110c5bb001e250c07b85b3044213fcaa085fd2b0e12bc29f948f0e3616ec0668383090e1d640c8926d096213bc5878b07102a15ac2d98fa90d6a1f94ad584b913fa31dc2f185df02862c4c502896f13fa2f7c2168ab912fa47742714fa9902a27f45ef8acb14ee2c4c7d4885900c60b647278405115a420446353ed962621541398aa4928716ec00780f70e36088427f85b3291e55042fe958712854cd61fa8aa0928716ccaa080f724da250a110c5bb001e033411093ed0b661dc4257855d2a821dcc38d85bb01ee0e0c243875924da12c49fb95872ac213bc34e86dd02be0614a788a5f159a29e4521832b1a1201a40499334a7ef16ccb1e44b1a9ce12c473d93f72a154fb62dd800f01ee213c2d98771095e1574aa0871b0b760e0c93684b1297a561c27792718d3a18941c381ab0e921d1cad544b1a7a20e4c0d586210e8e21c2110c71b0b7612c4110800f0b66550407b926d2b0e12bc2ae894389ae1d643c493232b561f945878815140a273cad842218b6658fc2d984b1095e157426b95410e3616ec07b82212426561c3c4954f0ce256ac3d2d323001d08862dd800f09621c6c2d9954101ee49b442783c1019a16ec257802b010e0e0c24387590f1252f4a7393d103160e4c0d5862103be087c110887101b21f94587881513fe28145f589cf14ee2c1ca7d8ac71a1228f2258c5b301ee12a49ff80cd01ee0e0c3ac877f095212c42dd800f090e4fb4a628d7d0f4a49b4a6447a5890e5314289862324e20e341c98f19072a08ec1408b0f2b5e00bc40a83bf13fe250c4eb86ef0f494fb69f6861f0c4249b41c693d107254fb64368e1f111e49c431280f3005e0ef49f644b18b76003c254877f0e36033407b83830eb253cc258869d0d42575a258c4fd01ee0e0c36e86db292e11640c184b0a9e71a7c436887110fa1f94938926d0c4a03cc01782510356077c5878f29102e28144e78b0729f62bfa938d5e50c4642f612e83929ce349a47389550819b16cc0664ecb953e0fd4a794bc187765342258d3ed005d0f8e0e281f52a15033607b8383019a158c6688cd324d20e3407d84b0819b) (ReplayFast.packedGroup 6 0x32c601c86a11c4d195623b8655183e0f2c07987cd0eb22c3c6588d35295128964ed8a249a6b0f9c1c64cdf84f61a14add447796262c3c23b8df70efe2a3c66f8d34a1931c6486454db80f20c3a66fc9fd17be337cb00885505c22974aca8afea9271bc439d50cb867229726fbcdf708ee39cc3ac87892a962a3c58881d30e4a20543dc89ff182a4a94865835115494fb64938c15261e2ec45bfc7b916fd37de6fb84770eb24fb49b4881507fe29dc58889ff182a30e41d0930f0f7225029f6c477151d0c6e261831b1b9537de23b913a89cf22844c284e692832504511837910b208ec6fb51cd87420b6c1bc519d918e44163799104a0f307a483c44e789ca139c2a485a09ce71c5c06644778caa11dc3e791071ce603cc8b9d26922e539ce32a8477220e1f443e78e730efe2c3c07987b90eb2536c4fe8bdf239a467458980f311124fdc33c86251d2e1e9c3d581250fba35f41f39508a39b189caaa94da9ce72c3c07987591ce64676a0291738b7616e41c8916b84ba003a74bc6250f560e42739c7b9163e205c4ff8c151ce62c645558b3d14f939ce3dc8b1f1d2e205c4fe8bdf111203cc8b587ab0a6a16ac9fb86790b6603cc1c881250dc255bc739516b8c4a19e49fb4e978c4e39ceaaa88168f4b3054260c837162111de23b86550e321c5c3ac87a51ce613045874e739ce61f8401585bb0b664a8a739c3bb005a00a41418caf252a16cc8b544c18f7213043f0802b0ab6159c2b08b11162656bc74b867927ee37bc5108e7316413a5e58995af0c4a551440a91cd13f91306016919d07860a0c193838b07ce13023d2c4770caa1c6438b87590f12344c74b87e10ab6159c2b08b0f162619c4a4987a49d2f00b48ce83c305060c9c1c583e7161e130640e89fd17be52a458944778caa13049f687590efe1ee45898e97195e1f8429f8b110c0e2c3cad78f2529b637bc4ff9529182a275c41b8395022e1a5c1c5823b14ee0ec458387a10f3e11dc23ac4750a3d32be1de9172898332bc3c486710caa1c6426087e10ab6159c2b087a58b76189407c85b909ae16543d244c189822c3a277c88708d1130632a828327da1c6458983bd252a1d64ad7881517c60f9c27795af13fe28145f189cf080e1302aefca21182a577a9f6c6550f721d649f695df9622551e53b8b3d15494fb650a8a0f18722f7caa395af10b257f49f6554591121b6c2fb95eeaa5327fc5028c15139e20d4aa253eda7da2c5aa56cabd25932ab431e8ab09a67130c55e4655819a195469987250b7242645af8e9f079600bc29794aca1330a2cacd95df1d3d34ce58980cd0e4a34cc9648b091602195406687252cce1d644dc9099297a2d7c14581cb2cd9426652f966714f21944423888321322a9a964c0cd0e4a34cc32a80cd0e4a599cad786710eb21e244dc966f039606945af8847297a213c44183cb1e520b5c01788170b5227f42b48bdf0a4e4b24a94566f8e4a599c4dc81d7051659b694a9518acd7102c204803ca1334264b34c1eb1bf60b645c2913eaa530e4c15f9528accf319c0ea8b5eaccb187ca5746558caa16e42dd954f0a6a188ca1b825d217a1ec4a82880cacc749b412e81ab0a6a1ec415d880c8cab19545895661991a216232ac655019a597e39295e5839a50daa08c81513fa2f7caf246558caa56dc699c1c7286d130655c8aff160e003c3778d331a8a11ac8e084c1170542ce5ef94108cab1d6432a8679296119563ac8e97019a195407c872513720e4a74bd5af1d2e2c3a32ad5b70eb2597c4dc838b0726047cb20802f0b662c3c1ca81d7034a26e43c486710caa00f415f845708aa35f45888759102a27fc60a956f107135f6ac6965c8cab03343ac85a30a4e35f432a90b2acbf26e4ad7828b161e3a5c1c555b7819a1c92a61c3bd1cf603da6bed5af0b46149c2b494c32b1a12e46be8815140a27f44e78bdf1a8a56dab2ec6e10a0a1b7a74bc3e71d2e2162b2dc35328ed19de9168676ab1b193cac656598762421ab27c3b1107124860ea95508597230c49082caac9b1f9c6f845318a6200f29b0c02d26c1591e1c68391056a0982b21c3ad0f863b12a53cb0314c22c5455494a714f5590614583e4ac7f0d544fc4dcf8dd22bd238dd4a11b9d033606685630b661c6c2dc84b4ac570ffc86d5577951a2a545458d0b14fd1c6e38d85b3019a158cb159576ac7b186c86c5577819a16ccabb562b8b72417ab10cef7100d58369348ba289c7138c53b55f583d62942af9c9292651579677b8deaabc71b9c63755dfab4a187486c55d785021ed2ae7cb851c7552c652e8aff03d652c2ae1ca5d16222bd45478a77148206e41a18c58ab6750141c74e1b94ba2b2c57a8e1b14ed17966d084c30bc933264408cc8aae31194410845eaad72a045278ab51c762a5a126c3c9049903362dc80ccaab7556c53d5517a932545aab0c5931015556e55e8acf14c22be45768cc7148954dea9b8ae6a9e753cc50a553d9596358c52054f187760d54a7855179382361438694deaa274fdc58954f393822bd4a798ef114e953ce7788fcf14b553c61c582ab08c153be55b8a5b14ea2b248ff8a3ea9cf0b644c154c9a44a573aa62d5b31511530631e937284f709ec42b549794d606e452854938cf220544fe8bdf27ef4f2442d4caf8cf21d645878caf144637ac58953ed87ea2a9a9e8cc81153d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1044354886e88ef11dc58946c380c62d3223bc47715ea1b0c587528f8dce17144c3898d115a2dec16f8cdf8dce337a7fdcb430cba36465ae884a99bf2e9c5a6870c8d872bfc3ac8cdf0d86364453b4f53866a0fcc6e84d918dce29041a3954a9a6b22344234d0b84aa4a52616c65b16b62122361cb0f15fe11dc3c2878328ae30b46858cdf0eb250443618bfd1ea6196c29780cd0ad2168ca5746c39a161d64b078d0b15d229dc37384db0eb21fbc3f886c30be220545658ef713fe27f494789bf17d631dc79d9011109e1ee45a18d4f0cb2040c0dd8b4d112e025459b46c38fe21fbc6858ae914ee1b9c1ae801b09b61d64361884f0f722d0c081817f01b2016c03d8acb102a353c4ff89fd140e06ec4df8beb17be26dc7fd86590d161264b3746c389b61d643138657159620544ff89fd140e2fac63b89b70d86022c80846c381aa035c02d815f0b961afc36184990d16399a685c35d0036194444181850bee59743509276985b2c3c6168cdf0eb22bfc5528a77160e0d046854c2d961e30b469a8cdf28ae11dc3c1875915fe2a9453b86e70682205c4ff89fd187226fc5ef8d912c3222344238b5d2b8d58662fb967510822d0c5ae8181151e586436f5675954a5b3c5ad8941151d30b669a9457185a22344254c2d9a6a337ca2b88310eb2181c57f8aa514ee1b9c1a0881713fe27f44df8beb124e247c5ef966d0206213c3dc870f0cb206ecb3a8a8f07de0e5c6ee8ff3186230b47e556758302040c35a860701e604bc02d807b1596126432585c4acdb2d0c4274d3599be515c3ac8b5f1a6a0f24ae3caff14ee2a3c373881525c30b6c8ae4d35a8ae1944446865d1f9125061f7839705b6250266fcb0f28ae337c1e884770f0a0d443ac8d35109e1ee4970881513fe26fc6edcba715fd34d61a883d12be22d7a66fd45708ee1e143ac8ddb111a4ea4ad7967527520d5c69a884b078e20544fe8bdf19be571a69ac65b16be073c40a926b1a69376ea2b84770f061e143ac966d2cea11dc3c2878328ae59b432896d12da6534c3ac8ddb0cf25b662dc802b2d020f64183830d043e01d408e96d7801e18943d581aaada71944015968107b200a40799495272e3a5c15a951aacdb1d64b6996d12cd95b56293852b09b15b463288b43019a5b4442756d38bee0d5c03c81811d815b46328925121ea2104b67c5a925415b36427951d2d9701e45a156c987ce49cab3acaff154a2904583834d1a154ea69d49250acdb2bfc5528b07066a342aa2bd457162557f660a8837258e25141d688bb032e24040de545788ee2bd457f95fd162126a60f994568c97009c4d4864aabfb16cc58787592bfa20544ff89fd17be31dc42d86e70bc259b41888944abfb2c3c3ac881515962c3c3ac89ff140a27f45f58c1522f2273c5ef82a32bfa59d2b53c32f1a1959d64fe8bdf13fe305437388592d4e59d2afec6e70fde5a9cafe56c786762902b62c25d03555b0e091812506115b0632785a90db55afe6ca8cf0a8e3340ca388892ad7b07640d39690acf7340c44b88c312ff25fc0b2967a97cf1c445f393269fb7056c7ed56bb85b21b9c80e8dfaad730ad41c656b785b622b2b5ac9c31b315ace49d8322ad631b240c29418ad5f50142048464ad5b0024041547da8fa01a4649cc9313fd244e1a881cf045d0a76489829c9a6b27f45ef8d34ad3b22c4b4e56ab950e0b6c53756a98d0a2ac2b53c7c71a9e09d441b56a5944631ec6785677a80a59dab51ca7507422a32844c7c721110056458897f002a46fab50d0c51a0551460069450ad3f0714a59569d802a13a2b4dc35d030a11a2b4cca8b121e2a82b4bca81121e2a5ab4ac0f32b1a3a5c09286e0ad2714bc9365691a72e14bc3da5397a72e00bab47c6192b49145e1a48516ad1b0b64468568ba4da39942979404a3af0fdc8eb4d53804e225c4c28d52ad131fbc264873a9aa72cdc2cf8d52ad0f3c3c3e39686ab771f14add968796663492b42c9331c754a3e40a8a07136e28144e789ff17d6189c6f186bb0a924a3c3f7856f0e754a3e3138b5f0b8a1afc35d8265251d5a0e35f86bb0272230c4be859f093215343865495acee50c4a4a5681a1ea213ab3fcc691ee6216a7e2c8c31f8a1b02848c647212159f69349677871a0e2c0799676a5e31f1c978567b8b3e1b0a0f4c1e90fe24b9ab3cc5530e1959de12a802ea5ab282445589ff182a0ebc96a8838a2f330544df87c522f21962b3ac6e713fe26fcadd89fd17be28144e782a3182a2fac42a873b0af657f2b39c7f11d854a86297856885930b2495056718aa220d2962c3b3258959be0138897130a2cdc2cf81390d8136463ac84871b2203327f0c89707723f8459b494984fe2522b36c5e1062e4f8a8ebd2c723ad57f634c8b37112e57be323914d107156ee24c87c50e1945a62bb91689a17205c4fe8bdf1a1555de0a495558236061aaa5c9ef102d54a60dc9292a6af0d2c1a68a2a88ef11dc5894df7aa96555232ac48926ad11de5878e7308ee37dc3e68725035a19543ac952903a6071c0e893b116be14bca768a77154a0d0440b89ff124e341c54755299ce611dc6fb87cd0e4a1954a94952d07a255560ea8b5f1d3d54a63e695292a5a552e14587cd039a43d429793b0aa8b2d7c4274df79bee2c3aa94c84f202a1944446513b864e536c7884df78caa44ea69acb3f2aed) (ReplayFast.packedGroup 6 0x283248dc63d26c91e0e170839b254a0fa448d417582ea1e0ca6b8e73169635f4a1b95c716be5b9482781cd2c6a2022ae3c7d903961c925a5c5b302ea11dc3c1922529ae39cc43496e52dd65bec3c4965f183e1c643eb88412b8e0c343128e2700f24d542c48b4aadf721a4b7588712ae6074cb7887250fae2104ae38e26add72d7c41f81d50e495b963c18759283320544fe8a8f15fe2c1ca0c8a76adb3163429d55c7909e307c38c95c6ad572a3c57f9679954a38ec52e562995fa2a8c71d8a5aab8f0474186559796f228faa28c073001d489643a865122a635f42dd8d4b10da4894a288d1ea9af1e0c3ac905ca8a3163431253f1866a2a8a899d1331481417640a89ff29325c023c1c1750f061e143e684771ce61c946fb89b90f6a55cc79481ad0eb2186474f94d7072a27fc49393690f5b0bd453b478382ea1e0c73987cd2e4a1c94a2897288f0705d423b87830f5a21d4328965d22a61ff43ff96eb0c4a27263d392128f5b05d423b935108ee41743ff87fd02ea1d642dc85b30b7620544ff8a05139e565c3d689c9001e0714b6c8b4329665a041ca852f0c4a1ed406d823b2c52203c16149c98fca2a245458375007a003c973873b026206440f791c121ed1eb63ac847702ea41743fe87ff0b66565c40a89ff0b7616e4b3c8b1f007a003c3d6884f2dca2d0a3d6c19126d2205450488ab13fe247c49387e50f1a181c1ca8e410f5a2514ae383792dc6433c1bd826927e240dc0d6810b008606ac5d981df153e2724550567995120dd47168a64ab2f16ec2dc8b5f0c321f54acb4b5196a2003a9f8c2f5206e0654021810717662a7c54c8b4d27e12ece2198435052a04cc5d9505d82ea11dc82e935190ee402282ec47702ea16cc3ac85b90b7621a443896d720ba4d445a1800f038a5b629a8d6810a5e1eba82ed6d7102a27fc48f83e726d22c7caee905d0f722d0c42093511549417642787b1072a4172a38c54f2cf14d460818815141222ac4ff8beb137e27f49a8880f05ce0b6cb558a7114d61c3c3868f3b04de1244a385351923e25149a896e394e21b9c53956e186822a929a8c397086a40dc0af805b025e036c311935106ed5b5e5af86191375571eaee83e9298a571c55055dd95122a2cae3c6e727c5560e3dc8cdea7db2a941cb8a76a09f16ec2c694370c4a0734a64417582ea4fb26bec039006e202210fc87d249505d623b904f0ffe05d4b83821f0f125774739803d0b7216ec00793b30e4a07346be53b3a20e1e9c32995829afb16e42dd800f0ffe1d6439281ad243e072c3da958d0a5e188c01781771afa21f479494d707ba27fc097892700b64da417c8a76a09f11dc0ba9707043e4eccae3886910fa413a9d9ce73006e5b8438c91070ca603b42dc86250b761eac9d9800eab8f11dc0ba9707043e1e24aee8e730eb221a4438887d2dc65c4c62687b90e32194c2dc95c70b765324b6b55c7ab8e535aaeec7fd0a6a5c54ac696fa9da71ff4769421f88ee05d4b838e732e4a56342dc95dd0b76087c3ff803d001e071c39291072dcb1e9cac1c0ed0c49087e2dd847702ea5c1c73997252b1a16e4aee87592e3221c41f396e30e3220544fe8b472b06540400787ab0356077c10f90c926d22c7c18e5583989a105c15a9582abbb39cc3ac803900761ff429a96e10b7621a43db862510e21ee438c887d0476036c1f394c92dca2a4c40a8a7b15520b6c4ff83972bb95b96ae38814a8331bbcb5b417582ea4fb63ac972296971804a0c4175ae3e1f940ba8b032e0e5cac3bf8a610eb2205450289cf03ca27f45a384770ffa1ffc01e813115260b8419c81eb16960c843a083fb2c3905d62d997072e561dfcb8f84770ffe1ff47398759102a27fc60a803d2e4e1c9490f944516a21ed429785bb0c32188c00781cb039a00bc79281752b824fb4b7241758c9a20e42088175072a057422f812f016e027ab95d7072e3e2c4473984770ffa1ffc3c485b90eb220544ff8c15007a5c9c3929729838e50d2b93c7b9220e1e9c41a80ed0c4e1892b92c1d11fad5c7e58887592e3e5c8e54796e910295c7e23b85b30eb220544ff971f2e3211dcb90c88f10d15c7e29a87b70f5e08ec3dc971f07ce21c2b8fc91f182a20d431395c10c4a0b8406d8380ae3b1ee4b8dcacb1a4a2ba2b8cd38b10e15c5e0e6800eadd32bfcb748b06ae2b14d44dd5713a20e5b8ab88c11b01f95c3e29a8a0ca75f0b849d7570d829a055c06b5533aa662a3ab85c6e705855c2604c96a6ae0f1d64b82c81513fe2bfcb8097038dce2bd2b80c2c3151d2dbe2978b6eadff0b4422f56fd882200f2b7dc5a700721654a7280fd09ee046c36e56f993fe3054b7bca8f254a2a9269fcd3f15255bd6b788870ade700ac2b380fcade300ec01c8416addf2b3c67b8a7aaddb38ec5c293a2a2972b1c8a59698add7052401e56e98dde4e2295ac14325695b9e54195f51e3d5b96535863d14dd5b8ea8296e18f62487c39250318736305448f92a506f21ee481855fd8a9e09d408b91612bfa1922b6fc09921ed5b46b688ab2adbb1cfc18c88acadb754dc58556cf953e2b8cb678a3aada72aa457696cf14895b466788af0ad9f05b490156978d3e194c0c186e0aceb0d74233566f8826586678c800eab8f27fc60a95c72c1f559441b55c793fe30545328b3d14fd552e12a87b0a8af2af4a569696a823)) (q (ReplayFast.packedGroup 6 0x3854439886d057a1f943ac95570f02032cb04841702a65d8c3138aff15722b2c57a84972bc6363c2e140cb82ea555c2d087812ebe070c439886d1c2a1f943ac8cc906be40249b4882b2932347c2ff858d29d6189c5af884505a20a3423480cb045e077c6038ac715e22ad4bb3c4972a715d96aae8afeaaaf5d7caab8fbaaec721cc70a88470f4e18927ddca5d151e2bfc57a8a77154a3eecb3c55578f0e16840e1817510e621b470a8cc919aa3fbc80484111a3e16342c394eb16be21141449763104a0d8400e95570a115d8e41584690bf60622bb0c82b019e17fabafc1c302ea168443993a926925822a75c87310da211c72b94eaae87196c5af90f5051a21222d0c17503861684ba1887f0ca2352cb7588470f9a307cba9c11f024a389c31285810dc15d0e0e181750b42597e3be95430ef639cc3ac97430f9a597ab2ed0152dd643d27dcc079183d16860ba81c31f72168443f86511a96211c147974b1c820f6c3ef811f024a189437085352cba16aaba5cd4b0ca23fbc5fe8b8d0ac23f9407e54f795964f24a7b45a19f724da40ba85a10f022bfc57a86e72e8916862d08afeae933e2c83157459dee5cf67c78e209f7305d40e18759151e2bfc57a85a10dce1e047dc8ab8ab9f21fc3288d4b108e43d42ad85611fca5bca7dcc2e116260b0c4ca8fb919e256bc77b887f275153aea8080fc8b431d642d09748a6933324440835507a2318c5af8655851a0c1a2d0c17503864e9c547973f15e9070e57f85b302ea070c2d0877d0caa21e443487e50eb24d24ba24bb997722a029a4c1750ef621e443487e50efa573a32acb1102ea070c2d0877d29d619524d6c9ad246d16862d0817503861df4aa15341910a17e40c28361278600e493b501d8dde3ee680e8c6e838716cc2d081c31f722bd40ba87810eb21b9c547973d26913ee65888af5038605d42d087592ea62b2cba58fb90fca4d02ba9c1c302ea16843ac887b2ea621a2baecc1510754d263738a8f14ba29dc55282db26915d4e3f2974b8dce2a3c55c8a772bc60b6c80e51dd951e2974ab78a77154a06e419e8c58838705d4ba9878103864772b99cacb290f125c55c4c7595ea2b2c55c8f8f18e947762d081752e662c4435a93690eb247743ac8acb15ea2ae43738497168a521c0c28597225147765478b1315962bd455c8a770dce125c16d8f6b1c525d74a438a210f8e1534323909d23b9070e0ba862703865284ba587812abb2b2c57a8ce71571070e31385a102ea5d4caae835f2ea65d842d081c302e957de15c8200aabb2bd4373975e9da31b9c5a2424f807257da0e1d58d0c4e16ec2dc8b4b0c32003c3f281c32ba6093c3dc8289051e2034aae976316224da43269365141e1b9c5ef8ed0aec72214230576182ea1e04b99575f96225d76547864d142a29dc16d88d0addf5bbc522575b8ace1f8ab99d73316255d661d09754aeaf2b444c78a46aeab2b2c4c78a40aea7550c2d0c5b30b415d461aa9608ae9b07549df8724ac1321b443496f11a3d52161aa8e009da3582457d45a1962252140ba85a11ce65d3432a83d510f221a468f8d7d0b0e1634b7897192d2e0d548988ba1005e03f40ea86d11da21c9232ac1750efa1dec3ac975110f61952ba8c1750efa1d6443487e52e895d36a4281750b4239ccba683d510f221a43ff87fd0b725d4420b93b30e4a16ecb8b5751843e00f2ba7c4c303d65acaae7c1750eb22a3c52e8f8f2e6e07ac3a095cf15495d36a4281750b421df4a75ca8f14ba55bcb9b94ea8cab2a3c5838acb14ba2ae4ab78f8f15d21bbc14f8a15131631ec6c288d123a233c45e3873f05d21952a42d48502ea16843be974b8eb25d2658995af2e8b2a3c58386ef21bd5d0e77b910ea90b05d42d0877d0ef639ccb2f91072e865214ba28cf306aa4322ba2c1750ef639ccb2f9107290a1df4ba24bb9949628bc26181eb1a222ee43a0574786aa4caaba2ca8f14ba3e3c52081eb07fe5acaa42c35b0bf201e40c09484ae87168458981750ef65cd65478ab915d20ffcb935377892e2afa2d0cb1115ea5cd40ba86e72e861e041ac85a1174a2d165478f8f148235cc68845a182ea5d0c3c086e72e6a1ad43ac8a8f16262b2c55c8f8f092e406416182e1132a272c5108e29290e578c9bb87c50b421fc45a25559892e5562ba1c1752e6a1e1cb9c8a8f2e7f1b9cb4257398bea44c2b9acb11151e2bd40ba97350f025ce4a508acb157255bc673573582ea5cd4589973929321d64b9f9684ae832b2c6a08ae8ae7f5264b9ec87b10d21f9486fca5d0586437ab9cd73502ea5ce43c08b1315ea5cdcb9dcacb1f732ae4ab784971f720a7ab9cca8f15ea5cd40ba86e716265cdcb42ca5d05865a14552573790f621b4b7d8868ae6b5c94547573395ea214c56594b915723bdc625572595ea214c5658ae91dee5c9289ac07d06b617cc89a56b39a22024c19b96b313395cc64e593a2ae5f194c0434c5d892e0c24183805b035a3172b96c1a5001d5cae54b92c92d524dcab93c4c318fd5c969468eecae470ffc5415395a72a29f23f3cab70fce2afab8fcac90fce2b42b8cc0390056193c29380fcae0f1f3442356fb8ffe1ff4b7e56eb8fae196c42354119afa5042b72c32b14f1535e49a8b78a1bb2d7c30c87d52ba5413e1f4824082eb05d458746c380d61b0a5b7c09700c643725a5c61916de) (ReplayFast.packedGroup 6 0xd8cbc8579795d22a3c5528ab907de5c9abc7d78f15fd5e56a4c8944af1f333458995af2f1d5e4e2dc8b9eaf2317ec416578f951e2c1c9af86ef1ebd478e25c91e2aec73334589575994465d5e63d975594823bdc6ab5753872a253aba8ca991a5228d24a7cae9154a290477b894eae97156c3ef56fb951e2a941f794fead671944ae78d4b108e0a3cba58e412ea60f6ab04d75714f9418657a8a7714822ae46638a5c999b282c0658873105233349d49750999b282c065887310520c9c70a886d057a33349d3841702a65d8c313865b0cba3f245a1839521e641841b18fbaa0c34da4baa8a7699ab418461d8ec8999b282c0658873104e20a44368e15244a582468f8ccd06be0d8466a843d0b0e00742ff884b0a1616e4adc55f5970a37ea693cab90eca29725a2cd6503a608e411a82cf0401282e0658d27168a282c933c8851819439e2ad871e9a2b2b1c5688a352e462ab452895f509865aca505cb111a2a032cbc78a0a9acb07349334d158196349c5a283552e762c4a667cdbb18ae33da5a2cd271416439c5a28b10977357e42a7864a968b2ee46678a8f14ee032c7688acb26d20e846b283a11da222145a28a47090e01a419680930e3e401468a91070c4e2afc0c185f50dbd333e5478bb901963b446678b1314ee032c768936907423596bc98a40999f5e445684bb981963b4444283d5043e21a441388291836103c22385f5064e333cb7d87e517724da468f8a770b0e3594bac4bb997722a2abc9c3ff16cb01a41968b64af234da45638a6b2e462b2451a8ec913e224ca873cb111416439c0658b132f1f2b2cbc6cae92f0b18f434292ad2c014e1e2fd9386a1cf349c50580cb10f621b443488271052306c66a840f06c217fcb7d8361003a4da44048a770b0e142c24390e707422a3a873c361064e2b2c8738a40968b2b4453e8b45148d2fa66948e3b148a29842fc8be8aefb10ac5304d279a4e2c42bbbc5f92f19349e5478aa50196282cbc28d272efa5d3cbb88b1315fe0ffcbc797771bba288c49a9678af1f203cb4257778fca40c4bbb577186b24f2aba7caff162656bc6ee937f14461ee417090d52c513e265508a31152e5d3c5264d6180d2262c4948d091f120bf2693d7912f0a282c9b48d611a4e2a2c53f8a9514ca0fd49114d27954a032cbb88d26af1306b49934d27aaca4da45638a73160a5dbcac08ef5065228f469382730bf20d8c0458929264e0bdc0d6805b0e42034c0c09106aee329dc9b48b1307de488e1948273126a234439a92369ac34da4bc88d61151629fc54a8a65151a0fd419492229ac32a94bc895432f0a032cbb897892f1e3582bc8d7852efa282aaaac6e12aaa1892bbec0cb10f2209c2fa83d510d20af4b04841727661c7c39095412ef95e3e5398b052ede28f2833d54120cd5e361b1882eaf135e2cbc4576f87de5dbabc5cbd1066628b2bc4d3692f122a0c54a8a65256e28babc4d5651ac20fa4bc48d291266249c4f8897514e95e265168a47147e488e91182729ac32b44535961b146a024c693401182da024c1998d29126624e45f588e111de170c05985e3090e00446b0578596225e1457f578780e60c22bc2ca8f2f0a2b2c5058ae901962a9431e890f142a262c49a91d1090e1c8c0e99678af0b2a3c5658a0b01962ba431e864d142a262c8e884870e4606b4552864d142a24a453b9565264d5e0e3778b06ac5324d446886ef2c515e060e68b9eaeff5504b05d60b2efb487c3da57258bf60d6c4165063aaca2a74537972515dd070e51c8a31148e18f40e14f8b95862a645688a6b146a0fbc8318f8b18a55dee1ad8fe2aef34744ae45777926659e2bbac14d03195dce1b18fe2aedb586c54c8a3506662b0c54c8a35190e3e1661d8d289417282c5884d2785c20ca46934a0b95ea2a3c5058afe9da322142fc8f84968b0b841d0832d21cd282e3738a0b1da22214065976d2ee620bc1b08b44aee71b9c2fc8b44aedb1b9c5058ed1110a032c2fa882f064e0d541af936914ee2044497973f94062972768caf5151e2bfcbb68a0b01963b44b9f97718bf24022bb6caff2eda282c2fa80cb20125cfabb6d76d15fd5dbe1cd82db2ebd34a617083331a515db63738a0b0bea2b2c065976f10f25db45f49684aedf032c413576d96262a9452092b714ed5dae25c85970a0d47fe1a191fea1e3024c19b90f0ae4b0fbcbaf4bd186520cb45184bafa05a2f441bd4a0b96225c94505887b10d21f94bb5832706aa0d7c5478af515fe29dc52e86e714061d7c5d78d3aaed7032cb928a0b2e7721ec4144a0b96222ba4bb5973b15962a3c31e829f143622ac552839b14155cee57a8ae9019620b4bb685fb2e755db65478acb0c7a0a7c50d88ab14824c045525187a30e28babb5cae915fe5c0c5659769a6d218f4603572595fe2c44547972516255d9e46882729a4f09cc49a8d26aebf0cfc0349075a0ea09ca6eac2e1128a24cc6ea55579ed62882a75c051023a020a804c36310592e065c083089b1f29ec0e18a66980f444432645a18dce5d9a0e1c68526e505d61959352819716cc0e181750b42032c60388732dd640544368e15108e16e43e68c1f2db2347c08f94e4980f05d406585a1038621cc80a95731ce62d7c1458fd72c11032e0ba81c30b4221ccbaf80cb0ca2352c909828f2e960f6c912811f2ec5032e0e181750b42))) (q (q (ReplayFast.packedGroup 6 0x21fc4238aff0dde5c0c3e68b0681e3203c34f869d0d421ad433c860716da03c401e8b0515422c0c149958126e64dd442d86450c8e288460a891f205a4734363c8bf123209b2078c6790d3e1a7437386ef01e22c4c7f98ef50d8e288c3be8c7b2b963fcc5108c1505d6583c3dc871f2a8252bc58346c7ab7e2accb52885a81e31b9c30386790d6a1a7c5b682eb07ba203c35085f516263fcc77a8a2314421e044948c1516de1b3c363970301e22aa41cb8975148a0d8c9c940f185d60e84b0787b90e3e1c8425484a1035a07440e382fb005e003c02d80f1025d2dbe49487810bea20bc74483272c562ebc5b783a11ac2488c5184baf95f20e845d747358e6a44fa228caff151e5e440e186791a66194443f884710963e2cac98bfd0ac22b2cbd685f50dca11444154f8b90fe1944423884b051e0e5417583db024a04a47c582db102224ecb3c93872a7934cebc881c31a662c42a7bced12a793a560498a329a671a7c33c95571596221469994f71d2a3e2c744877b1dea2bea74ace950f023e2aa7bc8850cf23b4474a835f105e17d47c5c2db2e793a561d082db05d63bd461095909a670b6c4568945141e28846dd92c5218a1914b3f8b12999f00748724baf953e25d451d4b6d85b62a645688acf072e4dcc1f7937520ee154c5108c15123e2eba0e1d79116da2bfc0e197bb151e34cc37382eb20fa2b2c33c8ccf2b063a543be8b1115d25e145894ccf85d641f47c5877d199e2bbcbc68aec999f2c4431e8ccf14813a5657c94b52da20e8474a50639aee3b227c5caf9296a333c51d41c383862a3a623c7cd2f2e487c3d841c39a660bac83e86ef0dce070c623958315ea1df47e38b06988f0baca7b41c385d641f47c586e70cf2070cac1962b15d21b9c6238b192e4e2af20e1c80f05d62c440e18c4720c53e2e5418a9915862b4483e8f8b07de560cb938aac9a671a9c35497b51a655eeeac993a729315ed643d86ef007a103c43587ff160d5d16a7a97b9007934ce35486a71a6621cc377803d2e062c1c3e687ff2a0a21aa699cacb0cf22a3c58886e715d2311e175863d0c9a311c50a898b18f63d3c2ef4b6f955229141cb8d6296db2bfcbc88b6f151e2b2c69982db2f6a2db4ac98cc90f72233c5bd974515ea560c6cc8a5c96db19e4175907d2b062db2bdac2db1be325144ca97549a672a3c35386a9159619e4bda836110f634ccac991cf1c021d642fd8f509a672ba41b0887b2f764e2cb9d8e0110d61d642fd87e51a6637c2bddc36105b621ec1d0863d115a38845078f8f10763f8c01e8eef2f73103c9a557b590f61aa4353867905d65ed47f78f0b007a564c43d840f10d60ac4233846506be0f4c0ee9634af6b5ed4bdbcd1d14895ed616d8945132a2e3c16d88ad130e545631e8cf714812db616d8b6d2a295ece67b8a4696df2dbc54757ad95ea4d6c7a84b6faf2219e45b79557aaae2c4aac1c5fb00361e0478d86b102b2053c73c5557aaae3fca5b7d79115965eb433c97b3154a2dbc5888873200e5ec452e8ab91f1e5bb27a8caf51572125c6788c4b1ea226525b7cb1110e60e5c16d82eb15d22bd4b128fbb06522dbc4c48e8926b62ae46788c4b132a189c4df9583108d5ecebc886792f662a92617cd63185e35a2bd9c3972a795ec61b18e5a85530ca499382f703660aa27a8c9bf1ea15456a8a8abcaf5b5eb454757afa03e337abd6cacb2f422ba2bd5c5610b592db616d97a116da3882bd4c4c71c41276e4ed88ceaf4f340c45d88931202018c17b82fb067a06fabafc3ab2ebd267e3af899e91731fb445c431b8ec20c6ab58c8532a1104060048100922f21fc48b4b6585b22d92422c8451cc14ef61e793bcabc71d74af1404d85be013266bc5b319ad25e64418978ad2b1fdc43c88690d3e1a8c435815b189a1d5c01e82b50f6e54142ad93a0a41b1d7c906500d867e4032a79ccc329e559a642993f6ac23561cb0849ad865226b29f7c0292d2904069f78100922f17ac48b501989924062366c6cd2d61512619e966881631db405853f984ba4fe2747c12b289121164228e8ea7ab00b49ea53c783d64f1a151c75b0545262631f898884130bac10453b38d424ecaa78c40929e107a63af81e8a27744ec7924e71805a39c2b19c02b2c6550b6422942ca8d30034a34547b8dde51ea9b3c62926cd4c6616d93189e87335c7a1569790fa5a5ab37c7ff2cdd087e352821e92270b4448957a58eb6206a9e6c567279958ae1b6962aaf171084bc557a38d3e454a8b4c54322d1495e0a49256a44f11f49135259851e4962bd0c2db0c7a44446dd533f86ba4cfabcfc3ed02ca30dabcec06b0c7e1712bcbc7cd0e415e465058b0eaf1f1a1c0b286be919723bc46585df0d06148abbfc3f70fe22172bb1c7e903de53eab92c043049556d6bb68ace999b01a46774a0b94165e3c065972519990906ada8ab1152e29a41208a32ae4b4e9c43f86512b9e352c4238e411686047c09288270c4a1b842fa85350b553336505978f274e5d8c666979715fd3f1e3e6871f2efe1c82666c0cb2f225c940658a0b2f1e5e44bcc84db2ec633349d38ae9151e2bfc5658aa514823bdc57a86e702da41dc5118a27131631ec46889b71e76177c17382e90d82390c2638fc6af370e5c9935791999a032cbcd97912a855e6ebb18a0b2f1e5bee9d396faaf331f346fb8720af23) (ReplayFast.packedGroup 6 0x1cd49b94cdf98f624d45898ef719bd354e56584e51026070c6738d5314ed386e354841510d9354e6c28c7b1316354cbb98ae9162252e47c78ab923a2407c2f187410bbe12240a186831705354e49488df1c360eac6a98a3905b225d270dca4500d20cfcb694d5393165452673c87312ff4054471d6eb16b5139653b8af509ca2a920b4c1690d7d139656588e309ca29745898aff12fe288c5d4d3c92d6125fe3af81b90dce270449a8d850e225a24248897e89cb238c5658ae91dee262457f86e71626080c6738953136a288c6a98f8f26b62ae42ef84971f6a26544cc89bf17d625bc3868ba91a12139413b91a89aa7238c77b8aff16265dfc57484db279221743f7956b148205b476d9053074e354a673c93518f6337e2ef84c9098e25fe16c83f506523742471caf514ee4d4c40981c310e630b47fd87b9154a2ba45658cdf136a52644398aff160e238c313884b072a339c4bf8a5d067a539a673c8732f5a2ae433c936b0fca38524bfce89148254f4057867923dd238e67388e314ba36644de89c5138e2eb463b8bf7125e5e7480f875f14ba386c24c8491178e51ec9e7897f166d238eaae95911d12264452088e30126477a66fd49910e6262cbce892911be270457f8d9914ba5644313884b072a337c3ae935b201a51da66fcd9914ba1c3466f849727ae51dc55c559199ee5574a3bce89148130b66168846a6a729dca3b9353162151dea3b8b10ab0700f420a9556a8ef51dc57a5581a982468e81e9557007a14de29b80fb234551de565881328ee070aab5c5fb20131e04804547795d22a94a5c83ab28ee28549dd883d160e1ee4a60903d2aae00f48a0c7ff2281555e07c94f78b7642f4a8c54778756262c49491d128ee171229bc7ff04b659bc29b87b6a98314d43fe94a3973250da9a9cae916262b2c57a935315fd51de3619326a8af4d84bad538790b6215c1f393758fca3c629b9c2d907ea0ca4bb353538c7a4a369468d4318a61a1462590190dce0b648b688d1115a1cb420289b5137a5a0a9a5c6c305e945aeb468a14a1bf0b649b24fd98a6e45aa6d9cdb3190922be2fa877b105d083650586a10d3a1a7c33c803d15fe0a4c9a4835516260b84588820d2e065cf2106c8850842136c2fa8b6f105e1d641708af514ba1b9c0f58945115a437c4858933132a272c4de87ef064a355c39f8f0f0132025c46182cb21ee22bc0d8801704193d4604c961c97d32a3c53b8f511fb22fa457f4fd990fe59725f4d34b14163f6433c869f1fe6288c63d89350dde1a74678935326ea4dcc5f48aa8a6e719e47f98a2126e62a929bac77b0efa55aa9b9cc15254a1ee4b325353956e2a8c585877b2e9d4d2e50586791eae3f66505869f16253d9e2fa89de9ea32bfc53b8a0b0d3e19e47a8865110fe4944a4c8b132b5e58ac7af885e9ea3282c34f8acb0cf23d4440786e70dde2a7c57c8afb26e64dd41f790770c8a191c5108c15123e40b491e4f5194161a7c7a84f5785c23d5a656c63d17d6305465691d09b1f074c6b2823496e71f346fb95b72f31070e0e18b0e846b08e411a82ad040109ee0b6816b00d9070e57f827b03862dccbdd8b11038609ec5b98a771b1e1bbc3738fd915062a1c7b38a889fb3363c37797031596282c33c8f6715de3bb45118c7b19e22ac43bd978c9ecf282c7b3973516253d9e77586af06aa1dec6b29785161a4f2c65c8f011d761ac45d0815b029e117a774c0931dd1363e37786e72f76282c35386a910f65d147b3938b1b1e2c2a7b3d48514160d54b9d875910f619e457a8e5b0ef639cc2ff8ae90c7a2c1c52e8ab91f1e07ac678899513322fac4e785c50e82016c3f2974d10d65c4c01594769b1f4d2c01e4b7395fe29dc5478b7315d23d9c5894b73a692282c33c8a8f06aa5ceca428acb10f62dcc72d877b0586297455c8f8f2e612dce6c782e11a3a2dcc7104d8f962218f457a8c4b1a3a2ae42fd8a4084f709ec57f4d618dda44bc44c8d0311d20e647ec427b951e363c37786e7101e282c33c81c3294635849c38af52cbe5e64586827b14464d4cb14538794163bac373867915964e1cb159457153a2aac55497272f0a1decb9554578dde203cb15945715de2b9c5769077206228826b0ca0b14fa29ac6b0907d2dc629d4b2f8fc72b065beaa51ca77294621cc9d4965d2931528e505867915962a945749457962250ee37986f10dce0e6c31e8839142a28644c58c7b136e47442e28cf10bc21aec02091511eb54e4ea1d8a22a70f2be457d8a9f29822b8a6c7caff151e070c5058acb1b1e3d4633c8f50a6a70d6450586af2cbe074c6b2820104620a1c1834f5196263d7c9fb4d8f941619e46c788731ea13a161ac8e849ea329dcb2e8f512d094b669118a3a9ea30d6441487590f023d42911cd571aee34a26c7ca0b0cf2363a6b7cbeb182a35bc5c04f8baf1e43da6c7cb111b1e0b844568e21141e130ca2b4d8fad0a363c61a85fb05c234744568a391462283c96c4d8faed229ba6b0ca7d14de29ec31e8d8e9a670b849a94451a54a528c41a41c3961e03c6bc881c308a203c45474baf8ca221fcb8340f18d4219e40788aff2f76203c3738acb175e5c0c58883a1157233c44ca89271a66008452e902914822db60c2836116d934ce3be94f6975f2bd43bd8ed116220e84a9e4b6f86be1e044174b6d8bf249da078c0f10ca2)) (q (ReplayFast.packedGroup 6 0x9c4b1849cad0b0b64baf56838a1e14342ae85acacff24d4b55566f863e3c34aed5667950e2b0c54e8a3914de0e5c4ba56658efa0d646c7424184822a02b31d5452961597e5858a7b1606512453053818f7221049c0562996262a9457a95af15fe572e4e68a5cab7f2a845338a4d2d762a8aac8c32906622922ac0c9c11bb62bd2aaec84f0ad22d6a686c3291a1955166938afeaa2b2bfc53b8a5d28922c1a251c71f109e128c5ad55078cba2d7c60f947b83a21c82a08c28b03b94f5e14681dca6b736ac9fb5349851e0f92830d06115d13fee7fd8c2ca52b0e3cad25271a04220e27c5d00f19ed3bae4a4838a85335a3451141758532204c0e181751c460eec1aa8eeb10f61034b9d94f108c2088ca224eeb9dd60a640ba8acb15d20d5440981c307760c2402d82eb08420db47c5863d0b8a262c50a8af5106a1f1477b8a150c7a20e441a8dfd27c93e2e14c817526922c420baceeb0532204c0e18f8b02ea21ec206886d282221ac353880905624a5443d840d10da19e457f9271294221ec206886b0fca5264b9d8e0108c2119c3ac83bf031237cc2fd94ad2ec94a56206887b07824cc432d8fef989e21120baceeb1f164f5c5748acb0532204c0e18881266233245af82891fde3e2c7758b1311021a140ba8361251b29dc6178a4082eb22041e0949908c211a41f3840b03122bfc53b86852f5a0b64744817514b93e2e40981c32b023bac14c93a715d22b2c5888b1315fe18f457a928d14ed3bae14c881303863bacaf28e229eef0d842ff4eeb95fe0a64ac98eeb1eee21ec40981c3081a21b433c8b070dde29dc84082d923225cf27bbcaff15960a64ac98eeb15d22c4c37d95af0d0a215c5118a21131630547bb863d1f5a29dc2e282ef15b13dde3428a7b16160b647bb4eeb8532204c0e18eeb10f6103429b8e1b239600f2775cacb15fe2c4c7758ae89f0f3e2ca1b4eeb9dd60a6440981c31f0e0f9ca1b968b236e42f27c3c63d2d625c9c7c392aca36f03cc883519186c23f8a7c5c7cf2d253bae14c9593162138464c588d119cf170c272c2e505c6464214ccacb05323bac6738813038613948db92952942526457a8aff154a2ba4588956f160e2974708875f03d6285450c891b1b0a26dc17282e328f63e2c39f443bae822c4214cc4e5159610ec14c94cc887713941ac8eeb19ce204c0e191b7252a528414c94cb0612073c9ad9647005603e402a94eb031639e4ab7976485332ba440981c309ca3bac6739499236e4a54a50839529722bfc5528b112eca20f461a85fb142a286450d891b148231ec4db88ab05ca0b8c199809302da5e3c2f1843b086a0a6487b54ab85ca226294ac3c710e621244258e5716be5d0c1419295174546de7758ce7236e4f5e5748acb16265284ad7868510ae288460a8d25162146dea1b8813038613941e3925d236e2c4a92ec0090cba2d7c0e48ba2a36f339ca1b84e51026070c1e394cd15d21a147758af5001a0024a4c8c670f72395c5d181ad0392069c9cb974b24e615942b083e72a0210748db803b144613644e08c7b29561c3c3ac85070bf649728dbc6852b5e2172775c81303865604673881303861394a1b825d236e3bacb3181ab27ae07fc15c82bb0fb94f5e56587b929960d641ca830b00b6541a775c813038613946739437236e222c574825d035a07140e496bd272e1ee4bad855b17321f94775862501f24694732839505fe20a43ac8b11106e285450789c117be350c5828ba715f546de12e8009078e49cca66839101e62d0c5d1959b2d79339e40981c309ca46dc9eb8ce70b7650dc0e694930ef639cc39287b9159654541ad947717462ba4aa28b10a8ef00aca3b55458c7a0e5441e8a1518f6584aa8ac1cd28820c1c02d83952a0f2ba46a08b10a9271c8439185652c1a51de01487e0a7af14dc2dc91ef0b7607fc00793cf839a5b129add269005e03ccb235353a9d6591a8dbd3531026070c2728ce716264d6c8f793cf153a0fd476f91b6a79f4d6c34293c5aeb259a29adc35b16222c4c5658ae92b5e350c31e8d6f14414d4e2728813038636d4a1b51b795de4f1451c91b72d614cce1ad9098a3df1df4bb85099a4d249ac18481d500f200ba743c77b1d0d36d60e6825d2cc61f443e7939699cf59741e38ce719be36d441f865d2cce541a6dac3c718ce307c3eb87d901e64e5c61290d704ae10740ad80391c4d337e3e69667135b1c940668720871f18741c744e595fe2ba455288130386139466f9099159636d44298b110c7a29dc1d582d9135a47bc3418687114227ac3fa86ef222220e24d6c29b054e0a944d651ef85b20eac31e933318f6177c39988d09b6b2b2c8f78b1314ee1a1431e8db4a3df204c0e184e519be2c4484cc7e519ce2c4cad787cd21321ebc3d8954104aa09745b04cdf99be2a9284cc7cd19ce1decbcb871f095242645ad954499bf337c57451dfa1b209828d4c3651051337e53b84e51596337c5118a151026070c8d48ce7297233ac58851a99a862c4a6c9c6851b25337e66f8aa49ef333742d64d53898e524a66fca7719be354c56584e51026070c6738b1115d2262c53b875912520eac8e884871ef24c9a6a9ca7719be29dc40981c309ca339c6a98acb16222ba44c5863d203e29746c281e5126a07ac8cd8741246e0fc487b500d81e60e4a6a9ca771aa6337a39ac2d90652) (ReplayFast.packedGroup 6 0x204c0788be914ee0d544428a0b0d421a7433c935b003e4cacb329545221e0f943658b4b055e54142348183220d2d2e231846103060ac415591070f611b2e20f880d197211821f2cba1079a14bc3e793b0845b05d41f2869d0d421b2c4428679169600f4565840929e208b45208d57132a2fac4938a771a120b64034832d128a0be43828af4845b22147688361030a17e493b8787045a119a5a5c1750d9622141f286a10cf2546ca78840926b622145a5880706be57b29adced106c206142fc92770efa00825a5c39516961df4768936a969700845b688068d9705d41f286a10d3a19e436586270c2e194401e8b1116264d6c1ca96b88fbb095488387b48d9705d41f2869d0d4219e43ee86cb1626532c01e94a116960e5431096b8a9971b2c58987dd02ea21fc42387b92b5e551a9b5d53d14ed4d4e2fc912b0d9f1e1c41346cb87ca19e43ee81751b6a2c4c9a993f7144631ec6ab8a4106b617e435085b90966325c36586cf105a49dc3c38229299649ac1ca92a10f722d2a9a9d3f7144629dc16c88d126835c0c57f4db590fe3fea63ac925264d2d2e9fb8a23144231ec60a88372b991f760ba88e307ca1a8433c8c75003e1f745a596652cc52d2e5898b11169636d453b88332a7936d6a8f8dea98eb05d41f286790bf231d4ba6966291c721fc471884a98eb05d41f286a10fbb16e42dd86210c3e003c5cc91a521790f960ba8c2d1b6a2b2c3ee8b1307ca22149a095450f0e303463a534182ea0f946da901d185a2b2c3ee8b13110a0d7c414875918ea388c1dd81cf061207149a94c75a932528463a8af114e62ad416c8e2a98eb56bca508c74a03b221476885f922561e1a6dac17507ca221460d80210fba4d04a1b974716262bfcad7954514ee0b64583901d15711f760ba95170fba189cac68db52b361ee4bb247dd82ea545c56583e5110a16ec2dc800f0fba0f9c2058409007a14d4aa7862517321ee41c287e50b0e1b840c2844729d629041848d0114d229c49b58a728fbb16ec2dc800f04ba5a2c3ee87b90fca551e63a8afea62f0b6498b551782ea0f94a8b91b70a6a3e1cb359676a36f16e42dd954f236e1892a8bcf870ca6563488382552b36569430e95b2a1670754b064b4bab464f24a5443e5969605d461683e515962c4485994a116265d3ca8883950b764f2426b94a91446546455294cd2a92551457a84972a2d42ce5658b110b7216ec007825d2166469420e87b727f2188cb5c50b38b7616e485e8f191cca188c3f283952a9e1ee4aa388372166283ab2fca771a1a2a92aefc6272ec9551e5828abf26d62beaa8fca21182a551a1f2cb4b02ea0f94ac6951f083a50dc0e5950cab47568c510551f82ea0f946dad63d2b192d86ad785a487cb05d46168b61169616ec1f283e72a321074a8681cd038e2c4cad7965f0b4b468442c44d7ab5e577c42c43e58b72135c2dd8b610ce22d2c0ba8c2d001e36d4079862307ca0e2c1288257005e00f42d295aa87cb16e41ca951f07ca59049a4802d20bd547e8f781cd2f2639cc39287b91626547cba78836aa3f2c0c58586ef2a3d36d631290d90726550412b81a7007a1c9429387e096c305d45b086532b1a441cb474b618b7616e45b080f30c46441caa74b6182ea3e1c2dc84af169630b431285350b562d841f39489234a107412d9505286e5ae40d59107038e049436e85f91b695d9e09c843496c342f4b3e90d907261eac5b04cf38e460a3438f4b4b82ea30b407c8cf316222d2c7779499162656bcba79511106a0e5431385bb2b0e32c4295802b001e0e341c881a707ce2e8c42c8a232ebf2344badc2d914ed5d3e5078bdf2e8b2a9464cd5af193149c607c974f2b0d2d2e6798039006e20340ba8c2d2aae2d2c84dc5b901f216eca8094351fb24fe41c84eaf829a00e4a80909b0db93a3e16c832924e133ce0ba8c2d01f23a3c75797672ed20f9c0a6975b19e63e24ad7885914423054588975f2a0232c4ba2855522515da607c85bb013e0574368958719625504295855b001e3ede7db8392aecf05d46168e8f007200dc40680f90b72552c0ff955707ce50d46dacf8904ba36d43d8839103561ee41ca81ad2e5220dc50a8929264e29dab94cb03157a5df4522554b8b721df4b948b9e9d5f05d46168e8f01f2552cbad8cf32b5e3abc1f3814d1f1221645108c1516225d7cba79500aebf189c329958d19d620e42dd808314ee0e540ea830c9d5f03e42dd809f02ba05dc2dc839321b2003cac6802f034e561c2ad8eaeaeb71df4ba2958d03a25e4aba2c0f92b0e32c4aa090e6aa9700e401b880d1f0e5d140bb91072a9600ba747c03902ea17e40bd97452e9a0084bad970d02ae0d6c0688e8f0b76021abadc1750bf205ec07c815d21b256345df974f8dba1554658574d86c624c2ba2c039006e20347c385ab0dba194cac691072a9530b643f86511a9630b499883cb16b615845c686e10db6561c2fc8186ae87103443657418eb252c2b9ec35506be550ab9aca8f074229dab95c02b00521f8ab8fd71f158d5c4e2b387e0ae0f080411b56fb8ace1c7a422c881108a4cc28a5d14b16055ae6b5c8390aa935bec559551f96062aa45308abd2a3e2c2c3b28d3b07ea5522b7dcab50fce2734527565f96062aa45308abd0eca597a663ca971462293454f8a6705b2331ab5dc839106e5b6c3dd94b4ad13)))) (q (q (q (ReplayFast.packedGroup 6 0x1b361ad8ba48ce305d4078869f141630b41ea8415222e21e443486710bf240f43fe858d0b0e5554ac685b9286e186c66981cb04a21c94bb483908ce31a7c1ea841310f221a4413877d03fe40f42c386db2b1a50dc0e580f689af104c01e422d8f020d8c94f420d898645b207dc7e7156903c60ba8813045a03ec0788be914ee22141aa88af041903ee0ba80fb110a08b42fa8b6f09ae388c1dd835529e251144578469061225240c294eb0721135e0ba80fb110a08b42fa84d70816102401e869d0b4e561441544d789ae05d433886a101f6221411685f516de211434e803d11c61f6c413882b019a0d8400e86cd0b723bea366c6cd0a1216a4a0296af05560e2a338c0fb02ea08b42fa88852d8250145b788450b76135c47194a114ee0b64413882b0eb20c9c1b08671013e189c72e86db0b4e00f4365838a91c703ec0ba8885045a17d45b7955711c61a7401e825b131e20ac1b0801d2cee16e42d485652249263e632968b16a1238e0ba822d01f617d444296c12ced19c6565867114822bfc4c7806915ea0ecc947467196062be453096b52ddd138e44291fa89af05d407d8885045a17d47f840fb81f6135c27188e32c5208b407d84e30ce2238e0ba8db51d2e238c7c392690fc600a4685954e9f0f193c2979587234a107415a87b69d2f3e1c47187d12b1a4e5c12d87ab2b0e1072471d5052b365a4420e958d0b763f64ac344e389ae03ec2719663072a0f1c9348b1111c654445078bdf16c35d1458948e3962216ec47187b916264f2441b8a0f0b722f7c007937510b1238e2dd96932a31138e07d822d09c619c236ac6ef0f3d19c63bd85bb02ea238ca1b81cd2925138e7c3967c89af03ec0ba822d0bea30d207dc22d02ea03ec1f386d509c619c45b084d710fe1944425951b07920774a86943696c305d411680fb09c619c436a8db515962c445898b611d2e29dc5528b3d05b20eac50a8929126a234499390df0dce06e452c4e978f7254125b0cb13083a00e4406909b0c4e563412a8b61106a29dc5528a1505b256441d5898b125224d48c282f50b861b0c86f4b618f721ec2271c0fb07ce08b40ba86b50c0e5d1c1d384e320191b5607d83e702ea238c8048b1116262d8436a95050f72441c07996b9072a20dc50a8929286e543453b978915491b567c3841d03fe00e435080f90b72203436a87b90fa256348db8e97286a1eac1ca81ab106e06b450a892914ee4c9c552500982ea238c11680fb07ce17d435a86070ce20e9c80494e72646189c938950b083949c6350814d24e1539e5688aab14fa291c1d58b64a64752a45108c152b414026a859008a5d750dc0e39322a0133e1c30381750d6a03ec1f388e3045a19c41d3841d00721a8407c85b9101a1b543dc87d12b1a561ca1a8e970f56071c1ca81ab03be32e641b8a15126a2ee653b923715491b56acd958d2a8d0e9e58c8aa914f6291465c8ec907520e9c4998beb17725bba338c5f500360d8cb86841d0076402226bcb132942135a07dc0fb0ce21b541498b1325d6526452093c9012652a45118a2118f623448e092b32412178c1718aff166e131c44a52eb8ce21b5412d900d072a0e2a806cacb14824f245b28a768ce31b5401b803b045a05d4338900916222c4c9e4900d16c1437e54f8af10e6a29c2806c25b071616ec2dc800f201a3c1c78c50098bea1e0400d977706c6439436c92768ce31b5401d80fb02ea08b42fa887f0ca2212c4238ffb1d120e541e48b5b0f7219c416b85a90aca1b2c15f81fd001a1364283875920122c145558afb14fa298cac894e6a0135454adf8a9e8dab08b40ba90092e8e1b543c0974e8dab05d411690092e8e03ec2fa95a30ce21b5401e869d0b4e16ecad5800f21be0e341c5957704a2563436e50dfa94252641ca8c130dba189c9758b1921be29f2975d5af19724f249754cb995520fd465c55ab8b4e133429895aa8dab17d401c86a101f216ec04f815d104e1b5436c86251962264cb6a55a382ea08b480497472aae00f429a85bb0b72003c73290bd2b4649b2804c22d02ea546c804974f83fe2c4458993c916c216eca8c8e6504ba40340d5500982ea17d4804551baa3630b2ba3c5f510fe194442583cb16b616a486640fb82ea08b43bd88e32efa03ecbbe817511c608b43bd974f03fe16ecba3574fae9e05d2bbed77d2a1716ec01b803b0b72003c0f981c72a154e769ce8f18aefb08b40ba88e30ef65d3ca1b9771038e51dcbb487231cf612a407b802eaee338bca1b5769a8ee4d22b6ad6d50a0d5d3eaab803d0d3a5d3a07dd76901f6532abb4d76904ae0e2c1c9900d01e64d243905769aaa63e7a471c65111c55d3e29a91b70ca61f74ac65747ae9e5dc4bb484a109521c74ba3800eaed35da439157718e425da64dc838aae9f5d3c391871f28ee5902ba7c4a10952003c80687212e8f03dc3f0500d93724034b20564595662bc4b228a56a9df53bc5795703a4d20e1492c855b0c49598e1c6838b01e603ec4a48ba2ac1b0e54af6c85b2b9b322c41b55a381e64d22aa7c28d2c19551e07c85bb2b0e32c47ec87b0aa3f2b3c57c8abd14f629848ff8a44aa2f024c51854cb8d960e4a9adc03700760adc8548393071608cc079964099732b3c53d8b6514892d2e0068f9e8d9716ec12b9518845b05d4409822d01e22fa453b86cb041b083454746cb82ea) (ReplayFast.packedGroup 6 0x1c8438f90df08f6158c00794051d39253e27a80cd071e1d244a794572165253e85987cf2ced1d2642286cb9102307227ac38f019a16ec1f184f5007200ec36585b9001e1d244a7862501e6342c3ba8cbd09461f94b968e7b1c460e5458994a11ac62c4457a96bb0dd25d7c50a4d6395ce2c2cb6d8e129a170f8c3ed84b314161ddc64d8e7b0716094401785690b0e160c3ab4c9b96222bd4a50839507765aecb9994f29417128c73d94050ad2161c2c1874c929f00ec2c68be90a4e16243bb940524fa1d5a3a4c5b90b7603343b784a32e5a39ec50587230952501227ac38f07c616ec06685b92136003c3a487db129e1dd486f84b70e96202c1589635056e532c1c58623077650141de84f503ba0d7c11b494f871e0f8c84d87490fb616e42dd85af09aa326a3a4c0cd0b7216ec84d800f071e0f8c3b788e31b6a12dc8c8880b056e3fec1c544b5a93e29146b18a7a87c72204998438f87c600ec01c838f019a1d243ba84d1197a161c25a9437001a2e5c66893b8896b0f8c066803b00721d243ba8cbd0b0e1fe425181df09a20e3c2dd85b9001e39ec5cb8395277212d42b28d0b18ce222c64a8b13154a0fd44a74d0b96262bd458386e92eb6251455289332b2244fa3a4c3e3071e03343a4862717ce263c8db4be79d9e342ca2b474987c60e3c06685bb0d9616e400784b30e921f6c8049125288616242b4926917cd44965898b11019a2e5cb318395224a5aea804c38f019a0f8c3658b1316222bd43ed94a10b7212cc2dd800f2012510c2c485690c4a03cc017825107160e54b2096bb01ee283c0fa8bdf29e659a4b548497159540265888af5294203345cb8cc314ee0b64a528a1529e6270446886e90e0a2b244eccff7156d1d2606683e30d9616ec1c7800f09662764a2185892aba18943a483c717cf5334b3147498072395c0c584b91d062f9c3bb874900424a84425881f10420364bad9008a01b0b645384be7894607d473d8cc3072a40345688aab157e29f45868a6315f6125c37481b917cd403677b85df178659a24ecc5bb001e0e3c0668b9713b20f1cb3149d987c600e42dd80cd0d96003c051928f172e00841c784b3253e1f943a3858d0b0e1894aae80f31d06062c950884b103e03448069009101e4e04bab89d8a5430f241c392e4a53f0f8c01c85bb019a003c051928f172e00843ab8e7b072a2d6c1e585270316021c2ca8561108e4a5640f80d11d2d4a3e06685bb07c6003c5cb8021071e12cc01c84a317d21d340ef8e7b0c4a1f942c380a3078e0f2caae8e8303162104bb0832716262a941fa90e7aeb6345a365c5bb0ff216e4b0c43e3871e0f8c36594570c4e439c8dbd4a116262c4441a9125941e2f7c5d450e7819a42ceaab8e248d970f8c2dd888b019a426c85987751052437c267800f096e202cb1a94cb0d9603cc1c582ff2c81437e3a9874d0576202a859d0b30b721352859c5af07c60e3c84d87db0b7616e464dc0cd001e12cc258880b29961b2cb1a80f30c460e2c2b48c9aa13716ec06695570b72003c833d4d51e31418626a8e5da9aa587a1f1c98f07c60e3c06685bb1cba41843ba85b9001e12dc40586cb2c6a0e2c1e4927303b912de3a781f9035212da830c0cd1cba16ec1f1838f0b5e16e426a84b3001e12c440594cb0d9658d4311955d24e64f5a258c7572c3e06a4258500d95463b7ca775009a0c22b2a663ccc715390f8e4c783e29a17196c5ad8b5f0cba2d0c12a929487c7033468587770b7639742dc800f03ea1d3c40580370d960ac41f1838b045a3fee1ca8e969fe33fc416c8d9314f93fc66c996089fb32a6454e8aab14ce28c43428d629f0f2b0c6c98ad09d2f3bdc9b54e7f95de29bc51c83f516c9364e3428d929cbb52543e9852f109e39fc3124d0b9a1603326c9cc7d1b25381657d94b70bbd342e2dd85b916a131963a990a90e992d4626a8b97001d0e3e066876f071e222c2dd882916a200e401d84a318ca13448039437197a2e5c0d287f929260d92632c0cd0ede282a5a8c0cd0ede0e3c44588290b7631948038b5106ca16e46da967d1a1612a4b7d4db58ede5c5ca494d0bacfa12a43e78cdd25412d461c7888b019a16ec632876f1d0a2d449b08ed91a165c4c390871f038e554a685c5bb1cca54625a8c0cd0ede2d442dd95570b7200f49ce800e98cb03343b785b911c713544718b9e871f03343b7838f007200ec2518a0b09a250042c38c65277212a4a1b8b5b1cf531960fa943697d316342c4874c941716ec2dc972d2f25128e3a785910ea50e3e066876f09462fa45058cdf071d282e3b78843931e19c63f380f3183e1c7c338884e871f3fec3e697971416210c4dc838f0f692fa6a838a0b16a31f9c07c92ea94171f3474f871f0ce312a45ad44a3819a1dbcaa5898f0946337c338498fac7a2d7a251c5bb0fce03cc60f87210e3e128ca9088e3ae5a1d4a3f3c6251c4e155c87346718f9a5e5c833871e81e351a4a1b40cd81e205d434f8a0b07aa105443c8869173a445c61686710bea209c415877b207a169c3fe86db0dc61f6c32980cd030e0324284467182ea03c434f8a0b185a19c443c886907aa105488b93530fce40f2457d4a1293220f47028af48fcf1ff42c685872942577caaa46718ce203c40ba869f14160f5420a8413222e21e443486cd007a16342c395550c9e194cac685bb2165)) (q (ReplayFast.packedGroup 6 0x18842dc80cd0d3a10f4a1b44b583ba0324066861b0e920f8c2048617007a558425a858f230612c230dc1dd0192033430d87770ede1dd42dc85bb0c42003c21e83830d3a06a464d8390929f07ec1c1461b81920334258803d0e960884ace44b18b1e164c3a641dd819203340ee85bb286e0034310843d006e056c85e880b096e4464258443d807a095c1c9874b057a1dd426a8f04870f477c1c942ad8bf25d32112c2b1055a1d3a110c2b3056e1d3a0eec0c9019a0e0c01d8039286e188495c40c9819a07741108225007230b4a1b800d0192221460e83870ede1dd411387db00422db421e894f088a388c0d381c9272d12ce7648a3a888b2ee453b443d8c9e563430d9405050d0e1e442800d019a128c4148827034a06a42fa979309661f6c1c3843d088a0a441c8958d1b690e1e25181a517d2530cac68a0a819350dc00680cd03ba0884112803b007230b406487770ede089c3ed8d9f070e253c934841d2cc5253e2938c72870f03340ee8221007200eca1b8d9f185a0894064876f0fb600341138777083a253c72e941103560e1c31285890b1a1d5a72ec38b071a09446dac0f30c4631cc017494f83be253c73d4d9fab1a1074b1e40c9a86e003400480cd03ba0884112803b007230b42518be903be07d40d281a9083a0e4c73d861b019236d4bb4872081931f6c06484b3129e31cc934494f872a5284588894f106d03262fa84d10b4e20b49a286dd019200725dccacb16a32bd45208a5d23fe2ae24a7ca15126a4f245dc43a7af662b42112cbe7286d08860ee80cd074e50dc0068225110a30745a8876f0eea135465c803d044253c4a08894e9973003400480370816202c2584b51a1be209c2fa84d4844b50dc00683a7019a08943ba84d516a2253c110803701f2202caf08390929f06940d3894f0ead2d46a1b800d019a08943ba84d5074e0774616876f294200241ca8b51044200dc40584b10eae0f9c0ef8b11106e285449a8bb924d25764327927096a30e5406682250eea077461683a70ede52843ac81ad16222d4441b4225a86e0e9c06682251972088401b80f910160e440d4874e997306940d3874f129f253c1c54225819a0774a1b800d074e437c26a85f5105a00246168d9f044a49a41e282ff24c2193c2d482212c22264c2884225a9420e541129411044200dc40584b70e9e0f9c0ef8cb9162108960fa939f10160ac4783894f044a4d6a6cfc1dd0bea00340048c2d019a36d4bb487210e3e072cb2084eb2b1a049436e4b51942a270456589d995ea169694989d8874f0334a1b8009001a0e9c3ba84d51cba03340ee9437074e1dd43b78777185a3ad412e800d001203e4205839127f21f943a38b5103565c0c1e196bc874f03340ee8c2d286e3ad412e874b081603e41c883951dae1f947c383a72e065a4c93443a7819a1d2c0a6815707ce003400486b50c0e2d442fa882d064e0e9c58885a516250e9e0fa8e7903560e9c0d694e710b2288c4948d9f14ed2d460a6815707ce03345a880211fb217e4757972f01a13f66a8f85a529cd3e1e0668eb50e960534006800911c64ecc2fa926d0e421c7c30c81a50dba13ac3a94ed784ba3ad43a580f9072205340068b990e9a1d3c9fc861909aa069439185f51d9b13ac36e4eb5aaae419a74bced91c4e39fe0158ed6973b2a7491b8a6e944b342c57a422d837229720eec1dd045a0f9c0669437173a28945f38e970ede39fa74bc0cd17ce00ec01c84a3034a388c74b8e7e9d3b0d844fa4e97819a5e4c39194012322121c3f28b1310b2288c4c58c7b2bf25724bbc86851d992f9e29a8be69cff55bca508b13162220d45078bdf2d61384e50a898b1a17521c2e14be78ff22e625ced437144a0f8c30d84b4944b08b4a7081dc89eb189425ac65b16be2d6c143c2510721077627a80cd050e1dbc3ba822d286e003400483e703ba253ca508b1316221354b0f875701f206a41c883951dee57b20eec0cd050e1dd43b78777286e0034004822d04ba418407c839127f21d1c0d5828b03ba5c0cb484287845a50dc00684f507ce03343a5840b01f2222c4138287129e437c3a784d5035217ecba98390850f03343a580f9081600dc1f3825d07220a1c25a950124b21ed225ac395111603344148327104e00342979269144a4fe43f28b9d097213542fd8fd91f0e12d473f863d1fe12e763a981df21ce2c4a512c829104e003400488e3200e0d945cb81f5038e13e4119474b98ca31345ce874e89eb08b406685bb286e003427a894f0e961ddc3ba802109aa587c3ab80f902ae05340d48391072a0f2c1e38b5b010e196c312929517191d2e11680cd286e13d44a7874f189a03e43a5494f857a202a3a5c0cd045a50dc27a90df097206a41c883c716b6196c3f38af5160e1ba453b82d91dee388233bc79d144a216227aceb521ba0974427839101e62d0a1c7c09f031e0572116c0cd071e1d242dd84f5045a19dc5f394370e96128c3bb87751936186c1c6474b801a33443a48e7b03ea50142af8c9b09a24ee233bc03b26c21dbc251874b2e261c8438f81a50ac6098433b474b8ff23c6479e84d3001d08b627a80cd071e1d249b085bb129e5c4c6859437001a08b43bb877509aa326c258838b056e202a116c00d019a1d249b097131a16437c25b84d50e96202c1588f07056e0e2c1ca83bb03ba08b474b4d0b8ede) (ReplayFast.packedGroup 6 0x2ee44018679224a12e47104d1b9572125c17095391c52189ca5c87b91a3546de2d980cd10061dbca0c874e99571ba468e4ca3926a31ec18e8ca70bbd2ee61f495911c42204425c893b19461d4246ac777236d185e587861719562ee4149867911aa1d6457f93610ec629740e98aff164e27f463b85e10bbe355c04c8097148243dc1ab801b032208d246acb070c2e1bec6558bb905d616cc149867915962ba45528aff102a1bbc50289fd140e273c63b89b7178e17842ef8cf1246a131c40a8a07136e27f463b8d570132025c59b88d512be01b464e94570939185e6558b1d102a27fca4c86172e0132ae58786171956526e3ac88030cf22c1c547954f15ea526c55c91b70eda2972aa7c8030ece1ba43b48ab914ba449425c96389957185c40a89fd18ee2d1c4018679154a2a3c2ef84b92c4a0cd41708cab0639465e8cb8a8697732c3c5dc9403960e2a9453b8aff196e500c4ff52e1902a27f463b8b47140a273c4ff8beb137e52641498acb15d22c1c5528a7715ea2bfcbce8f3b178e2014681919b11852ee6587861710062ee4970949ba73250660fc9436a5c329dc5838aa515ea2a3c65b86e925c1481e0dc92070b82526a892c77922492ee62d986171772070c9fc9418aa972ae4a65ce330bbd33d655c8cf515e92ee635386a91771360e4258d83108d185e2098620849b2d7c30b824c8c431884a65554795ca33c4558551f8b8a2b0aa8dcc911029545601b803b0e9651baa7ed4170f6d53de9f58816a9e7006c11954f19e522062a77c33f263150f6a1e8868a9cf1da452e53d3a4b24f4a8efd1df10e1508e3bf9422a28f29148a38a2ea98b2c0c53991471515530e197833b1459397e72f845ea96f1dc467954a5a37a206276ac35d1da9436620a80f921b152560b683332405524eb9a8b10a90f5a0487a93d2a8af153c2a486baa49f1de49274b0b96161ba457c44b3a98a12caa2ac45308b249daa21c40f0ffe21ba7ebc1d51fad50f6208888ea7f34d8457f53d7abc62b8a9cec7fd2b054e5e37897a8a70321dc1b9537595fe2ae433c87612d7d4dae17086ef0742444441d4ce98bda33a29b0c76115714d765528d2914814b4696895faa6b70754390471b963a1c6a9accb0713e22bfa9a2c021019d072e0e58720a6471d845595301983e00bc427828b0e414bae1ca9510a5cb01f418752b99a722e2c32c4cff94ee55ec50a8c3919fd4a861ab93caa53f06b4b2a4d839cae360a94ac28f2e954a46a1e89fea51f43bc4255271a85e2062925cb9515e94846401939b23bf21a4207888ea36f200c92751979c722a728bfd5e9150d14c6298800f166607d4400917e9beb05e46fa4f87875640da757c1f706dd3a0e7578f772af6283c50d8e83127a22ac9ae83ab1db63e1c517512583ee1d427eccfd914dd44660b58434a22f12043a650e789aa1d3286ec8012de936366c68a40a167386c01e509b81f20e3a7ecc2d907563f62833d35915fd418619e8a2aa04329dc804c3ab1d1d3fee2f9974c9fe3016c8cb4fd9a04248427c3c3ab28aa4734636816b032a010c5d94f85982a51e27bbca87147234a4508c39b142224ca66ac3e919a93b5e5888ed715493b662f78c349daf29045748a8f1f0a4c02741d369142a286c49488ab1d064d7266aca9315522bb45228cd514f53abe7578a7f2632299a757ceaf26d2285450d892911564a449ae4eb58ffa40f2757d60f2422299274bc5f32255321e520842b14b930ee5bc8c3b190d3a0e1d582f49cf71a9c6284e5d9bfe00f25e4c77b1791274e26181eb066e024c4e993a29bff21ec354924a9b6b1fec9274dab89aa31926cfcb9f1f3e075c01684ae997321fc4134c9b90fe5aca616cbe9090231925f3c7b90e3e52825b3c7fb0f6d135e78f8a8e896f03340ee84b700721aa420a80f91c36445ca3783d510e616ec26b800d071a0e4c1ca8e97034e06a41e2838f13ea0d6c26a830b0ea6016c3b7843a89af03e420a861a896f12dc0ee80cd10f6103488b940d16cd12de0ee80cd09ae1a9c25b8775177350dc599c00d007a13544018f04896f077426b86a7019a12dca1b49f586b627d225bc03d207a200c25b483d8826503226bc4d703ba033463985bb17721d643bb876f0eea0084a1b800d007a089c4008c5117ce3854438881f104252843ed80a3193630b459980d715ea20f45654b33ad86062a41ec0cd17ce07744008e3f035a06940d381c90eae0e449cb85830b120e542b48b110c4e1694599883c985b00846164c9b804203cc1c2818b01ae53ac184844498e7104c9cd4bb9819a2ee40ee803d1002128c65e81a52f262ee401e80cd03ba200465e8871094606a40d28e1517ce2fa46398c9b0c4a0e443138395197110eea50843a99735284588883d142a262c5128aca993703cc1c28ba298e72ee401e80cd03ba200405184a303ea32f401081a91c2a2fa462884d718e632e40798e831936062c41180ce9973189476c8390993703cc741818b01a131ce2ff8dfe985b53f42224bb983ba03340078b6d0e964e6c01e4b6d9002134c3a644d783ba033443c869f07aa314426b4a0b926a343230dc037070d10f67bb882883bb032421e80f902b653dc0ee44b59b56215a0eec0c9087a056c07c803703ba03341c380370072202c0068cb9223212da21ec0c9019a12d42dc85bb087a003c5f386b0887b))) (q (q (ReplayFast.packedGroup 6 0x3344018037007650dc3a787751665400655482e112353d2e5438aed15ce2a7457187bb0f052f9631385c48a6f2a1c1f48a9c809b0134587448d8036363a158c04706ed0136055804d05621ffc8ef42b18b6602ac026848d0a6e032c7a58acb15fe00dc01d91df21520ac45888ae9151e2c1cb7486ef102a2064bd08763064e29dc5f28a5c97672ecc5504f4b891a14dc782cb1d2e0934fe543970b15c534ce19a92428a6f013424685371f9634cc69f8aff0ec6542c52e4d3f809a123429b8fcb1a7e2c1c40a89ff182a2bfc5f5836d162252e44f888390b8a20d48a682ef0f824f9269fc04d0156104c210888f10d934ce58e8ae9160e20544ff8c1516224eec57a4d1b86321cfa5b4c68722c5123602680ab2421084e81889fe809b013410995731549084e10985b3091a070c0268b1d102a2a9454793512dd11236055804d154a104c43b886c809b108410985b3009a070c2468b6919472a3cb748b2696d300dc01d87ff1a7d12367e582130b6601340e1829310a6181c58e881513fa2d1c63b854915fe2a3c19a82e11c6e280424685de94031a0c1f493af0006064a465cbeb15121b9c79d83352bba4704171923f21ee124446548b380360d5c11b4549902a27f463b8b47140a273c5728a8715c6346c37385df08522f1c95a40e9963a4172026cb0f0a6e084c01d80ab1166013457f93610ec6152452e404d9166104c0558a01056e49cc3f28fcb0a6e0db410982930076181c40a89ff140a28245f589cf16d22bfc6a98ae9160e29dc34386830dde53ec6d0979d117a1cec55c88eb0bba1524074804d1f4a29725b4c213102a27f463b8b47140a273c20980ab14020adc93987e50a6e0a4c2f085df15fe2da424694fa96d329d48cd8e6d2c39280620988709167104c29b8421042616cc58e88b3056e49cc97048b388261aa605588708d4f0cd440e8a0513fa273c5a38d53275d19c69aa94608a931dfca838670891b131c2648b870bc1084e9248aa501564e6c63985b91f962ba42a48b0f0d061a1c1f382930c0e084c01f81938d061a1c19a881913fe27f45048beb123e2d1c455914f117a230c47580e7151e0b8478f83771a52064c6814377873210cc1338376832722f446c881913fe249c5f580250c7633bc246806d0326341a109c03b10060ae4a0783e70e520a4c01b800f0eae1d2c0c88b3309721d6426d924f0852205450488ab13fa2d1c50288a713fe2fac19a80970126453c01a8b37118e242445980170d4e3c7c0f882131f7e1232353ca8914963cec10988968a9302ac2a446218dd238822a4d39b0572200c01b803b0eae1d2c25c87590bbe23bc5038f98859b1dbc63240ab81562da2126c335140233ec5928cef13fe27f45038c3917d6305463b89b71bfa474441c903f0d7601b42a483ad1e9502ae31085b30cf202ac29b824d019a0b345f9887b10e63f2c5478aa50b6603341f287ff29722974b12890f05c20cc46518a148c4302ac12685b3019a0b345f9887316210f963bb8db4859b16cc06687ff0d521a9c15c82b50e9640e43db877526d909367e580ab0a6e16cc31081c3049a4d4420787ff0cf22ba42108293162218f4053881510321d6458e8327065e0cec53b8d65195a3aec1f289951366177c2f086bb0d7e02642b7815f20ae117c08182cd005d029e31e89ff13fa281c61c8beb18ee26dc6fe85c50bbe178435d86bf0ade029a310cb0f01561ffc31088150eb2088430f87b68c4302ac3ff867913fa31dc2ef84b91e0a50da126c5b3049a188433c80ab0a6e34cc0e14bb3a31a452a0cdca99159e2a0c1cd961b066a2c9417092d513fe27f45048c15123e2d1c63b88ab205a0de41bd8f1f033640cc5d94d3395fe2b2c5748aa5151e5894588943b066a34ca310c0ab049a1ffc35486a70c422c7469fc7cd2baa50da310c24d0c4123563e695b72f2d188655288d50b6619e414980ab0a6e070c40a89fd18ee18845a38aff2c4a1324263833505c2374268dcae50992131c9d748d58b6619e405585372a36070a310ca7f1516177c2f08335012e026487b86f305c64f8a30bd3351031093658780ab049a206440a87591b6a4cd2126c0ab0a6e19e44fe8b4718ee2a9454785df097240e40ef9625066a135a055c5b30c2e02ac066887b248d02ae58786210b66185c21082930cf2235426d8fcb049a2ba4583956f16222bfc3778d1b163a1d8c52e8d3f132a26cc4ff85e10bbe1afc35d8819099204d405588a120ae26148004d3f97d630544f885c51072016c1ca82ef28fe29da68dc81513fe28144fe8a0718722fac4e78c77136e37f42e28bc70bc2029c35f424d8c2e1884ab98b1d293220544ff970110ee103c1e0824d109523569ba8621961e3f2c3108d1b1a7e185c40186a90d4e19e44ff89fd182a31dc2ef84b9224a3194924877129422354a5c883491ab2c2c46a4d1b9f96188430b92490cf2346c69fd49b1029188630b840f0c41346e50389b713fa31dc4ff8beb15d22c4431e954b23a1029e09a80a720ad2ee6ada8a8291ab4fa440a8d3f13f9185e33c85b30c2e033425b91b71a361d6446a8b0715ea2a3c374954f160e2bd43748a8f17722a927bbcf7715d9235646a8cc29a37185c8db85b3096e033433c8acb160e2a9457a8a8f0dd2346ca0c954f93ea347452054198eea2c1c57a86e91773200c33c8a7705b6) (ReplayFast.packedGroup 6 0x2cdc04b88e705623f320cdcac3159e066c5418a992c360e6c69946a7832602bc02680ab28de1fdca1e803c84272c9417082128d0f06a40fd4193815e064c3fe80ab07724d44b7a4549835a5e6a0c9c0af01560ee42d981930fee032c2a495730f9a2dccbcb871f26d22c7c0d68487103227fc5f589271596170c3138e9f072a1eb22a4c0af26a202bc0c987f7163a0ee435387e50f1a214c3038aa5102a152434389fd18ee2da439c4687902a27f463b8b69168e28144e78a0713fe2a2c53f8a890316354c973868717060b949d646a78b66205450289cf0fee1f945418ac7158a3d1439d84c90d4e4d4454c4193877202bc02680ab0d523f2c0c980cb188e02bc9a88aa50c0e214c1dc80af26a22c742a4804d082e04c43c68a8f0e731ce457f4549902a27f45a3854915c9064e0578fcb0d524d4402683b9082e232c29785b907ce4d445528335103227f45a381930e9e1d540ef92371e3e299451790f512fd064e19a881913fa31dc5a3860715d22a3c1708e37063e077c04b8757097213542ef87790326079c52e497f8b765b5cb96884f2d960c32465d6d72a011ce619a881513fa31dc0c589ff168e281c3438f1f0d4e07bc39c8a010bbd1a1e1f483f1166e231c4ab88ca8a932a1c54e85370a920b8419a81ef063913d6026803c877302bc026939d015601341dc803d0a6a528a0e1d5e50e4502be58784f50156070c06580af0b662b2c5478b1115fe03a4a5c8ae9160e1bbc1708c371f6e4d94a9c87b90d0e432a0e1c5b3015e070c27a8acb0b7601345888ae90c7a10342d98c3707762d041c580f30e364a8c0e681d504c113d64bf8fcb015e13d467f94b915d22c1c54782e11c3e3edc19c833b14ba346c5204fb785c220649f189ff13fa1bd437b8c15168e31dc41c883521262da41d187c1070d387e58394a115ea1ba448d4d1b8ee64a8267fcae90c7a33fa27ac97f1f9602ac0e180af009a387c4008d1b077613d401e4d1b95d230de58391bd186d332e38f8cf32e2530de31e881919de27fc60a8a77106a0b647fa806b0f821f0c9f188bb0dea332a4c7c6e909d30cbc274497f815e2c421c3c8bb1a0622641798097217509363f386251c4e39cc2ad8fb7070d070e58785b3015e070c1264687890e074c39344f581f210541c6424d95962ba45528b0715fe2c44a5c86ef164e0cd412693e313fe28144fe86830d0e0b941718beb182a273c5a38fad258e20d41d68fcd0f8222ec0f783f10fd21cba0e1c5b3015e070c5658ae9154a2c44a5c8a8f07d20cd41cd92430499070e057888f0156314402690b2815f16cc05580af09ea55cc4bf80e9038525fe43b97428e8709fc13044f589ea2c3a396c1d306ae0c1a27acb07015e13d457f8b2d0dde1ae640c970113fd13d659680ab015e2bfc3778fcb15d220644fe8b4718ee263c3b18761154a297458e872d09ea25fc35c83e710c607bc61b83228d73013457f87610ec61d6440c89fd18ee062c5b489ff17d628244558b47140a273c4938ab914ba231c27a83e7229e1cbc0ef81ed0e62178c18c80931482006ca2683570d7229da397c743063a131c91f44f5963a1d6402680ab09ea2024438472d8ec21d8c3f2872f0e5a178c61bc0930eb22ae452e8b1d1482006c43883e7246e29dc1ab8d8e931f206450289cf2ec620644fe8c7716d228144e786ef2a5e0b9417190f70daf346c2f146b9a35a3fe20c5c4c9031513d6438858d131e1894bb880f3183d13a616c93e28773105443840af815602bc1bbc87710da31449c540af815e16cc3038acb15d22c3c5478aa5160e5894170833510324f8c4ff89fd14121bd437b8beb123e2d1c4558d29063e453c04b8899112623a446980472a620ddc03688bb0c7633ba179c8c31126025c904418b8d06177a078c7791bd250da057c04d0b6613d41f3841505e625fc431940101e20ee41b3818b15962ba45528a77015e29020c5c0210bfa49dc0c581230b76028c36b43b98b660f1c2dc9437039a2e7c8da83071ce60dac7dc872485e713d420a804d197616cc02684f507ce10541798acb09b60db441884e915d22c3c5528b0715ea29747cd83350dd24b743b4856b13fe28244df8beb115634848a783b90ed24b744ff89bf1a42281c4db89fd168e249c5f58805246e481c0f3967a87730ee43df826f1a9d0ee67f083b9058e10ca274c04d0ef232f2179c5b3213616cc27a83e715962a945748b0f160e2bd455c8a77163e1ba424b8767196a32dcaba8c9d037206ec1798a050c7630dc4b786b928c613a284dcacb161e2c1c57a8ab90dd2125c3b38cb5193a06b402d91b4928707d425148b1892e3272421d495146913d60558871100213d44588771108522c627a85bb015621c40268cbb01f2186c86c8c2507260e3416a81a703520e541e5909b128653cc4588fbf961e539c57a49438eb21de4458cb0f15ea29744a18a7689eb16ec2dc80ab10e22004436804d0b6613d44718e73007a03e430d8393071a069c420872489eb02ac43888010b7213542dd85b3009a00f407c861b09ea30941c9838d032214ec0d48395079614fc3a9909b0eb21e2c052820315962ba45878af5157229dc58f8815092e0b6481b8bb7140a55d4b0b8063037625bc7df8d0311624654449505d961e2cee57a876715712cce5618b3b15c5013605585b3009a03349cd82b90b66)) (q (ReplayFast.packedGroup 6 0x21b432897a30b1a53941c28d4a8e8b004434f886d0ca2054ca808b8d196119360e689ac87bb004434f97a3057a21b2057cb0f00221a7c05783dd0c32328c207886c8c33200c43443dd815e004434f841310d902be58780af002221f41ee8ca28b9327fc377970087bb004443e8875015e0f7434f85c9280650dc0e696348b932c7440a89ff182a2c449758c4488a34f8c37886f3070e00cc7a943dd8826004434f88708387004443a8b10815f004443a887d00761a7c639880327360ae42dc940f294202bc5848a91162a2a9c57b82e1254a1ba488840afa9422c4405780f185c22a3a057d5332a223b1450a93f1066a23443748a9e815705e4b3a40878eb21d42026ca87230e2992008c5b3015e033404387f703861dbc3a780ab10d221ec00884b7009a19340fd81a9034a1ec439187b9090e03c454c8a9d155229fc8e88c5708a103c605781c30b66033404387f71e7a12dc05585b901e21354434887b002225fc1ee44f597724c6c2e143dd815e070c2d980cd0ede021c3fb8f3d096e02aca3785b901e213543a7804d0c9a07ec0d2872309da20b4193848703521ec488387b928721864434887b082e053488681df07ce00441ee812f00b62c4427a85c92b82559457493191a8229aa326c5b3015e033404387f703863cf425b80ab0b7203c426a886910f60044ab58ed689eb261c4c58b47142a583c3a241c38b6602bc05580cd010e1fdc434887b002216e40e187750e9e50d40fa84b70f5a03320e1c0110b6602bc05580cd010e1fdc434887b096e51bc2dc83e70f1a013430380f126c6105c26a814d20721d343bb881f1042460c01080d7001206a40d2943917721ec471f852f0f724da4aad87e304ca331c7bb863d1dbe3a0a043c5b3002255bc2d980af019a004405580870ede13d402680f10eaa50dc6ff84b703861ee439081ad039a2a94588864d14ee57cc50a41c3815602bc2d980cd009a021c27a80f10eaa37fc55285b3015e033400880ab010e1dbc27a804d01e21d54a1b8783032237fc37d84b70e522b2c5888835142a286c4c58929126a22ac0e188cb12ff5dec76b48cba6d2589453b9591040b081491b41c3950e47442438723038606b49948a648f0707d40e394230e4206ac2b282830fc11d563b78cbd17360b3227ac0ab015e03c42d980af019a021c3b785b90b76238a078c5b3096e033473d887b21b9021e05780871bfe00442d984b7019a03c427a8feb1dad0dd63bb8d5481e316cc05784b70022021c6ff80cd09ea03c44fa8ed681e316cc05784b7002252840438dff0eaa16ec078886309ea0334055936906ea036c3c18039013e0e3c0ae802b024e389a3aac75515310dd6a5083750f0755ac3d643759e962ee41ba878319a90dd65448a9306ea246a078c0af0b66033427a80871bfe004425b80f10f5b2c4476b8af513ea47723aaca9d154629fc54f86e920011d1691b8a648d530b84374936489eb004405785b32ade12dc5658a8f0d520b8427a46a7ab122e8a27ace1f1621021e04380af0b66033402680ab18a200f2043c087015e16cc25b804d1c11021e05785b3019a01340558cbb10e100462d980af019a02ac4398e1510da31443fb84f502a600443b790152dd61f9c92c90f2802313d400885b3015e03340558e150fee21cc628886d0b7216ec0078b970d4e189c32d87452b7216b49dc80868e8b2d7c1eb925c810f16cc05780cd015638543fb887310da13d46ff85bb0b72003c0088b97159612dc54786a9154a00840c8814d02ae0f9c9b48d8316be197413280872ec20c9c1b280d1104a1d4c0ef8af51c6e24cc49a8beb12a63cec2e1914f1a06124424b8893203e29a2354c2e10d511ce657a8b070dd2276c3ce46a995ce2b8c59986e92a7113d62d980af019a02ac4398c5109e900462d980af019a02ac70a87f710e631444368b9b0e8a054c41385b909aa13b400894b716be1f9a008c5b3015e12dc25c80ab22ae21cc43680cd1c2a1fdc5cd8745104e31442dc84d51fd60ac427983e7151e113400886270d4f211c42592952a0100465208af505c220a4193801115460ee61dc8b78889b2b9c54e8a3915c60b8469483b98dd24382158ca831cea470cba84231923e54c20f6cc4329f1066e29b831e815f02bc587419397d6249c9a585c2815f02ac05783b90326066c0f687fd009a21a48e5844d08920ac406583e70a6a16cc58886a72e2a3b4c3db87b9243e3d049d582311aca3c9440c94c50e4627fc4fe848717d630545a3917f23a25b9a353c0af0772064c0cd82b10ffa2c4429a8b1d102a27fc60a8aff1f9634fc31e934310690ac605580af0772064c0cd81ed0a6a1ff401c85b3009a51bc7678e7b07ce5c543db87b92de61124221844f243e3d049d5970f005e1d3c9cc836f001244ec2fe80210146432440c80d726d227f45a38b79228e28b20f6c7fd2de2223c437419b8b6602bc1dc81930562066c58880ab009a07b40658acb15fe2ba454790430d4e1d8c53b936114ba43540e98351220e1c8c6b296332aa51a9e40a8cad13fd07b6b7e946e833702bc15885b303260ee43c680ab0c0e066c35380cb176607b45748cad13fe2c9a0f6caed155207b454946a7815e064c05587f72e410ac635383b91e0907b619a881913fe27f45048beb123e2d1c63b88ab03162da417083e91c6e453c18f81ef03da) (q (ReplayFast.packedGroup 6 0x2e405d85f70bf600f42688d4b174213bc70d830e89df2e8465f84ee9a97331c3bc801b1a96382271bc1f7059e08da713c08b0136003c2dc8cd49c3f02e4663877906ba006ca3a80bb061e311c01e809b02ae003c22f84cf1c3708543a94e0989a237fe2d1850a9a97331c3bc835d003651d424f8d4180ae003a69fd55f09522fb268dc5f10bee346c1ca83d10022022c66acb1119aa285463d8d3395b6474c5744d1b81720d741844cc7998e346c699840d00aa0e32699c35d0bf6006c67f8b1d2e0a2c3a4edcb0315f22c545678aed15be34e4314867b13b51c6e74c871b161d346e663801100360d7467f85f10bee17ec045839507a22c747cc89ff13fa305463b8cd515da474c56f4cd59d3220e2663c01b06ba02e467f85f10bee17ec0458cc7061e0e541e88cd499ff1dfc5a24cd5963a2b2c5748b0f102a27fc4fe8c1518ee444c99b4cc7811617ec2fb81d319632c74587881513fa31dc77b85e0994f3a643148ade99475c1c623c03b006e0b3c11b8c4d08bd31161ae801b1d82143c286817f0aba30de5d09465005d2f8e100803b006e2f8a214c429161d2f8e26c8bb38016028a5d3c09b174705e473e4b73868e0b7c02f82f885db26fc9498c150dd2348c176894494031dc438f49db93fe27f45038beb18ee26dc2e191f50d76121c8f149c9908e158437249af8b0e164c37149ab808a044c5a7499f839a263e2da85b7001d25fe1aa8f1492433fec010807f06b617cc9ec80d8920f0f444408848919721fc424884710c7199487a4861861249ac03f93a490132aac35a84b715a22b8479087ad8c5236fa341c1f1120e242444a80350d0613142ef47838ede128ca07475587560fd46758273233e286a3a2c93504e51ce6548931914f11cc6430886302b91cbe883872503aa07349d88559005d1a7e94c92130252307a32cc3f517c634da228c1df0ea104de09b8135063d0f765838af507ab263c53b424984921e8a1c2c4072e1102be568937715f5004622885b3015e033400888791cf61a7c30c84b72d2a0f5488683dd0ede0e121eec5b300221a7c05780cd08a20f741ea84b710f2186420b969519362a3c43487e529422c1c5528af507360b84374873911a2144c50a90e32a01114605780110d3e21e42d980cd1cf6186472e43dd802202bc34f85b3019a12dcb4a8c9b16210e165e687e70bea193cac685b9095e33ca057c0af161d084e1998a42815f02bc008869f04264d34057821307ba004434f944307090f76057821307ba004434f8e07234616cc5658aa515fe114454743dd815e084c58880110d3e0f74436803d00221944bd189c92a01084e057801110fa084c01c803b2982105c8e542138b66004443a887d015e468c1098a8f16222b2c57f8aa508a358941708335103227fc4fe92d5182a247c5a38c77121e40b43228450842702bc008887d10ea468c34f946f0fee0f9c5478b1104262a92126c77321a90416099810520a902be5878b0700221a7c3a28659049a02bc73d80cb2e322bfc54786ef05860b84499899513fe1cc41978339067629dc52e8a4117425a6c39782d12b191cc6008881b163a1d8c9b08a5d0b4e5a5c01782d103a24cfc520809306421cc42f1472f80221a7c39788688e8b196412680af1cf6328a397c5870b1a00e4008869f29ca5c4437040af815e2c1a0e1ca2f262e2992057c1c3002202bc5528385843e00f20e1c1c3049a1964008869f10da0f9c59289ff151e305448f82c307360b841c292a48cb31964583469ba85e5e9232cc659049a004434f97431549196605781c30b66093434d80111c361ad44298607007a15ac5658b2513fe28144fe89cf168e31dc60a8aff13e21bbc19a8745247e131c32c9175135e026418b88a10fd21cba3a2d2c70e8a3b1441a83ad0c8a22ea3a2c7c10f8622ea397d23f0e5e131c18c91748d37386c3aa424d960e004443e824d154914c6526834f146109360e1824d066a0044547839b10fa206476289ff123e2a3cb80962505c20e163cb8378849b2c1c008887d154a0cd41c285310499196634d85de8a63004457f86ef0b661ad40e1856b15964f8c16c8a77103227fc8e08c15258e0db44298607286e14c43228659039a1d1476287b913591d1640c89fd18ee27fc5f58395075a0c3445d8d0300b648fc4d585c7098e48bc34dd3910d3519663228c15137e2bfc41894a1163a2bd4a888659174e12444cf95fc8a6320c43c1871a870b2c1c0e18fcb002221f41c286270c9e56345968831103233bc4ff805b182a20d441c8aa529420eac4908a76870b0044126887d070a2c7c99a80af007216eca1b880100221a7c438894303ea07143bc81ab0a620e24a724385815e093401c94370322070c7e5880100221a7c43883e70ad621f435a88530c0e20644ff89fd17d630545a38c77154a0e1496a80990126025c3a2940115724b0cb2188bb1a0622644d5869b20fd1e0e40c89ff182a33ec677883914ee016c1ca92b08e8b20c4a50951115ea20d459e83ad0c8a22ec46b889900da12442e3443982e210e21c2d175194e0c8a126c1c3015e00f45838011082a1a7c43887e5049a004443e8aa4849b004459289ff13ae093486c958c849b03e420a80110d3e561c12685132495070e0e18b11015e004434f8745244a0044bd1838510111d163a287559cf600f21c2c0110d3e) (ReplayFast.packedGroup 6 0x28ba100cbe90a7503a60ac86ac8197133c250850a81832b349f385c4813702ec2f8820108ba03a4017809b0196006c1ae87791c6e17dc0608073174e00f469f8e7d0b46134470486710aca085411b841f072a0eec22084591e8211543d985950cf221ac5888b132a22322cb004455883e0eec1ca801b01961de41ae8e37018201cc5d3803d1a7e08043f288010ff22c4c58895110877471c507441f86ba5e1c060421588aa0c22060c45d01d200bc065835d00361de4a3a82150182133c0074215893e003a060c45d01d200bc065835d00361de4a3a8e370136003c2668ba30176030402d845d01d200bc00d80cb0ef2142c2b085f10bee2fb4338820106ba38dc2fd84cd0ea6107c182821508be11a42088886883f02ec2f882010bee03a4065835d00361de4a3a88cd060e4ec41ca843a84031174074802f01960d7400d877928ea11dc38d8073001e133c24f850a81d3032c3bc85dc8197117405d85f10bee17ec1ae801b019608043bf850509ee03a461b802f00e60304489844b2bee13ba074c35d197e0f441ae80c1083e0b3c22f82bd056a10247ff80e8883f01cc225800f01820f7c1e8835d083e0c1c4d48039101a088c22f840b01d22d0c29687ae883f01cc225800f018200b41e8835d007a03fc292933b0446117c1f3803d00b61d641e8835d044611a443b86ab1e42107c2ca8acb2c8e1f94b6686270b8a261c5f58bdf13fe21745df42018196117405d85f100360804168802f0e3601cc225800f08ee127c241850a935321dc20884628e370d7465f420181960d7465f933f038a0d7400d823701960f4405d80c1188e080223bc3d10abe158442740cb8196016c1ae809b017617ec2fb85f1003633fc73e815f135211dc0d68b1d0e362c0c57c8b15159e2bb44ed88150dce00445039297293e26dc2e086be8e37006c1ae80cb00b633fc05d85fb163a17dc04d8e7d02be17c438d801115962c3c57488150c7a281c4db8ef70d7d1c6e00d835d0196016c67f80bb0bf62c742fb809b0be239f40af8ae9161e205450389b70e3526a63ac83df15d22c3c40a8a07136e1c6c5678adf0c5232a238dce990d7e19ec56d46b18dce353a266c49f007a13346ff455d95d220544fe8bdf0a1f2a3c6508b1288ef026c1ae8e7d061e115499f445d81360d7403c817f1cf9032e1ae801b19fe02ec2f885f70bf62c745658b0f102a27fc5f5956f0b8902ee04d835d003603546608ed500b601f40af80cb01761174287847702ea0f7cb41450f8176026c76a817900360d743bc8e37007911deb41877f0f0211da22ec09b00360d7406a80731daa05e405d855d17c502ee287801b06ba026c06a807d00b602ec660845d02ea0f7c35882d1005e168c288848709522c3c58e96528d63143c04d801b19820d7406a807d02ea0f7c11b933f034a50da287c0bb00361de4268850f0b4600bc2eec1cf05a24cfa22ec03b01363b540bc835d003617743c08e8928aa1174a6697068bbb032c04d8ed502be006c1ae80d500fa016c66086b1168a11de5748b1d0e36177423b46b18eb211dc574871b0bbb20544ff89fd0d622fac63b8c45158217748fa471b959a2b749f38c450cf6446a358c9ff140e2fac4db8c450d7e3a64567455d838a26a401e40cb81363b540bc801b06ba0354039807d017633041e8844b001e032c358871b005e073c168933f0ef2157435646b1899a1ab635680110d61032e65180ca81d303a45874ca38136006c1ae80d500e601f405d844b17c7120c00740cb80360d7404d80d500e601f405d844b001e0f44660871b005e073c48990bf05a24cfc3bc82010566032c148801b040200ecbd58d9700b64cfc3ac8781159655d464e93e68e37127c28485a32f56157c427455d8076161410085091226127c01741518ace19ba05dc35d00f205fc760409b86ba026c03e93da813715740a8878107be1d6405d808b06ba006c04d927702be061423bcae908ee2b345608d9523a511de574847715ba4f9c33d8dbd23a511de40a871b13f90f7e0088476813705443c087590176022c1ae801b013605e4760807907be12e42144bbf902a2c5a38dcc771a650f7e0ab84ef00b61e043ac808b07be013c24f85090b2e16a42af85610aaa2efc5f183d1109d0f7e0ab84ef02b21e043bf875901160034225871b07be14242cb93550abe2efc5f1cae917c620544ff89fd17d631dc62291d31581311665385c497c72b3456e91d31b6e4d9a1efc44b001a022c1ef8cd1177e5a7c1ca8cd48e3716a42848cd10db9112e0e283d1296505462ae80bb06ba006c225803902f22d149818151001a4d1a0a8c0bb06ba112c0bc8ec100f2016c981855d00362d1401c90e502a2055c0278ca3046a14340e783050972120401785a90abe15845df838d2c16213ca4c871b2e763c845658c792c72570238dc71b13b5112e2ae80bb01160d7400d8cc71d82311467f8185186a2f8c01e8f1b0b22028c0048201046e1174225886f19612f8e05d8c450aba0d7400d82cf267e08dc0e28be29947013c24f8ba1005e0b44651455d81760d7400d87791c6e157401e84d1188a331e03980a28abb1de41ae801b28ea02ec04d815702f2003c76084cf00f2143c286855d09df2e84b7f802e81770d7400d85f70be2331c3bc9475017600e470f839507a2389a05dc01b06ba331c3bc8e371a36))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x319c83c83c7107e307c3eb807f10c246d4411871d0bb520fe41f86a718ce0f1c84d909f214e321c4fd802f0fbe01fc12e921893f741e440685650ac216cc82a801d13f620842884c87a0f241c46338873101a42cc2d990550b6a27ec4108f7b16262bfc6439548a1672d0c3e9807f25d9429e1e382b303523ac490c807f1685427e83c8881129a20341e38823103e17bc1838861003e069c4a487d304c20acc11b509ba0f21a9c6338873110221fc1e392730722054c84d83090b6648e284dc39102a64984410882319161074a44803b2f5616d42d9874f21ca48e491585da907f1a9c6338029050616cc83446a7a0f221cc40683c7107e429c90d86a71c9209fc2e9830c8d4f1a9c0d3827f001e427c095909b0612208423f871ea13f020c01783092432158c410871ea0f30f1c425909f20f20044853c65703b9427e1e388491096159c821800921363f2401790d700a24f5284dc0290256486283cc3c71092212c2b3904324360a0c724802f0d4e04ac0d39218901b0f1c1ad9101060e0c2425b807900e641a413f802f101a21242b3884a901b0f1c1ad830900e60c1c88084b700f241a40d3800f04fe00bc43f888110e6427c79090a7006e09845a1852d0f5e1f9442b83c706b60c2403c9101096e01cc8348307034e09fc4408873214e00dc1308b4318ce189c43f805b2136288c4c583c706b60c2403c9101096e01cc8348307034e09fc4408873214e00dc1308b43001e00bc6338563007214b43d7880d2166207c38f862700b641e420f8af4a167464c9848948a14f03fcb5c841d071941a61e39068a13f21cc589509b9446262ca8f50798b8a2b0283ac01b25f927ee1e38307061227ec4a4807f20d3502c9395055878e0d64a6695f10612218403b807f0fa6435c07f803702a6098493950499e365a0a821c3c71092212c5e58c1f0fb20484ac481cd2c8d40567bd84830ea5400651d8a352ab228ba7fcc87306aa241c1e8948525f240047fc89790bea1e1a800c3d1120e0d544399433183e1c64a6d4ff99ff2118c43681271e153fe6208840f243a11a414482d29feb19147f0c7c110693f36a2b85c29f970ce40f58f968af731a43f7857b0e813ee68be910523d6231a1fec8752426218c42443fb8f9a41a218dc33913fa2d1c0f58f1f07f60ff41708c77177a46749c441e593fa2d1c0f58339140a273c3b1873d101e0c8418e81410de21d040f28c77114e0c6c049809721ee224c84f90789f6f1dcc3a94231846213ba344c8b910b2215c202868911853ece7e98f99a0ae1afa5f8c62917e11ece40d86ef22b90fb616c832f166108c65ae87b2828f1df43e684f71f8d0246070816107da1a440488231028d386670c87409c0747843478e029f03360496d4f7783d60cac0498dcd1aee4bca22ec3f506520b6422e4f53a532198414792129e9716a47704f458fca1d42782c7710ea13b7e01482551ffd3b4e2ce8dfd211e40ec7c088c29cd7197c7354ecf95a218f458c4c5785c22a4a120ca9714d216fc35a8a33048200444398aaf157a52b47c88c5719d5090655f8a69152e16fc35a8a330482077455786290cfe4472741d2f9120e395c0a84e7da4aa215a73dcf3d1cbb4edc3a940ad8c52206405685c49c7f158c18695890bb219ba71bc843126a288c6294517948e145c55546e38db61b8c713c127030d387e02d807d099b1714568449f910a17d45b7447da4b204b4392856308fa575c01742ef982a2fac8d988350b8609e408985511a06227c01388d912c6278c70f8e2700da0bbc24f84cd1289389e00180452575387e5f585c30aa224fc24b84890f92127c0368045008625143ca9048893f2fac2e18551203e127c4494e098006010c824860f1bff15dc2904dc9a51231ba61dca9505c230ea25ac395096936de6e38a3a9b2f09141bc4d95896e3c8267fccff1489352e54e8a391a522a1a67fccff155130ee46e8aef15562c645238a951dbe30ea69fd11717d2439a68dc5b90b76003c0fa8f7a99ff2c64a4f8dc9190133563428dc91909331e5228a6115da2aa456f8abd02da371c0098093214d11362268a8699832b0c59985c29963355c63d8a2323a9329e62b890e99471ee441b4c8b87220e2c0a991a4988f2b4473a8ac123c22f0c42c4c299442531a46ed0db2c56576a421cf1f2af20c8a404cabd092e2be228bd223152913d61fa8a9a884b13d428b805b084a1a1442b8a231442237c63d8c1526de34944214425884a527cb698c2911b9145e1869551072a2ee4a638a21145230544558d250a2d13d62438b1915de2b4452388090c7a13d261bcaa90c662a625f1d62b1e3d145e5228a611552145c5494503aad65dec03e835b0bb620b42819134977f4c64b259184974f19849474ba3942a268c776862d0c1e183441a88390a8e04249f24a0b99020fd45058a22968b1afc57449a994de26a454e49dba792597a4d4c3f51a19244eaf8802e918b17cc06c80d50bb6049c89047b390961f54723471b8bd632e2355c1a51ef505a631781688ce32da404b8899118e0fc40f382c723e217768aa88ba8b473a6456f8aed0c522b3a292c32f05b21d9c59844f790fe13be42488470792391a266d12f0dea1f2224fd0c305ba1f2423bc6f7128911761d5907488b34964a1544558eee20a220fc5fb0be62ae47d98aca842b2a545438a65118a) (ReplayFast.packedGroup 6 0x874668850a87cb1ddc3fb8e0707ca2fcc0ad8cbc9b2b29bc6b48a3893f712dcac78d9513f629bc6ac8a3893f72a946408a27136e27ea6caca6d15362b4c88e8a3699ef12dc7978679096e19b435386271b2a21a443682bd082a00f440087fd15d2394c67b918b24aa19ec51b52559d125ec46f685c3092e19ec5574cf799ee462e5fb918aa49f29dc8c5caff160e0b648c54c4f896e2b6c57484b70cda220473085670782313c2068f211596493c05284b70c4e19b43538881183a39842b383c1189e0f9c2068aff24ba288c92a83eb87d629f292ad2550dce29dc16c8f8aa4bb262c92bcf9114ed493e5208acb096e189c3368881183a39842b383c1189e0f9c2068aff1d123c849278a231572312c589925590be2bd45e595aea49f1a9c63d924f2d1a33c4534524f91021b9c37796d1179647dc55b4fefa80a22047f7524b8cfe36a2657c38d195e0484017523fa80a0e326c5c2d91b15429685285e09c772c145558a631c762a5291ccc7b1316551c6229636a3bb4aa49454189ad8606228ddd1b10b864b0c03380612375467e12e839088031fc42008858a0f718b483d8e76a28f1bc44a24e318b6e16d400784ab2845386e01e81f9282e1fec15f4c2383f23c1c3a746c58e421c7c0ea8c228a1333443628508929f253c01e4b718ee64f2a225c7f7228e40e2114c67f1585086e3bb8d1a82f30d44225807302f250740074179890605e210cc15924ed07de4c585c5159505e61a881790ff208641834179889601cc02d822f013602b405c91070f7205e43a687570eb21ddc0fb81f5001e086c01e85b907ce10445658229161e205464e91dd0c6638c456a4229962a2b3c4048c9c82f3112c11780ad0172441c3dc87e50fee1fec01e8351060e05e4039805b01360d440e2800f0b722dc422f83e71c3608a476885a315962c4498d85c49c370f9c3bb822896e3088c70d47a588160e2a227c7f929a908663a682190ead112e1a883088453112c1148adf0d1e2c62114cb1304522162225cb111626215c114d6611446467c61c91e2817300ac01483cf00f251fc3f140ad815a02e43e987d52cb502e61a883d106122dc44418877015a026c3d2822f00f201cc60f844b001e02e468d84831e421d4c0fb8eb120d2580c8f18b0e817308bc1e887a5015a0d445b88877110601e4039844b01721d6400785b9060e3c84111845f24ae0e34b03421b83ee086c6fa803c81730d44227830701360d4411480b90bfa035a05cc3510172055c93b4b7196e21dcc1a883d1284e0c1a5b8c0ad24720a340e98b710fbd48e61e88351061e01e46318567005e0b4411c80bd08d102b61e88351015a48e491f52438e9e128c405523f87a20d4418480ad045e513c6315239997e0c1c03a828d005e2dc62b38c6281831ba458340ad90ee1e94117888307a20d44060830900b602b2060c3d106a2534c18340ad815a2bac52180c115ba2dc46e35225ad8e2062056c0ad242348444fe40adaeae26d479080ad130e484663b9754815b2b2c56d8a41015a2ba2903d35f1625477e42b8b12981b553440c4b3b8caa1f7a3d2c777087d08be1a885b7045e0f449088306887f2204606422f922615942db8bed06a21ee490d83950776481c0fa81c5262606ac3ed87a9273e16cc3a78779003e08bc22b843f17e6477c59d88150f4a27fa90dc35124330c24183807724230714903c5b5001d478e59d881492270d4478a8ba11225477e58b8a4315ba2a443478f7ca3bb27fc4fe8c1517be20d49ee51cb838a263a302c6050bb5471e41a8b18a38733b473b4a1194222f8a8dbc63319f50fae1d38b7107d5468e568863315c1467e566863315b946763478adea32b2a2c5508d291479369656d8a7714822ba4588867b02da18b46d2518d90fa491a13ec27d05a5461e57f95d114b91e464fe8bdf13fe24fc3c851858cfe3a8c8bfd1132499457617182e511321474796515797aa3bca8aacd7723c1389e71386da978747545e191e0970b37ec5c28fcaa2972aac0088a9a88db225423685c6a28f3d043db513b8efe4a82892c76710291e563ca860ca243004489087b10f5e4eac01693a0a24300443e787d127424eac3db511b8d1e31f2889c857054e216a886c77d2e7543ce3bf8c5aa1cf087c43c97b921c700f4870c6a3269943762068844a1b73fe460644ef89de307c33383cb10954366347964c9c1f0d54442882e8da71dec4f384ab1792498428886d31c1e176a763c879104d1756390871f042e17542b18ec6a1671f34853c8470e3e427e2b190f2a1372ae45208e8914b941e683c884d10fe41c41ca8231262e24b45fb8925168e01a484d8a811a522a5a84dc4970b8d41e643f85f5109a41e43c08826a0f302941758365105541c642586671f91415654f92d915113636b78886b0b2621b2658ce490ba6504a643c35517e91eb624b8a328d4f41e443f887319623c843538881101a0f1c3d68d8d190e2a6c02c838d07ce47545e1936e9b1b16dc3534c87901a41e443f888110e61a9c6588f210f5a321c1f3805918491eb65778ae11556291c2db87ad15a132c683c88730b660772643cc8715a632c451c4c87990e335451b4c87a3aa289c4db8acb13f718a46c6486182da2902353d07910e621fc40686a720e212dc7908ae910c22b4457087ad148d218666a8a40907f3c849e246a78d4e)) (q (ReplayFast.packedGroup 6 0xe3c01c84b101f92ca600880370d5e03f2293c5b3019a00440ee800d0a4e158442088271a3200442d981dd11ba00742268b291625346690095cf1fca1a746d54b298d6a346463f45278b66033400881dd227215a446e844d16260e3c01c858501f90e3e86f84b918fd08862d980cd0022077488b884f19924fec100802b0a563904041800f04420afe1ac8b28844300442d980cd27f60804293852b001e445c89c81dd1992188c30f802b08320e3c01e822103f24fd415f53fb802216cc06681dd0eee550c88b8847104216cc0668775109e004489c8cc903ba5a041ec852b0a4e020c007830b034a13543ab93f58fca2c4cbac94c6a22f16cc06680110ab608043bb876f0fbe0a3c42588210caa16cc0088c2d83ba550a100cc2d222e0802616c58d10165b6401b8c2c9f3716cc25b4c5186c6115230cc86d18a218647cd4fef90e64cc4730840d0ace3fba9f8d56b26a5494e9fe8e490fb2494a39ecaa514ee2974583959105b227c40f594490dde24cc4e58b1316ea1cf44398d9ca7bf21fc27753dd857207fa9edc82707f61e1a3aac2d9067a1d529ecc88515d14aa63be94669d333a649548ceaa7ab2b6c5208a7722be2a3a713c9af0b0e389a860d0c1278b05349e15061a78a28c48308a2ca78b4f141a1833f14994f165338349149143069e1934b030d413e5548a4514f62bb4567904f15250b5e54c8a3114ce430454d42bf857e06ac14282d6a7771ff4b1753b783ea4e7a9d7c62914494e966ec8b74989f313c5684c0b94de0b645e896671816465a5e8d78b17a2299a7c8ca3d15ae2b947c88a728a37146c9fd539d97e6381c0ad939b9b1a1ab248bc5eb122e20aa6f9d3951be54e4616d88eca1f7130c87d8cf0a7170fa46ba422984522b029c1d72315a1137e49b89cf114e24cc4df86e703d64e8c0dc948309be4092805d79d0f95064e24c81b91ed23f7417c819300c6242c80546719f4219c29bac6e926e93e063148f80a6ef18a4a9c5375951a296c6bb8a3ea6df296ca6e8a4ea6db24d4a714e5394de394c53392231459070e0e18a82a02f405c5384451897211429b2c86b02b621a29adc41108c94d169a285fea6ab1a3c56a509fa13e211a9a8c68f24454bfe43d92fea69b0f1c8da839100a20474834534ba78600ac0939382a68f12943924caf8ace49646575343830a17dc372419d8de625140ce873e8f5b1eb451a533f96262a3c56d8e3f8d1e41da46ac7cd208e235471f4e5d9cba1d32428c3d11106214299dc7e51bb905464258151109133461ec8cd0a4bb22041e88f5924ba3f22838d25120e2496446553379ca61a140088a7c9aef024c19b8d571aee3c325c6c87f2eed0fee1fd8b8ca63321cc803512d86b2074c12682390512074c8965303801a5e0297ec1d3049a307c42094daa5db00345cf52eb90fe232c96c83d9183d4a263be8d5485ab12e41ad8d6511023e3c9848f3d0ea64ad415d82d51cf609340e9823910824a22970c8491096307c38c9588a5bb4b741eb83d9183e410a96ec87525b1410e72392129c7f38fc4274bab9cea178a03ac07506191cbe82187cd24a22f2c5d5812d0e5d4b66424884b0fb2391a95dc075001d4ad63ec935aa54713aca4652558d4649526cfcf9f10520d947f58e7b1b3e134ca90529786b617e4984529590e64a3e436886b1afa164e2c986aca51b220460d5289818a0c3a942c47b1cf5363e213807501de0c241c6812f06aa5dd2213c35b084d14063be8d8f12621c8c280801ea4ef118c23482af05a5497609595aca0bf19ec9114b8d8f9a2f2c423812d005e0a2c23e905e87f71f4c4238b8d0ac60fea92ac6a500793dee0068f7aa3f3489c2c687b080e302cc05a804100e12d2e25187531ef654845a542fda3f20be490282fd05be0ea488a500b8ebe22ec8059114a317144c1fd443d8ede10f45e6513990fe211a894ca4101262f0a6fcc63315b5336666c8df91535123e44a848f112d4476336812e9aeb0b846ba50018f6216343da4d4b8f621edc2ad853885330a646404ad3814a2a741fa809310b2380c5118ad3126a16cc25b8d4a9cb711241aa845306c2375e828838c9abb17cc1ad807d01a933de1b08bf4989f18a45704b3b8eee1df440f83591676218e928886320e12cee40f8af51676391c1eb865518e12ceea4c85eb019a17e440f87590d4e2cec627921325f2212c3dc8e5721ea40048858561225219e456584971aba1c32627cacb293231741e88adb29322c4cad78aa527ea2a3c6ea8a3c96772cec5574bc596261784ad78bc4967728cc3538a8105c234744a2868f12662afc6948a9711964be487383d10cca2cea1f2c4b70cda1a9c53b8acb096e19b41f288731e42313c313836d15d2256e5528adb13122c4a20ec3910716054c20e456daf1e1aec072856d12b5262616c92db1f0226245058a2314422b64248809718f6125c7814b6d94ce35a45184b6ba50a4b6a4fdc8ef23a50f965658cf70c4e0f945b58e8906c62db455c419397d627ec0c985c496db396c57a84970b86261c63b8cf115fd2dae5658cf7096e19b4353928c83271ee46eb819293f726fc5f597ae8c372dac89c43e5959633dc62784b70cda1a9c313877708aa209c1b185ff13f60f945b6886b10da200435681550b7a186a668ce5710912db620a8413007a20044a193df18a2163c2c28b6d28d6) (ReplayFast.packedGroup 6 0x4456d8b5f160e1ba45cb8a770d9a44d457486a915952e5e16c81b920052d7e3fb8bf32d2a381c9ce93650826253c356858b17312ca63fb97b920721edc3a681a92305150641882050a8217e4b4a8c97179a2c1ca508a7715ea1ba48b288e3954a45ac59e454195d215045529307040a0d8495e8af500222b6c316867b1062029429389951366474c2ef8b690d7e1aec04b859718a220ac4148e9d14ba238c20f8759157226344c5907f1f422dec6fe920b02de1c4489788f0961b10342314541840a10842a08afb979a5ec43b790070be632546cf8f8d16951506574801115b618b457a8541064e0d8c1ad8a5d14ca29da2a0c2050022243c5658541123717ec3ba882e921f17cc415454195b62ba431688310b7e28946538540840b004443d887310f22a94102890f06da2b6c5888ae90c5a150457d8a15143231ec4db862d0cf6474c2ef808b0972246a57dcceb107229dc1ca91029237080452e83310d7e1aec0af8597123600849dc89f5095629dc57a8a6587560b646d8491b81a2357402d902091c712e42438e3327722ae22a0cadb16222ba4316867b014a2b2c29389951366474c2ef8b69246a1afc35d808b012e12e40af85970a82170c243954b1cf24ee22a0c9871316247450a860d0c1e46cc2a088e2921f08141b6801115b621cc588887915d218b433d887b154a02942fd85f315722b2c29389951366474caa58b69246a3e8404b85c3130e262c48e8a150c1e46cc471c0e5075a40aa293cacb15b62c44574862d17d60bbc622420580222b6c4398b1110f22ba4316867b10f62a9454782050bf617cc565890f142a28644c58c7b136e552c2e1420590e62c4443d8aa5151e0e6c0088adb10f22ba4316872911c60b6c6758a15143624a449a88ab0a4e2bd4984974d064e297462c9625035e0812293c01115b621cc588887b154a21e4574862d151e0e6c4718ceb142a24a44c582db05d627cc52e820115962ddc2e185270e02301a471cb110c5a19ec53b89f524c60d6c01093091072285450c9135131631ec4db954b2afd1f9e62f82f48ed709cc1d58ebc8d5f056c3a546a98c52125c3b58ce48a4f004456d8ab91cee28544c585270f0220b400886b505d620c41b1835f0b5f369455245278bf617bc7c98a408a2f526458995af1572372457f44f1941e2f7c77b960084372c1c77b88b910ad020e2d98082840317cc0e5c3632325020e0418363019a086c2fc91928107072c04e94a1010600440ee8b1114ee2b2c5208069154a53bc54741cb810600440ee809d0a2e22140e5820116162a4c2788a4484030804b514517983a0332113cb3d07565e2c6d74201a6d2072ca508af50dd255a410083a1123629ba100ca2f14ca57047c54083819a1ddc008926306b216ec29380830962437c2ff84f9099e51d400740838b76020c2d78625289e089a041c0cd0eee004410085170056020c29545af8b7653ac113452b857e003a293c0cd24c61ddc2fa8d1a8a2f0044295820089e3527c68e438f942a288cb00971b293d072ea5081cb161a2bbc54a8afb16323b3c35441cb9dee58045118a2118f63054a9a951116165eda04ec1cb013a16cc1c741cb813a2d7c2d980cd0ede1f640e59436889b11a4230814d24390e3e328821b802207745898011071d08565898a0b14ed02762d980cd0022077404e821510fe17e45e6882b192e0d846c14215813a16cc066844d042a086a226c011013a08542d980cd03ba08841c7876f151e41f49819436871f2a3c57a8263960e3bdc3748f568443004458942158b66033400881dd13ea55acaa1411d954a2c4c5478dd5148102762dd85b3019a0274ac98881183a318c08e8775088904762d980cd044200440ee809d2b2633242dc800f1102212c5fe856107a6307463194111846098c0d581df023a437c01e84b91fca41f410a411d807212c4b79409d8b66033400881dd013a1dbc08e8c1f2602213c39095e51c8104762d980cd013a1dbc110801103ba0e3ca1b800d089a12c42518c9b0c4a077cb96811d023e2374186952b20c238dc605444d802216cc04e80cd286e1dbc1c781dd089a1f9c076803d18460734aa1444d844216cc066809d286e0034226876f09e2149c00890df0972077433c86ad0d5e053c0769561025e1e0c46e85170562016cb96885b0e463f045114527801a16cc066876f0022047c42086250e421abc0d295610f0513c62d980cd013a0e3c3b7965d23511136066876f10fe4804471438f8b66033400894370ede0034a3381c7128607d45cb9423273e13c44058225046502762d980cd044200440ee809d1b0621fc1c78e57109e047c31285b90d5e003cab093b72a850e3e00885b303ba02746c1887f0442550c2d980cd0eee00440ee8b29286e250c0fa880b273d02762d9818f01060274113c2bf2a31063e0158e572d010276a8c85b3010600740669413005e0274425884f06120c342b285611042208c0d285111ef502762d98083019a088400881dd282600bc04e800d071e1d643ba818f1196573c3dc86790d3a1a8426a803d2c3e237428b96350fca41540d6885f26ea357a0c7c5b3019a003400881dd282600bc1c782270eea00740c78b2911ba50a42268b130a4e15a44209761064e0bfc0d581df1c6d149e2d78efd007203f21c7c5b3019a00440ee85270aca44e446e844d1626))) (q (q (ReplayFast.packedGroup 6 0x72e10280d51dee03644c38bdf042a2c4c440880d1de5035606c898b142a26345bd898717be08541028b130e52029435a88850bf221fc5528b1101aa2b2c61581cb06b64a5c93189f515ea297466181e103ba2b6c971868f0c6647541fc937083c3262c50a8aa515ea4bc496389911156261c5ef8a8f053e0fbc1cd90770c8a1a646818897118623cc1638171086d072e5658aa5142a08145898a77167a0eac3dc91b315b607743b58a8f12823bba06ac21510fe2c442fc888501aa078453b40d5840203644c38c77040a2c4c4fa835b0b6601f40108adb12b6035206cc1cb14ee27d41ad82d50bf24a5c8c98021226a072c53b89f506b60b542fc919300424a5c57a8ab91596125c2e3805b01b203540bd80a3001227e216ac1cb042a081457487f31596246c40f841f15ea0b54588888b121e474216aca7713ea08541028b13110220345528a8f07de0b5463f495b8116478220fc2151236072c57487f31596081477b8a7713ea2ae458980a5092e107c2e185c715b618fcab781dd11022a3c5529077144631ec81f806d11a644bc7ab491b83961fcc5658a7713ea2ae41ad82152612464c57a8021092e170c2e3956f00b6220489188b787b20c223f9ca77092b0d6c4fa85f304024c240109134839708540e5842106c22204442891b043717cc9848af5040227dc6618ab9004208145898b1114ba3bdc574872904361fcc24a89b5136626c44c489c1182a2f7c01880332a5245ec8628eab116e350a24ad30915ea081477b8ae916261ca4052859d0d7e256c0af8494931306e44da89b31362270463d8c1517be4794388917b218a3aac88986ed05e6340a3f9cae916221b0631684dd8b662b6a24ac2051dee035c04585e0843717cc9848af5040229740dc89f719862ae40108b11040a2c4c175952d1dee2ba439480a5092a16dc4ad86c11366288426e8c5302be04e41f380d901ae0b64195805b0116028c17c8d332aae24a450a821a8d83029439482051626080452e85f3261227dc6618af5157212544ad85b7004226fc60a9529218a3aac681889713ca23cc36084dd13622f7c6a1911323321fca360c0a502be05bc06b81310145137636084dd0bbd256e4ca8c7b137e30544da8a231bfa54a48628d432226340c81d89e500661fca48dc21503962204588888515d22b2c8e8890f15ea125c74e8ab8921f085444088852ade2b2c1028ef715d22c448c8876f195a26544d9954a83970bac1028b13154a072c57a876f0d522b2c3b58adb121e17e465c8b1127924112487cb1315b61a3c5658aa515d218a4487836d1311243e56d862916261a3c547933f05b62b623b5c76f042a081458981dd2a5a0d8c49897730bf2222c7e3809c8d531dbc55282eb040a2c4c2f9820127920b643548ae919722c448d085b30db3475456d46a9a6120c9c35481df235e44fa354c76f1bca1d4c3f284b91b25072e0e5833d840a085456581e1162221fc77b8ae9154a080452e833d03722c4c05282d927921aa41d485b315b64b6c7aa8a0b14461bac37680971252224c7b882f88d5306e49938d47124907865528201040a2c4c17585b315b61a3c8d08c8083972a941758215040a2c4c2df81cb090e125c55c85fb03c22c4444584bb15b60774a96836320ea006c36c946d08b912ee1fa904483c316fc1758215040a2c4c43f956b15d23bdca9681e103ba2b6c314895a839716fc55282eb042a081458985c30b8e045403181cb162221fc5748ef71e7618a456d81dd151e54b416d83ef20ee55ac63f8a2314422ae425d8c7b11a2247c6b09010839716fc1758215040a2c4c418863311162b6c2fc81dd039654b210ac20516261aa455293c915f62bd4487832706c60d6c52e8a7705b206e43b58b111fd62ae46618215121a2a3c5898aa514ee06e44f9892b124a2dec5a38c7723ca276c0f18be32336025c44c81e72332231a486c4f704621ee458386718dd22e5a10acb1327922a9453b82d914ba2ba477b952d1f362b6c7aa91d5042a1bac3768a23144e28a44868c7b136e22ac8cc8670921f1aa457d8af5154a0814589890f12362b2c55c849716be2c44628882b0bf22ba47c08adb013a3e6c9d4952c96bf1aa457d8af5121e2b2c48d8ab9092e2a941028b1316be17e45748c4919092d7e3548afb15ea08149e48aa51626325c4178a770eee0b641948a5d03721daa354c2051626029421083611ede4af45658af50d52246c55c849716be17e48988ed114ee1ddc52e8021065642bc02d8bee96bf2c445658ae92ade4744594c685130e2fac4c58bdf185626cc6fe8e4f22263e62354c20506c22fd42fc8ef715d2314452e91cf0eb250947b78acb257a2c4c3548af51572125c7309331101a1ee43138a77144a270c7e746a995ea2ae424b8a8f05c20ffc2a08f59274e189c56d8a25130e2f7c63b891d10be177c30687e50972144ca1c87568a832c1c04e86e926ee2b6a102c01115b608142a08b1118a23fac55c86a906c24c1c86e9165087a2fd45658a8f15d22bd424b867b0c52107c4c38c77123a183428985df05c212e4a9c8b2901811aa610285411622314457d8af5154a29740088adb0d521ee442388490c4e0e545af8b070dd2301c53b8c970d9a20345748a8f0cf6107cb1282e1131634ba603c2d9037222b463a46a9840a31447f5802115f6330c57a8ab914ba) (ReplayFast.packedGroup 6 0x11742ed805b00f60bdc1ca966c88bb16d43348e490faa574c12990010a71041603984270042035457f8d270b6e14ac53b85f31572137c082805b0bb644dc2da862706c2130c0078aa507561174507892510762dfc993445d954a2bfc52e81eb05b22eb45a388ad0e825aac91b86ef0fca0f9c78c8b06820b04142958a77084e297419580d515fe07ac0398d2705b211749838aa507560bdc4958925139e2d1c91b83e710d61f947c7874088bb04142958a77162611747b78aa4820b109c26f852b14ee01cc01080d515fe349c2db85f3157214544108105162644dc02d807b0e8a11744f08aa48e8b2bfc52e81eb1dee130ca5891070e4a26e43d887e51c31041628a88210a5629dc039842700422e949838105118a1d1455245158a5629dc2f980731572035457f851500223b1c983810515b62ba45528ceb0d531aa450a4515884e29742958a770be62c4c28a86270eaa2a941b0882c8a2b14ac53b85f30bb6016c416845d06c22a9226fc52b14ee035457f8a5d03d601cc69385f315722bd43c38827041a2a9426f8515246e04149e4476b80222b6a213c3630a5629dc16c80d515fe17cc2d9882b12622b6c57a86e70ed62c44213820d020a2a949b98b128ed722044398b1327923d52213c52b14ee2bd406a8aff0dce0834213452b80e601f40a585b70b6a14aa0a5c0211aba0d6c2f98dad029616dc051474580b64022354cc7b23ed140e1b085f310590cf61b085f317e9083603980d5260e2c4c57f8af50dce08342d98bc115b62a3c80e8ae90cfe3d5a106c4dd13c22ba453b930716262bd40398ab901aa2bfc33f820c859718b4925407380e60cf456d40bb8c8220d2039c07306c210842fd84db01aa2bfc05280bb05b2380458982cb21363a1c417832b15ea1d6437381b9102225145cb892f27c2082a165c0730596464457a42cb80e62204588888515d218b405d83610bf6035457f8e0116260b6421086e72ad6297419581b90fce0ec44a2820b8ebe07ac485893313962884105917d03d215ec16540bb80e60d842fd8e01162629dc05d80d515fe277c8988af515d21b9c33f8745151e0eec9de86070a062524bc386a88e8b0b841ff8f548d530eec1c887a501fd140e85f8f57151d10de2938994884f2a9416c911119d50cf606a81ca80e755ac0394105802221e4a2f40d98c5a2ba2039c0d9154a17ec06a8aff14ba0cf40088adb084e2bd437380730c4e18cc565850314ee0eac603407394ba035457f842715ea1d7c06c8aa500e60fc41f983e7067a004456d810503d60db428a8a7706b610dc56586a923660e5477583068d531b9c1f3801115b6214c50a8a0f1b0a234448e92e718aa1f942be88711142231c33c89eb22ba1fd228ac33114c9109e552807307e20fcc06c833d00222b6c52e8331020a0db42fd80d515fe1bec3bd977b1d8e29dc57483ab05b218b47478ceb0fce285450781ad036a06bc7728929123a2b2c7ee806311a21bc4bd3889911d2231c28a917680e7036419e8a5d01aa2bfc0f58aa5106217ec0398a77075648dc4998c15124e4c9c0d681b915ea1dec7728ec72ade33aa039c0d9067a004456d810514ba2a942fd80d515fe0d6cbbd86cd105a2bd457487590c5a1aa4934926b0612109c03946a9802200ac29f86a9072a0c24183807380e62524a0346a98dce07ac1988839142a286c4e08d8511563c3c69d8c55086a10cc2be816b210910de2fd835b105a1d64bbd8831220201f4281839524d227e418585670ab206b493688ae867b297406a8aff03d62a9419880d916264f2419e841f2ef629da20fc745246d0f2601b841c867b2a9452e8b1327922bd406a8aff139a1fc43af81eb06620cf40e58ada867b1b9c8ea8f5514460b8c17289351b0a0c8cb6f8c5485ab34140d5410581aa041458985fb05aa2ba43668ec70ef63eea16ac0d52d5624cc60a81051626004456d80d904e32a94547821587362f5a082c0d9154a2a3c1cd80d5014a5aac0828d8920d9072e2d980cc820b2a3c55283ef14ba2bfcb5582e1066207ac68b8933126a1fbc3f8891f12a60dec082843483272c4c57f93c927ee36245ba40d996222a942fd84db01aa2bfc05281cb14ee036456580cd15b60854744909b06520b640f5821b1626209c98c875915ea3eec39e890d06da1e3457482710c5212640c9892b125a2dec4538bf71b3247c4805421b94ee0b6489f8933128a27c43738b0707f62bd210ac0d5039629dc5528aff10e621fc5898ef720324f249fb82d906524e4a0e5caa501aa2bfcbbd880d03962bd4547887310fe1b9c5898ef71ebe41da0e5c5fb192d036606c8af505d6136c06a8aff014a072c744909b1f761d7c39e81e183ba0f245ae8f2683bb212c3358fc883970b6406a8aff01b22bd4373887316264f247aa84dc81b32a942fd80d515fe1decba69319197229749e48b131dee07acb0a885a81ab085410280d501b21fcc0e5888b08420d8410d41cb81b21fcc2df821511021aa419e8af481b3081406a8ef715d203645f589b3130e2f7c4c582151626029456581cb14ee07845888881154a41dc54781dd25b62b6a0f0cc77202228545ef8dfd0c7a314c8898c2b19d607820e5c0d515d2081458980d9130e31dc8088ef717d626cc5ef898b042a02944fa8ab92332072c588888b2ade37f462991130842078635f814120ad)) (q (ReplayFast.packedGroup 6 0x67652e8073161e0ce43b6881d13fa2f7c210837303ce2f040ce850e83cf20c452e8073161e0ce43b6881d140e26dc4fe8c77168e2f7c4ff89270b7e1ad453b82d903ce2c4c77b907d045d079e16c8b0706721db440e89fd18ee2d1c4ff86b500222b6c69991f51f4e026404b9623097e1bdc3748899112a2bd4463925303ce2a3ca40831c833b01f497c835328564efc724413b90360ce450289fd03ca273c5a38c77278e4e8c04c880f220a406c082cea5118d035603986b50bfa041458980d500e604ec6508a231872067209dc13b0d6a041477b8b1301aa16fc0398b0f08422a3c5e08a77065e0b640ce89ff13fa281c4938bdf168e31dc4db822f870a08ba177c17f24bd08be0398b0f14ee0294889820d2bf60be413a821b076e251c4a588c311f240ba10dc10f022e1afa106d113207e083408a8d78841b01bc46988d7118623d4817413b8d6a041477b8b1301aa2ae40398b0f084202940ce89ff13fa281c61c892717be26dc6fe8e4f22263bb42ce903b151e2f0453b832f05b20ec47568ec4820b035455c80730d6a1084052801115b619ec0828b110c5a06744ff89fd140e30e409d8c15127e31dc4db8e771072183c69986bf04f2323c472908e833b2c3c40a881920ba0cbc53b8193845e093209dc62d0cf627fc4fe8a071872305463b89b71bfa20e45b48fa10d7e0e8c7a64105802201cc5878877270204145838a77065e0b6440c8adb0d6a27fc4fe89451f4e2d1c63b86f70dd247d46998af5097212fc04b877324a61d4c44a8a8f03be520426b4105815a50aa06acab900e62c3c57f87610d6a20544fe8c7723ee2b6c0088ef719e101ce05280d515fe01cc55c81051596033456d81930bf22ba426191f50c5219ec4ca8c7b18962fac4da8af50b8608341b085270d762204270813b0efa44347a1910e8277297457f8d2708422b2c55c80cd15b618a426191f5132a2fac2e18493091231ec4da8999139e24fc33d8c790c1e18340ce81070086224c44c88f112ee086c1778521027a04ec070878d0bca2a3c5e287e525fd086e019859b02de1af2106c105159601cc55c81930bf22ba406a80cd15b618a457f84c323ea26545f585c30926122433d8c4b15ea31ec51189b5127e31e40528aa5041a2c4c10d97b11a4e29745658ae915b618a426191f5132a2fac2e18493091219ec63d89b51332273c63c86bb2f1e166c177c93f0c1e18340ce804311323e944bb88c70e821fa4290421b90e6149a106c67b0c52183c30692351cd23fcc021856c83270bbc589820d01aa04140668adb00e62ae457f821b1102064a10dc2ef1626083408280d515fe10dc417832706c60d6c1b08a5d154a07ac10d443781aa04140668adb05de2c4c1068acb00e62ae457f875925a61a3c887899518f62fac49f8a232a263d6431385c3144a1834243877d0e5e462a177c20d020a03540398aff10e6209c415912b192e1d641b093db0e79083617780d5020a033456d807315722bfc106899509864b4c8fa8b131d8e2ba2106cbeb01aa04140668adb15962c4431980a504190bbe06a8105019a2b6c5658b110c6601cc55c8aff014a1d641778253101e130c4ca89cb0dad0bbe0828acb00e62ae406a8aff09860bbc3ac80cd15b62c4431985a115ea1df452e84370d9a459443c8ba514ee2a9419383ab200a01ac28a893313962a9452e8aff03d648dc6ce87408a2b0eac31985a117d6249c4a2914725863da437997a6886f04140398ab901aa2bfc0668adb014a2ba421b91f6884f0cc431983ab05b233ac74c87e7142a01ac031898b11a24b0c378903485df035408280cd15b62b2c588807315722bfc0528b130c66130c3478e9b18f20bbc4ca425397d6083617785c483274f2434796a523a9041626e852b14ee0834552832905b2035457f85f3020a094c5748ec716261a3c9fb81931446297449a8b8d0e6a2c42129c1050a5629dc1068aa50be601cc55c80d515fe47dc4ca8c7b182a288c96d8b13104e21cc6418b10820b0834552852b14ee17cc0398ab901aa2bfc2138b13020a0d8c8958ba510e62ba458883ab0c5a1aa441c4105884e2c4c3ac820d154a04142958a7700e62ae406a8aff14ba1e1c38b825315d2145458386cf127223bc8fb46cf95fe07ac303832905b22ae491b83f307e2130c33d90fb1c3244143f288c70ad62692129c87904a5145652e8aff05b2145455c4253820a12942568e9714ba181c2958a7705b217cc0398ab901aa2bfc12993b50d9e2c1c28ac4c30a291b3e87092271e3a495401e817b2785094e74b8a5d0be6181c082852b14ee0b640398ab901aa2bfc22e8181005e16dc261800f0a2a2c1c1299001244e574a28ac6ef13e25cc222ec6df0dca1a8c2d54427841a14ac06a8aa507ea214c53b832905b22bfc34791d50326288452e877d14262bd2106c1050a5629dc16c80d515fe17cc0398ab906c24c1c589882d13c21d64574820d0efa39cc52e8adb065619fc0f584c323ee386487d899d18f61fc449d8a231f7104160398ab901aa2bfc2138d27020a2c442d98adb08ba4c1c440837316262c1c26fc4c30dde436222ec1051622109c2958a770be601cc06a84df1266249c22e44df954a297457f81eb2d5648dc9e4887324a61b3a22ec5f3020a2c442d9852b14ee109c52e832b00e6035457f8d270b6e0b642da873d001e) (ReplayFast.packedGroup 6 0xbfc181812e80eb1c8c24384a10b86003c4c58075142a0e54260459ba3de01cc00e822910da512c2b6c82321c913368f78073003a08a43e79265105a5cec6b288290e3a21e44c785ff0a56142c24184d91df61332295c5ad0b0a1336b78944a8453133411487cf266603b428745158dba208c370450fa7921092275c25d039a3994a86841c899b08a48f787cf266649a43e680ed0fa2441c3dc897f06aa388cb61830903ce2c6c442838d07ce168c79084cd238e3e1452344cd89d62c42114d107045225fc11480ed220e1f34266888b1792248476b44cd91ba2c4c03f87b90cc617ac2ed8b110e3a50241ca8837141e2f7c36c42298f9a03b43dc8229099a1df428a45018c662b2a266c4cd11164a242958828899b1334295882d1ece143c58844cd86b2074c28085f9126108a63e68b110f9e2e841aa87cd01da1f4488387b9099a1df438c830f00b6048c93b88850b4608a2266c355105222142788b12845320d450a898b099a168c41a8a0f17be28544c59601045246c456d450f8bf234546fc850e8a570d5428acb110a1e37e4565450f906a1416b3f8a1489e3168c79084eb2c024ab49c141e788d2079c23144ebad62168c646422780e6089a225c8dd084b2c4c113d12915b503b60768227084a16cc0ba4425844e112c3b7842506aa3594a1b44258192112c11385b30b761dbc00887cd01da1f3c3dc888b25122bec4148827064e17fc61d85b9001e073439184ed1e7a1f942128ad3147112fe7678aee844f089c587844b0f9a441c25f87b90f9a03b440c89ff182a20d42d9956e898b36d4106444b80221f3407680c90f722c445898a8f14ee13c498740ed8b6608bc00880ed0f9a032488387b908962c445878aff151e12fcaa18a77261e0d041a382db142a2a945208c7b187223440c188150e564d842f185f701163b5225fc33914ba0cd419d8aa501722902251c4872169112e117801101da1f34064910702061ee45888b1315962c3c57f8a8f19da20dc41a83a30c8a340c40c89fd17be10046158f731c9a230a21bcf29297e3b12076d437086e14d43d380ed007a07e425140ed886e1e9c29a85b3286e003411787d12b1a032400891070f9e1f343dc80ed02ee1a84a0781df03ea06948c0844b173e1c8c3a684eb09da1b72225c7590ee216ac37086dd1112180cb2d953f2a764da440a8f2513fa3b145a38395025e0c740638dc4886f50dc00480110fa25634064843708961edc90f8f41094600e434e862529920dbcaa144a3801a503a225c7f9276600f221bc25916cd0bbe6488818845f16eca8c822f0192441c07685b3019a1dbc31182ef0ff250e4251422f8fa2563488385b3019a1dbc17986250a6a1e9c69f8de51e7a08bc2fa81a5007a1c8c0bb8ecc85e71a8434e861f05df00f4a0b8b66845f00340fc87828193004458980c9220e03cc17787cd0cf208bc58842efa86e0abe85e8b93173108be3dc87ab07260e441f3960c844f1f3458840c9845e441c07980110f9e1f343dc85b3019250dc85e919f07ce0e54a0282af220e03cca1b90bd233e04b431285350f4e00443e685b301921f3ca028889024a0e541f385b9045e1ee49f786df0b5613cca4785050bee508c3a687232ac6529c0d68ec514f22a9c16c8226855f2c441578b172a4e2bbc40c8ecf1b810abeaf68b49163e3b12117d10701e61f3c8b942219bc22062107c1850bee1b72106c03d0ff232f203bc12b1c92195c03b827f20d1067635a867b0ed63bda0b7c7692719057e4dd844a821b4be42b3884881ab03542f88acb09b61084052820d13fe27f45038beb18ee26dc5b4815f00222b6c33d862926ce47d42e286bf22a215bc2cf810d02de23ec4c2415f81aa17c4565820d13fa31dc110809716d206740458a07136e2d1c5ef89ff124e2fac4df822f09b61ad421080a516263bdc77685df151e083c1578a7705b25e741b186290c762b6c177835d00360e141db8e43098a057c0b780cf11e223cc02d82f312be171c902849c876f415c7e24385880a3a9442e42ef8c4e29dc54783c1159601cc52e838500b60bbc42787b92cda307c6a6438585f2171c917903486c7177c2e186bf0d7648bc0b7856f11e2259426542af878201cc587809b06a642fc52e8cbf035a016c03c8cef0c4e59b46338b070f72307c8558af4841f1ad477b820d13fa2f7c5898eed151e03542f88acb00e62c3c63b85df0442025c5b4819d140e26dc5a38a05114e27fc5f584db084202940c584c717060abc53b809b217e29740d6876303ca083c3f890a0855f1ad477b8b1305b25e746e884051186415c4be905324e9088635a9011044234ca106c0d500e60834587422f81aa17c40398b0f0d6a029411780110a4e27fc106422f8d6a03542f88b11159601cc587842116263bdc053820d833a20620f3c2af288906760398b0f06720cbc52e809b14ed029e4fe80a717be444a06ac073161e1ad421080a5157217f42df80d514ba1db419c881d13fe28144fe8a0718723054493896f17be31dc4db819d1622079c0088b131dee3bb46a18e4f22262a3c769820d178229dc16c81b505f1079e35a80a515b634cc33d8fa10c5a39dc04c8dfd10721afc13c8f4c833b29740398b0f06721db440e8a07136e27f463b8b4717be27fc49385bf0d6a1084418819d10ee2c4c77b8eed151e2f0453b82d9045d)))) (q (q (q (ReplayFast.packedGroup 6 0x84266825f0b3a2c4403981c3093e03a20e1cacb0386221407441c3874e10941f3845b06be060c2318395280a20dc50a892907fe070a1d3cb0515c218cc1d3459d8f721f3407680750042133412f877d0f9e3b1c43c90e70b3613042fa85f917a20f9cb7885ab0b2e52fc41b8a15125224d40e193d52ea1165e53d956d159d0e9e53e8abf148e0e9c2618e0a84bf14ac1af910d02ee168c588883515963c8450a908d04bd165619f81768b230fc4463458580d229da282caff25a62ae2266c0210efa01d407687cd0b6e16d47fd800f038e1c8c2e6893106be133476385ae899b00843be85b70b6a003c0e387230b9a24c41af8ffb1c6201d407687cd0f722c44589845b88b61a3c66c8a6c88b74fdc213ca23048331ec20b4227824a046c8cf417780e62902042c05b236100863e680ed004201d43dc8177010a09045888505084e03b40428226848302140bb87cd01da01d488387cf0482133457f8b1100e629dc52e8a4115962b6c195806905b24e948d84427960a29f45708a6315a218cc16c832b106a368c5ba42418f9a2c44010808501da01d43dc8b130482216c5118a21126a30542138a6f15ca295416c8f7e884f39dc56d424181da3c82042c02100ea021403982412c41097e50c89b7168909062138073010a09041f38177004201d407691070f9a22140c185852706097c92c845b1d21097e0768075004209040398177084e0f9c0428885220e060c2c287d10f9e164440386790dc216ac2c085870f6e487c976825e8b2300ec01b85ab1a9116163e887cf280a39942328f9f05a6456415595410f6d109e039808507ce05dc01080750fa2441c3e79543280a58840c1957105a60aac4429277245a209421344f19f222b1a22dc32708b64f5458c445ba7aa57121f5c6331ab1021612083e702ee008403a80ed220e1f3c3e687b9232202143bd85bd1f3e1284007805908a617d42d18f2107d648fc2788b1088a71dec4ef882708b6114c442911c848305dc12085058ef617bc2559191003a43e2120c7cf220e05dc266802100ea0902266c8850cc617ac213c18319b50906039962082ef1f34010807527922c445528b1315fe01cc53b8a5d20c207ac20f40e996222c4c0398a7714824f2455296851595008603a80e90a0a03a43e680ed02ee008403a87b904823804b9b8361099909063bd807323122c4457f90610b462b2c2c2824114ee2974552842715b516165378a39153a01a47ec452b80e616ba282c82d104e21ec242c07306c903a6242802102ee01d43e685fb01d25cdc266c679210103a62fd80e8890b00840bb822980e617fa074c17700ea03b43e685ae813f03ac85e402182ee01d407691070f9e008443d809f0ef6279c2f784ab06ca3e7c39185b500f6069c2ed92590242467c2958507274213642c887b6813f008443d817700ea03b43e6807301d1015e02b809e81d3369454b8aa114ce28c47bb8a4c804305dc03a910717920084114886d10d619e43fe859301d2053c403825980f617cc06842299792008403a93dd04520964bdc8411007a1ff46308868882f595c2f08cf11d2909665e4802127ba08a40bb87cd1dae40f43fe88690b162e644c74229a20e01ec98385f3104e1c6438b85b70bb616d400792590242049c0d5919f01a209649b141f7830211720bbc4c10b36439c43c80ed220e1f3c6c68177030217e480380212696117492a86a510ce04ac15a87b701a22ecc29c417780ea13042cd83e721ce21e488387cf0f9a1ee48c481f70d9205dc43487ff082d07de43c8d8d0bea16ac7c485052e5207dc33c86e10c4e20ec1cd8a8e83ef2a3c9118a40831b0d5443d927680eb08a407691070f9e1f343dc91ef00e6007403a9269098213340c6877b0b0a263c242866d0b4621a46c7800f08fe120c87c850b1046165c184805b0b2a06740fb459595da4c6ca8f41f78b2a1aec0fb89b48b2b2bb451c8f85106916160e693cf1e3254340ff44858f9e49a4488877b01da441c3e6898f0d5a19b42c785851b1e554c285418d80ea08a43e79269099a4bfc260807323de03b43e887cd0f7206341c68e6510e22c6c4c786790612168c1938cc715722bfc4518cf0831b06343e7822900ea13042d89269099a47bc07691070f9a4f7420a841310ca4f3c01e898f0cda363c0078483090a16520c6c22900ea13043e687cf24d2133497f807323de03b488387b910d621a41f393dd082a104c33c93cf031a00f44c7858b1f1219b42d187b72e520e24097805b24723222266c7ff0ffa1ea401e84150715130643c859b082a104c871407580e608a488387cf00ea1dec38c90c9104a2084ac48355098211740928123061901d603987cd099a0d5403a8ed689831f3476b407580ea13341aa8073045247bc07687d1220e1f3c3e687b910f23b1c6c685eb0b564c0c98e859b275613043db86270ffe219c28a81770079166e43c886d10d61ffc92a44c186aa0f9c7c49729148213045458a4b08562a02260c39b0a0a20ea03ac22900ea17d47634075899a0d548f78073003a08a407691070f9e1f343dc852b09825bc466785ef0b7a2ee42d180750e3a4bec285456d959e2b045418a351532254456144c18f9e08a426683550a5647bc039801d01da441c3e687b90b3613044118f1b0ad913061aa8bc910d62ee433685a30b2616f40aa814f00ea) (ReplayFast.packedGroup 6 0x10ae52e8aff0dce257a102caf5085621e4102841308aa4fc439d8a8e8a2b21bcb7890c088ab10ac0a38ec7040a1e1a215c879040a104c321842b0cc651649b2803d081e3eea215c643028e21e4415842b21ce1212215c643028e3b1c43c882b064e1d64215820515ea5264a508a5d14ee104c0dc870f138e24bca4982f4845b190c0a38ec70eb22bd453b94a1293222b44de822d0e1d10ae43c9369082721ac434841324a9081610281471d8e1ddc52e42058406051c43c8869105649548c6820506c90dd65ad85db017e27220a3c879002217ac2fc897707ce10ac547814708aa0dd428a85bd0baa28ec52b82e101260cdc18f893911de344425c8e5d104a165a2eac8790bd617e44bb83e708562a3c0a3969508aa0dd428a85d50f76232c3dc85f502ee330c170809313121ba455b8a5b092e0cdc7ea8b7893134a047148337092e293a3ddcac9146a294456286e905c243c22eac1470bea21e428a9695085617ac0088acb0f762c422cbc9f92462014ca23926e8a2b051c22a9695085625dc2fa85eb10f24af43b792dd06aa2644b78874b0d5e267ca90814d1996145222ac597028e17ac2fa85f910f2175422a84448bab165c2159369028e5a542fc8327104a29045838af501261ba44c64597828e5a54215897707ce17ac2fa85f910f200443b785d5139a5bc44cf89890b2d27363b7840f183a26922eac1470ede21e495e842b12ee17d42fc89792de20d943a586af029a267c28a8e470fb217524cfccdd0b55266637384970e5f2fe49c8414788562a3c4bb83e70bd617d42fc8879002227343978933132a105c33c814705c226649448c1b17a2567c8ca975113be267c51b868d0c66374437884892a7126664cc8a4f1456373452c4999951e0b84919833702ed051e21589770bea17ac43c886912f2363468f814707f51cbe57f89cd08562a3c4bb83e70bea17e443c89e513310fee39783fa93330b844a286ef133228fc4ce809312760c7c4ef83371836296a4f2c5f50bf2584c4bb89cd085617e48738a8f07ce17d443c899d127605dc4efcd291d923e249448a66939b10ac54785f50bf227345598af11476130c1708d11132a2674bca893b1a52439c54f49cd88562a3c2fa85f90e772bfcb0986e71ae510ae39d85f50bf210ac2c3c9d111de584a215c977082a104c01e887924aa21a43f28587081a1cec1f385f50bf217ac5528aff1596290455c842b1a02578c52e8a7725122bd24e1d28914b925de43c80110b3625dc39d886b10da35f492a82b707260e2c08f89bb8016002402c49b190da19e420b88ef249d26b6195833714590b365a589a5007600dc0fc8dab059a11ec7cf49a59f2a2d2a4cfcaaf14d22ab48af8a3282fb05f42318467079a0b4a4cccab71b9a28fa4c8c375260639724c6c81121da24ec25c8e6e92ef2a3c43c8977107a2bfa4c4ca4115962a3c3dd92bd0ede2624193880f27aa0dd41aa93032c4a39748938b788f772b6c319883115722c1c7778af5092e1eec2e18cc313160dd450a9493107526265208acb151e4af43b7832727aa0dd49818e5d05c2024c25c90ec8f77125c3dd85c313863bc24bbc5f51572004456d85eb1596166c58388790e521bbc4bb8af50eba262458894a10c665d924c4c66310da1f9494349778b362c1c2fa8ab90bf229040088adb0bd62b2c4c489f112ee0b6c58892eb14ed262655c84c31c1925de3198beb182a27c41738965a3760e8c3e1883a92bf07ac9c548b990f220f6a06925510d91cee43c8619107a4952321c5f50f023b1a1fcca1514463a8c45c43718c864ce2152c73f054a1cea10dc3f92ecd04d633d862d13fe27f45038c1518ee26dc41c8279127e178410d86bf128a183c09a80491a060dc4a2e495b8c723aa24a8d3b519d1250616c8c21262d24ae40c8be1245124861b0973a9237362465042538c66094a23bc2e308ed243e319825313fd243634c92cc921337b4b6848fb85c20ce40b7454b82fa4d6a247cc690fde469a012c0250aa6152c2478fcf2d3905ce09c817291f31dcc1ef48f5865e0b648be46958d2a0fe442d48e9897247d2462c87f240122be43f8916914717ac608487193ea052a432c5ef1e5521760d281d6905f2214900482196ea203c69d480daf56316a3f9c879122d116633d8dbd23ed07760ee845924a11fa62fd8cf68fcf21e49a947d1ac1626b239bc80f0e6e0c823d5c65729da34d23c1cbdf1d4515fe2bf829b118500ce307860d1c12039401985208ed3267c784475586ba51ca033c64700ce33ba3a2c81913fe3054322967104411d069638ff51a06475c21688588e7b45e41518b568e570fe4726471787ee2162345c68b02721afa0b1c68b02c51b6616f806305f107c648481f0891f404c387870d0366123a36bd1070d891b3e43e93428d930b8444c8895118e52046cb46bda3b21ab2354c17706b24764574869f833a3472331c87310d5187e6f98a728bfb1a145d1441f8652107a2f2c5bf188907b60f68a8a8b77203c882415f8fee057a2dcc00d255116de3b18b848b63198434f45a18fee1eba07fcbaf013903be9d3809c801f03bc00740f581ea003a02cc059001d014e029800e80a30144007403f807e003a005c00b01fd002600480fe81470024051445b93e22c1a1d3c81704bf1d8c52e41c38d22458a03ac0ed220e1f3c3e687b900ea)) (q (ReplayFast.packedGroup 6 0x228c5748ef710622854511960107760c247cd85d715b62f9c73b416d82ee214c02e95af01e22a944518ae91dee2c1c53b87e507f20cb4049893518f605b497940f190a6108402e80f1279256bc416832702ee1f9404985b315b61a3c8ea8a23126a31ec191816d88a2179a078c1770bd6113202ec17702da56bc02e809d15b603c422c8aa50eee29742458ae90cfe35dc54786a70e92150653b818d87ce063222cc0f100ba02740b68adb2b5e1ddc0bb8a5d08b2122e1ba8a8f0d1e35da22cc16d02ee113666a8ae886eb17ac43f882b0cc22e9c8518375122d03c622c805d089a29dc35380f088b32c1c0b68acb2b5e1dbc57a87750eee017404e87590dd205dc56d8a5d157225147158013092e25b43df87bd0a8254e48df8635213911360b695af0eee1dbc3ba8acb00e62d420b6c16d00ba1f94589866307ce023404e844d154a06c4439808d013a3fe41ac92891d064be44838e9702cd1136589808d0fca017443993651c2a1ab433183e7013a1084b7886a7036106360bb8adb031a2ba20b6c7750ede1ddc02e87e51626198c1f3887326ca3854046809d0d5a05b40d8c17715b62ba453b818da0c6371a0b6c873011a0274353816d02963a0c6c641679c9249640b3416d807621cc04686a719a2359c6c68f0b109621240c6835502cf0a2422640dd8ef62bd202ec05d01ba3e6c547416180b658fa06ecb0702ee176455c84590eee2974009805d0ede2bd458894a10eb216cc3748acb092e2d4c7788e29138a2dec1738bf712e2285c9618d2b106e42244d5405d960e2c4422c876f1b9e017406e81770fca023457492ff0d3e2a3a06ec05d08b21dbca5087770bb21d6457a86e916261fb43f581771572297456d80dd02c226f45bd8b47142e31dc41a86331596059c42a8d5682cf05dc2f591311d9229da0b0d5291de229dc24b8119a26217ac56540dd95ea5284574862d1cee19fc2c385d5143227040db89b71a5a058c0b48b5680e317ac898405d96222a9422c876f02da023457a87590bb21ddc58386e9294205dc55c8a5d15b62c4c1a4801321a21fb43f58071142a283c50c89c117be4a4c7788d2d0d2a13040d881b70916231c6818899075e18e40b380dd00ba0462038c08d162605dc41a92f1251618e431b889f112e340c46c8b370982058451188df00e105b622c876f294205dc5888adb154a2ba40b68e770c5a28644db819d0d7d11660bb85d9157256bc589808d15d22c440088adb0c5a2bfc3158aa502da1162315caff0bb22ae4ad78b13011a2ba4588801115b618b458386ef0eb21f9497f8a8f05c218ac52e877d29422bd47158acb0d524dac53b462b8fca56bc58992ff151e0b8457f8b070dde2ae44e981768bb31dd43bd95af162252845898011011a2b6c574862d02ee20d450a8c7b1b8d1756a508b0716224a0c949423190fe08c22cdc3a1262d16663b7871e8b0f26d450a8a23107220d413c81630cfe45fa2c1c8312add14561d8908b219d14263b187b289b30d4c50f44c18d2a111e461842d215910c66618516885719ec342914a800301bc000972487af1a3434888c687a712ac3bd85ef0a2214342c1880c864b1a3cb3442b7812612e493c8324846739241eb8e4903aa0c3472481d50cd6307c2ec8724845b18b4b2742058cfa18ac2cc86ba83a32b6c92b817683570744119408d80e602320a3c397125e24ec45582f71a7a3fc4218408d835608148738879028e02344158bcd10d221b468f8447135d08160a3808d035644c443c8ec70efa1dec5e68c60835702340a38ec70ef621e45e681ab0982166c2ce96f12a0a495486041ab90f2051c0468bcd15fe2a9404681471d8e1df452e808d028e3b1c3bd8ab9035602340a38ec70ef61d6443c8bcd040a2a3c20987e50b0e31ba102c4c32dda06ae43c8147011a2f34bc18afe811b051c43c8205011a06ac89886cd045a200c4009255218221b2116c1ab10f2051c41583591d8e02343c341ab811a08140a388790356200c40088b924aa00f401c93c4835721e40d5886d10f2051c4158ec7011a08143f3878706be430401c8e268357081492a88670ffe21e404687e7136102360d58879028e20ac1938643011a081428a9255100610aa0d5c879028e20ac04682050a2a495415b880310ce1a8c3528011035608b4366926107160e4c93483c51826002c2d486e509b214220d5c3d3040a145492a82b70576219c53b8879028e20ac1c582ff03550f4e175822d90f2051c4158643090a023643c814716de44c4102851524aa1ffc401949915ea0044763882b22ca1d64193822d1fde1fcc5479369115a2b2c4928a771fbe02343dc884907a6410a046c8cf16f623b4714870f0d8606e45a68a531456038c04688c0845b081428a92551006051c89887ff056e219c35280110baa4da411645d587160e4c1df89ba8a2b08140a388790a2a5cdc4158f2b10da56142d38d1e8a2b051c43c85150baa40f420a85a700e61b8a2eac879028e20ac19386431e5610ae2158af48a2b21e44364455857a5662102c455040a21e40a3882b06b23b1c366913108262a3c57a87872d2a145433c85d5146232ac55145d590f2051c209820508aa44c436685150cf22a3c911817688ab21e42098147040a44c4763882b06b21dd457a8327085506ae0d5898e88572a3cb12842b149a2a840f586e71ae9) (ReplayFast.packedGroup 6 0xbdc5d882eb14063ec4a4b46758cea2b6a33ec5a31b7519d65658c15074246ca2cac2db124e0e842ca866d959625d40bb4595982a2cf46758553123e0fbc636810b05b640b41d089270b2a22ec46b88bf1206010c42982eb06da16fc037833f176219b410195428cdb198c4a245958b2a0bda331c7031ed9193625585e90bb6189c33187248bcf18e499c45e591060dca2cbc02d005219d22bac4710c1a177c2a18f610aea12747b184ca89eb0e6c99c44eb890e4c9226cc0f916f9114e2f884d887f31c7c67987e087bf1dc41ef42e78dda0b9c456438f8f9a2f2c8599047108e11f43bf8cd284c7364442340b5821e044c05a422f801a1632106c28b218d058e1fc94a115ea4de46b140218042003c58981630eea27d457a8aa51622143c9e484b7151e098c9ae82e1126624d48188a23267507a61fa91d482db215c106885882c70084066822e80435ce41aa800f162600843ac8775019a05b45658ae90b463c8c5888a5d15ea05dc56d8aff2d0e1b9cadd8d6f1366272c510816302d207a498a8b5682db0f44440925d02c333440a84021801e10fc1aa8021105a17ec0b680cd159629047908ae91626355c4ca8c7b17d6288c2f29601270e05820b6c355105a17ec007975906aa20b42fd816d0fca1d3c97b859682db477c5898f21096e4d7a010cb1307f2003c21f8021096e2a3c1c7949f02da4e121c7cb1307f2477c5108b1102db3054a508fa880432c4c00794a107f23c842d18da91621003e589877b02da003c0398021071e114c2758f212eb237aa275c5f51c1d114e0b6802106aa0e3c3bd8d65001e2c4c1fc882f1e4239ec42b84b918f90e3e3bd802102da0d546b2844b001e01cc58980cd096e20bc9848a8f1cf612e42768be716220e3c4cb8a51146a5c8c96b438f94aa28e417083ff071e0cdca6b402196261aa401041d183a22ba2010c44b00422c4a212c17715960fac56d402195b61094588400f82da008400780cd096e13ac547400f82da0084007442582ee2b2c1f58a7680431dec1aa8d65084a0084390871f03aa12a42508ba10cfa00ba212c77b06aa35949848e7b099e13b43488a00801f0bfc0b6844b0ef613ac54784250b7a441c7cf8e7b094213b400788272612396c22944eba0fa179c90042ff8ef60084212416d82da2c4c53b8ef5151e12dc17f44258e421ab438f42ff82da01cc1b28b131ece20fa0b6c073162605b41fc822f096e2a3c59f8a23126a4d72117c0730a1d083634784f482db1dec2258073162605b4117888b104e20a4275866d084a2a3c2de8e7b099e13b418180590e3e1c8c88382ff2d720e34097814d0419109667f84252ed913ae076864d286d10962d18f21255a3fca117c4250ef60734390822f0b79109627588dd00e650dc212430386064aec883872089d71dec039801d0bea1b940b684b724d213ac73d84cf00b21aca372c5a909521442359d269071a0f9c212416d80421dec390871f03aa073435984a9005e1284a70816d24d2003c1c6416d889605b2359c0cd244e52ba0b6ca8f019a2c44552839b2d562b2c56d816d12651ab64dc84a909421632225cb1308961ab4565877b0d661b941fc8ae90e76262c0e8473b9446412c42b46e5af2e1f344dc871f23f21ed2371c5c3090e1aecbb585de8d9b3c84361ca5d1aee2902359c77b10fe47ea356c44b18591aa625b952c88971dec353844b2f320272225c77b087e1a9cbbd844a8d3f5e5c3e6960b0e3e489c25484a10076487c2c646918f9e441c5d0867da57656b2331c7b91075190e0a980088c57263c12e8b59233d179e442907c8b1b1ec43da858d0a710ae61c58c8b083a0ae43a745d9807600dc35945d7910a306a2eacbc907a64644445459b86b224c21e9cbc913ce222c1af801d07a5161e01d80370d5a31ca2c2ce150d5e198a226c58f1c29017602e8b0707f22c4c2c287e5089a2c440088adb011a2ba4316817700e616bc33d92ff151e524c6e38d1d132a1e3cbae458580ba0fe45898451154a1f942268b1100222b6c26bc08d09172ba4316817708b319ec6df445186aa5cea226c08d10e638549b2844d087e1a9c9cd444d8cc60f9c046801103610fe602e95af02ee03c4588809d15b6024c34785e1133a24ec1fc8acb0e362ba466a8aa5239e10fc1938a771e1a3b2454783e70e910fe60788b11013a2b6c347885302ee024c2f0899d127656bc02e83f915d2231443f8ab9105211341938a5d1e1a004c54790a50d4e1612226cd55183a276a1fcc0f11622027456d868f02ee024c2f0899517d6017466a81d1087e2a920c4d749180103c60788acb02ee062453b8069160e0b641fc84b715b647748d8878f201d0fe60bb832d05b201a44188a8f2926548c2cd83ff12521e4a112c98718ee47820c4c0f110a62c1c03995af0fca0fe46f281df03122a949e48225096e1092112c1770666214c9e48a8f09ae0b84508839b126a1e4a0c4c7e52b5e01741fc8de503be03c40bb807324ce0d545748d65279629740fd8337006e089415c818908be0e541dd8fad151e285417083ff126a0c721fcc177012603c45658af51062528402e8263096e2b6c8f08e932515098e58386e900e6214c547811d24ce098a0b6cc15236503c602e80f1154a228c0b68c7b02ee214c77b95af00ba1f9478984b90e9905b602e80f1154a05b41aa882d10a6))) (q (q (ReplayFast.packedGroup 6 0x189c41a87b92d1e3bba0cfcba10262136401ac81913fa27fc5478b4717be247c303835305c22c4c786914307fe3e5c01a8b3e808f1f9c22981850bee0564589835317421efc149881913fa2d1c5ef89ff123e181c54782e11e1a3e5c1ff8b3f22fa00d60458c3101a622f401a807911d62464456802f033e099481383790702042402347e786a61a74350803d030a19e42298b13103227f45ef8eed0fce0eec54747e7951e1efe204838b0556117a3dec81913fe2fac3a287bba29a4f923cbc3d101360d4c0c287968b2321dc0a8884902fe11a2229c3390b2105662d4864f0db9028e0c2845302b22ecc0518d408f5b243c40a4797909211a6234828924ed142e2508771099e337428380c50a15164604d8a5c8abf18b473b88390c1a183c13c8547021248f2235c2e32955115e63b85e1012e2f7c615885b22260c5c50e418b962a2c648ce82ee81d72a0c54991b31509005e20a838b04aa0e34075802f0a7e399407a846b08ae2444a37801102622d0c3d788490fca21cc43a88770f2e1eec3138e490abe158c57f852d102a27fc49f838d01b6005c5618c6b1581005e2968e65102a27f463b89ff127e2fac1c58255071a036c2e185c500b6062c8da8309002e18041b5859103a6391466045918c020dac0e98e451212125c3d68dc7155d005e02d8309064e06b429680a52a3a076437d92bf09b612744b188b5002e2ba45dd8c6b14a5062e40a89ff17d627f463b8b47140a273c49f8ae918d62a6c5368e6d203e0b640c588990b224eb23ddc0eb2cd91ece99b8a6e8f2f10541c680eb168621244398b0e8a5b1d6438f8b1c88af097412a80f501d614b40174225a03e025c11241db88ae08dc11c81f503b5135e0b684b7298d11ee391847b173d11663bb87f7089a49143a781f5011a00440bb84d715da2b7c5548459131e168a26bc01109ae2b6a357c3e728dd135e92284d7154919d60468ae88b0b18b422c444d8e9a11342c246638c8a3ce22b8ca771db22ae200cd0830031155e43a909f14010dfe0e98306868f00045ff42fb995e2122136d1cb2625092e33f8dea84135e5c10492b50f9a1c7cb05869f0aae550472496808413337c6fb41b38ae21afa073c3511199037e06f86390c6e22fa06fc839106a0ebc3e288be80bf21fc41440318e42071c4c7400181be2c4c3d98c150412017c0008031258a09b2018c2eb182a4c3c1d088390aa600c413b892705b64b42000c20900be19d41b680df05d6550c60a930f074220e42a9803104ee039c052891f124e0b6c8d58eab113e22fc46c89190366348c00095fa83672b6c3dc81ad15ea23e439040e7806219d448f8927182a0e8416d8b0f14820824987883900be0d1c84b8065216e09dc2a9889f117619240d988eb120233f469181bf13fa06545ef837f1d42039a0d9cc15261e0e8441c8553006209dc48f892705b60d1c032889f117e192491e88eb123233f40d9824b13fa039c5ef8ea084db0b6c0188c15074220e498785530cc5017e3578031924e0b6c1d082fb1c3a247c60a930f1072154c08a80310df6017c44f923d11d623643dd8347128a1e5c1bc837f027a010c13680e68f7730541d08839261e154c49382db05f600c437d811500be48f406f8675123e2c5c4a283ff0f2e473202fc927074238741978c150cea0b6c48f902d01be0ffc58b4031924e0b6c1d082fb182a20e408a930f0aa6387433a894500620d1c02f8af7225e5a82018c2db182a4c3c777878d124e0e8417d8e1d0cea0bac01895a715ed09b68d9806e806330541d08839022a4c3c2a9891f05b64314861889f117e23ac46c89190002092c3198c15258a4c3c48f82db00c62514073813d239a31b4018826c8d5f30541d088390c724c3c2a982db0cc5037e60a83a10022037c348cadb073f46cc56540df924e305414a86af0f665b841d08839073e4c3c2a98bb104ee009c4f186b50b7e192455280df0d221f22331c66312891ece33a8b0e8e9321f4bdc87488e7721f43fb840e8d5f0a5439d86af0e9321f4207821f2acd1abe3578b068e771abc583829510fa5ee2357c01115b6037e60a83a1261e20e42a983a105b6251437b87c301bd103e4358869081e4952354c6331589037e48f8fa70f2e037a14ac0110529037e06f837e8d23249c1d082db068248ec4a24295982a0a5233ac675182a1a4404682948cc709dca2986628cfb1a440d78c15074219f457091b315a119f63488c151062023433e4691802219d60d78b128b2b2fccb9b84b189621aba14acae9181e2b6a108c35f126106be33a86a90b2a22142f58749179a2f2449383a105b61a442d98bb1123e30547b7882718361d6439d8adb15fe06d40d781771572451c85b8e5907fe07ac00980df113247345ba8637122a24dc41d88a70f82084414a8fe68e931a443548595110a19d42f5892710560d7cb9f8af48e77249c1d082db0d660bdc5d8891f182a28ac52c8a531cb20ffc02f9147239a09a40ca80df112618dc47f883b0f8a06fa359c2eb135a4102356c32d1b8500c601880e68d532ba460a83a10cea2f5c26e4691865a05da33ac675182a20c4ab78dba8ceb2b2c2ca8675019a249c348888505b60e84414877702ee40a452e469187420b6c193835f06c22ec417b8691035a01a451d876f0e4620bc35445958b2a2a92354cb9f001a4a12348c3a105b6) (ReplayFast.packedGroup 6 0x2f3c424866917f9025604a88928fff17c42ed41b5836a0ec45db47f39a7230323f3cbdf2cd11f0e676821c86cf4fac6f3421d9dde20d2069c0d301a208741b347bf865e392a3dec7c30f82340a3ddcaeb169219ec0088adc8f2f3c94b728a5e8b77073485f4105901e27f45a3833903ca16ec082476593fa31dc50289cf0cbf5b742f145fd944617f2037c5bf0bde17cc5198a390c5a01bc4ca8c7b182a26d45118839045a4612037c2d90c5a197c83f919923a62da40378a21144e30544db8eab045a3e847f4406f812e0b64629911300aa0c4c463892911ae22640cc90cf05f20ecc0374055936a0152379c22520320b649cb865f0de61b9c56c88991c9e444c463465f9eaa25144688407132a26cc5108dc700a917566e381768b4f175400745978d4e29da2c8cb7511210ea61d491188ac73d0c3be83fa8ab33a3456345278cd239245fe8fa28a0f080c40344d9884a2c4a262c32904e624d439a446d8d1e4dea19bc765066d11a61fa8093256e2f0c53644618662208219bc4c303d6024c19b8d1121fa2674407916688af2b5c51e80931c05109e213885688a7024c19b83228857335451643df866e29721dbc42b15390e066c395e286c72a5c66a8a32863749b42ac822e8277130c99a813a861f05dc82f8ae8852705542c9428585c22a4213ed5ff1609097e3db858b1a9508861778a9082c300441e8887702c1067e3bc84c481d7461c57a4085a5ea0762023c3d124ee11a4638403588a6026c1a980350022011c07583d1010a1642075c453006a011c05280eb033d083ea288308833f20644ff80110a4d062e155827c81d70044023809b06a6136c0c285f710fa062c40c819f13fe27f41ca8ba1182a24fc63b85a901d64e3c36782e10cf2189c4a2883915be2984567831b0c1e08840718574833f004493b81e708d2118c2cb95a924aa1b7a0c5c3bb161905661dd83088193097c57f40a394ba42c457a404780fa0d4c2f88cbf29a22e84253898f2882176c92c830b17821564b058627072a20644ff8c15008e0b841424047982a251441c8b0a806b011c2d98047006a114c1a980a509b62c4c051881913fe27f45f580c902b25b6c0c58fa717be2d1c8a18e4f18ee4f8c61586f70dde2284463896b041e22620c5cc7717be30ac0cf8ac303162bb20cfc6851ab6314a0c5c2e505c6393c05282eb0c8e5424202831711862cdc2f188d300da11b20acc819140e26dc4fe89ff182a30e4210815903160b840cf8285872a0eec41c8a928193206450389b713fe305461c89fd0842136c064839517420eec297828502b220e462b818a850b20644ff891f0c4e570417083ff0f320dec33c80db0c49032640c8a07136e27f45ef8c390842032456181590d0a3284ae09387286d03260cf80c900b60c22064c813103227f46158bdf1c9e27fc5f58c7709b6171c243854f050a0b84ae084d905260c3c1ef80c90e3d0a4e1498405007a216429a87e529450c3e17282e3118e2cdc235846d09223812142c81913fa30ac5ef8e4f13fe31dc5a3914327c63ff446188a1166e25744b5849d20261b9c107c0971f5d067e40c89ff17d62e020c5c81913fa2d1c5ef89ff182a2fac8be914303162bb46158745107220d4af7948a831720644fe8bdf168e450c8be8a07136e3f4c461895d13fe2fac9f192150b861a14238915108ae12720accbdf15862b3c3c1868500a9028e22980351032281c4db89fd17be2c4c052842109b6028ca848405080e2ba477b8acb185618ec31f83b68147114c1a980a300b632fa051ccef159501568898dfd1f65011e01a84530136136c02383cd29a20d4c05284210146015414288cc808f00d479084530136029421084db008e2064051805513fe0b4c20482ab24e6149a02acf2106a60294210881913fe27f45f58c15127e2f7c02a83d1014642fc65f805b00f205640cf86270316547a0cfc84f183e216c4a496c8831733bc8b88ac082b32bbc6278e1e8147206450389b713fa31dc4ff893f17d63c840458a6315de2b846278ad1152a416c5b4831b06c5022e3cc8a8e80ab204c4438b130f32216c1f38461072a0eec075404788a6026c1a985f100fa2f04a688cbf2cb60e5458984a70bb6263c31394412c02288c5108c39182a205c41c93e8806b114c04d81850bee00d40428055005a14fc2d4808b041e19e42ec82d301460d4c1758421103227f40238bdf06da0eec588845f02b20f9c42d91a282b320644ff8c1517d60562045c08500aa16a429f80350bee0614229835305d6108440986270cbe158c40c89ff008e2fac60a836d0116141c25c818b02b320e441a87bb1595022e1b6881913fe24fc60a8beb08421d640458b11267220d40ac8ea715824f94084860e82b31ef499c408b96322b448e387bb26710216441879680ab17dc5d094d1006a061422983531032011c84c8b13103227f44ff8beb15962b6c5ef8e4f18ee1a3c8f0845701162be404280d2808f27f45ef89ff17d62c4c023808b01a6016c02a938323aa2b0202acbdf00aa2a148d88a9280ab4254776404798ee2d1c78691e1150900d62fb81850fce0564229881913fa2f7c02380351c9e2c4a023c1850fce17dc023809b08a616cc0ac8ba123d2067c01e85a70dba189c40c89ff182a2fac1a9909900aa016c1c085c5159d015618780d3129201541c84381ab1a)) (q (ReplayFast.packedGroup 6 0x151c0848d0b2479058e70888c681eb2ba407a8163034106a60348252834316fc0668adb1062003c0108a7700e60b6431e8a410d6601a47c58bf123ba1c0c57a416383b606843ba80f515d22c4c41885bf0c7a24c40b180212a5a12dc0d484d1099e0bcc42b93870fca1d3c6a5825b03f50bce0399758835339743a6875303521f943fc90a9096a1e920edc0f50b7e003a0d0c0f515d22c4c41885bf0c7a24c4a878021096e14aa07ac2ff05e60dfc5748b130b7e0cfc25b8adb0cfe0bfc17581a10f020d7c0b1819f2ad620a4416840b2eb2215c9c387e50e9a133c27c80f503b60e320b1cae90c7a16fc418816286ff2ba458985bf067e12dc56d867f05fe06843c0863d06fe108416c8d590de62ca45208af10bf625ac89e89b30dc50dfe17f82f3aad60bca19fca8f05fe2c4c2df867d1442413217fc1a10b7e2c4c574956b05fe12dc54789310c7a3df477f8a3b05c244f451042ffaad62ba458988310b7e2b6c33f82ff2eb2216c1f3837f067e42021bfcb130cfe580219fcb41077653acad642ff95b655ac3c08ae9162618f441882ff1116355217fc67f145a2dac53342f385d62c4c574863d12620bca0d0d77310622c4c574863d0342222c742893108560bce6d98b6c83435dcc3c08ae9162618f41af893105e60bfc95681a11a26580217fc5bf019a1362179c5bf10624204118c37f17da12a45d041a1945a32b4a3c40ff80220bfa076c0ed0fa255042cc405f85e650da003c007011a017c1188a8f162221fc53b907102ee027456d93511625001e1188a8f00be2c444b8808d162611b437d80ff15b62ae438d8177067e0e5c16d83ef159619b427b8069124a24b48028bdf127a2fdca9883790b8e0384071860b0342122442f8895000e0a843cd8b370fde1be2236c05f04622a3c16d808d16260fbc588807315ea05dc23688af20f22b2a236c08d15ea2c4c02e809d160e2b6c374846c89ef30843364231962225c4353823127be0dd453b82d915ea2c1c0bb8ab91596125c374806916c5017e58889710d861a9cbad86a714ee4f7c1ba8231159613dc3dc86d1157201cc43f89170eb2330c02f835f15491b46046887f1f362b6c9ef80730da22c4a48bce2b1dc652645518a3f183a47fc52d46d1953e28ec99886271ab11b0e5888971151e2a9436186d1011a03bc56d8073162625e45388a3b065a56f404991548e5f175c3b788a305991b46077913124ce1cbc1aa913110fe175c02386d10306307c428472f80e602345898a3b26aa35dc59d8a568d8703bc56d872f2262499c0468b13151e01cc3478b3b0d851cbe039887f122e2a3c565807314822ae437d884d10fe125c4ba8c1d293229dc034872e92eb29dc8ff8a5c92e301cc588896d8bea32e43c0808d162625b44b883e7108a579a4b8c8c50bea023465c878110fe20ac193896d190e213457f875916262c1c52e8a771bf607ac16c8e1692db0234462887f0bea20ac65c87810eb22c4c1b286a720e22a3c57f8b072cf257d452e496b932a31ec5f58a230b8617142488e7c92bf126431885c292371a548898b36922710b468145738ae6399a44ec91b1e1920be2f78e628b4f1dec27182110b4d1f862f7882e8d0f00443fb874f0e9a13442678d4b05670acc34347ab9ed20e1a14aca4115d229dc6e382951329134e00684d328d51e1e3b787f72a2a3cf46f28ebb27421ebca0f81fa8d9f018c0358b4e8d7b004444541f1913a07c218ad0ed13960c5462a45b9aec643da055c411015514364ff89fd228e2d1c6e841e58ec6079440d42d5abc6130c3f28c550f62077c16a450586a64b921b9cab127ae2b9203bd3810bca0dcca1085b30a0a52f4724825528624d342248077197d14161b987cd16861f4c78a807f122611248da894924e51336a108b0f099a143440a89fd18ee16cc2828ada8a1b4e0458944cda8421d640a7905c87b70f44056884e829f4e042f294210f9a5e5c38f84ad094a2ff43d5858d1d3e09fc724412990821984094828f005e27242b086db029e16d44c783db18264be404043db8db6053c094802f0d9e01f405e83db1e96104c5cd8efa820319a4724865716b60404143432b9092395c0a8415fae6e21ec2288355290a0a4c2f7878717e610440af86bc852721ec0468c092e860a4c97f420b83720b6419582f51306249c3e3820a88b322041aa83d1008e49440938150846b33cc38f8511046a33743f042358e3e144428687cf20e503162dc81d30b3608d400f80c5262100c63be8459099a00c211ac1d30efa0d64896823492bb2574703493b8ede11445e68c1b248e24ec4d285cd1f3925762588bf292771dbc5a5456399ae158a0afc58b0b1e057a45bc12b116d197e5d68c770cbd200e01d8803281d1aae3558720926f15fc6814931833a2ba248aca370cf628e2484c4ab21f123e612e898e86b70d6c460486790ce1482417c4ab13ce1dec87c85db1c6220ba38dc6610bd621fc38d92d9285a44e2476c4a7241d237e92a86e0919732c44c747d181da1f42460c07d2882263a45ec7f90f6d22e601d80371b5522d64408364914336dc56a442b8856299a443c3d1229121e651c8093135121be2ed8e492b8e263a433c957166d20fe03e835703a60c2a41dc825131d1616520858515b520be061801c83570a240d5482583ea3dea410d41b131d204eb058724901b) (ReplayFast.packedGroup 6 0x52dc3b88723065a21749cc841b0f2e06b462d87b909621d2c15e83330a22007407e807b220e202c2088415067e2c545548a7b15260e5c4aa433f886e1ce2199c14d02a6115402d879713721ee466e85ad041a1b7c1c8873126d210648a495232a7d0cb6255898f039a1c8a17fc35127950b360e3877326f9015661c80f100a90aee4ff893f182a18b473b879502690ab600e82478ef617bc484424393ee22d443241fd848e1b220f7d3570a61079e001968883b707bc1f8831c8307282445589fd168e0fcc09b843481633294058417d94862a445668add14f20cb48af411d866a0b644ff892705ee282445589fd168e46b4b538edb1176010483540fd983e01ec43740fb8a3218c430640f1940e26dc4fe8bdf0d1503a63208fe081bb09747328e7f045d03165528aff011a031458940cd811a326458940c587ea131202fcacb004303a401080dd011a2c4c2df80c506aa55f4442805f257a033456d80f1142a31ec347841681e316fc07480c506aa0374442805f257a033456d91b30b7e03a406e80c506aa221402f92bd019a2b6c04680212afa2c4c347824101f5017e57a80dd01d203149338759004255f41aa808d1626017c56d863301e201743c68e130c6646cc1ca8a411572125c62e868f0b861b9c4b5898723e64dc2078c6331572125c6c0922880bf031407480dd011a2c4c2df805f01e2047202fc885019a307425b957d06aa017c18381e7030656b4b56943680bf0f345d083cf2b1a14bc02f80fd006e54040be411d8b7e12dc07480dd24ce1d641aa8021011a2c4c777811d138216940d68307072a10ec41b411d8b7e12dc54780dd011a2c4c5118b3e81db010418f40c581ba023406285bf162601cc57a8a41154a4f242878333096e024c547811d1e1a0b843748933126a2c1c8188a230fca135a062c0e9004203740468b130b7e03140ed92970ede4c0c73d84b914822a949e4850f096e03b46888a8f01e22c1c63d82e107361e4c9bf41db80e6037404685bf019a143a074c0dd01d2221415d80dd01d222140468b130b7e076c60e80cd084a29da0edc1db00422d4453b40e99062037404685bf01d103ee31980dd011a2c4c4d18a15144603ec41a41db83fa2b6c12180dd011a2c4c2eb82ad03b5090e0fe80210b7e08fc12142bb8bf23d1a121cadb004203740468b130d1e01cc40341fd804216fc06681fd047f1dbc16641fd8b7e12dc06e85d7151e0084076808d1626017461485bf0cfa29da0edc60703b6299c2348a2c83b70fac25d8a30804320c42df80dd011a17d40108a7703b607f454780dd011a2c4c0398a412ede2a920fec8310b7e037404685f50042076c547849f14ee29740bb85bf0cfa24cc06e808d16260d0cade41db81ba17d404685bf106212dc0108a7701ba02342df84d8804330d401041a383fa07fc9ee82bb1e31058ea75919e827b144c93640f58c860e4206ec13d02c603d4418893103462a3c2df8aff00e6290476b8d1d08a2521437380dd0bfd068e09e80f500222ba4149807302b103fe0088adb147a28b451586b303b628ec0f582d9272e251440888d1115a3884a9c89951346261c261841716d2183480f979d01fe150c7ad9035147e068c121823f0a35076e16c93970dce45b40dc8945119e204445695390992242c4ca89cb16f624bc4c3849916d21b64bce920c82c704f403980f50b7e058c22894850eea17fa0b1c07301ea004457481598b0a2a9209ec0730b7e24c441890808267177c7a79366820f0d2452e40f5926216fc07a8ae9020e2b6c066876f096e2a3c0998b1281db033425b80ec826718f49568eec820f03d4574863d020e04cc3b792ac82672ba431e8b13020e288460a88350cfe24fc3068547107209e43078109144e26dc5118d8501ea1bec099846f004e258c24e8e33263e2bfc2af84e11a8904ce0838a23131652ea083cae9162619fc07a863d0266041c8d885c300b6121c58988570fca4fdc6f5960100ea1c7c39287b10efa26e41aa8158820f2ba407a81330c7a041c3dc8ddf0b31041e589867f2226215c42d863d1cee41ec5078579123a183c09e8b3711ce3bb42e280438086041c0724133962619fc31e89871316247450a8835107203ee13c860f021218342a3885b10ae444c09e857916ad03d607a813303b62b6c17f8ae9162619fc210863d01f6288c510898b182a24fc41a821d1072183430785470f1a042413c923d16ee2ad445f86e7129623447ab82d9076903ee5748b130cfe18f442b87e501f6261c4c5891d142a183441a833f043903ee5898ae90cfe215c3f2863d01f6058c4d18a150c1a20d419fc5130f721eba0b1cae90c7a2c4c33f885701f61e34751911302c62acc57892c3262a170c59b848912ae2564290860d20f623f43e48a1904f220e20b1cea30cfe444c5bb8ab50dce4c540b140fb81f62ddca6c42ff95d2076c56d80f50e522c4c33f863d05fe0bcc3c693af130e3a8c9b842ff9446262c9d742f380ba369c10e41db8b7e0bcc25b81a1951e4134589413395d22c4c2df80f502662b6c25b88dd03425ac2099c1a1162618f433f93d103b62ddc4c38beb131624744d98a150c1e1afc41a8839026609e48bf41dba5b62a5a0d0c63d144230540ed81a115b5076e2df84b7053d068631e8b131442305410e878d107220d413c893f1446262c33f860d0c1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52449885b315b642f408f80090072036c2da926d063e144c30a89a318f607fc2f785f30b9e208c40f84d5057e0c2c96f8753082d07fe018898f217a036c2d98adb029224c493685130c2a268c63d8e65023e002401c9227063600dc02985db060201f4182882d2d8a1d1c0ff8c352c250526018898f217a16cc732811f0012052418d81550bd60dd436e86df110a037493485610aaa49b206ed0bd1cca047c06e4227a4b6215a0a9d13f2a2e0c82037ce030bd6024c0378a2c80eb43ac2f0405380623c644c74031931e014c2da83890b66190c015858d00625084b3581530ff201d4b954153806210342d98b1300a6190cb358121044e2b6c2da838901b62e6412f85130b0211a47908615127e28849c3403180a60e242d985b50c8600ac2c6815308aa352c12f94e1078a00c2029c3e70b66014c4c7825d233e0c6c127822f24da4c14a8290010aaa2e4c01e814d08d206c2127c5b3131e467c18d825d15b61ee45ae8b11049e10341df8443280a11045898b590ac21f945c986e1055f0b2c574424f931e467c5ae87b9072a097400680530b660f9c9a4824f055e40f43fe825f00635cac2ce80310f0d0abe58889312bda2c4a127c98f233e2d740299349044e39fc2d9831b04ba003404694e10a72352c157845508d2093cb95807b0b550c6e12e925906350f1643981e080a716d41e283bb2b5a467c02943c58b662b6c3538b1107ce263c47c919f072a49a41e2862b0fca2e4c22a814d082a2c4c42c8a21182a24fc22f831b24da144c2aa84691262036430644698bd61b7222fcca3162111569dd91a4889b031453b40dda692037221dcae715ca1bbc78b443795d22c4c316867f05e510967c78424885f1fdc2264425a23647520a8ceb702a1107e511898b03a30744565441b8c522ba2207c05f162103d607a838a88170d048a240eda1ee0b7c4a240bba5d202ea022c04501d90fe6618874124790df61f79241085e239c44b826706f90fce1f78bd50d6e41da1f5c705193902f645d911511ae02f21f0c07d2a390f3e39b85e2879b1034a3743b5878221dc206974310d6186c2c9439390ee149c1bfc87728b50dbe13c894712fa27741da80230226043c1b787c886e30eec186830906a207621b7c5cb092e06ca1b4c6410f82379a1a4c42d167d0406335810086872d0c4209408867f0b841bc41559cca42f40aa811f00110cce5ef8b47065b450c9f942fdac2e01ac38582fc863f49a42568820863b130c16bc8c323b6139a15ed4eb23690ac61d5841f05b2471212cc2d9228508d63cf87a10dea15142bb847484431d9440d421f8f8a225a10bc87d231a087c65d840e841b0d4411840b59032281c47080b506e1005644b801482fb1b9c247873c82af0fcc59b4123a4aa223a069d2ef05c60c72068c3570efe1232067c11322c1030e04c831f028a269a05ec5c72c2e01b2040c81913fa30ac3a28b56809b01ec3b880110102013499e8411082a02f459181d321aa16f425484a100a60c3487a828f28ee0f8205ec07b0ee2013499e841508220f9c05e8a4114ee2a3c9f68b65159502f63b8804d267a10540408411029a055c40083e70036004403d87710b7a02f4029847f0906032c28590b50bee16b205ec07b2ee657ac00d936900221dc406780d10bee02f4391848709da3edc0ef8bd3159a4f9c18e8dd90b8502f60d682171f6e12e405e80c310322b7456693e70f7629e45848aa70bbe0e5c63d8d2e818727f463b80c30f76177a061c9ff124e32443d98d07076d01363b884b100220f9c03d836f0e9a3abca0081df03ea133c0ab814d08221054029886901a60134bb9801b0185034e26784b900f61dc459181d321aa44ec9e58487254613b418683271082496415886dd0b46170c4c38b471085030e06780d3042e13b4391404d882a10443a684b909620f9c026915329fd02f679b8220809b104420a801107ce013404682b1017a29ec522934f16c902f65e89369297e05f4b16881913fe305400091b314d901365e8856d009a02de0108b10809b2f4416b85a326d2413c026817d19f6394a040c7710fee067c1b7874d082a07d4890407b895652dc3b8872318b638c419685b310ba26e49cc87e500f602dc43785db276a4f342b386730fee020205bc5ef161e17bc2f4877109561c8c718832d296e21743a987970be212e404fc5b3103227f463b85df0bc6024c48a40818f72189c9da925902423e0c83e8391152a36a4549407b8b9e38c425587710e460cb44dc81ad18b601ec07e87d704860074828911f0f2e0af41c989790b624da453b805b2a760be45c494f080f7173c02d8e310ee212ac391832d137216cc0d68c5b0f7201ec11a801d01863f8c15e833280f7173c3b8832d1c62316c03d808d0b4e279c0408365018602fc05b8259220d01ee25594b71c621dc4391832d10ba4e648ac85cf00b6106c2da85b3131e316c3dc8797057a0cfc04087cf220e386c106807b0246027c1b493692a7e117c5df8a768103173c71884ab296e1dc4391832d10ba4e6420d85b3131e316c405947707f2176404086e5017a39aa19fc05b0ee212ac39189b9296e21740d68c5b0f721a1c401947707f2020466e8511017a0ccc92a8e6a86671e5c1998b0f10323b144ff8395182a0e2c4d043338f2e2c5453d8a6105b22fec79f42bd8b9e174c02d8e310956) (ReplayFast.packedGroup 6 0xc402e81511ae22ba44988a5d02ee52c469d809300222b6c4fd89d082a3014c57f40a181422c4c0088adb011a05442458b1082a71a9c0a441518d4e0044046803100a605262a09294814300c4050800707ea2c44353809d036102861fa8149144628a449489351156028453b83290e6a0ac2050c3f50292288c49a8c7b014205440188eef00a60d6c0a98ed90559054e1fa8149144624d463d80a102a200c4777835b00a6007cb32805d2a8a0564498824082a300c4777802107ea214c02984b7158e3a9c39a8a6b2c6e00c4029971f096e5dec62340a187ea05245108c15144636140108053006202840a88153096e2b045648ac729ea20d441b8f551cda19dc31c83ad05ca33820a9c03108420fd40a48a21182a2cf40508a231b0a014c0a98ecb14e23b64a6f415387ea05245108c15167a05440508a2302a629dc0acc5b30bd6361449a83f500a600c41ad859b0da6115c230936e82a710841fa8149144200c460a8b3d02a202845118d851062214c029815306b60f4c583843b06c6368457f41539b0a24d41fa842100a629cc537846108563fec5244151806201720a4c053006252a2050ca21182a00841fa885300a600c441a8837022e0eb405084b72e3e2b0456494f50cee18dc28e8f5501eb11ac45d40a19442305441b83ad106a045c1ca8627167a275c5118d8507ea03d488180a10bd617bc4988053048102863ac80a1105903d6313885300a600c41b6939514e629d453886ef0daa1f8433b8a690a8a130c681829d18790286029835915ea1f84aa2408980620562029c08902a203d43dc80a100a61dbc03d8599094a1aac5a588b903f502860a480f50f7205440188eef1622001c73080a11091052601880f502923bbc58887b900a62d6c3348847000e054473080a180e602820a4c0f50f720544044805300f61dbc2cc8721094a0a2c35581d681eb07fc3b7805300f60544044898f202a07e47ce84ad0b9a209c41680f5280a112493e40f583fe1dbc0298151011201ec80a8f9d0b9a209c25682b30b6a263c355814902a600c4113887328ee5da407a422785722d6c445422585b20aa20ffc03103fe0544044805302da01cc12141ff80a616cc02981ff10ca054c588893102a200c402e8adb044a21ec58982f310ae0b2c77c8e35144629bc374968c844b054c0a8852a83ff0544018808902db330c0aa4159886e2c420a9c0530bd60544044815300f61cbc242930882a700c40a8808902a61d640aaca5d160e29dc3388af482a7014c2f58151011220b4451848482a3014c26e805302a201c40468b1302a659a45118c7b1aae05da0a9c151011a1a3c58941518d4e2c44029803102a225fc1498b1300ba3e6c56d82af0f723bbc3b786c482a3014c57484dd0c0e014c3538b11011221c40ac413d9b8e28c206ec9311aad0226029877701123b6441d40898eee014c044835f13ee20ea037c031162224c402e806f15b5022602987770112219441d408980a61ddc06e813d011a2c4c018805300ba05240b68a21182a02245888eef106e0e543bb898f057207d412b9242829316cc029413d81121af402982010b5e022602982010eee0dd404480a101bb01ec41d40a190e62c4c018805d013a05b4511893510f210ac16c8c7b15b622846e388d10dd228fa044c05310ca014c3bb883a80a72b2c0108b11000e0374439805307ca212c1ca802116221a9c003815114ed014e06e8acb00422c444398619000e3fbc01886a7096e014c19583cb00e644241b280a1011220a441587752689037656580211622001c25b8031027a037444083c10656112c21e40dd954a2b2c0108b11000e2c4c018805d0d4e12dc06e413d96262b2c0108b110d962a9456584b700422c4435380070062017406ec3f5083e2162029cafb06ca4af2018c0530062001a029c053162200c601080311595014e0a48e610d4e00c425b8adb00a6189c13188731626037454c86291539014e0a48031096e04f4029887315fe259c2d04053806212dc3538b1300a603761fa81b080a700c425b8adb1626165c16c813d02a60524730805306da2a6454e8aa1044a47f40aa899514423a6c26b84b90fca03720aacbeb128a170cbce848708e2166454f8b7712d63c0a09ec153006212dc0a48e610d4e29dc16c813d10e621241ca815082a700c425b86791e4238544398eb510d904f63948b13027a451c510966882a324c4039953c82931a9c01884b716ba0524131854102a10526018888110e61a9c25b8b131e46107cb34413d9e422c4c039966917a2288c4c5893518f613c40a985e120322e1a06ed1830e99014e01884b70b7900c601880530fca16cc56d898f1cca42f408f80db02920374a1083c516862c4c7c1926d02da144c82c8a2081bb0524018898f217a16cc73280db072a055456d8053162224c409e80dd2e6e2c4c11381ff24d9089e3dc95cd270d07fe58989310fca144c1138614827b052449885b315b600c44c790bd1cca036c1ca815500a61f940ff886d1626215c5108c15127e117c09e861483ff00c44c78e6524d209748ad8149162224c42d98adb217a036c18d811f072a014c3f281ff0f72441c2b2888b0fee08bc2ed83052d8a068c61a8837142a283c6c2891d06e61b04307422f9622263c2f785cf10460afc1858837198606b4ac08a1483ff00c44c78e650786)) (q (ReplayFast.packedGroup 6 0x3802039c0dd1471017e1ff81b080bb001c029805d04021ddc92286cb11462c4c02f8b1080bb017402980312a5a2c4c43d8073284220343dc805d001e136c0b64073806254b4589808d15d2004456d8073162218b4ae1405d800e014c3b7800f09b61cbc281805d11022c4443d8b1300bf24c40038031151e3bb45118a21126a31ec0008a2d056e3c4a02ec00f09b6001c029872f0ede140c95e832700624da460d8b4b03be017c0418a8f011224cc02e80010cf23c841bb8b108113003c26d800700a61dbc95e83270062306c5a581df151e3e5c49d8b1280bb014c0188a8f126624d40008a23162250841c9805d1afe2c4a041c7b3145a3ba46ab405f80a6001c3b78c1b001e136c5a581df257a0c9c3978031151e004458983ff1f2e24c49b640078396017c00386b5010629ac0188a8f05b62b1c00780531e5e33c44ca89f1128a00045648559162222042b14083800e1ad402980891626020ca1081488107020c588408980622a3c1ff8107000d020e0038adb15fe003c0188a8f23ee027453b400780be2b6c00780530112020c574808d1626001c5358a7314ea1a3c45186ef0eb2187a044d3d900a5020e0418a77000f0234589800700be2b6c00784db00a600c45478001132a1a3c0448ac71ede105a044cadb011a2c4c0188a8f000e00044ca92d3001d020e02f800f00a600c45478ac314de2b94a108b11126200044ca8cf080bf014c0108b11110216fc02f8af518360fec01080070b7e00c45478aff03a229dcac58b0680bf003c0188a8f15fe05dc53b80691331003e55c808300a6003c43d808d0142017c3c087750112436ca198b11004224c405b40898142003c041805f0eea1e040298031151e103c3f48111011228b4b718d1c8113023408880b700a621ec0088adb185e28e431480c480bf014c43d80890222017a044cfed00a5017e044805308a221ec046801100be2c44066832b072a54f2066c053011a114402f8b11239e0d7c044887b085e3d6405b86271b2a0316029887b185e03fc0668a3a8113014c228887b011a00c454787b3124228b468e90170b2a5b8a041c053001e02340088adb014200c454786fb23221dec228805f16220dfc0418627159604440628a2d14ea34746ab86f70dea26545f5893f0b86171407d80888223023449840c5811a014c228805f16222b2c43d8c2f02ed017e0188a8f004224c451a8a6b013a355a007c0a11626017c0078031151e0ffc029877b09c646441af928d162200844988a351cea2f0c3568adb14d608c40ba405f814203140888b110142017a088cb1300a600c454780ef118a1fa436586cc818b014c20787e912da4d040188a8f05c237c205bc031151e28d42ac8d1c8143014c0188a8f014202dc558808d000e22144f080710bd62c4c4158a3326d229a41ff8327000249fa05bc053006202dc43289f710f65cf205bc5ef00a602dc1af8361003a091c33a80530bde02dc018835506be10845478b1315d2001c53b8aff14ba0e841058af4816f014c9ec882a814306740298031151e02849838b1307fe216c5108c151572014c281833d16224c1c35a80310f0253a4a6885b3072a2f5c56d40a18d6a014c0188a8f016e2ae42f780c501de50844408c8710ca041c1f383ff0141041e35a81b0818b17bc0298031151e1ad458880c500222b6ca428294819b1b9c51e40c580622a3c5898a4101260f7c44e40b780a60d7c4178ab881434a54589409d80022652044c0611eb5020e018877b0d3d01be49886be80a7014c0378adb00622a3c1878aa480df01cc0088b1300a601bc0ce8031151e5d647f9406f95d2014e08c85b300622a3c0468b130bd601bc0299263154a3b6456d83ef0849014e03785eb011a2c4c0038031151e014c8c9820111ba4da419385b315b647545118a21126a06bc5bc8a2c80df020c52e807300dd020e552810702ed01be0188a8f000e2a941cd808d162623749ae8933126a305448f895314464a9414f89ed086a1cac8ea855302220df2029c44d000d00c6044809d162200c402980a1019a24c402f806f01060baca58807314ba201c57f875f07a62bd204ec0a100de02240418031013a063442240a181422a92037c0a1154a022403783e515960f8c05b406f8112020c17580a1018a17cc0a58aa5019a2c4c2d9806e829703142f9808901422a941af888107c6059c73040c5811202840298031154a0d7c1088e01105a20bc57487590a2d02260418053000e0314010888501122b2c1af8f32811304642d98053000e020c062811911461d64175803101123bbc0aa408995b6014c0038083018a04640448885011a2c4c1758bc914ba1a3c283411980be001a044c083000e008402980c513c22b2a041c0a1154a020c53b800700420462041c0a1154a165c066803114ee388c0a581d30112020c56d414b86aa052c4168053126200c4066974082972c4401080cd00a600c40a58acb15d217bc218414b819a054c0188053162224c4589802100ba2b2c0a5842682a717bc0074151834e1d0a066c053006221ec206928e8143028425b80cd0042001c0a940cd959602860a880a10842014c018805d02b2075c00380c5019a0e042b841d781421bec01881590106054e029803115d205dc039858519aa2c440a98b1282b300c402e81510142056404695cb1625056602980a120ce) (ReplayFast.packedGroup 6 0x31dc4c7819115d2474c33d8b070dd23bc46a79623245e06b40248893039623fc1018d57062e266c1378a30893f20744fe8bdf16261276552868f2c09126600690d7001600dc7588256892b27f45ef8324891b0084245c2330ed21224589448180fa17b424085da891307fc40e89fd17be0c9426e4485a6ba2a3a041c15f0105118603e846089070844240c47f245511d6b36807f08e30c3418481c5031911b62d087f71a7d11a603e83c907c20cf496f81071ef60762230c4a70ffd103e0af884a82eb05d499a8166828b051496543f18cfe37ba1a0cdd3081e12b472494ec82af0fc40ab411d8682282445583a9023906ae03f824d0ee62fb425684a5005e54940fa81aa88bf1e8c3cf87eb0a3d116615a87b488af0eec21e91fd2cd600f407c838c88ab400418ac2552b4a59ac18a95b288a318fc31d916e838f071c226c1f52d8911260c284492cd611341de96fe889b111415a9405089708bc0174449856e111693682b0887b1fe421e444188821eba027c1850bee013a221d05725d1110615a802e887f2f7c6158e4f166d0b3638687150dda09d4b13422f81e6467c158404f80363b0476a82cd009e133c117443d856e1eba10cc9fd17be19fc316805481af035c10c86de868b084c197c32f067629dc1368a408623178418888d084630bac1a28230887746f4010443785720b2c017443180160142214c6f5085110be15f8c668857120483744298dee1b3a1bac87525b2410c145802d06ea1c9423f84ae884f1bbc26190ec884b0c2418681d30319107e252871e881f1dcca3d43df86320f7a1fdc309060e0f96a7583d687c75ab495843df860a00ba1ebc3912d7205421e9c03702a2095a1e4c3c721d10f1649f905a8787027457a43a194ba1db455c438990ea20f21c0c81913fe3054280829e801f36d400743758ee2155a04ac8ff1202230c1eb85e1245e0252008c7f710ea51640088bf283f70acc0fd87b10f6e00343e9858b06450dce314809c80e31d84038436b8efe1c9a1b2c3ad112d0d861b0881486c71c7c392877f13710d863198b348197097c7bc80ca8663025c44a42fba6d20f0417d42bb93fe0aec3e08c3e82eb0cd4198817486bf1d9c458435b83020b2c36e41338cf604ca0a3c2d9028d0d66347896a86ab0174b674129825250521a7c80f0cbd029e34280a6867b00b4a43425f9002097a19cc8771019043643b810c866f00a43ee432b8c0e19ba004c6070011002e303800a8653181c2de43238c0e14e2190c6070a790c6eb188ada8633197456d43158c3a2b6a079c0f315b503e607c8ada861f188c56d430b8cae2b6a182c65b15b50c063508ada85e71a7456d42cb8ca62b6a15fc65115b50ae63278ada856f14d456d42b58a5e2b6a158d43715b502264078088826718a409941478652051a012c54f004900ce319803280bf1d7402f42af975a5b7212cc32f04b104a60949298855b203c2c841e586720792075c0eb004107e607781f8855320c4b5d42a5abf6008214ec66513910a561478654852733d40104285869e3312131c75b0d61097e01d84d284af1e941e4424f86ae4bf2123c3411f0d090e43e854a821b0f440864241a4b23a4211fc5e91cd5032e3b880ca84672cb401042319e4a05d2117c4a1216908a63128ada844f1fcc40c833b1479001e00395ea8443001c3cb4213800e3efa108c0070c09082e003852c8403001c83241ff800e41720fcc0070851075e0038d4c83a3001caba41cb800e366a0d8c007297906be003929c831b001c1b54177800e22220bac00714bd05b60038aea82cf001c553415f800e22320adc0070c0105660038b0882ab001c4474153800e2aea0a5c0070c0505260038a78827f001c5214123800e1e2208cc007160104460038af6820f001c3c540ff800e1e12077c0071639012e3068613027e012a066d0f717060fc419140c593fe04d461f408d898e02346a940b795ca2c0c316969881433dd481c409d8ece125c6f1408d854a1fd2044c6eb0dda0e1a008c0111c0e056c92a8c4d056a40e45b384811a95017e3738b310986017a039c2c31aa101c6261822080bf251418a405d800e50bc1098aa680a7001c029805d26462bda02ec00700a62bdc82a8a8910361a34170850c80a7001c373805313fa1a6c14292811485014e5a38c77115a210c17083191b962a02018c011004220644ff8c150d2100860038b0e801f001c5f9812328dd001e029800f09b6001c010805d011a00c4589887b248a24ec0af403180a60084003803100ba125402f8071151e0ffc42d8a2318f601cc02f8031151e0ffc42d8a2318f602242ea8ada811b0234018805f151e05dc5838cab15e90236003802100ba014c1aa876f1aca263a044c5b30041017657f800f00ba0cdc0bb40838466212a02fc053000e0084038893080bb00c4547805f16260ffc02e405f80a6001c43d805f0dce270c57a405f801e130c0298007004201c449880312c722a3a02ec053000e00840388ae92e4e003a010c053000e0d545658021162210fc1e8805d060e1c64483405d95ea001c0298acb00422c4421f800f0eb20f441aa8c5d0dce1ba402980ef0232001c57f8b070d961162003c05d0232014c04180ef000e2c4c018805f151d020e02e840e800f001c029924500ba003c26d823f01060d84222408380a6017400784db0452))) (q (q (ReplayFast.packedGroup 6 0x47608e8af482b3014c574411d810605249b4872900a6001c53b811d154a1ca440c8a09115627f463b8b4712622a3c2f083972f3e3f441738e39012e0a5c341411d9032282445589fd168e27fc54e8a87128a066c8cb90c3072e3f443758097052e07c2020c397103227fc4fe8a0703060474493891f08ee3e9c5a389b7040a0bdc68680410d9105260108149131e0644001876b0106014c003881913fe27f449f8b4718ee05640b58a9f15c62bc480691d323ea076c7a8416b8006014c4c781490106001c40c89ff127e27f45a38c7702b203bc3b5816b23ea178c57286e7055d05ae041898f0292014c0018007103227fc49f89fd168e31dc0ac819114ee1dac0b3cae9154a2bfc8e98f5105b2076a0acc08304ba1dac3fb8fff1e322e641e583e7207a144c2c4919f0eae036c0ef8b9d0cf618520a4c021131e000c3b5808300a6001c40c89fd18ee2ba48fa84b902921d640778b2b04250526041813f94ee2bd458386e907d9044681c87f703ea041c3a6404982d618bc65440039626000c04180530b7e13747c1804902ce05240888a8f02da41dc1f7839705b606245118a211eaa24a448f83c50dd6038ea9880e3044901267c1800722ad000e589805302b2020c029813f09b60db47c180030292059c1008298800713744c78191000e20644ff89fd127e2f7c63b8c2b2226216c42b890d1d36178459b88c7000622544b4804909961ccc4a241e18dd238b2076d0c301d9000e00184731e59057e2be8ce282b3057c0f0415383ea1d4209fc0211626020c003848882531d6471783a0823303cc60f409187ce04f2029c26710ea19849098f5325321dac02985e9131e04a42ed800d0956129c8778d8d005e1f7c19181250dbe1a949dd94fc80a7099c43a866124264a643b58083087607dc0b3809100222d0c3e68b5d0fa604640928a8f08ba0fa42f680528123059c94c839510ea19849098083012217b414e8c1f0fae049422e40918ed6056453b82d902a621d409f809307924ff45478d2907d2488c048893312721a3448f88ef06f60de485c80e303f90f26049815914ee0b641008427250204641f3838883ef1984133921310ea020c53b9299087607dc0088b430f9a2d743e980ef024a4da440b845d13fe27f42f68b47232a284c25941f784ce21d43309213079217b414e8c1f0fae07da14ec98f0bda21d433092131ea61dac04187df1b06395c2b0829d0db605ec3519255001240f45c843c98106099c3308875087620644fe8b4707924ff424243c984ce4a641ca8875010629dc33092131ea607fc3ef8d831cae15848668bb7035a263c209910b1e0e237a1dcc43b09ba263c3478bd5270d0d565ea8324867b19e4b3442a1931e1a3c9c342678042059626e80830876027e241881881072a941198083072a008487a86690ed2027c23082a1067a0f1cb24846103fe207450488ab086a10cc574816b02ca2a3c57a846103fe20744fe8c77168e27fc48f853f05c2588c1338378867b12041fe426784ce0222150c08321ea19a4010809f08c2122a0d2cc27162504f68ea8b12813f020c1e38395004208cc0d2876b013e04f4b2482a0827b2a7440c8d6d02790a868998ae883bb2bd45478b0714820b841dc409f834a020c3b483c7004208cc43a81dd013e11a20d2c083078e12720c3caab148e34a454a409fa1ea19a41ec84a70bd216a44c784dd219a003442085690642162c01c8187047d020e46581a5010601f418681ad07c21da42f880210466213c2ed87b9090e027a143cdc7145d020e04182a11c92008419e834307920a1a1a1c01727763b7a19ec08306860a8623a8082813f084c04acaf517b21c52041c1a50ed2020c465807d08c20cf44274083810611c44c740839196213c04a801d0042020c3b49299034a08cc0e5828d0b9e027c3ef84b90ac23b8204ac08325320694010876909b608cc2df8203081e016c1438b470f725264077881d13fe281c50488e111560d546a784850ed6016ca4c80ef0f7226fc5748c77027a12ec3868b4713aa0bac25283e7207a034c2b5826f037a240c4b0849b0f461e741508094894b31dc02d82eb24e60e3414180db163614fc574813d097612d423b84a48977525451f44b5923a31aa252c62f2c4e2184687440f8ef2263c04f81f51d7d0a1e4fe9270810706940108233094a01f414383e121d2020c4a4840f061612d425bd3c1162512d61f3927311b9103e25281a500fa103c143c6610bd21da44c785db2826129c602425784a20a1c12b8008893b1374589849d144624d424244a58042123626e9271090727f45ef832516250d0e330815f03b90c5e06d8c6a834b232c0d242d5882a002a0d2c317094a120c25292990ed60c5c74f884f03fe07740108233103a27fc50289fd137e273c63b898f068609b40d381a5020e40542468ab115c60b5457244af956647dc5784483a53259b403f884f1d3e120a252c3171d3e213c0ee815f090211d623a898e891b3e3c8fa4317862e213c3dc876903fe0084119881d140a273c234807d131e09b4a0990e9020e4b7c0d68f7b09490cf619e87de88d307fc40e89fd07932d1c2424317891a213c3dc876903fe4a640108233103a28144e7831707c20f2423481ad094b52646a79644862f07fc40e8a0711c21ee43b5848300b60d540ff881d13fe26fc50488ab13fa) (ReplayFast.packedGroup 6 0x26fc5f588050e22445431a902281871ed4191828b08f9027e193843b279605d2048cac90dd22b12041c68f0f31015e55281a5096d014e0018aca8077030c01d80530876017489d817480a70084061803b00a6020c02b8aab103227fc4fe8927168e02443b8877f1c75024654a82092f2e152453e405797aa020c20c88dd0186014c01d94c71de61f9433c813d0f9a1ec43d78101056a0adc14090f5005e0ac41b18125023e57540d3815d2f2e015c27e84ff06b5020e02980c3013e052a029caa500a62c4c5838a8f10320b844ff89fd17be2d1c8a1809080a72c4c061814900a60d540414053960e2bfc40c901900a5020e15f83c7010610bc1c696b921ae1f5c61994e1001a14ec1144149818600ec3b88b07279220644fe8bdf1856216409e8c8100a61f9415f8083085e19e41e392b50452591c1c887d70856054c1598f0481872c4c0618020818f253411b8239039e3d02061c0c302922a940638ddd151d052657a8aa5018605240c480ef102a27f45ef8003159620544ff89fd0f1a1cac779868f0d2e2a3c57f82e70fe21b9c59b894512ae0ba487b8895092211e40ac92b88313030c06381490e521e343958233151e069440c93f313fa0b845a391428187030c01041598a8e148a061c0c3154903b62a885530b85030e0a48af5018629dc003881913fe27f45ef81592452485c08c80ef15fe1b9c5ee92af01d9056657a881913fa31dc80d8bdf0e5605640b6caff0dce13a2061c14902da030c063922881870f1c15f842f018659b43d480f3072105b60a487e5018608cc9e493c0818710bc3ea80c282b31e34394811919c60fdc09e4149804205245838af50dd208cc35c414982920f74010414982b2319c217862700422c4c55283f500062c1c5658af5029204f437483590d1e288c3c88311103105660108b13154a4f240ac4167878e391c15f93d304ae1264a28804482b31ee40a4c003160e2b2c57a86e90292084c52e8815293a353c1a589ff13fa282434c81b7137e2fac5ef88ab1a4221648a789128293000c56586e905d6080c119881927c6026417182e513fe27f450489bf17be30ac45588590fda10b459b88ff112a1244389826f037900ee01d802082330afc0ac814906020bcc76f8119007a0f2c07996b880772c4c01d8aa482931fec3fc814902cb0c0401e4159857e052476f80c282931fec3fc803d01f208a415a87a727fd026634c8099134d04665a184408187052415a8b5b089500ee01d800302322a3c0d280c30f9a3f1c3ac881513fe27f44938bdf1bba1f943d887af2a82411c0d6827f1a0e391c53b9681027a0ad2061c119034a000c01d878d106208cc0614119a792046401d414997320ac208cc003046620644fe8bdf02321f3442c87e50f5e0524aa0932c82971f340808445056a2d6a0a4c7cd1dbe1ebc72395411d3e319c8238395253d04663c6883101872ae45658af5092e07fc40c8a09115627f463b8b4717be27fc5f589bf2332453c45480c3101e1b9c057885881872bd40ff8ab9196a0a4ca38826f0f9502be0618ea519c500ee583803b015d040615f884e815f008455281a5162602bc42c80c7944602fe61c8b26815f00843f68233103227fc4fe8b47012310fc547823305c259bc23b8fa7066100ee0108b13007610ec40c89fd00762c1c615805393fa2f7c552872b14ee2d1c4ff89db05b2096423b80971f4e2ce201dc021007613bc001809100a62c4a048c3c70eb20e849fc9303049e074c12682bd21ad014e01d80532b5e20544fe8bdf078e52a41f3838d2452020e08c842e80a7205401d849500060f1c21787d9183e03ccb2383d728d24ac41838079031900ee35a80031062008401d802103fe20544ff8a77000e2c4c4fe8bdf124e2fac57a80531596020c40786e912be1a3c6158aa31236102c7ee8896810707fcb118ab9196a0bc41af405394ee001c06081ff102a27fc49389bf00a62a9455c8acb196a125c13b81d10aa60bf4325405385262b2a01dc1ff000620544ff89fd17d62f7c01d8e47057e2b2c5f2805b012239c2022d6ad29d6435a01dcaf50182000c0ff881513fa2f7c57a83c7109e1ee44ff89bf0e1a1c3c05781ad064a0c1c8da8045067a063c1e3884f0006014c05f86dd0ac216ac3ef803b0562094420e4053ad5a0ac2022c0c70295000e0108003154901063fb87b10b4211b47ba8773056640e2001c00300821f340b28053010629dc0038a8f05b60e5c40c89ff13fa2824493891f168e22ac17b82f5035a411c9a384ad02022bfcb24804482031dac3fb85a10f620c8c11d858b0d5e0de2020c0530106059453b80070b7e05649b4876b2c922a3c0208b0680a705640018165020201ec0418a770ed6014c003881913fa2d1c63b898f0322059c8fa40fd895617c407e41298f9a0476982898e82032ae4041800702ca04040ac881913fa31dc3b591f715fd04060418a77000604744c785d1025204040d69320823b05940ac8003010629dc0038c1f0206263c0c880e3157232dc50389b713fa31dc5a389ff124e1dac33d8fa120fe297416c919b0f55038e3b98824800700840018af4808b3dac8d680450559000e552814901064da408e8053000e000c53b876b0b7e03bc40b89ff1412249c48f88ab15d2251437386eb151607b46218397014a0ea4071416b95ca14dc5de91471ba1)) (q (ReplayFast.packedGroup 6 0x3e8444b40e180060f040ff81b10f723bc42438dd70421030e001835107a2009457a8ab9224a27f45ef96b107ce0ffc54780e722b630940a882ab1cbd011e0018353008d02b61a98185008d025e5838aff0b6e2972027c35d009d009600189790049014e53b8aff05b2284a012c03b16260094077813f004a03bc00180ad012e014c19d80351481025e0778097103502b600182bf110d025e4fe8c77140a273cad78aff2b622c1c01a8a412566054a043c68f12564f0417789a7054e15f40a08ce2807721340014025804a021c21d803b00062b2c57a8a7705b2025c4268b06812f05bc3748a5d0e12016c0348a41030a1d52012cb13015a021c01d802480c7025c8f04025887607fc40d89fd18ee2d1c5ef8a0512de27fc4938beb137e2b2c57a8a7715720b6424b91990b86171c684811500c60094061868f038614948098385166d030e35a88310232192c54781bb073a0bd2056c087087607fc40d89ff14ee2bd40f08b06810f030c001884d007600d404380ad002d030e001884d07a200ec04380ad03fe2b2c57a8b07002e2ae4374835318b902b63338003109a220c0b38c02810f000c4268883266221440568af5160e2a3c47d8a5c80a72c4c5838ab909be2bfa021c21315ea2c1c52e86e90e1a2e2c858403b80a6010c00185e51106198499880ef293200ec21d93691661005eb6380168087010c029c9790005010e26e80031106198499885e500764da421d8b1315ea2c1c5478a770dd20ffc34786212d6e35d49bd84b913fa077c3f28087103500ee0018661110d005e5898a8f07fe0772001c003004100465f58043203e3d92001c03b002e29dc003800302d61dac008805280072a945748003002e00ec53b800702d61dac43a84ef25b24da41ca8e4100a62a3cb2480e1160e1f34096921320861ff414080c281c32bfc377850913e25adc9c58811128229744ff892503be290440d82f50eb24fe40d694f30bee006c1608146809b1a0409b86be800700ec3b5801714ee001c029816b0006004640c89ff140e26dc4fe8c770df60b645f581331289000e574803b07120f9c43a816b09de005c96c83951b1a1dac0088a8f26d229dc003800306ea1f6460f9259024a2b2c07089ff10361d6425886df0dc2267c27984fb009a1d4c42e872281c3249c48f894505ea0bdc1bc837b033209a40708063127e247c5838fa708521b2434680fa82d7008400b803b000629dc3b58acb000e2a9457a881913fe38b4407881913fe249c5f5895f0816430c37581598d9e0be404ec6ff07d501b62ac8944809321d46688188807f06341fd4017804200ec3b58053013a01243e6815725ba005c1048759102a27fc4fe893f168e31dc01f86291bc6121c40985130cf6183201fca9d150e0cd4170816a802f00ec3b58053013a01243e692dd05d60db41e38c6722820d0c00b8b2111aa189c9dd803d1032073467787af0a6614a44ff803f00b6144c017893f084a040c052806d11a623948bb41578fee168412687b1056640e49cc8f7482972b9c572932f150d01260a5803b013a4b740cd8049154629fc1db8aa10dde0b8468e963b27c628c454b80d102e901260cd815700761dac0248159013a4b745928a07136e27fc4fe8c77066a063c2e48b068337055c0248159013a00ec3b583c71642241440c805b13fe46d449f831707ad052e552803b013a4b740248157029605643b58cb30e522fac2e1848717da185c0ba89fd140e31dc4db818f97d617142e1893f1262532c0c7414b80761dac1e3814b1642016c48241578076027496e8ae882974b741e38587236a4ac41eb815100b2052c939404982b200ec04e92dd0ed6000c5648ac315320cd440c8a091156281c4db89fd18ee27fc49f8c3908ee19ec5b491f523a6012463586bb0c1a025c2b7851d19c2225444d8b3702ae4a6c137823d11d60b14464839901c9056601d809d25ba1dac20d805282a71bbc0a9414b84be40f204ecaf502960564001819b15962a9401d876b164a27fc4fe8c77013a1b9cb80409d866a2fac2e185c5127e02740c7ca8f12620b8481f857527c5052e57a8aa500a600ec0c7876b03360f1c17581b3164a27fc50289fd140e2fac4e78c77136e171402d91b5061206b40d380ef0b8617144af809d035e1c0457f8c770cf6371c9b38049178e40fc0a541af84c62bfa0d3c03b078e005c9dd876b034e23a40d741b382b22ba20d3c3c70076005c3b58003033e0d0c19481d88337014c01d815908361daa0c7caf502b20bac01d876b00062ba45528acb160e08cc59286290dd224144ff8a07013a2fac23b91c1128a26dc4af85c319ce12444c0889b0366236413d415995ea00ec43a886319a2062454783fd160e08ccb2481590dd223ec6ba893313fe29740ef881b0eb203bc0ff8389031e1f7c144828d29e612120c7c02d239222cc242415982b22c1a0c4c3fd10ea1dac1e3884b1c8e0a0c9e9927307221054004843082bb19fc4ff89fd140e03c45f5893f17be4dc44db815d0b861834889869308de219a0aec63b1f99010e5f5804282b31ba4161415393fe251450289cf13fa0d3c8e084770b71052e2cf806d11b62612021c93f0b8a010c307414981264b0201dc03b004104b63e68847179604b43d887af0502395201dcaa5244200ec08fcba9162504060dc86e9103605bc4ff82dd05be) (ReplayFast.packedGroup 6 0x14e0018b108093203c37686eb0cc60562023c3b30c8e01ac802403d87664ce408a903680771914249947c805320644fe8c7717be24340404025921e2062011cc2b0e81004604991e080070084001802310ee00440128029042e25e4431804929322a3c0568f112712028a014c0530006008c01d8011007a0584012887725f204343b5832b024e011c0ad801d07a200a493b8327024230245da92e12b121c7488f83a1103627fc4fe814b18ee19ec20b40538022008c00192f9021a1dac01d832b007a058409583d1256200a4012887724920ddc1698fdb129d00f600880250006008c43b92f9021a1dac01d832b024e011c0ad801d07a200a493b8327176a1ee431387cd007a084c05180ff13fe27f44df8c7700a6203cac481ad010a447c3878063895e2b8a029cbeb02b601b42e18487223e105c33d8b328077008c008800311964be2012c003004600440868bb506a2009414a802e804b000c011801125f20d4445b40118006008c43b8a77004a0dfc0088053046200ec52e8aff0a12079458387e50259014e0088023000600941bf862712f20e4c53b803b15d22bfc56589311ad2290406a8053160e1bbc71095390972128c7c7405380060e4c43b90b3025a4eec1c78223015500ee001887726d2103417d40118046009401d800306ee19e41c9924906fe189c53b88770ed610ec02980630262104417d8a5d160e2b2c008899513fe177c40d84b90eb20ca472e401197d6249c49f84771f4e171407d86cf1f7a0042031c76b0652253a029c00300460ddc33c802507260dfc3138a7710ee1dcc258805304820d745208d691595014e0018877214d00ee00188770fee04b2012ca77004a08c4029803b15ea297458382d902dd014e0118a77004a08c410980030ed6018c037802314ee0094118821300060ed49b4805280df008c53b80250462084c001876b007a018e0eb87b906722b2c57a8a5d02022c1a01ec00306ee492443b876b0fee4d940fd83830079014e57a8aff0dce2cc2012c43b14ee00940778af515fe206c37389ee804b008c53b82d915ea10ec001821706ee0094574819d160e1ba44a28e2100ea27fc25c8093103629043ac81ff00360354824402580060ddc924821710ee1fdc4ae83b526ca1de401e858f02223c02011cb1300a604cc0118025000600d4031806f074220544fe8bdf00ee0384001835321321f5c18281b080ef000c1a983d101ce16ec85f909907ae32fc1e9802b086101be001802307a24c3402940638266000c011803506a60f4402980250f1a1f3474f87690c4e018c1d0881513fa2f7c03780fd07be3f5c6698b2f0fca4d7a037c3a1102a01bc0ae8aca80df27fc5f58b811585018e00183d12619008e03b80630266029402980250006108421d8ae914ee2b2c40c89ff13fa281c4938bdf168e26dc7518259024a01bc313810309b624c47e986bb0d7e15cc01190568207014c0998077159600945748a77087620644ff89fd17be3a8c0318927140e26dc5a38259024a01bc31383df1fa6230c1328ab9126229dc16c8fb50d7e340c035810f054901be5748ea3014a000c21081b10232307c7e9810320ae01ba092cca1151d046653b82d915d210ec001842110620db41e081b1183e05fc079812f00b60a940a382f881fb1f34001813f07be0c14092407789ba018e012806315d22b2c03b8b070c5219fc53b843b10321e6416c89ff01e211dc7d3801080ef00945748063159618a43c6815d2949018e53b8077004a014c5748231025204cc33f82d900c601ec07e84ab041652c2031c02500a62ba40948b0714ba19fc55c83a11ad637bca4e89ff13fa1fb43f584071f4e31dc463806308ee226203bc02515d2014c03b843b103227f45ef8119049504ce0128a4106760542094c00300ee053c3b487592a5a050409487e507e1049618a82b7066d04660298e3101871dcc41d40778f9a000c87983410999014e01280030186014c57a8077006a2ae408c912480ef0494029c0c300062bd40298b070dd201dc01a90bf17822ae40d68cb5159501de57a805307aa2c1a029caf50186000c029803506a601dc0ff8ab9159632fc24b805b1939014e57a81330f1a009453b843b15d224ac40c89ff13fa014c5ef8b470f0630ac394825919c5030e0618a4114ba2bd40128d3115d227f463b819d1aad054e4fe8c7701bb03745204141861604fa061c0251262030c5208a8f06761e62061c00302a60d4401280c31596050465f805b29d62d041f381331e62000c42d949d144603bc4c58be507b5054e012843b02a3484440c414784ea11420a0c00307a223341f28cbe826704cc09fc003078208bcb36413380060c641828b43005e095422a40c38006030c099830b027e288c61c94a507b6089a09fc02501c104ce0618133144630e45ea8137868a2052099c02501cd0496012843b011504664fe8bdf01c1039e79896008187000c1e0921b0186009421d83b914ee20644fe8c77168e2f7c520893101264bcc7898deb10ae077c25c87791e8903868268a8e8187030c0708025087620644fe8bdf01ce022e498808a81cf0a8426e40e18006030c26683d106a20f6caf88e488187030c012843b1032281c4db89fd168e2f7c4ff89bf03fe2bd45838a7714822ae457488f5100a0964b5883e707fe2a3c070862706163f4c33f8b3702d2)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe43b18e3114b900f60248a7705b22bfc02783ab0002001c04286fb0ed634dc99c8247007a2edc4ff862d0c6e016c0d68c1515d2193459e80d51572057491e405580921dac53b91b7159501260108b130002001c029804914ed013e0008aa48093206461c80010145011e1de8eb2800300840238055042e0002023c053087629dc5898065009e00040248729008e01ec1d0881713fe27f460a8bdf168e02da032ca7716261374023c2d910322b2c02389ff13fa13a404c8c15124e2f7c5a3851522860202027ca771626013c0328819017727f463b801180222902032c00100921dcc520881913fe27f460a892717be2d1c63b82d9012623d4764825900ca059c97981df1d02215c34b8b37112e1d1426e8aca809f29dc58980010e5220644ff89fd182a2f7c5a3804f016f053403b404f8002012440c89fd17be2d1c1a38a8f04b227fc60a8beb00aa013c0bb8b072cb2030c565808fabde00a2034c139011d00ce6ff803280ab0154029403b9cee00ea02ac05514ee1dac00080690876012437d881913fe30544ad8a07136e2ba455c8931045a39dc7d0814f247901a602a8a770ed6000421d804900f620644ff81591595015621d8a77000201545748b130e5220644fe8c77168e2f7c520893105b2450c47a80b71e26057c42b405595d220645898421014a086426e805480774a2c561400180a62bfc53b800104620e9c4ff803b159605643b580e9162500ee57f8a7704620e9c4fe8c7713fe297426e8bbd05b256544a281450209000621d820315fe000405d8acb14ee20644ff81590ed62c4c60a92c5148227f45a38bdf140a273c49380850df60b64b3988f502ce01a43b0803b02d62d5a034c81913fe249c6c582d9103227fc60a92c500d22fac66685c7128a19140f3889082d71fbc2478e6d0de205ac3228ccc8177000440c89fd18ee02147189612800329dc40c89ff00022a3c05d80a5030a0d740ba8b130ed621f4206825308c6119c56583bd059e49544a8417594ee20644ff8001151e021457f80bb02ea2b2c0ac82d908b605de1ae8449220e0efc1174175814a29dc40c89fd168e2f7c502896f010a080c57f80bb0d6a38c49fc8ab92ce623d48f58f8f05ad05b634c840310b505ae45f88bb120606fc5b98898817702eca61816982a620620b3c3b1106e09dc3df40c598d6474c6478ca88177014c574842102ce29dc05280bb0ed618b411080850df62bfc52e83a70ec60b640da8a071bce00f44db8931018a1aec2a6923c81772c4c5748a7704422bfc52e83a70ec60b640f5959513fe28144fe8a07036a00f42038405182a273c5ef89b70af6415c59b80bb112d01564fe8bdf024a24c402a416780a62ba40b3876b087602140528aff103200944fe8acb18ee38c48fb8ab882cf014c53b8ae908420294589816716261084052843b1032086426e4167959610ec31e8cf9076220644fe8bdf140e26dc7e980f113fe30546928eab010a1bec57f80b72ce6110c91e415d8dde05720b0c62d158505763b08b30818b206c37783690189053e33d82ba829b59644ad814f0299056e40c8c3904e505665f581a92361055640c89fd168e56f20a8c1471a05053e12c88f5088d05363de8d030c6e20d2074c81913fa31dc5ef890d13fe305496289272ce613a428a8080816f27fc4fe8c1517be3aacb2c80e9016d052e3168c6a816f02dc6814147885a3b0c46140b79d461a22001c003016d0506001972a827f000c25f40b9800602e209ac003186d04ce0018808825b000c585412b80062f9a094c00328ed049e00196da824b000cab741218006528208cc00302ed045600181548223000c522410f80062b3a086c0031605040e0018aec8203000c55e40ff80061f8a07ec00315f103ee00187da81cf000c54940e58f8e087a042c08515e903860018af91cee2b8a06ac3b1106e09dc5db4085809205b453b406f8f8e20dc13a870e80971d6c40b89fd17be28144e789ff00960e942f3404b982a42243ad86e7091e1cf41ff91ec8093012457a400f80061de40cf8415001d0126042876b00a601240258ae923862ba43b587c50dfa01ba025c04900a6021453b876b102e27fc4fe8a07182a24fc0008b4718ee26dc862895b151e2ba43168e7719d608743dc87c5154a168468183cd0a26239433c861100960134070404980060354029808514ee1dac02480e50eb207fc07380fb0e761fdc6da819f001e1d3492a8039029a133c11f8323141903ee58386e9042e238a073c0030ed61ee477785a10e761fdc6da819f17d2003c3a69255029a133c11f832281cb29dc40b89ff182a249c1768b070e762a941d58b3d247638b206ac21301aa014c0428a770ed6205c4ff89fd137e305449f800118ee43144ad8a5d151e2ba4a94917b0c5a39dc5838d0319d61ee43fb88e5154a16848fe9305079a144c33c894f0c2204c4070d03301c903561098053010a29dc40b89ff182a249c17680d5167a2c1c39d8aa481ab3bbc39d8a5d154a06e499440ad887a3892055c3f71f85021602484dd15ea2c4c042881881472a949e48272810b29dc16c89fd13fe3cd4394807798ee2f7c3479229185624348898ce280eb1a542168717098101be09a881880db0ffc8be832c80d7045c387947104ea1922024c021159610ec57a8a77103227fc4938c1517d6014c862804909d1) (ReplayFast.packedGroup 6 0xc03687f70e9e34fca1c40c78046000c063878d0e5203fc043873b157203841e18aca81ff0004001802303fe01b439d826d02a50386319816081af125c16640c78ed601b601181ff00af205c018c9fd0f1a000c3948a8f16262d1c5ef82e100d9008e0018031004601ec02b83810ed5025e00087b902561c8425484a103aa073418d802e80af00c402b8031103227fc60a80970f725bda04bc0010006008c3b88721039a0ac2032cf0d1625008e01880230ed60e0400080650062025c1098af5102e028c4ff83951c7a26fc94981ad0395025e00080651dde00c413696f924e101deb7c881680cb008c3b580310702000401180030fee00c40ac8213102e27fc60a891f053e263c01e8837072a072c4a481c90f621edc2ad80fe807b1ee454788330f62589411d833e804700c401e8eef00ee20644ff89fd182a2f7c14f8b132a2203840118e3c807b206404b8065042600f204bc0312df22062032ca8f0f7201dc0188119000627fc4fe8c15168e0a7c3138583012e01940c3409780021de42fb801b06ae031c06b87b102f6113a03bc0010062237426e809704da084c03b8816812f00c446e927100ef27f45ef813c807b2a3c0188b1315ea2a940d2803c809701dc58940318002012c001809700f61dc410680350d0e1dac40c89ff13fa2fac60a8c7702aa00043dc812b0e42121c0e680311cba20cc25c85c31755012e0008003012e00d4025876b103227fc60a81690e76140410e404b8002000c04b80350096084c10b815382a6205a025c0010006025c01a821700060564777804a82b31de43fb8de9131d05562808834829f0f8c000404394ba2bd45658b07008605bc17382e9222905361098de6828b27f463b801180222c4a04bc097151e0194589413980020ac40e29230810f021c589413598720156589805515d1048e2808de6821743fc76240e1826a18cc5688e3f1505008e7628117103227fc4fe8bdf13ae305401192a507462a640b6808122261fb4122823480472f7c53f8a8315121cac978802281ab06dc8b040b7903202d660b803a80971dac40c89ff13fa305463b80e11cee012c1708f5c804b291c6508a388007014c05a800301aa009405b876a820b03a43b540b5816a4fe4012876b01aa03a60528070816b000c06a80250ed602d405bca8f154a2b2c05b8a4081a327fc1298aca816b0004068913b00062bfc5479649016a2972001c00101a2000c57f8a8f148203a43ac876305fe2972074c093103601cc4fe8b4718ee0f3a001c0250006025c57f8a8f1572310417089ff0e924d6206ac0d5020a4fe40744105800204142558e3101aa2bfc5478aa5074e27fc60a92a50f722082082c0d501de03a640b89fd168e1214000826d2d55035600080d115fe3b9c5478003004a1d2458386ef00e503460778af515fe2a3c373807281474a4440b4063951e13d4552400382d2014c03180a3004a000c1d389ff182a2ba4138876a81870004255807d0be2176c4c7882124b24ac2031c0a5004a1dac04b93f900e2000404b93f9102e27fc60a80a302460d4c03180250ed62ba40008d651cee2f5c3dc8395083e083a031c025014653dc4ff8c150ed6034404b8062814700943b580a327f2205c4ff8c150186034606c829e8187000405180c3107e2ba400080250ed64fe440b89ff182a2f5c1ca947f00b6241456540c381460094031876a80e31eb45654063a7f2205c4fe8c7700c62ae457f86e700e1028e00080250ed6026c136913b01de2a3c40b89ff182a0a7c31980a2816f18cca1f8d7a800700943b58ced000502d6170959481472a6410a8ac2812f00d4000408b982a2fac319847712c9012e1438a868027001c40d89ff182a2a345438a2f1502292c1b48bd71cee004c05a93e48057001c544806f22c100960298b1315fe000401588dd154a009437d8a8f00964fe43b18a5d01a201960aa8a408057014c5898a8f005620644fe8bdf07fe04f201cc001095a1f3c410402b81162a3c0128097014600acad78065072a00e49fc8faa807312a48dc808e80570ae40158038814700045478025012e2e849864097903227f45a38aff1f962972032c025151e000498680968073019415a8039220e52ba01cc03905e64b3c114408f8002074c1b540858746340c1a4923c810704946f34065805a441c15a93b080ab001c2fe404f86de59cc461404b902e13d44ff89fd1412012c60a8bdf11564a948f3929b2ca100f61cd881709ea00f44ff89fd00960fcc60a8bdf21124a948ea87c50c91012e1f792d4804b009408680e701fa1b9c3ad8072804b2bd458980251516026417083ff10324f8c4fe86e90665009602586e70eb6205c4ff8a0513fa26fc5f58c15123e273c5ef806f0546123c012808f1505012e26e804b01062a2a025c4dd00962a3a012c16d0e7a0e9401288388093524413e4041800e46cc06791b0807b0e6c40b84f513fe27f450492d50c8a30545ef88ab211241dc6ee821b126e10ca012c10b1cb1001e1758001804229dc029803d009e00040038acb00920b64589918f004a1daa01ec0490002001c042803d00f6013c1d58b130ed60b6440c8cfb1d8a27fc4fe81830c6e18e43dc8c15124e25145a38c7700824ca428a8199160e1bd41c3404990a6013c00080072792056a01ec02100a6013c02a80530002001c0428aff007a)) (q (ReplayFast.packedGroup 6 0x16ec158401580a6000400a821300062f04052807115ea000400a8003006a2f0456591e313fe2ae40038beb137e084c9618497182a1084001836d002e191c0158eef2a22169406a82cc805700040038beb137e4b0c210800306da2974865802b15fe115c3dc8eb901aa3fda015c497137e07ac373902517b6470425e920a802f432c00b401580a600040018bc10136029400a876b03fe01c2011cbeb182a010200ac001013607fc0018bc1014a01c40008007013607fc0018bc1159610841b691e313fe26fc60a80151dde0874a8886470c8a458413a89d8802b000404d8003002a478c4fe8c7717be28144b786b503fe080c052802315722c4c615890d15fe130cb3982d6802b000404d81ff00062f04210836d23c627fc61c89bf182a00540158055004500ae000800306da10845e0809b03fe478c4ff89bf182a00543c68a07136e27f45ef8beb16262b2c574863d1a4a03c460c80070c7a3f4c001836d009e2bfa011c001077605e422b4017a672379c13c800306da1f1424b802a802b001c10e82a9296a4b2408b95370dd201bc69691608007008c00b80032d8e014c00a803d0092041400081d301361d649fc8b230e4211ec5cf80b90aca097c5d0802f18ca0b442088df48093000404d803d002a1dac0ff804901ce03f4087813302020b84025805f021a1cec090812d1c51012e1b981028093000404d80a5007a07fc00a80710ed5009605a8814802b0054011c2330005005600a8017a196000a00ac0032d8e000401e802500461ad410180a50136005c0298a8f23c627fc5f58a0512de30540ff8ab915ea2b2c24b92c32112424400a402580065b1c0528003004600f401280490d6a080c5898aff27f2205450289fd17be31dc547896f08022ae490387ef121a0c72024c00103a60c9c01a9230804b00f45478acb004a014a01ec32f000500c61368000804b03bc40a8a05139e27fc60a8beb13fa57bc58980ef17be30540b68aff00622bd2011c03d002e008c0ff855c804700045898421000600d402b8023004a012c0539224804b00040018035162604dc4fe8bdf2c022c4c00180251d1500f600196c700022c4c04d93f9102a27f45ef96b100920ffc01e40258676009202bc33b02210136179816480970cec51a403d80063a2c540949d06263942018d08902f9008e19d8a38802f00041a88b708007014c67680030079004e02680008007000400180310026005c01187b9049a02841d080a9151e2a941f482e1102e0e6c96a89ff13fa282460a891f168e22ac81683791e3e0a5c36388ac806300040018023002e012c40c89ff182a00c45658633106a004c3dc824d0742018a018c81913fe305400996f70096206450488ab13fa2f7c4ff891f182a004c018829f162602a454788331596424455283ef0866086c1be84348097004c00b80230006137402580570742127a02bc001049a2fb441f81290aca007c01781ab051e1092026c07d0099012e01180130f1a012c001801700ae0e8403b405780021dcc0e986d700fe042a025c0010046005c00187b9049a0e8440b89fd09ba1ca4025403dadee004e01e8013002e008c001881913fe305402b876b0e760554000876b0f722a3c12683a10105015e40c89ff182a00c454780570f7220dc1d18835022e004c40c89fd17be2d1c03240578002008c00b8003049a0e8440b89fd168e2f7c4ff8c15002601b441b8835022e015c54783a300cb2c4c5838acb240e0194b0086450fd6050c0a8406d8002008c00b8003049a0e8440b89fd168e2f7c3948b13151e580459f82e11c9e01cc34b8ea50f1e338a02bc0010046005c001824d0742015a01ec0010026000c00b8023103227fc01e876b016e1ee41268a8f074201b4041c07115722c1c0458aca80db055c000403d802620644ff8c152e3a00040098023002e000c12683a101062c4c009881913fa2f7c4ff8c15002e1bec0188ae901522a3c7d68ea121260212018c0311031004e0018013042e000400b803d0006008c0c983a10087206c4fe8c770022137201ec00106a62302009c0010046005c00181930742108440b89ff140e3054470803d00261ee40214013800200f401180170006064c1d08817140e23844ff8c150842004c021cde71cee20dc31c863714aa2a1c55883950746227c47b8043009b4ac44c740438002016c03e8a3901620a12009c001000e01b401e8023002e000c0c983a1102e281c4db89fd168e281445389ff182a108437d80a115d218b45eb839504f202a44c78191039a141400983a505c222ec0268901038219ec02140a98f822c1a021c279117e248c35f80431e9a42ec0548b5514b902862d087f70f620acc050406d800200f401180170006064c1d08817084204d2021d24d157100f60008023002e000c0c983a1102e27f45ef876b034100ae003881713fe2fac99c80cf0b95005e011803d1dde005c0ff8076802f008c0ff80170ed600f47778003042e03646f34017807a3bbc01181ff102e27fc60a96f7007a005c01181ff102e27fc60a89fd014626fc210802b07463bbc5f58de7022e010c101800703fe3bbc57a8acb15724b0c06b40178002008c0ff803d01460e54a68803d002d00ae777821d106e045c5468a890dd251c4015403d8046000c06381ff102e27fc60a891f00da1fdc14f803d2ded031e01180c7020e) (ReplayFast.packedGroup 6 0x57bc0408645012607e49048aa5010e3ae41d688bb1a062404869846b1336131c578408782122c4a040cacb102a27fc60a8beb2bde27f45ef8a05139e000c1b6883518322c4c076808b0e5630ac0814073800e00ec024cacb0096108409c8023902a27fc60a8633004620d201fc40904b603c2011c63300060db440a8c191bc627fc13c8551004500ee01f80310076080c57a800724e227fc4df805d13fa3054a67876b1bce010e31c86370e1e01bc0678197115900fe0188007285e010a01dceef0f1a001c00988530ed6290457f8af50f8e1b9c40a89ff140a27f44a28c15139e2d1c63b8bbd23e600c4552834d01be27a4046809305c60b94066834e8063000c00ac06300960462009c00709ba2c4c05d8814800f014c0098031000e00545658233254d004e01880130eb2001c00a80a50076031c068403b8026001c01f8729002a000c10981ff024208cc3c6800f010d00c600980310426030c1d04013800e03a4024803b002a01cc01885ed266a205c6f389ff0c4e30542ed8837090e0e540858013012901c634793d080931ee4003803f002a000c55280e900e600c499a881713fa2f7c0f48b13003604844c7811100ae12b4054401b8fee0472003c0070036084c001803b0eb20e84038801509ba185c4ff8c150f7220d43138837072a0124883811713fa2f7c04f876b16262a9456593c9160e0eb442c87ed005101c638f87210952017c0428437005e01260798071030204ba00dc0490df6137400a80070c2e27fc50488ab13fa2f7c60a93350ed62c4c5528acb2792006c3a2929b258e393c1fc404989ba0054003861713fe2fac50488ab13fa31dc5a38bdf182a4cd43b580a516262a945658a5d27922bd400d8745121a4a6c96381e30112470405e401b800e00ec26e876b0d6a00540528b13154a2b2c52e9335102a379c3a28eb913fe27f45048647075a30545ef8c2b115600a444f91d70e560b1c05b4007807e012407e800703fe006c3ac809d0561001e040803f009203f410184dd0ed61ca400a8b13154a2b2c9e4823315ea205404c949d25aa1d1475c89ff13fa1a5c1d689bf182a2f7c5a388bb000e1d0442c84e5015d0206001803f009203f405681310ed62c4c01d84dd15961ad400a80a5154a4f241198af5102a4b543e380e513fa282404088f317be22ac0b88c9f10b100fe01f80b101d202c406280f48163031401f80b10076005400180730bda041c99a8de70c4e004c2ed84ad0109041e01d85ed00e6031401f80b1002a047c99a862729ee176c4ff8487182a20dc1ca810b012b06b404a40c5818a00c401f80b106c22b2a062c76b007e02c400a8b13154a2bfc40a8eb913fe28144fe8395075a0ebc4e78bdf020e1cac0be8af4807f00fc07740b1818a03a406280b101eb1dac00a861713fe282445589fd17be305499a8b13154a2b2c52e8aff27924b1c39592af05920202062c0b1018a030c00a8a5d15fe04ec55c40b1818a1ee407a805501621c9402d84872ca503160928853022a031400a933529ee27fc5028a09139e22ac075cc1502421e3457a8aa514ba2bfc07587c70f8a037c50986e703d627a439f857d098e1fd4235829b054e1772092c115018a0054589868f266a205c3f389fc822b00543b584dd15962c4c40a8aa513fe28144fe8c15139e2f7c61592c702131cac081caf515fe1f1c39e40c580622b2c062876b014a1eb2062c03b00622b2c35a8015014a2c4c40a8aa507ea27f4504833525aa52745ef88ab0e8a026442c929b1a06227c2bf80b791ee10e201fd3f90206032201dc015018a042405b803b018a042405b803f002a02943dc80d301a100ee012803b0eb2285404f88a4816f04240628015022a08cc05b4115821200fc3948015022a04843c681250eb208cc4ae8086824b03140748108823f005499a814c815b1ee40568120807f005405280c5021200fc068c0d10c2d00fe01f80c5024900fe062803f02131dac00a8b13018a2b2c57484231549031600a8031266a20644fe811f140e26dc63b89ff127e3054574800306da18b473b8c6b018a20e433d810911d609e43068547113d047e5ef876b023d04960838103072a4fe40928c18807f03bc0744001807e0002003c0070599046690c800082232084000410f83560002086c4250001042e8748000820f1cb400040bd800e02f2082c31f0001040e89d800082030dc400040ff9646000207ecb71000103d641f800081e3456c00040e7a5620002070c30300010366604800081af1b5c00040d5aa4a0002069c24d0001033e0039626818f4a8400040b9a79e000205ac00722c102c698880008153554400040a783960002050d40900010276a3a800081374cac000408b800e4f92042d2690001020e935800080ff344c000407d97da000203cc8cd000101de03f800080e701f4000407180f20002036cb41000101ae186800080cb0c2400040638776000202fc1d50001015e0e6800080ab074c000404f838a0002025c351000101261ab800080832a8c01ec0070dd220d408b800306da3bc4a38806f004e22fc8b0897b12320fd4640865922d2034c3f68248806b001c3228eb9022e0b342d284910b82027413a80f52c45005e562809100d50056029800106a6000c1dd80150612016c3968bc1002e00d41d0881513fe00ae5f591b11595005e0008003002a))) (q (q (ReplayFast.packedGroup 6 0x53acb5c838d009a538411489930e4500960028759095203fa011c0090076000a00dc009000a032402a801115964fe4574863d007a206467c8db913fe0e543dc8beb00d613ac0474011801200149fc8e310191002e0048005000601fc064400981de00160298011000a000c01580070ed60024005802500ba206c4ff8c1506520e7c1ca810d000253ac86b80d28017002401180108013004400280030056001c03d898f01c6006c788881b13fe3054004802d0015006e4c7805700361f3c01391068057014c008876b006a0094003950313fe30541cf8395000a043402d802a806b00d40128003000a001ca8189ff182a00b40058e3113fa31dcb09402d872a20dc3dc81048017000c0028011000e0634016876b021a029c03b805700160f5c16a805080171dac1c5838d04c2014401b800a806b00940028007000600d408680770072035c883802f00be095401682910456029a01ac039010900960028009006a00443b5842100490026002800300fe004420680f103160364031876b008221f41218465023600244c74041800e0014001807f00223c4406c80db0ed6205c4ff893f02962ba2008c0530022001401ecb2d006b000c003807f1e2100465898011000e02ec40b4011962600f40028011102e281c47089fd17be27fc60a8beb09ba0104b3486b500661cac34b8b070156205c9e48acb25aa00d2019c00717be2a645518a31185657bc04c81470f7a23c441b8173072a00cc901403d9626000c03184210022137401e86b5000e205c50388e113fa2f7c4ff8c1517d600145838acb1482393c61595ef028e23c40b9920300b6039c158403d800e484440b4011800a205c01e8011007e001c0a2403f800e000c26e803f031a026c1584041800e484201fc1c70561004601e8007102e27f463b8011002e000a01ec81713fa2f7c0028007000600f458994a91bd60f9c9e480630d1e01b407984dd029e0ac201ec81713fa31dc00280070006004401dc2b1017209740d181f3007601fc042841c804b0094565403b8f9e116201ac8c3166e1ef46f38ec50c8a0d92019c05b021900b6016805f0105009e03b80a8804b205c4ff8c1517d6000c1b6863323661eb46f385c300ce004e2a8808a800b014c0038027000a1dac00980331dde009410b805d024500ce009800500471dac3c680228027000c002802700321dac003803300ba028c1ca803504060634053806512920f5c03b838b0026263a01acaf50006009c00280191dde001c019805d1bce1daca8189fd13fe30544df80c1008500ce0018005004e0064777876b000e103410b80f10476005478888171bce27fc4fe862d13ae31dc5738ae3171e1ba430487a280331dac00d87f7131e050478c862b002710540044005800e004c40a89ff182a0064a888395000a000c000801308422b2c40a89ff0032305410e9511022e000c1b68645016a00f457a401980261e340118005000e004c0018019031a00cc75c83950562058c0324033804e000c05680f90f72111415882b5010a467a00cc003004e005e03182b104ba467c732830f117a59aa002c013102a27fc60a89bf13fa080c034821d000a00cc3198090800b004c40a89ff182a01a4a88821d007e2bd4777820313ae26fc00286b5002e2c4c40a89ff182a26fc10e8eef006a136c3229511022e001c02e89fd168e2f7c4eb803d0082006401d4069800e20544fe8c770022000c01380498562011e027844c807f001c0098048807b20544ff8c152a2209d44df9293160d00ee7778eb9102a27fc60a821d022e26fc32283ad117624046818a0711c227f45a38bdf13ae001c1fa8c31007628ec5798069028d00ee003803d1336565a002c1171dde049c09f94b525261ba413a94711a06033c4b98005032a117a013c03b0ed6009c003803f1dde526478880a329ee0d9c1ca89ff0c6626fc5658047014e06b43878af4808f00fc210806e807f00ec3b5878d0046000c0138007102a27fc4fe89bf182a2d1c01f8047106e0e5405381ad12920e2c6ed83e71476295c5788a9f03d60522023c027007600fc00381ef102a27fc50488ab140a273c3b5885301d500fe0138007102a27f463b800300761dac03180d9081a00fc732804702020b4c03b80d50016090c06e406f9dde009c003800300763c44a7b89ff182a20dc50288a70ed60d9c31c863706da020405a8a5715e207ac985403b804e000c1b680731dde526457a90cb01460d9ca7b811713fe28144fe89bf182a275c4e78bdf00de1c34a3880b51a0625cc58995af1bd600ec8b48b95160d00ee01d807515f9020640d89ff137e3054a4c8eef004e000c1b683671d7201bca3881170169008e0118aca80e701cc00380271e220514a7b4073800e009c26e8acb00e607bc5528b1315fe20544ff8beb182a57bc4fe8bdf255e2bd4978802880e72c4c40a800300c627f45ef82b11cca467c1f3830f10b21f945cc403b8d2a05f2013c03b00e60204003802700ba1daca4c8203103627fc4fe89bf182a00ce777821d00861aa2013c0730ed61e3404380238c66000c1b68815004630646f189ff075e0eb45f58c15127e46c441a8551004e227c4bd88eb22ee11bc019408780762b2a040c003000e018c02580d929d60192039c0730076080c003881513fe28144fe89bf17d630544e78bdf168e31dc520942f1596) (ReplayFast.packedGroup 4 0x3c0cf806312220f32006c00503fe004400480030ed61d640038019002a3bbc07d927113fe3054a8888351cee0e543138ae9131e003402781f5128603dc050832111da00ba008c009000a1d64008805500fa006c011847f173d008e008801b0006015400480d300fa15940548007010a128400fc01f0252011200fc00300aa0024069807d0aca02a407e80050eb2071c070401b8006015400480d300fa1594054800700f6007c087401180223bbc00d8acb00462cb476287c31032045c4fe8bdf16262c1c55283ad015600a2011c01b0022002e025800a8037001c018848c8023001400480070006011c0088acb244a27fc4fe8beb182a2f7c00d8b1300464a2c31985c30e0e01c2011c0090092000a00dc00306da10841588013a36218cc8d988350b86044c009401180060024023898e8017000c031800700f20f94032400980a60014064800b0ed60024003800300fe015400d8acb0c6602fc50a91b300ba0e54008401b800a4fe47188008802349ec035400b80a600240028011001603245658055003618cc01180bf14462d82011c0050eb2001c0018edd285e49ec054401b8022002400280c900aa2b2c9fc800b000e000c00d8023004a189c15c82cb010a02a4022805b011e49c42438c92804b000c02a80050eb2001c01280850152)) (q (ReplayFast.packedGroup 3 0x27fc5f58c150026001c00580091e22000c0318011002e00545898745000e002c7888ec50842000c1b68011103227fc60a8beb2bde02d41358007001200340058f11103227f45ef801118ee243461589ff182a2facaf780050eb232b450388e1168e275c21083a109b61ca45208a5d160e024c6ab8477028e45d44788173240602cc03082071e92114c42a87a0802b000c002800b074200343ac87b9012e0f5c39040119596003e006800b0012001403d83a0801b002c109800480170024003800300160154069807d0036159423f8085003e02a2005c0110ed600140ff800d159618cc007800b165a1f0a007c0090006) (q (ReplayFast.packedGroup 2 0x2001c63325550006003800b002607bc004800d1032281c47089fd18ee2f7c4ff8c1517d6004400780050eb2000c5898c2b007e32b44868033160e00043a08395210d004e002800b0742003c0068007003a00243ac800300c6004c06c8217019653ac07380588027001c0058f1108420044001836d1032) (ReplayFast.packedGroup 0 0x8402980050eb2001c005800d0022004c0f7881913fe2fac60a80030ed6))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h91 h105 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2849,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z950 u67 67) u91 91),Z3860,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1549,(R Z2272 u107 107)⟩,⟨⟨(R Z468 u66 66),Z3303,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1091 70),Z4078,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨(R Z631 u69 69),Z3491,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1307,Z4155,Z1307,Z1307⟩,Z1840,Z2547⟩,⟨⟨Z778,Z3691,Z778,Z778⟩,(R Z1454 u61 61),(R u71 Z1988 71),Z2693⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3096,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z987,Z3882,Z987,Z987⟩,Z1587,(R u105 Z2315 105)⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3328,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1126 7),Z4096,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1722,Z2412⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u27 Z1346 27) u59 59),(R Z1875 u5 5),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3735,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R (R Z2035 u8 8) u56 56),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3199,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1013,(R (R Z4028 u56 56) u120 120),Z1013,Z1013⟩,Z1616,Z2343⟩,⟨⟨Z566,Z3380,Z566,Z566⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,Z1752,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3593,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1388,(R u6 Z1909 6),(R Z2619 u59 59)⟩,⟨⟨(R Z870 u2 2),Z3778,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1511,Z2135,Z2761⟩⟩,⟨⟨⟨Z425,Z3245,Z425,Z425⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,Z2367⟩,⟨⟨Z596,Z3437,Z596,Z596⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4139,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1811,Z2485⟩,⟨⟨Z745,Z3639,Z745,Z745⟩,Z1420,(R u70 Z1947 70),Z2655⟩,⟨⟨Z899,Z3816,Z899,Z899⟩,Z1531,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R Z2803 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2855 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z3864,Z964,Z964⟩,Z1562,Z2278⟩,⟨⟨(R Z473 u66 66),(R Z3312 u120 120),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1099 70),Z4083,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,Z2390⟩,⟨⟨(R u6 Z641 6),Z3505,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4159,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1847,Z2557⟩,⟨⟨(R Z787 u72 72),Z3708,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1468,(R u71 Z1997 71),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3100 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3886,Z993,Z993⟩,Z1593,Z2330⟩,⟨⟨Z532,Z3337,Z532,Z532⟩,⟨Z1132,Z4100,Z1132,Z1132⟩,Z1731,Z2424⟩,⟨⟨(R u70 Z676 70),Z3566,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1376 27),Z1881,Z2594⟩,⟨⟨(R u65 Z830 65),Z3749,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,Z2048,Z2730⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3206 u122 122) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z4032,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,Z2351⟩,⟨⟨Z570,Z3386,Z570,Z570⟩,⟨Z1174,Z4118,Z1174,Z1174⟩,(R u43 Z1763 43),Z2468⟩,⟨⟨(R u71 Z714 71),Z3602,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1392,(R u6 Z1918 6),Z2630⟩,⟨⟨Z876,Z3784,Z876,Z876⟩,Z1516,(R (R Z2142 u41 41) u58 58),(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z437,(R (R Z3258 u123 123) u125 125),Z437,Z437⟩,⟨(R u6 Z1063 6),Z4051,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2372⟩,⟨⟨(R Z604 u5 5),Z3445,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1235 57),(R (R Z4143 u56 56) u120 120),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1825 u44 44),(R u57 Z2493 57)⟩,⟨⟨Z752,Z3645,Z752,Z752⟩,(R Z1425 u91 91),Z1952,Z2662⟩,⟨⟨Z905,Z3824,Z905,Z905⟩,(R u27 Z1535 27),Z2260,Z2819⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z141,Z141⟩,⟨Z976,Z3874,Z976,Z976⟩,Z1570,(R Z2300 u61 61)⟩,⟨⟨(R u43 Z481 43),Z3317,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,Z1701,(R u43 Z2395 43)⟩,⟨⟨(R u6 Z648 6),Z3515,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1325 27),(R (R Z4163 u56 56) u120 120),(R u27 Z1325 27),(R u27 Z1325 27)⟩,Z1851,(R Z2565 u58 58)⟩,⟨⟨Z792,Z3715,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),(R u71 Z2003 71),Z2703⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3158,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4019,Z999,Z999⟩,Z1608,Z2334⟩,⟨⟨(R Z551 u44 44),Z3352,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1146 71),Z4105,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1742 u66 66),(R Z2433 u107 107)⟩,⟨⟨Z686,Z3572,Z686,Z686⟩,(R u27 Z1380 27),Z1889,Z2604⟩,⟨⟨Z849,Z3758,Z849,Z849⟩,Z1499,(R (R Z2063 u72 72) u120 120),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3210 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,Z1625,Z2358⟩,⟨⟨Z575,Z3410,Z575,Z575⟩,⟨Z1200,Z4122,Z1200,Z1200⟩,Z1778,Z2474⟩,⟨⟨(R u71 Z723 71),Z3615,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,(R u6 Z1924 6),(R Z2643 u113 113)⟩,⟨⟨Z884,Z3791,Z884,Z884⟩,Z1520,(R u105 Z2148 105),Z2786⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R Z3263 u123 123) u125 125),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1071 6),Z4056,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1650 1),Z2378⟩,⟨⟨Z613,Z3469,Z613,Z613⟩,⟨Z1277,Z4147,Z1277,Z1277⟩,Z1829,(R u57 Z2502 57)⟩,⟨⟨(R Z761 u8 8),Z3658,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1434,(R u7 Z1967 7),Z2676⟩,⟨⟨(R Z921 u3 3),Z3835,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u27 Z1539 27),Z2264,Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z981,Z3878,Z981,Z981⟩,(R Z1582 u91 91),(R u105 Z2307 105)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3321,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u7 Z1118 7),Z4091,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,(R u43 Z2401 43)⟩,⟨⟨Z656,Z3524,Z656,Z656⟩,⟨(R u27 Z1336 27),Z4167,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z1860,Z2580⟩,⟨⟨(R u1 Z802 1),Z3721,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1483,Z2013,Z2712⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4024,Z1003,Z1003⟩,(R Z1612 u64 64),Z2339⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨(R u71 Z1153 71),(R (R Z4109 u56 56) u120 120),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2450⟩,⟨⟨(R u7 Z695 7),Z3578,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1384 27),(R Z1900 u69 69),Z2613⟩,⟨⟨Z860,Z3763,Z860,Z860⟩,Z1506,(R u121 (R u105 Z2107 105) 121),Z2753⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1043,Z4042,Z1043,Z1043⟩,Z1629,Z2362⟩,⟨⟨Z579,Z3417,Z579,Z579⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4135,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R (R Z1798 u67 67) u107 107),Z2481⟩,⟨⟨(R u71 Z730 71),Z3623,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,(R u70 Z1940 70),Z2647⟩,⟨⟨(R Z894 u66 66),Z3805,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1526,Z2161,Z2797⟩⟩,⟨⟨⟨Z459,Z3296,Z459,Z459⟩,⟨(R u6 Z1077 6),Z4060,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1661 u41 41),Z2382⟩,⟨⟨Z622,Z3473,Z622,Z622⟩,⟨(R Z1293 u58 58),Z4151,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1834,Z2511⟩,⟨⟨Z771,Z3666,Z771,Z771⟩,(R Z1450 u61 61),(R u7 Z1974 7),Z2683⟩,⟨⟨Z937,Z3841,Z937,Z937⟩,Z1544,Z2268,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2850,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3861,Z951,Z951⟩,Z1550,(R Z2273 u107 107)⟩,⟨⟨(R Z469 u66 66),Z3306,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1093 70),Z4079,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u105 (R u65 Z1681 65) 105),(R u43 Z2387 43)⟩,⟨⟨Z633,Z3495,Z633,Z633⟩,⟨Z1309,Z4156,Z1309,Z1309⟩,Z1841,Z2548⟩,⟨⟨Z781,Z3692,Z781,Z781⟩,Z1456,(R u71 Z1991 71),(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3097,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z3883,Z990,Z990⟩,Z1588,(R u105 Z2320 105)⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3331,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1127 7),Z4097,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,Z2416⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u27 Z1347 27) u59 59),(R Z1876 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z814,Z3737,Z814,Z814⟩,Z1490,Z2038,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3200,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1017,Z4029,Z1017,Z1017⟩,Z1617,Z2345⟩,⟨⟨Z567,Z3382,Z567,Z567⟩,⟨Z1164,Z4115,Z1164,Z1164⟩,(R u43 Z1754 43),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3595,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,(R u6 Z1912 6),(R Z2620 u59 59)⟩,⟨⟨Z872,Z3780,Z872,Z872⟩,Z1512,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2762⟩⟩,⟨⟨⟨Z431,Z3246,Z431,Z431⟩,⟨(R Z1054 u69 69),Z4047,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1636,Z2368⟩,⟨⟨Z599,Z3439,Z599,Z599⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4140,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1820 u44 44),Z2486⟩,⟨⟨Z746,Z3641,Z746,Z746⟩,Z1421,(R u70 Z1949 70),Z2656⟩,⟨⟨(R u27 Z900 27),Z3817,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1532,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2856 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z3866,Z973,Z973⟩,Z1563,Z2280⟩,⟨⟨Z474,(R Z3314 u120 120),Z474,Z474⟩,⟨(R u70 Z1100 70),Z4084,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1696,Z2392⟩,⟨⟨(R u6 Z642 6),Z3509,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4160,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1848,Z2560⟩,⟨⟨(R Z789 u72 72),Z3710,(R Z789 u72 72),(R Z789 u72 72)⟩,(R (R Z1476 u89 89) u125 125),(R u71 Z1999 71),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3101 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4015,Z995,Z995⟩,Z1595,Z2331⟩,⟨⟨Z533,Z3339,Z533,Z533⟩,⟨(R u71 Z1139 71),Z4101,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,(R Z2429 u107 107)⟩,⟨⟨(R u70 Z677 70),Z3568,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1377 27),Z1883,Z2597⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3750,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,(R (R Z2060 u72 72) u120 120),Z2736⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z3207 u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1027 u5 5),Z4034,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,Z2353⟩,⟨⟨Z571,Z3388,Z571,Z571⟩,⟨(R (R Z1187 u8 8) u56 56),(R (R Z4119 u56 56) u120 120),(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,(R Z1769 u3 3),Z2469⟩,⟨⟨(R u71 Z717 71),Z3603,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1393,(R u6 Z1920 6),Z2639⟩,⟨⟨Z878,Z3786,Z878,Z878⟩,Z1517,(R (R Z2143 u44 44) u58 58),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z440,(R (R Z3259 u123 123) u125 125),Z440,Z440⟩,⟨(R u6 Z1065 6),Z4052,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,Z2374⟩,⟨⟨Z609,Z3446,Z609,Z609⟩,⟨Z1269,Z4144,Z1269,Z1269⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨Z755,Z3651,Z755,Z755⟩,(R Z1426 u91 91),Z1958,Z2663⟩,⟨⟨(R u27 Z907 27),Z3825,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1536,Z2261,Z2820⟩⟩⟩,⟨⟨⟨⟨Z161,Z3052,Z161,Z161⟩,⟨Z977,Z3875,Z977,Z977⟩,Z1575,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3318,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,Z1704,Z2396⟩,⟨⟨(R u6 Z650 6),Z3517,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1328 27),(R (R Z4164 u56 56) u120 120),(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z1852,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3716,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R u71 Z2004 71),Z2704⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3178,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4020,Z1000,Z1000⟩,(R Z1609 u64 64),Z2335⟩,⟨⟨(R Z552 u44 44),Z3353,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1148 71),Z4106,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1743 u66 66),(R Z2434 u107 107)⟩,⟨⟨(R u7 Z688 7),Z3574,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1381 27),Z1890,Z2606⟩,⟨⟨Z854,Z3759,Z854,Z854⟩,Z1500,(R u121 (R u105 Z2096 105) 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3211,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,Z1626,Z2359⟩,⟨⟨Z576,Z3412,Z576,Z576⟩,⟨(R (R Z1212 u72 72) u120 120),Z4132,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1784,Z2475⟩,⟨⟨(R u71 Z726 71),Z3616,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,(R u6 Z1925 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z886,Z3792,Z886,Z886⟩,Z1522,(R u105 Z2150 105),Z2787⟩⟩,⟨⟨⟨Z450,Z3291,Z450,Z450⟩,⟨(R u6 Z1073 6),Z4057,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),Z2379⟩,⟨⟨Z616,Z3470,Z616,Z616⟩,⟨Z1286,Z4148,Z1286,Z1286⟩,Z1830,(R u57 Z2503 57)⟩,⟨⟨(R Z763 u8 8),Z3661,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1440,(R u7 Z1968 7),Z2677⟩,⟨⟨Z925,Z3837,Z925,Z925⟩,(R u27 Z1540 27),Z2265,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z3076 u44 44) u58 58) u59 59),Z187,Z187⟩,⟨Z984,Z3879,Z984,Z984⟩,(R Z1583 u91 91),(R u105 Z2309 105)⟩,⟨⟨Z501,Z3323,Z501,Z501⟩,⟨(R u7 Z1120 7),Z4093,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1715 u2 2),Z2406⟩,⟨⟨(R u70 Z661 70),Z3530,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1339 27),Z1866,Z2583⟩,⟨⟨(R u1 Z804 1),Z3722,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,Z2016,Z2713⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3183 u58 58) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4025,Z1004,Z1004⟩,(R Z1613 u64 64),Z2340⟩,⟨⟨Z560,Z3375,Z560,Z560⟩,⟨(R u71 Z1155 71),Z4110,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u43 Z1748 43),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3579,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1385 27),(R Z1901 u69 69),(R Z2615 u59 59)⟩,⟨⟨Z863,Z3774,Z863,Z863⟩,Z1508,(R u121 (R u105 Z2109 105) 121),Z2758⟩⟩,⟨⟨⟨Z421,(R (R (R Z3234 u59 59) u61 61) u64 64),Z421,Z421⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,Z1632,Z2363⟩,⟨⟨Z580,Z3420,Z580,Z580⟩,⟨(R u57 Z1223 57),(R (R Z4136 u56 56) u120 120),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1799,Z2482⟩,⟨⟨(R u71 Z732 71),Z3629,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,(R u70 Z1941 70),Z2649⟩,⟨⟨(R Z896 u66 66),Z3806,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1528,(R Z2169 u122 122),(R Z2800 u120 120)⟩⟩,⟨⟨⟨Z460,Z3297,Z460,Z460⟩,⟨Z1079,Z4061,Z1079,Z1079⟩,(R u65 Z1670 65),(R u43 Z2383 43)⟩,⟨⟨Z625,Z3475,Z625,Z625⟩,⟨(R Z1294 u58 58),Z4152,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1836,Z2541⟩,⟨⟨Z772,Z3670,Z772,Z772⟩,(R Z1451 u61 61),(R u7 Z1976 7),Z2687⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3854,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u27 Z1545 27),Z2269,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2853 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z3862,Z952,Z952⟩,(R u27 Z1552 27),(R Z2274 u107 107)⟩,⟨⟨(R Z471 u66 66),Z3309,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1095 70),Z4081,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u105 (R u65 Z1684 65) 105),(R u43 Z2388 43)⟩,⟨⟨(R u6 Z635 6),Z3498,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,Z1842,Z2551⟩,⟨⟨Z784,Z3696,Z784,Z784⟩,Z1457,(R u71 Z1993 71),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3098,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z991,Z3884,Z991,Z991⟩,Z1589,(R Z2326 u125 125)⟩,⟨⟨Z527,Z3333,Z527,Z527⟩,⟨(R u7 Z1129 7),(R (R Z4098 u56 56) u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1727,Z2418⟩,⟨⟨(R u70 Z673 70),Z3563,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1348 27) u59 59),Z1879,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3739,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2039,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3204,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1019,Z4030,Z1019,Z1019⟩,Z1618,Z2346⟩,⟨⟨Z568,Z3384,Z568,Z568⟩,⟨Z1165,Z4116,Z1165,Z1165⟩,(R u43 Z1757 43),Z2463⟩,⟨⟨(R u7 Z706 7),Z3596,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,(R u6 Z1914 6),Z2626⟩,⟨⟨Z873,Z3782,Z873,Z873⟩,Z1513,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2770⟩⟩,⟨⟨⟨Z433,Z3247,Z433,Z433⟩,⟨Z1057,Z4049,Z1057,Z1057⟩,Z1637,Z2369⟩,⟨⟨(R Z601 u5 5),Z3441,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4141,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1823 u44 44),Z2487⟩,⟨⟨Z749,Z3642,Z749,Z749⟩,(R Z1422 u91 91),(R u70 Z1950 70),Z2657⟩,⟨⟨Z902,Z3818,Z902,Z902⟩,Z1533,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2857 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,Z3868,Z974,Z974⟩,Z1564,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u43 Z478 43),(R Z3315 u120 120),(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,(R u43 Z2393 43)⟩,⟨⟨(R u6 Z644 6),Z3510,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4161,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1849,(R Z2562 u58 58)⟩,⟨⟨(R Z790 u72 72),Z3712,(R Z790 u72 72),(R Z790 u72 72)⟩,(R (R Z1477 u89 89) u125 125),(R u71 Z2000 71),Z2700⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3102 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4016,Z996,Z996⟩,Z1599,Z2332⟩,⟨⟨Z539,Z3341,Z539,Z539⟩,⟨(R u71 Z1142 71),Z4102,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,(R Z2430 u107 107)⟩,⟨⟨(R u70 Z679 70),Z3569,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1378 27),Z1884,Z2600⟩,⟨⟨Z845,Z3756,Z845,Z845⟩,Z1496,(R (R Z2061 u72 72) u120 120),Z2742⟩⟩,⟨⟨⟨(R Z391 u41 41),(R Z3208 u125 125),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1032,Z4035,Z1032,Z1032⟩,Z1622,Z2356⟩,⟨⟨Z572,Z3390,Z572,Z572⟩,⟨Z1191,Z4120,Z1191,Z1191⟩,Z1773,Z2470⟩,⟨⟨(R u71 Z720 71),Z3613,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1394,(R u6 Z1921 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z880,Z3787,Z880,Z880⟩,Z1518,(R u105 Z2145 105),Z2784⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3260 u123 123) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2376⟩,⟨⟨Z610,Z3456,Z610,Z610⟩,⟨Z1274,Z4145,Z1274,Z1274⟩,Z1827,(R u57 Z2497 57)⟩,⟨⟨Z758,Z3653,Z758,Z758⟩,Z1428,(R u7 Z1962 7),Z2667⟩,⟨⟨(R u27 Z913 27),Z3830,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1537,Z2262,Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z978,Z3876,Z978,Z978⟩,Z1576,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u43 Z487 43),Z3319,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u7 Z1113 7),Z4089,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1705,Z2398⟩,⟨⟨(R u6 Z651 6),Z3521,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1330 27),Z4165,(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z1854,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3718,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,Z2005,Z2706⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,Z4021,Z1001,Z1001⟩,(R Z1610 u64 64),Z2336⟩,⟨⟨(R Z553 u44 44),Z3359,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1150 71),Z4107,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1744 u66 66),Z2435⟩,⟨⟨(R u7 Z691 7),Z3575,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1382 27),Z1892,Z2607⟩,⟨⟨Z856,Z3760,Z856,Z856⟩,Z1502,(R u121 (R u105 Z2098 105) 121),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3231,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z4040,Z1039,Z1039⟩,Z1627,Z2360⟩,⟨⟨Z577,Z3413,Z577,Z577⟩,⟨(R (R Z1213 u72 72) u120 120),Z4133,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,(R (R Z1794 u67 67) u107 107),Z2477⟩,⟨⟨(R u71 Z727 71),Z3619,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,(R u70 Z1935 70),(R Z2645 u123 123)⟩,⟨⟨Z889,Z3801,Z889,Z889⟩,Z1523,Z2154,Z2788⟩⟩,⟨⟨⟨Z453,Z3293,Z453,Z453⟩,⟨(R u6 Z1074 6),Z4058,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1656 1),Z2380⟩,⟨⟨Z618,Z3471,Z618,Z618⟩,⟨(R Z1291 u58 58),(R (R Z4149 u56 56) u120 120),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1832,(R u57 Z2505 57)⟩,⟨⟨Z768,Z3663,Z768,Z768⟩,Z1445,(R u7 Z1971 7),Z2681⟩,⟨⟨Z928,Z3839,Z928,Z928⟩,(R u27 Z1541 27),Z2266,(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z985,Z3880,Z985,Z985⟩,(R Z1585 u91 91),Z2311⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3325,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u7 Z1122 7),Z4094,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1716 u2 2),Z2410⟩,⟨⟨(R u70 Z664 70),Z3531,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u27 Z1344 27) u59 59),Z1869,Z2586⟩,⟨⟨(R u1 Z806 1),Z3724,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2022,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3184 u58 58) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1008,Z4026,Z1008,Z1008⟩,Z1614,Z2341⟩,⟨⟨Z564,Z3376,Z564,Z564⟩,⟨(R u71 Z1156 71),Z4111,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,(R Z2457 u44 44)⟩,⟨⟨(R u7 Z700 7),Z3589,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1386,(R Z1904 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R Z866 u2 2),Z3775,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1509,(R (R u105 Z2112 105) u107 107),Z2759⟩⟩,⟨⟨⟨Z422,(R (R Z3236 u59 59) u64 64),Z422,Z422⟩,⟨Z1048,(R (R Z4044 u56 56) u120 120),Z1048,Z1048⟩,Z1633,Z2365⟩,⟨⟨Z587,Z3432,Z587,Z587⟩,⟨(R u57 Z1225 57),Z4137,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1800,Z2483⟩,⟨⟨Z735,Z3632,Z735,Z735⟩,Z1418,(R u70 Z1944 70),Z2650⟩,⟨⟨(R Z897 u66 66),Z3810,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1529,(R u43 Z2188 43),(R Z2801 u120 120)⟩⟩,⟨⟨⟨Z463,Z3300,Z463,Z463⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),Z2384⟩,⟨⟨(R Z627 u69 69),Z3486,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z4153,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1837,Z2542⟩,⟨⟨Z775,Z3689,Z775,Z775⟩,(R Z1452 u61 61),(R u7 Z1977 7),Z2688⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3858,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u27 Z1546 27),(R Z2270 u107 107),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2854 u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z961,Z3863,Z961,Z961⟩,(R u27 Z1553 27),Z2276⟩,⟨⟨(R Z472 u66 66),(R Z3311 u120 120),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1097 70),Z4082,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,(R u43 Z2389 43)⟩,⟨⟨(R u6 Z638 6),Z3500,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z4158 u56 56) u120 120),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1846,Z2553⟩,⟨⟨(R Z786 u72 72),Z3707,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1462,(R u71 Z1994 71),(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3099 u122 122) u123 123),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z992,Z3885,Z992,Z992⟩,Z1590,Z2329⟩,⟨⟨Z528,Z3335,Z528,Z528⟩,⟨(R u7 Z1130 7),Z4099,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1730,Z2422⟩,⟨⟨(R u70 Z674 70),Z3564,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,Z1880,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,Z2042,Z2729⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3205 u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z4031,Z1022,Z1022⟩,Z1619,Z2348⟩,⟨⟨Z569,Z3385,Z569,Z569⟩,⟨Z1168,Z4117,Z1168,Z1168⟩,(R u43 Z1760 43),Z2464⟩,⟨⟨Z709,Z3598,Z709,Z709⟩,Z1391,(R u6 Z1915 6),Z2627⟩,⟨⟨Z875,Z3783,Z875,Z875⟩,Z1514,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2771⟩⟩,⟨⟨⟨Z434,Z3257,Z434,Z434⟩,⟨(R u6 Z1060 6),Z4050,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,Z2371⟩,⟨⟨(R Z602 u5 5),Z3443,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1234 57),Z4142,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1824 u44 44),(R u57 Z2490 57)⟩,⟨⟨Z751,Z3644,Z751,Z751⟩,(R Z1423 u91 91),(R u70 Z1951 70),Z2661⟩,⟨⟨(R u27 Z903 27),Z3823,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1534,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z975,Z3873,Z975,Z975⟩,Z1569,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u27 Z480 27),(R Z3316 u120 120),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u70 Z1103 70),(R (R Z4086 u56 56) u120 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1699,(R u43 Z2394 43)⟩,⟨⟨(R u6 Z647 6),Z3512,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),(R (R Z4162 u56 56) u120 120),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1850,(R Z2563 u58 58)⟩,⟨⟨(R Z791 u72 72),Z3713,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1478 u125 125),(R u71 Z2002 71),Z2701⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3104 u122 122),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z998,Z4018,Z998,Z998⟩,Z1601,Z2333⟩,⟨⟨(R Z550 u44 44),Z3351,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1144 71),Z4104,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u66 66),(R Z2431 u107 107)⟩,⟨⟨Z682,Z3570,Z682,Z682⟩,(R u27 Z1379 27),Z1886,Z2601⟩,⟨⟨Z847,Z3757,Z847,Z847⟩,Z1497,(R (R Z2062 u72 72) u120 120),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3209 u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z4036,Z1034,Z1034⟩,Z1623,Z2357⟩,⟨⟨Z574,Z3408,Z574,Z574⟩,⟨Z1194,Z4121,Z1194,Z1194⟩,Z1775,Z2471⟩,⟨⟨(R u71 Z721 71),Z3614,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u6 Z1923 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z882,Z3789,Z882,Z882⟩,Z1519,(R u105 Z2147 105),Z2785⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3261 u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1069 6),Z4055,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2377⟩,⟨⟨Z612,Z3462,Z612,Z612⟩,⟨Z1275,Z4146,Z1275,Z1275⟩,Z1828,(R u57 Z2499 57)⟩,⟨⟨(R Z760 u8 8),Z3656,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1431,(R u7 Z1965 7),Z2675⟩,⟨⟨(R u27 Z916 27),Z3833,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1538,Z2263,Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z979,Z3877,Z979,Z979⟩,(R Z1581 u91 91),Z2306⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3320,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R u7 Z1116 7),Z4090,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,(R u43 Z2399 43)⟩,⟨⟨(R u6 Z653 6),Z3522,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1334 27),Z4166,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z1857,Z2579⟩,⟨⟨(R u1 Z800 1),Z3719,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1482,Z2011,Z2707⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4023,Z1002,Z1002⟩,(R Z1611 u64 64),Z2337⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨(R u71 Z1152 71),Z4108,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1745 u66 66),Z2439⟩,⟨⟨(R u7 Z694 7),Z3577,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1383 27),Z1895,Z2610⟩,⟨⟨Z858,Z3762,Z858,Z858⟩,Z1505,(R u121 (R u105 Z2100 105) 121),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1628,Z2361⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨(R (R Z1215 u72 72) u120 120),Z4134,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,(R (R Z1796 u67 67) u107 107),Z2480⟩,⟨⟨(R u71 Z729 71),Z3620,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,(R u70 Z1938 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z892 u66 66),Z3803,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1525,Z2158,Z2796⟩⟩,⟨⟨⟨Z457,Z3294,Z457,Z457⟩,⟨(R u6 Z1076 6),(R (R Z4059 u56 56) u120 120),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1659 1),Z2381⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨(R Z1292 u58 58),Z4150,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1833,(R u57 Z2506 57)⟩,⟨⟨Z769,Z3665,Z769,Z769⟩,Z1449,(R u7 Z1973 7),Z2682⟩,⟨⟨Z931,Z3840,Z931,Z931⟩,Z1543,Z2267,Z2843⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3095,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,Z3881,Z986,Z986⟩,(R Z1586 u91 91),(R u105 Z2313 105)⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3327,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1124 7),Z4095,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1720,Z2411⟩,⟨⟨(R u70 Z667 70),Z3539,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1345 27) u59 59),(R Z1874 u5 5),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z808 1),Z3733,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,(R (R Z2034 u8 8) u56 56),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z368,Z3198,Z368,Z368⟩,⟨Z1011,Z4027,Z1011,Z1011⟩,Z1615,Z2342⟩,⟨⟨Z565,Z3378,Z565,Z565⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,(R u43 Z1751 43),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3591,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1387,Z1905,(R Z2618 u59 59)⟩,⟨⟨(R Z868 u2 2),Z3776,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1510,Z2117,Z2760⟩⟩,⟨⟨⟨Z424,(R (R Z3237 u59 59) u61 61),Z424,Z424⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,Z2366⟩,⟨⟨Z590,Z3434,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4138,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1803,Z2484⟩,⟨⟨Z739,Z3633,Z739,Z739⟩,Z1419,(R u70 Z1946 70),Z2651⟩,⟨⟨Z898,Z3811,Z898,Z898⟩,Z1530,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z466,Z3302,Z466,Z466⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u105 (R u65 Z1675 65) 105),Z2385⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,(R (R Z4154 u56 56) u120 120),Z1306,Z1306⟩,Z1839,Z2545⟩,⟨⟨Z777,Z3690,Z777,Z777⟩,(R Z1453 u61 61),(R u7 Z1978 7),Z2689⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3859,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u27 Z1547 27),(R Z2271 u107 107),Z2847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
