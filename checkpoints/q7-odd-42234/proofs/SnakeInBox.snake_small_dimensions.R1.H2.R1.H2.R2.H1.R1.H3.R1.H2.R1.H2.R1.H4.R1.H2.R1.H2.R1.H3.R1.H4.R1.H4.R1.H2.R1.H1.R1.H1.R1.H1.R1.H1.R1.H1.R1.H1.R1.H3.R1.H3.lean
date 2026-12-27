import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471392 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 116558433779736) (lf 548899) (lf 548899)) (lf 132503030833321) (lf 51132995510293) (lf 9445818463007429755056)) (node (node (lf 10330428896601853558792) (lf 139652204838996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614280873) (lf 999920078253801626) (lf 141304224751841)) (node (lf 14966595743) (lf 140200551866551) (lf 140202833862875) (lf 3424553)) (node (lf 128105521160357) (lf 5167996997) (lf 16712081641) (lf 3277151))) (node (node (node (lf 148439304618014) (lf 131952670539816) (lf 148439304618014) (lf 148439304618014)) (lf 29140480991253) (lf 47834326425623) (lf 140754200232120)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124558541550665770) (lf 68725987057693) (lf 3326211)) (node (lf 123156108132504) (lf 1613893) (lf 9371954918371161194654) (lf 3408183)) (node (lf 1417261) (lf 15906480325) (lf 7584194605) (lf 3424615))) (node (node (node (lf 12147957909) (lf 1490998) (lf 12147957909) (lf 12147957909)) (lf 34638307680295) (lf 136903762043093) (lf 1711436585126035516)) (node (lf 6241361947) (lf 33539064504349) (lf 123709890928797) (lf 3326221)) (node (lf 3557105701) (lf 14564335815) (lf 141302345474209) (lf 3490115)) (node (lf 12684992677) (lf 14966972619) (lf 7584211023) (lf 3391859))) (node (node (node (lf 1252047977422454807) (lf 138550948364346) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 31339772813337) (lf 136904298930329) (lf 141304358887647)) (node (lf 14832607389) (lf 1135011022429913260) (lf 53332690001999) (lf 3162395)) (node (lf 100617059377319) (lf 1044953874766020804) (lf 7449665575) (lf 3473749)) (node (lf 16040468655) (lf 132506252353743) (lf 62129856946257) (lf 3416479)))) (node (node (node (node (lf 17717067785) (lf 131951596797976) (lf 17717067785) (lf 17717067785)) (lf 131953275011240) (lf 12544200348022960848916) (lf 203417839091762)) (node (node (lf 101715094462601) (lf 136353804124246) (lf 101715094462601) (lf 101715094462601)) (lf 1116994424628740264) (lf 53332555817045) (lf 1157564759124410592)) (node (lf 12819095703) (lf 140200551833759) (lf 123710025162911) (lf 3195179)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 136355549880488) (lf 3408225))) (node (node (node (lf 13825851550) (lf 100067638165556) (lf 13825851550) (lf 13825851550)) (lf 11363446580124630417428) (lf 1540278906820018198) (lf 8523849851)) (node (node (lf 12550643867) (lf 139654889193596) (lf 12550643867) (lf 12550643867)) (lf 94905178124557991190806554) (lf 105181121531399715726917660) (lf 3482023)) (node (lf 3422855203) (lf 1459212463857246274) (lf 53332690051153) (lf 3522871)) (node (lf 3288703013) (lf 5436465223) (lf 8389500973) (lf 3309933))) (node (node (node (lf 14295670933) (lf 123157516910646) (lf 14295670933) (lf 14295670933)) (lf 11437260579666835947542) (lf 123709622509721) (lf 140754468831452)) (node (lf 4093878293) (lf 68723570810925) (lf 139103053717661) (lf 3260687)) (node (lf 11544101029) (lf 14564253833) (lf 8302034753247350751392) (lf 3211591)) (node (lf 1433647) (lf 16040845519) (lf 8523735119) (lf 3539315))) (node (node (node (lf 14429659287) (lf 1785946) (lf 14429659287) (lf 14429659287)) (lf 66524279136281) (lf 51133398278171) (lf 140754603065566)) (node (lf 2214846487) (lf 1564735) (lf 69825498701855) (lf 3178785)) (node (lf 1384489) (lf 1044953874766020744) (lf 1612349146718060582) (lf 3408215)) (node (lf 12819226791) (lf 1080987069898670284) (lf 13577312605488242360368) (lf 3539325)))) (node (node (node (node (lf 630813) (lf 98967321215016) (lf 630813) (lf 630813)) (lf 3959873587) (lf 120960776315076) (lf 25233924152)) (node (node (lf 6789122479188201341064) (lf 136354072559706) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 68725718605909) (lf 3162371)) (node (lf 1318945) (lf 1144019321196232862) (lf 140202699612375) (lf 3211569)) (node (lf 1400875) (lf 14027432139) (lf 15906463915) (lf 3375461))) (node (node (node (lf 10335994004) (lf 117659824472116) (lf 10335994004) (lf 10335994004)) (lf 101716973625493) (lf 122609976533143) (lf 8523833403)) (node (lf 14698143899) (lf 105015911211163) (lf 123709890977949) (lf 3178761)) (node (lf 10699336765825203077155) (lf 5839052867) (lf 1585320401457250336) (lf 3522875)) (node (lf 7315234853) (lf 7449731147) (lf 16175177901) (lf 3285391))) (node (node (node (lf 117110136348821) (lf 139650191573046) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091735) (lf 15101272277) (lf 1153060608667254972)) (node (lf 10537361557) (lf 103916399665325) (lf 9298167940976811278492) (lf 3227925)) (node (lf 30239321546787) (lf 14027366537) (lf 9445746396616225063072) (lf 3244363)) (node (lf 4228243499) (lf 62128917192783) (lf 16175194319) (lf 3424633))) (node (node (node (lf 12282224791) (lf 2064508) (lf 12282224791) (lf 12282224791)) (lf 66524279021593) (lf 104576584816600607743361050) (lf 140203706269886)) (node (lf 4228112411) (lf 69823216705583) (lf 69825364451407) (lf 3391779)) (node (lf 89464347826477860678582308) (lf 1486230763086635074) (lf 860201) (lf 3539287)) (node (lf 1450033) (lf 6107619411) (lf 132507057856721) (lf 3441023)))) (node (node (node (node (lf 1679517) (lf 116559507521576) (lf 1679517) (lf 1679517)) (lf 31339638579237) (lf 120960574849172) (lf 141303956185273)) (node (node (lf 7969822190145161576584) (lf 136354475212896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487979) (lf 53332555767885) (lf 3227907)) (node (lf 123705863954585) (lf 5570601027) (lf 140202699579599) (lf 3473717)) (node (lf 11745468587) (lf 14027432133) (lf 130857723052202) (lf 3506533))) (node (node (node (lf 46732801155093) (lf 136351522422836) (lf 46732801155093) (lf 46732801155093)) (lf 101167217803412) (lf 999917878962077846) (lf 1711436586065690716)) (node (lf 1286173) (lf 103366643761306) (lf 139103053766861) (lf 3195149)) (node (lf 3020202019) (lf 14362984647) (lf 141302345490593) (lf 3277119)) (node (lf 12684992683) (lf 14027448523) (lf 139104396091565) (lf 3441009))) (node (node (node (lf 47830836387863) (lf 119859250413626) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 14564368537) (lf 1720444884832075838)) (node (lf 12684894365) (lf 139100906021021) (lf 53332690034775) (lf 3227927)) (node (lf 3154436131) (lf 15638143185) (lf 195720318353444) (lf 3277139)) (node (lf 7449600047) (lf 14027448525) (lf 17114718415) (lf 3187075))) (node (node (node (lf 963870386419859607) (lf 123159530176596) (lf 963870386419859607) (lf 963870386419859607)) (lf 101717107875993) (lf 121510733373595) (lf 141304358969585)) (node (lf 6375858207) (lf 11732412989545260630046) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 128104447402149) (lf 14698537163) (lf 8121098345) (lf 3490139)) (node (lf 1369155862660497452) (lf 1744981) (lf 9445818464107210014896) (lf 98966247473176))))) (node (node (node (node (node (lf 17314627618) (lf 117657945423896) (lf 17314627618) (lf 17314627618)) (lf 97318457409704) (lf 1531274456545771588) (lf 1007699)) (node (node (lf 10330428900450345598984) (lf 119861129461846) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614280857) (lf 120960977551514) (lf 141304224686305)) (node (lf 10671579287) (lf 140200551866543) (lf 123710025195679) (lf 3457321)) (node (lf 101716705222793) (lf 7315497035) (lf 136905372803241) (lf 3318163))) (node (node (node (lf 1433759) (lf 136350717116456) (lf 1433759) (lf 1433759)) (lf 31339638464533) (lf 52232641372183) (lf 136904768684216)) (node (node (lf 1270046982769180699) (lf 139654083887216) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 94905178124558541550665754) (lf 68725718556749) (lf 3350935)) (node (lf 123156108116120) (lf 46734412128323) (lf 9371954918371161129118) (lf 3424567)) (node (lf 3020251173) (lf 15906611405) (lf 68727060930637) (lf 3457383))) (node (node (node (lf 14295441557) (lf 116560447045686) (lf 14295441557) (lf 14295441557)) (lf 34638307680279) (lf 119311441764505) (lf 141304224653533)) (node (lf 2214830101) (lf 68723570860085) (lf 139103322218701) (lf 3162383)) (node (lf 3557138469) (lf 15638077639) (lf 141302345441441) (lf 3178821)) (node (lf 15906218149) (lf 16040714443) (lf 7584210991) (lf 3424627))) (node (node (node (lf 1252047979033116695) (lf 139650460008506) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 66524279136309) (lf 16711884953) (lf 141304358887615)) (node (lf 8117414157133615939732) (lf 1135011022429913244) (lf 69825498701911) (lf 3195163)) (node (lf 11678318759) (lf 972891882010476680) (lf 196819964198982) (lf 3490133)) (node (lf 11745452199) (lf 15101206733) (lf 62129856946225) (lf 3441021)))) (node (node (node (node (lf 11342651529) (lf 136349643374616) (lf 11342651529) (lf 11342651529)) (lf 3691421747) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 119307280507017) (lf 138552827412566) (lf 119307280507017) (lf 119307280507017)) (lf 1116994424628740248) (lf 53332555817037) (lf 1157564759124345056)) (node (lf 14966579351) (lf 860289795624386718) (lf 140202833862863) (lf 3260715)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 16040960203) (lf 3440993))) (node (node (node (lf 1237141) (lf 102266661453876) (lf 1237141) (lf 1237141)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 8389615707)) (node (lf 14698127515) (lf 105016045559979) (lf 123709890978005) (lf 3514795)) (node (lf 2886000675) (lf 14295867589) (lf 1585320401457348688) (lf 3359035)) (node (lf 4094042157) (lf 6376005711) (lf 13429788193594314162220) (lf 3342701))) (node (node (node (lf 99516339658901) (lf 131953610063926) (lf 99516339658901) (lf 99516339658901)) (lf 11437233557518980268054) (lf 16711885015) (lf 140754468831420)) (node (lf 6241361941) (lf 68723570810909) (lf 9298167940976811344076) (lf 3293455)) (node (lf 12080971941) (lf 15637995657) (lf 9445746397716005191840) (lf 3227975)) (node (lf 3288719399) (lf 8781650092566125297862) (lf 8523735087) (lf 3252619))) (node (node (node (lf 100615985504407) (lf 1835104) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 104576584825608357357961290) (lf 140754603065534)) (node (lf 4228128799) (lf 34638576148527) (lf 52232909938767) (lf 3211553)) (node (lf 26940786663461) (lf 1044953874766004360) (lf 1908841) (lf 3424599)) (node (lf 16040452263) (lf 5839167571) (lf 13577312604388730732592) (lf 3359103)))) (node (node (node (node (lf 630829) (lf 100066832859176) (lf 630829) (lf 630829)) (lf 3691405347) (lf 990910679573102740) (lf 206716307046456)) (node (node (lf 7969714099905612644488) (lf 138553095848026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399027) (lf 51133398294557) (lf 3187075)) (node (lf 53328528793625) (lf 1144019320927797406) (lf 122610245099679) (lf 3375413)) (node (lf 1342097980676988962) (lf 13758980293) (lf 1958091) (lf 3391845))) (node (node (node (lf 1220629) (lf 119858847760436) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 122060287959238) (lf 8255135803)) (node (lf 120409073901723) (lf 104466222637226) (lf 121510733455565) (lf 3211529)) (node (lf 1351717) (lf 5839118407) (lf 1585320401323032608) (lf 3178813)) (node (lf 7315365933) (lf 6375989319) (lf 16980484301) (lf 3342703))) (node (node (node (lf 954862087519273109) (lf 1523770) (lf 954862087519273109) (lf 954862087519273109)) (lf 104465954168998) (lf 136904298930389) (lf 2089087)) (node (lf 12684861595) (lf 103916399665309) (lf 9298154428528259072156) (lf 3277077)) (node (lf 2751782947) (lf 15638143173) (lf 7315726373) (lf 3342667)) (node (lf 7449468971) (lf 62128917192781) (lf 16175194287) (lf 3449251))) (node (node (node (lf 14429708439) (lf 2080894) (lf 14429708439) (lf 14429708439)) (lf 101717107974313) (lf 104576584825607806998102042) (lf 141304359002361)) (node (lf 6375596059) (lf 69823216705567) (lf 69825364451359) (lf 3522851)) (node (lf 89464347826474012186542088) (lf 1486237360290627659) (lf 8121098345) (lf 3359067)) (node (lf 62125695688745) (lf 5839151171) (lf 141303419314385) (lf 3473791)))) (node (node (node (node (lf 1679533) (lf 117659019165736) (lf 1679533) (lf 1679533)) (lf 31339638579221) (lf 990910679573102740) (lf 141303956054201)) (node (node (lf 7969822190145161560200) (lf 138553498501216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487963) (lf 68725987057749) (lf 3260675)) (node (lf 123705863938201) (lf 5033746499) (lf 140202699579551) (lf 3506485)) (node (lf 12550774955) (lf 14832771277) (lf 1941613) (lf 3539301))) (node (node (node (lf 46732801187861) (lf 138550545711156) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 122060220711062) (lf 1711436586065690684)) (node (lf 2214830107) (lf 104466155389082) (lf 139103053766813) (lf 3244301)) (node (lf 3557072931) (lf 14027382981) (lf 123709890961617) (lf 3309887)) (node (lf 11879686309) (lf 14966989007) (lf 1135039063399170220) (lf 3457393))) (node (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 136903762026649) (lf 1720444884831944766)) (node (lf 14832378013) (lf 139100905971885) (lf 53332690034767) (lf 3277079)) (node (lf 3691307043) (lf 14564335753) (lf 195720049623076) (lf 3375445)) (node (lf 11879702699) (lf 132505178595533) (lf 17114718383) (lf 3219847))) (node (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 122610245001371) (lf 141304358969569)) (node (lf 10805829787) (lf 11732696719070832476190) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 128105521160359) (lf 119860593524939) (lf 7584161833) (lf 3277149)) (node (lf 97318524526761) (lf 51132995625029) (lf 8892402629997261095088) (lf 100065759117336))))) (node (node (node (node (node (lf 1122313) (lf 119856968712216) (lf 1122313) (lf 1122313)) (lf 131953275027628) (lf 1531274456545771540) (lf 1007667)) (node (node (lf 88520954929301) (lf 123159664394326) (lf 88520954929301) (lf 88520954929301)) (lf 136901614182553) (lf 122060489179290) (lf 141303956250849)) (node (lf 12819095707) (lf 140200551866527) (lf 123710025162959) (lf 3522857)) (node (lf 128105521160329) (lf 5436448837) (lf 16175145129) (lf 3342687))) (node (node (node (lf 1695903) (lf 138549740404776) (lf 1695903) (lf 1695903)) (lf 11363464596172608782372) (lf 1540282755446358086) (lf 1153058409375531192)) (node (node (lf 1270064574955225115) (lf 138555109113976) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 94905178124558541550600218) (lf 68725718556701) (lf 3416479)) (node (lf 2617548835) (lf 5704818755) (lf 9371954918370892693662) (lf 3473719)) (node (lf 4094009387) (lf 8707854109071898132676) (lf 68727060930605) (lf 3539303))) (node (node (node (lf 12147990677) (lf 117659958689846) (lf 12147990677) (lf 12147990677)) (lf 30239992635415) (lf 15101272279) (lf 141304224653501)) (node (lf 4093911069) (lf 68723570860077) (lf 139103322218653) (lf 3211535)) (node (lf 10773132750418941878306) (lf 14027382921) (lf 141302345375905) (lf 3342661)) (node (lf 15906349229) (lf 14966972615) (lf 69826572574799) (lf 3473779))) (node (node (node (lf 10671562903) (lf 1736788) (lf 10671562903) (lf 10671562903)) (lf 31339772715033) (lf 9150593986187843240088) (lf 141304358756543)) (node (lf 1302559) (lf 1135011022429847708) (lf 53332690001951) (lf 3244315)) (node (lf 12215189671) (lf 1044949476048404616) (lf 196819964198950) (lf 3539285)) (node (lf 12819226795) (lf 16174948557) (lf 13577312605488510992464) (lf 3473789)))) (node (node (node (node (lf 11275534473) (lf 138548666662936) (lf 11275534473) (lf 11275534473)) (lf 3959857203) (lf 121510599237829) (lf 25233924200)) (node (node (lf 101715631349909) (lf 139652339056726) (lf 101715631349909) (lf 101715631349909)) (lf 1116994424628641944) (lf 68725987057755) (lf 1157564758855909600)) (node (lf 14966841503) (lf 1144019321196298414) (lf 140202833862815) (lf 3309867)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 1941707) (lf 3490145))) (node (node (node (lf 1269909) (lf 1474612) (lf 1269909) (lf 1269909)) (lf 11363464596172608667668) (lf 12617996332616565440534) (lf 8389615675)) (node (lf 120409073885339) (lf 105016045559963) (lf 123709890977997) (lf 3547567)) (node (lf 3422871587) (lf 14228750533) (lf 1585320401457348640) (lf 3391803)) (node (lf 7315267629) (lf 7449747535) (lf 16980517101) (lf 3162479))) (node (node (node (lf 117108525703317) (lf 136351656640566) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835849238) (lf 14564384921) (lf 140754468700348)) (node (lf 6241624093) (lf 11658617006051033448476) (lf 8265136760400524181660) (lf 3326223)) (node (lf 12081004709) (lf 14564335813) (lf 9445746397716005126304) (lf 3342663)) (node (lf 4228259887) (lf 1712209) (lf 13503584177088541343790) (lf 3375481))) (node (node (node (lf 118208171548823) (lf 1966192) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119913) (lf 104576584825608357357961242) (lf 140754602934462)) (node (lf 6375612447) (lf 34638576148511) (lf 69825364451415) (lf 3277089)) (node (lf 31339370061863) (lf 1663051) (lf 925801) (lf 3473751)) (node (lf 16040583343) (lf 6107603027) (lf 141303419363561) (lf 3383707)))) (node (node (node (node (lf 147339658756124) (lf 102265856147496) (lf 147339658756124) (lf 147339658756124)) (lf 3959840803) (lf 120960776315028) (lf 206716307046456)) (node (node (lf 7969822190145161576596) (lf 139652607492186) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399003) (lf 68725718605901) (lf 3195139)) (node (lf 53328528777241) (lf 4765294659) (lf 140202699612367) (lf 3391797)) (node (lf 1342104577880981547) (lf 14832738507) (lf 1958059) (lf 3424613))) (node (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524836) (lf 122060287959190) (lf 2072701)) (node (lf 14698373275) (lf 104466222637210) (lf 139103053766869) (lf 3227913)) (node (lf 29139809902627) (lf 1468220762757849154) (lf 141302345490649) (lf 3277117)) (node (lf 11879686315) (lf 7449731143) (lf 16980484269) (lf 3375473))) (node (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 123709622493337) (lf 69826438225983)) (node (lf 14832345243) (lf 139100906021045) (lf 9298167940976408625308) (lf 3162391)) (node (lf 3154452519) (lf 14564237449) (lf 7315431461) (lf 3178833)) (node (lf 4228243495) (lf 1513262256791076940) (lf 140203907735759) (lf 3473785))) (node (node (node (lf 14429905047) (lf 117661971955796) (lf 14429905047) (lf 14429905047)) (lf 101717107974297) (lf 122610379350219) (lf 141304359002353)) (node (lf 4228112407) (lf 69823216672815) (lf 69825364418639) (lf 3227941)) (node (lf 97318121824421) (lf 13893214411) (lf 7584161833) (lf 3391835)) (node (lf 62125695672361) (lf 6107586627) (lf 141303419314353) (lf 3506559)))) (node (node (node (node (lf 13691617436) (lf 119858042454056) (lf 13691617436) (lf 13691617436)) (lf 33538661834789) (lf 1761367) (lf 140754200363224)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 34638576115739) (lf 53332555767837) (lf 3285391)) (node (lf 88521290514584) (lf 5570617411) (lf 9371954918371161194702) (lf 3522869)) (node (lf 12550791339) (lf 15906513101) (lf 8389533805) (lf 3359079))) (node (node (node (lf 1243022086335823893) (lf 139650057355316) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 846777897163456660) (lf 123709622509781) (lf 1711436586065559612)) (node (lf 1946378261) (lf 1548349) (lf 123709890928845) (lf 3260685)) (node (lf 29140078370853) (lf 15637995717) (lf 141302345474265) (lf 3350935)) (node (lf 12685025453) (lf 16040730831) (lf 1957999) (lf 3482023))) (node (node (node (lf 47832447049751) (lf 131953878499386) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 16711950553) (lf 1720444884026638398)) (node (lf 12684861589) (lf 139100905971869) (lf 69825498701915) (lf 3490073)) (node (lf 3691372583) (lf 15638077577) (lf 1603340847951675428) (lf 3391829)) (node (lf 11879702695) (lf 15101206735) (lf 1144046262788145326) (lf 3375485))) (node (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297241) (lf 122060556427466) (lf 141304358904033)) (node (lf 10805829783) (lf 105015911309487) (lf 123710025195735) (lf 3375401)) (node (lf 97318121808009) (lf 1679437) (lf 8121032745) (lf 3342685)) (node (lf 132503030849709) (lf 51132995624981) (lf 9445818464107209818288) (lf 102264782405656))))) (node (node (node (node (node (lf 17716936713) (lf 123155503644696) (lf 17716936713) (lf 17716936713)) (lf 131953275027624) (lf 1531270608053633044) (lf 679987)) (node (node (lf 101715631349911) (lf 131955757547606) (lf 101715631349911) (lf 101715631349911)) (lf 833265998702641304) (lf 1810525) (lf 1157564759124410608)) (node (lf 14966579355) (lf 140200551833775) (lf 140202833862871) (lf 3162411)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 16712016041) (lf 3375457))) (node (node (node (lf 1695919) (lf 139649252048936) (lf 1695919) (lf 1695919)) (lf 11363464596172608782356) (lf 1540282755446358038) (lf 1153058409375531192)) (node (node (lf 120407194837147) (lf 139654620758136) (lf 120407194837147) (lf 120407194837147)) (lf 94905178115550791936065562) (lf 105180088500219139439820828) (lf 3449251)) (node (lf 2885984291) (lf 5704884293) (lf 1843297) (lf 3506487)) (node (lf 7315234859) (lf 1695823) (lf 8389501005) (lf 3178861))) (node (node (node (lf 14295474325) (lf 119858981978166) (lf 14295474325) (lf 14295474325)) (lf 11437260579666835947558) (lf 136904298930391) (lf 141304224522429)) (node (lf 6241394717) (lf 68723570860061) (lf 139103053717709) (lf 3244303)) (node (lf 99517413531813) (lf 15638143175) (lf 9445746397716005191888) (lf 3162439)) (node (lf 8707709976289488486564) (lf 16040714439) (lf 69826572574767) (lf 3506547))) (node (node (node (lf 12282175639) (lf 1753174) (lf 12282175639) (lf 12282175639)) (lf 66524279136297) (lf 1794139) (lf 140203773386943)) (node (lf 2214846491) (lf 1135011022027194524) (lf 69825498701903) (lf 3277083)) (node (lf 12215238823) (lf 1044953874094915720) (lf 196819561267238) (lf 3359063)) (node (lf 16040452267) (lf 16175079633) (lf 13577312605488510992432) (lf 3506557)))) (node (node (node (node (lf 368669) (lf 139648178307096) (lf 368669) (lf 368669)) (lf 3557187619) (lf 121510330671253) (lf 206716307046456)) (node (node (lf 101715631349897) (lf 123159932829786) (lf 101715631349897) (lf 101715631349897)) (lf 1116994424494424216) (lf 53332555816989) (lf 1157563659344281824)) (node (lf 8191210140627843104918) (lf 1144019321196298398) (lf 122610245099727) (lf 3178801)) (node (lf 8560118009301034107016) (lf 7315628109) (lf 1941675) (lf 3514795))) (node (node (node (lf 1269911) (lf 116560312827956) (lf 1269911) (lf 1269911)) (lf 103916265447573) (lf 122610110881943) (lf 8523833435)) (node (lf 12550660251) (lf 103916399583387) (lf 139103322218715) (lf 3383707)) (node (lf 3422904355) (lf 1630279) (lf 12986944728738600452128) (lf 3440955)) (node (lf 4094009381) (lf 5302214727) (lf 16175177933) (lf 3211631))) (node (node (node (lf 117110136316053) (lf 138550679928886) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579116744491030) (lf 136903762043033) (lf 139104060407996)) (node (lf 10805813403) (lf 11658900734477227884572) (lf 9298167940976811344028) (lf 3195157)) (node (lf 1368103) (lf 15638077637) (lf 9445746397715736690848) (lf 3195211)) (node (lf 7449485359) (lf 53331750412365) (lf 17114734831) (lf 3408249))) (node (node (node (lf 118209782161559) (lf 2031736) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119897) (lf 104576584825608357357895706) (lf 1153061708313116862)) (node (lf 2080595991) (lf 69823216705591) (lf 52232909938719) (lf 3359011)) (node (lf 89462576903014139050622984) (lf 50033081278531) (lf 991337) (lf 3490135)) (node (lf 8781505959783715651750) (lf 5704933443) (lf 141303419347177) (lf 3408255)))) (node (node (node (node (lf 1417373) (lf 1376296) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 118761551593620) (lf 141303956185305)) (node (node (lf 7969822186296669536392) (lf 131956428636256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 67624193466427) (lf 68725718605853) (lf 3219847)) (node (lf 1297054836638056472) (lf 5033730115) (lf 140202699612319) (lf 3424565)) (node (lf 102816082665643) (lf 15906480331) (lf 1663147) (lf 3457381))) (node (node (node (lf 46731190542357) (lf 131953475846196) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524820) (lf 118761685827734) (lf 68727732019261)) (node (lf 981886983952629915) (lf 855787295844155546) (lf 121510733455517) (lf 3178765)) (node (lf 2751766563) (lf 14430101703) (lf 123710025179297) (lf 3309885)) (node (lf 11611234469) (lf 7449862223) (lf 139104396091597) (lf 3408241))) (node (node (node (lf 30238650343447) (lf 117660227125306) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 16711885013) (lf 1720444884832075870)) (node (lf 10805813397) (lf 139100906021037) (lf 1826911) (lf 3211543)) (node (lf 3691323431) (lf 15637979273) (lf 195720318353476) (lf 3342673)) (node (lf 7449468967) (lf 1513271052884099148) (lf 140203907735727) (lf 3506553))) (node (node (node (lf 118209782210711) (lf 119860995244116) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297269) (lf 122610379350171) (lf 141304359002337)) (node (lf 6375596055) (lf 69823216672799) (lf 69825364418591) (lf 3211559)) (node (lf 92919941079177) (lf 14698520779) (lf 8121032745) (lf 3440987)) (node (lf 1369121227842879528) (lf 12470404365078758056002) (lf 9445818464107210014928) (lf 92369177608216)))) (node (node (node (node (lf 385055) (lf 123156577386536) (lf 385055) (lf 385055)) (lf 33538661834773) (lf 52232641470535) (lf 140754200363192)) (node (node (lf 50031738724379) (lf 136355548954736) (lf 50031738724379) (lf 50031738724379)) (lf 94902964506261946789871642) (lf 68725987057741) (lf 3293443)) (node (lf 123156108132508) (lf 11880072519325024026691) (lf 8265145767599913156766) (lf 3359031)) (node (lf 102266259734699) (lf 14832738501) (lf 7584194637) (lf 3408231))) (node (node (node (lf 1243039678521868309) (lf 102266795671606) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1499191) (lf 14564384981) (lf 14020088513050138345532)) (node (lf 4093878299) (lf 33539064504365) (lf 139103322218709) (lf 3293453)) (node (lf 3020234789) (lf 13356277897) (lf 141302345474257) (lf 3547567)) (node (lf 15906250925) (lf 13893198023) (lf 8523751535) (lf 3359091))) (node (node (node (lf 1252030385236410391) (lf 136351925076026) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 31339772813353) (lf 15101272217) (lf 14093884496544365527102)) (node (lf 14832345237) (lf 851282596235411612) (lf 53332690034719) (lf 3522841)) (node (lf 10846928735012546469922) (lf 15638143113) (lf 7449944135) (lf 3424597)) (node (lf 12819243183) (lf 16174948559) (lf 1974385) (lf 3391869))) (node (node (node (lf 10330428900450345598996) (lf 138552693194836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973658265) (lf 122060556427418) (lf 141304224751857)) (node (lf 12819112095) (lf 105015911309471) (lf 123710025195727) (lf 3408169)) (node (lf 101716168319113) (lf 5436448843) (lf 66528037642281) (lf 3162463)) (node (lf 132503030849705) (lf 46734814781461) (lf 9445818464106941382832) (lf 1245208))))))
set_option maxRecDepth 524288 in
private def p2471392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc3944a8f920e158a546c59705752a2e01782b4951305041144a878c5e296a542c4250ac6241c3b6493192621e72541c9410cad29ce5398434950315b44d58a3b0cb527a64f487e294ff25dc3074a7d857a25e23ddc7bd0f75252e30689df08051d8e3b1894b044d29ee1248909048d1b1e3638020927b24f43064a798cea256a53bc0210d921ec437681168f1b1e3c3c64a7592ee1902539c055049129c62ce855694df173c3474a6d80aa10aa535c3f1145d29a622b862094cf18b4161863c94cb15ac30647d1916e16743e84a63923e1f723dac7ed0f6929864ea863c94bf1f443074a5d8b7e15cc52dc9eb0cad2966296863d14af1f7c3c44a5584fa0262529c59b0c95293e0198a4e94a3012411d49f380de27ca527c321082d272e0a085588e3f272c38f4a4d8282156a525c5950575292622789d8948f05ac2f34a458b36155a495c92b0041290e01c82289483055c2b246a582ae18242b286a50f811fae3f58404947f091c51ec7f10e471f4c3914a3b8fe21e863e987a08ebb1d742024a3980de026251bc0c30a5928d63b7878f0e4d28ce3b487e10f8128c63b387cc945f016c2134a299452089a516c2bd044928ae1f5840294531d9c3894a27865e0d92512c5bd0cd1288e13d825694430a0430f4a1f87d6101250ec1130a6127c64f88558943724342ac4a19895e193250bc6750c95285633a86489427138c32b48bd917a1e52508c2770469283e2b7860c941b1a0c3244a0b82ae159a504c8d704911a563ed869491c323840104a0784160922502c035044d260601c89808d6f1adc00a48bf84de18423e8c8bf0fa1280e1f5869380721012348c6930d212806306803913ff1f5c355840493fb00e411342e387260cb2170c2e3002e0b824fdc64d0c9613244cc49f992260dea4fbc39f06590d0621a8341087523b625d88ec93eb117c2a749f3888610da4f8c90d0c1927be30081e10bed27b63e7860c93d71fc44f4c6a70c19279e005809693cb141419b843893c7136429649e185de26924efc9490f9d277604b8417067e10da4edc4bb119d2766141862093af252420549d5927e1f724e9c44f0c4527462318622939f118c31049cd8b9e24524e5c7ed0f21272649684248ed71f4c3b547678fda1d9a3f5c7eb0cad271e48f8790938b008417c87398d921ec439c49c38b5a19224cec6d50fb21ba21d5c3ab13392706207823a8eff1f643bf49bf887e10d2366c7850d47008435186cc937b0b0c15149bb87e2136423649b9816a12124dbc44b136b097431049b384ee188a382c2d50c9d1ab635687049363172432b47018fa61c024d7c10d03d20c424ccc5b7133126b645e8716935716fc2b149a98b7e15b42b249a786020ad24d2c4e30cb523be0f480288fd723bc3f549a3865e158a4d0c2770c41267e2738531133b0eb432b47338e660b3a38ac7e10e29266e27e84348f271f843c949998b72007236ec78f0db9265e2c0861c932b0cac20846a78d4e1f42370c7d90dc1264e08683129323196c1db86588d8b008405286c50dc71f6c371498f8b3a15b42ac498d8b9e19aa4c5c425076a195a4c4c2d50569261e13b845d0c41261628589838bb219a24c0c3eb080d1c0e13b82548d531aa4381497f8a1e25f61bc848492f7184c4bcc63d12ef1f3c3efc7e10fbd25d6220862092e7110430e4971889618724b7c44b128925b646a871292d7161c4a346a58d4a1e7a4b4c5871289259e33d89658b0e18724b1c4dd0cb5258626b843492bf10f4283843492bb255c112495b8b9e19a24acc5870c3d2556255847e8e3b1ab438e475d92aa1d724abc71512ab1a943e7861092a72504308495184e6095a355c6ab0ec51e5e3cb87bd0ec1253e114894d8ec6252e3c7871a92931f843ae49478896188a4a2c2810c45250e47e871892831f3449fc7ed0fd524f62b1893b923e1f3249cc90d0c2524de3e887d30f7124d6288843a8d3b1a740524933891a18f237cc7cb0df11cae15086af8d5e1caa498c6af0f9a184a497c333084a0edc2b1492d8ed61f4c3f8492b8d8e1d2e3e5874a8d2f008434b86c489d70fc4275833308491a5e34b8709032524a621f84369217184c385c90b0e291a76373869d0e16064a493c27704ad249637387b10e15248e10682c304492486105825f02ae08a42b38713123f1fb43ce491d8cf611843104913872a244a48dc441086924661e3891783da00a248ac6790cd10e5e1cb84828dfb1e743f686fc92270e5c32449118baa243e33a8668921b1e4c485c7e10f9d242602e88c6920f1ef43d1490580661012481c0e10569240615a810d08fd23fe05a847e91fb1aa43cb48fb80b6092247cc157048d23de02d8039084e1014477876691eb145c479c515005123c63528715044d23be357875a91b7000c0a188da91db12e400e48eb85b2233a474c2d905ae0072473c377003923962ed88e38bb200a2470c6c511bf005435cc6970d711a46348800291bb000c46dc0150d221f6435b48d9848e235e3e688d58fda1c7a469c5790ab1234636187d90ea9233e2da85b3003923361bc88cb8a2a11f2464c2ef0cb1231e0ad88c582ba230e00180210d2a1f6c36248c18d8a008245fc639117b1a9c3f148bb8ae621b245cc06f086d22de2bc860e916b013c20b48b390da22c62b9860c915f2104456c263105922ae2b7856d113d) (q (ReplayFast.packedGroup 6 0x98c02f4b69903e226441a8b6784da2d961068b63968218425acc86505d22d6440d8883106222141f6820d16bb12245a5872116ba2d86377875a96bb101401c880308c6188412e827d11f221125acc86905d221ac416848907d608344ce87730de628cc39087890d5614ac1d483eb080a100c01c83250fee118c310825d04fa29ec40943818ede1224235840306360e045ac4b4d8cda2cac5a6885b10aa218c415885910ae122459783ed16ba25243b78403143e11b4235832500762d843a087670fea1e1c32d86570a5a03ac1d881d916772cec0514b61884e03bc3b980a316bf083c34c86e496bb215442d885907da2cbc24487690f121fbc21284270a5614b432d8657075203a40ec86a30d7a1d5c3738b5b08da1ddc3af8403064e16fc1eb4b5b81d202ec0514b4d96ae2d344164b59875e1dcc10a875096af18c43198894969b2d344324b558db21b1a5a6c869169a205a5a9cb0b16a31dcc3f74b4d9656219c435899d87da08342448b4d0ed21e24213852b0a5a03a45a8825f04d6017c23686f10eed017e074809f022e267402f4b5182820fb410686f10de618243bb86ab0e3a11b42358a1f153e027c1bf8039057e045c5a7c6a10dd92d361f68b4b841a1dca5a4c499168f0c9c201475186e21a643a84b45906a20cc26c8830968721e443b84d910e92d063b987ce967f1ba408b4b3d87da1224295852d07561af437681170176030c23684050ebe1dda59dc6e311812ce63a78370966f0fc4213499f8a5a267c24c88e0966b205c136882c96672ccc133826d10512cce408826310252cc65888b2f8c6218bc42c4b2d8c622c42595cb2b165a223c2768884965b137427188829657227444684d911292ca61088246964f06642cc451b8a32146c01443c587760f141b44b25902e2c8e2bd886c96430f4c1e888e0963f0d341a985fa963b016c2154b1b9636204c13887fa963709a413387f69633213442f8b0b114d2c5e0858078962b0f1419c4b119622214a589c2ef10812c464208b0b85de196a55bc8271416214251ac3c90bba148601185248a3b1484012851c93bb18b431488629357180c3028427146a092a4a1c32b06c51fb63e188288fc3105c06f84108fb701d412a47d98c5618b442c47d38c5a167431c47cb858618b42ce87c3135a18ea3e4c1570ee6159c3e3c42104951f162bf860e8f87050449147bf80921ec611c8237038205223c7c14104491e0e22c862300de2af44ee4779827e15623bac57112851cf62b689aa83b7076c58540158e7a0052001c73d000500863c180208d3f1e0c34f46bd8f621af2350c7b10d411a6e3d8869a8d331f2c34c46f58f961bd236cc7cb0db11b463e586d08d6b1f2c35a474f8fb61d3a384c7db0e111b3e3ed86ce8e0f1f6438346d58fb21b52378c7d30de11dce3f08ab682631f84098476f8fc21dd2396c7e10e591bbe3f686ee8d831fb4360473f8fda1dca364c73f0d911cc639f87308dbf1cfc36f431f8f1e0c7a3acc78f0ef11d063c7876e8c131f2430446f38f8e1822378c7c30c111bbe3df86088d971f1430443f78eb20fda18fc741063d04c637881308d931bcc09846c18dde04c2010c6cb00411af63648020802b1b0400a46bb8d760052350c6bd0029000e35080028d3f1a7c001469b8d36000a34cc6990005298e2b68a6285f716fc17d49e18c62278256dc28515b52b661428ad8939715c44e548c98c622322587c6290cb12c360db814c961706d41024b0981c2135400d82e6960f0de423e4b0580160da2581c37907952c0613088fa95ff002c04d4afd8b22120a38bc7d30e2d2bee08382b495f316bc2d8801c95ef233c3254af583360aca579c0cb0c791b0e361802095e314043364aef8a0e19b2576c4a115d70b2c31e4ae983b2075c1234ae785ee2b96274865a95c700d4165822695c3032c11346bf802a1e0c35f4adf89da0fc421247c1891a21da3dec6290c751a5634a80028d7307dc00a86b90e211e8e3ea87bd0f461f3c3f087c10ac6182418e833495bb06741594adb8b0e118c3124ad98016118c04c4ad78c56123431c473982b6159217dc5c10b86008439c82fa91a30f5c4688020950f1374543493b8a2219c20f8c1f1029e061a3dac93b0c191e763da879c95ab161c3114ad387e221da568c7df0f6d2b3e0fb80210d861c3a3a3c7d90e8d2b3610882ef05452b2e4648840959311fc23e81c501a6244c00e430f8212043448d430d861e008c1864a938fc61e2c2508a930c792a3e3028a8f0cb12b1e17f891892bb18144ae4ac58992131c00e4ac38986131400e417f830205fc1b54ac18032006c16f4abd84fa01bc55e8099157f0d2c21b4abd81ae047c0808434957704341884ab98ade183c49d85669443160c5104ab78f82182255ac679155d2ace2eb83030cd52ac60ff85d70bfd2abe2258996955b0c243364aab841a082c41f4aa988821052553c3090a3619b24a1c1411286272a552c10908751b0e3ec86c29287250c11249c78ac6271c2ab4a338c1228cc2124aa38d1e19a23d6c7d90f592a86010805f0d921ec436d4a9f841a08923cbc4030f2e156a54ec6730cd12a6e33c861c942718a45094a998c5218e254bc56d0aad1d7e3e9875e8f2b1f4c3ca4a8f951e1fca54ac597090929362b88a4c94c718a42ce89ab14c618e2549c0c50a592a4639182488e53) (ReplayFast.packedGroup 6 0x2e4454f8ba1071e04d435b86e10e0e2e725e6cb970647126c53387e70f1a1f7449f87e30e2e1d7c17882f305862a7c5d08b77026a0c8c36dc4e70db50c8e36183231181018e031882c9593121c5644bcb91822e4c5b68403064a1a525e4c6c311822e4c5e48b6d0eb92f2601b83238d6e0c8c34a4bb989c62e92031c86b00c621c25b6c3ef0d292dae0ab8b6d0cb1258639087ef0492196c02a8960813f18443e7871516ee2e843eb878d0f9a24fc31881350d362ee417982f10caa1b92031cb6b013e2e540314bc780761adc35d86910d6a2f160a98007800e05ca031c06310e52f0e1f5888c97831d8c50f4bb58dde1e442ac499f889e1bca031c063176a267c59a8822977f135c2718baf1035267e5da8063172d1c6e28780288dcb1c6c08b899e82df083430887cf0e2a08a401c8b7717421f5c3c687cd127e1f54354872d0cb2196c27484e70dca2edc36188c10d621ba438786b70dc62e4c08b80a50a660aa41e9812b000e07e40b746e5839e074c0eb816f0552029437286b5000d2ef60e781d702e12eee0e988e0976f18443e78949176d1a6e30887cd127e196c27384e90cb21f3c38a8ba10e5a04d4106869b07de1dca34dc69b0d321b9c36380a503a60aa25dcc6110f9e1c545d087cd127e252432b865909d2139c1788bb78d861b1c46086b717260c8c34c4bb580c6205c43786110f9e1c543c9820d028215f45c78b4a97671ffc5d7c06f1757113421a432387de0c8c2014b5584922ba45aa806095930af4326471b8dd21bac3618b930db70eac2954063902e018c12f826b15922102031c81700c6050410686db09ae19545d5871b0e5e276c32682bd05462eb604e847e97570a442de864b0c9212ec16f81bd070216042fc46db902e050436d88cf0976193415e88170b3608343ba471b8e2e2a7c15e89db0c991b6e2de82910c96192415e848709762a7c16f87130e3606840de893f0f1a2c4432d82f305e21b6c564c7ff08c62d1236dc52d0a5604541e68b210bfa21b2031cbaf09ae13a427384e317622eac32c82f11192083456588670d7a23045d686db159200e424388ed0452068438d86ab0dba018c205807f022a0c9c46f4bab8fe21c5c5d54bb18282205a5d7c8170cae1fc438b814117572a7c15e8baa975b1ffc2278b44975719345d4c9db0c952e9e225836a83e7179c2f281f316412e961f584269747016c3fb4ba1841a0b0401d8226972b18c44394b6b813e2dac5ca8870973f089c05e82a28f47138c27384e9104a229413686110f9e1c545c88793041a15f448582c1171a15f43e6893f0cb20bc4351874d0f452e760c980a5054d2e565ca88649737167c1e985e4971b05044e585cb17192e6608b852e972b205c5ca8b9784da21ba5cac81705222e52485c1410afa242c54f4b95896a193432481c50b3621bc16f80dd08320c8430885ad0f9e2c943c98b87828215725b5c09f10e225c443246c583a61b12564c64d159219224b8c4b50c9a19240e2897101ba00744898b31805a120a4b8c4b510ef115c20a409f905a21ac4398b87013e2d5c40b8971166213745b588769727127424c88de972309b45bbc20d16ed2cc640b826d10ca18443e687d7127e1e345988b6b84da18443e787150f26182c10681410afa2dac5c7c229167b0ffc2ad4b318cb60bc41798295167925c64388b5712e22e24434886f041a0a4443283ed09122cc214ac48907da083413580390d261d6c3b2873f0e3a11b414a822696630504225862104ba253c5a28b30929f00e44a7869292e31fc4106897110fa2244529c3ed0de126de1f7869092e326dc0a087f10e2e2a7c15e8a530ad625c2529c7f10f2a294c2ac4b8790d620b4439809f102e2e1c0a0826d041a15f430787cf087e293a5c6c55b11820e3446f4b8b8c96193426488ce8f5716ac00a87aa970f2e245c3856b12e621ba5c4c4dd10d12e1e5ab886f0282083422089730c42097452787ef0b022dca5c2c141149f1e4c38a855b149e08a25c1c443170301bc21a4b7f822e14ca5bec15502a6230a541ca830c1d2dee306886e96f301bc12a4b77857e04f41124b75958a19225b9c3810cad2dc607084cc96df2c2c177825f02ae2db651e8b2896d3029401f86d10dc92d9e17782488a3b1fbc32b43818b7e21b204fc51d0522027c1c04b6585e60bc44704b5d84da184204fcb2b013e219a5acc07d0a59027e04f8868969b08445a84b458c4209f43ff409f813e21aa3acc45b0de709f4310409f905a205c5ab809f041a0fc43b987ef0cb621ca04fc141041a0fc41fc8b570dde1bcc3b98a330f0e1c4c3a087590fde109c04f887296871b4435d409f81ea0bc432b83b50d7a1b0c36986ed168a11b4296809f16852d16106848f09161adc15f822b153e09ac01f4b43852a045c1358a9e87032d341c08852933b0c24014483384fa273a1c0c381168626744198b4516b2220c1f58b6a96b30fb45b484d911122d9c40d499d90662d1410682e9133a206c441888507da2d724cec86b09b221a21c0c381106718cc434438196b20e0440c887710ea20bc43e83f116cd0e061c088891036220c418826d07da2d921c0c3eb16d226744088839106615f430687cf0f9a25243b38381084926761f5899d16d720745b38890933b08341f58489133a208c37786f30f0e1f343a087590a5a184445f842708da))) (q (q (ReplayFast.packedGroup 6 0xaa415181a503a62e4c460469785de2efc409409f9792027a0a8c655149a17941c788de813f138c27384e909ae121c318820d013e21f4400887504da255c5ae87cf0f9a11fc39688d5013a2ebc42182ef11922ca457482a902a21a5a04fc46710de139c4ab8b93149a027a34dc63105222d9c34d8b0b1632204c4218bb30dc91a6e10684e909ce138c34d88231032204c599861105de23243e787cd12921c5446a8b5516522ba401c8693118208a40928b6c8d37139c27484670c6208345ea826b0d3621f442188bf12ae0bbc46487cf0f9a1c5439688d5140a2ca4574815111821b8c38480a514a52f5627184e709d208345ea887d108609b417788c90c221f345eec8d516a92f56233886f1626027a5b3cb6717aa205c5d9c8650c62196c17882f3176621ba5ecc13504512ece31888bf17661f5c3c686da97ab205c5e4c69b10c9281610682c114091a6e2338bc910de00e41358631041a22fc3e787150d3608a25e4c2f109ce13a44378bb3807209ac10688bf12ae1f3c4a48715045204d45e44b67902e2d9c5d6c86510de1b96318865b05e20bcc4ab8bad02df2d743eb878d0dc9027e1368631013e05ba5d6c26d0c221c2c5d0495784da255a5b3c4e316ce219a5bfcb2116fd2d9e26b8bb294a7064c1544a4d85e60bc4460499f8b521de246cc21116cd018e031882c8f83011c07143238cb60bc4179863d0c7214ac36d82c5071223820d1c57702ae2364307406390e6205c52681a30522018c4ee825f04da09ac5298323111e212444c88070eb2267c43c865b09222eb2191c29113ba129c4238891100a2f544cf87c106452eb64ea8a6694a721ac526826b0346018c5298be517592f56423875910092eb65cb8a4c94a70a444ee87c114ce1f8c4348865041a294a4cfc99f16551f0624d87c0949b205c43581a30522018c4ee8a4d094e21a2526ca4d0e3a1fa4533848d10d1293617882f3041a0b0c54f8b77044e04d45d6848d09ba299c3ee87e70e7e24fc3c68a4d14ce1f9c3c687dd127e2cfe36d852d0d86030c59f4bad97b62f52526cbed09ba1b6c29588c111be1a541bf83f508d51dee06d809a894f123426e832394ce275432d41a38646068c4138881094e097c136826b10a2229c3ac880e8e3303bc05244a78646068c413806317ba220441384a7114e0b0c533877b0e3223f44408457149929a607a80eb01052936243841106422932485c5710ab51dee243820d0d8b089c2a9c03310ed129e161890a863b07440c941a3834621aa0d3c4a70d421dea0d1c32308ce083403182c3052227745d6831d1032068c12e86c50cb61fc43f787170d4e1f7c3968a6715da18ec150849f034e1aec368855314d2208a4bac45b0c41154e137860d007e154c11546c584ba138c40d869d12ea208a34ecb3304de2f8c3fb41a3841a0b0c5cf869d0cb61fc43f787170fbe1cb454f8a6705460a840d18127093e1afc350870d0dce2fbc052469d973e083416184e909ce1b14271881b09ce13a426b8b9f0586299c31d8487093e1a743088823088225cc2088bbb867a10ca34ec20d0f9e1f3438a872d127e2a7c150865903622eea18ec20d05860a444ee88650d3a097412f826d04d62f6432d87f10fde1c5c3b5872d05460a843ef8467041a0b0c14889dd14ce2bb431d849f034e21bc310831d17bd2f662718bd917be18825ecc84d17c2202a34ecb9f0d391cae3958b9f841a0b0c5cf469d88ce08341618bd90fc61f7438b86af127e2a7c5bb82a30542196432d813503a613a434e4bd988ce1cae10682c314ce18ec24f872b17d2196c3f887ef0e2e1cb454f82a305421adc09a8bd90e0e2fbe00f8192863b1adc35086bb0dc21b4c01f80a5045603bc09a842b084e0c7434c4b9f95da1f8c3ee87170d5e2e7a5f6caed135a2b8a5f5c4e709d208341618be90d8b1f74357893f05460a84362865897d3139c274820d0586299c31d849f0e56237c4608be90cb21fc43f787170e5a2f641514be9841a0b0c0e982a117b61cba395c20d0e552eb65d6881697cf049c0d1819297c7135c2718b8310352eb6191829100c627745d68be310ca09ac5f2cb1308ae2d125f1c063052227745cb8bac827b04f41154be189ae138c5c1888897bf110422d880297ab1f8c5ea4bad975a2f765ed87e2975b2eb45edc7170f852eb639782c30c76299c24f848715da2eb42d487f105e20bcc46f89b111812eb617882f3041a0b0c26b84e71182237c0d38bad054d2f563978a67093e2bb417882f3041a0b0c54f8b7717b204d435f8bd5054d2f5e17882f30c221f3c38a8b7711be23042738bd697b32ddc35086e701490fde00083f697af1fc43c586eb17ae23024abc95717212f5e1d581170a610c8e1918872979b03ac296432380c60a444ee8323179a21aa5eac70d03252f4e1068bd18de21f8a395cb77034e1cac3894bcf967a219a5e6c49b14ce1f7449f865b09ce13a432c82c3041a1abc15081d305461f8c38b875f08ce1af446086e7014a00ec1158405024e2db25cec03b04552cf62278b80939308ac202813516d90c8e148806313ba2e74191886a931713d44c5462589ea27244d84323902e126c53387e30e2e0834161832304ba09ac3ff814104561e5423186250de215ac59e4b9d902e0bc41798467179a2264136861104da083416187cf0fbe1c543968a670c76) (ReplayFast.packedGroup 6 0x21ca09ec43f082103ce25a841480c7018c435409f8e2e089a031c817027a0b0c04f8631041a018c38084a710ca126c53387dd0d5e24fc151865b13221964079820d0fba1abc15081d305461f8c38b86bd11821b9c5e98b6d014a04d45ce472b935a299a380c2c30c62083417982f110ca2c4c24d8a670fc61f743f3875f0e2e24fc3c687010ffe1b6c52689c9167e135c2718bce8e0309ac4fe469b935a089a031c13d058618d404f8631041a018c1fc868b0e02135c26e84e909c62a2458c869b173e1cac3f187dd0e2e1abc1138b6905451a6e12f869a963318c4106826b17da13745f54a899626219c03a891a8e030b0c318820d0e022a2432d87f10fde1c5c3ef87ff14ce116c2438415006605041154a8996261ffc22d827d0b02188a380c63104d61c04253865b0fde1f7c395470184d618c4380865717b61fc2380c631041a09ac5f6870094af0fcc2124701858608343ba85a90b92169c5b246ed94ce295c295413d827a205a0b6c0970132035c08f413d813e018c09e816d10e11ba602a8ba48d2f0fac212416d8cfe2a24374886d0fe21c8c10688650ffe05b426b84e310ce2cf422784351626210402a825f049105b63ff87f50f1a1fcc3dd87f10f421c5c38087950fde18c410686970dda16fc12e816d07a226a454081530ee60fac1f78b6d0e920cd2376c5bf0fe21c5c5bb87f30f761e8438087950c6208343768b6e94ab01bc2278a548d2f1ffc318820d05e60bc4589827d0d2e16fc58c83d1118226a40a98b6d0ee52c663ff816d88c6188c2b585e902da26a234bcb1305e20bcc1068b7717421a5c2e286ed8ffe09f423186230ad605045cd873d0452156c18a8bc68d2f230435e8b930dda1a5a374c86d1632135c27484e709c618c410688650ffe219c59e844f16262b2c42084350b8e097c02a86c31182258412486e90e2a1c9c5bb8ba10f1a2e4c5bf4b198c622c6432d4a89841a09ac4368b8d0fe21c5c432803915112e66321847c971b18c458c8b238b7e196258cc63116262b8426b84e310ce1e0e22587a2827b04f4438809f16462c643f88631041a21a43ff84dd0f062dbe5b788408f0709f43c1886707e21bc258cc0631632027a591c063013e19fc58c84570fde09ac1068b2317092c6633f863110d221b426e8ae18b7e195a09ec13d10e107ce124884e827b04f404f8631041a018c33f84b503e619643f887950e2e21b42bd8ae10ffe116c20a841100660c840a0822b057a193c2cd8b8695c3083422b826b096a2e32362c02d082907ce0318ae1013d04f604f806316321fc43f987170f761b14438826b05e6083433f84b50ffe21b42bd845b082a00cc2df813d028208ac15e82c10c9e166c0f9413d841a0afc09e46c580c6027c58c87f30f761fc438b887105e6083433f84b510da1b143ff845b171b235c20a46c5896a15ec5bb820d140a16fc0f9859b0c9e0af43624b6795c2195a58cc6311632135c271887110ce12d45aecaa9169f00b423f4b198cae21c4570c67f07011b96372847c813f018c04f86350d1129ce34a8a4c94a7127401d8a1e92af14b429580e9022e0f4c5a748d780662a2204fc09f10de205c3f886a716b9027e435809f10dd22460838030813f027c40b46e5820e120a34bcb211731027e04f86e50d2d211e29686db14ed1a5e318865b04da0bc41798b5d0f9e1f5c35387150f1a1a5c5eb89b10d7a1bb408b88018a620e1c29646e58c62196c45f826d0f9e1c54502879312ae0bcc32b89b10dc91e8e03a84348e5f08341f887728dcb15f45c646978c62196c17882f3041a0b040d28b3f044d027e43786310f461a5c04f826f0c221f3c38a84dd10d209bc26b820d0d3a138c21f88668aef15dc0ab860f11ae2ca234ec4b5082a11fc01980d1108e089a34bc4e309ae027c106872f0d2e138c27384e909ba135c1068801090e1b9426b847f013a138c318869d10361fdc3088b8308861f3c40984150e5a2b340268847857a2016467864e8dcb09b45ae87cf0e2a0694396895709ae121c23f809d09c6139c27483f90c62083437286590552074c46086cf0e12064c09a803f0451069610681a48d2f138c27384e909ba135c106869710032cac40e8805170609b45ae88470f9a0bbc5ee88c88d2f138c26b820d0d2e1cbe412880d111609b45ae8b8308861f3442788d505de29ca34bc4d7096a11fc23e809d09c6139c27484d70c62083434b869d10361fdc3088b8308861f3c3e687d710261054208872d11aa1e344648ae9159a01341c986bd057a0b0415f801d0dda193c2dc8b7f10411a5e1368b5d0f9e1f5c3c687cd11aa1cb44ab84e309ce13a426b8631041a1cbc32c82a305520af416081d30c9e1af43768b7f0b5a1a5c3c0c15716511cbe27186e589ae0bbc34dc8410ffe2e0c43346978ffe212c5c18886813f027c4354151949a05441c388de852b0bc417986310d7a1e0427c816f87d61dca04fc09f1712205c5d688650c62196c14a86971121027e34d809f102e05bc432886f0d2f00e4135820d117e1f3c38a8a8882df05bc43241a585822b820b7c49d10de18c432d82f105e6255c0b7409f890e18c410684d709d2139c04f8823103211fc04e86970fee09bc45f80390f9e1c543968227057e2e4c52681a50cb11a5e271881b09ce13a426b86310d2e19640d2872f0d4e18445d78b32834b)) (q (ReplayFast.packedGroup 6 0x2f2436181370d62001a63ac25718460952639c23518e30b44169801c8f671a8c3d94c6f8606176c33845a38c7218f42d182c70d6d31b61408283001931ae220841098d30e8c070801c98cf0fd434c49998ede18bc23589b50cb60ec407880bd03b21af436386e70d32028c10a87728db718bc26e860d0f9e1f343eb8a8712961dbc49f878d064e26d432d86db0a5603c40ec88d0898b318c2628ac31332319616b864a967711cc23580f101822cea631c64d0c920b644cc4c61919e0b743264c5f87ce11442a34be197c211fa62ec20b1465316e1e98499189531663c0885694af0c5452b42b781c2035415b42fb84be0bea62bcbe9143d315631784ed0cad314e1c9837a98a306f41024c4f836e067a626c23704760a040a44c4b89c614aa624c6770c911ede19383250f6d06b66248c47177a06b2623c5590ef2311a0d6cb7d118205c40d688de977b05545de8564989304fc623c13711b9311609d820f0451310e2d685f693bf277c2034c4180ee0952395c72b124530fe33a866a987b0fc426c8424987713cc32d4c3980ee096a01ac2cb006a08b261bc76b177130ce1f88c32986b0f341b24c3389da109a618c62f09da196a617c6750cd930b61f884d9084d30ae24d8a2a81db176428a867081d703ac076865a9853077c1024c278ce217b43364c2580de11244cd4c2383d2058a610c1eb02c5307e25789c2983b016c5d24c1b85aa08ea60cc4910c5618f260bc3ed0922101260ac443082d304e1d98562982307b41894c0f833a0c0c15d4c0d864a1a62605c19d0575302626c8a2e980f160c143476380721d8c5014b9f82ae2e7a602c69b0c75300e17b824901ee196a5c3c5a7170e0e2c31c4c0185ee015c1244bff8c222ff6518842897f712d420c4bf989ba18bc32d846d05d22fde04e82b48e6b0b3c3508734979b13945e64bf580ba109a166c6a10e6a0b325f9c45901252b9631882f315c91dc6137877097e319dc3344bef819a032450f4a1b85ea2ba432c457d8afa050450d860e8dbf043408382b688171d8c20540818dbe02025f6c45d0c3928a61f58039145228ba5f5c09b012e03f408f4be9828604ec5f2c03b17c70c9c19288dc91ef0fac47b4be18782120a5efc105061514de2ed866a8247048c08e853701fe19b25eec101023d2f6e14189ce97af10f420a4bd585062f4e0278236979f16041b54bc986620ccc4614bc785b60b7400e4bbf85ae0b645df47298e5218225dfcac5003a0e843244bb3874200725d6c4e116392e7e3cf856491e323c43904b97856a06e415d42fb841615b44e581570f22247c46a85650496091c07a82fa964703ec2a44a6396ee155a284c4bf0c9219340e28509003a0e744e3c5470aa2040408e450981b2037428448db86020aca3f9cb230aad1ede09d88da8f3b0b242d4863a87ab083c3b943878c5216742b685bf0fe6195c1c38563138e298c3cf87a107161e4c3ef87b90ab218ec2f280cd035e00541d585290eae0f521c3c5bf0c521fcc32c879d0cae15b42ce83870f721edc3ca87df0ab2155c31c863b071603340d78b9693fb09dc12943878c5216fc3f98657076619643ce80f90ada16742f286c30d461d543a689fd0aae23f43f28639070e14a41ea49fd87660c541c2833509c60f523f9c5bf0ada18a42ce87f10fde1fcc3ca87a10fbe1eec2ac8557135227f431c863b0bce06bc1c581cb019a1ae25cbc8df172d1e762df856d0b3a07540e689a90f3a179a5cec2c309222536113894d08092e5e1d980f911812e36195813c96ff13c44d84b77864210425b7c45d132f1a144cb49b587da11b23f4c6830c9905460a888168ee300e445f870b8e16089a0a8c15110da0b0c31881410af6167431d87e30f2a156236fc6df0ee11cc63ee873f08d51b5e39887e882a3054440b45098d0212fc20d8551069e18720a8c15100c61424438845d10da1a0426b8631041a0a445bb8b7f136a1b5c389886910ce2dbc43283ed0ddd2dbe3e288d78056246a36bcb7f0d0221a427884f311ae21941f6820d0c6205042bd8b6f04521b5c4608a4d007201842e38b450fe22a46548884091af083446b87c496ff13b44344b77895e152c324864d01b2071416f46cd8956105227cc6cd09f114260a8806310e211743408631052205042848b45162221043f8825f0e2e2a7c15e8ae195ee1314326450990da05043408631041a09ac57087f10e2e2a7c11482bd00722e2c432415182a2205a282c5090a0a00a25b7c20d16ee2e8446f8295164723f436545c78c620bc42e386588f8b12fc20a415180c621c45cb815110de2e5c318886d0f8a1f3449f8ae08d3b12fc326457f87aa13d600a8756852b0c9c2cf8b8682a321b40a884f509ae2c4c43787ff04da15fc22f82951702219a14ac60f0f9e1c5426b820d0a4e13b414a869d10d10546436826b02a213d627a8b23167f183c4374b238c621f3449f8b2289eb15fc437415184d6135c437857f0c1e1f3c3ea89490e2a1eec4838b9102a2219c2228433065e1cf20a8ca0509ae083427a84ed02a221a4501869d90ca114434e429589da13d41068294963318c45b94a8989420b1c31e45a5858a169431d4a478ed61d7c5d2807d143d27f64d4859d148e15624e4c1530ac9018e031882c935b11fc01684188e031ad435d44a78a5603b429941d387a60e342f2406380c6) (ReplayFast.packedGroup 6 0x1ab610586ac85f7209c41e82fb10a136a6451888709c6225a6d3c9eb0cb5369634686489b4718a432d48898e421f3c306884d10162c044444da190ca367e24d886a9b3b0b6400e4d1d98e23472498c56f12621592175c2eb05da2302495c2db0b72192a003c1570faa241c2b283b50f9a235430280070496091c574833501ea24aa358c7690e421ac26cdca2b08060fb444149f587ce27d26ccc0730875110e2218c7c9b2f110c60a804f082a0e7c5628bc7028e08f260ac04f18293656171836493f719d44fd4d9380ce0a3a6c8c3090a1a19c268acd150cd51b5e1618cc70dae0a8a370c6e1014530fe2eb8c3e9a3710fc68d4d8f82c2096a12cc16104b136362858bf09b170c24038825a945300e44298a2910e130e61848c38949f293c3e74d8983be17f248bc3c9021a245a6c3c075087506fe2ff85f7037e080a37ac6f50d753616347866c840b06340c581bb0409360e1398ce49b031f7c56b4d7f88aa34d420a4d7d860e094a2a1c0970122033c08f85430cd135ee18086709af3174c0ff85fa948723dc52184cf0936127424c81430e6935de0cf859897fb0fac5fe860c9aeb2acc33585d5005135ce2fa85ef038d2ece5548c6b01ba2eca473c47f08fa02b44734d7184fa09ec0064d6f888210ca6b6c2d715e9326625f8c989ad719dc5774d698b0e115c13d86229acf1ffc6aec269108127ee4fd8d5d1ac5359622b85811535358e3258649098e2f1a6b0c2a9054a085416382c511b9357e32686491abb16dc5e34d5b8be6152a6acc6751ab227ec16b8ac49ab319d463144c58d0613120f3c66b0cda079c1e480289aaf0ac469445d18ba2174c014493388ce1f644994d55808633026a9c1b305992d8e1f58b629aa30fbc4634d4f8ade050c2ac81b3044935362b78556947309e451c4d4b8b5a16626a4c4b7096600726a3c0d917a534e60278d38829b07040a64d45838608ea6a1c51700512cb63358b2d04b535061d083a3083134fe2188b168687141c577866903da0c2c67880ff08720d0c2a74d3d8d0a2aba69dc953186134e65e982391a6f0704375c0e105c91b3e0e281c30479045e1f584050a5a030c03e8117007a1b3c3754ad195a217921e1c3c3177b1214017893495f70c0c15981e70ce11cce0868afa8d5b097c0ab85710282156c3c8879b123e2354356871d0aca159c123824b177a05c41128229076a03d40d580c90d861cca69ac4bd09820072699c65d1a6328ec2b24cb58b7e32d44d44d2f8966120a44acd2f115218ac44a4d2f8c5218bc4494d2d9a521662695c5cf0b3219ac694c1e5033d349e25c84bb1a4b2f1c57b4c6198c21922691c0df046d34860e1801c9123042c4484a87877e0dea36dc56f150e12241f685bf0db5347e0868d189a3b02b415c4d1b866e10ca68cc10508fd345e1848d15860e00a2689c00b08c934462858d0f8baa19a2686c1090061312e24d84e307d618a43f887ef0fea1d7c3b587df0f1a28ac50f8425153218f4625832701920ccc2d484f49a1731ec0c1c183001934261428afe8ff3016c3fc4d0785de08441274d05870e20da681c447086534063b987ef0cbd04be0978192885b13dc32d80f5085933fe4158211105133f6435886d10ca219c67dc49b0b3a33e61f58cf797a218e267ac85d102a0bec41f4cf3828220523f6c7ed102533c6084830a99df005c26a4ced8b3a2172675c62d10a533a601c8cce973b19b45ce866887730e44242847d01aa0e6c26a439187720e441f44ce785c6121423e80d5073e1352672c16104a5279e08f812101ae279a671c0dd05cd338613d81628a6f0c1c29b48fb8a32260a478c8f111f5337e1b3836907320cb266ec1df03192e760848918965b07ac01447c98ae21f22514c3ed165905463298150899f082c51444cb899600642674b2d841a2e720a8c21702a115f6136857c945309845144acb85222cb2544c631159515ee3168a88852b15ec14a45a58c5a16923bcc5710ef1331e3168cc6933f15c44cf4b7f8c5e2dfa585c63116152b363188acc99b710f43e24cd983c6067a66bc043006133561778b2899a70c041294cd180de09d412b4ccf8c5a0b0c6024ccd807209841134ccb89ce26c2664c04f04fe08e2663c2c30c75235e46b8aa8998b0a1431146b18d6228ba661c9a306c5330622c8414997f013c11d4cbd84fe11640278afe85f7167417d4bad86662eb265dc20b049504960928558961f172c58781d50ac932e61c68734996f0c842ab4a7d94fa1832580c20b160132d651d865c9967298432c4cb189362a62657c327129532b62d086b6995705340c74ca98416089a653c65b194b03d42134ca387d6252a650c4a50c79327e13e86228f0b1a8c3c284fa93171d9c49f898a993b172c5874c9b805608e2089c1130a59326633b864c82f7096c0bd8254992f1834486855a941b16b45064c9593921a42649c0b505711b46368803c99230b0c1134af38e2a1f7c165822d12ba2bca647c0c309eb13d41eb4c8b8b3a322c2ab4c8d816a120a645c8fd0fca18e2644c25f0ee9321e3b9872111f532161f88b5118612f661078bd89907026c01580989903166c2fd4c7f802a237c3ab88c101d60f5c2984c7d809e105263dc33906d131e62c18c7784f6187a3e3c2d505651ac630387c6800f1f3446a86050496016c12380f50faa241c354856515d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c9c01448998302309a43ecb331b821f3c3c9871508162054679890a8817205c3e1882c8797060461384d70b9e19ac2c28e2706a60d3c1e58871067a38541ab856b1c362f7471782891906102c1958415003a00b46ec85970905102e19082e30b32120c0c8809d1486226443e849b0815290e59f8cff0c221f3c38a872d105a3864316886b10ae20fc3fe8a4310a9386667f8e1913d538be7158e2d80921052715c32d05c6006c714cdd109060524016823a9c4f060461385170b9e19ac1a988cd1c36388c1958415003a00b424180490b2e3762711c2e30052166424181e31c3b00bc12d4e1b80320cb402384149c330a9c708887099ff2aac67f4e1385de210a55bc141102504de43188a7104e2144440821102ae099c30987cf0faa1f343c98773120e23542ad83ef156e159412381370d2a0ed41754dfd866210926e9c86105de213a566c353069e151a3f6c72d0e2a1fb47088acc9b57050441d4d89896a27da1e5c5010cfa151c128c4ab13ed07ce27f83ca830306041cf81f30b020944148848705d20c8419e832d095612d46a4834f0b0e066c6c48dd306f211d423c8d6f05720af46388dab1bbb0bfc17e80289b5736ac17d862914c237126e9c59903da37f41e489b89b130c0c1828e168e3707940ef81c683e706047098e19073e36242c2840f06a60944190856b067a12d42558d49096e1c6c70d8e1d1c460ba401181ed164e047c23c803100aa01e457f825d03e637743078dd283e71f3c3e68793127e23547128dc50c0a18a40f94e25914629c44544e1d9a9238740f68b2708ea10ca38dc4b509560ba417e871b10e6374c30687cd127e3714710c62910e136262c48181069e38647098d49096a103c25582510d1236247108e238626042405980309c430bfc0cd8e1f805217441bc85989c3b1c6c1898109021a10e238dc2ff0e3610ca70dcc710d0e06dc6494e1984a20c14181833d069e385e0148b038a2a17645814e158a2210ca709c9f7030138361bc80289bcb3794446497992f21832703c2670345380e258801c904721544408151105d102e42f8839058621f442f8823101620e401c826b041a102a6e7c0df01c208ea6d9c273047136c60f686688f0309d411c42518302094423a8ded021a1e0418849eb99e6325a3c0c10d0a2a345c18542519c0e060419e832106a60d5c1a789f70956103c25a87811c060c347048251062237b46e78e1684a309440f6831084a3121c174856b1606383447781df1bda11e42c4803104a2061c0998db31b8e27ac6d84e03896a12ac2c08e091c05383e03188528f0306044fb840f069e0d5c1a98e07067a1e047078e151c2612dc25586690c323864704c1091c11386608f830b013637b403c8e1788f200c270ac4b509561a3c3348e1383da0c2c082859309093846161882c9c1f0c2418388e31c1b2c0c0144e0b8c5a322a3c0c181069e0e7c19e84870642173c196840f096a352458185cf122a345c3c0830b19e238260828030967f2cd443747818b0a173c174856b03ca077c2fe8dd90f7e09743c087e31c122cfc302862d107e217c0d188149c13218442788a50aee209259fc63d057a08ec099855b11fa1f5459f47818e461a9c307885f10461e044264e0783022eec08684750a1e38166f680289c070c443448d8983da3622700c4391bff00bc2424db1914a322c44f468798e208ea0c0cd1f030238046f58e0109ae37fc68f818105220ba4190802703da0c0c0f282fd1bf602d41bb82b906a60cf41a78d55057a31c420a802b008e24a400e852505ae271c34385810b0e36ac17d86290cb61fbc3ef863b1b47167443642fb85f6228a343c56b0d0e16146d5886f1b921f3449f8da31b61380647f81809bff0604171847d122e37ea6fec5810bb937ee2cc82b1090537e668c8b07960e00a20c0c1811a3e0c4468f81811bdf23340144de788fe00b4444c353082906066f78d1f0642009c0f281df1bda0ddc1a9833d069e355420a802d009200ac023847f1252135c44485250302161c0a589c70d02379a0c0c4150056012401981e905d215ac0c0864f0c921a0c15e830d04ae09746fb886e813f027c3f84df79be6183c3e787cd0e2a24fc32d86050c6237d6113882a9be7218c451883d116e0834385418183020c326f8c8a71ba7374c4524181805601240ef81e503d2095c6f38181051d22260248d5503be0794174856b060e19943248de70266052c2c38c971072156c3c988889bdf0b8c6df8ded005211f41e4832d003634b26f6c1ed164e34b26f5c029078232326eec8a71bba183a36bc20d0dad37a62df885c98b3211462c881a9bcf012402382e1038e00726f2c85702a220c26f1cdb710ae28bc3fe49eb93d637126f0c027061533ce679882a9bbf10f43d14ddd90a2098c41e4ddb84fe08da6ecc5f50b0a052c17081c69baf22bc4374dd5886e14926e9c387113d374600c801b05c9373e128868b0c4137361818dcb860a00a26e4cd670c1d371e4ee863110c1371632d86590b7e36a26e1c85f10aa1dc43fe4dc19666183a6dfc10d020a12026decdbb00c621826ddc06310c60e1c42e49bd841a26f24efc9df0c1936e643d83eb110d36de42b83eb10a92eee1a98bba9b6b2cd430a4db19b6220f26d9cc97114d36c645388270282325a6d7c2030d1217f26d6c281046936ae412884f1076) (ReplayFast.packedGroup 6 0xc842b588731b8e322c43643538f2e0d4a0a8c0850b0202141a984530d9a011c19e80850b0e1fcc4398353069e114c36682511b6e28fc0a88da09b6f114c6db8823805631d23f9c08506a6114c02486cc86a70cf404285810b0e378c6de8de3010a161c2c08353065a0064171834f13ee0cf40c083210ad637cc67f87f31046371c5918de508fa0fac26b86f10fe22c426f9cdb704aa37c601784829bc702142c3832d00360b8c4fb8e288fe7218c45488a310a216744ee821116461bd43f94a3f99fe218445088251076213c6e981570b7e232412f8a3e9b6f186413e89c6867b0cf4042867312e227dc3244da199ea20aa19ec871010a0cf42c08da10642214c436856b105a16746db4da190e20c842b588530f2e121c705886c99e709dc3d8479786a638b219ec181010a0c842b589f7065a0b8c19e83530b02161c70a8da11bc637c467988550f2e215a6f8cdf110fe382c43d4df19be22094445883b02821e5e1f587969be318b46c287e30ebe28ac64588869bc7374400d8b31189936865788da110e12bc633d8af09bab277431e4dc393ba36126d9cceb1b0b18f4651ce1110a52f0e43f8ca311152d3e4328ca310cd2c8e27e847c93031f3449f88a79512214a3fcc87310a605460a8882c8fdb115463e470b90c2216c24d88548deb2f0c440466184e608d2294c5290bd114e6058847e8a6b03c4052431d90f2221441a8981100d079e153831d0545029e053801c832318b43f641798bb600a20a2cdc31055027e37a8144810b05e46c48085013e0d4c1a7864903221a342818b2308fd06460bc8d89013e1b94171835301e6145c5a7417b8e16183a04fc1791b1202140c0856b032236140f3864f0c92379c15e853509ae1b340198b3106ee2f1c2c4802b02f633fc29c885f114e20e45658dd7013d14e66aa8d670a7237dc6f98b131bd114e66f9860f15061f3c30286310e2a37d20f3c1911b0a05e46c48085030215ac171835306ae11f42418b310b1200bc26b84ff09fa19246e08539012621bc0f387cd1b91079e49f876703ce2b2c446888110a2307440741e79bc620fa0c8c1791b1202140c0856b0b120d4c1ab833d0322193c19580f30c92379c15e8bc7006600b406e868d05be2f842888661037a06e4015817b19fe21bc6aa80291ace07bc30a814f0f9e1f3438a88d51ace2104113824b0ff220c20c8cd89065a0b8c00c847d09062cc401784d703ce027428a85110052176c2cc8e230c9e064415e811f012621bc30687cd0ece1f3c39688411bc636cc3018867145e1ffa6d9c2a714b708444204a35851a1ec20bcc17904a228d4281847f06a60d3c5914a35810a05e46c2825103020c842b58a5b09ae13fc2c48df100520d4c6d9832b082a2cc402385930b2e00740fd81ef02c228d26d9c4d706420b8c2418d93146b28d4306487d90fa21fa52dc17904a2296a6c2c2510a02296e23e8de705c505e604283210ad605e46f8860d0f9e1e4c4f58e24946b1f3c3e68a350f2624fc71285bf10962c2c42e4a358f9e1f343c9893f1c4a371c32b41e793ee0cb4171801b09061b940178437146a14942cc8027033d05e60428353067a296c1a78b0303020c842b581e702f2217c452889f1c3216742438557082a23f402487e5198e20e20bcc0850302296c19e834f1606079c28b81791a9229c623a802914c7176c59341798ad602146ea8353067a0d3c5818a5b0a2e06040f3832b14e210540198047003a27b40c0856b0f261c5401485db03f606640f7817902c2071c67f82bd1b66298c4278d851075298e2ce8a629b67212c41b8d8584c6089a538ce2d090e103c6d98d4883cf145c17180290bb6166434781e694b702146ea8d851be2339c19e8353064215ac6f38487081e35242198db31be229c443088a11116226c45486310b7e138c52d4db3828e36cc71345dd80461772538c60d0f9e1e4c3ef8a709c4f051c11d8239057a09fc6e48ced8f9e1f7c43886410c7a18b46764a7194e2386e42e8a67106d386642f88a51c16227a6ecc59d198d361604281811b09375604285889b83364c0144db78aae36be45e8cc69b27058470e4bdd828e08d259fc387109527ae4388899870e21b243ec38710f517b60dc823a810b161419e8353010a362450a89c30c9e17b4341887d06562f1c707487d9b120cb4171801b08fa120c3728d77005e009c6ea47ed85860a9a1e5c02b086d02161e583210ad602144fb840f1a9209442c2834f0fda21f42c980b1090a042c018487d8fda1a2405885fd037606f4018823b00e2018c438887d10bd1fb634485d10bfa06d40fe8e0d0b3102162c28084826f096c6c98252810b021409b85930dc904de042834f06a60f2c09b89eb082904de011832d05c6006c23e85031b5d02162e883cb010a0cf41a981810ad604dc195841516620de42cb8e1b0052059400e81fd03dd04de43889dd06420b8c23e848309ae027401784371c5604dc67f8b110fe21fbc59f86f10fda36da042c3cb06a6060444c8415010a27ae190856b169e140c024806313d6217a042c353067a0f2c521818111321054598837906560d3c6f3852500920b842cb8e1b029600746b98551138e021404682549667011c00e4a4380ea10da44cc32d05c6006c23e8483020e00bc2e8859919b2096a1e5c3cb067a0d3c58185cf13ee352444c851708ea)) (q (ReplayFast.packedGroup 6 0xb44100819b141b051c0e348bd816a389c4bf82bb1113144c3abc19d00510f5e00a88df0eae0f5a3cbc5c90666158a1ebc8c107ae287209fc13f10dd14ce2b2814f04a510064cf85a9080112862d387a7080322f465841a39a92239a09fc13f0486068c25a85ad13860214327826708321a0c06e801d05ae383a0d1c13f0486177c0d184010b6217bc2f88af91a9214cc25047799a9238ac02888888a6711442a880d70d99100609f84010346090c2ef84a18ad6205c71084a11b6a1e5c3e787cd0fae17242e587930fbe24fc3c6886b105a21c45768b870f3a31fa250ce210c1a1f3c3e687930fbe24fc4d8865b05d221c45d78e51133e21ac2d588528803021452242438b5e0ddc1f2832b09660e920d1ce21102e15ac306856b0faa241c72787cf0f261f5c3c687df027e135c0d185df10e221ac4cf8e510941068e22884ab12aa317c6ad85ef019e03ec042811d0086104a09fc1a30486205c50685ad010a08b42b5813f10ca21ac30286030b5a177c30687cf0faa1f5c3c989490e2a241c3c68b490a66121c200852b0b9215f61d485628a6718d42ef8267166a20b46a781410afa14cc64b4401890e23b4202852d0a560684647413f90ca08b430687cd127e195c2e5860d0f9e1f5c3c987150f1a04fa116c5ad06ee0f9425c83a4827f26c42d685df10d61d542438499093a099c63f8779027e06cc4858401166a08b441647558a5a14ac07586c30eaa0f5c19383890aad30961bb8a0b87ca0e923d4c24d1ada3672133cbc70c9d090e40b82670346177c2b5824310fe21e4314860d0f9e1f543e687d70d4e1e4c7288907127e1e34549899f1c9e26c463f45ab8af62d92121ce210485001e0038a0a867b20ec19e89cb1a9e242c299c3250b55090e2b5860d0346090c136826710e21f3449f87cf0fae1e343ef86a71ca23914435424384ce068c2b5860f0f9a1d9c3e78a830b96172449f865b04861f5c3c687df0d4e21c44358e510f523912133c1a30a66099c138856b14ca1f543e68907127e1d9c72788710c5221944d8865b184a219c5d280f5154114ce0d1856b0a6613f471088650c1e1f544838e4f0f9a1d9c49f89b11b56196a299c1a310ca38842b5860f0faa241c72787cd0ece24fc4d8865b10e214cc6d5c24310cd14ce3e6893f0cb60ba44d8856b07ce36ac20e85330f522c444168baf98e2093615a82b3015a395a0d1c1a3102e28342b58baf049a183a5d7c26704e22eba126c8650ad61f5448387cf0f261aa4506824d001e004c09f890b064a21ac27384e9035909362b58a0d049936ae2d780851ca5068e0d188168a6711143d141a38ad618340d18532975f135c43588410ffe138c5d788668a67177c43887cf0f26267c72886290ad61f544838e4f0fae1e343ef8dab10f2128627384e911821b0c46f875509420f5c31e80c50a6536ae3e78793133e15ac126c86b0faa241c72787cf1292138c27384e9049a36ac36341a38ad618340d188709c9f05542e58564978721fc1938bc317b30e3c2ab41a390ca1f3c72887cd127e15ac3ea8907161e1e4c4cf86290fbe252429384671c9e26445ec81a304ce09c44338c25984a21020d1c7cf0f26267c2b587d5120e1f3446a894908ce068c72a88669caf066c00e4e55888a210403a899a9ca716bc1bb84ad074939463ef87930b4e35341c58a988f531f3c3c987a7133e1f5448387df028232842ad88df0d760c943a487a90d31393e3e787930f4e1f3449f87d5120e2c3c3ef89490caa03e42b183b30c522f6427c4a0d895e2832726c377074932861658ca09b571d2c3d44a4588a236aa39dc56b0642291404242f9836e0522121cba516c60fac07a8425048600845e4873b042a0be2722ccb109362a4c1918d530c792f6627b88c111be2f2e2528bd8849b13a45e541a38346055c109824c97b32fbc31e47a98002054c19a85668f4f0c9c2d38556849b159c126842301ee39122d5c26d0b561e9c3d486bf00762f643484e4b81f6033c08e4e4987ce11142a34e478956317a722cbcb09f1390e02484189c83129425186b69c7f116445a4e3d88760d1c21a4e3b998e20b2715c0511c5538e6161820d054138de7108b729c6b352423f4e339bd623fa718c5151a1d38be15a8477184d38ae6a484189c5300ac20b4c25984a1ffa713c0b511fe2e5c15a84851a92380c070839509a90d662a683590a95380e2568e029b5712ac208470f8b961b0a0fcc6c30e1e07e2360c135041e054c3604cef803633ba042cdab073e02141964e25962621ca0c0c81902ae210a042cdab030202146a480b5172d228641088a110ba20dc404814104d61caa711cd490a2e14545384e199b4618e25e1cbc3114937de2878513005137d643d88871096133c4044d5b9ab615226f9c16103dd37964208267102d378e1dd83c90bf936f633c8ab29b5702140c08dab191a2a3623d8a8c9b6f145c05a8c0f1bd536ae47f8084947f173c33847f3840617f23cbcb3515050cf66d5882482a302cc2818480810b06041908085067a054431a8d890c92193c30b86190d021e5c560832d01e6161c5988de707821fcc41680630d5b2054356883e8fe71f6c292810b18e91e5e0a88d89010a193c5e383930c9218642c38b310f610546042858102a11486013852086a72cc420a4151810a161c19e81511b7a0cf41a9848710e2) (ReplayFast.packedGroup 6 0xd8c46683388fe71444334411780961f343b380ab006211fc02a806909ae045a003c60f0faa241c3e787df0f2621c431c8d4d0c5a215440a883f064a001a3e4cc5f0039045e4338ba510c9011608b87f3010a22fc09f85cf119a161409f87c9001a361c5398029008a0c1c51a47c9802e052409f856b0096276c3d8823b0f020974069860d08fe00c43e787d50f9a135c02a890711aa1d9c4338ba5084e206442186030c0e1f2208bc1170b0a003409f85cf117e34ac3f98085119a361c53982e900520c1c58d85769b0f04fc613866b12762c542f98ba894e7145c68c41179a561fcc09f8a73022e361c00e82e506ee2cc46ed4d87828e09fc0208238822f2194695856b027e22fc539860d0fae1e343e687670f9e252410b89db00821ec412e827510ce15dc43882e91b3e309c4358bcd09ae045c5d24d2b8fe604fc6958019015a2ebc60783051c65355e04285cf003a0ddc7268dfb0be619aa695c7f3010a309400e82d106bd1fce09f87f314e719d469347f3917e33bc2c28a730fe63304661ccef027e13546618c5f86ee34aa3f9c58519de04fc0a487f31986006406a80e118be269c1464cc38be616140068cef010a04fc2e784d506ee16645228c2712762c545d4c46506c529ce2c288bf14e62ea22bbc84110a615dc40b4ba999de2ea4660c1491b9d2ea667782e50292010411d4a73827e22fc2c28cef029229cc3f9cdcf19de173c26a83e515661fca539c585117e33bc0a4813f0b9e373c26a83770b32067452280ed1a86309a522c6651aae12124edc51100d238f245fc13f0ee3173c280867d0cd117861f588668b230134660457f920e1eec2e185650396179a28ec9571749129e2e185e1094e230209fc13f10e50ea646784bb03e323ac32641d38ab21edc2ab414587d6147209fc86f0ad639a473581450b36233c05c882d027e283c2df87cf0faa0ea43c987bb120e15646a681d30e7a04ec0a186bb062a1a6209fc771027e39a473581f1028a166c467882d0ad6276c40488bf0f9e1f543e689f10f26241c49f876702761cec6a6857f083204f401680dd1b52221c23f8be10906295c3cb85250b221b7c42e863114e637122bfc59b13e2233c05c857e8ee304fc7348e6b03e205142cd88cf017220b42b585270ee2283c1d4c5bf0f9e1f543c987bb120e15646a685e50e7a050c1c283a88ee315ac404826f0c1e1f3c3c9873b0ab23534522857f8f6e21ea1d4c3a90afd051609f8e691cd607c404281450ee239b46d247719b4a291432782bd11d21ffc4168853041a1dc20a2c1f11cd639a42b581450c1a1f3c25a84870ffe2ea441647718ee221925d4c8651292280c433435f8336324a0a2ce69095e07c4735813f0ad61a34700886d028a0d7c1a3860d0faa1f34483893f1352053c5d484d71632214a5d4ce69095e04fc34688ed0b12192c7408d87051505162b5813f1cd639a425a84af0d1a380443685bf03e212ec0298ba909ae11dc32582bd006201d46eb8cff150618c40a24ba997520d2c2194ba9827e16240f8856b1cd212bc346886d0b7e39e473788ed09722ea40de818704ba330c3074e79829e24c46b38e7580ea38f2700c4b911d2192a28ec6311ce61472661c7cf0faa1e4c483873d19860cbc1c883e907763802739c6311695260622c841083e321bc7348e791cfe39cc2cd88eb027e16242b58e7b141e16fc005856b0faa1eec48385e7135226040f84e73827e39d43468e730c9239a2740c1c1037a061a4c0c5bf0ad6260273ace7f1cea04fc22f8e7f1cf239cc2c4800b1cd639a42b580851cda23a42df8e8105be046c06e809b1303097413c89810c1d3a0630685bf037a07043ea87cd120e24fc4d4814f030e09e44534e7f827e21b273ec37711d139e67398e69027e39e4346864c9cf704cc4f84e799ce639a409f886d0c9e39d62cd813f08be1624005856b0c1a16fc2b587cf0faa1e4c3dd89070bca0f34661c56b0b7e1cec6614e739cd204fc2c4856b11da39bc73982d7037a39d412e82790c1e1f3449f8e778702229a73ac00b030e21b40a787b5135139ce09f8e69095e1a345d44e6f827e39a4257868d11da12ec0e08af69cd739ac4374afd815a2bf450e4e6b9cd204fc735856b1cd218343e78793095e39bc00c82670b3639cc09985589ce70b74022823a9cdf12bc46780851cde193a738c45f04fe012c08d8afe9cdf12bc6308bc70c8a39b61f18e4c9cd71a34693cd2718c12ffe5ff8331118e092a367c6cf1a9108f6482823c945f28bc4284e5f8fbe18ec31c81af094a0b3472f86b69cd339a4439477d870e225a254c0150efa12a2503c263140d39a609f89ea9ccf035c06c82369ccb221c1c3888a8a6b0834161892302762f9c0f385351c71398e22c8c7c9cc30cbc2b34e5f864a0fec3b98e5d842a1a4209fc13f10e5396e0ce8c929cb3079415a4e55841a1bba3b1c20d0ec5065e0cb82b29ca712d44e14e4595f2174c5934b8f8f261c545c7877293af275c3e74e218c62214a328c8e90ca136ae16b8d9d83360ae26adc22113bd348e42d820d106934760b080289a1b127c2d38a988e1f15940ea8658840316c410045ab8c52139c274857b0b561adc38786588f7b16a416287bc827f161409f4cb18f3a1ada647c2e9057531fe7138d0d0051317e00e8c7101be08f25c3cd230039287668e801c8403))) (q (q (ReplayFast.packedGroup 6 0xc2a205cd271c7a24ec678802f08fe12142c688ed0c8e051c38d42978f9a2354302813f033e0d1c2b58dd70dae1f3c38a8dd710a61f343b388d50faa241c4a487930c0619c4205830b052e347a205c2e90c0a180c0e4884110ca21ac41688671a9e09245d08b4908150a5e243884110ca20b44338b4f125e0a5a36bce3d127601541748661849221021e1c13f033e0d1c2b586690ce20c1c18483c3160e150e47686470a7b051c33043c38ce20c241838def0ce20c2418384870052180c1bc8485005e00b4432882d14021ffc00582790a850d1e25a811685db02c424241f38a7a266a0cfc13f0ca615ac233819f05da149c0f983c310fe19a42de80450c1a222c3ea87cd07d6241c3b3892f0aca158c2ec83310ef2213c0ae8909174a176c01480e50f0907ce2558acd03e50bb60cf813f0ad60f0c44d82ed10fe18343ea87cd120e1d9c33485bd0aca158c2ec8779109e1ce40ae804511160ccc1988909174a13944614045808a19b2176c3c310c2067c09f856b0dae16f42ec8779109e1834108856b0f9e1f543e68793120e235439d85650ac60cbc3b8888b06660cc4484834705da29ec5038269107638fc40647798cda07b44ce4771887e385236bc19f0cd204fa209c49b10c90f0e09f8007033e19b433481ed0ad61764014810508fe121c3bc860c808b07b40228919078600a20cfc871027e104c36b819f000e15ac3b8860d0b7a1f5448387bf0f5e176c2de856b0aca053c6c580288f7f1f54483856b088a268c70a47af8f9e33ac3ef87930f7e38623b8c13f0dae067c003856b0ce21dc43d7860c8f9303fc08480988f5f19c43e78ceb0fbe1e4c70c87af00520c1c3dfc8530aee16744c78d4d198e0e2c72f88648f5f1f7c70c84871a311dc6003813f0ad6011471e8029060e1dc4243877913b637223bcc7cf0fbe33ac70c4771805e11fa14bc3250422315c131895d052e29ea2bbcdb90aee212a3abc0c905991b5e20985418956045a209c0070d1d0d1e445860d0faa241c2b183310666231c2b241f389562554228802d0825067e09f8007033e1d5c2b5868f07ba2c0c1a3834b066e07ca29fc62d0dad07ce3478379119a12142438e030a8200bc01681c50386024c11d8770833f001c3ab8379027e1764013856b0b32313c0cf81b9119a12142438cef0a7e00bc01681f30a7a150471e823b0696024c3b8c60d0f9e25243ef87ff0ee221fc4458a0310751dc670d87d310a51d5e09f88cd09561a3a385c3051c4d194607d802885cb034c17246418c5a38e22dcc8ed0b72319231bc6670beb07946a58475138517c62eb866a8bdf08441618c88800f001c437457784221dca2aac5d70051102e497805d11c10cf61808d74848b159c12286ee808b14440848e3c800f04fc00385ef008a2acc2e788f50cd1011600385ad0b3601142b5860d10e21f3c3ef8e3b10a5045e6f389ac800f001c19e8e53022e04fc0228007067a102c71185170a02145404285850052052c17085550aee1f222aac2e10b9e1c6c335440b827e256c19ec13f0cea011419e82e10cfa001c04285850816145428b814b1c4600a41218555003a15de05580470826038c22c81208aab06646b9440b800e02144d6813f0cea011419e8585090e15ac205433d827e001c19e86651b6e14d66a48477172d0cf62e781a318de066c2cc8a3f06f2372a08bc007027e045c6a48db711cd001e2c28006865b248c416422d816a2a546494007808a04fc320800711da2852003c045045a2cd409f85cf000e38c4334866b0a2e0ba401483070aed001e2b5813f008a08b40038641010a309400e85cf0bbe19f42fa80b90ca602ac466848308fe145c28886650052165c59a8db50f9e219c0e487d5120e1c543c9846703de053c205870b0aca159c1da85cd06621ebc37187090d2a0854196887f104a2f0c19e432d8e161cb438a87df1c2218b41968b630b5214d4417440b9b6a1f3c3ef8db310e1001e2b5813f008a08b46da87cf0e2a19043e68767166a173c2aa80d501be001c613893b09ae219c018805510e22e942058854800f121c6da87cf0fbe2cd41748d29006201540848e1f060e21c40038d850c6e17c22aac487008a15ac6da87cf0fbe1c54320822d027e380c59a85cf003a330c1bb89db1a5a16645a78cd9026e21c467f80071b0a155431b862d044a20aa116c0450c82021409f87570cea08b447686508eaf0114320813f0b9e1de46ab80ad0ee214543df813f0ee2145c28a86650eae0aea3bcc13f0b9e380c58487791c621efe6e6866a8ef304fc2e7877906ee16645228e2e8ef304fc00e80ad0ee219941264771827e309c4be8dcc8c8304fc2e781170c8219d471886690cd6145c70284751429190609f81170b9e052c17086411c6219a433585170e3600a2320c13f0ee233bc08b82e1029635cc0cc88f51bf2309a08bc13f0b9e066c2cc83791b9a2a346134045808a045c57c85b10ef1045e2c281168be7005c71545f18f9a23543e787df0c7a18143168249107d045e0228243022e1de400e4117827e011404285cf1c86045c3348e310be1045e2f9813f010a045c0768c270be3145c53841179c7e04fc61187bf00920a3420b8d8b060e0d1c70b40458b0a15ac09f88bf0b9e01142f785af0b622be42f88cc1022d0cb6320863b0c5a1c2a08bc7f30c1a045c0068465065a) (ReplayFast.packedGroup 6 0x25a21ffc2850c4d0f0e23182830c450ee61b48339078e194433842e581c603fc090425194061ffa110c5711241023e047887081a319ec30e408f81a21174047819f0cf6210a0cfc0050c39023e0688685000a023c223861c811f03440cf822105ca1a141f389f50a8e023c1288bce85cb001434283e70a9e151c06d8e03023a009468585b10c01088622e80d0833f034400286850c3d059613087fe81a321c40688165033e09dc63680050442339c1dc8ba684432054429419f90d6214c002894701a2219424d862d1c321f8c3af81650442181c1e1819f080a00cc11c81c10dd611fa110c0d10c5a33f20b2c0d1044200141728ce707720ffc172886504ba059442d88971a4620d4403859d19d10ffe0688221167a0a1451f416584ba112c1b58d71105a126c4298cff1c2218b453381650fc616742b686f1180a0ffc64542e590d62194172828504fa21b467f8da10b3a18b43b8886685cb126c12e8853105a219c3ff8e110ec50886172886b19d60344432849b1b0a1f8c3af87950816181c4ec885d1056263c11084048817126c20540d1939a03442d5c84310e1162e44d877d1139059667f88371096202470d82c304c200e434d40d181a2059423f844b094300bc21a40d39626126c4208817080215c40ab84a116521c8439387230fbe1e343f8857b0b55034606885df01a5034643582e501a221c2196ce730fdd034606888650936162c42940d185ca03420cfc02d046e08e46e8819e85cb00144a340d182ca177c068847f005a08e411b8cf3028e0b920b2c86b000a05943118487065a00140b2862319de1bac63689f7179e0e6c26a848181be31320b2c44b02c90f0e303816f920a08da0b2c5df0786059400280d102de188a0b2c0050c36214c243886502ca12042c5c8731b8e20b4106840b10e1120667786eb046e08d406f84d500560e7c1cd8149124e1c0c0bb81e906ca0c440128338865b119c429886504ba018c13d832c881736143f185e10de10f0e00285df0c3e2abc069432d90e6371c4388b1319fe370c70887e30fba1c5c49f86af15ca196415082a3105a0cb42e58be71742102a069c0d302df09dc13d8e0e82cb21cc43288711082219c62589e081a721ac068c85310ca21c443989dd1626219c62589a4800b05bc1e1800512e212d430b841508fe104406888cf010900160b783c302ca19cc4ed8005095e286462481c505be034c0b9400582de161c4ed83c302de059454e86730cda07b40228a1519fe0c2c0828173090e0014416846310ce210443288170ffe05041f5825f129d00161e1816f02ca19cc50a866d153a07b41858105000a05ce3398a9d0c92162c240400582de0f0c0b286730c4209744ed87d3142a2a74022866d0ca216f42b584b907d20ce46c48363000a20b4420881702ae05040b986fd148128560b283c302de2a74339866d061207b447149db82ca0f0c0b783598ce6349a0b2c16f078605944ed8681095e286432481c505be03641ac49db82de161c0b28e0e930f2d84201416582de161c0b2481f8d02349a39dc681130d05960b783c30dda059469386810f0a214c435856b0df721cc4338841102e0e0458984e302ae34ca376c67f125623b46af45418cda19a429b830911c50f0e0b789db0786110448d8bbb1c510f0e43887d3078605bc2c3886d0b3a15046d08a15105915063e983c313b61504436885302de08fc2ce858708ae0fe42b5862d1c76219c3f187e50f2a1e842bf898f0e76155c2088487105a08344e5813b0de2207c1f9869f00061bec3a2815f0652159c1c2841f0dd9276e1e187d302de276c2c38a4590e228fe4168da110da167450ace3b0fc61e54503c9cb102d276e1e187d31cea21c4432886d10a6167471d862d0fc6219c1f586f113b30834416492583d2059a491c82f1145177601285dc8ff70e8c2dd45ef8b3a17ba1e1c3c30fa61fec042832b123316ec45fc1c510ab070c52847fb82de115c024841687871fec0b785870fa605940b7858702de112c71e8433173a1864104c02b0f6105960b7844b08660cdc71e87851bfe0f0c0b2802b0b26165c18681ef041220660dd81bd04751fee438816f0b0e1fec3e9816f0ad6117442a8af10cf6268433485bd0bb60c2c07f83590a9e121c1e688530c5a20642ce8ad10c7121563e9884390da20be1c388728ff71fec43848199042212c2bb8b9e8ff705bc2c388530fa61fec40ac62d14b633f23fdc78502dd1fce099803304711f4e2c0816e8f7f118437947af88c227623c2c2770f0916ae2d583228f0b208c67947799c2621520f9cb231bfe07ca0b7c16f10dd1dc624d8cf88ca300946f0416f800e05bc2c4419f8382034c00e416f833e04fc0b78677095e0d645f885d90bb6194424086d78b1631220b7c16f027e17642ed82ed8052164c176440b924a02921e1ce3d068f01cc0144297908620a434987fa830b0e2c5ec416f827e067c1a3800702de061469385430ce2233468b416f827e067c53287cd11aa0a5c1a3816f19fe375c20583c310aa2d8c42b440b99fe1b5a0b7c19f14ca1f3c14b83471cea214c432882d10ce08340b743c390ca20b4433820d16c50a5e09f819f068e001c1e18297030b102c0c2847d06ee163413341859a4e04fc47684b90c86191c0a380850ee200941f48339047608d4020818517511dc60a386710e36)) (q (ReplayFast.packedGroup 6 0x18dc436856d10ca21ac4ac88730702138c1f58a8506620ccc2af86350c16063c148816912121e2c3dc87f118b6195c32e860505d2207c3ff80390f3606ac2f385a10d7e1cdc16784cf108209ec6b687a904aa23b41bb8df0835707340d586b88f37127408ac1150a5906ae2b6814314f606ac3cd89d18e3a08aa484c76b0f422ee44d480551212053c5118840934b1e4c4a48a9492b3157c305818f0ce60ea61d489179c0219222afc6370c16063c2af883b106e0e1c3aa883c8abf18dc305818f0522245c2af887092471c2c01449178c6e182c0c787558eaa232e385802910fb02d4607470b8a2e1c2a40fc463102b161c66247558a2a03b41bc85d91196121467787fb056216622afc58b10e621f41c3855f1cc91c961058bd08c6f182c0c786370b7319fc2dc8c628c6f20b443888670c6e21cc43285df0c16063c148886b0abf126c314855f189626945e680f5186e1e2a312c25519c2096a2afc3eb0c52126c3128c4b134a284c0ec89c5134a138c1f586250416317437886ef0abe0bd43c587910ea91bee2c089d08dd32fa411246378c16063c2facdbd0cf238c46a189cc8bc32cfc42745d390fa22021adc853105a207c1ad88668aef18b431888a886b721941f580890a0213fc28184d706b615dc2e98b190fe21dac13b8029041207a437489268ba702242808923115115de2bb887303ba0e1c427435b90ca022428084d70d0a0d6c63c878486b721cc1f5884103bb18c41088b52831f0d6c4374167831e062c0ee81668413360c104825486b7214c2fa88650ba6219c1ad85e10112148455d882d0e0601541f584d7084e1dac3f88b1910e5174e43585d30bea0224432835b0bc2135c2bb856d0df5174e2fa808910ca0d6c2f084d70aee1c942e988728aef228c3188b730aee1fba2f0c5e10ce618da32fc28112b118de693882c8bc30d6c2f080890a2e14544168029060e189a2f0c81510e10d6e044835b0bc21bb441645e18a422aec26b882d0bc21c0c085802907760f24438870313fa09dc43383eb00aa16042138c9b0ed21f7c0b189ef02ea32022f0c4d710e2219c1f5862d10e62b2c32f87f086b7022428a85170cf21784014863706b51786044858110e2145428b8a2f0cf217841ad80288bc3245c18581df0bc2166c2fc4a2f8052203e183835a8bc327bc2f0880e93df18b46cf8638901f18b43f1865f94b61bc2313cd830f0917d60a2886e84b309e412c432d8bae19d42fa41838156038a0a2c8530306051428084d7065a1a0425786490c9a071415e821705be036406e880f0d0221942cd8b950bc2083437787730f221fbc5038627160a21cc7128df50b7e197a407c681183d0cb60c181450a0213fc28184d710ca219c1f5820d042e21c431686ef0fba38ec014859b101e0cb4439480f8d0a16041f389ee8be328bc40745e38ce614da1adc6790be10516429835b10ca178c0a2472588c6002c2c383c50a4a042c0808ad8865b0cb458c414590e621b42df81448bc7060c1ad8afd0a2a145c587887110da00a4339856d08c620cc56d86211082205c12e814102ae176c33582e916521c8439287930d52241c4e581710bc61592587c18315fa145c28a886509ae21c443386730ffe00a4564853710812b262678ac911ed2c162c38c7686b7214c57e8b05042e21c4031867f06b52c160c18afd0cf2145c28a88710052175c2fac5f5187d0d6e2c18c7906b52a6e2c0846315352bf642988650bc20dcc4354a3387e60cc45194ad188be04642a54acd88be0f9c5824abd807612742024a95969229ec46f8b93152300ec2024a7b8b42050c2ac499987da2662539c571188d168e2d285a294e3194c6e24a658c5e3212284c6810a1128fe13f8d968fa715043e94a158d0624ac5618d5e835b15c40d64a038c5a35821a1c4450685168e31685a293eb2bf400e49e1816a31fa4edc4631579142622985088c4b0ccc312457f8ada15fa4ecc56f161d26f62b88e4e92c718bc4b1494f8a222ef2490c20d199d164625b8590920b005c72248f19b6e23fa0c8c20d0321227631689bc8fa707145d9477d8ade184a3b8c50117e11d8e25a84108dfb085c6eb45438ca6371a2a0c1c518d10f0e46f86b7118205643484373841a126c3168bd114cd0c7e35b8bb70d2213946fe4183811221ba0bfc03b093a2f020acc5c302b215920b9c5c11181023e3a0831f084a13841b94089811e00142a083c3011205cc22584350c4637fc636839105c60daa044c541011e00141e181730786112c21a86230c3a37fc1c882e3174e35c40448287005e060c0bf847f11da191c3218597038d0f0e3408bec82e7001437e83c30dfa05cc2a0886d0a86174c4294543811e349c13b87850a8611fc23e802d06ee2f1c11b45d390ca219c2df8a890fe21dac3ff85d310811bf60b9854110da214c2df8865105a0516435886709c605120b9c17310e51a6e1978c348ba7016c5dc886a8a8305cc04780050cfe1bb44e184af06b631e4707435b8cfe0d6c231861c86b719fc4e185ad0c9623b437681bd0bf2174c30081c10c3e1874143835b02ce06220b9c08f0ce6349c04786730a82023c00286730c3a112c54e866d03da0ba4185810502e612ec57b82bd08c633fc4338865108220b434d87fe8d5f214c71d8a910fc51a6e01c826111e1189e2318d0887ff11841ff440b88ba) (ReplayFast.packedGroup 6 0x2d404584ff0a0600a460881e5072e10da17dc1510bc20b542d542d985b21e140a842d982a2102c032415180ca054416c86c90a8a0a442af82fa8a8b117400582850f920c4c013854485b3019416c80650f7e1a042d5415182a21b2603282d985b216aa31bc7f10ed618da2a2c45d0b0e002c1ff828518f61514641415182a20a44032855f0d920bee438889905f51b26032845d102905460328151033a1aae05a82ba85b3117434084af0c9a0b6447483e3138d05462af8151005213fc71341518a06054231bc867108230743ff45e1816a0ad22dcc6291965157e34083a888c3082c6664413870e20221edc0b51c4e12141bc8ddc875b1784428415185fe389a069c681095e286448b82d911d20e74489854d0a8e0544230811c80cb019406985110112112c70a8435066e2e7433988ca859f20f4682883a844307fc0b0818c81a708841678065075a1bb41ed841301a510be51e8b1081a716043b6887310ca150c438885310d621043ff881704ca034a209c2cf075a01942c1896e87b70eb403282cf0442022428785130f0a160c4a2842f0c6d0eb6110808909ae0eb41ed84128a43160c364441390e621c42a1886b16221fbc3ef84131b850f6e03282210112144c28782cf0cfe270c4768475120a00a21d6c065044202241678e0f0a26143c2c1827b07b6188a110c2cf0b0201942258623075a0884636828319be0cdc05a808b0a2634fc0148031045e10de72c82b88443019422582cf0b02188c1d68521050e16e435584d70a1e144c05a8069086e00c419780330abe209c41e8851028208822afc87110d6104c31488bd00520ba40ce865b0abe324a355c06908690eb6032844b059e1604311827700ca1e0c1d68df683c318042fb81e104050e5e1cb85988a431484439462780ee00a2290c065059e160c2258945155e19fc43588710c52189c26b850f0a2622f405a802905d2079415c865b057a1fbc3ef84130c790b3e43987650a421aac0068065059e022428784d71c1e21b4429863116260e1c5408871065e112c21b839900561ec430c8d2687330da41b3839907d11aae4398065089e1484167808909ae21b435c87f10f421aaa0c0c779030232d2355c6ab0e791db614189d28ecb1484167808909ae0194225858710da21cc35c87f10e461e843b2825d0c451d9639e832f086e01543aac84111b2214a39bc5870d930a144e946b99596214a355c32f00d210da31bc95111de1c0a290c065089617c416785208be309ec56a45218f0a383a1edc42f1a3a095a029c0df00a50eee17e8ce4874b193c1d288e8875b02d41ed807505fa00c415a80dd00a50b3e03283bb075a22f405a808b12fe144c6ee8029182206746498c7105a20ddc1678598877721941488065077618d42c5849b0be222f405a897f1bba0bec2908627845a2c2447f4521816a25fc26b85130a4200a415e8e5a8beb0bfc01445f1877618d4345835900c9148631a862914c238da1ddc065077621c21edcb3d04fa2de42878ddc87770ea405a829512fe0ae4444822c86b3112c4b242958c8e23a4119c377191905f65b0869280cb019443341758ebe1bc42018213181903d633c8a2080cb182c0c783590bea03d4305818f011614841ac860b031e03d437680650f0a05d42e8808b016a0c4c0148e33172e0ad41dd8541040616042fd41758116135c05a80410e66043444882bd151a00cc64684870be1022e05a822d072e1212032c0f506b2182c0c78201016a0194290819d090a0ddc50e40658c16063c07a83590dda05d405a82810b06188c03285d1062600a47198baf1c4e0ad424389f70a820f6c26b8b15057a17ec432817d02ce08e40458033052905f60be836480cb182c0c780f506b21bb40ba80b50502160c3118201004a010411980651b5a059c639803307ca0d5415e85af06ee18dc72641758c16063c0ba82fd0c4d05d635585d1050200a4719837902ea36b411c854100561664155870282eb1aac01480b506f212141dd85d10b060a0435c8c93046e163c01585fb02ea249a35cc6ab005202d41bc8485077638cc2e885830a82387c2fd82ab02ea27f2355c2ff00e21c0a31bc485090e135c2f8c865052b0fac50f875b0ebe1d9c3f188710be218a431e4233816a009402080650466324c399829480cb02d40188b1713c1010602080650061157e15e8a6086b3182c0c780f50abe0d643aa455f8c16063c07a83ad0b161a2c2e980b50cbe1e145ed88710abe126c31b86ab045a0ad4290873306251aae05a8c71045e0ddc0188b17090918de1f5823918e600cc1bb8a1f090a1d6c26b893f0ece38dc2f8455f85f205240e08c92875b0b541af88ed0e0a16cc4fa439786ee31c2167c5bb0ff60e5a14ac0b511ce389c24282ab06ee2e1a045c041011600c20fac52b075a1ecc2e641d190fa03b449141cd8662158a0d5c3050cd9055610586f081eb20b4432863712b2219c439886b10da0e042b683eb09c606ac40b8141052a1e2c3dc87f118b6195c32e8605039a168407a803b093a2af42968765018a274207ac14109c60fac54283310666237c35b80f5118226f40aa81d10f4a1b2434840f581ea2ee43b68907192907361f5856d139617942f387910f3207340fa87670d562ee455e80f516410a562b684e307d62a1419887950ebe1e8453d8295157a272446e41ab90ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233a041c117010601142a282ed1545151602281170106118208bc08301de0c8402284b508fe14e44788d55022e00b458380f30bb60d542af86ac83df002c63d408381de0c8428a8517005221f40418045115607bc376429f904a167441041ef90da178409bc59d10e1020e28a8517005221f40778045096a3554041886f19fe22ac25a8321115e37242f087cf0b361c543278085057a1ab44168355044e00cc0794083808a21bc28a851700520c1c02280ef115612d46aa887d03920c8430687cf0faa1e4c38a890703de2cd4147813704aa053c02a802f0906163432782bd0aca214c2ad8083105a050450287f6810718343eb86dd166a1f3c39687930bc2156c4168141041a1fdc041882083df03bc02285150a2e00a42ed88ab0a2212d46aa8537060e08fc43e81c906560c841fc81690d9e37042a2816100aa120c12e81ef0b1a007432780b9057a214c30687d5120e1f5c36e87cf0e5a1c543c985e10ab606c4416813b053e15940af86f711be1a542cf81cd110d0a7e0d8820d044e1c2c43680838362167c2e086b70d761c1c36186b517ce00240418a6901ce0a7a385c809007e167c5a146ad91560a2c4378635115e17842cd864f057a05340b3882d0e161ab2376c89f114a167437640a7814e38d2385c60d0f9e1c545d88a9e8ddb227c41c885f114a36bc54b45e18bc21832358c14714a20af46768b7a871715046a24347868e10d2077c6ed01de0e2c35882ed8bb20bb2376c045071612d40778aa28d6312d423bc04508c3176c551438b935a03be28a8517071603bc01484751a92298c2a0885481df118402286b1071611d423b8d490c16144447a8a630b361bb458b8031006621c46eb80ee88c31164230438b9c860e2a376c68f0a6d0e2e1c588f48d931c54364438b8a22182c20c8b31162a0e44019841108b2011435884d711561abc01586cf0716227c41c885f114a213440582610b3a2482367c3071b1d1b2667f88af105a214c64888708d63145c28a8511008a12d43b18bfb08b2182c59883770d6217cc46782668d632c541c8803309ae22ac35786b10d8b0e2c43746b18b261634327864901ba0b7c332802902c207ba1c5c60d0f9a1d9c46a87cf0e2a22bc429882d188a210443387ff163a0ccc58083310d2a0baa1a9c30706a50e161c583850a551abe2c4800d06c917b601383790b32012462785ec8ccf096c0a78566836b16640da85fa8c1721f447a45ef941e17864868d4c8ba72efc32645bb9ace18421b3c6751ca50d4e347866a83f71a1c16881b7057101160fd80450a221e0a022c1fb008a19e4339867b08ae35a40e8878506a6097413e86191ae20d9c190853f119a121c45088710b76214c3e588168b7715b42dd453f86720e621b3c1fb06a635c402286191ad21e140a584570a7e2c541b34353808a19cc33d867903f635a43c281d108ae188c2e985170cca035c2f085ef010a16341a98487114221c4190856b1c16214a2f7c417005609522f0c46106ae010c04d45d3800a35ec6108cd28b77382c415453f8a7e011433981fb03a20b8433c8417005a12142c9858d0b2e19c40e38307040d157e183867083a30c040e845458a2a145c3328ce5005107ee0fd80450ce60eea209c795131d102e1bc89b881af047c06b80db08290eee43e870b00520ee605a83ba83f70ee40fd800508b6188c14280450cf219cc2098a44877307ec00280450cf219cc33d83b9123600bc6ff847f090e21c41c884410c46097443688530c5a16742b68c8b0642105c1b5803318da03ba1dcc0450ce621c40fd8005008a19e422b862304ba0ee40cf886d10a616742b6882d1c76102c490453f9c6a352436243b988ae07ec00280450cf219ec00683b9072211f425983e90ca203b21ffc651061623bc66e41fb808a19e433983ff08b6104c438886d10a6210441688150bde205a0f7c19903f607ba230c043082d104e22d8c7d009e0a0c367845b050622d4042862287ff011428884d70cf219cc33d886d10a61ffc435886710e2210431682110b3a15b422b83ff102e067c708882d1c760594602840b8fc600cc3ca8cb7082d0ffe31682111466016c0ab826507fe092c31c857b0e42127c3c98a7287ff1f8c3ef876b0d622c720cfc45712d101161ed804481df214c490882c808b011429b80ef0cda03b46a140ef8a6e0c2407788e30cd103be18488f2808b01141d481d105b219a428a8dcc808b01142298501033d011620580451aca25c4416887119fe0fe423382e908ae188467a886d04ba0a1c03d859d0a7e248435780bd01de2da2022c04508160ffc63689cf001901164b98511008a19a2205c66d0cd603b428b817887ff359432884570c3a001428b8667061607947168d49096611d41f4859906720d8c2a081c313810f6e22b8964877714544be43978d0218721afce67023d0d6e3148a610cad0bee314887281170a0c48e408980ca022c280808915e219ec33482d98bb23732119c0d300510516342858307fd034e13d83ba811701940a284fd011234f40458065028a13f404480d3088e10d468185d3059e0cdc02a83db00560eb445e80b500d227840b2820b05d210dc12482bd0e421c542308151846621ca0a2c0650c1605440a2835a8467104c406415180ca11744cb815105b20bec032855f072e08cc638835f0b7508ce2568232872f) (ReplayFast.packedGroup 6 0x147419284e50785023e2ec83790cd2023c46684850b32191c0168c4f04750016433804514f20014455860d0faa241c0c781990b7a15940a78d8a83330104014418f808a01044ce8670800b011453c8005115602c42de88410c1a0fac3e687670faa241c435808303321ce40e688c50ac9001611683391082001c0228a79041200140208bdf090a0ba442982111c0e063c40b422d808a19c2104c0450412102c465422183361662104c04507520a5411641c984c607220fec86d185e24444ce4199866606620e4c20b16c506d60ae85648333138434b41398ee627b2020c007011221bc50787cd11aa1f3c3ef804510fa04e42ed855f03320104433893b05d202c400281df10a621c44f7859b0bf60d0402a80691ace296c3304199808a176c55181398272011443e81fd0bb6157c455819912760ba40f481df03ca19a40478ded06ee0114002860d0f9a235442082111c0e205c0e488af0492015449a81b5086907265e38267141a23b20dac44d069206340c4828b028e23b413341998082219a0c7c2e3072206646898360811f16345cc4041800e1074020887d031d0106022887d008202c404785d70abe060e438856f07d618343e7885303062102047c041008a1182041c4e517e9010602281fd10da001c20e80b107d621f40c7804503fa22ac30687cd0ece1f3c4a488d50faa241c3eb80050392008c23385db0abe214c435884116920844497867105d2381c40b804109ca1a8c3a98083049209740da8d66810713941f584230ace023c46340418106127402041fd8bae243a0dac00b07fd023e192808e83330e446ca40958bb6157a020c8b10f9e1f343eb89490ece1e3450f8ba50d2e14b406183330662017446388b10faa241c3e789490ae60fac5a480410b861592022c8f5008a001c044408391621f343b3869707d61f544838573125e01045d24045800e144443e81c909ae063c04a80b1141e214c438862d10d6126c43387cf0f9a1f5c353804512921d9c3c68a930666020c50f4183842204d63168772812b0cb443e8511000e063c28a84d701620ce4455860d0f9e1f543e6879312921aa44838767012a0c1c435886710a61a5c5d283330662015412a86cf04ba205c2c48135030620b209ac3eb1692294c09a81ac830709d4232800d19bd025600384d710fa14440c7860d0fae1e343e687670faa241c3e78949039221ac433886d10820fac34b8ba50666025209ac60d0f9a1d9c5d280550f9e2524529869706660fac3eb878d0faa1aa438a81c901d2016440087ff04b2205c5c888df063e1acc09a8bc4827321f442940b1800e2192041cba5010614b204acb490082127451b8a1e810703a403e8a76808b1f343b3869710cd0106198805d07862f242d0813913e1001e02080070a0219f472340078082173c0418045000e02c40248031021219c2022c1990082173c2438183010601141b381fd000e21bc04a843f00e610d204ac67105d203fc1848cf1115e025443885bb0f9e08843ef87ff1b0a219c02d862d107d025622c80430129001e0228041000e060c0cc85cf1a9212dc57c802907be0de40da41fd8082173c1dc8dcd0ce106664668183010614e401441838106011402080070b9e0d9c011887d0abe060c24384b71a922be408f8905033207f423c85fb0ce20f34174824304120124018805500f238fc65e8d39064221c412e886f0c2215bc3e787cd0fae1e4c3ef88d50f1a21ac62c855b026614ac52884e509c20af431e86030c0a18b45ff883e84130b840e381330412052a121c43f086610d419d8e288413082422c804319ae2bfc02a825d0442184441c885f0e562292110ccff0f9e1f343ef88d50492213c4148a67107d082643780790b7600c43e780330d91060e0c18041010611fc2e7802d0486105405582ec830726b4041c5170a2a00a402082210106011402080070486173c104818300a217cc20a834d0bfe077c33542098a2e020c7318121008a144443e81c909ae010412185cf06ce177c1fc84670cca390c1908049082a0bb405c828901560af40188055162e082412e886f0ade18443e787cd0fae1e4c3ef876710a63534438862d0c7a1e3464b81b10b4e069c43387ff08560ccc1eb42ed95f200740fe8b1e8107010447a80830443352423a890483072be400e81fd0bf1020e041804510dd020e28b80411aaa04841b3860b05c2060c144804101060d9c30582e10642090c57c801d0332071c099856f192d060e12181fd003a16440908288810701040418d4908ea241447a40838a2e145401481830c16144426b8045130214dc04184188307145c28a80290cca01041b3860b05c2144426b82430b9e0114110898103062be400e8199038e052c20c80a7010700cc041428981561f02041c08310dd08860fe801d0307011c20c4117867617ea04ac09517e6002c14440ef84f2002c11040a783fe37ca041c56f0d890106020850112aa114401686cc80830114077832b0106060c4558049022e0eec002891905da0d4c01280b1014e11fc0208031090e1034039853f0d6200321a9c029160e17642f68d4885db03bc1958083030611dc08bc4b50a72045a0c1c08301de0cac02285110a2a145c02480290bb6045c1a981831aaa2c5c018847b0156007445f8b268307352423a838b164d045e02484b504ce2f1c6aa81210306)) (q (ReplayFast.packedGroup 6 0x1c140798051119d145616a868110d619cc43987ff0a22137431785150a3e1fbc3b7846d0a2e027443382b9086e0ad402082f9061e08d413b83128a2f1fc43b584570a2e17c402288408a3f19cc5b388728a2f1fc43b580451866210402a892718461c0a28ac67310e618bc340886b09ba0b5433f851107e20fd44338041102e2c945b987f10f42219c43683810e7a26a44e48a41065e053c34a88411ade27f43a4873305fa0cd41d380288a2302244328869091213741f685110a560f3428a875b127e1cfc5fc4515880610141908033046e31b430c861b06d514461f684890f121e1c3b7893f17f114062ce8ad686bf1db4227835f00de0d2c21c42298452089406481b30e6913ee302895d0ab2325c11480c9036632e2272c9b10b920ecc2b444e18cee3124076864a852b19dc0b5c16b052913561f3858506d111ee3a087d7141d05ae475816a88f31a0c25f89c288ef0f8c4a144658c42188c2c1868a83b7105c1cf8aa8830f2c340ed818688c3220424d88a8884700dc202440b8c5e266432b435f850629545bc80ff06bd04762a3854f01b6047210fca750c1900f63ef89490c560fb460c8639080606cc064838d0d421b4c01e821f0ee50ffe00b84d08777169c6a943b990d221ac1d4c48d10e10d9e3f8872311b10d8637a800503e90d3617482b306a507d61a681f510e90d4e7128852869b07d4569434990e20cb62488864863f160c4a2430d8a0e151a176cb9719c60ad2126c4bf0ba501ce3148a990c7a0e0c05f8d5280db01b426b891b00aa09346e18487155200cc3aa896d00e5093617687e280db18a4220824d00661054243806c85c3082c420424d8a862c443f8871710e201ce67f882d044e0b0c42940418882161c311827b07b619cc170804118d6105c562802d00560f2c48d832f09ae36ac12640418b0e1104311827b07b60b840208929066e19cc48d8681065e01cc2918107061e0cac18688e905690c3648d84d712520cbc126407389ae0cac339844101e6144c0168073049b21cc35c87f10f420c34318824c861b1cf442e424d9c4a2a04436407391d2093421b831280831104020802b01e501062c384410c4609ec12e83db05c20104264802b15510106195831f1ade2a1c68d802f0ce6007446b80730052010432384370619010668d80550ce6235c03980290c862e5c4398b2f164e16f43aa87230fe22dcc5448040863f015433986810882135c085802b0a461054013864706262a2c43986b90fe20bb6391875485c72f7400e42e18b0619fc4b941a98b3e32b20b5c64d0b6a2b0a08ac48f022904962ac85e7024a06a40b5809e852b192c32482d715850a2e2a08d6285132f540278647178e0cac20d42718912366a121c7f3080d08b608582098a3e0014292413f800a04fa0fac3ed07d6220a0e8c4d903a107ce732888c83a31f3c3e687d712921d9c3c68a2b187a14ac190869a839b19241ce855083330ef41e4854e826b014400c8971178e186c11b409b80a20a0c22d8d47013503de340864b0c9203b62618bc6815708dc63980511a4101b658889d51b8501161f88c08808312d425f885909ba216a003cbef044d0016003808910de001428080ab130602ac02080050a02256c43640418156001c076806d008a03dc29b8040808b00142808aef008a00a408481f481db232c036c0050a0201b43368029000a12bc3b886d71b7d02ae002867d10da04d41bc83b9000a07341d380070a4e194c23380ed10ce214c432857311621f3c3e687df0ece06643bf83dd16060cbc5fe80ab0d2d0736002850103e504d6002867d10da08b410480050a02025433b81d1000e21c4433885310ca00a42b98d91116216f43e787d50fbe241c0cc81cd1cba001c43288b10f9e0fac09a4209800a140404a8627041108b6002867d10da210400380050cee232c07b820900aa214c10880730052176c49d82e9045a282445b422d80d2359a104c00503eb11144cd40f790e22104433885310ca0fac3168211168222c2076c0050cee21c2020c0410051037e180866c8163205c13887fe815703dc27d406d800a14043b881ed0cd901166d88aee8083145c5564005800e02244378041000a0de419b894e80830114020802900da063c003810508fe12141bb84d501be3822036c005008a010401480ab021224d403683090b761f544838a7911560cbc2b180450082001401480ab0612347c0588109126a01b46b38487020a194c0728a79065e00c4019875d07de16ec3eb878d0faa241c455856703ae03b4104884b03ea0edc4634209800a011402080290156042449a806d061216ec68f848701ca29e46b380b1020a0cbc01880330eba1f5448388ab0ace17046a8884081db212444b85c1118d02ae0228005008200a46cc804514f222ac002893b0b7a0cbc49e406d80da2eaa002c00510dd023e4a487150dd2100a002c209008a001404785d901da19a4055868e83fb21944f7885281570de42ec8007119a121467780ab15f234b20dac0a5024e0a9a0ccc5a51c82168a047c0450082023c002899d031f19c4537866c811f001c0028209011d060e2e181b4811f219c0c18864800b0114104800514f2001c455886510ce18343eb878d0f9a1d9c3ea89070f9e25243c980450082023c2ec86710ca20e9c1f5886b03fa20b45a48a7b14a623342438a2b1402) (ReplayFast.packedGroup 6 0x21c08e40f78a0e111c33d866d1b9a345c1a140b982f2042439b408b8e6e19ec42a845d017226840688621050204dc12e811b011603dc427408b817219ec42a8853042211744d080d10c420a04045813704ba046c33482e909ae00140e988f90e4e1d0407b888b101a29ac44941d38cf61174310828104ba022c002881d0fee206c42883f1190d04de33d88550685046e002885308ca1f6440b88691082219c0ab83f10d5902e633d845d0c4220f441f81370f320a1c174825d01a215ac42c8ae10a2e0af42cd88cf0a8202e408d80dd0aa20d3c1ae841b0126219402a81d30eea20b20e9c8111026092438f81d2826f20f422e80d10b0219ec310825d10b2215400286690a0e21b44168137104a207440d829f0fb20fc43c841378cf62154429813710e20b0c3ba47918dde1e4450348598cf6215441f8cfe90ab19ac33483030d6107366c6853b1a29023604681cc90a318cc3a88852909b19ec07b483f8cf61f0241ec45d12cd13be1f884ef00b2109a01ec491007920ee13f86ec83af159c0eb85628d2709d45e945258cf236f434985249073082c0a081f902e120ae02180968dc309043b940c589b212343e787cd0fae1f7c3b3878d0c7a06cc3b783f1084e0314296877308da03a435b829b0dc1209e24b8aea904302d401848158cfa2acc358866890170af45fb480989ee329a337c6b10cdd20064d885c918251fee306897719411fce22488b884c7098c1058c028fd71e4c3ef8773131e087431d47cb943e2f9420147c186121cda3d9c67918f10a2e5c5828b18c111961748736863f09ec232406d88820194290831f02ca01b2096c4dd09120fb433087f10ebe04b420146b382761ecc1ea451f8b0a2ac228bcae1000a1acc0dc8d8d0a2d130e00285ad0b9e270c56184c30a3e2b8201dc603030a32ba003c6050076001a3aec0370eb91efe72889d911c11ee627480eb0a59044e2748112807b252401e8c168a7f09e4226853e8f67180c3038b8e8f5319dc18485370d6219b23d2c44917011e66339866a864718a41914125802604923c7c56d13490e1e1c38c4a843f126c10f45f38c6217ca3bfc56d14f5060e2b681828ef70d244344095804e008c10480948ef321a431588708ee31ffc02288668ecb195c58c8de88ec721a41f688648a4b146c0d5c1ab00510c2629b83090a491d5622b841684cb1ffc40b826510811d4633d8737060a0c0c29247378cf619b433587358bb61ac2398cc3310cd1cae00288728aef15dc4ee886088c311844354729888a27921fdc6030c720fec2ab40c5818a03342964623809e1e02272c45b0c4507e6105825f0ae22e120b8c57102ae1bfc390879f0fde05c460189bd09ca07e2385ca3d11f11c1e5c582d711d62dd2026c2550132025c3e4804d023d1bd6105814117691b5e02086d68ddb013c5f546e988ae179236bc68b12e505960b288408d9f141c33446c98bc21b163ff882d04d6205a35ac61d180e1882349c5191a1d19fe3ec8d848c031a4c43245e190ca1ffc4168a2910d10d6661c88e482cb059441640f381e60d622ebc64b15821ad228fc1b9037a147a032c5810b5a019229dc66b021a19a21cdc0290412175c48a41e1821a19aa0e2ccff038a23e41138810838b20a43c7881280cb19fc324864b01c218740e2801d037a180429d845700ca1ad20e2c67f01c2006c26184c7073607841288a2105bd03de07b85e1038a2b8235cc8fb0a6e2a9c0144447888e0342025c04b0ef51ad63248b710c951ace5618c488d63142c35843c987920822358c50d0051179631186210b021a2a1afc27d16f233444d7835e8afb15b42e0857d0bc904d601281348d5b08443948b288d530bfc429469b98e208bc20a861b873e105a265c2fd181504b619283270f420fb431789a90b7e1cf43788657025a1fbc3b7846b075e1d42092c56d14f6168409240ed98c203b457042518112132c055882d10d602244348089090e132c30d867f10ca0944339887317120fb4317869b0d271a4c3ff469b8eb624fc5b942518e6e0224265861b0ce619fc0558487103e21cc416886510d2219c34d87f10ebe094234dc38118a91a1e15c82b3020a0c4a330c5bf18a91936433882d108223dc3ff461b8c362c14420461b95b60d64432861b0112132c055864d0ffd19463c981d28c9b219c564882c8c37135c30d86690c4f0b64336461b90e6182e044886909ba21aa2ffc20b02f917f625b8088810302045d245f38b960bc432c45ed891a1cc456b45e78cfa3442260c051098210522f0cac318c1070e0e181488ba718e445445b3821a2a922d2c0051105168e13a8b788b2319f4283866e89ab117c00584d48b1b11543e24569986224b4619455f8c6218cc2a2c8730a87001443443158d2a2db418a84068a7f002c5c0806f147204044f345398cae076432d4525930a00a228fc5990bfa0f841bd451798921664261837a8a2b194433583c90cd904d60138312815702ac09a451186f61662240c19b158904d616a864d15ee005c24040f38ce621ca055c67f0ce61a0416a886b10e602ac1418bd3046e0224432803310d2122426e83ed0c5e0e043f540ab8ce621cc340886b05aa144407988690a2a121c38280ab119e006400b805102921a1a055c2d5050216cc05540f385aa1a04435867310e6144425a870501e604d446740f3896a))) (q (q (ReplayFast.packedGroup 6 0x1d843af86ef11fa1f8c4c7821d0c7d0346438868108ba0e5c2c380f70f5e034207bc87108ba188439d83970b0e034607b80d08c431a0422e8621072e161c076828688171da43b589490fe228ac2028325081517f60f683b90bfa35242e88af9033602d42cc84cb1c19103e220858113660c7c00685f9082607b4207807510410eae1d588d087530ea452041f9841607e447c469f88c6327a334cde50c2119063368669060a175428445a5941e1f5c3c685ef070a0ca4348874284ff2d5c59788628097002c13f804b107507ce445888703e614042d24625949e183a081c0fb020602621e2c00b04f2019c415418b831606ec0c64101878a08b410481010131154e1748552844b0504105825f044a1dd438a85a902e1181614186fa8bf3115c52183370f0601d429185b780460bfc3124593888231ac3f084d0867b34c432c410b8602203c19e810b0c49164601380230411160e36386f902bd09163038605123e1d9c122455580ea31d2251c4a306e1154e2de85bf0f3221ca144c45705122f6a2a5c6df0a4514de33b828a8a6b146468d43ff80360ffa0cbc71b032d142610480291b6219b2283c4c70b6e0cac50544a38e9e2302234c459083511961398162889b31c421b41a7819a069a219c56f14bd0ff60598b97056a142417343b981660ee423f84b508ca38d400283fd0d12066c0d881bd0a8212142c9813f0bf216aa1fec0b3077211fc25a8e35000a2e5c0cd81b1057a1194174848710e60c3c43886290c7a1f7449f830d0cb50ee6086810b0a6a0ee437243e184162ada1dcc0b3056a2e5c1bb8509003909161228428876f0fc402d8c2d0ed601ca0fcc1f90e4109ae3c5826a871f21cc5958b730fe207d437840738eee1f8c3f8846d08d62c2c039436791f2205a186c86b0356219a184c5cf0a6e0c2433742c39a6a2f5a154c21111922c2c1778c03076e2d52151c44d08650a863ec863c84d714e4549884684570a8415480bf0e31089e18b8b38836b0c1405782b48363008c012834f0d0d06962518b4680131c0400441918d06130a07fc67d102a2acc2ea80fe82a7121c5eb4127809e33240a38d7e81af116c5c18a550202035a07ec9c902a6159c1da83348173007469a8994814b161c36b403f81fa21cc13587df0c5a0b0c0a2863d198e00fc3968715041a029406081a50546064412e826f0dfa0ba409387ff16f2089c43340a58fbe331c31682c30c7a0e3c01f81b10e5a083435086e70ee608ac17980b9036a0292115c7df0c5a0b0c31e803f0e5a190444e812708d2029601f87df198e06c431682c30c7a0e3c35f870d0d421b9c396820d03ce029400f80f10619089e0d8872d0c5a079c3b9870d07e61a7a05cc03f0fbe331c0d8862d058618f41c782270171064e03a8030807f1c5410682c304561f7c316863d01962a7c0a2819307fa0d9c01f826f10dd0d9e3ef862d058618f4663838f0da61e7435042278fbe18b4161863d0e5a08341138772861b2f9c32040fd81fa1bb2135c14510dd03f607e81938c5a2d2a07ec7df0c5a0b0c31e8487032619f4002872d0c6a08343bd886907e211a443382a30a0e10f44af82e9061a152c2c883e101fa1552113c46918ce049c0c84193800a1f7c31682c30c6a064c44782810c79064e3ef82c3052224cc4354145828a1f7c31682c30c6a21cc395863d010e0ee20a2c6ed03261ab434284530e2a18b4161820d0ee6051440b87c304d6097c5a28840828b1a1422982170b06051463c897302ca219c11383f100661b34434419390d61f7c31682c30c7a121c3568715041a064c2a9822a83271f7c663862d058618f43ce838f15da0a44499872d041a04ec35f86a10e1a1b9c0f380a5003e0bcc0c9864084c309841b38b0a8ddb1f7c6ec886c8d5b02243ef86350ef6299a34ec3190ee519ee24b897a8cc318343e7894912962af45f1464988ae2b522facd490a6a2e5c017891a8bd7051c024823889b72f1c11a823b04ba00cc4eb861087a30f4426d852a822b04541e145c58c1a24dc2f545c3842a1bba28bc49d0f6d07c60f886488a1303740184465895602cc281847e83a702d42418e7d03a5111e0448894867f0d4c40b884107022daa049c33f0125104e20b836b005a0f7c17684cb0be90f3e28084130fc50ea60fc879e86bb010c20a40d196de03421a7cddd0565016602c88c2853f2214424888f106a0a7c403434384fa1392185c049046d0936339861c811b114c3408621097e093434e85090836023447442438f262524121855a853f0fc4130820b190d0a061d4886881370a0c22d809b0dd907b647f80b50996120c5f080291a3e2a320e9c1d3086e11fc24183c10051074e0598900838b00b417641ab89b2138c2a2419987e204e20bcc661147626a20b9c62f0b8a13c4541416b89b22d6461641378b42234a08ec4db09160f3c295411b8cd219ac181851a81ff1ac40d540f78d0205aa068c0870ff102e624b86ba8117170c0b9408781161cd4045873703da0ba404380f708ba19ec32980d10c4220f412e80b9109a1d4442987c115c20c2c14382bd01fe2b442a784bf06ba0d8404980330abe33fc3b986ef0e421c4c0e240b98ea219ec22e862104ba20f407b87c1023621c2043c08b0172022c22e867b004a0f740cc811d010e188207bc08b08ba19ec283862101ee00941ee87290332) (ReplayFast.packedGroup 6 0x2be46bc40f78006219422b80f50216219c074810d1082359407b406d842e000c4328457021a210410586351aca1ba412e88730c520a1c036811905d204d4187896100521f7c0ce863d057a050e64984370a96128208cc1c5082a105c2fa8113873e134406a8902821b000c4328d650c6a1ba422b8217063e09f4031840f10a5042e00188650c6a03a407a8d650dd20974439862908ae177c43581ab0216043418f827d102e1ffc2b8814102261fc43f787f50f2a1c5c3d087df0f1a267c01a89bd0f2e34341eb4113847e214c0d589b10a72196c4e285fd10d20a041f8811302aa1e1a086c0e90006219422b80f51aca21cc43586350dd2097442080f71082082c0d58629103e1ffc02d8a33021a1fc4391876b180232ec5d688c6821b207c3ff8841035618a44d885390cae2b9c361810d0fbe2bb46868cb0821b016c39087691976158458e410b90e618a431a82170522018c0a2831f0fde2c4207bc8730c52205c07a85df0006219411282c904be20e207ac0e910d618d4436889910e6001443482810c5603d40b785010b3a15b46458143027605043f18321102e1c5c3b588690c5618d44358281000621942f88649103e210412e87ff04162b8c0228cf710ce319c2c9837d0d7503d6001845710c903a631a80e7810e21cc5b789ea81bf000c4324099833a323a04bc11900d6026201bc6850d69000e0018b6f10da000c043882e8007025c4368037000a21a4001886a814714ac43383cd144e1a5a04bc0a3006e19e407a8aaf012e190406f810d1319025e01b8679155e025c4e685cf0cf214540f0839a81bf19e455986410b020e6c1e483df037d028e4358037000a21a404b80df014618ac1f6849b07f2039c2c380e90416212c1e780f702660a5c142800b02cd03a601b800510d218ac1f6886b0936368c67b40e7812e00dc002886907da21ac24d886d0c5616741e783e119ed028e01b80a301be025c07385251555039e01b800510d218ac1f6886b093605f454d87fe81bf028c01b800510d221ac0018ab5106d000e31583ed093614042ce856d079e1f8c3f28cf7191604a43d087bb0afe0c9419380030d2a15f43a988c109be0dc42f640a3812e00dc00288690c560fb4435849b0c6a0c3406f85df01ce028c41485010b3a33ec2b687e30fca1f742f6876b02ea15fc12283af01061b1a051c62b07da126c28087e30fba1f9c3af876b0e7e1e342028c2b185a11b42968a5701d21bc41b98b5f0145039e42288310e4a07ca06fc0df10da2a6c01b40bd84be02f206fc097072d02f61058a3318ba1dcc36586ef130e0ccc37f87690f3e23f43ad832701062af40d64097847e00dc00288690c560fb4435849b012e0c3405e867901be1f8c3f287dd0fce1dac39f878d08da14b4433886d07a2039c5238ba5154216742bf40df817a00dc33c800510d218ac435849b1c3102f60b8827b04ee097401b80df07f2001431a810b017a17820b8cb050c3e16040b840df88c60c5c01b809701be0c3400288690c5621ac24d82bd069a328c4d3809d136a1cfc43687dd0a010d3615e800510d20d345084317806e0014434886b01be0c5c416827707da126c60c87e30ebe10140198239069b04cc0b74317806e00144348097061a21ac06f886d0c560fb424d8c1914b21f8c3ee87e70f2a1d7c3d0873f0f1a100c55e846b08da0f441c283170ada039c3bf83c281bf00dc05e80370cf2268400283f90c6a1ecc37986c8812f00dc002809708960d343d98679017a268406f434d889617c40b8c785021505be1e7886c821700dc002886910d621b4416881702820f3a06fc6c501bd025e13e89d3089e01bc4ed8abf012d037e1fc86350bc102f633c810b01bd00de1fc862110d621cc31a83f9088e126c23383ed09ba02f41488037127e1cfc32d846d053a1bba01bc03710d618d41fc844709361d6c3ee863d0cfe0af40b740bd90d621cc26e83ed006e08fc31a83f9088e126c05e875b0fba18f415e8171105a05be13b816e82e321ac24d83f90eb60fb442180370c0209f437d40bd927e1cfc32d80bd0cad055626e893f0e7e196c29c8ccb08da03c44e240bd8a7211ac23680f10762271205dc63d101611b2051c0bd014500de435887307f2022443484dd006e02ec565838710cd02ee43588430bbe21cc1fc808910d213741f68635088e126c42981550fba1f9c49f873f0f1a195c32d853908d611b41d880f111821b8c051801101760eac2974155876e210c1fc808910d20fb431a8447183205542ef887302e21814416415587f20224434886b10e6306415e8635088e00dc26e845d0c6e20b432d82e9069a0ad40cd802d189900de43583b702aa21cc1fc808910d213741f68635088e126c290821710821ffc40b807308021d7c0d2840502ea00dc35d452190d60fe404488690c6a111c2ff882c82ab210c2c085df10e60fe404488690c6a111c3b683ed105a05c460c81550fc505c61648841102e082c12f81410ee605c21dbc3b70a42207c22e452187f2022443483ed076e18d422385210fe205560aa88408a4321ac43983f9011221a426e83b70c6a38dc31a83f9088e14842ffc3ed09361ffc2ff88408c43022443443b787f20224416886b10e621a426e881f0b0e18d41fc84470936251422587ff10820edc433445d842e0e5e435849b061a193207bc59d0eb6)) (q (ReplayFast.packedGroup 6 0x66c02380871551011e01b8af505ae066c00d86ab008d014e029819b00f2115c0b34079806e042c15a82bd00a60274434819b090e03845628d35003a21c43158079029600c40a68055045a19c443980a30c79052e029803703362b14085814a80f300dc029819b158a042c15a80e1003a00bc012807902970124176407980f200c2085c053033602a4016801d02120e7c3aa4109805a21da04ec19d03360ee40d18d491bd5014e01b86ab006e014c043c02d0575014e43b805307460e542cc4053806e21dc15b8037003a35b443b804781ce134201bc02f006e0ac408280b5005a02a407b8877008e042c46784c7026a1442023c037056200b4017810501ee21dc05480b5008e04d404384d106ea35042cc4047805e00dc15880b5005a02a408280f7008e21c46e68842808f2be42cc804706f6314c1ca8418808f04d41e08914806f027402982e9006e165c15c8047038e0af4434802f108201940468707021623a432388730726052c3178a71083205943f88033105a1c5c6544047806e165c15c81c70e0e23a4323839318d500de04e80370216065a01bc037005e04d40e38dab158a076c01481090062011c4678805055616620edc1e5086e23ac2cc41c7813a065e438817180da20b201bc09d00a60ba401785bd0b2a03dc15c830f060a042401885dd057a21cc021806510e205c4229803682e321a4317829f091a16e203cc14d00f2116c30d814a829b11040ed409d805e01240188109013a03dc0a6819b055631320a6c2b90b32350463840f791ca304204ec597057231c41ca83930831014e017800507720c4c02981e5057231c41bb8d2e80a7053443883b9000a0ba401781350626304404e847f029603a40a683b9000a00bc104844100a502760028873029a21c4314802f090e12ac6a48437057a150431e8b270fba11d449f865b061a110448d806900a703dc14386e8805f014c017800510e607b425a85fd13d500be0178d6900a500be04e8053005e042e3398706805f042c04e8301010e0ffc0cb816f13fa1c0c01781710575065e18088db134e00bc12d817183c6058a0b7c0e105cd042e029809d05420c04043878508ae042a0a5c45b06b9027604e887100a602ac0328d6908ae052c14282d70b6a066c0e38197040d04b643880651649027631a887313d6014c04e832b025a18d407480530dd2115c2c08d7108250276029812d0c6a027407485810dd235a422b8d7102160bfc17e85d100520f7c1b485fb150e0884101409d80a603a443988690c5e166c57c809d0fba24fc2fc8873061a196c05482e90b1e0aea096c0e90c6a014c13b86e881c70ab401840d58fe21dac616886681471f8c3b58730813b2b5c435405381be0224071863501a2019404e886900a6035434f812d0f3221cc595800d014504b604e800d0c6a0344044806510d20c044398b2b01470e04432886b0146219a06ac0d505fa05ba06ac09d00a61a7c00680e30c6a03442de8089015621a40b180d505d20bfc1808ac7005221cc59583bd0cba0d943f883210ebe0c74138886481ab096c2ca817080a70224071809d10d2014c339861910e631d4096805505d20942029c09d0c6a03440558089106607c402980d504660154071808910d20ba4180887304a315a4433423383e218d40688089013a02ac419805301aa015424380e303ea21a40b885950cd621cc595886510ce102c21340d583e200c406a88cf15ee133415682af1226096c2cc816f02c504b604e817104a606740b14121891221aa071c44b01121e0c03a8a43066e16dc31a80d10052178c29140d391d6233c2c780a90571027613d896b01be027401780550c6a03441288089054207c42f8861710ca02ac03280d304f621a407182e9056a23ac18180710051038e4398569110e04b4442409d81be207c31a80d104a20a840448b2b03e217c430b886910ca0fb4439862f01560194069827b144609540a782e905fe29c411981210fe21fbc3af87a10ede0c0c46788eb061210142368033013a038a184c869091226a444b43038c9e0b5c4748c5119560f641ba83550749037e06f8870825b21cc13d8587128e04b443340a3891231543f887f50ebe1dac3c68a2b0642028a150c67303e10a5e308813b0f9a1bbc3e6893f07ea1a5443984dd12c6195c2e48a4d10a50a16562816684fb075c2e6856284d7013c6ed42458c9e120415941198b9e19d408c866a847b294c28e422583aa271210fc5c1094d07fe17a8c9c83d7236c6bd819d0a3507860218049051d074e33e8308839f300446341bf893627a415041ad8c1a1f3c3ef89490f26087c4f883fb057a04cc11e41ab90021efa025c4590096398a0c4c459078905d6358868e82e300bc15d416f83d638742654167882210541958b32829b12d40e941458d4e043413541438ace075c2c1413d8c521e2c3f187f1152614ac31c863d06460e246a9411d9bc6244208cc305060600a42ea85ad12220f042cc82ab0c95044e2ed851a8027004c08e8b9b0b3e0f4c24585c50a56073c26f8ace821b1f5c3c687cd127e1ee2085c1c5082a044c20b40f78b0e1874345831f0232249409a830f005217440ff819d0286161c0a687d3031217ec1a283510796105a036c0e9000618d4435886501ea115c2c0810b10ce03dc40f806d090e0a0409e841516ba0f2c0238df70676) (ReplayFast.packedGroup 6 0xa6414d82930e5a280a044c25d01121ffc1378979105a0af4185408992f20af45e98ca2803f15bc4298063000a21a432982110272018c2b788530422021c20e886b050221c41fa8211047e15bc4bc8a0f058e0b143e787d50f9a1f7c48388d515ae169c35b88df0daa1eb4348815b0e72159c1da85cd05d6007c574824f1aba0182043c19910cd00e600185cf000a21a40e9867d0d9e0644031803901fe19bc43788531082219c10883f10ee61f3c1f3851f0cd100e6001886f0bce373442985cf0cfa1b3c43385cf03a619f417485e709861b3c002886907e20f9c031884104221dcc39087cf0072117c0428de506cd02162c281ee8103000c6b3886e80f31234435406d800621ba032c0030cd605d433840638ef2001417d887080b7067417e80a6808f18bc23940458016161400283e708be1ac42a7854706d6036c1cf818909a5010660a839f04d6332451f8c711a6d00e600185bb10dd00de35388b2805f11644324009806202d4057802905fa095412d8d8f03c60d3c4df80030a4610f434d828e800700bc429804500f200dc02088410006011c0b4882d10ce0c3403181650ffe016c004886507b60984439800510d219cc6168871007e1da2004c05b099e23dc01c8499057e0b04004808080c7207c023c065006e065c0208841005e214c00288690c6600dc001804519fe18d43398515025a142429d85bd10ce205c1f886a480070104420806d102e00dc416825f008e21b4001844b01ea15d443881f90aa60ea2001c06d005e214c031800510d218cc2258041108200dc41688650ec6205c00188710ce60934046856b0b361bd2036c04700c6194c079803710e203d44164063806e0114017885300c601b40238045014901b6023802f006e21b4020887310a618c41a98cff00f2022443484dd10ca16fc1f68d00808300dc022802f10a601b422585f100c60104001808510e101064328d69006e010401788711946214c316804700da110403c80451b760014434848d12661f8c3d085351a2e021c450856d19160c8420b83cb00560cbc333408780da01141a180d7069627ca020c06d00820194042c08700db0214419881f00d902160178853010a0224434863303ea023c10680450ffe2194029817c811f00dc41640859ad202143ac806d806e01140178853105a01b40478870810b00dc01788530d8a219c2af882d102e0834036887100ca0014434867307e205043048b8b0e3a28b2032c02f10a6011401b8062808f01944388171006f00dc4328037011221a402380df010a197c04480df0c6a04b4434808507da0194017885310820844319809b013a135c51286a5102d02761f68079091200bc4298841042218cc37887770f1611ac236852b10da0f441bf80a10d96261c48383250306128a04dc02f10a6210410888690c6601e4439835309ba2d4432d408587da01e40178853108219cc43984dd03b9011e0178853006e0224434863300f2011406f8065008e07d43c28b050ce621cc59587650fe21d7c3d080d500aa2544381814f02c20c44082803100660214433840502f221ea042c869091226a443d404784ee25ac3c240378146026c0cf8085006e026c0cf8265010a0114017885300ca0a2c339887306a618c40238a70806f01e4017885310e218b404e800510d235942468867006e1f8c70c4037908200dc03c409d808a0c3401788530c5a0272042c457033e026c017885301462104132808500ca3594439857706a602ac71680491a92105c2d8881901a21fc439180bc81a31604017885316222a2426b85bd022e35ba05ec21106cd02ae01783530aee21cc42988410422099403c886909ba2c4438588168147067c3c2408588ae38b40228049082e02ac05e83ff0716001404280a2817b00bc3758c4c815700bc429809b033e099414584b50ce609fc19f8872813b21cc017835304ca0272023ca3d008d0276217804681370a0c04e80ab12ea19cc027845b05061394022809b005e0d5c5e982391a6e106a055c09d17b619cc06f409d903e1e14141809d0df601143458bda813b00bc420809d10a621cc0228289011207d459581dc813b00bc4298873008a0a0c03c8a4906be0274345884110da0a24044886909ba06041f681dc814721c400180450d1625cc43240378ed600da04ec04500ca112c2f2408f8ce6018a046c045005e175a043c6730d7101e6022886a808f00bc4298841042223e446c8ba310cd011607480d0806f01143ff402f805e00dc068402f805e21c401bc003006e2192017c037011221a4023808710e618bc01788410156019403c8b730fe221a4317882d04161d8c37840878ce6046c16c81130cd901e626b808700f221ca043c0370c15011e01b808910d2011c029c12110c9011e0438037015600bc0238865103e1932023c087006e022406980ab005e20b403288410416011c339864b057a014a043c0370112135c5958079953a19cc313405390ca01940fa886d1082082c326807b10ce21ac40b80bd02ae097c3ba894d135605fc2d0808f0f12255a023c86910e618bc1c74037808e014c2de803700f202a405a80af0b2a23941598087013a0234073409d890e0af44398b2b013a131c1ad8870813b23a42684087821201e602980371495011e0298037008e02a4525404780a600dc023801d029a00b45254047806e)))) (q (q (q (ReplayFast.packedGroup 6 0xbc02688ad04ba10742c2800b08be0f9c63d80db008a21cc04b818910ca11ec34b4097874e1ffc0c4886507d615bc27b87ff009a18343ea87cd120e1d9c21481d71541013619784d48073035c433402f905a09bc3ff8b35017a001412e802f0072013443385050f49013622f800b012e00a40ba804d014a21ca026c6b10bb201320bac41d10da15cc301860707e20494080816d821e059e07f8024809b21b405288731af60134429887102e216743ee8cc6814b21b42b987b50e7900be05e8005105a09bc3ff845f04ba2cd4005809710da15cc19787f310ce059c0b680a506c60f74014802f10e627ac25f841082db180c1f8841f14ba1512052c167064220b413787ff166a002c002832f014a05b443641718abe39520b6c573000a20b42f78c970b36167410c8871027212fc2af864f11d2214a0b3c86d017a0014416826f0ffe097459a81670ae60cbc3f9860d0faa241c3e7879310ce21941f5812500c6157c42987a910e60e042b2814f02da0c844ef82230ab505b622f800b06c60f8c1ee818711d20d3a0b3c573017a2cd4002882d04de1ffc19787f30c1a1f3c3c9886710ca0fac22f825d0016025c10682190436214c4ef832106c6263c1f183dd10e223a4014819d069d0496433886507d604e2007c00f0249059613985ea800315c40004161824e012a0abc46706f502de23380b6829b120c434414b88fe21a205ac0b510d104fe2598868825b12dc4344121897621a2056c0ad10d102ce0598868823f12d4434411d897221a208cc51310d1045e2818868821f13fc434410b89fa21a2084c4b110d104162578868820712b44344101895621a207fc37910d103f6287886881eb0ddc43440f38c6a018c57640ef8c6a018c31e40e98c6a018c3e840c58c560312000c00101f9017602e8bc881cf018c2e940e19a2e2cb205cc451017103561c68226819f006c0fd40bb8a0a377a044c519011102962288476810b1614077406b898e2e32026c677039900be05e8b35105a00140b0825d005d00e605e8b35105a09bc3ff800510da035c4338161001615cc12e8d7d10e60e0412982e903be2a3c0c680a514ca21a2017ccd310a618343e7803f0f5221c2012c47d10d10016416826f0ffe2cd405e825d0a7e002c433830d000a15ac052858510d221b41f8860d0f9e1f343eb879312921d9c3c6877f084e0154012845900990096435886500a608f2002c0bd105a09bc3ff8067005e053c4168b35017a09bc3ff853f10ce002c435825d007200940b6845910ca01ac43688b10faa241c0428873000a21a402981d080d700e44168b35017a0f7c13787ff0a7e219c005830d141e0974012816d08b221941f587cf0f9a25243b38697065e0d941908a2b080e121c029803310d2024408f80cf17c100e60178b35017a0584014882d04de1ffc29f830d04ba00e443688b10f9a24fc0358254810b21b42b983810ac901ae05e82e91a2e0bfc06a887280732cd405e882d04de1ffc29f830d10ce21ac01c8871141e1f3c01f86a910e2018c3ef876f007e214c1fe886905020fc405d402f905a09bc3ff825d017a2cd412b80e101de14fc02a806b00520f7c23d830d10ce2e94017808481c3002c0c5818d0a7e0c34433886d040a30a4458802704b21f3402a8767174a10ac432832f08b20e6206fc48510d100e601c80bd04de1ffc0358b3504ba21cc06d845910ca0fac50787cf1ce6214c17f825481b71614077800b01b621ac29f886702020c3450787cd0fae1d9c3c68085079a0f7c2988029022201ac3e48103021d02160058585010a0da4012832f14da05b206dc58501de002c04b83e7159a1a0c01483c71885035e3d2850502c2035a022c58501de19f402240d780de09e412b40d5963237a432e40d38c62196a068c07504b5000e00181e0817b000c6eb40af800628d2055c003031d029e00186ae814b000c09f40a380060a32050c0030d19027600186888137000c347408f80061622046c0031155022619b82a28083146c3328adc803f000c01c801f10dd00e62d68a170cea270c01c85ad0232173c00280e105be06f40dc811d13f2352a01cc5ad0cea04642e7892b0c9631845e3866b072a34b200fc00510d2177c031801f011221c41408039042e15bc020808f10ce021c5078979043a02344f8408f8b9e35ec0f5851b057a016c59a897a8083000c2b7800510d2194c42086fd041625ec52f860f05960b242d387cf0faa1f3435b86bb0ee6241c46a87ad18ce056c39c8567076a2ba42e64039811200e400f85cf000a0a04438829100c621a42b7808f008229f40f54041800a21a4031829110e20a04047856f105a026c52f825d010237940d688650082110a04dc00510d2018c14888710502023c2b785a70b5225e450782cd0f9e032404d894909ae305c33888650a6a373204dca0f0d4e2a4a047c56f061a25e450787cf0d4e360454983ba811b169c0624089807221aa00fc5df00720014435828110a621c403188690ade007c420808d07e20fd43b180890c1e25ec52f87d5057a328c16382c50b4e241c35b80490e8e1a4411b827301fa205a046c56f10a621ac00288690ca6023443280890c1e25ec52f87cf0faa1f3416382c50b4e1dbc3b989070b861adc14d87ad0d2211c418d836f04f902262b78088811b15bc306894b037e04e43e78327064a) (ReplayFast.packedGroup 6 0x230436188df03520c9c54b40078522149c006863510ca21b4433857907d618343e787d50f9a1e4c4a48715120e24fc3b3838118aa0114005882d0efe24c43cb805909f6001c01d813b09521f2a02cc3eb0cb220240e48224808b0b540828805015a011421b8733021e00a2023c1050216041a016c105005a03d41334045820a041a021c3ed09e22d94249875c805b042c0844013841e1a62006c06d001a004c016882d0a86214c2af820d0ade021c2a1806b087e14d40ab82850b6a05dc5318346802700b4022806d0026219a00bc13b192d004e0168d59011a003400b80050c221f3c023882d008621ac2a187cd0ece30b402a83f1084a1f5c3c687d5120e1eec3c980590602096c04a825502c605a413c84eb0efe0cc43ff84ef0026045202cc02d1ab202340068017000a18443e7871500b2011c3e687670a860fc40218425105a21ac61687d5120e1e4c148863509f6210409d818300b901660168017001a001430887cf008e20b4021886b0a861f343b38c2d00aa0fc421287d70f1a0fe41ea80590602096c0a783310b4a24c434a8691043e123c0d440598a860fc43b982e11059011e0168d5910d9010e00b830c805b21cc036802d001a005c0028043008e20b4429820d10d618bc21f856f052e1892023c02d1c42011c021800d002e00140168953017a135c08f843f082a196c58882e9148610c46c78002808f010c08f843f008e1052021c00d002e001401686110f9e010c317882d10a61cbc4334043805a38840068017000a18443e78715005a1f3449f811f061a20b432d87650b5a193c15e89b110a6219c1068a4d153e28cc09d8694805b00b4439403989ea14c2016c06d001a005c0028953005a0164021806b11d210fc4b182e90071016600b886a808700b400b800d000a18443e6893f02fa18bc0c681d90ece1f3c416886707e22b7c0bc83d5179100b600b811f0e0e02842d6864f11d200ae07a80b50299005e02187a908f200b466d843d001a016400b806d10e6002c317802b086a023426b860f12821d92016c06d002e11444398e21005a219c2768090805b38843e2802d097e052c26b80918eca1fc43538a0e802f12fc2288016808701b425f80431892166c64c88cf01ba17bc1908418811f18cc4294043811e010c2c6408f897e1144047868307ce271c2a880d90fd1023e0368451097e005c04787f11cee21ca047c6a7011a372200bc01705ae0a1200bc805002e0a1202cc4bf19b6042c023c02d029500360068bc7098e01dc0068bc700d60034049804700b227ec2a18bc706fa0b54036816107f21ffc43588530abe219c186886d0c2215e41f887d50f9a1f5c2e189070ece1e3461e84ef09d60cc408a85a10b4901665e384c705ba19dc27083a1073a271c091854d0a161434070802b0831011e0068bc705aa01b40b0808f00d6024443987ff10d6214c2af8867061a184469d82f107e21f3c3e685c313161dbc3b38c3d185a016418d86ef053a011a048c00d178e0cac26380910831024e0068bc700da05840498543012e01ac053c84110d618445188770812f14dc049c00d178e0b5403681610516023c050806b0a0e03d41a981890c21023e00682dd05b602e2006c06d001a013c22c823b04d604cc04789fb082e0c845928c96811f0034135804f04760be422c8693051601b40b0818f032e12fc08f8ac50992131c0508417030215bc0c580690062025c05b843901f6024a006c28b032e12fc56284c70c8602bc29e800d033a27ec00c808f14a206dc0d1819f014e10341b4419f86720efc0cf41a387d20e440cfc5d90b3106760b0806d032e12fc0578ac50efa1f3449f87cf0ede0a2c32184c9023e121c004886710e60fc431784ed031a11ac2de836d0b3206dc52840af832e2b1402480ae833308ec11b82730385065e40280510c9e16b42cd806d02c21064190823b026602340c8c9390ab9063e17487c706a5063662a865709ba22120c5c61503131f3449f817d10e506066b6819b036204d40ab8188815f08ec0a380ae82fb258c618888480ef013c0c04019803201da004c43f0092290c03a8337001200c404b8434812303d4048416184ba0584263804902f906262e88d4a830f0c34433847b166d0606195846882ff013c12e87b082c301b40b0825d178e1a4c11b823500a200740a380b082fb08dc20c832b178d058604081611bca01b20bcc0f9194905de28d843f14c60a12030c8c70d8e341c36c806082bb0bd42e5815d067905d605a82b882b30fb4306848913fd05163e6893f09ba12340a2402581ea009209ec5bf0ae622c449e813914ba1f541f783eb076613a4483804c823302b40a6411589b20452084c1050049041e05a814a81fb040c084801c8007000c41140db89ba04f206bc2d50f8e26240168237047609cc17c40bd823203f401440a5893a108a04bc107016d0246016814c804f319c35d402384ea1f3c3e689490ece287c213803300aa1e0412b809102ee058a00cc3071b06008c01385430bb601d42aa825b03c61f1c2cc815700320e5405b864f045e00c203bc6b9012e23943318c3900ee119412a40978a3619c468b8075066e10ea026c3350e921d3434a81590d45011629a806b087e37344748039850a16d4122402f99a207a42d1400b905a001405e8b3504de1ffc01c8005017a2cd4416826f0ffe)) (q (ReplayFast.packedGroup 6 0xf54404820b17921efc2148143154205041368034805b042c22283e7005a1522019c82d0016008c2b7801b0c1e1f3c359801b0c1a1f3c3ef879d0f261fec3d386b7136e04e45f18d5b192d00be306803d0f9d0096085843480470004438401b8002018a00cc2110c6217cc09c83ef00c1003605e800c8027121c0a5400f89de2712006c167029602cc0144007909620dc1058772800b16f42b2814f06b10006036800700320014000882d0a86003431a86110f9e1f343c989490e2a003c1f6804310d6014c5a48403003615bc32887b7064a21b40b88137002608a200dc01f0001006603680010f52001c000800b0cee150c329800d003e023430987d5120e0a5467f808f003235ac36780f70b7a268c2d94019811a184c1b08b40800f01b400d8001003e150c017800f07da22cc3e78949080a00cc00386b9003219140cc40078076003c000854307da00bc00f801b000e22cc3e78949080a1f5c3c687cd0ece1dbc012823f012a008c319830d10ce061c29689b502d6017a011c3ed0f9e252420287d70f1a1f343b3885709b2278c0b5811100461ff201dc00710d5006e00d8001003e150c006886507da21b442088530af218cc10881388037000416a81b511ca001c00f8543001e0fb4017886b10da21042bc860d129605643e787cd00661e4c4a488d5183608dc099825d0076046c0208afb0ce200a41748337026e10ec04480550ffe0924109801a80770b54007800710d6000400f854310da15e40ac8033046e0974017860d0fae1e341e887cd0ece1f5448383ed1082029c186886700f614b404180c3030629da017c001000e150c0068052804b000418080d6803702945f14007800219dc076400180da21cc0008007001a219436d886a800301b4003800d007601ac432887310d6214c3188a0f0f9a24fc57285f300020014416820d010d00060068007008a01ac4298a0f0faa241c2b788730c621f3449f88010fae1e343e7886b10ca08fc2ef800104ba006c174802500b21f6c433402585d21954299401b800209740238007008a01ac4298a0f0faa241c2b788730c6216b46d384d7061a00940178121023a191c17180b080030114035885310e6001c435800d141e1f3449f8ae50be61f54483856f0c622004363874b11821f5c3c687cf1292219411f85df00fa0ba4037865700b216f4433802f0ffe01d43cd825504b609cc0a788170ace00041978b6d0876013400d406f85d20c3432a806e80fb0034003804500d6214c50787d5120e15bc43986310f9a24fc400886b15ca21942d686591b4e16f426b830d004a121c090811d003a01d421d8341065e2ae471e814f0bf625440dd881709b60c945be401b8b5a099c07a801b00d601f46bb81e31a9501f613380f5003635dc068859080df24c40a780d0804b0094133406b816a01ac08e802a80d7132c47482b505720bfc0cd8029003a03fc0908118807721cc003800d00d6001430887cd127e235401d835319fe21944358841105a214c12381710c622b946658d5080770034003806b000a18443e688d5127e1f3c38a89490f2601142ef8635052221944358841105a15bc1058d4f00de0bd417b80870c0613ec01d8abd027601f2043c56f0c221f3449f87cf19961acc09c8b6d118101be1058d4f0ade0a442ef863500de091c30184fb0076056c55e807d8f56198428b8d4c80df196c26b81070242047400e88e9033605d2035c045000e0034035886506a621ac42088530ade283c108863102ba369c09c87cd09ce138c27483ef11aa35440308d5d19a901ae2d680b505aa1c1415c8121023a395a026c48702420474201801d03422f8a017c04d005e02f202cc93f0a721d9c4a483eb10122ee434b8773169223044e2821515420c541d5807d0a610136668806f029e398421d4045808a01b2012c11d0049011600380a110e6003431a808d10ca21ac43683810c1a1b6c3e787d50f9a011c3c989490e2a1eec483893f000a20b44d4877f008a2a0c58c865d0c0613ec0ea8abd0f1e04ec0a086f70e2207dc0af85e905ee2c82022c60d0f9e1e4c3bf87d5120e26a43e6893f0f761c544a484e709d20134301863109f62af409d80450cc2072c294404d89d2139c32c813d0482075410689c4808f3184090811d1a49001e0368873000e003c50a8683098a214c416800b0efa1f3c73983ed07d60414433810b1c91004e00986ba80870fb42498a90805b392c0a540118166045c0a5400f801a2192003c06d000e0234222841d001a21b4007825d10ca21cc005801100ba0e041f6862f0c1a297449e87cf0faa0ecc2798243120e0c94026401180160034432825d108202046f28e71119e0e0401680110c5e0fb44298b4d114d004616a870500b208d2007c86d000e0234222841d0a4e003430787cf0faa1f343c987bb120e24fc432887300d608fc1c0873d1352003c197804710a638842e38b190cb2200426b82f3087213e4022806f0022010c3ff40478c1e1f3449f8291008e18bc0b986590cae03e4112406b90e600344328007011a183c3e6893f0faa241c3e7886d108201ac4648853008e18bc1f686590dc226a2035c38110e5017608587a2800f001c4394059828e2b0a003c06d000e3884006838110ca21b4433885307d615e430687d50f9a241c49f87670b86171c4048bc90ac5001e003806c808b) (ReplayFast.packedGroup 6 0x154439856f0c1a1f3c3ea87cd120e24fc4a487df10a6219c43287bd011602e402140558ade03dc439805500b901fe2b780f710e601fc02ac60d0f9e1f543e687df120e24fc02a885280ff04040104077805e2192030c0a10029016659280c2805b001469a80770039009e4bb80d28037001422881650059001e01180590036001c013854280b3006c046860f0f9e1f7c04b84870042008c00d80070a86023453f803f80f2025a019c59d112d009e046860f0f9e1f7c19680968037007c00340178016036a003c02310e6001c2b7860f0f9e1f543e687930fbe241c49f805f002e214c433808b0086006c4324017800a15bc30787cd127e1f5448380b313b21f3c3c987df00be1f5c36e872d000e214c0768867011623040218709058e029424380cb0182031c43587ed0ffe01fc01386070842024c00b812b0acd009e3b3872d010e03140978bc9004e158c32a8424804300142288e2c8037129416380ee800f21cc04a800710a610742b7860f0f9e1f543e687df120e24fc3de805901da023c4204007812a008420e80070066006c01f80610ade149c108860f0f9e1f3404383ed011f0bbc108893f11aa2c2c05b808f012102ee0058c190eae305a048c09109f102560118873012a214c02c805d888a017204ac023004218443e787d50f9a241c49f856f0fbe07f443985a910a603b443540218042008a01cc005028e00b669a8e2c8043214c010805910e5008600280f702021fb4010802d01190086002843d0202104419087ed0c1e1f3c3c980211a9a167401688a28043001408087ed005a226200dc007006600e403080950ade084400d860f0f9e1f34396893f11aa258c0478ae519aa236401086bd01ba073c38686e7017a02ec5f38c9681ef03dc01140db891a036a07bc85310e621ac2b78a0f0f9e1f543e687df120e24fc3de80ec8017085c002c06d00160012079c05b0139034e56b8015092221e2008c01102da00a2045c4f705e6034a02bc15b0e72092c02b808a81e303946168b5b13c5015602a82c7092e3752076c7df0af62b9402140eb85fe3102074c12d0039027647d811b1b9a044c04e401b80360572073c01b0289039600d89ba81c3006c09240658036369a000c00100c9037600d82a881b3006c0864073803601ca06bc01b0865034600081f2818b006c2e140c38036297a05ec01b0d3902ee00d822a8173006c5e540b78036286a059c01b100102be00d8978815b000423040ab80020542053c00101cd029600d897a814300041a4409d800202aa04dc00107590266000858a812f006c70c40958002374a049c01b03cd024600d8c02811f006c4c8408980361bba043c01b0ee5020e00d846a80fb006c238406f8036196a031c00101390186000884e80b7000404d403f800221fa01cc001113500ce00088a8804f006c152401780360a9a00ac01b0c71004e00d863a800f00044304005800221c42b78013002e0054416803307f200140138896800b006c41685430ade183c3e787df104e1e4c02f803f0f9a23543ea8907091a01f456b85011c3618f435d86bf018a0af43868887000a001c425860718ce04ec0ad8739048e04c40ec8194800b00140f54017803e005600085ab002600cc439882d000221c400d856f0c1e1f3449f87d5120e20043eb878d0f9e1f7c3c985df07f2017c728805b008603ac00a801709d200e200ac01500b715bc30787cf0fbe03cc435401590d6006c000856f0c1e1f3c3ef879300be394400a87530d7e1c343e688d5127e1f54483804304c61adc01f804110021dbc2748a830cb6214c42085bd05d203c40ca806300c201bc40b80b500b60ad45cb816f0019018e000803f10a6210403180b505da064a03ec01b0b4e127c52f406f80360fd4246837108dd01ae09f802a80c7006c246815480c30504360890b06321a4200bc56f002e221201ec0bd007703fc06f401380660fe4293882d0ade004c011802710d900d61808d93181d001e00d80070b3a1faa009c01f0002149c01983f90046004c04682cf004e226445140278036183c3e787df0f3a1e4c2ce80e90fd6263c31d81850276033401381a6802f005c01d86070069005e00d860f0f9e39443ef879d002d004e0118013006621cc00d856f0c1e1f3449f87cf007a0404416803f10a6004405a814b09ae043c32d8099005100f600d856f0c1e1f3449f87d5120e20043e787930fbe017c3b388d500b220b4429803d104e219c3df80e504c61744420805b0175017e00d85a90c7606bc2ac4059803615bc30787cd127e1f5448387cf00aa0b1c33d405580361f7c3de856f100239443df8b651875004e4398023105a1df43e7856f0f9a235449f87d5120e00cc02a88170036000421e87df0f3a00fc3c9814112160c8442980130086098c42080bb05fa071420b4055803639443ef879d07f2205c0a08af310ce005e00b8034807b0fc401e400f801e30c2029c01f10d901362768a6a808f04b40064045800216aa021c01b035500ce019806c8083006c2e5870e8027006c41382cb021625ec05a8012806700cc432403d80360f544ec87df0f3a394401f876f09da209c61886b70f7e2cec348831b0859005e1f980168077006c165897b019605ea00bc0150d6e1d143488329002d00d600d856f0c1a1f5448387cd127e276440087cf0fbe1e743b387150272))) (q (q (ReplayFast.packedGroup 5 0x23430680270f9e1f343eb80330fbe1dbc3b3878d00ed00860038011009600846f286110f9a00fc3eb878d0ece1f3c3b787df10d601de0048007052212340688ad701ca03c407784d907e202fc37381b301060e0c350404b800e01dc03d804b00420522047c0091085016e004854310850046004805b000e02744214009803e0042002c0090009022e5288004810b0c2c002407f997e001203ece2d00090126024800480f71a4c00240778c460012039c4c10009002e005809e80d3002c166406584020012031cc71000901460288004809f013c0024055846a0012025c2d10009010e1188004805f09cc002402b84ea0012010c04b00090046011802b002200bc01088731bca15bc3be80a10f9e1f3435380d7127e3794052876f1292169c00581b3000e0a444328841059a0fb40ff8b7f00e6032405f84f3081201f406a88c0804300bc0088043000a001c0108d35097a0b440cd82b30d0e04d40ab8904805f00440218007005e00b600286230d260704169802c802300140218007016a004408180fd18e23672008c005016a0042021c8730056010c02a8de500f61df4073886a80ab00bc002827500a9010e021856f0035010e2b78036807f00140278e63025a04fc00e80b5019d00ae011803f005615bc002812700f601da01fc0050056012c017c07b10ca15bc017402b8046001c015803b800a080405a80fd0023053400880f50899006e00380b5003600fa01bc007016a132c01b402b90e600ec2c28063000e02d4015803f857210dc15a89930b2e037a01dc005009614fc04288650ade00ea015c005000e0af463883e5000e02d42d780f5005617dc06f84870b7a135c1ad403b801601ec30687cf12921f7c01b888d015a0d8405380b90b52287c0d286d10d7500de00d8007016a0ad417482ff00ca00a426b803a8037001400382bd18e202bc243802a803325243ef80ba800f008c021800710da15e42ce8068800f008c0218007006e006404080b10a86023430687cf0fbe006c01f4069803201842a140378032150c011804300d221942488097006e1f8a034c00500d205fc0034069804600642a18043117621b42ce806900ba01864f4806080d3001401180190a86012c013c0270c19010e00f8018804b026c13480aa8033001c021835310e60064012806910a621042b7821101c101a60028081024e3792012c87306a60c342b780648033001c00c8de50102008c02e84491aba21942b7802f00d2009202ec1270009006620e802300ba21940038d5d10a621ac420856f141e126c03287cd01b2139c49f88d50031017600280070102012c6f24055809e1ec2021c02300fe) (ReplayFast.packedGroup 4 0x21044018057110d000600f802f060200d412a800100e2239200ec0450022003c00e4011802e00440038009004e0084040804902a6030a008c007002e00240088027004a030c243860f0f9e1e4c1fc802b091a02642ab843d16ed00ae20e81690fbe004c06687930ab2017c0c2800b0d420fdc09480868023005c0048007004e00446e480810f9e1e4c061848d090e155c1908411087a21aa00bc59d00a6005a010c01f01e5005e4368021002e00ac007c60d0faa1f34483893f0ece003a015c009000e009c04040178042183c3ea87cd120e24fc3b38017001f002443987ff10ce01340048007052221cc3ff886716fe010400740178042001c0328007004e183c3e6893f0faa241c35387cf10e621045bf85a900561efc24b80a5057a005c435843d058600e402a8043011500ae27982f700dd009e0178075010a095402480e2804321b400ec007001200ec032806b016a018c00e82b500a204b4172401180ca01ac05a8063003a10dc02340098046002401f8033000e016c047802700560c0403382548013004422a804f007e0024019802d00423794243877d08361f3c19087df00260af403f8133032100fe004803300220174030805a8013002404640338012368a016c011005a001a013c0a1004300246f280588023008402d80110012)) (q (ReplayFast.packedGroup 3 0xc007806b016a018c15c82f90115000e003800b000610f40398005001a121c03e400580120012001c007001600040018079001b000400480a30162029415e80848007001c005800900ea000c01880a90009002e03580b500c610dc15c800d033603a2000c0110a86002c0008864802300440078017803600dc43940118002004400ac00b10c9004600380b5003600bc07584cb007a00a2005c60d0f9e1f7c248801507da124400382910c1a02bc4a587cf03660e3400c4001803a004400b8169000e007c00080090b761f3c3c980810f9a1f5448387df0a86030c24b849511aa00242ac805f0016237c094808907e2) (ReplayFast.packedGroup 1 0x1b42b780230006150c00080090c1a1f3c3c987df0162001406b8013092a125c0038291102e267c03440059b46007c001c003002a005a001c0070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471392 : (runProg 6 (evenMask 217) (s2471392,get4 s2471392 0) p2471392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h96 h100 h113 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u49 := (R u113 Z2488 113)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have u50 := (R (R (R Z4095 u32 32) u96 96) u114 114)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2471392 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4021,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1202,Z2135,Z2911⟩,⟨⟨(R Z551 u44 44),Z4122,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1416,(R Z2326 u125 125),Z3302⟩,⟨(R u71 Z721 71),Z1573,Z2411,Z3510⟩,⟨Z992,(R u6 Z1912 6),(R u100 Z2690 100),Z3754⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4044,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1277,Z2185,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z596,Z4163,Z596,Z596⟩,Z1450,Z2345,Z3327⟩,⟨(R (R Z790 u72 72) u96 96),Z1693,Z2431,Z3574⟩,⟨Z1057,(R u70 Z1950 70),(R u50 Z2766 50),Z3787⟩⟩,⟨⟨⟨(R u73 Z450 73),(R (R Z4064 u32 32) u96 96),(R u73 Z450 73),(R u73 Z450 73)⟩,Z1333,Z2252,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u6 Z642 6),Z1487,Z2368,Z3380⟩,⟨(R u50 Z860 50),(R u100 Z1830 100),Z2477,Z3629⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),(R u51 Z2812 51),Z3835⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u9 9),Z4088,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,Z1378,Z2268,Z3245⟩,⟨(R u70 Z679 70),(R Z1529 u96 96),Z2387,Z3441⟩,⟨Z929,(R u100 Z1846 100),(R u51 Z2613 51),Z3712⟩,⟨(R u71 Z1146 71),Z2045,Z2862,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4028,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R (R Z1215 u72 72) u96 96),(R Z2142 u58 58),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z561,Z4129,Z561,Z561⟩,(R Z1423 u96 96),Z2330,(R Z3313 u96 96)⟩,⟨(R u71 Z729 71),Z1579,Z2415,Z3519⟩,⟨Z1000,(R u6 Z1921 6),(R (R Z2695 u114 114) u115 115),Z3759⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4048,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1293 u58 58),(R (R Z2194 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨(R u73 Z612 73),Z4167,(R u73 Z612 73),(R u73 Z612 73)⟩,Z1454,Z2353,Z3335⟩,⟨(R u1 Z800 1),(R (R Z1715 u2 2) u36 36),Z2437,Z3579⟩,⟨(R u6 Z1069 6),(R u7 Z1965 7),(R u50 Z2771 50),Z3816⟩⟩,⟨⟨⟨(R u73 Z457 73),Z4069,(R u73 Z457 73),(R u73 Z457 73)⟩,(R Z1345 u59 59),Z2256,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u6 Z650 6),Z1499,Z2374,Z3386⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u100 Z1834 100),Z2483,Z3644⟩,⟨Z1110,(R u71 Z2004 71),(R u51 Z2823 51),Z3841⟩⟩,⟨⟨⟨(R u73 Z504 73),(R (R Z4093 u32 32) u96 96),(R u73 Z504 73),(R u73 Z504 73)⟩,Z1385,Z2283,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z691 7),Z1534,Z2392,Z3469⟩,⟨Z951,(R u100 Z1850 100),(R (R u51 Z2619 51) u59 59),Z3718⟩,⟨(R u71 Z1153 71),(R Z2061 u72 72),(R Z2884 u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4032,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1229 57),(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z574,Z4137,Z574,Z574⟩,Z1428,Z2335,Z3317⟩,⟨Z739,(R Z1584 u96 96),Z2420,Z3546⟩,⟨Z1004,(R u70 Z1935 70),(R u117 Z2736 117),Z3775⟩⟩,⟨⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z4053,(R (R (R u73 Z417 73) u89 89) u105 105),(R (R (R u73 Z417 73) u89 89) u105 105)⟩,Z1309,Z2214,(R u57 Z3118 57)⟩,⟨(R u73 Z619 73),Z1468,Z2359,Z3351⟩,⟨(R Z814 u49 49),(R u51 Z1760 51),(R (R Z2460 u44 44) u64 64),Z3596⟩,⟨(R u6 Z1076 6),(R u7 Z1974 7),(R u117 Z2783 117),Z3823⟩⟩,⟨⟨⟨Z466,Z4076,Z466,Z466⟩,Z1354,(R u100 Z2260 100),(R Z3210 u122 122)⟩,⟨(R u70 Z664 70),Z1512,Z2379,Z3415⟩,⟨Z900,(R u100 Z1838 100),Z2487,Z3665⟩,⟨(R u7 Z1124 7),Z2019,(R u117 Z2835 117),Z3860⟩⟩,⟨⟨⟨(R u73 Z512 73),(R (R Z4100 u32 32) u96 96),(R u73 Z512 73),(R u73 Z512 73)⟩,Z1395,Z2301,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z700 7),Z1549,Z2396,Z3479⟩,⟨Z973,(R (R Z1875 u5 5) u53 53),(R u51 (R u50 Z2651 50) 51),Z3724⟩,⟨Z1163,(R u57 Z2076 57),Z2897,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4037,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1271,(R (R Z2168 u105 105) u122 122),Z3096⟩,⟨⟨Z578,Z4144,Z578,Z578⟩,Z1433,Z2340,Z3321⟩,⟨Z772,(R u1 Z1649 1),Z2425,Z3568⟩,⟨(R u117 Z1034 117),(R u70 Z1944 70),(R (R u117 Z2750 117) u125 125),Z3782⟩⟩,⟨⟨⟨Z437,Z4060,Z437,Z437⟩,(R (R Z1319 u89 89) u122 122),(R Z2221 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨Z633,(R (R Z1479 u89 89) u125 125),Z2363,Z3373⟩,⟨(R u50 Z852 50),(R (R (R Z1798 u67 67) u97 97) u115 115),Z2471,Z3610⟩,⟨(R u70 Z1091 70),(R u71 Z1988 71),Z2794,Z3828⟩⟩,⟨⟨⟨Z481,Z4081,Z481,Z481⟩,(R Z1373 u123 123),(R u100 Z2264 100),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u70 Z673 70),Z1517,Z2383,Z3425⟩,⟨(R u51 Z911 51),(R u100 Z1842 100),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3703⟩,⟨(R u7 Z1130 7),(R u100 Z2038 100),(R u117 Z2846 117),Z3866⟩⟩,⟨⟨⟨(R Z525 u67 67),Z4115,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1409,Z2311,Z3295⟩,⟨(R u7 Z706 7),(R Z1555 u32 32),Z2404,Z3501⟩,⟨Z981,(R u117 Z1892 117),(R u50 Z2658 50),Z3739⟩,⟨(R (R Z1187 u8 8) u32 32),Z2117,Z2907,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4022,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2138 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R Z552 u44 44),Z4123,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1417,(R (R Z2327 u105 105) u125 125),Z3304⟩,⟨(R u71 Z723 71),Z1575,Z2412,Z3512⟩,⟨Z994,(R u6 Z1915 6),Z2691,Z3756⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4045,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1283,Z2188,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4164,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1451,Z2346,Z3328⟩,⟨(R (R Z791 u72 72) u96 96),Z1698,Z2432,Z3575⟩,⟨(R u6 Z1063 6),(R u70 Z1951 70),Z2767,Z3789⟩⟩,⟨⟨⟨(R u73 Z451 73),Z4066,(R u73 Z451 73),(R u73 Z451 73)⟩,Z1334,Z2253,Z3198⟩,⟨(R u6 Z644 6),Z1488,Z2369,Z3382⟩,⟨(R u50 Z863 50),(R u100 Z1831 100),Z2480,Z3632⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),(R u51 Z2813 51),Z3837⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z4089,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1379,(R u100 Z2269 100),Z3246⟩,⟨Z682,(R Z1530 u96 96),Z2388,Z3443⟩,⟨(R (R (R Z947 u67 67) u81 81) u115 115),(R u100 Z1847 100),(R (R u51 (R Z2615 u49 49) 51) u59 59),Z3713⟩,⟨(R u71 Z1148 71),(R u100 Z2048 100),Z2863,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4029,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1220 57),(R (R Z2143 u44 44) u58 58),Z3052⟩,⟨⟨Z562,Z4130,Z562,Z562⟩,(R Z1424 u96 96),Z2331,(R Z3314 u96 96)⟩,⟨(R u71 Z730 71),(R Z1581 u96 96),Z2416,Z3522⟩,⟨Z1001,(R u6 Z1923 6),(R u117 Z2729 117),Z3760⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z4049,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,(R Z1294 u58 58),(R (R Z2195 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨(R u73 Z613 73),Z1456,Z2356,Z3337⟩,⟨(R u1 Z804 1),(R u100 Z1730 100),(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨(R u6 Z1071 6),(R u7 Z1967 7),(R Z2777 u53 53),Z3817⟩⟩,⟨⟨⟨Z459,Z4073,Z459,Z459⟩,(R Z1346 u59 59),(R u100 Z2257 100),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u6 Z651 6),Z1500,Z2376,Z3388⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R u100 Z1835 100),Z2484,Z3645⟩,⟨(R u7 Z1116 7),Z2005,(R u51 Z2824 51),Z3854⟩⟩,⟨⟨⟨Z506,(R (R Z4094 u32 32) u96 96),Z506,Z506⟩,Z1389,Z2297,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z694 7),Z1545,Z2393,Z3470⟩,⟨Z952,(R u100 Z1851 100),Z2647,Z3719⟩,⟨(R u71 Z1155 71),(R u57 Z2067 57),(R Z2885 u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4033,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1231 57),(R Z2165 u105 105),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,Z1429,Z2336,Z3318⟩,⟨Z746,(R Z1585 u96 96),Z2421,Z3563⟩,⟨(R (R Z1027 u5 5) u53 53),(R u70 Z1938 70),(R u117 (R u113 Z2738 113) 117),Z3776⟩⟩,⟨⟨⟨Z421,Z4054,Z421,Z421⟩,Z1312,(R (R Z2217 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨Z622,(R (R Z1476 u89 89) u125 125),Z2360,Z3352⟩,⟨Z845,(R u51 Z1763 51),(R (R Z2461 u44 44) u64 64),Z3598⟩,⟨(R u6 Z1077 6),(R u7 Z1976 7),(R u117 Z2787 117),Z3825⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4077 u32 32) u96 96),(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1370 u89 89) u123 123),Z2261,Z3211⟩,⟨(R u70 Z667 70),Z1513,Z2380,Z3417⟩,⟨(R u51 Z902 51),(R u100 Z1839 100),(R u50 Z2554 50),Z3670⟩,⟨(R u7 Z1126 7),Z2025,(R u117 Z2836 117),Z3861⟩⟩,⟨⟨⟨(R u73 Z513 73),(R (R Z4101 u32 32) u96 96),(R u73 Z513 73),(R u73 Z513 73)⟩,Z1403,Z2302,Z3291⟩,⟨(R u7 Z701 7),Z1550,Z2398,Z3486⟩,⟨Z975,(R (R Z1876 u5 5) u53 53),(R u51 Z2652 51),Z3733⟩,⟨Z1170,(R u57 Z2078 57),Z2902,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4038,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1272,(R Z2169 u122 122),Z3097⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,Z1434,Z2341,Z3323⟩,⟨Z778,(R u1 Z1653 1),Z2427,Z3569⟩,⟨(R u117 Z1039 117),(R u70 Z1946 70),Z2753,Z3783⟩⟩,⟨⟨⟨Z440,Z4061,Z440,Z440⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2222 u105 105) u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u6 Z635 6),(R (R Z1480 u89 89) u125 125),Z2365,Z3375⟩,⟨(R u50 Z854 50),(R u100 Z1826 100),Z2472,Z3611⟩,⟨(R u70 Z1095 70),(R u71 Z1993 71),(R Z2805 u114 114),Z3829⟩⟩,⟨⟨⟨Z484,Z4082,Z484,Z484⟩,(R (R Z1374 u89 89) u123 123),Z2265,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u70 Z674 70),Z1525,Z2384,Z3427⟩,⟨(R u51 Z913 51),(R u100 Z1843 100),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3707⟩,⟨(R u71 Z1139 71),Z2040,(R u117 Z2847 117),Z3868⟩⟩,⟨⟨⟨Z527,Z4119,Z527,Z527⟩,Z1410,Z2317,Z3296⟩,⟨(R u71 Z714 71),(R Z1558 u32 32),Z2406,Z3505⟩,⟨Z986,(R (R Z1900 u69 69) u97 97),(R u50 Z2660 50),Z3746⟩,⟨Z1190,Z2122,Z2908,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2140 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1421,(R (R Z2328 u105 105) u125 125),Z3307⟩,⟨(R u71 Z726 71),Z1576,Z2413,Z3515⟩,⟨Z997,(R u6 Z1918 6),(R u100 Z2692 100),Z3757⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4046,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1291 u58 58),(R (R Z2191 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4165,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1452,Z2348,Z3331⟩,⟨(R u1 Z795 1),(R u50 Z1701 50),Z2433,Z3577⟩,⟨(R u6 Z1065 6),Z1952,Z2768,Z3792⟩⟩,⟨⟨⟨(R u73 Z453 73),Z4067,(R u73 Z453 73),(R u73 Z453 73)⟩,Z1336,(R u100 Z2254 100),Z3199⟩,⟨(R u6 Z647 6),Z1490,Z2371,Z3384⟩,⟨(R Z866 u2 2),(R u100 Z1832 100),Z2481,Z3641⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),Z2814,Z3839⟩⟩,⟨⟨⟨(R u73 Z501 73),(R (R Z4091 u32 32) u96 96),(R u73 Z501 73),(R u73 Z501 73)⟩,Z1383,Z2272,Z3247⟩,⟨Z686,(R Z1531 u96 96),Z2389,Z3445⟩,⟨(R (R (R Z948 u67 67) u81 81) u115 115),(R u100 Z1848 100),(R (R u51 (R Z2616 u49 49) 51) u59 59),Z3715⟩,⟨(R u71 Z1150 71),(R u100 Z2049 100),(R Z2880 u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4030,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 Z1223 57),Z2154,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,(R Z1426 u96 96),Z2332,(R Z3315 u96 96)⟩,⟨(R u71 Z732 71),(R Z1582 u96 96),Z2418,Z3524⟩,⟨Z1002,(R u6 Z1924 6),(R u117 (R u113 Z2732 113) 117),Z3762⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),(R (R Z4050 u32 32) u96 96),(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,(R Z1295 u58 58),(R Z2196 u59 59),(R u57 Z3112 57)⟩,⟨Z616,Z1457,Z2357,Z3339⟩,⟨(R u1 Z806 1),(R (R (R Z1744 u66 66) u97 97) u114 114),(R (R Z2458 u44 44) u64 64),Z3591⟩,⟨(R u6 Z1073 6),(R u7 Z1968 7),(R u117 Z2781 117),Z3818⟩⟩,⟨⟨⟨Z460,Z4074,Z460,Z460⟩,(R Z1347 u59 59),(R u100 Z2258 100),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u6 Z653 6),(R Z1502 u32 32),Z2377,Z3390⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u100 Z1836 100),Z2485,Z3651⟩,⟨(R u7 Z1118 7),Z2011,(R Z2830 u53 53),Z3858⟩⟩,⟨⟨⟨Z507,(R (R Z4098 u32 32) u96 96),Z507,Z507⟩,Z1390,Z2299,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z695 7),Z1546,Z2394,Z3472⟩,⟨Z956,Z1852,(R u51 (R u50 Z2648 50) 51),Z3721⟩,⟨(R u71 Z1156 71),(R u57 Z2070 57),Z2890,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4034,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1234 57),(R (R Z2166 u105 105) u122 122),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,Z1431,Z2337,Z3319⟩,⟨Z752,(R u1 Z1644 1),Z2422,Z3564⟩,⟨(R (R Z1028 u5 5) u53 53),(R u70 Z1940 70),(R u117 (R u113 Z2739 113) 117),Z3778⟩⟩,⟨⟨⟨Z433,Z4055,Z433,Z433⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2219 u105 105) u123 123),Z3158⟩,⟨(R u73 Z625 73),(R (R Z1477 u89 89) u125 125),Z2361,Z3353⟩,⟨Z847,(R (R Z1768 u3 3) u36 36),Z2467,Z3602⟩,⟨(R u70 Z1086 70),(R u7 Z1977 7),(R u117 Z2788 117),Z3826⟩⟩,⟨⟨⟨Z474,Z4079,Z474,Z474⟩,(R (R Z1371 u89 89) u123 123),Z2262,Z3231⟩,⟨(R u70 Z668 70),Z1514,Z2381,Z3422⟩,⟨(R u51 Z905 51),(R u100 Z1840 100),(R u50 Z2560 50),Z3689⟩,⟨(R u7 Z1127 7),(R (R Z2033 u8 8) u36 36),Z2840,Z3862⟩⟩,⟨⟨⟨(R u73 Z516 73),Z4113,(R u73 Z516 73),(R u73 Z516 73)⟩,Z1404,Z2304,Z3292⟩,⟨(R u7 Z703 7),Z1552,Z2399,Z3491⟩,⟨Z978,(R u117 Z1881 117),(R u51 Z2654 51),Z3735⟩,⟨Z1176,(R u57 Z2081 57),Z2903,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4039,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1274,Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z580,Z4146,Z580,Z580⟩,Z1440,Z2342,Z3324⟩,⟨(R (R Z786 u72 72) u96 96),(R u1 Z1655 1),Z2429,Z3570⟩,⟨(R u117 Z1045 117),(R u70 Z1947 70),(R u50 Z2764 50),Z3784⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z4062,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R Z1321 u122 122),Z2250,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u6 Z638 6),Z1481,Z2366,Z3376⟩,⟨Z856,(R u100 Z1828 100),Z2473,Z3613⟩,⟨(R u70 Z1097 70),(R u71 Z1994 71),Z2806,Z3830⟩⟩,⟨⟨⟨Z493,Z4086,Z493,Z493⟩,Z1375,(R u100 Z2266 100),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u70 Z676 70),Z1526,Z2385,Z3437⟩,⟨(R u51 Z916 51),(R u100 Z1844 100),(R (R u50 Z2567 50) u58 58),Z3708⟩,⟨(R u71 Z1142 71),(R u100 Z2042 100),(R Z2857 u115 115),Z3873⟩⟩,⟨⟨⟨Z528,Z4120,Z528,Z528⟩,Z1411,(R (R Z2323 u105 105) u125 125),Z3298⟩,⟨(R u71 Z717 71),Z1571,Z2409,Z3508⟩,⟨Z989,Z1905,(R u50 Z2662 50),Z3749⟩,⟨Z1193,Z2124,Z2909,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4024,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R (R Z1214 u72 72) u96 96),(R (R Z2141 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z559,Z4128,Z559,Z559⟩,(R Z1422 u96 96),Z2329,(R Z3312 u96 96)⟩,⟨(R u71 Z727 71),Z1578,Z2414,Z3517⟩,⟨Z998,(R u6 Z1920 6),(R u100 Z2693 100),Z3758⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4047,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1292 u58 58),(R (R Z2193 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨Z610,Z4166,Z610,Z610⟩,Z1453,Z2351,Z3333⟩,⟨(R u1 Z798 1),(R u50 Z1710 50),Z2435,Z3578⟩,⟨(R u6 Z1067 6),Z1958,(R u50 Z2770 50),Z3810⟩⟩,⟨⟨⟨(R u73 Z454 73),Z4068,(R u73 Z454 73),(R u73 Z454 73)⟩,(R Z1344 u59 59),Z2255,Z3200⟩,⟨(R u6 Z648 6),Z1491,Z2372,Z3385⟩,⟨Z882,(R u100 Z1833 100),Z2482,Z3642⟩,⟨Z1105,(R u71 Z2003 71),Z2815,Z3840⟩⟩,⟨⟨⟨(R u73 Z503 73),(R (R Z4092 u32 32) u96 96),(R u73 Z503 73),(R u73 Z503 73)⟩,Z1384,Z2276,Z3257⟩,⟨(R u7 Z688 7),(R Z1533 u96 96),Z2390,Z3446⟩,⟨(R (R (R Z950 u67 67) u81 81) u115 115),(R u100 Z1849 100),(R (R u51 (R Z2618 u49 49) 51) u59 59),Z3716⟩,⟨(R u71 Z1152 71),(R u100 Z2054 100),(R Z2881 u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4031,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1225 57),Z2161,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z570,Z4132,Z570,Z570⟩,(R Z1427 u96 96),Z2333,(R Z3316 u96 96)⟩,⟨Z735,(R Z1583 u96 96),Z2419,Z3545⟩,⟨Z1003,(R u6 Z1925 6),(R u117 (R u113 Z2733 113) 117),Z3763⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),Z4052,(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,Z1307,Z2203,(R u57 Z3117 57)⟩,⟨(R u73 Z618 73),Z1462,Z2358,Z3341⟩,⟨(R u1 Z809 1),Z1746,(R Z2459 u64 64),Z3593⟩,⟨(R u6 Z1074 6),(R u7 Z1971 7),(R u117 Z2782 117),Z3820⟩⟩,⟨⟨⟨Z463,Z4075,Z463,Z463⟩,(R Z1348 u59 59),Z2259,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u70 Z661 70),(R Z1505 u32 32),Z2378,Z3413⟩,⟨Z898,(R u100 Z1837 100),Z2486,Z3663⟩,⟨(R u7 Z1120 7),Z2013,(R u117 Z2834 117),Z3859⟩⟩,⟨⟨⟨Z510,(R (R Z4099 u32 32) u96 96),Z510,Z510⟩,Z1391,Z2300,(R Z3261 u125 125)⟩,⟨(R u7 Z697 7),Z1547,Z2395,Z3477⟩,⟨Z972,Z1863,(R u51 (R u50 Z2649 50) 51),Z3722⟩,⟨Z1158,(R u57 Z2072 57),Z2896,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4035 u32 32) u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,(R (R Z2167 u105 105) u122 122),Z3095⟩,⟨⟨Z577,Z4143,Z577,Z577⟩,Z1432,Z2339,Z3320⟩,⟨(R (R Z760 u8 8) u32 32),(R u1 Z1647 1),Z2424,Z3566⟩,⟨Z1032,(R u70 Z1941 70),(R u117 (R u113 Z2745 113) 117),Z3780⟩⟩,⟨⟨⟨Z434,Z4059,Z434,Z434⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2220 u105 105) u123 123),Z3167⟩,⟨(R Z630 u69 69),(R Z1478 u125 125),Z2362,Z3372⟩,⟨(R u50 Z849 50),(R u100 Z1777 100),Z2468,Z3603⟩,⟨(R u70 Z1089 70),(R u7 Z1978 7),Z2793,Z3827⟩⟩,⟨⟨⟨Z480,Z4080,Z480,Z480⟩,(R (R Z1372 u89 89) u123 123),(R u100 Z2263 100),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u70 Z670 70),Z1516,Z2382,Z3424⟩,⟨(R u51 Z907 51),(R u100 Z1841 100),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3696⟩,⟨(R u7 Z1129 7),(R (R Z2034 u8 8) u36 36),Z2841,Z3863⟩⟩,⟨⟨⟨Z519,Z4114,Z519,Z519⟩,Z1405,Z2306,Z3293⟩,⟨(R u7 Z704 7),Z1553,Z2401,Z3500⟩,⟨Z980,(R u117 Z1886 117),(R u51 Z2656 51),Z3737⟩,⟨(R (R Z1184 u8 8) u32 32),(R Z2086 u9 9),Z2906,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4040,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1275,Z2181,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z590,Z4162,Z590,Z590⟩,Z1449,Z2343,Z3325⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1661 u49 49),Z2430,Z3572⟩,⟨(R (R Z1051 u69 69) u81 81),(R u70 Z1949 70),(R u50 Z2765 50),Z3786⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z4063,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1322,(R u100 Z2251 100),(R Z3183 u58 58)⟩,⟨(R u6 Z641 6),Z1486,Z2367,Z3378⟩,⟨(R u50 Z858 50),(R u100 Z1829 100),Z2475,Z3620⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),(R u51 Z2811 51),Z3833⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z4087,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1377,(R u100 Z2267 100),(R Z3237 u59 59)⟩,⟨(R u70 Z677 70),(R Z1528 u96 96),Z2386,Z3439⟩,⟨(R Z919 u3 3),(R u100 Z1845 100),(R u51 Z2600 51),Z3710⟩,⟨(R u71 Z1144 71),(R u100 Z2043 100),Z2859,Z3874⟩⟩,⟨⟨⟨(R Z550 u44 44),Z4121,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1415,(R (R Z2325 u105 105) u125 125),Z3301⟩,⟨(R u71 Z720 71),Z1572,Z2410,Z3509⟩,⟨Z991,(R u6 Z1909 6),Z2665,Z3750⟩,⟨Z1196,Z2126,Z2910,(R (R Z4019 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471392 ok2471392)
