import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 62129722499121) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 105563317338136) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 423386199232135190)) (node (node (lf 1302663) (lf 140754468831452) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 131955623329876) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933327044768) (lf 68725987057741)) (node (node (lf 5838725143) (lf 3211569) (lf 5838725143) (lf 5838725143)) (lf 91880723694654925561987088) (lf 128107132035269) (lf 141302345490653)) (node (node (lf 4093878293) (lf 16912523388) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 13893198023) (lf 136904835670185))) (node (node (node (lf 73733) (lf 132507057856689) (lf 73733) (lf 73733)) (node (lf 12148056227) (lf 119858042454056) (lf 12148056227) (lf 12148056227)) (lf 4362592315) (lf 123709622493385)) (node (node (lf 1204243) (lf 1157563659344281792) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 252215324504653832) (lf 3277139) (lf 252215324504653832) (lf 252215324504653832)) (lf 8855301943827363070096) (lf 113813212455107) (lf 8302034753247350751392)) (node (node (lf 2214846487) (lf 13422878792) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 101553901283135817486237712) (lf 129758144315562))) (node (node (node (lf 1122313) (lf 679987) (lf 1122313) (lf 1122313)) (node (lf 92370185240710) (lf 138550545711156) (lf 92370185240710) (lf 92370185240710)) (lf 105565935583390) (lf 52233044189211)) (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (lf 15906250925) (lf 1630279) (lf 53332690001999)) (node (node (lf 7969822190145161576584) (lf 1105925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986900) (lf 6241755211) (lf 129757942939812)) (node (node (lf 8191210140627843104918) (lf 16912539772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637226) (lf 5704933395) (lf 132507057873069))) (node (node (node (lf 1286277) (lf 141303956185305) (lf 1286277) (lf 1286277)) (node (lf 97318121808009) (lf 128655746220096) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 3244315) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 963883583311200390) (lf 122610245099727)) (node (node (lf 120409073885339) (lf 13422862408) (lf 120409073885339) (lf 120409073885339)) (lf 34088618868758) (lf 14832738501) (lf 8121032745)) (node (node (lf 123708011454623) (lf 14362484822) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 121510599237781) (lf 7584211051)))) (node (node (node (node (lf 9518817198302440767492) (lf 508967238280806448) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 14967038103)) (node (node (lf 1695903) (lf 1153060608667254972) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 123159664394326) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 7969930299079227113608) (lf 123710025179297)) (node (node (lf 10537361557) (lf 1187975) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 16040714439) (lf 59930565173291))) (node (node (node (lf 1122437) (lf 141303419314385) (lf 1122437) (lf 1122437)) (node (lf 12148121765) (lf 136350717116456) (lf 12148121765) (lf 12148121765)) (lf 4362592287) (lf 119311307448473)) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 138554169589866) (lf 7315234859) (lf 7315234859)) (lf 11953868503918561476612) (lf 139103053717709)) (node (node (lf 84122774184073) (lf 3342685) (lf 84122774184073) (lf 84122774184073)) (lf 3557187603) (lf 129206375243971) (lf 9445746396616225063072)) (node (node (lf 6375596059) (lf 14362402902) (lf 6375596059) (lf 6375596059)) (lf 1116998273120665752) (lf 132506252353743) (lf 62129722712141))) (node (node (node (lf 110512261243017) (lf 2039929) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 423388948615282762)) (node (node (lf 46732801155093) (lf 3326221) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488486564) (lf 5302198343) (lf 6510338079)) (node (node (lf 50031738724379) (lf 1187973) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 7315529805) (lf 7047012391)) (node (node (lf 53330676293663) (lf 11275477032) (lf 53330676293663) (lf 53330676293663)) (lf 104466155389082) (lf 6107586627) (lf 139104127639757))) (node (node (node (lf 918828892453732484) (lf 1153058409375531192) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 116561655005256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 53332555817045)) (node (node (lf 7822122132367603810436) (lf 3244321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226791) (lf 57729796874311) (lf 1004422578034032798)) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (lf 3825639465) (lf 1695823) (lf 62129453998121)) (node (node (lf 123708011454617) (lf 15033573472) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 990910679573102740) (lf 7584210991)))) (node (node (node (node (lf 1204359) (lf 132507192107217) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 136349643374616) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 136903762043093)) (node (node (lf 139273) (lf 141304224686305) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 138552827412566) (lf 129204361715875) (lf 129204361715875)) (lf 6644359235) (lf 139103322218715)) (node (node (lf 963857191877664902) (lf 3211591) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607919) (lf 8560262142083443753096) (lf 123709890961617)) (node (node (lf 12684894365) (lf 11275395112) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 53331750412361) (lf 495455339820105770))) (node (node (node (lf 73735) (lf 9445818464107210014928) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 109963242962996) (lf 2751782947) (lf 2751782947)) (lf 516155) (lf 136904298930329)) (node (node (lf 5570256915) (lf 3227907) (lf 5570256915) (lf 5570256915)) (lf 7315365933) (lf 117111747289283) (lf 9298167940976811344028)) (node (node (lf 101715094446217) (lf 3178861) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 129207314800843) (lf 7181459523)) (node (node (lf 12819112095) (lf 15033491552) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 132506252353737) (lf 68727060930637))) (node (node (node (lf 237585) (lf 8121024568) (lf 237585) (lf 237585)) (node (lf 2066251531580122365960) (lf 131953878499386) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533920) (lf 423388398255423514)) (node (node (lf 83418980840616371454885892) (lf 3260687) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228259887) (lf 98530627489893313900199942) (lf 6376087583)) (node (node (lf 10404224882845128286226) (lf 11275378728) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167217803412) (lf 3984911095072614334532) (lf 57181181886502)) (node (node (lf 53330676293657) (lf 12483436602) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026781) (lf 51132995624981) (lf 16175177901))) (node (node (node (lf 253959) (lf 8389492796) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 51133398294605)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 3837283095438648967176) (lf 53332555735073)) (node (node (lf 1286173) (lf 15033475168) (lf 1286173) (lf 1286173)) (lf 4362543129) (lf 5302214727) (lf 16175145161)) (node (node (lf 8265006124671624741008) (lf 16107315312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 95509714816837451367415836) (lf 990910679573102740) (lf 132507192090831)))) (node (node (node (node (lf 1597587) (lf 132507192074417) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 123709622509721)) (node (node (lf 1187977) (lf 141303956250817) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 31337759301653) (lf 3342667) (lf 31337759301653) (lf 31337759301653)) (lf 132504104607913) (lf 58829979639883) (lf 141302345441489)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 62127843418185) (lf 130307900137643))) (node (node (node (lf 1122439) (lf 9445818464106941382832) (lf 1122439) (lf 1122439)) (node (lf 3154436131) (lf 123157382692916) (lf 3154436131) (lf 3154436131)) (lf 516127) (lf 9150562459341049888920)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 13758963909) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286629) (lf 1053962173398221003) (lf 15637979301)) (node (node (lf 14966579355) (lf 16107233392) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 8855446076609772716176) (lf 13429788193594314162220))) (node (node (node (lf 9887797121271134814212) (lf 17249018041) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750325256) (lf 116561118134336) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691421881) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (lf 4058562945784431853606) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 102815008792731) (lf 12483338298) (lf 102815008792731) (lf 102815008792731)) (lf 3422871575) (lf 15906480331) (lf 8121098345)) (node (node (lf 106113677910173) (lf 13422960712) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860085) (lf 46734747664404) (lf 16980484269))) (node (node (node (lf 9961593105864873607174) (lf 141304224653533) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 117661971955796) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446959) (lf 128106595147973) (lf 53332622835744)) (node (node (lf 6241361947) (lf 16107217008) (lf 6241361947) (lf 6241361947)) (lf 8120639513) (lf 14027448523) (lf 15638012073)) (node (node (lf 6644080675) (lf 16912621692) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 51682885648454) (lf 131957436039342))))) (node (node (node (node (node (lf 286739) (lf 62129454063665) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 109961363914776) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 14967054551)) (node (node (lf 1433735) (lf 140754468831420) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 136353669906516) (lf 96218878664867) (lf 96218878664867)) (lf 9445602263833815416992) (lf 68725987057693)) (node (node (lf 84023517438318590189256710) (lf 3309873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91882494582086001678942224) (lf 114912455598217) (lf 123710025212065)) (node (node (lf 6241361941) (lf 139271) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 14966972619) (lf 1117024664621220008))) (node (node (node (lf 172037) (lf 141303419347153) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 136904298930389)) (node (node (lf 1543675923) (lf 1157563659344150720) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 138553498501216) (lf 3288703019) (lf 3288703019)) (lf 46734412128323) (lf 123709890928797)) (node (node (lf 252219172996694024) (lf 3342675) (lf 252219172996694024) (lf 252219172996694024)) (lf 434227) (lf 120410416455883) (lf 9445746397716005191840)) (node (node (lf 4228128799) (lf 14227767303) (lf 4228128799) (lf 4228128799)) (lf 864792845361676440) (lf 123709085573325) (lf 130857655943338))) (node (node (node (lf 40134926082057) (lf 6577340466) (lf 40134926082057) (lf 40134926082057)) (node (lf 95668787273862) (lf 105565599039546) (lf 95668787273862) (lf 95668787273862)) (lf 864796144299262110) (lf 51133398278219)) (node (node (lf 46732801122323) (lf 3244301) (lf 46732801122323) (lf 46732801122323)) (lf 12684992677) (lf 47833655337027) (lf 6510338135)) (node (node (lf 7969822190145161560200) (lf 1089543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252230719546621972) (lf 7315497035) (lf 15570862244)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 6107619411) (lf 16980484331))) (node (node (node (lf 1417373) (lf 141303956185273) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 131954281152576) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744825) (lf 120960977551514)) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 1646665) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 34088216215574) (lf 15906480325) (lf 7047028777)) (node (node (lf 106113677893785) (lf 14630469649) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 119311307415701) (lf 925807)))) (node (node (node (node (lf 1204357) (lf 508967238012370992) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 123155503644696) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 999917878962077846)) (node (node (lf 1695919) (lf 141304224751857) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 128657222615126) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 105181121517887267174711324)) (node (node (lf 118208171532435) (lf 3227973) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849709) (lf 8560226109437932765320) (lf 141302345490641)) (node (node (lf 12684861595) (lf 10200743943) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 16040845519) (lf 59930564976683))) (node (node (node (lf 1220741) (lf 141303419314353) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 138549740404776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 532543) (lf 136903762026649)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 136355548954736) (lf 3288703013) (lf 3288703013)) (lf 112713432342723) (lf 139103053717661)) (node (node (lf 101715094462613) (lf 3318163) (lf 101715094462613) (lf 101715094462613)) (lf 483379) (lf 129207314784459) (lf 876643)) (node (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 123709085556937) (lf 62129722712109))) (node (node (node (lf 6198790635083801870468) (lf 991336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 119859250413626) (lf 26940786663433) (lf 26940786663433)) (lf 35738222010417) (lf 423388948615282714)) (node (node (lf 46732801187861) (lf 3162383) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 5839069255) (lf 52232909938767)) (node (node (lf 32437673615379) (lf 10200743941) (lf 32437673615379) (lf 32437673615379)) (lf 103915996881045) (lf 6241755205) (lf 6644359207)) (node (node (lf 35736342732825) (lf 12080021521) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 6107586579) (lf 139104127639725))) (node (node (node (lf 253969) (lf 2072701) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 117661166649416) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 53332555817037)) (node (node (lf 7822230218758660702340) (lf 3277089) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452263) (lf 44535120437257) (lf 1843297)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 5436465227) (lf 66527500509225)) (node (node (lf 7084274890716363292816) (lf 15704342545) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 120960776315028) (lf 909419)))) (node (node (node (node (lf 1335431) (lf 132507192107185) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 119311441764505)) (node (node (lf 270353) (lf 141304224686273) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 123159932829786) (lf 129205167055019) (lf 129205167055019)) (lf 5570650179) (lf 123709890977949)) (node (node (lf 963857191810515078) (lf 3342663) (lf 963857191810515078) (lf 963857191810515078)) (lf 106114751766697) (lf 1663051) (lf 141302345474265)) (node (node (lf 14832378013) (lf 12080021511) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 62127843434569) (lf 495455339819909162))) (node (node (node (lf 188423) (lf 9445818464107210014896) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 116560312827956) (lf 3154452519) (lf 3154452519)) (lf 4228341807) (lf 136903761928345)) (node (node (lf 3025491222364862709779) (lf 3260675) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3984766962290204688420) (lf 13758931139) (lf 9298167940976811278492)) (node (node (lf 119307280490633) (lf 3244397) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 129207314768067) (lf 7181459491)) (node (node (lf 14966595743) (lf 15704342535) (lf 14966595743) (lf 14966595743)) (lf 279256166205571098) (lf 8265082710607389065360) (lf 68727060930605))) (node (node (node (lf 368657) (lf 8121024568) (lf 368657) (lf 368657)) (node (lf 3837174995301750325284) (lf 136351925076026) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666468384) (lf 122610379350219)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 113812943986883) (lf 6376054863)) (node (node (lf 10404368998033204142098) (lf 12080021509) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366241058964) (lf 14027432139) (lf 60480119423014)) (node (node (lf 87045020344130017658339344) (lf 12885426193) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311931) (lf 51132995510293) (lf 139104396091597))) (node (node (node (lf 385055) (lf 8389361724) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 131954818023496) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 68725718605909)) (node (node (lf 1677910035) (lf 3162411) (lf 1677910035) (lf 1677910035)) (lf 26941189365801) (lf 468414498119122952) (lf 53332622934096)) (node (node (lf 2214830107) (lf 15704342533) (lf 2214830107) (lf 2214830107)) (lf 8120705081) (lf 6375989323) (lf 16175145129)) (node (node (lf 1335331) (lf 16643981329) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 1761367) (lf 132507192090799)))) (node (node (node (node (lf 1597603) (lf 141303419363537) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 109962437656616) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 136903762043081)) (node (node (lf 1319057) (lf 141303956119745) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 138553095848026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 18143619751945) (lf 3211601) (lf 18143619751945) (lf 18143619751945)) (lf 7084346957107568115856) (lf 58829979607107) (lf 123709622460577)) (node (node (lf 8117414157133615939732) (lf 12885426183) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 62128917192781) (lf 131407411765419))) (node (node (node (lf 1237127) (lf 9445818463007429755056) (lf 1237127) (lf 1237127)) (node (lf 319523) (lf 128654940913716) (lf 319523) (lf 319523)) (lf 106115691405487) (lf 9150593986187843141784)) (node (node (lf 84672462880915) (lf 3211529) (lf 84672462880915) (lf 84672462880915)) (lf 15906218155) (lf 14295834821) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286613) (lf 1679437) (lf 15906414757)) (node (node (lf 12819095703) (lf 16643981319) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 5839167571) (lf 16175177963))) (node (node (node (lf 1286289) (lf 16712016089) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750308872) (lf 117660629778496) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421857) (lf 122060556427466)) (node (node (lf 117108525670547) (lf 3326229) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 927851487757353094) (lf 123710025195679)) (node (node (lf 120407194837147) (lf 12885426181) (lf 120407194837147) (lf 120407194837147)) (lf 34088618967078) (lf 14027432133) (lf 7584161865)) (node (node (lf 123705863954589) (lf 14227767313) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860077) (lf 414377900465750036) (lf 9298240007368015970476))) (node (node (node (lf 1302673) (lf 141304224653501) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 119860995244116) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 53332555767885)) (node (node (lf 5838675991) (lf 3309867) (lf 5838675991) (lf 5838675991)) (lf 62125695672361) (lf 110514274869385) (lf 53332488618016)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 14027448519) (lf 136905372803273)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 51682885648406) (lf 131407344681134))))) (node (node (node (node (node (lf 548883) (lf 508967238281003088) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 116558433779736) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557138605) (lf 14564384919)) (node (node (lf 1695879) (lf 140754468700348) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 138552693194836) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 68725718556749)) (node (node (lf 87421443301523) (lf 3277117) (lf 87421443301523) (lf 87421443301523)) (lf 91882494649641645491191824) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 6241624093) (lf 1187847) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 16040714443) (lf 1925227))) (node (node (node (lf 303109) (lf 141303419347121) (lf 303109) (lf 303109)) (node (lf 11611218085) (lf 128654135607336) (lf 11611218085) (lf 11611218085)) (lf 4362592315) (lf 123709622493337)) (node (node (lf 1812111379) (lf 1157563658807279808) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 131957099724906) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 139103322218701)) (node (node (lf 252219172996677640) (lf 3178845) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959857203) (lf 129206509478091) (lf 9445746397716005126304)) (node (node (lf 2080595991) (lf 14228185172) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764072) (lf 132505178595533) (lf 1941613))) (node (node (node (lf 79790579942186610048679940) (lf 2040023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95668720124038) (lf 109963645616186) (lf 95668720124038) (lf 95668720124038)) (lf 105565935485086) (lf 51133398278171)) (node (node (lf 29139004497941) (lf 3260685) (lf 29139004497941) (lf 29139004497941)) (lf 15906218149) (lf 4899528771) (lf 53332690001951)) (node (node (lf 1269787) (lf 1187845) (lf 1269787) (lf 1269787)) (lf 270245118056103956) (lf 5436448837) (lf 15839297700)) (node (node (lf 35736342749209) (lf 10201735192) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 5839151171) (lf 15906726093))) (node (node (node (lf 1679517) (lf 141303956054201) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 136352327729216) (lf 128105521225897) (lf 128105521225897)) (lf 106115691323553) (lf 122060489179290)) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 44535120453701) (lf 1008928926708908190)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 15906611405) (lf 66528037642313)) (node (node (lf 123705863938201) (lf 14630920282) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 121510330671253) (lf 7584211023)))) (node (node (node (node (lf 1335429) (lf 508966138500743216) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 128653061865496) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 123709622509781)) (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 131955757547606) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 711652314142883974) (lf 3342661) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751783081) (lf 8560262138234951729288) (lf 123710025113761)) (node (node (lf 14832345243) (lf 10201653272) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 8781650092566125297862) (lf 58830516477995))) (node (node (node (lf 1351813) (lf 132506789224625) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 136904298930377)) (node (node (lf 5570224147) (lf 3195139) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 9298167940976811344076)) (node (node (lf 101715631349909) (lf 3211625) (lf 101715631349909) (lf 101715631349909)) (lf 417827) (lf 120410416439491) (lf 811075)) (node (node (lf 10805829787) (lf 14630838362) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 132505178579145) (lf 68726792478797))) (node (node (node (lf 7379382255801213173892) (lf 8121024568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 123157785346106) (lf 57727649128485) (lf 57727649128485)) (lf 35737953509409) (lf 423388948615217178)) (node (node (lf 83417800140907063963435012) (lf 3211535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719403) (lf 5839052867) (lf 6376087639)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 103366442524836) (lf 7315497029) (lf 60480119652422)) (node (node (lf 53328528777241) (lf 12080783412) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026805) (lf 102157552558725185994768402) (lf 16980517101))) (node (node (node (lf 385041) (lf 68726792364093) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 119860189937736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 68725987057755)) (node (node (lf 7822230220957683957892) (lf 3178789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 468418346611163204) (lf 53332690051105)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639541) (lf 5436465223) (lf 13282196226605859799080)) (node (node (lf 8264866511433774596240) (lf 15704662122) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95507501207548606221221916) (lf 118761551593620) (lf 7449960527)))) (node (node (node (node (lf 1597575) (lf 141303419363561) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 98967321215016) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9298023808194401697964) (lf 123709622509769)) (node (node (lf 401425) (lf 141304224555201) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 121510733455565)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 58829979623499) (lf 141302345474257)) (node (node (lf 12684861589) (lf 12080701492) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 62128917192783) (lf 495454789460115498))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 117659824472116) (lf 3154452519) (lf 3154452519)) (lf 4228341791) (lf 9150593986187843240136)) (node (node (lf 10134659219) (lf 3293443) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 14295802051) (lf 9298154428528259072156)) (node (node (lf 119309428007061) (lf 3309933) (lf 119309428007061) (lf 119309428007061)) (lf 31339638579221) (lf 981897982156300482) (lf 15906709701)) (node (node (lf 10671579287) (lf 15704580202) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 8855378520966094717072) (lf 13429734148749316948012))) (node (node (node (lf 630801) (lf 17249018089) (lf 630801) (lf 630801)) (node (lf 3837138962656239321096) (lf 138550948364346) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 292768064398032928) (lf 122610379350171)) (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 118210990497987) (lf 6376054815)) (node (node (lf 10404369013426501156891) (lf 12080685108) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846777897163456660) (lf 13758980293) (lf 60479716769830)) (node (node (lf 87046200935750735069642768) (lf 12886089792) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504365) (lf 50583239802948) (lf 139104396091565))) (node (node (node (lf 647199) (lf 68726725247036) (lf 647199) (lf 647199)) (node (lf 58827026571307) (lf 136352864600136) (lf 58827026571307) (lf 58827026571307)) (lf 141300197695665) (lf 51133398294557)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622121) (lf 468418346611163144) (lf 53332622934048)) (node (node (lf 1946378261) (lf 15704563818) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 6375989319) (lf 16712016073)) (node (node (lf 2617548835) (lf 16644186232) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 52232641470535) (lf 131957436268750)))) (node (node (node (node (lf 873787397950718084) (lf 132507191877809) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342749859) (lf 116559507521576) (lf 11342749859) (lf 11342749859)) (lf 9298023808193998979228) (lf 119311441666201)) (node (node (lf 1450129) (lf 141303419248833) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 128657893703776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 111063963566275) (lf 139103053766813)) (node (node (lf 31337759285257) (lf 3293521) (lf 31337759285257) (lf 31337759285257)) (lf 8855234388183685070992) (lf 12175256455500821782594) (lf 141302345375905)) (node (node (lf 1302559) (lf 12886007872) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 62128917192777) (lf 130857723322570))) (node (node (node (lf 1368199) (lf 811091) (lf 1368199) (lf 1368199)) (node (lf 385063) (lf 131953475846196) (lf 385063) (lf 385063)) (lf 106115691405471) (lf 9150593986187708924056)) (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (lf 11879686309) (lf 14295867589) (lf 6510338139)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339638464533) (lf 5436448843) (lf 15839592644)) (node (node (lf 14966579351) (lf 16644104312) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 6107603027) (lf 139104396091627))) (node (node (node (lf 1417361) (lf 16712016057) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 119859653066816) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744829) (lf 999920078253801626)) (node (node (lf 117110136283283) (lf 3277079) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 963880284776317062) (lf 123710025162959)) (node (node (lf 102814874558611) (lf 12885991488) (lf 102814874558611) (lf 102814874558611)) (lf 34088618967062) (lf 14832771277) (lf 7584161833)) (node (node (lf 106113677910169) (lf 14228267092) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 50583239688212) (lf 1957999))) (node (node (node (lf 1433745) (lf 141304224522429) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 123159530176596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 68725987057749)) (node (node (lf 2080563219) (lf 3326251) (lf 2080563219) (lf 2080563219)) (lf 62126769446957) (lf 114912455614601) (lf 123710025212121)) (node (node (lf 4093911069) (lf 16644087928) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 14966989007) (lf 136905372803241)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 47834259308566) (lf 1974385))))) (node (node (node (node (node (lf 548899) (lf 508967238281003056) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 14967038151)) (node (node (lf 1433759) (lf 139104060407996) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 119861129461846) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 8560262142083443769540) (lf 141302345490649)) (node (node (lf 10805813403) (lf 1105937) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 14966972615) (lf 59930565173323))) (node (node (node (lf 565253) (lf 132507057660081) (lf 565253) (lf 565253)) (node (lf 12148088997) (lf 131952670539816) (lf 12148088997) (lf 12148088997)) (lf 4362592303) (lf 136903762026697)) (node (node (lf 3422724115) (lf 1157561459784024256) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 136355146301546) (lf 4094009387) (lf 4094009387)) (lf 11953832472922519257092) (lf 139103322218653)) (node (node (lf 88520954929301) (lf 3277149) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 120410282221763) (lf 9445746397715736690848)) (node (node (lf 4228112411) (lf 14362001415) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 123709085573321) (lf 68727060930667))) (node (node (node (lf 79791760533807327459983364) (lf 2031830) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (lf 105015844126878) (lf 50033349713947)) (node (node (lf 46731190542357) (lf 3293453) (lf 46731190542357) (lf 46731190542357)) (lf 15906349229) (lf 47834058006599) (lf 6510338127)) (node (node (lf 32437673631771) (lf 1089553) (lf 32437673631771) (lf 32437673631771)) (lf 270246767524872212) (lf 6241787981) (lf 7047241767)) (node (node (lf 53328528793625) (lf 11274616849) (lf 53328528793625) (lf 53328528793625)) (lf 103366643761306) (lf 5839151123) (lf 15906726061))) (node (node (node (lf 1679533) (lf 136904835801273) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 3211553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452267) (lf 57729259987013) (lf 1008928926440472734)) (node (node (lf 120409073901723) (lf 14362001413) (lf 120409073901723) (lf 120409073901723)) (lf 4362543157) (lf 8707854109071898132676) (lf 66528037642281)) (node (node (lf 123708011454621) (lf 15033171985) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 120960776315076) (lf 7584210991)))) (node (node (node (node (lf 1597573) (lf 141303419363565) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 119311441764553)) (node (node (lf 1187857) (lf 141304224751809) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 136353804124246) (lf 102816082649251) (lf 102816082649251)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 963853893275631750) (lf 3162439) (lf 963853893275631750) (lf 963853893275631750)) (lf 132503030849705) (lf 8560262142083443769480) (lf 141302345490593)) (node (node (lf 10805813397) (lf 11274616839) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 1712209) (lf 495455339820105802))) (node (node (node (lf 1613957) (lf 141303419117745) (lf 1613957) (lf 1613957)) (node (lf 2751782947) (lf 105565196386356) (lf 2751782947) (lf 2751782947)) (lf 4362592287) (lf 123709622395033)) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (lf 13490495683) (lf 8265136760400524181660)) (node (node (lf 119307817394325) (lf 3228009) (lf 119307817394325) (lf 119307817394325)) (lf 417811) (lf 129206509461699) (lf 811043)) (node (node (lf 10805829783) (lf 15033171975) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 132506252353741) (lf 68726792478765))) (node (node (node (lf 7379454313395251101828) (lf 991288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 128655343566906) (lf 57728185999397) (lf 57728185999397)) (lf 292768064666533936) (lf 414381199000682522)) (node (node (lf 83418980732527781374738436) (lf 3244303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719399) (lf 5839118407) (lf 6376087631)) (node (node (lf 50031738707987) (lf 11274616837) (lf 50031738707987) (lf 50031738707987)) (lf 103366442524820) (lf 7315628109) (lf 60480119652390)) (node (node (lf 53330676293661) (lf 12482723857) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026797) (lf 1744981) (lf 16175177933))) (node (node (node (lf 647185) (lf 8389492828) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 123158724870216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 53332555816989)) (node (node (lf 7822230220957885309060) (lf 3227941) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8781505959783715651750) (lf 360328107062231048) (lf 53332689952801)) (node (node (lf 981886983952629915) (lf 15033171973) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362543145) (lf 6376005711) (lf 16712081641)) (node (node (lf 8265006124671624773776) (lf 16107044881) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714830349899919622172) (lf 120960574849172) (lf 909391)))) (node (node (node (node (lf 1335443) (lf 132507192074449) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 102265856147496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 9298023808194401697948) (lf 136904298930391)) (node (node (lf 663569) (lf 141303956250849) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 131956025983066) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 18143619768341) (lf 3260747) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 58829174300739) (lf 123709890896033)) (node (node (lf 14832345237) (lf 12482723847) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 53331750395977) (lf 131407546245291))) (node (node (node (lf 581639) (lf 9445818464107209818288) (lf 581639) (lf 581639)) (node (lf 335911) (lf 119858847760436) (lf 335911) (lf 335911)) (lf 516143) (lf 8265118743802991411352)) (node (node (lf 10403094675) (lf 3326211) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 117111747322053) (lf 9298167940976408625308)) (node (node (lf 101715631349897) (lf 3342701) (lf 101715631349897) (lf 101715631349897)) (lf 33538661834773) (lf 1053955576194228418) (lf 15906709669)) (node (node (lf 12819095707) (lf 16107044871) (lf 12819095707) (lf 12819095707)) (lf 279255615845777434) (lf 8855446076609906966672) (lf 13429788191944845393964))) (node (node (node (lf 630813) (lf 17249018073) (lf 630813) (lf 630813)) (node (lf 3837174991453258285064) (lf 109964048269376) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292766964886405152) (lf 121510733373595)) (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 87421711769747) (lf 12482723845) (lf 87421711769747) (lf 87421711769747)) (lf 3825524759) (lf 14832738507) (lf 1908841)) (node (node (lf 87046201075363972919820304) (lf 13422362641) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064504349) (lf 50583239802900) (lf 16980484301))) (node (node (node (lf 647215) (lf 68726725247036) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 138551887888456) (lf 58827831877675) (lf 58827831877675)) (lf 141300197630113) (lf 68725718605901)) (node (node (lf 2080579607) (lf 3244331) (lf 2080579607) (lf 2080579607)) (lf 62125695688745) (lf 468418346611146760) (lf 436900847076114464)) (node (node (lf 4093878299) (lf 16107044869) (lf 4093878299) (lf 4093878299)) (lf 8120639529) (lf 4058707078566841499718) (lf 16712016041)) (node (node (lf 2885984291) (lf 16912449553) (lf 2885984291) (lf 2885984291)) (lf 106115557187741) (lf 47834326425623) (lf 131957436268718)))) (node (node (node (node (lf 1089541) (lf 141303419347177) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 117659019165736) (lf 11611185315) (lf 11611185315)) (lf 1564735) (lf 136903762043033)) (node (node (lf 1712273) (lf 1157563659344281824) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 131956428636256) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1613893) (lf 123709890928845)) (node (node (lf 252219172996694036) (lf 3342673) (lf 252219172996694036) (lf 252219172996694036)) (lf 8855301943827497320592) (lf 12175328513094859710530) (lf 9445746397716005191888)) (node (node (lf 2214846491) (lf 13422362631) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 101553310987325458780586000) (lf 130857723322538))) (node (node (node (lf 1630343) (lf 811059) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 136351522422836) (lf 96218610196643) (lf 96218610196643)) (lf 105565935583406) (lf 1794139)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (lf 12685025453) (lf 7822338331541218279556) (lf 53332690034719)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524986916) (lf 5167996997) (lf 15839592612)) (node (node (lf 14966841503) (lf 16912449543) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 5704933443) (lf 132507057873101))) (node (node (node (lf 1679505) (lf 16711884985) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 123158187999296) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 122060556427418)) (node (node (lf 99516339658901) (lf 3162395) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 963883583378350214) (lf 123710025162911)) (node (node (lf 120407060603027) (lf 13422362629) (lf 120407060603027) (lf 120407060603027)) (lf 30789681332246) (lf 15906513101) (lf 8121032777)) (node (node (lf 123705863954585) (lf 14362001425) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 121510599237829) (lf 7584211051))) (node (node (node (lf 1695889) (lf 139104127525053) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 53332555767837)) (node (node (lf 5838659603) (lf 3178801) (lf 5838659603) (lf 5838659603)) (lf 62126769446953) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 6241394717) (lf 16912449541) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 16040730831) (lf 132506789159081)) (node (node (lf 6644097059) (lf 102264782405656) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 51682885550102) (lf 62129722695761))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c4e28c5993aa315e0e886f498ab03241a14c53846e1d3a628c59d0de5313e42289f4989b1f0c3ce4c4b8f7a1fea624c09d01360d941b98b1d13a9311e37e805f00b61adc36b86b48dfb01fc03d86fd0dcd31161e189d098872afc4ea4c3f86da213a61bc237139130d62dd8bd68dfb1bf44ee89e1186e27d461a8667187e31065c689c4987f026c04c813b187b02f46134c3793ba026461a809b186e05044e289e10b761ae460e4c39879621ca61bc9e113ba1ae43338365186e273461c89c507420e7c4e489d5064630ee11b8bfa987330dc5ec89cc986f16ec1cc8c1d138930d64ee86b901e22784619c5bb0bf530c63b58850985f0bfc4034c2d8b761752615c67d10dd30a636186f2984f16ec2eb4c2380be016c6114c258d222212611c5e10d5d0e2e4fa89d50716213a610c5370cc9307e42289e0983b03ec2fd4c1b8fd61d3260cc5bb0cfa175a60bc09d013601f403d844709013056195835c9827107c218847f07f22742608c7571095303e3f5874e981b17144554c0b8d72196a604c0fb180f10841ae4c0593aa300e1c488509803224444449858cce221a4a2c5bf0b822b5a047c985128a023c06080c715ad2ffe195884297fb1304285863697f710ac1ad4bf986ca213a5fbc1cb018a047a456c93f11592336466807891fb03ec2fe48b991fa147445c891897eb03ec1af4bf38b3a20125f8c32306b92fbe3ca87910a8614725f6c39704e12fae1b2885097d303141a04be781922d325f2c84b13e92f8e42889f497c30f342284bdf86fe0c941e6833e97bb22fc02c4bdb8c3618cc4f089c517b316ec56ec0c90bad22ae4558adc97af132c2fc4bd587c621ca5e9c0c90681245613b827b0c9619240a4814f0a36145456b4417927a245220ac41700c610525a0c89317a22cc43e98b4097a3221444186ab16dd2dc62d78b70966310345984bcf8abe156c39e4bc997922f3635287d711012f265a28bc89797079c35387229793220444186a716612f1e5808534978b158425f4bbb8136027c4f089e90c2e1c9a5dbcbb70fae1f645dd4bc38eae2f060168bbf805e1d0a5decbb70faa1f4c5ddcae900d22ee62068884976f2204441840b15d12ed61c0804302492ece0d781bb08fd2ba634e8ae8976316142bc8838975f18bc3934bad88120d3a5d5c6dd0e3d2d9e0c9856516cd2ea61bf884e974f20ec5d2c2e110612e8e3d2873c970b1aec37a4b6d897617c259fc2c300d12c464bd8b3f16220d945c28b6d12a60da43bb894e96db21144b38b8b16da252a5c2c3651716252c42288691746259a588cb3f06ca25ec5c5894b01e2250401280231622215442b832306d20d9c4a7895b1136223c44c896f12fe25dc1a283cb07b2255c5c2895f009205042348477078209c4137820905c60912588c97b1716252c4a9884510ae2c444b34b438f4a202259fc97b16862cfc4a94b1187322c425a1cb431716252c1cc8b6d97462c465888b6c974718ac5b64b11928a007c0718b11069e0b0c1a84ba1844e2e7e3b9873e973b1f545cdc40f11052e663958759172f132c3a64b95870a213a5c9c2270ee61eec39f4b9187a60ec259dc38f16752e06013802317012e3e1f9834c97172e2c4bd8b8d86f2213a469c0791172234a5c5c0fb16852e261ec83b0970f170c35d864a970b009c010859d0eb613da5c1c49709b52e0633e85dc96ff0ffc4434b7d82d20f225bdc3f911092de63e7806896ef1eec41a4b7589761cf25b9c7d310752dc63e7883a96df1f4c5b34b6d96a6258a5b5c2e901192da62ed896296cf1f540344b658fd61d525b1c4b70bcd2d8647f88df927a237a5afc1bf08892d76204888496b70c642404b5987fe0f0a5abc4bd0bde2d561a5874496a7009c0118b4c96a3089c3bc873e969f12f40344b4d8b7617625a5c3d310e52d2637085310cc92d1e36b865e968b1f640344b43908a259a5a0c6a911012c7e0138023163d2cfe012802306460d0a59ec76110a12cee18c848296730e3c1a64b378a66199259ac39d16670c641374b31881601a2597c4bb0d42179a596c22706992cae3368872965313243a64b2789761442592c7c311052c8e3e688809643224444046cb8b861b2c26785f8963f16f42ec4b1d8812120a58dc409110523e649c88f896330c941ec833e962f1cb458ac5c510852c4e191836906852c462f585ed069e0664587c56100d12c363d887b300b12c2e20280689603155c5804b0986460d04228811706b92c1e166827c960b1d0c39f85630fa201a2581c7430e7e158c25f4b018ab2220257fc10101fe2bea57eca0b019228e257dc23b047a2b2e565800895f30efc3324af7817a175a57ac1bf0cbd2bce0b4865e95e303ec1ae4aef846e0d6a576c37310992bae3a2873d0eee08aa574c69b00d12b9e2018ad295cb1e7c3d182c70ab201a2571c52b00d123364668ae180b222be45788c095bf1f7c3a74add9152002256dc5330f412b661bf884c95af002402c88a9127a22fa56ac2bb07812b4e3e587c900d12b461f983c2959f0f8c4384acd89a614b424e4acb80f222b449f88cc9593233403c4ac789321e72562c75910992b0e10d835095832afc55e8a62957f0dcc4274abd8eb2212a55dc4bb1573089c3a14ab78eb228f2559cab315612ad63ac8a8095672acc1bb8373044e2862559c365069a2ac61b68373145d) (q (ReplayFast.packedGroup 6 0x15b42fc4ccd80ca019c2094ccb8b3a1f7c3ad8cc98f4e2012663c351069a06540744cc58e56210a5dfca4f07a62982581cbbf1605330e1b7832b08420d6a65cc21d0e7d2dae01e8b6a995300ac01785ec990f220441d8199057e104a637c6110bd5232e49e88ca98db126429b4c5b9532189c5364c59805606545b74c4d805600bc2f74b3b864a0cfa047cb3b163a181404786970d2227a433389dd0b761b0c2fc8c871897127c2ea4bdb8282050c05a811296772c7404786050d2e2774333869113d22cec62589cd17b632e44ec4c4b963a023c302869713ba1a444f486c30cce16ec04d80990bae17ec37a8c5b017a045c078813913892cee302808f0d2e27744458b1d0d2227a462586c30ef630d44ec408f995227c4302808f0d1a27a44fc8b1d0cce2cec31589c5189a219c43086c318de3162626c9f90d8631b444c8c58967732a44f886670c0a2c74047868d13d21dbc2f98c4d13b2132c4fc809f013a026c04c86c318d620ec44c89d50e7a17942ff86f501e2074459d4c4d8ef63132406c2ff101933063ab875b189a2762643c09f013213042658c869953199c58e89f9011e181434689e90fc632a465d87570eea1ddc4ec89c9197f132c65ec2370ea532ee5d1886e811f27e458e86fd013e026c02d805f0cce277435b85bb19761c9c318862d138a27642658cbd13e21d6c3f1874d0e5a1cbc2ea85d710de12943d9808e997b027c04e807d00fe1dbc41d88390f761fea65dcb1d0b76199c2ea886f093e1e9442a873c964f189c5934cb993e2310e3618c50963b278462789e1163a213c62186fd013e026c02d805f18e60de435b89c50c321c9a63ac72b0fd6314a621cabd13e231d444e8c4298eb016c02f8c750d6d2c7655e89f1109e027404d836506e60db44ea89cd11262c72611c75f13b2183c6114cb7844e1d1265ac22704cd32ce1cd8478996302e41e14caf8fbe27b2646c1d10df5318e44a8c4313e9313604f8099131201fc2878511095a1382625c09f013a01f403f8c63189620ea622c4cb183d30de3f589ec9827027404d8c12980b227444b89d506e627d259dc13b138918163028b3b00b6017c35a8c05108a27d46118c731099308e3ab875f18452c9e3ba8b26980b1bf404f86050136016c02f8b3b0d661c9c35a8c0513aa227444d89f113ea212c3ab876518472c9c4ec4c0593c2279436685c3167627e4333864b028a11246224b3b984630dc4fa8b3b189a27c4631877311261d5c60289c8989b2cec61b89f5189a22546214c4d991a2764611860513ca016c02f866713d21abc59387571899323661b8c7f98ba27d259dcc3713ea308c30286fd013e026c02d805f0e4e1abc64689f116762c9c63f4cab8fc22012593c09f01322c9a646c09f013a323259dc757167531363f18c4c96772cec4294ca5898217e2626c09f01321af462889d909761424260874d107a1cac32489ed0a26313261bcc23194a27b465189f10c0a1bf404f809b0132016c02f884513c21f843958cab0e4e27a43578ca9186e14444ec8cad8eb62e5a61bc7570eee30dc3a74cab908a278465189f100b6017c43c8855111a1cf44f486af1953127c25d89d90eb6132c2ce84ec994b01f402e894900fe017c3e1879f0f3a14d400d8499052e1cf457583ff10aa220a611cc2300fa01fc3fc4c238c0a1bf404f809b00b6017c3e68ca313ea329461186ae994f1dc45ba4ca591221c9a651c7cd013e02744458ca18ede20ea611c84b0eae1d7c39e84bb13b12eee1c188528c0b1bf402d805f0c0a1bac3898c2313c22eec30686150c3227d435a89c5194201f403f87f906f2027c04e87cd18fa20ea650c9f513b232843ab876518c627c2650c9c513ea0de44284c23984627d43028631138a279464fc5c30d9a307264ec09d01360e4c58e4c9b8ee220ea64cc83f06b5325e1ae8aff06b5233e4678078992b03ec26585fc98931d7c4254c238c0a016c02f884f18461ad431283791389308e3898b3b86da31244e6460593ca026c04c805b00be27a435786b31846181459d813906ca18ac4fa861313c218a44ec86670b861aec2fc885309d21bca59dc9e9167627d4313861113b22784648c5c30d762f5a59dc9c50bbe27a433386bd1922183c4ec8b95139a027404d8c510dea27c40e889d5112610242418b3b06ca30c44e44c9398ba27c2648c9e90d7a21244f0863b0b86027c04c85f909823044285460580f626240788c910c0a0442648c6bd0c262784647c5c30bf532363e6883699172ac44284c898f4e21ba610c01902d23082643c50913b1321604d8099073218ac6384c838f4a1cfa640c3d910e531de55f89f48dfb31dc37e807f00f61b9c34686e898ff31744ec4c7d8eae2132636c09f013a31b263dc83f0e9d31de63b8c4e98f31fe43ce4c4580fa01ec4ea844510e60f2c1e98c4498ef1bf463ac84f18e7026c04c836506da0de44e689c50c2631c6071814298df027404d8c39090531b641d8c6b8f4a21ba634c7df18cb1cac3a64c6186460cfa62fc0dd06a5311e1d280e307511bf662386fd18be27c46308c6518cf1d5c4258c4e98cb1ef404f809d013220ec445889313ea2754425884f0ec20d941bf89c9139a089c1384c63813e027441c887910693186627884b0eae027c04e807f00fa1f343fd883498bf1bf455e8c4e98bb1d944254c5b8732) (ReplayFast.packedGroup 6 0x211453c839d134a277421d843d011a15a44ed89631346119c42b846910aa338c5198323162e325c1b58a0517b60124534875b0b3a32c2682c1e3090533e62c5857d107133de419857f1075339660e8a0499c301242874cb1900a1e9439e873f093e087427b8245008209ba45fc323108a18cc53c8a0504c30dac578411d84c229a408e875713ba25943ad875f15022a0c18c839d113211ec1fb83f500d22de45e7883a88eb058432f446f8092050a130c11d0eae27744b2826108de0fcc1fb83f5146601a423a8a83156a0c642d68ce488eb0e744228a790eae276c4b189a30972349c682886888df098408e875713ba25942378a83156a0c6423f8cf719f111be1ce8ce108f5098668d8475023a1d5c1ce8899113629f44228cb119c629e4186846f14661b0c3fc87f70afe162445f850f04c20f043cb873e917f0c8c3198a0506d603ec2ff874906bd11d623a88bf14d204743ab89dd12ca1d6c3af8a8115060c64419839d16f20fdc23d48bf917e34ac18c8d229a5722fc1fa89dd12ca0fdc0348475023a1d5c69b8d2387ea27744b283f700d20fcc5198475023a1d5c4ed896313462ad4541839d108a12e4693886914f234163a18a050c5a083c6918a7c917f11d445f8ce1863204743ab89dd156a2a0c1ce8d2710d218b469648bf9aca11d6682846f06322a0423a831305e234ac08e875713b6258c55a875b150629a4447889b108a338c5428a7d14f228cc1918b1719c229fc3d3872b198a322469f88090f1e170c34088bf0b2a105c28e4ce1934a27744b28d5900d233843d28d5c9acf1e643314ce18e7a1cfc257821d19c200726b1c6cd14f53586112873e9a0b341468dca8317f23582682c11d11322a046b38cb1911e2a1408e875713ba259468d839d023a1d5c42289a51962215c6824d2b9ac60c646954d69830e11f26b3c75b14d1358e08e8d630fba1d5c6b383f713ba25941fa80691a6e34aa6b3cd631acb11ec1ce8bf91505358e3f18a8111322a0c5fc87e3150222645418d6199c630fc5194d5f8fd629fa6aec86f0cda29ec0b083c29ab712bc24e4d598f8a1e742aa873c9aaf06341e14d5583720f0a6a9c5af0e492d9e4418b67110935463df87c100d1353e56988829a9b0a341e048cb919601e26a5c5250f3933e623d839b19f1352615d829899d3132c6744d478ac21d12632c4cb18c9351627a84f7090e12a26a1c6831a830fac4394d3f90e221bc1f583e90d020162062c0c507d60d0269ec183068134ee32d8a7a9a7316242c0879c918f016449588c69a6b1b342e185f899df065c390411d823a33ba67dc7a710e111de3368a7a823b11dc4ee8965073a211408e87771a6a2a0418c847b07960fcc1fb83f5146601a418c8d370fba0c8c53c839d14d2132c3a98ce9045a0d5c67d4d379066157c41c4d35908a29e41ce811d0fc61ddc434847714d2132c5868a7d0c62281407d8ce8961b16745f987a50e7a127c27648c18366120208ec84514f20e7423b8a69048e276c4b189a31132223c44d8a81150a29f42ce86c31a6a201437987a50d0621b45868ce30eee1cfc39e88c11466083c24f893f06460d1427b88bb067e04740224d35913234ae3f18a809a1b0c8c07d836b06bd342e0f3847e915b22b40044cf99a1611fa23bc477073a2fac54148af860201644578900921724ec48542d185a20b3c1ad447799f211dc3bc8ce3146634ac502836b1a6a0bc418c8313150234344288a829a1b28144ed8963134627744b288690c5a29f43f18d2d07ee01a469188070972083c6864d3599c628cc6958a0506d61de423b89dd12ca11ec24083f707ea01a425c8851150621a4316873d0e8633d40f687c5043a0f2404382989a6702f41a04d3190823072697c7e3100d34b6685847c9a5711dc6938cee9a530fe44414d278f02343e319886888ef11dc6774d07816e06240764d03809204e223bcd0319f2276c4b189a310aa226444d8857150229f43f18ce3146634141788477100e34843d28a050e7e083c6914d0599c628cc191889b13ba34145028d0706d6343a682cce3134a2594024813f1a4209c40c78471043a03b400c8d049a4b082c1e04d2386d603ec361832306860d7c1ae85ff162e02fc21c84cf15f53416682801c9a43012431981409a3f19b44374d1d81f6281268bc22d04d1340e67c85f3134a340c3bc89a513ba259468b8a851962346e1e583f707ea01a425c873d0f4a21c268cc3cb10e1345e1fc8cb188f232c40d781129a2b0adc1e04d0388de32c468181129a2708ec397874e9a1f27744b283cb07f20fdc1fa833f150a01a410784b91a1d344625c87409a1f21c4686c7a50e81342e67a83c29a130a541e04d07878633d423c4d05816e0f0a681c1b5078534061b6884c99ff12bc39e4cfd85e208b41374cfb867e083c1344cf999de211453c4cf78b62079c6724cf5835a061c0f64cf3830e0f0a678c667191133a6674874c99df212c5414ced8a5e1272675c5c314f533a641e85fc99cf22742d8883899cb2de441d4ce3844e2e3a670c15d0785337e25c873c95cb0f241e0818b15c92de63e88b78921f24f44874cdd865610c41d84cdb8d2e2214220c65f0cb60b1c0c58b0100d110fe2208087087d336641f874c99af288c54f8a4d05fe10942274cd585ce0a62669c6ab0d5201a2668c6a50d4e01a2667c6c10df2))) (q (ReplayFast.packedGroup 6 0x333c6e7ca3d1b8b1d9c4254ccf92aa27345a048e99b9e37b46d18deb1bba37146d283250b9e25ec4dd88e9084a0dec1e68cb106820ec41d78b3b089e05240a781f704260bd406788d5119222ac398827e91d320f45328de10e621ccc53289f3137627d44be897b064a17ec2188b4115560da460e810101fe0d6c458823311d2233c2ca8ccf0de605fc0e94def896a12726f5cdeb1bdb36a45144deb864a210c2e18dc49bd30bdc4054de7948237965578da51455378e21a8433119937864be89f51ba62a9a6efca231bbb36945504ddb822e1bd26ecc0cf116623626ebc14f15ad375604b80930df1374e6dc86ab0d5237465698b311105373e5478da5143d37364f280150022004c4914dcb8bf236de6db86f29b932a3c50f8da51469371e5108dc59b4a2a626e1c4a71b8300244864db78922175c2ea80c309ca15146db4dbf864a210a6dec8b111c136ee0d080ab02e605426dcc881110a10345694db58cd2170c42185d5184e192424580c30a7e36d46dbc4a712121cbc4554db58bf236ce27286f29b63074c6d7c8b711d536b64278dab9b560e241bf8a149b5728641c18a2e9b53213c6d3c37706da28526d2c383109d368e6d08a930d9a2a226d0c6bd0d862a1a6cfc32b06b53676550866d1531366e2be85870a1d366614a8ae49b2f166c2ca88cc9b2b0394203834e9b2703ec2ff4d9186f20ddc4fd4d8f8bca12643314d8d836607b26c5cb7900d212f43a24d8985ce0bac1064d879aa21e724d2c08b0b061e8c4d282969b0b161c2c1849c9b07283c6658a029b0306f40884d7f83a21bda6bec58709c1303e3958c0e9af72a743368a949af31f7c3c74d77837205aa6bac07f00f61b9a6b9c431075d35c62c587f91adf021c3734d6d805a00ac1a84d6b902a207c3ce4d65837a044a027c099009d35761b7837113f5338e4be89f500d1270607085ea932326444e0886e979317b40cb85e6938321c41ec8a390cda28da4dec31d058226e615a879e936b17dc1af49b18e8a2676104899c935b1d9c4264991932221ba4d4c42106de113a4d2c79d05761e8a4d0c1d1070e115a4cec2b704552666195842106de2bba4cacac7097a14d43ce4991949a19b45254979912a2f2200ec979003926364b48994931325944c8498792ba26324c0c981131125264b88986928325f44a0493f92ea24fa49ec961127924ee4aa893a9273253449c492f92a224ba495c9591255248e4b6892292432524490491d928e247201cc0290071241e00f8906811b0b6c671404f8052013a025c02900950136014804c808f0244023404581220112023c031008d01160188044802b0054046401380260232008c011011900764dc801c932b26a400e4991934a00724c6c99d003926264e0801c930f26c400e4941937a007249fc9b5003924f64d0801c9277265400e4939931a0072497c991003924ae4cc801c924726b400e49219312007248ec9870039020e041801c8103020400e403f807e007201ec03d003900e601c801c920f250400e4085810a007201dc03b0039016648380588013241c00448db920e236a45ac92b1169245e495891c80f324e403c48b7927222da459c939116523d649c8916916324ec45848f3927624ba477c93b11dd235e49d88d6917b24ec45e48d1927e23d2464c93d11e5173649085cc918b248c2e6407991a201e202cc8c900b1230e4618058916f231402c4009916e002245ac8b5001122ce4598008916322c40044d3f8b763072584c36b16112bfe0198afe95f700d457d4d3b909e2a82696c38510a12ef64498bbc915300944544bf786fa2fda5ccc7df17312d963958b649a4f0e846934d21874234825e5c8951795040e0198102860b02541824303812a0c0a0e9c09303a5075e04981d683ab024c0ea40cf8046033a068c02301a10c0604a8300842f009410b4215804a0852268c03709a1129e01384a68953009c254459f812e167a023c021008d011601080448b43025c2d040cd80460332695c88f1a51348e1c98b8e99c702746914c9d871e338a5e2c88f19392e0e01f8b82960f00bc5e244e1807e138226ec03f09b9137e01f84de89b700fc26d404f8072013a2dcc09f0b7116ce04f85b28b6f027c2db45b5813e16d2073c02b01cd03ae01580ea81d300ac07440ed805603b218ec09d06390c6e04e831a8643027419041eb813607aa0f8c09b03e1012e01c804a809b00e402642a385462c1a0f6c09b03d9043601d810c822300ec088410f8076043a121c03d0485044e01d8112897f00bc25f40ef805603ba18fc09d063d07be04d81ee848300f41204245807a0912115c02d045533d604d8cf49a0f00ac6834c6d8aaa31b2454c72d0e5e002410a88a9127a23b2691c2b5063d346e3e2873e996307441be845096cf066435b806708392c5e4498b16961b01240a0411d823a346a45fc5310cb5047608e89a513ba10ec21e808d12ca0e7445f831911321df45d88cf710d21e9467c8b17150a2c3453e86310c5a01341378271040e091258bc3f916ce120a586c86f0cce19b469d48bf917e29f444d811d108a29e41ce89a513ba10ec21e808d0ad2107c4ed896313462c345198323162e325c1b58a050c622f6e3bb8868961b0e7467148bf95022f6c08e841f0fc6211453c839d0eee338c4348a33117e29a43ad84cb16192f6e08e841f0fc6) (q (ReplayFast.packedGroup 6 0x10c46434e9186de28ba722c7e31479321e4e6895507562edc517836f139a25545db8e8f079628bc51c8e8d089e0bfc51e87cd0ede321c440858f1c893a3e44288830fb22ba2746c6c31d13211451a4dff948227344aa8bb71b5937763618c3291b70bcc46d8aa314460eac6ff8a5f079a0dec6ee8e889d171fac54e4e89944637fc52f837b1a7537fe4f48971176d236e46d8dfe9d0f08dc6cf4e8584160a5a741c8b1034a23840a94c1381fe22aa46dc8db18260bca740c3cd196137464be8dd09cff0f2c71044a38b7e128c2ea4e7d8baa39ee24f87449cf321145454e77828a197a609cdeb182539d64228a8c9ce71dbc738c7e314c539be2dd85f9006e36da736c84512d139ae6ea8db10de939a6403880505ee365a733c5bf1ccb1cc44214e638d8639864228a1e9cbb0a2c3cf4c1392a227247308c13086a25444e48e5d1ae70f340e48450982725444e4832518260a841ea8ae9110235cc13b87c31449395e72d8325084a0f341d883af16760d040528e56982725444e48c131cc30d9c72e4e5f8b76210a609c9511392396c6098b3b079a39765db8a189cb70c941eb8e5981960d02609c3250c7e304c50c8425079a0d041d883af0186395e0fb815311c237964778214982725444e48bb691b70bcc60988db1bc900f600a8011007939563c885430f29394e3e387449bcf010c27b48db91b62a0c6d28a1c91b71a5c62688db1ca60e0c1bd8de69ca71a5c626863f18b6213c6f3ca651ba327d45db48db8d2e22144408c4d075627245148441109e36ac2068b311602158c33188db0bdd304e1798c131bfd316e192842518b5304e6098dd1143911064428441110137464b289dd064a18fc5db8de714b136e66dc869b0d3a3742609c32519b621146094cdb8d2e221444082c7189a336c3e187d700d2062c0ca86630bde39362c18c6c98271a5c4428881058e0f2c1d5805b1aea104c32f8c131c4305141d848db816e35da179c8db05e6211470f42f385e638846ef4e478e5e2b2a70ac76f0fc62a7a611c49f0bb10bce61188db1c9a38541794e25864a389270acda51c990bce1798e46928b0844109894485e70c941d58845150625ec4dd89f3153216f433486bd1086192c3248149029e053428982f3154e38543e1888311021e840cc82b905ce1abc14b856104121d12179c495122a1ccc28a85190f0e22b44558bdd15920f5410982f3056539462df85c11155393e33d85969c9b21146f64e4b8b9622c2724c59d1955391e4228aae9c8b199c3794e438e6239062e488429c7f08d471ec231159538ee30985e69847388446d8e011c3e308c71a4e398cd6165a611c84b109e1d8461187591b5625445a08a269c6f369c4264e359bd628a22cbc5970de538ce107873e9c63083c3a04e2f8e861cf4162822a9c5b2f3c2d94e2b945237cc5554e2985fe113a713c5e7111212f45984e2587aa388e109833e9c43211446d49a185fe26825e3c7c3178e334c4404dcb8b9617240a68aca9b932a942ce8a70978f1f6444182c305721d143cf87a1096a16145e348e9804600941a148db9b4623a446d8a8515362a8c52089bf12fe2a4433483251b6f16ec6e5884291b7236c6e488db1b6e387e50a8a3f1b8f0ddc4274db79b46236c6e38ddf064a170c42185f9006e387c4278383143a253c6db4e1f806e2a0c4bd8db69c3b212c5534db78cd236da70dc84b155538665388c5d154938563e1879d1102220c5808e0a91b7368c46d8a79150e28d454485bd064a19a470a8e0d1c2f33145454e158ede1dd4707ca8d12db314453548db9b4625b47068e0f147628cc51c8a370b7619a42eb85d50bf217ec324864b0de61bd405184870a2a05242728117094e033446d890c9c1f3834707832514f62a54709c5bb1989384624f820f0e85383e1928e0d0b8633146f58a249c1b1f0c44088830e7a1584705c1990d5d382645988dc92db1dbc3ba896d146628e451b8a3d146219a4628496d8eea25b453d8e07986a29b24b6c7750b8625b4702cbd714dd25b62e183250eea21242fc85fb162225b2701c0c90cd2175a4b6c5c3006e132c53486691b6e210a474c8e912da38065208dff9bd628aa6fecbd714ed37e605e85ec92db25b450a8a37146a170c6fc8dfb933228ba6fcc9cd12aa374c51d8df7865633124b6c3ab064a25b45118a931512170c6fb8a5f079a0dec6eecb3b19ae083c6ee4df793d225c46e98df5998a2a726f9c2ff06f6113a6f8c39f10d125b66d1896d143e37ae19284311bb30da4577496d864a173c6ec8a2112da29746f3c42506f6316e1e68341076232c42288173014a067c0a980cf13cb235c470496d93ca25b46e98a95198a20f462d4de188620d7262dca210fd6378462d823716c9316e4f288490982132c5368c5b1bd537863ab87750e9a132c5364dd9864a173c2e18dd9129e263c6f08a19084a0f3442185f9075e0ec46588491040605240a788ab11aa033c1b383409bc325444e48dd3198a28926ecc5c3064a173c6f0842506f60f344218b3b068217e42fd83b11962009410880a3006e12440a48dd89bc3379c3958de09bd712ec6f54de78b8617e426084cb1bce295c53084bb0eea1f0c39e4de79bce189c59384bb0eea37ae434850d073e012a6f3ca7112c227646e94de18b8636fa6eec7cd199f1dbc39f48e99bce23a450a8a3f1b5a) (ReplayFast.packedGroup 6 0xc946408d4310e20ec41d78e690cce1a043d287a7028a09cc46188b7118e289447788e311f61e7c32f86630b0a3adc76281529d6f067403986e704fe31bc0fb8eb69d73395c75c843111b6260c75d8a7a9e2b1cfc3a28775097d3c4e1c08bd29d73395c71a85cf0862260c75c4b298fde2ca2788c5c50bf13c3e17d87b3100d3c361a08c811e1702f4780c6670bd53ae61b48eb89cc7025c6cb4e579c6a045c6f58a2b1e022874731888f14320f34212898f129e271c19283af04e6395c51085bd0cd2192448a8513144a1f0c3d04e57943218fc1b38325079a10941d78b3b1ae60a9472b4f018b9e37ac08b8e351456223c50c898f129e3bc47858a21064a0f3421283b1029e05241d7836717f62cec1a082d303f60a947804f0b8b9e18fc62dc36718b53c262dd85f89e0f16743f188049e0b0e043f68e2515c13c0e2128df3879a37ca780c0cf11aa23244558e4304fd3bfe3138e9e9dfb160429b4ee39dc6196a77dc7bb0e793be63a28ef7933a1e8271acda91c693bd66ef83b09de7166c3794ee783420d726d7c66f1dcd074e37a86f30342074c2cd8dae9de310947404eef8b3a31440bf86f89ddb16643d488049dcf05243254ee38372198a475c1d300f301e44754de98df2151c37a4d8f870626b269ec189016e039a5f4c32517d134ee3e1888697d30f5c69e49918f861d123f6c32507ae2fa2179c2730f3d045e1798d3b142a28e43f68a370cda3b9c08b8a33142a0eac51f8d8f13211fb669d82f3022e28cc4e5899312a628e450a863f1dc63b9c34086831d1a0cac2188e6915c22f7446f88c91bd20dd41ae8d9f01ee03cc6ef822f04660ec41db88ab159221b413f87310fda145c3c74de9865610c473489fd0c5621146f48a349cd30f6c43882a9075d37a64fe843106561a0c34089cb12a62f7446f8e69046e0d8c0808de89cd30cac1b2839f06ba28bc6ef8b909bd31a044a989cb0d062f7446488df15c2246c47384310656264c4348757046e0d6c1b18c0f06de377c0e983b1076e1be44368eed00ee37a473485a09ddb2b2413f87ef1a2537a63ab876f147a16743f48de89cd31fa47344eeb886a10cc5644ee98b22131c27a4ee790e621bc5a583db07ba3a347738845146a10c4195837515e13b9e4e58953108a28d41958431046e0d8c08086f50de6074c2a48dae9bc30cac6f04ee5884a3b5a771cd3b1c3d3b861c6884e9dbf18a474f4d8f8f4a212c3ab876b16ea28c208bca15022e0dd476f8a3f022e28e433e89cb12a628541b7887310de0f6c1ee8d8e9dbf369c08b4edd8aa616ca76bc3d31d9707442284117947228544278a3f086219f44e5899312a621cc43783db07ba3b2c76b86f50de615245ee832b06ba367c08b822f1ca2175a76dc9cd00220054009893a9daf213c51f8e8d14713b2e33e887307ba0f6c5a5886f1396254c6c7c845146a1b0c2dd8c2d0bf61bd42a688b711d606840e94d3b9b1e0bcc76583691a7511de33e84769a77363c1798d3b1d97288c4c18a209a77363c1798ecb086234ec76b8a7d064a0f6459d8e250682084405e8ed99526279c4b789af064a0f641d589911902153c3338679118631bc54485c310860ec40a7872d11613b5e5498ed58ce63202768c8451b453b2e6c782f30862260c4278a991da23b2a769c845150d3b464c185cf1d713b3e25d85ec9d9b213c54c4ecb9306236c53d49838cda3202004c51f123201644c180089bbf069405581529b1f377c31f82f31b1e288c218836913ce25bc763c32507b23204438854f1c4a3b0e751817907613a8e34488b7124d363e6ef832505e60f642188ea3143a271c4a78ec31902350c43883b1075e199c340814504e60aa446188d711de3b1c5148d8f1d7f0dac4fd4d8f8c5617ac2f388451b1e02f406b865f0cc624bc75f83449d8f0e147634ec9802624ba763c2a91d8a033c1a281f704293b1600180a5042a0d12761c94f138e0c941ec8d43167632041d782a503ee1a04760cde511853a8e1b48ea29d7f160c10786e7041a021c1214ebd80262502751c63f1a863a8c75ccd43064a0f6464088710d02389475c88e916760d041d883af042202946ea8ae11186231c75e4eb9864a1b0c4748ebf1a863ae275fc84513bd3a8e31f832507b2320443886811c4a3a8c7608ebe9d7b3a4c48d88d711f63af2760ceb9187e25ea75fc8e916760d041d883af15c22f7445b8211014a3a4c48d88c911b23af60398075034a067c067827f0f4e1be409180430b413aee1b48d4313b6258c31f832507b20d7464083b1034a1a047494eb98d920c941ec8c810d023a4c1d845978d02165a75bc0bd06893ad605185c70bf53ace05e85ea9d63239c56481d31d5f164437c4ead8c2218ac5034eab8f1209fa754c02300422e2c0904ea789761d02752c5eb15053a8e42789f29d43213c4dd4e9f8976179a74ec21115ad3a6e2e380ab0bf53a6625a85e69d270c947128341116e02944718152800f000c00385cc9bbf0c9417983d90862236c4b789e71bbe3a4c0398845151216ec74c4e93944618fc7494e999086320443883af0d0a1a1c3c482030552231c47d827e9d2725bc4f38369064a0f6472d8e2519020ec43428e931d2f237c5ee4e95908a269a749c3251cb60d0406181529bff170406185d6990f1b4c2fc48db8cfa3202179c2f311b6290450a8dff147e)))) (q (q (ReplayFast.packedGroup 6 0x1ec40bc88b7118e3a8c46c88f10c8a210c1018215067e0d141c28950898f131c2fc41f983f20852320c3d9064a320443888b50c820ec43d881791d452f063ae87ed8fc61fb25dac2bf063919061ec83250c8232024a8c14f0292033a0d0c117034237ac4a88a2a935b07a43914951864a254450c83cd135a18c431189fb143a2d161be8bd2935b254450c83671cc2254450c83cd084a0c941d883af131e0d0459d80bd014a0a945718a1d0b7622a44214951864a39844468951139238945128cc50b76170c50e8cdb144125d62dd8a1c8f1b1a342f547698d4e2212367c7230e5215f42da42b3913618b437e8775178225e43538bb8834306846f64217817a17620d0c9ad1d1a26b47448f2b042e045c0d086b91b1e25f44fa8a751ba22a3c3c68a8306d21da44f989bb13ea25f44bd83251c4a2edc5538a990fc21b3c36885bd1cce210c1598e5b0e663bb46f18ae1118622c4564814f04f20eda3f6c097012a202a3c6c60d1c4e2f2c1eac7d71689075e7948a9512ea2eda0d0c1171b1e29d47978a8f0ed227cc4fa897d12f611243758e25154e1f841598eed07aa18643068a1115060e043f6804301923c145da812111ce06840eb43d593ea25f47128aa70fc23bb45db8a99064a390c4f989bb12f63cd46718a830b7a210c3998f3307aa2f746f1878d1156053c1db4ce393ea25f43508ae31c4e1e943eb87d9100a338c2c78f37831e1ca279ac9f512fa2edc54c8e25154e27cc4dd897b0b26146440287a51c4e2a0c2de83d51e631ccc4214e278d42389a797c1171b1e29d43b489f3137627d44be897b064a38945db8aa715321f842e188431c860acc3998eed1e5e3ccc6f18bdd1156053c79883b69e670c941eb8149076a3cc63c686509e5f164c26385190aed3ca671287c3005a00bc3a246fd8dfa3ca2796c02b005e259435085f08dfb026c04f86fd0e513cae5558a731b4b0e0c6184ae38d4217aa4d6cae31d12045c4d686b91b4a363c5578dd1151e18545e589f512fa25e26e8c6cd1ba22a62794c09b013e1c9a793c6a111093ac601b80330bf926b67448da5042e0c9408b89ad1b1e25f44fa8a1103d218bc7948a8f1d622a0c7958a990b7a3c9a795c6910dae1c8a794c1171b1e0c945978a830b7627d44be8f279c4a33145534f1f8b3e016448f43d58ca219240a781490ce22b5a159c3d504260bec13b87ab05653896592840d12f126b61928117070226b471287ed1e3e2a3c7588a831e260f2c6e88b2515322a9c791c5bd19893c7e4f989bb12f60e045978a8301922f642dd8c330686176442180f50422122c2a58ad6965f188459749ad870226b2746cf231e4e3a342128f1e9e4f2aac5318a731e4b1dac6014e89822e3a24571cae31e470e0c1bd8a6495c7369479189ad15c53c8e2128d8f14c93c7e1e68e289d6318545974e8d935a29926d2cda515553a2644a82169c5703242ec4dcf90160f2c17884789b2f18843468e9e95c729941e68e2a842f2abc6c78aac822f045c62d8a391b2e373c10b8e8d113228bc1e98a39142a2d2c43886670cfa19b43d28a33146e3ac45188eef13fa18ac2f385eb01ae03845718f1f1d123c86265874d107a17e278fc9cd12aa1d5c39f84b5097a24ec10f806895c727f4333862b0bd6038406b85e7139a25543ee87eb14762b1c49d879f0f3a0a2c5714eef870e3b92758c899145e2d2c33e8a330cce3bfa10bcdcf18b628e474682169d2322d46f38bdd0d02387e3d8886e9bcf1a0c254c3dd10e5085e08b8d9710d622942248c5b147a373c51c8a15042e1da42ce88b51c8a202c402895313961ec425482f70b3a264c7778c510df22b844368eb1033e3372254c59d0ed2010c6f38c5109ea121c341867d0952242c46148b587b609563d98870842f272c4c9895308621f8c3ae8f0f06563c6c11b87530e9e367c1b1849106ea211451a810101fe133c45a88ad11e222ec5648217008e0bdc12a4ddb984e376c6194dcf98b6387a6cbcc5b022e29046e7888f111628f450a8a2f14723a4450a82ff1b2e1da42ce87e31015365e2128a1505fe11540e4844f079e0f4478e89cb1326254c3f1875d1016166c6cb8ae11176011c11a82589e3b0e1c0e884549b9f316c51f8a41142a045c78e8dab1126373a78ecc5b109e28fa78dc72f04621d3a78cc65f1a7a17ba765c4251d953b6613f83ae9a8f351c76c4f178b3615344024ed98e8a1cfc40a8771158e12fa763c5bd0ba93b162618f109d6f12ec749c60f0bcd38d630985ea99af1a5c2f54c5b822e38d462d896f13ce288c66b8aa31d6e226452f84251d8a3a4c53e407980f20752749c37b07b20c9472d8c81076211443398685033e3a4a762c5cf06f610941ec89e712de0c941a08b191c4a3b1c05e82110c7e3b6275bcc5b022e38d466b8aa3153e10c475b8a7d07b2279c4b78325190221c41d883af1cd219cc34286870f4a1e9c1398a93116e231c54e8eb991c623ec56d87a10a563c541078345018617440a9884300e63aae1018eaa8c8319041d84eb78b9e0f644f3896f135e0c9464088711cd20ec41d787b102f23a8c5ee814f0c8a210c101872d1155395e3d8880499af288c1d5888f1116297c1e6837b19ad316e72b8eb918b6236c50e4c5b9d72395c71a81170862260c75b8a27113228642e78c5a9d7715543314eb7930628844a789c707b2) (q (ReplayFast.packedGroup 6 0xd9c007800d001611444b283cb12b1363e30985ec9953002c006800f003e25741b388451f1d251e00f895d0016003c0068947131a0d9c422885190a22502647c2ed08892f0e1f1842b06460d9c19f835b04922f0a626c67317a9251e16b801f12ba10ac007800d001600bc4a685f30c62251c1d0892f17c30c8c1b38aee97a708cc1ad4bc387c6113a4bec32306ce10a4080835c92e3084c74e496987c2396216bc00f001a002c16b496586ce25862108be092b30f0c4954947805600a4005813f028606bc08942d7987e2502017c00f001a002c0178b95128100be00f895d0856007c4ae800b001a003c16b898107c600bc658897085af003c006800b05ae3df24a1c2e707910b5e0178971001e003400582d713123dac491861f8b861aec60e42d781f6007c4ae81d106ce032408f402f8646007c4ae8367005e3cb40648341005e3cb4064801f12ba3de416b402f8646007c4ae8367001e0034005898107c600bc311861e805f002c006800f130221144b4802f0056250c3338bd91ee1250e00f895d07c60c8c1b3802f005617c430fcbd312c90b5e007800d00160f2c1f18981111a221200fc00f001a002c01689591f3a25f4691893b003e26041fc888f110a199c16b8f2d1b1e187c49c42d792b2002c006800f003e26041fc8f9d12fa223c442802d1a4624ec017802b05ae3e4c49c85ed0cce003c006800b12ca187e5ec8f7c85af25c473683f9111e2214333800d0016003c0168d2312760b5c4a6862b0c6625947cc896085af1b0c007800d001603ec5ec89891ed6323c491401f801a002c00789591f3a25f430f8989189a0034005800f005a348c49d8f8b195218ac49c836b12e218444b486c30c4e258419186671ece24bc5e180430d8603ec4a38943003e048407b835f05ae3ba42fd84c3015238f27b3c00f001a002c1ce8f6718a200727c5c02f0056188c2f6461f801a002c007802d12b23e744be8d231276187c49c836b01923e844b08fa50eee24bc0218f8b02413e967d085cf001e00b45814fa3846e34327d0c02f005a1dd43a1461f801a002c007802d12b23e744be8d2312760c8c4a1801f1b1e25c433e8fa10c3e25a43618db69f433e747c9897c9b1f18c46c74f9f91321dec4344f678efa3d9a7cec959005600b461f895507e60d4a7cdc89311053e06052815084ab0fa412a40f7887203dc1ae4f6b805e00ac7b54f6d916e24124accf6d12b2003c006800b12822604006800b001e3e0461f893a92b3002c006800f1eda26047c0893b12b20dac4a68f9b1f2525664ac8f9b805e00b442d87429f3316ec7cbc6c317ad2566006800b001e3e4c49c8f7d12b23e56218832b15e13e4e015802900160e7c4228143027e07740894f91846e24ba7c5c0fb1efb21144c64d8f873e363a796c00f001a002c4c486231e593db64ac8f6d1f163df44aa4f8d8d0a21ba7c5c00f001a002c7c58f8d1f1f213c4a04f8d9f1610c4195800f001a002c7c686170c6225a457889389f1b226c007800d00163e341ce8deb125d3e36434876f1ec70ccc7b14d8f805600a46c74f8b805600a41b2836b06da25344be86311b1d3db64ac800f001a002c4b88f7d12763db46404f7d8056003c006800b005a3df41a88bf9128111661a8845906a53e26244851c9f0f11843914f85820217ea1f6c8b7120a0fb2428cbc310a13df6015802d1ef93e0e1fc83c09f0300ac016840906a53dfe42889409efb0e4c1a84f7b87e60f026b9c2e10639108e2118d729ef3003c006800b0cce1a4449185bd0bad0b46168880a9eef11540be844e9eeb06140c08c26898f1b4c2634f738d7631427aec02f005a3d727b8c5ed13113dbe149879e9edb003c006800b0cce19f462689889ed71a5c2f74f67805200b47b34f69837e06e41e24f67863209c27b2c08909b53d8e3bb81a09ec3132c6344f5f8f7a1e727aec7a50e893d6e2c186629eb306cc0f74f578c1a17aa7aac7c70f8a01a27a9c2370e5a0d7c07f88b09ea30e647a7c0e3069d3d362658f4b8ec61d427a4c77b0a213d1e26684cf15953d16207841100d12c3e4418881081e10445874b3f9106220439f8199167d380e2de8e029e8716c42874f41892e138279fc5b10e513cf60c683c69e770f0c1e482b908393ce61e182b907913cd616981fb04f93cce1e183c705ca352278fc2270e7d151e438886f07ce0f942a38f1e9e5f06cc0f54f2b844e1f1c3e2834d06a206540344f2993d2004c0088948835700dc0d54f05908a27ca0d5cae103553ae61c88b8e9d1b06d408641ab8aea06ac56442d786ba0b5c1af44c38b8a130c2fe4e89817e0ca41a04b4f8bd617b40cc8b4e961736545854e618ef201242864adf8e562b7a713c7370e72159a6f6c4b71d25374600980150075363e0f48142975716a45d54bcb8b5e1ca24a8c31708fd19062de864a84070c5c41b41a1822e06846f58a270862080c6d48a290b9e253c4e383d9064a320443888b5075e0ec433986850d0e1e943d38273144222dc4638eb91449080e4a789c70dd62f2c5148641040512460fb82a504fd080e50e898f129e271c1ec8325190221c445a83af0762199c0bc87b11d4622dc46388c30c8a053c46c88f11086080c10a88b116320d1424880bd12a231bc08c85ff143d2f2e4a789c70dd62f2a671c2a504292f2e1ec8325190221c445a83af0762) (ReplayFast.packedGroup 6 0x27d4426809f013a1d5c5bb501f8b8640763668bd6a0271f8c4f84ff58c2e275444d89f5113a324a37ec01702d5185e1c589dd0dfa188c3108ff48c0b0e2c4ee868d0c090e2e30b838b013e026c03e807b00fe16ec2de89e1163a373430c86d70e41185e1c586170c6218bc7fac9f513b22fae04e809900fa01ec03f884b109e1d5c3b58365139209c4113836d1db5185e80989d50716185c4fc809b013201f403d807f0dfa226c44e89f513e23fd458e8ff11b9a19cc2eb80bd02860e6c5f587671391406e1f390198d0e21ca80bc685094a1752809cc770716185c4fc85cf0c62404c1cc8ff9908a3fe2809c07d00f601fc76d8c4107423c465e189c89883026c04c805b0286050405a80ec971b0be478848618c9221bc28987a50f390e2e4e2838b171a27d21c5d01307161bf42dd809f0136023c316872513b21ae45eb438ba02616ec4e2861713f2173c03e807b00b601fc1c586731b9a31044fa889b112e27544f884451fe6273443083cb07a627441e1816901d238a642c834e90c310ac1b888710f4a218478f8e2913912186430877513b13fce1b8832320191b5607c86d50bf5329611083528717271465289f1112e22741c54ca5a02e2764652875710961dd44fa4ca5a02616ec4e2809f01322e344fa808f0c5a3fcc652850ea02f404c2dd861713f231744fa8cbb10c3023c4308ff317ad40563dd8ff6a02727846208c4e997732ec2ea5011841e095a807c3d310e1318e07483528c2f185c4468c62a01b10ac578500b8a66196a30bc6fd201a185c4fa900b06f2271431789d918ba1f344f8500b8c2e213c4fa46178dfa188c4ee861713c216ec316809f0136402c39286b913b22f5c4f0500da01622027f8c09f01363fc43904ba997523b6a805c6910c093fc636b8ff0801f003c37c5009855a113a803c6970c0940160b483c6996b027404c807d048a0ddc1b9836d1392275465a89cca00704d40774fed8d721aec7f650018cfa32227ffc75b17e53ff60b486629ff7170c4214ff98136026403d8fee85b310dc3f482f704660b627fbc49f0e7932ee24f8cba9feb17cc7f8cff1109d3fce04f809b0d721b0c39089e89fe3026c04c807b06ca0de44e28fef8282050c05a81129fdb196c6e64feb81c617aa7f4c50f1e8214427f3c7c509661e742c4849c9fcb0c644194fe3881a2b4a7f0c3ff078126d642089b49fbf31d45274fdd832e2c1c00c80e89fb70a543d04fd386a20d340ca8fd29fb30d347ebc3fb07fa01a27eac351069a1cfc3a181950ac63f4e16380689fa30a4c1e082ed0f3d3f3e43788730f620f745ee4fcd87860f240cc82b900d13f2e1cb839900953f2630885e69f8f15940cc80689c9717247254fc39f861a9c6688b6f1f8b10044414fc3910a22042018b6e9f832b4c20888849f7f17bc39d83529f7b16c4310871e9f7722647dd847d03b201a27ddc899062e11ea2c8c5970de61bd42c8817d11993ee6449831910753ede3468f569f6b16c444e87289f67016449b87b49eb73d6c32f48f58a3e23d44714fb1938a004c00a801112713ebe191836706b53eb62cd867b18513eae0e7867f0de93ea60ca80e69f4f2854517899914593e967438a489f4314145834f1185fa2332587c4871e21002e0058b0e9617002c5854f4580163d126e8c00b1ba10f5600583d49eab002c7aa4d4f8016353a6e9c00b1ba53cae0058f2a967f002c59f4b4f80162d3a220c00b08813a3e0058e8e9b73002c6dc403d801600f26c5c00b1b152f1e0058bc69b33002c6cc40838016020a6c3c00b1b0d020600580808077002c01d40858016021201fc00b007d2c5e0058b1699a7002c6694b7980162de2668c00b19a12b960058ae49aa3002c6a84cc78016331a5e8c00b17a12dbe0058b6e9683002c5a04bb780162eda4bcc00b12f12cc60058b30977b002c5de4ae980162ba2582c00b16092bae0058aea80d3002c0344ad380162b4a573c00b15cd3e762aa85349f270afc18f4f91831605aa14fc29f05913e3e3508b208bc3065c35785e50bc214227c5c2b7052d3df60c7847e9ef3064c0f64f71831a05b27b5c89308121f344414cb5871e32d27b3c197069d38960058e249ebb07ac3924e25912a389208fc0fb023d3cb63168f9e9dd31df44344e3d90221c926b6c47d08f220ac44f4ca98b861b342fd495d839223324acc5c30d7617ea4aac67d18592536316850c928f16ec2fe48018cb615be2c5879c83fb07f40fa833e805b0cbc2e0884280571bec2b785a08053028c56b401f89422b5a007c80108ad003642f83508017002c006800f0052255400f832b1256251c4c0802b005a0d4c1e58f5d10e1251e015802d10a30ffc1a9402f81f60d8200fc02f003e10ac4ae402f805e00a44aa83651ad900be007800d00162144017835a85af19cc43940618b7a19cc2eb402f80522554015800f001a002c0168351072e3e42014c01f12ba10ac71e8323128e00bc4a6801f12ba0b5c654842b06ce0184015802906ba03c409c81c312b207ba654cca9036200bc4a68029005606ec7744ca9803e251c654802f129a01840158029001607bc0898ee9827604e416bc85f05ad3a7617f8e6d8b3a202a71ec947005e2534191801f12ba0d9c030802b00520d740788e3d0275388e1ef8e229cb30f7c19f82ab089d38f60e181ef036225660d6801f12ba))) (q (q (ReplayFast.packedGroup 6 0x2b144f8407f803608aa03ec22b0e8901ee03d8c7700b901ee40689f900ba27a402d89d9164e328c4f88605041e1cfc03d89c50c6631041d089c905fe1d745bb407b8c0a083c3a1849f00fe01f403d89e91db6016c4ec8b2713ba032404c861b169a278204cc605041e1d0c02d89d900fe027c04c850f108a3d02302c05d101a27e403f807d00f627a476d805b13b22c9c4ee832306ce181402d89d9164e27a43198c410742272465189f100ba0bfc03f807d00f627a476d83670eba08dc129480d80ba01fc03e807b13d23b6c40683e307171e9404ec73f0137083c5cc405d80fe01f403d89e91db6017404d836b1389026e02e836500b627645e289f50c663fe202ec07f00fa01ec4f48edb00b627645e289f5164e27743ba89d501360e7c4e2832300ba27e440687a50e7e023e1078c5480bb2f144fa89d500ba023c4478b7b13a227a41c5811681372f144fa89d5013a026c5f189f9111e305a5f1c05b13b221145f189e080bb2f144fa89d5073a01725f5c20f093e1d0202ec05b13b21de404e809900fa01725e2c07f00fa01ec4f4902c963b12ec2f749e9963a27d44f4903913d20d9402d89d9013a0264113877904e12c7602d89d90eea21144f08beb13aa2f1458e89f897d72fb44e4836f13d12f8e3ba8b1c97c310c46cf49e9909e27d4422884f13ea016c4ec8b2713ba023c5f0838b13d2027c04c89e11fda143c3198ba913892f8602d89d90eae1dd45f14b1d901a1e9402d89d90e7a2c7425d89dc975303ec6ee4b778f4a40ec6578806963b0e2c4f4880d0cfa1e947fb8c2c939b005c1108cc6924319f402fc5bb1975016e5f589f500be40f43b7873f041e24844fc805b13aa01f403d807f139a3b6c1f18b98939b2ddc4ee8b1d17d627d45f689c900be40f44e6809d013e1dbc41a87dd183e127c2ea883d18a52dde02d89d517d627d45f689c906de0e2c4f48c8520452c7602d89d517d627d45f689c906de10ac1c589e9124227e4406886d0cfa11444ee81d116ed273602f903d17d627d43b7873f041e24844fc880d00b6275458e886d139a2e661b38c60963b2fac4fa805b13aa24844fc8bd5139b27345f687631391248602f8ca313ea248442549ed88562f82490c05f194627d402d89d5207a01f403d807f0eae1dac4e48f1f1751017e4f8875b183e0e2c02d8c7f1242017c8038881114e27a42ce849f1889265626584ec9243017c4f889f900b60e2c4f489d50b3a324c4fa9029071627a403e807b00fe1be40e889c5190a40ac7888eda80bf307c02f84e3097e12641c589e913ba27c42ce807d00f601fc6508dcd1aea27b44ca808f124126564f8899513f231fc1c5805b13ea229c5cc8b1d110135d603e807f183e31fc02f84e3208e12fa650c6bd0cd21bca63fd03b13da1e941c589e9208627c202dc38b13d2412463f809f013a016c3b788991075016e63f808f13e2016c4f68995209627e24cac7a71019016e60f8c7f1942017c27184bf00fe01f43fc808f071601fc422879f132a35d402d504b911e2202650cca1071627a4824c7a5207a40ec4f889ed208716743ad90429943307c63f807d00fe328444c888f13e227e440687a713da411e3fc8ac699430e2c4f48c7f194227c42ce8c1f093e1d6c622cc4509d9328604f809d194141161b2834ca07f10247cd4c7f97d627d2633cc6d0cb5307e633873d207a27c463f903f183d410e65589f0a08326741e0503f98ce1cf481e903b13e227b47b0c75b1ec1319e3ab8c6713c230444fa876f0eee27c44e484cb071627a42ce87e3101613d41258752a0771e943e1903aa07b1e943e6903b901a27e281cc377139140de0788ddc901b20344ee838b185627a25fcc0c906d60d02406cbf913ea203481589c500fa1ddc04e809900ba01fc03e807b17da3b6c1ce89d5196b0f8c2158b0897db1ddc04e809917d92fe64068bf9043a32d44274bf997f2203404e8099182209c281ac0e320670e541a84bed844e2fb2818c3d910e140be1138b38a05b30fc76d502b8c560e847fc4be5972a3b6a406c9c917ca2032814c38b13d21b0c60f502788563eba5f2c7610ec627d459389d8901b2f941c589e9164e27644e4880d138a21144f086c3204b132c6c95023938a010c0e8808f024a048c05e80fb18de2782406c07d00f601fc642862b1db620344f8876f1eda2b3c4ea4f6d913237c2406c62b164e27641c589e90b3a20344ea839f1ff10fc67b683f0a0430a543cf5013802e03b260ac42118293fb64f085bb09820e2c4f4807d00f601fc4f084e10bf2126c7f64ff586460d7a02dc05b0cbd3fc61c88f4e9d5f0c8c1304c1789060fe460b4cc19e923d042874c73855a0ac422b4c4f8a9e152437d4c378d8e3aba602c85b0bcd248632d88451ae901761378245013a0264138820704dd016e03d805b00ba005c14a816a80bb01f402e892102d20a5a30bc49b09b5181e3de88808c0b31544e2438b8716277430b89d90c0a2c9c4fa46058136181404f838b13ba185c4ec86210e4201ec03f8ff10dd231cc1c589dd0c2e276431086050136027c390807f00f63fc437486070716277430b89d90c42027c04c8c7d0a1d2dde64289c48c2f026c302809f0716277460289f50c461c8435c8617112e27c45bb8c3713c233047904c37989e301655f8ff496ef30dc30b9013180a1f748098617112e) (ReplayFast.packedGroup 6 0x221c44083f9114d43763708846a1b70d341a9839501d143665448a79151a400454550d7a0d2221a86ac161032a0f1a869c23717e9434657d835a97cb058442283ab0cbe1ae436b86e30c12180c0088f291d7a43441e1888717ca2d32868c01100723f5c0c881951db604ec5ca8fb097cb004448e890702e2111422490d1131217ac07080e517ca3ec2868c67d109e30ac43986f306da152482e50cf80d214ac6c350cd8f3e1efc6a890cb9fae3e2a864c1bb036a0f22863c2e9088943160da80b90225430e032806708353a3644e8e8c92f3089c1c783548ed322543b48978979722745e550c18ab6158439450bf9eb631b433150bd906e20c416d82b50ee60c6a85dcc2d0baa16f454350b980d23f2484250b78ac23f225d7c5b1175d42d63b99056a167184c7f54dd78292375a858c0e31b1d42be442840d07a942b62f68bc901cd42a638390a8a157199c2f350a98e02179a853c5b50e51429616f8836a14720e441882c10635428647788c2a13f14cc824509d802a0044009898ca1372d2c1d886671ced42662b28068a12f012c287431f84de09b415e831ea12b01a425e85e6a12716d43905091857a0c72847c625209a17aa846c2291fa61d12814c6db2051422e3f9830f106942261cd81e90279421e16e831c9aaf15944478d5708fe064c56a80689aaf15941608d5700d1421606f834ea10719cc327482b9056207c1644fc9880e10140344c6f98de3f240ca856300d1420632f865b02c214ac034402988561cb4014507f90861cb464b507d8802353283dc37906e62802797c7291e5e1c7a83cc88311021aa47a2402987c60d9c191835b06ba2f545678e59068207f40c1854f005141de10e8742a0eb223c6e94f1d85fe3c72839c88511021f4c7a250718522004a837c3d5110d20a64148722a0db0f1c0db816ca0d70fdc1fa8068a0d3100c2008068a0cf2214440840307a9419628a88cc988f0d3462383529f8722447e1506389961b34536500985624022117c36f065a08bc5fd506185120f0282fc36506a2369a7f1c7f10fe6004202dc05b1fc53eee02d8fba9f8f016c7e34fcb80b63f2a7e6c05b1f993f4e02d8fd29fb3016c7ec4fc380b63f0a7eac05b1fa9389602d8e248017016c0054f4580b63d121eac05b07a9075e02d81d69eab016c7aa4d4f80b6353a6e9c05b1ba53cae02d8f2a967f016c59f4b4f80b62d3a220c05b08813a3e02d8e8e99b7016c66d4d8b80b6362a5e3c05b178d366602d8d989b0f016c6c3401380b6004a008c05b0021005602d8014962f016c58b4cd380b6334a5bcc05b16f1334602d8cd095cb016c5724d5180b6354262cc05b18b12f4602d8bd096df016c5b74b4180b62d025dbc05b176d25e602d89789663016c5984bbd80b62ef2574c05b15d12c1602d8b048097016c025404d80b60132034c05b00d12b4e02d8ad295cf016c573505d85620fb27b8c3c7078206dc7b8505b80b61a6434a8068a0b306447a74b0b81c62c2a0a3c8c3028e233a75ec05b002a3af282bc05b044e3c7c3a185631fa541562158a62a0a71c8c393855d0b693f5e02d8fd69617016c7a7835116160b0c828c1990831413e06f8391069d38f602d8ad30f3d203e4078e3c9d93016c00a8ec8821b02d40864d55837e3552826c05b0d3e1a8c034504b8d863072824c7a10f3a0b9c14b504780b6004c00880151255410e17282969f83016c7e088809b73016c4478db8a0730e744228a35207228c43c088691136223c51c8a41207640f64908a32a077016c25d8e9f0e7a1d0c5e48565058a01a281ccee9147a132c3f1875b0e9a0e7441e877710d2226c7cb8a389e9708dc7a54ee9873a2264774502d8b02126c29a502b803614bc14c502980b614ac034869302b6197a811c21d1b11403639187250c2a16d260dc1b51835208e39188230e41401e0c781ea9ff31e9c51d4ff7837e3f9a7f6c67310dd3f9e0db865e9f1705841e34f81851a1e7a7a3c7eb14753c463bf89f89dcb01247f74c61837e318276ec3d305ad3aae1f282fd089d3a360f487269d0b193c32481a91f0138fe3bf883a9c4706fc3924dd180b620cc41883170b5e334459888888217042c0404d75837602ea660ccc104c7016c131804a9a8f0e842374caf8af23b72651c43106560d8a650c1050101324e08b8a2c990b016c38681e71aa220da057c0af02a131fe139879098ef161c03d4c618db23b6a62dc77b0c5a141a622c32b145931062ab85368d771aec3794c0786ce301a60fc0630d6d306e05c816a982f0dc47724bed80b600446e8447788ee29f43398a9297c7041c076814289fb13ec27e8566978b2ddc332865b031a157435b4b778af2154c2db4b6b838634820f8c1ef03e2063c024813e969b016c009801500222602593c04904e127e6024826e93eb0bac01ec05b007927c623b886e93d30ccc62d47f786e240323fac05b031201a2358c7f501161fda356c6ad00ca1ac20e9cdd503a5278601b8f4683430ccc0d04945804a25124eec7bb1a8d276601a8e3e8a4314847f348eb812623aa4eac37b1c4526962c589a493a31cac60d49c98c1a2b8a4e2c2a91d5520361718e848c2f160430b460584123e2a04fc0b91d19026602d8013002200544c3407b80b62daa01ec013007901765428ddd1521016e02e844913d2016c4ec807b0eea1de43b889f51b56)) (q (ReplayFast.packedGroup 6 0x46be5418c2d151d467e0cb91aea1cf1ce422e90e70d1a12ec34c85e50bbe46e48dd843f223a116426d919f223546ee34b85e5097615843ab89798f0625e421f511d811244728dcc45d21ce179425d868d0e721dcc3b78da508b210fa6d2c11714a6285c5168da5148925e64bc9192a36f292407d89fe92f33f244bc50e78e7211742b0841f0eae2c1c7d08f1509f214043bc877121ce1a448db8bb71662118c1a69186a36f229c005910314a628a45558a65236b37cc51f50e78ac210fc87381970d6e467c230913f231f3f241a6446188c2118c39350e7887e439c349919f231d439e82f90e6a367083404151b1948e068451951af83320d4a82fd05f109946b65478a3f1d5e28428d5c58b002946a60df8446a34f0ae43d051a587b20f4c51751a3955e2cf451551a1909a294c7438a288887110c45190a585da42928cfd19d0c1631b40dd911ca33b182c60d8664a1fb006424c8be4a1bb02240db8c6d0cc93fde4228fe7a23a1b9a75dc31722852f96332818d036e05aa22ec75721ba117487e873922523aec25a8ff7097612f47f39155010a465c3b785b50ff21e7c146806910aa2f9442d86e71e6e17aa7f3d12915e6420432f8085051a0eec3cf82c910321fe275dc45d225243f486e87571fce06fc8aa8ebb0eea12bc8ca4ebb9fce06fc22e912921ba1d5c8bd879d0b16005475d91969fcf1174894873921fa43743ab900b15e6196c7f380850a563c546c1519b86e62cf28afcfd706a5456e5138a63178628f287ecff708ba44a42234ebb8ede1fe245fc8bf002135968bd8d65097d360e4258ebc9acb019c824496d85da1e7222ec45d12da221c1dd840108063aec034496da1ba11743ab896d096a42fc0b491950ede1ddc8b9496da1ba1ce422e915b22be127c3ab90fd0ede1ddc3ba804f22f63ff42228d2322e6005463386630db21ae43708d651a0e43c442e885b027e45e46c1916512aa19f44b69112a2e724fc00e9149125d43f686e873908ba456c8af875722e6319c8aa9159232a005425986630db20efc1dd816121fa01a41648317062638dc8735199802a465e0089195909625028b9d15f0889456e04582e505be31b47fe866301060eec0b084b322e5455600885831ff9319e57991590cb5117621f8c6708ba2202633d15f22b6319c223808b18da196c42291550dcd464642286232235319e8ad84bd096a10fc8af873921ba1d5c6338447010646448c9c84b2267294c5539133155d319e8ad84bd097612d421f915f0e7243743ab8773088e020c633919122561b5c8c0ce37230146467e48c5e98cf457c6338446a2b710fc8af8739088e022c636915b0ede1ddc4228663223e463e22c913ea2df444c2dd916ea31b2aa463a8a2aa31721cc33e8a7f19f62a0289fd18b227e28d28c5c3230342462652790eb198944fe5168a3b227e28ca8add15f088e022c636843f0e72196c331911f08b2456c42386d72309461e71b9126a30b1d5c89587792307212c8b5caa722d62aba8adc7570ee644ac36b8e3722b546065538a7514522a3c3958f4c9fbf3f7c50b517f909644228bec5b90b19449e529912714513e1e2318f86a2f7155424c84bea2672aac8998a3e9c03380452a4fa59f4a287a8bcca9f153a452451151779f920d4a8baca53147e0c941d85173859201a28b8ca49034228d28b7c7a7151545b67408a12a2d729d45508ccb155545a606c80baa2132a9c53a9109151d3aa6754894aa2cf43ac5248a45192a27fa8b2ca7f14f229a47b08a80a2c743ac5248c1d13fd458652d8a571ec2298a8afc08918da448a8aec325079a0ec28adca8314a62a9c5478a3f064a384a7a6c2371e9945666368499010945563119154a2af29045488eaf142545562f5911f217d454e3828707106d319e0458c66a2a31fac554514f872a0d3a8a6c5010ab616ca8a5c0110039452611b8adea28f2ac41b38a64a28b0c9472f445d88ba221a8a1c893106d45060c58c1aa23f02dc88f513f8656384a873d0e7155d44f605c809f223e050a89dc06500ce106289cc739226144de558884ea1bb43747fb801305ca01ec39c820ca26b289c5078fa3151944ce3d39030a2630ba4897c28f041944b683d884ca257045c71b8a52a2530bb4172879ea24f37ac51f5125913a20da891c1bf036e1972890c11714a9447e0c4816aa1bb022486e911d8116111a88dc7570eee045c5228a492212293a88cd1191479086e10d820c97130c945c45119946a28ec7b08a30a22f04fc0a0818f01d94456395874ea2272a042dd8a8ca2231cac53f510f955e2ab46e28a2aa21b08dc511510b9662221a875ca490b76291a86ec08b21ba3d6c1df87390ee643aa884c4cb13a1441e231845f106d44163f58aa6a20736ac4295101981e2a9a87fc31b114620da87ec08b01120d4c0748eb90889437604590dd1eb60efc39c90fb8eee43aa878ca7721e22ab287cc397069943de54886c3154543d654686c3153d43ce2658a8aa1e32a447b08aa8a1b3303c5524d83a1b217ec07d8a0b1b062832877c4cb14e543b604590eb8486083286ec0890e7243747ad84bb097a0efc1dd8161041a01a486382c921cb0c4c3c150dda1ba4392873d0e7155543a64258aaea1cf2a9c54190011541439639c808b0036196c32f8523077e12fc10687790485438e54786c31541438618982c8a1bf) (ReplayFast.packedGroup 6 0x48b64258aaf15422a0c33e8c38a1e729645338a5f12aa296a276ca711b9243cc276522b875e069c0a952299516307450642ad90160ab44025227876a0ec416a827ea44b29249078c80a4470f8c52152219d7a2bb404c521f91d2254a6b4c18b1ad10e961d28138a43b292452d84211f49486e53c8bd714d13df60ca8f7ca43303648bb521780c6057c90ac083052d484e6ea89e6a423294c514899914c9483e544867d14f1483611e920b81fe2782904c8812216229a05ac0b50075481e2108a58801f0744007466182d641c42c58660a40b480c29591e30f3e0a1c8ee52038f3a0b9c3d05201a06228fa8ffc23f041947f651e91fb86da0d028fcca91150a29045f38a12a3ef021c3fc8e5ca3eb021c3fc51f382ca02028f8c223069947be4508725035a07aa8f6c30d08f547ae8188a38a3d31b5c42351e78856290a8f2c3d907692cf62f591d70a62478c8ee8287056a00448239125125e250408b8feb1b222cf28f1d0710f3d47860de80ba9cbb056c0b28e5d00d1477e3718846a3bb01a414b80db0105476e4c3892f180625028ebc65b21ca198a72ece5d0101468e6fe8a90988b0c8c62250e58372447a6d5c84d06ca0d546d550dd886229524bcc5050a021c7a233ca55084a299a22ec01102d5110e5578a2b06ee468a21fc49f0eae11742b0843f0886119c24c84972356437439c84af096a1dbc3bb86b112f2018c8728015088a34ac1fa86b70db219942c683bf0b1e0b2417888452301461e5398a8d222632545075181a30244e63f19138a303202c5398a8d18ca2a9289cc7eb1549439633391db07961004422887321e125e63338ae900d205840cb86930cca457c35c9179231a46e45ea90e508760054370916512aa25e2872d15b18a2295a415c393069d119e221843f08ba15843b784670e723c5487e905a88cf11742b084430ede10fc333841f0eae1ce43bb87751e2a1a342f2905b21ba457c415844507ea119c422865722320f1c1449173017603c48bc832306ba0da450f8a1b1886289a233c757083e1ddc34b885d10aa416c22283f50d1a1dd42dc866708ce2114878911921ca1ae432a83c705120ad48b984830176070c078917906461bdc1b18dc9046e322451350e58d621634610801322e520ae21f844308ba158439c8f150bca1a3489c91d688cf211426e4443887e117433387570886126439c84af10562ba434884011d1e4394453846705920efc8c050e5888610fc8d590dd0e7211744158ae90802476c5de84449057110c25a84af0e7210fc8d590dd093211742b087571056461c349806921ca211a8edc2e505be0b22872c6d70cca0efc1dd82c905be439422251d38f4e298a8c3c6670d6e05848c0c6650d724612415c739087e110c8d590dd092e126422e856123021a4c03491870cca0efc1dd82c9105a20aa8c0c45d0ac210fc22184992356437425a8773095e1ce43ab86b702c2065c332915f23a610ec00a86e1230146ae24c87a122522b1c1df8665037e46aa8e9c8a323a611127b2c28d0f4120ae41582c9214a20642c68014888710fc22e86670eae110c34b905b1eca1dcc87e91c6a27310fc22e8561011644e40418169017618246104f659eca110c25d8782a3b3111486ec1bf21b9475e045808722721b9c61080829ecb1174221905b0bca10fc2b087570e72457c7b283f5062e0b2414691d59c6e473e5538c7514513d9622e84430d2e12ec3468fa11146474c42391cf1eca11128e9c08b229a42928e8c09f0c15473e22281bb037e182a8e3c84b154e2aac6448aae888711747d0843f0ac21d5c583873909f214043bc8771238e1a4c034844321fb44a4146879f0f4214c43fc4443a3961a447eb8fd921fa0d4c23088a108860ea28e3d1c7239644a48dd91cf0a622be657c87a0a39f44a4423860b239b06ec5f651cb9c6e47265538a2922922aaa8e3c561233e3f6435b800b08c6229a8e2cae908023a3a8e1d10f21cf38dc5538a29155629945f2c7a708b31f7c6174443825a1c9a21fc45d0ac21ce4221912917ca3e8487387770eea3c54027868d0bca10fc22381bb0362211422c813b2353045c7d1ca17145a29247d189fe97cb006c5f289a5037e0052873c443225246a487351bb8ca61e742c587f89f43177c7d050e7888644a439c845d0cce1d5c87385e50d2e10fc22c884b1b4a2aba873cb071f4213e422381bb1fcf182c4234da594a6320451f4be5803214cc5f244438e7211742b08667093e439c0df8443096a36943b78777108a3f9c36c8693002a01a417282df059246ec7e4843e9fcf06fc7f351c1911e2eda6d2c443095e36948dfc75722fd461e36c87010dfe429400a4da5a1ce06fc22e87390ac236948e08ae8a30b212c53a8aab18a22a826d2d0e70dae110c25791871b4a1dcc8c2518788ba110c25a856121ce1b5c35b8739233d3fde349806892f329ac5448a8b19962a32221d0e7037e11748c3868d1fee461c25d875722fe11748c3868d0d2e179425d90e70e7215843ab86e1229a25e40df8773088611646d25187a1ce06fc22e87390ac21d5c5838f150ef21dc48df8ae90d22470c8c351c1887e111c5db8b3108ce47028e1cf450016229c233844723830b9416451bf8eae461c87ed0fd108d46f654285bb152143f636b919f0d6d439e22e90fd21cd46ee8d88c2d22e146e651e8c891475))))) (q (q (q (ReplayFast.packedGroup 6 0x7a403480e70022481492587dd079631148b88be503420d041b48a1697cb3c84518492b8832198425e80b90eea1ddc3b787390eae24ac8c68dfb17c941168eb90bf18da022488f4fa78eea46425f2ca1714a2290c5f28a4e92572114495862b1f47188c8d44dfb834237ec50a492b900217ac91f865f0b6a013c42a885d12563e9c37381b3037a05040d08fa2925720049198729031e07ac06b9241246224aa20cc661097a02e439c84190726463a20cc66101721dbc20c91351dc6411289ad203100231e220cc0b90e721dbc3ba8661097a10646368089208b42fc88f885b0bd5106629885b510b6211442a885d0bd63fac1a680e5247e1064797865f057235c43cf466181721dd43b787391e2a2c1c330877522f62c1c3bb876f0e72411489a877522f61ce41c991d706a141163bb876f2276411489ac845227d41168eb83529f4344d451e4d8d94e2452450d4c03a41e2a420f6c353069a0e6407440b98eae1ce405c8fa103da1a5c58384f90ef21dc442591270d2e2a0c5148a530d222ba4333849f0016103c45391c9046e10c4195924b23760d8c0788c2d0c162a3a5d9c999143907b605c85610cce1ce43ab81ed0ee21dcc58385e50d1a212c5298aaf022e45dc4cacb4b14c909965158c0314cd07b605c8fa10ac2199c21f849f0eae30445558265160e29d434c905b0d1a2a842ce8995113e1e0c5578a530cce2d2c5328313187207b24caca75132a2a3a132caaf14a61ce43ab8779224e2d2c5328fc9086241148d041ed84ca11ec1cd81ed1b1a02245d984db0c1544ae43991a5145a2f545215071a34a488c5164bbfa1e20a1e439886f177e1e9c5288b4b14c502e683880b9110e0a1c1e58c1114a6450425e90bf1e8a2cc40a28a3f14ca0c948955141a2f6294c1e58663225b051466e512b884a0ec2838c0b91102221c14383cb0eae41c412387730cc212f44008f451662136c4539141109626ec5298a75155628fc5328a8f0fc60c9421284cb172e45d41d7883d028a197c35c87070c02335c05580bd068a0a9445450719102221c14383cb0eae1e0c5de88151ad61e7c2aa82731e8a440c5298a3f14ca1094792c325075d0a1e3ab877909723d14598923881730a1c3b980b91cbb1d5c42591ce905b20b42404d6d8c4a3faa605cc0b1993212c53a8b39950630d45474287850e02e43ab8e5d1e4a41c48c98cc9097a1ce459c878299931d5c4508cc9191644ca664d1391ada44ac5538a75155e2aac550859d199144ae859912c9adb3edc0718d6ca0e33c9472e875722f6460c803c6d70cb53fe63d388069fc7228436b865d0e3e18648f74b399f922ce2792d1bf1cbb1d5c3bc8c11239135b67db86d70c1a35968038722967b29440d08a3c92f3293c0d08a3a88bb3fe451e429794aa293433e8a46850f02e40448c6d1dc502e639c843f01721dcc4bc84bd1002359422e8d6d0f3e478c143865f052e453440086e71ada1e7c3018b3c852f227414b4d6d8fe63f8c0098ec91b8e250222ecd6512f2200405c87730ee21ce43ab845d229a3c926b2c979100212f405c87730e7210fc6b2914d1ada41c472e9152a0e3359404382431dc61d5c40c88150f3641c432f81b3225611fa6b6c773010e090c6b28ee3114635b43cd907122a7477c32f507182ca08340404f259e4a228c6b64297852e080c15c83170e1a11fa14bc29723ba0c448a985ea88bb2004792879f23c60a1c32f845d0bd648148cb445d8e0e1c146b64287a42e362c143845c9e4b1fcc7f1809900263b2475e8f25127935b685e879e9acb1b6c32f8e5d035a205440b872492f302e43b8917b1aca1e743d087f11dc641c205cc9790e7210fc3ab80b90f06198425e8801243247dc910889f04ca211c6b6865f0c0617ac0c780691b1a0c4c1cd847a9adb447c71a8cf484cb35b4132847ea44347dc91091e90cbd488688f8fb7108d48668fb921924761b9c9108603002217ac90180db240a01a43cd82e1059148ee8fb865f244200440af923ca44349049105219a45e16d48f49218a46f03848475219914248ec312871ea3ef48dc42340b9817220062988800817310fc39c89790ef2490c922889f097247dc05c86e70c12491c00892030cb202ec92580692432034c0c783a71ad9492e143924986120b22923d2411282371c49751f78112021c8fb87f9137a11fc0d9865ea48b47a491780b98172211a921c7570ef2212c90840b9897248dc27c85050e72197c30580b90076490683891b28adf14c42b7523fa3ee447a91ec069050e0c1c164523b9142197c392818723dd48e68819126a46b0afc20d497992f21d5c91a8661097a48e47e48c4507961e14425897b13e6294c53a8aaf15422aac2ce87e3086220143d98e911192344c1d7880b059a09fa916c84b245948e691784db108e450636b860d228119868bd84bf1aca1e743d0920300ca005c33080890ff148d64bc850509f248d442386d7228126a617f89a8a42b423c1d44979a2761ce44bc84bf082a44ec1e58847246e485406e85eb0c06197c0a28ac1245b337452952159f223d6c90a5221810648824bcc8a10eae12ec4bc922ca283197c8a0860aa46f02248fb86e30cbd25e68f48978a46b1d5c3bc84b922573f248955233a45e1b6c8fb865ea463068449d522f8a621b6432d5215a36641c415c9214a3671e7c4fa91b30ff1) (q (ReplayFast.packedGroup 6 0x3e443bb84991dc61b6400a866302c2483e00d84b30d620904034828505de481615f83c0a3ef0f0416d847aa3df1ce42598307a0d60c1c03451e9862211fa8bccd691aed3e463b7825d89da126412e865a905320a4390425d89da126400c825d22f2198c7718f91110d478e54185bb151d2fd65fa8a04a2f310fc276825d0932362425791790eae47868c186d722fd45e625a84af0e72006c00c84990cc635dc031829d030e3b8c7c891d70eae1dcc8bc8015228245fc8038dab9b56294c5578a8314ca2a848eec67d169545063b9831108fe20548df425d84ba13b424c866302c212cc8a0505fa0d60f02645c3f5060f0a14924425d89da12646c4905f0d62198c0b08ee3087e1d5c25784b509661e0c8bc8069002a0c1c12e83cb1fae41ac64551db885629928e1cd3f140146fe12082ee84bb0a1412e82c8a36721348d4c37306ee28628c8c2db078143ee14283c0a0c315f42c58836a0bf13b424c86631dc605843ab8739095e12d43b984b300d245e400a828506160b247eb83f504cb440c1328a3f14522f0c5324d899dc62004901801489db362405c84ed20c2417c32d865f18ce464463683bd0586022c87d514d94e22a2c89c8b96a0bf02e46c4906109da3934331914d077a417c3ab87390eea083442290ff845a43fa8c9ca8b1a7e2832830c4ed1b1202e421f919318ce41848c851939c9a3b8c3b7914d07820a3c00986e10db2127c3ab87770eea10628a6ce4d1ffa24fc7fe87570eee31d449744ed9b1202e48c984ed15e6196c32f908102ce0ef4161876f0a6249043b7853101061fe43cf44ed9b1213b48a69192a32b065479d514d887e02e46c485e30eea45348bd85550cb20f24835828d10b63cec0ca8b4ea32702e421f91931a9a42028c9d05f087e02e48c99134a0bf1dbc6c4d05f0172178c21f87571b1246a421f80b920be36248d98757237e3ff48ca51bf887e02e48c98d88a3673f6c32c8634a35345342aa9155a29a196431a83c9051a0a4c034819521da47848aa5197a1de464e32c83c2a2a7065405d514d8cc60ef43d04d89a0be02e421f865b0cbe4204298828d1b121dcc1e0828d02ce2bcc16191b2a2932ac45624d898bc6417c05c9081051a197c0b3865b0a6210fc3ab83c115e60fd416191491b3236240095149a2062502897c0130dc245fa880c7eb144943b64a08d011275417e05c85e30eae1ce48a491530ee61dc482f88870802100c6c5917b0cc60ef4106822d1c6e440282fc7392292454c3b987710172178c21f875721da39343318ee320be0a241e083f5108e401c370914d114644ba82fc1611b1645e470d822d20be44028bcc6b9232d417e683905ea1db196c8c88c6d051243b28a9c0b92292178c21f915321be221c20091e92321454e39c875722f21de48a991910d7239343318ee302c201a425e91931c36465e3708cc8a32708fc42386e10079464632d865f0aaa058403451538eae0a241e083cb22a5463e2158a60a2f31ce43ab8783097245e4726866302c201a414483c107ea470a8bcc65b0cbe31b40b0808b00d2090c7bf515387ea322e6458aa7155633ec55751498172319c7268ffd1282178c49d836d18f945068a080688fc31f8440351418802221a7bfc289041936361918cc49a2b29c47cb8a9c84bb09741774cc787c633ea31ac2950791178e05c843f0c6a178c2b085e520b6302e7eb8d1522bd178e31a85e301721ce425e885d1fb1178e05c86351816178c6634d6f87e63fc2663c739097a457a605c6350bd6037407280b9087e1d5c39c84bd1fb23f5c034836507820a247bf4635817210fc31a8561160e3f5c3ba8771078605a46c64635817210fc6b78c0b0a0a436c663885b0c69436e301865a998f302c39c80b9087e35bc7fe90db10ce18c4663513f86a604d41a6513b8cfa29fa132c265155d44be0098e1b1b120b7441b4f5982ce1b6c32e4c0b817210fc6b78ffd0e72302c3b787770eea3c54691804f00ca07b4897865b1dc6211442e8f591fde331a897cffd200e387433183bd0eae44bc116820d22e544be3ab90ffa272303c5388a8b1fc7132c3a94e1ba25e004a605c739017210fc6b78ffd16fe1d5c70d87710ee612fc03280670ab6318c86d913b1816196c3708fe30ff636240414fe3914642f487f88371fc6020a89dcffd1fb6476a86dc0b9087e35bc803884698c70fcc75c8c629fc70b741064e1b81722dfc39c843f1ade3ff43ab8d8d0f0612fc64e80650ab6436c1e58e1b230638767ed808521dd386e4508fe30e3e1b6487790f11c3633ec70e50ef8f3a480c3fc4d8d8e721de425c8fd722be0f041e187f5051225044978dc5003935be2aa8fd70e720f041e1915f02d21fd4146828922b119860458d6e81cf475c2f540b98172039c330885519b5198607380b90eea2c1c276c855110110668bc84ed13a2303c20c90ef151910666c682370996287a073c0b90eea1ddc3b787390eae198407385e50d1a1064422892a9f4f068450a89fd1f4708dc1ba843106b524ae8b88117148a285c52884cb046e18463f18752883321741a840e78cc212f405c87750eee1dbc39c8757083224ac0738fa7208a17aa073c0e70c5618447d140e78bd621140734be598a62852073c801247e197c02780e70dce06cc0de91a9073e0502073c801247e197c35c80bd0b6a226c919872903ce) (ReplayFast.packedGroup 6 0x6fc1e4517f8026004476d8bbb125d43a621f8f6f1b061dcc05c8c111d7a059c87487450452088432f86652052416c29585331f9a1adc4a090e78376439a874cd831ede3af40b3865f0cca14ac3a2899d21d201a40cc83c6a1d30b0c1e34ebd80223af2873c19701753fde7f390809edf1fcc7b74fe78d1e3fda727c6191d19360e29887f10f39307e21d91e893bb0fa44394995909625ec4dd89f3150628a453a8aaf154e28fc550867d181e08c46ff825d1856350c72784c50f5e2b5a389c22922bd1406114874489bb0b0c82d443f8ee6397220cc067183d0e961e183c705ca0a6215fc8b111ed0a765158aaf2336299a143c2c3083909764e88aa6826b00540b38664825729941f18a3e817309741438691025602e4257829d026a1a7424c8665108a1dbc3bb801902d6022424f90ef0eae1062143c25d0ac20a7426e812b0172126425781350ede1ddc00c8667087e1d5c332818d02d601a435b8089035a43bc143889b20a6219c23e82bf09010a1e143918c853f216c42a9052826b211c12e85610e7204ac05c801b093212bc09a8ae900321a7414e866502d60224043829f035a306c0a28691092e13748ce863d0a0203b41d2429f977a2cc43c190ef06260a7a1d2c757074a1dcc4538883079648b21d2c04f074914067a2913e8887287c5458307846e445209ac12b0172126414e8665003209740c6816b0112199c3ab813521de471a09ac12b0172126414e8665003209740c6816b035a13742b08069095e125c39c8667087e1d5c3b9813513ba2b1c56d8819057211fc874884b0407265452941358cca06340b5808701121fec8bf8561031a1adc0348c1b0cce182c38987110c32080c41b8fdd08860afc1a9912a825704d439c84dd053a09742b0843f02561ddc3ba8f1522f6006424b8665031a059c0348f650bc60c1c20088551d1d0c1e0c6801901da1ac402787570d6e2114862850120d60c1c00a858d0b1e1c4438b813b2306461c17891391015178e7eb81ec8a03199c276cdab21e104ae09a873909ba0a7412e8561087e04ac574869d0d22100474788a7060e178c27c8501242e1ac46c184af0eae308427645e3a2f612fc2dc8f65092e1ac4332858d02ce0052095c25d0ac210fc095806902c23f32095c135053a097421f812b09f2140490b86b10bc6360e8df858c8bc710fc12e8135025612bc90b85e30ef2018c39c829d0ac21d5c61090e921ce0c1c276cd8302ce13b4040412b887e097414e84dd0ac2018c35b917b097e04d43c18f650d623ce40b391d30032125c09586671fcd474e24b80630ac241ac8f78313002a163438a91498e2e11fa7f3cdab155e45245564dab90e621bc8dc8dab07c6474a09ac76f09ba0a7412e85610ee245ec25f8019092e19940c691d502571ce48af8fd901d204d40958fe6a3ab137412e85610ee245ec14e8665031a01a47b287730eae475287fc237143936ae51d8bd514c113766d5825d0d1a488482d829d0ac210fc3ab87390eea12d42dc80b9242e1ac479c81690cae059c42284dd2462163404190ff1c3548c635884dd0b1a004c84e9139127a319449f52218ede36aa90bd1bf1ec9483e01f803b0c1536ae12e86970cce10fc3ab84b50172178c6d590e918720f028dfc6571e7143b618b906b059136ae25a905b0ac21d5c1448fcd02d243b214ec29d108a36aa86cca27046e43628d7d06b078946165388c51153945e65228c51149936ae12e91790d2219846d5829d093e1d5c3bb8775237610628c1c47f10c611e28bccdab053a097432985610eee1dd48bc8d710f3a46bc91084bea2f30a743ba87771b56097432985610cce10fc34686930db21b6c3808703097e01a4877801500361ac48bc8bbf061211fc12082b905dd45e63bb920e9b571dbc14e4ad9948a286c4cc8a5692bb29345a58a5e853b097414e917912ba1a4435c8667095e1d5c8c2495d95b2097414e8ae922f2485c91d82cb05421a448d786b90cce1d5c2578bbd182225ec4dd89f315422a9c5418a7514ca1cac5948e4f1f56257437a429d95b245e48df829d095e36aa8a0c117167a449c62e8a449b571d5c8c1429da37e485c56c9179247609742b091af0d6e06640c9819700c6006c32a843f0eae1ce43b983c3053a45046d55217a35e45e435c8757095e33228dfc75704ba199c8df8ad9238d46fe8bc923904ba1c0437f85610d2601a4185883705ce199c3ab8739059230e487451af896a45e256cd17904ba194c3ab920324762b64333849f109646ba56cc25d0ca615bc877917904ba194c901856f002a1a5c56d905b056e0ad415c828d247612b42f281b3158e1f7435c8667087e1d5c6b5847f15b20d541b2884d14ea3c845474ad9a2562abc5208ad914cd45e612e86550ac210fc7e680b889db0a241e4425d89da126412e865a9f230cac72f4d778c563faa12ed2171f2213b424c8d8904ba10fc918808b010e48cc91884990036006425784b3011616d43bb91790d62198c6bb8063053a0c848df51798cc6226c6bb9179030e219c3945231a47248c491dc6e10dc6005291cc6d90db600528b0d16114c1485e90b84ed09323b8c7c88d8904ba48e424c8ee3002a1b849185239811648ce42286e6a27744ec54e52318eee48863ab849f095e106290cca81151a34fc50751f787e60e4c8fb521789da12646c4843f04ba))) (q (ReplayFast.packedGroup 6 0x49062998d831ede04d291fcf6700d148f6865852b0f41432e8658068a4773d1444252339fb63424295906a8fdf1fbc267874ca463416c840522da21e01a2910d06b239d485e049809508a93b260088ec8a3df3d144434c858fe60c4421d8c8508fd47a67eb91cf87860f040b091cea3c31b1c3648ac915c21a0c1f38872a39f0a3403451cb8d1e159a8e4cae9210140661f59018a36b03c430545f58aea17d424784d0a34322745d7c1e9175d06b60d69109830e07aa846c5b10c2a1c7a6e4c323108532de79a8794976f019c8464b398fd6293a429c52b22150a8e06e85ee84cb2edc65b414b84ca26548d082a302961f0c3a28c1110a61de410e822514ea4124574852b1a7622048858069114e06540c585ef1672197a429ca531452214c7128dc9022d214e5298aab0f8629944298425176e46d26e4c409196f08a45748d3a976f0b0c3e182211e8a14ac8244b4795d2221a12ecaa5153a3724402414ba34244e41518265132a1d5c6088aab14a647245538431048e1de43958a75221209743a78d131dda1314264814b196e1e941ea88050f1e1a742ce8513200e2a820a5c23d14a627cc4dd897b147e2d1c5328bb7112a2a842ce880b055a0c0447f8901119622ac570814b07ae45d25a3c32b22ba301c0d280ab15f5214e4438e8f0d22229a151d1a104ca1d5c15187a50f860f543eb87372272058434e84031d1e2d1c7ec8b591e660f1c1b28463226209cc4538c7f00261b6432e851310a61e4c5534c7f8db6197a5a3c26505460f54201869d02c246843e187a50eae31fc3bc8e8f2272212c5558a75168e1da45f98aa0968f229c5a3910898ff099415183d5080605848d087c322721e943ab8e37154e1cac63f83c6a343304413287cd05462ef43b9921096431f343488b20a1731a1c3428bdc99e314cc8c6900b087f19940c68f5484cb304421f8aab0fc609945298aaf132a1d5c2188d1321721de48d0822719e21d143d2900f14ca3cae1c78f2a99e329d43f18aaf154e4424665872b0f4e2a843c7851319e2401a8d0ca53155e2aac4f9897b226628fc6d288b50f0a40c45c48f250a9e1e940bc82730f3e1e84463853111f61fe4165827ea173304421f875704ca294c21891c9145206849088237147e367c1b283751422265485c4f2b844e3cac3a250b9a172467639b87c51fa542e63a290b904520884298904886ab037c1aa50b98e8a43bc114852b217145ae396874ca1b70db4518494186da28ca21fc43f0f761dcc132899521b61d141148221209214ac2998069182228a4529894102be036405d80f1108e0cac11b8107142244be1ba835e9273261c85c8938a21f03948ce50db84ca1dcc3ab8c11147e294c2188a2906d2468205fc0bf13b13c961ec8f249ea71cbc7a94c638d1a35b2559c377142d265639a80b884cb0a8c39b82650f8a3d5455981611fae467c4ca4ab3854609947aa87c70f8a05843d28c11155e28fc8de8ab320d6420433187990a6246bc7b4843b1d792ace5678a64932b198c3cc83c684cb44bc13282a30e6e1cd43ab89950ef2318c55991c898c7443c3ed80650ab215947fe90db18c5443e1f982bb1992401421e843b04863dfc8b98acd00292ace3d2910f109a346455950db8bce436c423512f84ca1d5c4ca8779239533261fa8ad4932b099415187a50eae3044553872b15561f7c557916b1912199c88490070a261e3a410d0f1103f4584567911884cb0a8c39b87570f761dcc3b887d10f9e2de440f882102c2099483591cf132a2b441d28d55087644ba4cad06b02c247840df843b132a416c3318f5b002a14da4cac6b90eae265436b8cc8a39f41ac0b0865f0326120c1b2884d239d478623d847f03c60e9a132c75704ca457c7ec80df0751265635c87571329477e82d865ea3ab465c53b51c789962f5c3a885bb21fd471611b8360a32f29a433e8a6ea2ab004c14c50e78b76325272eca7709962a42151c0b9054639743a289b12152439c8c6910315d234ec20180690a563ff470e5103858643f490b8d3aa1cf1dcc40a899d0f3d42a68e288809cbb439c15180b90e8a304472e8779043a089453a8ae91102437c443840300d2440c4a08af321522ce635c86d71671440e8df85270e16389a873c7730eae473c3b982a301721d144d88bbd0eae440a4d8cb7f04522ba2151c0b90eae26c415191971822439c2b790ef0a5619648e3915523a73f5c1e151c7a25206fc75e51979fb60a5445c852b0a621e7c10f80690ff205848948634a1cf46348738940a2ab15bc87785330ca614ac8aa9196a1cf05a48cc8af30cca43f4894852b0a6201a48738010a31b14cc24e879d0b1243ba45ccfdb052a0834298879f05d61fe2151d18d136244e41d580b90eae18fc3a28227182228a45558aaf154e097478d87a70e561f843c78791100a0a8c2b5853d091a22e28dec66710dd467682d85eea31b46343bc89b10eae47848c68779136202e4608919d0e8a08748de8af3128246fe32f865b02c2149c03451bd9fce45aa8ced18d017208943a2519982d22bcc79c83c30cca416c7f381990aae1ada8c6c7571362472a566cacd010943a605c8744936310fc7b78d8321d226c48ef8ebc936343a421f877301721d5c4d887450442477c7b78d83233145fe1c890b893633dbc6c189b122fd461e8de91a2a2ff2b6c3d0865922fe) (q (ReplayFast.packedGroup 6 0x24ac083882f1ece0a5c978d0eb19753d9e4958107105e4bc41cc8f67028a44ec52f83d319b93d9e7b3865ea5e324ac083882f261a44ec5448c0914bd44ee33e8b4b00bf19f402f8a5a905f291c52c882f07322ece82b8bb2905f481c5234107901a045c08388a51a4e493a406c2972255041e4958117249e18cc1d080491a4e2e4408387bb087e360c39f84e1044a143c40d882f0f3e20347884107988a44ac0838e1322752e4653e92f10cce2e42927d30b261a4c3c9279311a34a297c5a28a38a61f19f4895530d94164774500530b94fa29645198ef11409481e9038a59140a0dc453e8a591dae2812984c32b180d37c644d86311be14c1e45b88c711c623ec1958cdd10860ebc6ef89c5047a328a982c3d326070c945a24c0986560dc460453018982163c2834cc1912e16c4393871f03263f9c0f58089010e330497fc83b10721f043fd52fd863209bc1388207048a0bac17488390e3612028eac36706d62802828ca59140a481c53c832b06e22bc2761ce691d853d9e33284190aae41447b386b69deb45145484eef858601a25c8c65f028a2e422d0c96313b6016448f88c712062f7446f8a5918061b0c2128ef509c618cc7778a05048e074437c84530b4201dc1814ef59806475490d84cb10823bd42ff4b918cfa2964903832b172104be44c892b07262114434865f0cb64bfc0978fc90a5615642a992fca5ff18dc88f834f1f9214ac2ac85ad25fb148c418883b05c21fea88fc0b7031203a2097c34f025e447c0db847ca5f7210457b834ea5f327842fc52f794822d2c51752f5a5e2291a8b6ca6708ce45b2979cd3f14254bc65428b4b14b13bbe5428a1d140a3bbc52c52efa5ba4bbc35b52dd8aca4b72977c1990326120a96ec55d10754b462038f66a34743dc8d152af90e62a12740ca491512296c7408a06a52f4abc528492b829624ac941892b02963a768e0876f0eee1dd43ab9297167a1f8c08b8a17148a293474e8a42a52f21547474cf1a27245343958cf09d1f3a3c93a8f44a5072234941526f86de2fea5dfc88b173a2ba4839492ba5a2052c3bb8775132a2efc96e875724de4bac495526f82961ddc5df8e01177e052c3bb8775009e4b743ab926f25de4b0495f8b3d22e21f8c94b81a1142e32fc52252efa5da06848b352ed988a3e9c51652c1913618c40f4839f20a602247f752978b7628b47228a15145e28c44a9899313964694212900f1696132c66c87b30f621a1c42188c30bfa3c6c39683b1015622c2937c117167a45c452682970d8645e2896d12d0cbd47d63f18aaca33b02248fa50aba52e284a678d2c108852efe0a5919d132a1dd496e884519e249bc433839321562efa937c995233a052c42d8bb724dd4bae34686230bcd4ba6511899914bd4afe95f8a46a297004c8a5519d829621148ce52d39f9249ac23e519da33a052c3ba92dd21e246740a587770eea265496e875725a64b9e3ba885d10aa216c5db8fe70cb64b8638f85790aa616d2969d2e1229a1cac3d3919719964b4a8a6d14d151620f468a519d82964b744228cf182961ddc3ba804f132a217442d8cf1176e46743a28221209214c429592e700d2021c041926b01b2057c7f781110175465e8cb886ea5cf1fe494852e594fa29e4971c6c31e414b86546911314e63e5c54f52df8a561a3c32d52dd8ede052a96dc0fb06ea0d8296cc5bb188a210a416c8970ef61df4027839f03d218c40a087271fde06ec41652d794ae465c5a552d59492291c5228f9914994b4e5118f4d1511471e36191c692eb25d450f52d1908a052a967c431259b0dd474352cb8862291a964c7eb15154b1e3f58a70a58b2954961ca2b1332299a960cb9715b14afe5d98a58a57b1f0c44052bb857a0b0c23f52758fae49d295cc369147d44be07d912ea56f089416452b581fe0d72959ce5f151d4ac62c2853696ab2d5444352af94c6266451352ad94c2266451252ab95162bc450652a99a76197c161818b00d1086e11f821aa5471f1c95152a79fce197a952cfe70cb54a8e7f390290cb54a8639684a6887f402c20c843ea53f489451a443f8a66402c21f909e9af31cac6bc529d836206ec0a0529ba2262ffa94cc31308f14a5e5428a9117b2290294aca4721fe367a949d0ff17e94a463cf86050e894a3e33e887285e70f4c80783af0f4a0bca946c4f513ad4a2e5248a4521d62f5a08fc1d1023d4a261cd8480a50f46944384b6182a62d841814d898a663622887c063221d041e5488c0314b62d2c524403b820e00ea942c1d31865475e8eb85eea5071a442205281a28a2a3a93fc52b22692dde5bb85b70afe1e7293ec28d200949ee51e82e3972a283a105c2e30416091293cc1bd0dcd49de2168e62a4eb1a6c440527381c21e32938cad3110d359e0b08d67219547c68f88068a4df416c2f3526d852a0832935c18f03220d3a934c68f0b561c7a62ccc591101499e05480cea4cb224c444848303c62dba696c7571a59498e3df9244a4c30a341e3525f85ca0f0a92ec7f30f3d3ca600a8f28a4b741ac21d847ea4b3005c074525791923cd292ac42522b9494e7fe8988a4a329241928a34a49f29341928a38a49b1a5c2f344f5812e02444ef84cb09e9427e00d909ea4970db451c421984320a2c1645249873607a4241524781aa40ca922c52b1fb5490e4c4867d129135d68cc8d750021) (ReplayFast.packedGroup 6 0x347668e8a78820f21140834fdf9fbe1d8c3ad8a269fbf29cc3ae8a1a9bcf4cb4113827104da0c341224261a5aa285c3b18fde825f09ec5f741079256041c1308393025e226c6f888690c5a379c7e4868f0cb645ec2ac873c9bcf0d341a78229223e4a9a21fca4714f2281487f80fb194504be4958261020e0e4c097843f150a2a8c54890f723ea16ec5eb8a7700ba2a142dd8aa30bf213342608aad137e25fc1998c1d01fe284c3199057178a28ac283875d1e36127c4558c2d0bb2235433f80cc887f24ac0838261072604bc996843f18062a3449cc7e3134e277c4b38a4910e60f6c1ee8c8910de2a2c3d287b11e3e1cfc4618a1f04521d746298f1b213e1cb44c680a1116110fe495810704c204bc609843f1242293221fc92b020e09841c9812f18264ad499481150b764cb422487e3116a379c4b789af13ce0cac6628843153a1cb43979331087e24e44a486870d0a028456b5331925629bc82b875b099644343a94c138726304a997c75d18a533966728a789827304c53c4c0d8b8e3032996c2211fa9379e45a867d0d862e046f39284a65316ec9948a4d2657412c4ff5329865616ec4218921141610c407d85fd25cb1d2c1b152b592422a7a609ca4712c6276c4d18a7d15021f8c7489057143a43fc3ae8c531e36328c3968c12a2431f8c3ad92e4927321cc43783cb0f4a0d3c1a6873d01aa08a411084b9127104be495810704c20e4c09792d116f21adc45fc5610e790986083892b117e37c41308a5515222904509836b1f2909864958df1188a4ad4890892b1be2226c9908261145a27fc1b580fb21ce29143168869073a285c993c2371fe909864958df1264216ec13089fd25da40e4316912d992a28c2130c92b1be24c84622863f225a16ec21882611386252c983512da25a283a890c92b1be2311484b9121256b29e45248a35140e0f645fc50979be21eec2cf8d830e7a18b42d88f412646425a890cc4522424622896c43104c144864958df1264216ec6229121198a28ea890c5bb125637c421882611be922fe6228107225a29544bf89bf13ee2a145518a91148216ec87b91211dea331486e8bd7073a1cbc6db8aa914ee199c757805d0bf2284c078810101fe278431980491a420b2c88b81dd117d44b6495912d148e29344908a48a25b44b46018c81146944b695a892b0c7e44b42dd892112de279c54f8a39260f10c41ec9306a55f19f465d512d94660f6495786672259351e3198d46a64b287c3ae8442a56b041c49592b50f761cf42cf92ef2646045c4ff8a47052e43ac56e8a2ca6472264774831909fe20ea990ca33263f4b2c98cceaf14094bbe3198f6ca56b31148c4892b020e226495a839f1eda18cc5d88319022d2ec6977865b0cbe45ec5d8873d1c5a2de441c8d6905da1fea95ac1172137226418c839d25de196c32f8bb119ea31b4241873d03162de2083c92b020e29545488a672136459e6048999142628ac1cc9056a137041c5488a6714aa29041e68325150a16ec4df842106ce4ad46f5884316763964454459fa6323bda0b5c631192d041e083816b22ce24ac2cf8a4314a21f8c21592d5142e39c63ae8c99846e0dbc48dcc9918a5167e495810702d6459c375909b14c629644ad89d31336296c73885bb0656210c396872f25aa28643ae823719461d4c08080ff0996133c4f088ad19760bdc48d86850b3e202a84dc32b08620f4c84d531ba01e1e941958f1f2629459e495889718864c0c8b3921da43a296452d8a0121ce295a90ed2d51aba4874604899913f54c0e318839910d146960648be71c220d1a0b5c16b188a46944ab89cf132e43ac52193031459469631f91a52636298c52c895b13a6296c51785bb08624c1e43986870d0a09549839030a6374694622842521354c264a5898b13864c0e0148842a2131c94884865c82d705ac0834ef78f761cf439f917b1ded05ae4958c43112e05ac96fcc4514f2292452d8a35234a10845a28367140e18c47d28c97874221a20b5cc4525be4bd468390c502d6325c5218a59140228bc8d28bf882d7225c31888690742013c09d81e503be2de40b5873d003245ec583865aa5eb197c3328fe722f61f4439e52df8f764c6496f873d0e7e12fc4ce8ada9d0747541b889fc992f311464b8a2d1fe627fa64bcc970b7630246faccc51419325e5198a0501f64c22621c8970c5a16c443487270e3e33040f28fe708cf2c145bc82bd1075041e495810714aa2a145518a9114ce16ec62190f708ce3e5c53b85f9099a133c60e8999192e284c51588a51a4d325e2dd89f7137e25fc1958c1d1332325c5098a2b06ca089c693804904e220964128ba09887041c5428a910b76299c55189bf12fe295431f8a41064a43dc2338db7108619fc02e872d0e5e45740558e8297230f349814107820e37d45c88a4d052e29245228c4314a12e46495931b17224ba496ac39720ad2e46495913b172137d608392d51256041c6fa931a8b4329f453c8a5914d20f4c21286c31f2e210497a8de70b2e39a42d04df5a63a2e4489d8a890b760cac6fa531d8f761cf439f917b04520884824531b820e20346228b91261e25bc4d789e71512297c51c8a6f0b7610941b384c720fd4c663dd873d0e7e45ec112821d20914c5e8bd873ca067089c819531590861cac956531384422c0a7b3d17b105f480c30287a0820f)))) (q (q (ReplayFast.packedGroup 6 0x3bb435c91812692381441e8db91f2e29da8c0c83f06664cec9868db9262145b6395883d175e0ccc77681170efa45b49a4859f1552236c54e516d8666493c8b64eed948e29e453e811726164d247cb8a689b730ccc987444d8a060ccc2268db9253e47045484db99dda1ae48c0922522f236e41919188a2f329442dd8a55052e45e495ac775197548968a291819dda0ccc540912114d246c4885d349263d3bb65de86b91dda2924523829717b227fc8a6928a9ddb0ccc8858eeca29b0e7c3198f9ea2170e7c44c811706321df467c86e7037e4b52776c333177a3bb48a28ef5a44a2a42776d32114f133c600880152569113628186b9089a292487589659486273c4ab880d864610ac1b3897d06b60d742fc823d0476482a226c50322162594192880d0d720ccc77a811719e24d248a28a6b151a277c4b389a71512296c3ad859d0fc636fc1e68e9d0b7e096c8a691810e9e3bb41568fab0df211340fe9342a69318cc02487811b361b9c0de81b31a4133c61998cf0a68f004400a801312794cee5338b91142525961998a59150210944b2930aa56b004c4c4510b8a0620348858baf14a9442e281910b101a2ebc77a516da2da2a8a885c80d150a2ebe445876f256920364358333101a0c945d78e5f19c321ac6018b4b14b52ebe192863f14b2276c53c8a7d12c62d2c80784250cce153c34188430b8e2e24734814517ba198c46f858302a60674373492b8efa20ca281c0411256442c670933b0a062aac529863f0e56075c5578a8f150616ec4f9897b260d140e3958aa70f762274529863f03ae2abc1ec832515060ccc5d78a1101923c4c1a0834514520d9410783190e8209c441d850300994aa61898225164d2fae0648be717d60d125d7cbaf0b3d3386885804112560ccc670869126761cac5538f671a7633349544ce180824cec5578ce114c94c1625c8068a13f1a4c7aa4ce180821cac553872f0e5a294c54189bb13e625ec6708aab20361cbc396909f0f66403a670c04114a62a3c54185bb137627cc4bd8ce1213e032c34385d6a13f0f3419293430d0a2d2a670c7bb0082294c495910b15064c145088441064a0ccc15089d5213e28a4270859f0c5e16c4670534397ba230c45588ef01860d041a2837b042944f61578b98a21701045418a5312560ccc99d872b154e44f499f886b0f863d9c95681170e7a12e41128ae922154cfe55088db155d4cee020933395064a045294b738b5a2dca97cc0cb0cfe175a96ac1dd090144f6199913ca55b096c557513d8c7e01046498a52a2370f8c5a24fcf916a3f3a841c6eb13d121fe43f8d2aa09f101c82750738f963d92637c5bd21052f367e38c6e978f336c5e34b9d91222e7466890728ed322543b48bcd166143461ae810101fe4342377c0930ddd16466ea85908a8f025c2a34d758eea446a6b3cd6700d1355e0b48d74805300d40144c87899e321a416c82d1be106d60da913c90ff21fc6ab42398e5e08e28fbc43b23ed43b603390ec9817019c60550458bca41128b7c5cf22dd1aee33486ba9ba322746e84e0d978e3832939c62524e53aee3ea8ebaa3cb0c948f24c6f858e31ba62dc5b118b5075e44a81d69d07112474151478666451a815c08b20553e2629f8f889fbb17947ee4f9d89323e727e3c2c71f8d2c9e1cd8b26a5373c5c25352838126025422b4f678f861cfa377c1c90dde4be2740c6c51cef072437a42398fce08e43a74d838fca2b22649c97b13762a0c5508a8f147e299487185bb064a0f3421288431bba1cb439791751f56377c74d8dbc88831eec6c14107814a489a020c107250621140838441008224ac12dc7c30e7a3d9c39f40418882041c4958c07020e11046dc933312561f0c39e873f0972083c5bb8d6112f218cc59e899d0f3e1e842c28f410a1e010408b8a43142e0bfc649837b0eba096a6b0c7c30e7a127c6b08a47149227fc5f38a2c9ac31f0c39e873f041e127c6dc930b08623a049988be714020f345cc4cf1864a35848a28a5a980f1f0c132873e92f31f0c39e873f0972089457492a888832114999892b020e110444792d5180e0e644bc8e7719e2415c94d933f149d33c6495810726661104447888d180e25e495682271fbe33c2956c65b22f61d0a94dc3990cb6415c28992ad1af21e9466f91ee97670e645d98a589cef2944552872b2535301e62291890882041c447843112f2301c52d8a351cee4572603c441020e223c44692d5266610c4622934312ca25e42dd865f0cb60514862851307620f2c44387a507aa35e40c392ad1a4234524b2cc4514b228cc99d9121180e259453480f116d54d0e8898cc515494b5642281070882223496a810708822234447933308624d149a38a5b1512281c74093431e3a0f2c50f90f9844e43e29a3c1070882223444790510b760cac6fa8c0901f6377452f5345a2262a3450790f518394d0e52d8a89140e0dc4765497992f21104083887915d224ac9a0c2290e7d4ce653e8a7914b228143618c569ac3109499c4979820e2ba42208879111a4ccc4958d61167a25e408b933f942e4cf63ae8c74a67729645198367252911060838441020e24ac34d869d07aa2cfa99cce5f1d014cde078835ca66b20ec67b85b2a667041c445892b25694cc651c932b975227f296aca4d149243ac9954e819d0228d295ad2750f9a2cfa953c8df02a5) (q (ReplayFast.packedGroup 6 0x1dbc44c839310621f3c9698b788a07140c44c91c1072601040df81b308fa0f2c7c88a91180621ca2d0d14d1425140e02085030dce010435c85a12436453467245a180824b2c1958a790ede11044608a7f21fe2d942fb83628a0729f453c8899072606fc0d9848125960c641958a1d21fe0d8c68e914d14d21d8c8e344cf946a4b64519444d822e1df4460405f899e20f402086b903ae1cac02f8a49145a291c5278bd7148a1dd46038a55052e32ea02fc4cf0e5620fc41e81d700be140c2268e9d180e214c98a444d808235c441e86b9089a1c1c2d08a5f14ce3e5c490877525ad1686452872b107e10c42d08a9d05e62a8a2d0c431107e20f48ee897f13ee26fc6fe8c871a7e1dd483f8a1306ca343a281c0411466168408b8a3b1d3a096c9a48d6080bf140c5df844d00be1c1e6708a9080bf1dbc3838a5f00be299a383c76f0e5620fc41e87071e3e330c218876f227625fc4fb89bf1456321c1b7907e8e0f1e943dd900f1551140e5198baf0b41133e0eb8503145a29245238a4d139e255c87580410d721c1c52887e31bba307494585f913fe133c266934915fe285c3ae874e8e0f291c5df8a55052e1dbc978450383ae140c383882517d628d452d899910a6287a661ca23221a330a649d33d14312fae7c8850290a70e5c02086611d3a089c996824504d23e4c1a648258e0e010435c88a50b4220944298bbd87322ece3198ba78eea21a2590c84318724bea383c0410e0e2efc96c8a348e0f1ae4412885326921c1c96148538e0e2a445518f9914ed209638392f315211c1e7c88ce08b4328e4520867d25ed140e0eb8a33089a3a745d99050889b2a142268a81224229a43ba8bb3240d1136020863f0ede1ff45428a590cc2481c1cc8999265a28741229349044e09a42d0882510d1075e31f8503082a2a0c547897b13e6294c2dd844d0db61b6475e814b0e0e4a043958aa703ae2abc42993071555214e44e83110f761fcc4194707882a140c226814b14a60c945418a8f0b7629941e68dbf0e561cb43978aa710a621ac3488b210f864ab46c488811afa1c1c38581a10a1e01245f58a1090a7299421283cd064a26ec4f9897b155e403c5a5854f0d0e39a49a1444d882a294c5418503174e1cac553844d0cc24cfc3e18bbd0ade43bc8dd8852974f1054999444d882a294c199863f1925105628186b9089a1b6c36c8ba7107e10545248a47208e1cac396872f1a8e226c61a8a450c5a1dd479f8df110d2285c4ff836521a538163b790969a8f293c6e08a55148e273c4ab89970666290c2cf8d4714a13706348888d2579351e1f18acf20362f5412a854f2685167e6a38ee4882b1b6436d86b9082a4704199872b1c0a45142cf918107b206843bb8df1232621c43d2931721dd167e1998dc10ede167c8c95145913618b48b681a11e7f0e743c088689e0707a43188fee882b1b6435c8333082a1a444468c2511020f2c1638ccd082606445d7888d107a1cac8a291890b6a1ca43188f030f863cfa8c4c88d1cbe1f0c0d08d27232545163e1911092cb231c47d89c4882b18fc35c86eb12ca20f436c83330e56105477281a10eee45148c0ca91186a29da8a2c333250e1e9439e917b21de2a2c79fcbd714e13b963b7859f15161c0661a8a70882b18fc35c86eb12ca0ccc20a883f107a1b6436d862d1e7e06843c091450e1e1c04385918114ce0f345a28a1307423b928c0c33307b24a1c3d2873d0e7e12e47a084af041e089410e850f068a01a401c80bd02be066a8a2c7810c5a0ccc4348d2706ca451496f8a90a28b4bcc1ec91a52612280279fc72b0666097c3d287bb1552403c530425f8c5a225c3bd88690b622e4441d873f00260af412f822a9deb00a45fd4d478f762e4264bc77d192d2e9e5d390eb1b912e9e281844d0db22e9c8e0888d0d22220444282c707960ccc6668413032206545d78ef51a8e16d43948631228a3c0e1928f0314b5351e77a83251b7e16ec52d81a11a8e3c0e5a28a0687470e8c4344ef594b229e454087e31e06287477a8cad14d13bd66a390509cbf18b479f4ba7864a140c2268333174e381477a8e5f152145b66e0877b1dd9442e07d8a029deb0ccc36d86d9174e381477a8f63113637c40d0839d10d21c24316804d228a4274186848100f609ba77ac3d906662e9c70283251b82397c1928bf9140d3bb631685b11dd23b0e0258fe89b8337c40f4839f0c6245346e04e0594f23b0c8d887771c093b0e53c876f1c0b37c49904dc18efa013c7f74ba7864a1bac31f8965228a277c4b389a714b62a445a58425079a1a1434388430b8216fc2e88e69075e0d1446181f711612e4644b877b0b622e9a495c30f125525961928a5913b6258c54283cd16961094807854f1d851136281844d107e1ae44b291c11722265c5248957148e293414b8db697233bd441e8333022e2e44397872d107e1ae46e093490eee37f44908e049bfb20f46fe4dc18666045c3bb8dc126522a8a6e0c33311b625fc4df8a1317ae36dc33d91f91bba129c07a8dc097231ae453c910b2435230644c839d063233e437381bf1181259641e86b9172225945244b918cc21cac199916d1ae2045c5c88ce115162a443bb87c31ece36e6302879e97230ccc08b883d1dda1cac41f8db917224d243bb825b1a292e4619981170eee35845308b911be936e61998117107a) (ReplayFast.packedGroup 6 0x1249a486330cbe431409f40b39a2616ec17e85d3094e370c48480ff0166237c0aa442f9a2616ec7588b530baa37fc17e842e823f200c064837d023d200e5a985bb13861b0c406442f9156242494d42fd899a122c3a642bf813a16ec15f8a39147a1dbc5d792af14810afe04e85bb085e02742dd8b5312ca0bf415f47ef8ede3bea22bc161079110be4b789e7153e2ebc551838b86460d9c77a8dc885fb2ebc4f790f510190afe4fb90f710190276424805f013a1f8c424805f013a29648908a6907160afc17e42d3810e07c215fc84900be29f43ae8a1d224229a43ba86c31466268c4b1842f057e28143d287ff269225e461486670e7e1cf410e8c66857f212402f8a7d0eba28748908a690d8628cc4d18963075610bc5028979222229fc3c8832308560d9c5fd8b1510860b4c0fd8e590b8e0afc13e442f86fa074437c880308ae11541ef83e1085e49da17eca5914660bf4345ca1d06f643fc1918bfa85fb212402f809d224229a41c58a3314b21fbc52c8a7d140a07441be886b0d8618fc17e8c731bd224b44ed896300b224a4345933885fb296450282fd125b03ec5fb47ef9466276c4b1897922221fbc5df874c85fb21ac53e86c314b2276c4b1863f140a07446f482fd07be0164494868b0de90bf653e8a590d8628140e88de9048e201c17e892c87171dd452c8a33150a0f8c1c58ace925b276c4b188b711b2231c478832306ce2e641a082151d6a08ec067811517e91bbe93a9068813b28cc52c8a81175e2a141f1876f0dde357c3dd809c8ddf29f45408baf150a1bbc5e18a1c8ddf2a045d78a8517aa1a046a18acf0dde24b41f1913c925b091c36189a313b6258c4248ae1118e2f7449689350eda1ed42658bd716ca08ec60646ef95022ebc5428bd50d02350c56783e313b6258c1d5863f227a231c02c88fb126a24643da872b181e27443f78f35099a2fba216c2ff0eba0dec7d585bb0bf23c6c266880b100e3eb468a900918e6275421683290ddd34564638bdd126a22ac3db83291989343e33f8ce1839a1bd2661c52b248a3ff44c64c1383921be24bcc781269225e25dfc4cd174f0c8c215836721a104d62998134919f0c8c4be88430b8a171c4f088b10e9a1f944674b6786ce25f47d7835d241a17e24b2c67d17a91c2604381670cbe19942ab8b6708321adc1e381971aae1c1c29b801b05311c1e299829501010bce3168ba6852f010436d86d90726226c3b7829710d24c74384870505e60c4424082ed10710bce3fd870684c3075c44d80410d7228d45198261186a28c431687751e7e37c4976426183ae28cc51a8e05188a384c51d41d780821b6c0eb8a2d21d6291c13086b91492290c52887e3186a29143ba862d183a27fc1cc93030e1e3fbc1798049107e285c4a9c23724dd0bce82b932f142d098602086d90ede0a5c522931d04c10a5e3bd859e83af075c14b888d1d1d0a5e5df8953008220fc36c86db08620a5c17989df12ce296c548909d1696403c1e9901b1cd20b2c3428965075d0bce35c872b107a1b6461a8c1319c20bcc8b38a6685e710c435c883f1cd20bcc6614ce18eea1ddc56c4cc38e5e1cb44ad899b13a6298c66180ff115622c47e786850d0e230a661c83d19850bce41f883d0d722d2c80783d305e6199c3d283b10ff23624877873f028a14ac114822100d2020c06c80bb01e2330e300874b1945304e5388a6115521dd498d4bbf852e3e4452d8a91201e26643d28a1f0eee3c7a14bd051257e0e6414b495380821b6444b876f260648742cfc8970c5a16c44348fcb1fd1140e1cb82978eee415a0ebc0410db21b6c35c8953139628cc5178edb059610940eb883f0e561cbc51d8dc10b3e290451e83d31696403c3d986850d0e2f744648ed883af28d47c88a3280bf075c02f8a83151e28fc550814b0a061cac553829712422aba281c05f14a62a3c7c88a82899f0e3c82b444d8ef2415a16ec227265a09b214bc7c304ca43a4603426d84e209b416e824480bf017c0eb844d0726133c8e0883d00821ae43958661052e2a4455485031ae237f43ba932d1ab226947e486e7037e06cc23c89bd10a730749a48a128a070e4c281429783ae017c267844d052e01046b891c10cc21cac41e885318062a2c43787a50ade43bc9488ac70f3e14ac3028f1490a7214c0208d7107261ae45df8a9d186a29bc3ba93291ab22fae7e4834d045245fa5dfc0411ae2198435c893917ae34544909197132a1e9494849398eea248214bc1d700be133c8e0883d052e075c02f84cf089a24e439591c1107e20f4020876f11822efc6018cba977f1dbc5df914d263a34525dfd2af135e25bc4f38a0b1446321c218837520fd24e61c980412222140e3dd84410ede1cf4373931d097206fc7e48fba889b133c8e0883d00821ae45168a33147211345208a3d0cfa314495a8a30899f010435c84cf2382140c49c8a4922f2291a49cd1c10a06010435c893915222a14551897f13ee2ab48fa85bb1f2e321c53b805d183a17e408080ff1426133457d93490e9e1d7451549398082140c6b891c10cc22efc4ef8967134e29e45468c0310e621bc19583db07ba1e943d887a717ba2a2c4218e51252207cc05c8938977f140c7c888539502304c3ba912114d1140e8e0850321d6295414bc297148e20963b78cba8a07010428186e70b1615f43308707888e))) (q (q (ReplayFast.packedGroup 6 0x74c33e918b2372309c19b8db683a716ec52081059b1a2aa204ec84900be00bc04e896313b604745198a81143a43fc3f183690eba0c8c1ad8439086e3fd478d920b0ea50276017884900be24b483591cf1092017c017843b087a107c08285bb013a28e44b789af13ce288c794832306d215a483f409d805e11240e9809c84db24b491041d38d8619f42dd8f9719761dd45a98c271bba30ac5188a73019603243d981d2845f05847aa41059092017c017822f013a2c84082422f852a08743a4822f1171041601791c11092017c13686b9125a41ac8e7843d08763ca4298810484db00bc1ce87770b76470461a8c1d14de282c319804926920bf41368bc50e76143c69c8f4096431ddc49047498f8a4912117cf5520d63e2a082c65b0cca058435b409d8b7600bc8e0884900be2904551897f21ee27dc4df832317ae29dc6db88430cce19ec33f805d183a17e4396872f0e9603fc0808a1313c222c421b88c306b60a848408369269228aa017c02f14f21d245488c03020a2a2c3958a5b1512269c4ef8967013a00b4615887320361eb43d783cb11862f7487c8a1f046e08bc5b288b11ca2121c2ea47499092017c3a4809c820b00bc424805f013a1c2452d8503143e0dbc2158bbf0ede11043f787bb175e2c844d8873f213a059c5f7898d077204141a48b4697df12cc8d591e8977f08dc54687e30eba31ec1ad4bbd865e22c25d7c295164243343f8801302ce0f1c9318fd6877305a40448105168e0d2c8028d5507712d1e0b480bb1b02355a082c0d5020a02ea590c7f305264332574c3ff15d249f483e8083010211121dcc1692102466433283b90a5648fa58ac85906992ba65748b7f0f92359a57ac7cf19bd25e603280630fb51166110926c805f212402f809d0e9225e4017876f1362116400d8221160a01948cf83fd02c2432c1e1828f088a022429b912288b326c422c880c9363018c1148b04901b3f5c0348161074911663e7873d08b22032484cfd71fb20d3c114911f074911663e78458901b1554259856124a511662dd873d0aaa12cc2b08ffd1302490c65d402f92f2212402f809d0e92140c0178a59150229fc50e8a850f4e1d7422c402f9362140c4068a5f08563574017480d93624d144068908936322941cc8bb321e2459489c89b1153e2a74537872b195926c62dd89b10cfa2a943958b2093631b0c33e8c89230925e6424805f013a1d244bc876f08821fbc3dd8f6f0e7e088411489b123d23f5c03491ab088a355404080d91aad26c625c852b096615847fe898912923e6449e4979813a212402f85030e9224b48f4841f127225e41b2802f136229645408a1d1e3a2812017d10d005e282a4d8c80d0b761b0c4848c1d141d25e67eb91e91fb20d3c114911f219601a4149819701b21114383866292730e64429492d8f8a14ac90190ef226a46ec290866502d23872484c5bb0d8630746288a131272280a429cfd71fb20d3c11480df00d120362dd88a50cfa43dc60e91a3177a284a401c7c521951d2674783ff0e121d2443c869b0d3a2ba44d881ed1fb205a4802886316b20a148ec87408e930ffc5bf83d50fae1f640b090cb16b23ccc1478af508891c263e189b105f31d1405c873e813b027451a8a5b05f2300c5ea8a9085f3027453c8a3514b6269c4ef89671092017c1d58baf05f210ac19183670e122a2c3958e67005a25a47d78e59047a08ec45888f7118609f472a47098f861c24854887d15d20a347b290fd0cae0f12384c7c31a76362466190688de31d6c73646c1961e174e1938dc28167199c227845507961bc45a18886813b212402f80b305f202743ee87e31c2a1fac54f8a9d0f76110439f8f6f0f3a1e7c79482b702ce1c1c86787091aaa06f48a9409d9092017c05982f9013a174c5338e731241174e04e80b30ba619f42dd8965104a39122e9c84900be02cc17c87dd013a16ec8fa90f70ede45446ac87ef0f7611047b7873f158e1e7c5a684bf133a214c38444cd983a284a17cc7dd175e44e43e182f90f3a1e7c8bd828d052a2baa17cc7c30eea3d9c39e84b9220641a45a342bf9e720a6208fc42705f21152059c09d0b76212402f80b3145e047c15f8a190eba298c5d790f3093e1fbc217cd8d14c10afe3ab8a5f1f32297c51785bb14ae0afc31983a106464d243618ddd0bf2331407884c114c210bc6908441175e1c240f842bf94be16ec8258a00823f297c4e9895b145e16ec3618ddd17ae17e4260811f14323c6c1918369020208dc07f835b086e278208fca570eea03c407d8a01085e18cc5d78e61093e43ca059c09d0b760afc3fe80b314721b0c6ee8bd70bf203c451884c10eea13343ae811f142913363fe84cd142a2f942bdc36f046e20fc5fd44cd8b7628e43618bd714621dd42fc84c11bba03c408fc42f266102ce04e85bb0166047c3968dc8885f0e8402486331a42398428781f1097202242db42fd80923984288857b179e16da059c09d016616ec19183670d862fec3a485f8816702740598155023f279c4b785bb190e2e9a059c09d0166047a0aac4cd22d5047e2dd8b5306460d9c6898c3b0646271c17e40b3813a2d4c05984cb186a2e5c67484f50ea61b043968afe8167027415f884900be047c1d585bb1d622d4c97c863f064625f4689842f0cce19ec05985d9017a055494682fd8d8610ac5b341558742) (ReplayFast.packedGroup 6 0x18c4884443f8ede00bc0b392f482ff33c484e8c35268d01060bf802f109210540eb82610726226c02086db0db21ae449d804d139a2d1c7ef843f0a5a44e422185bb09da307463a89fa8a5b14b4380870305be44a424181e71ea91c0e23e847b03ce0b8416d8f550f3d1c0622387f9137a11ea296cfc9080a14ac3e2904882ff00bc29686d90db605fc44d87010e061a3c3498fe7123a004484e8cf1120e24ec6b385e30b76261a48ec30924b51c06017817f11362dec29686db0d721c044c691f7087624ec8b29139113643c448e8c251fbe446422185bb130130961ce91ec931b1b6c36c92390022004c84e9347003a3d8449f493b9be20e7c0f486311fde1ddc027491d8796247408e87771be221c48c987a724312476027890922ca261c8b7887092130e7c7814701805e05fc44d892d20d61c046918393193a47dc1149091069e01a40c784828e0305fc296892d20d600bc36d86d9013a48848bd865908760f1c009828d1bd1194e1e58bee82ff00bc38086911fce14b4349868f0ca6195436d86d9103e05fc48e8fd717de004240fc28d1eaa1e82380c52d0d7200bc377890921e244e40bf85031fbe43648b0844309da1e9c6178a1d186a286a276c70114fd05fe87884ed103e153c22e886d064639842158bc31f5e0d9c5cc81f508a2485c4749009042a05fc8504909805e1bbc29686db0d7224b404e917b0cb23814222912917de1e941e58871230d1bbe44686ef110914b649d802f0a5a226c6128c670d1e3f9c6b3804f258224246b386671319359e1ce8777062608946f8804d04e1319e32f865b02c245ec5fc885b25c12fe66b0873d0ab201a2484c393139a24224c6d0f1130e444c4378c8922de29fa4c3d1391fbe44644c08a7922222e5c5344981864633145458a7121ce283249ec32317f124ee017852d113624b4483900b097e08bc29885b50e4a1c7c0f3885b1ac201a2117d00b15e63874117865c920f24b43498fe71eaa0a3487e8f650cae46ba296cd67005e3094483852d003205a48cc8af30cca1114347808b0a6d14b60178c251ace241c48e865b22f614b449d801b04424b9c581493ba2f643c427688210f4a21b43a28e61041e2e6488c452d805e30946b38907123a044c2968e14923b00bc333868f0d263f9c27685e38452178a296c65f0cb6319c8df81610a5a35843bb829f25ce217442d804f03d6341c09f4907805e241c22291290f8e3fda483c92d005e46648e791e91cda241c31a81611eaa0a1c78a4907927626244c0893d003a241c4c68987123a1d6c3f184cb0b76372401487529cdb14cc8058fe71f8e3d92730ca6319f6298270ac93f127a00747b0898c9c0b18d48f48f39079237a63cc8aea9acf00bc04481670cbe19943478fe71f9a45ec0d8829f1ac31d0c162873c9abf059c63f4135826a059c8cc8635010104d604380890269356679c8fe718fd30964468691184a42a45bd840320d2157c58087250e3e3d6431881ea9a8f05a400880bb17de06548014d39927a24bc49f8cc38ec631d2620c973136627ac4664c338aca1f6a601c36b18a921fe447887e805f21140174bf7846e28625fad2e914992fc60f6816117df497c1e34bc59482299c4f68a2a977f20ec41882e106352ec6191911a975f2de439e45b78a1e14342ad85b6968f1ddc1cb82dc95f300f418f49b58cca310432f495586ce0dbc50a48b986ce2fc2077c19501dd0ee650c8c7514c1074e163841c813b44d41178662805f0274017884900be47040e98d2307e60e4c110822911721dbc44c91f707720e9440681690f9e2634460c4b30e790ee6114822108821fbc3dd909d17de0ee404048b9813a00bc424805f03a647045488c03151a252464e8a1f125a47a449c841f140e0dd45df41d3813a00bc8e08a9114f2300c424805f146a22e43b7832303a6230450f8369046e21cc1e5835b083e0f041e1899d02c22c120e9c76f08821fbc3dd81d31ede1cfc77b909d133a2bd421e8167235d22e68e08a91151a22e44a4cc89151522e68e08a91125a2a24910843d087642742988c2b0f4a15bc57c487f90fe2dea3a4c3231b6d0276017884900be470404e8d2307e60e4c11082290e921dbc44c91f711720e9440681690f9e2f3c39e8831096602143fd48b98452088422087ef0f76127c5f788b9129225544c483b919e125264a483b91e5122e64c083b916991d26017809d0726212402f83f3069e348c1148c9d238222e43a4802f2382212402f809d193a348c110822907260fcc1a788b9074a05a44da80bd18322a7c590ca9d267a288a4daca8512fe43dc4fb8aad155228ac4c085bb190e30cc3ae848515fe303a45cc0bd07e624b48e780690fea10f421d81970b422d347948c1919e116862988662813b00bc04e91c11092017c45c88c10b4228cc53f8a1d21fe0c8c1b48cc5136a2d922d0c5bb0b4228e46c68a9c8b4316843b78920918300bc44c876f23820c641ce88c121364bbc5d845a18b7643dc8d18c1d0b4122e63b791c108821fbc3dd849f1ede1cfc0e98ef7133a2bd4257906b200a2c845a3895519e222e44c44b479e5222e44a44b21969a260445cc43d2465074e44c876f06324c8c716883a813b0274017884900be074c08e8749950229fc50e875d21fe303a0e9c02f238202740e98a39153a0bf62dd8d8c83a716ec3618b531d62)) (q (ReplayFast.packedGroup 6 0x8dc1908b6515490c863ae823f07710a3e50f8975144a18045b28359198903be017892d01de1f1c7f390cb05261e647ac8444826b043c04e802f008218b43ba86ef026a1ac414b83210b5612e4288828f00950c867eb8ad50fb50a5e39f873d044208a425c880c851f44e43ba802f0c5a24e41cc806500ce1a3c2d584b9265a0c845fc873d0a0e090432d87a51afa48e41778273051e0a1c552428fa2720a1c530823f14490a1e3958790847f1d74617422f955a05fe515933d155104d649691e8821f140c04e40efa25243f42228fe70db6420204ec09d083e00bc020862d0eea1bbc077810d021e36ac333915b1abe1114345808b05ca04d443883cb200a1c3c00d913109c22fbc10f816100d216ac25c8506826b11743d3916f12e627ac1c58a60821f05fc087410d94ce2904515895504e103be01786ef00821dd404e810d08ea04d46d586671abe111408882e5045e05a480280ef017504d6017809d0dde01040868475026a05fe89487a51eaa058468c8bee826b00bc04e810f888a1b6c95190fd1fce357a086c62d00920e8494e8445011618b43c0804902d60e847f4871d1fdd027601780410c5a1dd4377810d013a012c1d1810f01163fa438a870b15e60a3a087c09d021a00bc37780410eea04d4121810f0a5a1b648cc8286826b043401786ef02690276086802f0dde01043ba817f010e044404e822f02d202ec0778bee845f021c045822f010608fc10e8e1a845f1bac31f84af0e7a35843d28fe7237e1f6c35c853b08ea21c44378185045e258c4ed8a5907ca3a8a117c1d3159e250a0e9d1c314b5027614981d3013a2df4041409d8a6612bc8c6909f0139074e8118d9882ff0104017810d0dde1dd409a810f0a5a1b648cc817f045e08744bc81d30e86349425c8f7f00d108be65c817e83a725e40e9417f959a12bc042410f8dde1b6c0b3810e826b04d429686d9045d04d636d8134821b00bc37780410eea04340bf829701161c14147801902d22fbc79c83c9083a01947f38537130d0a3e387828f07820f2422b816103a61cfa382c08b0526194c175870516fa1c3a382c7051a111c3e71784af01051c1622b8e1a852f1dd4377817f04860a5c36c91990e0a0a1a377c6910ddd1c166e0892d052e473c36c8531245e39b47e391991c3908be298822f0d26207c7f34287850e1c3c49d84af09721cec3828084927741043a1470fa0821cfa143c70f0e861cf44bc82868e1f12bc25c808508ae1cfc382cf7f0fb5115e4ce8457050d0a5e76d8ec913da0262138c32315dd05fe0b38d58821b1dd4017862d009205ac1d0888d021a021c7f7870f2332044c88b410d863e091410e8d251f2609c2020c02f10920104086841503ae0a5c130410d805e01040bf810d07e60e4c1a7889707261c1421e83f31a4624ec1108229223e3f9c1d28663125745ec3f7470587e62b4423e81e9223d04360bf8041021a10f421d802f112e1dbc49d804d0e0a24ac36c898d0b0a260467b87d116f23f9c0f3880e925724ac678498d8b521b6441c831708ca3f9c392492b9f6242749a38edb1d9203ec064836b00860482086c04102fe04344954987877a198a086c311005e225c3b7810d16e20b9c82f492b808224ac0bf802f112e1dbc6f8804d0e0a3bdc3fd86d90b0a26045b88cf720d6342c5bc4981862e4a92495c04102fe043601788970ede37c40268705021a16bc835892b2082333a495c5af20d61f445bc88271fce079c0b08f7d0335043641c8831062e1f3c5bc8fe720d6079c0b0819b0e4a1ca423e8c7f01d6043436c8d468e0b225c1ce92fd1dd11a2e52c868b1465194e1498ae488873f3432f41ada25a27f2087d199021e07040ed8f3a82ff00bc02088970ede06b436c86db088605fc4c386530e0a323c16f82e516e220cc3e890ca8e0b1c140b0911f16f2302c03485af174a2dc2382c3c307923f5c16d8b708ca71b6c3b7889707461c143298c8f0e070b7c41c417f888600bc0d686db0db21ae4020876f112e4c0c77b817f0ca6323c16f883916e220cc37f8b7902c2198c8bd85370e03006c71746539f86194c0b08b05050e4102329cf3b07921a4c147866322f638ba221c02f035a1b6c36c80410ede225c0b5804d168e14b41878b710e0205843298041005e3f0c0d686db0db2225c3b7816b009a2d1c2968443191e1c0c4954443808200bc7e181ad112e1dbc0b5804d168e1b6c36c852d061e2dc4380816108861c0e3d28702928727f469f8a348e0721c423aca670856455a221c897128624aa21fc7bb1edd06b6020876f005e225c21f8443011616a422284750e0606b43498fe716f233dc15a920488eb16a43b7889702d606b43498fe716f20c5467b41ad8e4a06b432f4443805e010421f844308ea1c0c4c08987131a1a3c3498fe71842178a4c6c89715e626345f88221045246fc041498d9fae0ff42d78f5c930f42749a38cf121ce3ec24c0c7030ede3f0c44b852d07464bd40b08b79160a1cf4143899d22f60f0432d871121491c0e027876f1f86225c318930325ea05848628d0716f22c1409d873d050e26748bd83c10cb6323c22282df0e2e20e223ac02f0ede225c0b5804d168e14b41878b710e021a4c23a4701861e1dbc5bc8069125608944fa826a8a5b026484e8fb109db3fcc76d4443912e1fbc3dd917b24822c1c25f85af0e3e) (ReplayFast.packedGroup 6 0xc847d8839f0c563d0e3b788689abf18b46af4f0386ce0c8c7814d5f8ef63d0a599d0c10bcd2afe4278b33157e0262599c84b0eae0d9400a8013002200e401e8abd0ec2357c599892ea09737c444d8d3d072621a271ec063051a38f27c0c7c71f0139962e28e64a08f2a8c7ae90469c8f412c548475181fe2bfc3a987510fce391a868c1990d6943362ad85610e4942e63128e98a16f031c2eb4f3fa16e17b279dc0e51f7d20b62b08353233e1794357429f908a37c40f4882d1212022414f4c3b86563cec61d8a1e9e770cac61d8afa83d73fa40448d9b0e3e1c9c0c981ea9e7316242874c6f913618b479f490d9f8e06643a285610932469c03443379f8e1d12002c5bd05ae21bc2ea82b1030215345ee88b700b22364486893718de001406683371e723cec4214005800a129a637c5bd0baa153425087b51e72033405380a510861e1c6374f398baa15346ff8f39115515ce00280a518de19042b9851ea1531f8c3ad92e2a13f158c598509b932a4baa84bc1bd028142062b086b2a0ef188c3c6504ba096284a82cca5f14163024526504ba096299a82bca89152219b4543504ba1ee34c669887f6a08f284c5338a9b03a2410635e86f4a0470f1c1e081b7191d3ad620f83c11b3d33ae6758eb514f1367e21891e686c3367c8db8360a00710ac52e4ceb9d6a33aa7e7ca071512315c52d4fbb94ce19cc52c4f9994b207445024f9381160c6a43ac3d310e9055e0ab91688fcb08dc26487e50ea53e46818922310e13e3683483c29f1728e452f8f87885622e220ec62b08391f2e44287cb19a13e163e68ca69ef313142648aca99c319bc6704f5d88ee2a6c551866915093d664468401910622042008cd09e771cc43da4f39864e3cc43da4f0387c60d0277bcf4f1fd63f1c83c4ef59ea2038c43e8f45096e17c2778ca49145a34344ff4eeda5524c12773c06907aa337a5c2ca8515222a6c3348b849dcb1b0c784420787360124103826e9db3078c2374ec395562b7c5534eb19d6a3ac42eb4eb58b7a16ec5434de780920e6c3bc8de69d6311dc3348a9a9d3b022c043830d04de01ec23c4e918032044a747c57f0b161c9a739c0a703022b5a736c3931b29398e3ba8e618c4e40ea729c0e5073218ac82c814289ff38b439e808b05c213fc4184e2d8e7a33dc41d84ff89fe38b270ec88d110622043528f4488531d6c2144e15869e3f6407282c500d138167aa874504520884824855700d137a60ca83d49b8304a430541a383463b9a6d5c2ff1eee0752226c3950899359e1b88a1093731f044dc88329abf00548a54d598f5a1ebc461493f802a0044009893e9a8f1ec47c641d583aa115203cc2ff046601e422a4cf1957e298a674c1dd251133063b885b283db467c0f649e593ca0332659c7d11069319e24f85dc98c3054c0fb83b4964f22d485c8fce840f2c9c103824498870db451e4c2582a60ed2610c2b70531305e113839506992fc610782f8928f00dc0198947134d2e963b2876714352df682b8a2696f72c145a3c22500d11b163628f84879f485c5c68ae1079e113a586c7c321d23d9a20dc47b090241ac7e482c70322106a57dcc1d13f52bc6261884a95cb29f45378c3515112b5623f812d08f52b367bc847e95632de465349f9874e11e24f5d147156228fa4dec77920ed26d61b6837913f926b61128268931b0e6c586498784421d124c0c84b109e0db455b4975a32a0f0a4a1c1c71cc524ee24d8d7c8a8b152c2a286f2925b012c28549078452394a406cabd15591c764658e908e2b21041d8470f957e295a386c6251359130e3ac875f14e510a626580fb11fa130c674883d1082171c3f2875115e210a457d470b843e1cfa382cfc91fe11c0e1ea8069110e0b0c39f46ef88fa48d4240468ba0d60f0a0b2c1651369178e83d884e8b3f2ab45158c2f14cd14b68f58a4c86130fd4184847888eb07746594461839e114220acaad082a298a0f7c1ef1fdd115e7a085b688870dec4fd41ef83de063c0c985ea883b035c2f64415941e2a7c60b8a50877329545338aa314263bc45204359817a0482190cf4d099620f447e42bf960638bc1158067097d074e0e98a58852f10ac533428f857e0f22136c1370095098614687c10f3d097e5f78d5683af223c5bd41b1897241a2087c781074227e2077c8970efa05aa04ec845008300bc4248041013a10540eb8261113606c204ec02f008218b404e810f1f3e45343bd85b107263bb436c846101dd043e017809d1136010408781b187260bca087c02f013a0104087843b087a107c44d862d1e7e0bcc1b281b10db231841388ec8836310ec21e84611f0e169c483801500260044764801d0eba45ca09ac89b0c5a3cfc6f88ec2821f00bc04e889b008218b479f87751be2012c13680ef0db21b6c7f485ab0e1a41ac23f83c105b60ad48aa40ef8c5a226c3ba8f3f24d241ac221893b07820584257899d00d2332478a409d805e0104316809d112e1dec2d8886901de043c2cf93030db23302077c0ef0db606c4393410f805e010404e877b112e310c36c86db04be1f445bc8fe702c2397c0c883c281df323c3818444813b027409a80ef008200bc377829712f2043c7eb87db0bc60aec802410f805e010404e810f026a03bc14b87a50eea18b434785ab0972156428384c10cb61ae414742978eea0a5a147d139051e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30d4543453d8c8219249098fab0de61bd429e90eb08560c8c1b38f87163e396474b8dba9367027473c884519d63394693921a92e70c8c662897313661d2454550f394722a245ec8a0aa1d328dc56e8a089da329a453d8a7d1ee629e273cc09d1da1186e04e86ad01d2199c08e839d07f234ac44785650d5e064c24182f10632186c51b8a93152e1f8c3788a6d108a349c5438bd91411186e04e86ad01d2047444783f90b7a186c51c8323198a2c9454e461b813a3b4408e8e79013a199c35680e9111e34ac2b283f9073a1abc0c98483063216f47018c1d147a40e451a861b18a228c273cc11d0b7a027435680e9111e0fe473c89fd064633145928a0c9cf3047404e86ad111e0fe469388451b4603a473c90e921d728c461a8a34a1d316f46e44e79911e1cac5928e79192229c2873c6990139433e1e18cc9201706340344eb18c4642542f58e991aaf036c0404c038646300a38ec6c90e392bce8058af301011c1e6838974818333ac5728eb12435007e2de80610baa405c06380c1003d110614a83c6887f11043dd843f04c21e743cf801d219e1c1c57991c9032e355a7f8cff101c63f2425b85ec9c831cb472050d3897626f2101c203155d42568269094a13b06bc390506d8e7e1cf411484bd00d1410e072901d8d4617aa7fec43d07813f8682182e51c4710f400e4083912a0784711847c810302040414085871e36547e491f081070214041801c9f6303942f74f71a0d610f423f4f5983d218bc4c64f37950619cc54c4f298d9a2a6a77cc895166211f276dc873155d3b2615a831c9d7b188474f403d8c5e012401e4e299e6e3cba70ac62515c51e1e336883d10de1e1c3244dcda0b6475a6d0c033006a3fd25adc39b16b5353e3bc8b749a7316f480e4c5f88020f5435384031109312e1c9889b10d12be63e18ae991021cf4573c561167d21964e189c713e6349c4eb4457910a1a9c6a742a381161112074c2a301d2006400b8abf1116223c4468ae707fe43e4432804b108a2be45f783c315d234ec3e1885510ae111439e808908ae2c1a57ccabf07fe03a405b8e2895d30ffc1e383a500c6019c15d86af16fd21960748abf07fe037462f834f0452219466985ea854703a400c8017157e223c04e8af915e63ff41518ae91c992fb62e18c1c975329ec68e8ca881d32fb40748b7f0fb21f0c1ff8ba9157e2b9c88f83a510b227325f6c3ff1c522afa5d4c0e916fe2afc1ff83d50fae039470a885110ca2d3639d85f0962b158c2f3486390ae49320f6c5e70bd6158c3fa40e9957e2b9c1ff887915f23dc40748cd3056e2c52074c1ed056e03a40cb8e2881d303a4034834f0ac2218c39e4af98d2e0272573c3ff07323d3c1a6834f013a037c06a8ae7056e01a457c88830aca221257cc3ff07320d3c06f8f4f013a0354573834d04120adc4478b4d010e0a645698af900d20224445852918f12d360b68bef088a0f0a57cc085010602040084ae787fe41b47f04abf87fe220c4428b2507aa1f640c6919f04420e924c4c7af07d221c23e5c7ad10dd13b62a285d481331f0c77c4015802a100201ec5b10efe143a01cc3190efe339a00ec011157e3af200acae70f95004627680990856004c0088015007a007401c8ec9125f0dbc3f189238eba246e11b891a807f20fc6294039807e3b6c276803d002a004c0088039072e1ddc57c403f908a42742768099007e3ca400a8013002200e45f68923111a2d3449783231e061fdc05e8fb1074218c409f492f89da24bc04c492389da0264491892f9d920dec19184ed013210ac5778ec8924700fc79489231f621ddc0b5492389da026421588451d5e4272286c7770f863d6412d44ed89da00fc794889b108a42742868df110d23ec41b2839d07263b2476d857b81f64c9a286c50d0eea4d1a286c03f1e52211484e801300220054625901f2136248a276c845213a004c00a8011007e3ca431189890b7618b49a3809d203a373201fc4ed268e1bac2868845213a00f40098015002200fc01c85bb1312189c3ba85b68a1b211484e86c309da4d1c3758845213a00f40098015002200fc01c87750b6e18cc60e8fb089db211484e80130022005401e90a9003900f6422801500260044276803d268e1dec01c803f0c4e12ec28644eda13a004c00a8011007e00e401e93471abe3ca44c484ed0c662ea47d844ed802600540088989007e00e401e93471abe3ca43bd850f0b1e027435d8dcc807b00f400a8013002200e4625884509da3ec4315857b125e03bc69c457b908a4274265803d013215ec7a544ed908a427427683211d9113b63be8c4b007a02646988f29112e188c434839709d934c63618d309a730e840f74c4b813a3734422901f213924fe2de8c4a807b1dbc01e80150026004401c8b3521a63b6c1c9889910d2211484e8da1268e24fc18b90e7013a416c3118d950dce01a432d852b1a71439e9a3901f1b99368601e80150026004401c8b3521a63b6c422909d07262264434803f1abe45343138f291f6202746758da1183924fe01e80150026004401c8b35108a427444c8ec90ec6132c11b8c750ea624fc3ee87bb10652cd63be8b34a1a7439c8698333002600543b782bea1cf434c04e8dcd002600540088989007e00e46af914d1e521b947d8866917b2427430d920ea1a73b24422909d21a6398c9a350d39132) (q (ReplayFast.packedGroup 6 0x29cc6488e74921312c41118a63147a0d9c191914b0eee289a258c2dd14e6211454684b11be22a7c4848c91152d242620e862b073e12c425a84bd108a0b745398a8d0996088c270806912120b141608f55154a44e43958b971fbe345c5b2490985f21c2c1618225056e02048028b3c89c3038434c85ea896310742588995152d12c64228a8d0c560b745398777009e0a7c6488a9e853f21141cf829e883b18ac6fc862b0bda038420e429f83d2242484b829e883b088c20e82dd1fbe289c51e90d91eaa1d141078b12883b18ac2f38bc90eee358484c873c844718ac07185ed05ba06bc20e80e3073218ac81a8f4f1586088c04084b10a7a01a220ec227248d06be0718399009e394c0d784bd1e9e3bbc1a841af89c20e643158c71035e1074858811298c7398c04e42dd85ba0e7c5d982dd111e226c5568a9f0eea398c4228a8112422a3216ed1530f02012469383a114c6318c54b82dd1cc6211451e8a81151a0c8c6da4c63a2a6349c889886b14c618cc04e88a518c61e3451e80bd1e05454e513823714c64a5c88990550eea3ebc51e89391cc612e4540809d0e7a2a5c8a8c7a51fd9453e325864902ea122456b514ba0aa2bba889ce75155a3b4451e8e630be6444c53189ef136e25dc643905506460d9c83f4db5936e25dc3668c4d155a22346da8a9ea28b18ac431869719ae038493850ad87c60cfa26ec3970c56038c7f5914f09ba0d42772c42b145d05960b2866522b242b20b2c01901120592431c86301392ff63758bfd1dc92b0e1cb8ac2a2770654161834b0825218e89d8cdb10c6411442b8cd690c7218c66d513d8d861be289dd13b10ae1a5c2f390bf02c212f41ea90d6a277336c04e4fc5a0ce334c3ec8fc4a26b223462f442f885e28ba174c2e9048544b63758117167a29148398a4a923728bc50a8e450856246a853c32306ce10ac086835b07c643fc11b88730ce62882236d0c308da43448534443a25a280422189fca25b44b41c0837d143144b651783871429448e0d089fe9d073a0c8ea8a2ea0cb146483251218d9a288288dcc9513f5445e7a68a34a21b1a94598510994b6287c4cc8a4898b320f42e18a6d1e9a28825e8cbd10d4231645714ec78cd23b1a881c089010e1fea05dc0bb01012ba65458a0d1a7e29fa445c7cd0ede222c5744ae795ce2202704ce2d1c121cfa87ec1e9113a120a57ac77115e943e625a8744a19f15947e390cea1eb464418e504f83d2224c1c884090906413c18b8b6f19a243a2600c1e90c5e1ca2586c6a1180120b63e18991161a20b2740c82d0e890d561ca8354879f0dbc21082ff0d763a042ca859b079e22ec564804704660942875c37515dd250e37a89430de543a62048fc1912a2222672cfc108ae3f1c70e416b911a05aa3e4c7c919c9421600d9312a0e71af46284f158e7a12cc0344ed18eea048c47a84111b753a5e0df86e69877357461d4e79911a38746de841107a9382e4408e0b1105382627f82bd0635381618d8834905b20b4443400b957e1f0c7e08b25001606647024dbd910622143ec8cd0838f036404041238fb24d0205fc381024604840e380be9b770e648424ccf8f76333a6d9c47d09060b7c18e4ce58f862c94440819900d20b0c4868f1496d741a469d47c98f9222045808b1f8ac20262575c73d0e7e20bc4ce89b39f3a16143cf40d18246049405180d0934f1fc43f9801c92e740a477148f58eea3b9a30dca0f193e2a32151c089054516de51b8fed146515b65678a5c8ad71e7c2c287a08a8b06fc00e453f8ac217b229ec0e1033217aa270c62b0732038c09f448b95a644d42aa870283e318cc0248781222e348400c81f1011213842db42d3908a0274356853d1116186c07486671b4633ac169848b0a7e296453e8c57140914fe6d183ab21d226cc6dd83ab17b22d4c6ff8c2d128e17e45078a01161e15146d9853f0ba63312245c9fd1472315c51742d3813a33ac356853d1b46222c074866705a628f451c8a350bf6314437a80f116d628c2169c48b013a33ac356853d1116186c33383ab05a626cc3c28ceb1b4625ca0dbc3c7078206dc22242d387422964540836706463b445fd8f870f020124319822d01e20504169831e89170e8404e8ceb0d5a14f46d1888b0c36199c2458a5914fa29ec5408a7f1f0e03c43248c510a2629a48398781009218cc690813f031e3b9a29fcfab185a37fc58786410c923eb42b5448b87560274333861b19d626cc6d1848b12d6278c52e8a87185a17e458786f30ada2e9a245c115064602746758da30c36199c2458967134e296c1b38f87108619043248bfb01560694081849503fe3822245c09d0cce186c29e86ad19d6368c43e887901d230b424f848b14c2190432481450a263d942208aea89170eac04e86670c3633ac4d98da325f237fc616832310861904324848b0a7e15ae74086f302a215ac47a49b39b4626bc4b78a9314be2a247c3832306ce2fec7fd810101fe07fc4b486410c92054424a8dbc8a7b027435680e90cce39e442289b30a7a43cc6938ae48a7b26cc30d8e79108a14f4333809d0d5a03a458f8ceb19ca28d46ddcadd140d339604e86ad01d24cac04e86ad01d23a0c333832317b223a44c58748963f296c5178bd9140114f64d9809d0cce1ab4074861b1cf2211467583ab1a4e14f452d8a57203e297229ec53d14da) (ReplayFast.packedGroup 6 0x21143568f5d19d62bcc83584df08f2341c18e82db235d2bce9658cbb1c010b7e225841f021a004c00687c30f4a1dd416f8af31be2076c7004af38eea112c20f810d002600343e187bb108a0b7c4d2d2cb21ba200e6228fa7100645c45168a4b0d9f19cc5ec42df9eaa1f148358d09078638bc0ae82de8897398c3dd87c51eaa04342668013001a05c43e187a50895133644d86a30c46079c367444b9fbe112c55691f514ee2fcc551444b899a288c513844b143513367ef84cd044621147d044cd899a2a4c4d7896f13ce29bc21b843910de19dc4d28ae10fca2b224d2c2fb1a5d13362258d1f14d9112e437866d21523b4a086c7c30f4a1eec0068013099a3f7c225810d052e367c82a841f20061f8c2158a1914ae08dc68f8a5f134a3f8c52d49a59eaa1a8c3e38bcd1a123ac2086c10d134a28bc50c89cd864637624d2c955159e246a225cfdf089604344c08955214e246a4c0ca5d1f7621ba225c297200610ac22544cd8f761f0c0098e6311b600343d284cc91b72ab41118a3d141e298c5d88a80901b41c443847378eba287a177c29305dd186e51b90311495167e2fd8bd7221514b63518eb089bf066c862813882af35745008375143103665058c1d15110306110820c8027030400985030f8a24e40068f550f861eec3d2884501b2055c269c38d099b1f8c20a875d047e167c52e844b9fda296220aca2b143a3fb4510415781ca1a8c3118b4d22bd036606087c5002624e43e18fd7108a391c0068f550f4a036420a83c281b3004c06087c512721f0c7eb80d9108a391c0068f550f4a0a8c22582930f3211140dd8157010213348af80e503b513363e18e47001a1e9439d8737093a137c73081da889703043e2801312721f0c7eb88451c8e00347aa87a5078e10560c68f3b03b5036614a82211a1244c40db40c18026140c3e289391fae1f0c00687c71eaa1eec73683931a4649ac4e6834f0e760b7405e80d90fea226c04083c707861e647f08845093a368c26980c081b729545158a1321ba4b32009c7c31eaa1e9428180130cce3f1c0cb834f072621bc9624013801a1f1c7aa87c50f861eec3d280131fa61cec7d8926b0a06211467580db1f9245fc16e889b1b46076c2668a9085bb120c16e847c83b73d7443740db908a367c96281db0d72368c20a858f0a5a036c3f18871100a20243ae844b143114b642282230719105639288570e41076e4228871079636ec8b1900f03a5004e28188450f8600347aa87bb0f4a0d941cc83931f96217c42e88591b3e004c821838d258a036c2c781eb0e3e1ca484289a503b61ba21c6c61b152d036e3f19295100a3fb4017c75d1441004e3e187bb1b3e1e9472384151f4a2fd48548c2b15b2398494a400d9eaa004c06d838d005e439c88780e50e7600342f5438d8f4a1eec7aa801301b614b4406814b0f8e1f14427884b0eb20e32406caab15421f8c6158a83221e12ec7ff8a748a5b1f0c3dd880d155d036e3dd89810f861eec06d87a50a5a2ab45289031147914b629687c30026036c04e8a83155e294c55088db147d14b63e1801301b61f1c3d2905b0a5a2abc9008a528a5b211477f89f90a5a25ca4fcc7e321ee2a4453b8dfd195925ce5228a4d21522922296c7e31dfe40c42968fff1461062e7f389728027004c0c5438d86ca2df41c4838d14c645fc50740138f8e3f9c7aa90070dae004c32f853302bf057c040425fa65a071c1a7418b81d6211a009c0eb0f8e3f9c06d8f550f8a1f0c3dd90070dae48bc81487990cbe004c3fa818b030e40344508af3166e27e4110825e93f308348bb82e9210e27e259bc21d23fd2bce80688a122fe186439085b504be0e6c2374803a24627f22d0c533096a37322b7d1a9109d097e6d4912681d71f1c7f380eb002e3ac404e40eb9eaa097c075809d01ca41da12fc7c70f8a1fd483b809c81d71f1c7f38f550cbe1b5c04e927320ee3d540c787c71fce48bc06d87c50f861eec3d280eb1dfe188c2da87291136097c5208a2f201e28b212fcd9f1f22455a06dc7c71eaa05842b7825f013a416c401927320ee3ac406d8fa90881097e12f85a10db61b647aa81610f8e3f9c00e86630f8a2fbc835856f0f862bcc5208aaf228e213a2d0c7a50b42200c59b8aa118562a0a59bc8030b421eec2b78b370f4a213c615924a966f1e945408a3310e20f8c52c811d1c6e1d9c50e4af38f4a1e6468c83c69007097c7aa81610f8e200a2d0c56f0f8616845574803a0b6198c7ad879907920f1c86a81bf169e180c37345a1987e290212fcf5502c2097c22081990cbd097e7aa8161166e1f1c3e18af318e202047e3819704bd15be7aa81610f8e200c3cc86651eaa05843e28fd717de355400e8b490ade16849688393108d200e401923c8adf15bc3e282a323d131c657985310cca06340b480690a420202561c629207524260f4862f0e411e362048b5d1106065c1ea44b18aca11f423d8193058201a2245c3430bb22c3c4b842df895e020216ec2df2121088e111809d152e2a0416e8a731a7239d2111c41d12122a5c4ca862b044628f42588a6312122a5c3c69055091622947d78869046e0e84513448b8c56242454b84e1083a218c34b848a8f1b1e3405e8f03155a223466d4909844628f42588a6306ce0c8c4f7897712122b0c54f8845151a170c8a58a2702d60e2c5564ac385ba))) (q (ReplayFast.packedGroup 6 0x9f416581b693031504339851b13b6268c4b18ad6914b29fc7f68a9490ab28b402f8d0114a5200e0f4889d16b51e8e02f8a5306e6290c02f8a5306da0de45598a2d1bce27fa2f8d04d0be113ce39f906d0452088429641818d92304a02fc4f3148e027452581810eea017c339866914aa29344468af9149e1cac4228e79188a3fec524405f9006290c02f89ff10aa1f8c3d18d9f06e2248c2818a168f47017c4ff84f3148e28b45ec87a29007017c42a87fd03021dd4279809d148e229431682b3108a312c637880314a922962798a4700be27fc526809d108a29246d18dda80bf06043ba88a51be2017c526495780222baa452ca4310aa1ff44528a1706de08dc3ae87e3007e2fea42ac4f3013a292c5238957139e265c528888b14aa19cc42a81150f2d215642284f3013a292c42a916283032914279809d1496060452349738cd241ca279c973142e13cc528875d046e398c522884514921f8c7f144f3930228b43b78973142e08dc4228e63149229140d78763099627fc1ba804304ae384427949818ede25cc50b82371302211452489a513fe0c847318a44934b18ac7b649819486367c7d749738f4625cc1cb8c45074227fc1ce87f7148525ce7318a45139a211452489731132225c5218a4d1a623e5c4ff85c31302292a4b9c845149227347318a4512ae273c5288973149a226c4d28a43085227fa4b9ce630be625cc52849cd9cc61ddc43488450a06188c3158a49149a27fc0268d311de2290c1168973166a29424dfc6231dd24534027829e92ff223435086230bce221484f8880830334e43d1405f8dd621240c0876f229a3db44228a450c56292402f8da3186a291a0c0ca5112fe291c04e8a4b0cd20e7c35e8c51148a2ecc447818114a925fe5288e63108a25ce3758972914b25fc52a89a5149a260452583a10d7a22943158181148d25fe4d28a4d1302292c4458845149232445228e631da225fa4d2c9811496269452a877702d526965218957139e21142818a49145a170c1c54981813a260431589a5137e28b452a8a431e0602f4780912a937f18ac2708863228a493466b8ad3227602e47b348a5914a2f6a4d2c62b1dd229443bb8e63108a37c44b9498189ba02723a5c83f0e960d7a2bec5b5011215f46b2497f948e1bac42283a1149240dc0f848678d2e48220c0c9570b7a19a42eb887303021754437854d139e0ac45ee88df0c9602940a8819f0de901d62de864b0c9215cc0a880750a3d215636687a3908a2922203c22519a10d56582840706a91e5e00280608ea30ca406183428e933d54836461b8c1e40ea2dcc6250bd6163674c80d689cb13942ea407986de01e22b6c023229d137e080875088530dc4214416d907e3d4a0b4c0231ce5037636185fe81030374040415d82ba02020b1c1630101034e069808081af035c04040d581aa0202076c169010102de05b8080814302840404019803203b200bc01702d9044e00b8112899b28843398a1c882b3eec52e41db958a21343b08a2683b319a473b418781c21a8c5b64013801a3d543e187a5002600440c3884503b607645208a9b150a2a443668c3514ee31bc53382971f0e455c07881e51a4107663bb81d91be216dc567898083b3076463785b7082a2b3c5008a5d14b63eec5ec4415959e29620eccceb08da105444d85b703b2296c65a8a0688db2ea453c4415882a11b47f68a8688db107c67581d9073a079c68c847c882b16dc20a8a070897280c20dcd39141110567f68eaf150d076e7ae886f1b463d744bf89bf14822a1455187491521061e4228011021a1f1c7aa87c30f76061c111862b01c217ac84789f90cce31aa0c3c011021a004c00687c71eaa1f143e187bb0f4a105426686a30c4614b42f581ed032a11040c38f910c36076c2e18a34882b0044086800d082a2a4c537901f151110563dd87c3001a004408681870f4a347c16fca9714da42a454341db83b228d45678a5a83b3167c366856d146d061e54d8a77203e2a42086c7771cc1036e1118a0e8023036c73187a5001a004c3e1810d0022036c0c381db0eea226c6f8884505e60d9473185b706460afc0ec8fed14f10afe5778a2083b33fb494940db802204343e1800d00263d543e287bb0f4a036c0c384cd0b6e13344e6841481b700443e1801301b6061e52089cd1455036e3dd8fdf0022003400987a501b628e44e68a2281b7347c54b8f0714d9004608687c3001a004c3e38f550f8a1eec20f844b05be036c20d8af320d6342487a8e2f057e45ec24b801108da216423c40118b723d743d2818703b246bc14987970022163435c886f155a29dc6288aa28837036c20d82df0896107c0868013001a3d543e187bb113621140f389a508db1f1c3e287bb20d6342423f8e2f063a35cc16d917b0f45036e20d82df0896107c0868013001a1f1c7aa87c50f861eec3d280db20d643d4679918281b7107c5a4846d15e6079c6d9918310ce0c7404585b50e52199c43780da88db2d241e590d10322137c240886708da3d7443980da88db11b4394857d0e45137e7ef82f11a5e2cf220dc7bb05be3f7c225841f021a004c00687c71eaa1f143e187a50446078c1cf84df10aa2d2420d82f11a5d2d2644d8af39eba045c8968a4c90ab0e7c83588551b65137e086839f1eaa078c16f804f0896107c3e1800d00261f1c3e287bb1be2) (q (ReplayFast.packedGroup 6 0x268405983df24ed08ce04e81370eea0364442913903ae088c119892112aa296450e8a3308560da417f80b292ab088c3348a21267a2a52490cb21044508ce09b877501b202744428223227208cc59048859ece1f0c4ce873d13661e82119c2230c66027409b8da303ae03643ba8233264a21fe616849f0de64c04784423399d629644ed8a7f12c6268c50e8a3314f229ec215836906463ebc4be82ff0c9227541198f7720c9174e6168b531f5a2c3c6ff85d31b6d1e366d18ceb009610441e7cfcf0dea1bcc2fc858f0982142c24f85d51f31075e1e78137013a03643ba888f1a5621fc1fc81d715f221143ec83d5083e199c0c991391b4636cc1cf934508221bcc2c7878d14664c6453c478d809642ec24f851117fa4c92208d0f314f90f3e09b80d90567045c02f41378eea2234159813681b31dd407480d9180e218a06cc775024623d420880d9069a467c42c888481b31dd409188f5082205c410783cf1cf21dd4074882b1da2138c42280d8879f0e4c447878d069d036689c805f02ae367c1c68ceb1b460364754905103a6251c1e7866901660bfc51043cf9b46375437a8fcf03a22bec1e78a0890573d9c3e1882f0e7a3e7425c84af011618140f547fb8aba14223e4c0e3169d071e0e3882a8e6f3f443fc45818e8a12d404044d381ae17aa25bc88d178e1f22136c1e11ee107ae3cf87a10b0a14d209bc13103d604dc2008e1d16d908063668a5c826f318c098862d108a21a41b2813701b641545138bf7151904de3f181370b1e080452e826d1441080609b858f0402299c515826d85fe1d744054201826218b442281eb026e169c2d588690402246c7318ceb04da442439b873d1fae2df47ce8fd118f109b61cc88450d9a074c1cc88451876017c7eb873f0e7a08841148349095e01a40ae91d317de473405d42018c5a07ac43483651cc60ccc100841514321cfc4398923133a0f2c75a420187c62f0c266887283d707ac98181310022041448d91350342017a0f5c7a5026e16ac316813103d60e8c422923b1cc6027426941eb826e18b409883a31cf216ac7318011013a25e435a41378c5a0804098813703d6004c08241eb8c5a21a40f5871f0e5209b425b41eb826e3f1c6de41378c5a21a409887fb026e1c7c393866704da143c23b88450b0216240f5930304462cfc4aa8bc4826f18b4434892100963f2c09b872902622e442008b6c972304c433382230c5a2f145c885831d1e25563ce895497232f14333912b10e625541e58fd11aaa0072490c62d096d1fee316886902621fec288804b1f9604dc11187290cce1a942ab8b6d178a019c4aa8fdb0456346a3fdc0650c5a21a42b090c10e3e3cbc09b84b79b3611de31688451fd104c63bd88970b6212dc09880670ac62efa098c4770c5a1dec44b88690b6204c472f871f026e077c0f28d9b003a2de45c84131826218b43bd889708ee16c44458845013a1ad403181e5177e1c9c3dd8cb521463a3c3fd470180ce15945df44b798b6225c2d8862d0ef621a423b8f49026e1c9c98188450e0235f2098c4770c5a1dec44b88690b6212dc2f681311e9112de44b877b108a11dc31688690b6212b425b89211abe04c409b9077211e1c9c6498cb58116021c3744c93a1463a3c29a92ff0ff6204c15a87a092433d040458589214511de2d888970ef618b4100c04b108a07aa0bfcee515de2852082c17f0b9e0414100817f020a324c2e787751be2027423b89211525324e111817f0b9e0414649802f813a00bc5be4c938a06027451b8a95198e2972100c09d153505fe0bf8e63150905fe731822314fe1e9c10041058b7a324c334817f020a2486111877510de21143d389211515324e1118c93195a32d464985bd1b1a290265acc930446140c1178cad8ce63222649c2230eea2a745548df10ce6298443983e31476140c4aa417f8b7a1dd43348c9302fe32ec5544c939482117468f417f8446140c800817e81f303e407a8aca98e329743368a66802b223400a4c6b87b224f25a7c35104522d3c1a74107819e000c0834c138a3e19225fbc0fb23892f362658a5696ab2d54207ccd3081e2f325aacb5507aa03942088fbe96ab304c5fb8b54982717bc5fbc4bd23dd2f36669822906a6334c11486ab07aa17943a24bb19f8a2ec4669869710f208a47404bb196fe3cec1ea49dd8cda277203ec0670fae01f248dca15147a1d7448d4b7da2722554266841505fe2df433990ff181e29fa5becff9152925564aa842b1926463a4aad13910de1e9c5308e711449246e517895512352db66fd805e969b0d7c1ae842b17ed2d2633c88c28fcf1f9c6c14b4587960f641e0805e966b0bb48e64af39462445c50a4aeb83c2007256bca3524a20f345a247c980161f22559c36906ea27f200fc673003d295604e85b69203068451748d191a22402527c8970c4621a2131c77b0b6218b441d886904c607aa526c6730f2d292e65b8b64949321b42ea40b981724baa523c22d166929163138f9e8efb26943be81ae9487227418c85b11c7d20760f0889d103a16bc7b84a2d906633dc3fd4a17819201824ffc317209927e61968f30939b15742d949978c5e3ed24c0c631053d229618b80688403211404e8ceb10e221bc45283cb030a1fac3958287198a0cac191832f0f1e09cc153820100be15044c0896b13c6231c1f688fb0892) (ReplayFast.packedGroup 6 0xc9459d8345070a008c0c188b7118e238c46c88fb020e10ce2e880c3108624a42198435138a3092494cf25171224a44e2492187b20dec43990310a9e095467d8095064a18fc16b86791e6e258c4d188b7118e230c46c88fb1bd6124459d8345070a041a248c3d910e619e4818854f012a0c9449089b285ab0f6419283b123ca0b5424849b389a6210a4d4c6671eae3cda480c09507b240c443986791ab2153c04a83d9064a2404490884292031ccc3d7890092fb26ec4bd8aca929b1dcc7f249019c861e2448049218c8a392c0fb91e49203375c1da44d3855e42840fc446d897a4cd21bdc3d9064a11b449086231e1a24841bd846d0c46226c1b288691cc61ddc027829f12990dee4be846d1242188c1bd83d9066640c443987a50cce3a6448081a10eee1cfc741821d09a524061998b19041e1cfc3bb890092fb11b4490862307b20c9444b876f10d20d9458c8341041e02f44aac6230ede4074582494d86662acc75f4921924240c43d2876f1c6624841ec88730cce40c43d2846d064a2cec1a280bd1cc60ccc2f785eb097a18ac741876f11324cd418c89e8929310c4734493986d63782494c07302a524861ec88732062153c3d2846d0b9e0254192892112de2a7c731825513d229bc3bb88450e7e2a2410783450306407c751492187b221cc33390310f4a11b419283ab1656398c4f48777108a0b7c47c85ef097a12d449082010e7e35c43308db8924311b41ec88730cce2cac731884505be0c9481887a511f217bc66e8145217d11b604e837b012a11b453d8a5d124224a46358a08925325ac53d8df1108a1dbc6759307152d24864358f5d190111b61bd83d9064a0ccc1d58ed514b211b43b7898314fa37c44228a0519d60dac6628b1914fe083c667446d90d621cc8d88f5d0eee21146f8846c86f70dec3fe8bd5084a2e240bc8acf0a9e0c94734809507b20d9c4748341118e24d43da89210ba23312490cacf06f61ff419284251cd22f542a78095171205e41b388e9118e24d43da8b191e4a1e2447881f7042a091c02c8929110b2f542128b8902f22b3c2a7832513d2210c37586450d110dee5ea8425171205e4567854f1e4a0c94734809507b20dec01180a5118e230c5ee88f111f6235c46f888516760df40678edd0ba2054c03989c5108522160fb8215084a0ccc1d582471be62cf21bdc341068a0dec01281f71d81025644289d3012a024c1ec842508a5221644289db187e27cc49c89210ede21144d289df1f2a270a49cc939017a22144ed8c3f13e60f6481888730f4a199c4a48b19041e3d8c39f494986d6270c31585ea927330fc4f983d9064a0d041a2820f06d2271c81887771905248649c89e91dd218ac4904939937e24861b589c291f302f45f88344910b32042e7867313c6221404e89f2910b0f6419288850ba247ea442c885064a0f6433990310f4a21244f188f901860d14107814b18461d0247cc325108640c4036806b00a223e447088f702a627148f248f9864a210c02983d911de07e41b68b3a910b19cc818806d00d601441ec8325070610c41a08f251712030c2e881531086238c47c89c48ff715342a588768f1b22546e946d5862222740f490fd09023f1c85246d380ce018c35a46c181da0f1a35fc60f21623a4c2f68bc90096020403484d50ff5181601d80ba8403080417c45759dc61b9c32d45478e7a35843ed41d98d7e0762245c4d1088715c42ba8648885b1f0c5928af9132222044868779160d0f4e45b88c311c622c42448e84879f006c0f5423f858606540344201843a0894034815f23bd03d652d820103a502ce3ba80b3005e071c08280f5108a02741c68da31eba33ac11f9345191248a21c6c62d189508fe5428a1315362a443668d3e81eb027405981c7020a012c3ba884501ea08fc5198a3708ba3fb211fcceb064637d470b832301f632a46628a9483af036c5408a970d9e2a320e3c09d005e075c3ba8393265a004439f873d045212e42578fc9038e01a20ebc77501b103d654d8a91215647e469a8f5d093e13044a6402f81ea1dd404e802f01b3004c06c402f81661dd411f81d7005d03d604e80f4845f283c5318c09151903d642280f4805f08bc0178a96847f08bc5408a1d0eba2df20ebc22f026f16f43398cba81eb02cc07a813715362a4464f8a12826f02cc07a838d009604dc1e786eb2272138c11f81d707a62884543896b152a1b4c3d38a5d05fe151c40443d38d9a19cc4a4423f826e03d40e983d3085a133489c87a7047d10b654a867314fd0f4e1c68c8915d10f3e3ba8f5d208e21146758da3079e4d146448a9c846716ac25c851083af358c53c413780221dd439f873d045208840eb84b900d212bc15181371fae05741e1413781ea02cc09b41d7813a3e74877413780be02740ab92c51b3e075c09b929683af3a1c50c413787a626a42668b4a81eb02cc3ba810501ea004404e873f0e7a12e4257893903d620bc302808b1f3903d605981050eea004404e80d98e7e1cf44ce84b9095e07aa059c8450eea036404e8885227204dc0eb84e319d6368c11984430f1a02cc4f3896f135e2a4c5118a7d14162a2451c8afd195219c433a80f509161b045f340b390d602cc33489e3135629745108a8712d62a5c2168a368167110c6758a8114b2258c4d18a1d146629e45028a7b05fe074436a866f0df2)))) (q (q (ReplayFast.packedGroup 6 0xd144f9809d0b4233ac035806d00a601bc02880550c12272c07489cf0d12279c4468ce51bee3102344c5a113be1a241a289f3013a187c4f14689868a27cc04e89e313b6024c34489e70cd24102304c34513e602744f189db0b42277c04b860901921bba304c34513e602744f185a113b6277c04b86090ddf1a2435d89e68d130d144f9809d13c6276c2d089df04ca223469c88648c130244049837d024916861a28f048a7b1f345988b0c8a5b2cc444144f58d3e2f2a264c319099113c63bc8aba89bb1dcc26744c987363c42248c60f086b1de481d443382ba01a21c6c625211e038484a4345909e0d1413289c7044e0d9442587571fa90d161b689ca867b2f3c99a42d58ee62dc2132c2d504c90b8e73180b285ab0b545e089ee85ab0b544e9833d13960b8c8a6884513860da42bd89de867b0b544e9833d05c7275c3b182e2867b024c04b877b071a21144f3913d13bd0b8e42284f485ab0dbc2159216855f274c1f189ca84cb371c4f941239ece099409187c30e7a20bc415855522f6334c8f742658e120992109c2b919a108468f98c7e805700ac37a41f983c21c5c4d3912483ef18942f341a7862601a20c1c069209a2d8a083c73d0e7e12f410e82250a5a01a2058c21d044a3ac2054c3a101c63d3c7f584dd012b17b429e908080072de43e892368003000c0838001066636b2001c3d906f6000443982470006451c5f44003800240c41ec88730a9e02a41578025012a0c9445b88e3030610d4212899b042202c40018c60830702a479281f70161041e1bd800120620f64439854f01520abc0128107012a0c944dd8a65084a3c945c481f702f2231c45b8bdd126a249c0c188431ca202c4123888483070abc3c487b480e3189430c91e280030dec08380011376069c0548025012a0f648188873055e153c03884311e4a07dc05882471f661e24054802520620f64439854f055e02545ee83250666240442181171ca226ca038c37b020e2aac1ec886b064a0ccc1d581710d0605e45f48aa107620d9444e81e9083e1bba000c3d910e600041b68be8800340c41ec88730a9e02a41578025012a0c9445b88c311c623bc03889e9048e000410880b1000607dc1d783b5086a054a058c0a920620abc1ec88730a9e02540128ec08003000410a40718152009481883d910e6153c1578095116e238c5ee81f9034e0c9419986eb113a07a40c184d3109e210c6d38b5b083e3c945c481f701621914751815300e239420fcc3d90152041c1928333109e0cf48fe41a7820e0dec0d382e31555069e1ec81a703f227a4123821305aa2cac4d7821085ab2e54504421386f640c43d280a9041e052c39f41f986f6069c1ec887314223674550863f1a8602a4012903107b221cc2a782af012a22dc4718cdd1bbe24e20d3c37b034e30fc50881f906f60f64054820f064a3c4c1c08341017a3a240628107012a084c16a8a990cee320c43b42d595063edc7ca8a8e84272a0c10989bb0dd600944b88e4115323a8c7db8877151e39947d941f986f630fc508836b187e0dec5088325018a02a4012809508623c940fb82a51d820f64192837b0152069c61f8a11018a3a2466e84311e4a07dc15281f910ee19dc6f288e101ee054a0fcc20f1905060e0549031055e0f64439854f004a041c04a832508620e0c5c4834117d23ecc0fc85d10305069e3ab81a717760dec696898b0422052c5044211815240c415783d910e6153c012809509222d220d3c37b1422069c3b98a28834f0dec054814b15321d5c04a83d9064a0e040628e890ee2069c53a87fb0cee010c43b854904221324278421186f602a40a5832507b22a6404a8381018a3a240d3867710ee1eb410980251376084472088b111ee489c0a688ad0ee229d402187571dd627644be8f25059a09620d3c9bb004a39044b8411983d2046487e41838c8a3a8a08cc5a919ee20e467c8fc7101d02a604a810707b221cc818854f064a0d14011818302323ecc05481a683f340c419281a7908610c43c48f2482330c944a440a9864a0f641a288730306199c818854f0f4a02f459d837b012a0eac2e880a902320a843d782a91cd20ed40d381450c8a054c47088df11ae24940678689022a0e141c086eb154e2a0c54c8a290b42052c75282f916ea197c10e863b0c1202ea08cc0a90ba2060c2a78023116e23641b580ce820f0dec04a83d9064a40c44398cfb04aa153c21985cf11f218fc33c81f916760d1401180bd116e231c46c88fb020e0e1408c8d9d135232a454741f991f20f6467d825510e640c42a780950cf2009446388fb05aa19144788325108637ac0fc48f98866173c1ec88732062153c12a8095066623e449480251242091c1c1811717d226ce3758ea2924323e449483d910e6095467d89c491f30eac199886b06f61ff481887a507b221cc33384330b9e153c12a8cfb012a0c944bd8a992266449c6c48d4f02961cfc39e88f9041e12f475283450402060c45b88c71d46236447d86eb020e0454301863a886702541bd89d512f62a0c59388c911be406449083d910e640c41928deb136610cc1a249d5924209541ec8cfb10e624a46f589c5936605e48f282d503ee379447b49b3804a40c41ec88730a9e095467d8095064a22dc46384d311c623c447d8843042a0b5405881f7245524a61ec88732062153c12a8cfb012a) (q (ReplayFast.packedGroup 6 0x8fc3cf87f91fa2017c62281a11f4e0a7c48d4111908a010431192eb101e03ac84d8e99097a333c08384f3133a062a006c8450082398c4228041001a218c0ad81110f4a1f4416382bb058a0b048788165069a0d4c42e83931ac212d44154165908a44640b283c703670dec02f4165908a44640b2903100bd059642291190782107c4378667159e45840b28d3d19ea17ac42b885f09050596422913910de199c191862b044617ac74c80b71efe08b41b1816515be33145b2875b0bee29aa0b2c25d0eb629c2088c15b001a218c422804105f2083c1128229056e0b0c0d9866702221cf43b7885b1aea446487885ed078e0c8c05e8d3d083a21bc3d3834306d22892088c1b302b60be4112804f0586087c15b82bd0452019c00688450082265425a85df0bca08041e380bb00be099499a885903de36040b2811083df211465089a503dd09960d091188403211402084b502b60be4112821f045203b415941b382b60be410f82bd045208940068845008208044ca90bf096a02dc07685eb00be311442b862b1c5a3e9a0adc00d108a010482d826503660be41008995217e12f425a80690fea057c0b0815b0bd6087402f8c4510ae217c3158fa709fe38242238d688367003413288450082416c0d990bf097a12d439d81ed00d2215c42f862b02be058414d8c6d0ae90a6e02f8431188a022c88e829b1ad20834741828f845a0d6a0d9c7a5001a0994422804120b6218c2f785e710ae216c42f862b0e863c6469e86610cc63d6c00e85590a6e06fc0d9823f00360a3c23e83b900bd0996422804120b609943608663217e156491646c1908a010482d81ed10b6217c99686c1221e17bc5fc80b70aea361432d46c1897a1cec7e94265908a010417c82210402265485f84b502be41b2100cc050e7900364228041001a0be4360905b1b1220042ba852b00d20804072822104ca057c93c91de84032114020800d0d82416c40085750a56362417c820100d208ac159923102c23a5c31a46c1801a0be41128229056e087c1618adb0d820aca1dcd2870771219652b8d3114051966628902501b508061008225043a49e432c80691aae02ea233c73d097a12d40c5873f112e188c42291030422413484a85eb21aa063c233421185860af481183c1087628b20c5c84503d61e7c40789a704221c2c0c541b98372269a41cc76f16f241b2415c081208a06dc89883c08ff703bc8a681308fdb1dec65d47018ec62e5a369cc451b3e017c577837b1429119e74786e90e4501fe44b876f074606e442284671d1e1ba403f44678e2e064c380846700d101fe44b876f074606e4434888b1d1e1c9c00e881105ce1cf439f87ed0da601fc58347ed841e0d9482682c320463ad4622805f02ff05fc0efcaef145505fe1b28b1902fd06e6318804f112e211444580892206077c3fd87ed10ba06e439387231022203c667873d133a3e743d0480f8d1a01020dcc8470c62013c14f81df0db606fc0de81b9027625d44ab47ed83be225c31881410fda21a23fdc1df112e18c41cc930302821fb640b81bd0e4d1ed61f98ffc8e1318bc49646efa09a3d5a36ac32b14a5142e0f4861d0a163ed2361c1dd021204f235dc0d5007604f2344c0d5069d184616d8ec886ef0ebc1db81771bbd052e4278377029518260df86e88a1716c474686d509df1b7436f801c8297379c0a58391069a08a4277917e8267141c099850a89df2bd455e8a26829713bc7e48de7081228ac1e588490972287443888730f4a199c33e84cd1446052c0f485ab0c5e472c39085070dae24ea2d0c1e9132d13be3148ff0868b2bd44d8917e806300c44dd884b068a13bc4c9803113761d5c3ac875f0ec226dc4cf898f044e0e3c5968fc90f9e34421a2c031068a266c1b989ba89df00c44dd836d068b3a84018c0311d2900de753822519a500ce44b80130fde20c42d48f9d0f3900c601889ab0b8600cc01b86cd0c010276028866d1a3e21cc324864b0562150c0bb8fb2806b4054616403189de00c44dd85f31892267c6cb8947134500c61a28035006e027427786230d1a00c44db87e30ea61d6c74f899e806302743468a4f06ca00c46b68da1132500c604e8a4f06ca41dc05e8031006604844c544ef935e1b0c01980370bfd0d1660889bb0ede26dc3ab8035006e1842157c32d177909960af80ba81531fac4e8848d0f1d025e3ab873c81270a54146816302b214a40344091810e06da037c7bd11262c6c4408b2515f22cc43b98557163d01b63bf8fe480d73d746d18f091f9d01567948a9080a7246428f402180a2008401888cc80a30d144f9805113c6027402980551b2e275a02ac05113c60d144f9809d00a64bac24f85a113be024404b84cb09dd014e2d089df13ce1b0c909405180a2168464f89de80a301444fb834513e609944e389c300a6276c04e89e30ce601544f380ef13de1fb443987570a0637c415740558b42277c1a289f31386014c04e89e313b6025c35d4053868a27cc3158265138e0144035805313de3ba444b89d3015201544e54053868a014c4f9406b868a27cc3158265138e0e844348c970eae1fb44f7405580a227dc1f1836725050146028834513e6222c4f780538fda1d6c73189d680a30d144f9805113a602744f185a113be024c04b8053227a279a029c5a113be0d144f98265138e31bc80f89d680a3) (ReplayFast.packedGroup 6 0x344b3800319d61ddc281816b146a0e2c01440ef802203bc1118845001a000c675810712c62964534875b0996274453f850d0a0600a41c58a32820f0044422800d0006041c52b8a6d0eee140c0b58a31189a00a2083c011001a211408984cb01de088c3ad87e3108a00340018ceb0a06321c69c8cd912d6297451b836707e100463188003001a21140088399020e225c7a14157834203aa083c2231fbe1f8c083842b00fd041e52d8a19197e295a03fc7e300fe055c50f407f925e01fa008c003001a2114008891b0646044c0838dd91431044e215900314b6407c52b410793da02c650f807f9442286c69c8a1c80532a4454d8a771a722a12008c8971116013c3188003001a1dbc434836500222c0c5828ccf0e7e1e9403f8d9f005231140ef407f83ca222c3188003001a211403f813b032e1c1c41182a30c1101fe00d88451d22021c6a490c8805306cc2db40118c62225c3b7886906ca222c001899d00221e943e78029047e341c75a83c7188a20340ef40118ede225c001873d00220af45df822b0b5e006c25f4029933a083c31888970ede21a41b2888b009e21145bc87d103ca08ac09d81132192017c6228d9f02fd004644b876f16e22674318886906ca222c001873d106612fc0dc801b04560b0c1088eb5188a1b4c0ef4003801a188c01488971cc61dbc15f8011016203bc001838d0e7a1cfc38584b5057a035c419807f0bd502c600882bf00521dbc52783651cc6225c311800d108a01341d1810716f21a8c2f580b1032a063c39488230b52209c374826b1aaa08b46cf836080230afc73180290c46003442289bf1dd2004451a89fd1462316464a4011908a0afc01489bf0c463ba400884670ede293c1b2827088cf287c50a8eaf13f50e764638a2a8023188c0148ee90862017c00882bf1cc621141ce8a3b0e562bca1cec62300523ba44df876f149e0d947318845073a29ac501857b14350e7631180291dd210c402f8011083e225c4df876f149e0d94731800d108a0d645038a1f008608dc3b1825704b2083c17889551efa2c121accc590996446c1908f4b0e562832008c2bf00521dbc00680330022333c4ce8466857f00a4311904310710ae63bd85b11abe339c2c48476853f2a447818a34851f0a340d7cfd1036d00a6311802915c622343508dbd1bd22202014ce63053e211401487770a06041c3d28013104100a614f8e63108a3f7c0148a8d14b6287c3f1815788563262014ce631fbe0a7c31182bf02ae246c5e281af04461f8c689828f047a08dc50c894f00521642147d027179a1d4a0d7ce631fbe003442282af116e0d620abc29f1cc6188c82181af169e42540ab8067176e08a425a8fd9069a020402f8d9f05720304195828e857f398c7ef829f001a188c422885910ba0afc82193030e920abc89c88b7115d0afe42e885906ca3f7c006891b07462f1419182230fc623a40aa82bf0856295c50c8b4d09961f9426f42bf86460afc577835b1ff600a450c429f92fe0a7c1b2885d07260e741cf8845001a398c15788ad0fc62a3406d832114e5231e5488a770642284a456c845001a398c15782371fbe22bc45b8a6b140e45c451a804306460d6c20f90110e861cfc25e801319921f6a157ca1b143e407c510429f855e091c44d86231cc6013c14f8e63048e21a43ab800d108a08dc1ac88b712ce2a1c5468a6b140e1b443f18375197a1d3c689883f115a0d6a461c4bd20d522de62c88b38d9a418c458c8fd14110d667318247108a22bc3f18a8d01b629cc7d080fb06ea010c1ac8b4e915f08dc3a78d130ea620f441f859f12ce29ac503837506b603dc456c74b086e03cc42b42af8c46003442282af143e4484731804f1436409414f89fa855f188c44d8bda806300c4157405180a225f2269c05109a522ae0288fb2915301446d843d3806201441e945d38062174a442c03100a2293207cc03100a203e23f3c03100a21f9a431c051006241922b6c03100a215b23cbc03100a21e5a05fc051017d217e01889428e3b00c4028871c90b70144018897090af00c40288f78803f00c4028801e82d300c40288168800b0144018800489bf014401884de88530144214407980a200c403c482b80a22c9a407c0511ab120060188c0c8ff301445b347f5806201449a1473b8062370a360c051115d198602880311a29177e0288ba68b2300c402888ce8aeb0144983438b80a20e2a27fc03100a22e321f6c05107d913ce028803123c100a60288028883b00c40288dd687e300c4028907e828f014401881468773014482e437b80a20fc217cc0311c950b1e018859082db00c40b642c580a227820d5c05103550b060188e50857700c40288944856701440188de2853701447514265806223aa12ec0311165087e01888ac841b00c40288dca840300c445841ef806222aa0f6c03100a22b220d0c0510062232a0c5c03100a2234a0c4c051116d059602888c680b3014402c415b80a2230a088c05115c103ae0288bdc817300c445440b78062014448a404180a22bfa006c84500820034407907725d6188c07590bf208a059c05c81ed058e0b1415d83c121363a6482580b7218e083205cc84500820034975880f01d642fc31190770172062474c90950e1602da075c00d02222114407922f0082188c97590771cc603ac84d84bd020e0be4279804f133a))) (q (q (ReplayFast.packedGroup 6 0xe6477b401591160044422800d0006368c4358015108600cc4b38a89150e296c5468a351c821cbc3f1842b204e0d9c73187471cb200a45358bf30cc2150c33586488067211400680031b460054019842b17ae033e7318a568067211400680031b46005442185cf006625bc51c8a5f1f16041c757836713da03fc46a8e5901722e641a183e1019d00ce42480ef00662c447c3895a8067210c0018845001a368c01981078e5e1cb40f780ff020b4b9430040ef908a00340018da300ff398c02acbd7146100ce019836906ce286452e8c91021a295a019ceaf0b9e0d7407f803314ba32445778a57021a2862019c8d51cb200a4067834315de02e200ac0150066170c2e385c5152625ac52e9003152e409c45c83670bbe1f8c11d85f71cb200a42ca81ef01d630a42a085768067259c5448a8714b62a3472085cb0856409c45c8367047639640f7825d11ba00a4075859b0cd61bdc6bf81c9020500a61f0846080232114006888f002200a46754015946a170c51b4011908a00340018da3108600cc00a8d3f15122a1c7018011146900ce4478845001a000c6d18029243644443ba8e0c805300a43548cd316621f6444140159116036c4478845001a000c6d180290cce00545448a0718a20e7c5d98a6a805342bc44040158022173c44580db111e211400680031b4600547058d2b110601940338b01020a23d44178ae5223219642e940159116223c1ea87d700261f640cb8193031a00541cf8df4802b3f1c00985cf108a00340018da30962120c6d9830d05a61ddc223911d037614e42fc85d50982127c24e8743043a02ea008c88f07262c6c5ae92d107a9000e0088769108a00340018ceb002a0154123802900fe013c077839d020e043c3b180330ce604c4543410f94d629b43678a02820f06b451a4033908a003400a805500fe091c02780ef000600a41ce810f020e08dc0898a071406132c1ac876f0ea61f740194113908a00346758adc821f33ac4598a87146a281c3398adc820f091c7ef81071f4104162b0833680ff004444d807f00aa091c0088003108a012c059862d11361dec2d88f2d1abe0ae409a858708e61c9a014c055048e0054008889b108a000c53c8a3300520c8c1b4807f2525015600a8011000601545428a33143a04740d9405580222114006800319d601545438a2118de29b426587771be222c202ac0150022226c001800d108a01546378a15143e28ac2668bd913f601fe1cf8bb280ab00544228055146a34e451840558022211402a8a91143e1ddc6f88a17140d01560088d3914ee286c3398bd914061ddc6f840158006004400a8503009e03bc03f8845001a33ac02a859e80ff04140018011002a140c02780ef00fe00344228967150e29ac5038a91143e0dd40218763046e043c9649011199d043e3b1810e80ab04140018011002a140c02780ef00fe00344228ceb00aa22cc5358a1f0ec6044a098cc951411044e422804f01de287c4228a6b140e003454389670006043c3ee92c9108a0034543867310de1e94495879c821f08dc021837504ae096468982ab003d04160018011002a140c02780ef00fe00344228ceb1fbe0abc0828055046e22dc4b38a8714d62a3450387e306ea010c030901704b2248c3a980c705f60bdc0d54105908a003428180030022005402780ef055e3f7c0828a8d020f1f8c4574105908a003428180030022005402780ef19d6167a077c981002101fe0018011002a140c014c003002221140068ceb009e26040774015872631bc79680b280232114006800319d6004400a896314b200a4542838b00fe28ca014c003002a29644228011111a39e451989ed1f0e28746938d1c802b00440068845002a29745438029111a041451b832313da288469387f71411041673c8029801a29744b58011108a000c6758a9b071601fc51b40158022000c00688450052107c2158d9f14b6005414b8415020e28bc5ec8a010ff621cc4378775016604141e58b450f4a01241d08fd104160c7a00ac42b19d603a400a842e80530044422800d000633ac0148a5b0d9a043c4468e79145e0c8c66281d314c2349c25b410f908a00a452d895b002200340018ceb14ce10540838a2f06462f6450087fb11b621cc43788430eea02cc1f583e90f4a1ec4397872d0e7a1cfc07581ef095e087405041078022000c03f40298022000c014807f80fe140c059407f8c5a225c3bd8131072e21a2014c0290022000c422807f112e1fec131915122ad01fe3ba8845016601fc1918c45146a290452a86cd05ae1e9422e8d3f07961cfc4fe8fd1043a0e840248245063d01fe46d80b30eea21140068ceb10863314720872f00fe004c39e873f097212bc112821d014207ac034820b011a05c40878e8322ae3aac90f8d47016307bc075407f9552313451d402980222114006800319d6222c4468e790eea02cc89a82f315f2349c6228365198a4aaa008c011108a000c01480b1046e01fc5358a57140610ac96d40b1908a0034058407f908a000c0068ceb002200a40778763020e296c215807f151a21140068a8711162a44339800319d62092083cc95083503be5028a79192a29a2014c011108a00340018029175200342258003108a00346758c9f192a29b2014c011108a000c53c8a0714b6140c51a80c9053e44d456b805e802321140778a5b0022) (ReplayFast.packedGroup 6 0xd3a029c0030022004c0068f5d10e60f2c02f884519d6001408a8da30c9619240a2854307862fbc222819d00a6054447088e311ae0624066802716d1014e001800d00223d744228ceb006a0cbc07f80ee800b00d40018011002600344228da31c8e02cc6758f5d183a28245028a0b129630640358053000902ce0598003002600d40068a091416170c7cb8e6310c902ce01a80030026003464f8a931a62297201ac0030022004c00688451b46415c7e7884500222a44006801314b6000c82b8bd5146a045401a8ead012b3d4407180951aed00d64228011152200340098a5b0006415c6d18bd5146a0e645438ceb14f22d2c43788730c96192402f87a50796051428983c3078e0d3c1a682a3017a0adc10485db074a127c3f790ee8027003400888450006368c0098a89150e415c5488035022a02cc06d80d919d627c4644864918a21e94545851314d6071c3ce90ef0c661dd4024857f1e7103660068011108a004c54880031512368c01a81150166036c3f1839f20ae2a1c4b384491d5a398c0748a6b146a167437883231a86095468f86f70f6222a403981a306d21b02059c035022a211400880131522000c0069057150e1ff405989670f2e29e2059c0350ede269201ac845002600d451a80b3108a00440018a89001a415c6d18a8d18a2140c1718a6a8167211400980111522000c0069057016603643138ceb0fda29e206cc0b3108a004c01a8a35000618dc7368838816722644228013006a28d41c98f42806b004c4228a0700062a240068a87006a380c7318a78806b21140068013150e000c54480111522281c82b89671b4629ac019c36b064603dc4ee8873058e00be21b823d06b5004e0068011108a000c6d18033002600bc0598035142502ce3158633150a3974784402f800600440098aa3006600344228da3005e29dc73187751eba21fc54240358006004430f8aa2805f32445514013806600bc224800d108a000c6d180350166004c313862b1406282c4a5807e8027003401985c3005e0c8c42280031b463314424801301b22c4407f88431c821cbc43788730c9208041f583e90a86056a06cc02f108a00340018da3064600cc2e18cc5002600d406c85c30646260c02f80ef9086170c00688450006368c439864b079605141e1841f020903667318a6f09961802009c0b3006a00cc00680030cce35ec33685eb0bce282c07080131d3212f40f580d7051601a2059c033001a21140018da317d901fe33685c30d8a350c4ee8e391cd500d60178033001a004442280031eba00d46d185c324362b9402ac323170239ba01ac003001a00447ae802f0066170c1918333108a01543bd914d0822260c02f8cc5006a2f6453f811d01b100d6001800d00223d74502803514190156017800d108a075c001801109c63d7401985c30646368c662886f10e61e943d987b107960f641f588431c82017c397864b0c92051405987750e7a0f0c1e38bef023a1cfc257843d0412174c050801d12de15a40044033805e003400888450006368c54980331eba29ec5ec8a091c0e138c8a685d3152d00ce0068003152600bc4228e6314da0b7c3b789a5141201341908d0d148e2882017c845001a000c6d1802f146e0e4c0198055148a29b43be84cb1b26282202ac00d005e000c4228da319d603bc001800d005e29ec4228a370066368c8a68d3f141100ce00680031526211402a82de805f00bc001801100660e4c2e1800d108a368c03f8aa317ae187c53b8a131bce18cc05980e99fd635bc071853f161501fe0068011000600cc4228da30b8621246548c1d1a6a2c4406d807f00a63d44071862b1e7e35da029cf5d191221bc439864b0c921ecc3d88177091a15c402c805280ff211400680031b46167c02ac50305c500ce1c9884510921ff4019914d1f3e189c02a8ca9162203ec4428d1c80ab000c0088033229a2a8c30f8a128067003442280031b4600cc537902515ca1df450540338ffa170c0068011108a000c6d18bd70c3e29dc4af8a030efa2214534402f8b86003442280031b4628e40178055229a187c4fe402f800600445208a39147a42a45188e630eea40f2008c845001a000c6d1888b002220fc42083230656017c0748a351472391451b8bd70c3e28c44fe8633005e223c1cf903910d21d5c5f2402f80220cac02f80e90646211451a80031472003451b888b1b46187c4fe884117ae28c4319891b0f0200bc519866910fd00be008832b00be03a41918845001a000c6d18a35108201fa00ace63146100464458845001a000c6d188490022005467588430066041c2fd8b11005e03ec07a89fd08561cbc3fc402f9092368c67581070bf62c440788223005e486c57280ef0cd23dcc7378a3081df2f5c536402f81de00ba083cda315122a1c53c8a5b146a380c334842b117227b45038e0f01e2287c077c3a103e100ce4458845001a000c6d180e9006603bc5448a8714f219a47688e0e81df03a40198003001a211467585031da22fd47cb8ad88067017c422800d19d6000c6d180f50a0630ea00ac011108a000c00a80e901de00cc82c8a88806700cc44580e900be2114077822f000600346d18e630fc6041c3ad8bf3081e3c843d28a07110e0dc41e58eca820f219453540ef8c560e646bb8f5110fa3bda019c00d108a296c52e8c910c3e295c50086271dea)) (q (ReplayFast.packedGroup 6 0x159458a43978f3a2b1c2948bc900d10e4e6a5806880bf017c52943898a3614540584379862a0b221b8c3e1068107c63dd879f194e1e7465790bc814f029c0f843698c1e3b3a1b0c6291d9d0d66194820086ab166c72b4345808a087c45d433796ae3f5a18fc60d21290bee1a9834f044e48520dfc811102622743e98b6f16621a9c0f3847f0e4a0bb40df858b00390bce44e8d5302d50b5618c82d485d316c43b8883081271e74149828d01260074292902b0865069e44a8b311df211ec0f381a685cb1a942af8888858f10ec71142c5858a0b1a171c5ab18010b7e0f4862509ea1c12162c2c500060b7c54c837306f20b8c52e8a0914da089c0018a99109631743ab8355152d0b8e0018a9906e60de452e8de714110b7e0018a9906da28da16ec31921f90b160018a9914423b8450482c707120e0c52e8a3710961d5c3b3876b152e0d14536424d81fe0b120cfc3cd064a0dfc5ef8341109a0ebc8ae84511cb2113c126817b059a067c0528b6085a71cbc10042c780063b3209cc39b01a604e215fcd91109d0ae630883c4856f12f48358d08855f17ac2f380e1097a1c0a155cf2315050a7e11e842706b50a5e0ad81f51bc90a2e3b884bb0c4216c41388511044a012a138c62104db413474f426381be2c1212cd0691a76101c7b342418a2a19c4324422f87363412111d139045e09041118f9a8483088c89c87dd08122cc41fc8f470aba1a9459c91431d160c64841422fa272224c3ee824111122cc41178319106e16bc12c4241a272222c882889316de103412c822b209e44047a38383048108be89c88930fa6222420483f91e8e2ce48418e8b03d208bc5e54259a272224c3ee825922020c641cd926516621dcc69b4259a272224c12382590fa6222420483f91e8e27a459c425991262cc43e68888848344e444591050fba07a4117824118624b1a120c5b11f6a3aec668422fa2721f741178cd10e223aea117d139111644143ee82410fa616bc6e890e922861d5c7a38319045d090689c87cd02d508be5dd910084570c6492442238f9a44e210ec6810f9508467598f0283e3028c1ae41eb832e1ca20f2c01d0b521b747274019803200ea0ebc24104860ba41758d9882eb02940ba8150838f38a42ad857c835719c425285990a2a15420b7c20111ed058e0b183c2827f19d42eb81750c9504f65da847c8217126439e41058f9e22fa061c0c3019602c202dc785168241d43c6810500b6212c435897b15422aac53a8a990d7a16743f18c510cde19ac5f982ad0219016e83a81050f1a2d0434b805b110e1e944258aa115563c1c53a405b9ba621f402d8b31168249fa082cb4103ad039e6e9878d20ea184c082810b02de334c354869710fa04f40739140827b0a347b28e3d03d614bc39b410b9ba6184c082878d20ea04fc86f83f919a61aa434b81c7051a042c06b803b078211a4231813c8217184c25684d503be363c5bb810b1b82142209fc613027e41d40eb8a530f4621320b7cdd3020a1e3483a90df03ae039c08b885481cf039c44385e7097a2cc2073c39b01ce1e346e986ab19a61aa40e3887d062605bc2f280d703be06ac00e86e52252480c94c902d024e182a0d5c10908ea06fc0d5860a83bf1364676416f8736363c361816f096a181209fc3ab01ce1e340ef839b009206e4569813f24e237b4598413f8d52071c5bb81e51b1e04fc256803a83cb035c26a85e083bf1e3408b41b981c206e2073c69709c2039c938852b1661075e3ab878d20ea1f0c7b3873d097a12d4598886703d634ec15b8cd283a71dc456141c78d52334c34b828b079d06e61cd8ed883670914105925c835b44942d485af04da00720d5c49b09b243ba0bfc7190e360b72042cf2b097a02120b5cb311f8104d659890e0826309e413b8862823b09ec0f740878112021c26d801b0489044e0df8c76821f1a0c37a410d82ca24d43db410b9ed21b9201bc7790d560f5401b4107810217aa082c87913822b4a07bc0e3206503d65df93351f2616ca03dc4bd00f503be0018aae81d300ec09d40db81ca140403440d980ce019484a40cfa2761d12059c7711d4d0256070819a80ff1cac3f1874d0ae235e203dc7cf0e8101ae7eb8bee80bb2a9c1b68a3a80ab042c05d40538f5e1eb407540358ca2193417c866f02b5005648c83dd00b1004e6d392b91451004600e807b05ca0302006c2211d7100160e781c9254e03aa001c845001a000c6d18011006a00140098aa31536170c7cb8a770c6600547ae8a8500ba2e14613887f01e2070c05e885d02790056008801300062a8c01a800d1536170c7cb8e6314ed004e01a80130006003400a896f1526297c2e1805300d60e2c51c4053908a00340018da30022004c00a8a5f006a2a4c2e1896f000a3d743568ae510de0e2c4ae88730c96192431987a514720f2c0a28513073236ec1e18bef078e0d3c1a68445056e082406a929d00d212ac27e849c802b001401a80030022004c00688451b46005452e8c7100a6296402a8061145e02f41cc8c39069d014e0068013002a29744ad8005022a00d400188451b4601ac517807f019d005601a805300d602543368bd51922005204ac06b000a18ac0068a3717aa3c2c781406b800a18ac0088003001a0252029c035000a000c008800d1eba2d2c437887317aa0f2c1f283e700a628dc53d8399187a) (ReplayFast.packedGroup 6 0x5141d9805f07fe15ea0e7c16901de043c256849d090e073c29f88410bae40241b2833508964bec1ff8564890f21042a685d4839f03bc256883f096e1e94011844b039e1ff42528331957e0cc402f41cf908212c43dc832b126a24cc0e789170baa00ac2508030804703bc42084b709621e9419283270652008c3fe92f90655008e02f84b7094a13844419069004619aa0b4c10f095a12dc24e87af0f5a19f45ea84b70cfa1274225816910e613341e58c1680474be42eb80230ba90e963d587a901d50cae02c89370f71043e2b283230896043c1c883f3193a1e94006868910a612cc39e84cd0dca12720e6c3230895043e3d285650646112c1f98487021e199c20780ef0516073438287a50aca0c8c2258487021e103c077828b039a467c31f87a50aca0c8c2258487021e103c077828b039a199c1f980670ac2261c37883a4839b1a443478069045243b4144858122bd043e24385650646112c64e84cd07e60cbc1968445089212dc24e84b10f4a2dfc077828b0dc20734087868300a607bc242832b07860b1432f8583058d0cae0b080ed0442362c14490ec839b1ae432f86e502c241b2087c49d0f5a0c8c19584b7096221cc1dc81cd021d1b8624e84490aca0c8c22587a516fe03bc25b866d0f5a0cac25886e110e605dc1dc46e58eae31d2243c323089615943728c9d090e1332382c6d70de30514370c6e1096d121e22e84b70646112c3d28b7f01de19f42434169865a05a2372c5650646112c64e84cd0f4a1b94077903f09321ba699e849c8dcb199c22e8487865a12743d787ad02d308dc42085d70baa2d94439848702d11b8e28985de8dc3210435e864a8db71af432046d98cd601a236bc3c717de082236ac6650a660072369c8930d9f220c440866b16611b161eb80ea8d6b09ec11d82048c8b19fc85b43b587561592198c3250896210425b84b111063d1444086670cd61af41984035806a191c322839c806b0ed43c5827b0069047621888430d56390c2e580eb023a0eba359c5df21ca0b12314c62916c51abe256853f089632c425b46ad895a315c25b45c99082191c1db439d8f2a192413d85c907391aae6d781490e290cc6198851b0c910cc642186410662107234ecba5144e1dac539428b893a1e9c24c42719222244c10f82390315061e1128378816702cc0c38ab081670a2c13887d1016502be4fc8cc5065e0e24057469b8c4210d234cc6730b7a218234bc73d0e8a1de44ce4373936a200c009436f86e60dbc26644ab998a1272099c4ab0b5a04ca057c841015d10ce341843281274084049469580c6207a31fc63f0d651a4e31f86b48cc718fc35740178c7e005a29ac63f0a690b1633182c48cbf197c16240ed81da0b120afc15f05891a4634a82c48d1f1a64162468d8d3a0b1232bc6570589195632a82c482c30584162416782ce0b12337c6970589149e29382c48cd71a6c16246658dc60b12330c6db0589197636c82c48cb71b5c16246598d260b12326c691058918f634782c48c771a3416245318a620b12299c6e10589148e29182c48a5714cc16243d38a560b12011c02307a501d633980748c7310dc5e941c79fba071a2b9c6730ae504fe2de813e849b04041264119913a046231bc89117a1060e31081828c671dcc5bd42418b7a09020d5c7a9035504d603381348187008c06140919ffa0242283c7090a0d03e65c580f88c631af43c34025804a216a316c7791dd918ae3ae87e4804f009c39d41b98c5206e2269c02509a5061e31481868c4f1de4954430988760c22311c0671239187e3e393408c13436c23a460592821172300cab508b917de55b844a8bc3369c26645df8cb60b122dbc65d058916ce33282c48b3f3fdc162459b893212dc37884748b231d643a74551893213343ae85508b0f2ab455e80ee8aff20d4418831108ed105601d84148afb08ec16040038006441217dc00305f50aae00182aa80bb000c02e457b800627aa009c003002515c600190e28acb000c36a405180060142038c00300e1080e00182028abb000c76d455180063b0a2a0c00325650a76001829c8a7f000c8ed412b800604aa29cc003228d14be00191748a23000c899450d800646b2284c0031b49140e00192108a03000c62344fd8006449a270c00321bd0ea600183a889bf000c45044cd800628a225bc003154112c6001897a895b000c53244a58006229a24ec003154d0e9e00183a68933000c555448d8006227a23bc003114511d60018a7488e7000c31d446980062a3a233c0030c711186001863c88bb000c541444b800628fa222c003142110fe00188468833000c3c141a980062a845578a830cfa11240d486b90d7a0b1421f89a70406059c332865f10e614ac3cd8419219604aa21fc00315422abc0d4800315421af416286b9155e2a0c33e8b4b087e017a0d4c003150619f4219897b0f0a1ff443788730de60f942a488aa815f192432781a9015d10ce0e786f4885f000c83d8d6714c9109e0018bff14a5106e001884d1d85024e049879e882b034c05d4411934e09821f8c75f06c228c21e7c3ff17610e8e00188a1038d04f609e848087431b1c38e439f884a32c21cec41d006b00d4335864c82631e44098878e841308246104371892a08021b3c32306ce3e1c6e48bfb162207fc32586490156069424a820111c205d41b881508733))))) (q (q (q (ReplayFast.packedGroup 6 0x133429f82370069082683388830cd641a20bcce1308d1011e266849d046e303c0bc805f099a1d8c23a875d09320acc3ab8023026610dc20f8237089200ac22e849d096e12c43d2820908960bd4077867d049e35043d687af101e059445e8903008e0c1466282bb04a10bd679186d2849f1eb433e887315ba0fac2e085bf004a3152104c44900be1274015845d09621e9419983f3049e0bd4652835304523dec1e18f6b04123354077857f0f5a16b4034817102c20ee416b42f586921cfa127c05f07e600ac5c7834f049e0eca159c4cd06ca0dd40098445049f2bd44294133899a08dc24e835b06ca0dd4009844507e631d42a88b65001a214c1a787570ec6130406a813308e905e6266849d0e5600ac22e8023096e12c43d28f23086208dc01a817901de19f4662887318ea0d6c1ee824f00a61ad416041798d9e224c05acc750eba126201ac4ad06de0d6a015c023093a1e94015803501de0a2c05a805f02f20a7e3ab8773041b31d4266417981de05e4266811720da36541b2843115dd05e626e81698002112a05ac03501de0a2c0158023096e127400180b502f211a40b48d6f193a11142668185846e44ba0b4c7a709621e942258d43198a014c407880111e605a4689876d099608ec5b241698e561c040b4417981de1e942f98185099a05e40b441858e560eac2e784b10f4a13743b9844b030e32e405088430e561eb43d78d4300a6062446485cd0926123c52541798ec60c1a05ac72b01de12dc3d28cc51c82170c2e58469016a133465384750ec6314a05ac4b10f4a13743b9844b1a86014c0f781f302f2061c05a820d030a111439e861301ae12f42f5900b017508362488474816b19b435e84b1016a00ec1b48445006611d20c3c4b50e79061633686bd096200ca0bcc06700c618ca01ac02b096e1e9401a83f91f8a221c44986670cde126435e810f006e314423a410f8932127407ad33d099900d607a805f005612743d280350d9e224c443849908122cc408b84bd0bde179c08784450c5238ec08ec4751ec211a2087c1151a7a043c32f4035896e1af424e87eb0e5603d402f802b004612c43d28b41110e12641e587ab0f5200d4662410f9a9e180c23940f580be00ac24e8023096e19bc35e8cd30542103c225866709621cac3f58b4109321ea41ce88430f16146401a85c907ae0aca015c49d004600ac07a8003088a03bc25684b709621e9429f810f00be266426680f7089615ec92a8faf117200a41e6829f2012108c055823b089e0ebc3c5811d110212943fe8ca706560c0c23a854911fe215c0d086c70aed047639584b10cce19bc01b86bd0c9211d408e820d10ae15242bb410f8a7e1cac07784ad096e12c43d283cf1f8a112c2bd84a50052402457787fd0656133429d8e5520d209cc443818719a503d601580ef096e1e940bc844b079e41e402f84a5021e12b421281d108a20f4462780f482f312b425b8331005603bc0bc8185095a12dc0e884b10f4a0f7c1f0854905e90616256837d096e07443fe84a51f8a258402f4179805603bc3d2866702f212944404179895a008c01581790896153c25887fd07be1aba0bcc54f01de12b425b87a5079e017c2129079094a03d40bc8185076103d63fe84b101ea0ac419540f5895a043c765402b895a008c25b849d09621ebc3d6802b10da1a0c0ad88d701ea074408783e2866307441be83e281eb12b42e7849d088a03d4225872b1086499c781402b895a008c015844501ea2f5422540f5895a03dc068c4cd0a7e0dbc577402b893a0a2c25685cf096e12c43d281d100560ccc08780f507ce05a406881ce82d3329c23a40d18f5e1eb40ad88d700860342087c115085d03d625684f3096d00ae09588728047127408780f5088a05a42668023039a191419985cf095a0e1c25b81d109620ed402f83cf066203bc3d387af10e60f9c0ad805911ae247c06880430055191607a8445021e12b40b484cd096e12c42a7864500be10941c381d118e63c7476b845107a20caa322c0f5039a008c222810f095a05a42668387096e0f3c077886d095a13ce0e883e38a7e11421f0c3cb07c6221c07743df87be0f8419543318f4a14ec2a4854f0f5a03bc834888705eb19bc35e86f6804703d4222810f095a05a42668387096e074424e845d05ea112c08b80c918e6008c2a7854d0bb9008e19887fd096e12b44b284b1065619fc0114331896e12b44b280ef00be1e9424c84e10f561ea4333802285eb1174087883f093a1e9417a828b0932129407787ab0f520cc217ac7fd01ea1174222810f095a05a42668387096e074442084b10dc211441588c4f08aa0bd42798645065513ce33e84f318ad1b86087853e8943199c2ea416982d20a2c3d28ba1039905a607781690942073236cc68d0db1160e07682c48943117407788410f4a089c2b28b7f10a2199c57b4487879e10ce1ff834f069a0ece88f86d6866b183c25d8e93130e2f2420786bf00ce18fa0b4c565079e073207ac16908ba043c256849d0f4a1594191832d065e112c07b80e3079e03bc14587af0f5a329c23a847701ea42c419a40f5897a457c39c822901e90cd625b84b108d215c4219815b1d8a08020e7cba1099905a6087883f096e127425887a502d203bc0e786670a9e19a433f88871102129400187fd065614fc15483cb095a1e548048513058a) (q (ReplayFast.packedGroup 6 0x120b9c2b5061606da063c0c5015e03bc00287a507f2225444140af893a0094062845d0f5e031c258805311be12741d585bd0ce612c405740c782e60a2c0028215099a009422e8673093a21ac2de80c50f4a05c41548069018e1b942d7849d113a133441d88310622440c00e858b0b12433428382f5998611d2159c01f0889031e063845c855305c422e85bd00ce0c5c34982a9018f07a422280c705650b9e2d88c9a8567175c22e42a9913a496c7b88a2d035a007440b90610e4905ce012845d093a03141d586730b7a05ca142c773113a0c640f08b711ee108561458773004a117433985bd018a0eac002849d0f4a05cc44e831914862dc4516906b183e0bd40f38b4682e71ebc25884ad10e60f9c02988df015d031624e821501de1eb43d7856500be009422e84b1086205cc06280d1893a159466240c5800a009422e85bb08d2196c02f8431042a03bc06280d10aca127425887a505520acc2ef865f028a0b9c142817100a60b0413d83b6850b017c60d828485cf16bc2aa8e4f0e7a11143b98fa309990a1621882850c66182c266861905bf43ac22242b3886218f432c80690c660c5c2668aef21d60d9487e8444855311742dd846900be10c41e58e210cb6017c077865f0c7a3f240b4429786d61112142c49b1df90856002876901a1031606880c50009073e39980c282e716f473388430e661e2420e83b681a3159402f802508ba127425884ad08420344225857b079a05cc24c87ab0f520d6c7338e5b02f707f43fa417381a2112c02f8173000203ba0b9c0050f4a22440b9864d110105ce2b28025008d041e25680d993321332068c05f0f4a036406881ce81b3017c25684210aca009422e8005093a1e9414580ef0e560aac2a0864d0cb6221c73f865e81a32664256402582e60364012828508ea00143d280d10aca2e84266817b045208848268d6d088a0c84234860d1d32041a0bdcba10a020fec1fe8d8a81a305cc3d2802501b212b45d080d082e712743d28005004a03647c780ef095a112c095857b06461ebc258842b204e3c0c85681f508a22bbc0bd821511de203a06cc025095a00143d2828b01de1a8429f80d90bce12f48f787a5004a0a2c07780050d42127424c853f095a03642f384bd0f521eac225857b204e2b8c05e8887089612c41e5906908a2113c297834705fe05cc14b40d98d4218343128469088a3024757805f16fe112a012c005004a0316145876901dd0096002802501b200943d282b3000a03143a282c3047e17c2062c89d018a111416f822b0e8a112c266820f1bf22c4a062c5ed017a036c225832306d61d141078342804b1e94159828508ea001424e860d0c4a11a422282a9161a03bc3d68c95060e2c3407788410b8617142e3863b0bde02f401280db089500961b580c50686083c01282e685531834234889d061e170c36780ef05520c1e41e860d08d222747a68306861f1894222860d192a11a2183c2d509990c1614c80ee85cf0bd426642b3800a0a143d282b308ea127417382f505750c0e20f847f08f607a41d342f5913a08ac3b98319129a013451682eb04d50b9e25e889d0e720b9c18c894d0c6628b41768d0a85cf127415dccc309990ace00284bd0a7a03bc154d06b1f920a660b4805e850b0014059828b165e03ba128cffb08d1093e6538773063211b439e4139a16212d430990b11fd6158431f919f031a088420a4057869e0d4c11383a8806b1cfc39e899d15ce158443e8f3d0cc500ae0f18138804712dc25884690ae239ba002c02b08ba008c25b849d0f4a000c01a8047000a015c0bc818b01de11dc145867d049e0c3c61c81c8849f12dc22e8003093a05e4023818b01de093c3b9867d08ee28b418a8299187206da127c773197107263b98a2d10660bb417383c083171cac10484a50ee632e409a86d5061e054c0c5868d0cd621f40348225050a0de20c5c887058a41a428985530f2a20d413982ed0791054e32a80ed110e230483441358ee632e409a816101da042c39e86330ac2177a09ac7730cbe16cc346866b021614dc95880690af20c5465940578f4a008c0158035008e001424e872b000611740bc805707f20bd444386b10d1a19ac0348225191604d436a82730512051c1df85b30a261e520a3cfcd0e7e1d140b380ed0cae1de424b917d0039015e011802b006a127422e8005193a112c2248247000612dc077867d0f5a1ebc3d384b1198a4064029880f058223cc11d84b11a262d943b684e909ce177437986fb01921b244544005804600ac01a80470006117425b849d00be001402b80ef051619f426e850880af1cac3d2802d1086399c21884b709621b3c44984990f561ea402b8cdd075e09e413d82c104020e940a3867f02e6054a02bc4310f4a0f2c443868d0cd601a4112813504e60edc0bb83a511be0b041bb823b1945001602f8431048e1cac25b84b10f4a12b40c5886b1cce210c016824f000a0f2c1e682b107a2221c441844b0d1a19ac252822700d21ff41bc832b04e63952002c43119ba0ebc02b8279055209ec3d48201000a051c0a9c6c70b2a1bda02bc5c1075e0ec413c82a904f60b0410088ff1262238418187b908a6015c0e48152849f21ac3d286670a9e19fc4408887094a0f2c3fe83af05520caa0c5c0ef0cfa080a097c18b00a2246409740478556127201ac023008e) (ReplayFast.packedGroup 6 0x1da43ed80ef060e11a41858fef0c4a18bc038860508ea0b56258901f0aea196432e853105a90c2e178804908ea1f8c3ad8806860f15ec25b876901de112c1b5844503d2186436e87e310de199c39082f38b1e2022117c44b06d61114009857b05e62254206822e85e7019403181190f4a1f6c077806305e50c0e29885de85e7112c1b5844505520e3415acfed0c0904663d280130af60d9418c87730f9a2de43dd82b505e6112c25b836b02321112179c0130af60c641b289b506da046451c42b580ba004c3b9857b0632022c15a89b5040e0bae6248608856b112c077836b088a078c68f82b50a66000c395886f0f1e199c000851305ab16dc0b0805e856b11a443883cb06760f6460c805f10de11740b0866701290aa609982978a6219742ef4289a12a0384377428587ea0fdc84a428387a6177a125c89d166210341fc8b6f221a16bc88e90a50a8a0bca124cabd188500668098018846b13243bf831905d6081a118c77f0632022c1034113912a3344394403d936a004c2bd8373234200f408984c884570584162412198ba1822015c049095e00ac31640f98eba1d6426640bf844202fc42783330706178205fc221097612c424e80110932111423484cd0fbe0e043ae812104562cbc25b807f181e1f8411882350496055407c80be845708ac2f7412184421334008849d017a12643ae87df08d2111403f8c0f0fc208c411a824b0242055407c42218976434c3bc849104922cbc01b8b1d017a353c55c87430f4a0f541078d5704420a0c24e8499089611a42b8872b0fbe1e3c2898def0686130442085f88507213c110c1fd0ef212ec55c822103fa1de425d8ab904fb0a5c225424983fa13c41248b1d1a7a3af43bc84bb1a9e2e8c2a385590b0e21bc141822104f90a0e427827d896e19b4162422b8cce08aa124c66709e207f4115884f0443212c11085f68457127424c8c8901dd08861c28abd141d07f63bc8ac283f70b1c1e141f589de136c2da801d213a182a060c08120860304141909483ab19342ef41cf81da197a0bdcb9708d105ce3808468826718f432c8068818b407c23a40af871a1172012c89d05a9004600287a5018a02bc008876901de0a2c001802507e604cc0b980538c7a1964452805282e704cc44e816f02e616c4174883b05c2007432e85850bbd05ce64e84cd046e127423a8763222904ce14f849c81230b1c23e40258022001406280af0ed203bc145889d0f4a112c19180fd004a18f432c906b00d20c5c0298773099a08dc181835a80a7227467b883b058e4522012c44b015e004400280c50ed203bc001849d0516009422e8091083e014c099893d088905be0b386610cbd04ce44e81e901e604cc00e866102161c942d7906a8267168423a81e9113a0c4492d8bcb16e218643ab8c6508d103ce2d4865d0e49014e0578091087210dc20f844b00220014062876901de0a2c44e849d09621e941e583eb00a606842b480f303d2307c00e810b82ce0f0a079c89d01e6007414281e1074e11f2079c31108f607241d340918f4a00140628011015e1da4077828b01fa112c191849d004a1174258809107960fac1ad80531cce0d740858445180603cc0fa81ee82172274115813281fb112c44e801306d61dcc18c844519ee0b1c4014091864622743b480ef0f5a1ebc49e8341088a07a40488dc90b7601c4234865b0e45024639881ce806320f42e085bf0bbe144c3ca8f3503f605ba008c01108960c8c2bd80af0a7e12b424e80c5004a117400284b10f4a00c4077864d1f860f8424c87ab0f520d6c733896902f500c62258323095a12c43d787ad0256409c7818e6703fa032c3fa4011815e14fc256849d018a009422e800509621e9406380ef0022199c31e86591fae01a41148353069a02f41b2887302e60f9c42080530afa0d6a008c7a5000a031405780c701de12b424e802508ba12c400885bb08d2196c32f85df0006406c02982c103e6344c0768757021500463d28005018a02bc06380ef051600c400880bd06a6329411481d50dad00c624e87a5000a031405780c701de1ebc14583ab004a117425883cb1fae16bc04880fd130e159c0188527198a21cc076832d0d0e0f2432f805316be0856464812d859609f207ec49d0972155425982c501da0304842822d0eae303a048cfd70b5e09cc1de80310aaa0b12018c49d0ace000c289872b0f2900463d28005018a02bc06380ef05161274012845d096203f4343880f002209cc001872b198a00c424280910f2a144c1624091877e058407681670442329492c8d250512386c1a6913f025a01a42d2865d0e41004625883c101220f1c151801101da12140188cc481fb1e9400280c5015e031c077828b02e603f41e08091078e0a8c00881d582c203b403485270b5e12cc2b340fd8f4a001406280af018e09cc05780ef095a1274012845d096203f20b9c7a5000a031405780c701de0a2c256849d004a1174258817304520b2413980fd80061cac6628873065a0cbc1f380530bb61e5420b81ef0a2e3e22063c64d16fd02be062802508ba0014375849d09621e942de80af01de031c2568215093214fc07e844b16fe199c66886a50452457c05e8e7b0bb503f62de89f90f521eac1918539204e22e44218e4312d2030c1d28111068607bc47384d3049203f407981d4842b031405780ef1f86))) (q (q (ReplayFast.packedGroup 6 0xf4258805912321bac077844b0646018c0698013048e15ec224836504320a6c02e80111cce3fe428e86c1059a1e4a124c3eb0cf221c410c80108473011401e8475047200f424c875b007a126413e85990b2603bc225832309620924644855d07d20fac0ad80591a26390448c82f91825092601e849904fa16642c9858f089603bc640805f01a615ec0f484b100c6004c35c86cd0da211a430c8721049208bc8268605055208f4437887303da1ecc1f58110855316f42728752849300f40778249093109f601e844b01de320402f80d30af6018c009836504320926644805c847300f422580ef01a615ec02284750932018c00983650eb6320402f81e9048e21bc00882190472373c439423990de320402f87a70f661ec419184b10892107c16388730ad20fac0ad80591016246436082cf06c608e472082f90402147c055864e845f0c4c1fa828d256d08660f481b9058e08641fa9298843307a409981bd07a641ac0418068837b480c00e86610bbd06e629886950551011601e80ef08ea1264225806301a615ec00984b70b3a06e42348045037a1ae435e822f0002017c37d849908ea1674333867d08ba08643ab8194845f1b2435e86b909321f7489c87e70f3a14c41e9822f1902017c04982c70d1508be25886670d061a0432f811101261ecc818805e837b126423a84b70b3a03bc37b86670cfa117424c8475096e1674077800100be06f43f182198c262014405801105e23a6471d8e35097a038406b806920d60862022c4b701de350c25b80ef093212c408a8449008a1bb4364886f0f621ecc454404581de126412a849908ea12dc2ce84b1022a091c02281bd89321d6c23a41b9893242a423a404598a2165c088815b0cfa22ec48580451a89069e44a924911120c4c668403d849200f41e5806301a6004c2bd83650632212c3ab875f0c12012411a8627040e3a7441a81e30b5a01a20cdc79d04c20f4c034403d90961d5c01e801306da018c06981871972035c1f84195830e32e40e7412182ce269c0494119846a01b2085c66b09c100f61b6822f0c0a004c1b6806301a615ec1b28319007a43f451c810b251e2902085c31921fa28e444992650906199c0e190410d9d00f61b6857b007a29045988c110af6224c009831916e60baa01ec60506da00f49478a38807b212c01e875f0c11034e4da827c81230e64598408382c211040cd80d30a560b12031c08306da018c04887bb1c890246031808306da3d1a031c083136a004c03186050122042c30481d30441042e62480828123018c3028083136a004c2bd87bb1eaa310c0dc812080c7020c1b68013136a018c3d2857b06ca173c04887bb1eaa1f0c62181e3148231743048779003201244378fed0cce19f451c862f1eb23fbc86281bd0cbd0246009808306da01744da87a50af60d94048872b0026310c1b68c5d0c121de44da804906ca17dc2c88cfd100d006630e804900e204640a1801d0032065474e40918f4a0c643e68a4110de19f451c8871079643f2041c063002615ec1b2844b06d6020c3e68b7901de11140d381e306321e9468c84788107112c1b5844500c61e94009857b06ca020c085848d012207740f1801d1eaa0c3407788710a220f2c163847a8123020c085848d01de112c03187a50af60d94000887100be0f2c048410b810603bc225836b088a018c3d280130af60d940f4810b003a0c340fbc00110e2017c1e5843b08f1042e04180ef0f4a34642bd801300c6112c1b58445010603bc0d381e90f4a0d9494c82b51eaa01a461985630a22042c7f681f708b90ad62bd844b00c6020c07781a70f4a0256225836b088a15ec0f4800110de017c33381590216025415a41a7858e05e6000805e8107112c1b5844500c6004c2bd836507aa1f5c2068179034e22543539249061a007404181bb1eb216d20d3c7c300c615ec225836b088a0f540f19139081a12643d284b7034e085e7ff8474834f112c1b584450646004c2bd836500921de41108e9d0c0a007408c84690b7612aa0bcc7c300ba15ec225836b088a0f540f19139081a1f5c24c832300c6004c1b281a708f212dc178830d003a2d0c2ce8475044218140bc8119821201c630e898c80c704643d280130af60d9403186eb00e21264225832306d6111418384750ef22b0c302830b0f860f5402e913903c6022c23485710b7637742e989f901e203fc33d8e671a06009c10b408b8092022c26b861d040e143c17882f286171e9461580ee860f01c422580630f4a0c1c7aa87c3061603ba132c2650ded0c2e68f886f0a62199c000822b00bd0c1e031811900e244e424c87a51ffd08be2fb884a80e3046412440638232004c03889b506da310c51c822f00c63d54110812080c7018c91b422f86ca15ec009807106da28e44da81e90232310c117805d1eaa048402487790b4e18bc2378d9b19dd08be302807106da15ec51c8769148226d408c8c430f0a25e4117830700d230cc2d1890902410c1e4da80130af6189c09040718232004c2bd83650932112c25b836b088a01c41ea8f5501de017489c83070c0a08bc39587a510de1e3c33386730dc50c1e7aa83d501de12643d282210c4a11d43ad9095060e1cd48de85e6860f0c4c4d6822d181d08be656865c80e312dc2bd844b06d611140f48119093202243d2801306ca0194031822f05e2) (ReplayFast.packedGroup 6 0x36fc16086c519b9018e3c280110d52018c5a084990fbe126425b8629042d018e354889503d2080202ec06922fe0d3c23381ea808b18f40998fc9062e1f040fc8482807b024c5684013807a001c02e8571096e004c2bd80450632112c03180d306ca01d4024877f046a081c08c88351126163c2d680ef0002017c83586f903863a7203ac08b007a001c02e857108d211d403a87dd010d01d601e84750116001c02e857108d201d400180878996021c2ff407580ba00f42bd804500c6034c03a8012811700f4022844b0646018c06980130af6022c41e82350992082c662879f0939022e02e803d08ea20f4003857117ae11a202ec03d0af601141b2801301a60b740f480191006092c077844b00ba41ac0bc408786ae1d5202ec89d0c7a430c07982c6803300f4003857b008a0064077806f00ba1cac225832304a1006600380450ffa00f400c805f010e022c25b84690d9a170c25886310139022e022803d00c603f42bd4087807a112c191800704a1006601e8168800f0064009857b008a0c6401e806301a60d94003806f01de022c16e8087224a16bc8358298810f186440182dd0632269c3f88b350dbe10f4361860b1c9e430c11f8087102e09a2045c03d06ca15ec00980d300c6011400c80070632112c04580758ee601d204ac52b0f3901d618c80751069022e03784b701de269c3f8800103ba042402f82c708f20f2c04a81c10116059a04ac4b701de1994045c66d0ab901d603780ef0632112c657807500ca16940bc8319058e361c4d3881b19d101d6657933510361e72003c03d0032112c003805f0002011401e806301a6004c2bd80ef00ea07a40d3824b100501d6022857b007a03bc449805f00260c6403180d306ca022c241847b03ba01d2045c03d096e01142bd80ef1126017400180110962018c1e586cf08621cac35e86ab19ba053409840759126116c88e8447111227348524007807a01142bd801306320d940038b1701dd001e01e8003008a15ec008805d0896018c0098773000e03f425b400787561cac2f983230962347c42189891a8608744378c2b0f2206240b28075000e23ec09686d480eb199c33e819508b90066009857b008a0c6403180d306ca1dfc11a8835046216b43bf862703a601a40f18018808b00f403a9139002201740a880ef0932034c0098045009215ec1b286270ef208843028c890cfa12dc0f4862f0466022c2888fef00d241ac21e8094811707a403bc08b003101d601e815101de034c00980450092018c2bd836500ea1ae403b86670ef22dd4302867d0ce612dc10c81e90c5e3d640da865e80ef01d40a88045007a018c009877916ea1814077849909c6112c25887e300ed065e1e990ee80ef0c8c12a90191a8e21cc075815b0676243c48582390bea20f4160823b0ea901d63c2803d02a203bc24c804509c6112c19184b100c6034c009857b06ca065c2f9861d086a1f8c302800104aa40646a380eb02b6237c464890f082e242c03a84b70cfa157419d8339047220f42df82c1047608143aa828100ee134211cc8432542176a03ac05f0f0a08642de86731c8201d42eb4197807a11a40cb8239008a034c317803d02a203bc24c844b0962018c009857b06ca10d430285bb0ce615d410c805e8473011406981970c5e004c02483650af607a47f7803d02a203bc2258063086a46743028c8100be1a6410c419781a6004c02281fd007a12dc234815101de112c30285bb0cfa175c19d887282a315ec11c8b31007a004c0698063008a054425b83650c4e01a40f188870d1a065c2378d030c3a03c44ac84688473004c0228779047101c630e804917c601c211cc06700ca3b9c0224151912a069c8868c010b562cc20a4c28d1eca0b1c32b91ae808b011401e84750932018c2bd8149112a12dc0a8805f0472181413e84e084ff14c4163427d90d600f422584b101a6045400982470cce08f4065c7e30eb61674156824903e637fc68980cb021a3c5c251834509ed09263f18ffe847b1f8c3ad878500222fca11cc03d08ea1d6c2bd805b00ba004472441f78cfe19ec1f78189120907ce3f1875b1bfe175c41e8c510d9202ba0a8c03d08ea16743f1875b10d6112c19184b10026091c2bd844908622014008878500b6344c15681f30c0a0edc1d781770676043433d8f170bb9052601e804508ea112c191806301a6004c2bd836502920f2c598840b07f2017c0a881e9221a07dc22e82018c4a2cca0fbc49908ea1d6c0fb85530b46080423484cb18d243bc24e420183d2186482984ef0cb60c342de848112da12aa0fbc1e902271c9408986b90c3230d423441f3900a202c1568011059a0c043c288d104fd054629d84990fc61d6c25884b70b3a337415680730d9d05260318883008902be689874f0e9a08f442b40738eb605340a4814f0222056c3f38d1304021cb4262874c808b00f424c87e3007a11d424c875b0472011401e80ef08ea1264225825501a615ec01e80ef0896018c00983650002017c0398805002208641178673015d01ce01e80ef0896000402f866701a615ec0f4806300260d942c785930b32092413e867308ba189485c872100e60044117838c80e71ae431284b10312238c0ad800103d20c8c1238449100e0bc436081f700e610dc16784ef06c611a407885c301fe3fec844815101ae19440f9837084fb)) (q (ReplayFast.packedGroup 6 0xc400b8013109a18042fb8ac514c62a94528872b033e16f46df40318116076a00bc041089a178a003c041000e1f0c0988037233a323c03c80bb002e026c69d4017a0d2100c25c807d002e18d2003c041003618540188007011a022a018cac50061028644384070e7d00c689c80a10756006c00c8a6312ee2a945409055147a1cac191835b108639642de864d0cb600c2050c0410036185404680a114c6371450c40a1958a466c513408d87fe00643bc844d044e015c88f8b59078e2fbc1518b5f011a082c00e826b0376182c27d89bd1e661d0203cc7c30ef2337c12c401b8082006c009842f089a022a00dc0410dd6006442784ad09321174234853f0036017c2b28079093a02843668ffb1a7e111460a80ff0162112c1e68deb1cb202e459d40b180be113406c40a18f8612b4020864d0142021c7a2844b09fa3abc3bc84451ece1c0c31780492276064409d80f11f0d021e2d584b9010d01e62dd84b105fa112c73389f9182a302408080ff088a07bc22688e51b56133200dc01908ba16ec29f84ad09620eac00d87c3017604c4366844b1f0e0d9c6e4872f0e5a0c8c07f86750ce23964058401b875614fc00c845d093212b425880410dd621ac008849d22720bf4225801b0d9a090469f8445089a133417f8f77089e11541bd82a70f221e4c41f851917f6068c03c40378f8638f43cf8cd10d2e06c469d401b8c9a0ffc01b80c707862fbc79987d716be0a8c00d85370b6d026e83e8cd0810f0f4c2b340418032021c09284ad0f8604b402f84250082112c19283cd075e09cc3d0917b0135010609284ad025a017c2128019010e096c20c804108d21f0c22e80e1044e16f44c8849f22f605442508d3a82a31f0c3d0827300be0f2c2b283ae825b049400c8087095a010423487c30262112c0968c5f0f86334443e828e825b117405d85bd0f8634ec1f090690136127c0968e2b0889026e04d899082630ffc098404189321f8c23a875b08ba12c42dd84cb098e2e5c39685fd00821d4a098cb7f051e3342096c61922f612cc3ce920321de3f6c01d84ef0b12182a070c64d01c20f4c8f74125824a295c62e8a62824b33c404387c318ba212c42787570d3a0dfc78f8a30823b00740b3865e819f0a540b140bb8f8606e432680a1037a0f4c8344087810e386424e40a18c9a221a043c0bb010e028400c80cf00221594083c2ab1af2144c07040cf8986033a05dc0a1023a028442587650e1d02866788498810f00640508af10022127424c91390176021c24e844b06460aaa043c4750eb60ffc00c845d0b7a11d425684b1035620144038c2f0b26133460b842f088a015c04380bd024a13ac2ec40e18cb6075205dc65b0c9a02ec32f83bb01bb058483740bb98be193405d88870bbe197c8348403077a45ec0b385230a4e00740e78b3708322fe2067cc5d15da295a05dc3d510f60622050caf108d2126423a8f61093900de0a880c6803304c400c80370f862f1c65384a4806f04b400c8b55089612b40988011093a000c39580a100be0c9492a878f022e210c2898037163a191c35940a1803204c47e28f8509490066096813116aa112c25680190f862f1c25280a100be0c941e6842501760ebc13987a10f3e15ac40a81870e7a12f429a40bb96aa04b425680a100be04c400c8bc7094a1f0c3378d3b199a033c25a80bb020e1f0c3b986331ece32e40af882f0cbe32bc84586d48177017c212844b079a1f0c23a84b708d2132c1cf80dd088a03c408b852f0ee618cc0a28cb901c202ea050c13100322f1c25287c3025a2d5422584ad0646254c26687731ece1cf411284bd19a62daa00cc12d16aa112c2568011093a006402f832500061cac92a878f1086051428986470cde0b1200cc12d093a11d40988b551f8a12943e6818b034e006405041a7825a0aea050c12d02623f1425280030022127439584b708ea1f340c5878f16aa112c3b9818719720284014c4ad096214fc7d78029064608ec72c8388831704c40968003034e12740c582ba834f1274395801108d215c45eb85c30cde2e5c380878f0eae133428981871972160a0cac32706b106260b083c282f70f4c09082c482d334f41e3415182c20f52098cb5502d212b4098801302a2112c02f83cd064634cc70a41518c4a1a840a84169826218943508b55002631f415741518bce0abc25e873521ad04c60988b550d42178c25681511d6e11a20a8c44b06461fdc222413196aa04c40a8812d095a11142258ff308d10546306863682632d54096853f02a2272469e81310896111458484ac82632d5422584ad07960f34098805e82a32d5428641318d4218342f384bd1d323e341518bef03e904b65aa81138026213a07ec44f08a2021e0e2808681a70b14726865e819f033c2f7408b86de46a42564087839613fa03ac72b0c9a1a8422e85bd108633443ea88910802334402f83251736112a031c7850446018c22e8067093201d444a81e90d4a0b8c23a8113112a1a9417184750eb61cac2af82e521d20fe4225805f064a05ec0f486190e460aac32d4075896e021c35e8074810f12dc3c2822300c6117400884b1050e09cc03a85bd0cd202dc325805f028a0fe41e340758cd601d422584090fae221a03ac66b09321e140088d790a260b140a28223050e018c22e872b0a7601d402f87d709c101d6258827704f6) (ReplayFast.packedGroup 6 0x5c01684fc802f00143b48005002e1f343b98fb911260c640388b730a59006e00288930035005e00b805b08d2010422e85bb0056127402d80050e56109c6628c9d039900ae0028e25002e016c2b884b70f86010422e84691bba34fc61a80f1088a11d43bc8cb900561cf2020c01700b611a402080a5093a11d402d8f610931018e3f482d0802f001400b889306321f343b98af91f72018c038811900d901c600288930f9a0cf2031c00511261dcc57c87cd00c62532036c00506321dfc4498b73166201b4516888922060bb45664063800a0c6444981bf145a3ee417685af166245240b5401b8d9e1f545b786d917710066163847e802f006400b80051c4a016c00d8017093a004422584990646041a00dc0170c1a006a00bc05b006a44e424e8011096e112c24c8005002601c4358808d08ea1de400b839b00c6189c03481e300ed005e02d872b08ba0c8c12384b1088a005c02f843106b608ec42182c118060a1c4768ce2802f016c25b845d088a380c24c84b1000a112443583ab002e1ae436a82cb180624f41438d0f054a01e2046c05b093a08f424c407180b600d489c8011096e12640528216806b1f0c02d8071099a17cc25b844b093212c40098323011a117427e802d09c21af44b985bd0cd200d43ab87e3046e210c1ad872d08723fd43a986410916110c0558270811b016c03884fd00b612dc04c86bd000a039c3e1849907f213843338cd3051a05a4628836908e901c602d804108ba091c3c284b70896126400280130f8602c4016805f1cb6023408a807108ea1d6c05c4071800a01c431386d88173016c24c87e3096221ac2ce80cb17e60ab433d810c811b11740468444816325cc23a87790e7a32e470184af088a00ec01540a78722078c06f8142814b01041104071800a0e6c3678887081a11c403840a1800a0e4442987d70215016e02d80050226052c00c80a0805b1f0c002802d0db219ac04840998cde00140208d3b166212f41e9809881431a74425408d819224f460183cb0119027e0028409157e10cc23183c3223e058460583d50db2138204dc6d9045220b2048c1490a621a52046cd3b041e199c633899080b70afc00c811280831f0c0028d4f00b5005e0468017044a1b6200bc005002e01043bc808d10f21b643358cb90626322c122814708c626b2046c00507f2037432f404188c200dc43c866b0e8a12fc8bd84970082182a03ac6d500e901f6337802c80f307dc42f407586060472020c09f0b6500de2ef865f0c2e4742016c00507f2221c938822b0a621e641638f8280371a8400288951e4e02444404019800a1024817400b9c820b4c42140078a261922002c00b000e0064002801300fa12c425684b708ba112c35e86690b7a0c8c56e8f871b9239bc5fd81ff0c92190424a80ab034a097446e8102800b0014005801b000e00641998b93011601e425684b708ba14fc26686bd0cd216f432486ad0a263d7c4d38999033a16f409f85d7005a029c4f2400b800a006c0038019006e002c020844b002612b402f83cd13d21dcc7b3820f1675010600c801b000a00dc89b800b8f7a002c09187711ad60f4c8bd91ef120e010201bc01b000a1ef403a800500361ef409080371f1a44a45af40378f7a04848349261006d01d6335817a806f00dc32f80418d1a01a2002c07d000e12dc00c845d008200142de86690d7a127425684b11d8e27e42eb8641048219240ec8003014a15b428c851b0e561e4410f827503d9012633d84ec808301f4256801b0f9a001c020805f0aca01242258013022e0f3419f820f173d012603e804100be006c25687cd17420362020c01b00fa127414f801908ba12b4003808d0896409c02082370999010619180170f9a32e4020807502a6008c0248984811b006c03e849d053e001c25b84ad0f9a2dfc0468667088a121c62b83a90d720102016c5bd005902363e68b7f0d1a19ac034822904c6214203ed13700f3006c3e68ba10add01d600b87cd026a1dcc65c86d502a62fbc024c3cb10fa2e640698e3080831f3409a403181aa0d42016c5d702ea190200dc0070032129400d802d095a12dc22e87c300162204225866700620eac00b85bd0d7a0d9a018c01b000e12943e18881164a0664005802d003213f40188412806f19ac1414031858610b2016c01b000e12940058af90af631f2014c1df0039006e56080110932001c2569139094a12746bc82870032117439584b7096200b400d802900be109c13d827705823eac075867b1de500a600384b7157e005c22580130051006e35e86c70d92005c02f856504f2399c0974017a0ce082434683d4800f001c44880170f7a220400d864c802f005c0038891093a01d4591401b973a1ef44488fc3164a22040188ccd00363342018c8910c0e084c22b401b858615ac3d0890d0a69005e0898b9d000f001c24c84ad0036010400c80170896004c19189ed099a1de401887c31ece028410783cb067d00c600881070939005e00384ad0082005c3e1813100be048c4cc87790999005e00384990082006c30a801900221274083933d0aca02342664007800e00c400b8b3d00262b1200bc0310026001c020801b002e1f0c30a8779197202847b38af90e7a333443e913b095e1c0c0c88037158a49ea01bc04901d100c60208007002e048c3ab87792365005e0038d9f0032)))) (q (q (ReplayFast.packedGroup 6 0x12b401984b1095a026422584690b860e2a019c4b1013200cc22e85bd071500ce04c860d13da084402584cc805b10fc011884f0896026403c8027005a11740198a17088900ce19182ab093a1eec7b781e5087a00e2016c023004e01e4012889d109e112c25880990c1a00cc1428051093a0044001802d0cce1a8c826804116f20c5c150872b10ee0a1c3c783eb04e6145428d82c902b6065410787391bf20d0a016c60d050a00cc44e8bab0bce007416384bd062200b406940518c1a1eec4d3841120421bbc84a83971aad012e34f86a30c6500e636f81e1113a18640848e4f0e4607042d7818d017100ce36f81e1113a183427a872313fe3dc2012c04d0ee22274019802500a2012c285803920d611ac96e40518066185405987710b622274287823309ae02e400e8311005900e644e91a103d2307c277402580661854059889d004a0c6401c80b903ce3a3c016404d83c222742d886df0c2a1c9a020c60d209a0c5c3518b79005620ec4198cf7145a010438b89f505da013424092bb04d60e9a020d04d01be1c2c0c3883b19ee00ec37f8b830c1500ce30a85b1113a3ed438f81e709de2de418882e6804f014442780990962112c22e8027095a00cc23485bb071500ce4278099004e12b4225807900460244065402780a2213c22580790046010424e800300661cac266808f08d2009c3808474804f117404784690082127400884e300a611142dd872b198a2f9c5ec878f064e0ca42a58489004d023e0208011093a117432d8095088a032439582870f1e09cc28985df0cce196409985d716f243b4420808e814b1cac04ec86f0f1e199c37140918f76006432d865f0cce18f432c8133051a06bc1e588730c660292029c89d234207a42d0865d0cc204cc311801c80831eec0dc82c70082269c0b7863d012204ca019c0250ee600cc835865916f2014a04ac65b113a07a472786190e4616bc2d4813320d60b1c4a84079909e01f202dc89d0cb6423402d865916f1016e44e865b211a0b9c18b813280a3014401140558ec21d7c50d4051887e18ec059860d1eae196c01b80510bbe015414486170e16016c30540378c76183432d803680ab2de40c7882280a318ec306865b0b7200da019c319004a227483581c916f2079c079800680571eec01540238066008c08b884f0132112c25b845d0cfa01445ea84ac80a3117425b809900a212dc04c867d00be12c480c8c2b10e60f2c1f48054804700cc4278099096e117433e8023095a02dc02cc01110dd008e22e84b70132112c02c802300a300446154023863212dc04c867d09621dcc191807900a2008a03cc7fd1c062212028c7bb00a20f2c835833f02f6083c2b0874080a3006402884410a661b540d982c70fe60bba02cc4b7013219f428440558ffa1e1445585490a9a1bcc2ea86b90b7a0142020c0190c6a1e7c3ce819b012a0a4c29883f70081014600c85b30a6207ea019c84f08960144266803313da12b2019c84f0896014408b843f00be133425b844b0962026402a84750ec600cc24e801100061cac88a898901c2495c3c84033899a015423a87630892112c25880990ffa1e1403c86bd0cda0c8c0198d1f15de350c4ee809d087210dc455883d0a922ca4132405180b202ec02f843f013612b404c849101961dcc3dd8efb030e12f40284059887e031c1d584b7096202642e785f309220374191849d0022000c3958d1f1086350c10e898901c21e443c780591192124c79a88c5015a0d7a070cd43043a038202ac7710c3501463b987bb00a218cc65c89a702ba355c02a40df8c26037a06ec3190ee61eec77d80dd1972061c25e81b320d618cc0ae841507860134231826e81c3262407540df97922eba06ec7bb049d0356130839281a743ec03440cb80222b3a063c179013102ee0008098800b001409c40b9800a1a4a05bc005035102d600283a28163001410140ab800a1572052c0050539028600284de813f0014246409b800a11da04cc00501dd025e00286b6811b059447d8c0f1e6a1e4203cc07900320b1c299807080fb0014182406f913a01ba03cc0190d161a443df817a80ef00641e18bef058e1b54038c5310b6501be306863b0cb61c347de8036805722744d38831106616a4015405180a220c2036c79f137220cc16d831a80b7049c4144051995e1e72020c163003900d644e8c8509dd00b60f3800680570c4400e400b8b7a002a00dd337211100660b08d510241001e1fb8018800b00143b48006802f0b1c00e81e108f9001e0038b55000a001c204801b1a76026c01a845d096e001c002801b0d7a16f42048d3b0cce1f0c416820f002e133400285d50bae1bd424f80bd012e2eb41b28391046e111408d8256803700d400b84cd093a00ac00d80b4805700d422e85bd096e19a4016805f093a005c26684b10d7a00ac24c805b17fe053c0a687310e66192405b851905b20142015c02b000900b601a845d096e001c55f802d0082051402d80a1013d016e33486da808300142048b590dae118c5c74035800a016c015cf6b000f00ac08984b7002e0014020806f0f86026401a86bd08d2170c27e807d000a0fe4443866719a6001c7b2402b822611742258323096e12c4002804100de00d42348571005619a473740418226005c020811700bd01060898017021e00b600288930f9a34a4002402b80b6) (q (ReplayFast.packedGroup 6 0x1560a58055109502b65f58000812b1dc467f4093a2fe0002040c001130e1cf43a28907209a17bc2f3808101b60d241a5852902fe389a048c0010c1a42cc7ab80b50bcd023e5a88000811b00040718360811342d4000408797420002042c00101073f24817407d800207a41c886190281013625e80670f8a060c02640518c7a019402883d300fa3d54877407d8112197437e85b6809b00048368745044e1062015c771009a00aa03cc00100d2025c30f89070cbe13e428291d080a3019c7aa83d3209101161a68000806f00043069043212a019c2028229113a2de418b90f90592082c8bb80c101b613bc58285e517562bac4144033810a0002016c0010722184c3e440238d0e12a200dc0010cb622740f483910c32011439140138d2237b2007c3330001002e33e84b68003008c005800f02260264258844b095a04ac24c857b0a7e0c8c1c58f03204e331c0008873215a1744116849d00be2c24333820f08ba111493685b8801f002c08980990962112c256812b0af614fc1c58f0310e602f42e88b090cce11742228e350046126425b8099001604ac256844b08d215c4854887308ea0144222800f159d002e00980230226126422584b10132006c22e800b08d216ec0168cad0d9a19cc24e8fed01561e943d887b307d619240758513082e43bc19185691c82147a016c1130896008c00d845d001602ec02f802d006e01f423484750932132c3ad87e3006632f4266403388ea126422e84690b762f5c35c8099006601e42338133010601a40f382d52125020e3e283d3037206f201bc1130896006c22e800b006e01f624e82fd08d100de089844b0046126400d845d001602ec02f84690b761f8c01684b1006e133407c8323046e18e4421872f1fea09343a9402f8c7a00ba01bc079026600bc835806902c22fbc01c402f8f8a021a005c113003611740118499005a112c017800b099a01f423a803701320c8c11b863920320d6c21c80990ce612c40558fed07d21ec4075862b034101f60118113093200bc00d845d005a112c27180370b7a0264191901910861cb439780990ce616f425880ab1fda0fa43d880c302b6242c11c40378046044c24c87e30132196c01b80618082018413f869480c301041fa8d4c801700bc089801b08ba008c24c87e3005a112c04c800b00c20a2c24e872b1fda196c04e406188ba1114064809900f20184020c65b0b3d002e123802f0226006c22e802309321f8c016844b01320c8c005865b006600de14580a50939002e04c86730b7a406425880ab1fda0fa43d8884302b6134c3a8800a803710fc0898023005a1264306802f050a006c26680f9006e010411b841a8083112c020904d064608dc6a6841f06b500de01181130932006c07c84cd005a1834017828508960c8c144823706b6107c6a6841a803700b401783ab0226008c24c844b0962026434d84750eb60c8c00d803700fa0a2c24e8c890e561f8c33c867710e20fa4046407d8c1a0a14020904d00f31f1c11740418c1a3d5c74c8d3d08820f1c6ab828d2129006e306828503d20e6c144804106260894184841f058e13bc1ad822d04ce006c094860b1efe136406b402f822601f2016c113096e008c24c844b096202643f1802f099a03e401684691e3605546a1825506aa03ac0ad8801032a05b442140518cce3b7a016c023022600bc27e84cd013e12dc2258099005a014422e867d064608dc1d3887306b60f2c20f847d08f633d415c4051805a008c089802f09fa133424c809f096e112c04c83a7064608dc1ad841f00a211d420c8ccb093a01e409e8cf50c6a0f0c4618e2e80f3194c14982e1079233d42404051822602640118369097634f4749866710e60f2c1e2861108f500b60118113005e13f424c80f9099a1f8c04f84b7089612c404c8323046e18e41ad841f087200b422e867d2032014462886c71e1e0d540ab40518fc63c6c62982551a8e1cb40618078805b008c08984990132014423a84191996127401690cf0e7e1cf44ce84bd20bd00b63098e3b056e00b2028c113004602641b484bb1dbe199c43983cb15aa184443783c50f4a0a2c0498745057a35ca017c1130046126425b844b013200bc2348571215211d4000805f00a211740fe80bf1a9e1e947aa8d1f07ee0584347822b0cbe14c43cc8f690dcd014633e85d2805f044c028845d005e1114089844b019212dc04c867d0046126425881f30132112c25b867d00460324191887307d2406424c84b11a8e056c48582390bba16fc25340798cfa387c031c7e301d6056c48582391a260b02017c113096e0264028845d0cfa008c24c844b0962112408a9019005e11d42ce8c5110de1b243d887b311521bea017c113096e0264028845d0cfa008c24c8e1f02260264258844b0046126425b805108ba0c8c03181150892406433e8255185603ac3ff807911521bdc363802f034101e636481a30ded018e27190190cfa1f8c12a8d4701d6056c4858d130582210c11c872d0185014e336907280a3044c22583230046126424882470fc6112424c84750eb612dc2ce84b10132018c6a182550b360d54360404b80720a3409940418c1a07a41cd9299051100e60b78297003900de31d8ebd006d00ce1cd81e904321f1c7aa813307ee020a016c58d1c69008e0098022804f13546ad4023804e008c427844b005a) (ReplayFast.packedGroup 6 0x2640088001000600ac3dd81351ede1334121853f0116043411b801708ea1d8c00c879d0fba269c1ad819d107e0cbc057401980aa133423a8763046e022c30b917b0e8a083c00c84450086095a00cc4ef0c32182c08480290075005e01587bb026a004400087710b622bd404a811b00d603bc03483a90245004602a8087000212b4001845d001602dc002c0111fd9000602a800b000a11a406280550016001423486cd0006117400087cf0fa2024c0764001810e015400580010022347c25b800508d21b3444e800308ba0ba41739103062200742c591a101d9001602a8087001600040088d1f096e127405d84cd0056009417a40018056032c001800b0f7602f4002889d003200044d387f1019e078440e8d55002e025439380bf08cd000644e80bd0f76032c3ce8261007a06b417482c708ca117c2d4852500010066005802b0006001444e87bb019600d400c89a7087a078440e80dd08fe1c940ac8819020a02e200cc89d017a00f40d682c708ca117c2d480d5021e1c92002c055010e0264224845d0ce616f41d584b70d7a012461582d70dea05f40794003810e0154015800b00f61334002849d0022000c3958d1f096e02cc23a8173010e015400580050022347c25b8037005601ec04280d701920402002c05500161eec653847501a60154015807b099a1eec65384750ec600dc256800b000a075c1d4810d009600644a987dd007d00de04380550016011c0088d1f096e02cc01b80de808f002c3dd8ca700ee0154015807b099a041c22287bb194e11d40218763006e08dc1ba8047134e033c80890f8808f1e7401e8caf058e441c07280d480570154043800b00be016c22e867300562d2c256402b80aa016c005802b0aca011a015c055001600ac234805b08ba01bc03ecd3908e901be02a800b00b600ac23486cd08ba16f43b88af50236024c60e844480570154005805b08ba16f4068805501761334005805b00be00ac02a808701321e1422e86730ffa12dc35e8d1f00de02ac158847507ba38e4455402b805615940278055046e10c416f807d01e2328a037c055010e11743398771127e3bea02dc05500be01bc256811300aa016c256406f810e0154005806f011211a40088d1f096e02cc06240898f76329c005806f00ef015406f406f80aa017c016811d088900e602a808701321cac256845d075621bc66286850d0e0cb4438879107960f9413980eb042a06da00dc0ef0786058488f810b00d1006604d81f0801710fc0438055003601bc00c849d00221cac03b845d10de00e4005407780aa006c0378019093a01ec266812b18e901be02a801b095a017c0898055003612b402f805b826a036200dc08700aa01bc00d8077093a00440018023096e196c052401b80aa01bc05d84cd003612740088023096e016c17a402380aa021c615845c80370154043809900be01bc22e80bb099a1ff43c28565046e10c41ad8375088a008c734801b096e30ac455853b017e02b2037c05500de00b425b8089088904ae37287630c3611d208ec05501764b3c266408980aa021c08e8089093a0044001886f010e026439583ab08921a0c34088710f220a9c007411d80aa02ec2668375046e04665f0805e80730154043865b0072127400880030139044e02a80870022403a076cd3f0889037e23a80d3a03e11a204cc0550961021e02a8098809b03bc069804c8083018402080d7051a408c7c0406d87a61f140cb8fdb0b66148407640198f763dbc09a8019007201b403a86d50b66155c07740858c1a044c18f407b818e1dcc043807b16f20384081404b8c1a044c08c808501920c7a01cc03901ae012a067c0cb023a10f406740bd88760a4c0954005817a0012033c0df0262019c0648102826304c4826813280bb15cc066400180ba000209dc987000104e619a800081b7036c000403d807a000202bc057000100160028000826b2e4c0004133866e0002098c2fb000104be55c800081ef03dc000400d801a0002096c907000104ae7bd8000825340bc00041278d7e0002092c8530001048e12f800082431a24000411d8f6a000208dc61f000104665a78000822f1d240004113a0860002087d2d10001043622c8000801f003c1f6410b98160002083cd6f0001040e8af80008203140400040ff9f920002079c00f077103be7eb800081d33f6400040e79e3e0002072cd950001038e64e800081c3039400040df81c6000206ecad10001033600780cc81af0fec00040d387fa0002065c3f3000103261148000818f089c00040c3871e0002060c395000102fe1c8800080db026c00c8f6f00da06bc36a879b0b6502f6000861901c642c414484bd0e2501ae0008771089a187c0eb806b15ea025422c89a700d2056420a406b80021eec7b7861f1c0900e609980390001012e00c8bef00960f1a01cc019058a00e41e9806a814f196c2ef4089887e01de00083f300ed02162c0800080ab213c02a91a900aa213c2178001011211345784055817a213c02a8d90810700040f4861f265a186405386bb1eaa3c5202ac001017a0152018c0010c32089c0f480850f8a1d142ad856109661c8401884ef0522086a028c00100a2020a05ec08915e202d60008779099d02264278365016a02248d4406d8f3a1e7c03683d30a62330485e40b5800202ec05a884e8177137400040b59b22))) (q (q (ReplayFast.packedGroup 5 0xaca003c0550016001423a875b0fc6001c24e872b0012314c26640098002015400580870132001423a8007093a0a2c3ad807f0e561f8c071805f19561664054878f0a3a33ec45a8014800f10fc02a80010012133411b80050832046c027800d08ba003c03080bd013e1b5403a831d00da025c0c9818d00e2001a007c00100aa002c0438099046e001423a87e300be005c1b28375088a020c2cd84b705ee19f41d08c50801b01540168117088a1a3c1ba8017017a01d2004c0870132002c02a800101c6001423a80c70066117402f87e30eb6344c41582c10012014425b4009810e19f461587a51cf9001602a800b0022002424e80f500020154043828b04420012004c055010e002c00880090fc61124009845d0ce602d426680f9001a11a43668fed18a621cc3d987b10e5e003a006c055010e0044004801308ba3fb4043800b00aa002430a85f3016a03e426680110026117433985bd09c61f8c00c80bd09de0034222837500160154266823701f2314c3a984c1236a1d2a006c0cb017e003409281210a52009a00cc0550016021c04c87b10f6608dc3f1805f0aca21cc42183dd0e5a04443a989110915004e000869b09761884040812d1eaa413407085e88023002421f80550cb60044009849d0016021c39587e30139004e043800b00aa004432d87e3008200bc02f856501fe10c4094886f099a03e4333880521d6163c48484448023000404380550f4a0a2c020802f011e03fc2668237002e0d941ba8045088a032404940098016021c02a80990fc6112425b80110d7a19b468f87a50f4e1ecc3d8808f099a03e44398f1b001e11740468139088a11a42e186cb02aa2e1c67086491d360022007c0990b7a19040bb800f083a0eb43968842802301540438099001612dc224801108ba19f400c801308d215c4439886f1eea1ecc69f92848033000404380550516008a009c08700aa12dc008845d0cfa21bc043800b00aa0004008845d096e138c3d287b30f62023c26680f9046e004c2228375002e02f436a807500da01e40c6801b04fe16ca00bc0550231004e0008115017e004c05e81250daa01b2009c055010e002c04c867d00be159443983dd00c6056c46b8ca301460332008c05500020234222801108d215c407d85fb10820614266803304410046000805509761244009860f06d2133406d8bc9046e3d542a8400b8002015424c40059fda1172001c0550ae212dc62b844480030154043800b00061174000801108d2001402a807d00aa021c04c87850d9a12b433985bd0ffa1dc457a811b00d205c416b8fed07ca22ac2a1864880230154043800b00061174339805900aa) (ReplayFast.packedGroup 4 0xbfc11b80070832045c03280e10206083c129400780aa0014001850303ae043425d812d024e10fa001c00b013200040438055000603dc2228007001211d40638005095a028421484690122021430686670d3e04b40e388750206017a004c05508ea12dc124800a800f1de425d812e8007015400080050f4a00242818003000e019c02684190752045c0c381228007002c0008055000a12b426682ff0fc6000c2cd40098f4a031c07b808f0e8a0024043800100aa026400584bd08ea11143d887b3000a12b42148469012218ec2f2805702060f2c02f807319b9002602a87a5018e1d1424f80e70eae023c23a800501ee10bc22284b700aa002c0438005095a07442ce87b10f6613dc6468181186e047c3418020800f0154000808709761884145812d04d9000e00080550016021c0468445099a12ec25b84ad0f4a0a2c09d812d024e000c43689a0800b000402a800b010e001423a875b000e0024145849d001a038c106400d80aa002c043872b0fc61594662886f0c861e3a004c00b00aa001c00284750eb61f8c00484cd046e00347f18468801b000402a8087000a11d400380090832046c006813708b9003602a80870016021402984b68013002c043809900aa1d6c3f180e3018600cc02f845d0ce625cc69c8873096e11a41ed8d130062)) (q (ReplayFast.packedGroup 3 0x406c07582c10f4a0a2c063874522f6127c3ce90ef0ad2162c0088445085e292407e40118012000c8bd80c70182177c02a80050cce158407480b080130024007c0010016021c02a849d0fbe1cac145800308ba0014256811310de1e3c02f86670cfa19cc28984b7014e00e4420854080130024006c0550016133411b8005011603e425687e318f62fea004c08f0f4a001e04380550006117400284ad10de403c33e867300be12dc020843e8007002c04380550002000c24e8007099a088423a8ccb096e1d6c145800513a221bc2658667012211a2003c0550dd2002a001c00100aa002c00284ad0006133428180f90116) (ReplayFast.packedGroup 2 0x3c003800d00aa002c04c80870f4a031c3a2849f0f621ecc3d3800908ea1d6c001845d000a12b43f18d13203603ac0ad84170582235c0008673003e01742ed4001800201540058099010e000c22e87e3001211d43ad80050a7e344c3d987b1095a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h63 h64 h114 h123 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z809 1),Z4019,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 Z308 71),(R (R Z3205 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4119,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1638,Z2343⟩,⟨⟨(R u27 Z493 27),Z3546,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1184,Z1837,Z2464⟩,⟨⟨(R u6 Z650 6),Z3936,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u71 Z1997 71),Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2898,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u114 Z880 114),Z4039,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u27 Z1535 27),Z2260⟩,⟨⟨Z368,(R Z3312 u127 127),Z368,Z368⟩,⟨Z1057,Z4144,Z1057,Z1057⟩,Z1695,Z2367⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3703,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1215,Z1879,Z2483⟩,⟨⟨(R u7 Z691 7),Z3956,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,Z2034,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,(R u57 Z2928 57),Z141,Z141⟩,⟨(R (R Z948 u91 91) u115 115),Z4061,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R (R Z1583 u91 91) u127 127),Z2280⟩,⟨⟨Z425,Z3373,Z425,Z425⟩,(R u70 Z1099 70),Z1746,Z2387⟩,⟨⟨Z578,Z3896,Z578,Z578⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1914 6),(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨Z735,Z3976,Z735,Z735⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2074 57),Z2783⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3095,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z989,Z4097,Z989,Z989⟩,Z1619,(R Z2326 u125 125)⟩,⟨⟨Z460,Z3445,Z460,Z460⟩,(R u71 Z1146 71),(R Z1798 u115 115),Z2419⟩,⟨⟨Z616,Z3916,Z616,Z616⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u70 Z1949 70),(R u51 Z2656 51)⟩,⟨⟨Z775,Z3996,Z775,Z775⟩,Z1493,Z2156,(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2883 u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R u123 Z2215 123)⟩,⟨⟨(R u71 Z312 71),(R Z3210 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4124,Z1035,Z1035⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,Z1191,Z1847,Z2468⟩,⟨⟨(R u70 Z664 70),Z3942,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u71 Z2003 71),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2902,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u114 Z889 114),Z4045,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u27 Z1540 27),Z2264⟩,⟨⟨(R u1 Z377 1),Z3317,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z4160,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1718 u50 50),Z2372⟩,⟨⟨Z555,Z3749,Z555,Z555⟩,(R u57 Z1226 57),Z1884,Z2487⟩,⟨⟨(R u7 Z701 7),Z3960,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u91 91),Z2045,Z2756⟩⟩,⟨⟨⟨Z187,Z3052,Z187,Z187⟩,⟨Z952,Z4080,Z952,Z952⟩,Z1587,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z437,Z3380,Z437,Z437⟩,Z1105,(R u51 Z1752 51),(R u63 Z2392 63)⟩,⟨⟨Z590,Z3902,Z590,Z590⟩,Z1309,(R u6 Z1921 6),(R u51 Z2604 51)⟩,⟨⟨Z749,Z3982,Z749,Z749⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2081 57),Z2787⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3104 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4102,Z999,Z999⟩,Z1623,Z2330⟩,⟨⟨Z469,Z3471,Z469,Z469⟩,(R u71 Z1153 71),Z1805,(R Z2434 u127 127)⟩,⟨⟨Z625,Z3920,Z625,Z625⟩,(R u27 Z1377 27),Z1958,Z2666⟩,⟨⟨Z784,Z4000,Z784,Z784⟩,Z1499,(R Z2165 u105 105),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2888,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z4029,Z847,Z847⟩,Z1526,Z2252⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3304,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4130,Z1043,Z1043⟩,(R u1 Z1656 1),Z2358⟩,⟨⟨(R Z525 u91 91),Z3644,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1198,Z1851,Z2472⟩,⟨⟨(R u70 Z673 70),Z3946,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,Z2016,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 Z902 51),Z4051,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u63 (R u27 Z1547 27) 63),Z2268⟩,⟨⟨(R u1 Z386 1),Z3321,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1077 6),Z1724,Z2378⟩,⟨⟨Z567,Z3810,Z567,Z567⟩,(R u57 Z1234 57),Z1892,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3964,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),Z2054,Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z972 u148 148),Z4086,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z446,Z3386,Z446,Z446⟩,(R u7 Z1118 7),Z1768,(R u63 Z2398 63)⟩,⟨⟨(R Z601 u5 5),Z3906,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1319 u89 89) u122 122),(R Z1926 u166 166),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z758,Z3988,Z758,Z758⟩,Z1484,Z2124,(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z4108,Z1003,Z1003⟩,Z1629,Z2334⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,Z1163,(R Z1822 u164 164),Z2450⟩,⟨⟨Z633,Z3924,Z633,Z633⟩,(R u27 Z1381 27),(R u7 Z1971 7),(R u114 Z2685 114)⟩,⟨⟨Z790,Z4008,Z790,Z790⟩,Z1506,(R Z2169 u122 122),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2892,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z4035,Z872,Z872⟩,Z1531,Z2256⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3308,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨Z530,Z3670,Z530,Z530⟩,Z1207,Z1866,Z2478⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2023,Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z911 51),Z4055,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 (R u27 Z1553 27) 63),Z2273⟩,⟨⟨(R u65 Z405 65),Z3328,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),(R u114 Z1731 114),Z2382⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,Z1280,(R Z1902 u69 69),(R u114 Z2583 114)⟩,⟨⟨(R u71 Z727 71),Z3972,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2063,(R Z2779 u50 50)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 Z3085 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z976 u148 148),Z4091,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1614,Z2317⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,(R Z1132 u151 151),Z1783,Z2410⟩,⟨⟨Z609,Z3912,Z609,Z609⟩,(R u27 Z1336 27),(R u70 Z1941 70),(R u51 Z2652 51)⟩,⟨⟨Z768,Z3992,Z768,Z768⟩,Z1488,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3198,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4113,Z1019,Z1019⟩,Z1634,Z2339⟩,⟨⟨Z481,Z3522,Z481,Z481⟩,Z1172,Z1828,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3932,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1385 27),(R u71 Z1988 71),(R u114 Z2689 114)⟩,⟨⟨(R u1 Z802 1),Z4012,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2857 u115 115) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z4020,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R u123 Z2202 123)⟩,⟨⟨(R u71 Z309 71),(R (R Z3206 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,Z4120,Z1031,Z1031⟩,Z1639,Z2345⟩,⟨⟨Z496,Z3550,Z496,Z496⟩,Z1186,Z1838,Z2465⟩,⟨⟨(R u6 Z651 6),Z3939,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,(R u71 Z1999 71),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2899,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4040,Z882,Z882⟩,Z1537,Z2261⟩,⟨⟨(R u1 Z370 1),(R Z3313 u127 127),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z4145,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1698,Z2368⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3706,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 (R u27 Z1220 27) 57),Z1880,Z2484⟩,⟨⟨(R u7 Z694 7),Z3957,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u91 91),Z2039,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z161,Z161⟩,⟨(R (R Z949 u91 91) u115 115),Z4077,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R Z1584 u127 127),Z2281⟩,⟨⟨Z431,Z3375,Z431,Z431⟩,(R u70 Z1100 70),Z1748,(R u63 Z2388 63)⟩,⟨⟨Z579,Z3897,Z579,Z579⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1915 6),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2076 57),(R u114 Z2784 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3096,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4098,Z994,Z994⟩,Z1620,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z463,Z3446,Z463,Z463⟩,(R u71 Z1148 71),Z1799,Z2421⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u70 Z1950 70),(R u51 Z2657 51)⟩,⟨⟨Z777,Z3997,Z777,Z777⟩,Z1494,Z2158,(R u63 (R u51 Z2811 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2884 u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z4024,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R Z2218 u105 105)⟩,⟨⟨(R u71 Z313 71),Z3301,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4127,Z1037,Z1037⟩,(R u1 Z1650 1),Z2354⟩,⟨⟨Z513,Z3635,Z513,Z513⟩,Z1193,Z1848,Z2469⟩,⟨⟨(R u70 Z667 70),Z3943,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u71 Z2004 71),Z2710⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2903,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4046,Z892,Z892⟩,(R u63 (R u27 Z1541 27) 63),Z2265⟩,⟨⟨(R u1 Z379 1),Z3318,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4162,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1720,Z2374⟩,⟨⟨Z556,Z3756,Z556,Z556⟩,(R u57 (R u27 Z1229 27) 57),Z1886,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z706 7),Z3961,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2048,Z2757⟩⟩,⟨⟨⟨Z188,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z188,Z188⟩,⟨Z957,Z4081,Z957,Z957⟩,Z1598,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z440,Z3382,Z440,Z440⟩,Z1110,(R u51 Z1754 51),Z2393⟩,⟨⟨Z592,Z3903,Z592,Z592⟩,Z1312,(R u6 Z1923 6),(R u51 Z2610 51)⟩,⟨⟨Z751,Z3983,Z751,Z751⟩,Z1481,(R u57 Z2083 57),Z2788⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3158,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4103,Z1000,Z1000⟩,Z1624,Z2331⟩,⟨⟨Z471,Z3472,Z471,Z471⟩,(R u71 Z1155 71),Z1812,Z2435⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1378 27),(R u7 Z1962 7),Z2667⟩,⟨⟨Z786,Z4005,Z786,Z786⟩,Z1500,(R (R Z2166 u105 105) u122 122),(R u63 (R u51 Z2817 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2889,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z4030,Z856,Z856⟩,Z1528,Z2253⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3305,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4132,Z1045,Z1045⟩,(R u1 Z1658 1),Z2359⟩,⟨⟨(R Z526 u91 91),Z3651,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1200,Z1852,Z2473⟩,⟨⟨(R u70 Z674 70),Z3947,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,Z2017,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z4052,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 Z1549 63),Z2269⟩,⟨⟨(R Z391 u137 137),Z3323,(R Z391 u137 137),(R Z391 u137 137)⟩,(R Z1079 u150 150),(R u114 Z1725 114),Z2379⟩,⟨⟨Z568,Z3813,Z568,Z568⟩,Z1269,Z1895,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3969,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1452 u61 61) u157 157),Z2059,Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u148 148),Z4087,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2304⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,(R u7 Z1122 7),Z1773,(R u63 Z2399 63)⟩,⟨⟨(R Z602 u5 5),Z3907,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1935 70),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z760,Z3989,Z760,Z760⟩,Z1485,Z2135,Z2793⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4109,Z1004,Z1004⟩,Z1630,Z2335⟩,⟨⟨(R u27 Z477 27),Z3517,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1164,(R (R Z1823 u44 44) u164 164),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3929,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1382 27),(R u7 Z1973 7),(R u114 Z2686 114)⟩,⟨⟨Z792,Z4009,Z792,Z792⟩,Z1508,Z2170,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2893,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4036,Z873,Z873⟩,Z1532,Z2257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3309,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z4138,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z538,Z3690,Z538,Z538⟩,Z1210,Z1869,Z2479⟩,⟨⟨Z682,Z3953,Z682,Z682⟩,Z1418,Z2025,Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4058,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1562,Z2274⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3352,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1093 70),(R u114 Z1733 114),Z2383⟩,⟨⟨Z575,Z3854,Z575,Z575⟩,Z1281,Z1905,(R u114 Z2586 114)⟩,⟨⟨(R u71 Z729 71),Z3973,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R u57 Z2067 57),(R u114 Z2780 114)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 Z3086 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z977 u148 148),Z4092,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1616,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z454,Z3420,Z454,Z454⟩,(R u71 Z1139 71),(R Z1795 u115 115),Z2412⟩,⟨⟨Z610,Z3913,Z610,Z610⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u70 Z1944 70),(R u51 Z2653 51)⟩,⟨⟨Z769,Z3993,Z769,Z769⟩,Z1490,(R (R Z2142 u58 58) u170 170),Z2803⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3199,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4114,Z1022,Z1022⟩,Z1635,Z2340⟩,⟨⟨(R u27 Z484 27),Z3524,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1176,Z1829,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R u71 Z1991 71),Z2690⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z2858 u115 115) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2880 u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z4021,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1518,(R u123 Z2206 123)⟩,⟨⟨(R u71 Z310 71),(R (R Z3207 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4121,Z1032,Z1032⟩,Z1640,Z2346⟩,⟨⟨Z501,Z3602,Z501,Z501⟩,Z1187,Z1839,Z2466⟩,⟨⟨(R u6 Z653 6),Z3940,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u71 Z2000 71),Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2900,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u114 Z884 114),Z4043,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u63 Z1538 63),Z2262⟩,⟨⟨(R u1 Z373 1),(R Z3314 u127 127),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4158,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,Z2369⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3742,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1223 57),Z1881,Z2485⟩,⟨⟨(R u7 Z697 7),Z3958,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1423 u91 91),Z2040,Z2753⟩⟩,⟨⟨⟨Z162,(R u123 (R u121 Z3028 121) 123),Z162,Z162⟩,⟨(R (R Z950 u91 91) u115 115),Z4078,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R (R Z1585 u91 91) u127 127),Z2283⟩,⟨⟨Z433,Z3376,Z433,Z433⟩,(R u70 Z1102 70),(R u51 Z1749 51),Z2389⟩,⟨⟨Z580,Z3900,Z580,Z580⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1918 6),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z745,Z3980,Z745,Z745⟩,(R Z1478 u125 125),(R u57 Z2078 57),(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3097,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4099,Z995,Z995⟩,Z1621,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z466,Z3469,Z466,Z466⟩,(R u71 Z1150 71),Z1800,(R Z2432 u127 127)⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,Z1375,(R u70 Z1951 70),Z2664⟩,⟨⟨Z778,Z3998,Z778,Z778⟩,Z1496,Z2161,(R u51 Z2812 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2885 u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4027,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,Z2250⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4128,Z1039,Z1039⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨(R Z521 u91 91),Z3641,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1194,Z1849,Z2470⟩,⟨⟨(R u70 Z668 70),Z3944,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,Z2005,Z2719⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z4049,Z898,Z898⟩,(R u63 Z1543 63),Z2266⟩,⟨⟨(R u1 Z383 1),Z3319,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4163,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,Z2376⟩,⟨⟨Z565,Z3794,Z565,Z565⟩,(R u57 (R u27 Z1231 27) 57),Z1889,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z714 71),Z3962,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,Z2049,Z2761⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z189,Z189⟩,⟨Z964,Z4082,Z964,Z964⟩,Z1604,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z442,Z3384,Z442,Z442⟩,(R u7 Z1113 7),(R u51 Z1760 51),(R u63 Z2394 63)⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1924 6),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z752,Z3984,Z752,Z752⟩,Z1482,Z2086,(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3178,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4104,Z1001,Z1001⟩,Z1625,Z2332⟩,⟨⟨Z472,Z3488,Z472,Z472⟩,(R u71 Z1156 71),(R (R Z1820 u44 44) u164 164),Z2439⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1379 27),(R u7 Z1965 7),(R Z2673 u50 50)⟩,⟨⟨Z787,Z4006,Z787,Z787⟩,Z1502,(R (R Z2167 u105 105) u122 122),(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2890,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z868 u50 50),Z4032,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1529,Z2254⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3306,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4135,Z1048,Z1048⟩,(R u1 Z1659 1),Z2360⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,Z1202,Z1860,Z2475⟩,⟨⟨(R u70 Z676 70),Z3948,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2019,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z905 51),Z4053,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 Z1550 63),Z2270⟩,⟨⟨(R u65 Z396 65),Z3325,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),(R u114 Z1727 114),Z2380⟩,⟨⟨Z569,Z3816,Z569,Z569⟩,Z1272,(R Z1900 u69 69),(R u114 Z2579 114)⟩,⟨⟨(R u71 Z723 71),Z3970,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),Z2060,(R Z2776 u50 50)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 Z3083 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z974 u148 148),Z4088,(R Z974 u148 148),(R Z974 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2306⟩,⟨⟨Z450,Z3412,Z450,Z450⟩,(R u7 Z1124 7),Z1774,(R u63 Z2401 63)⟩,⟨⟨(R Z604 u5 5),Z3908,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1321 u122 122),(R u70 Z1938 70),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z761,Z3990,Z761,Z761⟩,Z1486,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2794⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1008,Z4110,Z1008,Z1008⟩,Z1631,Z2336⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,Z1168,(R (R Z1824 u44 44) u164 164),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3930,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1383 27),(R u7 Z1976 7),(R u114 Z2687 114)⟩,⟨⟨(R u1 Z795 1),Z4010,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,Z2181,(R (R Z2853 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z875 114),Z4037,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1533,Z2258⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3310,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z4142,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2365⟩,⟨⟨Z541,Z3694,Z541,Z541⟩,Z1212,(R Z1874 u5 5),Z2481⟩,⟨⟨Z686,Z3954,Z686,Z686⟩,Z1419,Z2028,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4059,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1563,Z2275⟩,⟨⟨Z421,Z3353,Z421,Z421⟩,(R u70 Z1095 70),(R u114 Z1736 114),(R u63 Z2385 63)⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,Z1283,(R u6 Z1909 6),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3974,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R u57 Z2070 57),Z2781⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3087 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4093,Z981,Z981⟩,Z1617,(R Z2324 u105 105)⟩,⟨⟨Z457,Z3427,Z457,Z457⟩,(R u71 Z1142 71),(R Z1796 u115 115),Z2413⟩,⟨⟨Z612,Z3914,Z612,Z612⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u70 Z1946 70),(R u51 Z2654 51)⟩,⟨⟨Z771,Z3994,Z771,Z771⟩,Z1491,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3200,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4115,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2341⟩,⟨⟨(R u27 Z486 27),Z3525,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1178,Z1832,Z2462⟩,⟨⟨(R u6 Z647 6),Z3934,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R u71 Z1993 71),Z2691⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2881 u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z4022,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R u123 Z2213 123)⟩,⟨⟨(R u71 Z311 71),(R (R Z3209 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4123,Z1034,Z1034⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z504,Z3613,Z504,Z504⟩,Z1190,Z1846,Z2467⟩,⟨⟨(R u70 Z661 70),Z3941,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u71 Z2002 71),Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2901,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u114 Z886 114),Z4044,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u27 Z1539 27),Z2263⟩,⟨⟨(R u1 Z376 1),(R Z3315 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z4159,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1716 u50 50),Z2371⟩,⟨⟨Z554,Z3746,Z554,Z554⟩,(R u57 Z1225 57),Z1883,Z2486⟩,⟨⟨(R u7 Z700 7),Z3959,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1425 u91 91),Z2042,Z2755⟩⟩,⟨⟨⟨Z163,(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127),Z163,Z163⟩,⟨Z951,Z4079,Z951,Z951⟩,(R (R Z1586 u91 91) u127 127),Z2294⟩,⟨⟨Z434,Z3378,Z434,Z434⟩,(R u70 Z1103 70),Z1751,(R u63 Z2390 63)⟩,⟨⟨Z583,Z3901,Z583,Z583⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1920 6),(R u51 Z2598 51)⟩,⟨⟨Z746,Z3981,Z746,Z746⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2080 57),(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3098,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4100,Z998,Z998⟩,Z1622,Z2329⟩,⟨⟨Z468,Z3470,Z468,Z468⟩,(R u71 Z1152 71),Z1802,(R Z2433 u127 127)⟩,⟨⟨Z622,Z3919,Z622,Z622⟩,(R u27 Z1376 27),Z1952,Z2665⟩,⟨⟨Z781,Z3999,Z781,Z781⟩,Z1497,(R (R Z2164 u105 105) u122 122),(R u51 Z2813 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2887,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z4028,Z845,Z845⟩,Z1525,Z2251⟩,⟨⟨Z315,Z3303,Z315,Z315⟩,⟨Z1041,Z4129,Z1041,Z1041⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨(R Z524 u91 91),Z3642,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1196,Z1850,Z2471⟩,⟨⟨(R u70 Z670 70),Z3945,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,Z2011,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2905,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z900 27),Z4050,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1544 63),Z2267⟩,⟨⟨(R u1 Z385 1),Z3320,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4165,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u114 Z1722 114),Z2377⟩,⟨⟨Z566,Z3795,Z566,Z566⟩,(R u57 (R u27 Z1232 27) 57),Z1890,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z717 71),Z3963,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),Z2051,Z2762⟩⟩,⟨⟨⟨Z190,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z190,Z190⟩,⟨Z966,Z4085,Z966,Z966⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z443,Z3385,Z443,Z443⟩,(R u7 Z1116 7),(R u51 Z1763 51),(R u63 Z2396 63)⟩,⟨⟨Z599,Z3905,Z599,Z599⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1925 6),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z755,Z3987,Z755,Z755⟩,Z1483,Z2117,(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4105,Z1002,Z1002⟩,Z1628,Z2333⟩,⟨⟨Z473,Z3491,Z473,Z473⟩,Z1158,(R (R Z1821 u44 44) u164 164),Z2444⟩,⟨⟨(R Z630 u69 69),Z3923,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1380 27),(R u7 Z1967 7),(R u114 Z2684 114)⟩,⟨⟨Z789,Z4007,Z789,Z789⟩,Z1505,(R (R Z2168 u105 105) u122 122),(R u63 (R u51 Z2823 51) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z870 u50 50),Z4034,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1530,Z2255⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3307,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4136,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨Z528,Z3666,Z528,Z528⟩,Z1204,Z1864,Z2476⟩,⟨⟨(R u70 Z677 70),Z3951,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2022,Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4054,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u63 (R u27 Z1552 27) 63),Z2271⟩,⟨⟨(R u65 Z399 65),Z3327,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),Z1730,Z2381⟩,⟨⟨Z570,Z3817,Z570,Z570⟩,Z1275,(R Z1901 u69 69),(R u114 Z2580 114)⟩,⟨⟨(R u71 Z726 71),Z3971,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u61 61) u157 157),Z2061,(R Z2778 u50 50)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3084 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u148 148),Z4090,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2311⟩,⟨⟨Z451,Z3415,Z451,Z451⟩,(R u7 Z1127 7),Z1777,Z2409⟩,⟨⟨Z607,Z3911,Z607,Z607⟩,(R u27 Z1330 27),(R u70 Z1940 70),Z2647⟩,⟨⟨Z763,Z3991,Z763,Z763⟩,Z1487,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4111,Z1013,Z1013⟩,Z1633,Z2337⟩,⟨⟨(R u27 Z480 27),Z3521,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1170,(R (R Z1825 u44 44) u164 164),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3931,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1384 27),(R Z1979 u167 167),(R u114 Z2688 114)⟩,⟨⟨(R u1 Z798 1),Z4011,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1510,Z2185,(R (R Z2854 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2896,Z35,Z35⟩,⟨(R u114 Z878 114),Z4038,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1534,Z2259⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3311 u127 127),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z4143,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1693,Z2366⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3696,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1213,(R Z1875 u5 5),Z2482⟩,⟨⟨(R u7 Z688 7),Z3955,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,Z2033,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z4060,Z925,Z925⟩,(R (R Z1582 u91 91) u127 127),Z2276⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,(R u70 Z1097 70),Z1741,Z2386⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1912 6),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3975,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R u57 Z2072 57),Z2782⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3088 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z4094,Z988,Z988⟩,Z1618,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z459,Z3441,Z459,Z459⟩,(R u71 Z1144 71),(R Z1797 u115 115),Z2415⟩,⟨⟨Z613,Z3915,Z613,Z613⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u70 Z1947 70),(R u51 Z2655 51)⟩,⟨⟨Z772,Z3995,Z772,Z772⟩,Z1492,Z2154,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3204,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2342⟩,⟨⟨(R u27 Z490 27),Z3545,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1181,Z1836,Z2463⟩,⟨⟨(R u6 Z648 6),Z3935,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,(R u71 Z1994 71),Z2692⟩,⟨⟨(R u1 Z808 1),Z4018,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2871⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
