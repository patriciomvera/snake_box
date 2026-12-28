import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1833887 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (lf 11216124835161333678124) (lf 5167996997) (lf 68727060930667)) (node (node (lf 1677910035) (lf 139650862661696) (lf 1677910035) (lf 1677910035)) (lf 34638710399003) (lf 14295916739) (lf 13577312604388730732592)) (node (lf 6375858207) (lf 8523358271) (lf 68725718605901) (lf 3547567)) (node (lf 1368226) (lf 11953940561512800755778) (lf 1053967672365564066) (lf 3342661))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 3959840787) (lf 6376005711) (lf 132507057873069)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221082) (lf 118761551708356) (lf 811091)) (node (lf 35736342732825) (lf 140200551866543) (lf 69825364451359) (lf 3375385)) (node (lf 102816082649251) (lf 1630279) (lf 128108474179749) (lf 3473749))) (node (node (node (lf 12013707411) (lf 102266661453876) (lf 12013707411) (lf 12013707411)) (lf 103916265447589) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 102815008776339) (lf 128657893703776) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311901) (lf 123709622395033) (lf 208915598770236)) (node (lf 1008894837821505688) (lf 106115691389089) (lf 53332690051105) (lf 3195179)) (node (lf 11611234469) (lf 128106595147973) (lf 7584161865) (lf 3514795))) (node (node (node (lf 10182981046451145187346) (lf 119859250413626) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 466997) (lf 123709085556937) (lf 140203907735787)) (node (lf 10537361557) (lf 139101174472885) (lf 12765570287405265141786) (lf 140203773386943)) (node (lf 1351717) (lf 13356277955) (lf 123709555343520) (lf 3359035)) (node (lf 7449600047) (lf 58829979607107) (lf 13355938164705535475786) (lf 3457387)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 132504104607917) (lf 6241755205) (lf 68726792478765)) (node (node (lf 86871620378770) (lf 123158724870216) (lf 86871620378770) (lf 86871620378770)) (lf 11584834534455804051482) (lf 981901281160872082) (lf 132507192074449)) (node (lf 12819112095) (lf 4228341791) (lf 68725987057741) (lf 3244301)) (node (lf 1333122668064800776) (lf 117111747289283) (lf 59930162274341) (lf 3424585))) (node (node (node (lf 1695903) (lf 98966247473176) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 7449731147) (lf 139104127639757)) (node (node (lf 7969822190145161560200) (lf 1867876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 118761551593620) (lf 1859795)) (node (lf 10625612834976808796184) (lf 1144019871287689374) (lf 123710025195679) (lf 3162395)) (node (lf 837765199746654370) (lf 13423403202) (lf 1044961022799544484) (lf 3391835))) (node (node (node (lf 14161207443) (lf 1474612) (lf 14161207443) (lf 14161207443)) (lf 846777897163571364) (lf 62128917192783) (lf 7584211051)) (node (node (lf 981871590655615122) (lf 128658162139236) (lf 981871590655615122) (lf 981871590655615122)) (lf 95509714830349899919622172) (lf 1794139) (lf 2072812)) (node (lf 1335331) (lf 106115288670369) (lf 12986944728738600452128) (lf 3178801)) (node (lf 12685025453) (lf 128106595131529) (lf 7584161893) (lf 3424613))) (node (node (node (lf 117108525670547) (lf 131953878499386) (lf 117108525670547) (lf 117108525670547)) (lf 466969) (lf 1008921229322191048) (lf 140203907735727)) (node (lf 12684861589) (lf 139100905971869) (lf 120410684874907) (lf 140203706269886)) (node (lf 3557138469) (lf 14161600707) (lf 6778806339) (lf 3178813)) (node (lf 16040468655) (lf 129206509478091) (lf 130307900334251) (lf 3342701)))) (node (node (node (node (lf 1638537) (lf 3416479) (lf 1638537) (lf 1638537)) (lf 131954281685164) (lf 13758980293) (lf 68727060930637)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 103916399648939) (lf 51132995624981) (lf 132507057660081)) (node (lf 14966579355) (lf 8523341871) (lf 105180088500219139439820828) (lf 3162383)) (node (lf 58827831894059) (lf 125907840344261) (lf 13134568224772871192612) (lf 3195211))) (node (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 33538661834773) (lf 14027448523) (lf 132507057823917)) (node (node (lf 50031738707987) (lf 2080894) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504365) (lf 48933972287513) (lf 15638143161)) (node (lf 123705863954589) (lf 35738356260913) (lf 140202699612319) (lf 3440927)) (node (lf 3020251173) (lf 44535120453701) (lf 196819964199010) (lf 3342685))) (node (node (node (lf 1220629) (lf 128654940913716) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 62128917192777) (lf 7584210991)) (node (node (lf 4093878299) (lf 131957099724906) (lf 4093878299) (lf 4093878299)) (lf 139101174472891) (lf 51133398278171) (lf 16980476092)) (node (lf 11476967587) (lf 869299194036617376) (lf 123710025179297) (lf 3473717)) (node (lf 15906349229) (lf 7969930299079227113608) (lf 132506789388489) (lf 3408231))) (node (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 4362543129) (lf 1080987069898653896) (lf 1144046262788374702)) (node (lf 2214846487) (lf 9298023808194401632412) (lf 120410617757850) (lf 3219847)) (node (lf 99517413499043) (lf 8338874188302428700867) (lf 811043) (lf 3350935)) (node (lf 16040452263) (lf 120410416439491) (lf 129207851638955) (lf 3441009)))) (node (node (node (node (lf 1679517) (lf 3539325) (lf 1679517) (lf 1679517)) (lf 3557187619) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 84628054252200188107194376) (lf 123159530176596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015911276699) (lf 12544182333624451366932) (lf 8892402629997261095088)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 53332690034719) (lf 3326223)) (node (lf 129204361732267) (lf 1026932878649893058) (lf 130307497681093) (lf 3211601))) (node (node (node (lf 5570224147) (lf 125354526933016) (lf 5570224147) (lf 5570224147)) (lf 11363464594523139899412) (lf 14966972619) (lf 139104127590573)) (node (node (lf 120407194837147) (lf 131956025983066) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860061) (lf 14564368585) (lf 15571026104)) (node (lf 123705863938201) (lf 11806208974138999439392) (lf 1144037465621381278) (lf 3408169)) (node (lf 7315267629) (lf 57729796874309) (lf 1908841) (lf 3408225))) (node (node (node (lf 46731190542357) (lf 105565599039546) (lf 46731190542357) (lf 46731190542357)) (lf 170428463513622) (lf 132505178595533) (lf 7449960495)) (node (node (lf 4093878293) (lf 139654083887216) (lf 4093878293) (lf 4093878293)) (lf 139100906021037) (lf 50033349713947) (lf 210015244632126)) (node (lf 12013854883) (lf 5570601027) (lf 1013431976446263456) (lf 3408183)) (node (lf 4228259887) (lf 8560262142083443753096) (lf 1925227) (lf 3539303))) (node (node (node (lf 954862087250813074) (lf 125357211287616) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953526425) (lf 5704933395) (lf 1974385)) (node (lf 4228112411) (lf 4362592315) (lf 53332555816989) (lf 3416479)) (node (lf 98967590576290) (lf 46734412161093) (lf 15369789635) (lf 3473729)) (node (lf 4362477615) (lf 981897982156300482) (lf 1062978719843958954) (lf 3359091))))) (node (node (node (node (node (lf 141841429446674) (lf 3539315) (lf 141841429446674) (lf 141841429446674)) (lf 106114751783085) (lf 7315497035) (lf 62129722712141)) (node (node (lf 2080579607) (lf 116561655005256) (lf 2080579607) (lf 2080579607)) (lf 33539064487979) (lf 14295916691) (lf 132507192107241)) (node (lf 86441664369572614550798358) (lf 69823350956079) (lf 68725718605853) (lf 3383707)) (node (lf 1425575) (lf 112713432342723) (lf 1876069) (lf 3227975))) (node (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (lf 12550840499) (lf 7449747535) (lf 139104127639781)) (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 118761551708308) (lf 811059)) (node (lf 53328528777241) (lf 140200551866527) (lf 12913153249393756454942) (lf 3424537)) (node (lf 129204361715875) (lf 4899528771) (lf 130307497435301) (lf 3490133))) (node (node (node (lf 14161191059) (lf 105565196386356) (lf 14161191059) (lf 14161191059)) (lf 103916265447573) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 120409073901723) (lf 131956428636256) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 15101272217) (lf 208915598639164)) (node (lf 1008911880453079196) (lf 106115691323553) (lf 53332690018337) (lf 3244331)) (node (lf 12684992683) (lf 119311039013061) (lf 925801) (lf 3539297))) (node (node (node (lf 99516071190675) (lf 123157785346106) (lf 99516071190675) (lf 99516071190675)) (lf 3825639449) (lf 132505178579145) (lf 132507192090831)) (node (lf 12684861595) (lf 139101174472877) (lf 122610245066955) (lf 17114710238)) (node (lf 3557072931) (lf 13624713411) (lf 1859683) (lf 3391803)) (node (lf 11879702699) (lf 12175256455500821782594) (lf 13355938164705535475754) (lf 3506539)))) (node (node (node (node (lf 13020446866) (lf 3219847) (lf 13020446866) (lf 13020446866)) (lf 105564995961004) (lf 7315497029) (lf 68727060930661)) (node (node (lf 10201784466) (lf 125357748158536) (lf 10201784466) (lf 10201784466)) (lf 11584825526706189451290) (lf 1744981) (lf 132507192074417)) (node (lf 14966595743) (lf 8523341883) (lf 68725987057693) (lf 3260685)) (node (lf 10920940896786848186376) (lf 125907840311491) (lf 13134568226422340206660) (lf 3457353))) (node (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 6375989319) (lf 139104127639725)) (node (node (lf 1269787) (lf 1917034) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 1777753) (lf 1859763)) (node (lf 10625756950164884652056) (lf 1144019871287591070) (lf 140202833862863) (lf 3195163)) (node (lf 1053937981860438178) (lf 13826064583) (lf 1062975421309026468) (lf 3440987))) (node (node (node (lf 12013756563) (lf 119858847760436) (lf 12013756563) (lf 12013756563)) (lf 846777897163571348) (lf 53331750395977) (lf 69826572574827)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 52233044189267) (lf 16980476092)) (node (lf 2885984291) (lf 869299194305118384) (lf 12986944728738332016672) (lf 3375413)) (node (lf 15906250925) (lf 128107668971721) (lf 7047258185) (lf 3457381))) (node (node (node (lf 117110136283283) (lf 138550948364346) (lf 117110136283283) (lf 117110136283283)) (lf 4362543157) (lf 1080978823360118984) (lf 140203773485263)) (node (lf 846764701413228692) (lf 7084401006900703232156) (lf 122060489244874) (lf 3162371)) (node (lf 6778363941) (lf 15235342531) (lf 6778806307) (lf 3277117)) (node (lf 12819226795) (lf 120410282221763) (lf 130307900137643) (lf 3285391)))) (node (node (node (node (lf 630813) (lf 3441021) (lf 630813) (lf 630813)) (lf 1466419) (lf 15906480331) (lf 68727060930605)) (node (node (lf 13745439023113) (lf 139651399532616) (lf 13745439023113) (lf 13745439023113)) (lf 103916399648923) (lf 46734814781461) (lf 132506789224625)) (node (lf 12819095703) (lf 8523341855) (lf 1826911) (lf 3211535)) (node (lf 58827831861283) (lf 125908377215173) (lf 13134568226422339960868) (lf 3244363))) (node (node (node (lf 1812111379) (lf 1245208) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782372) (lf 14027448519) (lf 139104396091597)) (node (node (lf 10404224882845128286226) (lf 123159932829786) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064504349) (lf 53332287234073) (lf 1900760)) (node (lf 123705863954585) (lf 11806208975238779568176) (lf 1144037465621479630) (lf 3211553)) (node (lf 7315234859) (lf 48933166964805) (lf 196819561496646) (lf 3318163))) (node (node (node (lf 29138736029715) (lf 131953475846196) (lf 29138736029715) (lf 29138736029715)) (lf 170428463513650) (lf 12396644407632502292552) (lf 69826572574767)) (node (node (lf 6241361947) (lf 138554169589866) (lf 6241361947) (lf 6241361947)) (lf 103916399665325) (lf 51133398212635) (lf 2089087)) (node (lf 12013838499) (lf 869298094524989600) (lf 123710025113761) (lf 3506485)) (node (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 15638241481) (lf 3424615))) (node (node (node (lf 117110136348821) (lf 1572928) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703129) (lf 1728595) (lf 1080995317913600174)) (node (lf 4228128799) (lf 9298010295745849426076) (lf 999919527894007962) (lf 3227907)) (node (lf 125905692565667) (lf 1613893) (lf 7181459523) (lf 3375425)) (node (lf 16040583343) (lf 129206509461699) (lf 1071986469458690250) (lf 3457393)))) (node (node (node (node (lf 1679533) (lf 3359103) (lf 1679533) (lf 1679533)) (lf 483379) (lf 1062963875027697860) (lf 132507057873125)) (node (node (lf 101715631349909) (lf 125358553464916) (lf 101715631349909) (lf 101715631349909)) (lf 105015911211163) (lf 12544200348022960848916) (lf 1085498367919390896)) (node (lf 1318945) (lf 140200686117051) (lf 69825498701903) (lf 3227925)) (node (lf 102815948431523) (lf 1026937276696404162) (lf 125909316706469) (lf 3375445))) (node (node (node (lf 3422773267) (lf 128653061865496) (lf 3422773267) (lf 3422773267)) (lf 101716973740181) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 102814874558611) (lf 138553095848026) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977645) (lf 119311307448473) (lf 15571026104)) (node (lf 123708011454621) (lf 106115691421881) (lf 1144036915530023070) (lf 3424553)) (node (lf 4094009381) (lf 99135754527527676485877828) (lf 7584161893) (lf 3440993))) (node (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (lf 170428463464470) (lf 123709085573321) (lf 69826438324271)) (node (node (lf 6241361941) (lf 139654889193596) (lf 6241361941) (lf 6241361941)) (lf 139100906021021) (lf 12765570287955625001034) (lf 210015244501054)) (node (lf 12013887651) (lf 6644342851) (lf 123709958062240) (lf 3424567)) (node (lf 7449485359) (lf 1663051) (lf 59930565173323) (lf 3359083))) (node (node (node (lf 954862087519248530) (lf 128655746220096) (lf 954862087519248530) (lf 954862087519248530)) (lf 105565532881048) (lf 6107586627) (lf 13577312605488510992464)) (node (lf 6375596059) (lf 69823350956091) (lf 51133398294605) (lf 3449251)) (node (lf 125355869642914) (lf 55530505183301) (lf 15369789603) (lf 3522881)) (node (lf 7583703087) (lf 1053955576194228418) (lf 1071985919098699946) (lf 3391859))))) (node (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 6241787981) (lf 68726792478821)) (node (node (lf 1252017190694215698) (lf 1638472) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 33539064487963) (lf 14698569923) (lf 132507192107217)) (node (lf 10805829787) (lf 69823350956063) (lf 68725987057749) (lf 3178765)) (node (lf 1333122668064800804) (lf 117111478853827) (lf 59930162520133) (lf 3342663))) (node (node (node (lf 148439304618014) (lf 3506559) (lf 148439304618014) (lf 148439304618014)) (lf 12148170915) (lf 5302214727) (lf 130307900350669)) (node (node (lf 7969822186296669536392) (lf 1785946) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 972894631594852500) (lf 679987)) (node (lf 53330676293661) (lf 864796144299262110) (lf 123710025195727) (lf 3490073)) (node (lf 129205167055019) (lf 5302198343) (lf 1062977070778040516) (lf 3539285))) (node (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 120409073868947) (lf 138553498501216) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 14564270233) (lf 1711436585126035516)) (node (lf 1008911880453079192) (lf 106115557171377) (lf 12986944728738600517712) (lf 3260715)) (node (lf 15906218155) (lf 128107132035269) (lf 860233) (lf 3375461))) (node (node (node (lf 117108257235091) (lf 125356808634426) (lf 117108257235091) (lf 117108257235091)) (lf 532537) (lf 132506252353741) (lf 132507192090799)) (node (lf 10805813397) (lf 139101174472861) (lf 122610245066907) (lf 17114710206)) (node (lf 6778298403) (lf 14161584323) (lf 827491) (lf 3440955)) (node (lf 11879702695) (lf 12175328513094859710530) (lf 131407546245323) (lf 3195245)))) (node (node (node (node (lf 4899151881) (lf 3375485) (lf 4899151881) (lf 4899151881)) (lf 131953275027628) (lf 7315628109) (lf 62129722662989)) (node (node (lf 10604445847) (lf 128656283091016) (lf 10604445847) (lf 10604445847)) (lf 105016045559979) (lf 48933972369477) (lf 132507057856721)) (node (lf 10671579287) (lf 69823216705583) (lf 68725718556749) (lf 3293453)) (node (lf 1400875) (lf 125908377182403) (lf 13134568226422340206628) (lf 3490121))) (node (node (node (lf 13825851550) (lf 105563317338136) (lf 13825851550) (lf 13825851550)) (lf 837768498751226002) (lf 7449731143) (lf 139104396091621)) (node (node (lf 50031738724379) (lf 1966192) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026797) (lf 53332287332425) (lf 1728691)) (node (lf 88521357631641) (lf 1144019321196232862) (lf 140202833862815) (lf 3244315)) (node (lf 1053944579064430763) (lf 13826056386) (lf 1062977070777794724) (lf 3490139))) (node (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (lf 828761849185206420) (lf 62127843418185) (lf 8523751535)) (node (node (lf 2214830107) (lf 138553766936676) (lf 2214830107) (lf 2214830107)) (lf 106115557187757) (lf 52233044189259) (lf 2072764)) (node (lf 3422855203) (lf 869299194305118368) (lf 12986944727638820388896) (lf 3391797)) (node (lf 12684992677) (lf 128107132035209) (lf 7584161865) (lf 3539301))) (node (node (node (lf 99516339658901) (lf 139650460008506) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 1080987069898670284) (lf 140203773485231)) (node (lf 1302559) (lf 9298023808194401697964) (lf 122060489244826) (lf 3187075)) (node (lf 6778429477) (lf 14161633475) (lf 876643) (lf 3309885)) (node (lf 16040452267) (lf 129206375243971) (lf 131407411962027) (lf 3375473)))) (node (node (node (node (lf 147339658756124) (lf 3473789) (lf 147339658756124) (lf 147339658756124)) (lf 434227) (lf 14027432133) (lf 68726792429645)) (node (node (lf 84628054252196339615170568) (lf 1736788) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916399583387) (lf 12544200349672429731908) (lf 1085498367919587536)) (node (lf 14966579351) (lf 96114251527134608856825886) (lf 53332690034767) (lf 3244303)) (node (lf 10994736874783114616866) (lf 125908377247941) (lf 128108474425541) (lf 3342667))) (node (node (node (lf 3422724115) (lf 119856968712216) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782356) (lf 14966989007) (lf 139104396091565)) (node (node (lf 10404368998033204142098) (lf 125358956118106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860085) (lf 15101272277) (lf 1900728)) (node (lf 123708011454623) (lf 11806208975238779568160) (lf 1008928926708908190) (lf 3277089)) (node (lf 3288703013) (lf 40136939708425) (lf 196819964198982) (lf 3342687))) (node (node (node (lf 46730922074131) (lf 138550545711156) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973103820822) (lf 12396716465226540220488) (lf 8523735147)) (node (node (lf 4093911069) (lf 139653681234026) (lf 4093911069) (lf 4093911069)) (lf 103916399665309) (lf 52232909905995) (lf 69826438225983)) (node (lf 15235063971) (lf 4765294659) (lf 123709622460577) (lf 3522869)) (node (lf 1433647) (lf 8560262138234951729288) (lf 16175145161) (lf 3457383))) (node (node (node (lf 810733705035423890) (lf 119859653066816) (lf 810733705035423890) (lf 810733705035423890)) (lf 12953526453) (lf 6107603027) (lf 1144046262788145326)) (node (lf 6375612447) (lf 9298023808193998979228) (lf 53332555817045) (lf 3326211)) (node (lf 125906229436579) (lf 46734143692867) (lf 7181459491) (lf 3408193)) (node (lf 8781505959783715651750) (lf 129207314800843) (lf 1071986469458690218) (lf 3482023)))) (node (node (node (node (lf 13691617436) (lf 3383707) (lf 13691617436) (lf 13691617436)) (lf 417827) (lf 1695823) (lf 139104396091627)) (node (node (lf 119307817394325) (lf 128657088397396) (lf 119307817394325) (lf 119307817394325)) (lf 102816351084699) (lf 12544200349672429617172) (lf 1085498367650955440)) (node (lf 53328528793625) (lf 140200686117039) (lf 69825498701855) (lf 3277077)) (node (lf 129204227498147) (lf 1026937276964839618) (lf 130307766132933) (lf 3391829))) (node (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 103915996995733) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 120407060603027) (lf 139652607492186) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311925) (lf 14564368537) (lf 2072701)) (node (lf 123708011454617) (lf 106115691421857) (lf 1843297) (lf 3457321)) (node (lf 7315365933) (lf 99135754527527676485877768) (lf 7047258185) (lf 3473761))) (node (node (node (lf 46732801187861) (lf 116560715481146) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 132505178595529) (lf 8523735119)) (node (lf 6241624093) (lf 106115557138605) (lf 12765570287955625000986) (lf 1720444884026638398)) (node (lf 15235113123) (lf 5033746499) (lf 123709957996704) (lf 3473719)) (node (lf 4228243499) (lf 58829979623499) (lf 59930565173291) (lf 3391851))) (node (node (node (lf 954862087519273109) (lf 131954281152576) (lf 954862087519273109) (lf 954862087519273109)) (lf 1531963) (lf 6107586579) (lf 13577312605488510992432)) (node (lf 4228112407) (lf 4362592303) (lf 68725718605909) (lf 3482023)) (node (lf 125356406513826) (lf 55531042054213) (lf 15772442819) (lf 3547567)) (node (lf 7583703085) (lf 1679437) (lf 1941613) (lf 3424627))))) (node (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 7315529805) (lf 68726792478797)) (node (node (lf 87421443301523) (lf 119860189937736) (lf 87421443301523) (lf 87421443301523)) (lf 11584834534455804051498) (lf 14698569875) (lf 132507192107185)) (node (lf 10805829783) (lf 4228341807) (lf 53332555767837) (lf 3195149)) (node (lf 1333122668064702472) (lf 125907571876035) (lf 59930162520101) (lf 3408201))) (node (node (node (lf 1433759) (lf 3539327) (lf 1433759) (lf 1433759)) (lf 12148170899) (lf 6375989323) (lf 130307900350637)) (node (node (lf 7969822190145161576584) (lf 1835104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855786745484361882) (lf 117112082825364) (lf 203416228479026)) (node (lf 53330676293657) (lf 1144019871287689390) (lf 140202833862875) (lf 3522841)) (node (lf 129205167022243) (lf 1468216364308684866) (lf 1062977070778040484) (lf 3359067))) (node (node (node (lf 12013723795) (lf 116560312827956) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 53331750412361) (lf 1957999)) (node (node (lf 837756402579759250) (lf 139653010145376) (lf 837756402579759250) (lf 837756402579759250)) (lf 95507501207548606221221916) (lf 1008925627771322520) (lf 1711436585126035516)) (node (lf 1008911880453062808) (lf 106115557171361) (lf 12986944728738600517664) (lf 3309867)) (node (lf 11879686309) (lf 128107668906181) (lf 62129454227529) (lf 3391845))) (node (node (node (lf 99516339626131) (lf 128655343566906) (lf 99516339626131) (lf 99516339626131)) (lf 4362543129) (lf 132506252353737) (lf 140203907735759)) (node (lf 12684894365) (lf 139100905971885) (lf 122610245001371) (lf 17114579134)) (node (lf 55528894275619) (lf 15235326147) (lf 7181475939) (lf 3522875)) (node (lf 12819243183) (lf 120410416455883) (lf 131407546245291) (lf 3309933)))) (node (node (node (node (lf 1245321) (lf 3391869) (lf 1245321) (lf 1245321)) (lf 131954281685166) (lf 14027432139) (lf 62129722662957)) (node (node (lf 10604437650) (lf 131954818023496) (lf 10604437650) (lf 10604437650)) (lf 105016045559963) (lf 48933972369429) (lf 132507057856689)) (node (lf 12819095707) (lf 69823216705567) (lf 68725718556701) (lf 3326221)) (node (lf 58827831877675) (lf 117111747322053) (lf 13134550210374361710628) (lf 3162443))) (node (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 7449862223) (lf 132507057823949)) (node (node (lf 50031738740763) (lf 2064508) (lf 50031738740763) (lf 50031738740763)) (lf 68723839311931) (lf 53332287332377) (lf 15168323762)) (node (lf 106113677910173) (lf 1581121) (lf 140202699612367) (lf 3277083)) (node (lf 1053944578930204834) (lf 1646665) (lf 1612349146718289990) (lf 3277149))) (node (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 62128917192781) (lf 7584211023)) (node (node (lf 1946378261) (lf 139653278580836) (lf 1946378261) (lf 1946378261)) (lf 106115557187741) (lf 52233044189211) (lf 16980476092)) (node (lf 11208532131) (lf 869299194305052832) (lf 123710025179345) (lf 3424565)) (node (lf 15906218149) (lf 8560262142083443769540) (lf 16175145189) (lf 3359079))) (node (node (node (lf 117108525703317) (lf 109964048269376) (lf 117108525703317) (lf 117108525703317)) (lf 3825639449) (lf 1080987069898670280) (lf 1144046262788374734)) (node (lf 2214846491) (lf 9298023808194401697948) (lf 122060489179290) (lf 3195139)) (node (lf 55528894341157) (lf 15235375299) (lf 811075) (lf 3277119)) (node (lf 12819226791) (lf 129207314784459) (lf 131407411765419) (lf 3408241)))) (node (node (node (node (lf 1417373) (lf 3506557) (lf 1417373) (lf 1417373)) (lf 3959857203) (lf 15906513101) (lf 68726792429613)) (node (node (lf 84628054252200188107210760) (lf 119860995244116) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015911276715) (lf 12544200349672429731860) (lf 1085498367919587504)) (node (lf 14966841503) (lf 106115691405487) (lf 69825498701915) (lf 3260687)) (node (lf 102816082665643) (lf 954875284611965122) (lf 128108474425509) (lf 3178833))) (node (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (lf 11363446580124630417428) (lf 16040730831) (lf 139104127590605)) (node (node (lf 102815008792731) (lf 128657491050586) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860077) (lf 123709622493337) (lf 1769656)) (node (lf 106113677893785) (lf 11806208975238511067168) (lf 1144037465621479582) (lf 3375401)) (node (lf 4094042157) (lf 48933166964745) (lf 196819964149830) (lf 3375457))) (node (node (node (lf 46732801122323) (lf 139650057355316) (lf 46732801122323) (lf 46732801122323)) (lf 170428060811286) (lf 123709085573325) (lf 7449960527)) (node (node (lf 6241394717) (lf 138554572243056) (lf 6241394717) (lf 6241394717)) (lf 139100906021045) (lf 52232909905947) (lf 210015244632158)) (node (lf 11476983971) (lf 5033730115) (lf 123709958062288) (lf 3359031)) (node (lf 3288719403) (lf 8560262142083443769480) (lf 131957033566408) (lf 3506535))) (node (node (node (lf 954848893111279762) (lf 123158187999296) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416622745) (lf 5704933443) (lf 1144045712696787118)) (node (lf 2080595991) (lf 1564735) (lf 68725987057755) (lf 3350935)) (node (lf 125906229502117) (lf 55531042021443) (lf 15772459235) (lf 3440961)) (node (lf 1450033) (lf 129207314768067) (lf 1071986469458493610) (lf 3506545)))) (node (node (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (lf 417811) (lf 5436465223) (lf 132507057873101)) (node (node (lf 119309428007061) (lf 131955623329876) (lf 119309428007061) (lf 119309428007061)) (lf 855787295844221098) (lf 119311307415701) (lf 1085497268139327664)) (node (lf 53330676293663) (lf 140200686117023) (lf 69825364451407) (lf 3227927)) (node (lf 129205167038635) (lf 1026937276964864197) (lf 130307766132901) (lf 3424597))) (node (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 99517816152213) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 120409073885339) (lf 125359358771296) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311917) (lf 15101272265) (lf 208915598770268)) (node (lf 864779649745649816) (lf 106115691389105) (lf 53332690051153) (lf 3522857)) (node (lf 11879686315) (lf 99135754527527676485861384) (lf 860261) (lf 3490145))) (node (node (node (lf 10182836931263069331474) (lf 1523770) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4362543157) (lf 132506252353743) (lf 8523735087)) (node (lf 10805813403) (lf 106115557138589) (lf 12765561280206010400794) (lf 1720444884026638398)) (node (lf 8338730055520019054755) (lf 5570617411) (lf 1013431976446263456) (lf 3522871)) (node (lf 7449468971) (lf 58829979639883) (lf 61030076801067) (lf 3441003))) (node (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 34638710399019) (lf 14698586323) (lf 13577312605488242360368)) (node (lf 6375596055) (lf 4362592287) (lf 51133398294557) (lf 3514795)) (node (lf 125356406571173) (lf 55531042086981) (lf 15772442787) (lf 3178821)) (node (lf 7583834161) (lf 5436448843) (lf 62129722712165) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p1833887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86c1858288951b006400b863e951711fc3668965065313ac0e880e3124a0072193c329004e0c9a544c8130f76142c36180d50a8d2a1e00c801b05d52a1622886490b82180433d4a83849a092407480769503219c157887a94ff105c23449d38aca274a53ec26514f7086c17c82528ff71fec3534a798cd20c8437249fb895a11d44fd4a778b9e16b23bfc37d0efe162c48a87fe94e705b453989aa94eb13b4277836d07f5202607184f08e2320243884a7392ae08ca538c36307f529be2d789a70b1529b6074897c94d7085c1194a699236094a533c6050d7d29962dd858a94c70aa43624a618c160df452fc6bf131a12523cfc8070f3d1f2640387c88e47201c3914a5594aa208a52ec5f109e5296e10a8a4904be29624c5c60b131628c435f4789900e1e2252cc81314af1d6c12a475f8efa1d7a52ac7d50b5d294e2f882a694a3012c0634a4f8aca182c3764a4d94061b5a525c6470db1292615e86c2948f19fc522c7f50fe5290e11386ae94830bec36c4a3f8bfe28fa244c0050012122251fc5670b191c5638a8024947b191c34d47bf8f821efa51dc6010d7d28e635683f711f20a742794a3785521b0a51ac2b50d8528ce2f986ab054128c64a0880c945f1a8c2d8481b903628b640e87ec945719d42f94a2984460a82513c071015128964d886c2944726c436b4a218d86287e40787b8943b08541194a1b8156137250cc2f70dc928560288a148dfb1bf42fe87f313d9285e035824e942b0dcc2524a1393fe1aba4d5c16d12791d5e4d58756942317b41534a0f895e283609385469417016c11b4a09895a11442a246f98d4e16c437c87fa940f094c502c8210eb7201c3ad4a0390421f4e40387d2940305b41198957127d27fe00280070b0127f60ff867c93f70df424a49f9855208ca4fbc1550d5d27d632586d693e7121c06349a1824e26823bdc3350e031c043bd49f18caa16ba37dc6fb0f9127be228867a93db114434049eb8caa16c24f4c37b0b15279e17c825493cb0dcc25349e38c0a1b024f0c47708f223ca390c757103a1c824efc2a904911bbe40586ee8e0f1c1c01249dd823e0bfc19b49db85560cd2382c7050029276602d84968ddb0df42c546eb8dda1baa4ebc8170dfe125a4eac05b0469274e1be858b0f9612524e8c9570b191b7617d86dc8f1f20243c742ef86c610441ce42ed85de005c17647038d862034381881b11d12646232899092c70b944b149cd939a273e31b86c8939b25b436449cb924a0fe24e4c885097e229a4e3c5bb115127162e285c3111d18e636486370c72271231ac6c90c6a18cc4e2c01d13870b9436647db84de003404c44d58d8a203438187db0ff2178426a86a693831a7c4dfc1e90d291e2e3fa878a937b17f42d249bb839a00724dcc3010db126de13b86b6936b09dc35a49b38d7e26c64aa880c92ff19344bf49af8cc21b8a4d6c8130d7d26ae40e87c493530c0436d49a792821f123b7c7170fd61dba4d2c5770d5d108e21084228e33088c16582488def009437b871893470ad414449a188a2152a3c3c787077d267e32e86d6933b0314153499b8c5e00724ccc2e10d991cfe380873e8e77201c39d4997931e1b0a4cac961127d264e1c985a4932318bc34f497d8c6625f24c7c6fb0e9d263637d879e931719344c4c5650b5d261e36b87b792aa1eda4c2c1ef0059260e27b85468ed31d343ba442388461b5a164c7690591260613a86b68e9b20443a6497f92aa1b623c3c7870f8f20443e3497d8c6a0072392c7c10e4925ee2ea86b28b6f19542db49798eae20743b9472990121ca24bbc6db085e1b62389c025016a1c4c395c80b0e5525d61ca801c92e70abc36147518ea2061c39ec6fd0e7925c6353874b103a1fe24b7c3f509e525b631c801c901f2044407496b92aa1d2a4b4c8ef0e95259e18d88ea8df31be43e8496588fe13b23aac7010ea9258e171801c8f47126437fc6ff0f45258624c87cb8f961fd43d0495f846e25763d187c10ea5256e3c3879d90221e724acc58f12af24543a84955903a206a4a9c4f70d85254625a86b2929f0a1c3b0c7030ec1253613a83528f1b1bfc3c6494b8c461b2a4a4c4b90d65251e13a86b48f0720143c147458fd61d124a2c217056a08ca4a1c21504c208dc2d9874b128320743e7493f86fa163a49ec5650b1924ee26186b692730b7400e477f88ea1a9a200c35708020f8c1c0878f10121dfa49bc5a90b4e1064318801c926b16a42d38419072d24ce21f89289263069c2fd492f8ace17fc2f1492d8ace18142f0492b903a1f6a494c1f30059249e20981c50039249620986c892471ab414984ec92430c8c190802c923f15ec357491d8cce1b8a48dc75d0fab1fd43ea48e391c6000a48cc051092d245e06284ec922b1bf43e549138a5e00b2478c1790b5505be001816f11e12446278890f890e1214005490d85b623b2485c2db05b20072484c229120f08ac00549058bea17ec0e8890388260072480c3ef003923fe33688fd8cd600b2383c7130de30054378870691f719242d846eb8dd6000a47cc57d07ee17e247bc57d0afe002a47ac05700ba23ce00188f1802a1bac404870491df20743ab48ed8c5618a400e48eb84460b2c15048e986161b62473c60b11cb0af436048e3804a1bbc405871291c31c4c01246fb8df6204a46fc36706c617ca46ec0e10039) (q (ReplayFast.packedGroup 6 0x75c5d082171736144c36a86c916d62e7c3b287770d9a0aa453582890e961d4c05588ef0dfe13b42398873066a150c2a08b3c97372e845b5882117352e860b686c9173f22a4311862d173b22b432588aa973709f45804b978c9a21f20ebc1d7172e23a25ccc5d30d652e5e4108b6b8e9e29ac5b2c2a90d99075e0b681d717262dac36c41d782da2d9428d851d172620843a782b30992075c4394b9582da2e4e31c88a885630ac40b48a6a96cb0c2c5b286d697231d6c59441fb8cfa19ec0fd844e965f173c35a4ad980b62b643b48234833b15fc0ce85f48567085c159805d0469075e4138701103e1d8c410874f042e0bec1558289050e08d41998033016a075c5974b8f82160d3a5c6c235019e0a225c5c00d077d2dd60b685651356197c5ba459382da164a5c2c2e512c6249420c84f1170a129a545cb57115e2a2c44a471383be1c4a194c6cd0d920ca42764b8991da1b2a545c27d10131b3436481d108fe2a2c40486230c6e007407180e909e2129c5c3c43914e12e065c0828890131b3436481d108fe2a2c40480e9003a24942788b85807e2c1a404c1d108fe128c25384b908320e6400e836310112e0e2b7857111c52e063b3882696ff08dc35084930b1d27860b1816913c1257e02d895f16f12df623b84790dd52dee22884b30a892de625789d896ef11f43794b758b1e238420586f087670ecc1d88544942b1f1c3a6858f142a08da5b9c47b0f51112e225854496e316a42d281cf02f12dbe0ff8332867307fc19c4b6d87ca1e3c3824b6b85f621ca4c3c64d130e28225b4c6230d912d5e5ab88ae96cf1c044134b4b96962bf25abc8b116ae21225b2ca0516512d8e2e785a696c307fc135833296bf09e435d4b57965a2d5c5a5cb4b10412d762e786b296971d6c10b8b4a96b702d4030871b0e592d660ff89ec96af1b6c36b82fb10e62d5659c8b538caa22aa5a8c481071a0dc25a7c1fb0cfd2d36187830d0e0d2d2e1858b4984c2094a5a3c25d04692d1625e8b36968721cc45682ab168307fc3fc4b3f8702000c3c04b3d892e125402d837d1066221426286b704ba094a59dc75f04a52ce636486cd05ca23b238fc71f0e292cde13c86b6966b2bf43d4881e966704a437a87349663000c3c24b2f8e562382403c2ab100d2cb645888a71657145c4524b298436094a0ccc1990bed2c9e17c82af06652c960d3899a889f113c2248706964722ac45686490bc51a661e183c70d312c8603982df04952c7e46384f711792c76085814096370e542d54b1983da07c40af4b17958617ca58ac02b08722c4e2fd87fd03512c4621e843906e12c3e08a808c961b10f41d649eb8ada27aa580cafd16012c165828b0b91aa18144674b098c921782583c111018d2c1646a8aff119d2c0e2b286050b152c064d4885895ff159c2c54aed95da234430288ca95fb0c2c36d4afb919e15942d94af9888219d4013853895ef15fc29bc2250d5d14ce29b80290a652bd6240857d0d5d2bce08a808e95e319244604aef84960944112817a95db180430588c895d713dc4534ae9844e2b9e24186ae95cb08340e581bf0be92b761b1838915b92076002822710392b8e51a86bf0c16213a570c2b50c1629cc4c786c095bf00640634add8be61ff432247fb82a21fea539c16d128920760358811849a092c0e6817a901711fc1fb83ef07321282403c21704d605b4119480585f2099419948038aee11fc1c6880187ee0dc23ffc5d30d711ff62f981c50bf50ce6093827106711fee0e081788ff3086c17c826504a61fae4bc83328fcb05ac49e47718b7e29ca00ac7710029000e3b88002804b1fac01246f58fd61bd2379c8050de51c7e402871e8e37201438d47c190161f923c8c80b0f211d0640587408e2f201c38b47a990221fea3d3c8110f511d8e40887628e1f2074387477d903a1e9a3b3c77d0ecd1c9e3be87268f5b1f043d646a790061a9a398c8010d4d1c5e3fe86a68e1f1fe4353470b8ffe1a9a081c7310205009638b8024802b1c3c00a47098e12005237ac70b0029000e37a80028de71bcc00149318afe24c24c5c5bb13152b6e2b3877e862b193418a4a018b962802537c56514dd274e2de89d29427012c5094a4f8b82293a564c577159116de2b685b6952716ec54949ab8b7e26aa38cc2750e3129c62088a7095b3049c136833495af006c17a4ad587ea13aa569c697086e1a7a568c3b10cf51fd648784ea8fc31fd43f04acf92aa27d2566c5eb09e11d3e403874e8fbb20443ee4acb81be0d32564c6250be610442d24ac782220a82562c4650ab92b0e30f862100391c463888024958307140d54abf8a160b143614abd83c2094a55dc3130f67147436d470d802a1ecc3864ab98d42162a55bc6ad05410306060800a956b18043604ab389ee225a558c5550d3d2abe34b84170d391fce3f987f50f792ab61548a9a95332a6433d4aab82760d3a554c56511351bbe377800282b30764129415782b2055c14f4aa78d5615dc2bd81ab053d2a9640d867c954713dc35f476f8ae216c218ac64f0ca200943b783149543104c3204a9f8caa1b5a54ec1a7053d28b608280df028104d609a80c302311f3e51687ce953719f454cc6c1152f203c3f74a95872216924cdc2a7053e038c482463d8c62266a31dc63b003618f2509c04d14252a4e2b2864d0b612a462e489fc951f) (ReplayFast.packedGroup 6 0x2b442c547ed92ba19342dd85650c161fc43f787ed0f92203c4aa893d0b161afc36086d903760dec06e81d90ecf1bc43b3495d8c9a16ec2b2860b0cf619f422683b10b161f1448a8955102a1b6435f86c103b21d9c06e81b70de1076632685bb0c16076454987cf0cf923ee47782528ed30ad427e823512ba125a3b3c42b0e83040447045df8ada23ea159c6ab16250ac609e80a88363147c4cf40fb86e6128204bc47509b90186104869a804b052c0d8819480431da40298b4b115a0c2c13080208047034c0304021812e0ad410b80210562025c012874b0045009651a84fd0049008e04b8a350a1e143415a84fd042e177c07d80ff0512295c3b240218042008c28f82b2812f0ad410b853d1702025c158c813101a1d3c3b08955128a0ac41438289061a1b640b180fb0e81025e3b380969703147c4bb89b1012d1d9e290851f056a085c51a8bed099e140428182890de21d9c47088270619177e15a82170566177c5c0830c804b0ad410b876112aa0a24186897701f60092601c80d0efa136a5f8c7671031291e37f873093ab09b44ea494b895215842ad8435082a1acc1e2846a8ed3014c5a5894b042e22b452384c3096a21cc44a8833055609ac5f8876917a9291e4568261148d2fc617d8bf0948f144c2ab844510e60bec0ff8bf10b861934523877898030744175494b915e22b44a58c0110421f245ff88a9147f172451f4c0191d2192c5ffcb391155252e130894b10422ff63ad830b1651252e4a588ab0c9623a25fdc55b0ac210d42354a3f82da28fa5fcc9f511552fde4ae849897eb12fc5cc49cd896a1ada4b6c9150e150c3618686530db118de31b896c89f715b43d440b189c2136c05880ad09f623ca4a5c94b05ca27325f9c5ff0b152fc61558b6e8e8b09c43a24bef8a160ae43614bc588a212cc5bd844b0a96142c5e24bed856e2fae30986c097d3076c0c44be78312061c0da820097cb09c4093833697c70d8c5f0c41107312eae5d58a348f871c043e14bdf88fe128a5eec74f04692f6e26287fe8e832384325874097b3203c3ac4bd78b4e16ac2e9839697ab09bc4ea498f931e08d25e9c50511292f4623f8b2c94ab19741d28a55133d2f3e0fe86130cf92f3651a8a1f0a892dae1368b6a97971144326867a97930bec5b0c2ab16c12f1e17d86da978b04743834bc38906002a5e0cb0709e12efe25c8ba4976b2ed42754bbd8c3616925ddc7fb0bf1180e22686030cf52ee62bf86ae976f0fdc0054bb5822213c25d9c0e1007e01d25d8c0e1094d2ebe3b18774975b103437847418e8206525b5c21716d52e360c685f483670adc36081b3050d2d3e3298b4e95670c3c18688e080a7014c42447af8c2e1f923a2c2fb091d1c8e36d830d061e1b0c35f85450a820adc20387068e27103c234448f855e049c19a405380a622c20ebc5051565014e453805303ae0c2c24788a48cb713dc452448f89ee145c51a89b10db500de07b80370169014e02988b081b715942df858e80a7014c4534097842e0ad451a86c1081a1d1403080d301b60a2411a874f0ec9018628886f50f5d014e24781d70616098444a847f0992085c15a8713012e204c406874f0ec2255411a82890db600cc28e80b50e5a1c6c0298060812f1c4c10b82b5146a1b0428487450cb61b6c410881f104a1c8c3a787630f7e29ac11a8289050e058c0288033094612ac37887090e1a177c3cc871b0e8e007c01080f701de01840ca8601012d196e32d8713842e0ad438940978a96025c00684548e272afc409880d0e9e1d845c640538a36147410b82b50cb6204c406874f0ec2255411a8289050e1b6402987128cb7146c28e8217056a28d436085090e8a1bc438688e10fce196c36c8821103e1d3c3b185df0511196e10b82b50cb6077c32982870c321d943a78a728e8b085c3a24bab902e1efc2a3444b8a12112a599c6f1166623825d4c5770b552e9e25e88329667146c2a084230a122ccc2a54ba5872612825abca6b0562253e0b188f28e5f0e3425045df842e0ac411a86f500661cbc05a448f9162075c185848f114d0ace10b82b5004a25dc410881f0e9e203c3b182b3056228d4144850d174a1ca43824025842e0ad401287110e5e177c51a86c10a1a143c3828745856206cc4a7874a8bbf085c409880d0e9e1d845d28288891f085c15a8505146a20343b0895505120a1c36c86db0a3a2d5c40984c9056a09840ef874f042e29ac1588235174a058c247872f0e2e1d142ef819496af141451a880d12aa1b6c28d851d0db20ad410b8761050e077c14488130e9e1e7c2648ba3004a238439780b500ba08e424b814b16ad2e9610b82b3046a015c05a4ba388f2015c24b4ba18aca28025cfc5d3098d150628d854083af075c4244b858d921b3423f8b8506512e6e2b38850972b193442941d783ae229a3dac6551181148e37b87b50a45075e0eb88ae96af11dc23c86ee951715dc2d341d795162d5c0eb88b096d70aac56c4b55898a2e6259ec2f911012af638787c50b191c7e1be85cb092a1a8449f454383b606121adc35b0f51021612a8abd0e3e02122a0c4230a89075e10b81d704d621cc4e185410c6a150c364454193861b2459e8513172605b42a087c511da22ac2b3870f08e60ca259ec6d710421f243648b95172615062fe85bf1279075e0eb8b550a81150e4768b9c8a83))) (q (q (ReplayFast.packedGroup 6 0x31fa659c565196533963058a9a8b8f171c6724021845e0082681c6d300a51da610b876895bb0d9c56e4ca18ace328262dc26b18b530b61368c2c857709ac15d4b1588822c524f8c56d13e11ebe2df87ae8ddb159c3764cab8caa1b6264dc57f19352d462bc8b508b3316646554c6782a2319a393c7270f490b4616886cc9a0300140ba8a82943b097c50e4cff84521aba67ec51709ee151267dc9b5098d0db61b683f899f3001403a4751801a1d445054cf78b9e251a614c2b51851303e1578c0e99eb146c4cf4cf3856a1b0265ac565196933c60a8817a99df0b5c36744bb8976128a676c05104a133ae0d385f495731e743e38ab899d30c6c372436986d20eb255ccab90929339e10a825699cb0df4671c505196128965a2898100e91ef600380748b13289436c454b8a0a1afa0c5c5cb001a09c409381ff08a2152c3dd87bd0e761e24522818b171616244f64ce1943e1afa66fc5650b6133760bf815e98b309b462c4cdb8c0a159c4f1858d055205841244cd9860215942df85b10faa208c36c4cd78a2e26a266ac61d0d912b761c68adc99a70b04668c50f0d85333e28683790929333624286ae922f121c48b4ccb82ea093a664c8210dad26f6410881f0f3e203c24a86bf06e626f2217c2af0d811086210842f0cf5331e1fb84ea998b04742a3436b86d60eb2661c0c505493306302858c80fb027c03e4cb18c1632c252fc60114bd32fe2828a3a997b0d9c1ce46ed8b8e1bb265dc5c113dd32e606284f0996f2a1428287ef101e28ea65ac50519670df4658c58b122a205435f4caf86ce0e62656c2610ee132ae1b38c6e9953012402386ae994f02a4053803d011d329603884a293170f5c4c583d893a3172c0b689d1100d328e16b8223053d32862ff85e097c3237c5f04c9f90da27ac4334c9d904e1c041994baf800e01da402c2f9043620145d782869937069c2fc4c998446092464bc2d305aa007264ac2250af6093412485a70b5203a420c81d10039324e13b800e9923131c00783d28ddb17fc3764c8f8af616aa5bbc47b16ed32361118bec99171b3436482db12f9322647682e90d9927a630a89e8990f321c1a6812f0039321e104834a8897112c2a28547088e03543834c85863e1b9a641c5790af6002a640c6d912ee03cc0ed88e098ff312410e86f298fb00543f48618980f11fc603896498f7085412f82528a0f0494283854696970f645a583d498f3010c03c4c7781d201d263ac8ad10be2d844394c7390a6210c5a0884098e32ca442f480b84c2202a637c419073131b620883f898d7038c0634c698c1624f2633c1c103513196072834e8e8310843a04c6382f6093a0b3c37f06ee059a62fc13f0ab91f9649e87e518bd150e2a185b098c305ac62fc16511e52fde2ea8c5c92c3016c4b046858d0a15724b0c5cb06fa25845fb4c5d897e1aca62dc2ab042e1dc25fbc16d17ee1a8c49f4c598a0a30b43528b7898af0c143834c5589d6314e22085f298a319ac07ac52f0dd103ce07980f50db5313e0ff82bd1535313619986c11897203c3ba4c49843e11e43d44c4786ea23ca622c4fd0d85310e23a84fd092d19fe0ff84510cfd0aee15d8169046531060da8332987f023c57981130dcd30f63ba880f14912cee59d86a6987707cc1954c39834a0c841534c378602085412f8a06986b1d6c1294c33857a0cca4a7c169129d276e12f82f913b530c6083808e985f0ddc3794c2d857a016c28282350e9e204c524472184f61ada04ac0950e42095a615c5d50d752fde0b685cb17ed30a64c786c081ff0c4c12a80ff0db52fae1618bea984f0c4c0418254984b11fc25342b189860ac2611c24d0676093a3b4c4750ed130861a0855a983f09e449d476b8dea1dac163476980b61da260ec6490ada1be260dc1e904191ece18787b2866f0cdc06a83329833149c3734c17834a17d260ac30104a5304e40786bf0f3a1ea42c28494947b045c08882a2877f159459487590eba1f1c39e878b0faa162c0c483bf0b6217f40fb8445147915a62b4856b0dd52fde1be893f046e1a845fb4c118c9a2a6a607c1ff1009050e05480a5020e050a606c31b0dcd302e1bf837711e53026387880c980f10e42784c058c4e189400e4bed80e2092a5c0c019002e190a5a5c36908660eb2589c2e705d20072568c80914af1b3436482d905b6106400e498b86c20eb24b6c4670ac12576323869692971f442d841c38542070c153480b842a16ec2b289ab0ee21f1415e894111de16c412b831584a603f418a47ed855e2d0237bc2bd04d605b437b40fb8ac61aa407d858a8f0b2a443b3c7c70fdd1bde3e4874f0b1a1a8c119453f88fe2f7c5d9880b09e1102636486cd03a2102400e84170aae15841a38453821604fa204c0e701d2252a202c96d0b1505be313862504920934074801c82cf059c0b741d98ad608643d440dd8c1615942dd864d12ba1b6436b810103b210142d78a6f13161f443e984090f8e203c3f8893d0d8219ec06e81bb0e0a108c38844058c9a257436c81d90dae16ec2b2860b080a1fc43f787c9101e24f42c586bf0d82102406e81bb0ecd1016326895d0dae10ac3f686d903b204042dd85650c1619ec38886f70f2e1e1452b858b122a205435f84050a7e114a52bc42b06aa0e9a4aec8210fa62a4a3f6c64d0b76159430587ed0dae208441187c9148a) (ReplayFast.packedGroup 6 0xa46d0832c9b7b014c42f4da1923e16842bd807b00520024002820f018e00645eb491f80f600ac0148009000a0e741778019018e083c19643c99b42226a107c52f09dd01ee11483c908fe247c1e4847f00f6002417b83730b7217541cc801b0822105464d820f09d6144c6de81611162370c6dc87c90b1e22a26dec47f09d611042898c9b180e0a3c367827d05ee16e46de8719036e22c46e2cdc11b87208436d4dc18f9236ac4544dbd8056082c34d4db790421f2445488af1b5736e42c78b0302da21426d1c65511910f2603d80090baa173c1cd420f8a5e199c6d1407b845201ec23f891f045201ec23f8c07051e02fc14d80050bae0f1c1e4838f0946083c00e49f78b1622a23b3c8c71126235458287671509083e4fb820e836f233442a8215036d0cfe06e88a8855b233c4058856841f00ac01481d3041e0cfc1a18719194e01d203dc2ad00120dcc6db857b0ba616841cb8dab003210442928c9b19fe11cc36485d3002200146de807b095636fe6d788ae9b7b36d44574dbb8306057a6dbc2ad00120dcc2dc839d05de0e6c20a8c9b078236c46db86c9115d36de6dc85131b6d36e62b2856d119101ee015802906562bcc38c827900f602926dbcaed05ee22c436d88210f921f4c2c589eb119136c664d866f088536ae1568009072e36ac2088c9b0cdd368628288be855b08a401580090a5e0ab42bd85d30b421abc0c1847f02be0e5c14d841109dd0ab629782ad08fe3546275843b0dc50ab6004852f1aa20c6c114802b05ee0dcc2dc839d05de0e6c00d8415193613ac2778da3078e1aa4239829b1b42060c35b815f04ba05fc6af8db511ae21fc46988cd118a17fc2b6858b1b620ab26dacdaf1b67229c44a84af106536c638087cc9b5f229c44a88ad1156141452f4d519b5a0f9c6a84dad89de0a3c3674dab80120e5c20884151b530ea42214da791ca1afc4388da58a0a21da6d1c4eb08fe0e741cd84150782110a6d0c9290aad367e1e18415072d23ee47d870f06222e0a69dc2230bea187c561810d992e34ea022c10d008a023a6cec01900360bca6cdc011015136660b6826b030d365e11582a6998f12146634d958bc61f743e84d93882a15826c8c47f180e29c42784d8f9902093a6c6c69b03c634aa6c5c4951b1311d44524d87803a0b7c49c422184421c3a6c2c2270015360e355824c9b0328fc2ff878497e30ad46798bf1051135fe27a8b789afb19a43724d7b82820d426bcc52b0dc502c61ba80b09aef11ac2b04d7583ce1a6a494c441022e24a26b9c69d0d2a072c1054d7187ee353254dc1ff153535be073813e92a70abc2478775101e254a6b6c00f07ad35ae33586e89ad300741ca84a09acf071c1064d65896e128a6b1c175049935062948d409903089c619c22500152eb618f86e4927301b412544df89fa137a16fc2df127106e60dc84ec920311fc4b281b989d602fc48040d7857a1ddc409882118660cd44728a490372320406b8bac9ac3121c0054d5f936a26dc6aec4c50bad114e2b084530aad356e25c897a92af28fc4ab8a72949b195452689ea9ab319344564be583fe2f92319c6cd0d9218cc58942839042207c3ee87170506178a6abc00f07a1068e0d1802c963714d437442e79aae0b9c1748b1a9aaf355431b86ce9aab1ab4039824e9aa70b3c166801c9aa3242c3674d4f8d9a1b2416d863696371aa400e86371635310635489310bea24340e884130c8906ee0dd8c409983099410e8c149967066c14f4c8d8dca1b9c0f68c7f888200b2594c6630cca00b225dc06509752b1e0de876a93bb0a7c150819f127b02fc00e473780e2039c5f686ad09451a062b38cc08c1f144c373460d8c0a32ca2e4c6a90832129a2a1c8d9060221f2227cc4b085d111e2828a66877b2a5c33d4089807a022219bc117158d0cc6180830b10fe1c6443542c9874a111c1de41b784c216fc2b2816d0b1e1f143e6894111de1cfc3aa8cdf0b66094c12b8543030a08cc11b842d01fa06dc19880d90e220b22156c1ff17ca20fc13b85c906660aa419b8565055a21ac1118c8d049222840b081850e721cdc3e3894111de24f42c785b304a61834307835518fe1c22156c56513ba0ccc19b8b29055a1d7452287d50b6616c42168651089e2384340860d0de135362fc85f303da06a26a5c48915ed351e2f98d470bed35263308b170bee1b946a3c57f1a8b07ac0d44c8999121b226a1c5c50b6535061f7801d017213b269fc229001534f627e86be9a7702fc1524d398caa214269bc31f063a00b2670c69d0d2e11142fe8ce10a8934d6218871284b70c2c10d825a9a6711ac2ab4d3194461afa697c531005934b634b8d2b837e082a694c55302762b0c34d4d27948226c42174a6f86fa29ba692c5250059348e2178d2193622f1a68fc65519b1347623384bf0aad29be2de8a6e9a37086c42049e784be279a68ccc090d7d345e434880b10c934560b6886498e7210c42082af18e5344e434860b10c9344613382f9091d343e4298847149e2112686c85d00b620aa0ebc1d7113213f44594d0b81d20bd2684c66b0dc5341e33686e49a0b07cc33941f183e200b2616cc2d1065340e302860b11561984456480b8c16202a659c5bd196530762e18c1c996b16f465a40218da60082634c22f1a0519c62dd8c688cdf19bc0158670816311d40584c7f8d46)) (q (ReplayFast.packedGroup 6 0x32f658a802c92271fd40cc859500f6331c2e9891295ab121c56a802c97c3043c005848709d9244e7168913072d06660cc807b0fea32f46f8847f05da351c003802d180e110448f8da117c1351e03d87f5197a37c423f8d471bf70e140054d4797c613c40638019002e32bc6a64be197c2351c1cc42ed88fe13ac2768be3123e36820ccc07b0fea32f46f8847f005607cc0f581e70332237c5f083ef00160f1c1e284bb0946247c035806912ca0074176853902fa074c6fd845285db01ac0f381eb063a1b240be82ec997b0bbc6e98199005a243c2758b15088232f46a3c01b1a8d244e00d8d4c833307cc0cc8d468feb01ec3fa89131c020e347018d909c0301ec3fa89130b2a174c7168cb9001612147004e33940632aa711c917178213aa70bc02d087232e62438cb892271b244894de5896a36f250bc227142d244e4898de50fea16842ca807b0b9e38cc71385131c2e0cb40158a71121e0bdc13a8e31055222bc71188b09c7327ac4694e378d86141444e8ab5113d38d646a88db1146224c46c8cb7118d38ce4878aec97e3085c5f84e3184a2247c2784e2f88e2110a716c41106c60e5a489cde50fea01ec18e8595121e244a715c8c30bbe2302489ce1712262bb26f2cde5064d0bb6035806905da074c00e4e2990d6236c01088549c4f22c4712c85f00422122711c6db103e203c3608e21915a387e30088aa9c3b235430088d89bcb1fd42ca807b1bca0e3423f8d910d5e012c0054de59c2e1fd42d0859500f60bdc6f2852f0a4e1b2453885cf0ba6243c35784f10426012c055891f160e038c116825104ba22bc44a885f1c37386c437887b10fa32dc43b4e1b855e0a243b2875b18e1385e0148a711ba5384e10b82ab0511379603d890f09da13ac0878a7119bb00ac1924aed8d5e13b4275804b17811fd63fa8aed00f63644062829908fe37925e0c36300152bb636487f51be211fc66e8bc106591d9e46d876711b11e1e25e8885115222bc45688ab114e20cc0068aed15fe11443c34bc19c262f0425a8e169c3301ac0054e178946247c6c84e158a9e1a6a709c7f508fe00ac708ca7109d5382e32a88d299bb1fd46c8810f19ba14bc37085271c1600b41b985b903ce0c7434d8e0f915e22a44398aed1b7237f2706c42f10bd382e1e2841508d133763fa8d91021e247c23f84eb08220d8c66e4e09910a381e25688a69c0b243c2788e03818a002a700c4f105321aba3fac7f51bff0bbc03d890f09e2031414c8de580160d9c35747f580f637941778dd3065a0bbc016852f0fe937ee19e85609bcb0bbc03d890f09e237940138a1318d61b3a6f2c2ef00f6243c27884eb0a260bdc1b985b91bf637fc6f2491f807e247a6ffc5b9063a22bc6dc837315da21cc4548dfd8b16245442f8815085d37ee01385d515bd37e635b83410ac137ce4578def81ba22b25f9c8cd11a62fcc46b4ded95da1b026e2c027178300ac29c4b0b919e228c44988db161632d44634adf87360e7c0038ade930b0f1420a839e8783105434d42f18032006c178417187820d841cd407b80f62f046f8802d130a37146f681709b8b15ec2d08de882e3261403d8bc11be200b41908d91051e1b3c23f8a7109d6144c05f827d062e079c0f581f305ee0dcc0b885b91b8937ae43c82bd109d2c16467885711b2220458286fb11cd37160db8dc51ba3233c42b88811616085413082bd0ee105c60048dd10bae0e3c00e817103a537462ea869b082a0e624c2c07b178237c401681e703d607cc4c282f70b7237ac2bd85a10bea057c6f78a71042608946c88dd10156038c06f86cf0b9e1ac41a988af18e622b46f98df790ce37d643d8a81168137ce324860117e2313c42c4df1822e043c4b24def88fe0014251891f1b21378e5768de311991e1e25987869bd737ac6f6c57f1bb537ae0138bc108fe00240028d91018e247c00c8cdd9b420e625e0c07b00122f0466e857b0b4224846f4802d0186045c2778a7107de069c1cb85f50ba219d26f4c22903de37560d0815e9b5b0c8c0164cdd978208a403d800905ee0dcc2dc839d05de0e6c00d8c9b1b5a045c016898503420c842ea8de719de375466e4de78a2637966dc8db51bc21b6c41087c90b162bb46f1c8d30bfe235a6eac6a90d9e0a3c2784dad993608a417b85b91b5a13bc27580c305361aa401689850642057c0b085d51b6a372e6dc8de10b1e37543e28dcb11a537864648cab1bbf280c4f54dd58b1e1f144aa80dd195623426dac8db11aa236458287c51282177a5e0c009000a36d43548595073a0bbc00c8bc109d536d603d8dd50ba636d26eecd590db1376e0f981eb0be936d603d8dd5078a0f1c0048373073a0bbc6e980191ba2006c01681f30be636d40bf8981064d376646d88cf10da235444088d903fe19241578ce49b6b001406384ef005a079c0f9852709e21a6c23986c902fe16e46af8db91b6a21ac46688d711a617fc6ebc21b08093756004839b072e15ec2d08019082237466e88dd3822e043c2774dd1800a00b44c280c703d613c4356815e9b9f373c029886a9b9f014c4368dcd90ca0374434491f81c2031a03dc07b123e37320d6c01703593736014802b0659372e4aa8caa923f247c23f8d518a5e35426d0c3c70945268e10b89a2923f002448f857b0b4236841f38bd69b9315b42d84dc78ada22726d0c07b0056) (ReplayFast.packedGroup 6 0x173c2c781e51c4d3b5e71c88da9d6311fc73f8d9114e200a448f4aed804229f442141e583ca0e542d08aed04ea0b7c640824895db079423f85cf0b2a163c5768a2b08fe16846c88bb51cfe3b6c75884a30d620942515ce9918aa28aa576c58f0b2a16842e781e508fe3b5c538843915da3b8c24f86b104993b8e45786b704ba3b8676e8b9d1d6e208476fc75b1d4d3b7643688d90fda220276dc47f1db316543574ed788fe2ba4700caf7001507962d085950b1e01ec5eb801b0032174c71685cf0b42380471385d31c5a29442e785a10b2a09d41268e7f090e01dc4db809d06a208340f181e502be243a769c4c3130136be4578e071b5d380600c85cf05e2389c4acca511d92093c2438e7e8b1f1b2403d858f12b23b4c1e38e009dab345c4204ed388fe2f8c1cc8e75003213c4298852f160e00b46838a129d1f15943058e8e9da31b94298852f0cd200b25ecc87d14fa2f644b94ecf8fda21e2750caf71c3125662c7847f00f6165435789591d9e1ac47508a51159613c2767c07b1c031b94373852f0a623802765c5df1119380623f84a31cfe38dc07a49598b1e11fc2ca85cf0d5e25647004eaf9d5e217a700c85f1c0238f442a4e019c0222b2750c6e70dca03d4298852f1c6f19b40164e019c7630ce5a0887292b32ba4619458f80f630641b985b91d420e741cd82ef0032006c1e385d50b1e260437386e51b3a14c460d834b069e09e40a0458f8b1e22bc4548e011159163e60c8eb90b1e256444d88a1113e21c4578884692b33b3471b8505119a21fc42a856502da25644034e37918a22fc426887715e309ac570458f85e20064528801b0b1e1aa473f824f02aa318a2c7cc191d72006c35784871d9605840bd81510bf236e4578889b11422264438858f055e1bec71b4af19b72378c7668af10a0a21fc4698bf303fe19243e38ce58fde19f2578c8c5117e21dc57882af03fe3392750c07b0b2a16842e785d317ae38b400c8a510d5e1b9c37285310a5e3a8c75086729c0f2214703889497a72f4c4574e3d9c7a21fa766c8d70a0a230a765c01b00323b24178827513021b941268a83013a306c1a84ec9849e092413b807694a31ab42788bb514a1348669089729d8f25cc4d88a409d8b19345204ea98d8638ec4208a4910b139e671d8ea910812d9e5b38a409c7338e45018e789d87219c46988c110f61d1441d4ec18d260d4275fc4b7194939ce36d86551ce53af6300867c95db08945764ebb90d200844294b3d967a21b275cc86b10c6141442e4eb58a523ad42774e979d2e1b5a6c6cd8d0be93ade4398a4110bd3ad6082855c98ab0fd462a4eb38406074a0f8c1a303e1314e1fa8c529d63038c5284e4187ea149427541f18bea07c47204eaf85f221ca756c4ed09e214bc538428b90620ce4438419585160a240ee81949d57217c5e98a349d530af442c4acb81c62b2a183c28905160c1c184819311c53a9e42f88731d4b0be46384ea38d5a2c644874c6581d231925e9cbd3114d3a867168e8b9d3200b207aca711d1603d274fc2f910f900f601e800a9d3b0be44384e9b8a52031a74cc5f303da17e274bc64d15fa21a274ac39d05de006400d84f1176a2c1c0028af90a7239f62fb802b03510bb627583f509460bb473e8e93804e19d2748c869146a214a063c4ef0ab204140634e8f8b161bec6794e8d81ba21f273dccf3109939be7378d911cf6128a745c43b14e134962948d249d1339bc6c884a30a62247a743c30110b13a162bf81a30be93a0e00e8e8180d2002a73fc4eb1cf613c273ec4ed11ba00fc0ce800a9a37085468d4e7b8222247a618c30b10d52076054881d1862029273cc86b11a619544744e7790ca0bec43c4e7597c613aa739c86705f621ea738c2070d3539be27582ed005229c26fdcd7d00592a0617c887894cf37ec3618a67150139b640689550db622c2735ce4b112939a628984f29ccf09d41254e658a4a110a731c9090d5d39866dc8813102a1f243f0858b11922c244654e5b8446396a72fc5cf0baa0e6263fc36706c612142fc8ddb11be0a6c279811718fd39760cf85f88feb0cac08b87f49cb708a40be4e598d5615fc70b49138446244a72bcddb033e17d42fc83f50ce939563248c4e9ca7045c0164e5198e621526c2c6af15ee3612727c05310d9393644a88af1c97221445388ab196e22b2724c85d114600844234e47913a32ac4514e4583e61b8a721c3410abd39060af800a9c7f2ba40054e3d855632f271dc2b5055e210a70bc04f001538062b28cb09bf721944b988789be30b7c1284d7583e635d26a3c3850bad32f6435887f1682235a56acde30d7e066440987750f92162c4328879181e232a0cccde303311fd6014810f14e213ca25dc55f06821ada0ccc7c7101e1afc5f9407b80f61fd40cc84bb0b2a376c56a838d1be2368470b800a95ab12ec2e98e0103321fd47168cbc9227325c12744bb9a8e37c40cc8e010976385c3fa807b1bf62f8c65e44bb9c02351c6f8847f03321fd403d802b03e60c5c190891315aa2f8c1e383c50976128c03484530a7130de43e8c3710a50ab615688d89c0306643fa807b1bff331c6d0c9170015351e6ff8198997b24a456ac5f30bee1aa414d84f0922707cc46f800a8333244c6f887f5033216546ed807b071a32f46ed8ad50015244e3fa81990b2a376c03d8913022e)))) (q (q (q (ReplayFast.packedGroup 6 0x306429485cf0a260d9c1b985b90d5e088c14988b1036e36bc6ddcdc1104207c636b865503e12a0654088649b6321b446d8aa5055e22026d7c525069e081c0164c559ce61b5a5f9cc97053d294e72d829e92471b6c0f889f50a8516560cb8eb2878326a443c417183c605c21cec43508821a6a0f8c9a910f505c60cb81ed0782007207dc485176a315474540c782e2031c13e80fb06e616e40f88a5305522fcc27584ed1c460e7449183db082229c414a82d9039a397c01585951bc606dc7308dec8b2b16546dd4bf38d92031c529817103e22e1c2788293176a03ec03d8bf30a5e00b476c8db914f20aa413e83730b721b940db86471bda204c659c7d30b612fce063817114a607c45c384f105260aa428983730b7232cc76c8db9154a2e7436b8821103e1f244078ded17e532ce0f880c701f6294c154851304fa0dcc2dc85cf154a06dc6e0881310421b0436b8da3163318144554a5383e205c4063807b14a6388c1ce82291965294e5c38e0504520a7c483c15d0d5d07c60b880c71b5e241c48b84eb09da06e449180c3039a0fd4005857f03e1241e03d80c71632381403d80c7163205c452989070d5d36be063807b153a368403d80c7153a3814273890705412c6664d84e70339294e35584e714a52a761148a9c833b08a40ce4aa5919e235458188da93c72e7436b493d8cd239c21cec4eb09da104449e439b860221ea177c9f50c962a920b8c0c708fe121c58c82ef0b1e1b2423f89e3163236e41ce801b01f60e6c0bf85d502e20bbc4c284870d5a11cc063807b1bc6002c4578daf0542030c6d84daf85521b044098daf0e2d288e5ce8a229b5f085442449e388fe2c641cd85d5073a006c07d807b02fe121c35686a913c6002a58cc47f090e031c2e98e2d0b1e1b24354847f0b422f5c20a85d3075238b42e780c701f601ec1b98d61163236ba6e7c215183936be337847f08e6373c6d74db18d5a1aa4150815709ca36c446e4dcf8d5a11cc3548bc11cca23740ab82a9109222ac10a856d0e2e204c4568ab5115d2c662e785a10d5a1aa44f1c6e70dca14bc58c8672878f3b3444f4331857a2ad20cec1a7054d03ee0ce847f018e088c19880fb078e127c3588be3049a1abc65c8155001503ee0ce847f094601ac00580c7033a11fc198807b0946278c73a8be301f6326c2dc88b1193e055438c8dcd9a3e372e43c83011bc1327e11186ae81f711fc5da84a300d6088c29786af001633bc11185b9193605746fd829f115e378c15488a901f6245440a8c9e93c701ac0398223071e325c00e8cb300150cc61118ed8833b031c03d819d197233bc1b985b906620e741cd898502e200642ea8dcb0016326c4f182a905961b1e6dc8de30332162c48a87c7102a1fbc36388d711a621fc3248a9093c7088c14f81511d911b1e4f186c719cb229c282889c833336e46f188cd119621e446483c90c9207fc0cc8ce49b9732e4677822318322f040058c9b1b7219bc732802d03420a7c15482cb15e22e742d88aed0fa2203c6f64b0396061bec4f14d1f90e6347c4554bc1818614a42774331818e01ec0ce8cb919de088c1b985950b42173c2e98bd700323b24198858f0d5e11cc6d7433185521c6465c8cef1832163c2dc8af1173a22ac6ef86d90a860cc42ef8a3194622ad2578c8db11b2220446a8e1d0c922a6a46ecdd50059163e64d800a83cb17cc74c8674833b088c20882ef192e168414f8a291226031446e819b1781031e36480c6829f39dc6f040c7829e031c23f81e50b1e06742ea8e5f17c6006400d84eb09e22ed45838539000a284c015866315e1327e4f188aa873339fc25142ed85da2d4c75b419d829e031c23f81e50b1e06745f183990032006c64f47678ece338e457833f867e22b264fc4eb09e22ed457c8b070a72001473e8a1295e306a42fb419d829e07942c78dcf018e0f1c23f84a3033a3ac2576c8cd11ae21fc56ac64d19b10bb671c8821104e1f243e98701193e3b0c5818a82833b031c1c783c708fe128c039801d00d6053c0f2858f05da002c57c819c936f3b7446d414f818e12d45ef81e508fe053c2ea8958829f031c25a8bdf03ca11fc0a7895997c639fa0a7c0c7096a07942c783730b720f144ac89b70ac204f40a788cf10da236c46c8e8f10ad26de06384b517be3ac42c781e512b226dc063838f096a11fc176851316023b8c410875b15da3b524dbc8cf10da236c46c885715e222024acc0c7096a2f7c035847f1c023ac20a7cd1b1dc63b8476a40c7818e07941cd85d50b1e389a063c1e5073617541e3839d00320bbc2c785b9018e053c35484eb09e23a545098b06829f0dcc00d801905de053c13a895914a226dc124817b02a217e44578dcd1be62a0e1858de0936f0aa44db8de31c722e743608813101a1f4c4aa88e9193d26de13a8a2b1d3217e42438c67136e2a0a4acc8cf11b6236445188c70aca338a0a7c01b00320bc44ac816102f605442fc8db91bb238e46e58ad506163ae2063c1e5073617541e3839d0036006417789850b1e01ec0a782f1018e25640aa817a829f0f1c4c040c785de0e7400d801905e208444ac817b02a2053c00285f91d36031c337852503ea00b20f2c6c903c93b9e3e98ee593d622aa771cd1b10d6235c42a8c310c9a23a41308a069dc3008442988290c9a09a41858a0711d13b6e77088ae83cb) (ReplayFast.packedGroup 6 0x2fc6d78e8981ce157262bc3ef19352c9608683ef0bf11e6605f84f2821b088c086801c823f1e6408f46fb8afe08a459243039026035c1818c5688ab1ebc30b86fa823f238422a811f0a9139f630a8e4d0df71bec2a54e5f8f5e1bec72f4e778446325c4ee441f883e16ba739cb130d9d39c65f78b4c8f2f1e5c22a4e6183c617da668c61f00f6334272fc617057e1b02400c57d1001142e28d851d11c21bc428582c10d85396e32f8cde99a3187c1f7841a858b0b146684cf1838233c262bccd318ad39361bf86150b15336e66d86ad1569336e3e3880f19b538e6215835f074d38c60828b7581be04fa583c65d16e92ad63ee8b0712590a0e40f82831569386e0358c249c1f23a44344de7805214a453a4de18fc2208a54dc2af153505be2cf816e9bab01b41284421884210ac3f887d313e1374623f8dd09487243c521800a9ba301cc2534dbb856a085c1434db7861631c2090c1210e0d2ace3c88ab29b6b167403d4db1856a1c0a6d7c1b909de1ab42f582a49b0f1b6c36b864d0a85351e1b8800a923b14bc48e4cc393d6085448d8c1498ab255465588aa982f08ac6614bf9890a0fdc1b885f3087e07925f9c9b30db12c2e24284ed09d602fc1f5801c960f0f6c2754ab5901e2ad21e5c55d0796156a139c2731b0d2c1635682a695ff199460b4adf87ea198c2f94acf8cbe1c42100c7110e920802565c3f100592a0e51482a503d606aa4fbc1cd05e92326242802d018613ca0a7c14f119d1e1e6e488aa8ecf226422888828def325c1118ec88d8f2e744dc467d88be39922d0cdcd11610e66489822303822fca0e9c2091aa6074a1c1c5cf0baa0e7a178c8d5110221b42ef891b14f90bb66a982a2833322c44568ee710422fe20b8c85b14fa21ba063c6f7102501ee0638007090a0d8c1b3817100f613aa0bec4b50ab505c636784f1176a1abc1498c6a80f705c4063836306ce03ec2428009000e01ec1b985b902fa0bb460c8ead0a5e14c45838c6b005a005c06f81af05e20e0c1c28399042236e46f181990b161f1c3f7818103ea191c4398a9111590e661a78c1b0dc90e0e7568b0700320dcc2dc839f1d121ac45658e0e85e314c42428ead000e2c1c00c8c6b015630641b180090b420e1c1c68ed9115e084c11683831c62097444a885f1d5e386a176c17d02e2031c1b1836701f601ec176802b004e0bc429c438384ea0b7c71842f185e20d8c242800706e60e644c285b909e20e0c56f45959b7223221ccc2ed06c612140048007070e0e2c015846b073219bc2788b07002e06bc108818103e90e662788383960e2b2c06f86b10ac10bc61768027005614e41c684851b5d0bb62898d250ece3494242838d070a0dcc2dc87871cdd05f61cc80c706c6121427880bf176a05c41b380fb00f605f42ca852f005a2a0c1768de306e616e42eb8383003a36e40cc86c7032e162c154829f0f8e396c3f781d303ee22b433e864911550bb61c38e4c82fb031c1b1848509e202fc5da817100f61654297802d0b260bc4004817d0bae0e0c17645958732031c1b1817106ce03ec2ca85130ecf0dcc2dc87671c6a174c6da476793c620842dc8ee68b2b0e64063836302e20d9c07d83730b720e341c287668b27088c16582750b290e66063848506c62ed4292802d06ce03ec03d8c1909e202fc0b883990b2523263e489f68b2712141b18bb50a4a00b460c84f1017e144c1b383730b722b3c28986af0446164c4918b0511b5164e6f18821103e1f244078593119a232446545938b262bfc42848c99192213c198887895bf36d46f38dcb15da03742a14acf801216e41c5866f1162060400e8923173a065c41181f5148a07dc0e488af053e088c61b8e1f0cf92a0e1c68d4687330e644584595853e078c1a5439985e2378c28985b906e622a44558aff0f8a2b3c45642f18b420e2c176cd530b2a00720b8c6c9018e0d8c1b380fb15be05c42ea85cf0a261214004800700f60dcc2dc839905da0e7c00c801b05e22944583817b1d5a3b2454142ed80f6031c0038009090a0d8c1b380fb02e22b7c1cc85cf06e616e458584bd1da20bb46d84b0b818e12141b1836701f62b7c2e78e6e950736c44578dc1104231521ccc5d50b9e0dcc1cc839f003229445838ead1616006c0bd80190b7238e46db8ec9055236ec5418b03115536ee4338b0310c936de2898dba87330e6435884f115972b2c5834adf8d92031c2428363176a36dc1b380fb06e62b7c2e785b9193e374256fc1710baa173c063836306ce03ec56f8485176a36dc004839f003605ec1b985b90e322c2c13e8513036e36ee6e0882116a61b5a56fc0c7090a0d8c5da8db709e202fc1b380fb02e20dcc1c4801d116214e41ce820915bd36de2978a7900592b7e13e85cf0a2616e464f8dbb036d05c636480c706c60d9c2948525005a3a640b88363090a14a42ea85cf1b6e2b7c2784db78b9e36be25a8e6e944b31945124cc9910a2a9625888328aa7222c44d84b11071154610a877082e3031c2948525005a0d8c24284f1017e05c403d8c1906ce3a642e785d50a2600241b985b91b5e154c2a88cc9073e006c0bd8db71ba2088c14f82a91b9a2a926e8c27d1b9a37440db4db7840e1c6434d8647116236dc36b4cc984fa001c1b9838909460074102869b0c8e289409f8ebf036e22c46e08cc89b5f0d8c24284f104fa)) (q (ReplayFast.packedGroup 6 0x349e13b84c300da04e46cd4cdb86f6088445888ad1b6a2fe442f85fd0c9a349c2bb8cdb1487331c57b8a4299b71ab40b7827510e52fe62bb85ab17f22a6e0ba8a42838f071c0e4824e86f722bc1bd8221153618ec03d8d5719b622a26abcc190dc63c546828933086e175c6af84bf1aad2a6e54d88a8922b22143058a4f122a2054217887299db32140164cdb844222b406e88b095bf0df46eb4a9b86f608842eb84bf153630644c086e30cda0c9408483ca877b0ef435f4a9b86f608842eb8a9b1bde26da54dc4bf13010dee457885f115208841bd88b115be378c2dc8cdb115a22ac4398f191535336e6f18db904ea1b8c3238cdb19da1414787c6bf1d83204c6dbc7d30f0d33b64608f351c55336e44e8cdb12952cce45688a7110a22543058cb495bf217c454822106f622c449688ad0c1621cc21788130eb609947534979913e1fb4438492d8dce1b8c47ec31d063e23f21bdcce3044324b44d788b1115e24b44d782211e1e0dec2e785d510be004402987350e8b229c43988330e8a20764bc8a7c8e6b01c413b84bd10390dee2e788a90baa221442f82211e1e16e45a288a7106612cc18583bf04d20dec63887590eba1d6c3e3880f0faa20843d78bef0e6908862e7822111512b3e3a58806954b21cc424826b042e2802110c85f0442175455285b9110a159444a887306fa2b7c53e8dfd07461d6430a87c7101e312449f8cd318c12a9642f85d5110a16e455280a78baa004413c813d0986029c2af8ca702263b02552cacf154a2252567c895106626561be83be8f6704f426180a7194e044c1a645af86fa16bc109870f0f8a1e6c49f8ced093116be1be824b049201440b0899484431754798885f0b7216bc44288a710e60abc17d8221112916be798885f065e04a62ea8885114e04a43d985af10261d6c1348db68b5f229c2dc8acf0aca229c5f78e8f0baa381c2dc87c713d22f4c2d747b38aca229c2ea8e070b721f443eb87d50f8e203c3df882313d22f4c79b41298baa381c2b285b90252204c40688170f921f4c4aa87bf13d21ecc44a8e5b0f5e0c2c59982b9044104a62dc81290fa22b3e40f8bd317de3a3c35f86150e6904a62ea8e070aca16e43e389e917a62fbc74781290b5f1cd441287bf10421d6c2d7851d0a8e03c412d47358f6616be2b28e5b0b5e0e94383412997de1f5c3ea87bf10461ecc37a873502522b3c2a345af8b5e19743834f3797de3a3c56787229e63173c454492d915e24b479888b09e6b336c3e84f319156173c45486050caa217c7988d2710e53cc62dc85cf125a3cc4454885f0caa014c13a8cdb1e671f443c343bf801a0c2c13483be9b570df46d54f31925a173c2ea85b90b163c3e23f8965096a05f478784a29e5f0c2c42e458b9b72221445788ab112a22a45a9860506fa162c796c7c51e5725043c34b5396a622c2794cd3910ad3c3644686551125340e6d188ce9573227432a88a2925b173c2dc86e7123a1b8c3238669157211fc016831f021e13cc1ed885f115e1e1c3e887d90fba1d7c78f892d1e112ae668186e30b9e17542dc8e0717a62ae2681c6e3123a1b9c69b8f0c9573191c44288af112a22a43c38d0306fa2ae43e84f278bce057a792c7d30b693c8e43489fd10b10fee21d83fa9e4329f443e4f1f94fa21ea78ec8c1024e20ea78dc8a9115a328478cc649115933760148cdc9e2f15944274f158052009c3394b578e9a2d5a789cc050bca3c4a6a0cd4109d53c4e05c84ee9e23070447c4f019d562122726c5771c9936360ba800a961315b45844d138d7e1b0c689860b055e21f26a4c01913e52b7e53e891b1a8524f62bb8ade835315dc330861b1a923c042fa8e851b1a018449e81a89e1f041448f4f0d8d1219a42ae810906493c2e4b28c25021e247a75cc5771bb639362fa8c670b5532b610d82b5195912765618ade8443159428286c310261f24726880d0ec21e7c256837d127e32d424a849d0c2e1a9423b8289050e033c0a58220971b0abc4078763085e0a1c2fe8b8c888f22544538447115d339637186830d91299e5338eb907923394302842f10e2111c43b4f0994fa21e2783c52702761572782c3210df6002a781ce3b0d813c064d7852f08d1352600c801b1a9103ee2be83f701f5297635480c514ba305a77fc5f50d560a9a6a4cd490039200624288009dfb22bc5e9887312e6217a6a4c3ef1a913bee3ea86518ca2337a77cc47f0d9a1b2416b8b130832104c598ce7f18490e9e59883a69def24343664ef597663642283c19f182d059e28381669de701bc5ef4acd817e2b340864ef181ba230a777c1a702bd3b1646b887f1d8a21aa776c0e501ce092a775c89f01ba2282389c69b0e2617da110c70516fa08843754ee98c3e315a773c17b02aa05445924ed984520a92744c68d1d1225f25c7c117171d3b4610a856502da09844f58ecd96fe1f42761c1eb05413afe10b870e958b2b146a94eb387ce3acc20d4d29840e199469449f389d627cc2774eb38d06110a59dc21b167529b63668cd50d9225f453680e31b223092757cd53062e0d3a5bfc7c70e9a2dfc3d44e9b800a01da74ac47f094127766a989dc9ce33a3c7384cd188ca3342559cab307c5142628486150d7d2b3e28d851d17de39c43828acf0db13a3e30b82b70d8133b60b08cec9ae300242be8d708ffb15f41fb87fc9d17) (ReplayFast.packedGroup 6 0x1d6c439884904be29ea599c17512692b8e74c8a4f98ce17e21e4c85f00d60f2452784c515ab09dc35c4a4f912a20cc453850510e625cc40c87011a21290e74489728793217c1e48052939315b4455499584ee2f6a48ac10902890fee17c882c87930f24107806b0d6a1b9c3718b55153607cc2bb827b03060fec3568487090a002c0ba8f270b4d0fee2bb8a42879301ac35984c5077f1b9c107806b0d6a1b8c334832504f606b6373806b0dc619a44d78183077e1aa43568487090a002c0ba8937035a057a1dfc10f09d9083e457820f11510bc62618b5e841f083c1df82f1115a03744588c190dc60c74676843b086e3c1c56a43bf877e22a212dc75b151e00dc12d43bf90be0efc44a82f1122a22b21dfc20f097e01ac35942f1841e0fec12e8895077e347413a88a91a36217c2b2888505e221221dfc85f1152083c1fd88950aca0f2443982af077e09dc4e48aa511090efe439883313922214258837d0b7a26541df88b09393119c2ab43c9841e0fec44a853d098620cc43989c90b7a26541e488b0932b0be42de825d135e1b8c3238c7292c309bc4b043c9895626544e443c798320a2e48e8d36804706cc0118288841f22bc107828b0dce0bdc74983fb04ba09d413c8ed5149e2b8c1e383c90a0a182c656884c95c73b5471d8ae31722204a527c89b108e2b8444f428b915e3a4c6cd8e930516218c210c79311850a2e749828b04ba10842828e891a250a2e454806b0d723a4c145889910c6230c43b860b085e204c3e48a4f13910a2e03586b91d260a2c2628b328517217c749828b0a0a344c40c870110e63444419428b9d262174438889f055e182c36088190e020a2a75dc56511513a4e10786e7123a34dc457820f00d61ad412e89af1d23299c744cedf102539ae46288bf1de2231a2e3c5c70d42298271dcd1b10a620f474882b504c6016c4c74ce59dd6226a5eec71701ad16465ee80d680ef00fc07080768927085c7548e3b1a32204c3e4874f0b22124c11c491984261a9448c824a985b263462c4745985a21ca107c06b041e1ad442f805304ee1d124e7c56506fa36123a2c8af0e8a22c21fdc06b0d690f2e2df88a885e30ad4500420f9b7a251c035c06b05e20f2c2e789cf0d9a1b9c37183290d921214311863707f63414071820e879701ac17886e30dce07cc67283cb153638f6192810f0dc61b242f284ee92d321a4465885310fa25a47904e35915221244398d811155380642785ff10a137de4278a9110850f2e67282f100d61b9c3718b391a0a10ec1e54ce580d6339417843cb8dce1b245468ad485e301ac1e582f10d9a273c36486230c6e2fe607180e714ea13bc218855c85e301ac1e58dbd0c72173c6da85b917f222b41788b9d1b6e20846a4c8e910bd2fe63118bf892f31b344e78b12879701ac4bc8d490d9a1b2474481d11bb22a1c175863f01c6039c277855d07ea0f2c2354dd98d9a270c4b18925082e3ad44f94b6b85f62daa6c2ca47092935264bc8dbc98eb1b343648b130826105c75a8d4897b31bb44424ad59ba627ca4bcc06b0c6622b44cc887311522b54458406b9b0a37646da8bd900d50f8e17b86e680d708846c28dd900d60f8c60c86e30c8e0bdc2dc897910920984639c787123631c24bccdb518321b8c335857703e6174c67683251e2604242d587fb0bf20fbc235855c87c722bc1108d851bb201ac4bc83e318e631d442f47eb8fd631ea63ac92d0f2610842828a3510321c0437382f718e931ce4968c729bdf014c4204ddf898604f42ad4dd9844201ac7134dd78c8e1b8a6cdc14f1195363671e886a9b0b01ac1108d85115d25a64b488069b0b22a476a88ad0c1632b44244d0f86fa101266dcebb11b10a0e46b864d11b508fe0148e92847b343c4274203840607d2035c28300d636d45ec828300d636d46e8822119b608f412e82751db508f6110806b050636d46e88cdb0b720dec45686031dae11fc29b8e1b0942309427684eb1e1612f451683db001615e4357823d047e0d342d58edd1d6e37dc2fe881f0fba2c2229bc57b0a6d336e6da8c0517f12f6678586e6942f22a46f988b080d70a0c11085d7097201ac50b898115371b9c3718cdd1a09285e23f8af7153601ec1c783850c8a07440e78a1700152a6e23f830f897212820a7cecf10c901ae14182210b7201ac0a782751535053e6ec814f173a2bb406e830e95370a0c11085d709721ada301cb9d0c922352035c2210bae11fc035807b071e0e1432281d1039e285c700406b8442175c25c847f094a01ac57b800b15ea08ec35b437b88fe12d42504283915e0a0c1bd82210c0625e460c86e31a0a3c5421b843b19ba3c1c4f949798ba60884735460385060dec2e98db50aee180c60c86e30cda19ac1d5880119da0c947898d850b56121c6c64603850608841bd86e30cd6191c6da83e30ba616e4496842110be1e4c30187ed10dd1e4e3f688768c070eac400857708a214141de85fd153616aa210c97910b90f8e43483c7125a2f62187c8d11bbe383a141c8af19b60dec2e982210b72132445888851b3622b45ce8e1f0a7a217c44a88ab0ada0c3c410881f10460a0c3e987dd148a11e423b89f10ede2c2430186f3074a1e4c1f1430f8dae1b641868421061e148a6cdce35115a22ac4428601173a2f4c1de8451114d336e66d88ae9aaf09d4680c2251a01))) (q (q (ReplayFast.packedGroup 6 0xad401188950472085c458883315fa25ac5ea4479897e119c23bc00f131508e609e827909862d0c0a5c011194d008e10b853d0992008c4588873115e348417d82ab0a1a143c5e38821103e1d3c38b880f0ec611e423b849103660a1c11c870902961bca0b3c5d508ce2702011c21710e2228c45082ab1a420bec6918bc7081a207c4078763004500de107816710be00dc1178052806f15b42978531037600da4edc639167236e20ddc8ab032b270c01640378a6214bc2b685650ac600dc45488ab005a188c3368ddb0dc900de44a885f0ae215bc2b686a30992229c4398efd0556204c40688190e9e1d6c3b08701143a279c4ed82f904be06ec0928195006d123634e8a7f0d2d0b8e3168cd51b7109b61368d7c82cf083c289822f02ce286417188b1115a193436b8821103e1f4c4078f01115e18e454988a885c7217c50c852f0a62225428982e304f200b418e86e503d219b41a8834b02360aa424686390d6a357435b448d915622b445388af17a618043628a8b1756392c409848d17b61f2453288a893870c7468342e38a6214bc289822f168e270c58e802d0d922ce431c831d0dca07a41a7896305c605fc2098c7509e2284c6354b479b66085c45388af17a600b441982b5063a016c51a8bab0dca204c08d81e90e9e2d1c1a84a199432217a5a1c279154b13146154a19845e22fc02948e793622bf245fc52f0a621d16016831d1af9059e42f8b4302ce217a136c61b1bb5059e1178053041e059c136862d115d09b61078895045e09b42498873115222141558aa484db14c42978873042e0aac453802d106609b43348a188e5b072434d44938baa2f320b3c85f0e5a1af428988950e8a059c4568bd31d56229c4398813102e1d6c3df8a09110a2f6c12e8ea482cf1af41178873117e22b423c8bd31d56229c45489c7102e182c2498dfd0f7e12340b348bf842e2a2c38788c3117e20344734e5b882e11b2396c85f0a261cb472cc6bd17a622c471dcd2110e51cb671d8531112a1d1472c872d1d551d1610b8745114d39665aa81a89c7738ec2e786b504ba3a247554e3b8d7a299c396c8130e9e21cc40388a889831304099c1330ab5065671d86f2806f1cb43a18037032938f638286eb1c77015c712c26b04692c1e2df8b068fcb16fc3f24ad988fe2b620c5c4b30315177e2e185de9aff15f46bf44df88ea137a301c6790c050c1e10d8306949f15e45274ad99cde12820d4c32903512b36566801c92471b4c491426d84da2b623f5c25f0fd51d4600b8e8a84df09bc3a84409896a10226ecc5bb1df5029e05382f0998709ac6614a8384462a0a620c1a71881164e18b85929b6316fc72d41d38036074a1ccc01b07312f8608b8be09aff1aa472c48dd845223724b0c4b112c130a610b8c2893cf08544f344b7896e3bca6b1c66d1e0932762968c84992b11d46bf4c9188fe13c263ac6a91d4531b61128d6295370d8c6364a8b842e14146048a3494eb188c545493d8cb23722194c61b1279083e035820f14ea0ca454d8b3918ea1b343648a8711da038c07386b309de157425f83f508d52a6e54d820f19120ca254dca9b1b792fe63548485126927ce209863e8653083c1948c750d9a1b240e88dd9150e2fe41754329953629d4107832912f238947274329841e01ac19486b30d6a1b2436681d1090a29d4546863f124a106420b89f300520eb464a8a8704ee324264ac27919212fae132887294eb083c66a820f0c6a18cc5f586cd0d922a1c4be80e701c6157422f8a7497d72a6c10786331b792f3626286b295430c2c4584a9b841e1b8c37381f315362ce471e4a9b841e01ac55086b50dce2a6c19d86cc9543083c31989af00d61ad437382f7065211cc316825d154118b631686c8954336e468d86a70ebe31c252cca5910b221a415e81ff0fd5296652c8f02949f169455083709483104c2d248fd8c9a217c38188e9056e0ae4410881f0fa6203c51d86bf115617f430885770b4e1c240bb85c30b621dbc6b8856f001600bc379428b82ea3252107c06b041e251c14543c788a22f32145c20f051622bc03582f11a360f1c44a885f115a212441982b500b6098c11a874b12aa23bc47e88b10c9a23a247ecc1905ee31c21e3c06b05e2346c1e3889510be2124458883306160ad402d8263046a1d2c4778c708793195427d881f0db10a2e457885f05160f245e988ad109222c43268db084b7193418586d9103e1d8c4078821056a1c0c287850d04b50f26145820f00d61b9c37186b505ee23f412e8647077f22b42e18c728517083c6de828b0dcd083e457885f10e6083c1df83c9149e2fac4db8265055e0c2c456864d03fe32745204beb949e01ac42f88731162099476f895d85f60abc3bb881310420ccc21786d903ee17f44ae4ad589862b52527cc190dc607cc52781ad0649096e5f587050e52096a689c5a719db058450e4b758aba2dd42774a4f80d61acc25f8c190dc607cc54d83250aee3c4c2d285a71c5a293a1e4c3c9077d2eee2bb861b0b4a169c7168bba879301ac35986b5098609ea1dfc8af10be26d442f806b041e0f246768d13077e2254453850510e622c46cdcb531d8d344e2bb861b0b4a169c716817702ea3532676cdbd077f0efc42f4b5f99f61aca1dfcb5f077e26d645687ed8fda21ca1dfc06b136a0efa5afc85f112a229c2828ea91026) (ReplayFast.packedGroup 6 0x142c3788819024a0b043bd438b8f3e1c5c24a821f043a30ba031c8b1025200e4439857704ca0c0453285cf0652059c30d8a5d159a2acc2d3802d0716018c005438b871631fc73b4a65915a377432685c310421d6c3e98a2f945e094a314ca65177a15f43144a6594ca18cc2bf8bdc8c53002c243862898730b5c3664c2b973a1b62587c8cb119e170c6e54a5d844615fc0d38acd1a76198c01680c3054a3ba464b4087818a1aa452e8bcd09e5018e06284870446018c0438247066e2f1a043c0c5090e013c587891680c7018c043804e959b19940d28d3a839b33c40bd81cd182d18a616b86290a0e002a314ccef0c522b32576caed11b52f760d3800504460b5c65182a5017e23b47648e571dcd2f361f78c96978f121c0dc4bbd84461abc47e8d60971b23f40054a958c5e2a525a3c019168d2d7e2d385a908321bdc5a3c0170c812cd62bb822302ea3bba58ec223122e03145878a830486013a559c01702ee24da545cc97003a02fc5414a8780c6002a301c88111b6236446a8e1d0c06170c2ef87cf13f9299e13b8a6694ff15dc31283ef1455299e1118c971932092c0bb806d00391fd63fa85ac94cb188c67749b98b5601ec2d34039825200e443988491372353c5e988af057a1e6436188130fa616f451bc8ab0bbe22b24dcc84910e600e44588a3717a622bc52482bd10261d3c4dc8b530c9a15dc45685cf0c36344a4dcc8af17a629244068955137128de01c8d4f0251286601685310dcd1e663cc892112db14bc68447998f3231444b6802c9427070c0d549db84f61ad24e0c2bd0671059e2e78166936b14c419186e692bb09ac10a8c148247048c2a347858f0a26aa01cc95d02521b2477b8039131722b44558f191c69257642488af12ba22a23ccc7990456031461c496d818606744b6495d807222b4305895d1026369a4b6c0270a6223246d0495d8c161f244d548c987ee23223ccc66d034a358c2be83f70bf509560ce800a810b085460440398252322c42488af0f3222c444a8bd3114e21cc4548a490aca204c406879f0eb6255462c82150602097c4ae8abb04aa1b644bb8039010925ae36d86d705ee258e32386fa92bb0854180825f17b923f62be8ccc8f3316f4094449d87ea1e6424e48e787ee069c00545bd94f224746978a791b5a1b9a1e1c20f0a4e0f0c4cc8a168b17339445143c3841e14941e189990a4e09d429488a9005a22142de858b040e1994694835305be334455748bf85be0d4a381c4c3194d0ade15b885e8787175425f84670d76324c4c5435f897e1ffa15bc20f0a4e144c458887312562f1a136c21b1669059e2bb8bbc8253059c011812913b622bc011816702520adc136820f15f2276c6e2856d0ac6144c75d88b1115a2f4c455864d1a6217f462981e51c9a237c2fa83ef18ce2f5a15bc02302ce04a4424856519ee22a2136c56d041e14bc29881ba8253212442f8999115e09b4107812915f226646e28513116222544568bd31be619343818d3104362bf445482b7057217f4308860110421c14455871716fa39340a4807b11f904a6094885e85d70f0c2d24129841e09b41758539088210d444a8999065e144c67b88b1114e22bc4548afd0252207c34a880f0bfa152a175c26d133209d41078513022e042c1a682a9116222bc5e988e70d8509b64cc820f0a5e14c413682750d6a16e40dd88ad115e2f4c2ec864905c71804787426d917e083a0b3c85f02ce008c136884906be32244bc8db884db083c289826d109218cc175426d841e14bc29882e30ada158c4ae826d115525762b286a30ac636e446688791502198453e8b8d0eb109b6136802c82cf217c0118167112924ae41089198eb629f20b3c1671232212443988ad191225e445588a90c9217fc01b491982ce0d7a44dc79d101e1ea451b891886bf26d44574167841e059c11c851305d73964457416782ce08e6319884882cf083c298852f1092059c11c8f3116bd08e610785d50d6a0974457852f0a6237ec494832503ce08e42fe869682cf059c45788a70a0a0bac33086e5064a079c0f587130bfa32d444242eb8b06299c409875b1e3e18340b841678baa1ad412e81670cc21b9419281e70d2e17f445782399d1210bc6d286be82cf22bc2c18e90806f16ec54887cf0b61008e10780370046217c29385250a52059c2b2856d116208e4010822f06bd08e611c802082cf149c2928513045e059c36686c90552074454382eb01ce0b8c2b2856d113625ac495896d0041226e6e38623113524ae467862311a9059e293822f0aca15b40b3850d06bf22a42e78bbb1155059e28985270a4a14a428684bf0ada15942ea86bb06be24ac0b385fd0c36234c691887a82cf059c016492b84ba159435188cd10f22574202c75b18290d7e01688cf11aa186c0b3402390be083c01b85270a26132410b80230d921b342fe89c10c722ce431a896307fa105c44a8a131162221445688a9138e2d4c45586ed06fa29bc3e2840506be0e944aa892b0dbe2acc78d4a13897e15844f3c3470d6d27064e0850c92d711ac2b084c3042e22c443988ad106619344ea896b0db92706366822f0d92074417580e70bfa18b430e889512da22c4439888511522d4c17d837d0b7a1b7c2ca882092db12fc4b64023841e00dc01188ae847308e42ea8478804714a429385130046143601088b08047)) (q (ReplayFast.packedGroup 6 0x3cc22383f5024a2de435689dd09d30c6418b802c888f331c48b858f088e13ba11ec1770ded03ce11e803905b603cc2c588af09d2378c4588457185620844398a2b138a2c3c1be859489d322bc3c186a90d5a1214243800b034e27dc61d832b0bf631042748a7e93ef121c242819d0df62a7427486470552163c2fe88b10d8220344aa86d908af150c18084568f07281c6ff445781ba21e2079c03905b603cc11e8b7f0d52115c17b890f065637a40ba88b1173a1e0c4fb86d9186e2084300875b10f6257442849f7973a1b6440f880f10e622bc472884888af2dfc24283a90d5a245c079866f047a00e416d800b177202fc27489f7053e066c0d0801d005a115c73249f7890a1aa41548a6505ea27dc171801b17ad29960ba89c517f236d464785fd15e229945be86c094cb234c2b68a64977313bc0e182a71c5a06840a8802d191e0f9c3204b7f952213b405f84eb122e08f401c800b07e20fac235855d027e076e261855681e7245c6638b7901e602fc2748c050b1d03ce01c8b790d5a049466383970aee08f416d853d09de2dfc17b8c3b0656376c4878a7f0bfa0aa44588873115e076c3608265101a20644aa870101e60cd25bfc577033a39dc0e182a70bd623c25bcccc7122e2a4400545238b52073c2d2423d80720b6c0618523115e2de46dc88b1173a2df46f682a9122e2f042768de707d611cc356801900160a84152815105ee3b2436c88210f921c5c10a823c96fb20344aa86c710e52bfe0618aff17812de62918029004e19d412a88c90186245c6e984ed17c2239c3568c4105492c8e10a825f0a95148e01c80c30a462c8c0848dd31bce103c2ae4b238186245c5e084ed1bce38b41f586ad0826002c1538151191d148e01c82db0052009c33a80c301da14f4464825505ee076c0058487045626920edc87304ca22c42bb84c90452069c2fa82a50bfa0aa445786c1101a20644aa87011b0e1b644bb833303b6148a12ac8c90186245c12a48c9804e00a44644a4181862f042768de71c5a1aa452041338072130c0994aff8ab2103c6f342db8d9a1b2416882db1216105c492855d0aae2f04261813e9447006400b864480fb288c35f404f84560314016804f14fe03a403e4afb919e2bec130816d042a3b32505c26314152be64318a7d10ed2afe4358a7d10fd2ace1118ec9017e29fa121c24314fd2a462bd8cfe94ff3b0c152469f8d3e1a540f4820a945728ac4454a6590fe224470588d30b8a16c41808e32948f2f342fb4a2b9e1a33623c1c87f112217143c149f58a0a27d20dbc8a1119a22441be81b6940f08a45dc49f5985a29224d3c9a713d51836417883b0c1a20e24f0c9e1110612bc41749e1895a12cc41849b587ae0f5420a846c8f273c8c33d84510f2623124c7cf2110d124de438826710611e0e4698cc310a9062e46088d1111a062c41d432986522c3c5ce8cd88b6f210c768887a88ab38044294329949a21ea171c1d105e904a677b86c880c715dc515844709e100e6094803900c60c6c2de86e705a226d4456852f17a622bc0dd81dd9476073640987d30bbd018e4538895007204a403188a903ba18d445782e31092088c38c82cb04ea092c0e688ab19e218141528cb500ee2d0c44241cd8e3229740e6800b19e205ec31088f885c7229c458803903ba18d4457867900c622a42b28895065e08540b685bf08aa09845bf87390fa2207c0c28cdf1b622aec32e820083bb018c45488b1112a00e44568df3138e2ce44cc88ab1da22122031c03900c633dc01c812900c622c431c88af17a622b432685c303ba0b8c45541dd9162049473b8a6705ee20cc1348a6480c7229c45880390c7222bc44a8bd3065e04a442480630cf2173c10a81dd16a6098419485c5110a2d0c419805b0a960aa430482f70b6e1aac114877b84561c6e5b88629870e002a304ca070db116de14f82a10ff602fc0628c83126d152e4c786c28a37291c5bc432984c222ac2b68b53042a22c43c38a4d0fa21f6428e851b101e1ea439f875f0a962afc12986070c1227841888201030907762e785770652186c57f85a7177600b43fd8a950632030c1764063914e22c431c88af115a018c455856d0c0232dc51d8813102a20343e987e112aa2c8c4fa8ddd03ba147428d87150f0608543878e390b6d018e4588639115e049403189dd05ee142e1308a6480c715dc45888ad0c9a1ab4114822b00160fdc03185fd180a34c405f8e6888030fd44884125824a1002223c0bf180910064878a7e86ab09e45ed41258c4a315a031c3f714722be42f94039825200e443980630b7a22b409288a90f3222ac61c8de31e32111c40a8a4515210b064da802c824b04a4031803912f21e6445588af112a229c4398bd30b06088c26488ad1c96180465b8a3b132a205440b88331b661f843df81271612151c1ed8513084e10046df84730a6e1abc27985791c05018e44a8125115e2f4c4588063115615b443988a7007208bc1808cab1042207c3cf875b0fa6203c624854b19a6181c30487090e0a1c6c66085b70de62df41aa849b092a12bc02f412580c622c401c8979023f347c4544063916221cc4538895007204a43148bd3115e018c454856501ba16fc72f8cd904ca39f432e865f024a208440f88250eb6203c3df8c1519a6142c35287090de20e2c256811e824b0c0455d89a911c2) (ReplayFast.packedGroup 6 0x18c09e813301e2199408f88b081e3018c01c813301e204f409581eb03ce055c0cb85b90b41065e5668a5d19a215f464b8c170015055e5578697192e043460b80170ded04ae01583ab007204ac2dc82050b4104ae01c814b192e1194095414b844628a414f80bf018a33c4764412b916200ac1d5869d0d2a078c0ab811f86ce17146e640f18266018c645813d04fa03c433281b7023e18c2078c13300c600e4645813d04fa14f40a58513035e0bdc0f381ef03d606dc31883830b721b6c410881f0f921d6c40781971c2a04ac07881db06cd03c6013802b1d0a23e400586b7182e097413d82a9012203c2095c87112ba211a078c3030db6207c40786c3081a209c38088210eb622a4287861710e60cd43788733025603c412c41978b7218c401583ab0bfa1b041548deb182e065c1b38dab1129065e668839f032d0e0e01c869d0a9e1aca181c6db13621b020d7c14b0a2604cc01583ab00c600e4645813d04fa06bc2a783030d6506be0a58513026600ac1d580630072322c09e827d035e0c0e2dc8205036e18c41b3889503e2076c4104205834a33440ab83831dfe031438141af8d3a1a540f1820502ae2e0432182e30826106414f8c170d561ab41148d4682af187c561839f017e365c381414b8266018c01c8c8b027a09f40a585b902ae0bdc0db8631035e261434688dd06ce22546e581db0ea216dc41086170c0a185413289770606214246ec02b0756009c74288011b4106be31882f71aea17f41cc8367112a06bc6e54157829616e4099802b0756018c01c8c8b027a09f448b8157130a1c0c0db8dcd0c61076e3e48dab1151055e01381da829704cc01583ab00c600e4645813d04fa06dc318814b08ca0e7c0ab82f703ce07bc34b85fd11ba0d9c3a8889491bb18845e381968ea322a42df81af86fa37042db88211026239479486d8832f009c01588010c42002c0bf857f11b9055e01c814b08ca322c0cb81af017e0074102869703ea0b8c0ab81808e071bec400800a8297009c34e81e703b504ce03180391a4a052c099868912061a243a882dc826700e403181331a4a052c381846508be1a34196802c8e071c0c481c32b03b51bde0e786f68e071d44061822305de28a4153869b05aa249c5e041338072018c692814b02661c0c344832b0ea304242ae4703826600e4692832b0212157403180391a4a052c099832b08ca1a34196c0c3122e2f046f384ed11ce1aa42fa41338072018c645813d1a4a052c2dc827d0266191c16e81b70c6200b43318367112a372c0e4cf2d1b5504ce031832d018604cc10581c9037e0a8a318c8a3112622044678857057a099410a8ba0865b00e4196845f00590cb601c8d2503b7076c19644e59582249c004802d090b0ea433e43998ea22b0a099c0630072349448b80c304aa04cc13d808b02321adc2aa8eb50d36104c6f34367945621ba0a5c13d00c600e4645814b06ce0cac01480c3073219dc4648a5d17c10e661118d7308ca325c1528d2d038a36bc32143678072018c0a58ad5044604f4645891705de0d9c16e802d08be0cb21b3c223155e1a5c64b8e770c862e040e78ec88297276c0a5803885df082c0df81c9053d0b7601482550ced06be0cb8b0509d904f601c80630b9e04f42928529035e00b416e82ef1876079c0f589910d2e18c408642ef85de02fc03b863d0732007423289bf13210bbe1118a29054e325c0f18990835f00e40d78062827b018c01c813d05de00ac22f832b035e0cb62ae8e31027e13b40738ab685df00e4031813d035e0bbc0168917065a2acc0ba817706cd065e48b81a1032e0d9e585800a865b325c16a846518bd0bbe0d782dd8b9e276a0d7c5cf0297130c359413d8b9e00e4520816704aa38b46e940f386ce0e5a031c03900c6008c15b8849078600e401182b7109209d410785290a4a144c31c813d1a02271407988b1173a349445781af05ba07dc0a5834a85bb22c445688ab0c020bba0d7c8b1173a19bc4e2818105520b740d7832d03ee07d40a5c2f702961b7a196c8b1115a22ac3008c1081e715dc079832d090a079c6ed835302763012242c577069a0d2c09d81e903c630142fa432d865a19d4572834a81e715dc16f82dd07de18946a64063890a0b4450b80f30a26018c481414b9b6e208209ec279027a130c0a544e384f204f43814063890a04946a9806304461c6413a859302ee359c125801d01ca0d4a031c039090a04946a9857701e600443d9806309c60fdc7314063824a354c2bb85251972018c0f2807909ca301409d80ea8f6709e43d9448581e6144c5bc88b1090a22a45db882112452ede44a87c911562f644564b7f89862df62eb86b296f31214578c129142d299652688aa890b00e407985290a261214481c8b1173a278c41087d30b1f27143c34485890a2694503806304562eda242c485090e1394271800b126230ec0ce40f380720b6c0798a168407148c48185a481e700e4079858f04060c6418b8ddf15e211cc4878d5714c92bc648b8a9109d62b2c0054203922e00e4079858f0cde0b6c5788c8304052bc601c89171bbe022c09a84730d5a243c5dc807714ca09d46364a65909222b44fbc21511e330744554203922e2a4435784ed09d6388c0c08223018602fc14e88f1003a002c1018aca91e3006c20988f08b1f00e416d858f142d165610a8bd48b1f))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc2116c47f094e36d431d807a8423270c016852f12dd065623f81950a5e002c1f884ea832b07240ca847f0d5e074c0e48b45005a0c740058c190dca191c0f481db040a251c11682d1041e0e345b8420f938a36e44548de30b6221243e887c71355081623f85d71b6a129c0fac4a118ca1ac46bd41db870a0c3a0e9c1c9123a1d120e4c5311909071649a8b7102f2006c1cb418b831621ea0dcc32b029506de4928cb882ff009c0bf41af9152182c35f41a1860221fa0cdc80d12aa1b5c458417f9212052e50982a6827b0bc425f8d6c826b006456b413383360a92095cb6f110104962f08de10db1043610a884e81e70c0430440f19c6a22b2053c921010f116c2ab404f84ee24ea011c0390046149c1078c1906463034371804f0986248421d843716e9013e2938c190dc6248421b8556804700e4027808700460adc424827506be0f0a043c039009e021c0538b430baa11e42928d1c818b12fc1788476814f021c1688132810f00e402784bf12f6021a044c1090abd021e04480a7010e031461c812b0c062c3c5ce8cd91d19031604480a7010e013c01c8d4f018a2d1c0788c970c8208f40e28c1681e300e40278089014e021c06285d3082632e409a40c58ba6088c0bf86a90af6320c4ca835f018a2c74169817714fe1fd2043c039025203cc04380f1192e191400b85070ded03c61f78bc1197230ec195893103d6002c2be85fa810f088c078857f0afa002c06280870a4a14a40168c3b03d6291c53f40f38aee04940788627021a06942f58bc1065503c66ed8e5701e22c94195848711ce2f02053c089044603cc0a582a905ae325c1698aed014e2c3c6f6880d12aa180c3638e8c814f2bb41f78cb9027a17f405388d91102233c2b280370c8e1bec5c640a788ae029c3608513101a2c2c4aa800b12c61b6209ec3ef1972315c07d800a81e7022402780f3027905fe2d385a502ea05dc1c88a8a82e7170c4fe413d8ba6088c01c899506be04d40028487018a070c58e41359a9e088c64186af121e05d45af412b91b6235c43f88d30d8e280c2ef40f3824a39da078cddb1cae0cac29481b8814f115c181408984fa00e404482f7025603c4053818101e60ab2053c6cd0d92029c16c890b051e104c0bf84f10d5237a448740f1811204ac17b827d025203c40c0412b81120bdc01c804f097e174c6a78181032e04ac615881f027a203c195802b03d6388436082a9182e320c38d80091bd20eb409a8173017e00742308391079d065e46c888110ae0af40ff87ea825715dc17b812b03e607ac6ed85fb0bfa189c60283f7017e04d415483030d82144c409880d03721d3c4aa890f0db237a45ca8ced172d04ae092857705ee0cac0c180290a52030c4648675025617f43138d41088e36bc5f086ad0bd60aa40af86c102c2204c406874f12aa1b645ca8a1d172d060646d887f10aa0a0c1328157842a182209ec52902122bfa09aca7f182e34fa095c5290659047e2e18c4e81e7378c5ce80f30db2207c411880f148a1b046f58e8d057a37dc42940f3919a235c43f878510a90226044827d01e6047c01580890072013c25f82db0d9a1b24094851305520b6448585fd0cde27cc1088461083204ac0fa818100120eb41e785b906522204467885704ca1542099c089142d047e044827d0072029c079caed01e3338c15640a79a4a0b6a044c04f17ea00e2031c22b133901863268608809f00e4031804f00460adc4248cf70785013e01c806301e2013c1118719059609d41258cf700c201dc67882a480c300443d9404f81e2018c01c8c8b04fa013c18c8317011206dc0168d25112a117c07986630732018405340f3879604ca044c0390b9e00b422f8525014e0224569863d02761a12053c45f0a4a1a741a1855c809f018c64580f1009e029c457889501e6191c33283cb1162047c0e488a881e7018c078804f014e00e40158c8b112a22bc1d580f30b720814099c8b1023e22ac45489a71b5504ae0d08295122103ce1038aaf0d3a3abc2aa86b2814f081c01c85cf13223abc09d863d15621aca027c0630072322c078827d009e191c05381b71a4a0b74016845f0876198c07986830d1601ec20d8d53069e04ec00e88ab026a063444a88b11b7204ac3ef81330bc504d652981d28267181445440f380c600e4645804f01e2029c69282dd005a198c6dc843b08be09f40db864701122b4c2fe80f3115604cc3ef85e3031a0a7c35684ea82672254458812b915216fc0ed811f82562112079cac5068e1ad2053c0390b9e2eec33b845f0a4a02244c88ad31aa62aac31e40898aba0d2435a404f80c600e464580f1009e004404485b9023e36e40538d25122e022c09a802d00c217f45c084e501e6354c14f822900162b2c33e88490742225457d812b115222ac32a8a6e82572234768888a81e7006c079406188be018403d8b0b0aba0ea409d8eb30039029e053852909c5047e66889dd0d561ab4692849d04aa00b2044c039009e322c1788d25122e02240458135005a117c34e86950412190c079cb0b07ce1212044cd2504aa00b422f83990d29013e01c85cf05e22eec02784651aa603cc34b808904121fec0bc8229053d03ce2328d530c7a1a4409d80bf18ca03aa044c5cf14ee03cc2d3404f8d2a18bc31e8d53027602fc075855d0ac20d346f38079011231e4292804e81e3) (q (ReplayFast.packedGroup 6 0x8643d44001800200d46098380884f1e7423a849508161e9c1be83750c32076402f803500661ea42ed84de83b31e7424a840b174607643754097800200cc26f8097084e0f92275cdb506f5139e25a8bde88d311a400d820a89cb2bd471f44e3855228841cb449d916221cc247c3970f6e26a2242cb1f11b5120e45388af09ee22945858da088f3229c32d88ae88df22a44428db90b962b7a22bc8b100820f9a223c2f7053e108659e8aa11d0d101627e88a487e3310c24c889106fa23321f3cd8911290f3e27e8bf28787119434f43a3910a0df46c5439f860221d21ccc8250f7e0e5e41988a7141a21ca1c1c87f09fa21c21b8c72701310dae1d2864f0b6908a60e18d0b054104ce114813280eb12f42418074862b170c13082150d7e0ef4409875b062a339a1afc177003908de1d183a511c5024e10a87c50f9a23bc39f875519ce061c0498236824713e4091434383ae22ec46284f511410cd64f08889096220da10cc5690ae618620ecc1d9043218642ba87a8865b0af42c841f993fa206c474412186660cd40fc812086531aac3568370862f14d40208538861f362424b81d709ea22ea179c007011d0b7636484170ac10b6e21b84410abd0b660ba82d789022f0a160c27516410ade00880a980e609dc25e873701510ace23a88bc855b0af40ff8c3d0665035e180840501ad0a563ad80d6851f2184679884a82b701042fd815b056635140158027163509667888d7084ab05dc2d3422b845632fa031c0630b6108f606184ec84770d2c1a88d5305be074407382f280830104011422d8ece227a0e9c6cd03a61b22115c601102a1f8458442218836325a108c47f09da2ecc612420f802202820e9ca8d1801072646b89fd10fd06a673d88628317049c41c414f8ace274207bc2bd164502463e4867080f716ec658407580ca1292025c60b115901060208799008206a403a807b039201ac02588091ca2363468d80410916132417b86e1031612e410286b71a2e25a412e827b0122053c3058bf118522964067803301ee2d6a0e4c6b3035b1ad425e827a831711fc0d684bd03161aca0d6c8091ca2363423f827b0d6a175c6da84a71d7201442fe81ad10b220b41348c28835b0994614885e80f7010403d81a98dce1b9462885311c6d01ee23f804115ee2024025807b09721acc03586e10942128c56e8e1880f701d466e847f00822bdc1d5807b0aee200c71f407b808211fc03d8e751e1501ee23f8af700ea14c4370832503d601ec07acbe301ea17da03dc8011c36002a025c5bd008226bc29385311ab606a433086e505ee2474536807508fe012c0f581e70e2617f456180f51ba2128425e8873115e22a4706881300f61f244d5882881eb2f8c2cc85fa808311fc6a8804080c71f3c33f40418082018c3398d2f0dc5018e2de8063097a1acc53680411a5e0882031c041058201d4020804b00c6173c35a827b14320c9437081ac80c701d4020804b0c8e0f2c01685310dce01ac17b86b504ba31ca025c6e30dca14c41924041809601046ad8a790cd235f40f3848d0b9e018c25e8ad880c701d4025804114da356c53c86691afa079c45782f710e6018c2fe885f106610bc03dc265102620643ad870110be123c57c4063891a11fc34d807b08d2129c2078e7e809711fc1bd85271c21010623f80630dca0c8402084bd17be3ac42504041864201d423f80410d5e012c25c86b717be08ec13d404b80ea202407a4041864201044048c83009612e456c86b2809701d407a4041901201d423f81c90d5e010402581d2839327fc10280f5915e217c07a88ad1e3237d2031c063097a07240facad11d29072625e86b308fe07d45aa81c883eb11fc0c5c5d71b6a1282031c1ed03e6191c23f8063032a062c25c82050d66072631d81c88317062c32381f303da018c1d5847f0d5e0654373807508fe03d41118229041e002c5a8838d09ce129c63b82a28317191c0f981ed00c60654373807506d611fc0078c830c76062c25c89b5039301ec250418b88de062a0cac47f1df21b345688c77094d062e4e286ab0a2603d44578c83053e0a9c31d820f11520aa464b84e708360dcc581818a80c701d4031819515d207220e9c47f1d5a30920e4c80904f61adc25c80f4832b27fc1028075101203d642f88af115a21cc1578df5138a10846db87f1150a2d04437407583a601d42978c0d0dce1b8c03582f70c8e19ac35a825d077d01d60ca8075042203d40e981c9168a00b418e89c30dca32344ff864703d2018c0fa82058ba625220fac8af10be07d44a388ad138a212415a8205111a28c476542059c3e1b0454c881308a21f4c71541f588fe36d40fa822c83b71ac4250419588fe35440ca8075042203d40e981c9168a00b418e86e5001e191c0f4836b03b6002c2bd8205097226d4512822c840b175c11541db80ea2d140e481d3032a00b418e86e503d2191c07a821108fe15e40ed82050457251c107421185a22e120cac8f700e903d625a8527183230844e64075839211fc03a8d51005901d60e48195042211fc35782291012054c112800503a62d1418e86e50c8e07a403a822d0d6612e410785a70b522d1c07a8a5080eb319403a4211938625b4016419588fe1abc0ca804b180e11fc0e481950d5e012c108822b1012010457481d3005a0c743728647045a1acc25c820f1b22) (ReplayFast.packedGroup 6 0x189464b85b70446243c4d241e783ce359a083c265095a13f423a82bd042a29242ed88591026017402b879f0e2e333c2b7894e814b156c2b0852b08d501d60388277097a00440548a27014a041c03a808f0e6a089c1ca8bed1376093203ac0a504ee12f4513810700ea023a215cbe3085518fe27b863e88572b7463785f287bf08542b282610b7e0f7a0c2c5bf0e721d643e8881f030a03fc6d8842b04010a5614a8c7a90db137426d80cf06ae23ca433c21502da2af2432c4bd0d6d21664cb8232828701c40a147b58f6a231a420c8430602215a1bdcef506f520ee4aa8d489013202401148379102231c5ac88929013065440440bd817a002a0fac14f115906de02088b0832b008c0fa86cd097a242c0db8194905f0a9453f81aa905b307442841ef83de060a39bc53d00a6393c66d8e4910b61cdc43040f38c9a03ca227c84310ae2e54180844e9057085413580f281af085413580d68bb7075c2ed8a48904f08544af454b9a3637bc0298d0d0a9520666ce83471aed1d9e3b388018212156a3bac77517911d9e2ad8767027d1dfe2b2877e8fd7287c62247318e6223023e5c8c11b9e230a398c89d107622dc64a88508813053c25a84090d6d18d641584b310c518ce10b87308c5b0b4468d461d89ea229a11cc2f91675053e31a8c8b029e17542dc862d10e622a4442885f14fa036c11c455f90660c2c1318c70876b3cbc45140db8eba1f5439e87590f8e15946a1816d1b320ed406d42e58abe21220a7c6c912fa322c31986cd05ca1acc400814f17ee131430e88951092217c453883316d621ca33bc029004e19da30ec6330d9225f436682e50d66053c2628bf71002322c2fe862d116201043e5414f90021acc35a86c912fa1b341728633191618742fe862d0fd609ec26184571032215c46788d510da22040a788929033346c31685270f9a1fa43238db90796200e38587d50f0d1fae36686330d92187431688010d6625f41728c8b0bfa200c26188a91a361fac41388190e1e211442d8acf10dd209e01c83e68fd71fac2b38c6910cd206644a85cb1a1d200e35a86cd055218cc364861d0c5a20044be82e5191617f445588191152097444283e71a36200a40cc8010045200e2b38803109228044e8885c900720b4421896110e1200635986c912fa1b341728633191618742fe862d09722124454885f1b7221cc4e888848feb1a1437347eb9736213a3f4c6e5022e1b8a3e6c02d062e19a437147cb91521f3442e87cd1082218c430882b13561f2c64a47cd9092316c43947b7822e1b92159c2b311451ece185885e841f083c26347998ebe3a9a3c2cd8110911d9e00c8d328ba3174454a47578c8e16222d9c5710b65141e28388308ea309a4304466f85d219ba26fc4df18091d16004857b16651cde28b89868b1f19e42c74733891214da393c117062d05e62bd817880cf089c033824e8e3b019c00546858a561a1233fc5cd0cfd1976373865d0dc9110622083168e371c4c03380bb049628a4075827512291c4e13b89388e0715dc30d8b628e03039437ac34d06a6079c106468790361b5a342c52d005919ee54d843b0be90c5622883148257220415e85fd0c36301446c88e510321c0409582f7153a1796071819c8a1f1a242b0810b0aad107e2dd864f083e19ea193c0290a1d027e30d861d0bfa0bdc33285e70cc61a1c2f28661005a043c0848685013e233419388550e0621fc12f86f48e072154466810905ee0d4c12e86f5842a26ac3ab8252864f1b2c4a683268d97088c15246bb923616c204fc6610c3a2b0c30d85e50cca198c01686850212043c34185e70d760c9c15282230d6a1acc13d809f01d51aee08486870bfa0bdc18c835304ba1aec68d86cb0dea1bde61a88128deb17f437a8cf3109d1bd612e86470b7e159453485b08dd70ad43b846cb84ba219442082791a2a20ac2df809313551aee343810912991a1608481170c8e17f46e9868505520bdc4578b2d0d761b1e23c86c48d7720344aa86df11611a7635485f5087617e2209c5f50bf6104c1fc468b8dc61b9453c8e52814b12f413b8071014919f644789fb119519c6152829f021e0caa337ca8d0d9519762208f15062d195e3f9854488d31144234464193a622a231fc5171a6118c625a8d6909461cbc740462f9aa60a82302c21514150c3e3cf8e07114e0c3c44a422d9146226444b822d19f9178e69e85db931a310a0a0ceed028116f623a84b118861254667805900aa311a2dbc1a71db1168627b8c03154516662b78b728b23169c2d2817712e915d62ab8c890d92105c31f41cf839e05ea2b9ce0f11b102e605c84f08ad30104452455f9066221444a8961115115464578479106621245248c4b1381153e0df820c8a9b086c42f444b83c2112a29cc4f70d42203c3d386bf0bb6136a0f0c6d703c21b6a29ac45109ee0ef2298cc9d138614be016852b1a1114a613a86ba8a4f337437284410dcd14960a280ea8a1f00ac195450786fa20ba27cc5a3095113b6240800a89bf167c6ea448d8c162a8a234c12709661532215c99f0cba10ac2da444f8db21824213c8210d4632ca1efc16d14290cb6180825f042a0cb2118c48d08d235ca10cc44f164d07661ef86570bc1017e1c684a68003203c3ce8475188a1afc24a81bd01b2102c38286f5002a1c743c087e9084e000402f823103b2))) (q (q (ReplayFast.packedGroup 6 0x2204132812a80c3336c4db80bf1cf21b04406864d1075017e04786b3041e023c311806900be018402486270c3617f42bb85b90ba6041c4e186b7125a08340ad88ad06761b943238183115d0ade43a847510e109ce4f083351131083e139806100be012403486270c4a188c30d820f020f174c43988a7115e22944248895020e2212139c08f0d6507be0e2836516e1023e0f7806100be01a43138c050c4a188c30d85fd0aee023c139820f9386083415b408f915a051426389c3026e09e4496820d0dea0d44074831f041e00b40478005162907be255806100be1b4c02480690c4e1894311861b0bfa15dc2e984c5001e115c0f789c30d6a083415b892d02b60aa419d86e50cd6396c1b4837316e20f4c00483ac86d30d0c44a84950f4a1e7c3aa88130d8221542ca883e82b7270c5c7802d08822c5421c848902b61aba15bcc0d19d2354c5c7844083df13140f74273915e271445688a7114a22144398aa303fe2a5c4f641ef8c36017c02480690c4607ba113c9ef13fa21ba10ccca9011507be45688a70aa221ca030c05f00d2188c30d85fd040a271403086e50c8e22bc4568183914e2294050c5351109018602f804900d2188c30d857705ee0184050831b13860c7c016866b0dc6144c21c88ad0bf606344578d1b040a060c25585370d6e1acc12e859d109236ec15a87650e9e08d402884a88307229c42f884908f20f1c44240a18c46186c0b78577124219ac3718439087a24c42fd8b5100160a5c5734061980a01bc25e86b30b3a12a202fc1310a62188c2fe80a08093188c2fe80610092088c02f853101432fac4398e891c1a22ba036cbeb1dbd017e0248225044e002c3568c0500da01cc02f406d8092089c030818304ee265400886b504ee301403684df01ce30fc05041838c460124111861b0305072646b88c310d220f443e8e9f12a622e20c1c16f13022e7c4a3416f828a22b20afc1ff0431051645780678fda217a024c0610c4a01240078067192e04c40af8145030605bc37141a3915e229444a89d71545060e2bb8175166a1bec6f4818282df189464b83370ba6301418b843d086a1c6c31483d2828b018403381310c46189464b815f19d201242bb8069180a1b9437181ef06460c842898b35028a00b427284391b660d0c2fd829b01d6014418787bb072d057e336866b0bce00b4191829e8263091419183210a5d019e0308c050c4a186c03385d30b3e05bc358825d04ea04c405280e701ca093a098c62500d215dc357852706da188c2fe815f03921b9437185fb022e068a033c5770d5e01a460286230c3617f435a825d04ea019c09881c902ea1d146aa82a9197a3b7c40986c682bf15dc03486230bfa19b42f3818302be072627283430391057e0ba815e8263019c35a82750aee018435780690c4e3014312861b0d66149c25a846b0e8a0db41228d450bf619b4370855d026200b2122c6e70dca19b434241c990e622bc42f82af02e33a24362406798ba1ad413a85770092003c03086af00d2301431286230c3617f40b881c919ba11dc25584b90e6622541a180670b460da41e941f99142225c42e883110e2254c44c41c98c36018435a857700d2301431185fd039209d435982050dca12ac44a834308821ccc088810b00ce090412280ea80cf16a41b983871b16002c3cf806710260aa43608cbc83931b9c030417188da10d466e8d6a809315dc03086af00d2189c60286250c46186c2fe804f14ce01b4456827304ee2654389816f1dda1ae415b89c5041e0aa41a18049197a023c57986bf0226204c40a86e90eb62914323817080c307e4030862500d23014311861b0bfa127425b81c9116213b61808872839322b445881738c9a1b6440f8823101e29142e18173039221d469e8870896f01cc25a84f9122512762bb80610c4a325c0fc84b714ce01a43118635093a2ba4276463580c2139e11189a4896f088c2bb81a702ea2a746f48670893b0d0c5968db3093907e603082230c4a325c602861b04ea1c6477681e680c33014312806100e607e413a82df04a2167c4a341f980c23014311861b116217f421081f9040a27146ee88ad1042208c326875b148a05c63c9817083f322c403984b50952167435c825d08423b7c4108ddc80c3188c0348c050c3617f431a842109ce16e42e989b7017e12dc1a18d2703f213f449b806089cf139c35a46358c4a0b7c13a8627180a186c4a3859f0e0209422edc8db10d620fc618821b05061d42273c25d04ea10844db80bf096e018427e88b90b8607e645c886110ea19340fc44b78d7e2fcc409875b0c9a263a1dac343165a0f9c2438e97137a0ed20f3c35303ce0d32243cddd068626ca05fcabf140a3b12034c069017e139c01c857708fe121c57484b689cf186c45684e7004514de31a885a89cf188c05f80690bfa010445888af10be193423f8bbf11d2207c411880f148a33cc0d48cbb108912de29b800a80c3217444f88a3076a086c030448788fe0fdc1c68b30817f189c05f8005090e18c401140bf980a02fc011807309cd02fe05f847f004502fe6028023096e139c60280e51c82189430d8079177e12d46bb40698c4e301405f85db004611fc39a84b709ce18c40348c770b6d23060ce892912611cd639a8c05017e11fc2788c0707ee17ac4848727054d1cd660280bf12ca008a2edcc05017e) (ReplayFast.packedGroup 6 0x974161885f0ed2212467b823910e50b0e53c87f4856712d412284bf110a225414188ab098620cc25586490b820b0c42482b30fe90b0e45586490082229402d8c431e561e6a141c245115615b42618833096a22543698457115e053c3738f190d0a0acc366884905520a0a159c245115612d425f88850da6115c15988ad14f215b42e2854d10050ade255823b0c810ace12288ab096a225425f88850da6115c2b682b3115e30e44bc88a90dda1f142a6870e856712fc44285c1048a22ac30082b304461b942c981ed10e60a7c0ff8aac856712d43698457048a0ac645582ad8a9a30720afc853063a057c42142958046211c69e884a800313f4000428f98c2061a141c21512e21652139ce031c2d097e6c2837d115108ee58c88a8841f0b7c1a6834b0276082400e420d8a420c1436d41fd88721c9a0fdc4ad0b8d07be25e87bc83b3170c51741798726396c23689930b5a006c0bc41c58c9a20aa0d4c5791c31068e2628b3683431a8c12b40c7818e23920cbc2d905cd060e28e8cc480031e740008c4283030b5c357417f86e2125a090c271024105ce1f381a282b7097c14a4153865e05ba049c269012505463698366826f1b4c6c3412b8aca107a08fc14f0cb900de2b2803681b7172c06d410785ae18c2080c47f1661039e2e18e5481bf15b40ec40cb818205fa064c90f1c4502ee2dd8650811f28e4484408b89021cba005c0bb00150196032800a809b01340054047808e002a021c043001500fe01f800a805f00bc0054007800e032203cc0070115001600280c880c30e0c43a405f980a1a7202bc9091349012607380df0b6d00c6311806900be012430d85fd0062018402b8079019604042fe861b00d20124311805f00c2015c03c8bf5090d015e030803100be188c0348049180a189430d85fd00ae041c03c808f0203215c45e88a309fa085413086f70d7d023e03c81070a16212c5ca83cf108d015e030805f0c46012430d805700f3236c42a8283011d015e02f86230c3627140308031065e01a402485fd00a6015c03c86db1042207c411875b101e2914080884d042a2d22080caa311722f2c443407980d22cb2030c031065e017c311806900923014312861b0bfa15dc17b80610202047c09b81510686014c139812b1aa62a745b881c503de38b4003836100f2015c0a980eb134a2cb4457829d0bf6191c698415388e20d0c2fe811b01be04bc17681a50bce00b4221851302a61afc46b88a11122261c4624153902e1efc2a388a680af015c46d41518c36012402f8061006204dc17b8101180a04ec71386270c4a186c2bb8d53153a0d3c5b8820d1836078c71685fa826f047c080806105ee00c402f804900d2189c60286250c46186c2fe81371aa605442fe8343115a2cb445888af0c9a34c209bc2f7026e04ac0a8c13b0dea0d3c358820d005635da09bc2a901ce04dc1a8825d0d6205441a1854b0bb5054640c8561086a156a09bc9c503ee0834015802708d604dc29d855c826f393c66d8c110bb5047e30d8101138a004417b803100be01243138c050c4a188c2fe88ad026e09e408f823b069a07dc15480e90562393c6088e2882570d0c029873710c5047e13c8d530de9040617b803100be01242e9811f025604041788dbc8203012401882f70ba6047c095806100be01a4311861b0bfa15dc5cc84bf020104ae31285771aa604aa080cdb30202393a095ca9d0ef6269208fc06105ee00c402f804900d21894311861b0bfa15dc1aa86ad0ba612245b88387001601345cc84ab097e22c43178101876a176a030c03100c2032e2e984b907262efc1aa800f16950186018805f0c4601a40248c050196189430d85fd138a041c0308e4f1dc6047c40a880d148a255474b81010daa0c2c2b98bcf03f6218a08fc1a915460a3a030c61b0c4a30140188107065e017c02480690196188c2fe8060820f12d409d8bfa80c3271403088d711b622ec1418891020e2312030c27d138a015c030885310962e54422884d020f145c34389ee80c3271445680611166222432683110626041c280811f0de223840d88a0306d5047e0fe82c31821041e18886bf077a34c440a844d0e8229145e786f080c30184443864d0c7d018632d84510c9a0ef202bc8d910ae224c2428315118d00c6311806900be0124313861b0bfa01844e2803100ae150c210884102a2041c440826b11ca04ac40a82d7148a18c441b41078c46017c2fe861b009201844e2805702a221042a1811f10e5015e0c0819700ae2e5c421808f842a09843044057915a065c132844f11ca25fc4064031938a22b40188181011e0604326805704ca20ac2274057972e21d41c18bf280632104018815100ae0e7c326811f10e221bc1c18d3d077a204c1d88f2480c3186c02f8623009201a42fe820500c20dcc4568107006300c40a8c1a111b500c642080570c9a0e7c08f8871056e0e0c69e85c3062208541308d311a320ef440985710ade1d043cf875b0dde126c0188ce6823f193408f405790ae22f444082b3114613f42e1821501ee0bfc62782fd1a32015c3278b82820f186c311804900be081445680690bfa06040b9808f909222f444088a309fa099415640618c3622b430d86230092017c60285fd040a01842bb85d316e216a40a98151011e0bdc2f28446811f17f430d862300d201840c081731092)) (q (ReplayFast.packedGroup 6 0x228444b889d0c0218fa03ec8ad1c3e01f2083c8b1115e13f44568355020d07a642480d710e5077641081d98fa6074e2e1878683532214457889514c222a20c9c60115450266138800d0b9a049c25984510e4a1e3404c8b8b00a227920c7c947109105e64078c44813712d435b8a570d9a026c204415f89ea19f20a1c4b5130102a613b84bd0152050a0a9c6ad094104fe1c985d309720f641ea843302f104c610d8608824b065c092863700e60ba425385a3071a363a092c131024a04e42d582470da104e62bd81a88263065c2538125872a39ca044c6d310a6170c04440a3814622aa030c603173a041c03081ff026213f46e3889d0602293430084cd024904c645b8ebd0f9e27aa083c10703ba0e6a083cb9d18562fcc41086010eb61f4c43d826503b102c66258c0e814b03a41514089908609942274087810e041c4554087810e029405886b704f204c412280310aee149c6ed8088820f021c052804f109202c435b827910e62d74456825d0146177c45787d91a9e1e62073c8ab1e320efa056cf191155029605280b10d6e010464e813f0d0a04e41908ce903da039c09d8347053e02b415140e7814a04fc342813919d207a432383210162021c5ae86b3115a18e429888af0a5632742dc834f055206ec07380b1014a04fc342813919d207a47578d9306420d3c16782cd010e18e44578041020e101444a4107816202944c08087020e33e4254413f8a6202c404386b716ba1b8c3738d0506820b6a09cc0b1010e02944c08c9d0a6218e435b86b30b722d74342852b115e22b418e86e50c8e217c12e80410376212415a80e7114a1e1c2818501055a1f4423d847d16ad039e3008ec10d89029604380b10d66174c5ae80a502620914018857719ba376c3428766814b21cc04380b10d6616e45ae88ab115a3c640ff80a51d7a36dc3f840a59066021c05886b30ba622145ae88af1a9e25e4204885f1a36212444a82ab17aa016c25887530e4a1f6c08d82dd0149028e30080e681131a14400802c810f028c05886b302721b9c0f980870cce1a24044802c810f02c435980870bad04e605886b3010e028c34286690bad02b60038908810f057c424818f10be02c435985b90272028c04386850cda19a429686471152013c0a980ad0cde04fc36682dd1625063e05881390146021c34281ed0dc214b40c7804f04460a7c64b8d6f08c215820c7c0a3010e1a140af81390cda19a432388a91086214c22a803682bf02c435b825d0d6616e405180870d0a19b46dc8647115201040b6815f08e61a941f38a151e65057e05886b30b72028c04386850cda36e433488a910ce17f43648de2827302c44c080a3010e1a143368db90c8e1acc60f85b902be1af416881391a36200a0afc0a3010e1a1405886b704ba260433686691152212445588ad115e255c4054087814602c4043892d0d6e2fdc3738e4308b63412053cc4f10e5021e05186e703e602c435b80a7031e021c19284c104f5021e37380a301622fdc09880871a09029e05886e7014e02c435985b917ee028c32388a910be054c056c87f0aca1aec53e40a391520a0c05880a31302013c35986b702be010412e80ac8273010409c83e6815b217c2dc85d710e6053c45782af05f2159410d8c7104721d643ae87c70ec61cf44528885106627a4144847b08fa0034056828e82bf1b940518bf7115a0a0c05889810d6e2fdc12e815305ee057c64488ae82bf31c43ae87d50bbe22aa0a9c87301b71af40a940a3814602c4359828310be22a406d85d7029e064c1228849115e08ec65640db81b6212209cc409115d036e45480a3050602c435b825d110a3a9c06d8872814702c435982830baa057c3728d790fd200b418e81d301621adc0af86e50fd235e4016831d04f607ac12e86b3050e0a0c42f88a900821b4c36686c9055217f4476813901d215841e283cd0952028c22b82f3139617ec2b187710472210a0afc0b10d66175435b825d050e0a0c42f88a904c609143718685115a057c298828310be0b643758c5b10fd0b6630588ae82bf2154305815e84c702c435985d50d6e0974141885f04c622a2143cd1b05071b9437183210d09098e42488af115a255c4554193863a0c7c01686850162117c25d409b921612a404d82dc831f30e405889810a4e1b240a786850dc615d4315867281630b6442f828305ee1b4c25a8457097e130c2558041110a229444a8833031e2124131876900b622bc0c988a90c7221cc36480b1006222aa0c9c56506fa1e8c319418f85b215342618833096a225402088a5097e221414182f70da6115c0c788af029e25e436488ad1152271c2fe877e831f217c00685c504d231c459d87590eba15c43ce873d0566061c0da81888163212468d805b055627543a587530ec21df437f8e13050e125c24c84cf09a6063c0c980b085b30a0c19083230d0a00b43718667115a04c416c8041097e12d444288a5112a22ac45785c118721b246a788490bfa22a410a8ada85b30a0c1918321005a1a143718667026212d402082d90fa2203c45688a5112a0b0e16188aa85b30a0c1918321005a1a143718667115a12fc14183210d0a1b8c09886470b1d0b0e27e8a3a856f09841348828856713f42de4283848a1b4c25a8457097e130c2558041110a229444a8833115615b414184fd056e0acc45685cf0d6a) (ReplayFast.packedGroup 6 0x128a1b4c8af115222b450b848d0ad10b660438967181a0b646744233903a34420c2c16d042a098411987710e9a185c0c243598c1607fc62641e58446092c1248cf10d96079403b80e1000a001c543430d969e206c18643118ba612e41ac426784ce2f942e183110ee507f637281fd0be50d9e194890886bb09a4129418f8b9e063a198c60106610d6e28984ef16590d661c98b4b174908c63718231086a35ca1a8c2231262325c6314071897a09dc03842f585ea0f921a5ca690bbd0d1e043811f029e0bf468287e886832a143f98468816b01a405a43359c32128a038c071194a31b416b433188a2195c4f7432d914e20943df88ad106621cc4d0888485fb0c5c0168e450dcd0bd63c888e0847b12e4064c5c51109030e03780ea817311fc01380c30172002411e80c90446052c08b84f306de1aba064c23d01720024061847f05ea032425042f585fa11fc25e8bb5047a02e4014847f14e2129c17a80170f790bf60618964847b02e423f83f71769070e11d86be8173030c05c896481970bf443940b98196242423f8117022a02e45da40cb9212030c23f823d022e0a9c48380ca8173030c15081c307de067405c801c85eb0024013847f03562ed42538a3d07d6242c0748d5305e90c964248a4910e50c763d3880f068628ec35f86c309ba136c309861101a20d742128b6c862b081403e41639872212204ac6bd0aca0c12040c3e702c622944428849106613f429082150962016c0068095092e020447d879a8627087459f4311928223bc517417f836a080206ac0d500b205fa182c8cb029e233217fc30101e7193413280f3084e1b620e2c879038a213a17ec8af065a212211bcd5903431b5c410875b0fa616c43b785b50d46221441982690c12309c0d08311010208da179c5cf0c7a1642178c84910e6035c45742e982da250a173c92905bf1a6c6ba820a85bb1b9415382d982221102166c5fb0872104a161c1e30a9d0ab616582230495093e2d485ad0d5615ec2bc863d0e3a093a147c5770062059c34a845f153617ca140c4f715461b0c26d84dd037a100c0688c7c84d7137414086da84b720b442942558f96213211ac61d11290796013867083bf0c8c33387cc836f0e1425041638a3e2292069c57704a902d62bb89b8803f010400f88b0804b007c0db88a5003e22c40438aeb101e28d200fc0b5003e085c012822f168a3b82012cc69016a12d43b1874d056a085c1308945046a01445ef8a73006622d42cc8a8f061600946dd4033896a2d72012c74d04c208d401980cf02c60584407894f0de614043a186c50bfa181c01281df04a61d6c41086df09ae1ea42b18b63115102d601180b4803f007c43940b5803e1d3440782b5042e02d40698897116a21d40f2825b17aa20d212dc89705e2173c12d88b883cb1af41a18a3481a7034c44a41b382c21c0a069c80f056a311205ac2170aca0f9c3d4401f803e1d34403401f803e19e44078a490ec60bec4d180d311ca103410b81b30e9a0ad413582350e1a1f9c30c80b509220f2205ac80f11ca007c33c82170ec60bec0d98a49081a268c069870d0fce18646dd85dd002a1ec44078a490ec60bec4d180d311ca103410b8c690f5214f42688510803f203c524876305f6268c06988e5081a36ec10b81b30e9a0ad471280330e1a1c143a38729003e09ac535401f9492034c17d88ad06622d840128773003e194c4aa80b5099e1b720eec35906b5063670182a48193243c0648b8709e105e622485150a8902e648780e901720fdc70b417580ca129205ec0090afe07b2010c57713722b8c12c885f07de01040bc88b1004221240bb8175003a02f44b241798aee26e457183f50082371463386750be904c627686d88147285c03ec8b10ba6077403080a30262008c0bc8b2d068601f44574179897e14a2098c0230146212445683e713ed028e0118061017e174c4a3406180c2077409888af109222b405188728263008c03080bf8ba600c42bb828e80c3008c0ee88af115a22c40308b9d112a13b436c881f101e0b0c45240618aee00c42e985a70b4a05dc0ba818d072200741c3832700c2325c0058a2880c301845f581dd0aee00c42e985a5031a008c00788b110be05e405f8421026217d4323843f086e3b1c1eb84bf03ad06360118a9b03c905e642f8023116206345f580bf084204c415782ad131e227c45c81790eb104c65cb8130855b0abc0ff880480c326540ee80610aee174c0188023051f169c2d287fb07220e1c0f641dd8ba625e4011828f11622e740ee428f8aee29d431187fb0b4a19ec2fc41dd915a008c5fa8b2d051e22c40ee8922851f0b44147429f90420a563e981d311590a3e4bc885f0ba6317402942878aee29d43118ae30b4a2a6c1c883870056319c0f64091891a02444094169871a015a02ec26501ee292415e821510b20174409816302d21e7c3a78717199e15bc71e428392b62e2a131c3df0fa1091e03284a2848b043c00241f3844613940d389050b6d07b62fa85f908760fe2083c02b004e14ea030c1ed0916041c0308023117501860f681071162018424585d305e2008c0eb88b3165601f2030c8ad03da122c01185c300c107b60f68205114107b62e981ed03e60bc44588205115a02b444e88710c020c0436c881f101e23944ca829483e7081444c41ed916222b405682050046)))) (q (q (q (ReplayFast.packedGroup 6 0x191c17b8ce10412081c1a48345154e174400e82110bfa2a8c2f1880d00a21df450d80ea84230bac34a404d914e07dc2ea86791162122c01188a50a2e14141088db301b22124026822516021b5c36d81f10446191c17b8167006215dc069899b0d32069410542258a0a207c41287bf10e6151c0938000809b122c6d988b10046229428b87ff07322c0436d81f112d6088c17b81670e0626941c38241009a0a82108c8b10d7a2654178420384d205b441341f789161af405141f591d60b2c11180771ccd0366453887313ea20ca05fc041017d025e23a879d101e1e9c66784950d8628ec1ba80d90e121c14379878f012d076e15c8b4c83af2084411879f0fa629140e2c76f179e0aca0cacbaf002e1c020c6cc39115a217c17c84f51066221423487c317c903ce0728146811322bc0e28089032a063442480871162075c35a85b910be0bec07941d7991209740a780ad010e22c442f82fb077d065604488af010e217c0a7850c831b07d44574089915e353c0948c39038a02240ca81d7031a21220ebc09b112906560a780ad111e22343c2888a831b22bc0448d4f031a22a40ca88a508ea258441941c5915e02244398b9310122ce40e281431302251c13a82e107ce16e42558583110a36e42d78894838b06342048895101222940c6858308ea0b920c6c14f16fe130c35b827904ba021c0a78d4f16d20632044c087116222bc0a784bf0d661adc2e981d7009e09e445681c5029e021c45880890d6e09740b6821515261f443a689f90d99075e4578157810e22c40eb815705a21eca0abc14f097e021c35986b704ba075c4c08b390b7222c40ab88d110a627ac10a8a6882af053c25f80870d6e09740eb8981167202b445881db02ae21420edc1d7097e1adc12e89810c5a0d2a0ebc087097e1adc12e814f04f630e4644818d8842039a0b9c5650df1033e40f87a710421e7c27f8497019e1372080c4230e221e5a06ec56504c616c205ac4eb12a1029e4bd8314814316ec3e887ef13121dbc09583a6813315e41b185a4811f08946654035806a029c0508099011e212204cc021008202d405089470b72174c04c40b580d222ac05088ad0c0202b401a80210d7a18ec19f88b1008222940eb8895115228ec2b38813102a1f243cf87e10bc20f6c05a82751302251c25585b91b16310c1de858d06e601442228161083637c205ac0210a26028419f88b1181a217c03488ab115a01044548567006a075c51d880d08ae3afc42440a1806a028436980a6814322c4010851306dd00d603488ab0042144c01a8275014233dc1e580b506de22c205ac5130da622a432a89eb1e6a2cb2050c03500d2008435e851301422cb44588bd1067e081405a80db01ba05cc640838d1ba2080c080417381ba036c13a80b50d720a2c160859102e6386424f85230406293c277891f00520eaa0b9c275049a168c61240dd84ea04e46c1859b1849036e11182cb193e04e473340b580d61c642cb8c9e814300d401080411302251c25c85b90133229403488ab115a02b430080a1114d00d603488ab0042144c4248035165a2294606885f056a085c37386e3063e191c17e8667115a18042b6806709aa132c38b408f8042144c606885f00d222ac45680250fa2177a01ac04100a6217c034847f116222ac2898655011e22a45488035030224241c68b7103b60104458851300d222ac23f805310be195404788a9152200d40c08909071a1adc25e8210811f15b455a85bf129501a60108513125a2cb445880db08fe026403480b50aee023c12c86af10be320402940db8a26008449680a780722cb204cc8a90132217c3698b2d0042144c035894700a502663698b2d0a26008c06e88ad1ab60632033c6010fbe204c58484cd0d7d008628980a70042019c45589af165a026442f80230d6612e40c6409980ce22ac0108513135e22c4439827d0132191c4958eb68133008443982af014e1fe453e81f70eb21a5c40785fd085d019e289802100ce2cb40ef885f043621cc15783e3114a09942b68a7d0eb21d8c14484d70471019e0538873008222c418086b3195620843e98023047a27aa01ac5791c062592010c8ad00ce008405388730a2600d4011847f01321e0c4554099806a010445880230d6612e4442847f115a229c3598ba70c960c0436c8099104900d62898b2d1bae1b9c371832305fa19ac45588a7114a1af445684f70ada0e0c2c186b30956089c44a83e702e6036c65b822b1a3200d41ee83e10625089e1028ba70682221206dc89507ce297a010c5fd014e144c45686010c1622ac45480db0aee169c2d28021165a1b8c571866b15350086010803881b7144c45588a9011e2cb437386e3064619ac17e408f811e008a053c513114e036c5968371115a029c2fe86010c1622ac454802300d6023e23f808f1349029e45688b1165a1af40118a170c9a2cb423f88ad0b7221cc1028885044e029c3fb8849013201c4419437181b622c459685130baa173c03580231152063468f40db914e21cc2898041114a13dc1b8885f01b6173c4d781c31232204a06dc873114e036c1b8c5130dce1b8c191864705fa199c33588ad115618042b68371110a174c1c1c03711510dc62dc806283bf1b9c0ef86e2831b02e423f8901140e2ca4310819f0ffa023c2fb818d1a6a1cb21b7c6e70dc6199c69b436b8d52) (ReplayFast.packedGroup 6 0x149c3db87cc80bb1414036881312e621ca023ca7903be17543e6844108ba35ca01dc02f091600ec5ae85cf19f500ee0008041114a00ec02e804710bd017611d847508dd011e01d8001005e0104245822303be29e402382dd0dca1104088814b0912241a023c00103be00bc11182d9008200ec11d8db90916381c01a88a508ea229c28286bd0dc21a2c21a804702921224357815d00ba0b9c3218b8107fa091415282a90d8a204c40687c90f3e0c3c38b877d092a22a410f87af10d9017600b82d3048a04ca023c00103be1b843458435005e088c01d8041114e011c00d805d00a2244c0e381cf0d35017624585050d7a0c3c40981c2808f00040ef86e10d1610d408b802f04460b6401d823b0082229c282848b0d7a0b7c5c0805d00a2011c18786af102616043628007055220ba02ec17b005e088c00082d9047600d4453850518c6093415482770d8a21cc40b87bf141e1832023c04109161af40288043061e001c4098a63105d00ee000802f0082229c282848b0d7a26bc33086e5022e1f3421c803b0bfa1884561861f008e352c58a835100a20c3c4d640478d5615fc2be81cf0e3a308c1a88cdc807726bc21a84390cc21b942f985f7073a15fc0df8d4505b20b7a001c4750a0a12340fd860b0b7602444098815101e3464658814d0fa629146ec821f06ee0dfc00186ef025602843ca88e10c9214641f285a0805f000402088a508ea229c35e802f007619e442483691d76021201dc02f008e000402088a508ea229c28288ad00ba22a44248ebb10e608543878b430f3600ea02ec02f000201044528475114e14144248ebb042a3024524402f808e000402088a508ea229c282848b109201e445684930b9e381c442802f00ba21ca03cc849042a011c01a80010082229423a88a70a0a01344398a49057a204c00a8717110a15b405f88aa809b229c33c80350002010445284750a0a122c35e8355110a27147258a09006215dc49687bb0f7207f43e9831d0c8e16d2023c8491066122c6d980010082229423a88a70a0a32543d2879f0eaa204c524887304c21da442f8ce9181a110410a85950a360aa42b68b8f147a22ac33082c2805f09e435a40158a0a1fac50440138b66025a000c48b00f2229c28288b1009a207c40786bf0a2e11d43d384db08061b0c0de84dd01a220943df88210fa6011c2c1800106ae00543c08381095a28241d98cfd05020ee44f840018002013441087d30f3e207c45388b10a2e11d426480130d7a122c2828495095a223c4e2864d063a16d2000c04d104a1efc410879f103e11d40238013114e141424580a70b9e19e428288b1101e1afc28b84750f4e136c20186c3037a137406885fd0b060dcc1ab8705002a0a0453b85a50e521e0429c81550af20e0438b802f095a0a140598cc50001013645388b10a2e11d426480470026122c282804d1c12310c24a805106e603340b381f119ee2cbc13c8a9f0e61033645886d70c8e361c4f18e970aee00c42d585f50ff609d415640a79c0e1252026c8b10a2e11d4282879b0f3e1df440986bf0d8606f426e80d109b6100c36d86d703c203e42148706808f004c023805b114a229c458851708ea0cbc28280a71042207c412880f0f4e1efc35f81c30d86136c26e84030bb203440de804d0e1a15943b6871704da085416340a7914e22c428b84750a0a1b6c36b8afd05ee191c42f80a70f361e7c3be881309b6137435f80d90385029e45888a70a2e2bf442f86d70c8e1b6c17b84750a0a029c06780cd0f56204c26d84dd0d7e036636183db015617f41548a32819f19340af40cd914e141445885170dae029c2ec8abb03c211d433c80cd111612b46678cf5092a23841ba87910f820f9426d85a10f5a186440b81bd0d85033655d851703c211d4245856519ea1c54703838a814f3c344fd8da2808f229c2458013008e01e601188a4808f011c458850508ea145c1e08079095a27ec3cd879d0f3e1df43dc881309ba151c35f86c301de06f4225407999ae21ba023c05b008e229202dc48b0045011e28288b1103e203c0e185d90d861afc0de88250f7e1e9c23a851709b6137420180d1008e01364458a0918f9011e28288210f3e00ee4fd88848027229c45885050916008c4528517008e38ec023804d114e07dc33c88b10916008c452851708ea0ebc282885f00b6204c406881712aa1df43df86d70db607841e084db09ba10a407c856511c21c5c395803b0166004c06681010a91016e023804d1162122c01188a50d7a3114154805b05e209dc0f2405b8916008c45288a711623114154804d0a0a070c02381f70cf2145c6d980d9044a212436d896b04460bdc22382a1033e01dc6314047809a122c0118533114e07dc2ea86791162229428b8505065e251c5a180531b66217c02d86d70db6191c17b8ce10412081c03c86bf188a17f41548695008e118c22e8349190e00b203cc51703c2122c6d984751026205c3df88a90a82159455d838b0e29011e35f81c30bfa2a7434a846308ba007401680b702320a8403c804680b7145c23a85051042207c067879f101e125c45486bf188a142402d404d914e07dc2ea86791162122c01188a50a2e11d4282804d065e029c4a38053165e12ac42f82111042207c067879f101e362c24b86bf188a102c02dcac700b60002108c4ab0a2e11d428286d70db6)) (q (ReplayFast.packedGroup 6 0x9c4de81310c8e0a3c5a94027805e000400d85cf0d6a122c00a874519ee2d7402780870ac61aa435585770af200ac01d8027008a011c1218e16808f01dc005863d01320d7c4894045805a0cac0dc82ef001618f45694027804e19dc6b984651b3e325c33880c1049e0704541403b805e006c67b848b0046229427e847510be21cc4b988130a9a1c5a015c01b0aee1aac0008087005e173c24580150e8a33dc01188a509fa013c4588045011a009c089814b10be366c439401b802a0004017804f1992006c2458023114a01742fe802b0d6601e40428445012e1a6c105801708a500ae000808711620054017804f0916008c4528cc900ba17f401d847509fa006c023857d01020164015866501321a5c1fc8e60803700ec245802f0002008c452804f002a2604255801b0afe08ec02e401b8076158c01789810956122c0008023114a13f413a808708ea226c40f86ab009e22c440880510bc617f402a801b102605ec4ef8c448077122c01780010046229427e8475009e005435e8087116200ec4a38275130212ac02e85fd047601543d5881310423114154801b15de014405083f102f61e6c12482131d761c3a00dc01b0412083c04882f714961a6a050c0770552021c45885b71d36217c09d826b06a6144c349855c81030004043802f0956122c01188a509fa11d4027801511621af45f5804700ba17f402c80990102217c52188728133006c1e14081844611d44588c970ce233c40cf89130416014434b83f10c8e1e6c4aa8130807700ec2228079805e0004043848b0046229402780151162332402e80550102208432f8130807701e404b802f0002021c2458023114a13f423a804f002a22c4664804700ba17f401d4097805e0004043848b0046229402780151162191c664813100ba015441040798796122c01188a509fa009c03c864716523b040e14079891600bc0008023114a013c00a807904ea260410384ab01221a6c2fe805c8123155423288be80f301e4042c015000200bc0278cc90916008c043810703aa229402e808100b211142ab40818002021c01780150796122c01188a509fa013c4588055102620846228131037a22a430a888506fa362c3d0878b10e60eec669820d085a1c1a02cc001005e00541e5848b0046229402784ab0d6201544098c45055222a423a88851d7616ba02ac8a509fa11d400a848b0f3e125c24a88a90a0e161430b805500b21c5c10e8c0a80f3122c01780010046229427e8475009e005404388b10d6612ac023805d0bfa1a5c0f185f480bb13f423a848b1a7a178c40987c90f3e1254454850706ee0dfc02a80590fc9011e1e5823b02a2274c6e5403b8bea34ac34d402f8002017460f802f008e122c4248023007500be15b805b114a13f423a8015008e122c03c88130f921e7c3a78085010200bc41c855313b1020627e884f108a20a42b584b101021c7a042c4750f3e1f2438b810d042a087442288290b9624fc040c16b056501e6023805d065e0054000805b00f209f445284fd08ea19e404388b11a7a31140de8081010a213c42288290c2a12c400680d50ed502160e185d9058a021410a87170e1e1c2c35388210f8a1f543af80ff07962c1c2d84085891604342a98c7d08163612040c05b114a34f462281bd0916011c27e81c30bb2005433c8f1707960b142b28571111620e42a98c7d0566102c203828280f3229427e8475002a217c68d8079146a34f4427884510520df400684b10b96361460985870e72061a03cc85f0002021c4588bfd10250176000804d810e07a44584047808e173c00086b504ba2d74261848b002a016c04388b11092221441982150192020413781b314c9011e00a805b138a005435e8001010e22c41788c1f109209842458081046d00ee45284fd115a00ec40981ae80771d3c454802f906605b430240158002021c35e848b17ee028a009c5d508ce347409e843d0189000e1ed8c9a8003000435e803b002605ba000c02f0002260400184c509561af44538041114a00ec45684750a0a122c02681a8800700bc0008981128e229c02088a5007622b424584c70ba6000a009c03b115a00bc00082d910e600ec02389c50916381c35e8001006a01044528475114e141402e801514120afc3dd87b90fa60c3c18e801280bb2214023c03b005e000416c8035114e011c056805d132a1414456807903b21eea02ec03b015a229c28281c3052a204a023c05d09160004020802f1a96011c16c8223006a229c4ca85d3006215dc4d28ac9010a034c2f9801d01320db4021800b00521492023c02f00020b6411180350082229c24580471a9619b4335802d064601744ca85d3006215dc4d280850b4a28a41b280c0810b122c6d9850509c5017600080410076229445388ad000722a475d8002808f191c01788a70a0a011c262899504ee070c35c88130b7236da023c0010082229423a848b1b66229c282802f05b2011c24b8051092a0dcc01d86bd001e017203cc48b1b660e5a02ecf150446197417e8933086e10ec1e983d10ba61ac431d82210495011e2458db3007600d445385050f3a1e7c3dc881310e622b42a38cbf1e3900ee01780010076124c2ea800f128e017411181df14f2011c19b8117192e0b4c37282dd08c61a7c33081ab0832002458683d280bb00bc01d85d5128e229c02e885e80db) (ReplayFast.packedGroup 6 0x26942f8800b054200fc02c84a10946016c6578415007a0ea4033813519d2279c0328d930a65019e00486fb03022bd404c8029033e00fc02d83a905ae128c01e8e81134a12846578415001617c402181a501361b9459c8533028e01962218119005900fe00486fb15ea02640058029030217c425584b5097200fc0a786e5167222c41ad832d026d00fe00486fb15ea002c15082a905ae26940328e171d4208a4674803e80cb12d4457806900121bec01484ab15ea026400582a105520b5c4d2819f011a0454374803f116221cc241848e807f22c44578009065e23ac50b867910920614454400b80121bec0c082d715ea00fc014819f001600740d280c1005a17c4021836b094e12d425c84150752110c024c6e50a65010e0d2819f017224040168439180e381414e88fc8053002437d802900862bd401f82a6808700a400486fb05ae1aac11189090bf60d8c25084bd0f7a2ecc052402980121bec16b84a3094e12e40b480f48013002414d802905ae0a6457a803f03022694087804301660dac25384b901e9010e004829900522bd416b89a5007e0a6c59c84e90636010c50b8d5b01ea129a021cb390cc6285a014c00905322bd414d8a070afe11fc122801903da00a459c8043013e01fa021ca0700520c6c23f88b10012091414c84e900922294239857f15ea0a6c0558931059a0f6c21880c5165a13843d3881f12d500a6004829b140e11fc14c8af50afe091400c81ed021e02cc20982cd064e26bc094807e801302840218029140e15fc0d385b7001202f40338ddb0d3a13a44908135029e19d202fc8430cfe2112004c0a1005216dc0d3857f140e22942fe890d115e0024274831b059e354c19e805f1162241456184170c8e24a42ae863f1cd5002601485b7121a17f415481a70afe002402180a105ee0b8c032807b124219ac16689af00ff00c4511407b915e01a418188b080cb00a42db890d00860b8c02481350142069c2bf8009010e0c9c1fc84131182027c0628a23040a11aa014c12900ca2bd414b857d014e0b5c02180a1114a0bdc457807f0bf617e432380b30bfa027c0148109022e0c8c458807b0262207c40784a1070a0e2423580c5010101fe0328af5014e028445282f706c60fcc490815300f722c445784ab096a12f403486db104a1efc45384f7072d019605382d70086028445282f71212015c73180650be20a9409488af014604d4043832307f210e44d78aeb115e01ec02880d680f722bc2b182d71c2e01fc456808d097a05d41b980cd00f6213a066ca5b10e501960668323064200b403282d71cc6242405380430dc610d406782a5033e17a406940d79092035607b887281a70b5c04c808d1c2e3a0400e841b01a3127c39040cf819a04a419180651212029c16b8043051a17dc1718e810132023470b40cd80ca0b5c7318909014e0c9c05180cd005a044c6bf8e8111da2e2414685f6819b07ac53f890d0bed028e053804301420bdc45780a3114a01a44538e6d09ee0c92051c4b501321c82032c2d71cc62424053804301420bdc32385ed01660a9419181131afe08fc15488b100ca053c45780a3114a229c27b8588814f0b5c05088a505ee2ce4274831b115e22c40678057019a0aa46a9833b07d21adc25a8533114e029c27b8756819f0c6c4588b39115e13a405088a515ea15f41f982970bf617e432389290cc610dc2fe80310c7e39ac25a84ba819b0c6c0508b39063213a416b890900ae398c152819f0bd217c42f680cd1c2e2d1404640cd9d02007405384350836127c6fc8532814f285c6ad84591b51010e1118af5014e0b2c73385b700863a82053c0a1114a30e445782f7014e1aa423982d70b6e0aa464b82d503e6191c49480b302120c8c45886d9103e203c3d380bf19360f6c20780c500d22bac26d40c5896a156205fc8af0bfa1b02053c22315ea281c64f84e71d42385c08980a7016602fc0cf828d18c502fe36585f70b92325a059c8ff1875029e2f886cb192e104425340a1808211fc05c8a07014e0cac05081eb0d96325c1f78c90814f100427440a188fe281c020832712ca13c41fb80990142028e25a8720814302e418b409985ae12f412340978b7e170c1824091901e2a8a042c397096620ca040caa30d82213415e887680f300544574077894207bc25340678afe33aa02eca9d033a0444071800480b70b5c0db82d70942128c1c78e8280b30b5c19a4055817203ec4848e03054e301c0d2802c809f149c1a3404b801e0c42023c6bd0112053c09f84b90726065c25040458f76204c4108a890a8a1afc3618723080e2b1a01dc0350a8d00be3ce86a11b8e125424b81dd06f215c447a402b8faa1f4c411806713c5006e00d8872804f00943ba401b810e035c4584015912a000600d802f002a000404388b10916009c76989470b72008c452802b102620543cf87d3148a22b444288330c9a0712015c48b005e009c13a80010076008c452808711623b4c00d8015128e16e46228d3d055206f4015817703ce04ec00e83fd115a2214419864d03ae06c436c82f703b607d442f403b915200040178027002a3b4c664801b00b6229427e803b009634f201dc8130f3e0e8a015c251049206546404027802a006c4e2801b0002021c45888ad05fe21ca00dc02f0916000404388b10046229423a84fd00362d7467b85cf0956))) (q (q (ReplayFast.packedGroup 6 0x641178003000a12d400e837b17bd00764528089003200144a885b9096a021c4588003003a11cc4558b5301ba27ac45485cf005622b200ec019000a25442dc808711620854001801d1b721c2c3ea8ee4803b006400289510b72085400185cf015a272437c401b80320224000801b168a225200cc0190052212404480010286225200cc01d005221240a788af0006088c16c8719059609d44c08cf7128e22c40b08e671b7208ec67885b9115216343e28c5505ee0d341518105003100a60038872803b001c4398163109209d400e86b9115e00d4001800b0b72066200ec00b142e12ac4578001001600a400e889508fe036a00ec003115e00d445889e3104a1efc00080ad045a01d400e4029897201f200ec9c50341006604e81408017000c18d865c800f002c44a8003000e160c1978001115e053c61c898a8017001c2c1832f0006002c0a788af0476006401a88a71a3e22c42df80c7008222946ad884908f2024444280750f72021200cc007065e000c0438d1f1161002e00180ad000e160c197800b1bc630e4078400b800602b44568037000f22a400c800b1162001c6ad85cf16ba12ac25e814f115e0cbc043802114f2010400188ab08f20e5c2b687bb0fa608c432380c90b61006600588b1010e01044528003015a006445788ab114e22b430080910fa2074a00ccd4f1151001e00588b1002e22544548001115e30e40208087000622b405688a5065e001c2e98b5513b5005e0a780788017000c0058301115e053c6ee88210fa628da005c3010016056c424400b80160054001823b00e2012c442832f0602006441087d300061b4c2e28b530039002e19783010032207c40788e5002e002c41087d3003b000c3c3401780021b4c00180ad1572340c69c8033002e088c03887b50122229423f80b90d5e2a44046857904e5006600086d3000630ac36c8e4703e2340c01980348017000444a881f101e1b0415488e5109208f4005401780e604e4179400b9152081404589c500b215ec047807305e500260e68192800f170c0048475000e2262004c5c304aa001c27a800900be19fc10a8c1d111900262e181ff04ca1fc43f7873b0e9e1f4c0c485b10bbe16d476586a310a20edc15d802e800f371c43880631105001600a8088800704a44578001112a04a400288af00d2001c23f88a500120b5c0ce8a9d01560aa402e84730016191c37388b10dae207c40787a7017e000c27040058012001c16b819d08fe2a740718005020a01740be4007940e001c00c800b018223fc594805715e1001e00c8af50afa0a7400385f906c62ec400c8af5053a15f400385f906c6088c03b400795ea088c00c8007094e128407081ee800f17f41c48385071a005c4768ac3003a072c5be8af5044622bc00c8293140e002c3238009096a12f40348a2d069e001c05c84411bfd001e45788a5000e044404086e70335005e0058019002e02dc59481290c890066005800900622bd411180190bce0a8c0e8890d00520e241c6801d05da19140748683035a128a014c4a7094203a40f740198012002c0188af5003200b4253838900520072016ca070012002c018803f00322bd411180510f7a00b401e403f808623e201ecaf50446212409488af08f22d1406a402d95ea088c043809b168a016a00cc009001600c42be8a07003200fc074806f01ca0a8c02a86cf043206942f78049070a0e3424f803d05b600b46bb850f12a10126004800b00622bd41b384a1087e12e41d5403f8012002c018803f06c6129a01fc009001600c457a857d0bf20a4401f88ff01d6042c373403f8012002c018857d094612d42558a070bf2010c4528af50522191c4588b2d0d9e03ac457811b0dae00fc412403d807a14cc08c8b29142d00f63308b7c806324245088e6280531aac48483631cb9002e014800b053a242435580090df6010c0d2819f05ae00c42f988df07da0fcc00e802d094212d425e82190dca14cc08c80e5094d00c6005890900ca0d8401481a5006200b401e829d0d56002437d804305ae129c25084b5097a086407980490231019601481a5006200b42f585fd007a002c14e82911212088c00486fb0086067c1948389003a04a44578065025a030a032c8a50e4212ac25a849f00d203ac08d8081102e00fe3df8983114d00c6018800b1212002437d82d7007e0d84253403f806200a42f5803d0016242411186ab00121bec02182d716a20ca41c28389007e1af421580670dca0192033c4b51aca1c82032c8b1114a17f429984430102111434688170d661efc2558cfd114d00fe4578089029e1b942998e2e806304a401485eb007a002c48482230d56002437d82d7007e2b7458886e90062285a01fc0510d562c5c037803f087a1ba402dc0cb116100fe0688328807b00a4005829d1212088c35580090df6010c0d2819f05ae33a401e8533007e12f410c805b00a2127c3de80e5023200b41f985f306ce0e8401883cb109222a475d82e880b7002437d82d7094e002437d82d70052067c021800b12120a44111803d007e12ac6748533167222bc034829d034a0e2456e836306c2237c00e80eb025e00b422186910d1a120c67088a6807f12842518b3907122b7446f801d18ca1a3c359403d967212d44a88b450942128c3de8add11be1a3c632400b80121bec0148043034a067c16b8af50302) (ReplayFast.packedGroup 6 0x225400488b1001f002c1d7800680131b4c007853d0011003e45388490002000c42f8089004a1d6404388b1000a22545a2855e8003000404488a7001e2124001885f042e3aec00584ad114a13d423a825e801f0004457800f029e0224452847500062da468d825b023e0bdc1308001115e053c00180e6801f0004044800880172214002800b001e00464cc8078801f002c0078011000a068c42480870da6115c44a8041114a20cc45488a7046a080a008c005001e0104369800b0006174c4a384571a360054457803f029e23c4456400f80160014001885f001e174c62e807d19ee014a007c00b000a004400781a302ae3aec0118b2d07ce22c4001826d10bd004601183e711620014001885f029e004c4578b2d00022aa4136400f915e00042c5400b910a12e40028d5b0006217c5a289810d6e0814359825d0b7221244568833115205b45708093115e28fc5ff4005800a000c45681450006217c00288ad0d9a0aa46194009800636f2002c14f0062005c6ad8009097a001400e801b10e500260a788af003a010445284f7000a000c73c8b5d0d6e097400c823b02e1001600482770016053c55288af000a0052005c009001609dc017400b800a008c1f388ad005a000c15840058012001400880a880130074004800b115e003c02088a509ee001c01d400f8062002e016800b1012229400e88b10a2e009a004c0210012053c0258023009100260078021005a0024023800b00c100265f5801d000a000c4578037008222940e48029001221ea01bc20500c1008601c88a5004211d40168db90006217c10d870b0faa000401b88ae8073001401c880900790086001885f043600b401082f915023a7443d8d5b0b7e02b474f8cdf00aa17fc3e8847b08fa1d8c3ee8ca1125e037c26c827f060d00865f5800310be086c264802d04a61d743ea8037007a008201bcdb90d7a053c05680970b6100b601b889517d600dc0118043005a012401f800310be229400e8475009a12bc41c83fb0aca2cea026c03700462fac021802d009200fc2ec802300921af404b88a508ea053c001885f04360074028804d0a26183c6eb82f700aa015c133804e80af05cc41c405582e621e2026c475003a13d4001885f043601343d587bb09b613742a28547115a05e41ff80af00aa15943858d850faa0ddc05d82f480ab062c43c40518006217c10d88a5003a22c421085170db601344104043808600b401b802316d20122021c037004622940218475003a13d401689e10006217c10d805110de273c43c4051805a00dc01188a5008601240a7818d0039013e04a8238809b1d6c38b85651e11010e01b802d003a008c024814f0006217c00288711062227c4418e9d126e010c2348b910f7501264578021000224da021cc89068500fe00185d3050d00ee00280010006217c4388973102e1efc00e8831024e36cc01d4037806e322401ec0031ab605ba01bcc89000e00c64578005006a009e458800317d6009c5028b00805b09dc432802c805f2f6c6af402d991201e2015cebb04d900a6457801d09ee2fac002800310be07240588972804322bc00080050006217c74e81f8803b0014453401b80820014001885f1092221441980c9055612cc093801b115a15440ff83390ef21bf4364401b80820014001885f029e22bc23c802117550016002800310be022404388b1096a006c01986b30d6e2fdc2dc825d003a09dc21080270eb21d6c3e3880f0eee208457e89770a2601ac45288a90a423a3c2b28873110a20cc4f482af0241009e0018ea6803b0134044401b803622b4001885f011221cc04388b1004e212200dc00310be022443982af010e22c417d801b00e222b441981ff04e20ccc3268b66803721cc4568beb0006217c044808711620bec15783591151002e001804e800f021c00180070016006c5a28035106622bc134814f023e0bdc073401b8016001c043800310be21cc01a82f904ca22bc0a780e68017001c28980870006217c49689af115a21cc01a8b4116ca22ba003c00310be001c005801910e622b45a08b65028900660438003135e1984036400b800e1764001885f00822294043832f16722d144578833110a11e445380c904d2003400e800b0cf219845d686e503760bdc20e8c710eb21d74012873d0faa21240c4818719ee06d475d820117d216c2005c00d114e12cc4568b7b08a21eec3dc873b0f12203c048818717160da42fe816106e62ea2003c0870006001c457814f015a047c1a382f719ba0efc5a28999056d001e04388a70082229427b800310be22ac44280c90ada001c4248075106609a411984b3001a21cc00c88ad19ee08ec00d801d0016064432c8d951279007610d811d01060c2405782570eb6040a005c7110e2a1d24005401b81be0b243c687e280331924198400b90e6000c42f821b115a2f9c67b873911521f1c27d868102ca2dda003c56d0006217c10d802504c21ce43ac87d119ce094c53d8ea71a8624f42ef80fd168a0e9438888330e9200345f340038006001c00c8215003600a400e88af000200d40058679005622544558d5b168a03241308885106612cc0068a651162303467486470882372407687d70fb21e3439f875f059206240c3815902fd00ae00d88a68017006c00e88af006a00a400180ad001622c414f89e2803b0b44014401b8036)) (q (ReplayFast.packedGroup 4 0x217c45688a70c9a11442598012800f002c1d78011000e22c200bc011024a000200ac005128e0002009c6d7061a208441188250f1229143df82c9179e2f12004c009001f004400583af000201d44194009801e00240208001000a33dc00188b110be0c2c1348ebb1675003e008800b075e000403a88330d4a002402080111162000c42f830b000a00040a1814f115e00d41ae875b1b8500260028001130212ac4a385b90022050c0a788af006a33dc117800b065e000c42f88a5001e22c400986a11152229c23c8009174d004e00280110002003c4588143029e22bc01a8cf7000600ac42f400f801e004600280110001002652a80450f921f4c4f487af1b620024406881712aa1efc36d812316990026001885f17de39c437886db11c220943df818280030014001885f0002010401188b10012004c0198c69031d004e0098001004601040018de480270004011847f00160ebc00184a312b21282004c00900260004011800b075e001405a8b45096a14fa009c001101222bc01a88490082202445788b10006217c00f881f1d2d002600080090046002c1d780b50bae2542004c0010082002440488af1162000c42f884d006a007c40f89e28013000440488af008222c4001885f0012278c424801f103d00260008809115e14f401a40018002) (ReplayFast.packedGroup 1 0x2400280010022050c00583af002a175c00b88af006a002400583af002a175c00b8005000200440a18007115e003c00685c50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1833887 : (runProg 6 (evenMask 217) (s1833887,get4 s1833887 0) p1833887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h58 h60 h61 h64 h84 h91 h107 h110 h115 h122 h123 h125 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u20 := (R (R (R Z4038 u43 43) u84 84) u107 107)
  have u27 := (R (R (R Z4067 u43 43) u91 91) u107 107)
  have u51 := (R (R (R Z4126 u43 43) u107 107) u115 115)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u19 := (R u51 (R u27 (R u20 Z907 20) 27) 51)
  have u59 := (R u57 (R u51 (R u27 Z3014 27) 51) 57)
  have good : Claims4 f s1833887 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1187 u8 8),(R u6 Z1912 6),Z2755⟩,⟨⟨(R u27 Z477 27),Z4101,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1431,(R u121 Z2098 121),(R Z2885 u64 64)⟩,⟨(R u7 Z706 7),(R u27 Z1541 27),Z2337,Z3339⟩,⟨(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115),(R Z1716 u2 2),(R Z2537 u115 115),Z3641⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),(R u7 Z1967 7),Z2783⟩,⟨⟨Z574,Z4121,Z574,Z574⟩,(R Z1477 u125 125),(R (R Z2164 u110 110) u122 122),(R u57 Z2926 57)⟩,⟨Z751,Z1575,Z2398,Z3432⟩,⟨Z1041,Z1746,Z2583,Z3712⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4049,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1306,(R u71 Z2004 71),Z2803⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,Z1497,Z2267,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z787 u72 72),Z1619,Z2439,Z3519⟩,⟨(R u70 Z1089 70),Z1828,(R u51 Z2653 51),Z3763⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4081,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u27 (R u20 Z1377 20) 27),Z2048,Z2834⟩,⟨(R u70 Z664 70),Z1520,(R Z2302 u61 61),Z3257⟩,⟨Z845,(R u65 Z1670 65),(R (R Z2487 u110 110) u128 128),Z3589⟩,⟨(R u7 Z1130 7),Z1869,(R Z2721 u61 61),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1204,(R u6 Z1923 6),Z2762⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4105,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1451 u61 61),(R Z2112 u107 107),Z2891⟩,⟨(R u71 Z720 71),(R u27 Z1546 27),Z2343,Z3375⟩,⟨(R u20 (R Z976 u19 19) 20),Z1724,Z2560,Z3654⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4016,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),(R u7 Z1974 7),Z2787⟩,⟨⟨Z579,(R (R Z4125 u43 43) u107 107),Z579,Z579⟩,Z1481,(R (R Z2169 u110 110) u122 122),(R u121 Z2942 121)⟩,⟨(R Z760 u8 8),(R Z1583 u91 91),Z2412,Z3441⟩,⟨(R Z1051 u69 69),(R (R (R Z1796 u67 67) u107 107) u115 115),(R Z2591 u122 122),Z3735⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4053 u43 43) u107 107),(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1317 u122 122),Z2019,(R u51 Z2807 51)⟩,⟨⟨(R Z628 u69 69),Z4148,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1505,Z2276,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z792,Z1630,(R Z2459 u64 64),Z3545⟩,⟨(R u70 Z1097 70),Z1841,(R u20 Z2660 20),Z3778⟩⟩,⟨⟨⟨Z454,Z4086,Z454,Z454⟩,(R u27 (R u20 Z1383 20) 27),(R Z2059 u72 72),Z2841⟩,⟨(R u70 Z676 70),Z1526,Z2320,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u20 Z856 20),(R u65 Z1681 65),(R u57 Z2496 57),Z3598⟩,⟨(R u71 Z1146 71),Z1881,Z2733,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3875,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R (R Z1215 u72 72) u84 84),(R u70 Z1938 70),Z2767⟩,⟨⟨Z527,Z4111,Z527,Z527⟩,Z1459,Z2124,Z2901⟩,⟨(R u71 Z727 71),(R u27 Z1552 27),Z2351,Z3382⟩,⟨Z1019,Z1731,(R Z2566 u58 58),Z3663⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4021,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1275,(R u71 Z1988 71),Z2792⟩,⟨⟨Z599,(R (R Z4131 u43 43) u107 107),Z599,Z599⟩,Z1486,Z2238,(R u124 Z3098 124)⟩,⟨Z769,Z1589,Z2424,Z3463⟩,⟨(R u6 Z1063 6),Z1800,(R (R u51 (R Z2616 u19 19) 51) u59 59),Z3749⟩⟩,⟨⟨⟨Z421,Z4058,Z421,Z421⟩,(R Z1321 u122 122),Z2028,(R u51 Z2813 51)⟩,⟨⟨(R u6 Z641 6),Z4158,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1511,Z2283,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u65 Z824 65),(R Z1638 u128 128),Z2468,Z3568⟩,⟨(R u70 Z1103 70),Z1847,Z2685,Z3786⟩⟩,⟨⟨⟨Z463,Z4091,Z463,Z463⟩,(R u20 Z1392 20),(R Z2063 u72 72),(R Z2854 u115 115)⟩,⟨(R u7 Z691 7),Z1531,(R (R Z2327 u110 110) u125 125),Z3320⟩,⟨Z876,Z1687,(R u57 (R u51 Z2503 51) 57),Z3613⟩,⟨(R u71 Z1155 71),Z1889,Z2745,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3879,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1225 57),(R u70 Z1950 70),Z2776⟩,⟨⟨Z553,Z4115,Z553,Z553⟩,Z1466,(R Z2141 u58 58),Z2908⟩,⟨Z735,Z1563,Z2386,Z3390⟩,⟨Z1034,(R Z1742 u66 66),Z2573,Z3690⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4025,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1294 u58 58),(R u71 Z1999 71),Z2797⟩,⟨⟨Z610,Z4136,Z610,Z610⟩,Z1491,(R u124 Z2263 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z778,(R Z1613 u64 64),(R Z2433 u107 107),Z3509⟩,⟨(R u6 Z1073 6),Z1811,Z2647,Z3759⟩⟩,⟨⟨⟨Z434,Z4077,Z434,Z434⟩,(R (R u27 (R Z1347 u19 19) 27) u59 59),Z2040,(R u51 Z2819 51)⟩,⟨⟨(R u6 Z650 6),Z4164,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1516,Z2294,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z832 65),(R u1 Z1649 1),(R Z2483 u110 110),Z3574⟩,⟨(R u7 Z1118 7),Z1851,Z2700,Z3792⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4095,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u124 Z1420 124),(R u57 Z2074 57),Z2859⟩,⟨(R u7 Z700 7),(R u27 Z1535 27),Z2333,Z3331⟩,⟨(R (R Z892 u66 66) u84 84),Z1704,(R u121 Z2522 121),Z3617⟩,⟨(R u20 Z1168 20),(R Z1900 u69 69),(R Z2751 u125 125),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3841,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1191,(R u6 Z1915 6),Z2756⟩,⟨⟨(R u27 Z480 27),Z4102,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1433,(R u121 Z2100 121),Z2886⟩,⟨Z709,Z1543,Z2339,Z3341⟩,⟨(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115),Z1720,Z2541,Z3645⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3884,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1249 121),(R u7 Z1968 7),Z2784⟩,⟨⟨Z575,Z4122,Z575,Z575⟩,(R Z1478 u125 125),(R (R Z2166 u110 110) u122 122),(R u57 Z2927 57)⟩,⟨Z752,Z1576,(R Z2404 u43 43),Z3434⟩,⟨Z1043,(R u51 Z1749 51),Z2586,Z3713⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4050,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1307,Z2005,Z2804⟩,⟨⟨Z622,Z4143,Z622,Z622⟩,Z1499,(R u124 Z2268 124),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z789 u72 72),Z1621,Z2442,Z3521⟩,⟨(R u70 Z1091 70),Z1836,(R u51 (R u20 Z2654 20) 51),Z3764⟩⟩,⟨⟨⟨Z450,Z4082,Z450,Z450⟩,(R u27 Z1378 27),Z2049,Z2835⟩,⟨(R u70 Z667 70),Z1522,Z2313,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u20 Z847 20),(R u65 Z1673 65),Z2488,Z3591⟩,⟨(R u71 Z1139 71),(R Z1874 u5 5),(R Z2722 u61 61),Z3808⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3868,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1210 u72 72) u84 84),(R u6 Z1924 6),Z2764⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z4106,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R Z1453 u61 61),Z2117,Z2892⟩,⟨(R u71 Z721 71),(R u27 Z1547 27),Z2345,Z3376⟩,⟨(R u20 Z977 20),Z1725,(R Z2562 u58 58),Z3656⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),(R u7 Z1976 7),Z2788⟩,⟨⟨Z580,(R (R Z4127 u43 43) u107 107),Z580,Z580⟩,Z1482,Z2223,(R u121 Z2943 121)⟩,⟨(R Z761 u8 8),(R Z1585 u91 91),Z2416,Z3443⟩,⟨(R Z1053 u69 69),(R (R (R Z1797 u67 67) u107 107) u115 115),(R Z2592 u122 122),Z3737⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4054,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1318 u122 122),Z2022,Z2808⟩,⟨⟨Z633,Z4149,Z633,Z633⟩,Z1508,Z2277,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u1 Z798 1),(R Z1635 u128 128),(R Z2460 u64 64),Z3563⟩,⟨(R u70 Z1099 70),Z1842,(R u20 Z2663 20),Z3780⟩⟩,⟨⟨⟨Z457,Z4088,Z457,Z457⟩,(R u20 Z1386 20),(R Z2060 u72 72),Z2846⟩,⟨(R Z682 u110 110),Z1528,(R (R Z2323 u110 110) u125 125),Z3317⟩,⟨(R u20 Z858 20),(R u65 Z1682 65),(R u57 Z2497 57),Z3602⟩,⟨(R u71 Z1150 71),Z1883,Z2736,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3876,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1216,(R u70 Z1941 70),Z2768⟩,⟨⟨Z529,Z4112,Z529,Z529⟩,Z1460,Z2126,Z2904⟩,⟨(R u71 Z729 71),(R u27 Z1553 27),Z2382,Z3384⟩,⟨Z1022,Z1733,(R Z2567 u58 58),Z3665⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4022 u43 43) u107 107),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1291 u58 58),(R u71 Z1991 71),Z2793⟩,⟨⟨(R Z601 u5 5),Z4132,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1487,Z2241,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z772,(R Z1609 u64 64),(R Z2429 u107 107),Z3470⟩,⟨(R u6 Z1067 6),Z1801,(R (R u51 (R Z2618 u19 19) 51) u59 59),Z3756⟩⟩,⟨⟨⟨Z424,Z4059,Z424,Z424⟩,(R (R u27 (R Z1344 u19 19) 27) u59 59),(R Z2033 u8 8),Z2815⟩,⟨⟨(R u6 Z642 6),Z4160,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1512,Z2285,Z3211⟩,⟨(R u65 Z826 65),(R Z1639 u128 128),Z2470,Z3569⟩,⟨Z1105,Z1848,(R u124 Z2687 124),Z3787⟩⟩,⟨⟨⟨Z466,(R (R Z4092 u43 43) u107 107),Z466,Z466⟩,Z1413,Z2064,(R Z2855 u115 115)⟩,⟨(R u7 Z694 7),Z1532,(R Z2328 u125 125),Z3321⟩,⟨Z878,Z1693,(R u57 Z2505 57),Z3614⟩,⟨(R u71 Z1156 71),Z1890,(R Z2747 u125 125),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3880,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u27 Z1229 27) 57),(R Z1952 u110 110),Z2780⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,Z1468,(R Z2142 u58 58),(R Z2909 u128 128)⟩,⟨Z739,Z1564,Z2390,Z3415⟩,⟨Z1035,(R Z1743 u66 66),Z2577,Z3707⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4027,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1298,(R u71 Z2000 71),Z2800⟩,⟨⟨Z612,Z4138,Z612,Z612⟩,Z1492,Z2264,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z781,Z1614,(R Z2434 u107 107),Z3510⟩,⟨(R u6 Z1074 6),Z1820,(R u51 Z2648 51),Z3760⟩⟩,⟨⟨⟨Z437,Z4078,Z437,Z437⟩,(R (R u27 (R Z1348 u19 19) 27) u59 59),Z2042,Z2821⟩,⟨⟨(R u6 Z651 6),Z4167,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1517,(R Z2297 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z835 65),(R u1 Z1650 1),(R (R Z2484 u110 110) u128 128),Z3575⟩,⟨(R u7 Z1120 7),Z1852,Z2706,Z3801⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4097,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1422 u84 84) u91 91),(R u57 Z2081 57),(R Z2880 u64 64)⟩,⟨(R u7 Z701 7),Z1538,Z2334,Z3333⟩,⟨(R (R Z894 u66 66) u84 84),Z1705,(R u121 Z2523 121),Z3619⟩,⟨(R u20 Z1170 20),(R Z1901 u69 69),(R Z2752 u125 125),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1193,(R u6 Z1920 6),Z2758⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z4103 u43 43) u107 107),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1434,(R u121 Z2107 121),Z2888⟩,⟨(R u71 Z714 71),Z1544,Z2341,Z3372⟩,⟨(R u20 (R Z973 u19 19) 20),Z1721,Z2547,Z3651⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3885,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1251 121),(R u7 Z1971 7),Z2785⟩,⟨⟨Z577,(R (R Z4123 u43 43) u107 107),Z577,Z577⟩,(R Z1479 u125 125),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨Z755,(R Z1581 u91 91),Z2410,Z3437⟩,⟨Z1045,(R u51 Z1752 51),(R Z2588 u122 122),Z3715⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4051,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1309,Z2011,Z2805⟩,⟨⟨Z625,Z4145,Z625,Z625⟩,Z1500,(R u124 Z2269 124),(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z790 u72 72),Z1624,(R Z2456 u64 64),Z3522⟩,⟨(R u70 Z1093 70),Z1837,(R u51 (R u20 Z2657 20) 51),Z3775⟩⟩,⟨⟨⟨Z451,Z4083,Z451,Z451⟩,(R u27 (R u20 Z1380 20) 27),Z2051,Z2836⟩,⟨(R u70 Z670 70),Z1523,Z2315,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u20 Z849 20),(R u65 Z1675 65),(R u57 (R u51 Z2490 51) 57),Z3593⟩,⟨(R u71 Z1142 71),(R Z1875 u5 5),Z2729,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3873,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1212 u72 72) u84 84),(R u6 Z1925 6),Z2765⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z4108,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,Z1456,Z2119,Z2897⟩,⟨(R u71 Z723 71),Z1549,Z2346,Z3378⟩,⟨Z1004,Z1727,(R Z2563 u58 58),Z3658⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4019,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1263 u91 91),(R u7 Z1977 7),Z2790⟩,⟨⟨Z590,(R (R Z4128 u43 43) u107 107),Z590,Z590⟩,Z1483,Z2234,(R u121 Z2944 121)⟩,⟨Z766,(R Z1586 u91 91),Z2418,Z3445⟩,⟨(R Z1054 u69 69),(R (R (R Z1798 u67 67) u107 107) u115 115),(R Z2593 u122 122),Z3739⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4055,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1319 u122 122),Z2023,(R u51 Z2811 51)⟩,⟨⟨(R u6 Z635 6),Z4151,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1509,Z2278,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨(R u1 Z800 1),(R Z1636 u128 128),(R Z2461 u64 64),Z3564⟩,⟨(R u70 Z1100 70),Z1844,(R u20 Z2666 20),Z3783⟩⟩,⟨⟨⟨Z459,Z4089,Z459,Z459⟩,Z1387,(R Z2061 u72 72),Z2847⟩,⟨Z686,Z1529,(R (R Z2325 u110 110) u125 125),Z3318⟩,⟨(R u20 Z860 20),(R u65 Z1684 65),(R u57 (R u51 Z2499 51) 57),Z3603⟩,⟨(R u71 Z1152 71),Z1884,Z2739,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3877,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1944 70),Z2770⟩,⟨⟨Z551,(R (R Z4113 u43 43) u107 107),Z551,Z551⟩,Z1462,(R Z2138 u58 58),(R Z2906 u128 128)⟩,⟨(R u71 Z730 71),Z1558,Z2384,Z3385⟩,⟨(R Z1027 u5 5),Z1736,Z2570,Z3670⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4023,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1292 u58 58),(R u71 Z1993 71),Z2794⟩,⟨⟨(R Z602 u5 5),Z4133,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1488,(R u124 Z2261 124),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z775,(R Z1610 u64 64),(R Z2430 u107 107),Z3472⟩,⟨(R u6 Z1069 6),Z1803,(R (R u51 (R Z2619 u19 19) 51) u59 59),Z3757⟩⟩,⟨⟨⟨Z425,Z4061,Z425,Z425⟩,(R (R u27 Z1345 27) u59 59),(R Z2034 u8 8),(R u51 Z2817 51)⟩,⟨⟨(R u6 Z647 6),Z4161,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1513,Z2287,Z3231⟩,⟨(R u65 Z828 65),(R u1 Z1644 1),Z2479,Z3570⟩,⟨Z1110,Z1849,(R u124 Z2690 124),Z3789⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4093,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u124 Z1414 124),(R u57 Z2070 57),(R Z2857 u115 115)⟩,⟨(R u7 Z695 7),Z1533,Z2330,Z3327⟩,⟨Z880,Z1695,(R u57 Z2506 57),Z3615⟩,⟨Z1158,Z1892,(R Z2748 u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3881,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 (R u27 Z1231 27) 57),Z1958,Z2781⟩,⟨⟨Z566,Z4118,Z566,Z566⟩,Z1471,(R Z2143 u58 58),(R Z2910 u128 128)⟩,⟨Z746,Z1569,Z2392,Z3417⟩,⟨Z1037,(R Z1744 u66 66),Z2579,Z3708⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4028,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1301,(R u71 Z2002 71),Z2801⟩,⟨⟨Z613,Z4139,Z613,Z613⟩,Z1494,(R u124 Z2265 124),Z3158⟩,⟨Z784,Z1616,Z2435,Z3512⟩,⟨(R u6 Z1077 6),Z1824,(R u51 Z2650 51),Z3761⟩⟩,⟨⟨⟨Z440,Z4079,Z440,Z440⟩,Z1375,Z2043,(R u51 Z2823 51)⟩,⟨(R u6 Z653 6),Z1518,(R Z2299 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u65 Z837 65),(R u1 Z1653 1),(R (R Z2485 u110 110) u128 128),Z3577⟩,⟨(R u7 Z1124 7),Z1860,Z2707,Z3803⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4098,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1428,(R u57 Z2083 57),(R Z2881 u64 64)⟩,⟨(R u7 Z703 7),(R u27 Z1539 27),Z2335,Z3335⟩,⟨(R (R Z895 u66 66) u84 84),Z1707,(R u121 Z2531 121),Z3620⟩,⟨(R u20 Z1176 20),Z1905,Z2753,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,(R u6 Z1921 6),Z2761⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,(R Z1450 u61 61),(R u121 Z2109 121),Z2889⟩,⟨(R u71 Z717 71),(R u27 Z1545 27),Z2342,Z3373⟩,⟨(R u20 (R Z975 u19 19) 20),Z1722,Z2548,Z3653⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3886,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1252 121),(R u7 Z1973 7),Z2786⟩,⟨⟨Z578,(R (R Z4124 u43 43) u107 107),Z578,Z578⟩,(R Z1480 u125 125),(R (R Z2168 u110 110) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z758,(R Z1582 u91 91),Z2411,Z3439⟩,⟨Z1048,(R (R Z1768 u3 3) u43 43),(R Z2589 u122 122),Z3733⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4052,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1312,Z2016,Z2806⟩,⟨⟨(R Z627 u69 69),Z4146,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1502,(R Z2271 u107 107),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z791 u72 72),Z1625,(R Z2458 u64 64),Z3524⟩,⟨(R u70 Z1095 70),Z1839,Z2659,Z3776⟩⟩,⟨⟨⟨Z453,Z4085,Z453,Z453⟩,(R u27 Z1381 27),Z2054,Z2840⟩,⟨(R u70 Z673 70),Z1525,Z2317,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z854,(R u65 Z1676 65),(R u57 Z2493 57),Z3596⟩,⟨(R u71 Z1144 71),Z1880,Z2730,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3874,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R (R Z1214 u72 72) u84 84),(R u70 Z1935 70),Z2766⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z4109,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,Z1457,Z2121,Z2898⟩,⟨(R u71 Z726 71),Z1550,Z2348,Z3380⟩,⟨Z1013,Z1730,(R Z2565 u58 58),Z3661⟩⟩,⟨⟨⟨Z368,Z4020,Z368,Z368⟩,Z1269,(R u7 Z1978 7),Z2791⟩,⟨⟨Z596,(R (R Z4130 u43 43) u107 107),Z596,Z596⟩,Z1485,Z2236,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z768,Z1587,Z2422,Z3446⟩,⟨(R Z1055 u69 69),Z1799,(R (R u51 Z2615 51) u59 59),Z3746⟩⟩,⟨⟨⟨Z417,Z4056,Z417,Z417⟩,(R Z1320 u122 122),Z2025,(R u51 Z2812 51)⟩,⟨⟨(R u6 Z638 6),Z4152,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1510,Z2280,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u65 Z821 65),(R Z1637 u128 128),Z2466,Z3566⟩,⟨(R u70 Z1102 70),Z1846,(R u124 Z2684 124),Z3784⟩⟩,⟨⟨⟨Z460,Z4090,Z460,Z460⟩,(R u20 Z1389 20),(R Z2062 u72 72),(R Z2853 u115 115)⟩,⟨(R u7 Z688 7),Z1530,(R (R Z2326 u110 110) u125 125),Z3319⟩,⟨Z863,(R u65 Z1685 65),(R u57 (R u51 Z2502 51) 57),Z3610⟩,⟨(R u71 Z1153 71),Z1886,Z2742,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3878,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1223 57),(R u70 Z1947 70),Z2771⟩,⟨⟨Z552,Z4114,Z552,Z552⟩,Z1465,(R Z2140 u58 58),(R Z2907 u128 128)⟩,⟨(R u71 Z732 71),Z1562,Z2385,Z3386⟩,⟨Z1032,(R Z1741 u66 66),Z2571,Z3689⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4024,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1293 u58 58),(R u71 Z1994 71),Z2796⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,Z1490,Z2262,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z777,(R Z1612 u64 64),(R Z2431 u107 107),Z3508⟩,⟨(R u6 Z1071 6),Z1808,(R (R u51 (R Z2620 u19 19) 51) u59 59),Z3758⟩⟩,⟨⟨⟨Z431,Z4062,Z431,Z431⟩,(R (R u27 (R Z1346 u19 19) 27) u59 59),Z2039,(R u51 Z2818 51)⟩,⟨⟨(R u6 Z648 6),Z4163,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1514,Z2289,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z830 65),(R u1 Z1647 1),(R (R Z2482 u110 110) u128 128),Z3572⟩,⟨(R u7 Z1113 7),Z1850,(R (R Z2696 u84 84) u115 115),Z3791⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4094,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u124 Z1417 124),(R u57 Z2072 57),(R Z2858 u115 115)⟩,⟨(R u7 Z697 7),Z1534,Z2332,Z3328⟩,⟨Z889,Z1701,(R u121 Z2519 121),Z3616⟩,⟨Z1163,Z1895,(R Z2750 u125 125),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3882,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1965 7),Z2782⟩,⟨⟨Z569,Z4119,Z569,Z569⟩,(R Z1476 u125 125),Z2158,(R Z2911 u128 128)⟩,⟨Z749,Z1570,Z2396,Z3425⟩,⟨Z1039,(R Z1745 u66 66),Z2580,Z3710⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4030,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1303,(R u71 Z2003 71),Z2802⟩,⟨⟨Z616,Z4140,Z616,Z616⟩,Z1496,(R u124 Z2266 124),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z786 u72 72),Z1618,Z2437,Z3515⟩,⟨(R u70 Z1086 70),Z1825,(R u51 (R u20 Z2651 20) 51),Z3762⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4080 u43 43) u107 107),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u27 Z1376 27),Z2045,(R u51 Z2824 51)⟩,⟨(R u70 Z661 70),Z1519,(R Z2301 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨Z840,(R u1 Z1655 1),(R Z2486 u128 128),Z3579⟩,⟨(R u7 Z1126 7),Z1866,Z2713,Z3805⟩⟩,⟨⟨⟨Z474,Z4100,Z474,Z474⟩,Z1430,(R u121 Z2096 121),(R Z2884 u64 64)⟩,⟨(R u7 Z704 7),(R u27 Z1540 27),Z2336,Z3337⟩,⟨(R (R Z897 u66 66) u84 84),Z1710,(R u121 Z2532 121),Z3632⟩,⟨(R u20 Z1181 20),(R u6 Z1909 6),Z2754,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1833887 ok1833887)
