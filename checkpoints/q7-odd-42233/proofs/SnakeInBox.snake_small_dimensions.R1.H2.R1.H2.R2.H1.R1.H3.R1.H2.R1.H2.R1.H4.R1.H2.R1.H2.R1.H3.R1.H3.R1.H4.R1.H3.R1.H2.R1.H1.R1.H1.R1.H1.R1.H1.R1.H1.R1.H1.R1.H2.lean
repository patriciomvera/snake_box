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
private def s1833887 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101716973740181) (lf 14698586323) (lf 1900728)) (node (lf 10604437650) (lf 106115557187757) (lf 1008926177527169180) (lf 3375413)) (node (lf 53330676293663) (lf 5570601027) (lf 130307766132901) (lf 3457387)) (node (lf 1053944579064422562) (lf 129206509478091) (lf 139104396091621) (lf 123157785346106))) (node (node (lf 1695903) (lf 3825639449) (lf 14564368533) (lf 210015244501054)) (node (lf 7969822190145161560200) (lf 9298010295745849426076) (lf 140202833862863) (lf 3277119)) (node (lf 1335331) (lf 55531042054213) (lf 7584161865) (lf 3252619)) (node (lf 1433647) (lf 1679563) (lf 8523751535) (lf 116561655005256))) (node (node (lf 12013756563) (lf 11584834534455804051482) (lf 1008925627771322520) (lf 3482023)) (node (lf 4093878293) (lf 96114251527134608856825886) (lf 15101321377) (lf 3195211)) (node (lf 6778429477) (lf 1630279) (lf 130307900137643) (lf 3506559)) (node (lf 4362477615) (lf 14027448519) (lf 1144046262788374734) (lf 139652204838996))) (node (node (lf 117110136283283) (lf 1548349) (lf 15101288653) (lf 3375385)) (node (lf 6375596055) (lf 11806208975238779568176) (lf 15772459235) (lf 3514795)) (node (lf 58827831894059) (lf 128107132035269) (lf 68726792478765) (lf 105565196386356)) (node (lf 483379) (lf 132505178595533) (lf 132506789224625) (lf 139653010145376)))) (node (node (node (lf 13020446866) (lf 846777897163571364) (lf 14698569875) (lf 2072701)) (node (lf 84628054252196339615170568) (lf 103916399665309) (lf 1135030265628426396) (lf 3506485)) (node (lf 53330676293657) (lf 13624713411) (lf 1044961022799544484) (lf 3375473)) (node (lf 7315365933) (lf 129206509461699) (lf 139104396091565) (lf 138550948364346))) (node (node (lf 1543675923) (lf 4362543157) (lf 1777753) (lf 17114710206)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 1144037465621479630) (lf 3440961)) (node (lf 15235063971) (lf 125907571876035) (lf 7047258185) (lf 3375485)) (node (lf 4228243499) (lf 15906513101) (lf 8523735147) (lf 125357748158536))) (node (node (lf 29138736029715) (lf 105016045559963) (lf 50033349713947) (lf 3178765)) (node (lf 1286299) (lf 140200686117039) (lf 15101272225) (lf 3391829)) (node (lf 125906229436579) (lf 13423403202) (lf 129207851638955) (lf 105563317338136)) (node (lf 7583834161) (lf 16040714443) (lf 1144045712696787118) (lf 1917034))) (node (node (lf 117110136348821) (lf 33539064504349) (lf 16980336853) (lf 3277083)) (node (lf 10805829783) (lf 106115691421881) (lf 15772442787) (lf 3424613)) (node (lf 129204361732267) (lf 7969930299079227113608) (lf 68726792429645) (lf 119858847760436)) (node (lf 12550840499) (lf 132506252353741) (lf 1085498367650955440) (lf 139653278580836)))) (node (node (node (lf 1638537) (lf 846777897163456660) (lf 48933972369429) (lf 208915598770236)) (node (lf 119309428007063) (lf 106115557138605) (lf 69825498701903) (lf 3424567)) (node (lf 123708011454623) (lf 15235342531) (lf 196819964199010) (lf 3482023)) (node (lf 15906218155) (lf 1053955576194228418) (lf 9298240007368016167084) (lf 1572928))) (node (node (lf 5570224147) (lf 12953526453) (lf 53332287234073) (lf 3187075)) (node (lf 120407194820755) (lf 69823350956063) (lf 1144036915530023070) (lf 3342661)) (node (lf 15235113123) (lf 117111747322053) (lf 16175145161) (lf 3473789)) (node (lf 12819243183) (lf 1695823) (lf 8523735087) (lf 139651399532616))) (node (node (lf 46732801155093) (lf 105015911276699) (lf 14967070923) (lf 3326221)) (node (lf 12684861589) (lf 864796144299262110) (lf 1859683) (lf 3539285)) (node (lf 125356406513826) (lf 44535120453701) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 132504104607919) (lf 8781650092566125297862) (lf 13577312605488242360368) (lf 125358956118106))) (node (node (lf 954862087519273109) (lf 35738221977645) (lf 15101239501) (lf 3408169)) (node (lf 12819095707) (lf 106115557171361) (lf 59930162520101) (lf 3408231)) (node (lf 102816082649251) (lf 8560262142083443753096) (lf 139104396091627) (lf 131953475846196)) (node (lf 12550824083) (lf 1080987069898670284) (lf 679987) (lf 138554572243056)))) (node (node (node (lf 1679533) (lf 170428463464470) (lf 12544182333624451366932) (lf 2089087)) (node (lf 6789122479188201341064) (lf 139101174472861) (lf 12913153249393756454942) (lf 3391803)) (node (lf 864779649745649816) (lf 46734143692867) (lf 1908841) (lf 3424627)) (node (lf 12684992677) (lf 7315529805) (lf 9298240007367613317292) (lf 128655746220096))) (node (node (lf 14161191059) (lf 1531963) (lf 15101272265) (lf 3326211)) (node (lf 981871590655615122) (lf 69823216705583) (lf 1585320401457250336) (lf 3424585)) (node (lf 6778298403) (lf 954875284611965122) (lf 13355938164705535475786) (lf 3383707)) (node (lf 12819226791) (lf 6375989319) (lf 140203907735759) (lf 125358553464916))) (node (node (lf 99516071190675) (lf 855787295844221082) (lf 14698504347) (lf 3260687)) (node (lf 2214846487) (lf 1144019871287591070) (lf 876643) (lf 3408225)) (node (lf 1333122668064800804) (lf 99135754527527676485877768) (lf 68727060930667) (lf 131951596797976)) (node (lf 131954281685166) (lf 62127843418185) (lf 132507192074449) (lf 125359358771296))) (node (node (lf 1252017190694215698) (lf 68723570810909) (lf 16980385949) (lf 3195179)) (node (lf 14966841503) (lf 869299194036617376) (lf 13134568224772871192612) (lf 3539303)) (node (lf 837765199746654370) (lf 58829979607107) (lf 130307900350669) (lf 109963645616186)) (node (lf 11363464596172608782356) (lf 5704933443) (lf 1728691) (lf 11363464596172608782356))))) (node (node (node (node (lf 1335443) (lf 103916265447573) (lf 14295916739) (lf 1769656)) (node (lf 1253401) (lf 106115557187741) (lf 1135030266031145116) (lf 3391797)) (node (lf 35736342732825) (lf 6644342851) (lf 128108474179749) (lf 3506539)) (node (lf 3288703013) (lf 129206375243971) (lf 132507057823949) (lf 125356808634426))) (node (node (lf 1695919) (lf 532537) (lf 119311307415701) (lf 1720444884026638398)) (node (lf 1269787) (lf 9298023808193998979228) (lf 140202833862815) (lf 3350935)) (node (lf 2885984291) (lf 55531042086981) (lf 925801) (lf 3449251)) (node (lf 3288719403) (lf 15906480331) (lf 7584211023) (lf 1638472))) (node (node (lf 14161240211) (lf 11584825526706189451290) (lf 1794139) (lf 3514795)) (node (lf 10805813403) (lf 106115691405487) (lf 123710025179345) (lf 3244363)) (node (lf 55528894341157) (lf 4899528771) (lf 131407411962059) (lf 3539327)) (node (lf 7583703087) (lf 14966989007) (lf 1144046262788374702) (lf 1785946))) (node (node (lf 99516339658901) (lf 35738222026805) (lf 16980386011) (lf 3522841)) (node (lf 6375858207) (lf 11806208975238779568160) (lf 15369789635) (lf 3539297)) (node (lf 58827831861283) (lf 128107668906181) (lf 68727060930661) (lf 109963242962996)) (node (lf 417827) (lf 123709085573321) (lf 1085498367919587536) (lf 128658162139236)))) (node (node (node (lf 1122313) (lf 846777897163571348) (lf 981901281160872082) (lf 25502392428)) (node (lf 84628054252200188107194376) (lf 139100906021045) (lf 1826911) (lf 3522869)) (node (lf 10625612834976808796184) (lf 14161584323) (lf 1062975421309026468) (lf 3408241)) (node (lf 11879686315) (lf 129207314800843) (lf 139104127590605) (lf 139650460008506))) (node (node (lf 1812111379) (lf 35737953542169) (lf 53332287332425) (lf 17114579134)) (node (lf 102814874558611) (lf 4362592303) (lf 1008928926708908190) (lf 3522881)) (node (lf 11476983971) (lf 117111747289283) (lf 7584161865) (lf 3391869)) (node (lf 7449468971) (lf 1679557) (lf 7449960527) (lf 128656283091016))) (node (node (lf 46730922074131) (lf 103916399648939) (lf 1558297154224275530) (lf 3195149)) (node (lf 10805813397) (lf 140200686117023) (lf 15101206689) (lf 3424597)) (node (lf 125906229502117) (lf 13826064583) (lf 1071986469458690250) (lf 109961363914776)) (node (lf 11216124835161333678124) (lf 14966972615) (lf 1974385) (lf 1966192))) (node (node (lf 810733705035423890) (lf 68723570860085) (lf 14698586269) (lf 3440927)) (node (lf 12819112095) (lf 106115691389105) (lf 1053967672365564066) (lf 3457381)) (node (lf 102815948431523) (lf 8560226109437932765320) (lf 68726792429613) (lf 123157382692916)) (node (lf 12148170915) (lf 132506252353737) (lf 1085497268139327664) (lf 131957099724906)))) (node (node (node (lf 147339658756124) (lf 170428463513650) (lf 46734814781461) (lf 208915598770236)) (node (lf 119307817394325) (lf 106115557138589) (lf 69825498701855) (lf 3473719)) (node (lf 106113677893785) (lf 15235375299) (lf 196819561496646) (lf 3506545)) (node (lf 11879686309) (lf 1679437) (lf 8855504637150434525356) (lf 119859653066816))) (node (node (lf 10134659219) (lf 12416622745) (lf 15101272277) (lf 3195139)) (node (lf 120409073901723) (lf 4228341807) (lf 1843297) (lf 3227975)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 131957033566408) (lf 3506557)) (node (lf 16040468655) (lf 6376005711) (lf 140203907735787) (lf 1736788))) (node (node (lf 46732801187861) (lf 105015911211163) (lf 14967070875) (lf 3162383)) (node (lf 1286293) (lf 1144019871287689390) (lf 827491) (lf 3440987)) (node (lf 125356406571173) (lf 40136939708425) (lf 1071985919098699946) (lf 123155503644696)) (node (lf 132504104607917) (lf 1712209) (lf 13577312604388730732592) (lf 131956025983066))) (node (node (lf 1237015) (lf 68723839311925) (lf 16980386005) (lf 3424553)) (node (lf 14966579355) (lf 869299194305118384) (lf 13134568226422340206660) (lf 3424615)) (node (lf 129204361715875) (lf 1663051) (lf 132507057873101) (lf 138550545711156)) (node (lf 837768498751226002) (lf 1080987069898653896) (lf 203416228479026) (lf 139654083887216)))) (node (node (node (lf 13691617436) (lf 1515577) (lf 1531270608053633044) (lf 69826438225983)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 123710025195727) (lf 3522875)) (node (lf 1008894837821505688) (lf 55531042021443) (lf 7584161893) (lf 3473779)) (node (lf 15906218149) (lf 7315497029) (lf 1957999) (lf 131954281152576))) (node (node (lf 10403111059) (lf 34638710399019) (lf 123709622395033) (lf 3350935)) (node (lf 1286173) (lf 69823216705567) (lf 1585320401054597152) (lf 3457353)) (node (lf 55528894275619) (lf 1026932878649893058) (lf 13355938164705535475754) (lf 3408255)) (node (lf 16040583343) (lf 7449731143) (lf 140203907735727) (lf 128657088397396))) (node (node (lf 117108257235091) (lf 855787295844155546) (lf 120410684874907) (lf 3326223)) (node (lf 2080595991) (lf 1144019321196232862) (lf 811075) (lf 3440993)) (node (lf 1333122668064702472) (lf 99135754527527676485861384) (lf 62129722712141) (lf 138548666662936)) (node (lf 1466419) (lf 62128917192781) (lf 132507192074417) (lf 128657893703776))) (node (node (lf 87421443301523) (lf 95507501207548606221221916) (lf 16980287693) (lf 3244331)) (node (lf 8191210140627843104918) (lf 869298094524989600) (lf 128108474425541) (lf 3359083)) (node (lf 1053937981860438178) (lf 12175256455500821782594) (lf 130307900350637) (lf 116560715481146)) (node (lf 11363446580124630417428) (lf 5704933395) (lf 15168323762) (lf 11363446580124630417428))))) (node (node (node (node (lf 1597587) (lf 101716973625493) (lf 14295916691) (lf 15571026104)) (node (lf 18143619768341) (lf 139101174472891) (lf 1135030266031079580) (lf 3424565)) (node (lf 53328528777241) (lf 5570617411) (lf 1062977070778040516) (lf 3342701)) (node (lf 4094042157) (lf 129207314784459) (lf 132507057823917) (lf 128655343566906))) (node (node (lf 13825851550) (lf 4362543129) (lf 14295802005) (lf 140203773386943)) (node (lf 50031738724379) (lf 1564735) (lf 140202699612367) (lf 3375425)) (node (lf 11476967587) (lf 11953940561512800755778) (lf 860233) (lf 3187075)) (node (lf 4228259887) (lf 14027432133) (lf 7584210991) (lf 119860189937736))) (node (node (lf 7748434236364146507923) (lf 105016045559987) (lf 52232909905995) (lf 3547567)) (node (lf 10537361557) (lf 106115691405471) (lf 123710025113761) (lf 3211601)) (node (lf 99517413499043) (lf 5302198343) (lf 131407411962027) (lf 98966247473176)) (node (lf 4362477613) (lf 16040730831) (lf 1080995317913600174) (lf 1835104))) (node (node (lf 117108525703317) (lf 68723839311931) (lf 15101288605) (lf 3195163)) (node (lf 86441664369572614550798358) (lf 11806208975238511067168) (lf 15369789603) (lf 3375461)) (node (lf 10994736874783114616866) (lf 128106595131529) (lf 68727060930637) (lf 116560312827956)) (node (lf 417811) (lf 132505178595529) (lf 1085498367919587504) (lf 131956697071716)))) (node (node (node (lf 4899151881) (lf 828761849185206420) (lf 1744981) (lf 208915598770236)) (node (lf 101715094462613) (lf 139100906021037) (lf 53332690034767) (lf 3359031)) (node (lf 106113677910169) (lf 15235326147) (lf 1062977070777794724) (lf 3441009)) (node (lf 11611234469) (lf 129207314768067) (lf 139104127590573) (lf 109964048269376))) (node (node (lf 3422724115) (lf 3825639449) (lf 53332287332377) (lf 140203706269886)) (node (lf 120409073885339) (lf 4362592287) (lf 1144037465621479582) (lf 3547567)) (node (lf 12013854883) (lf 125907840311491) (lf 16175145189) (lf 3416479)) (node (lf 7449600047) (lf 15906480325) (lf 7449960495) (lf 131954818023496))) (node (node (lf 46732801122323) (lf 103916399648923) (lf 1558297154224275482) (lf 3244301)) (node (lf 12684894365) (lf 140200551866543) (lf 123709622460577) (lf 3473749)) (node (lf 98967590576290) (lf 13826056386) (lf 1071986469458690218) (lf 116558433779736)) (node (lf 106114751783085) (lf 16040714439) (lf 13577312605488510992464) (lf 2064508))) (node (node (lf 954848893111279762) (lf 68723570860077) (lf 16980336845) (lf 3277089)) (node (lf 14966595743) (lf 106115691389089) (lf 1876069) (lf 3539301)) (node (lf 129204227498147) (lf 8560262138234951729288) (lf 110016382146554406048989228) (lf 125356405981236)) (node (lf 12148170899) (lf 1008921229322191048) (lf 811091) (lf 138554169589866)))) (node (node (node (lf 1417373) (lf 1396149973103820822) (lf 1531272257522516036) (lf 16980484285)) (node (lf 101715094446217) (lf 139101174472885) (lf 69825364451407) (lf 3522871)) (node (lf 123708011454621) (lf 8338874188302428700867) (lf 196819964198982) (lf 3359091)) (node (lf 12685025453) (lf 5436448843) (lf 9298240007368015970476) (lf 123158187999296))) (node (node (lf 10403094675) (lf 12953526425) (lf 14564368585) (lf 3219847)) (node (lf 120409073868947) (lf 4228341791) (lf 1585320401457315920) (lf 3342663)) (node (lf 1351717) (lf 125908377215173) (lf 1925227) (lf 3539325)) (node (lf 12819226795) (lf 7449747535) (lf 132507192090831) (lf 119860995244116))) (node (node (lf 10182836931263069331474) (lf 102816351084699) (lf 14698569931) (lf 3211535)) (node (lf 1548445) (lf 1144019871287689374) (lf 7181475939) (lf 3342687)) (node (lf 1368226) (lf 48933166964745) (lf 1941613) (lf 125354526933016)) (node (lf 105564995961004) (lf 53331750412361) (lf 132507192107241) (lf 138553095848026))) (node (node (lf 1677910035) (lf 68723839311917) (lf 15101239453) (lf 3457321)) (node (lf 12819095703) (lf 869299194305118368) (lf 13134568226422340206628) (lf 3457383)) (node (lf 129205167055019) (lf 58829979623499) (lf 132507057873069) (lf 139650057355316)) (node (lf 1482805) (lf 1728595) (lf 1859795) (lf 139654889193596)))) (node (node (node (lf 148439304618014) (lf 4362543157) (lf 1531272257522401300) (lf 210015244632158)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 140202833862875) (lf 3178813)) (node (lf 1008911880453079196) (lf 46734412161093) (lf 7047258185) (lf 3506547)) (node (lf 15906349229) (lf 14027432139) (lf 7584211051) (lf 138551351017536))) (node (node (lf 12013723795) (lf 33539064487979) (lf 15101272217) (lf 3416479)) (node (lf 1946378261) (lf 8523341871) (lf 15101321433) (lf 3490121)) (node (lf 3557138469) (lf 1026937276964839618) (lf 131407546245291) (lf 3441023)) (node (lf 8781505959783715651750) (lf 7449862223) (lf 140203773485263) (lf 131955623329876))) (node (node (lf 99516339626131) (lf 846779546229620890) (lf 999919527894007962) (lf 3227925)) (node (lf 6375596059) (lf 1581121) (lf 811043) (lf 3473761)) (node (lf 1333122668064800776) (lf 128106595147973) (lf 68726792478821) (lf 139648178307096)) (node (lf 434227) (lf 62128917192777) (lf 132507057856721) (lf 131956428636256))) (node (node (lf 10201784466) (lf 95509714830349899919622172) (lf 16980287645) (lf 3260715)) (node (lf 1318945) (lf 4765294659) (lf 128108474425509) (lf 3391851)) (node (lf 1053944579064430763) (lf 12175328513094859710530) (lf 139104127639757) (lf 1523770)) (node (lf 11363464594523139899412) (lf 6107586627) (lf 15638143161) (lf 11363464594523139899412))))) (node (node (node (node (lf 1597603) (lf 103915996881045) (lf 14698569923) (lf 15571026104)) (node (lf 13745439023113) (lf 103916399665325) (lf 1135026967093543068) (lf 3473717)) (node (lf 53330676293661) (lf 13356277955) (lf 1062977070778040484) (lf 3285391)) (node (lf 4094009381) (lf 120410416439491) (lf 139104396091597) (lf 131953878499386))) (node (node (lf 1204243) (lf 466969) (lf 972894631594852500) (lf 17114710238)) (node (lf 50031738740763) (lf 4362592315) (lf 140202699612319) (lf 3408193)) (node (lf 12013838499) (lf 117111478853827) (lf 7584161893) (lf 3219847)) (node (lf 7449485359) (lf 1712333) (lf 69826572574767) (lf 123158724870216))) (node (node (lf 1220629) (lf 105016045559979) (lf 52232909905947) (lf 3383707)) (node (lf 12684861595) (lf 140200686117051) (lf 15101272273) (lf 3375445)) (node (lf 125905692565667) (lf 1468216364308684866) (lf 131407411765419) (lf 102264782405656)) (node (lf 7583703085) (lf 14966972619) (lf 1144046262788145326) (lf 1867876))) (node (node (lf 117110136316053) (lf 33539064504365) (lf 14698586317) (lf 3244315)) (node (lf 10805829787) (lf 11806208974138999439392) (lf 15772442819) (lf 3391845)) (node (lf 102816082665643) (lf 128107132035209) (lf 68727060930605) (lf 1474612)) (node (lf 3959840787) (lf 132506252353743) (lf 1085498367919390896) (lf 138553766936676)))) (node (node (node (lf 1245321) (lf 846776247694688404) (lf 48933972369477) (lf 25502392380)) (node (lf 101715631349911) (lf 139100906021021) (lf 69825498701915) (lf 3408183)) (node (lf 123705863954585) (lf 14161600707) (lf 1612349146718289990) (lf 3457393)) (node (lf 12684992683) (lf 981897982156300482) (lf 9298240007368016167116) (lf 116561118134336))) (node (node (lf 1812127763) (lf 4362543129) (lf 48933972287513) (lf 3162371)) (node (lf 102815008776339) (lf 8523358271) (lf 1144037465621381278) (lf 3178821)) (node (lf 12013887651) (lf 125908377182403) (lf 15638241481) (lf 3441021)) (node (lf 11879702699) (lf 1941709) (lf 8523735119) (lf 138551887888456))) (node (node (lf 46731190542357) (lf 105015911276715) (lf 14967070931) (lf 3260685)) (node (lf 1319069) (lf 140200551866527) (lf 1013431976446263456) (lf 3490133)) (node (lf 125355869642914) (lf 1646665) (lf 1071986469458493610) (lf 1245208)) (node (lf 132503030849709) (lf 16040845519) (lf 13577312605488510992432) (lf 2080894))) (node (node (lf 954862087519248530) (lf 68723570860061) (lf 16980336797) (lf 3375401)) (node (lf 10671579287) (lf 106115557171377) (lf 59930162520133) (lf 3359079)) (node (lf 129205167038635) (lf 8560262142083443769480) (lf 132507057873125) (lf 128654940913716)) (node (lf 12550824099) (lf 1080978823360118984) (lf 811059) (lf 139653681234026)))) (node (node (node (lf 1679517) (lf 170428060811286) (lf 1531272257522515988) (lf 16980476092)) (node (lf 101715631349897) (lf 139101174472877) (lf 69825364451359) (lf 3359035)) (node (lf 123708011454617) (lf 1613893) (lf 196819964149830) (lf 3391859)) (node (lf 15906250925) (lf 5167996997) (lf 9298226494919463764140) (lf 125357211287616))) (node (node (lf 12013707411) (lf 105565532881048) (lf 14564368537) (lf 3227907)) (node (lf 837756402579759250) (lf 8523341883) (lf 1585320401457315872) (lf 3408201)) (node (lf 3557072931) (lf 125908377247941) (lf 61030076801067) (lf 3359103)) (node (lf 16040452267) (lf 6375989323) (lf 132507192090799) (lf 123159530176596))) (node (node (lf 10182981046451145187346) (lf 855787295844221098) (lf 14698569883) (lf 3244303)) (node (lf 1302559) (lf 9371810785588751483038) (lf 6778806307) (lf 3375457)) (node (lf 1425575) (lf 99135754527527676485877828) (lf 62129722712165) (lf 128653061865496)) (node (lf 131953275027628) (lf 62128917192783) (lf 132507192107185) (lf 139652607492186))) (node (node (lf 2080579607) (lf 68723839311901) (lf 16980385997) (lf 3522857)) (node (lf 14966579351) (lf 869299194305052832) (lf 13134550210374361710628) (lf 3506535)) (node (lf 129205167022243) (lf 58829979639883) (lf 139104127639781) (lf 105565599039546)) (node (lf 11363464596172608782372) (lf 6107603027) (lf 1859763) (lf 11363464596172608782372)))) (node (node (node (lf 1433759) (lf 466997) (lf 14564368581) (lf 210015244632126)) (node (lf 7969822190145161576584) (lf 7084401006900703232156) (lf 123710025195679) (lf 3277117)) (node (lf 1008911880453062808) (lf 55530505183301) (lf 860261) (lf 3539315)) (node (lf 8707709976289488486564) (lf 13758980293) (lf 69826572574827) (lf 139650862661696))) (node (node (lf 14161207443) (lf 11584834534455804051498) (lf 14564270233) (lf 3449251)) (node (lf 4093911069) (lf 8523341855) (lf 15101321425) (lf 3162443)) (node (lf 6778363941) (lf 1026937276964864197) (lf 130307900334251) (lf 3473791)) (node (lf 1450033) (lf 14027448523) (lf 140203773485231) (lf 138552693194836))) (node (node (lf 117108525670547) (lf 855786745484361882) (lf 15101288661) (lf 3227927)) (node (lf 4228112407) (lf 35738356260913) (lf 7181459523) (lf 3490145)) (node (lf 1400875) (lf 119311039013061) (lf 68726792478797) (lf 102266661453876)) (node (lf 3959857203) (lf 12396716465226540220488) (lf 132507057856689) (lf 138553498501216))) (node (node (lf 10604445847) (lf 106115557187765) (lf 1135030266031145164) (lf 3178801)) (node (lf 53328528793625) (lf 5033730115) (lf 130307766132933) (lf 3441003)) (node (lf 1053944578930204834) (lf 113813212455107) (lf 139104127639725) (lf 119859250413626)) (node (lf 101716973740197) (lf 6107586579) (lf 1900760) (lf 101716973740197))))))
set_option maxRecDepth 524288 in
private def p1833887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7435082c0931316a430e470982ee095a061c0e70186046a088c111016603ea377c7090ddd261e2e789858c1a260e395870a93030ccc282488b84be095c06388188b231614445458f8b1e00642c849138086244a4bfc4d30b4214422c9c52711f50b5600b80150b250b4e16a801f05a525f639786db0c1e02fc25b497b88fa11ec00d497988ee11e400d4977802e006414f497587ba167429085590b9925ce106820901a201b24b8c78504ca1e624b7c3a907d91bae26986ea92db088c4b5c1e1054e084a38bc7170be525a62dd82cd0c5123e621583f711f1259e296850c872f0c841cb84f3104a1c6a392c14112ce2272329c7250ca5259e42d81f692cb0c241c849638a1e2264279496183be07da4afc829042525762ae860a92b7146c27949598c1621fc20a46cb8e461b2a374c7230dd125364a6873e92af0abc4a949558a9211724a9c1dd128608744a74951825213aa488c4d30a3e244243ec56310fa24b430546b98e461ae24a7c72f0d22085234ac6ad0d29253637a850e9297010405b463189a6158c318494983e617ea4a3c9030c3925162cd861e928709cc30749418ba224fe388870e927b07b42fd493b8552187a49cc5571271102e0018007081524e626a84f48caf195c00e49378bfa0be2370c59b0bcd1b7e37086de926b156430548f3800a02d447949338bf20e34408825508b924c6130860e925f09ac307492d90961ca2495c5ef0a211cde39b87098e721c22494c1e904b1249e03380a0924b228c307492391461872490c60f123f1cac36c491d83ba07da48dc2a50c51245602389149233166c314491780c2083a48ac317084d244e47f85fa913b0504422468d913a1a32488c14109ed243e2a2825e921b042425b490b80a207ea484c42b07ba12d231ec5f30a2218f438b49078426241639e86918e461a42481c73d0de71c8c3794901828207dc42d884691ff000c00284ea91fb07240ae48fb8392173a47cc321082923de13081f691eb167c30e48f387221172478c4eb0bf51aae17186458c8a1aaa477c5a90a1d23b6308863f8c7e1ba2475c3dd0b9923a61ee85d291cf16a428848e5863e13ca471c2a7042923862ae860c91bf0fe41fd880a8cc31a3439c866091bb098410446338e4e18ca325c64b0039236e0ee821491b3098c17146498c92004a46bc051082d18c619084f28c5f18c431748d58e66190c20b48d380a207e2375c32109e61bac20a48d186120e7c19e48cf919a11ec36748cd8c2e11f443a46478c1e1ca432387371005220e1f488828d9f0a6436748cb88ee219c30b84790d9d23261d0838e918f189c31582cb107d23161d7801b08f2165a461c3ab067123063d184390f8922fe1d5833c917b146c3e348bb8a4a148c3d648b9904222de2c686fa916b20842c486fa9043185c14b86fb88de2082222c6110e52191c37d87150a7211142f9443b8876133a459c0cf10e922c60d985e28d771c4435d48af8aaa1412456c199003522ae157861e915308cc30148a784661802452c60b1147216439448778b4221da450c5b30c4d227e397860a913b1ce4372489b855e188244cc84b0dc91a8632c87070d41225e27085fa876b0ecc1da4895884a083a32dc1e904fe082231dc01d0c76196a449c5f70a99224605a845c911f16bc30e488d816a097a445c583003519de32286768ce71c8c33948899102183a443c85f108d221619a85049107160c2f548758b0e21d2440c63f0d0921fe31f86ca90fb168443dc4d30a1d1b5e30e88590dad1a7634186a6876b0ed430e427d8d3a09f243cc2310c051a0e396868290ef216430f46e78e5a1b9a43ac589003521ce29885fe8a2f16a428b48718d1a1ce4352486f8c420ef430f4655803a02a432a86658e4e1992436c33700351a1e132860e8ceb1a1c0ad86418c8219d2435c5f30d021ce438a486987161172433c58d00351cae396872a90cb21643404863900e1a02430c2c7100918f631e86f08d17191434546cf852e006a321c6430d9d217e20c86eb8dd61c44366485d83f61a2636786e10d111ade35b86c98e5a1b2242dc8250d0d216639c873690af10cc2ff46978c8e1a5a35ec6430d7921562bb861690a710d42ff485184621802359c7210d65213e334867d8e0e19f2426c1df04d607da425c7390ddd21261d5801a908f0c8427b484589a613d235fc43d0c051abe148801a872f0fdc2f942ff85fe0e5c1bd83250d7e1c9435748438a12141c1d68585003521062848507075a0ce241fc3cd106120f61e68024907705dc2a9483989aa155c29d483789aa157429c483589aa157440085390e5220ce39c86fa906306ec012482f8746064400d466f8dde1ce4337482d859e0b34012482b8b72189a414c6930deb1c4437a47fd8ffa0002413c047082d209632086ea9013129401241438002050c40448238812101c004482188da006a147c28f0af9207e147828d003520760f7881b83e2002240cc54d0aa606741d1801a902f16fc40ac5bd0049192e32a8635802618d432548138b3a1442317c62f00012046273838d0aa1203e27384e900112036026805310170004404c0130c5e1c9432448078e721a322bec57f0afa006a402c1e904fe0962401c2b70c3d2006139860c8fff0c843d347fd803a18cc39386548ff7195400e463f8c7e1cba3fcc30d0612152a3fbc32f084d) (q (ReplayFast.packedGroup 6 0x712517c7990b3e1e6a0d1ca2f0926068c51c880294b714bc2ff4a398e7a1ba4342896104c2098c30b84df14ae1cf4342896104c2185c2aa82630dd2137c237826704d21cfc49f851f09ea13542aa88b50afa070c3f541a38282068c52b8a3894b3185417981970df528e651c861e8347050451784910926295c39e868504d2110c0d1879094af22e43e346658e861914332879084cf099c09e8960945f0adc51741c58e7a1cec34c87430c8a07143c84a2f945e18721edc69113fd070e2e785cd03860f6a26fc55508de1bec2be88750b1a1e643cd879709aa050429384f4838b1a1413481df0552098c170896103f2090411f81c1038a04dc02680a90cce19a433e81650c6e0fe426f8658936b01444da869d03f12956274816d0a991996131810105c509a60ef826900a607e20d1c7430c8a1cec34c873d0d0a077c1548263048208fc0fc82e1005602a40d1866494a703b417b4a5183f202f41204a4f89c215ec2854a4d801a0d6a51dc14109a622742d88a3a94970c943e684690f6519560d58654949315f430b4a4789b613743fe4a4583f617b420984f691bf04dc09e88de90bb014442e8a3e94870fe41fd862e94830f7421884b4947f10b446b4a3d87fe18da51dc4f70ff60e6c31a4a378c2e11f42be49158dce1a0c27b891503f528d6284850503360532511c1c905c10b9e0e482e6943f25ec2c684e10c2e06640c7850b0a9a154419783c911910c961928a1f0f9a1f3c50087b30f861d9c3e283f703be28dc51a8a230f9128e61548790946f14b429787cb0f461b5e2d086d7121128d627085770c2e14141d58a3381aa120250fca1f0f9928c632287429437286c4f04a1f8f9e287c3b34a2f920a27fa516c52d0a0d28ae0e4822905c128a611a8606943f280450f8a1b94361cf2513c52d0bfd286e34881df1435289605480570cba199a511c4d90b521ab439d861c944307244744a1f8c421874154879108f628762d487c89313100c1978314864b1f1c254823913120c92501c2bb0572192a4c4ca010f9e1f343b38a0303be1e4423d87c913121cf43488a1b856e087c1094a19843607e2504c437141d11ee23e847b0afa1b3c30b432594120c943be4a15887e180a192c3250f6610a43b387c5085610b430185ff0f461d3c11a8531140f1e443e582630d63072438b4325940e1f1a000c32500021ac2503c7b3054a1f0c3b383f703be281c3478a150d8e285e2698650942b105c20a805106421d3c3d1843f0c06086c1094a138d2a084a508c1df0d592826315877d0ece1ecc50487c68cbf197c32b4a0994121f0a507c2350c0528364f086ad0e7528265008a089417000435a4a0987ee1f3c503873b13c1281e0ef84d30d592816191841494070aa439388650c41199633287fa8e4f098c3934a018f9e1f1424787c293ff0784109416982d2153a4fec2a704ca0b82445c17711150f6e1ed83d70c9527ee3e487cb0b3a14ea4fcc0ed023527de4d1854a93eb008c1e389f38aa61c6c0bc49f18eb225d43a549ef81ee01fa4f6c3cb0699239e26c88e693cb27844f249e393c627ae3f7855d0fd127a62ce853893c71fbc4f187e893cf134c2ae84f293cb226c3bb49e389aa13ca4e8c9d10fd615743f249e1856e18824efc7e909a6144a4eec3cf0b8e007c25749db89d212b60f585fa895312b401084a893b3100c27385fa93af0c9c1b449d581ee02024e9c20b042207ac0a749d18ab2158c3f149cf890a27360698426939707b44e4c4050bf526ee23389ba938f075c0cb818b0a992716184832b137d1ce600181ed0e71270e497860b0ac61db24e0c26b0ac626f4440860c937f152c38d85988e33049438c49bd828221324ddc45108d61c6c00d473980c21cb6106820b0332053a393c1df045205040fb4725854e088c170472389c210041978721871a0c5238fc4350e3b14bc302471b8a9606442a942e7821208bc1734719831a053238bc1e1054e088c109871590e20b82383c13f10891a8e28f872480271a8c00940018d46000200ec707003918e638386388c6f1c8431b465f8e42197a32ec7210cb91b0639386c08cf31c9c33c46598e461962356c72d0e2d1a6639686988ca31ce4328469b8d5a1a6a331c6ad0cc517ce38f85f28cd71c742f946598e3217ca328c7150be5193e38d85f281cb19ac072401d8cb20072009c6510025193632680128c73193c00940018c72000231bc637000126e61d7801a907713a441d487d8a3621f24dbc4d5072d0b062d082c0920314a4480496389a6258a375c51d0dd5244e02089128c63148431848f3881223ca28bc4d90a2d25fe28d897e913b147c44e465b8462196a4b2c39f12c926d6084822b05c526ce00c82a293630e2c2a84285850a22ce45982fa935f15c430b49ad879e0f0c2f449ab8bca0f142f549a9832e0bea388c38b07a11c0638887008d0b1c8c34246fd8e5a1bf24d3c0c904b126960798258916722cc30b49a38ae615d400d49a182de095a329c6530039267e0c8817a84f309e430741ad835a084a4cec2bf1337124c31049998bda13ca057c0af0011265e2ac860c932b13342f549938bca0ea42f4470f8e1e1c4436e4985930a17324c8c11505ed263e26987b88c6718cc00048939126095a4c6c1a5042504b61428616825704b4095825693171cdc2e746a189ba1442160c5a30b4a) (ReplayFast.packedGroup 6 0x134c4ff868f0d261b9c32086bb0dea13cc0ae835b0a2215540df83d30dc12a26190884703f617b45444abd8b42261a55dc1c90e492ae6050809d01d2047255bc2c70c552ad6191831b10152ace3288728956303b408e49b9833626e2557c57b0af2006a556c06704152aae00b80150b2d2aa62988370861f0c3c1e0834c954f0a6c14e801a9093185c14d829d10912a9630b850701aa22b2551c30706992a862cd85e4953f1bc42884a9d84b2063c12f4a9b83ba146c269889d0d461b94139884b100e144410b82c18426037c1604a9984ca1ac254ac92904ba06d44cf487d84e608a40a0887c9503164c49cc6e70e15169e26a85a7127121f6374868509ea17bc0fb46b58b4e13ca31dc57b0af2082410680d10035050e1d0801a827704ec0a141a590fa168454a861d07722a0430f81a501c6146c26985630c761ad452883b905fa0d1a54ac73d0de625fa540ca810ac61c2c549c72b0c152a062d0851b09a6158c2e6835114a313cc50dc8250e62182a0d2c5a10a36158c0d2897f0dde173a4f9c80704251a26344841692c3038c3fd486d884e0354436481389b2204a33cc5f713e5104608b80a084cf125444741ab83a60bda09bc1d30bcd03760d58a1b0f960adc10f826b03be1044497872f0e521a1434b8859109a099c11f82410572187c09b80dd0cf114de34d87348533190c33541ab83be007450d82990a6e1fc43ce82a904c608a40d545378f96118c10f85370d061a9c3c882a9150114de54a8497092a099c0ef847315260fdc3c882a904c62a044b086a90d4e1a9409b86590d32216411f82b90c3e14dc5284a9395261e3a54ac79315270aa454088770d490a6614c87cc86bb0d74183833a85331f2c14c8a950e7a1ba454987c7152f149c49c4a959006167c549c8670f910a6610f82990e7a2a4634882b713fd0a6614c87c90b3e200a547c47914912a36238833a9273050449c4a8b91ea1f22544c68908312a1e21c8a5a919711e4465486788f22a1a0d5c1ab1501169e412864e85730ae42d3861e8b17162c4334a8794920a5c4bc4a8589b21ab214cc8550532232a541c55709e506ae35486a70d4a1a1434c885904ce258412081ab047d2a061318a22838b08bc0e24a7f84de183a53ec1a702b929ee0ae815b0306072a172c22f02120b9253cc309073e0cea52eca5d125d1b8e32286e294ef10fc38e41ab90de187c09b80dd035619e63fd859f0cf129d6395868e94e7141c285852f06712206440892e91a708b4469494d910207e22b3c5af068a253444741c7838e159c2e7491f925e247c25a4977845625da538c2a91457098c5154a6f85521882536c405001129ae2b7850494d3142c533c7190aa1156e1ec855b0b99299627485fa94c7031401a806a94bf1a643534a518ff619e633c816492ef077c4bb465582be153200ec01d0ecd0e762b58706838b0aa402b41a38c420ae415d860f0c1612d40e2826d0732192a054c39d07d9015e132810905c500763e787c5003a068c15b87c3091e24bc4518620805f036c01780a8803b00743e7404989a6147c27b401d8f8a00740d182b7043e110c0ef826b0caa24bc39787290d0a1a5c42c81f90482188401584930152199c32e804900ad19560ef826b04f21cbc39486850d2e2942024c4910926077c135892f0e5e1ca4342869710b207e4120823f0c3e012432a4a5d8e661b7c25b4a598c6a07143fd4a5789c2142a517c4370e9d19f64b082670cd304dc405401d8f9e068c15b801d0f891046437873b04d31cac497401d83be09ac49787290d2e2164120823f0c3e1884249801d0e5e110c135821f03561a140ef896104ce07e41348137082219a432c867d0a6e059200ec92f0e52216431084910926187c13581df0d2e08fc0d582410e5e1a143658443149600743fd86690152014c0fe8417024628ba134c1df04d207e402680a894970fec02684169473134c48041c5892207120d1c1a30ecd22de2d087708dab22dc30b41a383461f1224cc63b0daa12620d1c1a30f9928be1fc83fb0c650c9627085068347292c0d18324942f11bc2be88208347068c3e7497784c626d2427c43f14b5197e153879e89bf194437284f4876b0c8429484150bda211a14fc1a702b106b618186ac80f308540d6865f00f107161da84b48347068c114879108de071445a829f1041071610d882114ae05040e286e510b2187c1528a58838b155428f88448347068c0e2882108de22d414fc57d14c107160d181c5109e122c30d829f09be1aa42378a2f04c621d451c429f8472166c0ef861704c225dc2378961053e1a0434181950d2e1a9c12080a314ba297c50b87c694bb199451cc2e103921f2a50bc5e50bce14c41f683bf08ba0fd450b484f838a213c26f873d14b928be43a857d145d137e374868512c2098c26f484f8c2e09844b0868110b229720e2c141147207140a08a5d0926213c3e385770b0229863e5859f0f91213e0a0859b0472185c237829f032a213c3cb8a5f0cc9213e30b819504c2186c0a0859b109e1a0c35382e10f8e072452f87ca909f185c0ca8261027a04dc0a0859b03be110c13481f9009a1f1c52f87cb0392167c2d382e10d4e1a64120823f0152213c0b24a5f8a5a179252ec23913c919962d0879a838b050451c81c50576199251cc82108de22e445a857d0fca167c3f141c58886))) (q (ReplayFast.packedGroup 6 0x8325f4c1ed17cf07ac0044be5875e2f9417b82f3019e08d400d819104b6095c06180e703e2118c05c4be5875e065c00d80c9160609640d781ef03ae15c40bd46af859618a2149c2930d5d2f8e14685f90c2e06444b0804304b92f86204800897bf229c4548bdb887e14ca34ec2e10d3a07da4d0c28d13412f5e4668bd717b52f7621a887297b72bf430b49bd952e216c4de49478b52251c4734bd98b421f2a172c1c905c92f5e2c38aa690d71c9c269886a847b1cf439d86fd0cb208f429d4bd582e600925e9c4ab0c590a0e141828100352f462fa883b0a9a0a3c0ce83a30b312b86146897a830f061c5704bcf8446078c5604bcd8c5218ac0db8bcb879e00925e4c5b50b6e00925e3c18904f5258612e825701e225825e2c25704b205bc056801a978711ac233801a966f135459b4bc1954e185c0cd820e934b122c31545cd8aba1702289c7f3055e1e6a1f7c4cf074e0fba1eac19d033608421accae707790b7e2be854c853f260c2e6427d81f226920c2c34507aa0d62060c21f0a3e134c0a084f70dca1bb442588070cee1a2c5a285130426085c14f815903ee07ec1dd80df030a0b7c060865304f911c6238847500352efe2a8854b036e05e25dec54b177a153a4fbc5b313ee153c3148bbd89d22eee0da8178977311b42378aa7149126e619a85050a1227344dc4bb78a4a144a5dac1ef00112dd60778b74976702b412e4bb18b521dba5d7c2cb175b0b240124bab83a60bea5d4c0f500892a8e0078aa2877f0efc0544219856e078410c4ba780f600225d2c9230c152e8e30588a311352e860d28770973f129c0124b9d8bca2e6e0c581d4898b131408a89a30bcd2e662aa86ea972f24ec45183bc92c70c844b14b958d5a1cec3114b93924625725c8c49b00492e3e4518a6e971b16a45a14b8b8a620fac21c8acd046a003c554836f060e22fa4b1c51d12c52e260f0875e970f0e841c848e3843a238a5c2cab30c152e0e3c38a9b0f052e060a0878296ff1d843af8265160d2df607a82d096f7117406480b696f300542444b778f0e158c3c14b75807602da5b9c225054e015a5b8c7710eca18c43b14b6d89a62db25b7c4d312b52db628f850e96d7234422e80c9075612225b4c0d105452d9e2de862696cb16fc3144b2f83761712568cad10e9d2b262ae85630f9216cc3e54a9b8ac62a6a2e1c5231591170628e8b2e81bb186406e437f89ce0dfa241c5c10046170a23fc47f002e120a592c563130d03760fa80dc86ff0dfc59249c5861a2712590c4d516412bce1148af295a308ac568413d845204f24fac3cf13e923be26c88ee873b147c1ce4b638b52187a58dc4e916352626271898895f7049457d46638cc61b424b9c003029225ca48ec21d12392d860f785fa96bf123c25a4b5d914e110233ac00d0cea242a5adc52d10a12d6620585fa857f09ac15f4abb84ca2aea5abc26b0c192cbe2698b2e96ab04940a74b53808e08424ccc6c90dce26625a8c00300dd2d3e16386289333266420a4b4d83ba085a5a5ca0910f201aa5a4c00500d52d1e492861e95472aa4551836e968b134c2884af184562bc25a1c2af09a6147c28886f50e7e187a4e2c32f13892d0613b860e967f0c7420a4b3d880e17ea457c73d0e761b2c39584150c160c5c45743bd84ca18321d9c3b3077a1732185c30b0bf52cee07f84b686230c441a64b39816a097259bc55d09e929462b18a5092b315644ac4b35861a0cf2599c9750e162cc63958934965f0c845284b2d861a0cea595c21f0d4500fe01f803d0bf52ca6050809f00660202593c36f15460dc2592c579065a152c1e6831496470a2c0f482569643155c29c4b1f8f16239c3c24b1d8e8619141704a5f800a01b2392c2a703c21c9452f823e963705dc2a84b1983d2082458bc2870512006a58ac233001d2c4e272850a96230ebc06a801a947b0ff451e4b0f88f225e443a8b0d851a185a472c56911c91c16165862a8adb138c27280088027004c382856c9617077410e82129613041c25b430f86e20c3c1b64a2b8f961df45158790960f1dc43b086b10ebd27fe4ff877c960b0d8c4614b0381aa032412d4a9b843e2a6a580c3ad06752bfe1cf838e95fb0a6c4bd4afb831a05e257cc0cb05ed2bde067811a92c3032405c484587662582405c14f041d04ee191831b02751c1e422870710150a7e14f8510951304fc405c139101522062988af490bf014442f484d9102213242fc5290642217c5444af5887217fa579c26303be1a8a544c141151217bc4234af195a217c451f4aef879e152a576c5bd094a18b2575c1c904e6261a574c2e10c1a2b9e39586a695cb07941fd86ac86330c644054ae387ee105a138c1c907ba174209ec271027a07da570c18305c1284e50985f295bf06ec16c4add82ea0b3412f4adb855e077410e890695b31a441094669827a19a246cc21d054e236256bc59f0c3d2b56074808095a70c6c31b4ad184e601440fc8685159f1cbc4a14661846e180a044c0890cc2085a566c5310c0d2a260a0852915110afe4a6860c81c30afc10a80e10c412b2e15f80770429104621e84108d3f0834174820e8b4f08d435f427b8c721a7c13d45278a4e169a564c59d09b218f2563c1b303ad266e15d899a958b12743154ac382ea1532560c2af04252afe395860b0d921ab427784148dc303e4079825a86b7) (q (ReplayFast.packedGroup 6 0x100422f82d31859322e0038c8b02d13276228854b079e171a582c41f1609252e01e811d09f630e428183ab180205a42978a73002210042358425083e17ec1698c9d0596252a64ec2d116fa03ac04d866099371e043c387770e8e087c4ff887105c932265bf877298031144312854a9297252c434802482d3101c0b442d38bf6276c6004169800a0e34650403d823a140c1d5816901f200f42968ca909361194012801b036a06c40cf8c7705260b4a643c01d0f153146232801a807b047401e8329000e00140b480f9089e13ec24e84a50bf6009463181f317e621245d6c7cd06cb1e8c3e287c916661f2a01ec16901f20d9422f8c5106ca107c212846b023a0cd422f816901f2113c27d84a50c0600445d680f9156200f20b4c169000a101c64e4c1b8ef61f0406e876495771eec5b187c094ab1dc449a876e9363034c06a820e82d30474281836508be10944d882d302d230b24d8c36508d6047420084fb193e17ec4a5845d1836259234fc1bb0c4d0d9608e850309f60eac53942d785da133a0b4c69f17ce07b434f411d823a0d9407c845102d20b5c5e587f885af04741b2845102d203e452a8bc3136211a422f83ab067614c455d84af05ae00241e7854f15f6321c6194abb81f2202252ac3ab117e2cd40038c8886cb047455d8c9b0802117c212846917860c9c1b28531195e008400f80f501e2323452a8009008a07b46194caf85a62f0c20082db037629545048cae936305b401284e9136132be65a82da86cb047455d8c9b064e10941b0836506c60eac1ae8cb905960b246574cb98802189c0dd82d116fa180c07580f1013608dc22e89db0a8632de4e58008994b098c6524cb5987205a4004807f0bee11640224cb384d609943b04cb1808a0022657c8150e220092656c4d314a1326e46888bf000a101c6504c658f061a1c3cb4abb87562aec19f411d98ca117c08e8c9b195303e46284bf383762fca64dc11d18ca2f0c234842508be0eac15283170a3232a41938c9b05a608c41498739195708440a2800899530eac6328abb880229e455d833a994f1f343e58a510f8d326e00e87850f061e242ae8c9295770014650411d98ca11a45e1841f084a11ac22f84010756326c07c8625094a318c0128603183a06d40d882c90bce047455d83270a652aee18b851906760d9401e84eb0252067c1308abb194b1e243ce86b10fe12aee621860b15061cbc35386e909e61e0c3cb8abb0fc900f62fd8ca5139600f46514ca5801202040f58ca3813608da64ec3091941326e6328401193e11ac64e8ca30c4e0f2464d4a8398862a0a651cc9f00493286648845c993f0084078896508b93276632846b0802008c00f89651937117448980b698cb0eac45f8b3518ca101c00380051933185c553894898cb0c5c1d588d1189e22fc19f8c650a3214c464bc7cd18860a946494c95899e0bb43014c93983a182c39787290dd221644f184f31852187a632c0051922101c28c845d01f218942528c6500492a0e373872b0c162a0a648c0c901e202da647cb17041d2b6e3cd8adb0ee1307e60f87f2991b14c42e34c8b81f232264fa802482d306ec0b48bbc990f0a4c48bc1ed122d321647387ec99071fbc3fa87b10fe62ccc3f0453783be14da640c3f307a10e7e1cf8309067131fe2d0878698fb0a4c118821098f71f7440987da98f31e243fa80dd0ee531de3e7877d01ba1d9a63ac7cb18e715643e44c718fde15643f94c6f80460b42636c5a90c4531ae184800898a3314416d49398fea24e43f94b8197021d7a634c0610011319e2d487ec98cb06c416485e70f9a1f1c3c889d1183a315a631c361074a0fb2630c151033d317e21587c498bb02d40044c5b84a217ea62cc009061a17ea62bc4f3104a1df439883bc98ab1f340d287ca95071f9c3f68a830fe1314e00f8c51804612ba4f1c9e30fe9313e1b083a5067d31363cb82730ed927ae3f487750f3e27ac0ee821f04e61a8a625c79912e21ac2621c9d118861f9a624c1ef037205c60b88132988f0b3c0124c458916307461e8c410c421cf437484f313a2310e3f685570fe131063f18b63187f240c4734c3d8fea1fbc3f989e30dca212c4094c3b97b2187a61cc1bb036a1532592c7f50fd21e2c3f7879f0fe607242ce8265164930de0f086b4986730cc61ac01d0f1130ce00e878b0f0606943c3417d802a05f2618c4d90a2130be26c87ba985b00743be4c2b8dd21f1c27bcc1d09ee279c0a0876e985316a43f14c2789e61f1a49cc7e10f621fbc4f1893912e930963f38773018307740604c238f961f3460f8c21834a1f1a60fc7e915361dd260bcc170f99307626984d90fc5306e1e4862698331f143d9842d0e9d305e3d987cb12b21f2260ac34907a1304e1af83a5067127ce4f98651057a291a608c3af0a952ece0f4854d0ae6268c077cb17176500ee077803b0101303e0a0822902b530360f8825e981714ec37e86f098130a6c2c48616980f179c0d78b9a980b1054601c3f70f8510ee1f5843a83cf079c3284c0183da00225ffc5f704192ff62ac8aea96af2a5c2ab8a808a6f09ac5ab853704812fee2dd862897f3109c4e6806a97ef12843134bf583a627e417b4bf38362179a418c3cf01f220c25f8c5e90bc6065c0ea4bef871a2efa4c3c1c9130d015e13280570d4e2fb6395860e8327064c0eb4beb8292) (ReplayFast.packedGroup 6 0x34961578798931723d42cf898a9a471fa40608774924729844914d2183ba170a68fc17704bd34765c68c418f2e0abc62049e783d217ea470c9e70c7e23825c6c791171a1f223ddc78f171a1eea68dc6f3102524b649689969a331fd43f9879f0fde31c44c3c59d130d05c60b88024995b2c6c0044c658a96334c2e3433b960a316419d474398ca310219dc33b0756331239cc743143a338a19dcb050e720cea655c7cd186730843e547399a362c142118c33195a34641988b0504620a4c39c842519562f0a656c423160a342467b83170a3232b267bc7e70fe21e74674c5a1168532b668487cb195a06943c14743990a1cf43a186e90de6191458f8ce913ce33da684cd090fe9346e58287109a332c1445f4cf7856e3102582cb0508d233da68bc6f31a2b239c3e44c7d8f161fcc358879e960b14b428184fb084633dc19b8b05084a31f46824d1397121e243f8877319261684401821f120d341622f8c2c98fb31f4301821b1a0a34463e68d0914c2343e6718d0d8e7a342e3488cdc9a131e2c3f98a990f3d341620089cb1a07276c0044919887a21e2211c42308d2185c1d588bf0df6066427d8a72884700f418b85190846340c19d83631232180c10d82310c5618a425384a50f9a3414683cb830ebd341668287e50ee205044264d0593861cbc37486f31a0213dc40987e2923300f421189191a0718ac67dc629094e12942dd802492331f3418b8519123232b66568a758f3625b453a8686995b32b466cca990f2d246628c87830f0e2ddc3bb84d309e61b9c38589190b252f9e4ed8c68884733ec5f387cd0efa140c19b8423007a18ac25284a70916282427d852f0a5a2b1428c845119b21f2c3b3892f0e5e1ccc37986df18f633fc520874e99ff204c3d5442390f208c4149842304212f9e67d840109f614b42fd8be70efa33fc652877299ff33fc3e54d018b7e009267fccb319fb1ac43c84be793962f9a67dccf7117d33e63e687c7195a1f2a67bc52f1185317e3d18c5f0f653296652879c99eb083c104823300d92e3e5c7868699e71a1c451893a99e3168449d4cef8c1e32cc3af89430eed33b665982b30ebd33ae3e689718c1e182c4b885590f0e1a1c3cd4a31946224ea646ca6f0cca1872642cc8512063232674c7850fda1f6c3cc81c50ead17862f082f898b718842d48c5a99cf15642e74ce58f0e03743b8465f8cbe1e2a668ccd10c39301e603854c99c71e4449d877c99c307340cf4aef87162bba0b2c243048206a40b24cdf925e1df2159c2730eed058e120824305660ad40b187fc99bb1df43c88cdb854e27fa57cc0d115f13366669802499af0a9c3cd40338066002266ac2a70f1d334e2a581b70aa133462d089e10f0d333e00f85c6999b1e1c4978770999702c40044cc9834a1e6a5c8c49f1721331e157877697ab13a45ea854c82db13a40b6855080bf017c0044b8983ba2e2265cc9030c45324e15b878895ab028439c8ad50139278e3f487ef0fea278c31f895c991b1e243f685a9100531963c182a90f2d0cee1d5833a98b71e14154879898b311a445f4c4583a2179a388c45f117d0d865fd802486bb0a9c3cb411d98ca183c4ae8970807b146415283ab007a0d742038309060e0c345e58c9f023a140c194832f0a5a0d842418711002a311401282d9025a0a04244849b08ba0f4412983d3033e06fc3e78a610c3e1cfc49f85d10f9531161528cc304c20924146845d09161f3430788918e52216431087ce8e23101c15286fb003602b4232845d1906122c310873d0de60d94642411d807a0d745e58407193e0c3418482a5062e14643888469023a310c1b08c930f992026245845c823b00f41ae8407061a1c445e184251796327c1838309000e202444882d905020474657815111e308c4105411d8e222f0c01e835d080e0c345e58c9f06120c1c404889105b2074c0038005023a3162448c1b10bf632bc08e4809859a32e44048627078a0092388c03d06ba2f2c2038c9f061a0c241d58317067e14c428c840706c21c44152889111e1254624d83d091e330f46218c1d19262a0c3788c84912304b414682d9198632bc2fd4711854a1bec00d80ad188a11721b0c4071012316a1aec03d07563314478835d09f6140c539840117862544650435d91e20eac662803d04720a9418b835d067a0cec200846917860d840b78711194217dc274889108b209741308b17184a307c4928c3a9123153c0dd8c8d079e22440044711859a0b3c388802491e30eac01e88f109f6140c5398401192f20742fd4951859a0b1c0ec811d0bf523c61d58cc5007a08e418b8519067a100421284691786310c4788c9712a230941b9860b183a1cbc39886e90e0213cc3f189e90fc923c60f48c8f028a23c24a8c2cd058e07646638caf12a217ea657c1e9195d331e08e85fb09d605ac416819f094a092422e4cc58a5a14c419d4cc3836a06c40cf4cc18ab21e6a65fc45d019212225e5c30d0612101c2a88c390ff2094c22e80f917952026166880898b7316c22e4cbd82de154265dc3d1004932e616682cf004a12942dc83d0996b0b6464fc0f9193d32be0f78150995317dc2748cb08e2312942de8710991f07a46474ca1987205bc2a685510716171a645c0f50049252e14686d4848b1674575411d849e09140cf403d8756047427d8503007a30e44a58c8b14e6)))) (q (q (ReplayFast.packedGroup 6 0x191a5bcc6210c3a16842894b75862a00225b5c4a510552ce614686fa960b239c0ee882915812b0e42c8b630f912ac60f88b389517052c37d4a83880e29561c683150a960f3463249e3914a187a1b1c1e9016a0d8a244c0b5153a096422e8bc312e203541d08488932f1cac4cb41818e3206040a649d58b6e2b0a4b8c46118a123461c585b50a951d0e2d886528a072a745e141cb8ca619fc0e54423870e00921f9c01916f10d8e22e83a1162e0cf6494825d036a05ea0c0c19904b5028e20380250166117201ec423007a18ac1b188210846028c1d58181067a101c47088d108ba11bc0028b350a320fcc05b802118ca2a2a27dc7430fd10fce05183ab03020cf420383631042234437d8609166a0c5c28c8239197a17ec0f48d2286c70eac0518181067a101c211803d06c62b145b5436387e6028c1d58181067e0cf4203800506c6313c468842316d6117423280b701ce133a1f9c0a307560604470833d080e2cd44688423062e14645b58465003632f460e89e31506298454f4181884600f4315897108c6028c1f98b050846101c237830908ba0eac4708821000a02dc00f81d9000e008437d850309f631940c0819f154e30b24b8c3f3160a0c2420380a308460eac01e8971158a32fa4b8c3ab0846028c28183f3160a101c184832911c2001c00284fb007a146422e80c9016e006c2448021003e039c632818112e20fbc2fe82f5032a0be24b8c1d9033e098463e8c8512e2298439787290de621643c8893b163d252e15b865e8357119426481ab0035174e61887c887e7108c01e862b07e517462fc84571539132e3db83dd0f410fce296850309f6028c21183ab007a14bc539839f000a101c183845d019202cc00d8cbd12a2252c06484830a3212241f9828319c200941e883d309960bdc3e581bf0f9a27542e885d314c231c24eac70b0e5624d43e44951962e07a467a43f38f9a1d9c1f9872910b21e441398d190e73298445543f38c1e182c52a833b04e6330219dc76f12861e62061c3e712a1028e211803d0c56108c06180a308d211ac20083170a320fcc19d800506120c3422e80b70042319460e8ca687e70eac06180a308d22f0c212803d0472090c61140c388be028c2348bc30802108c1d5803d0a3213ec297832f07e60cec4ea8ab1016a116405987cd018600240b381ef04ae098430787cb0e5e346c3e440c389060d2465d40a388460eac2968cc5000a14c40088a7908be11a45e1842508d6107c200803d062e146422e80a301862dd405b8021003e039c63185c9013604dc39c40c381862cb668e87ce8487323c0f4818d1a65030e0e9828305ee0bcc11a80c2814714b42988a790802108c22e80a307562cb4662845f08d22f0c212803d0ff220446698cbd0b3616d42ed815f031e063401280e705ee2eb4107821104361f340ed82431a1a338c5c987908487183c39488590d2e338c121878a975b30d46438cef1146338a4eaccbd08b227525c9c2650f152ac622e8d41153a07c4635494183a60a0c0cf48e18a5a14c419f46dd831e15422e7c7ef0f3e1e2c409882912d9113e141825a88472384227848b075600f42e78ac515621bec23488211092185c3148261051a063c2cd842310220c342fd81db0dba0cfc1b1860304361f243e587c70ece155c35146dd8a3214bc3e587b30f8a1e8c3c8890907ba07244a086dc9563238418b851919f200f42e78ac5094e1294470845109f614bc0128cd317592a2e3e78b8d0e85173e2e788e10916146423186fb15620c346298c9d12731f3c3e58d170e7a2a2a2e7c8e109160eac2e78bf518a624e459a8c9d187924e65fa8bc315620c9c2e788e109160c5c28c89dd18b61f3449c87c914c22e4c3e34ab188a600f45584c5b88a21fe42a7816f06752fd62e788e108a2122c18b85190e220c345c88cd313c630746938a830e75173e4708451091613ec2e789dd0a9630f2558c33b13ab350440d8a9c8b9f14bc27d88e108a2122c1d5803d08be119424d849f09820ce400d8c65004a001c3e784831a4e1cec39585cf19d6073417b8155031e06f22e7cd290b9d238601e8cfb0a5a0eac298833f08be11a45e1842508d6107c6628007000a0044229848b007a0c5c28c8c531a1e2fd40c088e113aa21e4558809b0e71238662d8151003a074c0cf8c3504c223825fac48b04722a740f489e31a6e0a0c5048bf49a1f14b41d58531067e117c5e18425165a331401e87f910222bbc2cd85db02de063c0c684af01da0bdc61682110436343c3e74d438ef225b43c6487d90fa1cba6a0c1ef02d6097a69fc06d0e59309e60e8c26987b0c5c28c8d3f190614bc61e4d3f9a4e1cf428c8d16984f1ba461345cf800e146419684830f9e055400d8d3114c2059c39f81bd127e06fc0ca87cd04ae07a456d8c730b9d34a6281832d19c30a0c670801a8e731ce46944c5b9a521f34615873d18b523863c288e10f0534de69b8c2496972be45a54d3d8f4634ee217874e9a731ea43dc842f0ea934de615873d1a5f18742d48d2e86bb0d743c14d298f161fd469482650f3d316e62d861c9a6b05043b24d33962e095a657ccaf04ad34c63108d2f11ea144a670c16719c134be44d87989a4734746914d2d8de61442695c55d0f9104c609885fa8e1307bc3844d1f83de347a694c7e90fde23843fa4d2794c21872622c5bb1889) (q (ReplayFast.packedGroup 6 0x1a844f4855b0c6e0d14361837a8573187430f82b907660aec24c497399061f2c3e487a30ab2298414f83dd0f8918ee31d87cc927b07ac4b9463b863e042c3e787cb175a2a0c3be85550b422e5c2708bad0c7629544ed893c8c7717e431d82310f212a0e270850b15062d4e0a4893c95ab1e8c2b18631104a1cc41de879094b31c14012499b834a1f3a3a1c321186d0a7e14f860a863f1f34085831f0f9e1d0c28c8c430c4e166c443c60b10e31cbc41bc6f30ba520563e587a30f66158c2e047438efa1f1c085831f0f9e19b43e585630f220ef4397869104463372336c62b0c4e18e616482cb10290c7e655810b906e22843e787cd106e2284085845f063e14b4298877d002200742f081c58f8a1e443a781c510e225b22f0c067046610dc56a431f8a5a1f1c29887a30efa042c22f851914121f143a78431056e0d6c113831f13fe1a3c34986910dce1cac37a873d073a29fc31c410b8a5a042c3e3450f8f221d9c11481df1201042e3be810b0a62143c28c87a309a61ecc3c88321180e25b462b83430d1e15a4373872b15ca211c5a08a888a1f1df429887a30a32143c04fc531002208d408b843d013e133c59480f50bc1143e2878d3b0f65143e3d9874f08330c841ad4219822e10f404f8b2901ea0bd2091c3210246076c32886e50d8e211c5a9841882470c841058209008e04d4443410b8a6235c43be851902161e8c3e2879104ca0aa409187b2821735c43be82dd01b314c43d187c50216143c06c872f0d22089c5fa40d98f8a146410c84d30f8a29fc675853118be146437388e501b1143e26987c50a62317c28c86f10dee1bd4373872b0dbe1cfc4728d74821714c462f84d30a32042c39787290e661ba437988590dbe23944cd87b318c60e7415b8a5904de048a085c51902161bc410cc73b14fe33ac30585690c71042e2988c5f09a6146437388e514fe33ac08580d98c721d0436f873d0d22143c24984b701b2086231cc99b0a1f134c631850f068a192a085ca7f0dee1bd436f873f133618e4336810b0e8612da287c50f0b5e192a6baca7f19d61d0c0d14d718a5a1f1a41bc7cd106e35c43e74d73932e1bc26b8c7c90a3214b43e385a9132e35be37885d286b7003415b822706b513de19084f69adb0adc3bd44f3983a1e8c3e687c90f661f1c50e855d064213cc6b5c6e51096174a50eca1d0f9d2ec65d8877495931eac2d487b0933330a43f448378a5a14643158b6b0c4e166c2dd89990802009416580f108ba0dcc3be87cd0ba61bc437c86fd0d2a358441b8d5093332b24313852d0a62146462f89989593117c3138b6b0c562ebc29685d90b7614c428c82d101d6133c21489998b361e8c3e687b30f8e174c564832113321bc26b4c53d02653046379851488ab17d422a8c11137d359e2c681470a1535961e483909ac725b43cd4d6192da1e624a4c00709c625226afc59d0f9531be0108c6e816f00840028387016e11726aec4d30ed9356e1e683c916e93566010801f0b89355e0ce820e99971194557416d88ba05b46654c3d87e630f26aac18d1021352e66f8766987b0e3461e8bee89fb17dc27e8208883b138420e4c5b829200224f4c4d913d131162358bc3155e293c0c6854c8e370e2c38d4b778c16183c5bb856304ca1e6a608c3851821301e4b68829176d2cae16789f7801212e620484b891a31384468417989c216cc2b789f71a9615345ea8c07026e31140bc441d8a9a2bec285423f83c209ac59541e793462342091c4d30c1e1cbc3748c5b0e521a5c365842b0642211c2e08415083a15ac2f883f9048208fc05e812303cd1956132872b0d320ef411f85550ca925764ae87cc9aa7114c2814d5192da1e5a6a7c2cd111600226a6ccb30c19352e45084a507d927de00b801913ed25562fa80b512aa2ac26a4c54d0bee097a6a3c015178527de4fb801a8e43101c3904a0b8f9a1e44343877c93ef0e144fb45a58b4a2d121a3ca0b068d3516237857c961305bc558413b961204ea6a0c1a50fb934de0bb813299e31fc43ce8cf10f1134ce06580cd041518be3de81a50f7d02a62f380a90a9d079e3248a4303ce18ba694c573198933060a78129024a3302691c1ef04b9294e07c8a529a3707742698141043e239c68cca450de1345e0da82589a1f0a044b844c583a216dc2624a1383c2284a686c28305860bda522c6e70d0629143564cfb800601b267cc28d02de32f42fb825c978b0a0c5e24ca799d6329a3a1c491092629fc65386490e86187a675c56b04da18325a9c13516a52fbe00384e717dd3386273838d0e3533161c28b1a9753034c00d448983e212245d48024998303bc1c28550997f139c1c688d113aa028a50dc0ad08b903be0f480ef00351b162fa8455197904063628100911713a40f7888a897307c424443df873a15ac50d41018ff60f7c08084b88c7f15a450d8c5a84eb0e7431f8274997707a458b8bc4994f29fc5014c85835e153a13ac56b04ea1832390c4e70e4131f624884930ff62d0431a4c638b622d125aac18d16a9316e191856909e50c161dc8305068d28ee2d78a3a932f1cac4ae423d8e7608f44cb4c5190061e1a52ac4e1071a295461ec45d01922aba31dc5010c7530d6031821087670ecc1dc870d0de623ba49ec823127a0022611c26b03be08fa5fac2b713fd040e081864a975b13fc01e4b9384d6) (ReplayFast.packedGroup 6 0x1df40058711129210fc4cdc2330c0925263a787c50f22240634387350c8a2dca477ca830d0d1c463be8711003923b626c87c8918308cc53b485f819e03ea3a4c2a70e911c4638881c5001618043158627109e13ec0dd84e1046e055c42f85f90812101c00481491ad2141a42fc4e1187a0b4a388c00b0bfe10fc0ffc62b038a002c30086270b760b4411b817d8c56002c30086270b7216ec450815703fe17d42fc8409080e00240a4884302fa04ca0ffc0f1193e11741d0839109c617ec0ff8508883311741d0839116a625220e2c7cd0f8e07143be435b887a28a20e2c1c508320d6c00587110c0e1f2c4778ac50c4e0b2416b83c514b11c46259800b0f96158c42887670f6609ac47688c088770b5c1f1802488331f1c3be84190f660d6c56a87ca8833071421c83d5801617fa1adc1c51202086c3d9835b171608c43e38b890efa134c3d183d50ecd0d6e3be87c7038a24043d9800b09a610643c8826506b608cc21d850f0f450d6e3c8800b0e9e266c3d1842f0642147442f835b0f9d10ee1f5843b012e2aa41b783070e21266e1f584cf019e04640108aa28833071448087b3096610f43a787911182147442f84190f9d217e153851d04362284313859b14e92056116885e883310a420c88c08f2b2b14318cb6b175d18be10e82210e9107163e681c50c6218ac1528b071202086c11882351a0e1e54683862f13860f6c39747958f721d944e087bc8c631f34583863113350ece1d987dc8c632c1c318821b15062dda318c7c70016181458388150f6e1e043ee87950ac60ef439786e90c62230240ac00b0c0a2c1c5c0843f10292e063be8b0716ee1cd4322879116e61d3a5b8c4d30f8d2c1e0e2862b16d62ebc3e681c50016180410d88a115a30474541cd0b0e5d293e3ef87d91a821f82317cb890ee21d64666826b044201444a644f98c5e1ee2209c659159d031601a80c500d907f60ef8cef19662e1439786e90d0a13e420981fc904f076c2f88827041508f65688790838b002c11e86010efa007411981c492ef134c1908298838b1f340e287ce8cdf0ebc33749018016180234ec51f0f8d19be1d385ea87ab09ac480423d985a2144005c23d08d2002c29683d5047a1b5445c8bad0df6066452784fa816f1d9c3be87b30f8a1e444bb874e801708f42318a83047a0f5431582a516e214cc05b84fb122e11bc524826100162c1c21f8cfd1935002e11e83d50c06086c5418b71016e189c29989170c5631bc27d8b89054a166c28c846d08de05a41f88a49069a31641308369160e002c3378b810d3a1dda337cb07122e1ac4337416d82da17d42a8466f8f2e134c0a0815b0cde144248bc7870fca1dc43cd89171ac52e5e3e387670f222d5c3e44b7f8eda155c3b7491392262d4a05bcb710a660f5411e862b0c4e2084463846f142e0b2c59783c50df618540cb8b7f0bfa08d40078369117e101c05b4b7f8c060bec21f811a96e32a0c11e83d50c4e18ac0dd8531114222d4008846d08de0b445be80eb01e22d4c0378b710bfa328a5b8c603013211025a9c0050812359422e4a83847a0f544268bb906f613ea2e7c46d0df62a9c0cd861687ab08f4231823d07aa30b445c852d175a146454187cb0b9e298441b873d164b200c3be4a838aee2a0a52ac6d508da2a9a1eac23d08c60f5214cc29908290f56616823d109a1f2c52a837b909a2084118846f052a1bec5ef819b07aa0dec1044a558f221f1c67487ce909b302437d469d83921a721bdc03700d90c7e152862a847b1f34085831f14aa08f41bd8ac50c4e166c1528519109a1d9c10f8a758ba620a44ff484d975a1f2c3be8ac50c4e16f453a84e11996142c09a821f109929d63af8baf19661ac43b04a2b8f222ff43e4437b8f9a042c18f8a55047a0dec53a8a2b0ef91c5638a8b0a945719b449787350c8a18ac1528a2a94eb19b45bf4a55821608f463b49a98b36189a4cdc2bb0fc925ce6528788922f218c39348ed91da18c2477c99b0f8d1e0e67287f28d871fc42d087f48ab7008466744fd96e21db215cc3af0b3108f627e82b9175a08f40858bc30296293c2ad863b846213ea27ec23d0572351c08584fd0ab6086c1188d108ab708f415c8bad1786156c2108602895b1394256455b82962ffc1ea850a89fb2eb45578a8286631f1c62a87ce857308f40858533086a0ae4198887909f718ac3138c6f165d0cc620089db09f600f419883270b3206740cd8917001113ee20089db086a109c030800902d218aa15dccd90f050ae611e810b0a320aec15c823109f90ae659284fb14c233dc0d282b889fb08f40858533086a180a1fcca610b3a1fba15dc10b0a66100415d803d06620c9c2cc819d0336245c68142bb821614cc21a8401084e01844ed800913b20804301423d8f9a08f418f8bad02160aec1bd8ac50c4e2cbc637846108ca08c443c8293003613f40a584c91352142a1bdc52f02160d9215dc23d063e14bc5d684e10576189c2de834b0e42332c169850b0812316a15dc23d02160c7c31385bd0b362eb415d852f0a3219b43be83b306f62a643c643b395321e521bdc34b0e4213841ee829f0aaa2d4c28542bb8f0e19b453a42b98fd630fc628423d8f9a18ec18f852f0216146422187cf0f4625cc3e58a6118e612cc3be87b30f92136415c873d0e761cfc11e86f30dfa24fc1fd83f911de))) (q (ReplayFast.packedGroup 6 0x6d405485550b821e8a08ec4ed023a1cbc3488d610b9a350a471c5310c02086c47185b30c520b440d885e50aaa25be3e6895b9506182a471c7cd09da2b42432c51b0b261bbc28846978d222b02017c77d005e118c34b482185e2180a34bc0b7005e1f3424f849d09161a5c388c0dd0f9d1a5e13580fd0f661a5c0ef87cf0e9e278443288d28d2f045c11a843d123618ee0088b2881fb1f3c3c88b8f0f9900be05b80fd0efa00bc0fa801c805f136425284a7030e00ba207c8b9142e30720c3c7c902cb281c012402f894e129426c84d309a200bc3e387c9004a15dc2df8c390c5100be3d9877d09ba136c26c85ef08861f143c88a0b04c61cbc39487350d0a1a4434b8645123a238c46c82a7043a061c0838165005d08ae2f4896f0bc907f626881fd183a16cc2b88c010c5104ee1158bfa81fb02dc24581f502761c4407e87cf0f96168430e873d0e761bcc3958d4b0f9a22e44bf87c681fb1df438884a5094e1ecc2458821046a00941648629036616fc17c82f301fa098420788b90c022f6c301440f8f921f2c3e287cd0ab2184431d8a5d06ca1cbc2078a770dd2256c3e34a0785922d92410c4a7094a122c503846f13f2009441082c90c5206cc3ca82f6940f30640ef87c50f9a00943a7826b059201444978a5d0c521cbc07e81b30d0a286417c47118e221df248dc23510c710fc566471183ea199c00e467b91462782333c4a5094e143e01282c917f504ee09d877c87f71c9c431896c8277281c09d877c845715bc61c413b83ea007405b813b045607f43e6422b816e1ecc0fa822b02f21e443e383a98f46098c287422b894e12943c881df04c61f14012874f045616ec48d423d832a179a0fec52d0e2217fa0bcc5310a8504ee3be817909161ecc11e813b0f96337c3e287910e5e1ccc34886df12121e8c53b821b19b504ee0fa87910c761f2c1fd8cdf0f8a1f1c45e87330ac607f462b86df081e04ea0fcc3a907e105e63be848b02f21f3c5c7879082f3199c25387b3047a05e40fc8cde847b077c11e4179909e05e2333c6670a5a180410d8a8319bd199e08e81f98e5e1a143c887270f8d05960fc8636805f199c33d802f02c907e6026822903f12d7602984169477147c51d47078a3e1c1a30ac61502592c762bf8cf89027148c4094a3f89ce28fa1fcc5cb07f1287e2348a1e962330244bc416383c2058a0bcc16d02f126d630c8d30891302d4244422b845626d238ac21d0e2919d600a8970845b08b433a409f813e0d6a582c22916090cf60f4833c835711840d54b0782ee2f4230ac61517c92bfe00c8bc0952b07a454a4ab389c23112550c51f18c5250600c8940848700641214a3f8bea32a20b8c1ef02e120562178814857f077c15f48e383ba238a4a7c5bf1a9d252e251870492930fdc51f462f85ba18ba48fc4e51acd23460f58bea90070c2457f4795833a2c4231dc1df156624ba192c577064907162d68c3082db15bc46840b7838a118c0b681c5177202da0b6c16d185902de0e2846302da0714005846d08de1bec31d88b90daa29542c58199154a143427185ff118610fc05b463b838a18ec0b6879506f61df440188c784461e42401c94b0f960fe4318479582da18ec63b40b78efa252c05b463b838a118c31d47118daa16043ca84e30df606640ca8967182617aa31dc16d038a21346164543887e17fa1c8c5eb13560fb20c7c2b70f9d05b60e2800b0c020e440b68bb90c7505b60e2800b0722189c31581bb0e22285c168846d08de1bec0b48a490afa09840c7816d0a862a9448b8cfd0ef91c460e2800b0bfe0e44300862b0c4e118c27d8b2f1172208411a88c7078a0f241d7800f08820dac4898c9118b2101c22e4391838a22d442688a100161804313862b03760a9416880f1072217d41fa879504361c423cac46d0b022a92388cc1d08332e242f9869513fd0e465b588a108ba1064236846f12260e4443a8007062632620ffc1ff0eee1e1c13981c90e2907fe4a78d4c804f16843be8647100609b4137873d0e761bcc39589350c161f242aa856509c2141c326814b0a4614443508bef09b600240138636838b002c0e2885103fd18e61ee891e83ff07140ff87cd00160d6c5c486390f661df43e587670e9e09ac028822103f21a0442c88070e221f3c2d088028e232b1415289fe8c73002c1ad8b890f2a1ecc3be87670f9e1d3c15b826b00a208840fc8681100e27fa0ffc7cd0efa07fc31c87cb0ece1f3c2d08b928c7307fc0e2800b0c56189c30082a50c72086c2cd86318f96148c53a41ff838a30b4318862a838b1f343be8791038a07fc3888949154234241118265056e1f2c2d081c9163a24ea550c94900161df43c887cf0446342c15482650d521cbc39e82e1077a187c0df85551541266e21e899a92932b1431381bb129205f41684aa98a0e2a8e09a891c9293002c2ff8439158a189c0dd84fb09c2332c2828507073e2522388c71103fd299e270856f0a0a141c1cf8a668c5f18bc11287448e23002c2ff8601087a08da0ffc7cd0efa29643be800b038a1c445518aa903fe1e443e78ad5943a33ca554c4e10ade1414283839f029605245df4aa3985a07fe0ff877c94532d742ff41ff945207fc52cc7cb114f2a643c841ff8016229c0ff4a298efa33bc39786910f221d9c10e896a9083052442049c399a6252657d85508e23) (q (ReplayFast.packedGroup 6 0x156459989350e5e1cc439486f30e0221644fd88f5187606a424984910cae1acc0ee8651060a145a02ac7cf11721f3403d8055178a0a9413bc21f1099015627087cf0f9616842fc81ef03e200241c680550aaa2abc5d280ad101109d65aa8256840f0b1c30a407b80f6208c1bf41e5846a29da03dc579198901561c6893313ba152a018c02700621e4402a840f0f9601ec3e381e50f92173c6218d5f12ba1cc449f859283cb103c5dc82b908dd041e323802480f7009c02a803114aa104c3e487cd0f8a1e4427681e908861f2c1b28559166624d446087310e661d3c60c87010dbe04244f484b706e6122c1db82ff182e0fd425685fb08ba138c62e40558f66041c3e687cf00f61f2426c87910f8a00c40fa82af16c61cf439d86cb0d221bcc3958ae50c162d042af85610c9a192432e8bcf0a2e18dc52182fd083610542168054820f01ec3e7803114aa04065c687c680f71f3c3c887c50f6600c401384c50f9a01ec3e384d3034a147c13a8b43044618fc2d785b1020e1cf439d87410d221cac36f8ac1168231f42f8864d0c6a07942158100820f0abc4ce889b0ff631f431a8735020e09dc35541e58d96196420a81e503c62b4a03dc7cf004e00c4262879103d2138411182af109a14b40b680d90ade2604535889f0a0e0094059832d00121024103807b040a27ba196c32d179632ea426c7cb18761684291873d0d221bcc36ac92b0425131636a84c509ce28a236ac6d5109a13a450649878f3a1fb42ce88648fc71e5c3f387e30a46261a2e7c1e90516185c16a86fb0b9e06445588cf49517298430f4a818fca1fa42918c40930307a4274817714d62ecc2da8025016609746948b1684fb02d42fa895514161172103c0b5081207a4010807b13de081c558827d130127be05a8409008a27bc244407b80b201ec0224a6b8b6e05d45d94a5996aa053c0cc8ab094530a2c37d8a1b9612002250cccf70fe928360bb800303d20a2c591825d015a15f467a8ca11981282e1c28b16930302d420481e90972117412383851752082a262c1e90bf613145f045838b0626024a7c017129d256e2838509075a25444a7c0150b2922ae27081e9029234da1b1c1e906c602d44f7833d0406011244fc0150296210a3f7cb17003602b419e43f98f3e1fd43f987ef18e20fe429188130dde23ea031c23300c50dfe2708579070a334c6328c9d06fe117405a8cac80c707a458b8b190416052c031801a910f32d428646d589c215dc545851d8a1600f42834031804e00c43c887670daa14743e682730826183c39786f3081e1c763e488130f951b563b3879100621f3c36a87cd128609cc39786850e3a28742d084e10f9614b42b78aa88e3b1f344a1872910b222aa36ac0310a3a009a33dc025094e18aa209c413105a11b62528b668827104c576846d0049199e54e817a8cab08dc30042e784e60b9a06cc52d01b1191e25382cf0c55159611481dd1581147659c86d4820b041425b441d95022272018c41d004e13cc6a2803109f31f2c3e48d5f172d13ce59c8616883b1d9c3e6841d0f8d11be416846d004a104e20981f1016a2b72236c0b31a3e11b220ec0310f96158c20e889e88db007c25380a3165510762b186e91139028e1c680a2882716fc0ba894f09ce0fce1c6855285731294576838b0b7a20ec411845d07e60ae4129854e80f3347c0044031804e00c4236846f103e21d430b40318ece1f3420e87cf0f661f143c887c71286134c39787290d961a4442c8af103ba0abc10e8413133a085430f886f006201e2209c1dd082513162738b3c883b103c01341e78716286c0f3440f92d22dac5cf8969188e18aa0fec0b7093a07f41b0833087d713e43e041fd816e126c0fe8361093a08c424f87c7004a1e8c28e84f303a2131417d846105250dee14982fa84db10f4594411d823a1df20fec53108720fac3038b15164d048621c871c823b02dc24e848b0f9e1e444988a6e81fb078450640d989c229aa013c0fd005e009c20787cd005e03f4013811d01b202dc4ee8c5309b213442458b710f9e1f2c3e485a1174a15545778c65083a1fe42a6838515f629ca08ec02f01fa009c3b384d316b61f1a06cc4d9016e12942538186804f1d9c3be83610f9a047405b80d913ba0d84629848b0f9e1ecc3e58c550b42191c5d281e113c21f1c136826f0aaa15942ac873d0c921f2432c8a43083a048401e802681b31df405b811d03fa12bc1e783c306c20b742458b5b0f9e1f343e389e101b21cec2f1872b0aaa182a0fec11d06c208c405b848b01f203b417a82610f9e1f3433d860e823b0d8405b84a5094e04740fe436191720dea0fec2310c0214640c387cb0f9a14d42ce813b8ab2221a08ec667016d03f63be811d005e03f43b383611772295460e40fd816e122c09d8767109a03f209dc0b7094a129c0fe84d909a2195409d87c88cab134c2f784d1183a1f9c3cb835d0b6625b432a868e827704ec012411d8efa00bc08e87b292631cf4471c69112d9047608e88e30ece1e443e58bb914aa1f243e3859d0aae2192471c11d06c1209e364872b0d5a24c4413436194b21f3208ec0b7023a0d8424580fc823b04741b0c84d0ecd047605b84a7094a1d9c08e83611ae228a21b0c0b70a62180410d87cd094a129c1b0883105a206c44ad85550bc9047647187cd023a16cc31482d10362) (ReplayFast.packedGroup 6 0x9418682db15be06c40da88830bca161407742db85b602b406285910486006c1f488b111050b6e0f4892904be2c5c0d78882839b009c16d805882ff01642968027161e05fc0e6802305b212e416d846108ca25c417e8654839b009c02c81cd06721184232897111e60bf219cc2db061b14b432a42db8a5a0a4621e85fe839b03642b78cbf118505fe29680270042007c2ff817f0b92119426385910bc505fe06c80a3118504ee186833880b3009c02c802f023a1d9c0fe8027005e04743b38231016e127c24d848b117218ec49e88bb02761f3c5308b910f9a05fc0e681bf05b60bca0e6c7cf0f961f242ac898a82ff1f3c530848311760554130829102fe07340df81bd05b70a944268622839b1f3c3e587c90ab22af209dc4e10276073416d81b118720bec08a8aae85b7138417a82f3022a06cc0d78aaf0a99073616d85c7138e0bca09dc4e105260a441c28579177d016601380590936127c09d84c108c225c401281cd1a19213641b873c8c7708d408b843d0c7509b611a811704d9210e06582fa843308d410c413b804e118c198802708c625c402c846508c21144229849f0936210c3e7813b03d22c5c2798024908713840b78aaf0aa1202621e87e38a6617fa3ddc9470f911a06340891c8d5722ec2e94059804e22ec23180590f9a1f3c53088710cbb31d4305464d83ba13f62e187c880b3009c2318059066112660ee88d288ab1d640d2875480b3009c22a805888b70b14161802488ab01ec270846512e22abc0b78ca1197a116422742fd8296254209dc7cd0cba2a2c2898d2508aa24d202cc059004e118c17e83eb0f9a04ec62187cf06762a2c39e8791092222ec5408321184d04ee3e6813b0bea17e42038409001205dc24c8adf05b2154c583845b09e5126620484071a3e222c384845b0b36098465685550f9e183439488590c3e0cee28982af067504ee3e683df0c9a07c405a84b90bf60a944aa827d04c21264023804500e61f3c307872f0e521ba4348885909fa04ec332861e8c9b0024273838d08c20cfc4df87211ab60d2a19dc1a50f2d0bf602c802712e20cec16c82fd0bea208c0a38c4885fb009c230864d00b20cec16c802311e6118c17e465d8e761cac3c887cd12861d9a19dc02712e2193423184b90ba20bf628b800909c617ec0f483f91176298417e8767067628ac289433b85fa298432e861f15b611542ac833a8cbb298430f873b0e561e443e688010ecd1936013846309c211944b88aaf0d8a32f46508517071a27da0d3c5090336141202cc02708c6069c3e6805913a21f3c30584558e52216439c879080b3069c010801f0b8e009c23180a300b21154230846512e20f7c0b780091562122458b807080b3009c23180a3034e1f34010801f0b8e11544b883df02de0024558848900b2098402384998f22183c39786e909fa08760ee821d0571069e01384630042197432681a709320a943e7879114c21eea24cc0b3097201f426480fa834f009c2318021003e171c05980d70966028c03c82a5034e002420481f1112d069e3c882230f9e138422181ef02ee153412e855504c21f3430687290e6a21643228b790c3e21bc17081a7093101e605180b3097201e2051c01f0042028a326c02708c61974010864d0f9e298435582a50f221eee30f873b0e561f34230846512e2250c30788f300da1d9c13081e90296083a355c463016612e42b686ab0bf21ace54e89708d5717ec0f486608cbb009c21e8021021e0fba326c021003e171c05984e108ca25c4557816f19423522324cc430fc61f92323c7750ee62e843b6463f9246182a31bc51f1a35173e3f489df043e05040ee8d188b27088448545838f1225b43ce4561840613ca2afc7bb0f71145e2728b6089e7345c12e44c58bd6178c0d981d4892312443d444ad9416153a248cac916850bf63ce87af0a4a0bf2237c7bf0fce1ebc1908c2487bf07bc53243b79132239a1d2c74b0eae17343aa437f86fe1e84216874a86ff10ac218874c86df187c5b1833b18cd0d961b7836d074a0fc21b0cd630f0d0cb63c782250e990bf63f68b050ee50a8e5c3845c83531d8468d879882db2dfc3b8413b843a236a02ac19d054500c66a284f2804f009c0188055058e103c31582070c8e1f2c25287cd030e018e49a872f0de6204a02ac7b30062009c02a87c700c622d43e6813b0ece07a432d827f0462082c0b687c916aa157412e85c1018a246c3d1416d8cb6260452c800916aa053c2ba881082771f143e7803100c622d43e685cb00aa1f1c26987b305ba07740a0851f07be087c52286710de21cec0ac8b45154226742d781ca80c701543e387cf0f6600c43e58c55117a285c1b087c91a361d9a02ac03100aa2d6c018802700aa1f3c45c87cd0f961684291806302761f22031c7cf00f632ec03182a50e9e089c42640558f8a1f3c01888b90f9a1ecc16e80270ece01542e5852d03ba05b450e821f035214943d1891b0e9e014415c826105fe0a9417e85f703de0c160f88a350652002217fc9070c3d0bf612b82590e3202b405a856d10850ae64a6860e8353087c3e484d9143a07743e785d3128e1bc437c849309221cac35686770d2a182c13c82130abe158446f82bd039605620b6c52d09c205b42b789d50a0e299c01287190b060b14059844e80ab1f143e788b90f9a1f2c02a87c909b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4aa03cc69d01dd01b6013852d004a01b408089aa80e301640138b0f008a01c403c87cd0f66030c2cd85b70d3a1f3c04f83390f8d030e02c804500e201e40138023161e1ecc3e6834b0186146408780ef8f9e027c3e487c7076e13da061c1d1132617a468684cd0bfd01e60e880270a5a220c68681150b2226542ff407180b2009c5878045047201c42cd807908de2e4416d80250b6a03bc2ea85db08c20a0c17b811500361f2409b815f0f661f3c60e80c30dfe044429d4137995e2502088c55d0f8d03be02c8027008a343c0d585fe81871f1c28f8167013f04dc3b14079804e14b453385c900da220c4d5828313221642038c059004e2c3c02280ef002201c428c8079183a027c5c884b900fa0444012812b0aaa2aac10a84610506095c0f780090846030c3b383410f66173c09b87c70f9216a44b141378f56346c3d4412b87ce04dc4b8409f813e127c136407988c22f142fb85f91722079c03c802480e3009c587835b172212e403e8111004a0f9c03840ef804e14b403883e9050604042f280ef03a61c640a681ef04ad04062c2897081df14b44b3813b0a0d01c62f4806d83a625c2022c05902fe01b402285b702021f3a022c059004e01b4022817f00e206d40d880ef02561464596412b94d6260423084e7162e2ac400440ef9326179458b80ef156200541b7407180460d2c01380710a32043c5964071804e02b458b83e900e102b60f4892904ae02b405a8b5519e901c63e78023069617a42f181af00e2040614885251a3901160368059004e2c3c0bf8239008a16dc2378101070901160368059004e2c3c0bf8239008a122c09582a5036206e40da846f070a055428c86210e7a1cec37486910e5605140de817102ce0a420b8c01f00462f544088009156209840b841bd8f1e15943b24171924a18820a2c519070a008c1a585550c1a09846268ab1028a0a4427b87b2828b118419f814482ab009c2f484c30bfd054e31088a30c1904ae022848b00da008c1a58059004e2c3c0bf82390256130c0a985fe82570114245806d00460d2c02c8027161e05fc11c812b02a71464087846f070a0a443d98d2f02ce1cf2087c17508c201c44708d49016a043a095c5e90bc606bc0e780711556165c02a83a3075a095c55885f70bf207bc5ba40718ae6268c19f80ad181a043a022c06d00b2009c587817f047201c428c812b054a06d4237838502a6313c2ee804505221ecc620816702aa06a42ae8acf0edd0116011834b003e2f54390854d104600242fb80b51562098422c8047008a01cc3c889570ecd054e1c282a517e615540e682910f66054c620412b80e214640368023069601640138b0f02fe08e425c812b189e043c2378d1d0709059e37484f70f8d04ae4b88167039e179c0de8795025501c6036807100b105563e3851f02a70c8461581a90e7a1cbc4008bb10c3d051600f80230e4215d4004815309d205c2038c02700e2131c2ff412b82560552087c88b0e420022038c5e9039e25c2036c17f00b2009c5878b9100da01c40f4810f028a0b6425c846108ca2c5c13a8950828b175401e8021069617244c084610e422c5c0048b0912e1043e013805902fe01c45c8806d021e0fa41f38025162e07a4059825d08ca25c45aa816f11e633d2087c1e9161e043c0a282d909720c342f3846108ca25c41b7c19b12a105160f4802106de03ac267846108ca25c421e85fd11e625440a28d3e86df02cc0f486b2821f260423081cd162e179c65f8a1b03a901c60138059161e2e44036810f06de17642ea82d9004203ac2e484cf014611944b8843d00e21b141ef848900110dbe087802700b22c3c0bf8b9100da146411c846f05b20e14059836f06e625c40cb8195031609742fb854d05221ecc62085cd0f910dbe11c817f00b2009c5878b9100da11bc1c2810f05b203d405982a50a3217744b8848305221ecc620832118561cbc39e836e890708e4237816f0a9a17dc51f825d008e098422cc791043a1d9a1b9c3850a32009c2f38555039a0a443d985c11881043e0138059161e05fc5c8806d0a3208e4087859b05b611bc1c280250b6a0a443d98c41067335ac27b410f804e0164587817f172201b428c823908de0e14087837303aa065c0ca818b1126096c14883390f650e163e087b10f3e1fa43ba82730446077451c4373804e0dcc1f3802486e708e423780270bce073414887b31556015410a825b0673307422c8767004a030c1a0833906e630a427b86e510962eda1b9cb4704e61e4219ccd25160a1e4210ac99f105e001c01283490185073633a89a2821f08e40bf8059004e2c3c5c8846f097201b4059807913d60a443d9810f046e01f407d84c90c05043e0138b0f00f202cc11c846f0a3210f408780fb12e201cc2e88a9d0c0611740ed821b06e607341c28c4d067208521c2c1cd168e085461483398d1e1b9c27b41cd9a4a16a40e6429189221e32036c059004e0a4403682d9004202cc19c85c901462604004846112e22c5c584433983d22fc41f48b1704ba2e740c8897080db009c02c8291133607a40bf8b0f09720c3419c82db004a26ac2da8aab12e201b4121433983d2264c2f28b171976165c555819b19e90a4632a8291004d0c360ea818b032a095a16dc02100f217220e6c7c90f221d9c3e388350f9905fe01380590a5a05fc24d849f039a) (q (ReplayFast.packedGroup 6 0x17ec02c84350c0601ac100823680b30104234805880c30b340308469008215b42c78085086a180c0358237040608146618bc2810b010402c406188d2010420080610bf6272c01b806b086a0212030c8ff02ca01663e6877d00c21f2c6af8c4a807b01042cd81bb036e18ac02c8469086e01ac02d8603012a011c10d88a90bfe10040e685fb039e213c621858f013e00f4233845307e20da41a089ed000e07cc12d82610c92184c39786f316d9073e28c834b0a662eb42288989001207bc0938c890a16073c4b98555057d0736188856d0b1e14cc01e8bc306d200641f8406b8bfe1004234842700d60b0a02cc1b70376166c200805908d207342fd81e7086a05942ff86030b1e00f45fc8201084d079e0e6859b037606dc02c834b080217ec234862b008201840f481ef04da085400441cd8b3606ec0db805908d218ac0208311001e15b42c781e7086a0d9401e81cd06d1079e2fb8d5300c10166020805903ce272c0f540858efa1f34659876719de1cc439a893f0c8a1e4446c821d054e254c3e4808513e21d4a0f5c469046e180c21a806083cf23fc0b2804108d20182035c4010bfe2eb421340618efa1f343e5879104ca312c45d83b3106e1c344ba86b10f1901060f88041094a2adc315862700160a942cd85bd0c02086c318404180d60104234845f03e2079c50480250592281c3148bcd11fe166c0d9805900c20596297885280c31f343be806110a21f2c45d876704d605943d5892d19fd0596639860d130a1cbc1ee86f318f501863e6827d008e2be4030811b17120be417b821b04c20ae43b3406b83ce100403584a5156e0592035c06b008211a422f81f103ce282401282c90c52003c2cd81b3062207f400484e503d610d41b28b4b04f907ae29981ea83fb01040f381f100d60094164862b062218a42cd84690802138c0fe821903d72144136406b901e01060f384010bf6010400181ef00d6009425281658c4e0f245bd406b83ce01040b284010bf611a409381eb000607c450482c9158a18a42cd81b300d609f42ff843504da107c284406b95f201aa0b2ca0708da0092020c4010bf6079c0b2804104ea0b6c252862708ce2d4a16dc40103ce05942fd804104ea11a401b89cb000a07c4504802505460b2424e86290b3606cc13e85ff086a09b420f8a3484fb100413e8bad0587163c01e427d884e2bdc49b4275940e0094252886882cb079c2008165094a00241c38ab716f505960f38165080217ec0f881e7004a0b24004862b0c52166c0fe834b043221440f9820704da0cbc51a426d917630743e38c430a221d9c37886e711390866299821588a226220feca09064e10d443c8bf883e3079c5b5850e83cf129c38241cf8eee1e1c3c2878917fa1d7a0e6c3a707e106f616c814682cf007c0b341ab8f8e05fe2b1860a82e30abc3ce416b8c1e158c6264167903a051e333825e825705bc2ba854c802f005c4d9412194461e7a08ec1dd0ed902de3e087b10eea1d7440a87e8816b0abc17f4055972e1f2a017c02f004e127405b8ac5059e189c41f8ab708c6015421c85ff0c0614bc298882d07c616f4267858f08ca00f408c809706d10156013802f093a02dc2078027005e127405b846300aa189c2cd8ac5156e202405a882d0b7a3074621879108c211943e5891312a204d434e811d0dd213d43e3411d8e1a23ea05ac49d0c4e0b3c41685bd07920f14621858f0f221f3423289710ece046413984cf100210a439787350d961a14322862f0f6602d422e83f5082e01441d240b5854a094c12482e1037e2a8c0cf4055804e00bc24e80b7158a02d402a8b6b105902d60178027093a02dc56282cf059a189c01283c900da1184232897108120bf2038c2330d7d0156013802f093a02dc2318ac5156e189c41685bd079225c403685f9080e208c22b88c3028e05ac589805504b901b622e80b504a215b42fd404599923132017c027008a01b4017811d0ece08c409081fc80db009c022807100da2a1c5c5406d804e01c4022843900da0b14161802509360f8c64a40ef85860b1421d406d80e2185403640ad88aa1d6a038c027008a10e4439807080f703ac2674071804e01c403d80ad01de118c0aa83f9150229845a18cc881df01c403d80ad008a009c23180ef129e04ac58b859505fa0644558412b88c2009a077c52f03d205c42fa84e50ada230409080b506c60a1c0a584f3110d02b60138031025602b42308b170b320054584836e815b07a407784e909ce002405a827d0936127c0128adf036a12b4279407b80e2009c03d80ad08c22c5a03dc071008a01ec0b341718a0e14140a4814b06661fba0b3c52f03d2009c460812102ce000c20480b5153a0d8a0b3c02708c607a42b685fb104605244ad41558fea1fc43ce87ed0e72240c409407b80f632ea0a2c7f302771e7c3ba813784e6072438a412b89c2332c07741118fea1e743b986c30446043e0ee82fe820313cc5588bb481df32844b840c38a462baa04fc7e70fe21e7420e877280db01b4198407180da08e40138463143232ac60f406d808a2a1c0134055929e015202cc1f1111901160138059008a00bc08e876716b607f2022c02700b2011403681e90cb609fc118820b16b601c4062807996aa0972038c011043101b60228059004e2c3c11c8071058a0b0c036846f004a1ecc03c85b5039a) (ReplayFast.packedGroup 6 0xa540f88a490afe13020f5c1eb151d0ce61bb8338897f14ac25f44fb800e139442044f7891e1b5a1d4c29510a20ea430b44f38b961aaa275c29510ea16242ef884313a510165198616829b13940a643ad83d610120e6c3ad0aee215442480d503991016202861680bb017400444b9894212e2138c52b04e1124631584910c51132e1e78202899313842b78a2c8197032c261c2f505f606c40eb44c181a608c44e9433989c215dc42a80d50036066419c8a72897f09c439b893a86ef0e841d5837689771cdc30e44b989460092080c10109e604bc40d4059886a0162257c80307921532136c3dd04d904863cf82730aaa15bc55787f310021cd43228121054a1c24063c0c71a3d0ee601083b8895b087c0ee889d0d1a084a255c1e904b9129e4148510894b2b64397449f84d61a8a24ec3ab084d027621b823300ce027224dc25d04ae03c416c42d585aa185a248c3cf1ab2080a244c70f09690e8e1ee83a28907123c5d2448185060962237c1dd0b250116139804488db27943cf896d0f15041e3e087b70f6a041c5af44658c16118e43f8ae2823734cc08d431987ee10bc5718415167e013c025831888c305dc6914459917e12fc1b4445798a21fca22ac7e90fb2123c3e8445385060b1417b44518e9e1e8c3d988150f8d0b9e3e6874f0ece250c57382e6888707843be443b800a2fe2211c3dd053d104e4a58a07081f00942508b66874b0e9442844078382101623c858a87f308c430343ed89c215dc28283ab15490f566378629079e18aa1dcc02305b10a2e190874a833f0a2c0cf83b788d200ba145c28b0c2e0ebc1d681e900060ecc524801b152a00d457f43b3802a034c405419f8516185c1d783ad03d225840c8897b0036067c069812510150eb60f4828b0c2e21542c5858d019226c40a4833c874b08c40f8829510f20eb41d288cb087214ca1d6c29503e208c45ef83a98b16140461a43a5874a0bd431580cf13f10e9616582c915ee0bec0cb81d68747042421884ba870f123c5374385911e16bc1dc851486ef15dc2708a6884eb09d40e043738c3e0bfc1b7c73d0bde34b21b2c1df10d50d8e0a0891486b3035424342e384560b8c5f8434386b227f21a0c4cf019e046219fc3770b5614e219cc79501aa139c28583ab06121b7400d4315865e1e5428542fd8a420f74006810909761b6c33988fc85c70fb400c81d485b7276465b42d38fea123c3ea42c392420a3210cc7b702a2086420a407983d20a2c30b88751362032403c42c1888217fa15fc7c70f463074294874285771f3c01582b285730a9412b818f8cbe063c66342b398061eca151c3e909890a863d1832118090a363a787c5121a1e42045c663011509f654e8b6904b100c621b8405006109d62bf897884db148c10f81dd0c160a7c397869105822d3210ec14b003507ee1a183450ff9021e0ee86e50dda201c33b868b169a056c04381fa84330dfc3d3842f0ea5070630b828d12f1040e17082e30382040a10ac0f7040508162fb85f90629080e255802b095d08061d7848083ff001404041fd878a0f3c26740a1880629b2034c069046610dc06780a083e70fdc3eb41f1852a185a0f7c61703d711dc55341e78d2e2b3a0ecc691159d073e0158553025e19e45dd8023003e2f4a0e6c4e1155e142c0a5814902862efa0dacd5517dd067e4d88cf482fb088415c40db81b624d2030c0610a2105a605982a282a31edc3ff87d8819b0bcc17c82830526067406682a082170ea43b3402b805600ba083c4cb0f79036e2ac87310e0227a205ec4e1034d02660088098816302c415140a98fe223ec3ce409f8e4e216c54b408382121d52036c2730439016627089b8807b146c528403180b6109a015c03d005600c420940418b7a20b2015c02b086612741ea402b807a027c020806d020e002c02c8469191225cc5c4803d081a110c1528625015210d40b286031706245c10d823701060aec2b18537057e07fc05e802b01b62892083c5ff0c0210dc11b40a9820e10dc05485fe820f08dc30080a98a662eb45594095844e0afa036c03d013e02540368b15142a003a04fc62b0c522bb42538d00812b00f402c804118de01b421a85ff0016129c31282d1036a2f0c233845113760fc42a785f706220da43ca819b112901b60208c6f080200f44ed834b00da13843918cb680db016401e8041080214cc2ff806d0c4e05a42df82d116fa0b4c0788421147d01b602084a70c4a0b440da8bc308a226ec210854f0bee01ae0cd8d5680b3103c01e88a1093a2f742d9862916d6010402c81b5036202a42ba8bc2807b0104200803d0042008c2528b6b0c56189c41f859b078a0f2422e8bc300d601b4128824904a617ec234858f03b2067c094815109d62f7c0078095086a275a04acc43183a02543f889870fcd025645d80858ba61f1c6b987c880d700f4252804116d613ea030c6ef04e100f601e80610b8a2e7c3134061881e018421b85ff08d200f45cf810a80c300f40838041007a0164030852d0c0208dc33d82d10c4a05f2030c041007a01642cd869d004a129c315800b054a180410d8a7480b3189c31484a705a100f6020845f007a2f744b485bb17f606c4115852d0f22088c2348ad10f9900f6020803d0c520b342348059086e180c454806b04362e24644804712e60ae465982b280b30b34020840100c2))) (q (ReplayFast.packedGroup 6 0x1404065821084e71fd43c4875b1926078436182d483db063c68481930c16278c39786910b420d820d8ca01056606c466888af050903a617d80e905e906c64528c3a8327160c4828cf0812b1e2c3e0875d0eea014404a40b7816e1de2097c57b178600ba074c1b10325014e111842b07ee09cc0ee8943025e0cec3978053009a1b2c32c8b3f09b619a204ec067046610dc0088069124e027407483b3010217840f68337155a22b410643b3813a08cc21b892701d200c4040438594f22714580854a86c70774269821f0a3e0d8a0acc51f0ce21a3c378873b02b203845508385039507660ec8b0a870f07740a086510d010dce0ee814109bd0d9621b8602867722240fb415380ce2ae2022c33b008a054a1afc761055e1dd2058c401016211746358bf886a7216459240b18812001401080b086171e7c3f08a210f610c0e56b87c8857f01e43e5422b80561f3a114c97b0b1a2c320dcc5c30edd055e0dc815683e312cc00e8c870f06306c3bc84f70efd02d62d080b483cf1d843ba88b7055e0dca0ccc1dd045202d20a8c1dd0452079a097c463128504a60ee885c8217042c08cc0eb07dd045e3538a70815b02b43ae410b87de14ac08c40c18fb634843ee40b78e8e10c43c0407981822f5c3d9812f025214c40cc81f100f210340d44079816e01e408b8235098102de0f8812900f2103409785310216054411a8c5f045604b45c480b712ee1d8a0a8c10b03e201e4206812f025214c460c8151171207740968b990ec5054608584d3033204a4298812f03e210341db8c190cd60a643218151057e042a0f8c12900f2066411881f0857f1034190828b0f4a25243b1422b8b0e177c36788b283e313ac0f840c1825e02dc3b34079881a04bc0cc822b057e0c2c03c80c1162230641a9830280f30c2c206812f025214c40cc807903510c2e0cc830b00f20302185c30b01810d4e1db819909a230742b885b30a960e84202430b857e08ac206812f025214c40cc807118be0f5410c81790b663074181c7c705d70c842218298857f04a429887a2852f0a9c509422b825214c43d183b70f8608ac085819f0f9e1e4458887c511f21b1c42c83870ef908ae094812f0a6206641158b0f0f8e103462f8321082a1b3441289110ecd08ae0978199058104be1db82b3119e08ac09485310a3206643c887c70f461df44b6804917ae1d9a05bc129025e07740608519033202dc23d822b05d61a3c3788a09163e1f3c110c74f056e08844ff40b783ba04bc06080b706060a5c15f4303898e1f3a142cd6d0f8102de1db81290a620664587812d0c2a15542b885df054a0a1410d8235016d0a5e08580c10d1e1b9c14b812d0aaa227214bc10b02521a3c34186c903ba0304298819905d6219c4d78c5f0f6609843be8a4b16ba281420a8a11043e0c0c33e412f83ba03041db8199119e081c159812f0d1e0bac43385710b6622844d7862902f2080c1e3829717790bae60e86ac825f0304103812f054a0afe10f89fe825f0edc46782b3025214c40cc862b0c5204bc1e782030bb603b417c823508a1042e0cc87c680931a4c37a86410d1e1b9c2698bb70282303c1a98048818306643e380c104561df43b383fb0f2103063d981290a621e8c0cc87c7021608e4304832101821d9a085c3b7025214c40cc877d05660afc3e384d302161e42160c7c70efa1d9c1b28790857f1ee43bd876506ca1e3a115cae1119906a62288766832b008400f85c882f7193c37a85d2825f2fec25c862a825306542c4812f0bae04a4314860105d606c40ea4129833206542b8858912f604a43e787670f661f1c31b87c882f318a407c8626825f04a43008199032a15c42c488c503520afc097817902f6086601282030b76189a0bdc875019e1e5411b82cb05ed04be0d482bf025217fc30081950b1225ec0cc8571118a1e5443a8555088208d411585bb004a06644bd876702f604bc25687b8825f186415d812f0c560b3c10c412f81f204bc10c42bf935a20aa10cc2bf0ef905ee1528bfb0f220a9c3be812f81922c0c12c812f02f506a60ca8571033204a42ff84290c0216244bd86fb118a086434e82c1046a0acc50087cf0ece157c0ee87c706160abc0d4430b983a2e543e3829906422b2210cc571033230742ff86010b1225ec43a80cf0df623143ca8587087e0acc50087cf001e08dc26282f71a1a114c152802507ca17a42cd83cd172a0dac0ed8b35061622fa05bc0b70d3a3074356866b0e76190c10c835f13321154311435f8c9e209427a835f1a690e5e07c862886bf0e5c3b7876906be1d8a1cbc14110ba1d443ab874b06bf135429483968253180410d81950b1225ec37d81990ae223143ca887510a2067c1d98619057604a460e81db06bd0ece60e83b283e707cc3e043b394020acc09481db0cb217cc39e869508d904a64d883b302522d62263c2b70ef9131660e8b890cb21cf43be87c90f9e0adc6364099813211021afc5f305df1a5466e41958c2e03542ff82ef003606542f584c7072210d4013840485df180400c866f074e0bbc26241998a5a16040cc86010c2e03540ca82ef00360e9c26241998b0214b42f585ff0c2e131c33780d50722006c1af819912cd14de5ab87668a57033c1f744c1898225e2287c59b168d130614b8baa85170a2c3a642d5844e0bfa100c2010c2d0a7614e82d486ef) (q (ReplayFast.packedGroup 6 0x138c634412195fa28da089c0871139044621f8a0e820717bc10b40e390fa2002068c4931675033605085fa8117022c20b40c7845e040a061c2b3067502ee16e83fa810f089c04340b98c320a42055c079092102a62698864809314a402440998a46091204ac4d9067d0206057816680fb146c2d2406f92662072004c0ab0011016e02d8008806f00dc00440398072002201ac03500110016002806e80b3001405c4053800a01f2001c0030171013611782fc8087207444b40318c3a323463f4029805200c42bb81ed0ade1554021804d0eea077410f84a50c1501360218277116e278a021c7f50ee61b0c04040298aee04bc026847f0ade07b4018804d0052014c1528043155e045463b857b0af215bc27082830e120bdc51a81d7158e06bc1cf855280a7014c021804d054a00a401881ed025e15ec55785790aee15bc2aa8059050602542aa87cb14021f3c3e685a11749025608a82f703ae06bc5814059854a0d6402c811509860bdc2fe81d7004614ac2458273012a229466840538ade010c45d8011054a00a401881ed0af62abc2bc85770aaa1f2c089823500a6033417a81bf04c203442088c87157a31e202cc01d03e21e02029c2350506130a021c2a5005200c40f6852f00860164029835b1859014e0f68029054a14bc0218059009a00c409785770ade15542708a5b0872014a02cc57909c20a0c02c40539832014c64340598e120c1444b4043809a0a94014803103da04bc2bc85770ade155427081e50bf214bc2058a35065200240218a5b085210e43e7848100a706c4139404d805201342978435066a01640f2800f061d0136018857703da2abc05d856f0aaa22ec23a804d190e344c30587310e5224fc42c8cd101c6186c15b8457038e070c3c0404d8ade2abc014847505ba00c40f6812f017615dc2aa88bb009a1fc43fa87d50d861ebc04c87de809b08e4029804c8133123c25d88ea80a722ec3e580530f4e168415e860b053e2e9439883d9108a24fc0e3863480a7014c3d285a10905014e1ee85a1053d01363f987750f6209b43f040298aee04bc01881ed155e15bc2aa8053117600a4026851306be02a404c879f10021cc449f8475061502662bb80310aaa15bc0f6805311760134054835f0a2602643c8404d8222051402686650ec202060ee821f05fd01363e581450446079c40088770e5100a645d87cb0052044409d81110b420134111819903cd013633289e280530d7c01480a9009a168404c878d0c160a7c39783511821014e2b780310aee07b4097855502ca014c18b87cb010200a601480a982e21fd2014c35f009a168404c878f0266182c29182bd03ba087c5d28b85053e1cbc26e84db108a1b2c3488633083600a45a640998b42030a026c7750f3e07cc3e0852303ba01b41568aeb05562e1402685a3148d02062b7857703da00c43e58555022202a409d40538ade1f2c2b7857703da00c4557855500a613842978a350a12049c0928081054a031c15c40818aaa15bc2bb8053022202a43b3879f04460482029c7831a12064c676860d0e5216841a94031810217fc04c80810aee04bc202803103da15ec2b7855509c214642978053140e180c33681d7039e1f2c17486290b3602dc3e641338f260fdc3c74099826600c420281ed025e15ec2bc85770ade0264029c52f0f221f143e687c30ece1ecc02987a2826717fc040c133006210142bd8aaf0af215dc2b7855509c202040b98099940e075c17340818f960fbc2208a07022608d433681d709860be406882cb01320094040800313e904ce2148031080a18640f6812f0af615e42bb856f0aaa1384297843f001e0aec0998a070c02075c173866d039e098417486290b7a07e42018317146a0dac003834c88071ecc20a86d10d961a2c397860d0ee612643ad41cf940e294c01284cb13ea0f1c20581cf0bf50b9e55b8b4f0506294c2654133887e04ca0b9c7cd11761f2c3e287a30f22182c0e4898311d104ce2b7840503da15dc099415791d623ec3c6403f807e01f2099c7cb0f8a0b9c3c84031880a15dc2b7855502ca22ec01886290b361f343e580b78f8a108c3d1406580ca10dc04d403182ca004420281ed0aee15bc27082a502ae00c409982c7140e0b2c01285bd0c4e122c1e387cb0aa6057c3e681650aaa05cc05b8767184609ac34d87350c2105ce3e2877d0ece18e43d141338aee15bc1fd84e1105a16f431383c7079620ec2a989890012093c4e44031955e13840328a09086e17fc28084ff139a00c42fc840300121e5406480cf0266118404d817316f910161e784130aee1554463896e83db07b40f4857b155e15dc2b78795019e0fec11884c280af1fc43ee87870eb21e6c66b805687f70fbc3e5434383920d0a1f7c7cd07cb229c3be433b8f9a1ecc46a860a83db07b419d83cf0aee15e458b83e509c204bc314815711560b6c23f43e58b7e16f429e8025059e095a1e7c3b3059e0b34207433b955e0cec28089b0867718042bb855506750ece31586290b7e12e219dc231043625ba19bca830c210b563df877b0e9a1e3c02b87b683db07b42bb856f0aaa0b543e782fb855e1e4216ac7cb0f9e02a62d0861f0e761cfc395893f0a46182c054428583d2225a0f6c1ed03d215e458b8aaf0ade08c432d8d3301d107b62bb856f0aaa07b42bc8293046215ec557856f10a2) (ReplayFast.packedGroup 6 0xedc2978851075a14bc0cf81e711821f3c0c787cb18320c0c3a086df14020a320f3c4e1064a15dc4e1850510060ccc194802315f606ca052c0670149079635b8a4c839f0d8c37841bb943e0732001c0f1000506de0f482db02ee206423041b38a9a15441e4838e8363008c00f84b083331f2c639863e82f71d9c0a8879082db1cf437981538a46174a09dc6df074504ce4288766824b10cc43c4069846610dc0348152809b10c40264119878e154a052c0a5029621b4213820b065e2fa2052c20d014a0842085c3350a5e10d41b8836d078204ca075c1e105fd02962fb831517d1026e4bd829b0135027e2728124813711f44bd858b0296026c10785f717d20cbc285409b92f6052c23e858b084a142c48f8124809318643b88523009101ee03d87c8813302640318d248133298454589e30e7a156434886f30f32088c09d406b8322096a024c7610446079a002c00501321f22002c00500d6073c30182350bfe14bc51383cf076600a427083d51872012204cc00500d601c43b381cf0c0608d43c88a270f96086c03d88130f9a1be420382ee812f1f246af8630811f357c3e4406b811e073c301802b1296026c25c8099059a2d3c0db8097022a0bc412b806b04b5025e047809b097202645a781b30b360b340e78005144e17fc3e588cb08261f34250894b0a320bdc1308097030d026e20981cf000a180c51386270c562cbc17681fc8133073c002808f10f2252c20988cb0bfe146451384b909421f343e582c90c52166c3be81870ece09ac04bc55910e21842047c005039e17fc2978a27011e0f3c1d9802909c231bc61c84b90215023e3c88005039e17fc28c8a270f921f2c6af81c9011e339c41b870c811f1d3c00281cf0bfe14bc3d181990f9a101c1d684730efa2e243b387b304c6234c028842f0d1101ee2ac8098809312e401280210231001602481cf0bfe023c31581bb000a16e42ec807b004900160e785ff000a14ca047c1cf0bfe001402484b90b7614ca035c0591039001604b876701361df40e786030bfe14640478049000a12e42df8c1d0b7612842cd87c700e22c540d88199014a11cc0f7829d12f203ac52f806b03b605ea04dc1cf0c06012400284b9036e189425084a30056026c04f8b1503d2095c12f828900b203ae1a68458813f012400284b9012e023c2df85bb0b361f1c3b0877102da02a204dc0970092001425c81b70c4a1d9c0f48257050e11c204bc1cf0c06086c2ff85190092001425c85bf183a166c3e3802b0282025c1fa85f1056624546b74097811e012400284b90b7616fc3e387910f921f2c04b809f0ef9025e0e785ff0a32012400284b90b7e30742dd87c706e615540e08c42811f073c43c8049000a12e42df8c1d0b3617fc28c808f0c12081c0cc8b8902f5023e02480050972073c301821b10f216fc2dd87c70ece1f243e587cd137a2a6a002c049039e00143368603110218ac16b83e3165d00de5758790800b012431581bb054a023c0e786190bfe180c10d81ed03ca025c168823701d6133c23c847306ce0aec04d800516a200dc01c85fb09a2106204bc62b009206ec0f681e5039e17fc28c88810c061f1c0158619079e0b3c0e08473165e307411b883f0aaa0aec1f181fd012e25e423b836917c62cd418b85fb03b61ad20f6c1cf0bfe146444086030c5601243e381ed04720f3c41682cf183a0f8c0fe83cd0682025c03887cb06d20c5c5288c2483db073c2ff8519110201242cd87c70efa06c4052c79d09a6129c4b6408f8092023c31581bb1915023e02481cf00420f8c0fe8341011e180a024c7c703e6073c024887900e217fc30181ed0056086c0524199805607c415940a58efa1464299879100f21f3413282a709a607844ff82970d1e1a4c37386990c821f0c3d1874f11ca09041fe83ff001a02940cc41ed8c52012444087cb03e6073c43c86031102086c0d882a503da07ac3e641ed93fe1a4c37a88130f9106c63c880bb8c1202ea024c1b1039e17fc0f9877d0f8e0124299807903da0ecc3b387cd02ce08fa024c0490ecd07c623987cc80931f1c0d881f3039e180c10d87a319ba01243c841b183e618640d8862917ee05e401282c908e60aec16041b1839e17fc2988603043607e40f9877d0f8e07c41d9862709721f2c0d8841303e61df4122849f15e61e72122c5630f9906c63b98563036107c60e785ff0a62180c10d81f30efa07c43e341f9971207ce3148627059a12e20f8c7670f9a1f2c4de87c883db0b2416580250972073c1f38c9483cb067c0e7887907aa07bc03c84b90c4e25e42bf85c4839f079421e874f08661ecc01587c308721e8c0e782a50c320aec3be800d0a4a089c4ff8a130d1e1a4c26e86c90c820c640ad818302b907360e6833883cb073c16682cf0972009431385b90f960f3c0f2802b087210cc3d187c30f661f243e68521033e070420387670aaa1f1c0ee89b683cb073c16782cd004a12e431385b9079e0794378872b0cb907960e782cf059a009425c86270b721f2c21c81cf059a12e431383cf0b3613ca0ebc21f044e1d120e7c4bd0c55070e3e484430b8506c63b882c906861d820ccca8902b505ce059880482e30a6419087c682cf34ac3e3414d85260bd4179811503a6006a0a2c4970562188209dc5230da904ce19a81f907e2221428680190299049e2d08198824b)))) (q (q (ReplayFast.packedGroup 6 0xde000848b0cda28043e780b1080200dc09780a509c201bc0da85fb0efa2fa400e40b1891600043368081804e280201bc7c7006e1df430c8a010002122c0058851003900de30c8a01091600bc0d287cb17ba069a000c48b006e000404087c911422804058877d005e17fc21a81a6816302043e48001091622843e78791047202c42cd893119c502c6000879104ca00dc38b896d037e1a3c2f2872b0aaa0ef2040c48b0002020450081f70efa07843c88265063e1f0c11184d912da1a3c34c8241088e0a5a040c0370f2200ac3e782af0bfe2d8c39e86f3005e0204473402d89c6317428140018f960f9405d80370f220004015802f0f9e1f2c2ff802d0f922f0c20f80bd184100b6000802b0f9e00bc2ff84350f461f2c3e285ff145e167c157861f02761d02000c48b140226a43158627059e02442de87c90f8a1f0c30487cb09b2080c27685ff085202c415980c302ae2ccc06d8b85005a0dd41bc80008163059451780b10f45055e3d982b312b102ee2aa803709161f2c2ac85630f921f1c05d84e10a0e14140ab8a010c4e270c2de880282af064c01340bb89161f243e3806f140218ac31382cf0b7a0242037c06f005d00de24587c5017628040fc87cb006e15542ac85630f921f1c017800b00df10040378896806f1f2c3e78a010c1200bc19885a10f9614643c881650f46055c01b87130ece04ec033874e83f302ec3e78a01091614c4296800b005e1f1c0d38b8c81771f143c8848b03f21df405d852d114205a4471872e81771e443e280bb03f3122c3158627059e166c04885b90b7a1f2c3e4855909b207e43d1852f040702a43e341f98a3201820fbc62b04c6189a0d3c00708022f0c1ef8bc90aea05bc670806f0a9e07e41df823c833318ac31385b9175d06463e687c702ff05fc3e540f3800a218455b80f3169d05660a081dd043e07dc35186830ad605620c5c01903a605bc0cc8c608303158c0e48ae882ab14bc21a815482f308941728523055a1a920b9c2051039028e2ac80a282ab0cd41b6837107820c4418789b8823f189c17183c317e104360f481770199019e21b823300cd0236046837c81f3257c40940ed80f22f7a059c005015601e40488b2f02f102c64ba870f07450296097823e80cf019c05288d10141028e1ee848911d5024610180250d3e18aa046c6c10ff5020621a806b8a4a1e8a003c401003e02cc0408007014601ac0f4814701f2117418985fa80d70edc051809100d6023424580b10e761cac0b487cc816300ac69787ce811b02cc051802b0f9e024422f806b01020084200845d08d6259404687cd02d21ca40588437023e03ec1528ac2816310040aa8426811b014c21b808d0c05028e04080a3071a139c5e1816f197a067437040918102001c035845f016600ac1628173030203b45e1846908ce0a0422781910316069c08680b105e610d42fe839106610236048808d084d03b607681a7858a02cc5e18467089e062c2294181858a02cc2338bc302de113a0b4c1670c1502060598469178600ac40e8a9d058a02040b7826d050e03d420083df19620556023813185361e42040c81d01660084200816901f2097c098808080d72f0c059840100d60cbc40e8043193e2a72035c4010a2e02cc0aa8a9d0bee07a40c0850b033a01aa0aac02b0f9e008420082a501f20b140d384690a5a156c559816902aa2b0c271872913ce09163b389430f21069e01081a7017a138c0b44127833e1d9a044c7cf0f221f2c093876680eb182426982aa80a30acc12287c30f461d9c3a7849703ba10bc028800d0112105c03a89f30d8d00060f18000855b212c40386d4817f060c0e5408b817e013c04542ab8fca01e43f3429f855e02d62d08223016a0dbc30f429d8f2e049c3b6429b8f9a01b43b3429399722d120fdcbd90207187439e86910de6144435085150bde1e8c3a7822705fe2b2c08182bd00ea07ea148c7670f2205443e6427796360e840cc42738bce2fcc0ea40f381e6132a02ec5090a1a17dc27284e30b22017410740d989c200a406c85e307ce200c2a541b983721dc2060c0c10ed509b600f849a84c70b3c2dc8218848b12543e1423f89c21472106c433144d082e09a84c8835b0c040d641fd8032005424341f998ba09720f7c3d7091a12d20f6cae1146d06ce02d84268333001c27481b28327138428e877d00561f3c06e876702962f0a0b6c2fb0c3d0526527845502920694169415f86ee0a7410040eb866202663e7852f02da01ec04c80eb005e057c50081990f99057e21c83f881d700bc07541498fa6123c3ee40eb81321d9c3e582b30c990266017807b01d614bc428407b813205b40a487cd0ece1f2c03d8790829300bc04c80eb8a5e00a427081ec813305b43e687cb0f9e026427080290a5e141c282814b029207bc199801b06520ee40758b17001224a2075c8c702da138401487cf0efa057c0c9818f01d615342cd8cf283df00bc4018c6482bf1df43e7815f118e064c0c780eb04ca07bc1b08bed0d1d03ae33280ea83df09940e4872483db141c282871906660ca40d9416d8a5e07b401781ef0f9e29840b641ef89c20c942bb87190a0a12bc2a8416d8f9600bc5438a0103de1f3c0b689b483df07bc543802f0a5e1f3c30a83ed054a298450081f38c4607c639e86f302a61f2a0f7c1ed0efa14bc57a801c83db) (q (ReplayFast.packedGroup 6 0x4c43c8429081a036c01787c3046200141fb88270e7617dc03887cf0e5a011c232855500960064397814f11ba183a028c40d0026036c01787c307ee01c407580050f9e01441188879085202e42aa804b0e5e1cf430782610032274c023812f15c6053c363820903b62dc432840198032074c0a6811d054a25142f3412f81a633ea07cc0db000a004c214840d005e1f0c1fb807101d61f3c463808b01721554027812301f21df447787908247006415140f983d21f3c58b849b16aa05bc64781d5008e1794571859b0d8e21640b6405180a20f4c042c01301b60014206802f0f8601c407587cf1a7a02e402580f90e7a16c40b64051810a038400980db000a103401787c307ee01c407587cf1a7a022c05c855500a1038600980db000a103401787c300e203ac3e7859b1a7a05b405c804b0e79021634e801f01c2166c5e4808481c3103400980db005e1f0c03880eb01c208c443c81d1085204742f385550171047626683e906f50386070810f81d6036c00980711a7a103401780050362068400f87c3017203e402783d3068103e606d8005002603ac34e840d005e1f0c03887cf00961cbc39e860f02da06243e385690f460c8460286cd0d761e441ab8b41028a0eec325404f81b6004c075869d081a00bc3e18071085217f4025872f0c1e09843e383f70f462dc4091404b8f860fdc075840d0d96105c20a87c7051613bc2b5804b009e19640f18ab481c3103400980db005e1f0c1fb807101d600143e785ff0852022c05c85550bca06bc2a640b987ee103430584650e5e1ba436584150f8e0a2c18d83230096013c383408b8d3a059c05c86eb188101462a68b9b0bcd004e06d812f0b4e004c028810f0ecd004e0eb80dd0f860fdc0758051081a004c39786e90d961a14070808b01f21d5469c88d681171db43b1874509ae10bc04583b481c30fdc36586e90cb204740ee81e30ec61d142948847011704fc18c401380a204bc16e80eb01b6037409d82390f860fdc2e580050f9e182c307818902ae004c3b687630e8a15a4217800d011609ea009c1690a6a09e400981dd0cb2194432785f30e7a1b9437a869501c21a7451d85108027103408e8d3900260e6c14c415781ba1f0c305860f0312103402881690a6a03ac2e58d5d0d3a09e426984dd0f521d5469c801306320e6c1cc81e482771f0c1fb80eb0efa2e2409d892f0c161db43b1874506420034217852905322afc278867102b504ee3be80db000a1f3c548872e825f036c094c00502f61f3a028c1290a5a036c300821b144e10f420680eb01ba00143e787670f461d3c0ee806b00a208b410587ba825303ac06e88bb01d6182406d80050f9e0a442d38767043e103402881fa821f1f2c087872f0355043e34287c701f31d3c0a0846e81d7036c0028609081a220407540ef87aa0e5c10c40dd881a00ba06dc40d005e182423f40cb844e050409440c3900a09fc0f480c511e102f61378a0281771cf439f86cb0de624fc05bc6a1038e0c6205aca5f002a032a048c19f0f961df4153874f0f460e8c37182e480931f3405b8049017602443b380050f9e02f430085190efa0aa405a40bd83d6086c03c808f000a1f3c3be82a90c6102ee02487cd000a1df403c871081230afc3e640498f9a101c13a819f016e012405d80bd01221d9a05ec4730f6502ee03c808f0f5a1eac29b87a881231f34024840701221f1c1db87c307ee20543a740b78f9a01243c880b711961f1a05bc3b710ce02dc092887910a208c414a82b30a3210a427687a3183a048c3d940b788e61ecc1db87c3012213b41fb81a8812301e4404843d0c0608d410d800500f2101c0dd8090809300143e787cd00f20d3c21c85ff0c0614bc05d8071046a1f2c14e8079000a1f3c1db80490c06086c2ff85190f86050405e866503ba25fc05b86f10f321a0c47b8a8e817b00143e7807901ba1df413a81c1011e155420e40bb81621f3205bc557152e149c37283fd07fe212c419887b0d4202541a340b1800a1f3c05880b7054a185426340b780f210e400285ff0c06086c058887910ce14643e780b70fd61dc447381dd12bd02de03c8439000a180c10d80b110f2219c04787cf016e043c3b740b7816210e42ff852f0c06086c43c80b7023a03e205bc079087200142ff8603043621e4433808f0a321f3c07c8b890526185424580ee8163001421c8603043601e411b819f03d602460c780968103134c31e406f89a6073c288402d805a0204058809100de1d9a048c001016e02c442885190a5e024205bc0b1005a182461987cf005611fa058c02d0162186404040b18f9e00042458198805b00dc3e48001091600b40588b5b0d3a02dc0cc87ce816f1f1c6b988e6813f07a413f89e7013e23c2058c02d000221e442884350a32024601b87c90f96023c2ac80b6805b00dc3e4800109161d9c0168a010f862adc3be826b03be18ac31382cb0b3602442dc87cb0ab21364222406f8002122c55b877d006e1f243e582690de2204a016c767005600743be821f03ba000401b84010f9e1f242d482ff054a01bc3e38517005a033440e832f146a02c411a85fd087502c601587cf006e1f24200801d0efa16a403787c70ece077410f82ff054a145c01680cd103a0cbc51a852d0f96136438f87a30a4a1444052cb310de100b62fb802c80df13644cb851f153d) (ReplayFast.packedGroup 6 0x504089403388f6008419589c50ff2006c06785ff0bbe0bda010c9cf075e0e842a540098006002412c82611116028444b89d9000e05d40b780d512f611c400d87cd0756008401280331962109c5d38215006e10a431682c30f9e1f3400182dd100a0cc42e5876702b21f1a019c00702ea008401280031116007c0b7897b0012096423880a113b22f9c019842104fa2d3c41084a901f50086001888b000e007c0b7897b0f9a002412c80d5003611c413080cd0a92028444b89d9004200d40238be700b609f45a784a9018a191c05681dd02f900d605080dd196100260038003111603342a480a113b2007c0ba816f001200d4057801b004a11c41d583a7084e10d41a483d1007b18a4254401f82de2f0a003c0031116001c00f85f707e6207200fc9d918ba097a003c007008e000c581801f003600f40ce857d04ae096c3e681e914c6282407a403d9116224c2a68b17103e0a0c2fb84e7006a09f2003c007003f0ebc1d0854e800f000c581888b0142001c23d8283090a095c4498433103a268c4e28426800f000c44580a10036001c64b82df0256271421384330909001e001801b0486222c2fb84e709c226842428005003d000e0f6800704a6000c12889d901e200f406c800918ba01141dc8005090a0e041d7854e808b00f4003825304a2276400180a118ba00d400480f101b2017c3e68897049220b43e788c90a9e15541d7801b0336083c00f86470292011202fc9a30a9e23241dc83c70c4d00f600382510006276462e80a1112e002401a8253049211ec22d82c711e200f419889a30316050c2a7403d88f616d4198400387be100400380c90005005e3b082710ec5001e003801708c200e60bb879504ed005e0f6801713b2093c273805f054a1f3401c85530aa2166c06c8555059e278c3e740398f9a005c02f80a100720a941848389105a00f40398426807b1f3c3e68429086610dc01b86210e821b7c146401780be028401c8007054a20740218c9701b6152412e81ed01c2005c167838f078e22843e6803d00e7011c07a403d8f9a13440508cb100e61f2c03f843703660c5c074803d0ed903a64a9879081b703a40f687cd059e0b3401280db0142325c2688043103a017c01c82a50c4e0f0c075825d02de14fc07c8cb100e601fc21b81b30bfe0c5c13985190f9629443cb89530ed903e602d84210cc103d63b3806d80da1e42075c0db048e1e542a740e981c22c744bd40e180be02840218039054a1f3400f80371122091200fc7cd014210cc00f86470cc2220454681b281b7028464b881d00be0a942cd854501b20974167855b04c21f3c03c8b470f99017e0508007054a11ec22d82c70f9a1f3c070804300be098414182e90702180c21984a90a1e036a070c2c70f9e11ec3e6845b000e1f0c4ec84e70712093c2a985510b3620c42da83c50aaa00a42418a4f0866325202fc2c7000e11ec162845b014220740218c9704ba05bc2a4854500be32c4504807e81bb028403f84370939017e02f801b01b611c425440db866203165ee83e1182900e60f489d9018a09fc478846100722f9a062c007033e0a9406285f5014204342308261051206dc2cd80d9059e1f3c30f873b0e5609dc3e685550c1903160f489d907be279c1428be7196203d406280d901b605bc123880a81b712ac2a783af162d036640b8ade818b152425583a1162d001e003840108b60e2c2338bc308ba0a0c0b7883104ba17dc38d4007800e00ac15282d915be00ac3e781ed0f9a117c5e18ce102020984307872910b200b431040c38a3e148c15540bd851a10c43a740bb934e080205cc4e70a7e002412e40b780321f3205ac0e705ed022e1ea80b2810b003c0aa40718c12012403c809b02150176220887880a31b6c397873d12fa12d4305860f03460e645e3404f805a12da025c6c90bda30bc20a8417035a0c7426e880c80771fdc021401f803e1e42011c269022d007e00281510f9d00663d980138032004c07580db000a1f3c206801f1232214428c802f0f86008c39787310d961bcc49f87cb0f461d3c2d080b680471034009801f0462036c01d802f0f8600143e78919003203ac42885190c1e182c13081890046052c074811500360e4c3e587a30e9e168405d82670c3e0a9405e80c30ef900ee3e380db0026007c07589191a7a006406e817f0e5e1b2c15040238422082405a8be8803f03ac00c88bb0032036c00287cf0f960a7c3c840198026103406d80050f9e00bc3e183f70032289c5ad852d0852007c457816d0b36036450e401f8026036c00c852d0c02103407584fb16b6289c038800509a217d42fb84e109c6008c01d801f0096013c2b08cb0809f0314004859102460874647404b804a0b640de830d001216444d5401f803e06545f883e918262c5c24d80af00ba063419e403b802600645ad840d005e1f0c1fb877d0f221a1c39784430cb1008e00c84e10bee036c00280130a5a103407584fb16b601c43e7803b00fe007c07a81470efa2b543c8401981d6036c00980711a7a0064206802f0f86182405c8555004617fc042810f07a603842f381fd03a9008e06d80050f9e03ac0098071081a00bc3e18d3d0172155402883f70032022c27380f9009e008c2db81230bca0e3c642401980a2103400980db005e1f0c03880eb10f210a400c84e902ce02e200cc05109a2))) (q (q (ReplayFast.packedGroup 6 0x143e2802b0f86000c3be87c90f4601ac26c80090ece02743a78227120210c4006879100361f2c5ad8167003e008400a81610b5a302c0e2402183c203fc03b82b5014e085c34880e4802b194c32b867f0029007e04a81850d7a1c0a00dc59d014500563c880030efa07843e58a7b16b619c43e386e7150a2cdc09c8a3c80131364001877d03c209a410f86710d1e1bc45a6821312d633745db81c51026037c50483450ca61d3c33f800d14f5000e00180090036077400f8021004a1f34009802d002a172c01487b30f922f74504806b043e1e8c3a78431001a1eec3e78ab7169e166c2658c3101ae1bdc37c86bd0cee1a540c2815d02b6263405f4029803e1f1200ac01f004a1f3401680210006023c00a87cf03e2349a012c021003e000c03c83b7040e185404787cf14020a940f9401f8092006c00388570a3210cc00287cf0006007c1fa87c9143a01bc47387c70a5a02943e5401f8036001c42b8519000a1f3c0ee8003003e307432786f51a29007e00d800710ae14640ee80030a5a023c476863c8037006c01087670092004c09287b28037007c010876700f21f3400181e901e6196c13f823110f22d6c42887cf026a23c460e816716aa14643e384f50dca2b0c15282f504b6039c00d402180121e4200fc0090f22049c3b38231003e18143e6802d0006005428c8938803f005419884290f9a004c00a8021003e1ecc200809e803f000c3e6802d0f9e349c3a086df0026023c083809d003d008621a8098803f22ec081401b8126046a00ac003058e1242004c0150f66000c00484ed05ba004c3e68079033e13e200ac00909da0b74001801500f21f340b3801b005a1f1428f80e317ba1d9c54987a3013a1b6405e401b80120b740018005171a1f3a00ac003011e002427682dd002a310c0cf8054802b000c04787cb015200263e3801b002a1f3c0048bdd0a5a289c214843700f21f3416e8005000225a400187c9051a136436d86f3023e166c035851080370024001808f00361f343e487cb0ab22a4c3788152803708a43e34009802a1f3c00b87b30f8e004c3e6819f0056001400187cb011e1f0c16e80090a5e213c32a401780f202da00ac003002a0abc3e6807918761cf4379871c802b0abc00a81d90ecd005600d80190006059c03380850f460b7415780150e7a1bcc00186190a4a287400b401b85ba0abc4528014802f000c2e94015802618640018a8b0c3e2aec6978999041a00b2004c523002a0fdc00487b6802b030400a801704e207742e187aa802b148c0e482230e1a1c2c33986850de6057428888130a2a33fc2f7876f06aa04f40254009985e1e3c03087a0800f00640244003800e000c0244007800e1f34001c01300061eca003c003005e001c096819f0ece185c13082b303761f1c3c884d3070d001e001819f051e001c2bb802f01760a942aa87c7095a1d9a003c003000e15f4064828f0a7a096c02082a503b615dc0178a0105661f3c2cd8b711729001e2be8007051e00240cf8079002a02243148627049e04644164015903a1854127845b0712154a004c5f70171001e001802f08160f7a001c003000e028420080390e11001e1ef80150012001c05788171792010c0f68330802b002400189d904aa2c0c00489d904aa139c00a85510706007c00d81ed0909006e00489d904aa139c00a8551061207a42198427008e00945a44015801227641268255000e166c001855516060ebc2be801b032e008400a845f016a0162010c7cd002a00143e782fb13c500563e68037090a2e941154009800e000c004853d0f2a096a004c003000e00844ec80150052002421381ed086600ca004c32b0012006a019c435003e2764003841f090a0e0c0b983cd069500a60018007004200544ec81e9008e00a45a4401f803e2042014c9d903d21d9c0f687cd141201b2012c9d903d211cc5048130802b034c0018007002a151c58140158006001c01089d9002a10d401285bd0696107c10240258006001c01084e7002a10dc01f84330aa2007c4ec8cd30952107c067817301f620f200ac003000e00842738551003e00544e6803b062e0c9c4bd8471019e009401484a901f62f2419840298b661f8a012c9d903d21f3400381ff00a603dc012866d0b661f2c01980290e5d00ce0b5860a80531ba43e3856316dd009630187cf046a0a42010c81d121e325a004c5f7103a0c2465e4007800e002412a881d0bee000c445801f02ea05bc05080210a961fe41c18389003600944e68433006900860f68009103a00a4183800702ea00cc01282550bee000c445801f02de028423883af0042006c01ac437019e00fc01e80fa8053001c0ba8033004a15042aa8029001220740f4800302de0814193832b003607b43e68471083e033c01b86610022019407b862d006a1f3a019c5550052001c0b7800300660f2c316897b08e21f3c3e68037006b2e8c3c84033800e1504004881d0bee000c00f816f13120814193832b006618241c284710c521f3c3e1855509520f4430583d30bba1ccc2ff86df08522d7c3e240338f9a012403c862909523202014c0090bee000c44580a1000e05bc00f881d049611c40198437007e2d3c254825502ea00a42a583830712006c42f80248053000c44580a1001217dc003816f003e207412581e908e200cc21b855500521a743b387c70e9e) (ReplayFast.packedGroup 6 0xcc3be400f801e001e00b8001000a02dc14a83b70022001c0af4011802202dc000800504620ea2008c00700160d3c000805d000900362b380510dd21bcc472839d15420034394873310b21b7c310810514050036001877d14fe329c31a86210ff61d0436f80d0800b0014015802f00063412002c00d0f6600143e7800f80160d3c00440058c3200142598014800b1f143b3800d00061df402482690d1e00143e780010f662824110400d802601243e2800d0ece000c3be81df16e2002c21587c307ee05c2006c0130f9a003403c8049081a1f0c1fb8003039a2e240dc80ab054a087c00987cd00f2000c04b400d8026012400a400b8f46003c000800d001600442988019074a02da00cc00b001a003c00081110ece001430c82bb003100462a180050c320aec00880198f661f143e380cb0e9d00460998000801f0004006802b0c32002c001852f10a20aec5c480190f9a00ec03c84fd0f950036005800100061df4006852f15ea02645ad801c801b002c000800f001a04440588b71005e280415987cf000603f43be400f805e0acc3e7800100061df403c8b8b0f9a2804009898f01f900363e6801307d5002e3d1843500022f74001877d141221e430181650bfe086c28c87670f961d3c3e381411382021c3e68a9708f61f22000c00b0002000c3e583ef00061df400087cb001e003451b826119f9003e00780030016186415d80110f9a0b040dd800c8017003c0058015800630b2008c0130f1e000c3be82a70002003c00987bd026e1d92000c0790062005c5ee8011086e003c00d80010f21004603c87cd001e000c6768a270c06086c00a8167066d003e0078233003e01e443187cd0022006200fc00f003e08cc014401f802200bc15987cb003e000c0e14011801e002c0088068801f003c01087cd0046002401c40238062008600f800d076e1f0c00d87cf091e0082007c023001e01e4042803c801f003c011801f004a01c4006807a804b231c00580030f9a015c01280630f31008e01387c300460fdc00f8c1d00061df40f0864f0dea004c01a87cc804f002c01383b7006d008e001877d03c2007c01182a706ba33543cc8bdd0a3e023c66b8b45008e155c37883fd07fe1a6437e8b2110720254224823b02c5008e46380030efa078400f82130d261bd401a8037004500d660e860900f2023c0618510803f00d43d988c7006a00bc01f801f007a00ec001877d0f86006c1fb8041085a1d543a484d31425010601a802f118e00fc00f803d007614d4017803d0c12030c3e183f700f2000c3be81e100360114020848b134a26a41528047009605e4021404b81021d52023c0810f2d01061fb801b00061df40f080410da61b6c225844d096a12dc3e581ef072a029c02384d30c9e0a6437a831b00fa0232023c0830f2d0116001877d03c21f0c00d87cf031e123c31080410e7900fe01f801f006a073401e403f806a00bc3e1803f07ee006c00f837f00061df40f080450f1a25dc3cb4045803e00d401e80790122006a021c075052d0106348865909a6354201fc035003e006c01e807900061df43c7874d0f7a1e8466a832d07460f6c36d403d8f9a008c009832c8077000c29781e68073002c00980030efa1e3c34387330dbe006c3a681091832013a01ac035024200de0018bdd07f500d6090800900631f34005802d00431f3c00188c7004224144f2401f84660d94119801f10c600a653b8bde803f000c00f802b001602dc0dd82b318be1ecc3e387a316e20baa00fc01b00061df43e7801f00ce00bc3e1848f006a007c3e780671182006c001877d00f21f2c01885a1005100c6001801b0f9e007c4608067005e01e43e587c3091e00c43a086df0e7a1a444848d42806b1f340098b8f0f1d007e001877d0f9e002c119801f0f9a004c01689e50e761cac5ef8863013a1a1c3c7401f80061df43e7800b003e00bc1598a0100672dc407e40298f7a1e3c25f87a0804b1f34463800b00061df454c805680471f34009800b00061df466a82d4803f019c076401b80161f12000c7670f461d3c2188109000201343e540018016000c3be80790f9a000452e400b800e000c3be8049000a1f3c219801b041a17fc30188810a32086c00f8233031e008434786910dce1cac354873d13c221bc245800b0f861f1c24b8ceb09a61e443d1874f11ca099406340218006337200fc1290091006e00d87cb00061df40248791000a1f3c01187668037000c3be80490f22099400287cf0552006c03387cb0e9e072411782e10b4228c200dc7910f96231c001877d009200143e782a904ca06043e3400d8006022a004c00500060024006801b141200b43a787cd044e01e405582a5012d006e0068009000a000c3be8791005a0a9c11187cd00f2025a006c00909160014001877d0cda22843e58791005a1ac400d87cc8013000c3be8009001a00543c887cb0d620fbc00dc261146d00560028003114216cc077400d801214d4001877d00561f0c00282dd08f628243e6874f0f461f140358227001a008400a85cb0b661abc3148187054a0ec44ff868f0d2609a432086f50ece05740ad8b5b03062dc40e58a7d0a21005600687c508621f2c52083dd0db61b6433986b90e562a4c0ad8a4d0322155409a831714ad0026002800300121f3403c808f015602cc1528c6f0c6228241d281d68013)) (q (ReplayFast.packedGroup 2 0x26005834f000e00243e74013800e026c002401180022144002400f8c3a1d0436f8a40801b001c005834f000a02743a740038002001443c842910a21464003812500f21f340168b5b03ea002c16e80030efa003c3e780110bda1f1c3e2800d145d00460008007000a003c3e7812500f21f340168b5b0006) (ReplayFast.packedGroup 1 0xc0008005000e0494005834f002214cc00987cd005a000c0058001000a001c0928009001a1f2c3e285a1001d))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s1833887 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1298,(R u121 Z2096 121),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1509,(R u110 Z2377 110),Z3563⟩,⟨Z749,(R u1 Z1649 1),Z2580,Z3806⟩,⟨(R Z1056 u69 69),Z1881,Z2790,Z4082⟩⟩,⟨⟨(R u71 Z312 71),(R u27 Z1378 27),(R u110 Z2156 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z579,Z1532,Z2416,Z3610⟩,⟨Z792,Z1707,(R u51 Z2653 51),Z3854⟩,⟨Z1110,(R u110 (R u70 Z1940 70) 110),(R u51 Z2811 51),Z4102⟩⟩,⟨⟨(R u65 Z411 65),(R Z1451 u61 61),(R Z2271 u107 107),Z3335⟩,⟨(R u6 Z650 6),Z1558,(R u110 Z2465 110),Z3663⟩,⟨(R u20 Z860 20),Z1746,Z2736,Z3885⟩,⟨(R u20 Z1168 20),(R u71 Z1991 71),(R Z2853 u115 115),Z4122⟩⟩,⟨⟨Z457,Z1481,(R u110 Z2357 110),Z3432⟩,⟨(R u7 Z704 7),(R Z1609 u64 64),(R u121 Z2519 121),Z3763⟩,⟨Z1019,Z1837,Z2762,Z4050⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2040,Z2904,Z4146⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1317 u122 122),(R u121 Z2109 121),Z3158⟩,⟨Z551,Z1513,(R u110 Z2381 110),Z3569⟩,⟨Z758,(R u65 Z1673 65),(R Z2591 u122 122),Z3826⟩,⟨(R u6 Z1077 6),Z1890,Z2794,Z4088⟩⟩,⟨⟨(R u1 Z370 1),(R u20 Z1386 20),Z2223,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R Z602 u5 5),Z1538,(R Z2429 u107 107),Z3616⟩,⟨(R u65 Z828 65),Z1722,(R u20 Z2663 20),Z3873⟩,⟨(R u7 Z1124 7),(R u70 Z1947 70),(R u51 Z2817 51),Z4106⟩⟩,⟨⟨Z424,Z1457,Z2294,Z3372⟩,⟨(R u110 (R u70 Z668 70) 110),Z1569,(R u110 Z2474 110),Z3708⟩,⟨Z880,(R (R (R Z1796 u67 67) u107 107) u115 115),Z2745,Z4019⟩,⟨(R u20 Z1181 20),(R u71 Z2000 71),(R Z2858 u115 115),(R (R Z4127 u43 43) u107 107)⟩⟩,⟨⟨Z466,Z1487,(R u110 Z2361 110),Z3446⟩,⟨(R u71 Z717 71),Z1614,(R u121 Z2532 121),Z3778⟩,⟨Z1034,Z1847,Z2770,Z4054⟩,⟨(R u121 Z1249 121),Z2051,(R Z2910 u128 128),Z4152⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R Z1321 u122 122),Z2121,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨Z563,Z1518,Z2390,Z3575⟩,⟨Z775,(R u65 Z1682 65),(R (R u51 (R Z2616 u19 19) 51) u59 59),Z3830⟩,⟨(R u70 Z1093 70),(R Z1901 u69 69),Z2801,(R (R Z4092 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z383 1),(R u124 Z1414 124),Z2241,Z3318⟩,⟨Z619,Z1544,(R Z2434 u107 107),Z3641⟩,⟨(R u65 Z837 65),Z1730,(R u124 Z2690 124),Z3877⟩,⟨(R u71 Z1144 71),Z1958,(R u51 Z2824 51),Z4112⟩⟩,⟨⟨Z437,Z1466,(R u110 Z2304 110),Z3380⟩,⟨(R u70 Z676 70),(R Z1581 u91 91),Z2488,Z3715⟩,⟨(R (R Z895 u66 66) u84 84),Z1800,(R Z2751 u125 125),Z4023⟩,⟨Z1198,Z2005,(R Z2884 u64 64),Z4133⟩⟩,⟨⟨(R Z473 u66 66),Z1492,(R u110 Z2366 110),Z3509⟩,⟨(R u71 Z726 71),Z1625,Z2548,Z3786⟩,⟨Z1041,Z1851,Z2781,Z4059⟩,⟨(R u121 Z1261 121),(R Z2061 u72 72),(R u57 Z2928 57),Z4163⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u27 (R Z1348 u19 19) 27) u59 59),(R Z2141 u58 58),Z3211⟩,⟨Z574,Z1523,(R Z2404 u43 43),Z3591⟩,⟨(R Z786 u72 72),Z1695,Z2647,Z3837⟩,⟨(R u70 Z1100 70),(R u6 Z1921 6),Z2805,Z4097⟩⟩,⟨⟨(R u65 Z403 65),Z1428,(R u124 Z2266 124),Z3327⟩,⟨(R Z628 u69 69),Z1549,(R (R Z2459 u46 46) u64 64),Z3654⟩,⟨(R u20 Z849 20),(R Z1741 u66 66),(R Z2721 u61 61),Z3881⟩,⟨(R u71 Z1153 71),(R u7 Z1976 7),Z2840,Z4116⟩⟩,⟨⟨Z450,(R Z1477 u125 125),(R u110 Z2311 110),Z3386⟩,⟨(R u7 Z691 7),(R Z1585 u91 91),(R u57 (R u51 Z2499 51) 57),Z3759⟩,⟨(R u20 (R Z973 u19 19) 20),Z1824,Z2755,Z4028⟩,⟨(R (R Z1214 u72 72) u84 84),Z2023,Z2891,Z4140⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1500,(R u110 Z2371 110),Z3519⟩,⟨(R u71 Z732 71),(R Z1638 u128 128),(R Z2566 u58 58),Z3792⟩,⟨(R Z1051 u69 69),Z1869,Z2785,Z4078⟩,⟨(R Z1292 u58 58),(R u57 Z2072 57),(R u121 Z2944 121),(R Z1292 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1307,(R u121 Z2098 121),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z527,Z1510,(R u110 Z2378 110),Z3564⟩,⟨Z751,(R u1 Z1650 1),Z2583,Z3808⟩,⟨(R u6 Z1069 6),Z1884,Z2791,Z4083⟩⟩,⟨⟨(R u71 Z313 71),(R u27 (R u20 Z1380 20) 27),Z2158,(R (R Z3237 u59 59) u61 61)⟩,⟨Z580,Z1533,Z2418,Z3613⟩,⟨(R u1 Z798 1),Z1710,(R u51 (R u20 Z2654 20) 51),Z3861⟩,⟨(R u7 Z1113 7),(R u70 Z1941 70),(R u51 Z2812 51),(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z412 65),(R Z1453 u61 61),Z2276,Z3337⟩,⟨(R u70 Z661 70),Z1562,Z2466,Z3665⟩,⟨Z863,(R u51 Z1749 51),Z2738,Z3886⟩,⟨(R u20 Z1170 20),(R u71 Z1993 71),(R Z2854 u115 115),(R (R Z4123 u43 43) u107 107)⟩⟩,⟨⟨Z459,Z1482,(R u110 Z2358 110),Z3439⟩,⟨(R u7 Z706 7),(R Z1610 u64 64),(R u121 Z2522 121),Z3764⟩,⟨Z1022,Z1839,Z2764,Z4051⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2042,(R Z2906 u128 128),Z4148⟩⟩⟩,⟨⟨⟨Z141,(R Z1318 u122 122),(R Z2112 u107 107),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z553,Z1514,Z2382,Z3570⟩,⟨(R Z760 u8 8),(R u65 Z1675 65),(R Z2592 u122 122),Z3827⟩,⟨(R u70 Z1086 70),Z1892,Z2796,Z4089⟩⟩,⟨⟨(R u1 Z373 1),Z1387,Z2234,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z612,(R u27 Z1539 27),(R Z2430 u107 107),Z3619⟩,⟨(R u65 Z830 65),Z1724,(R u20 Z2666 20),Z3874⟩,⟨(R u7 Z1126 7),(R u110 (R u70 Z1949 70) 110),(R u51 Z2818 51),Z4108⟩⟩,⟨⟨Z425,Z1459,(R (R Z2297 u46 46) u61 61),Z3373⟩,⟨(R u70 Z670 70),Z1570,(R u110 Z2476 110),Z3710⟩,⟨Z889,(R (R (R Z1797 u67 67) u107 107) u115 115),(R Z2747 u125 125),Z4020⟩,⟨(R Z1187 u8 8),(R u71 Z2002 71),Z2859,(R (R Z4128 u43 43) u107 107)⟩⟩,⟨⟨(R Z468 u66 66),Z1488,(R u110 Z2362 110),Z3463⟩,⟨(R u71 Z720 71),Z1618,(R Z2537 u115 115),Z3780⟩,⟨Z1035,Z1848,Z2771,Z4055⟩,⟨(R u121 Z1251 121),Z2054,(R Z2911 u128 128),Z4158⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u27 (R Z1344 u19 19) 27) u59 59),Z2126,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z566,Z1519,Z2392,Z3577⟩,⟨Z777,(R u65 Z1685 65),(R (R u51 (R Z2618 u19 19) 51) u59 59),Z3831⟩,⟨(R u70 Z1095 70),Z1905,Z2802,Z4093⟩⟩,⟨⟨(R u65 Z396 65),(R u124 Z1417 124),(R u124 Z2261 124),Z3319⟩,⟨Z622,(R u27 Z1545 27),Z2435,Z3645⟩,⟨Z840,Z1731,(R (R Z2696 u84 84) u115 115),Z3878⟩,⟨(R u71 Z1146 71),(R u7 Z1967 7),Z2834,(R (R Z4113 u43 43) u107 107)⟩⟩,⟨⟨Z440,Z1468,(R u110 Z2306 110),Z3382⟩,⟨(R u110 (R u70 Z677 70) 110),(R Z1582 u91 91),(R u57 (R u51 Z2490 51) 57),Z3737⟩,⟨(R (R Z897 u66 66) u84 84),Z1803,(R Z2752 u125 125),Z4024⟩,⟨Z1204,Z2011,(R Z2885 u64 64),Z4136⟩⟩,⟨⟨Z474,Z1494,(R u110 Z2367 110),Z3510⟩,⟨(R u71 Z727 71),(R Z1635 u128 128),(R Z2562 u58 58),Z3787⟩,⟨Z1043,Z1852,Z2782,Z4061⟩,⟨(R Z1263 u91 91),(R Z2063 u72 72),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4164⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1375,(R (R Z2142 u46 46) u58 58),Z3231⟩,⟨Z575,Z1525,Z2410,Z3596⟩,⟨(R Z787 u72 72),Z1701,(R u51 Z2648 51),Z3839⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),Z2806,Z4098⟩⟩,⟨⟨(R u65 Z405 65),Z1430,Z2267,Z3328⟩,⟨Z633,Z1550,(R (R Z2461 u46 46) u64 64),Z3656⟩,⟨Z854,(R Z1742 u66 66),(R Z2722 u61 61),Z3882⟩,⟨(R u71 Z1156 71),(R u7 Z1977 7),Z2841,Z4118⟩⟩,⟨⟨Z451,(R Z1478 u125 125),Z2320,Z3390⟩,⟨(R u7 Z697 7),(R Z1586 u91 91),(R u57 (R u51 Z2502 51) 57),Z3760⟩,⟨(R u20 (R Z975 u19 19) 20),Z1825,Z2756,Z4030⟩,⟨Z1216,Z2025,Z2892,Z4142⟩⟩,⟨⟨Z501,Z1502,(R u110 Z2372 110),Z3521⟩,⟨Z735,(R Z1639 u128 128),Z2570,Z3801⟩,⟨(R Z1053 u69 69),(R Z1874 u5 5),Z2786,Z4079⟩,⟨(R Z1293 u58 58),(R u57 Z2074 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z1293 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1309,(R u121 Z2100 121),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z528,Z1511,(R u110 Z2379 110),Z3566⟩,⟨Z752,(R u1 Z1655 1),(R Z2588 u122 122),Z3817⟩,⟨(R u6 Z1071 6),Z1886,Z2792,Z4085⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u27 Z1381 27),(R u110 Z2161 110),Z3257⟩,⟨Z590,Z1534,Z2422,Z3614⟩,⟨(R u65 Z824 65),(R Z1716 u2 2),(R u51 (R u20 Z2657 20) 51),Z3866⟩,⟨(R u7 Z1118 7),(R u70 Z1944 70),(R u51 Z2813 51),Z4104⟩⟩,⟨⟨Z417,Z1455,Z2287,Z3339⟩,⟨(R u70 Z664 70),Z1563,Z2470,Z3690⟩,⟨Z876,(R u51 Z1752 51),Z2739,Z4016⟩,⟨(R u20 Z1174 20),(R u71 Z1994 71),(R Z2855 u115 115),(R (R Z4124 u43 43) u107 107)⟩⟩,⟨⟨Z460,Z1485,(R u110 Z2359 110),Z3443⟩,⟨Z709,(R Z1612 u64 64),(R u121 Z2523 121),Z3775⟩,⟨(R Z1027 u5 5),Z1841,Z2767,Z4052⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2043,(R Z2907 u128 128),Z4149⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z1319 u122 122),Z2117,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z556,Z1516,Z2384,Z3572⟩,⟨Z771,(R u65 Z1676 65),(R Z2593 u122 122),Z3828⟩,⟨(R u70 Z1089 70),Z1895,Z2797,Z4090⟩⟩,⟨⟨(R u1 Z376 1),(R u20 Z1389 20),Z2236,(R (R Z3263 u123 123) u125 125)⟩,⟨Z616,(R u27 Z1540 27),(R Z2431 u107 107),Z3620⟩,⟨(R u65 Z832 65),Z1725,(R u124 Z2684 124),Z3875⟩,⟨(R u7 Z1130 7),(R u70 Z1950 70),(R u51 Z2819 51),Z4109⟩⟩,⟨⟨Z431,Z1460,(R (R Z2299 u46 46) u61 61),Z3375⟩,⟨(R u70 Z673 70),Z1575,Z2479,Z3712⟩,⟨(R (R Z892 u66 66) u84 84),(R (R (R Z1798 u67 67) u107 107) u115 115),(R Z2748 u125 125),Z4021⟩,⟨Z1191,(R u71 Z2003 71),(R Z2880 u64 64),(R (R Z4130 u43 43) u107 107)⟩⟩,⟨⟨(R Z469 u66 66),Z1490,(R u110 Z2363 110),Z3472⟩,⟨(R u71 Z721 71),Z1619,Z2541,Z3783⟩,⟨Z1037,Z1849,Z2776,Z4056⟩,⟨(R u121 Z1252 121),(R Z2059 u72 72),(R u57 Z2926 57),Z4160⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u27 Z1345 27) u59 59),(R (R Z2138 u46 46) u58 58),(R u110 Z3204 110)⟩,⟨Z567,Z1520,Z2396,Z3579⟩,⟨Z781,Z1687,(R (R u51 (R Z2619 u19 19) 51) u59 59),Z3833⟩,⟨(R u70 Z1097 70),(R u6 Z1909 6),Z2803,Z4094⟩⟩,⟨⟨(R u65 Z399 65),(R u124 Z1420 124),(R u124 Z2263 124),Z3320⟩,⟨Z625,(R u27 Z1546 27),(R (R Z2456 u46 46) u64 64),Z3651⟩,⟨Z845,Z1733,Z2700,Z3879⟩,⟨(R u71 Z1150 71),(R u7 Z1968 7),Z2835,Z4114⟩⟩,⟨⟨(R Z442 u2 2),Z1471,(R u110 Z2307 110),Z3384⟩,⟨(R u110 (R u70 Z679 70) 110),(R Z1583 u91 91),(R u57 Z2493 57),Z3757⟩,⟨(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115),Z1808,Z2753,Z4025⟩,⟨(R (R Z1210 u72 72) u84 84),Z2016,Z2886,Z4138⟩⟩,⟨⟨(R u27 Z477 27),Z1496,(R u110 Z2368 110),Z3512⟩,⟨(R u71 Z729 71),(R Z1636 u128 128),(R Z2563 u58 58),Z3789⟩,⟨Z1045,Z1860,Z2783,Z4062⟩,⟨Z1269,Z2064,(R u121 Z2942 121),Z4167⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u27 Z1376 27),(R (R Z2143 u46 46) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z577,Z1526,Z2411,Z3598⟩,⟨(R Z789 u72 72),Z1704,(R u51 Z2650 51),Z3840⟩,⟨(R u70 Z1103 70),(R u70 Z1935 70),(R u51 Z2807 51),Z4100⟩⟩,⟨⟨(R u65 Z408 65),Z1433,(R u124 Z2268 124),Z3331⟩,⟨(R u6 Z638 6),(R u27 Z1552 27),(R u110 Z2462 110),Z3658⟩,⟨(R u20 Z856 20),(R Z1744 u66 66),Z2730,Z3883⟩,⟨Z1158,(R u7 Z1978 7),Z2846,Z4119⟩⟩,⟨⟨Z453,(R Z1479 u125 125),(R Z2328 u125 125),Z3415⟩,⟨(R u7 Z701 7),Z1587,(R u57 (R u51 Z2503 51) 57),Z3761⟩,⟨(R u20 (R Z976 u19 19) 20),Z1828,Z2758,Z4031⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2028,Z2897,Z4143⟩⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z1505,(R u110 Z2374 110),Z3522⟩,⟨Z739,(R u1 Z1644 1),Z2571,Z3803⟩,⟨(R Z1054 u69 69),(R Z1875 u5 5),Z2787,(R (R Z4080 u43 43) u107 107)⟩,⟨(R Z1294 u58 58),(R u57 Z2081 57),(R u124 Z3098 124),(R Z1294 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1312,(R u121 Z2107 121),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z529,Z1512,(R u110 Z2380 110),Z3568⟩,⟨Z755,(R u65 Z1670 65),(R Z2589 u122 122),Z3823⟩,⟨(R u6 Z1074 6),Z1889,Z2793,Z4086⟩⟩,⟨⟨Z368,(R u27 (R u20 Z1383 20) 27),(R Z2167 u122 122),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z596,(R u27 Z1535 27),Z2424,Z3615⟩,⟨(R u65 Z826 65),Z1721,(R u20 Z2660 20),Z3868⟩,⟨(R u7 Z1120 7),(R u110 (R u70 Z1946 70) 110),Z2815,Z4105⟩⟩,⟨⟨Z421,Z1456,Z2289,Z3341⟩,⟨(R u70 Z667 70),Z1564,(R u110 Z2472 110),Z3707⟩,⟨Z878,(R (R Z1768 u3 3) u43 43),Z2742,Z4018⟩,⟨(R u20 Z1176 20),(R u71 Z1999 71),(R Z2857 u115 115),(R (R Z4125 u43 43) u107 107)⟩⟩,⟨⟨Z463,Z1486,(R u110 Z2360 110),Z3445⟩,⟨(R u71 Z714 71),(R Z1613 u64 64),(R u121 Z2531 121),Z3776⟩,⟨Z1032,Z1844,Z2768,(R (R Z4053 u43 43) u107 107)⟩,⟨(R u57 Z1235 57),Z2045,(R Z2909 u128 128),Z4151⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R Z1320 u122 122),Z2119,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z559,Z1517,Z2385,Z3574⟩,⟨Z772,(R u65 Z1681 65),(R (R u51 Z2615 51) u59 59),Z3829⟩,⟨(R u70 Z1091 70),(R Z1900 u69 69),Z2800,Z4091⟩⟩,⟨⟨(R u1 Z379 1),(R u20 Z1392 20),Z2238,Z3317⟩,⟨Z618,(R u27 Z1541 27),(R Z2433 u107 107),Z3632⟩,⟨(R u65 Z835 65),Z1727,(R u124 Z2687 124),Z3876⟩,⟨(R u71 Z1139 71),(R u110 (R u70 Z1951 70) 110),(R u51 Z2823 51),Z4111⟩⟩,⟨⟨Z434,Z1465,(R u110 Z2303 110),Z3376⟩,⟨(R u110 (R u70 Z674 70) 110),Z1576,(R Z2486 u128 128),Z3713⟩,⟨(R (R Z894 u66 66) u84 84),Z1799,(R Z2750 u125 125),(R (R Z4022 u43 43) u107 107)⟩,⟨Z1193,(R u71 Z2004 71),(R Z2881 u64 64),(R (R Z4131 u43 43) u107 107)⟩⟩,⟨⟨(R Z472 u66 66),Z1491,(R u110 Z2365 110),Z3508⟩,⟨(R u71 Z723 71),Z1624,Z2547,Z3784⟩,⟨Z1039,Z1850,Z2780,Z4058⟩,⟨(R u121 Z1260 121),(R Z2060 u72 72),(R u57 Z2927 57),Z4161⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u27 (R Z1346 u19 19) 27) u59 59),(R (R Z2140 u46 46) u58 58),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z570,Z1522,Z2398,Z3589⟩,⟨Z784,Z1693,(R (R u51 (R Z2620 u19 19) 51) u59 59),Z3835⟩,⟨(R u70 Z1099 70),(R u6 Z1912 6),Z2804,Z4095⟩⟩,⟨⟨(R u65 Z402 65),(R (R Z1422 u84 84) u91 91),(R u124 Z2265 124),Z3321⟩,⟨(R Z627 u69 69),(R u27 Z1547 27),(R (R Z2458 u46 46) u64 64),Z3653⟩,⟨(R u20 Z847 20),Z1736,Z2713,Z3880⟩,⟨(R u71 Z1152 71),(R u7 Z1973 7),Z2836,Z4115⟩⟩,⟨⟨(R Z443 u2 2),(R Z1476 u125 125),(R u110 Z2309 110),Z3385⟩,⟨Z686,Z1584,(R u57 Z2497 57),Z3758⟩,⟨(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115),Z1820,Z2754,Z4027⟩,⟨(R (R Z1212 u72 72) u84 84),Z2019,Z2889,Z4139⟩⟩,⟨⟨(R u27 Z480 27),Z1497,(R u110 Z2369 110),Z3515⟩,⟨(R u71 Z730 71),(R Z1637 u128 128),(R Z2565 u58 58),Z3791⟩,⟨Z1048,Z1866,Z2784,Z4077⟩,⟨(R Z1291 u58 58),(R u57 Z2070 57),(R u121 Z2943 121),(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u27 (R u20 Z1377 20) 27),(R u110 Z2154 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z578,Z1528,Z2412,Z3602⟩,⟨(R Z791 u72 72),Z1705,(R u51 (R u20 Z2651 20) 51),Z3841⟩,⟨Z1105,(R u70 Z1938 70),Z2808,Z4101⟩⟩,⟨⟨(R u65 Z409 65),(R Z1450 u61 61),(R u124 Z2269 124),Z3333⟩,⟨(R u6 Z647 6),(R u27 Z1553 27),(R u110 Z2463 110),Z3661⟩,⟨(R u20 Z858 20),(R Z1745 u66 66),Z2733,Z3884⟩,⟨Z1163,(R u71 Z1988 71),Z2847,Z4121⟩⟩,⟨⟨Z454,(R Z1480 u125 125),(R u110 Z2356 110),Z3425⟩,⟨(R u7 Z703 7),Z1589,(R u57 Z2505 57),Z3762⟩,⟨Z1004,Z1836,Z2761,Z4049⟩,⟨(R u57 Z1223 57),(R Z2034 u8 8),Z2898,Z4145⟩⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1508,(R u110 Z2376 110),Z3545⟩,⟨Z746,(R u1 Z1647 1),Z2579,Z3805⟩,⟨(R Z1055 u69 69),Z1879,Z2788,Z4081⟩,⟨Z1297,(R u57 Z2083 57),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z1297⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1833887 ok1833887)
