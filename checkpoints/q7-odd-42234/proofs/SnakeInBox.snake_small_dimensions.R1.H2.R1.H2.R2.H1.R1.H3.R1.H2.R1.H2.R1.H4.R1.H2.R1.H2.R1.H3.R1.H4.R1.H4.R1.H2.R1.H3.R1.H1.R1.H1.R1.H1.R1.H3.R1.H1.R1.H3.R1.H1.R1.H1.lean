import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1711436585126035516) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 17046683653) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 121510733439179)) (node (node (lf 647215) (lf 3522841) (lf 647215) (lf 647215)) (node (lf 7315234853) (lf 15704342545) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 9371954918371161194654)) (node (node (lf 100615985488019) (lf 3342667) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661834773) (lf 138550679928886) (lf 33538661834773) (lf 33538661834773)) (lf 15906480331) (lf 15973802182)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (lf 121510599237829) (lf 1957999))) (node (node (node (lf 1597587) (lf 140203773386943) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 589831) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 12839492374438441746460)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 4228243499) (lf 1785880) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 123710025179297)) (node (node (lf 84628054252200188107210760) (lf 3539285) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 828761849185206420) (lf 14362869846) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449862223) (lf 1621361843396968520)) (node (node (lf 53328528777241) (lf 3539325) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221082) (lf 12617996333166656897046) (lf 17114718415))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 101716705222821) (lf 16643981319) (lf 101716705222821) (lf 101716705222821)) (lf 869298094524989600) (lf 139103053717661)) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (lf 99135164195684672269221896) (lf 7181492323)) (node (node (lf 981871590655615122) (lf 3440993) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 100617327796375) (lf 16643981384) (lf 100617327796375) (lf 100617327796375)) (lf 12396576851988690042896) (lf 131407546245291)) (node (node (lf 87650737709102135901454371) (lf 196613) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187741) (lf 1777753) (lf 130857723101360))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 1572881) (lf 102815948431523) (lf 102815948431523)) (lf 14161633475) (lf 140202833862875)) (node (node (lf 117110136283283) (lf 3424579) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 13134568224772871192612)) (node (node (lf 14832345243) (lf 3359083) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 128657222615126) (lf 66524279119897) (lf 66524279119897)) (lf 14698602707) (lf 16980484331)) (node (node (lf 88255274378863047984037892) (lf 14362001413) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 66526426865689) (lf 2039992)))) (node (node (node (node (lf 548871) (lf 16980345020) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 196615) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 1695889) (lf 3277083) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 16912449553) (lf 12684992683) (lf 12684992683)) (lf 1026937276964839556) (lf 53332690051161)) (node (node (lf 819742003734659206) (lf 3178833) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363464596172608782356) (lf 116560715481146) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738501) (lf 130857387475110)) (node (node (lf 10805829783) (lf 3449251) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550665770) (lf 138553766936676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 990910679573217476) (lf 69826438324271))) (node (node (node (lf 73733) (lf 140203706269886) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 14362001415) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691389105) (lf 123709890977949)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 15704342552) (lf 7449600047) (lf 7449600047)) (lf 963883583311200390) (lf 123709890896033)) (node (node (lf 1270031589472165906) (lf 3473751) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 34638441930775) (lf 15436611686) (lf 34638441930775) (lf 34638441930775)) (lf 14966989007) (lf 61030211084331)) (node (node (lf 123708011454623) (lf 3441023) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 119311441748119) (lf 131407411994799))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 828755251310133384) (lf 17046683655) (lf 828755251310133384) (lf 828755251310133384)) (lf 5570601027) (lf 9298167940976408625308)) (node (node (lf 7748434236364146507923) (lf 3211577) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 136350717116456) (lf 11879702697) (lf 11879702697)) (lf 1486230763086635074) (lf 7181459491)) (node (node (lf 1946378261) (lf 3260771) (lf 1946378261) (lf 1946378261)) (node (lf 828762948696850582) (lf 14631469140) (lf 828762948696850582) (lf 828762948696850582)) (lf 1008921229322190992) (lf 130857723322538)) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 48934106603545) (lf 1007715))) (node (node (node (lf 1417373) (lf 3178773) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 14227767313) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 123710025162911)) (node (node (lf 954862087049461892) (lf 3227973) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550840499) (lf 139650057355316) (lf 12550840499) (lf 12550840499)) (lf 6241755211) (lf 15369535652)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 15034171488) (lf 101717107974313) (lf 101717107974313)) (lf 14698569875) (lf 130307900350669)) (node (node (lf 125906229436579) (lf 15033171973) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 66526426767385) (lf 8523849851)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952419553286) (lf 12080021511) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200551866527) (lf 53332555767885)) (node (node (lf 1433759) (lf 3391779) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 11274616856) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 53332555800657)) (node (node (lf 7896026205551422750854) (lf 3227987) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447603) (lf 125356808634426) (lf 103916265447603) (lf 103916265447603)) (lf 1695823) (lf 6913040425)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559979) (lf 138553901154406) (lf 105016045559979) (lf 105016045559979)) (lf 990909030104334484) (lf 13503584176538181550126))) (node (node (node (lf 1122437) (lf 3195139) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 15033171975) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 139103053766861)) (node (node (lf 5570207763) (lf 3375413) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 98967321215016) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 1013431976714764448)) (node (node (lf 102814874558611) (lf 3195229) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 17047224446) (lf 30239992635415) (lf 30239992635415)) (lf 16040714443) (lf 61030076801067)) (node (node (lf 1008911880453062800) (lf 57349) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 68723570860077) (lf 122609976631447) (lf 140203773452463))) (node (node (node (lf 79174032212100) (lf 3178765) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831877675) (lf 11274616849) (lf 58827831877675) (lf 58827831877675)) (lf 6644359235) (lf 53332690001951)) (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 102266661453876) (lf 12953460909) (lf 12953460909)) (lf 120410282221763) (lf 6778806309)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813353) (lf 128657088397396) (lf 31339772813353) (lf 31339772813353)) (lf 5704933395) (lf 1941613)) (node (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 66526426882121) (lf 811059))) (node (node (node (lf 253969) (lf 3162391) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 1785873) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 140202699612375)) (node (node (lf 47830433718291) (lf 3227975) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (lf 7315529805) (lf 7449927779)) (node (node (lf 1302559) (lf 3309935) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 16644784248) (lf 136901614297257) (lf 136901614297257)) (lf 51132995510293) (lf 16980484325)) (node (node (lf 125906229502117) (lf 15435874309) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 136904298930389) (lf 8523833403)))) (node (node (node (node (lf 1204359) (lf 1720444884832075838) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 12482723847) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548590) (lf 68725987057693)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 1572888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98530627489893313900199942) (lf 12986944728738332016672)) (node (node (lf 48930482233367) (lf 3391829) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (lf 5302214727) (lf 8121000009)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276699) (lf 139653681234026) (lf 105015911276699) (lf 105015911276699)) (lf 52232641470535) (lf 16040943791))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 15435874311) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 869299194305118384) (lf 123709890928797)) (node (node (lf 10134659219) (lf 3506485) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 11274879016) (lf 12819226791) (lf 12819226791)) (lf 48933703852103) (lf 6913040483)) (node (node (lf 120407194820755) (lf 3277151) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437233557518980268054) (lf 15033172040) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 109412288176133265261412394)) (node (node (lf 6644080675) (lf 139269) (lf 6644080675) (lf 6644080675)) (lf 11658617006051033448476) (lf 999917878962176150) (lf 16040730801))) (node (node (node (lf 237573) (lf 3293453) (lf 237573) (lf 237573)) (node (lf 10994520702001000833058) (lf 12214255633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 46732801187861) (lf 3162431) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 129206509461699) (lf 7315693637)) (node (node (lf 6241624093) (lf 3457383) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136297) (lf 14631485526) (lf 66524279136297) (lf 66524279136297)) (lf 14430150867) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 589829) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 66526963769429) (lf 1720498))) (node (node (node (lf 385031) (lf 3375385) (lf 385031) (lf 385031)) (node (lf 4094009387) (lf 15301640209) (lf 4094009387) (lf 4094009387)) (lf 97926681115943859833552900) (lf 140202699579599)) (node (node (lf 47832446984211) (lf 3424585) (lf 47832446984211) (lf 47832446984211)) (node (lf 6863008549520194945170) (lf 125356540198966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 100344827939109294114947140) (lf 61029808365607)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184553) (lf 126458870415456) (lf 136902151184553) (lf 136902151184553)) (lf 12544200348022960848916) (lf 16980484269)) (node (node (lf 8412526040113757855876) (lf 16643981317) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405487) (lf 136354476007638) (lf 1711436586065690716))))) (node (node (node (node (node (lf 286725) (lf 139104127525053) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 17046741118) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 121510733373595)) (node (node (lf 9961593105864873607174) (lf 3162395) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315365933) (lf 15704662122) (lf 7315365933) (lf 7315365933)) (lf 954875284410613892) (lf 9371954918371161129118)) (node (node (lf 118208171532435) (lf 3490125) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286629) (lf 139650191573046) (lf 33538930286629) (lf 33538930286629)) (lf 14027432133) (lf 15973802150)) (node (node (lf 6375596055) (lf 3375481) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399019) (lf 126459138850916) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237781) (lf 69826438324327))) (node (node (node (lf 1597603) (lf 17114710238) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 1105992) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 123709890978005)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 15033171992) (lf 7449468971) (lf 7449468971)) (lf 127007486173379) (lf 123710025113761)) (node (node (lf 84628054252200188107194376) (lf 3359063) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846776247694688404) (lf 1786048) (lf 846776247694688404) (lf 846776247694688404)) (lf 100949364644900102929465414) (lf 1621361843262521384)) (node (node (lf 10625473221738958618640) (lf 3359103) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 12617969311018801217558) (lf 17114718383))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 16644104312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 8265136760400524181660)) (node (node (lf 12013723795) (lf 3506487) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879504) (lf 125355600674856) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1663051) (lf 6913024067)) (node (node (lf 981886983818403986) (lf 3490145) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642742935) (lf 16912449608) (lf 105015642742935) (lf 105015642742935)) (lf 14027448525) (lf 130307900137643)) (node (node (lf 11208532131) (lf 1089560) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 53332287348821) (lf 130857723101360))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 1573009) (lf 129204227498147) (lf 129204227498147)) (lf 945866985711370435) (lf 123710025195679)) (node (node (lf 117110136348821) (lf 3490115) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (lf 1679437) (lf 130307497435301)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 136353804124246) (lf 66524279021593) (lf 66524279021593)) (lf 14430134467) (lf 15906726093)) (node (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 66526963769417) (lf 16711876792)))) (node (node (node (node (lf 286739) (lf 139104060407996) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1105944) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 990912328639266970)) (node (node (lf 1302663) (lf 3178785) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 16912621692) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 53332690051153)) (node (node (lf 963857191810515078) (lf 3211601) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11363446580124630417428) (lf 117660227125306) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480325) (lf 130857387475110)) (node (node (lf 12819112095) (lf 3473785) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665754) (lf 139653278580836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8117540287063797563540) (lf 69826438291535))) (node (node (node (lf 172037) (lf 140203706269886) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 14362402902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691389089) (lf 121510733455565)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 16643981336) (lf 11879702699) (lf 11879702699)) (lf 1035941177349128326) (lf 123709622460577)) (node (node (lf 87421711769747) (lf 3490135) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772698647) (lf 15705047146) (lf 31339772698647) (lf 31339772698647)) (lf 16040730831) (lf 59930565173323)) (node (node (lf 123708011454621) (lf 3473791) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504365) (lf 122610110881991) (lf 140203773485263))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 17046757502) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644342851) (lf 1826911)) (node (node (lf 1220629) (lf 3227961) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 138549740404776) (lf 12953460911) (lf 12953460911)) (lf 113813212455107) (lf 106993846205060452603936802)) (node (node (lf 4093878299) (lf 3309923) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552431766) (lf 123159530176596) (lf 855785096552431766) (lf 855785096552431766)) (lf 1728595) (lf 1071986469458493610)) (node (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 53332287348809) (lf 1007699))) (node (node (node (lf 1679517) (lf 3195157) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 14228267092) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 140202833862863)) (node (node (lf 954862087519248516) (lf 3342661) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12148170915) (lf 102266795671606) (lf 12148170915) (lf 12148170915)) (lf 7315497035) (lf 129757741613220)) (node (node (lf 14832345237) (lf 3162479) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297269) (lf 15302606948) (lf 136901614297269) (lf 136901614297269)) (lf 1744981) (lf 130307900350637)) (node (node (lf 99517413531813) (lf 15033475168) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 123709622509781) (lf 8389615723)))) (node (node (node (node (lf 1204357) (lf 69827243663455) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 12080701492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833775) (lf 68725987057749)) (node (node (lf 1695903) (lf 3457315) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 12080021528) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 53332555735073)) (node (node (lf 18143619768341) (lf 3277139) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740197) (lf 126456320278586) (lf 101716973740197) (lf 101716973740197)) (lf 5436465223) (lf 8121016393)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 139653412798566) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573102740) (lf 16040943847))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 22542605918217) (lf 15033491552) (lf 22542605918217) (lf 22542605918217)) (lf 106115557105825) (lf 139103053766813)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 100066832859176) (lf 11745452199) (lf 11745452199)) (lf 48933166964805) (lf 1013431976714698912)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 14227767368) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 109412288176133265261609034)) (node (node (lf 1335331) (lf 1105925) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 118211661586583) (lf 9372022478413690945710))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 58827026554915) (lf 11275477032) (lf 58827026554915) (lf 58827026554915)) (lf 5570650179) (lf 69825498701903)) (node (node (lf 29139004497941) (lf 3506491) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460905) (lf 12886376500) (lf 12953460905) (lf 12953460905)) (lf 129206375243971) (lf 59930162520133)) (node (node (lf 6241394717) (lf 3457381) (lf 6241394717) (lf 6241394717)) (node (lf 31339772813337) (lf 136353669906516) (lf 31339772813337) (lf 31339772813337)) (lf 5839151171) (lf 68726792478821)) (node (node (lf 29139809902627) (lf 12483338298) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 48934106505241) (lf 679987))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 1786001) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042086981) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 3342663) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (lf 6241755205) (lf 7449927751)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703145) (lf 16913219708) (lf 106115288703145) (lf 106115288703145)) (lf 12544200349672429731908) (lf 15906676941)) (node (node (lf 6641602578041397330052) (lf 15436128358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732412989545260630046) (lf 1117015867454570708) (lf 8255266875)))) (node (node (node (node (lf 1335431) (lf 1720444884831944766) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 12483354682) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548574) (lf 68725718556749)) (node (node (lf 139273) (lf 3211559) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 589848) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 12986944727638820388896)) (node (node (lf 84628054144109948558278664) (lf 3424597) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103915996881045) (lf 139650460008506) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 8120999977)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 138555109113976) (lf 105015911211163) (lf 105015911211163)) (lf 47834326425623) (lf 17114718439))) (node (node (node (lf 73735) (lf 3293443) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 15436144742) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305118368) (lf 139103322218701)) (node (node (lf 10403094675) (lf 3522869) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 116559507521576) (lf 16040452263) (lf 16040452263)) (lf 5436416071) (lf 7181475939)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835849238) (lf 15301640264) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 109412288167125515646877738)) (node (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227884572) (lf 972895731106496662) (lf 15906513073))) (node (node (node (lf 368645) (lf 3326221) (lf 368645) (lf 368645)) (node (lf 10994736874783114616866) (lf 12215001142) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161584323) (lf 12913153249393488019486)) (node (node (lf 83418980732527781374738436) (lf 3277119) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 14631206964) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 7315693605)) (node (node (lf 10805813403) (lf 3211625) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136281) (lf 123159664394326) (lf 66524279136281) (lf 66524279136281)) (lf 14698586323) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 1089608) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 53332287332377) (lf 2039929))) (node (node (node (lf 647175) (lf 3408153) (lf 647175) (lf 647175)) (node (lf 7315234859) (lf 15302008932) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 140202699579551)) (node (node (lf 47832447049751) (lf 3457353) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 126456051843126) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 61029808136231)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (node (lf 864792845495992488) (lf 128657893703776) (lf 864792845495992488) (lf 864792845495992488)) (lf 12544200349672429617172) (lf 139104127590605)) (node (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 136354476007636) (lf 1711436586065690684))))) (node (node (node (node (node (lf 155655) (lf 16980476124) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 1187847) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 999920078253867210)) (node (node (lf 1302673) (lf 3195163) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 16643981329) (lf 11879686315) (lf 11879686315)) (lf 1026932878448541828) (lf 9371954918370892693662)) (node (node (lf 118209782145171) (lf 3457359) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661720085) (lf 12886425658) (lf 33538661720085) (lf 33538661720085)) (lf 14832771277) (lf 130857387475110)) (node (node (lf 6375858207) (lf 3408249) (lf 6375858207) (lf 6375858207)) (node (lf 34638710399003) (lf 128658162139236) (lf 34638710399003) (lf 34638710399003)) (lf 119311307415701) (lf 61030076833839))) (node (node (node (lf 873787397950718084) (lf 17114710206) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 14227767303) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421873) (lf 123709890977997)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 15301640216) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 1269787) (lf 3408215) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 15033958496) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 1925227)) (node (node (lf 10625756950164884652048) (lf 3383707) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 846779546229620890) (lf 12617996333166656798742) (lf 140203773485287))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 828759099802173604) (lf 16912449543) (lf 828759099802173604) (lf 828759099802173604)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 14161207443) (lf 3522871) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 126455112319016) (lf 11879702701) (lf 11879702701)) (lf 58829040083011) (lf 6913024035)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 855785096552530086) (lf 17046683720) (lf 855785096552530086) (lf 855785096552530086)) (lf 15101206735) (lf 131407411765419)) (node (node (lf 11476967587) (lf 11274616837) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 48934106603593) (lf 15973613744))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 589841) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 123710025162959)) (node (node (lf 810733704834072708) (lf 3178821) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 5436448843) (lf 15839568068)) (node (node (lf 12684894365) (lf 3457387) (lf 12684894365) (lf 12684894365)) (node (lf 11511308765289750265880) (lf 138552827412566) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14430134419) (lf 15906726061)) (node (node (lf 125905424130211) (lf 1785861) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148527) (lf 53332287234073) (lf 16711876792)))) (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 11274616839) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 999919527894007962)) (node (node (lf 1433735) (lf 3211553) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 17046683665) (lf 11879686309) (lf 11879686309)) (lf 43435608825923) (lf 53332690051105)) (node (node (lf 963870385950048390) (lf 3342673) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11363464594523139899412) (lf 14631256122) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906611405) (lf 8121016421)) (node (node (lf 14966595743) (lf 3506553) (lf 14966595743) (lf 14966595743)) (node (lf 94905178115550791936065562) (lf 128658296356966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 990910679573217428) (lf 69826438291503))) (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 1785863) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691323553) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 16912449560) (lf 11879702695) (lf 11879702695)) (lf 1035945575395639430) (lf 1013431976714764496)) (node (node (lf 102815008792731) (lf 3539287) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680295) (lf 16644571256) (lf 34638307680295) (lf 34638307680295)) (lf 13893198023) (lf 59930565173291)) (node (node (lf 864779649745649808) (lf 3506559) (lf 864779649745649808) (lf 864779649745649808)) (lf 33539064504349) (lf 122610110881943) (lf 140203773485231))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099802157192) (lf 196625) (lf 828759099802157192) (lf 828759099802157192)) (lf 5033746499) (lf 53332690001999)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766697) (lf 139649252048936) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 1876069)) (node (node (lf 6241361947) (lf 3375461) (lf 6241361947) (lf 6241361947)) (node (lf 855784546461073558) (lf 125358553464916) (lf 855784546461073558) (lf 855784546461073558)) (lf 5839167571) (lf 129758144315562)) (node (node (lf 12013887651) (lf 12214255621) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 66526963769431) (lf 1007667))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 14362001425) (lf 129205167022243) (lf 129205167022243)) (lf 46734412161093) (lf 140202833862815)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 12886392886) (lf 12148170899) (lf 12148170899)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 14832607389) (lf 3211631) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719529) (lf 15436824678) (lf 106115288719529) (lf 106115288719529)) (lf 48933972369429) (lf 139104127639757)) (node (node (lf 125905692598437) (lf 15301640197) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 136903762043093) (lf 8389615675)))) (node (node (node (node (lf 1335429) (lf 69826438225983) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 12214255623) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 53332555767837)) (node (node (lf 1695919) (lf 3506467) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 12214255640) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 12986944728738600517712)) (node (node (lf 18143619768329) (lf 3342675) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996995749) (lf 128655343566906) (lf 103915996995749) (lf 103915996995749)) (lf 6376005711) (lf 8121016361)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (node (lf 103916399648939) (lf 136355146301546) (lf 103916399648939) (lf 103916399648939)) (lf 1761367) (lf 17114718443))) (node (node (node (lf 1351813) (lf 3227907) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 15301640199) (lf 2751782949) (lf 2751782949)) (lf 106115288670369) (lf 123709890928845)) (node (node (lf 5570224147) (lf 3424565) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 102265856147496) (lf 12819226795) (lf 12819226795)) (lf 4899528773) (lf 1013431976446263456)) (node (node (lf 120409073885339) (lf 3342685) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835947558) (lf 14362001480) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 109412288176133265261609002)) (node (node (lf 2617548835) (lf 1089543) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 122609976533143) (lf 16040960209))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 12080021521) (lf 58827831894059) (lf 58827831894059)) (lf 97322144410151951708749891) (lf 69825498701855)) (node (node (lf 46731190542357) (lf 3522875) (lf 46731190542357) (lf 46731190542357)) (node (lf 7084346957107568115856) (lf 12080185396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 4093878293) (lf 3408231) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 138552693194836) (lf 66524279136309) (lf 66524279136309)) (lf 5839151123) (lf 68726792478797)) (node (node (lf 55528088969251) (lf 1572869) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 66526426882073) (lf 1666398938913718322))) (node (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 15033171985) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3375433) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 14631223350) (lf 12550824099) (lf 12550824099)) (lf 7315497029) (lf 7449927719)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184565) (lf 17047437438) (lf 136902151184565) (lf 136902151184565)) (lf 12544200349672429731860) (lf 15906676909)) (node (node (lf 8412490009117514285188) (lf 15704342533) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732696719070832476190) (lf 123159866687700) (lf 2072701)))) (node (node (node (node (lf 1597575) (lf 1720444884026638398) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1572871) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 68725718556701)) (node (node (lf 270353) (lf 3227943) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 14227767320) (lf 7449485359) (lf 7449485359)) (lf 98531217821732469624815622) (lf 123710025212121)) (node (node (lf 84628054252200188107210772) (lf 3473749) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846777897163571364) (lf 1572936) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989319) (lf 6778593321)) (node (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 139654620758136) (lf 102816351084699) (lf 102816351084699)) (lf 52232641372183) (lf 16040911055))) (node (node (node (lf 188423) (lf 3326211) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 15704342535) (lf 101716168335525) (lf 101716168335525)) (lf 869299194305052832) (lf 139103322218653)) (node (node (lf 12013707411) (lf 3359031) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 117659019165736) (lf 16040583343) (lf 16040583343)) (lf 5973286983) (lf 6778806339)) (node (node (lf 120409073868947) (lf 3375457) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579116744491030) (lf 15435874376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 53331750412361) (lf 109412288176132714901618730)) (node (node (lf 3422904355) (lf 1089553) (lf 3422904355) (lf 3422904355)) (lf 106115557187765) (lf 999917878962077846) (lf 15973843152))) (node (node (node (lf 630813) (lf 3162383) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 123710025195735)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 6778560549)) (node (node (lf 10537361557) (lf 3228009) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 125358687682646) (lf 31339638497305) (lf 31339638497305)) (lf 14295916739) (lf 13429720636300764741676)) (node (node (lf 55528894308389) (lf 14227767301) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 66526426865737) (lf 206716306915384))) (node (node (node (lf 385055) (lf 3424537) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 15435874321) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 9371954918371161194702)) (node (node (lf 84022336846697872777953286) (lf 3162443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286643) (lf 128655075131446) (lf 33538930286643) (lf 33538930286643)) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (node (lf 1116994424628740264) (lf 136354475212896) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 119311307530437) (lf 139104127590573)) (node (node (lf 30239321546787) (lf 16912449541) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 122610379350219) (lf 1711436586065559612))))) (node (node (node (node (node (lf 286727) (lf 16980476092) (lf 286727) (lf 286727)) (node (lf 30239724199971) (lf 1187975) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117023) (lf 999920078253867162)) (node (node (lf 1433745) (lf 3244315) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 16644186232) (lf 11611234469) (lf 11611234469)) (lf 1026937276495052932) (lf 1843297)) (node (node (lf 118209782210711) (lf 3490127) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608782372) (lf 12482838586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906513101) (lf 15503769766)) (node (node (lf 10805829787) (lf 3424633) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (lf 121510330671253) (lf 69826438324303))) (node (node (node (lf 1089541) (lf 17114579134) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 14228185172) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421857) (lf 139103322218715)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 15435874328) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 123709890961569)) (node (node (lf 10404224882845128286226) (lf 3424599) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 15302393956) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 61030211084387)) (node (node (lf 106113677910173) (lf 3408255) (lf 106113677910173) (lf 106113677910173)) (lf 855786745484361882) (lf 119311441748167) (lf 131407411994831))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 792726454291169416) (lf 16912539772) (lf 792726454291169416) (lf 792726454291169416)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 12013756563) (lf 3178809) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783081) (lf 128654135607336) (lf 106114751783081) (lf 106114751783081)) (lf 58829174300739) (lf 7181459523)) (node (node (lf 2214830107) (lf 3195235) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552530070) (lf 117661971955796) (lf 855785096552530070) (lf 855785096552530070)) (lf 15101206733) (lf 130857723322570)) (node (node (lf 12013838499) (lf 11275378728) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 66526426882133) (lf 15839396016))) (node (node (node (lf 1417349) (lf 3326223) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 1187912) (lf 102816082649251) (lf 102816082649251)) (lf 46734143692867) (lf 140202833862871)) (node (node (lf 954848892909928580) (lf 3195205) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282405043) (lf 138550545711156) (lf 12282405043) (lf 12282405043)) (lf 5167996997) (lf 15839568036)) (node (node (lf 14832378013) (lf 3309933) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719541) (lf 139652339056726) (lf 106115288719541) (lf 106115288719541)) (lf 14698569923) (lf 139104127639781)) (node (node (lf 125905692565667) (lf 1785989) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 66526963769369) (lf 16711876792)))) (node (node (node (node (lf 548899) (lf 139104060407996) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 11275395112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866543) (lf 1810525)) (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 17046839422) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 53332689952801)) (node (node (lf 963870386419851398) (lf 3162451) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11363464596172608667668) (lf 123157785346106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8707854109071898132676) (lf 6913040457)) (node (node (lf 10671579287) (lf 3539321) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124557991190806554) (lf 136354877866086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 972894631594852500) (lf 13503516619794991923246))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 1785991) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557171377) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 17046683672) (lf 12819243183) (lf 12819243183)) (lf 1035945575865442438) (lf 8302034753247350751392)) (node (node (lf 120407194837147) (lf 3178845) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680279) (lf 16913006716) (lf 34638307680279) (lf 34638307680279)) (lf 14966972619) (lf 59930564976683)) (node (node (lf 1008894837821505680) (lf 3539327) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570860085) (lf 119311441649815) (lf 140203773452495))) (node (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1187864) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 69825498701911)) (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686313) (lf 100067638165556) (lf 11879686313) (lf 11879686313)) (lf 129206509478091) (lf 7315693667)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 126458065109076) (lf 1515577) (lf 1515577)) (lf 5704933443) (lf 130857655943338)) (node (node (lf 801734203301724323) (lf 12214902838) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115557138605) (lf 53332287348761) (lf 811091))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 14362484822) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 30238247673875) (lf 3211591) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856883) (lf 12214403126) (lf 12550856883) (lf 12550856883)) (lf 6241787981) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 15705260138) (lf 136902151184567) (lf 136902151184567)) (lf 51132995624981) (lf 139104127639725)) (node (node (lf 125906229469349) (lf 15301910628) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 136904298930391) (lf 8523833451)))) (node (node (node (node (lf 1597573) (lf 1720444884832075870) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 12214919222) (lf 100616656707747) (lf 100616656707747)) (lf 7084410014100092207262) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 12482723864) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 12986944728738600517664)) (node (node (lf 31338296188951) (lf 3375445) (lf 31338296188951) (lf 31338296188951)) (node (lf 99517816152213) (lf 136351925076026) (lf 99517816152213) (lf 99517816152213)) (lf 7449747535) (lf 6912811049)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (node (lf 103916399648923) (lf 138554169589866) (lf 103916399648923) (lf 103916399648923)) (lf 48934106587207) (lf 16040943823))) (node (node (node (lf 1613957) (lf 3260675) (lf 1613957) (lf 1613957)) (node (lf 2751766537) (lf 15301927012) (lf 2751766537) (lf 2751766537)) (lf 7121298999747529801888) (lf 139103322218709)) (node (node (lf 5570256915) (lf 3473717) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 12886278184) (lf 16040452267) (lf 16040452267)) (lf 40136939708425) (lf 1013430876934635680)) (node (node (lf 102815008776339) (lf 3162463) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947542) (lf 1785928) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 109411845445267746617638954)) (node (node (lf 2885984291) (lf 1106053) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 999917878962176198) (lf 16040960177))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 12080783412) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 46732801155093) (lf 3277117) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (lf 120410416439491) (lf 55531981545509)) (node (node (lf 6241361941) (lf 3424615) (lf 6241361941) (lf 6241361941)) (node (lf 31339772715033) (lf 139652204838996) (lf 31339772715033) (lf 31339772715033)) (lf 12470386349580669698066) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 1572997) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 53332287332425) (lf 1728691))) (node (node (node (lf 253959) (lf 3277079) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 15033573472) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 3408201) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 123157516910646) (lf 12550824083) (lf 12550824083)) (lf 7315628109) (lf 61029808365639)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 125359358771296) (lf 136901614280873) (lf 136901614280873)) (lf 12544182333624451366932) (lf 16980484301)) (node (node (lf 8412526040113556504708) (lf 15704563818) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405495) (lf 136354006221012) (lf 68726792364093)))) (node (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 1572999) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588483047582) (lf 12839366271999003951132)) (node (node (lf 401425) (lf 3408169) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 14362001432) (lf 3154468903) (lf 3154468903)) (lf 98531217821735768159698950) (lf 123710025179345)) (node (node (lf 84628054252196339615170568) (lf 3490133) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163571348) (lf 14228652116) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449731143) (lf 8120770601)) (node (node (lf 53328528793625) (lf 3506557) (lf 53328528793625) (lf 53328528793625)) (node (lf 855787295844221098) (lf 139654889193596) (lf 855787295844221098) (lf 855787295844221098)) (lf 12617996333166656897094) (lf 16040911023))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 15704580202) (lf 101716705222823) (lf 101716705222823)) (lf 869299194036617376) (lf 139103053717709)) (node (node (lf 14161191059) (lf 3408183) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 14631108648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 6778806307)) (node (node (lf 837756402579759250) (lf 3408225) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107957927) (lf 15704342600) (lf 101717107957927) (lf 101717107957927)) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 6644129827) (lf 1187973) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 999917328870719638) (lf 15973843120))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 12483436602) (lf 129204361732267) (lf 129204361732267)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 59930162274341)) (node (node (lf 12684861595) (lf 3309929) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 126458199326806) (lf 66524279119913) (lf 66524279119913)) (lf 14295916691) (lf 15906726117)) (node (node (lf 55528894341157) (lf 14228168788) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 48933972287513) (lf 2040024))) (node (node (node (lf 647199) (lf 3490073) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 15436226662) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 8265145767599913156766)) (node (node (lf 84023517546408279781031942) (lf 3195211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661834789) (lf 136351656640566) (lf 33538661834789) (lf 33538661834789)) (lf 14832738507) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (node (lf 1116998273120780456) (lf 138553498501216) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 121510330785941) (lf 9298226494919463764140)) (node (node (lf 56627600613411) (lf 16912523388) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 122610379350171) (lf 14020088513050138345532))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ec64189f113aa3224645c9ed0e322762644c02d00561c0c3c082d30f36317c50089c9061622c4643c84b13462062642c7710f8d320e0fd8c81805a00ac38689ed13aa0b4c62f8c7f939231f61858c7b916631e64208c77930a1f7263ac3d500dd31ce1738369069131c6423891e98df15dc636c30b18d7247c634c9451171319e4cc891898cb0ddc3f24c638fe22802630c5b90cba279262fc37303de091262ec98318b726944d14c4d8ce216fa109c119022e05ec62680f7139a084c62cc9f918af313c4ea4c358be21f7a109c1fb0e2a27c438187810f261e6c4fa8a010fde30d410982a5103231564d18c539096260c3ee4c5185e60bc401242139372000c4d880830426218444ec981113930d638a8059000600044d88081186931360bd8059000226c46268c36989f0dbc3f04c4d83f630a44fc8117005a00ac1988333040a27c438187810f261e6c4fa8a010fde20644d1884b11622754625cc3d0fc1312662089c8988f0e24622c84b1199310e177834d137626cc2058409012d310616d8c3f805a00ac1854c33810630cc42f4c3d86ea0c2c4e44c3b905e220c0944c398ece201a61bc0ff186621ca61ac213113630ce4198885025130c64938c2f931226a2616c9c913aa30ae1ba87e098531c7c4ec48f1930223c2613c79b0f892fee5fd88b2984b0f4c2204c2385ce0dac1a44c218bde1f7a60fc889115325bc4544c1d85b60ebc1834c1b8a1201ba604c4ff181130662ac85ed0b71305e22384e7099211dc47e899111c9305637486e70a161dd40374c138dd21b9c2858482872714d41c94c118f6214d404b4c0f84da1d3a606c79d012d30163c9874e97ff1aec3a9873292c326944b04393857a025a1c8c39116f61fac5bf8bff101230346028bff07222dec3f78b810fd62dfc5b48a77146627ac1e683cb00de0e4c30484cd180220aa1c9c39116f6303460287ef17020e4c4154c0d87222dec3f78b8114ee2da46028a3317d6302e2078824980b0e445bd87ef170228cc53b8b69180a1e8c5f54c0597fe0e445bd87ef17021fac5bf8b6914ee28cc6028c010a6218241c98808981314044024c078fae0e5c3034c0587222dec3f7882717012ffe1c88b7b0fde2e043f58b7f16d229dc51989eb0c6218cc03783cb17fe30044138beb0bfe300e12e83a298031044207809697ff2ffc17b8a3313d60bd401287d707222dec5b487ef170219d426b860d0732209a5ffc39116f61fac5bf8b690c6229dc4f5863300de0f2c5ff839f0516201a5ffc39116f62da453b87ef170228cc208840f012e2fac3f78b8117fb1e844114bfb933226125fcc0fb01f2082a5fbcaa301ae2b724acc97312b1082e104820b177f2efc0084bf3819615d25f2c57317bf11943724bd58abe1f621c8ca7717aa2f9413289eb17be2dfc5f983cd00de13fc1c84bf397be2dfc5ea8be50e8620345ea8be517be2fdc5bf4bdf97ca2f54135826d04ca29dc51989eb0fd22e045b484dd09b613545ef8025012e01bc5f9813d05ee10440b683a097ef099453b89eb09fe01bc3198b6897eb0e840cc860697e72f945ea826b04da29dc51989eb0fd22e045b484dd17d600945ecc13d0c0d202e1fd83a087232f545f287450e8609ac5f98b7f10160e445ec882517012fce53b8a330fd22e045b48beb10452f965ea826d146627ac5f28bdf16d12fc607b833697df081419a4bed8b4215d45f3cbe712452f965ea826b04ca29dc51989eb17ca2fb45c087e916fe2da409d8135012e1db403787470c6214dc3024bed97ca2f54135826514ee28cc4f58b69027604d45f58bd300de1814286874697cb2f943068b6897cb2f54135826d04ca2da453b8a3313d6182c5f58b810fd22dfc5f2863300dd2fae33b8675012d2fa642088b306112f9e4258916979300440ef8bc897cb18c43058bdf8ad2159c0124bdd8c6201ba5eaca3314ee2f745c08be517a61d3c5ea89eb17be2da426d8097081e2f8c1d34be597ba2e045ea8a3313d610441d387d705ea0bdc0128bdf16d219dc3064bdd97aa29dc51989eb0fd22dfc5b48bdd09ba2f641d28be385ea0bdc0124bd98fd22dfc1e68bd897bb1d343b683cd0c660e943eb860a97ab29dc51989eb17aa057c5b4813b17ae2f4c5c087e917b22dfc3b6874c97af1d243a782970a0201ba5eacbd713d628cc5ee82f5004a2da453b8a3313d604ec09a8bcd09ba1db43a78b7f0fd22f525eec9eb146629dc1cf819117ba1d243a7850117be00945b4813509b601bc04b829517c30ae40e74bdf89ba2da25eec19114ee28cc4f582bd012e1eac2988b810e9a1fa45bf8b69026a1db25edc1fb03a2073a5ecca7713d61fa45bf8b69079613540374bd7827a2da25eacb8117a71eb43d5809697a3217c5e7c05f1066214a416c82d00212f3626e874c979700445e4c05f105a26444284bc7934a22f23b7c77900dd1db63b7876d00dd2f1617483bd07412f0e1f488189783135c2314bbf810620c44c9885e977b217c0414bbb8ff22ee6421899a976f11643a34bb58ac615940124bb384321c1a5d8c21f0e0d2ebe0f786e897532e9c5768ba906b207bc55b4bad97562d6c2f18b34975717342e88b3897530d3c18e8ba795da0d545694ba5974a2e9c5a385cd16952e9e2ec85c716b52e965a98b630b862df25d1c13f002601ba5d0c0330176057409f808500dd) (q (ReplayFast.packedGroup 6 0x16c00180f7139a33544ea400382f6334c442883310e6000c0158029000226c407f8cb119f232c402d89e10006345c3e687cb005e00ac014812310f6210445989190aee27742f68c3d13a932c64f0805b024a03b467489f90bce339c4f48cb11401016e00180ed00b603dc4e68c371a3a27e467b8c7386c60d844e289c918e6349610f8d0913e1348e3b987c69a431ddc3b74d1f8806323267bc02b005233da68ec05b18af03dc62b89cc9a372ee445a4d199772246a68bc34f0fc133161fb8cc49a2b087c3814d139a0a2722675c64f103530de2e085d519d5016e0bd8059000226c402d8327186d344629a87c49a1f19e4686c7af1045342e26089d89a131c4c4ec4d07843e31ca682c02d005600a4091830f1a070cac43d4c89904a32244134cfd8572025a64ac36b0fc5016e4f08003005600a44e689d500b60ca41978c9513f233f467b4d0190fe211c4c687dc99ff194c66cc6990a2f145c40b4c9593aa00ac0148ce9024621ec42088b318950cc61ba87e286572664459405b800603b40158029192a0cac1988cd9024621ec43f8841108e22cc4c68c4b00b50e1e1e98386989700b40158c4a99db19742dc4c3d805a00ac61e87e299b333b467f85c119b227742ef89d899b300b40158c190c961f8c1ba8cd913913256001812501da340464a834f06b61f844fc4cdf9332253a64ac02b0052048c43c884b117a0cd416c82e11392274466f8c95140134062e087df19ff27e467ec5e913b133ee1bc87e499f327e41ad8cf78fba048c4c68cf5928a21fa66fc02f005600a4091887910f621fc4258841108e22f44d18919131a337a617cc2f103133b66768a0099e70ea41d04cf18f061bf2677c843130d220e4c8888299db17046738ceb8fbe27e2674c5c10fbd339e2f085e713ba322c4f44ce58332107a671c81b0a422062670c5610ce2181a66fc81b066a1f7432587d313f215dc60c89dc99bb0ba41d04c3b9326221208cc8270ce2279202dc7dd13f1000e0bd812501da045c08c800300b603dc4e689d51876335666a840307ee280466dc7f113a133564dd89b319aa27f43f687e913ca274450082ef074e209c1a682b317d533564dd89b319a227443f887f3140227d44f28825104e1eb45f54cd185de3342669c059000204a261dc9d5139a067461d89e919a60f8c2018a01199e335266cc30b1997332c4584ccf8c9e333a66bc4cb08c5334e4ea89cd19a6335662789f899a727544e6802d005600a43ee89851316210442288b3114232344e4830f075210ec21e836d0582331a668c3c3074130ee02c89b900021a1c0d28c3b1115333e3ee8c5d103533362cf851f102d332e42589a310353326169843e998f08e44e24cc585de0d1a661c02f005632ea660c36b0fc132fe0f786e6997b19ac5fe4cbb8a9a15da65cc2e706d60d1a65bc845114132d63ea88b1134a25d2659c66f09b618325e9c9bb13660ff4202840713a2025c3f9867913ea2f4c4114cb18fd227f44f285610c4e329e32e8606985b11ec2c443879376009c40488070c7e1904093c77d00dd016e61689e102f6016400089b1070e30dc4ea83e30006045c0bd812501da016c02c89b9005a00ac0148001065e329c50083e907de27440938bc511062724417830b115a22cc420889f1906271416182389953184c2bd4ca7833a329a1c3cc2d07c6278408c811702f603b402c802d005600044d889f913aa32a44e680ff191a21cc4e48833110a049c1c38c7c995303b46544caf8f362092656c4a50b7d32a619789f9005a00ac6548c7e995718fc4024ca993aa0f8c0928ca914020fa45e289d099530f8c0ce8125194f27944dd89b30ac219c4303860d0b7e066c415845d09fe14b45e984e0994b2614651c999132d328642089970ff9314e62d88b0985b314c4fc8003022e05ec02c8001136230b461b4c9b990e326a64fc36f08060d1c1a587d7044e0e1264ec5ed0fc5326e0ce89b313aa0dbc2018347069610fc17882ad045530b6616802d00560b64185833519332f1c4584c9587fa2f12629c0030232045c0bd8059000226c46298c36991b0b9c1b38346991715642f586670b71314e6298c2998522712640c6730b7d22ee4dc89b10fba260c42589a31036206429088ba98a7314c16b82d905c227244e889d506e60ef418e81ef191531664ea8373077a1c344f681ef0639314e19a8c531179310e1698440870b26ec4d983850cf219ec04b4385937626cc2df84a70dfe025c203882884271e0438140038232045c0bd80ed0426320407b89cd0006310c62c87cd139a27140fd8c94841b156c6464003939a27140fd8059000600044d883e3054a083444d8833110a049c1c3838506960dc44fc802d18e6272464bcc7b060d310e1098c8101ee27344e28c4313f2321e1b887e0988703b40bd81170232084c64080f7139a271464b82d703f601644dc8001136231cc1a689c905b627440938c43081a22142888a011066217c3ee808313060a9c6434c97822e04641098c8101ee27344e281fb01da3256016802b18e631fa649c4dd0c193236311860691771e340414849909222ea640c17b00b200044d88c370426271408c811706620ccc6408c8d13f132461bc8c8f85a6092a646c9d519070de43f04c81938a07ec6418c8113e21c0c3c9879b13ea1fbc5004c898cf61e8c04b4c83938a) (ReplayFast.packedGroup 6 0x352e2ad86069957352463a87771955352640488070c8234826a3c6b90d762e3c3c98b949a47151c6914d45818604226a1c36d1a83087c1254c7587ae31d269fc5070a061b9269ec79f04461c0a69dc36d068934e669c863b0ef6201269cc127100a201c31e8c749a6f208c4138407072530f62538c3c9a6b14242414d338ac6129469887010b7e1e7c3ce8107012d34c601184a50e021c1c3cf82289a5f2ce42f78b349a5b1e7c3e24d2b814a02a45378a770bde1ad2694c045009216fc5154d27968a1c745c54d0999da1dec3be8d089a4b00d401b89db0e3a344e37489ee9a1733b43bc87771a132f740378d0187ae2022676c805100e0f545ee4cdb86ba012c0914cd796ce17b45ab4cc9998e2cf438e8ac4998f1c3c3888ab8995306240ca843c97bb18cc5ee4c8b8a6214943e24c7f8806209a606c79f18191dbe0b3850d0edd31f62e38cc298f30b243e24c73858e092a631c2b10f79310e166824c91f725cc47d4c3d8f3a1c0261bc7510dc930a60fd870a97a7122c38549b98f361c0a4a9c3e919d5253e633898492730a4c037492783f61c0a47bc34f0fc5236e42589230b3d22863fc887f98b62652423c79510452116618859e870f262449341198002270202cc9a51245000607688f713f2000407b89cd18e6000407b89cd11ee27e461b80ed00b21f741c38a01023227521c3c7cd0f9200b401587f10fd21fbc4e889fd13ca27d463f802f005a0f243ee8985108224644a78cc313ba18b440687510ece1b844f642c181060fcc431896f11b5016600080f7139a23dc4fc80f5186e03b44ea805914021f7408cc403191a2724016802b005226144c5898d1082211442388b3114221fc185830f02460b5c1d4819d068e0d341b681fb138a08e4160843c80b3275401580290fba26144c68841108e22cc43f812300b224e44e440598fba262c42288a11306212c4d189d500b226e4016802913620b9c646836707c60d2440d881919d607ec32b81a5111620bc42e8119010627c414e821f198d0e162ad87d8800323dc4fc80ed13c200041c2834f06c20d6c4e489cd13aa331464689d117a6318a1c2c00101da30dc47b89f90fba27844ea87cd0f9600bc016802b005226144c68841108e22cc48c887f061615dc09189c913ba15644a98a01070a1c5438689c513da0dcc0f78c5913a21fb41c389fc92a71fc44e888cd85d21f62000c0ed186e23dc4fc8001119a27344ea836118f222cc49ccc4113a233141b68c28919b23dc4fc8361186e22ee016802b05b231f2001c4a108fa335a000c8f713f2000c4e689d501da27241738367069200041b18d2513891a3e0f785178ebe1b9a000c8f713f2000c4e689d501da27244f08c8d080628041f18c3700b226e40158029000226c43ee8983131626344258845108e268c47d887f1036048c0c1868f01fe0694438899111150cce28a851682330b9c45d83e3068e0da461e400381da30dc47b89f9139227541ad8003005600a41998a01023227f41e988090c1e34040918d09005e00ac3ee8985108224641c2895282330d6c4f0802b00523404091819d023227a446687dc926f0dcc66448cd99162774333802f005600a44c2898b1082211448c88fb19510466014802b06b627844ea8d0102461f744c18985109621044668919193e27741c2893707c604621c2c9e10ab206744dd89b3004e27c44ec871f00a227141b982d3087e092c2028384926f067438a8939138a196c1d483bd07162742199c3331391196e1b98c42866700a401588f713f20d6c61b89e101da03cc4ea8d010246067402c89b90fba260c4c5884b108a268c45088fb0666206440d85210d1e0694445882f126e196a199c02d00520f8c19983e913a20ef421e843b05820dcc6634ca98aee15ec4ec854b0c1e16fc359848b0a76130264fc02f005632a262cc2e9077a0c7249cc715138a0b5c1708c5913a1219e1b982d3086d1a3e01780290c961a3c4f285610b7e122c685483f810620fc433483990c620e449c865a98af0ebc1c54c4b8a9a31ba47bcc5711ed254e2bd89dc91ef30dc07689e111ee345c4a989e90bde27942b08cec92a71f343e5802f005a00ac3ef85ed13ba15dc48f884711720c2c4e489d506ea254c6258bd3139a28046628cda91ef345c47b4c499232266449f48f793c230dc00180ed0fbe17bc2f689e913ba23dc1f189d512a7254c48f88471172312c4e6836f198a32e462489d092a726ec017802d0056009c2bd860f0c2627f4404880507520f4c1eb83d50ea22724037830f0ef615dc45b89ed0f9e21144a986e099371f4c2bb48f78bda27742f789e911ee28044ea802f0056344c693857b123e211c45c8c4b139a327c64d4c4b8fc2312c1ba82d9139123de2f789e90bda27744ec89d5005e00ac0148d131a4e15ec48b8919109621044d188f71036192c34784c113ca122c2b085be9a4f00b4015860f0c2627f440483a907a60f0c4e489d1061e0b6c45a838b10862342689c02f005600a4091887b108224642bd860f0c2627f440483a907a6344a68ec457095533e616c830a98c3122c2df4c37986e318267bc3c91019339e09e83a699ab1dcc0374cd39096268c658c8170f021f12630cce913f2278407685e70bc227742e089e90ab2318261ec715138922163af87c090671e2c40b405b9a361ff2001c0ed024a))) (q (ReplayFast.packedGroup 6 0x26944d488bd1c4e0cec721c78118511a7671b869c918b237c4624e419c6e1a7471fca730ac204440438063137e281c0448065094a1f645f18e330c1a13843b087930e9207341374e3b94de38dc71d869d14e638f62b084a51c5d38ee53787db14e6189c3168561022217ec2db4e3981da16fa707ce0f14cd38de70f8a7f0222388a71ac7ef103138961f18a5b07d2297c53183c31c4938ce04280611c63031c09f4e2f8fb231464df8a0718a138b617787d89c5711c42bd4e29937e281c6cf87d89c37266470d4e27866e1f3440c4e25810a281c0848d4501820e82711c79b104537062558c858042008c17c87d88d3b02a405380870112321434e87c69b4b029c05283e31b4a370421f4da5814e02946d24e2184321c0a70fc71314cd38761f183449c37265c3fc494f929e15ca70cc2ed0fb131a62ac85b6923f247c63483089c2f378419b4e15978e245a5fcc33717f20cd2430c8610105384e6a88a629c2312ec34a4d6786c6359c5294e0f8e2629fa4a1c94512853836010813d1b59382e18f832303de0dfa704c7d709ba2f341ce860c9c0f11fc3724e058ea21f02701c54b0fb1371e3e585a09b4f1d443734d73814e0294201836f087d32862ea8a4e90831fb41d787fc822304446e38d7314de183c4208a6290971c5c53f4841951602a405380a51942296c70288411c0e10fa420c0a7014a0d3c1ba8a87149e21042ea80f71c061f741d48983087a212c1f183fd117a369c52f4e058152029c7028e0790421f12702cca114b6295c16c8a8b014e029421f843d069e0ea470189951082212c54388bd06f220945298a4f0f3603dc53f82050671380e05480a70ffa20043f5875115061e543e14841869e265c420898514e61f7433085cd14ed328654580a7014a100c21f843d069e0dbc1d48a87149e20942ea87950fba2a0c4c287eb194104466b981110112021431686370cfd38063118a729ae735cc6e3cdc715162a3c325860f1bef1fa405480a71bed37fe2f687de9bfb021450380b9021137ee1d484369bf321fc3fe4df78f8e1f143a887811beb1fe46f9c87f102d37be2f38a4e9b8f044404480850c5a18dc3414d59887a298a4d1c2ef073d191e07083228223019403081110c8e199c33886428c8f191c0888a6b0c96356453b89a30ec2364a6c5c1ef0499268e5418a8f0fde268c6e34d658f02321605480a70f89268e05480a71346212c4a689831aca2a1c6c58c8514f5362e35d8d970fbe363c6c586e09acb029c05185d90fba0d3c6f88a7b0e1a1c6c53f8a53049637bc6b24df18152029c6424def8fba37b61ad8a4e9bd7035c1854d599ab204426f4c9a91bcf262446049579312255a34ec7610f65191e088806500c2192432e864682231a742fa81109bcb018c4df81c703e5378e52b837514c5378649589451185377e492899912ed375e2a6849308e2167c5f385728d3b1a746eb8a629bb70b9c3ec4dd794d629bc3ef8a870c96183c5278dd714de171c05380a30fba0d3c1b0836314ae294c6b3824d14fe07bc3868a7a9baf171c2a680a7014a260c4c2884b1082248c48c89971ba636dc52d80d714ae0d9c21f844107ee0ea41e98a5f15161fb43fe411194d629bc3ef8a870b8e04442a6864b0c1e0224042868514c6293c6a887dd130626144258841124624646e98db714b6035c68f8a569aa3029c052834f06b6354264ac3a90ff92fb606b8a4e822329ac307864b0222295c0768a6f0a9a293c2e480d717d904460428a070222375c5438c95021d375e0768a6f0a9a021450385c70b42248c42589170ae6043c6eb82ed1bb6299c2388a7b064207bc6eec71f14a5376e1b48a531bb31c7c5334dd7810a281c085411181da29bc0428a07019602e40888c95150e171c2a68bec9bab01644c14dd381ee16826e4cdc9061137463c087c09b9f19843594dcd8a9a15ca6e5c0a701460dc46a04dc980b222c26e3c0a9014e32c26e2c781102d370e2b4813e9b7f36fc5334dc186de296a6dfc71d14a636343f04dbd861e36ee1d4880c9b730ddc3f04db78a9a15d26dac19f0d31359e05380a3069e0d6c6b34db3844a1c2a6d8c2250e0d36be31388089b5b13843064dab98f60c3a6d4c64f102d369e170833697732ee44a84da587c60fa421e83c314bd368e2a9882c9b43153c2a88bca9b3f0bac17680249b3335643594d8f9b1e36645294d9d8242366e45e89a510f1366638e8a669b2f02a40538d958ea21f1a4ddc7eb0ea61fea067ca051376026406780d51795364e05480a70f8d36463f982e10fa9363e0e880a7014635b4543824d1b1b0de45314d8b8bda299c2388a6a985f0cd461788c09b13205c6c3c7810e0112de2d184b7023d20c64c9883097a32f440414d858916168a6c1c0f70671360616c83369aff1cf439a84eb099135f61bb824c9af7034c1844d798e1e299a6bbca4f1977035c65d4d758c4e29ca613c0a9014e309a6b9c67114e535c6325860690a3214402f4d6f86aa1f726b6c71914cd35ae5dd89869ad30ff421e4d678496359610f8a5a9ac715346b0c0d70ae9357e1b087dc905f2a3c3308a72905b20bc4164d5d87c6356e1d4843c9ab319745394d578926167a6a8cd5114b535564c68c710ae9354e4cd88439086261c3ee4d51880610fa6a7c0d7061132ce2b08cb29a9b020c3c78865127625c247ec99111f9) (q (ReplayFast.packedGroup 6 0x18b44048d4b0837181414b815f181201ba20cc41b01221062731c99b128218643fe81510d2d39861f886591035396e07b85d30b45394625485270a6a1f026bcc40b0725325e3e68c969913190431f806e982718ec31e806e980301ac03683dc883b066420e4beb8b8637325dac321063a05a40734ba3982600dc37449b7806a07945da49778a0e1522033c9b7145e39846bc8c891cc235e403387a3055e208c3338e5a896725dc3ea4311896612c434a40679af2398404b867b080e10544118c211ca20c445d18e6700ce398c6bc87e106f630043b88bea9cc71f841bb89cb15be2ed43b88dc183ca1b9a5d1c9b700ce2e8c3f0837715b5300640387c707b20b52188c67b032a10546bc8e611802399c6e087d91cc6201c18887e09cc71dc43f083771a5333245f5cb8316761c5c56149b79cc235e42ca86710ac2209c41188471a521e8c04b8191032a181c30685bf0c622faa033ce671cc235e42ca82fb00ce19c42b08827104634a460087a3012e10540ca8dc080cf0bec7338e631cd2006c00e89b7146e1dc43f087df100a201c2f685ef02da34d403383cb0c861bb428281f304821f1a734ce611af232247338e631cc235e46008067100e1dc45b54e679cc235e43cd8e230fbe209433d85ab0e1233f60238cfc9ccb1e8c6054e6397461f841bc8e5e9cc319e45fe4e5f966e1c3c5944ce185921e8c3e24ba38fbe33243cd8e23084b16ac3804067884a1e8c3d087951af216545d180670ce2158431888271a52025c0c881950c1a16fc5f5c45d09c1019e5d1880302da33846bc84250f421e8c3cd8beb00da019c1498e5f003a28ec6638a370dda1f7c2c08d349cbf025c33d8827032a308460c864297d72e8c0b684250f461e8417d8d7907ba2fac33d8e5d945e025a5f5c82708461f825d1cd79084a201414b87710eee2e8c5f54e59882a209a5d1c6710ac2209c303819102be2e8a670cd79084a1e8417d87e10fbe0de42f78e511cb20a5c401877107ba057c6708beb96d61e6c5f58b6c9cb320143e3816d051e0f72728c7b51ca110966bc8823104a199c33c867b084a1f8472c8371082e0abc72dc7bf0f8a1ddc2a44e5985f60dec2098e57943e025a681cd030611395616d82d915d5394e2ac85ed0b1939462a48e4f8a0a2012212c40507aa0f5c2128097136e348403788051c9b14143e14d79814e02a46f88a7b0f8a1e6c6bc8a7e97d71c3c40287770f461e843ca89db144634840af8beb166d392e52180969c9306542df4e478e1e2cca6e0cdc10b7d2fae5f584618c0e182423084e09c8b1ae435d8b8c9bbf057c3054d919b22377c6e9485d93222172720c45909c138fe01981691a4138f63ea8ddf0b3d38ee01980370b2125ae4c8896a9c4f033c6fbca871ada29ea5f1c2db060d2eee206834c8d3b044c6db40cf819e37c46df8a7a819f29cc067862314ee0d0434e8a7f0222183c5278a6715162eec5f18a8e97772a2c05480a71046209c3ca87e10f8e0f8c54187510fd62eec1a788c10e2e294c1b8837714b6295c16c8bf09bdf1fac3a987f892331fa46d441bd8fd21fe2067ca8b06821a7408880a9014a0184032860f14d6192435a85c1149e299c53f854d09261c3c53d80a9014e1f1c3e287510ebe1e0454186c10fc2033c4cc89250b4603dc38b8a5b06e2294a067c7eb1232265c4b189770ae615d43ff87350faa11b423381bd04f2033a6cfc9bf140e367a6cbc7930e01221605480a70f26221234ec34102221a745398595010e018c50380890f26365a6f1cd190ae5246e4c4891a9b2f1c0425480230ace13743a7860d04de35661ce87d89a571e94411469d8fbe1a74695495193122542695c7e115062a2c3f585c1068229cc05480a70c1e365c3e2879b151e34ac53b862314d6293c2a687f91336262448d857501ae378a695c3411516183c5f1c64f1bed1a761a0859514e6189c31685f4868329cc0888085140e29bc2b08be30b7e1f646a283410d3a1c1c53f469d8d3a35e453d469d9be21a72612c70f14f52f8e5398a6f0ac204443ec8be30c1a38cc1cc8397014e02946ac4be394de1a74503808908ba38fc255487d931221f234ecbe30d3a2a1c537806100ca17b42f7864897c7309452d8a8b14de1a745438a730ac2044403180610c1e16e40768d2b1bde295c7138be314be0f7c420899b1312230471d8a8f1c7a0f8c4134e3d85b223dc19b4e3b94be21044cd89891182296c16c80a7014a021c042881107d2108419b8a63069e10da5f1ca73022229bc2b085b90b6e26fc5038be308ae37f42c74e2794e629bc712c5610fb137be34e8a870662298a695c1110152029403080651bdd309634e8a87022230943438d2a984b29bc34e8a8714e61584088806100ca19242f68c190b6e04142f685611c7a1f9403089bf140e02241b580e51a3a163a47cc98911f11a7605380a30d3a309453387130e3e29fc5298d4314c5365638c8a7a984b36546124def8d6a19226cacded14b530965458e37151e1fa43078d970ff2266c4c4898714e636543118c2514ed365671b8a8f15161fa408880a9014e029403080650c1e192435a85c10fba26144cc89971b2a1fe2612cdef0fb91a76539862714ee18b453585d914de38dc54785610222029c0528e3b14b639042df80ed1c4a1a74713834f06aa298c6128a569c4f1f744c389831312) (ReplayFast.packedGroup 6 0x2292435c99310d523864c888e091b3264446c48a39322228a438c99110e1241e4c4890e88ab262422a44b3933212ca42dc99910b5233e4cc88ce91bf269448348d591be2352440c8df110122464a2889089f3251427c4865928a2192489c9451255148e4b9852290c725cc43147d592fe1f52488c97d0fa9243e4bc87d4920f25d43ea490592f61f52365c9470d95240e4a486ca91c7252c36545579226155a470c90f0aad225648a8556912724442ab4523920a148a448c9070a4513e648184f888ab238422a486591c611520e0c8950381218e44981c090b722440e0408390ca020a42bc8630105017e42d805e90ab215402f483d90ae017a008c83d002120ee41d8010906f20dc0084835906a004245ec35b117934ce00e8d329a630074698420b807e082a3b7c0a50edd39460248e509c1b15a47064d37809234da4a9c7f112a533c63608cf09af301246bc4e6985e239a245dc355117530460248c108587027c16141a3813a068a0d2c09d0349036e01580da97871fc45e141e1805a078207fc03d01fd03f601e80fc841f00fc1074211807e084224cc0410931127e020849e893b010424e449b8082126a23bc02f08ed305e0178c1688eb00bc23a4479805e11e2026c029009915060508540809f00a40274e7d8fd220625ffc7eb17fd39061b98e8092ef02a44bb4d1d8092347269ac0371a6935160228d448953012425444ad809212b2257c049095d12ae02484aa890f00dc243454981521522072c03301c903a601980e881cf00cc07342d5814e0b520d6c0a5035906c605281b080a3010c02841af814a06ba1c9c04907250426022810882170114085410f808a043a086c045021908b6023822c8453011c1144483806e120a075c03301d507e601a81f8845f011c117422b808e08aa242c0370909122601b848883ef00d40fb41f5806a07d20f9c03503e536160528e7c924713f472048bd8baa03dc3ee8983134a22f4491833b066e07ec3e98d850e1139d62ea8dd2981b0bbc737498782da1924459c06d07c110ae4598a2714d60fe41fd809708560b4c6068ec30f892306253870a90bf17dc356442b969e22cc1fb8af107fa2d5c5138a6b07f20fec04b83e31cea2d2c2a28c8316a63b84750842b06e6108c54e8ad705b2217c460898913523b5440c48c19182261c19b87dd01ee17045a386650d69217e169885e9d43289c53588b307f20fec04b82d31d4229ac4ef870d1dae33545a64ee191660fdc76fcaf106b62a72750c3c10356110273aca6b13be39d41a7837916a62a742f387dd130e26244d48ea116aa3b766858b489db71d844034ea191660ff45ab83e30fd23b6c40c4e7585a629ac4ef8e7516aa0f0c3b784409ceb2d3c45983f715e20ff45ab83e30fd21f845a98edb103226a44c489871cea2d347508ec49db72d4c16988b307fa217c5ab4ed98a6e14a43e24ed78f7e14ac3e34ed58fd22d546d78b489da31c645994ecf89b61e9c3a34ec58fba179c54e4e758e1a2d4a4dbc35317e122ce1698b331daa2d3c7688e7515e2289c53589df19062d4c38c8b4d0f3a303475089b706e62a7456b85e905b21f744c2899911663b141d483c1077e0c1c66a806f03a21f1c28186ec9d8b29ac4ef843d034e06a466a87c71a7e15224dbced116663b545a78c8316a61e6c5ab8e7515e21c645a68ea114d6289c6068ec513be10e421f83c3035206340c48b551d9e01442fd824d136e16e276ac71319062d4a4b2c97312c9265e4cb87dc9da707b41264ed19d8a39d45788a6b13be2ccc7688b4f104a2d5c6418b530e322d3416987bf1d421f143b88cd516aa0f0421e81ab1d9e30f44bb4ed194d6277c389870f16a62d3416987bf06f233541e084389d9f2d2c5a98b47174a3b3662a89189d430d3c1aa8ea0916b262445a4ecb83da1b9a4b1c99912c53b161698ec49d93056c21d4ec78c9e3a72762c78114d6277c76283c1077e3a8c0374ec58f0229ac4ef8439087a0de45a98b330e261c645a78b4d1d461efc3e28cd503561524761c5270e013ad60fd8bd290bf1e045a787830e1a1efc5a8875f1699214e3f48eb70f0e020c42f899310a63ad43ab875500bd265e4cb89849d83064c1d04ebf8a8e1aca75ec0cd02391dbe403876f10113aee3b1876500dd217642e80829d73199c41346fb8df60cd275bc619076e1ff275ac7fb0ff20edc1da861700bd3ace15482a706693ac61f88eaf8caa206a756c0d3076e0c22755c157061120e641c80829d5307141cf485980be24ec42c4ea78fae0e82752c6ab0f8d3a8e3df85070f893a867408ad69d3f063421f4e9d85b203dc1a983391bc2169274dcca3124938e671c83389d3306ac21e4e978fd21fea418c831002123a64c088e89d2b09ac1cf48e79326239a5e9c781102a2f4a749c48b0b492f4e5e985a49d23072c0e4839e9d1f1e04746c48b0e013a2e6188dd2932f26644cb87fa9d130e8c17a82709d0f1e0c40b4e8584da0e7a741c5e702413a060f78c589cff19c44154e7d830e056c0d74e7b835204ec0cd4e7987521fea73ac36d1cea1f845a94e77968e175454e4e7586da0bbc1a2821f169e1c4c5994dc7930626944918987131226a46e388169ce70e9c1cf815f17ad39c62ce833899ab1dd466a48ed932223b2737c21f068939b617083e9071539ae5e18aec9cd308941a64e678ab6)))) (q (q (ReplayFast.packedGroup 6 0x36c43688869e7b3c844d48de70fc20d3c1b78af514463cee1f483369e471b043c184b3134e205a5d5c5350951218e78a8b7315b62dd47838f2b10c62d8c55e835f175626a46778bad0fb92eae53789e3102e1e045908f2316c21e0c79d8b5e90c73c1c795886317562b0456485cd1e7a26a47a3ccef1abe2a4279ec9c714a6205c3c08ab71e462b1c3608f3b15892eae78388631e7a26a46778bab1e8e2dc25d5cbab16f93d1e1af85cd0fb93d16451882d0d8e096a7a1c55d08fe118a79ecf2b0f9e205c3c08f3d06be2da44f38a731646173479187dd16de260c360805916da3a36746859e90c72afc16d8f2b1e8612cc2a9855516d227945168a7113ce29cc5b885cd06be1f744c5898318b6206c40b83ed07d61e045918f2316de1e0c3c38b6d10c220d438181d304ae07ec4314f43930a269c79e8bab86be2eac3ee4f418ee21b9279ec8170f022cb479e8783171e3cee3b886e50f7a1c042408f1b8a4e152278acb6b0cfa0e0478a8f3b1e353cfe1f683eb17a13cf64fd8a871e462e5279dcf0716b215ac7958b7513ca28b44f38abf14e62b6c5b981dd05b62c8c7918b6f0d763c844d488b51bce241c2a985551e722bd41f48351066a0cdc5f1830b03fa03dc1d680db106e21ba79ccc4f16453cde3f1836f15313cd6076834681fb20c443980fc9e67028404e86989e473ca4320863f1e2f1db463a88069e2b3c541f18f231e2e2c3278dcf1b157d3c5e78b87f3108e2dba78dc71b16e139765398e5c9e2f3c6c78b8b6a9e63250c2cf849b0d293c5e5d28b4916b2153478b8adb0a9a27945168a71157e2dc40ee835f0fba3c7c4c24f1795822df456e835f05b61f744c284b31e2e208a78dcce91e362daa797c477002223aa24dc4510a2615d42b980d1096213b424d4f1b96922d641f1854d13ca28b45388abf15b62dcc0ee82db10463cc446f87d5129a245c4588f2f164615cc201846b15ea0d4478d81fd118a0cd2798c6b90d762db43d28b6e9e5f183c40288090ea20ea4370857106193c5e35c86bb1e2d3c8e7918b0c9e5b0b6c2594f2396923c1c5ac8f2b0a9a2dd45b48b6b13ca28b45388abf15b6206c2e181dd134e3c7c1ae8aa09e2b3c544138b0d1e563c8c56d4f2b8fe22dd2791cf2316913ca6402880907ae1db2791cf2316d5126e23b88e511da20b4362849a9e4f334425989a69e370b6c1858be301b203441d483ab106a202442a860f1e353c960d1883d111d14660208519093600444794f239e0e2dd45b48abf16b2345c591854d03ba170c5388a2d13ca3c7c4d38f2199a2313c57a4f1f85b6319c19584b306162f8c35e86bf01b203441d5882d10a23c763088f1b88e615ca78cc71b157d3c5e5bc87a516f53c565b88abf1e271c6c5b54f118d2e33fc3088bd09e1f2adc1af8ad29e1b334457a4f0b8fe22c32784c7f11d413c1e5ba8b691e0b193c5ac4f0385c20cd2780c26d1ce53bfe07183d1063d3bf607b85a49df73bec559836315293bee1ad835915213be657e875315f13bde56085e315713bd65c58ef38e362b32778c4810dd53bbe15b82bb039d3bb6111870a9dd709b475d87489dd33aec3a34ee78e9e26441374ee58fda1fac58a4ee3809201142dd4ee1832e043a76ac7eb16dd3a867508b049d870fa45764ea199a22bb2740cb990ea62e2a6f0c193027d375e04480850d0933461f4881a97ab0244342468185d61f6233ec681012619f2525c7ed0fd22c6a523c55d0fb1290e0cb810a947f1f2c3e685a11477378419c4a33946628de51b85e30bd22a8a51bcb390bce2a6a519cb7d155617945a049f3975a27ca517c55b08fe13742c887471322182c3b48ba094572ddc2f38aa4944f2be44d98ace94472a8407b8af4943f008c0e684df0e9d283e5058a0f1619286e2c7816b0b11285e1768bd4934b044431589a4942704141a34a0f8ff60ebc56d4a0b8fda2c32503c2850e9127ce5be8b630b9e2aaa4e9c049008e1c2a2cdc59b067126260e28988937f1d2437381cd131126ce0ee8c1c934b17f4317899100dd266657782f105e6252a4c9c4dd08c526463a3828b0e9d262614381f2930317146eb402593c600924bfc9df131125f64eb898092f7273c4bf497993fe25f24bac9eb12f525ce4fd897892df280c4ba495d93ee25ca4a5c9db12dd25264e5895c928f270c4a5494593e6252249dc9ef128d24c64e389449257274c49d48dd93ce24c204bc3f719a1010e4df892a806300c40214039936a00e2013c02711b901460188050809b026c026404f8136013a026c03b0099013e01d804e803b007404b401b8036025a00cc019012d009651580249313289c0124981943e00924bfca17004925f6523802492f728cc0124979948600924baca4b004925ce51f802492df288c012495d942600924a5ca0b0049252651d8024928f28dc0124945941e009249dca1b004924c651780249257281c012408d811a0092045c08b004901260248024808f011c01240438086009201cc039004923764d98024811f023c0124045808a009202fc8dd00bd004646e8010810724ec041483b927620ea481c96f1205215e4b78856907b25bc41e483792de20da449c981112520d64c08834922b26044ae48cb9302232a44bc981112d21d64c0887490db2604436484f9302213a365c9930d95243e4c9893091ff264c47f48a59326) (q (ReplayFast.packedGroup 6 0x205c4d48de7019e3e4a7d0c805019e3e8a7cfc1dd164e1dc47ccc2db1f3d3e566aa8817135222d416d8f9507d23e846d28f9903ba3e966278f909f47201c40283d517ba00dc37689ee9f43205c4d488b505b6298c7d08be3075220247c788069f43077459387711f3f26a445a880707523e761848f9b81ae2a627cacd55102e26a44d388cf116a332c16d8c3f1f360ea45f18309071607740e980d101ae04a444388891106222c0d18f9d1f2a28140678a7b106a20147c5876715053e764d6894314c220f43088ce90d2d3e6e6aa8817135222d416d8809100e033c7c78f951f330c2c7cbc0d71386342a7cac9a91bce07747c9c235189e3c0c7c8caf9139e34227c7c6331f1b275c6904f8b8a9e1b1c4834f8984c61d227b1c9c714a6342a78bc54d0b4135564e38f1699970b6c1d680d90611127e1878381093e1fc45478d55173d127e187849f19963d8a7bfc18d08793da600e8019008d218e1848149071513ae27586c710c513ae39a84eb0e793d964b8878e9ec72b2c7aace3b17353d4e37486e503863d92795cc3b114a096c1c68f29815e04a271dc71f1685332e6658f290c5a20141c08f2b1ea61c6c3b8855b0c5a38ec53d8d0a9ea7156c3168e3b150e342a795c62d1012201414b855b1c76298c1ee841b02be05a430585910a5e1d844914ddf87ae31d4604850b0c16377c2c84f298c5a156c71d8f1794a6342c55b4e67916a33bc18487dd019617042c6449f861e127c5aa8b9f1cce193c6ff8b649ccf2b2c7338f5f16aa0b6c4d48de71bfe2d945978c4f16020fa4747c33701ee2ab2733c35d1559127e1c0849f151e35566aa8b56893f127c6654de1854630ca6b8cc75163d106e40488050836181a665c9df14d6342c58f4ba19e5218c43198f16893f0b6c1c0855b0c5a202440282971aaa019424f8e5319962e846b84d558c5a202440282970ab638ec7338d550ece1dec037815f02d2182c2c88dd78a5e248a24fc62d1012201414b83a9070201845378dd707ba352c6d2812519d6127c1c54d558c5a202440282970ab638ec7338d5502d201bc604860b1bbf02ec6f04d55852e156c3168e3b0b22142c242806f08b2377a665c297075238ec2f68e530b121f8c06581690a160d3c1ee806f06123694665430f95b60c3c5b4491d9aaa1f72431c6c910622ef41f587891031127e46a89ae861f2dd474788631e562afc187835f093e19543298b4913ca28b45388b730e3617645b587dd130a262c4c1898d18ce0cac4b18cb718b6250c7c58bbd10c2217444588ad123a3c7c7908d610ae615d406c8bcf09da068c34d4f218c2a18445e74f1f86be3c5616d8f14923b213c5a485d914e228b44f2835f05b61f3c2a78551106a074c1858be301b2035c2b783ab03462f3c34d853b0a7e139402682c304723d547b181bb16de1e0439e449f957e0d7c5a485d90fba260c62d88170e362dac5b987811ea62dbc3c18f6916d9114617987d8861f2dcc16d85951e563dfc79086550ca62d244f28a2d14e23c7c5b58f8b177a218442e88e710ea23c455085db06ba035c7c4830f1f0a35840ec8917123a248446f88fb10920c241d68851166e012c236853f09821c5c228849e861f035c1ae85db05b61a3430a861110a20eac0ec830f116222e446f8c7119ea15dc66d844b08ed3e2632a82db0a9e15447c48a2d13ca20c40e98c3b14e20b6c2ca85db06ba035c18588b1117231146388cf5166e15ec66d804b08da068408f8bcf025203fc1d58e6c9f170fac40c87810f123d4c5b74f8994e228b44f286890d1a15bc30a86111b423e2c5504da183a607646d04f1f85b607747c68f1f1f0a2a8278fcf8d0d121a3455081dd14e228b44f2835d01ae3c7c43d8f889f1b0b6c7c68aa103ba176c1ae80d7061622e4638857b08e22cda7c6c6890d1a15bc55081dd1f170d7418588b919ea3e2666d8b369e433cac7908b709f0f31ac2bd4f8586ba31b606b8c6d1ac13dfe5b889a91efe2d245388a2d13ca22d443e891b05b61f7c3f085c1069e2a8459b80d706160c2466d81d303b20eb43468d610af63e0423688509eff2d247be8b6b14e228b44f289ad128626a445a891b05b61f7c2e08aa1166e0d7406b830b061207440e981d9075a3dfc4288f811f0715dc23286e89f03153c2a8882c9eff18447b64f7d8e3a2cda6b0c5db1ac13dee06b8a909ef329f451c8bd09eef1c7c59d4e8f9d1e3dd655f8b711ee71c7c59b4203840607fc5df4f718e2a2de27b7c71f16713db629f86949ed70d7c3ee4f698e02129c7b08f629ecf1ba43728f65852a07ca7b1c7710f793d8669f85489e2b0eac0ec83069d1f37fc431cf1510c63a3c5b94f318b8615344d489ad12360e1c79889069ebf33447abcb01189e2cba747cb7516b22b6c7958f071eae2e947aa82db16922afc5b88b6f0a9a0d7c79187dd16da260c02c8c5b0b3e3a3c40b48db91b6260a7a9c7670e8e20144038c091ea53d5e5ba8b591eae2b6a7aeccd11eb72b3c7accc4f15a53d5e6748f071e560b6c5a4854d0fc20d3c55080d71e4226a448d88b50aee0c2c23281d10dd13c867908b229eab1d9c40288070dca14247a9c16d0c853d46114802303862e8a7a7ccd115f6313c5944f4d9e9a2d2c2e28b389e9b170c2e58b3290c7218c5ba8f3d15b53d2e3b886e69e7b3c1c5ac82db1e563cf45914f498252) (ReplayFast.packedGroup 6 0x1fc44fe8a89148a15ac5a189c71b4220644d4891b1f0536863c08da117221e0c28b8b969b431c042528ba2938f0b6c2a785511b42271c308846d122e15ea6aac35d01ae0b6c18588b918e222c462d8bc707560eb42ed87f113fa2a2452288ad1036206432a8653189e2c0419b83351d6603bc0fe885d177a218441a88511e4211a24dec0d706ba176c3f889fd1512291416d83811abe26144c1898d06561c6c62d894319963c54184830b17120ea40e989bd165e3d141f183ed07d61e0440a8a051e2220cc3c3819d17222e5c21e82d105961d7c3a487031407072413749c78fe22f1c6228c5b066a206c40c8eb103fa194c7cc48ad87d2313c580404d893e0b6c187804d0f961fc43f98acd17322abc1ae80d7115a22e46388d610c1e26d63b08804915b0c2418583a903ba30e45c5404d809a112a427c54d16cd13ae48f8db688972cc45478a031a15109618480d7155d0a9e38f8b44809b109402682a714a6271c5648d0b1e1d0e0e1b08a90854f0134212829d86be0d745554099844a129c7b4404d884a0b6c6aa8f6308963e942ec87dd130a260c4c6832b12c6316c4a18c3f19963c545f1830b0752034406b871b013226d402683ed07d60e0c14e86530c9e205442e8bbd1116214479081a309d61a6c29f8b3b187227dc684834110110a762ec8f8f03463c42026c2db0bb21f744c2832b0616035c0688f15199630fc4c689431306316c4c58cb7119e206440d86550ca60a74502885d177a213444588ad10a230ec79081a302521a6c1c7853f037601341618238853b0a7415182a704720e3c094871f110e213c0264fa5950e27ec6854f9f8bb62aaa6b2c2a317a1112e16d802d03ba074c0ec8f9f0bb21f744c28983131a319c1958c5b1286332c04c89b51e8a26f440a83ed07d63c447c781a301ae281419988330f0e1a543088da110b212cc2bb844b11c528162ec87dd130a319c6b249b5936a28146848a34937b17643ee898318b6206c3298655103226141958ccb119e319c0e9802d05b63e944678c6703b2074c0ee802d05b618447908da110b22ef425987890f1a0a8c471844b07120c142bb4099937a02646848a789f4b3e4c7cc854f0ae63e8622584b29f3320dc41a888910c204a47cc4f9f93f62a1c6848b869f330a8c1c74f458bb21f744c2832b1996260c62d8c67102e206432a865307d6359642e8861177a214479084691f2620d26aac425156e35546b2864b0caa194c3278b2d14c6298450e85d91f32205438d8f450fba26141958ccb119e0b6c40388050752183c1c583891f2637827ccc5d90fba26141958f151996319c4ea8a1d14c20b6c40c83eb10ba21845de88511e4211a47c9883503a63e5e7cd830a9f271544068891c88d3153c23485729f2311943754d659aaa0b6c40d83ed07d62cb45318a61143a27542ec87dd130a2634195894319963c547888f8f0346035c6b28fa106113e3e445888d10ba3c847c6c3330d2935964ea8a1d14c2035c18581d31f2535564d48cef165a200e2ec87dc884b345c6aa8803084a35947cb44259aaa200c7c882db07023e94212864b0c9e20547cf8fa711a23e3c40483a9071604943038561164110961c08fa51aaa3e443c08f991f1a18cc2128fa98ee22c9a212c80907522f8c45880591aaa1c4459484251642170c746c54d1d1910964eb8561083610943ef4fa7916a2f8c7d0c3a91f1e20227ccc7810702201c40283a90c1e18cc5f183dd11720a3c4a18a990bb61a5429d87c29f2307440ee8f991f223e827ccc1d903a6077401683811f32192c3278fa51e8a3e7a7d2c06100c6033c1ee88089e8b1dc47a28b5d0ac2106c3198d209f3f1e041c08807100a18cc1ee828f0f7d3e6616d8a61143a2c9c54c87711f27201c40283a90c1e176c06b8309117231c44a18d610af61a5c34a8f81034213b44284f919e8a35946854f458ee227ba401cd551e8a192c32a86530c9e3e447cc881917860f8c1f58f9f1b4a3e9416d8f931f4e22c445c8cf51006273e62789ce90073e4c7ca876d1006106c2a5856111be1aec5b048038c1e200c5ee8291087210f41b78fa3033a285452c85db01ae3e1408e88570aa221dc07f4fa785b62f8c18583a901ae20247d184390522270c5ee4fa386de2a527c9c807100a3e4c1ea860f11722f746388013002a005c4e7836f0fc617044e1894b01ae38aa7cfc81907d62f0c16d89d714c6298450e8b2110ae158454c88770836176c06b860f06163e1445c855119ea03fc08f804b16393e664d488b517c60ea44048807019e3e3c7cbcd251a153e467a2864f0ca619543258d55005a07740e981d91f2220645e18f971b4a3e927cbc81907d60b6c4eb8a6314c228745938b2110c22ef42b08f2108362f743be880707522a6406b8309117231c46b0854f0aa220d27c8cd551e8a193c32582db134e233c7c88d251a16033c53788090ac20ea430381251b4a0e2a7cac6331a013e4e403880507520f54067830917ba035c4e14f919f32275c5318b211f1e158420d4f459aaa0b6c40b89a9116a3c547ca8f4517c60c2c1d48809100e033c7cb8f8e9e8b0fb440b807d00ee01c44d488b51e2a332c16d8c3f135a250c4d388cf1bce07740e98f9f1f2620241d4830907160e2406880d702e605ec19b8f450d2e170479b8a5b1f213d16308856f10a23d144834f9383ba))) (q (q (ReplayFast.packedGroup 6 0x3cac3aa849d0d2a205c29f86918f061c8224eca41102a2aac06688350d8e1314399400787d60fb416d83af10823adc3fd860f0c2e3ec400388b511f233bc61f8be31e2a0c244d981d3179e216441e80cb11de21bc24685c10d121a4439585e701b600340588907000a12745de472b96a6156c2c6449d8b9a178c38a849d11c6214c3958817112226b2246cfb105b630fc78a83af0612032c5e783eb07da1f745a98a410ab62ef42c88465168214f455580cd00963eac24684c09f6328bc5424f9f8bc62992517c71f14c9001e16d8f9f000e00ac01489f9000230fc2f386cf917233d408f40079f3e26a446888410c2e0ebc3fd8eb707d60fb416d86cf007a001c01d8a410bce1f744c2898d065633d478a8f85024221641c6868d1156205c394825a8d9f28cc7d68849131e22c44d488d1075e1fec3a888410c2e183c75b83eb07d20fb41c087dd16a627ec57f855b1f62205c3c08853172a1b3c13a875b170e28bc3ec874905e20bcc046826e8d9f26a440b878111a21d441f682db107a22243a4824f071a04a436780b711bd3ec61f583ed05b60ebc3258653177a3ebe5e7827b071a04946a54fad9352234442086171d6e0fac1f682db075e2f8c78a8f8503a62f3c42c838d177a22ac329825b10a6205a7cfc8410c2e3adc5558a09138228dc1f583ed1f3d3eae5f18f151f4f074c5e54fa58aaa02cc2d04f9f8fba26141958f15179e2ef432984249f3311fc2c446cf90b2259c367875c9f0b0b6c78a8309107a02bc7b1c88902513c7e005800f0aad10964d48941111a10945de4c7b98f63c7a47bc9a91282222444188571116194c212c33303461a6208dc04d02362e045668425115b0d74557456d82ee1a5a212c6131082266c45a82db075e109208dc04d0702292c08d856d158223dc4568f4786ba2a8a456c2db075e3d1c40d88ad13513d1e16d83af02fe0e2c46888ad916a22b247bc8f715823d8c7c28a7513d20b6c1d78f8f1e8e20627c7c2db075e0a8c1c488d111aa22d44d08be313661fec0e88da716ed3d8e47b8ac1146227a453a8f631f0b2c941a888c69ec70b6c1d78f3719c63d1e4d489a7116a328c4678ccb1e2a21041c5861b1f1e220c4284f3785b60ebc42b885d11123cdc42087fb0c3618744288c479e2a09ec62388b09e6f0b6c4cd8995116a31147c7838a91ef2b0416d83af16fa0d7c47b89851306328c4678c5b0ff60e2440c87510e52093c3c0874916f523de7b18b7c8adb0b6c1d786131082266c4ca88b5188a316c1c583891032206c15186550ca63e1479b85c10bb615b45288a0d10ae222447b8f8e8adb17044cd83af0ada0d447c1456d854622d416d8be31e2a0c247c781d30ada222448388a90e62096a79bc6131082265462d881b0ca6195440c83af05b631141c482a30716267c4a1899b116a246c64f8f111e6e29445068857177a222409480d9061a15d40db8da09e6f246c788881b0ca6195440c82a3116a0b6c7a3835d149a282442b8bbd11123cda7a3c91b1e22206c32a8819054622d416d8be319963c5418481d301ae3d1a7c2c6530caa184c420899b19de3e14564838310053e167c285d91f3d3e3e16d8ccb06123e3606881289f0b184c420899b116a246c16d83af193e33341af8a41150a2ef461d8f111e6f04a406c830d0aea074c6d04f118aa203442ba4ccd8c2621044cd891b193e267c4a1899518b633bc45a82db075e200c5f18ccb1e2a0c245208a8503a603444e5411b8702013452583e91e22046c59288c7989e2bda422c657199912fe28f859e8343195c422883282370fac1f483ed075e184c420899b132a267c48d887d116a311462d89431f0a2acc7c6811b0b82176c79b411b941a271452887db05b611a442e8bbd10c2231c61d887506ca035c6b0830d0af636dc2a88da101fe06dc1c6812903422ae434d84bf02353e3616d8f7b06113e167c2835d15323e141ae83e9189e2a527c2c6131082267c4a1899518b6266c45a891b07d60fa41f682db075e30fc5f18ccb1e2a0c240e980d101ae3d1c2e08f839e6e2a527a3ca4d1412272a788cf1115822b2430985d910823d1c4cd4f1187d60fb47888a3113d229d45be835f1e8a3d8e3ee8f5f8bc22a8a7a2c35f05b60ebc4c2898319460cac46788410ff63c7c5f18ccb061213dc0e980d10ade214442a883511be220c45186c70252096c1c64f11853a3c42790c717171d3c463098841133633bc45a82db075e0c2406b88031555272e18784698ca63e32187c85d08d22ef2026c30f009a272a6efc62d100a20242ad8ddf0835272e4e58ae69d171aec57149cb94ae272c6858ad28efb2024403877d17b927ae1f48f5a88d321442348830938f09ec1c6449f8c9e3c5a026c30f009a2dfc24f8b24937b1e0c5bd48ad8612035c551449f94ee27ac685404d893e01345658b9f155a2cbc4de8b9b01ae0d743f889fd1512291416d89c7061222c445c8c4518b631c445681d303b23d7c32a86531d162ef41f5838905462062745cf211ac236862a78551106122b606b82db06ba26f45cd89c7061222e467a88b118b631142ed87f115122914456838b0712206c40c817f0546194c5de8c3b1b42336c5a14da182fe068434681290aa23e126aac0b301fd271e06b835d0bb61fc41d68d55115a313c58089c716ca193c2a68e8b19d5271e0ee8b8903a2) (ReplayFast.packedGroup 6 0x36c12d8731120e224c00486931bfe29b2002c86305b60ebc42087fb0c1e185c2918005103626a44d389ad10fa22d44678943187e0c241c580cb015e16342e08f33179e21547c2890b10da01fc0bd817311de036a002c8410d1a1a24327864b0c1e0b6c1d78877000a026c5368e531832293406580ed1a060482002c8410d1a1a2432a83af0ff6148c30b886305b61a4441e8005007a00ec444812914120e2c090887d11a1218e16d83af10c51c8616d83af10ea1c844cd8995116a33bc6228c5b187e2f8c78a830907160e2467588191036074c05782a30caa04a4443888910da22a406d825b0e62241c44980090d262a1447bc5e71abd1c8616d83af10821fec30b85231f621c8440d89a9134e26b443e88b51bce233c4a18c3f06120e2c5e78855015e3e14485886d00fe05ec0b980db066e2bfc2f388ee8e432104390868913f2238e45d89cc90eb0b6c1d7832711c6266c4ca887d116a311462d8c3f17c63c54184838b071233ac40c881b03a602bc15186550252221c444886d10ea22a406d80ff04b61cc4483889300121a4c04e809b1d062a12471c2db075e21043fd86170a463ec4471881b1352269c4d6887d116a233c4a18c3f06120e2c5e7883d015e3e14485886f00fe05ec0b980db146623be34c812100961502471c841075e1a24346872110ef34144e0472190821a2411b86910fba2902262c4c510ee0d443908af0915f3e9406d8129061a05ec0e985a50b42113c41a487785b60ebc3908af110ee218e75b899b132a22d4622886290ef29a44ee82db075e21dc40d89a9134e22d46f38ca3119e0cdc420838b02f6185c7c24877944a29a44ee869315391c866278b1e8de33adc68d8eac8d27194c32a82db075e1a444cd8995116a311462d830907160e2440c80cd1bc11a46329865505b60ebc42087fb0c2e148c5e78859177a259c34888191352269c45a88cf1f0a0e2a348c2db075e1e2415183890eba234445a89b28a470b6c62344c594d227745a9835f1d8a08de16d83af130a260c651832b119e316c4208eb70716206c30b86551f09001e1c0804d14960fa40038ab3156e08dc6278ac8893b185c7b64237870628344e28a5107d60fb416d83af1522179c3ee898513062634651832b119e316c67a88411d6e1fec5f183090c2e0a0406686f1107a214442c88171112228c4b3885302521d741c681d704b5001e08d8381009a292c0038d17046d02b605685550b410a765e788af177908de02683811496046c14e8006829f0d7c55541158f062e3a003c00719d20fa408a8a61189e296208ac3e9022a053c11b848d943a313c50a4237875e0b6c45a8309019a3ab45f181d313663c5461f87db07d60fb411b899d132a267c4b28c4518b6250c2468817098a3e14428838d1146127442e44c5902e0fac1f682db075e185c234869501062ef429f895f0d223caa246c3eb07da0b6c1d78653102a21845de8835179e3cac26287550d8e1cca11bc3af05b622d418480cd1d5a26cc78a8be3187e0fac1f483ed10821fec30b8f8510a221647d5885d12ce194c11b838d11aa26bc40b88530eb908de45a8c3f1d5a185c428885d0ca6228c41e887703a621f4212825b120e214c3978553089e205c07f89ab0a461a4c11b8120829f22d41d782db06121f6c1f4848d133e250c50487210c32053c34b864f153a3e0c469c5ed153d1c86246899f1286265462d8c45116a3c5416d8c3f07d60fb439088af8ca611a419986171e4a1a62390c3af116a2f8c0e989b305b60c2478a8c3f10ae020c5de886f111e257c5e78f2b01b6068c30b80b10d36241c29f86c10e4112361d788b517c6074c16d83091e2a30fc1f583ed10823adc3fd86171f0a21445e7883d1146223443781a301b60014058885d120e194c212838d11a623544a189af19b11096396825a822b23444a0899b13522104307848d116e22c445c8cb700b233d42128115008200f401d8a25023e0484065868d1ca6169451441158d96210430b83af0ff63adc37881148d9700ac0148001023d045640b878100b20ebc3fd87511082185c75b83eb07d20fb442986cb0a220ccc419851f0d32238c08a8afd0e8e1ef4161c4d50a91045640b878107d60fb41d782c303b209f46ff88ef0b4a045411c81fb0e063d3a161c2db10a2216442a8883115e259c161875d03ba37fc47785a50b3e03c408a8553025208e441a81bb071923be6278b2091c7238c5a846cb87d60fb442b8bbd11121b2a471c7810a221ef43a3889189f61522378c3eb07d20fb416d86530c9e1a3442b8bbd1a0a222443b8bcf04f60e340948d551d791096504848d1162266c42086170c1e0ebc3fd8eb7135223441f583ed11ee2244212881713821b2e4208617075e1fec75b83eb07da0b6c5e7885304f61d6c1c68129016e002c00688df0de21b2a448c3eb07da0b6c1d7864b0ca62ef454e89c11f5d12364cd88410c2e183c1d787fb1d6e26a446883eb07da0b6c61f8be31e2a0c247d68f8503a621440658a25071a228c729825b14521ca448c4007800e266c677848d150a3e7c3ee448d800e266c45a899f1286265462d8c45133a259467788f91466123224ec78704b5123616d87dd091a3ab4555448d8fba0ebc5f181d313660b6c1848f15187e127430786170919127652083eb07da0b6c1d78469010621845de895f179e)) (q (ReplayFast.packedGroup 6 0x2ef44308da1106a2b54233857285872b74558823715ca27ac3098a55142227243fe87f907620ecc54985db0586206c4d489ad1236379c4a186970d2a13c44288f59159e0b8419b8f03022607f47c08574861f295c00c801d00362522161cadd156208dc5728a930bb6184c3fe83b307621fe44f58a551422272432a86531eb22b3c17082c3103226a448d8de7066e3c0c07781fd04020c3a161cadd0c9e2b642b086530caa1d4452a8a1113921e041618bbd179e1d643aa8adf15c626fc3ec42c38f020b0a151c88f02ea068a11bcadd0c26295450889c9100617644c28983131a319c6518c5b12861ff43fc846907520ec41d9875115a608dc675881910362b643c0865505460b0e3c6878915c22b8c3a387bd187a0b0a151cbbd01062f3c4b887550e2a1e3a11bc7510bb2184c52a8a1113920e041f183ed07d62ef45e7875509e213d4571869b0ae606746d0843d03660b44165826f0e921e4c003c71515c100160038b75000e2afc002835d000e2a8208dc613169100160038abf000e2da40038381009a292c151886313ca28b45388237046a2dc400288b11092316c4d08691103500165388a2d13ca218c08d856b05b60ebc1c08be31e2a074c5508693103626a44d38ca3119e283c420800507160e2427b854b10b23e1448388ab00fa1092151c3e905463ce457a42a396e20a8c4cd8cef08f328dc3ee42a38e362dac1c08a0f0ea20534424898f046b1f740bdc5e7154105361d78be302930744373411b85b60ebc08d89e5145a29c45a48613108226546228c5b0712206440d8ce30546195479b411b82362d2416d83af0c2621044cd88b5187e2f8c6658f150612074c06886131082267c4a1899518b6266c48d83eb07da28b45388ce91395046e5a483eb07da33342ec8b70800f001c56688ad0236001c5ab855b159a2a345008b8105b601341d78381149611e44318149173a053445888b91092311467a89a107160e2442087fb04f6185c41e888901662abc3ef85c1168a012c090811f033e3ca2059c17b016604a20a6cb5702922e741c08a4b10c62a345248a0105b60ebc5f18f150612074c0a6899b132a267c6f38c4512860e2c1c480af155e08d442c8f851f562cc4455807d02f6096c19b86c71606241c1b7855319ae1f8a0a6c3af05b60c2406583811496218c5468a49140221043fd860f0c2e394c2c6859116ce17042328aaf168a03340258fab0aa6123c3448f1510b222ac5f181d305b60e2c1c48f8500fa05fc2128e3c829305342628149108113161d782db0612032c78a8b570702292c4318a8d1402183c30b8e670b1a215446885c110da0e2c3ee8b451f0a02bc4c6817b02e6036c67a804b024111e608d800716ae2b345c082db009a0ebc1c08a4b054e2e7423c899b132a267c45a8de7188a250c5f18309155e08d437884c4846b185c11a44c585b622d41848aaf019a2b345f181d31e2a2a345248a010a4621647d5838d11560a8412d86c7120e154c6ff8b66846b1f7c2e08b450a7e1a6c0898b31046a313c19c8b0288f32d5c566855b054e2e741d783811496210475b87fb0c2e1d4426288b7116222e447d805919ea11e43ab875b17322e2c37389890e922d143c9868b8e2e2e4a23cca8d149228045e7885511d22abc3ef85c119ae2d14025872f08f20f945988c4f160511e63458bbd09221a342cf86d9089211e2397c18102ee0482346c53d09221302345c1850c9a2ef2262c60f151a292450082db17c63c5418481d310b2032c4558e530b1a16445b385c108ca2abc5a280cd00963eac2a9848f098a148c1c6868991a223e41c384c10d16167a291c17d1f091316150825b084a1cbc43289108293266c6778148829b21244c781498fba178c5a2400782360e040268a4b000e2b042628f4714ea27a451882db075e05344cd8995116a311462d83090716206440d8ce3029202bc7c7817f1865053616d83af10821fec27b8523001a05340ab838b061222d446844c5964a0fa457b8f6f189e2df2006c61f107a24ca004c4f705b60ebc30f892f126a24cc441805f1e2a09ec3ab88b1071a04a4005800d016e1c5448188de800f046c16d804d075e0e04525800700122aec52889c5098a1a2440d89a9134e22d465188cf10823adc3fd838b0712185c13d885510da225c3468ac915220d4c55b8c4f15651a361b0868c90eb006c498468d84f621d406d830d036e1a3243ac00b015e0c34346c6db03c11a261a7864f157a0e0c64e8ac8898b271452882db075e218c262881b1352269c45a8ca3119e2f8c184884107160e2413b81b7015e185c42a8859107a225c455888903c204a44dd807d04b513164318a0d14a20b6c1d786550ca613144cd8995116a311462d830907160e2440c80af1bc113163278abd0ca619544318a0d138a29441d788410ff6185c34484c50fba37fc56444c585b626144c1832b119e316c5f1838910320a046b2400985b60ebc1c08a4b098a00241a7835f06ba1a3440d89a9134e26b445a8387119e250c1c5838919460b6c1d783811496210475b87fb0c2e09ec5558a090fc617044698f331382215441e886d111222ba390c01b12e51a363278aab11a61f8a004c4c50ab60b6c1d788630e4200144cd8995116a311462d8c3f17c63c54184838b071233ac40c881b03a602bc15186550252221c444886d1152) (ReplayFast.packedGroup 6 0x3dac026898519460cac42087fb135e131c27b871f14ca003207fc0ff1c762cb2625c98519460cac46788410ff61a3400440ff81fe26664cc8b410e3a2e1a4ccc71b1eed03fe07f898f95361c7c55540ff9a4a0d7407f8849131e26645a98b3313df17a43ee4999800a00cc07f88491342210430787f1075e1fec3a8898f06ba0fa44cc89ef0ab216340658863194e1fc41d7884913421fec3a883e907c61b9c4ef85e916e127be3f883af109226843fd8849131e21cc7b5875107d20f8c37389df13c7032c7a749df9092263c7b58f21139f012c424898f117233d41ae8f6b19b6047c57f819d01da10f473482d103e526665a087dd0baa2cd4372855908fe26623f1c04b06ba336c08f8153034a02d43f1888a933326643ec48738bd2174c5b142378e2a2cf207fc00506ba00cc1f18c1d03a203fc373811119aa18e443940ff846e2d4a019c3e9000a00cc7ab83e905b603fc1d489df0fbe17042f789cf15322c8458e80d71866153445c8c710aee11942388f41164d273e6d289cf07ae0f546098d211009270e2178d2281ff0fa416d89df0fbe17042f780ff15322c8458e835d01ae15347cf8b2703ba31ba07fc5ef0b820f8c6d28f9f01fe27bc4e189e313b6077462540ff9bbe03fc4074ddf9a1634840d5843b06de2bd24efc7df0be23b72019c00500663e947aa89df1f1d35c624086e493bf0ea42e082db06be3dac38d898506560c244ef80d7154a0d7c16d83a90b823dac4c2832b0612277c06b8a9913ff1dc41ea880513cf189c53989e693bf1c6c1c089df164e2d344f78a7b1bbe2daa4efc9ff0c6e18ec3138a7313be35c27d2cf5507c6202435386271646189c539843d05a2279e4f38c1281ff1a9c21e82d1182500ce002803301fe2e6c7c7cb2d150e27ec6858b7081ff0b6c1af80ff07522fec55682db06be0ea45fd871b1f1e2a927c9c5470d6d3e3e08882db06be0ea45fd89ff0c76189c59189c318e927fe3b8880481ff0d7c16d80ff0e362fec5568aa505b60d7c5fd87711f1e203a07fc35f07d20fb416d8687075a1c6c7d28a4513fa2e2455685e101ae3dac4c2898d18ce0cac67a830b03a603fc30789fe81ff035c2f08f931ac624746d080fe93ff0f8c55680d705b60c2c0e88b2f151627fc373887390e633527d2c71b1f4921ce0d588729f4b04447cf8b2713de342c5b54f9f8ee2201a7c7c62715413e36168843c806700cc4fd8a8717362d4c6558b2c9c771c7c58e403387c6001438d803316aa29ac4ef8b1f169a1dc471d83d518ea304c2a386b70866348a71dc80f18260b4421e86a90f8d00ce38d80051c7618dc0198111100a32ac7d44f8585a21f0a439c43d0f761ada07fc873111a03fc0d2811c9dbb29ac4ef8edd163d2fee2f080d71abe2fec1844f838b8e3c5a7b7c1b704ee096a7b6c30d1f1a0e327aec1b903c13d6e2e3854d1eb316846ea87dc8d9f02e407241198fe223444d48f58805300ac0148119187e1b3c4e04f5987121ca440c4f4f9e762dc27a3cc7112213cee2ad86230b193cde22e852d09513c3631e880898df11c46374ebd8d9220d2625c35d01ae11c46254c3981ae336a093c77b024d27de61c8b6f13ee342261ccc390ece00d401b86ea8223044475e4033806600dc4ef86370b25044605280a902221ada762c5590b193af605280a90d693aae020803d0b453a0e36084b29bc3017c4864c3998720f5c69c4dbb81ae15da6bdc61907661ff234ec38712361a7478b4d6585021fea6aac60f1b75353e1028f029a37116427e84849a0b218c2c841e783ce1b9a681c57b19b307447c84cd7824a0e32666c48f139910962ad862d0b1906fe0df842498f73ab40064c479a362102619c35d1a9d28de68d8308941f15642ad8f0693d7074460a49cd8aa6167a4e5cb29137f3a1c59549af805600b418649738fe23c324b8c54d0b3d259e3258d4a92bf14b427048a9915218124a4c75f0dc924d6418869292070d7c1c148ef8c26200c652884091d326243a644518ad21142469cb950d762e1a457c2f10fb122b625287009153064c3054877844e1c0a438c1a310ae223a432c1a30d3213bc34b486382ba02ec07246f18de21f723f1c87101fd1a3616d868c8e5f0b6c184838b071203440bf8de08de326344a18f328d231d9c406468d875a3aaa291c1d30615131e16d83ad1af508de38f8b3284031c7c510404d86be31ea002c005009a0e045258ae9046e2b5c52a8a1113922b7455885230d2226a44d389ad1bce328c467896312861a3430b86191eb22b3c17083e90db22f3c428888311462a4c1ab83371e0603cc07780b303fa08041c5838f105a2ef43fb825b0d8e1e1c26387328db30ec43fd827b07111a4e1f683eb17791a3665187fd07522b4c3468a931bfe2b642e78697033a1a4c6278acf05c20d5c5f8469387c60fa421d836f159d1a46002804d0702292c574823715ae148c56e8f5d0c9e37fc56c468d8c96193c56c85ed18321f8c076834f15a60dbc567868985c23cea291c00505862b92262c81b07d60fb43fe87f90d2a11a41d884f117a10b0e1618ab0846f2b6c2628ae5156208dc54983571eb5131611b8ab108cf0d8c54942c38e3e2b5211bcadd0c26295450889c9156208dc57289eb0586266c4ca891b1bce316c40c881b19c6195454985db15a6313c56782e1066e3c0c75980ef03fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc62a287bc9fdf1e043a44fed81da0f8c1a34feb8c2637327f4c54d0b453f9e30285370e8d05e60bb817910353f9615c822a9fc71fb43fd4fe184560d327efc7eb0ff93f7620188249fb70b942a884b28a2b1a6c28a85409fb30f8c6574fd787920c8a741c7eb1d053f562e48dd29f4f08743844f9f8c262102715c26b074d366e44b81e09a4b17743ee49fb84d61d3a4ebc2bd083d24ce0ec8fa6923f195c248859e8c4320f449986208027004c4eb48b99f3e206a25bc54d0b92035c5e48309116222e402c8cf5096d00d606b85c9123e358a00bc5df1c55004e01a801313f5005608f8d9b0671004e00b80150026320c6924fd3840a124c74e4fd1946e1fea75ac78710b937561f883370306206a079c3f101e60cda689c7dd1baa168a01bceb5067100d600b80150026252c01b80350e32344a7e7c9110faa31c442485770dba0c2a46bc55b0b210eee1dd883d11ad3f362e387dc9f971ae471e4fc986aa23ba7e3c44709913f1665288029e833d04461456d8ca215b27e1c0fb0b410ee641e88d707713f062498e5a9f7f237c4c14eaf8fe20fb47574fbd86c22fea7ddc5c71b6d13be27684ef1b993ee60ac81551b6d0e561ca826e9f6f087416382be9f6b19844134fb3875e265a7d7c21b07fe0d2a7d6c1df060d3ea61f78eb310313e9613587489f3f338c41c46d399461b4c3fc45718ae20c2a369cc6709661b4c2b94f8f8332064c1d14f57987602ca7aac7010e0e1e7c1144f4f8d7a1afc4164f4592223d064898e5a9b9315342e480d71b92374a795c7610e8d3c861fe88269e2b11cc2358bca9dbb237c4ca4be78b8615346e98be71ac13b16297860a9a4b34944984e678bd63b123b5c76b0ed201ba71dc06b00d21dfa6ddc495092e2efa65bc3d907b601ba60dc807100a0f641ed8c1a9273201c40286e702da24e2653c8c50fa931be1f183a098d715342e48dba989704d43054be98ebe1ef25e4c54d0b92035c48f857693d7173c3268efc93c71c4456649df8b92358a4edcbe9117d273e1d08289074d271e14f81bb04b126be3e883069333139c23a498f94ee006c00c8974926b075c5e4492f876a1d6c3fd490f8d7e0b7425948f986d60d12272c041179e13923f1c30918d615d230fc18f0211139628e81851779115619b82a5067103fe2a9848f0b45013610f8371049100ce06682df06110026019800501fe2664004804d1555054e00d801d0089013654289f90b820ebc1f687f105b61a1c1ae804d01ae30cc45888b91092311467a89a110821fec30d861d1682012c66d811f034a222c4468883179e02cc4e3404d86ba2a1452089f90b820ebc1f583ed0fe20b6c3438b530bd62d045b1804b009a266c4ca88b511f2311462d8c1d1e2a0c2426381d3019603345b8855b0c461644232815309820ccc3498f3f1e5620c427285530d8e11520a9c48f092224d2026c04b06ba2a144fc83af07da1fc416d88410ff613dc02688b11172311467a815319b6048406984f70c3e0034497827b110602cc1c6415382a60694446890f0c3d01363f883af0ff621041ae84c718dd002636685c107d60fb43f88f6b009a263c2e08f6b130a328c42087f1075e1fec195835f0d1a0b6c4d788cf07da1a1c5268008809b0ebc2e082db06be1a1c5fd804c81ff266407f8aab139e03fe0028033075e0fac1f682db0d0e0d7407f8bfb01ae30cc5208a85116222e4424805919ea2684420860f0c3a2d045b885df19b606740d286b11116192c32e885d16c612444b840ff800a00cc07f835d075e0b6c4ed8b530fc6266c45a89e306111f8e5a987f10fc61fc41d787fb0ea2210430783810fea2d041f48aff07c63c84373829303e60f7c00f8e6902ca290c35849db86ba001401980ff02220ebc3f882db0d0e01342f485d513b62ccc59a85590fc6266c45a8e67183a18e44f547e38ab20ebc3fa838110821fec30787510b1a05a41ef827d85261b9a07fc033000a03fc13e89df0fc626624efcaab0b820fac1f687f11ed6263e4c282db075e0cac4d78a09149a3d123f1c5c10ad60ebc1f483ed07c61fc416d868706ba2fec06b8c33165a22e44248c7119ea268442087fb0ea217dc5a0859513be1f8c7c8857684fb266413e898e939f1c7c54d427d81fe15ac01983af07d20f8c3f882db000a0d745fd80d718662a1c59688b9109233d44d088410ff6183c3a88b711682177c66d89df033a10f435b86b1059615142a38663003a053e24186ec81ff00cc00280ff13321704343814f165a013454c414f8d9a17041d783ed0fe21a1c13e814f15563dac4e08a4d189509f636685c1075e0fb43f8868706ba09f45a98a6913ba3dac4c28ca30656233c42087fb098e002213ec35d0b820ebc3f886870bd601345a08b630096329c45b8849196e26843fd89cf03b21d5c13e8b950e2e08e45c78ddf83f636963c98702939f21244d088410fe20ebc3fd84f70ea22a144fc83e907c61c5c5c786e7139e034c0064ca786ba0ebc16d84c7183a0c240e881d3019603346d28841132a1b9c54389fb19aa18e46534da585b60ebc18480cb183a074c0e887f10d0e183c63787fb132a1b9c653cc5b188a2a145208a8713f627e41f187f10ebe33545ca81ab087a05bc3dd81250d660e3432588170f0e1cc434988df0aa620c2637cf15150a27e427b800c809b0d741d787f105b6) (q (ReplayFast.packedGroup 6 0x29ac4a68a8b0152029c05281110d6617042f8864b150e299c70f8661151e1fa45318d43130a260c6518c5b102e206c3c083e30f8610f43a88e789c0320bc7008a6a9b33206c6cac1810b41350e05380a3010e021404487dd0e261c6438f834f14fe29ec5298d43049a296c0f78355061d358e30e87fc9963186c2368572905f32c45478a4f1b3217244178d63150e384c3ee4d6399622a3c043808501123652417c0a9014a20bc32590570d6520be4c18059130a319c6588a8f1b32153452785c9015202946e985a114b603b441786b30c1e358c52b8d1f14c520be4178cb1929a2a2c05480a7014a1fa482b86b30c9632c46cc80a9014a415c359864b0222153452785c913520e1c6e98a5b20b2416e6278a62a0b316542b585f6a0af033c2b581111b3216542fb505583920e9a829c5670fb141461b68e6e897f148425f484580b2316c4224bd98ad22f627ccc1e9064538ce3c68e7c9c4f26a44d3891b194637ec2b94d99868229bc05480a51b3137de7128e5c9be3031c7198d8f85ea010a6bac0e70645309626e8604929b25343b88e26929b37dc533894d184e29fc6f88c24929b04442f88a6b14ce389c05480a51aea1acc3258df10ec22532669c35d1791253653d8471151e1d4405480a71506363c3f786bb0dc2334c4a64e8d98b63712713cd751009387e04380850112397264dc32101722ed25fdc36117f6035c64d4de1833e1a5a6eec13d0749373e6f085409b8f04f43054dbd845e091a6b4c0a7014a35a26cac0cf1b9d359e25988bf17e1328621f83fd07bd30de4928dd28e0b3a44114459d8c26306c535442599421092291c2dd0a4510965338d951c3e29fc6b387dd1306316c02c842515161fa42ce9055102e1e043828c371aef15747cc4c378b2a0224539c4a90e011c167468a6a8b3b109454587e91c3e29fc6b387dd1306316c4c28ca30152029c30787f90ea216746e888168b3b109454587e91c3e29fc3828d670fba260c4c28ca30c1e1fe43a88a7300b2193c2ce8a770c4629ac5ef9052884b1dc470f8a7f1ace1f744c2832b18ce021c04280890dca1b9c23281d1186e0c3c6bb8a6b084a032c2c38dbc986f299c65f8ddc902707ec3834425884a29ca382ce1f14fe1c14535905110261c14535854d010e021404489851b8e319c651864f20aa397453b860f1c4e189c2b98a8b08ca1fa461b48138e0a29ac70f8a7f102641466b38fcc902715340438085011226144c18c67194601642d0849f20aa204c72e8a770c1e389c3138573151637ee2328c37986e1fe2382c0a9014e1c143078a730c4618b453b8a8b0c9e1fa482889851b8e328c3c08e050ff11c165338e1f14fe41546fd85a10b4a1f4c24590511306371c5e387810e3e294c68a870514b607ec6b38338a0a3387c8288a7e9bf7299c70f8a7f0152029c0528925070e244c65189a9131a1c6453d888515061fbc40b881b0f020f8c3e087510ee22a2c3ee87fb14c60d3c6fd505581520294325864f0d5e29da829c54d1c3e29fc05480a50b3e192c3278a770d5e183c2b98c67130a41463ee8d679ace293a827c219048d1da63b4847d0e8e14d4231504d86ce0c7a825c2d30f7d166e3e9859a9fcb0d247f28346a09309b43a6504386420c740b49042a08f0f141e3806ea08b0bac190831d0dce1ba40b4850b20870a5c0374be18e7e0a545f08e72a0830bd417b897aa07f0f0409a816e9f470dd47d189df159d40f62ac85ed0b1140ee286816d00dd40e63ce86650a7140de15687c0a06b40c431e8c131a4240ce1e58806a063202440283cd1a4140be10e870287e70ebc1da83f311b22142816c407104d40ae3d88405104940a652d801b003200744bd502785a61f1a812c6231ccd3b1617682eb13a60ba4773896988ba1c023aec05f12d21d72721ce430669290e2ad8ec51a9503160628a42928f293c00d801d0032251a7e5c2d91f95408e3eb83450692065408540bf817e03a2810cd4f066a0cdc10280f7154d353e5af8d4f1615407e19080bf17693ff60ef8ffc939b11144e64c1b810e0214044855b1cb9004e0098c1a996f004c65b41538026054a093c013024d1dae009876a9273004c49c441b8026106a3bec0130ef92e860098ba099db004c6764099802602627b4c0131ed13bae0098eea9e03004c780408d80260232774c0131dd1269600989a48117004c045404580260112047c013011d011e00980469dc7004c7714049802601224e9c01313a51dbe009876e9913004c6444cd580263352609c013182539ce0098e729d77004c75d4bb580262ed26a4c0131a9134860098d209957004c6554d098026342269cc0131a7131d60098c749a17004c6854bdd80262f7260ac013182901be009806e97af004c5eb476d80261db26e7ce5d015202946e7501d81ca164280dc16d02c20e8a80cc50b09090e561448394a02f004c0218cab12f9405631b8804a0270a1c13741af82c610f20b3c167035d40460dd820e926b193c34a446b88e611ac49a500f835a1aca806c7930e09076e2d1851d0b4107560ed81d51795402e1b683f7181940260098047008a0b5c16c82db12f62eec495500783ae0b74185500586da0d2a801c0f70239311e6238c1ca0031ea47d24fff8f4a20927fec92f076a325a7fdc18f02153fe63da86b29fef12ac2df4ff58cae20ca7f9c7831c69) (ReplayFast.packedGroup 6 0x80a265c4cb0ed1306e1a98dc890e302744384bed93e23de2547c3811e112a2e3f88e6a950f1fb46bd45198ee635c2226c44d0a312a0e3f6905a94ff1e7c8174a7b8fe2334253bc7f11cd926661b68fae888f111c4cc41bf84f606fa501c2b3140529be2968e12872b07341ca4a6b838a404a30fc0c10c3d299e021801b003200744a24a638086395a52fc0c11ff5296e0218019003a006c4e94a57808633f2529c01b1ed1293e5aa8b9f093e2d924b3c881124125361e188089097340c6f5484385c23a0a400c3e91e0517ce3098bea8b3b007c0f48bb4884b0bd43ec43418ab21f62021c0431b2503962d387de819f0bbc2068344815316946188cea8147007c07240439ada29ec3a88771008502261738bb51936007c7f2404380862a2a043c021027d02162ec884280c7184c7e281bc8087021454380a914ee033c5358a6300c6184c0218a8f20d6297c3f687f9133633bc0518d51149d010e0548085150e033c0218a6f0be61092042ca631856018a021c043010e02140448df6814702a44018a7680c7018c53180a30112021c042830f189e296c1a98a4e814702240438085061e2a1c1b08a4e80c7028c543834114be16740448087010a0c3c0678a6b015229dc30987f51242246c424899b037a298c547880100c6296c5298d6905b20ea46198a4e9003033c53580a914ee184c6b981bd151d16760448087010a0c3c02180cf14d602a453b8613149e380c6b043418112021c042830f019e29ac0548a770c261fb41d782db0ffe266c45a8bed0611028e0448087010a0c3c0678a6b015229dc2ec80a314be029e3f68fb28147033c53580a914ee176430980a7015229dc02180cf14d6184c043808501121fa43f58803151e2a0c72e89851946200453183a907fa0e7c1368e1f0fb1010e0218a87149e033c53580a914ee176430980a314ae0ba41738a5f14b61fb41ad80a79ad61f72051c0cf14d602a453b85d90c260d8406b87dd123a26143e58e1a80cb1fb41d78fd080870b5c0678a6b015229dc3098087010a022402182f705da0bcc52f830f14b61fb41d787ff133622d4527806181ae0d4c1844043808630ac531404380c202a453b80cf14d6184c6b68a7b010e0214044830f1bca293c2ed80d70dd211947c380611bca35b453d8a53149e033c5358089010e021418786e905ae30cc1d78a5f05ea0bbc021822908ae299c383884a80c3033c53580a914ee184c03280610fea192405380a3010e021404489671ade0c3c021834114c60de412681d10ff2266c45a8a4f05ae035c6f5830d06a60ebc52d82ef14bd018e4b3837900c50d060448087010a259c18787d7015229dc30987e90fd61fb45478a831cba297c26e82ef0c0a296c325867114de2f9c52740cf9ada29ec2ce8a87019e350c53f8341183616442c68087014e028c3ec894d1ade08bc6c6824a9adf35b453d80a7014607940e582469a8716745438a7f12ce0184072855f1c01259e6b68a7b014e028c6be48858ca620ca2cece0f068329fc6b68a7b0b3a0d04010847f0aba2ebc4428967150d31462fc858892cf018471b901c910b033c81e8dd886831674044834109521e6c380434194fe314402189670b2a0d046a18885150d350e7008e52910b29fc2ce89b9043e296c4b38a67015229dc2f18ded1ada29ec4428a830fd6419c7148a5698a335b453d80a70146079482749678112157c2ac8e108b3b2a3c4b3854b0b3a15646df4967951e1fa40548a7714fe021c04280890fb2367c18789670042008c6288a5f05f2416c6e5899b150e293c67788f698a335b453d8a8f0fb20224043808514fe367c187896708fe00840548a7714ce0bbc52d8d43133631446778dfd150e178c6b74d4380c206f4307901c98a300843f480a914ee299c4cd899519de316c40b878114c61c042528a6f1bb2172c6a18a8692cf31446f88a5b12ce297c17b8d8e92cf1fa40548a77010e0214044905b07d2265462d8e5d19d6206c1a089669b3f35b453d8d9f08fe2eba6bec1ef1af9416e1d787fa9bb335b453d8089019e37642c8847f1c23010c2548bb29bb335b453d80611bb216145d780e49bb3018463280e49b7f02a453b8a6f0c9e299c2e587e90ff2266c4cf8387128638442cf4c2785ee1f6253fca5314fe37645434a7f94fe416c52d4a7f94a641cc53f8d6d14f6309c547888515061fac1938dfd20ea07ec38187070f02122c40b89a9070e1f7c2e085ed1b7e293a83aca5320e629fc6138a8f064e37f4043808920ea1e0438087030452008c6ff84a89bfb033c0548a770c96193c5378e531bfa306283aca5320e629fc6b68a7b184e2a3c4428a830fd6205c4d48de7070e1f7c2e085ed149e29bc1ab906f1df941ce38b8a66a0e3072c114506f8b36374a650c1cb045d31361368748814b15846264063814e0294031806119421102836c21706891676054859d14ed41ae1de8d68a0d30ff441250679f66265c52f83a91ad2298a832c2d90671418e01184a89b7f3bf45374d6d9b7e35b4543506185ea0e7a4dbc2d9136d417e01080e4a0bb37e440c50598c2606f274dc64f0a9a184c2cf8e9b0379415e27b84f10d3523e617388f89cf30bbc712449f8b86127a717c9a9070e3c5a70fc5690ace010a709c45d0955380605e87d8929b15f423f8e2e905f07a43734111803e04fa054ce01105e))) (q (ReplayFast.packedGroup 6 0x315e16d8c56a22f2d443608b4ea0eb41d45605115a156444e1b3831ca2232c2c2a68b08a1fb43f45a6510f8fd21fbc5cb4115822a2e52886cb8917221c44565510b973e2d943278b7ea1ff43fc5ae510996f2193c5af4e459c8a2e143608b82a20b44145b351078fd21fac5cc5105970217cc5ab510396c6193c5be5101842e073a87fc64f16ed43f63098b769e9b3d345ad8b470bb62a7a87dc2d9066943e63fc90f7963e43d63098b24a1e7140c2414d83840a360a878c06f09aa3ba2877c2e90e921d8c75d8e1fa08e387a876c195031e0e9a786c2b9083d3096035806d07bd0f9e2b38c2487cb0f941f38bbc9a733c3469c50c980364322163c2c707fe10fa1ecc3d90ef2201a7ebc2e91fad41be49288bf20dd43ae2ad8a431246182a874c3bb0645439e6e68b589bef078c6fb50e58f4a20aa871c7d905d60bb402450e183ca2e8a86fc465175d0c960f58324a02f0bcc1789016a1bb064c17783a71d820a2413850db85e2022a86cc7a310493f4606b8fd0a1af129402450d58bc2177454d50cba18e432a869cd510e0d430e253840107fe430a868c4a50e15433e1fb83a0a19b087c1b68d6920a1432e0cc8537057a432600c801d12dd431e29b8199057a006a862c40114ae0b9c1b383ff02a60d22861c01b109943063d487a702a542fe3e287bd05220b5285ec89710a942ee3cd8828a1730b9c1b48e6e909b129425380190091009600e80190036009204cc227013216fa027c84d009d268603784810b11220644089a0a16f149c25450b585aa3942859c40d10553c263318f0887770bb4175896e83bf2f9c6f58c1b0c26185430881df077542c62a68e3c9d6b1e2475a50af880e2092856c5e11abd42ae1e883cf00dd42a6729903d02d2142c03750a5a14a181a853c55b1a964296302813509aa01ba851c74f1322280a850c5ed18d1427e54c835b15d942763f98b0ca137408c10b8046a13320244028777196d2eae3818bab0e0d425e240909383d21baa134c26900353bc63d888248aff15fc1ec83db1de115fe3eb8323212615fc093880ca12b15642ad8b58a1271f5c0718322a1230f041df806ea11f0f341e5806ea11b202440283cd024d3bc603781271de12f6e5ed8334a1170dfc18e508987ee0d12843c81919c63532842c14100de06441e58261073d40ee81d8ac30e2a2e0a81dc70d0e362b12021c043207540d60219034a063010c818504580864112009c043002532de0218cb6824f010c09349f7808627da3b5c0430ed524e602189388837010c20d477d80861df2676c04319d9026602180989dd7010c7754f0180863c02774c0431dd1006e021801a8033010c00c401d80860072644c043191133560218cd49af3010c6bc4e73808639ca75dc0431d7538fe0218e3e9a67010c6994d4980863522690c0431a4132ae0218caa9a13010c6844d39808634e269bc0431a6d31d60218c749a17010c6854bdd80862f72608c043182130560218c1480a3010c028439380860e4a037c04300dd2f5e0218bd68edb010c3b6508385060ee27dfc54d1f7e3f32840c54f0aa2082a83fc7610e9541f6021862f0c5601ba83dc29303ed1c86021801d0e41392e02186750cee392a83cc50b0a1a1642821c04303de32fc374850b208541de2da8ee0a0eb2bdc1028b78a08f010c82350738c2637ba43ac043003a21d26b4c04306921c1c6b48702a0d714c42b0860d014a1814833c1611af9416e05c81089d830664760504f890a164281cc0430c6a18e4037501d8b96355a809c62b0c153fee5ba8fc58fd22dca7d9c74d0e8e0adc1374faf821a066a7c3c71515693de6021801b003200744954f6980861e547744ba180862e82277c9a91282193c3f489190c263ac47fa878d0d2a398c3fe81bd177a13bc1418bce9e4714b422e84de89b3008c26c82709e13010c26a806f0c5204bc3034eef820a0d32736c1e51ddd39ae010810a9caf1ec44154d7d831e35f271bc4a70a8a40e2714c1630359387e09a83a49c371e0c5714e1786b62b3a709c41508260c3a6e7c407080a0c3a609c0430f7e1ef41688547182631d440741038206022a4c0c195019111ce309864f1302170c2a687e91352269c4d6891b070e328c4a18dcd1b6e167c0de87fd126a11cc0aa84970eb6373a448c525112138464d38bc29c1f0fa41708e169c070fa4170833c9beb1fa46fa4e01800a2b4269dc21b1a751a7634e86969bfb153456c867115b537de10c82489be717bc2db4df18fd637cc6f74ded8b863a6a6f2c53314ad3766149839e97c3010c26e84d5026a04f40378be10119372e26d84dd095137261708d929b7f2b441708ace9b7713fc2704d9f8a9a364e76e87f8944f289c5594d8f8c1a18140b0813e9b1b01a43244d7d818204fa0a9c0430032054a08dc11b16d135ee28486489ae7086c1a24d7182d20f826b7c371074e07241154bf98a9a170c71e87d5092e12544628bf89adb1eac4114d6b8f5a20924edc9db17e125e6021801b003a00644bc4d69832a0e4a6a8c2bb14a5350e08385b894a7010c529449b8f9e126a004c2fb0011334617d8cd098370b6460d4a1385e6284a681c04302ba01ba14ec7e905390fce1db83f2801308c40044bfb8bc22fea0eac02d03a911ae016846a99fb01046dd469d8b921a7236cc7ed0db1334640880048ed31fbc7914203807e) (q (ReplayFast.packedGroup 6 0x203a93dc18724f3056c0d6527790c6235a93ac9c70e79491e17783f7248d435686a8a9d0bd22cca939d0c5068d49c658385dd161149be589878316291a4693781f117ba1a42937c2930ece07a465b84d51f6549b6049866308c149ae3b8862710093e1e7c38b129a0b496483e8d04a4d32b541aa8aeea4cf2b5c1aa8af0a49b156c071924ca4cb23444d4838910323fbe1278feea4c70ebc16d838888cf0d7c23352618cb2207a92fcab506b22baa92ed091219d496e85286090fae1d0c1d250cf85de433a92cd07d1a9548ee5998613167144e691d9138a4af19d45fe52559686124c5b25253803a0e6426b860ca4a31e843e1524f87962f728bec40b0812006a1c8cc5b072244247f9917c9bbb0bdc6ee48a191422062926d07d0b21492e2b386070c0a04d4268806ea49304f45ec89cf0742183483e917302da13fc3245247849e0e7a919c989246607ca390c0190e4149163eb83a6a0830bbc82052438f323e9274ad1211d2945ce31291729bb337640f9524194de16fa7fbc01d02a63fda91fc4db0f2e1d1a91ec863074d485e1fc9216a477135c047520d89ae00726c6c06d1b193d7e90685d91ebd48e666e83a5056a09c291bcf8500dd48d614983e0a4670a4c1d152318ace007409d860ca45f3b0c598522d8c521a9c7c6cf8d00dd48ae82382e91ae948a6354843ca44f2aec1028af08a73151429c5207a2ba0ba41439206a44b0b448488298a4470a243a65221a1220e8a90fc66f0ce6007290ec65f0cc6007290dcb4315961c745c4521995ee184c57851eba3d62dea90bc2cb087948562e285c91535484e3c18b2aa4231aec5cb520f85a60db421b520d9666178c5a5520b887a0b2c00e520995ae077455d5207a08e0e7a902c21b057d480e2a68d56a4030d6455b4fe78ace22a47f391a5003947fe57e8b6118362aa28fec39d0e9935666ac874c9d0b0bd474251fb82d203228f8c2f523e147e62a68768a3ef181430384fd026a01ba4bdc045008e0d3c1aa834b12f547d609d83a6a2570bd48958223003547ce5c98acd0e2e2d128f8c26d074d47be59391ed8ea62caa8f5c61316a147a609d91e78cc61822895d12b0035479659e85d116bd47368e6810a97ab02545ea51e385260c7a113c227068947862ad918921d6248c049911aa3bf46a45a751b1a3622d928d4d1a91721477652587fca3b7292c8ecc7fd23af458c5825017a02e1f628eac0f70d11461e8c388730baa2cd27f5cb9716c22dec7f58b50a3a7294c0a9834a844315a411051d181820112640c5611901473e58c8b0f0c262c228e6c1972399440e8818b9ca39b063c304484f909e2d5a8e4c663239218228e5c6a3087947260c386b29fcf136c7f351c7808a011c80251c5961e193c58551c385ce0da418e4e3182be38c28e0c17d025146fe5af8dd3154d46f65b08dd3155108863eb834d14a6088402351679cee2d8c5a985c9155539de8b38e76a3770e341c582a104b546e63a282630c1204bc03751918fda46428dbcb0b236221027b1c83d1ec530fe61f89c89d93057c76451b595de355c57d42218fae08841a641af82d206ba8d9cf3314e946c65ad8613168d46be1708afea35b296c77689d2a35703e467e40b9817201128d4c61316f1469e1b98320a34b1d1c15b874ca3470d541b08a94a3432c445e18af8a33f0064533801b0e1a24ea8cecb6516aa2b9c65d8aac827304e404550db85e6436a8cdcb8923331c345c8519783d60c728cac5311245464e1448322a3230ebc1c6426984d21d228c7c12f0272463c0374da996622c8459291231b51462630291890c15463e7c4808a9b7f39546df518d868e0d14022822102a5462e1f48af0a313064c88d5187953e174454d518596320fa458051839a3612142848604827f006409f51659b0a10f25dbcb271bde2caa29cc65f0a710e6e22c85670e9a44845db839b0c1a06648b2518195f20d5456f517f84ca1d328becb610c9e2dea8afc19922bd45ee3ec82f705ea3b8a2dec61f0b794576174915ca2f300147bc51778bfa20843a35175962e210457251738c5201ba8b8cb550a9a2d928b7cacf1c362f0a8b6c16b02da0c8a210c093084145ae1b49140a2d32c2c07b8a96a22b0b9c88a51678bc2171c54f51658a6e00728b1c3af15a54586855831e88430254210515f81260644491860ca2bb411c191515b8322022c2b48606a2b32be41ad8aa4a2872f648a186049b8f15a46e35157968a1c4c5c94647a1560bb432351558c3e16fa8a9c4fd08b2120a6a7caf31a9e2af28a8d0ab0645270658b8ae505b60e2a365c6cb1381453e5838b13229b1c5c55a514b800a2c6a620cc4113a145265958ff31651451e04a8416a28b1e0c40f514392461164047514185ce0c8270dce1b15c144fe5cb8b0115ce2d945c88aad0f0626dc6f4881ea27b2c0c1aa8ae8a03b115c254439198b6016440d87cb07221fbc59f8b8d203a2d8289dcba7165944e633a8605226f159c2b4808ea26b44d43f887ef162944d658d87f31731446e05d911a9dcb3b9458c87f3172d44ce2b38569011944c65c58b450e1e2e4a897c5ab095144b65a18713172144ae13381cea253103c208801aa24f2d345a791258e222aea88fd107223d448e52587f11631448615e82b50e91447e8878b9ea23b06640c88608a237057409f427380d209ca88cc0051631) (ReplayFast.packedGroup 6 0x211c7228ee51b922c645aa92e516ca2c042a682e10faa23147474dc9983e209c92b88230f464d543f0834f07c6211c96c836b06ee3914772930116262d3c5c191df171a2d7c57d87530a9a3722980ce451dca4b8c4cd89951bce2c84980854d11be4d649afc2e115d94b6660f882724ae208c3d193550f02211c7228ee525b24b8a9aac5611fee06440ca92410c194b66992899b1b7e105c96c89070322130c2a5860ca5b3266c4ce890712ca408c2a68b5d17fe2d82811cb4d17fe2d4260fd35f16522c949af8b2f20464d7c96c8b1f0c26307a96cc37726cd34be3878d2ea047408c9af8b24a0474d7c594935f165e408c9af8b1f0c264d52811d35f16524b649b19022a6e70a4c03753638ac2376c9a05023a6be4d8c6ed8bb585ce15a42b39023266e2ed25fcc613163d05761a98bf881cf02ec0ae80e6a6ab2c9c9b99354a6ef1c3c5a14bf385ae1f4c5f9831ea6eb1c3c58e4e479c8e2d329b1d36316094dae598912315a60b6c9b58b2e983f2c1458f834f000a0dc459386b9183d4dce58f8b2f149647644cd937192364db29b7c70f15354db658e8a9901ae005a9b5d1d913364da6483935b8a9a2c8296cd35f1652183c3f092d926874d0c58852d9964a4d6c1a7936706ee2c9c35c8b1f183f2cc48918b2f1d8636fc8ed91631336265445a890718b631142a88ff31d5e20641c4838b15a64b643c68f6f1996307a9b3ccc7164d4d6e1b5837126b54d960028b04a6c72cc458f8b2f164e2bb459089d514c211cc4a9536185c23b729afc7e106ea0de49add35b269d4d7628685050f8d4d6e0029359998e2c4299ad33516714d5e5708adf26ab1c3c56a5353804215a498f860c9f2b057c0b284610c121494359477d8efa4b1465b4dc39b5e189c7ca8c751812141c8e48dc2a6a32d1438e8acca69f00145894f479e8e15ca9a6cb7726971c44560534987b22f7484c534787c626da9a2c0f7096d4d0e3878b06a6831584303860514de4552985d30b15594cfe2ad86230be2162299ec4930a9a4ae610292b88b3b0bac2ce52ed80324bb295cce5b01ee0d5c95c892ca6771c7455e4f4585c23d1299cc91312214cde0e18046a66b1c5c560518d85ce43148c650678ac2419c2dc5125a24a2d32999c0210211462e8c58b08a0cf16dc5379066a6632be41708b10a65f2cfc3c18b44a65b2d443c18b56a6572d0c38b8acaa6532ccc38b8abaa64f0a34149843ca58b1dec9625315a62a20a2992c41514c5419e30290670c194c8e07b835706710a660f68298a643101420387209b3f184c6cf4f97963e3e5c569531f8a62138298ecb6117e22aa28b5c1ef22d54c6e7df8b20a28f024c8a3531982be01ba60fcc1f02514c5e5898713160d4c5631192fca62745cc7848604a0d714d4835531189b62642987c2bd080e3de4533801d0036009400c90290fda25fc49d82e10a9a1ae446f52e5904e0af4972516186e64582986c405080e25e2985cb5516ca277c57353098f46101441453078822022c948c56925214b6e3ba8cd5026a49627b4c7950ebe3da496d87bc82b7181c359813f830e056c09f530583e241f4628530389fe1832980cb09244e3c0c57852ff861e0ebc7bc52638fda498a97ecd4b11ae064488d52fba2421d2453586eaa5eb1fcc97a507f856a41fc2fe89b4a5f33aec91f52f7882a104c92b8720a5771fcc95d52f585c212ca979c35f13654bc65aa85c716c94bbe5a38b5b20e62d92976c01b003a24ea819d03117ba1de481952e7a5ce2cea975d1eb172d4ba66f78b26a5cf2e0c5a6920316b936b609f801d1b594b9620a8978a5c72edc87e91eb163e41cc59252e183561aca96fc98519462c147f1d1631fc54b762ad86072236164296dc8470cea15227b4c06b1ed13f9e26e8fe6a5b33074569524d80d2493296bc67110454b5620386771051264e2b38992a5a71044894801d003225fa7b4c4d51ed14b468c488d6a59f179c2f08b4aa59b2b742f38a92a5972b441b08a96a5930acc0e4822ea58f04f40474f2d8fe23cb2962c6311009426e2b085670ad2426a6c0c3551b014b0e1b683f706954b0605880daa5371d8c94d52bf85ea0e927bfc1991efd4af615a83a0a5770b6c46f4dc38c0a370c30452b9918a0cea95bc62d1a9226d44028d211c7e057c87588d687ab1de41ea880e931f00744c752b5a1220fe421e52b3803e039a121c37303d6090a8e3cb3d167e3a1e3f78e8694270db48368a13238d4ac658782db15b94abe59a864f16714a9e050809d0d3541b6178906ca50742449415285a54e4a12956c3e325570b4c1b990ab08714aa630b875903794a9e3ad83b11d2d4a963fc8a83239d4a8e4978850a54348fc134c01b0f3209a294fc4dd13214a7609a917324b60594359529b89aa4122924c4d502d601ba4bac97f0c2625d24c0c2f72492260400c529989ba48fc9219230a52f04d43064e1f85d2387c037527f8a8e49fa94ac13b139e4962949c561027a0bdc9248cb3074e19cc13580189e030bd4780529185ee49226dac05f179e24345de85411b69429e83e90a6a51f0ba48239282a51b006443a528b996e2032944c6f70b3d4a1e4198f3f10354a165438f3e921324242a0528387420e7c09a9280823b03b408e528184ca01ba93fc76309aa18942874d63876e358a2ccc61d1f721ff228ec51d0b32113c24c527d8786)))) (q (q (ReplayFast.packedGroup 6 0x4f44c04da9902236a224dc04109354216034929c828742140a14009902200220d0c497034146361b3918ca4730ba491c522d8c4a48b286ec09121b92f863a18be09f470dbc7d1522580da4892903c06d240d47862c391e0a2b706648ad42218ace0882870c02321c1480e0118f5480cb0b6c03251918b8a480a8c3c66d2059090e1668242a25f0b6c8c84c578fda315a854c29721510b1e1b682c6a027156c809452386be148a891c7db230d3f1e299912e89b3025426c44e789ce3f1a718c3971c61432e40891228b63208486540c58b620312021c29700853b7616d86130fda3b7442041a38a9a358434a869b0ca2068a9c8c17302514e3e3868b26a71b193c743523f8ebe48fa9c5c0af23754e2676e91d8a6374c6c59653878ece32ee3728cbb0dcd1a463b386910dcd4d4656e8a93159e03dc24f51bfa37e2bea20dd3511715013e027841b270b26d47cac6272709106e0278d0b2692106c3138daf100a30047ca8d208837013c6f1856108364e16318863317ba3484403828f27071f1c76b8548a58b4b143b88938a7032be49bfcab30e3a2bba9bacb29096f4dd4593404f809e30843f084b7009e4d541bc8375269d4df638b8b42a69f4d3c0029300a6cf37a434444b7896e4d9c3f0836b26534ca45945367896e3ecc02787df0b824d54986cb2f261a2c7a9aac823104e495c3d19354a68b2cc47008cd116122c3c98685db15314cb6589937722994ca60289377261d4c365948b2516623b9430991db133626744ca899f1236259462d8943193e11a44e58b2b0caa1b043c18ad3160a316c71a92bb07d6298450e854f177a23fc6d0825784ae35fa972c5010dc9453e9948b4ea27f07bc8e14da38aaa368a822c1e92089013e8a78c2b009d391e28486e4809f453c627804e9c2b477c5538dcf908234644ef404fa29e12dc6df8e150d0e013c58c89fd15122d545b28ae716022ab42e4835301ee4c345cf91850d12276c45f83ab075a319c4ef919d09e618826a7d13f16ad013e6df8dcf1f66013c5a38b0b15e62b645b38a9f07d20ebc06b8353061222c45e38c831a9d013e6e78dbf1c8e4b9452e8b13161228648888ad115d62c5454b8e830b92035c1a980f710f622fc492811f01e6115483285a303b621741028493009d4b966e78e471b7e44fc9728ae115f62a9c1d783e913b54b966e78e47227e15345258dbf25ca2b3c5718a931d06172407b89250b46124c56a52e58a9a0ebc9728a9515fa1b043ea88491866320c55952e5875e0fa44ed8a9b19064d9a4edc0d706a6276a8c5c7831d06269c71a513f949636fc5a789dd14d2289456b8af123162d449968a9d075e26dc1a988bf1bce0cac4678e83135200cc60e92630aa6207c0db82550cae19645df4e479496391c58d4dcf9b7e3ed481693090fc2495c00d801925fe00741a78dcf205200944a3897f268a252a70ad2e516ca2d545bf85c316022b9c8a784b7261a2e7c8859123230a44fc3af86e508ca2ab48ce8e15136d44fe8c2913ea61b209c92b930ca6f74df45ab52e59b7e453c25b86cd25ca292c7d9937b162627c451c8b4f23be2de45af8ae117262bec3278f3112a54df65a58ad715e2462c54e89531bd226da9bdd14f1b7e4b949bd8b0f1616444458d8b150c9e1da29bdd14f1b7e4b949bccc8300094b9641393090fc2495c203834f25fe00746e78025003600644a38975006a25fa8a7d14f165d3ece7d988e8a29f12dc6f1914f25c94d8e24a8cf0a29f4d8c660805126ee453c99eccc100a24ddc8f98ec316522c7c5908aed15322c7499e8ab6a6ef07bc1bb936ba08a093412482c9045d4d9e38b8a909c8f2e4c5cc86c11c8d4d8e7da882319820af41168416a4f31acc93c8608a5cb4b94643935996524c3e58e8717156d4c068a68b0691d31d7c37286e722a623a2972cb211b7e1f841a78b05163e2a6458e8aed15a6458c9a24fb38ebe1b94373915303da07947d952d9a2a61b922fac5f50fc903f6249854d116a0e1c483830d2406168c36186c501a2060c07e4de38bea1f7a663c1e9174532ee8a991a514d61d3260fc5c30c262c845768b310a9a389c4a94bc99e9a2c7c5928a4b0c26307c9b5875f0f9e1b942328bc8983f184c9b586c116552f266f191d884e71f640e386e6845b209c3f088230f46211c6dc822d17921f5c2b48567011607a460a8273039d2f268af83138fb20c4c37444b7896e2e449bb8b8890eb0b841d78353179112de43a87e1069e307c65d836f06ea0de46108dbf19922c4457c8b5d15be2a9459d80f7075e12da65dc87518422c9c3f08cbb06e2332265dc7e1183e331c588911119762baa7a0cab50e3a2c1a65dcb0b16262a5c58385c908e2124c38b8e5b156a24941bb8c6719762b42663cb29198e2c9a697cb3b154a124c7a08bf0998f1f7c43a87e1183e1a1c69787ed26de1ae41a792d91c8e3b0c66352d9869e3ed41f18cc7a57236fc1bb8cc6a573153435c84b3117e2fc43878aeea0f70b4c125824d038641ec0fb8441052a3a927a2c49325713a3e169824b049a070c11782bb05721f14355843e9c8f213c5a28b67155e2c0c2498f449b930d4c54c4c1f9c8e2d3a43acc1f1046209c92b87a30fc20d3c9aa8dc918fe0dd41bc930d080e373c9878019003a3de400d88b110ea26cc49d4dc9983e209c92b88230f464d543f0834f07c6) (q (ReplayFast.packedGroup 6 0x1e643df4d4f96c62e3c3308b9d0c9615347968c71924a46445a040fd82ba2c5c5c78b6316a62e9463880fd174131c60ae8b1716a64e4c5d0cb2d02bb068c17d815d1c2a2e8458986b90d8231c25d0c6610c9642c45d08d4f17220ebc5af8b4f0c962a9c60d8c4f15f5353e5d087d105f61ae43608d4f05f645346278fb31d3d453602882fb17122d7459d8aa5075e4644492832b186641ec56150b196520bec35c86c1164e3ecc5954fed8d722c9a70ac1a302ba198470a8b291fda342c5c84fed969e2d7c2a68b1317261fc416d88df11620ebc55380d71a2e0c2270ac1a302ba198432f86630c96385458d8b051fda34249a14fed96123de458582fb21962c1c24985c521620b5c6df836f07fe0d1410d914c9c2b068c0ae86610c963fb46858627100a0b6c9628761226a2c7c70a8b350e1e2d7270ac54d1c293fb616d81a302ba198432582fb1fda353c8bb8b65173e15343f88911122646445a14f178a9a48544888e3d1226124c78b8a9b189e03dc57751778cc2192c3f683af05f63fb46a782db22ee46dc16d8b67153e313c5798a7b18a601828dbc54d242a24442598e3d1226269c24992e7168a3ecc8e351778d9a0bec8bb8b3500a241ec99d51778fda0b6c2a6870f11be12cc4ca89a71082358c497861b168a29944ec8a21250d353e5aa8b4722ee2d346278fb31a9d45de3668051229e41ee1bc907b19f53fb658f8b210a9a0b6c59787ed1c2b2444489919116392f2616487be82bb068c0ae8bc91c2a2e845944e1597922d7c5a78b131c2a2e425e4c2fb0d721b045e48c7196223ecc58a4bc998e22f2417d8ced99da001274fcb97075e47fa676c37905a63b6434281991d3d2f265828c710d722f2496293851c892f2617d8b2717922cba638c6c10cea19dc6388fed22ee33b45d0cd09174239128bbcb151ad63de27f6cb611ad60092676cced0d823fb420288250f5a2e5c9758dcf15513fb600c801d003625e44ba8dcf128d33b688b8d6b12fd31c663886770cea192c7f68b050d821ae467651638f8a25de4bb87be9fdb4b147228795136a1d848bb882499db298c59790d908260bec8b191ff0dba2c9a638c6770cea1ae488b8b4d12fe1b7667690d882bb068c325815d14722de45a789f116be2c4c2e1854d05b62ca436e8b930fe23cb44838911127e269c4cd8c710c2a342c8d484c517211b7633a867714ce4bdc594415d8346057436e4d6b880a35aa0aecd0b0c9605745858b1922222c2458791cf236e2c6c5258a970b8635845f3891715d6316c02c88df06de33ac78b82d71fd946de33a867725ee3de20aec2fb1a16192c8e99305189e05745b38b6515e646dc43f8a7a82bb05745518b7f15ee0ebc60d415d85b64dec4fe8a89148a2e7c556918516021fc40ae537b8a9a3b729b4caaf1ba62c0a982cb4726f64bee6438004a3a7192c33a867725ee00944a3897f25f640a41b7840323a54bee60d83af1a1625e297bc40521b125fe00c801d12fd499600c801d0036252a7b6c711156525fe00d897e8dbb1b745824ced8ebe448236ec1a3163e1b743258ced1ed93fd6577870f15f13db616d82fb165e00146439385226a2cc47509369135133b60d186dd163e19dc33a864b1e9a2cbc5908a63153215343d190d9082641fc5768d91165527de14787c28dbb2c1458f86dd164123963a887be8dbb153476e8b2487cb154c24a8e3c8347013c5c781a3260a0f9435c8b870d822e544728b9d0ebe2c5c4fb8b9b075e1f2416d8b5314822a144fc8b6305f61b7445888b518b6266c9328ff522ea358c1f183e900121a4c30d8aff15922f3c1b682d304ea10e4691843f02ca01ba36ec6b9170e1b045ca88e5173a1d7c58b89f717360ebc16d8b6316a61b7466c8aaa8dbb245c48d8c45133633b21f2d3050346013c36e8b8713fe013c5cd804f16a62c5c16d8b630a9a1fb43ea88d511be22c44ca89070dba2e1c5c783e50ebe23946768b9c99b3035c6358cd9061933b64d48b17075e1fb416d8a41150a27e417d87fb22ea358c7fa92650c363cfc34983ed050209ec61d8f6c87cb013c5a98b1705b62d8c2a687ed120e26a446f8995171e290454289f9172a0f945ce83af0fda1fec6b18ff31fea1d5c3aa8f3e87cb013c5a98b1705b62d8c2a687ed11be22c41d783e515fe018455546dda60a068c0278b1719da1b726e1c965120933b66e18cec8dbb0b6c5cd87ed075e2d4c5b1854d11be22c448b8aab01ae31ac36e830c91cb1d7c3ca88290e8e454c97d43e5a5ee209a0d1c04f16a62c5c5c78b63174a4e5498280fd9a161ae45c386c1172a1d7c5be8a41150a27e45cd8613075e1b1436186b90f920b6c2a687fd1b9e266c4ca899f12360e1c62289430be618547888465105a20d441886ed1116239444381d1034613b424d84770b4603f429e80b307ca315a9cac04f16a62c5c9c993048c2b036430a8574a7272df45b1854d1dba342c5cd5305809e2cb207ec5c501f913be2e184ee90a71e244294143803e050a4edc2d913b52ed62b08bb4a5af1a1c66850dd83324372854c04321513bbe1798eee9a731e9496b8fff1a1e208c33d930487b30f644f3909893ff27fc69c530594ae1c2c52d82b50e9e44842808f22898b3ccc262472f8a421cba6dacf331b69077e1a981de89df327c27752658fe249928cfc01d233d4a762ad93049303) (ReplayFast.packedGroup 6 0x307c97b8fcb24ae209c796864b177625e44c789470c262f9a2cdc1a3189e342471791ab1b062d3c5a58ad716a22aec5ab8af1244e0b649c683510c9e26a43b48de712ae166c6784d83989e15346c18b7915ba2dec5bf8ac120ea2bdc16c8e8306a222fc83280f71545360e2a6911f189e1b342e191270c26360c4f88a3914fa2b845c98b8d22122bec16c8f31123239843c3878910a621844cd891b120e3e2c7888ebc9b07313c893911f22ee170c6278d8315d22b8c549864f01ee16c26c1c2d90c26170c2a68bb51c4e22fc49291b70c9e2b3455783511b0546de8de938d26d146ae64181a2a2ef184c6278afd16061e0c48c89a912363e8c3f051278a9a447c5c88ae722162e5c58082d90d8224444898fd5155938be91f875f11d20b4c7b087c68b6338bc74344738c964da20d1cb21034645dc893917703461f6c07e84731cca495c7968a6725da1c449464473a2ee068c23993490b622ca4886911f269a2c9c30991ed0ff2265462d89e3271a2caa8bbcdb908e543be22386e08b631f6c07e84730b623e46174826d1f2243bc3cb801b02760e9494d9046a013205c3f48b2e8b6311cc3ed80fd05d216c42b487d88b631f6c07e847305d216c27c8c79904d643ba2d8d0530b6202340458a6283471f6c07e90b1034513f633b930687371d447c841a38fb603f423981a307360ba48a684fd004607a460a806b22da0f1c09a8e1f19ba099c20f809309c2447227ed14d09fa40228a6c069225307c460a5009a08e01bc09a923889fb1dcc27e496f9b8e25ba7f2d33516f11df638b8aee89fb1b9427e900887371f6c07e836b208a0dac1748cfd1c5a11447f285670089068e3ed80fd08e61df417481a3247e25243af92430dce07a40f89129251e411c037839b083e3b04045856901ba2602894c4d5201311f42848dc712f933f61bb904288e72c8459484730fb603f48048781258a33f48948b811cca208c92b8677131d44a63c0878316f61d7c91f86e724861d1c3a4898f050e04ec63890f10ad20bdc64a8ec1032e47ea67ec7db01fa11cc80492c5163e2cbc56990b114c227542e187810a9a2cc4327878d0fd21e0c595875f247e252492187470e922ed45318465124a05c463885f30b3e02ac48b86f719fa0b7446f5041a4ae25e25ddca53003a054c81490411775402623987db01fa40244d48b25258a2cbc48c8b312163399492b8e9f1e4f3c9c531507f939e09c2804cb1f08e6246c5698b25258a2cbc30989df15313fb616c8b029f97399492b830f1e5b19dc2088826983f399492b8c1f12fe3c9e33b88269e2f201492788069d3f103c2088a629c0b13749184d9389ba1d3a60fc40f25a511ce3ed80fd20662b4c5978b21183e2cc458f8b270fb603f41c08473164916c626d879720a6303c04744739652170c30987e91b262754530847319d615b40c085b1128135c617b8ec1139e35c40644d6f85de0d1c6b7834c9b2715343f485c30342275450e8a6108e633ac48c82a91b260b026fec81b102e0f8c3c08f009b27193c2a685c30de63f2a60fc7db01fa399492b8c1f0cee298a60fce65104e10441878c1f12f133b626d929725f1326e88f8b571702213c5cf8b031d02184c16c8d92992b024409d86070c1a13fc4c38d8d0c920e940b5898118e21384011827098e31374136808a983f3994413884722521044722801912fe00740129009127625744ba854d0ea61fac6c94bd581f646aa348c04f0cc22ba43f8935704762b5c56c8ae1009e192c6278fb31b7e2b8c3608f16847708ec3488ad094772bac7ea8a968d231a446608b0700a24cb2348d343162508ee569823b009e198499e423b96522b4c5908fed047514a63f687f1173d08ee58f804f0cc2192c6608b310a9a2fcc57640fd81fa08ec5a98b63171e2c5c5728b7d174a15345ea8b9d22061fc429486b90d822e1c5ca86911736184c5da8e27124a4a2440b452984762f545ce8b63162e2e9407e8ae51476440c5be8d0b0fe22d4c2a68b8f17362fcc3098aff06ce14a46384bf38fe20b847934bd5947608ec5d04bb58c26319c6518dfb0be52e865d092571c964c8486c4ba1904e495c9904a3b84762cb2472c1ef26d5107653586e6847703f420e823a8dbb2c0c5668aaf26d208141ab80f714751076615804f15a233b433a867725ee0c3a11dcb29160a08ec07e86b9009e1b745ea841d15a64d2458f8b27164223941b582e711f24114821822a91cb1ae459387c9164a307c59746dd809e19d433b86c11fda2cac36e8a6284772c1407e823b163d16c61c3849e8a53319c65184b3192a2fca11dc04f0b6208ec9a48ad284772f5420e864b15a6239465c819702a614a429b8b2f197223e4173836b1642153407687e50b82168464d89250386328c1158d4f04763812472c64b165e3d343f68a991642153457682e12672374a2d8c04f0c9619d433b85b126922b6456e8dfd061e170c86c87a31c2641fc5678ae31b222a4a2d8c04f0cee19d45d0804f165e19d433b8e9f102216c486c8a628b6316c420b82af11ca2ed274fce1302a6294c6114e13882643625dacd4f26b62ed26a7c7ed21ea1fe25dac7ed13364d7c4834ba195ba37f41878ae721b21fb43098e131b7e4e220d1c36b176a376a07ec1a302ba2d4c5c78b1701fa198c32f87211742353c35c86c1170e2e5470ac2cb0ebe))) (q (q (ReplayFast.packedGroup 6 0x4a445fc81ad0c4a18a48b989f509dd2fe62a281ad0c5245cc66a82cf1dad06b6359927b035a181c0b28ea6844304240d18221018a2fe42778bd11ade189431491731c1a27d26b7cbd91ade35d40f481f11b5d099e5ec826704ba36be925808c9adf411c1e38547201d2fe6084822100a2298c1648d23079a18a409a8460879b0b2466a806f179207b46a88246844325243af9153253234d4241854724f1068e0849035012602443ef81a3079a1ecc31486a519aa1ef20d1c9490a0e24c48a98d35223903160848c870346197c3318bd1081238b4062822083470424643903503462fe404a8545217e14c493c862922e633543e38c27851a30525fcc109206a068c6438bf908122f425fcd2911c5a042c1104bd1a4ca299c38b928c8d231a44568476b84ca1dac3a64bb993b62aba540c051049927ee8a989450dca140403748a18fd22282030c2d900c127d60f8922a929745cc85249458dd20a5437249318a0e04ec94891f10115141e04880931c090f3609d91e924da454c97241a382760244177840b1ade0e9c4e79291074245cc92591cd011631c40e4926d11f201ac1f0419f8c4e36bc78b894d079a423c2838c090d6647a40d641098346042433893548213067c641810918564d3a472c0d706190be6932928d0e3a4bb2084c1a3033e239471282f90212192c2b08945184e19bc88684251262487c165916307f21e0415b894b075245941d1494ba23e44c48928816928b068c0cf88e5021219cc3378561084a30ac3ef85ad01d624c490f83f905963d9c7b087c508fa0adc95a8d85244103ae17b813d0032032407590749263252c4988717128924ee4fa8a3d15022f420b3c9ed146a29e45e84109833e38940d18e792682363417c8561184e10942b0853d0fb204241fd83f924a504262b0853d1802059c08492410b7e18342508e31241514f602480450b7d0be671288e51cf2067c0d185610a7a0be44fd8bb9084a24ea5dcc6730cde4a4c1fc8018927724c44a5871d12750be60d185611772109417c4bb98ac22fe217cc1a305f213543b18bb92532012229ec53d03450be60d1856105f24d02712cd0b033d33265738b0105b22b9c5808aad18470d4c6f54c018126024409d808b246209c427f922097f34a4c09e83fb07f232cc7fb48e59906067a17cc649026a183492084dd0089086e164821b0495067e17c819f11ca4ca466448e5833e0be41bb805111ca4dd20cfc2f90346067c02786730cde0dac61185ad0fc90be60d1819f009e19bc3258fb317f24e147ca8561101220146008d2102be182c270802100460be47124bf996622cbc8658b251d42269c6518bf923b53ece7d98c87199333245934fb3833e4b147d99177268a44628bbc3710fca1704986512796523a1c595512590fe35626bac2e91aea04d483ad2bd074927ee26e921f0f3227ea73cce7903453fb63e387bd05620b520cfc19f26b13f2e38b8ad49f472c7455b871d164d3cd63a98ae29d13041c0a94d598ffa3a5c975875321f92ee62b091550c192cce164824a90972cac8398b26896f2ee4370419f965212dc5988b2903464b1473c805126ee2c942ed853d0fc235644d489a7135a246c45a8ca31286212c325819e8bb73a2459985db15353a262eb85e51539067e4ab891b033e2c92425c34f258a4d0430786dd0b822c7c5768b2f15322b4c0de82d901ae1d4442546dd8ac21b726acc1a30a7a3a2236ec5b70b7229bc36e453d8ac225243af915324863564306860b243e34d20cfc53d2426067a29ecb1f0c262cba0cfd1b30d2e1a5458f89d515da2c7454c8b2b15a614f46b0819f0d82035c840857b09621bf2744d2c5223e26fc32592c5034615849a08d8d130e3cd41f192911d121f642df924105ea01243068457026a3db666a86e49e6b3fcc5954cb98d122c12611cc2314ae32e278ec71d15693a2630f81090fb202440ca8e889c5f09c41d14dbb8c1a36ec3034d7385de10246b94d4d83da1bb2629c04b183f035c00a40eb82d203aa51bcacf15fa2bec54a8e8718a637aa4f1c4571ecd1b7630f860c8b370a540fc451d852e0f82244c50b091113be1bd87e0893f11f437241a383462d7c8d58abd0e2e2cd2194ca370ff9077e28e8cf08347077c61581a283bf068c68587db01fa307c2cd81a31a161f6c07e83810652391488f81df169e2de45708b8317262e345c891df0ea606f46cf899b05ae0b6448d8afb093e3e8c1fb8f34893f170c2a6849f1c5e24946338f1c8653166c0d18d0b0e4a3f2c0ef8a3914fa2d3c5bc8ae117062e4c5c891df15f615342e187e905b21b4c45f8925127e269c24f846912323ac467583291d6635320efc59b03461f6c07e81df085644920efc59b0346077c5bb8c832695077e7e5859b0346342c3ed80fd0702077c641907509de193c4f144ef8c261ae464185c30a9a3fb436e87e91eda0b645f388df120e29345048917132a13ba7f6ca5514222ba45679351124a0e1c6338ca309dd1b767f686dca0eb184c56f8af91716193c5f38aa483bf2b9c5c489fd2216077a7e5cc4f0345077e5448b0103be2ab2717c6130b861fa4327849f124a0e1c6338ca3128226a47318cc320b21ff48d98697123233ac841817905520fca0efc2d90a9a3f54492832b03bd166e0d18c2b0b35360e26d91370c15166e0d18d090fb603f42cd8c1f87fa) (ReplayFast.packedGroup 6 0x4ec283808b0ad223e24c0ca3714ae0e4c38148f9809e2334303860d130e13fc26e864919ba05ac17b9075130106b602781ad0ac230f421289d319cd06b68199291009e23e404a879d0fce1c042518527011e0bd47808219044a072474883a7026a06b43e2842f0fc106b61d4848b035a39443a88cd50fb2152c20d911f1e9a2cbc6ac899b12360e1c5fc8b1f18022d6c59c8af71cb62a8a600c6131d3615cc2388b3491f340cc948804f11f2274c17a8d3d003604ec1d08c4f0fc210c47d749d3a0664a4402789d319ba159c60d8d8d18020074165879f22c523e68199291009e339c17a8d3d1806006c3c9813b139e0e841d381c911f201ac0b6846091f30f8447c810d0362066a673d0332522013c4e98cdd0ace306c023845d246218343cf81350e061924156850d1c99306e3028607027628dc22e804893a74a444988c1b0f263aec52d89d3026a44cc6494047a066363402787070e02011c3cf8d510ace09c409d88cd130e0e8a5e0c4a31781337602380490e0d328600e801b0a7931c604a80930ace48343024c6395be0b6457c4c1ba52224c48008c07803a006c02490d32359300e3818223039247d452d4bf9969a2d745c590ff12e128de3838d510e011eee2548bb30f7523a6298852d0e011f9e38185350e0d1eee25480470e0d013e08480bf0cc2013c7908fb524ae3a7a348d32f167902fe0848c21017d12b61458ddc85f31b0439a423ba0ea377417a808c83472c845768a9902bb15347ea40c585ee339a05fc1090fb602fc0ae823b18561a4205fc0c51856031408480bf07f60fdc1fc84ad021201440d182f90a8a197c28e80eb1dae1dd466a917303563fe217cc2f912fd14762a2865f0f8a0b4421691730d650be64a3802524ca299c1879029251a03dc2e480d706a6012c16c8205002902fe08480c5017e12b416581091a464ad40d58cd51d4a1f7a05fc109017e031417c84ad81d234a217cc109189e01440d188e90f66151432f80eb1a463b5c84881af9d323352075c2d122e61acc21a87e0817f031408480bf01d240d462780eb252206bc0868e7b05f215143e287bd05a245cc3bf924b099a12b20d7c0eb12620be42a2851d0f7903ae32f866305f103a6028907a817f04246278051034623a405f8547212203a43df86e705a2262483081f281d3151c848877519aa1eec8b981ab026a06bc0b740bf8f8a1ef4168877319aa45cc84881ab026a05bc359926d01d2416c05f865f01d5068e1bc8e8f19f5031606281a31a5114e63f4881b10fe3a5a256c4ad0a7114768428eba86ef1fa482e41ad85aa0a14147839e8347042402881a30cbe198c53182c9035a0ddc3f3824b0d3e0aec3e241ad8212321c0d1865f0cc6298c1648051018a06b44eb848793ea1f120d6c2c90cc6197c81a87df0d3e1f143e38d51035a091c17a81cf852a07da0d1c10900a2321c81a81a301220b240e7837704960934786821503d64a4404682b5a2e6492a0e7c1a3059202440848051190e031481a81cf07c6275c7868bc91d46091c1258295069e45cc037877f026a429492d854b146d073e0d182c9012202540848051190e031481a87df0fc20d3c0e7813524f6121c75d851d056a35447fc8247052a45ca15ac7c50d4a099c1cf82bf05ae07ec58f82b5223e3914590854d096622fc19c8bb981ee2a62243c2c9012202540288bc90f3235440d6911f048e0b5c0e88e4516422c7c2a688df11623e5a0e7c1cf090e45cc0218c02890f099c9228606839f0b245e487c7056e06b43528c07074506b60488095056e35441d3839f048e04d491a41a39b7204240288c87206a068c20f8a630a8a06b43149173059e3b5c14582950a3a091c650839e83470424049813b0346062c0e787b30fbe0f3435987bd0f8a0a448b943cd8a8e1a9493641cf8212068c1f1813b190e031481a81cf0eca45cc989925b0a960ea43f0834f0799073e08481a30a0e042464380c5206a1f7c3f0834f090e0b3c120823f22e64c4c5ec91e922b61f5c63881ce890f0424283848724fe0f8c09d87bf0f8e1a94303915b2372152c3eb83a5146f0ea41e6c3cd16ae2d9c5818bb915d10f3615a83cd163e2c8451b82d926ad28de3f48b291a5e4ae49b743cd96ca2d5457389db15590ad67fa8afa834704ec0498c87206a4a44498810d0f66066c3ef86a70d56472493685010f79031608480c50346197c33183cd17a213bc51b89d7055e0ad469187bf0eea387a51bca37026a039c66a920700de151c6318d22946f0ba466e83a7208e0aac69145b180463d9a1e6c1090346198c32f80c500a24ddc53182c91a460f3431481350b620ea483a82f70fbe03a4350816e8b63042481a80c50346198c32f805126ee298c110911f0592348c1e681350c52192c60d8bf913ae3c345e4824b048e1d441a781d103ca28dc899860b098616c25fcc109018a068c02893770cc6197c53182210592348c1e6813517f21d446b745b1963e1f446ba82d915262b8456c8ae301ee17242d84d7595e62bec5778afd23221e0c3998963124935be3258c1b206a298c16487df0fc21a7c1a787c5056e35441d3824705ae074451b4c1b96ae2d9c5818ae918362aba51bd11f165e2c7c51b8d6f15b23f4454f4d6f9532306c5694bf985921f1c4fac69f0fbd08863af92428347031408490350346088404a8545083e)) (q (ReplayFast.packedGroup 6 0x3a3e0758e4c9cff1c349764e7b8e1a2e12726ce4d170639be3898b3a9c9b1c3438c8b3c9b8f03ac1168e4d1cde19dc11686751c9a1c8433086710ab610946d78dd708fe371c0464e6f9cde2d0273cc7a30596458a737cb8f1caf1c3c5c34e4d8cee19d40758e651a7138c69c78b289c5f08b46d74e258e1a2e2270fcae1075e2e426bad1e10bf216326b7c6770cea34e65338c0b8e264992075c0eb1a7203ac338855b0f3639fc61e8c0b13011cde3e4873681d703ac7114c11a13e1f72605c0931add17d64cd8cef0bea1f725e0d2770c0d17d69348719230103ae2fa879b0cc219dc33a8a5b01d641f42c5c2c522c503ae33b86750f36296c116866101d6162c2548709055a36bc24290190a061f022c5c55b17f21c048c484570bf2162a2fac6750cee17d4608847f1ae916ae5e0801c895b11fc2128e1f0fb103ae2ad8c0b0b5638943cd882b0822296c07584ad11d21812256ca5b0ab641f4212808f027a1834292852d0e1208a416787c1052e12b2712c5ab064e42cc20682ef0f5e4a545dd4e1f85ee3372605c6750cee1e6c6054e0d972a2e1c3a98b9a9c0b2c9c38d8ab69bf31c6438d8ab89823198433b8675045a25143748d75146e4a740f98ced182240ba6d7c55b18a135d633a8677192908b61168ce78f36339a6b8d2fd104d339e6738823104a19dc4c04c0b9816296a6b7c82b032236ec4b4860c9a5f156c7164d059a0a07b412682910dd934162ad8d0499db19d433b801c979706cc5e54c9b803200740184bd19336328c1c3906f1df908b61168c9b24ae1e5442386770cc22f448b182c914c52f4611688470cc23da469448219a361d3a116d25719da326c1168c87264a2f42116cc9b216233b464d855b1a5e08b46dc8f27082e20840c88c851b7508b664d8ced1a5e34a43f0837b045a2f46413867717a108b620b8821045934be41188250cee105a676cced055f1e8c86c82af22c533b62ad8623267e1984491860499cf19d46864c9b9936495c97b8c83251a499497b884b0e2e299a64dc67720591ea63d4902e992b12a451b4c1b97463d9c0f9806d0905300610f83711ad239ba5fcc8e908ba28da51dcb0b1612444451d41a383462c7a4a5c7a90e9d22ce0238f2d116513f609d84110cee024404984fd0f76159c17486070b36363471748b3808e013c732925710971e6c52d45f58046006c25487b11dd916ae2078e5681d71ebc2518700808f011c07586630ce6378a243c09101160bdc3dd42b39a7a006a023c047009e03ac0cf8a3705661a142d587de8567067c243801b0565121e3cf82cb1a5a3a8c35192b4818b1fa46fc8816808f03ac027819f008e008c17a8d3d003619cc09d819911660e9a023c04f01d6067c81989d3119a011c3c98d9711f2122c8788135018a198c339894b19ba13743a38f4d0ea22cc458f8b2f164a3a6c59040c5930217d452d4047809e274c466903301d6031404886630276252c66e804708ba22a46c6898704e23e3a023c04f01d60314048813b033219cc86e903313a623344a58663033e192c3808707008e1e04114860b0986375c6738c9b2012269c6518963165e408c4258b24818b067c4c0848719ba00640d680c4890f067c010801d17f21e7c158848697f31a1486b8a369297065c0cc8d708f7741fc1d345f58f5209ac3a780c509ba0122159c663243a006466e42b185620ab438141ad85660adc381419f8a6614dc38040eb835a013c0cf879d0a8a23a43e287bd052245cc359860901d649ea211cadf16ba2be44db8aa4879b2d9c5748b03136e2aba15ad2151b99067e0d6804f1296067c00f802305ea34f400d813b1b7615843f087df079a1eec25487071b6207241d283a70846062c1bd86b30c4a411a0cfc04f035a252c4e9853919ba306c15a8625033e424416885f5003a0fec6548e7a833f06b4027894b13a614e466e82b5183617d4918845d033d17d61628bf91a59067e02789d3035a252c29c8c1b0c1e337415a85f5033e233488f8701146e1c1c3c0879f027607ec9188923128a1f6416b82ef0fc21f7c1a786a7021a066c1f18b31180230bc5674c0190322c7c593937113512fe635287de92971e4c6cb88f912960ad42b084a891f309943b287488da7072438145f5a1ae37ca29cc13d18022f620d6c04f035a1b4c0118d3d0a72024c3ce8c3d0fce1c0411290b7083e1f1421485f48a7314e402786d305ea008c81981ad07c626041fd813b17f2158447c84a905ea1c043838781038607241d283a9078e3054598911f1032269c6518d59165d23e636981ad20660bd4027898107f62fe42b0813b0a72008c2cd83a51167072425487068b37261c230806b116514e636982f52066013c0d683e30f2609b47758c950e061d2409a898104321d443af83a507f6166c1d4856116622cbc29c8b250c9e2c82369c04f13a61b4c3ce88e90e02183425192c68da740cc0d6804f13020fec0ca840b027623e488f83e3119a2fe48af860d0c0e0b5c17b860f0116117438092030e0e32043c08b1f19ce326c7a686d299372ba45cc8b8b0d76326a369c81916422c9c4d489a70a9a241c369921099cf1ba411e87e091f340cc47c913719d923e6027898107f623e264ac4db0f4e303a601c261074930069818e0c8b370bd402788cd17f2006c895859b20012fe64668c9493a7159c2b48cdc91f3) (ReplayFast.packedGroup 6 0x9c4138bfd264919464c180590ca237748c88540974f0a1c13840fd807203045d3903301f92e9e01c8ba7171a4b1473d4ba780722e9c5af92c5176d2e9e01c90331aea2ca45d386c1269236fc7df87f3258a34125d3d349174d193624b864c9c3f2de43608dbc9c2f0b647df4ddd931a250c4c180590ca23e0c0ba86989ba3010401e8fe91451371e42e882d01f2076a326c64d12e136f65ad8b0f15ee153497a4dad81963f5a684c2190fcd33b65a08471170d2fa65978aed05c2367c590497b9612176458749758bf616e2425c3591589210e3af8bde8e7315345da8b0f16f6210c57b46758eaa420a338c7391721170e60a81ed00dd144e3288fc2855f009c056c7a3104500e67118027818219d433b82af004e212c02740278cee19d4157801b19da00644c78671004a03044bf864b1c96144c684897912ea009c8148bbb1ef2298c8c68403061e25ec477402794ce03044bf85c3003600645298a630e1a4bb401387dd0e2a0d54946830f05a6317a013c5c3004e00e44c28983131a319c4a185f31b6e1a5429d8be900b22734056895d232236b25f4c79517d136b62e1854d130a26346338e83128617cc17183211e5d342615786750cee144c5338e4b0cea19dc5318d091cfd144e15786750cee212a089c6130a9a26144c1898d19de319c02c89431cc636dc4b88f831d561a5434b851302252f562a68985130612cc02c86c512e22f547c14d8f88ca264a6bac0c1163d0f7e21c843f212242ac14b816507bd0abe33a82ae822705d408988709ae32c1495d8ad29a0b1c345884bb78e1a2d7239cd1a91b8d1cde5bc871316711b767bb8ac28c8f329497745f58e362aea2c5c48b1f4d0f961f2860c858b0b143df45839e1e1f7229ec70d16511496164920489db468c70b8a9287cb14b422e8dba879f387c589437f8e6e1ce2190c4f309da1a52075cb970d762e22060c0eb108e0302155ca6b232508b61f386050c0e13540978ebb231d054e68e86e481d7054c3308675045a03ac73c8e4a84e71b0c1f240eb82a6198407586770cea09ca10ad1c10719054e11680c10cea19843ca80eb02a6392c10a8b8e827f346c242874b0a0604fa10acb410e2e1c3c5648b8705921d7c0adcf610f81054e075897c827f0aac3e040c18182054c2ad82150c46181410693091e420c843d09195027e056c96e85470f7204bc203806f087a0f3c5e043218ab6188c30293151052147449141538ab6085406086230c0a0c840a98545124635c2190c2150182083409d855b0c4618140a985470a8a13842c5920c82a70834311927b0d65030611680c1174208b459680c1842a03ac2ad81530a7a054c07582150642419c06085830b82149483e862d225a2edc4cd8cef0fba30441a782e723c64502190c2151e42054c29282e9018218ac823907d042a03ac11683210dba160c8ae837f063d14960a9821501d6156c292853da612209c92b84071fed14e61668ed28a4b030431681530c1e0854075852520ce3b942e0858100a244b48ec899b19de1f741a78f0f165234146d745258182054c315907d0c1e085407583211b7a14e42928daf167a178c5bc45398ab64b6c21285390a7a11fc4a24525974e1f744c28ca301d639ba190c40d1ae9054e2fa80c10c560c84855862d02a63b940758215045a27cc83e862f0c1e156c98482d127061d4466a82950c8e14943d08dad080e10e41a787dd130a328c3fc919a8a4b1f148b192d50a4a363a190c5f501d6054c11689f3018241f43178dbd176e266c67787dd069e3044173805103d640ec66a81f10dda478419041eb859e07ac1264bb7a0fa183c8a68bb69b7b03ac060862d225934e629d8dd08beb030431681531dca03ac10a822d13e618ac83e862f0c1e25f41688c7f225a4e0c3a88cd50bea1fe24becb290e262c720a9c2151e420304315907d045a34e42c3815305d2411c903915d063e10341bfc1eb06fd054e0608d39045a27cc316862b20fa183c10a80eb0ab636f4206815325b611fc0f3897d0a7304f429c93530c1a14943e08285051e37726dec0eb042a4a446ba815325b611fc0f3897c9a7308b44f980c10c5a18ac83e860f042a03ac6de840d1a723a3c96d929d0dd93a3e4f98c11130a328c8cd8e6f9b5e371a717c051048d371e5c68def170534e60758d3882a72e9c0a987dc9b7b03ac11682151aea34e41749047073e0974143828504c201446de908a9aeb0c9c17790b3139e1e8c3d0813b177534e65d387dd128a054e4c28ca323362ca49748b3f0e1e2e12060c21501d6156c302860714de34e46ba85bf0182063c0a9861f115e44e25e0c55b178135d66e3822d0ab635d47174e578e262b526e3c55b042a181c30281351c5e156c68d914323ee33540f34daf8e1a39ba6b7c12700de09f44064d398ab6085430280951246024496e858b881e209a10ac6610cea0854315854920fa18bc11680eb0cee162c3908b41171e1e8c16287c119aa395a2c5c0eb0cc219d410a907d1ade1e8c2c542158cc219dc33a822d042a1c8473c8b2c842b03ac33086770cea0854139ce791a710856075822d1b8e4adc338866113e6156c7478daf23c243ac23f84810cee19d469c86610cea1524139875119aa1b8c099808d042a057c1758322842b44b496f87dd069e3c3c10a82c9048909ce3d187c1058a01bc09982730119)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68e189802303d21f7c0d185f11745068e67e87010f360c4c822836b004607a43738e190fbe1dc43af87810ee6329460a875105d645b43748c2b19720eec5988e8f01ce068c32586091e09068e0d190089d1f457458f8e4b134e328c82c8b2e9c3337fc5d143bb8b0a0eec191915d1c960ea470c4cfd862607a41758cfd1a7a008c6158ba31bfe42dc2548e7f8f3a42fa70cc9a719463a5c59741a393520e1c0d14c5f98be2d22189ce19198236e43f08f5508ae117c1894e1999ba0bb467e8e1919823d5485b84a91a5a08a43f34d2d856234b273cc09505a939be380879d146d386666e85651c31396633485ef0b7132e66158b249933199c3564c199cf2192c60c80ed1cb2476c3078e53019632e464c8e6e9cb339644cd4e798fd217b42ac8e790196163430786769cf7065c2db4e79a1963a844d488b5165e39be6df8ad306120ebc5824e599bce32e2725ca8b160932e665c8aec9c3f1fbc5b74c0385ea300a70bd19700dd377638c8b9c9b8f013c5ba4dbd83f641926bac1f100dd34160e18baa888b111424c4ced8bb62ce42ef8aa299cf1b242594483890612a42c28e6699872c6c5858aeb161e2b447638a96997b1174652c8e909c132860cb867e993734545d8840107251a163eb84628cff19fc013868498e714343214243848601ba62fc54d16b12e8610e8c7294b7046c5b94325a1560c94037452b8a5614dc35a43bb96620dd477f83bb08fe49345ba4a1f86f22cc2503c29500dd21fe4598b749097073450f87490a021d3a33bcea110fe476a330caeb15062b3a032cb1700ca2b92328c7dd06b62ab20bbc84f0a262d9a0bac17702ea0cda323ce610f96144a12acb210b8e2c7a07ece770fb903066768b52804f03040138ce7009d02965768b2715320b8432840398eca281c3df4027804e1984423864724ae19dc01386610072158475c825501f900e633b80270072212c8c38b2a807319dc0138ba114b6339c33b803901492fa654b806115a12eee314917312ff07b460a40398182009c01c87f51dca25fc5dd91871ef2294c00d8a6720520b8464d86c11f7e1c541a78c8f25192eee5828b2915da0b84360909f1f7d00e6013866118fe00e45314ba1804a461c590497f92fe461c58f4a5ba4ae009c33086771e5a3c84531495d8eaa1d5c42a490b881a209a425c01d0032006c4ae4739956e0d8c54c40a58cee009c33087390ac23ae4411825501fa0e4c298906b014a1834206861e8e7319dc39c80c119ce212c48580392081242e5b28b55194a2cba425c6770e723cb482047398e7219dc0138ce7197a49ac8cf4739804e1984413862703224474604926c8cef009c33080ac8ce31aec59340398cee3962013c02700720304711804e867b07ec19e465196422cac5f886bb194d191e5d08b2c879f04ec6dd43598eea1f0201cc039004e2ff2157c4650af500e60138847004e0abc01c856101fa209c12ac561032a06441f280a481fb006465040cf825206dc1c64039804e211c01c8ba1019d00e6067802718fe00e406780c101fa2e941578bbb04aa2d1c5ad8b6515e62d845af8b0b1f922b641ac8c5f0e2a2af21accb5f16ba191c6ba425580722eec07e8ee5019e03045d282af17d21534652867104aa2dec57e8b8d162a3f245718c5f158e0d643ee8739130909562a682550fba0f3c36087150ca22bdc5598aeb18be3b745674651879e1b042a6865118be497c56082e10c26367c7a3875117bd19461ad8355152519360e1822e879f2de457d8b131f920d645708c5f158909562a68985130626346338ca312c6387c02c8943198617cc30992a71ba23eec3fc8fdf0eaa1d5c0aa8bcf00be242c48083cf0d823a0c32686511caa139c5de908304aa1e1439e43cf8c26153457d8b13079e296c62f884a8ce33b9472286711aea26142598d0515fa0b8458a4d758fba1c348ac46719c8a3b9457d8b1326c219c2682cca31b7a12cc8399330994b3b945cb8b9116022c6436082e11f7e0d641aa870d15962b9c62f8b8897d3009c77282af01822d545a7911716121c345a68be9176e317e169837318be41141174be981822bc41708ad724ce0ebc3ee80a7130a1c543a88ca3065612cc55d904b0ffa30742a5860f03a218148ca86ec9777033c1fe8027104d2ede38a8aba94b70b843ee8fbf130a260c36386c919462f1c02c8fdf0ff22a1c28983b10eaa166a45ec8550d8e3af2415c6bb0ceb0d5470b459b90aa214441a8dc701f2115227ec82d106a2144443825107560c9e094838c819f2cb45908327019e13f46ba86750b362ca43868715164e160c55b459b8a9a2ca45928b2b160a2b4c3608edc8b070b9c1b4904289fb35d407e80cf0cea03045d2832721ea0abc3cd80271056105452d8ee51a2a1c0c11291371bb647646528582864f03f459740cf8cea0c9c06080fd055e009c859840d05de1e6c3d08bbb09fa04ec5db83a70b360f1c0e281c9182a033c1b4903a8ceb030407e88bd0cea2cac5908ba5163e15347188b29165e3b943608b2515da2c143098be905c21d4498d8f472712480423281ef0dd919d633a8b20976f04ec20883a08ceb2bb40608ba501fa22f46ba838116522c945978b2b0d82184c84f87eb14c227547e6931b130a0b646338ca31fbe1fe47dc8674917b2c843cd802710560f8c57688bd153103f668580fd055e) (q (ReplayFast.packedGroup 6 0x142428286ed04823fb286cc7710f8e1f7c40286a526ba4e0a156c2bb055a1efa86ac827080e0062709c50d052a3aec66a877e8cd7384c33550d3958e1d4c5614c7f88fe1baa1c1c383156119ae63f91870cd5432e31b880e98e7202463988068cd719ac00c4e0f81ee0d5c7078dd2a18b12948714cc78046331a859c47d00dd0b5614682d4a1630bac176808a81bb037404550a59a7e3fb2336c66b0cd9422e0fd85b0a10b14dc33f466d8cda006211dc23b20ea073417bc2f70115344625490b71a2137765a28b8b190e377283fc0511a8141ee1b08353173a321c58150799ece0bdc23f808aa0df12b47b345b18fce1c1c5d5901d0b6141ae011801f266e1b9a833c7970f320062784cf091151418681d87d891bb024c46e505d85d20e92653c2e1194e3c0a822cb8b173a1c345c950438e9214c43a648c18f4e2302820c7490e9e140426f503b8aca158c045503586da3312715c4091c55287e50f87e09de30e941cf8191083d343e68788271de240ce33d8018a05b22cc814cc831645037e06f808aa04742441d0501f87860e7a611c2d918452f661f38bd90115324e2b38c92a01f09b495f478d8f1a0fac40c4ff7880e101400c4ff5894a16dc3328fdb8b763bbc2db4a2ba2462d8c55585d3168121ce7ea8fdb155628ac2ac8873168128ae7ed8aab0b823f545a08a2b10e5268681c89a09fb73f542e08fdb1456448a7f4c6e70dca07c4240806e94571f6450b8a2a9fb715648914e7b833e28da515ce7b14553f5e3eb901e9fab43545558b530bbe2d027e9c7f9173d3f461fd839e9f870fec00c4a2b8fae0bac86b85ba8ad315a42b3808a8a1728ac2854e499e16205a70bc1991c91142e8ac87dc811f2abc5818b6716ae0d6c07b8f5a811b023c192850b0a1a385c1b9808d1d8b08640f182d30489385e070855f0b21337686290b8811b3374045c08b011933760478a469887222c0d2432586e63bfc8558e16811f0dcc17582ed19ba310c655808f08fe142c71d8325062e3f42047c7d706e60b4c047850d0b220c5c540408f9956310c5d78e3b06e601bc02881ea811b023c046801898873f0c18b82eb01c603841b98cdd1fa23b146214fd18a16310e037805118853b163d487d70a023b1423186ff00a209227e1cfd10f5241e47e14fd18fae157c2ae91a703c633727e1d1610f263b127dac5930b2215642fc4fb396060d6c5574faf8f2601ac3b187c109f63ba27d3c12f0c153e5e7cb82d316613e5e3c98b9d0f7e1d7c7cacb8b0e322d127c1d09107f610f27beca031b493de610f8da48c9b321c028864d04953dde3cf879d00313da62fb86b09e771a4c9308bbc9dc7009c5ac4d6d804e2dc2681cc5514f533a638a8ab69817070c1144c078e262ca2533cd151cda087c5d88393032a0d2425290da94c741f49684a53807a00fc8328a148553205c154881a931f173434b4979a30e35ac00c866b1ad917562ea87dc8ecf1d9c49cc8050dca142449c494780c22bb2495d147104a14dc41348dd812a107a390c5890b1a142c681445f9756117c383430f8eae0ed474b40bf8c3601263aa81bc80630c842b9401b90e21a5a00cc01b003a00640248a530e0e499453380250e261c82012ca6319d2294c00e801b003200c4648802518560c3a012d0c9017e00940238e5c804b009461a898e804b49944a38019003600747718025251a3cec8148c0b0092193c7e98e6f14cd02fe79d9029251a0d4416c82fb2192006c00e801912560fa405f8ee3004a251c4db88bf06562374685897925fe0c240658ec722f102fe60380be9e77313c53140bf817e3972771c5ed0ab23b8a674c0271cb9302e6038a6719d2302c3904c078032301a62ecc5d27193cb62a986c709653c9e2c785091ca53c8e6418b2e8c9b19341264f218a0614243594f1796ae184c5cf4f0d85ce410a4bbcd2d05621e7c4bb4eef8b6a065c51b4e7b85ce0bac6a290d71cf539b65d884a5043e1f9c68a8eef19ba0bc47348e6d1d113be6021816d0a121164911806e92df3f9c4b74eed94e2009c5464ee58c9e2c0c769c02715e93b1e2f88f3a9d7b2cc40138b2294e7009c65c49699e461d1a474c96911d229ca600c2e71801274e2b389d3044a2eaa75cc5670ad2337410c8baa9d4f486458044179b72105a73fc55b1199396e0118baa98bf008c22b8f54882f30ac0d18fa285732d6c2a68b4a83ab068c6dc81d526920eea0eaccc11b72105c0118f5508ba07543c98703045206b43a741d5998236e420b80230572068c0ea841a85731e6c3818229057234b44fa8828909f213c0138c5e83ab1f7c2f88c2b198236e40ea88b318422c7c0d188111d36443c3f0834f1cfd07560d18c2b0ce2068c6108cc11b721f7c2f8841700463d54245844318564e042e08c5f24362d245b58b37221e07544928b211cb62a820eac47119be319c7ed8cb121ce18745168a71157e32e40ea86e08ce319c45954e7f9d3e0c4a20bcdb91856308420b84a9216e025473f44178fbe17c46dc81a3082e22cc1dd4ea584521c2220bccc118563a943cd8823104a1c2433682b9082d3a966608db91b2e1f841a787df0be230840d18c2b06262c7c74d91351d3f2c842a680a49d3748bc5824e8f9df22c02740cf0322d20cea67ece81173d32e65b58b730ea62dba511ca2316b10eee5b5836b9efa2afa189cf411621) (ReplayFast.packedGroup 6 0x42766278b0498cb2c4c98087e106f22c1260cc5ed00ce31946418671183140b6816909ca1af2c6429480271415191e02c8c5b0c8d431e25385b693cf348c3b88c750dce203c0f689e68aff15fc0f4814081ab187406a891ca1333f344c28ca30c36253c27a81bca06319540bc86969bc319546f0502d804e44d27fac2df01a20c2a4e0c66d104d05fe0bf81851381332e0d486b297ab011409580c8897312c425c85728fe705043ec44fd8fe613f2262c7e90989292e2e38bd48e5f332c3974677949619da6a7c7f51a9d35668878d5888b7050422d4d578b2a355a054c64f015125be013896e827f1e6409f4fa381c21f6275cc7ef205938ae3ed80088f1b1fc43c649d38ac2274a704c5611d71121e09b84869ad715a48a145ab8ac63fd22afc5670b55157670482f685e70bbc71541418aba0bca070c2f10281022e070808a826304c4045412b8256022a09bc13701150416082808a827b04f404540c7818e022a05ec0bd0115030e061808a85e7157c04540bb8176022a0a0c2f3011502ae055808a804300840a0410d8042043200fc01f0281042e00f810a99db2b1438f8b3c999333245aa45db8bb633b45a5445b9836116c7b342bf84d60afa3d5cd6b1046209c3d584070049355e8df91b50b42355c07b8a9a9eaf2a6455b835715d91eb641388250f5a19b27a2cb2916422a6455b8aed1e8a2c7250bca17148e022a6a7d1cf1a9e2c7a784cf171701114622888af01153b9664d8e6c9d4b184c6b04e9f8f02249a1ebc3d7160d397e8b98f08826704cc04545298a52292c58c4007800e2ac2531c55b09ba11fc53148db8a9a171c46d8fcc9c8b47c48638c0e9c7f0bdc3ec4e1f9f7a2ab270cc54d0b8e21124a7c5c70a9a253c7e642f785ea0bda5d5c7d30bb215d2089c5cd1306044c62d82a882a305440ac898e8037193c48b8c671236316c422893f1cc63984154801a80b7016c18349bd894a3f6a04cd0c308021c1c73d8343013119360cc898084932de44de8b80848300a4023878304822de42f88cfb1651090601487830f021a1c594837905a6193404a9162805336e464180470fbe01442f885ed0052396c12482411755374e7bb87089757014412382cf20fa156c3818bab0e0e3ddc22e88a8848309040e781f700da4e0a014c7df008e07ec10f8ad3004e019c2f685f1165e2f742e086711ba62bb416c8029166228745308b2b15322c94590864f01ee2f4483288531bce26a473046718ce22bb2124c24b0492396c16781f69ba72bb42f6802700ce17c45698b31165e2a645928b2101ee24646f490649b930b645694d919dca2bca6b8c5cf17a131e620c819a808f320c6dc804700ce30845938b2f25c6266c48d8b2515a62c7c309936c809b0dc44578051009a35c46a040479b72013c013804717ba014463c8371043e01346a08e5b1ae30a340fb4c7995a63a6c58f8aed1b9231e211fc703047e1f12684cb210a9a35c2670c0271661329e04a8ea485db0bac1764c859746071c60d4c799d3e2c121eec16905260c6c1ee4bdd97ba009c033911e98db2cac3f78b3097bb019c5d9ced516e5199e70f8b748b4f199c41145658ac22c8c2b08adb0ac215646108bb3189e158c70c81d10fc20d3c3ef85a70aca4cdc3838c8300ce296c2a58b491fca2a8463682d915e92ece64185610775251e15e801892572a64569835d156d039681d80e51765226e065916a8ce337245694643809e2d22176c2e705da435c7aa43d7952e179458743d58c7631d21e6c06d00d2190c1ea428f966e2afc107c71716d9019e033828f1a422f7440483d71f45019e033854b051e34845ee880907ae40c464387612132057c3bb820f16450326064808a841f182c303852f190a1382052cf7718f20062033c28f1a422f7440483d72062321c03387610fbe1f841a790d9014a17bc89a8e9b21b502961478d2117ba20241eb9031190e019c3b091350fc20d3c84c82310752051486c80a50ce22c9c1e686ef1d3636fc48387d511a221244628aed17d20cdc19a838b071206ec14f820f1eae226a1e6c04f1cbd02961478d2117ba20241eb9031190e019c74d84190ec244d43ef85c10fc20d3c84c8dbf02ca057c71f90d9256e37fc6e98f070cfa15742af808b021a066c1e68e45221a029458643cd9a123252052c9070faa244465389a9118a244c0fd83cd263a396c81691be80cf1f7c2e087e1069e2f7484c9031190e36fc1478d211012059471f83d707521d8486c802700ce24ac84e8ce1015a251c87a879b1c8a374c2a5910d161a02941f18a99104e2cac590864b1b21443657d8af715e62bbc2498ee51c79374e2c88c852031029684e80a499c333847fc882299c319b44fa8ce0928f2044033884f004e42744958dbf21b202b487a879b1c8a1f54488884912262c7c88683e31532209c4a3864b15b2374c567510da13a436a5f4caeb17d22c2286dc0a516093a2e7458ade9853122c6144bdd851e1de45ee902921b543d64128199104502b600c867f0159439e203843c839b058480d83a1039a09c2080cb1b05b62ba2022c10100893e8e86c8fa2a1b70a3c3bc8bdd21b20eea84ed09d16dd40b61f49144851f2014403816d0fbe40b4037828f0f8e1a949c1502d8fc205b4036935d0c7e14142178fed205a36e41ee50d98ee243643f08805100e05b4147842f00de))) (q (ReplayFast.packedGroup 6 0x1f74640c5e920e5274e6408cb8831f3ddc01a910d020e33042b28f351cb244644c78d40806b00d40c78cc11e6a1fd43cf8f772232263c18982ef081632e44e9813b084a1eea01ac18f19823cd42ca90e7186a321c01a418f8fea1e6c67e85951eee1e7c3ce878121ce38342e88719031d00d687a90d30fea41cc38e80349a830c4c177840b068e0dbc8f74ce78b9a3b32618cf7714ae1c22561c8b30ab636ea106c6b30f8e0b448b98cb8831f1fd40c787dd213a087c3fa909d069e014464791ee831f1f6c88687e9130a260c6518c5b1032205c1f1864b16d643fc32b820d164e063c56184fb86da087c230c051191d0836177813b139e1eec10691731cd247a4230818909f617dc357418f970a1d543ab8a7913da28d43ed8811164e2c440d48f3f076600248ee8f350c1e0d9c86b8f69031e352a606c6730cde00623d9c7bf1dae1eca4c7c7f51972263c17d8687004e0012539cb830ea62e324c7cc8323dd24de3fa8a72907347546f489528b671d4441c8f770b661ef43df80950a4e10a421787050e1120e63fa8f1d19fa3a3c88680f7213a30ac79a80931072008c72d84a903f61c0483287811bce26a448c483981221fd474782291eaa1c0c24587811dfa30c448c421184221fd486385f119f6434c5c1871721cd172688e90d28a43439c825871f21a50a8e7bb8ff10b6508461088c3520e643d40ea8f350fea03a401ac035062604664598cb8806b434c3fa909d221a15342e48b850eaa1d5c3f58a7913da28d41d782db197230cc01a8027116222d430e8cfd179e2114349811884231fd43a885b5126e129c2d98c0d042216bc15187df1c190a8e3a88937094e16cc0d485b521ce303410885af0d6a151c3fa898f1d1e1ac4839852119fa0a8c2f4835b20721f7416889830f7e3e0c62d8781234108463fa852119fa129425385950d0e16e472c85c11c1a41cc7d182108a43101c85d42118fea3a3c1ad817114f228d43ee89830422316c5e383cf162246841708a7b0a423acc41c4937981a1fd43a885b5184238342df85b721ce17ac15181071b623ddc45681048b6b199433485b2854741cc3a882a3126e16d4606c561042124de0cb86650b6516d63a885b50f3a3fc22dac7f51d1e43d43a885b30312385c6068d3105a624dc21e8f3518c60ea47de45b39eee006416587be854716cc2da82a2981b03b41ad90f50bba1fd40ca90bb19fa1f744c18211178e0f3c3448b10931f129425391168547187c1f282118fea32e20e0c2e319cd05464d48cef0e321fd46d78b83226642741a78b2705a601446a0850a822f44cc2e8912522321fa40e089a9134e26b41c38ca312861c643fe91b3093a1a544c784bb13da0a0c0a885a5107a045c15141c18fea44cc84e85d1224a44643f48751102e1e040e086950a761c6459382d30f8107063f491190ba2449440b913710360f8c15487f5226642741a78941127e250c1c38cef19461c643fe8daf170a28d44f68a7917061ca439381c1150e2c44606850a83831d5414187f5213a08c43f4912d12ba214479f83b907e2366444e8da306060bf410881c0a267174489291190fd21f744c1898d19de316c4a18e63093a44e42349132a23344645bb5139a24a17443ee84f70fd2260c62d88170c3244cc89bc787226b1c645c251338fd217443ee898318b60aa440d898d12860164896817903021a6425d85a4a25b44ac5c2875b127544ae3ab875302cd44962ca864f223243fa88ec71f21cd44663a98b7a9b3319646cc510d96c21d4c5ae50f596a21d4c5a650e7967e1d4c59d50d987fe100400c50d785ce49ca863c04f1971427686391ef218e434c83983631c1a42746278e8e9e6b3cd456f50c7a13a3a3c5658aad06c638341ae8cc115cd427684e8acb06ae2ab284ed0d306ae41ce5548753154941a6855843b087206ac7a0c2d100dd3c763cd906899871e6c3738703055a302a157c2af0dc9007e661818f003d330e8e8818f004131962f590c6980306a48734bd182f20692533c35505b2375236bcda50072280a2b8c6d70ae10136600804c891f0dc453343138fbe2c1424785ef161631940ea831321ea2c22247ca97160e17045828cc313360c4c5848c6518562b4406b8b0f00ce435c58c92a50ea2123c490884917a22c448398b150f26412c78e4bd198562b441898b09189e2f44373448f86262c24247857b002e11943728b1099870c4c5848c2b15a2035c247891b116a15ec00b84651622313c3748bd1a1b22baa189cb0500ce31946618b19152e2f445688c4f19061f7c3f08dff15d636fc58385b1156a17042f8834f161645a402581fb161e005483280d31186250c586802716360c4c327849c99872c446418f4097a3105c6324bcb832a042a247d10d161230d48868b0918ca2c3c03384171632186430b8b0d004e42743ef85ed0627019c58c8c650b822c146418313162a365c88c8da486272a5c5838ab500962b44575835322d22c6c5878b0b0c9e36fc63289d114ba286418985b103f6330c5e880150916123c18780cd17963d5288cc48b03f6330a886c56b221a1a1c03391cea21b319458781d52219259e2bb8967023d4436587910d18422c2a88bc105020e0aca886cb0521eb313c5688a9701ae2c1c2e2859515d636fc07b8ad106a62c1c6328c83156a0c4c86dc04b2116005286cc1d11845) (q (ReplayFast.packedGroup 6 0x2e0443f8b670b96350c66a8b31189e1f7c5818cb50e2e03dc4618b9319ea16c4090811f1ea606740658b750b0240fc8a54d43959a0bec5a2833f10fe1c5c5c985190b621b9c0e181f3051a4e0a65acacd155e0d7417d887f16ce2d14581871701ee0b645c9908b067121fe0338dff196a0cfc6a08b0305b22d5c55780d7159a0d5c7848b9f10fe32e61898529197121fe6ff887e9a83313c5984cb9875e0ca265acae91bfe105c6e3445b90822ba2208c5590bda42842dd819708210cfe61a87df1b8e2b345a28aaf009617bc4278b670b822d5c20b8ae90836035c1ae87e10b623d4c232896701ee2c0c112833f08b61f62640c1a91f05137e3a4874d0a62137a4b4c9690e0119a61cf840b0812006207ac08d197d03c607a80f1177d0cc62f883308ac717bc2b18df30b7619a49994bfd875e0182209d0d9044e006208dc5ed0bde046c08484170826320c87b4bf58f261d22026c48f009929ce06e80c8931f1b343ed8ef50e1a3e5c5c9497992f241d4303860b0a5e00624bcc13b17e924de1da8d65135d24463278ebc9177036c005938a870b0e1445946798926174c77e45a38ab64a3c7c884d50ec618ac3058fe70279163e38f8ab6882b1c545584413800a22cc1894411a0b64ccc242858e86eb0dd43ef440f835200621bac41103aa10441ba840f082610543368d0d0031103e207802720520eea207c411081e0dd42f785f10fc2168c8a3837b0f3626e4380823d203a1ba22d1c40519061eb2208c5ef004e2d641ba84110826105400c8403190e15143d090be8823103c1ba83e3102217bc2f8884f004e104445f89251da6168c64188ba8b47204442785a315722a447e08ac48b470c4c170802720420d5c5504411804e2bd40138b6d081e0c4c1ba83e3102217bc2f8884f004e168c2088b368b470b845ee84b30d8219e4554892d01ee231419b85a306ae320c5634411892617bc40885f1109e1704013841106ea17bc2f88811109e25e41f18027125a231445dcaa10b4726dc7a28db915a5104651185a2881f0dd4208840f003219b45fe437591760dd2111c5b10f5a02540488223192a278c51b47ad9ea216c233ccb3f15523f0457e43758f5a009c5b78caf004e2db433c87ad17ba17bc2f880271e720dd2482caa101ae2d221bac6c11022213c2e0802706ea2414488891315ea40a45488fc1157124161898dbf05c236e455943758fc21b043778811109e009c1a7893706ea36fc48889050faa244c4ac88c51aae192c414878115ea081473886fc926f08c498748bb9cca270233cc5ef1dc517964cd89a91d62214a2e4caf915da320c9bf45b3a4ea33c2133c6691a8508468f78035806a1fd42d98e0d04223a3c6438d288423099c87387f50b6638342e486790bda4434249805120e617042f28f3504221c5c74e90d303f6324233cc7f50b66383467d90d321ce1c5c13345e58fea16cc6158e0c8b931fd42d98e0d006a431a108c7f50b66383401a90c70fea16cc70682670b92446410885f119f61c4486945c98fea16cc706893719fa193c6ff910c8b6736bc133432d865a12ca290c6792065099e01a8a72841b1e8c3df41198a8a494208bc2d9196a018201ac7f5126e045c7068267062604643fa8cfd022e383410690730fea045c706803505f632e401484ef22321fd408b8e0d006a439c2f28cb9116637fc3f0910d224a16ca08cc7f5022e38341338313186a0462133c7f5006a3a3c49b8cfd07d2099c88c90730fea045c70681d51e6a0ebc61a90f5006a3a3c4ed8c212219099e3fa81171c1a263c106c4171e69063e73281518cda208a08bd1ef041a44640c7820d22321fd4133879b19fa441c3c08117006a3a3c0a881711bd21fd44c289831946316c65c8bc3102e39f4766865307c60fbc72c912d1d6e3cd20a8c1510fb908363fa82670f3633f48838117006a3a3c3a881a9041a172416987c70a8e439c64087dd069e0d5422090ab1e6908360d487810ea21fd44c18c5b1786205c766864b041a142e0d487b90a8e3e0a133c7510a41045e3fa81171971063e2f39072822f1d441518035022e439c0c789a919de1c64285418f8fea009c67e910721ce44642f180351d1e05443fa80351d1e3b3417083e922321bbc3ee89851306328c5e38fa91a8105461ad9072822f009c3a882a30fea00d4747815107f200642888c3d022e44320a8c0270ea20a8c7bb803502a23cd40c7910d0ac222b47f882f7074242443de88910a0a182a0c7c7f51d1e0d548838cfd223237a489285cd19ce22ec3ee8985130626346778ca318b62f1c02c86471286398c1548a531e6644b4429851f170a3bf43ad829c82a3009c3a882a31eee1fd401a8e8f05d20ef45e2839f026a3fc488682670a22045e87387f519fa44948839119022e054430c818e84cf006433f82cb04ba099c3e0850500dd3fc67bb88ad027a30f41594e5982762f120c7cde91d62063a6a0d02d19c6206c6f48655225a014c5438e591a813b3658a8e598ea62c426a0ca3d210d00d63fa90e7006a34548698d41189e47ba6f4c7590eaa2e126ddc5330a5a18126a0c71f1c1933061a1870a93a719943348018831f0aa4896403593a600d488684a501c2063a4e9cf77006a44343fa810713a5063e3fa879b19fa063c7068f77006a4434083878121ce1bfc1a4834d069e0f8c73e89a919de) (ReplayFast.packedGroup 6 0x75c36a8859107a22ac44491bb024a181c325896b18f222bc055812900fa0fb412d926292d70fa45f99263016e25aa63ccaed134a2aca638c35326ce29ea36bc32b19460ebc16d82fb18e231e436b8f9f16ee2a0c3a886e703a22fdc18646d79756013c65186cd18e20ebc3fa8381150635643a886d698f331c45d5804f19460ebc3fa838115061d4463c86cd1ab21b5e3c986d70e9131e665183af15061d441958b4d0dce074468b8be298e331e45d5804f05f631c46708b4d1906313c610822299c331c463c832b05f61b340748a9d17ca0d7455d4c7198f22eac027832b0fc20ebc16d834f06f20dbc60e830917ca074406b8aa518e21ba263ccb1f06560ebc16d87e1069e3e72638cc5f17452f961d782db0612307417d89b31ef648225d5c32b075e0b6c5a48aa117fa30cc566caf5190e2afa4b5cf6f113701f4094431d94c20c74534889b150a026c04e896b189e37fc52c8a6514da293477680f723aa174c6ce49a586f225fe1698a8092d7320c526835d14a1226e651889b0ea22a0a44dca7100ae014c039807500aa01c444d8167063a29a41958ca30fda0ebc54187fd0422183c7f3896b0ab60d542288a5892d71b6c60e489b8656328c5418751029a116e1b08a4c88971c4c5f6431d86560c74542844b01ae2932225c3af05b60c24526835d14a211266418a60863b0ebc16d8fbd149905d636a8f5c8203009c51640c388923e82042c02702ea2c0c3078085009e105c0138ae900ce2e7c459810116ae2abc06b835319710216013833f02ea00d42ad907d0c5e188c04280290f2637a43b28f8913224c444d2929f03621ea43ec88f90c0600940618c78855f36748324085804e44c401ac035010a05d60138d40810b25ac042917303da1dd43768465004e188c5ab8b9d08962e7c01a831d0c1e2abc2f087dd130a319c2bd889b02e902164b5844b004e2e7401a831d0c1e2e04042897f004e2e7c5ab85d91006261465182af08b647740f783a923850abe6518c67004e2d5c5cf82ef159a1ff41d482ae959b1f2c5f242af855e088491f90c90816371a4b5c0270bbb2e74153c2a715990216225802717022e745cf831d0c1e3354638862f133602145ab4305827a0e9201ac027006a112c5cf4175804e177459840358fea009c5d58b93063a183c0ba8b9d006a2ba48a6917320fa2e045ab8803130a328c6388cbf177500d60138bab02ea00d45ce4175804e0cfc4bf804e806b338417d80270bba00d45ab897f12d6452a01ac02705f633842ee8b8116061fd418e860f0ad63f246c68b1b006a088491f801907f624c43258c0d011d00d63fa80271702200c4c28ca318e23f2458d85d90ad61f6c17d8b99223e00d47ef87f905ea35ac372830502e9177618e860f004e45cc311862505a21dd45ab87bf0f8e3b5c3548b450bba1f744c28ca308b6142c95a801897771c545664bab804e2eac598497fa0fa18bc4bf4bab804e2eac2258de9004e2e745dd8b81063a183c5cf914d20fa2d5c401898518ce328c63886e5197e11948828d311a6931c60138c70977745cc31491289757009c6f48b9d17562eec67e8acc9757009c6f48b9d15d2342c557831d0c1e2eac9678b5701ae35aa6f4cc83067d35ae5c08b9f173a200c48e89850f96319c6518dfb0af52eae0138b0320fa18bc60a81ed175533f601382a69757009c6858b9f067e2e7418e860f1702452c4b58b571b1a200c4c28ca317561b9c638c7510ebe447c3fc4bab804e0cfc5ce8b8116ae200c4c2832b22962ba416c81d103e60c1c17a83a91bd200d24b5d07d0c5e25143ba83bf182a11fc0f38287027a22f617b83a4806b009c88f8b99173e2e745ab8b811f92200c58d8985006a328c1d48fde863b009c18e8ae9117a41ec55748bd867e2b341af8b9c863b0d3c013831d0fc22e7218ec027063a07bc5668363155d0c761a78027117a0c741738fb2917b009c02186ed0a1242ac598444b804e112a0bac175026a42cc09e41758ad2009c5c08ae917322e7c3aa8757223e2804776880b0c1e41f42848b570c9217640b68145006a0b5c17782f7160644f422c88030c1a26144c1898d0c960cac5e389430d2e308c0ba8f24901715a46b58dd70c150abe013911f116600d45cf8b9d16ae176478b8b99070228047768c6719461fe43fe875119fa1d54841802716ae05541574035804e2e7c4598b9d16ae176440589851aca00d2405c8f7155d00d60138b9f11662e7478b8b5718ce328c3fe8207006a1e461b08aae840f0c045d54035804e22cc5ce8b57173e200c4c18bc717323c5c65187f90eae2804776875510a225ac47e88a30bb22cc401a875118ce3c444b18687149222f43e7884f0a9e3e040d9820720ea0fe409a813d073e097424f806e840f06cc405802717320e0460680190a2231c41f183f716060cd410389c704121e446bf4c7187420e7c09e82711b1a31c2405c13b101522f66338573096613d445e4de9a47e088400c83fb1b8f3b044984daf85ce444a6b2cc671946358c3e586149aaf22a433f86049a8715a40b681691f4e13740644d278c4604ec3318d4a88b7116c58d4cb5852605a4037487f86da26641a38c0d21b236ec2df468b8f321d2412f90f088373fec4598528867f0cfc5748b45159a106c0d1868a867f0cfc43f8de3159a349c5668aaf06ba0bec5a2804b067e)))) (q (q (ReplayFast.packedGroup 6 0x1fb41d787fd09ee00b418e832b05b64bcc1af83090d1a1d74495827484df1514049868701b607440568ca30fda0ebc1c0826f15061ff43a8860f1dae1ef416887970a6e14c429a821125c209ec376806f08fa217c1c686090ac204448e885be871b036c6518a8305021fb41d787fd09ee00b418e832b05b62a841b08fbd18f509be06d81d1015a0cac1d782db155609bc5a980d718660c24564834f12fd09be0568aab0a8a036c0e888cf0656328c3f683af071a2bfc53b8353024a09bc13d8b8713662b241698c8b0f8e1d443ff860f0c122dc21c6c1d1071a2b240ee8b8704de09ee2a2827b1dae1bb4168848120724b84037438d85a60d961b68a8084f71dd466a903925c109be32f8b70837f0b4c86c843f03520064028821a82af151476b87c51db2010c7fc40db86560b6c1d7830d00560c744678ca30fda2a0c3fe84f702ae06fc366845101b620f43ae888909661cb4137427599462a0c05688cf0fda0b6c25980090e5a498a06dc32b05b60ebc1868ca30fda1ff40ab8a8317c6052405688cf04f61b641c6817d015e036c4728129110e232c13a8b9d07d20d9213ac32b05b60ebc65187ed0ffa2a0c06d88e50c261d5c13a81bf17c60d3c17d835f0706468c5518aa915422a6491f909b1c2a397c00c40db86560b6c1d7830d0fda233c6518a8304f60e3405786d902fa1ff40ab8be301b60d847a440db86560b6c1d7830d0fda233c6518a8304f60e3405786d90ffa055c5f18149015a2e745a983e9098e036c43588c906cb00241b244c799462a0c3a881bf015a1d5c5ca82db119e1b640a48b9d165a0fa457f83eb06560ebc18687ed04f60e34057812502fa11440658be3069e0c741ae8051159205347bc84c703ca1b9410d8b8f08fe12cc36286c301c2211c0648511008a0062228c1bf06560b6c1d7830d19461fb43fe815715062f8c0a480ad063a233c1c0854b0ade02c43c582750eae09ec36c838d02fa04a4443886d01b60d841a98b9516a62dc457f8a6308a11e2e058856f0a961b340ab860f09ee1d44065802b069e20f43ae886f0e4a036c1b0835306ba2d4c57f8b2d15920b4c2c8847f01c2014486683ed84361eca0dfc32b05b60ebc1868ca30fda1ff40ab8a8309ee1d440158be3029202b418e88cf04221c940df856f01620fb406d836106a60d745208b9d170e2bfc5968ac9125e3de442c8b8f115620dc1c5912f23763cfc00781bb0f1621443e7800d11c2221424b89a912ae1bf241bc83d11122d4c2a5860f024a00340948b710d0e05c47f3860714864a8433f8019020a26621f6cca30fda0ebc3fe8a8309ee052418e88cf05b621a44378883107a24bc13d86d917160c9e1c683ed025106fe19582db075e0c3465187ed0ffa055c54184f700562f8c056831d096606fc1b080cd14822e1c7a792a2837f1fb416d84b319462a0c108872506560ebc18687fd02ae13dc0158be3029202b418e88cf05f60c9c5c38a3517161d741af918104f61b641c18f79071a2e0c05786c50d8620dc41d8889115606fa193cca30fda0ebc3fe8157150613dc015831d119e0b6c497890f107a2164444886f115622ec19391ba898f1f5c0a081e5098e4402193cca30fda358c1d787fd1506233c16d856f01a212cc094817d113506fe1f583ed037e0c9a44dd26318ae226c0df496b9ede498a495c56f0019169e2d385eb0f6a3262457c7a31381211e52089f9177d20963de87bf0e061c042a282b120c608a20a8c825080a05420a6c2d306da09320a4c149004e02b41958ca315061d445b58b71029a009c36bc361154105263668ca3150608443ca8751119e20941f19263049e1d22056c6d70292328c5418211119e22643a887ed075e1ff430780ac82eb0a0485e8174815b0dd44238795104a0f8c0cc9263049e1d2c410852f207a02b244cc899175505260a48899804e1b5e09f833f943e0cfa326c48127050526651884113ca3ce457a8a2d075e1fb409f814916ea0dd45b4831d06561fd416d8a5b0c32185c2f68b3716b22a841a980331646320c55f8fab0e2e3cb45b68b6f1ffe1eac2e9c19f0c99131e12781c91c3a0e220a4c32b19461f941a78a83183a1d440a4426f87120e340be8f28827f04fc61a86d6827f04fc59289e914621b5c467832b075e313c6ff8af716722a8c5ad8a7707d203dc1a985d324c626dc60e84c7006606dc46181d119ea244c4d280ff158220d402588872722048209fc6d7063a233c65187ed075e0b6c75b8a830ffa1d4427b860f027e1b3413781d1005a0a04376851710b222646688231134a078459181b719ae43aa137c13f19461fb41d787fd0c1e2a0c3a886d710220cac16d8be3061a0d3c0658c9d1e7a0bec46b848104de24ac643867084df4e0c1698cd0827f328c3f683af0ffa2a0c27b8eb7063a233c16d82110e4a04fc59389ed0eba1b641f48c4f15f104fe6518a8304221c943f683af0ffa13dc75b86d7063a24bc09f89e51646216441e88ab10de09bc0e881dd134a2afa137c56b119e0cac3f683af05b62f8c18688bb06a60d74566413f99462a0c10887ed075e1ff430787510dae0cac16d83810ab63f9c457830d0196164472984851a3604fc8c1806b00da355c80988a90a6e04441378820915f328c54187510fda0ebc3fe860f1fce1b5c2ad892f0e4a13dc75b831d119e0b6c0e8802d03ba) (q (ReplayFast.packedGroup 6 0x2992157ca6d14aa0d9453a8a61149a173c1168231013602742d881fb189e296407b82ae86cb08b418ec09b013a30d45268a6514d2035c2ef812310f60c7452e88b314e10c9e03a807300e2015c02987510dce44aa144ca2f082e2a12140c5e91499046e2e08a75151a46cc953864f023629b20fcca2f03f22a1213dc0f7024107e620b81f88443204477641f983f2088428b8a7884430a241408a55046236940d681c9045229841108a891b4a07ec13d889f063a297417783f7219e1c6c542838506de3314764801e85130a040fc807500e601c402b805300aa145c0b38289035a0e52144c2891b4a280c38d8a85052b0e1453842818f2629541108a8900ea01cc038805700a6015413a8167052a0a041938ddf04f50c9e44f831d14ba2f5c1e08a60852b015402b807100e601d4029827502ce08845448d971b4a301422e81fb05ee09ec52e80b7113d0a0602a805700e201cc03a805304ea059c3c98a5504422a246d281fb04f6227c18e8a5d074a1d2475d813514e109ee0ee809f013608e4116c35d149907e61188989045a07e414a8bf484eb1d7c5fa422d846226244a486e317e90886110876714f10886033871b1509074e4f19202811f023c19f8f9701ff2e4c19f8b9d0e262d12047c1d3067e2e748f987930e92023c4c486e71de9023e8f981d30f261d1c26a87491d9e09bc7f380ff067e2e74855827500d20b447c4825f0ad200648ad822d0c96198c0c68c0d044210dc1b3808e84eb47cc0e987930e9209bc7f380ff067e2e748788a0304ea037477a81c50dcd09d63c990f10e8e13548558fe7216209d4950856902660c7c30380c906ce41dc385427580de42ac09781a702dd09be19f8b9d02e700d40b9424585ce4132110cb1b067e3e5c3c980050e921a2c7c4929f215629ac04590e8842f42c419242158a2a1a5a0eccb810bb22d5a07fc0ff03a71d7c0dfcb8b067e263c5ce40ff867e03fc5ce417d97762e4a0bac265074903fe0b98035247e08847f380ff21920bdc26a83fb250505ce4c78b8a81ff41244b740b78292033c05b80ad0bb902de07f823101b600b418e88cf19461fb41d782db15061ff414084f7107a05d444484b302fa02dc00581b7042903fe0a480cf015a2e741958ca30fda0ebc3fe87910d19033e07f817319461fb41d780cf0ffa0cac17d92d71e1e334413a827a81ff05cc65187ed075e033c3fe832b046203fc346817f86c22a6207fcca315061fb41d787fd09ee036c140802d063a233c16d883d02ea222407f417d81b6233c93181b7016d05ce05680cf165903fe25980b7001606dc1938388816f036c6518a8305021fb41d787fd09ee0c7401688591156215444b883d1112233c16d81e1137646ec05b812900fa05f44b540cf81fe05cc0df8ca30fda0ebc3fa87fd14b615ac6688231150613dc06d8281005a0c74467832b05b62a845b483611d5a00cc47b883d10aa05fc4c18889112e26ec06741bf99462a0c3a880db03a21b9c0df40cf98b6078475780ce837f05cc65187ed075e03fc3fe8a8301b6319c1088725037e43f436f81d30c262fec55141d386560ebc54e8361006605fa0dfcca301fe2a0c108872502e6334411887ed075e1ff427b80db050200b418e88cf06560b6c2b581bf23460c24346883d10b205d443788ab096622ec058817e837f156c2b58ca301fe2a0c3a887ed075e1ff430782111fce1c940b98cd105a613dc06d8281005a074418e82db06da03841228217015605fc5048aa3154a3adc0eb86d510aa20d42598553153e041443f417f99462a0c3f683af0ffa13dc06d8281005a0c74467832b05b60d84756883d10b200343ae8889115623dc0eb91bb130604a462d8eae82e7328c05680ff15061fb41d787fd09ee036c01681d102920c7416d8aab16fa3adc0b98ac902ea0b4c259817f06ca2bfa0bfc0db005a328c54187ed075e1ff427b8281063a20f444480ad119e0bec1c08a77016e04a4059817f18e105ce17d8231000903fe06d80ad063a1fb41d782db04de0e3455581bf01fe2aac65181d103ba2e1c1958c3316a60d7418480cb168200cc75681d909c6369c3ff860f1cce2dc439588d708fe120c28b84e10dce335438b8b8f1b6204cc8f38c9481ff02b41d780db06560b6c619835d0612032c5a0804b00663ab40e9802d119e2bfc53b8b7116a6290434386230e5640942e08b6323aa03dc4618cf51226048407f8173105a310a0eccb5303ba07645208687005a328c4998b71001a40943ff8b631e5a1d720dfc0ad071a2aac1378ac9037e2bfc1a98450837f0db40df4451871a02b4555832b075e0b6c18480d700663ab4137868701b600b418e88cf19461fb457f8a7707d2498c13b84510ffe003465183af0fda0b6c18e80ad01b609bc1c6832b15563ab4019830901ae2d4c4678aff14ee0fa493181b704ee11443ff860f01962b2416981d105f60e042718b71098e221c453812902e201f40bf80f300323dbc6f389a91d722e3c10e8e2e898f156c520802d112e20d40f084430d9a413a228cac905a607443a8904b00a2091c6a8817108a21d643738b8688a300b47b1438d84de1a1c1958ca30fda0ebc3fe8275071a09ee346827a871b0bec1a791a3037e0e0a13dc7ed05b60c7406d802d19460ebc3fe8a8309ee05d425982810d0e0cac495830884eb036c6518a830502) (ReplayFast.packedGroup 6 0x290451a8719144101ee16989e6807f005438c8a40807b00f40808a49007e28547018a1900f2283403d8e4102cd03967868a1480f701e4506810114920054520803f007a380c1aa8a191c82284203cc0150402290203bc015148228a42e38dd0809b00f402085a50c9e0a2200aca210512014c00a8a29009a048451c8c351462172c0338a4500f601e401f8077007a26c4020864f0fd216940548925070e328c4a089a9093a246450480e5146a105c7318a11125e3a745e783f312da26ec3c740e580ce291400a8a29024228e401f8041034628440568e9d0626285417781d2809b282468b8015145228942e281211472013451a81230a9a00ec01e80d7023e21e402c8eaa809b00545148a250b8a153401d803d08e2259c06b8a110e3a36e45064015802a28d4510827b050228240908a39144200fc01d803d1b7203940268a111bfe28543388a2505b2177c60f42819906288400a8a3504f71c7450641d3870a28b200ac01503a60dbc50e41d3945a048451c81a3024228e40338a45002a0d3c5088a53117e02b4189838511660bdc17a827b03a500560908a39002a048e0d18a10802b048451c8c9d145a22cc50c80270fca17bc5188a09144a170406b82db002a28542478a0d00ce0d7452286131971005601f803b007a0d4c00a41218246048451486ef1bfe0a0218ec37303de25fa157c36114110a260808a488503013c516427b8bda33ec50e4121824228b20b3ca531421004e0f780130dd90486090812394821c4c51041218dde048461a804e82431bbc0278027149200fc0208a310c9e0484494892d070e256446289a919e228f40338a450fd2282467585cf07c612340138a49007e00f40208e9d1c0628442d183128243009c5248a310c9e00f402085a50b9e282204fc2e7043e42e41b48d68813709b41328137025a134c03740758122024c3348ef080e7019c5b8407190820ebc4cd88b511c9015e3748457174501562e78e9c80a7027c528805308922a12029c05500ae01c4039807500a6026c0b340a1887a1f140d4845081372984090809f14a202841698123151a026c08c904b1aa2101c457409b813e29440908123151a299404d8a6905a6348c05081fb06ca29641448775050240e452685a714da09ec07b8879178e419419d92ad14a9048e090809b14d2027c52882d31a46027454480a103f60d9452c82890fd2048c3a88cd50356299414087dd132e260c1d48bc70cb610f452a83e321f508b64c289831946316c74b8d5d1cf904fe3c087b51ff21adc32585c118aa205a091c09f14a20b4c05081fb06ca2964144904b1dae1f1c3c08d510a16297417083e9185d02763b88c752195026e144809b0fba1784526409b813e294405081fb06ca2964144809b013a260c4c68bc719ea2984776880114ba390452a8a4d01ae1784091412194c2027c52882d314ea0a2403a807300e2015c029805502422a2411682af0ea21d7c66a893b0fd604fc5348a650bc61f741c68997130a260c1d48ca318b61fe45388eed0c1e0c7432587c50f0220641f191651a950c7604f8a5105a615244488ed90a4e3d0c10b8a55016e297409a8d4a827f0a242ec8613027e200a157ca75013e2944169822d27050ab6835903a845b0c74536809f14a202840fd836514b20a243b98ea3055a1f1c2818a650dda178c0f281ef0fba0e3481d822f14aa260c32586ff05b22f1c71c4121813e29443b890271c9e31d440340a1949a0abc5328289013e294404d809d014217a40908a6908b61f72090ca650bd2298415783cf14da08b453a82890136027484a85eb0906263467a812101da10da241c5e9013e29446af8a550e32023465f8a7888b71c644c5898d14f223ec67a87070246122c06b84c121be295221bc4370b7111462a280188897206c40e87cd0df510de32e8a70879f29942e883ce845b0c745368a650bc60d9452c8289013e29443ee838d1306192c62d84370e2629f42538703094a36944dc8781151a2f0c52e8a711c1208b221bca6500ea01cc038805700a60154383844a863b173418e43cf85121f744c68cf504f629321cac13100dd09ee1b28a590512026c04e827a86cb0d94530431d863a0e3614486f086cb027c528836d14ca01443898a7d0443087c64741678442059a18ec64f1dd90abe532807500e601c402b805300aa112a144c28914c10a563f7881a85130a2422d8a548513027c52882d3069e29341ad8a59051241fc53e4289813e29441a78a4d06b6296403a807300e2015c02980551e1a1c340b342398f3a3372110c71914c907e61779088827f26344a192a68237035c2ef8cda813f2994038807300aa01d40298057013e1c5c5f6409f94c23ec4144809f0462313c532871d14f2046c6ff8d311909046e0338a8905120aba04fc05500ae01c4039807500a60e345178a8500ce068c5448a551a2e0c745178a851a2e07e40e882210346295409f8221034629540338a8914ca08c404f809b013a08e40fd85b10fbe170408d85ed128229a4526887d187104fe54680671512227c09f829514b90c9e99381f2845b0f3c1f282b3027907e67d881f900ce2a220fcc1f917ba0a2452a805500ea015c039805300e224ec04d809d064e08b41b28a75055e37fc5268a690bb6035c309812311021fe2157c2af00aa015c038807300ea014c1c6c1670e3a))) (q (q (ReplayFast.packedGroup 6 0x1f841a787df0b8221b45b48aa115ea2b6c4388dff16b23c1c51185b103f60154832848b1bce1c044d48dc490e3320c6158c4f0fc20d3c3ef85c110da378c2b28d311c7d21b656d8af505b22a8455f8c3518422cdc4828a2321b521ae2d887070a4234da342c68505ed0f6e0b583db063d218668286e686af0d5c5f7485d98ea203a080c7710a3231d404e810090b339ac04548578332379206dc2f101b5215647e820a90a715646ed485181161632423c7a70e9d20fe04a809119291f9e04a87d920e21f9a41ec1410ab2089422f483b9fda4e0c73c8548906f20a40a042418902090241acb1d15a62adc38b81a3165120c659a871716bd20b62c193769053086472d480b80d2309c1ac47ed9aea44523f2c0e322a11e2e84981408a0f03b434443dd87ba1baa257c71515710f9661e8f7710ee00621f0c4810a1d0e4656a8a83160d0a1617787ed003109063b986ec82b3411c83a400d82b20032109c55b119a141c3c580230276156c109862d1152352c40584d107c2423c3bc880c8427141c142878b00461d7409d80910ab6009c3f283910c9643741f28213134e328c120880b0b11090688f860f1059084e013833f223e2cac4e590090482084a1f2c78b0046141c09d80910722009c3f2883121ba192c19f911f050a1d74049855b165e0f94454860f0b021e3c2318995095e316c0149009042708a410943e58a0e1e2c049855b0bfa248c4144391812204ec28387e51062009c19f911f050a349c3ae878b0ab6352c1f2860f0c5e38b40868b2f04221e3c4ca81b103360f8c4508d87072120c62ad8c0d07ca42823f2c507050a1d7409d80910ab61f946068d4b07ca183c7168091181a009c88f8c690b822cb46088985194620b63c78b2e8a0f1e2c2ad850709ba22a483e826522fe0a5c7c747e58f16008c09d80910fca0bbc3f6c40b0f751f960138d27050a05c40958b2f165a44ec3f28b31227640245958ad313e61f744c28ca3164a27540e947e5935233bc4f987dc850b349c09d83fb0fca352c92c862b24420a2c14293828fcb1f941fd8e590f16008c09d855b0fda202c414c59107c201a482f47ed831a0fec09d907d0c5648841428f828fcb0fec3c5813b0ab61374454901320fa1e4613292208f1f08443fc478b8ab638fa3bacb9b13762e1a3aec55b0eba38fa3b3c13b0742273c26a91f11a8601ba3aec75d0ebe2f347f3826520f91d7623f80230eba04ec04887bb05d2251492c83e1804602442ad907d04e222a42c88f8f09a2423c0b4909107c11d7609d819924b21d744a2813b033249640ca855b22be11fc3af82f703ce03223aec13b0332352c92c858712891cbe085834c8e5715a409e860a8df7080c40d46f1880620a2371c10301911b7e3ab875504151b766b6910286370f3c1b4431986360c6412646d5871a082a362c36504151b0e38b8abe80a7014c423469380a61d72078c0531e49005600a805301e11a3600a80531171179600a80530bc90b0600a80530581006e00a801a8d17014c00a8f3a8c43014c00a89328bbf00540298f1489fb014c00a84fc8bbb014c525459b802a014c2cd45bb80a625722d3c0151b45168e00a8f2e8adf014c00a92848a6b014c31043b980a60ee228ac0151b6913960298015210d131e00a80531d69131602990828983014c840446b802a014c235449d80a61392247c0151b41123600a8f808907014c00a872e88e300540298a0488b70054029869288a3014c00a8f3e801b014c006429d802a014c14e4449802a21c221bc0150989004600a801087e7005441843cf802a20d21c6c01510590dbe00a805317790da600a805310c10d96029801510b90d2600a8053107d0cee00a805310ad020e00a805301050abe029883c8513014c42c405f80a6017a140c05310a909ee0298bce8417014c4284203802a3cc2100c0530405074e029801510a5069e029820a82cf419c774412b964a24445904123a6fa2e42090cd4f0ff1044e6fc86dc81cb1c645a140db86922f2c1a24079a35e2c5a03bd02b0a41007e00f85ba809b3dc4560403d80a6171c63e803c808314dc3de403f87120e3c0a580b2807b3ee4841403b8fd2044a00ac015148228840908a390076287401e803f142202340e9403f81ca291450e8121147201e45068041007e01045108015148227bc5044041802a0abc520403f930a260c05b8bc71432402c529403b944200ec01f8a348077288400a8a41024228e401d80410dca11941008a310bc601dc7bb87bd0a763d842608c3d11ea28a402c804c80ef288400a8a41040228c42f18167007a1b9423f86e70a32036c50e803d024601dc50681ed00de069c09540db807a1b9c0e8851901ca291450e8015148242ac8488a111432036c4c28d5f141108060908a3902ce00f4372847f0dce074428c8a2101ca291450e801514820a8c0d4820100de048c06f812b1cce42ac8488a092246284450c8d5f01b62612091c1e5024504ae06f812b02dd080650e81a9012600541688293229a07b4993844121b20df20e9c71f1419059e01e86e71442059c83e8a2c82cf07b4091c077141904069c1880f05a23222072ca1d195600f203bc0150e3e290201eca1d020201e45068a25024228e40728983178e016401e8ee500ed03965128015148228242f08079141a42b43ee8a11069e0d6c0724101802a) (ReplayFast.packedGroup 6 0xb4c1b984388cc31d6413d465180e62dc42f7864385a613ba2f7c07316e21f1459b871f00a206bc55f45c983563aea0a8c1512056461c3d780188afb0f645b9451d80e63dd2277cf73157d13164358b6c84870504616824286c71c6459b434380e62dc41a18abf06c62a821a1c43706862dac18e8b22868710dc1a7807316e21c345b684a915ea0b9c85c83431a0d12a60398b7109070d6c5504215921a085222acd85241d10de0398b710dae2b6a20dc07308362dc221ac1b704b105ee5b4807302f62dc2206c5e915410756206868703aa242a206cfdd1645075620682ef0f424214650819303a9063e0c78a0a88371c4c59b43e781f60cdc0c28f5a84671f744c187e9108a426436241b985b21fa43ee8983178e316c7d489850656328c25989371ac60ce419b81b9153e4264689849d1eb506e63ee898d19ea261419582d901ae308c48e811f046606e21bac3a3035a09c21a1c3431ad10dc63c987c084870504428418b85a610e432d904b03163dda11fd0b1142d068e0d18afb047e1df455941a38486068c11f80671602105c01c8af106e20014189821315e90dc60d1823f0fc21e6c857837a83473ddc2e48067160200e4578823f03461f7c38087030bda3d4c2be87e72039090e43f8039186a2bc211fcc8315d908f63f48941133626a473186950ff21ff421b84f10989088e5cd86511601075686e90550699063e3fa8ffb1daa1e540c741b98c3a186c1958c670aee0c2c184857103720ed46cd8280835f15142a392ab2156196c0c581ab14ae090a0d3c77102d71c645b540e985b21152059c98d1286260c62d9030815b0d9c2a3854521b241a2043c2d3035e412a024c6170091013e5948039163e013c17d87f5163a1f7c2e085ed00a204245908493104e0cfc3f48073010e0c4c00280ad124a269c2d28ea1103636a44e580ed06e20f8c3c0821b20da0d1c07084dd1dcd021e413804f00e60cfc3f48b1d165200e458f87df0bda2c8424981091532170404386791a5e2bb2043ca991652275417d892d070e23144d48833102e34bc576867105b2375474e82730df2069c2aa8e3c809f30d43218039807215ac05981d50e95011e0b586b6807301cc02380b3190e088c2b5804f11661f7c3f083130bde313c1a7803904223f8c4cd88b5010e2b7c558871d15a9021e2b58be5164d011e03982230ad602cc1ba833f008e03a43fa841b009e22cc3ef87e1062617bc1a78039047e08f43c08086847f08446df8a830cc23a2c5498ad907d215346b3423d9336265445a8c5b1786289a043c7df0bde00e43f087010e06209471d823d0046117411480911a5a021c4fa86a50c1108f62f78fc7095242dc688851d085e10d491686b280731e4c6d28d970072280c6e58c04808f15ac05980470fbe17bc039804f0fc21e4c6cb837b007208fc8b989f507ce42da023c2230ad601cc02384ee844701cc2b580b3009e22cc189823d0446475c24185b11ea6119455b8ad305b62a646698b208907308405942239842313c111423d8166320c2b588b30626013c1ba833f190e1f8411e878109062a2a11ec7030e0208f402b4483934e226456940b3904e02ca0d8ccc10b7d02ce059856b00e6013c459841725f60c4a0a3cba1003102ce2b580b300e622cc189804f067e1fd420d8613082e0014641867723b2475c761899b132a0ddc45a8c450ce2120c56940b3964a02cc6158adc816701442b585db15462c9459c8827067e01cc4598313075e226443d88bf118e0bec2b5807311664ac418980d706a60184079868907d23c0c45881fb188a324453b8ac119b6051c05981a5187622320b1c163036121fe03380548447320c61a822290f30f3c45347f3916601ca3d5c1370741015602a8b891e462b2c38e8b428ebb131c105433386660d9448445658262032202acb2f00e61fcc5c887ab186a2ab42b28b6516862dfc2e5882722162e7c6278c8318561f845808ae70b620d3c07b81fb147e0154832848b1bce1c0473789a90f021d748c2881e8fe7320c99547ab8aca2d945a18b55009e22cc2e28c8318562b2c3f08c4f15ce16c4556834f160236fc0fd80f718a5159679187ab034615945978c4f0fbe34c42f68ba31836071c3ec47ab9e46048e0918aca8e97013c039422b838608aa388c4590dc90bae1758f988abb1dcc72341098e2204ac2ae88111e0e0424459841726f20c4a388c12b185601cc0958c83004e0cfc2ad874b000a0c4c38887ab21fe1c7495747ab884a41ba388c74b004e0014189855b067e442438890ff084a41e43f943058256192c3d5833f060a0c4c408812b18564de2182c8111e0e192c18288b2908f38fc26e8847129648c2438c8a506dd1b5606880d90da91d2e5608abd0c9e1576413833e860b084c2ad90a7084a419c3b28265253e15743a58305112227da413c02700e5208e41388230f423fda0a1c63f191218b48478143180521b611792c90f321d22435c70d16d51f6e307894e831f063c7fd46c38f8615142a38c8100310eee1778a470ab23e8a039d02900e60eea054c48b0151083e4c48dd880e72c8c6418abf166e083c0398e230ba6313c61587df190640ac687886b0f5a41c47a9857d0fb101ce3ed86c300e62db2361cb3716e2320c361407396e2320c3f087df1856313c1a785c110da001418980731ff6320c19f8c2b189e)) (q (ReplayFast.packedGroup 6 0x2dd40bd807b00e62dc42068adb06aa09fc681851d161910de20d8b6d0c862dd40bd827f00e62dc403d84370fba260c62d847115ea340c586864116de0a541f1851d99560f32238c07316e2103420d8b6d0c8601ec2388abf000a2c341fb82ef203e26247a58f1288e30144238427f84fe10de206843688e3106c5b6822186da088213fccab081a106c5b6864b00f6190c7838b6916ea194c32a851d16de199c2d0839516d609fc57a8e6d000a0f34586427f969201cc5b8840d15b605ec3ee8983178e316c4c2832b18ce01ec5b486530caa279416c8fa906de19443e786c90d8e185423883f301a23fd413f83088ca3103456d82d916920cac32589e50966152c2478b49081a2b6c03d8073154225d461180ed036a41922d0c66716de01cc5b8841b16da05ec3ee8983178e316c4c288cf16ea0f8c40c87810f120dbc1b48c3b113a16841f1841b00e62dc42068adb00f643642038af51b7e2c346c0833519a200fc11890108c8740ac68690d48a3b192c20d8b6d00f614746958f068a3b192c20d8b6d081a2b6c03d8d2b16ea14743218af5161a1944668451d881a2b6c16c841b0e4a01cc5b8864b02f61f744c18bc718b601ec5b48b750c8219545868f0b07d21472328c21f11824364828900501c2041c86090d08c8701ec5b48f050c960f0c3208af507ee0bbc74290608c830f0c20d8b6d00e62dc42068adb0bde190425384a50c791906742903b06aa16dc2df85c101da1f744c18bc71026419231ece8505ee0e841cf813704d639722f7c4070f4e16862538700879b0f341e18c73129a3b6c3b79217039915f615282c0827f0bc43af894908fe120417b813f0262408a296c6e70f820b4c0f9452b8e8e22443e041e1836a0782289c3ef1c65062e1b9808d031512a63ab83b1132d120e2638bc2881b01cc5b88b3700a21c7c38c8abf16d60dcc1698d8a830f061c21e434586ce0b9c1a241d587c601cc5b8834d200a32341778abf15b638ac58641b3a07609b482141499646120c0a4864b10450526241807316e201ec2ac8bad081a2dcc1a187dd130601644c282f1176642542a58b6f03662da44f285a109522b6c0a48b0d0a26075457a45138fba260c02c85a119de398c4c68943178e26141958ca30a2639d407c82d911be3cb449b83f30b36223443244a981da120c2ac8d1f1445120e0398b7100f615645d6840d06861f744c1805918b60bc45d990950a962dbc5b48b75141e120c9c685a107c62db40768e691445050e3208142846b0d0c03d8b6900e608d45b84483868601ec5b4807316e22d645d68cce881b32ac59142f185e2106c5b642f185e21e942068483181e428c381448385e21e94011852d0da64102206c2f10f4a1c02178c6ef0e4a008c03d807316e22dd420683e305e22dcc7fd834302f61f744c18c5b1cfa206c3c08f07141e38fc586852b15ea36cc8618b2285e305ec20683e300e62dc403d8b6916ea008c17887dd1306316c5e3805909062bd42548e3f161a17bc31e44a98a964254507859f19d6207424587cd1c85120e01190170a964254507859f103a122c3c08db285e30d3c2548af505e208946b4440d80e62dc42068af509062dd40bd840d15ea01cc2be8b0d16e217bc3ee89830c7b01ec5b48c5b178e254c4008b59212a07ec460884b0fb117be0398b7116ea1e0462a8bc28afb1e4c780440d82f6008c1788e69044a03b41a2834f0bde2dcc2be8b0d1e0209b420645ef80e62dc403d90170a9642545078f588afb0d3c0398b710fba261405b8adb06ce2c8a0bdc07b02f514ae17083e9068601cc5b8807b16d2340c3ee86551306316c5e3851d9f521392285cb2309bf100c657440da1da430203dc07b1645069e41e8e2c831f1c7c55f416b80e61b5c5b8413fa502137a03dc1a700f61ed42858b73081a183c09f816b0d6504fe0d3813f16ea1e8c336413f834e01ec2858b73081a183c0c7834300e62dc40b5813e8a171ed43db87771a4231d431e81ab087a1acc262c2bd033214dc00c440d831e0d0c0d3807b0f6a1edc3a8807316e21fe44cd8cef0fba17040b586b70a561ad40218f7f128e10f20b5c07b034e01cc5b881ab035233547bb84c480f72cdc0398b7100f605aa0a8cebf10b901ee0d3807316e2054456d871f0e262afc5b682d300f63ddc3e38b730a160d0c58680b7130a10343ee44d985a6348a202c2d91f51069e20281a7099e021c28e44cf96d60e56039836316e1069e0a88adb034e2dcc1ca854721222c3405b8985166e01cc5b88aa10bd2357a1cac3a90f7a1d440d38b73031e0d0c0398b7115422cdc2f48996813709ac132809b0032133c26c83948a4709ac132807316e205c4533801915ea133c26c839524b9146e291848c86ff1cd41bf86c709d2146c42a84c8880b01cc5b8815115b61b5c1f1815115b61a1c0398b71080a2dd40d38b731ff615f42a290d9080e2cdc57a8b0d1caa02dc45f8985134e299c7d487dd0ba21a322bec57d0f89069e0398b71166e069c609440787f23f0a202c57d080e101400c85450f8915f6039864316e108e62a28547003242ac98484050596472a0a8c23916ea106c0a88b6c847315f457a807316e213bc0398b7105a617bc11c8b6d063a21aa2bec34300e62dc42be89a919de1f7455085e9166d15f62be818f0ca21e0440c8bc307c62c341de851d0cef) (ReplayFast.packedGroup 6 0x7c039855b042600a42568a7f070a157c17b40219336379c0ea86710346372405d401f8fe601fc212801f068607da00fc01f084a0bc200fc1f7148e0e5c1ce801f06c61e0413f87510642406c286876d00de0a44182836b010a3b1c0c3802086d702147638b22860b09fc0fb8a47073a0c8480d876d0a1a1d4400f83630f02161c042933f00e5021602a860f060a19146fa80848643291c174832106d6417c2c6436b884a007c1b185f100e6084c8428bd886bf009c039432186c61cfc117cc4b00e507de212836304fe075471f8a4705d20c843a0873f07460a5c021835f08f611fc91081f7180a1e643db822f0fc238bc1bd435f8b2205a482f4321884a38fc178c07306d62f3205dc33917722c8200fc1d50ab2007c71f85590bda286c035847f08ae104200fc5591c7e15642128395003e01bc17880bb09a6404c03940bb8176291c26991fc803f0e542ac84250bda09fc132801f0b12394c19082f708b245fa00fc27f0ab217b41ca801f0796099403681d506be273c17b917f179a11742b1864486bf09fc2ac85ed072a007c1e5826500da10941cb835f186a191200fc265073e0e8c17b917f179a117400f43958ab217b41b1827f0e8242a41d18ebb00d2406c390436384fe3c041b1807306d709ac1328213214e41f400c852f14861cac1ce905286c709fc780807306be364c17b435f948e04f41d34321948e02ec1d3427f84fe0e641908a47068704f40394321884a01fe2ad807e84ff09fc03942f18bda3c9a13fc55b084a09fc142c55b080e360c26d907d0c1a1314988427f8ab6084c01381d513ae09fc30584dd1c7d09fe2ad907d253e38fa11acd2f00e5075603982ef0709064e04980910509063e1898b1682f70cfc5ce41799d2a1d343a48ef10a6219a20a4c78102031d7c054c74711221ef203fc14902810046008889480f70c8423a407785be0f3a039cb2308362db405480731c462dd2039c07716e6040476a8b6f081a2b6c039807b16e20d0c20d8b6d015205ec3ee8985016e2c344c18bc718b6204403f87890552101473e8f0715ea0f8c80583e51a66041c734848680ff01ec5b4807300ee2dcc5b8834308362db40bd87dd130a328c2068adb02023b5475b89e516de0124187805f121a09ec05b8b0d131a250c4c18c5b027e01fc32a8eb102f22bd434c900b031e150209fc16b0ca60dba080c07316e204043af836316d504064f2813f00f62da4039807716e62dc41a1841b16da02a40bd87dd130a328c2068adb016e2c340808ffb1d6e2dd40ea8e97076a09ec1d4819314b60bc43c98725131a250c4c18bc718b640043a387490136148c8678af505b23ea41b784e50a2233fc1f18e5d0c7a06740cd845d01da36f438541d580f601dc0c98a5b05e2103456d8b7300e62dc41a1841b16da02a40bd87dd130a02dc58681010f2623e47fd8ca30ea21d1c0ea892f16d6224429641d5881a2b6c03b8b7300e601ec5b8834308362db4054817b0fba261405b8b0d02023fec5b4813f19463adc39289e5072a1a4a0c9c13f08362db4054840d15b601dc5b9807300f62dc41a1817b0fba261405b8b0d02021e4c5b48ca31ff63adc5ba898d1286260c5e38c5b13ca02cc3fc87fd08d21d4414183a90e8e1d2413d826d06de026c867840515e904fe20d8b6d0152103456d807716e601cc03d8b71068605ec3ee8985016e2c3408087931ff6328c5b484e30c2e1fe43a8896882030ff487240a980e601ec03b8b730686106c5b6840d15b62dc4080813f16ea19ec5d680a8827f133c08081990c9601ec03b8b7308362db42068adb102219f409f8b0d016e33444d38e6d12e504fe03d80771f8a04040b8864b16e6103456d8b6913ca04fc5b7823502d726144c18ca318b6074c40b413f899e106c5b681010332064c206875f23e204fc3c9874722a6412c91986ec820301ec08086830836067c5b6410188362db4080807316e214843d8902f09dd0406039807b00ee2dcc1a1841b16da2dc42068adb175a19f4054c7dd130a02dc78e8b0c80ef106c5b680a903aa2d6403b8b7504fe01cc5b8840d15b601ec1af836b033205ac21b8e6d15ea05ec6818b0d02020f3221bc0a906d606340cc819308362db40ea8b5900ee01cc206807b000a2c341e1809706fa10ea1b5c41b16da02a40ea8b5900ee01ec0cf868286bf106c5b680a903aa2d6403b807316e201ec5b5835f0d063c641698ed886bf106c5b680a903aa2d6403b8b7504fe01cc5b8840d15b601ec5b48199031a05ac1b582d31efe10fc55083c306da179c5868d0315e90756054841b16da01ec2ca867d1fb2106c5b6807b0152165433e850b081a2b6c57a807316e22da42e683550fba260c5e38a231b0102a613f841b16da01cc5b8840d15b601ec5b4817b0c862dd421b8b5908e214741af8abf20163c2c0ea8c9b043e40145d880ed015107562d089a9070e106c5b6821f03aa03b47498bb08b43106c5b6900b1c921e0468a451d8a3a32ac5a4451d80e62dc420d8b6d02f61f744c18c5b086e2d643218b7504fe236c245851d0cce362228ec47108362db4321840d00f63de43c987611e5600146d98749161a026c04b4471886e2d6420d8b6d0c862dd40bd827f00e62dc42068adb15ea0b641aa8d030fba2c344c18bc7195611c45a483e307f6236c19a8f77185111c620d8b6d0c86))))) (q (q (q (ReplayFast.packedGroup 6 0x8ee00f8ac88447007c5be4213803e27e20fec01f1659075600f8b948347007c1be4199803e2bfa0b9c01f1735059e00f8b40827b007c2fc411f803e2d8a087c01f0bed042600f85fa817b007c5a9409b803e2b92047c01f1555021600f8b8e80cf007c5c34055803e27ca025c71915dd010e05e87d880731af435f859a806b007c84f8b2c804f140c2a4401d803a2ecc013911e80530bdc3d540218e92026c3a3401d80e6009c294801d0276008417b813d04da00a43a78e73189a2f8426d840722fa107a014c0270a52012c00e4021804e14a400e813500aa3aec7f3401d804e008400e87e902f6159c26e81730c15008600f80270a520bdc01a802104760e841d2900f04ca15a44bc917320fa010c00c8cb3174a00e401440438ad206640ca860d2492032201cc0270a520bdc010900f0ad225e43f4826e8043009c0478b2f006a009c29483bf21221354607872b010a008201ac0270a520bdc01c84d509b61d1439f83a7074a44841f18407098a0ea482380190426102c0218607003e010c013852900ce1fa401a88472089019e00f87cd17362b9c70f8b548087007c89d80270f9a15842b4806717362b9c5aa8b6525e22c040218fcc80cf1fa459840439306325c5e38bda8073009c29480390c1a18242b4826d0e9a010c8074039804e14a417b80390a6e39142b4872b0c1e45cc83e84c5074e09ac6068ca10192019c047c7e9011e2cc201cc265074a0a5c3a6401d804e14a426e85671926182c01c8085003a4a7a042c01f173645cc83e8b7f0bb22d5200ec53704ca45fc14b83a31f1e0af400e4055804e14a409a86031dd2009c294804b8276419a014c0270a5200e417b804b1dd63aec09e80291f4a0062025c52902da058483a900f0052006201cc0270a52137401c802300422cba01cc1350276059a010c0270a52008402a804b007101562b48d830c16101c26a84dd05ee4a0a01ccb55004e14a401c8055080e0fdc1fd8cb3021d015600f80270a520bdc3e68b9b178a0e8457383a91c3d00e6013852909ba324c0848197080e068c00e4021804e14a402a804b004200e2025d07d050a18ac3c84021803e032c30780270a521f2c5cd8b55010a15d448e8cb318ce101c4c28bc5004100e62b480270a52012c02a860f16aa009c29484dd1926042420380390346303408f8b64834709ac8d2850d244100e601385290212101c6498039074e09ac606411f803e2e6c17482ef05ee2b9c5808c9306aa192c46d894f0916363a01cc01f00aa15a45b28b55004e14a43e58b9b01921374649864b0212101c1d08bc51df200e423189130916263401088da8213009c0144085804e019e00f8b5517362d940658fbb18ce261497885290f9624740108223165e0fdc5e24021803e2e6c5738f6b06aa0e0c0108b0080ab15a401385290c16135426e82f712f24244597404b85ee032201cc5690c9617f42cf848b13261a140644029973e443c7fd856909b61834299923f1712007c5cd8d972331008600f87c90a523fec0149067004200645cd8f79172248fc7124029803e3de45c882ef173602442058213027624c45aa83a123e2192c3318197181a2eb43b38d4316ca3aec92a88db12e20d3c494834b12b207ec3a387810df9008613584090a49007e0108c2b00e60084641804b00ce015401c8021153a009c19f801f06262b5c05b88bf15760d740148b4723aa313c0d140299842009c19f804b00ce015401c8ad70fc2008400f80290625012e0108c83003e0c4c61a804a80530de4668402186be007c189808500420014033805500722c7c643833f003e019c02a8c19010a008400f831302122b4c0148a8e810b047c02884170109047e20b82fb106a34a2074c62d00e50216416841726e9013e1c3823c80970d7c0024029816e269a010c87f007230d458f401f8042013c01480bb0522013c042806700aa042413f802903aa068c010801f17ba012c5628ac7138a2ae4548828f0cf2009c19f83870609012e148804f010a019c02a810904fe00840ea801f17ba068c1a882f1171a27c459e8aa70b96012c07b8073004e0cfc182887d070e047c77e8ccd019a12446f3835105b2419407980e903fa0c6a182c9a90bca2462178c2f10e2e2a6a178c1d50346081413f83510522019c02a802905b2008400f80f70e2e0ce46f389a9051e009c19f869112310a46014808500423f92014c27f0042019c014805484ff01cc43f803904fe2c7c73f8ad284ff09fc43f8039052230d456b429190fe00e401083310856453a13fc02104fe320c6158ae11f962ac213fc04f0212008400f8bdd03aa068c5908b2900e6009c19f8b1d137e2a644d483870cf109660e28ba683ef21c412c418786be05ea05dc8311579013e6ff87f28053320c02740258c5e01ca010c029082e00843a880250fe60754372847f01760bdc1a040bb90c216c441f8228804b008400f821110fd00860ea808500521fcc00f80730ab6084c21287e70176327433f8021027a2b0a010c7f303aa01cc1098085003e00a42ad80250fce02ec64e867f00ce01547bb841717ba317c3818bc103f6183c01087f8817702140ea8029004a105c1bd40258fe6084c7bb855b084a00a40ea80250f8a458c2938ca6804b1fcc3f082130ab600a40ea82cb05a210a42178705004a41f46dd8dd2810b30d43f940298fe6) (q (ReplayFast.packedGroup 6 0x24409b8259074502ae7bb87bc805b381c17b851921220754109811f005a066404b8e41098a3b2c16985c31b82026c728813101be0c141ba80c91bce0f8c1fd80ed067a374a04bc5191c0e00b484886e7012e0fec1fc8f771816374c85b87bc812f381c17b86e50dce025c80e8ea91ea9025e04a879d18161c0a016d0910dce0fdc41f852504b20e8c09b81311eee325403787010a4e202a005c60302e607f43028067009e088c0ea8751010a007c03f800b023e0dec9c689a91bce00b47208097011e08ec05582e9046a0662055c205264500b69c689a7194626a44ab83870eaa1d5c3f78213013614a479687690dbe16ec2d38915005a08ec39184930b9633c42d281fb041203b49618198805b15549c689ad128626a44ab89a70d82084c38b802d03fe216c67882530b2e125c28a808e801702140b985950016003e11d871702cd002e04286c1070215ac3f782130ea20c7404d8e0705ee002c6e080ab0686113c4d489a7001e241a227c07f0fde205c7f9864b07c6177c1d085a32121003e36087550eae1fbc65189630a521b7c15788a30aae114c22785b28017026c3aa87570ad6084c3a8895519463a0c29486290dbe002c00788e08c531fbc4ac89ab102e19544428ff312aa258c36083810c5207dc229873c8c5301fc36083810fde084c4aa89591946258c4d588171fe62214325865503ee1cf46bf84c31202179402f80970a52026a0fbc2a103ed189e3a886008c4b08ec38b80848c4741841bd404f809e07f2306c18f00f20b6c2c1809a8b3b168430644f786860e9a14dc52d0fb10586403856f211d057627884f709ea24d46248bea812f168c012806f03e24894130915d18fe022a027c04f00fe0572027c09703320b6404d80790ea2058467b815d017a088c0b986130bb6013c04741618bb6023c04b81990c0a019c03c82d901360ef40ae81610b4214bc95982ea82c3183c05e8173009f0d7c296804f02f5057616b87d8809f0b641118213023e0dec027815c812f0b5c3028067012e05841b3829b0c1e188c2ed859d1bb5188e1b38eff0b461fb214dc36702e60b5c3a8827f0536376c2ce8eff0282425c3f6459d85f605cc04787cd0446084c05e859d2076047c1bd835f02f62ed411e893f0d3908d61b3823485370d9c1118613017a01fc11aceff0fda12042c488530279058604b81730446026c16d818f04fe0584309823482c3058404b809b05b6063c1af817b07ee05cc04787d30446075414d8d61046b08d405e429b85b6063c3e882d70f9a088c109891718ce246c62d8961127e266c6f08fdf03a60ea440b839f0c960dec127852d0e7a130c2f24161812e026c16d818f06be05ec1fb8173011e1f4c16b87cd0c0a019c11181d504261d443078623017a176c752891718ce246c62d893f133611a46f08fdf1ac60ea436f90cf073e0d940b0829b0c920964284c5090dd9188e04d82db031e0b5c3a883f70b460094848925d00de0e7c143826118fe0d0a1edc79d0f79025e30280670ea2025c0c782db01360d9c1e982d7101a0f6c2b787ec812f0f0c1fb80971b0a10ec1e182d707ee0e7c1b3836d13121b9a310c0d7011d18561118d61011d18362b7806e8c17417483a82588c130e541b146078e3a08ea302c6cd0626180e3a881fd0c03201c402856f18e917fe1ae808e8bfb17e40b345fb8e1e059a2fcc70f010917de07c83f28be31e8437840398f9e00e201dc64f007515c63e88570839b01a40e64021989a008222cc66508b117b6034876a80e7182c03945e58c0a01ca2efc60700e504e609c8072826704cc03945cd8bfa01ca26bc4d700e5168e31580728b4318cc039459f8c0601ca097c12f00e5161e2ff8072826b04d4039413b827601ca2bac60100e5134626880728adf18c403945698ce601ca2b3c66300e5158e32f80728ac31974039455f8c5201ca2adc62700e5152631280728a83188c03944db89b601ca299c66f00e51336266807289bb137403944d589aa01ca297c56900e514b62b080728a531fd400e8eb689fb1fd400e87fc80731f4401c440585b613f2182c7eb06090d561aa84048a4b008c43045238f9224da290c09512ed1476954856e8a1740b44e540dda1620372254c7eb095101c616d807081ab178406a41cd82da0732281c7f10d1513be00e8fd289cb3d347f5402b80561b5203ac0e117a900567e880748003000400a402d805a1882017c02f0bbd134e01785a2899f0ffc69d44c58ab220da238c2ef0cd111662ac8c64886f0d9c86b42f591c6084a0a1c2f5028510be6908e12867f0d7c19f44298e6e088a12ac25503f9107e4bd818e88374b2c0c74417a5e205ca208d2cd01351036938818e8813479404243fd9dee08ea1e6c45721e50e0e1c1823a879731f4109439d9eee34520bfc17f15a50e663048072872f16fc1cacc0d00e50e16306807283eb1fc440d40438086032206ec06f01ba45448b081f4822b038485881990136033e53d80cf134d007e00f811486fb007c705437b803e1b721bcc01f0ee90dae00f8fb480f3007c03c4363803e25d2029c01f00a50d4600f88d28683007c7b4433f803e3e5a198c01f14550c8600f8fd48637007c4394065803e0192060c01f01810c4e00f8e0c85e3007c6284291803e217a147c01f22cd0a1600f91748013007c004427f803e28ca137c01f1a8d) (ReplayFast.packedGroup 6 0xa8c09d81a907f6066a0ddc54b0f9e15442a785e509861cf44e381bb10f108d60fe807900161d44189855b24f9056e90b801882970fbc1b241198016075410987510f02007c15187bf0f7a05c41688547098e01bc0a286de815f0b4c0d48d231f0501e61af817b023205cc18981fd00f2063c816809d0332002c0ea875102b608d415182570d8e1b24393872d07d22f0c05e82130ea226a44d3891b119e0e3c1c4814b0fee1b9436f8465071a02bc2bc425782e2084c3ea890711aa26a412b83e9071e0e240a584830dbd095e48389a90e522f0a11ac15b031e06640bd83e903aa04640b9807923160212106c12f0731056e005809d017a06640bd811902e60c4c0fe80790ea208342a6811f0ac2152c0ad83850bbe15242af806f02ba0b442df85b719521a94999931f1f09056e2a6811f0ac2152c0cc815b00d6157c2f2815d22a9056e0c783e902b635f404d85bf218a0c7408a420d817a153408f85610a96063c1f48173205a0ea4106812502be35f41c588d11bce16fc0ad809b218a0c74047808506ae08ea10fd2d90bc908362b0818f07d205cc1c285df0a9242ac0ae809b016e22fc0c3c1870b7d06461a9808e830f03b40478353066d057622e895e82b7063c0928c5711a222d45fe808e80571b24015411980161d44062c55b100902760fe8751018a1b94062819900161d44240809d02e604642f5811f011e056c84890ab031e026c05b8353117e47540c3415b82ce16042c2848102b60b4403781ab02de061c10f812f0545056e76b87bf0f8e248c34f86ab087a0af400c819107310466062848100161d440ad815d02f608d408c8c01041a006211ac2d1059640e4037866d03561ac20aec15d02ce087e40884810c4a0b4c82585c30f660af474c415d890211fc37382a30352057431c90390b863fa416881a30881057615181a901221ac435b8f7f0b6a1ee416990b718161c220adc00b018a1d44240807f0a82163465a86e6818b002c3a890150625013e169864d0dc9002e0c3860500ce1d440ae809b001620bc12b400b8c0a013c0ea800b017a03140ae809b043e019c2ed815b046a0bb41bd448f98be1b9211ac2ed0ea22f7c11a42578c0a013c0ea800b017a057404d85db04ad121e2b4813907310f0e7aa8a37020e10da12bc0670ea21b94232821f0c46418411ac11f0a9a373411a8916843f088c3a8860f0c2605cc40683d303f90576062860503aa013c005815b043e063c0ae82570a960dd61568e3e86b30e142ef84ff19490cf617b8019056606b427b42c98c9615a434a8f770a761ef2156cd311a6615a41f2425782ba095c3258d330a5a38fa12bc0bd044608d448b82570c2a02f20aec0bd0fde088c109811f06f63d342a6815d046a245c49e825717d6078410186950ada205c154833309621c9c71e42578ea2183c309817324fa07f211ac7ef18b6237c3938816843f056c66842178b4201ba0adc60500ce03140fe8751001602f402781d502b6085c08f837b1e9a15340338751197e026c3f7822304261b94232860102e6184c1018f470e4e246210bc3e303fe30f4736801903320fa40c78217055a08640ff8c3d0032121c25281091fb5085e38384a5040a0794243420585a638ba0adc75100ce07fc65f809b017a1fbc11182050c26078461e815b0032066464d821f020e40120f0c2230426047c1bd86fa82b7088c30982d300ce1d4465f809b187a07843c0815a83c31d5c11887ef042638d41bb89a9076e22d42dd8897011e0d4c61181e1185d0816300817283ff1e7c10e82c90e121f041e686e4818b03140fe41b78f8e1ecc3df82bd056e0e8c09a8d3f0b8504de2c38343101a127c84740f1859e0d62062c7510c0a019c08a80c501e20f0c40685a10ade3b2c03740f18c0a019c027800b022a075405e8085026e14b40628e41013608c400f822302e603c40cc82ef07ee0db41a38d7320da041c08283950f76006426b8135094217946bd846281e31b043f7821301e2269c7f988851d620fbc1a4836506de240436f8d63076e03644cd899d116a3e2c4838965061a123c0db8d7e81e3184c3aa87570fde084c6338ca31d06358c36f85bb04f6123448a80f11fe6221475883ef06dd03c61048213135226b44ab894319e21c8c25e84bb096a15ec34a869b01ae195407840c583fa063c3028067001604540ea80850d82007c05e87ef0446189c0b98613063a026c1428edd075e26742a8854f018a0ddc4b286550ca60fac029c34900a6240412b416182c2423209bc11f06f647e208ac00f010900b62968dda8017181403381d50ea207f430181730eae1d54005818f005a02140b982230dca059c2408115025b1c5c11d4115810a1fbc109831d0b86026c0a280b704f6269c7f9888508b500b60c7817304461464703802d042e131416985c31b82026c06f80b7134e045408f8e5112a62ec40cc41159b8230f453f8f6100321f0403a878117860662016c6e7031e204401681e9000900b67038519031e05cc4088223005a047c1bd8115000a3fa404590ab1dfe09141a7808f10720662016ce070dca04b41f28139005904b60a08e071eaa438c002402d82820f9408280e1012203242c283950b71002e301817303fa1814033804f04461d4400585190dce4244703802d187a101c7b081370dce079c0e282b300de04b41d141378156))) (q (q (ReplayFast.packedGroup 6 0x1bc2d0880c872709948bf84070b3e4882166c4db080d087e0a78337043d0a6616683bf04ca0a6216ac4db0bda412416a438da00231343a384db09ba13542038019212200a2115c7a704550d5e1ab874687171d1c47c835789aa01ba0a7c07f1c0e053a1a9cc5b1c3239841b7434b902e34e434a434787de0fc414e4227892216920c8c22709da064404d43039b3e337c65184b3125e1fec95485290aa6017c18188eb08ea1b821a2c12f0bbd0cde870852e862723a441489910a5e09842f242d584c214bc163c4db0ac6179215bc3bf0782268213ec4d50bc908ae26d8746844f13b40cc41f9880e0e820e4c495071905b61138e89068d05462f58e6704ce35dc2db8e2909561514357414f9b8204461a185de813b159c1cc812f216604e2044cf771a2a21dc00c854505aa1f0203ccf771a2a1c0443b901d094642d2036c52d1c5901060fe800b811202f40058541011202f4020800b00f21d44036814f035204441ff90d9084e10b42a290cb0f860c4c1c985311e8603841f0809c82231d44300800b029e06a404480bd00821d4418982a3022217ac63486ad1aee1514255411182221d44005814f03520a8c036818f00f2047c0a8801906be0b2c0bd843903f20d9c04d4151823e04443a8800b0626053c0d482a3011202f4020806d031e01e404a85f102f607e404d83671b5e19dc122822b03d221641a541118ea2053c21987c703aa1d440058313029e06a415180850d82022405e80410a8a1aac0888d77095631a20a7c089017a0104005806d00f207543a886b30d62054405685450bd60c4c86c814f02221b0404286e50dce149480e8bb1064d053e359854521b2151c21e82cb013a381c07040898082002c03c856b029e05b404486b30a8e151486c843d05a20b2c03780190682041c097819a8113053c3a8800b02da203c1898079035201b40c782a30112100c1ff842d0f6502262b581c9013619dc04441c9811e06ac0ce880f02e602dc43d81c90476046c0b3416d829e002c03c875102da0adc15190d9035209f421e416d829e002c03c875102da059a13ec2d104c105b613e816c84c31524130427d8a8e151435490d9087a0b44130c55f00dd05b604287c705a604b20a7c16d029d07261b684d90377014429c806e82db002c1ea83130ea209f20a7c07902da15ac020800b0ea206ec0e483e5080206a40838e6d0d6632347348d330a8e0c9c0a741c9801601e43a8866b022a0db4169811980a20fb2044c09b06ce02b40448345023208aa0ddc04100161d441898c7502a2151c0dd416d8082002c3a882610a8a07243a8800b04c205b476b82d10a9201ba15bc00b0a8a1d441ed42618ad6010400581d50ea204441a886c1010a098413ec16d0dce15749b94261854608d60d483408223047c11a854d022108d6020800b00f21d4405e823504c20f4c05690ab062618d424086b30f1606a42c8911b0bbd098605e87510016098431b903904fa0c4a130c09b017a08d40c78751001601e408f835f02f6098442e831303f21b943738525203a0a4c5d881f284c3405461242358016424431a806c83f3021403c81d502e602dc0b3895509261c5c678823b03f60db42304111808201e400587510222026c05690ab0a92072635981bb88661f1a088c00b0222063c848854900d9044608f83a90082002c0ea875105b64aec48b88b102220c4c66c808e822315ac63a85470c760a42020c0790ea2002c0208111010a159c00c82cb0f8e1a8c0b382c7025901062a280408223159c151409d813a43642a286b3085a3b5a04ec09d0732042c38884e08217151429892e1246d027604e81a9025e3e3204ec0190a8a4b840378d7d02220b447c284390f3a0db47f0406d801601e43a882ef07ee49f4189809d036a433c1cf813500da01bc168825d04c21b0c00c852f0a6e14c42f2406d87ee0bbc04e839f219e06d40368547015e09c400c8e910ac613341a686ad0bca16a452f409d87ee0bbc8488547013a0e9c09d81bb14be1584296810b0bca046426680188377270c1a3411985960aec3e1410ba122151c1fb82ef03f20d342188f930b5a1aca04ed0910a8e0efc1fb82ef015e09c404e81c901b60d34218810b032e1aca057c2cb056e1f0a04ec3bf04e2274c0e486b3086207e203cc00b0ea2027403c81fd046a02bc1de8119022f15242af81168233095c1518e41022902be0fe800b00f21d4405785490abe424408bc06f05a23b5c3e38407245102be0cc809b06be05ec0fe800b00f208d44ff8173023207543ab87ef0702027405e82130ea202bc0478061116e25644b282570546021436081170a96153408f85610bbe06ec30f8c6119e1095e09d85670352177c296834081df15142b186b2815f0d7c0bd819901de0fc41f783e3013607f40058079046a27fc0b9809d03aa084c3a883a9076e1b7c1b28511015d06d609d856707421f5c2ef40af836a006405781a9034610ea0dac35f059610e40d181ff036d03be3a8800b00f207f411a89ff02e60d5c0cc809b05b20d7c0bd811903aa1d5c3f7809d017a084c12b8353076e38d461786df1352379c7c58337011e308c07781b507190d5e04d819103310d4e16c89ff02e61d5c3a8825700c2023a015c6c70055095e1af817b0fde0e0410988b71162259462d8bc7103e0cd419b864b01da06ec46f86c1010a) (ReplayFast.packedGroup 6 0x4c00e4403891e34d437243ff8bc2035c7e743e78c9e236c7e6848b13063a34380422b84562be2009c3e70025076e3f7811f011e03dc16c80bd051e035c2a684b30faa359c05289251092100c1f481db200e0c2413c81f687e306a4200843e87cf18043bc8d210b3a34021e4c40708790e4e48b8921178e21244008c2303f60e4a1dfc36d20fd0e4e0e8820486c704d4910432388fe04ca14bc5691cf50a1e364840480bb11a434a869706660174224427da1b205b2131c39309b617b212fcab50e3e2c1a115cbad21fe340a107c52d072a083a10bc4dd0709083e1f885df027600620e3d1c5147506fe681864b052d05a629685e50bbe29bc2de40378fba260c02c8bc71a0645a401b8b0a82bf119c1c1413795ae153456c401386be004a052cdc30e6901e65db8b4e802b46444e684d28027004c00a8079014a04dc9c340a5802a004c03c80a5270d038613a81ff14d501e603c81fc814b004c3b0815f00261d84010908f201e14bc05280e122423392070d08f074609941df40a58ec2008484780e1070a099426e88bc80f3004c0528079026e2c9c582853d0ec21e4c7bc8747000a13546ed8575251504de3b08021026e057e2b784d509764124297413785e60bbc847900f07420e94297840b04ca006403784db0b4208ba070c27d042e177a03cc0a5002a3d7c03c40c7875241d203cc013037e38c400a80a500f205fc3ee898318b6004c39286ef018e3a6c0708ea102d2192c2968aed052e2c12070c7f116221c6458340c780261d843c9874709aa0f540109001189a0e2c17b908f074233942d0811080f338c40098761014a1e4c1158f2b07aa1d2426a90b1196e4a2c2d085cd0b3e083c1c58263050e097c20c8323003202e40b1819a8027004c0fe40318c2200c2009c0a5002a176c0098b2a805b15343278ceb01f6207446d87cd097e3acc2258510802700b400983e708621f3c3b88f4b0dca0ffc0e8846502fe1f744c28c67065615cc307880d075226bc569402d966200b403c80130d821f2421880e102fe1f744c18c5b1d42192c594852d0ee21b9414d8c3d1246031a070c6c10ee232fc2608b28805b10c43b883e700261f3c01640799662004c1f384310ee21b94232807918223a6c3e887cf0f921dc405289851306319c4678c5b0ae6392c750860f0e62471440683a9071101e63e78771005b00b40bf87dd130a319c1958ad30f9e1dc47a586e503a211944d78d550ae500b617483c919ee2ea430785a10ade00b448e401380262cc2016c15f00dd004e09b80a5002601e4016817f0fba260c62d806d0a16192c07081c5800a3e1a070c52d08621dc414d80e10dca11f438885c30b42179203cc52d05360f940708569020e32b2009c13707ce10c40528079002605fc24a40e9964a2c849c68b28802710c41f3813700f22ca40098ce880f31dc47a583ff02fe1f744c18d090dca38b4297822503ce07146d8870300f235e40744137826e2cc20b0c715156504de09b8b290f0605841b18e4a82c310c43b88160826f1fbc1f384310ee23d2c37284e102fe1f744c18c5b0a2a14b414d8c3d038e248c063864b0ad20e542e98ea11eee40bc09b9232818f3d2c0e387710bca0e142d0856f018e170c24745158fde2bb4590867515a513863b886e508ca32fc26080a51eae1f744c18c5b0fde04ac7508b210fb633da260c2ed05350ffe0f481a687cf005458f43dd8e3a059a1e5cb7b1d0e2de2196c4c106590d8e4d48cef18210a5e4c18bc70d1203b41b1427d8ade09f20b2c2f5139103161e589e0814b07f405287710189029671881651c0a156c40280a50f6a34520b2c1fd02ca156c2968561052d07c662d8bc71c963a7c19a416582ca156c4da41699b7e06444c18c5b178e392c6718b1f164207c4576416582d21dc449c40a58ab620244028d2102ca03bc359856701490f6609d85670bbd05a600a83d9024f2c7c6368b2b164e2c84576882b15a5004e8b5913f02d2049c009435789c20e621a6c52d0ac216da149c54d1032366433a857c851b04cc2ef40fb8cb203ec7ad420f8eda0d5a0f8c3e71d6614420d3c52f1bb5057e0f88dac822314bc088401583fa0d7c00a40e985de43b41a64015963a005421880e9180d005658e8015180d01de16e80768287395c570401588621dc47038f4b0a320f740d3908f05ee203464481431d960a341439061041e005472888dd186103a63b88e071e961464074807f101a35bc149849702be0ffc5fa87930bbe3f1c50187088a23020c7b244f78f2622b48bd44ed96ee1c6459c44d7a26a2cfa265cadf097b1c6456a44bb89aa01cc010c0210276419a258c2190e110bc609a848305e1128656a85e91525125e03f816902be120c2c84495964a2c845948c5d0fb912468e2850a87bb352465b863f07ba10c2241c0731bae177a1eeccb7079215fc3bd848107ba1642230c5831c611176552870d154d10ce0258af8886307f4216cb27084f1c6458e42278cae089a201c1851b29036e11280da87ff01bc644858d02d22032100c21306d2080447886fd0e2e126214bc80510120a5c2f285df18124c621f8c4db0bc90fb614a881b15fa1f3498e43e180460bdc1fb82250e5d09c60118095099609c2023c06f063e043c02343db89aa1d3200dc01b0be50f5626e874686e3365c7d78f1b06e10f4e05b8e10877f)) (q (ReplayFast.packedGroup 6 0x5c2b58af716b6003453384e909e613ec57b82d915462fc407b83f90672377c5bd4037803a2eb43ee898318b613ec1378b0f161647146df8aeb123200dc67543f9803a1aec5ff86e10e761e1c0eb81f68143039400b854100fe13ec22680a106af158422c85eb08aa16ac01c86ad0c3e151c1ab40a18a8215ac38c8b3515de028419887dc8143007416c89d905a61a1c4c289831946258c5e3892f037a1fec1c883a9001a13a454d8bf107c6028421e81b5167e06ac75d82a286c70acc10787631d760fe4135836285ff00740eb86d105fe169c259446b8d5a1ac425285470356121436785928143007435d82d317fe1cec3c0824f1d463edc84880a088ab16ac3c98d970f52388442689d3020616e21b8c75106e20842226c751042210d63c9904a805300a400c44338ace0d12202c74324410ffe2a283c9835603aa172c26b041d09be3a882b3042104de1658018804304e40cd401b803a2f4200bc01b0042019c2fe801703220084017c2e500cd005e00b801b804207f200bc35f0042059c03385f9002600bc010817b044602f40b385d7018205cc309809b00ce0b940cc82d908ce006c09b854b002600740bd816702e602f4111861300ce023c08480d7002e246c1c9899b031e13dc3c741378026007403381730ae63d1c48d826f133638844568285207638fa00dc013003a05cc1118613023e04dc2a6801a86ff181c03342e582ce13ec30342e387ee11548674137802605cc111861306f62f9c08f4021826e00840bf819105c62b7c59d890309f61c4c5c142e3804205fc0c884bd120613ec7264021802600740178f5f05c627b45c490fd16ee2b7c59d87dd11de26144c1898d164e2c446338ca31aca316c5e389430f1e1ff43fc872506be0ea41da87510d262e2c2369057016611a42bd802101ae433c224835515f10b8e2138e4d003a00bc7af87dd130a328c25e80e5016e13b438c8613160e1e3c3fc875105671e4c1c6425780262c648058b00805f00bc12b82898bfa019a13cc3b70c3a03643f14257805e39320edc1351d7600820dcc01d0fba260c02c8c5b1b3208ca093cb21003a01645e38c5b0a9a426470c8d9904f60dbc1aa8aec8073158429685b8805f0d7c0098039005e05cc033809b017a023c06b81270f26059c0dc81910e3a07f411d8e21209622b481d87511c7e01920dcc16700ce3de43034127802600bc04780bd00ce0104093809b007205cc0b3871d0476035c0fe819103aa01942b0852d0372183c6f78d19002d06e616985e50bbe095c6458bf905660d0a093c02f011e02f404d8039024e0d740fe839d0475049e04d80d7002605cc0368064805f00bc09b40d588562c7a017c0130996035401c802f0f26049c5c48aa518c63ef459383af162217bc47c8f0104c2158429685e509ba0442093c0390642132c06a80e5024e007406b819102ca1f744c28c6719460cac4978d63200e14b43ec82d71bd61b441ff8551091a11ac105861b0af500be009801d099603540c8802f13da2e245c28b8b154a2be410885e10fba029c4cb898513060ed41db8ca30656258c62d8bc70f1e02fc6118a6706aa0a2410584c71156205c21a837e805f132c06a8321003a0644072821102ca1f744cb8985076a0edc651878f0c36082c017812681ab00e419084cb01aa04de7688b4c81ab101400984bf01aa2e24552821106c2029c0368b1081ab039406a81278e322a6a06ac01d04220d846af8997130a26341da83b7194633d426b80bf0f1e1b2c017820a8073004c2458191007205cc033809b017a023c0bd811f033207f406a879307ba08ec169904b0f8a3aec0608545035603ac43a818e81d70f041e440d5803a0b6405e811f0a9a023c033828f008207541a881db0966359c40a8c368073004c2458191051e03ac01c8b4d16aa1f7458f8985016e2c2421585f48073004c075848b03220a3c01c89ed171206e45c540398dde122c06a8039067e3bca01cc01d01d61bbc24580d503220a3c07281650fba26144c18ca306562f1c02c8d63125e00e40938aed05b2308c59086d11f7d00e600e8a9f152a426407d80390ce9049e00e828f03221f744c28ca3125e358c4c18059178e316c0b287930226412c3a887190ff210cc59a861b0cea299c01c40e580260392075c6ef091603540c8828f15d22b5c5498ad9159e03dc3ee8f5b1306192c5e391d515a22b4c3c988f904c20e342e4834081ab004c0c8828f01aa03ac5a68b5116aa1d4c38d8abb014e2c24215812681d700740c8828f01d609e45c58b99109e2abc58186bb026d09e600e82110322265c0b287dd076a0edc4c28ca30f1e186c105827903732a945ae8af90a9a03dc0dc4279803a00bc5548a9f10562a52017c7dd130a0cac63380d7200e12342bb8571005d03ae009801d16022e240758aad22e204de16c83fe81ab004c00e8191051e2b9c4e48adf1d162b8c5748ad715262b6409b8acf042203dc84c80d5132e1f747df8d13130a0b8417282e312c60ee438c8279089a1cea245c48b03fa10145698495163d12fe6ee8ef4892b0a3c0bf87dd130a328c5938c67091e3ff454c8b21165631ac2a686bb005d123e0098b2e89170884233839d85a60db41f8839c88cf019c225c3dd047510c609d8257139e0982202cf79022508860288221022500be00e83ff01aa0b7416f802e803b) (ReplayFast.packedGroup 6 0x9bc14a835103aa019c109856b0552149c3c380b1133626744a888b512ca00bc0cc82d90a7a15bc0ee83690692020c2a9855510d2240445583cf03ae401c370830709ce0ed41db851f2582271c6b840b182f60dec293801702e6088c08f8379031e026c137829503aa084c0e9807f0a7a38b40cc4001823e0dec0bd822300ce05cc109856b010a1ae438780010082075400f938d1be226a44d386170c3225446518963002615f45ff820b00be0bfc47590ee800300040c786b9023e0dec0bd822302e6084c2b582950eb61d6436d80b11352269c45a8de7194614a4157886f0722066416c84b30616152c960934707f10e460da818e8003047c1bd817b044605cc10982db016e24944d386050a220aa4293851d0de6023c02a899b0b4a09cc45a800103ae3072137c26f02e50de60bd809b02e6033c00284fb03310a5614a81bd0c1e0b3214ac99518b602c628883e3016106d603f8390816317342024011801a019c225800d002e019c2fd8085044605ec1bc81b5031e0acc1a881d5013613ec0cc816705b205cc10980b1133626544cf8951116a379c2b78c5b0afe00441ee8295076a3eb21eec1731d5a023a14ac0c30416194c0ee40118c2e11bc29f86e109f207440eb845300210776263836507de1492061c2950a4e0f8c3c084c7115a388410582f70686138c81140b185b216540b982130ad615f49548def0a52183c10581dd029626a44d38951116a15bc370830b0162030c470414b8aae074c29385250ca6052a0dac00d0136019c0b980b7117e2a0c4cd88b5183a26cc0e8823b09f606640da880086f3019c0b983dd06e208ea10cc0b7117e0f4c37a880083eb05cc05b89a703ea033c1f18a13033103de1779035099e3a22008c5950ad6004407b820483bb15640e881dd0476081410e8219072a177c2f2811102762fe21b8c2d306e1007600e83e680bb007402e40a5803a0292196c01d06590d4e00e835286070074181434b803a0d2a029c01d00a5078600e81e0852700741494355803a0d520b5c01d02d50cce00e83328167007405941c1803a0702009c01306f1187600e878e818700740614121803a048201fc01d007d166600e85988c3700747d44615803a299a308c01d0d19181600e88848c0700746cc460180263c2202dc01d00b517f600e8e188bf3004c66444ef802613ba154c01d055117d600991708be3004c78b45ef803a3cb22f6c0131d4d177600e85dc87bf004c1ef45e9803a19d2194c01d065109ce00e827285f3007417c45e180264c2a2e9c01d1769173600e8dfc882f004c20b45cb803a367a2e4c01d1afd16f600e8d628b77004c6c645b38026442a2d6c013236116a600991ce8247004c09145a7802646122d0c0132339139600984e48b3f004c6d4459d803a47622cbc01d21f1164e0098a4e8b0f00747df4581803a389a2bfc01d1ba915f600e892e8af300744cb4577802638ea2bac01d1f15068600e81a08ae300746714469803a11a2101c01d040515be00e89068adb007446f44b3803a12ca2aec01d1d41156e00989868aaf0074758453d803a398229dc01d19d514de00e88328a63004c4fe4527803a205a292c01d1031147e00e873a8a2b004c5cb4511803a206a285c013160105ce009817289ef004c57344f380262ab2276c01316a913a60098b9089c3004c5bf44d780262e7a269c0131685132e0098b648983004c324438f803a0e3a1c4c01d071112fe00e873c897b004c3bf44ab80262e2224ac01d0ff1122e00e8734890b00743994459803a1fea22ac01d0ffd11360098aca884f004c58c42b38ab20fe40ed84070a660aca211c75b0cc10b3603f81db07f20b34039422b8a8217ac11585610d621ab40d585451a3a12ac82f8592880b05041fcc36303b6424491083a104ca0bdc03784dd004a01ca1c8c36303b649721b1c5a30ec612ea1abc64b07090d1e0ed83a120ea101c182c3950567136c1c2429d872a0e12006c00d1c9908ae2f5834c826f419c3de87bf0a8a04da0dac1fb040900361af800c827f2c2c8058af2801b00347ca40f783f602d4832400d801a2c9c006842681431f744c2804b816e2c1201bc8e9045d0036009801d0996044c02589ed17120b4c27d8af9001a2ddc01b8b3b06e2178c4cb87dd014e0ed41db898513062c446518c5b178e06f475883550c1e185c1b1827b027e2e1201bc013003a00345bb84fb15f22e244f686ef16ba43fc5d6822b19ce1f7401b89851306263467789971946316c5e380590c8e250c1828e63076a06f467583550a22185c1a3851f13d5003627d801700fe15041ab8013003a005c2a08b3b1712113434384fb18c62be416989ed0ad62d742e887dd132e029c4c2898307520ed45888ca3178e06f45528423001a03dc1f184e3067206d421e81fb054606ac50382048097044c26580e501420b4c14e837109da11e400e84fb130a260c651832b18b62f1c49781bd255214a4307804b05b23ac41aa8c3f04f604fc38c839106c62cfa14ec01d09f6028400b807f175a1f740b289851306263465180b718b62f1c02c8943125e00dc0de87fb0c1e0edc1fc92a9041609ec0258eb106aa0a741b2813f0ca6338c40b83e30a3e27ac5858b6105661d8c75d822f026a10121fcc01d01422eb43ee8985194602dc01b87fb037a24bc4c18bc718b6258c66f84fb02ca)))) (q (q (ReplayFast.packedGroup 6 0x2b4457188030c2617640318985130633bc11e84a90eaa328c62d8653150e11447f9403f807e02d410c403f961216a4213841f13a22c4c58a880301661b044c2898b130605ac6338ca312b2316c329816123ba3fcc4768365040e1c4c15281df096500be000800d0d9a1c943af802f13922b5c27b8ae115a21044401861300c626144c1898d0166319c65188cf18b62f1c4a18a8723ba18143c683a90762020c19d86931156222427a905704b615cc0ce87d30aa2483c09483e321b20e3c1279042805f00043af82d3005e0b6c05a84e909da17643ee89851306233c62d8bc70a5a1814757878d0676222401f852b0f2e1e648338395020e054c2df403f8a16169c3448bc31fde00fa05ac0b7130a00ce2ed87dc805f000458485a9083e200c4a4898508ca319c2bd80d7152d00360178001013604540fe8231010a088c0bd821302e61b340198381001a047c09881d50016007c9c686c11352269c4ab8ca312c614a4024830f02c2122c13d88a312b6271c67884930e4500360198381010a088c10981730ad616541dd8199001a0b640ea800b003e1b040e189a9134e379c2b78ca312c614a4024830f02c2122c242805f1146114c4e38895016a0ce20e1c6c105b218142ab8ff303ba0fbc19d81611336267445a856f12ca3c7c24581f704ee0ed418341618a5201240e14149930a260c6518c5b0a52073a019c2d3010a088c0b9818f016e269c019811f01534e3448c81d50f02031a019c18f02e602dc4d38eaf010a18141d7860d0ad6165402781d50016007c3608ff315060f4c1f183eb133606640478349116a15bc509803308862252027c5590ebe25246e08e07090207d42e1864b004a0a32017c02f02fa013c017800500023e1c0a48bad0fba260c62d80a901d303a40a08a0f0b990526017804d005e00140278f87000205243ee85e715221c5455341498ab2260c62d80e9091e260c62d898519460eec0a48165163a1c4c0f38ae08293178c58e41018c96449a074c1010f02149c32581db042e38fa027c02f02fa00bc002804f009a00047c380e9175a1f744c18ced18b61c54563938d157903a63af807f059a0d8c131802500dd013e0178007005e05f40178005009e037e27487150899013e2148f8705660eec06f89851306013c0748ca318b60bd43a8852903ce15e424a860502c20ed430b85570a261b12074c0011f0e0acc074814883cf14a45c68afb039f0c3c024814b0415052600085590dca1b9c7038481052a2624848806f074a079c1a140df8fba013e2f1823707f900be000802f009e2ba427b8add15b2339c3c081011c35013e0278b31009e123c0178bad0fba260c62d8985009e000405b80df015204c63af834d01d3381c17b40df8b3e052424840b189d216cc7438514815303a4595402f828608648ab8001009e00bc0e782d70162120423f80a90ab20c2c240847f015215649c182cf052a01ba054c2f70ab21d7c05485c31b82419c09880df0dc502c62ac894904fe30444c18c5b224e192c0588cd5026a00942ef40b19b82381c37682f701610b5e1eb80a0805f013c5988001009e00bc2ac8b0505de0d3416b848108fe0c2c17785591b824e0c08282cf00de037c2b242d785de0d3413f87dd1306316c16b875119aa15e409a9149075231ba16bcdc11c0e1bb4058c1d103da02c2027c04f0285096e5678ae109ee2b446df916f07d2200434487250db200fc104825a809f013c10cc4e90e26134a063c75f0a55013e000804f0432031c240847f05ee0d3416b8cd500fe0a521a6c75f0fb237040a0430b99aa0a5609a829485af0b4c9c14295804a120a063c001009e031c581825984fe1f744c2832b0dca1ba466a81d1004a33e4065836a818f00040278219001a0962058c343018e009405840c784fe0dac0a780cb072a031c6d5425984fe1f744c18c5b130a0cac65180010dca1ba43a881d1092a183c1b580cb10c633e41858afb15fa0b5c3c1844e84334c5c0e7c0b7130a1f7421485e3168a2cf410c8aee83870c3c10540b18b4601ba027c001009e02c41dd83f706da0b4c028813d0496086c0a681c304b205040e7848108fe42442e181310745073e50d8f6c81631d7c4a48dc11c0e12042e1813124b9013e98b802f816e261423c400d8ebe013a000c35f069a00340bd81fd00020034033844b039e063c058802e839f003427d8199052a073c08f434d801a0a2217fc5eb0ab215042b0834d14de179214ac00d02e6026c05b88bf0517475404741cf801a05cc04d80b7117e005c00085eb0ab213ec0cc8689100203b40fd85b9040a274c2da8d3d039d00be0068001005e047c00b854100fe026c16984fb03320a540c783d91eee0a8c75187c5097a151414584071f6e006214ac2d902e602dc1f488bf17e2023a017c02f002d09be1fb89a281631e4c169904b0f8a0ffc75d402f8456005c2f585410ac20d34235803880030d7c006800103f900463c980a880030034008811f06f605ec111809b00ce05cc10980170ad600041bc818f04de0a540ea8351005e26a44d38951116a0e1c6518963002615f495485290752017c157820b11d621bc17f86e10162066416c84b30bde0c2c96084750b9e12d477e40b180ce005c2b584fb07ee0bbc11d839f0e3a093c223851e805f003400b8173044605ec008837b023e026c0008379031e) (q (ReplayFast.packedGroup 6 0xec3a881ff0696192c0198b61027e052456c4033987a14b4203801902760e142ef81cd09fe1302016c7dd130a328c0168ad1150e0efc019402d930a0cac62083bf005901363c9875f071a038428b404985a6000400385190b86131427d827f0fba26140248ae9067e2c0c05b8b1b052a0962024c14500021464012800d006604d411782f10bbe057414b40338fba260c62d8985194605940168ad1159e2b8c7578bc3095201243ae402d930a02dc5758149162900363c980c6800f0004006802d000a001c04d817b03fa02f411181730c2608ec04285db00660754005801f0d824164450899b133a265448d895712ca316c78882f90c0a4e3474382a10caa0b0410082d90ae900ce11181730c26063c10986cd009a26a44d389ad1236328c6b2894320b213f41d483b5006501360c7875f044605cc30986cd02a6066416c804d023e078407b8918809b14b40ed804d078242441c584d50f320a72026c52d016200fc1658394800f001c598802d009a0034016800700f2001402980de80b7076c29682f3060a0472029c5d9016a2c12003c02d02fa00b4026802d01be0034016800500f217643ee800100c6071400389851946184c27e83a9050617646338c9f131a250c19586cd0a5200cc0298b8d158a1b7c55380d70a363a92029c6cd01062614651861309fa0ea42ec8c6704de26241cd857b01ae1c54548402d801a00b40bd81fd017a088c0b98613010a026c00085db00a60e0402d81d50016007c36090591142266c4ce899512ca316c24584850c0a246474382a10986047c325865505820dbc29683850bca0b6447f81350b7615d403784e30991016e169822302e6184c04282130d9a1d7c00a819905b2016c08f837b03c2080c29380f787c61e04014405b8ebe14b405883a92122016c25d81d10a1102c629681db007e403c299839510da101c3cc82be802b1d7c11181730c26084c36680f7023e0dec2a680b1135226b4101891b070e250c16e82df0be600c400a4053844605cc3098085013600040c7828505b60ebc05b8c471336267419489a703a225940688eaf0c0a145c0ea801f0d823fcc2ba83eb00a500b600680010d9a00b45c98b5709ae2e0450085f115d207644778803163626144c1898d1662319c65189631aca2f1c4a184ef09fa0a0c1d4820700662e6436086df1d06236447e848d0a9e0b8c5818209066a41940c083f501021e1412985c880671c9434984f109ea1a542b9864b0a9600fa016c02d164a003401680330bb62c7c05a848e823b0bbc179820f0032156c20583a0816b1f7400086cd00c62b4c4c28ca30c2613f4141898318b626344a184690166319c64f8963070235941038b2900ee2cac8a486c10f0602d203bc98518ce1c9434984f51f3615ea019cb250bb61f744c28ca315a600bc24786130b3900be27680b7161100b60068001005e0e0421580331e9a1f744c2898b1306319c651895918b60164062802d16f22b742708b5b057216f484c85fd023a2bdc0a9824916f61b041878e8305260a049b1807682a71d7c058411d8fba260c02c8c5b0c06261465185bd0656144c2f48523046502c61fb811c805b00340198f4d0fba260c62d802f08560e0416980010d9a054c01680b10076020c56c402d9e9a1f744c28c67018a26344a1898300b22f1c62d8ca30e4a1d7c0aa84e9099616cc2c9850b005a0aa419785dc82ab076c30984fd06960ea4325900f0a5e00fa0a9c00d005e10ac0198f4d0fba261463380c5131a250c4c18c5b194600041fb81530162184c031803b09fa0a0c56c8b5f16c20ea41db8049241e017c389819d0429054e1fb898318b61d7c08ec02903b61e0492e91f10a4e135429783568067003408e89a919de00ca08ec02f001a10ac0a9815516f609244f484e115ba2de41e58e7d030a176c3ee898513162634651895919ea16f405f830f055e082c44781a5023a2bdc16c85131d0612740d9c48d041233c208ed03515462fdc08e41558856054c2708add16f200043af85db0fba260c62d8bc701ee2bdc28986150b2a14b40ed861107c600a43cc8395041e070c01f402983b647c43a4874707160f5413584db078200a207bc75f05320fdc07b82e3142606cc82182712121054e2ca82d300021b342ec87dd130a262c4c1895918b62f1c0a9853109ee13a430281550a2a1b047438ff30caa0f8c001850b05b2186c19684b3069233c42a788f30e261262001c52d01ee0b8c5098003212105564c689431306316c2ec875f0a5a076c0aa864b007e177c0e1c38509fe42420aac52706961e0430782e50e91054e4c689431306316c4c58959130a328c63385d90b2a0e0416990590c26327c2968751016613f4234834b07520a0c325803f05c6020c5718acf15c21b047f980490a260cb41dc834919e205544798713088a15ea041c9851946416430984fd050617644c18c5b131a250c23480b318ce327c4b18d65040e079c04186c10f063fcc05ace8302920584160854f11fa0a842e440838bb2327c309869315fa13d482b85130af6035c224403f83b60e1426e84db05ee07e2017c00d007e00bc7a687dd010602d456b84f7025300ec56c40b59e9a1f744c1805918b60b6c05a84e9099616cc27689710a4e1bdc2c340839612109c01d8b0a807f2b7427080b5161d00be006802f007e272456b84f715c2) (ReplayFast.packedGroup 6 0xebc16d86870066066404780d700ca0ca43a8800b0c1e00aa019c0b7134e22fc16d83e907a615fc7598610802300340088219028639dc019404d930a03f2008c143001a00442479317016e00764c280528023050c10c800500221584006801d009a014e19087dc809b261405b8f86803b001400082d3009a1d4466a855f03561ac42e0801d0fb90136169904b0f660aec19080510fba092c123898506da0744195802f016e36fc6f58a96805714b42b082c70bca29bc26e85bf020e09a40824011801a00043af8cba801b00340fe9157001a0014000801100562ca4024c7150e262ae2015c54100fe0bfc19887dd1306316c098802b19aa04d408085de8057150403f83d9029e192c2b1852700321e045e44011801a004419887dd15a600ac2474011801a00142a0800100fe15840a885410bd615840b4400d800a000411580490022063c0b9809b02f602140b3811f016e22fc096800d05160662008c011043101262a082cd005a0132008c00504560004008804d028600ac024404d8a8201fc1ec804b00320b2c1e4840719aa013421281a3087e10e415b90910d561a84240850f09a20442026c04b0a8201fc1ec801905960f241fb82ef19aa01342a38481015e48f42c8404da12201bc12e84708097150403f85450ac64b842f28cd5099a042a024c7dd017610242e884ae806700ac3ee4011800a08ac2a08001001a004419887dd130a00b40198b1b016e2ba2019c98318b600ac8b78ad0805b0b4c26c9091036e33540d580ef01d500ae4c280b7262d0076053926f0459004626c854100fe001c21985c2801b0b4c26c854106da00340d581ba801b03bc86c843e800f1d7c09b4005802207f400881730446003405e861302f6026c0008007003a00140c78083012e002c08f8f4d06f641642a68ded133626544cf891b070e316c4a185f313be180c154831100b900760b98223017a184c04d821300021b34026800b20b2266c4cf891b1286007480580330332047c7a682d90b9637b424d8934803b026c0b9862100c9003600881fd000200440bd8007001a00140248063031d003603f80010a32026c0b982d30b8613ec0068025033200ac1bd80cf05e2063a008c011003a2c92008c01d166200742478007005a176c3ee8985003a012c0088b1f004700ec59040118bb6008c5698165130a328c2cb87510022014a011c52d00b60f942b48022805b00b400e848f054e0004003802d009201fc00e8077175a1f744c289831946316c9b28e2d02ca2b4c595816102962bb203bc07f000e00b4002801d06ea0b5c700402d803a2cc4003801d005a123c2ed87dd130a0004366804b00ee2b4c2ed87dd130a012c03c80b102ca037c0598b2a8163176c3ee898300b2316c4c28ca31a2a0bbc5d880b51eee35e427e813b19e501e63ee8985194614a44c18f7901aa05943098127076a13f203bc5db187a14b453f8395003238b409d85df070a183c27f84c1028a2b4c4c28ca3037a13f41418165163e01dc029caed02922caa025cca30b3a2b4c309802e805b0074598801d091e000400385190b86009403f801d00562eb43ee898318b600b407482f0805b2eb43ee898500962b4a015c0010a32170c012807f0059007600e8b8113d2138456e8001000e00ac2ed8b4b0fba26144c18ca3016e316c5e380590b7a2c3c0298083012e2dec5ad82b9061e180c119835501622bda011c13b0326008c1ac405389c2176c3ee8985016e2c3c5a58ca30b7a260c5e38c5b13d201348058b7b00662bdc1878b5b05720d540dc402b803a2e040038001005600140248063161d00ae03f80010a3227a42708add05a6170c27d800d028a09fc0128af716f61f744c28983194602dc62d8bc7061e2c3c30a813505e2177c32580c2803b00ac27b84d70a620004003805309da176c3ee89851306316c02c801d000a109c04180970a2a132c2d985f50b2617f429d82a90c060da416082d9038203e42f783ce803b176c3ee898300b22f1c62d898509da135c29882d3009a145400e8257084e0d5416c8033099617d42c985ef06a607042fb403394fe0e54019401d89da01e400e84ca80f314b40df83bf0a15014e01584d7000e000426985e30fba260c62d8053000a0124031842680a701fc000851905a6170c27d800d004a142c01684cb12a60bc4213402d987a29fc1ca8345003100ae0008007005a014c04180790bb61f744c28ca3012e031c5ab85f115d22e64427891d09fa12543aa8301050600ac25940c78bb61f74063812915ad031e2ed87dd01ee031c0b280df016702cc07040f796a200ec5b040e1829236440b540dfa43205248f540c78bb61f744c1805918b6261465182ef07ee02d427e83a9219e0e7c09d81ad1eee0f8400c870109460d0a05ac61323d616b44ee8ce70c9e14ec3c081d30e02060474940b19c5a14bc11285b0812f30f41568407067a02442b4803281071e4c3af838c80f300b400080070092014c031c07f06ea025c66a802505e1014e016800504bd012613a89890a2d00b600080070092176c3ee8985130626346338ca3178e01644a1802d16ae17c4574833f108213f424a8d65076a081c5cc8b1b0ea21d5480581ff1606014c500884f16ce05dc0e085ef0b35014e1648032805b00042ed87dd131a250c4c18c5b05a601340168381201610ac0b2861300c6))) (q (q (ReplayFast.packedGroup 6 0x24002818f05b60ebc008817102ce007430785410abe02f466a8029023e1714275854d01a203640fe8173031e0ebc16d8213001a002c0ea84551336265448d85750ade31146588286805309840b980b7117e00cc35287c705a207f200ec0050022159c007817b0012023c00e802f0012003c0b9809b031e02dc45f817b011e0014008801d023e47540cc800103fa00dc2b3800d005206a420085b10d6208947b3832708fe161403a8c14803b159c0b9809b031e02dc45f83af05b6000429680330bd602f406b830903fa22c4006801d03523114359819914ee151c1f48125030e32f41cc40338a5a099c01c8507033100be11a81fc8023003c0c7800100120014008855f19aa0a8c0fe401180123ddc0078173013602dc45f817b000a023c008819910ee00640b9809b016e22fc0008545187a158c08f91d503321c0c68a88e90e0208941cc84a30266202c0f98c148023249c400400f80020024002800f002200bc2b3813b006e0f641c2854100a500be0088f77006e00cc2a0855f04c200bc66a804d058a006201bc52f00fe34f402540339eee004401980370031016e10e8b32806715142b180330bbe146409a880b00dd014e2af89fa80970cdc0254037806e335415887be809b004404a85450ac6012c019880b04c1012e297845f044a1eb2019c5df0bca04d44fd402f9eee004419b802f003208740ff8dd319aa3cdc2af822e805f15142b1802f01e20982017c21f0bbe04d466a402b802200ac01681a90ace0fec09d843103360bdc177810c805b3ddc01681ab005d00b67bb802d005f33543de87bf0a8e3d02016c55f078203bc0ad402b8a3201fc2a0804b1c5a42441ec84071eee006404382cb034610e2008c5610a5a30f400882ad005604ec1ec83590abe1e4c3af838a8057260419e4011802230f4296856114fe006409d83d9070a157c130915319aa3532008c52d0a8217ac2568588801f003c26b8ae9163602dc4c28b4513de2aba007c009000a003c0088ad315b22b4454985d513062f1c8ea8acf073a0b0a008c6870b2a2a4c25087dd1306316c5e38011003a2b4a008cad11b7e2b3c1f4861b01e61842007c009000a003c2478011000a00240078331014100460028009001e123c00280090a5a158400780110142170419080390a82187c2ef40118a5a0f9413385c10141003e3438001001a003c00885310996109c01584ed082e134c279871f089a13ec28585a70726276c2f085a1075a0eac23685348057132c00085190a82134c2e884f30e3e113427d85c30a1606ac8ea80ef1186244c014864b0ace3bf47bb858b003100a62a085190b8606ac07785c314fe00640978399194a23a47fc87108023003c008804d0022003c000800d0d0e1b346338ca312c602dc01780c50b7a2c548888b0b017e0c3c2e38fcd00be0abc10581b913062634475888f00fa02043c48c5b19ea006c0ee8e7d15d60a841ce8ab5152e31ac08d802c8023003c008833118ed0046000800f065602dc6208b07161617443ee80111b7e2bac019898318b62c2c29e8059178e2c1c2e8800d162a146416985c3028a06ac54b9169136e0ce411381fb03ba2f4c36f822c80232c1c1ce8032801f000400685610a5a003c21384d3003a142c00888b1178e1a24400871f01da07ec22685bf0e06136410284a5197a3ddc0f681e5027209841cc40118002007428584d3002213b461e852d0e3e11341698a7f003206a427985f900c207441d4843d00ae385a010c71f0899007661e8561073a0f9486c82ad0352041c7348020801f00441908c7700021a1c008801d001e1654651832b016e02fc18785bd1882103458382af0fba223c4c1898d18b62f1c67a801b00522bac30a83550c220f8c01580338e3e2ad2015c4d905a6170c0d58d5b17d100a61ce8ab502362a5a00ec02f003900462b085410bd6399c2d580390d6202e40d580a2801f1654000800d0d0e145458a8b3f00662bf438f839d158d003613a875f1c2a1072004c00d03fa00340428009000a00040148011001d00360048005000200345988b93005200445dd400d80120014000800d15a62b840148011082900360048381001a00ac029805b1652123c58f89d516420954595854d21323f343608783034226144c589830b0e328c4ac8c5b00b20b7416f85bd061e0a4c10581c919e1016e0158b290056123c006802b163e016c8568a9880b70034004802b00a62c7c036898318b6449c4c28ca30b7a2f1c4c5895913aa2bb4595914905b20d5405f830f1d0612740d9820a80a7001400080090056014c0068b1f051e1f744c28c6716422a644218c6a80a71d7c0ed85610a5a177c1c2860f0a92157c13084dd0716099417b878102f20e9c1d483e306ee170c091402b801200140008029002200ac676402d982e11dc36384be8057000400280090052004402440298ebe076c16a8407005247c4833852f07b2152413182608023136401690910abe335408b400981fe0034002801102e6084c04d8085017a063c16d80b7124a25544d381fd02ce00ac08f854d0b8a124c48f827900120754005801f0d8233c4052856d053e094448b8503196209ea003c2d3000d0026000875f013605cc05b89a7001214943c0904b0e921d1c4c491530dd500261f48009033208ec169836d000f0fc4003402b817a165404d818f02e6) (ReplayFast.packedGroup 6 0x330c66381e9039633543b987e4800b001400e803309a6135c21380450a16169c1708021000e13b401b8d24800f000400e80490072146403f806f01c600942c8847f000e125c175402189a6013c0104045800200cc00284d30b06008201bc1f1130500ce002801581ca12aa002c35f0066005400e8005008a012c19087dd13062f1c01b80050b1e2c7201bc0010072160c65f8baf03de3a6c66a91531746015c01b8f771ba62bb445681fb1d01012e00281211ebe354a022c0010066005400e8cc7007200143a88cbf0dca454c02083210fba260c62d80451d362cc400086e5197e14943c08f550e060f3481b8228808b00e413086e70dca02740444041a14a20ea01ec31b00010056000807f003a00cc01c80490a3201bc07180250b22163423f85c10fba2614651800703d20bac37383a90ea21162003c001216204cc0648ca50732067c777819719290016019801d0092012c0028001009a33540d583d1007209846638041008a002c0778019059610f41f183410c9639dc3ee898318b62f1c02c83ed00a50016000804b1ebe00740198cc7008e1f744c28ca3000a018424a40058002012c7af801d0066331c02387dd13062f1c62d8985119e319c02487510dca017402f846509ca001c88280150eae1d5402a8005007a0fa43448bc314f60ecc2b8878903061b1201ec009161200f458540558002331c023804900aa16a2029c001198e011c01c8261008201145b3884f009a33540d5847306810136372915300a5011e000804f1372137c026402b80020d9c01584010875011602785611a620114029839902663352020c041008d0186019801d13062f1c62d86010b5201742f688011d3e2f0a02fc00100ba1b948a98cc7009e30f469884031ec2121c055405d8002331c0d340558ea21b948a980530c1e18048f587f700aa17b41f48bc305c21ca41c4405580021b948a98cc70a5e0154015824501ce0e640cf867f032e10da015c0010dca42ac69f847d0f7a1e740158f7680ab00041b382e7187a02640b640538dca00e41518567035200dc790806e809f0c74000404d8452024429082391a59012e00e80330027000428c90ab007201bc07182eb028203d400980250b22163423f90b1026604f40648c3d0b5e0f0a024c0391efa09d2019c35f006610b2023c00105ce0d9c05682910ace158c20940338066044a022cd31194a151c28086b303520a8a020c0010ac214b41738367015a1acc0d48f77008205b483484cd1c6d010686181b080670004169801d06e601040198211077e0c843ee8579130a0ea4651861d008a43f438c923a808b196c33b8051035210840a34041822601141988d530066084422c83a9008101160008045133633bc3ee811305a60144020827f0632150473340458066084422c83a902260106000818b003900ce0898045003a1e4c1af8f79067e106402080471cee00cc3ee898318b615743258312808f00043c9852d0e0222b453f8e21109a42c41ca8103027216e40cd80c90bbe1a9c0b1404180021e4c03f80411d761d9407180250b224064410845714064032020c00100821e4c3a3874907aa3cdc85884b1201a022c10e82ab140501160898001003a0dcc1698faf086a1d940288c8f1bee280c60284dd01b9010e000852d0f2629fc7108d97115a213485881030272010a020c0010a5a1e4c34088ad047d00ee000852f03c63f5a01cd14d000100de1308567041900ce5988bad0fba260c62d812b0ab9001e581800715ed00be04f80008057011421b4029955e2a8c54a8953153d007e65f8000803b00444be4017800201ac03481ab07a2011a00ac0c513b9004e00980010a8201fc0d583d101c605bc2c882eb0645004e0008cd51fd100460008e4d063a0124676400f80024534037400d9bb60002005c5670469002617d8000800f2bcc01d8af080070f64163801880030004001817f03f9000e00380010006064427d83830bfe026a003c0010006064427d815e80070d7c0008191069e000c005809b011e0d7411d81fd05a6003400384d9023233541ef81ab21b2055c2204003800600040c8800b02e6026c0bd80850446047c1bd808f00aa0d7411d81fd0012003c05e80d70c2636dc6e78917031e316c00a938d03a9003e169808502f605cc0078ca312c602dc0c7813103aa010400f845905f20ea4923400f823e088c0bd8173134e02a2004c09b000202140c8801700ce1c3c03386b90ad607f410981730012063c0da81d500824e344d38ca306060bf400940098d720b6c05b83af04e624fc4d385110a6e116c28e88e7133601ec4a888b50ade15541f981d70dc20c3406984228007000c00481fd013600040c8834f011e0d7411d82d307e2003c11580168013050c000834f000605fc0c8815f05a60fc4004800f89b2014410d853913a6006403785450abe4b82001c00b02f602140068001069e064404d808f06ba08ec0fe82d3044605cc001841b001e02f4309807103a22a02007c173016e269c7578605075e0b6c04785950ad6013c0ea804100a21b047f98459029a0f8c1f5899b03a2284c1b488b50ade0c3422180cd11250036144800b828600041b0800b154d000e1fb8002801700041b0871315350026000836108b900061af8000800b354c27e4001800a0004004800f001600ac0fe400b801e05ec04d81730002)) (q (ReplayFast.packedGroup 5 0xa6c00d400d8002006477d801d002a00f400787dd130a328c01c8077000a01140208751092a0a6c006400f800a005400e8083004601dc034803900be04d41a18cd5093e003a00cc01500ee017200ac1130003000400c8c15000a007c3b98059006a039c01480710072438402f4001800210b2006c32118220054300400180ee004400080110076001400e8051191e00bc8058023008a00340ed8435007e012c0328ebb09121d0c770885708c600da000c0050046011402b804701ce0002001c0030009006e3658c5b000a011458f8aed16562a6459085fd0b3203ec0ee86df1116116400d83a900a6400a00ac015163d014e0658072806b006400f824119aa014c02c4003800600d402281db02ea000a03bc00500eb011403f87d88003182c000407386fa0002038c68f000101be0d780008013002411e406d815a0002035c2ed000101a6663800080cb41740004063811a0002030c1eb0001017e91c800080b34574000405798b2000202ac3670001014e071800080972f14000404985ce0002023c31f000101161748000806b0f140004029878e0002011c3bd000100660f7800080230dcc000400384c2000417481db0022000a00ac0231649000e2978073000613540ac40118002076c136900f208e1d8c1ed400d800214b41de82e9068d00161af8005001a00d400680051df6000400c800d00220b4c00a8051035e1f143e38f770066023428681a9021e3e4a010c00b1eed00560008011009e00141a7802f05a6006400680151f6645640108051027a07ac12680251dbe184c014861d037a1d4421a4029800a3ecc4cd8995070e316c0e3871900520d6c57740258002131401285a304850096000832500de0c5c012858c806f29cc0004019801a001477d8001002200141a7804f05a6006402881af00b609343e287c713a61e4c7bb8577085e332a00cc005001a00441a7802f20760b4c0288c8f00b609340138109008a006401b903b137a040a022c4a7072a16da01bd03b0c11009e0008045004e0c546a281950312219a013c001011a40ec1698325006e009c00c86ff020611ec2688462808b000481d804521620c5461e84a5003216fc70b818d10cd0116000808d20760b4c19280270dfe0e5a013c001006e40ec45687c1011614140138590806f1e742a187c0805f3b14000400d80220014006802f0e710036006805d04420042006c011006e00141a780db0282003201bc011000a0d3c01b809307c900de00082e704f900460028011006a004401b8739000900de000801108c100ce00090ab2556196c21082bd081d008657b835b154500161af8004800f00044dc804f008e) (ReplayFast.packedGroup 4 0x40fe800d00220014003800102f6000400480050332003c05e8013023e1534001800d0022013c11d803904c2013466a81ab0682023c005864b1c1e00b40c74009801e0c82002c01300060034008800f009201540368069002e335415181a90055000e1af8001000a000c00780bd0446184c008817b0026047c1bd8f4d0a9a174c0048581124a24fc48d82a90c0625c449a803109720cca009c00d0022013c035829a802300040fe800100ce004c00a816700a2181c007800d00220b4c03780610f8a098401040158002004c0b3837f001a01442b0801105a601bc03087c70f8a09847bb81a91ff1004e0008003000a0d7c0bd800f017a088c30981670182175c009811f06f60ad448d8008802700040b380670c0e000c0008051001e0304111835f02f6019c05e800d00220b4c1b88043049a41641a881d1096d003e00081fd001a004c1af80750002119c000800f03fa003416984fb00c6412c3e385470065003e007800108cd003e00081fd001a004416984fb005e014402d8c8f00c20934013813d0049003600081fd000200340278114801b000414440058002084a001c1730003003c247835f00020a9c00c8efb003a005401e800f001a000c34387dd131a33d44c189851946319c03b8005008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h45 h52 h58 h59 h64 h76 h100 h113 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3184 u58 58) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3937,Z903,Z903⟩,Z1566,Z2307⟩,⟨⟨(R u7 Z297 7),Z3439,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1076 6),Z4005,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2431⟩,⟨⟨Z512,Z3670,Z512,Z512⟩,⟨Z1275,Z4075,Z1275,Z1275⟩,(R u70 Z1941 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4146,Z1428,Z1428⟩,Z2154,Z2806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z3955 u100 100),Z935,Z935⟩,Z1586,(R Z2353 u45 45)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1124 7),(R (R Z4023 u45 45) u76 76),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,Z2468⟩,⟨⟨Z552,Z3715,Z552,Z552⟩,⟨(R Z1319 u122 122),(R Z4092 u32 32),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1978 7),(R (R u52 Z2668 52) u56 56)⟩,⟨⟨Z752,Z3879,Z752,Z752⟩,(R Z1477 u125 125),(R Z2193 u59 59),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3331,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z988,Z3973,Z988,Z988⟩,(R Z1639 u128 128),Z2374⟩,⟨⟨(R u65 Z405 65),Z3575,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4040,Z1163,Z1163⟩,Z1821,(R u57 Z2499 57)⟩,⟨⟨(R Z628 u69 69),Z3760,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1362,(R Z4110 u100 100),Z1362,Z1362⟩,(R Z2034 u56 56),Z2730⟩,⟨⟨Z814,(R Z3903 u76 76),Z814,Z814⟩,Z1510,Z2223,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,(R Z3989 u32 32),Z1035,Z1035⟩,(R u65 Z1684 65),Z2411⟩,⟨⟨Z457,Z3625,Z457,Z457⟩,⟨(R u57 Z1229 57),Z4057,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z668 70),Z3801,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4127,Z1391,Z1391⟩,(R u121 Z2102 121),(R u120 Z2781 120)⟩,⟨⟨Z868,Z3919,Z868,Z868⟩,Z1533,Z2239,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,(R Z3943 u76 76),Z913,Z913⟩,Z1571,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3446,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4011,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1745 u100 100),Z2436⟩,⟨⟨(R Z521 u76 76),Z3689,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1292 u58 58),Z4079,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1949 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3861,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1450,Z4151,Z1450,Z1450⟩,(R Z2164 u122 122),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3262 u123 123) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3959,Z945,Z945⟩,Z1618,Z2359⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),(R Z4027 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1794 u100 100),Z2476⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3721,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1328,(R Z4096 u32 32),Z1328,Z1328⟩,(R u71 Z1993 71),Z2704⟩,⟨⟨Z775,Z3883,Z775,Z775⟩,Z1481,Z2200,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1001 u116 116),Z3977,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1649 1),Z2381⟩,⟨⟨Z417,Z3582,Z417,Z417⟩,⟨(R u120 Z1196 120),Z4045,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1874 u5 5) u45 45),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z638 6),Z3771,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1372 u123 123),(R Z4114 u45 45),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z2059 u100 100),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2227,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3412,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z3993,Z1043,Z1043⟩,Z1698,Z2415⟩,⟨⟨(R Z471 u76 76),Z3635,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u121 Z1249 121),Z4062,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1914 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,(R Z4132 u45 45),Z1403,Z1403⟩,(R u121 Z2109 121),Z2785⟩,⟨⟨Z880,Z3923,Z880,Z880⟩,Z1547,Z2243,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z923,Z3947,Z923,Z923⟩,Z1576,Z2340⟩,⟨⟨(R u71 Z311 71),Z3479,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1099 70),(R Z4015 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,Z2446⟩,⟨⟨Z526,Z3701,Z526,Z526⟩,⟨Z1296,Z4083,Z1296,Z1296⟩,Z1958,(R u52 Z2651 52)⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1456,Z4156,Z1456,Z1456⟩,(R Z2168 u122 122),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3319,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3963,Z951,Z951⟩,Z1625,Z2363⟩,⟨⟨(R u1 Z377 1),Z3563,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4032,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,(R Z2484 u128 128)⟩,⟨⟨Z612,Z3743,Z612,Z612⟩,⟨Z1336,(R Z4101 u32 32),Z1336,Z1336⟩,(R u71 Z2000 71),Z2713⟩,⟨⟨(R Z791 u76 76),Z3895,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1490,Z2209,Z2850⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3372,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1013,Z3981,Z1013,Z1013⟩,(R u1 Z1656 1),Z2389⟩,⟨⟨Z431,Z3593,Z431,Z431⟩,⟨(R u120 Z1204 120),Z4049,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1883,(R u52 Z2545 52)⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1377,Z4118,Z1377,Z1377⟩,(R u57 Z2074 57),Z2753⟩,⟨⟨Z845,Z3911,Z845,Z845⟩,Z1519,Z2231,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3422,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),(R Z3997 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,Z2420⟩,⟨⟨Z478,Z3645,Z478,Z478⟩,⟨(R u121 Z1257 121),Z4066,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1921 6),(R u52 Z2595 52)⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,⟨Z1410,(R Z4137 u45 45),Z1410,Z1410⟩,Z2135,(R u120 Z2790 120)⟩,⟨⟨Z889,Z3927,Z889,Z889⟩,Z1553,Z2261,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3233 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3951,Z928,Z928⟩,Z1582,Z2345⟩,⟨⟨Z315,Z3495,Z315,Z315⟩,⟨Z1105,(R (R Z4019 u32 32) u76 76),Z1105,Z1105⟩,Z1768,(R Z2460 u64 64)⟩,⟨⟨Z534,Z3708,Z534,Z534⟩,⟨Z1307,Z4088,Z1307,Z1307⟩,(R u7 Z1971 7),(R u52 Z2661 52)⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1466,Z4161,Z1466,Z1466⟩,Z2181,(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z88,Z3324,Z88,Z88⟩,⟨Z972,Z3967,Z972,Z972⟩,(R Z1635 u128 128),Z2368⟩,⟨⟨(R u65 Z396 65),Z3569,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),(R Z4036 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1804,(R u57 Z2490 57)⟩,⟨⟨Z619,Z3754,Z619,Z619⟩,⟨(R Z1346 u59 59),(R Z4105 u100 100),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2724⟩,⟨⟨(R u1 Z802 1),Z3899,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1502 u32 32),(R Z2219 u123 123),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3378,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1025 u5 5),Z3985,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z440,Z3606,Z440,Z440⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1890,(R u52 Z2553 52)⟩,⟨⟨(R u6 Z653 6),Z3789,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1384,(R Z4123 u45 45),Z1384,Z1384⟩,(R u121 Z2093 121),Z2770⟩,⟨⟨Z856,(R Z3915 u100 100),Z856,Z856⟩,Z1525,Z2235,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3432,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1065 6),Z4001,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1718,Z2425⟩,⟨⟨Z490,Z3654,Z490,Z490⟩,⟨Z1263,Z4070,Z1263,Z1263⟩,Z1926,Z2607⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1419,Z4141,Z1419,Z1419⟩,(R Z2142 u58 58),(R u120 Z2794 120)⟩,⟨⟨Z897,Z3933,Z897,Z897⟩,Z1562,(R (R Z2274 u76 76) u100 100),(R (R Z3179 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3204,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z3938,Z905,Z905⟩,Z1567,Z2311⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3441,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1077 6),Z4006,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u100 100),Z2432⟩,⟨⟨Z513,Z3677,Z513,Z513⟩,⟨Z1280,Z4076,Z1280,Z1280⟩,(R u70 Z1944 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3858,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1430,Z4147,Z1430,Z1430⟩,Z2156,Z2817⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,(R Z3956 u100 100),Z937,Z937⟩,Z1614,Z2356⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1126 7),(R Z4024 u76 76),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1784,Z2470⟩,⟨⟨Z553,Z3716,Z553,Z553⟩,⟨(R Z1320 u122 122),(R (R Z4093 u32 32) u45 45),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1979,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R Z760 u32 32),Z3880,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1478 u125 125),(R Z2194 u59 59),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3333,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z3974,Z998,Z998⟩,Z1640,Z2377⟩,⟨⟨(R u65 Z408 65),Z3578,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4041,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨(R Z631 u69 69),Z3762,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1365,(R Z4111 u100 100),Z1365,Z1365⟩,(R u120 Z2040 120),Z2736⟩,⟨⟨(R u65 Z821 65),(R Z3904 u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2224,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,(R Z3990 u32 32),Z1037,Z1037⟩,(R Z1687 u113 113),Z2412⟩,⟨⟨Z466,Z3629,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4058,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1905,Z2586⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4129,Z1395,Z1395⟩,(R u121 Z2104 121),(R u120 Z2782 120)⟩,⟨⟨Z873,Z3920,Z873,Z873⟩,Z1534,Z2240,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3208 u125 125) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,(R Z3944 u76 76),Z916,Z916⟩,Z1572,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3469,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),Z4012,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2437⟩,⟨⟨(R Z522 u76 76),Z3690,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R Z1293 u58 58),Z4080,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1950 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3862,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1451,Z4152,Z1451,Z1451⟩,Z2165,Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z3960,Z947,Z947⟩,Z1619,Z2360⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u71 Z1139 71),(R Z4029 u76 76),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1795 u100 100),Z2479⟩,⟨⟨Z607,Z3722,Z607,Z607⟩,⟨Z1330,(R Z4097 u32 32),Z1330,Z1330⟩,(R u71 Z1994 71),Z2706⟩,⟨⟨Z781,Z3884,Z781,Z781⟩,Z1486,Z2201,Z2846⟩⟩,⟨⟨⟨Z161,Z3341,Z161,Z161⟩,⟨(R Z1002 u116 116),Z3978,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z421,Z3583,Z421,Z421⟩,⟨(R u120 Z1198 120),Z4046,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1879,Z2511⟩,⟨⟨(R u6 Z641 6),Z3773,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1373 u123 123),Z4115,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2064,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3908,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2228,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3413,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z3994,Z1045,Z1045⟩,Z1701,Z2416⟩,⟨⟨(R Z473 u76 76),Z3641,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u121 Z1251 121),Z4063,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1915 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3818,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1405,(R Z4133 u45 45),Z1405,Z1405⟩,Z2117,Z2786⟩,⟨⟨Z882,Z3924,Z882,Z882⟩,Z1549,Z2250,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3225,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3948,Z924,Z924⟩,Z1578,Z2341⟩,⟨⟨(R u71 Z312 71),Z3483,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),(R Z4016 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2450⟩,⟨⟨Z528,Z3703,Z528,Z528⟩,⟨Z1297,Z4084,Z1297,Z1297⟩,(R u7 Z1965 7),(R u52 Z2655 52)⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1457,Z4157,Z1457,Z1457⟩,(R Z2169 u122 122),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3320,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z954,Z3964,Z954,Z954⟩,Z1627,Z2365⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4033,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1801,(R Z2485 u128 128)⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,⟨Z1339,(R Z4102 u100 100),Z1339,Z1339⟩,(R u71 Z2002 71),Z2721⟩,⟨⟨Z792,Z3896,Z792,Z792⟩,Z1491,Z2211,Z2858⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1017,Z3982,Z1017,Z1017⟩,(R u1 Z1658 1),Z2390⟩,⟨⟨Z433,Z3595,Z433,Z433⟩,⟨(R u120 Z1207 120),(R Z4050 u32 32),(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1884,Z2547⟩,⟨⟨(R u6 Z648 6),Z3780,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1378,Z4120,Z1378,Z1378⟩,(R u57 Z2078 57),Z2758⟩,⟨⟨Z847,Z3912,Z847,Z847⟩,Z1520,Z2232,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),(R Z3998 u45 45),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1710,Z2421⟩,⟨⟨Z480,Z3651,Z480,Z480⟩,⟨(R u121 Z1258 121),Z4067,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1923 6),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1412,(R Z4138 u45 45),Z1412,Z1412⟩,(R Z2138 u58 58),(R u120 Z2791 120)⟩,⟨⟨Z892,Z3928,Z892,Z892⟩,(R Z1555 u32 32),(R Z2270 u100 100),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3234 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3952,Z929,Z929⟩,Z1583,Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3500,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,(R (R Z4020 u76 76) u100 100),Z1110,Z1110⟩,Z1769,(R Z2461 u64 64)⟩,⟨⟨Z549,Z3710,Z549,Z549⟩,⟨Z1312,Z4089,Z1312,Z1312⟩,(R u7 Z1973 7),(R u52 Z2662 52)⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,⟨Z1468,Z4165,Z1468,Z1468⟩,Z2185,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3325,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,Z3968,Z978,Z978⟩,(R Z1636 u128 128),Z2369⟩,⟨⟨(R u65 Z399 65),Z3570,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),Z4037,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u52 Z1805 52),(R u57 Z2493 57)⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,⟨(R Z1347 u59 59),(R Z4106 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,Z2725⟩,⟨⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1505 u32 32),(R Z2220 u123 123),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3380,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1027 u5 5),Z3986,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1675 65),(R Z2404 u45 45)⟩,⟨⟨Z443,Z3610,Z443,Z443⟩,⟨(R u57 Z1223 57),(R Z4054 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,(R u52 Z2554 52)⟩,⟨⟨(R u70 Z661 70),Z3794,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1385,Z4124,Z1385,Z1385⟩,(R u121 Z2096 121),Z2771⟩,⟨⟨Z858,(R Z3916 u100 100),Z858,Z858⟩,Z1526,Z2236,Z3052⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3433,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1067 6),Z4002,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2427⟩,⟨⟨Z493,Z3656,Z493,Z493⟩,⟨Z1269,Z4071,Z1269,Z1269⟩,(R u70 Z1935 70),Z2613⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1422 u76 76),Z4142,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R Z2143 u58 58),Z2796⟩,⟨⟨Z898,Z3934,Z898,Z898⟩,Z1563,(R (R Z2275 u76 76) u100 100),(R (R Z3180 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,Z3940,Z907,Z907⟩,Z1569,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z301 71),Z3443,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4009,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u100 100),Z2433⟩,⟨⟨Z516,Z3684,Z516,Z516⟩,⟨Z1286,(R Z4077 u32 32),Z1286,Z1286⟩,(R u70 Z1946 70),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z706 7),Z3859,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1431,Z4148,Z1431,Z1431⟩,Z2158,Z2819⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3957,Z939,Z939⟩,Z1615,Z2357⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),(R Z4025 u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,Z2472⟩,⟨⟨Z580,Z3718,Z580,Z580⟩,⟨(R Z1321 u122 122),(R Z4094 u32 32),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2700⟩,⟨⟨(R Z763 u32 32),Z3881,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1479 u125 125),(R Z2195 u59 59),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z999 u116 116),Z3975,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨(R u65 Z409 65),Z3579,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u120 Z1193 120),Z4042,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1858,(R u57 Z2503 57)⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,⟨(R Z1370 u123 123),(R Z4112 u100 100),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u120 Z2045 120),Z2742⟩,⟨⟨(R u65 Z824 65),Z3905,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2225,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,(R Z3991 u100 100),Z1039,Z1039⟩,Z1693,Z2413⟩,⟨⟨(R Z468 u76 76),Z3632,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1909 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3806,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1400 u32 32),Z4130,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u121 Z2106 121),(R u120 Z2783 120)⟩,⟨⟨Z875,(R Z3921 u45 45),Z875,Z875⟩,Z1545,Z2241,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3209 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z3945,Z919,Z919⟩,Z1573,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3470,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),Z4013,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1747,Z2439⟩,⟨⟨(R Z524 u76 76),Z3696,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1294 u58 58),(R Z4081 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1951 70),(R u52 Z2649 52)⟩,⟨⟨(R u71 Z721 71),Z3863,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1453,Z4153,Z1453,Z1453⟩,(R Z2166 u122 122),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3317,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,(R Z3961 u45 45),Z949,Z949⟩,Z1621,Z2361⟩,⟨⟨(R u1 Z370 1),Z3545,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),(R Z4030 u76 76),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1796 u100 100),(R Z2482 u128 128)⟩,⟨⟨Z609,Z3724,Z609,Z609⟩,⟨Z1333,(R Z4099 u32 32),Z1333,Z1333⟩,(R u71 Z1997 71),Z2707⟩,⟨⟨(R Z786 u76 76),Z3885,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1487,Z2203,Z2847⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨(R Z1003 u116 116),(R Z3979 u76 76),(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1653 1),Z2387⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨Z1200,Z4047,Z1200,Z1200⟩,Z1880,Z2541⟩,⟨⟨(R u6 Z642 6),Z3775,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1374 u123 123),Z4116,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2067 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z835 65),Z3909,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,Z2229,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z3995,Z1048,Z1048⟩,Z1704,Z2418⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,⟨(R u121 Z1252 121),(R Z4064 u32 32),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1918 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3820,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1406,(R Z4134 u45 45),Z1406,Z1406⟩,Z2121,Z2787⟩,⟨⟨Z884,Z3925,Z884,Z884⟩,Z1550,Z2252,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3231,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3949,Z925,Z925⟩,Z1579,Z2342⟩,⟨⟨(R u71 Z313 71),Z3485,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),(R Z4017 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,(R Z2456 u64 64)⟩,⟨⟨Z532,Z3706,Z532,Z532⟩,⟨Z1300,Z4085,Z1300,Z1300⟩,(R u7 Z1967 7),(R u52 Z2656 52)⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1459,Z4159,Z1459,Z1459⟩,Z2170,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3321,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z955 52),Z3965,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1630,Z2366⟩,⟨⟨(R u1 Z383 1),Z3566,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),Z4034,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u52 Z1802 52),(R Z2486 u128 128)⟩,⟨⟨Z616,Z3749,Z616,Z616⟩,⟨(R Z1344 u59 59),(R Z4103 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2722⟩,⟨⟨(R u1 Z795 1),Z3897,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2214,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3983,Z1019,Z1019⟩,Z1661,Z2392⟩,⟨⟨Z434,Z3596,Z434,Z434⟩,⟨Z1210,(R Z4051 u100 100),Z1210,Z1210⟩,Z1886,Z2548⟩,⟨⟨(R u6 Z650 6),Z3786,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,Z4121,Z1379,Z1379⟩,(R u57 Z2080 57),Z2761⟩,⟨⟨Z849,(R Z3913 u32 32),Z849,Z849⟩,Z1522,Z2233,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z3999,Z1057,Z1057⟩,Z1715,Z2422⟩,⟨⟨Z481,Z3652,Z481,Z481⟩,⟨(R u121 Z1260 121),(R Z4068 u45 45),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1924 6),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1414,(R Z4139 u45 45),Z1414,Z1414⟩,(R Z2140 u58 58),(R u120 Z2792 120)⟩,⟨⟨Z894,Z3929,Z894,Z894⟩,(R Z1558 u32 32),(R (R Z2271 u76 76) u100 100),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3236 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R Z3953 u32 32),Z931,Z931⟩,Z1584,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3501,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),(R Z4021 u76 76),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1770,Z2462⟩,⟨⟨Z550,Z3712,Z550,Z550⟩,⟨(R Z1317 u122 122),(R (R Z4090 u32 32) u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1976 7),(R u52 Z2663 52)⟩,⟨⟨Z739,Z3877,Z739,Z739⟩,⟨Z1471,Z4166,Z1471,Z1471⟩,Z2188,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,Z3969,Z979,Z979⟩,(R Z1637 u128 128),Z2371⟩,⟨⟨(R u65 Z402 65),Z3572,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1156 71),Z4038,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u52 Z1807 52),(R u57 Z2496 57)⟩,⟨⟨Z625,Z3758,Z625,Z625⟩,⟨(R Z1348 u59 59),(R Z4107 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2016,Z2726⟩,⟨⟨(R u1 Z809 1),Z3901,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1508,(R Z2221 u123 123),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3382,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,(R u65 Z1679 65),Z2409⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨(R u57 Z1225 57),Z4055,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,(R u52 Z2557 52)⟩,⟨⟨(R u70 Z664 70),Z3795,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4125,Z1389,Z1389⟩,(R u121 Z2098 121),(R Z2776 u56 56)⟩,⟨⟨Z860,Z3917,Z860,Z860⟩,Z1528,Z2237,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3434,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4003,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2429⟩,⟨⟨Z495,Z3661,Z495,Z495⟩,⟨Z1270,Z4072,Z1270,Z1270⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1425 u76 76),Z4144,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2145,Z2797⟩,⟨⟨Z900,Z3935,Z900,Z900⟩,Z1564,Z2304,(R (R Z3181 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,Z3942,Z909,Z909⟩,Z1570,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3445,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4010,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u100 100),Z2435⟩,⟨⟨Z519,Z3686,Z519,Z519⟩,⟨(R Z1291 u58 58),(R Z4078 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1947 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3860,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1440,Z4150,Z1440,Z1440⟩,Z2161,Z2820⟩⟩,⟨⟨⟨Z35,(R (R (R Z3260 u123 123) u125 125) u128 128),Z35,Z35⟩,⟨Z942,Z3958,Z942,Z942⟩,Z1616,Z2358⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1129 7),(R Z4026 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,Z2474⟩,⟨⟨(R Z601 u5 5),Z3719,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,(R Z4095 u32 32),Z1322,Z1322⟩,(R u71 Z1991 71),Z2701⟩,⟨⟨Z768,Z3882,Z768,Z768⟩,(R Z1480 u125 125),Z2198,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1000 u116 116),Z3976,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨(R u65 Z411 65),Z3581,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1194,Z4043,Z1194,Z1194⟩,Z1864,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z635 6),Z3767,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1371 u123 123),Z4113,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u120 Z2051 120),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z826 65),Z3906,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2226,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3390,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,(R Z3992 u100 100),Z1041,Z1041⟩,Z1695,Z2414⟩,⟨⟨(R Z469 u76 76),Z3633,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u121 Z1246 121),Z4061,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1912 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3816,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1402,Z4131,Z1402,Z1402⟩,(R u121 Z2107 121),Z2784⟩,⟨⟨Z878,(R Z3922 u45 45),Z878,Z878⟩,Z1546,Z2242,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3210 u122 122) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z3946,Z921,Z921⟩,Z1575,Z2329⟩,⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),Z4014,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2444⟩,⟨⟨(R Z525 u76 76),Z3697,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R Z1295 u58 58),Z4082,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1952,(R u52 Z2650 52)⟩,⟨⟨(R u71 Z723 71),Z3864,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1454,Z4155,Z1454,Z1454⟩,(R Z2167 u122 122),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3318,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,(R Z3962 u45 45),Z950,Z950⟩,Z1624,Z2362⟩,⟨⟨(R u1 Z373 1),Z3550,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),(R Z4031 u76 76),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1797 u100 100),Z2483⟩,⟨⟨Z610,Z3742,Z610,Z610⟩,⟨Z1334,(R Z4100 u32 32),Z1334,Z1334⟩,(R u71 Z1999 71),Z2710⟩,⟨⟨(R Z787 u76 76),Z3886,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1488,Z2205,Z2849⟩⟩,⟨⟨⟨Z164,Z3353,Z164,Z164⟩,⟨Z1004,(R Z3980 u76 76),Z1004,Z1004⟩,(R u1 Z1655 1),Z2388⟩,⟨⟨Z425,Z3591,Z425,Z425⟩,⟨(R u120 Z1202 120),Z4048,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1881,(R u52 Z2542 52)⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4117,Z1375,Z1375⟩,(R u57 Z2072 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z840 u113 113),Z3910,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1518,Z2230,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z3996,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,Z2419⟩,⟨⟨Z477,Z3644,Z477,Z477⟩,⟨(R u121 Z1255 121),(R Z4065 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,⟨Z1408,(R Z4135 u45 45),Z1408,Z1408⟩,Z2124,Z2788⟩,⟨⟨Z886,Z3926,Z886,Z886⟩,Z1552,Z2255,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3232 u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3950,Z926,Z926⟩,Z1581,Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),(R Z4018 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,(R Z2458 u64 64)⟩,⟨⟨Z533,Z3707,Z533,Z533⟩,⟨Z1303,Z4087,Z1303,Z1303⟩,(R u7 Z1968 7),(R u52 Z2657 52)⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1460,Z4160,Z1460,Z1460⟩,Z2172,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3323,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z967 52),Z3966,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1634,Z2367⟩,⟨⟨(R u1 Z386 1),Z3568,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),(R Z4035 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1803,(R Z2487 u128 128)⟩,⟨⟨Z618,Z3750,Z618,Z618⟩,⟨(R Z1345 u59 59),(R (R Z4104 u45 45) u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2723⟩,⟨⟨(R u1 Z798 1),Z3898,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R Z2217 u123 123),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3984,Z1022,Z1022⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z437,Z3602,Z437,Z437⟩,⟨Z1216,Z4052,Z1216,Z1216⟩,Z1889,Z2551⟩,⟨⟨(R u6 Z651 6),Z3787,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1383,Z4122,Z1383,Z1383⟩,(R Z2086 u45 45),Z2762⟩,⟨⟨Z854,(R Z3914 u32 32),Z854,Z854⟩,Z1523,Z2234,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3427,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z4000,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2424⟩,⟨⟨Z484,Z3653,Z484,Z484⟩,⟨(R u121 Z1261 121),Z4069,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1925 6),Z2606⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,Z4140,Z1416,Z1416⟩,(R Z2141 u58 58),(R u120 Z2793 120)⟩,⟨⟨Z896,Z3930,Z896,Z896⟩,Z1561,(R (R Z2273 u76 76) u100 100),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3237 u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z3954 u32 32),Z933,Z933⟩,Z1585,(R Z2351 u45 45)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3509,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4022 u76 76),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1772,Z2466⟩,⟨⟨Z551,Z3713,Z551,Z551⟩,⟨(R Z1318 u122 122),(R Z4091 u32 32),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1977 7),(R u52 Z2667 52)⟩,⟨⟨Z746,Z3878,Z746,Z746⟩,⟨(R Z1476 u125 125),Z4167,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2191 u59 59),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z3970,Z982,Z982⟩,(R Z1638 u128 128),Z2372⟩,⟨⟨(R u65 Z403 65),Z3574,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1158,(R Z4039 u45 45),Z1158,Z1158⟩,Z1812,(R u57 Z2497 57)⟩,⟨⟨(R Z627 u69 69),Z3759,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1350,(R Z4108 u100 100),Z1350,Z1350⟩,Z2022,Z2729⟩,⟨⟨(R u1 Z811 1),Z3902,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,(R Z2222 u123 123),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z3988,Z1034,Z1034⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨Z454,Z3620,Z454,Z454⟩,⟨(R u57 Z1226 57),Z4056,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),Z2560⟩,⟨⟨(R u70 Z667 70),Z3799,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4126,Z1390,Z1390⟩,(R u121 Z2100 121),(R u120 Z2780 120)⟩,⟨⟨Z863,Z3918,Z863,Z863⟩,Z1532,Z2238,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3437,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4004,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2430⟩,⟨⟨Z500,Z3663,Z500,Z500⟩,⟨Z1274,Z4074,Z1274,Z1274⟩,(R u70 Z1940 70),Z2639⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1426 u76 76),Z4145,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2150,Z2804⟩,⟨⟨Z902,Z3936,Z902,Z902⟩,Z1565,Z2306,(R Z3183 u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
