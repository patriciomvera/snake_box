import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2302540 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16980476124) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 123156577386536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260897) (lf 14967070923)) (node (node (lf 47830836387863) (lf 3522841) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (lf 1026937276964864197) (lf 1843297)) (node (node (lf 1286173) (lf 3506497) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 15906480331) (lf 61030211084363)) (node (node (lf 1008911880453079196) (lf 3457387) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860077) (lf 1794243) (lf 69826438324303))) (node (node (node (lf 368669) (lf 140203706269886) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 1490998) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 139103322218653)) (node (node (lf 819742003801809042) (lf 3211559) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62126769446953) (lf 128657491050586) (lf 62126769446953) (lf 62126769446953)) (lf 1477224663142154248) (lf 123709622460577)) (node (node (lf 14832345237) (lf 3162443) (lf 14832345237) (lf 14832345237)) (lf 8120639513) (lf 6375989319) (lf 129758144315562)) (node (node (lf 2751766563) (lf 3539315) (lf 2751766563) (lf 2751766563)) (lf 139101174472861) (lf 52232641372183) (lf 1144045712696787118))) (node (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 119307817394327) (lf 3440943) (lf 119307817394327) (lf 119307817394327)) (node (lf 483379) (lf 138553766936676) (lf 483379) (lf 483379)) (lf 8560262142083443769480) (lf 55531981545509)) (node (node (lf 10805829783) (lf 3490133) (lf 10805829783) (lf 10805829783)) (lf 864792845495894168) (lf 53331750412365) (lf 68727060930605)) (node (node (lf 30239321546787) (lf 3506557) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148527) (lf 136904298930391) (lf 132507057856721))) (node (node (node (lf 5704425491) (lf 3490067) (lf 5704425491) (lf 5704425491)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 50031738740763) (lf 3178809) (lf 50031738740763) (lf 50031738740763)) (node (lf 1387141673934684180) (lf 139654889193596) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 129206509461699) (lf 132506789388489)) (node (node (lf 53330676293661) (lf 3440993) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559963) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 26940786647049) (lf 119856968712216) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117047) (lf 8265118743802991411352) (lf 25233924152)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 131952670539816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221944865) (lf 123709890977997)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 47834057990211) (lf 193520556818464)) (node (node (lf 2214830101) (lf 3195205) (lf 2214830101) (lf 2214830101)) (lf 8120639543) (lf 14832738501) (lf 61030076801067)) (node (node (lf 2617548835) (lf 3342703) (lf 2617548835) (lf 2617548835)) (lf 8389140541) (lf 22817710148) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 138550679928886) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 8265136760400524181660)) (node (node (lf 963870386419851410) (lf 3408169) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106114751783085) (lf 139652607492186) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147913) (lf 1013431976714698912)) (node (node (lf 2214846491) (lf 3293515) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 14027448523) (lf 68727060930667)) (node (node (lf 6778331173) (lf 3424633) (lf 6778331173) (lf 6778331173)) (lf 1135011022429847708) (lf 188022327394326) (lf 62129856716849))) (node (node (node (lf 3422740499) (lf 3178765) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 116561118134336) (lf 7315365933) (lf 7315365933)) (lf 1630403) (lf 69825364451415)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405347) (lf 2031736) (lf 3691405347) (lf 3691405347)) (lf 50032947060803) (lf 1603336999258325028)) (node (node (lf 12819095707) (lf 3424599) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 62128917192783) (lf 132507057873125)) (node (node (lf 1324087980348203042) (lf 3408255) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 69823216705567) (lf 136903762043033) (lf 1085498367919587536))) (node (node (node (lf 5704491029) (lf 3227925) (lf 5704491029) (lf 5704491029)) (node (lf 4228259887) (lf 1638472) (lf 4228259887) (lf 4228259887)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 10404369013426501156891) (lf 3506491) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437260579666835947558) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 10625756967207516225564) (lf 3539297) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 104466222637210) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 10920724719606218129416) (lf 128653061865496) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 105015911309471) (lf 1794139) (lf 16712007864)))) (node (node (node (node (lf 1122313) (lf 210015244632126) (lf 1122313) (lf 1122313)) (node (lf 32438747488291) (lf 102266795671606) (lf 32438747488291) (lf 32438747488291)) (lf 11806208975238511067168) (lf 139103053766869)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 26941189365801) (lf 128657222615126) (lf 26941189365801) (lf 26941189365801)) (lf 113263121064130) (lf 123710025212121)) (node (node (lf 10805813403) (lf 3211591) (lf 10805813403) (lf 10805813403)) (lf 31339772715033) (lf 1695823) (lf 13355938164155175485482)) (node (node (lf 3422871587) (lf 3457393) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 186922681532436) (lf 140203907735727))) (node (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194036617376) (lf 9298167940976408625308)) (node (node (lf 31338296188951) (lf 3162411) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607919) (lf 131956428636256) (lf 132504104607919) (lf 132504104607919)) (lf 128106595131529) (lf 6778806339)) (node (node (lf 2080595991) (lf 3539279) (lf 2080595991) (lf 2080595991)) (lf 136902151184567) (lf 13893198023) (lf 59930565189709)) (node (node (lf 125905424130211) (lf 3539321) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244527) (lf 14564384919) (lf 1657386792661942320))) (node (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 125357211287616) (lf 12684992683) (lf 12684992683)) (lf 46734143692867) (lf 69825364418639)) (node (node (lf 7969714099905612644488) (lf 3473717) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094058517) (lf 136355146301546) (lf 4094058517) (lf 4094058517)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3391835) (lf 14966841503) (lf 14966841503)) (lf 34638576115755) (lf 62128917192777) (lf 139104127639781)) (node (node (lf 100617059360931) (lf 3539327) (lf 100617059360931) (lf 100617059360931)) (lf 96114251527134608856825886) (lf 136903762026697) (lf 1085498367650955440))) (node (node (node (lf 117108525703317) (lf 3227927) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 140202699579599)) (node (node (lf 120409073885339) (lf 3309885) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091751) (lf 7315497035) (lf 136904835670185)) (node (node (lf 123705863954585) (lf 3391845) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 1080987069898670284) (lf 9298226494919463764140)) (node (node (lf 128104984289447) (lf 139648178307096) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833775) (lf 190221619118106) (lf 2072701)))) (node (node (node (node (lf 110512261243017) (lf 140203773386943) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736874783114616866) (lf 117659958689846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 123709890928845)) (node (node (lf 118209782161559) (lf 3178789) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446959) (lf 139652339056726) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 10805813397) (lf 3408201) (lf 10805813397) (lf 10805813397)) (lf 4362543129) (lf 7449747535) (lf 131407411765419)) (node (node (lf 11476967587) (lf 3391859) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 14832803989) (lf 1144046262788374702))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 69825498701915)) (node (node (lf 10330428900450345598984) (lf 3309867) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607913) (lf 1867876) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 13060772240729089523746)) (node (node (lf 6375596055) (lf 3375445) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 16040714439) (lf 68727060930661)) (node (node (lf 125355869642914) (lf 3391869) (lf 125355869642914) (lf 125355869642914)) (lf 35738356211743) (lf 999917878962077846) (lf 132507192107185))) (node (node (node (lf 1269907) (lf 3244303) (lf 1269907) (lf 1269907)) (node (lf 15906250925) (lf 136352327729216) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 7969822190145161560200) (lf 3408183) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4093943829) (lf 138554572243056) (lf 4093943829) (lf 4093943829)) (lf 129206509478091) (lf 127558718357668)) (node (node (lf 53328528793625) (lf 3318163) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455804051482) (lf 114912858317001) (lf 139104127639725)) (node (node (lf 100067236438178) (lf 105563317338136) (lf 100067236438178) (lf 100067236438178)) (lf 106115691405471) (lf 123709622395033) (lf 2039929))) (node (node (node (lf 1237015) (lf 3408153) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (lf 954875284611965122) (lf 9371954918371161194654)) (node (node (lf 837756402579759250) (lf 3375425) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954168982) (lf 12249124497688531386436) (lf 1117020815994978472)) (node (node (lf 123708011454621) (lf 3539301) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 1745043) (lf 62129856929871)) (node (node (lf 128105521160357) (lf 109962437656616) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588483047582) (lf 122610379350171) (lf 208915598770236))))) (node (node (node (node (node (lf 548883) (lf 16980476092) (lf 548883) (lf 548883)) (node (lf 8560081976655523119240) (lf 125355600674856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356228129) (lf 14967070875)) (node (node (lf 47832447000599) (lf 3162395) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 53332689952801)) (node (node (lf 2214830107) (lf 3522881) (lf 2214830107) (lf 2214830107)) (lf 4362543159) (lf 14027432133) (lf 61030211084331)) (node (node (lf 1008911880453079192) (lf 3342701) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570860061) (lf 1794195) (lf 69826438324271))) (node (node (node (lf 630813) (lf 140203706269886) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 128655075131446) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 139103053717709)) (node (node (lf 963857191877664914) (lf 3227943) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11215908654132681343016) (lf 131956025983066) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1477224663142137864) (lf 1013431976714764496)) (node (node (lf 14832607389) (lf 3195211) (lf 14832607389) (lf 14832607389)) (lf 35737953443865) (lf 7449731143) (lf 130857655943338)) (node (node (lf 6778298403) (lf 3252619) (lf 6778298403) (lf 6778298403)) (lf 864795044787617948) (lf 188022797295686) (lf 1974385))) (node (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 119309428007063) (lf 3178801) (lf 119309428007063) (lf 119309428007063)) (node (lf 417827) (lf 139653278580836) (lf 417827) (lf 417827)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 12819112095) (lf 3539285) (lf 12819112095) (lf 12819112095)) (lf 1116998273120780456) (lf 62127843434573) (lf 68726792429645)) (node (node (lf 30239724216359) (lf 3539325) (lf 30239724216359) (lf 30239724216359)) (lf 34638576148511) (lf 123709622509721) (lf 132507057856689))) (node (node (node (lf 1946361877) (lf 3522835) (lf 1946361877) (lf 1946361877)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (lf 11953868503918762827842) (lf 123710025162911)) (node (node (lf 50031738707987) (lf 3359035) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674337337364) (lf 129207314800843) (lf 132506789388457)) (node (node (lf 53330676293657) (lf 3473761) (lf 53330676293657) (lf 53330676293657)) (lf 103916399583387) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 10920724719606218145828) (lf 123155503644696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200686117039) (lf 9150593986187843240088) (lf 25233924152)))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 96716463925156082222497824) (lf 139103322218715)) (node (node (lf 10256632915856673923090) (lf 3490077) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 1468216364308684866) (lf 1585320401457250336)) (node (node (lf 4093911069) (lf 3227973) (lf 4093911069) (lf 4093911069)) (lf 35737953558569) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 2885984291) (lf 3375473) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 22817710100) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 139650191573046) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305118384) (lf 9298167940976811344028)) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 125359358771296) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013061) (lf 1013431976446263456)) (node (node (lf 2214846487) (lf 3342667) (lf 2214846487) (lf 2214846487)) (lf 94300641436780481776779288) (lf 14027448519) (lf 62129722712141)) (node (node (lf 6778363941) (lf 3449251) (lf 6778363941) (lf 6778363941)) (lf 1135012671898615964) (lf 1540282755446259734) (lf 1657386792662171728))) (node (node (node (lf 3422773267) (lf 3195149) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 117660629778496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1663171) (lf 52232909938719)) (node (node (lf 101715631349897) (lf 3375413) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691405331) (lf 2064508) (lf 3691405331) (lf 3691405331)) (lf 58829040083011) (lf 1603340847750348836)) (node (node (lf 14966579355) (lf 3490135) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 96218610196643) (lf 3441023) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 123709622493385) (lf 1085498367919587504))) (node (node (node (lf 10182981046451145187346) (lf 3293461) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449485359) (lf 128656283091016) (lf 7449485359) (lf 7449485359)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 102815008792731) (lf 3522875) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947542) (lf 1679437) (lf 136905372803273)) (node (node (lf 106113677910173) (lf 3195235) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 132506252353737) (lf 9298240007368016167084)) (node (node (lf 101716168335525) (lf 131951596797976) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 52232909840411) (lf 16711876792)))) (node (node (node (node (lf 40134926082057) (lf 210015244501054) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 105565330604086) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 121510733455517)) (node (node (lf 100615582834835) (lf 3211553) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622125) (lf 131955757547606) (lf 35737416622125) (lf 35737416622125)) (lf 117661167575234) (lf 123710025212065)) (node (node (lf 10537361557) (lf 3227975) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 5436465227) (lf 131407546245323)) (node (node (lf 6644097059) (lf 3482023) (lf 6644097059) (lf 6644097059)) (lf 95509714830349899919622172) (lf 14832836821) (lf 140203773485263))) (node (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 117660227125306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 869298094524989600) (lf 1826911)) (node (node (lf 18143619751945) (lf 3195179) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 136354475212896) (lf 106114751766697) (lf 106114751766697)) (lf 128107668971721) (lf 6778806307)) (node (node (lf 4228112411) (lf 3178833) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 14966972619) (lf 59930565189677)) (node (node (lf 125905692565667) (lf 3187075) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244511) (lf 122610110881943) (lf 1657386792527724592))) (node (node (node (lf 1220755) (lf 3326221) (lf 1220755) (lf 1220755)) (node (lf 15906218155) (lf 1572928) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 69825364418591)) (node (node (lf 7969822190145161576596) (lf 3506485) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3422855189) (lf 138554169589866) (lf 3422855189) (lf 3422855189)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 8191210140627843104918) (lf 3440987) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576115739) (lf 12396644407632502292552) (lf 130307900350669)) (node (node (lf 95668787273890) (lf 92369177608216) (lf 95668787273890) (lf 95668787273890)) (lf 96114251522628260181950494) (lf 119311307448473) (lf 1085497268139327664))) (node (node (node (lf 85772108734610) (lf 3277079) (lf 85772108734610) (lf 85772108734610)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 102815008776339) (lf 3162431) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 5436448837) (lf 1117024664621449416)) (node (node (lf 123708011454623) (lf 3424613) (lf 123708011454623) (lf 123708011454623)) (lf 4362575931) (lf 1761493) (lf 9298240007367613317292)) (node (node (lf 128105521160359) (lf 100066832859176) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833759) (lf 1558297154224209946) (lf 25502392428)))) (node (node (node (node (lf 11275534473) (lf 17114710238) (lf 11275534473) (lf 11275534473)) (node (lf 96218878664867) (lf 119858981978166) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389105) (lf 139103322218709)) (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416605737) (lf 123159932829786) (lf 35737416605737) (lf 35737416605737)) (lf 40136939708425) (lf 123709890961617)) (node (node (lf 12684894365) (lf 3424585) (lf 12684894365) (lf 12684894365)) (lf 8120705081) (lf 5302214727) (lf 130857723322570)) (node (node (lf 11476983971) (lf 3424627) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 14295802005) (lf 1080995317913600174))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 1523770) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 53332690034719)) (node (node (lf 10330428900450345582600) (lf 3440941) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 864788446912544936) (lf 128658162139236) (lf 864788446912544936) (lf 864788446912544936)) (lf 7969930299079227113608) (lf 1876069)) (node (node (lf 6375858207) (lf 3391829) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 16040845519) (lf 62129722662989)) (node (node (lf 125355869667493) (lf 3416479) (lf 125355869667493) (lf 125355869667493)) (lf 69823350956087) (lf 123709622509781) (lf 132507192074449))) (node (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 138551351017536) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 1387141674337452068) (lf 139654083887216) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 120410282221763) (lf 129757741613220)) (node (node (lf 53330676293663) (lf 3342687) (lf 53330676293663) (lf 53330676293663)) (lf 11584825526706189451290) (lf 123709085573325) (lf 139104396091621)) (node (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (lf 140200686117051) (lf 136904298930329) (lf 3080313))) (node (node (node (lf 30238247673875) (lf 3424537) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 1026932878649893058) (lf 9371954918371161129118)) (node (node (lf 981871590655615122) (lf 3408193) (lf 981871590655615122) (lf 981871590655615122)) (lf 101167352037526) (lf 14027432139) (lf 1117024664621220008)) (node (node (lf 123708011454617) (lf 3359083) (lf 123708011454617) (lf 123708011454617)) (lf 4094124077) (lf 1794263) (lf 62129856929839)) (node (node (lf 101716705222793) (lf 116559507521576) (lf 101716705222793) (lf 101716705222793)) (lf 9371806279240076607646) (lf 14832853195) (lf 208915598770236))))) (node (node (node (node (node (lf 548899) (lf 16980345020) (lf 548899) (lf 548899)) (node (lf 8560118005452542083208) (lf 1376296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356162593) (lf 14698504347)) (node (node (lf 47830836371475) (lf 3195163) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 47833655337027) (lf 193520556818512)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (lf 3825655849) (lf 14832771277) (lf 59930565173323)) (node (node (lf 1008911880453062808) (lf 3285391) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 4362575917) (lf 981902380739608722) (lf 13503521126143666798638))) (node (node (node (lf 630829) (lf 3162371) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 139103053717661)) (node (node (lf 963870386017198226) (lf 3309863) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11216124826914795126824) (lf 136354072559706) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 8117414157133615939732) (lf 3244363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023593) (lf 7449862223) (lf 1941613)) (node (node (lf 3020234789) (lf 3375481) (lf 3020234789) (lf 3020234789)) (lf 1135012671898730668) (lf 1540282755446259734) (lf 62129856946257))) (node (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (lf 1614019) (lf 69825498701855)) (node (node (lf 88520954912905) (lf 3244337) (lf 88520954912905) (lf 88520954912905)) (node (lf 417811) (lf 1917034) (lf 417811) (lf 417811)) (lf 1663051) (lf 1603340847750594628)) (node (node (lf 14966595743) (lf 3359063) (lf 14966595743) (lf 14966595743)) (lf 1116994424628641944) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 30239724199971) (lf 3359103) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705591) (lf 136903762043081) (lf 132507057660081))) (node (node (node (lf 46731190542357) (lf 3178773) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 123158724870216) (lf 3288719403) (lf 3288719403)) (lf 11953940561512800755778) (lf 140202833862863)) (node (node (lf 10404224882845128286226) (lf 3391803) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 10625612834976808796184) (lf 3490145) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105015911211163) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 10920724715757726105608) (lf 125354526933016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200686117023) (lf 9150562459341049888920) (lf 136904835801273)))) (node (node (node (node (lf 1597603) (lf 69826438225983) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 138549740404776) (lf 58827026571307) (lf 58827026571307)) (lf 11806208975238779568176) (lf 123709890977949)) (node (node (lf 10256777031044749778962) (lf 3408159) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3342661) (lf 4093878293) (lf 4093878293)) (lf 35737953558553) (lf 15906611405) (lf 13355938164705535475754)) (node (node (lf 6644080675) (lf 3408241) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 186922681532436) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 105565599039546) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305118368) (lf 9298167940976811278492)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783081) (lf 1835104) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 1013430876934635680)) (node (node (lf 4228128799) (lf 3375437) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 14966989007) (lf 62129722712109)) (node (node (lf 10773348923201055662114) (lf 3473785) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1564735) (lf 1540282755446259734) (lf 1657386792662171696))) (node (node (node (lf 10109040946669330530323) (lf 3244301) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 11879686315) (lf 119859653066816) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 69825364451407)) (node (node (lf 119309428072601) (lf 3391797) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959840803) (lf 2080894) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 130307766132933)) (node (node (lf 12819095703) (lf 3539287) (lf 12819095703) (lf 12819095703)) (lf 34638710399003) (lf 62127843418185) (lf 132507057873101)) (node (node (lf 100616656707747) (lf 3473791) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 136904298930389) (lf 8892402629997261095088))) (node (node (node (lf 86321931657363) (lf 3162391) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 131954818023496) (lf 4228243499) (lf 4228243499)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3178813) (lf 120407194837147) (lf 120407194837147)) (lf 11437233557518980268054) (lf 5436448843) (lf 136905372803241)) (node (node (lf 123705863954589) (lf 3228003) (lf 123705863954589) (lf 123705863954589)) (lf 103366643761306) (lf 1008921229322191048) (lf 8855504637150434525356)) (node (node (lf 128104447402149) (lf 136349643374616) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 190221820584010) (lf 136904768684216)))) (node (node (node (node (lf 145138219417609) (lf 1720444884026638398) (lf 145138219417609) (lf 145138219417609)) (node (lf 58827831861283) (lf 109963377180726) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 139103053766861)) (node (node (lf 100615985504407) (lf 3277089) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622121) (lf 136353804124246) (lf 35737416622121) (lf 35737416622121)) (lf 117661570228418) (lf 123710025179345)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 5436465223) (lf 131407546245291)) (node (node (lf 6644129827) (lf 3506545) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 14564368581) (lf 140203773485231))) (node (node (node (lf 148439304618014) (lf 3350935) (lf 148439304618014) (lf 148439304618014)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 53332690034775)) (node (node (lf 10330428900450345598996) (lf 3244331) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 138553498501216) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013001) (lf 7181459523)) (node (node (lf 6375596059) (lf 3211601) (lf 6375596059) (lf 6375596059)) (lf 136901614297257) (lf 16040714443) (lf 68726792478797)) (node (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 119311441649815) (lf 132507192107241))) (node (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 105784551419033653416149022)) (node (node (lf 7969822186296669536392) (lf 3522869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094107685) (lf 139653681234026) (lf 4094107685) (lf 4094107685)) (lf 12175328513094859710530) (lf 129757943210180)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (lf 94902964506261946789871642) (lf 12396716465226540220488) (lf 130307900350637)) (node (node (lf 100066833784994) (lf 100065759117336) (lf 100066833784994) (lf 100066833784994)) (lf 106115691405495) (lf 136903762026649) (lf 811059))) (node (node (node (lf 116558434312338) (lf 3326231) (lf 116558434312338) (lf 116558434312338)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 9371954918371161194702)) (node (node (lf 120409073901723) (lf 3277119) (lf 120409073901723) (lf 120409073901723)) (lf 105015642742935) (lf 7315529805) (lf 1117024664621449384)) (node (node (lf 106113677893785) (lf 3457381) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 1794261) (lf 1957999)) (node (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (lf 7084410014100092207262) (lf 14967087323) (lf 208915598770236)))) (node (node (node (node (lf 13423018121) (lf 17114710206) (lf 13423018121) (lf 13423018121)) (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 123709890928797)) (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 125358956118106) (lf 62125695672361) (lf 62125695672361)) (lf 1477224663142154308) (lf 123709890961569)) (node (node (lf 14832378013) (lf 3457353) (lf 14832378013) (lf 14832378013)) (lf 3825541145) (lf 6375989323) (lf 130857723322538)) (node (node (lf 93469629776035) (lf 3473779) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 990910679573102740) (lf 9372026984762365821102))) (node (node (node (lf 13825851550) (lf 3514795) (lf 13825851550) (lf 13825851550)) (node (lf 7315234859) (lf 128655343566906) (lf 7315234859) (lf 7315234859)) (lf 6644359235) (lf 53332690001999)) (node (node (lf 101715094462613) (lf 3457325) (lf 101715094462613) (lf 101715094462613)) (node (lf 1080961229026328744) (lf 131956697071716) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560226109437932765320) (lf 59930162520133)) (node (node (lf 86441664369572614550798358) (lf 3424597) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184537) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (lf 69823350956079) (lf 136903762043093) (lf 132507192074417))) (node (node (node (lf 1677893651) (lf 3293455) (lf 1677893651) (lf 1677893651)) (node (lf 15906218149) (lf 139650862661696) (lf 15906218149) (lf 15906218149)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 50029859676187) (lf 3506487) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674337452052) (lf 138555109113976) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 129206375243971) (lf 1062977070777794724)) (node (node (lf 35736342732825) (lf 3375457) (lf 35736342732825) (lf 35736342732825)) (lf 11584834533905444192282) (lf 132505178595533) (lf 132507057823949)) (node (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372719) (lf 136903761928345) (lf 25233924152))) (node (node (node (lf 47830433718291) (lf 3473689) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 1736788) (lf 12819243183) (lf 12819243183)) (lf 1026937276696404162) (lf 9371954918370892693662)) (node (node (lf 981886983818403986) (lf 3440961) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552431766) (lf 13758980293) (lf 1925227)) (node (node (lf 864779649745649816) (lf 3391851) (lf 864779649745649816) (lf 864779649745649816)) (lf 4094124061) (lf 1761475) (lf 69826572574799)) (node (node (lf 128104984289417) (lf 117659019165736) (lf 128104984289417) (lf 128104984289417)) (lf 1581121) (lf 14832853147) (lf 208915598770236))))) (node (node (node (node (node (lf 141841429446674) (lf 139104060407996) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123400) (lf 128654135607336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738222010401) (lf 999920078253801626)) (node (node (lf 47832446984211) (lf 3244315) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 1585320401457250336)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (lf 3825655833) (lf 15906513101) (lf 61030076801099)) (node (node (lf 1335331) (lf 3309935) (lf 1335331) (lf 1335331)) (lf 4362575901) (lf 1744981) (lf 13503584176538449985582))) (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (node (lf 102816082649251) (lf 136351656640566) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 9298167940976811344076)) (node (node (lf 963870386419859607) (lf 3375401) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11216124835161333678124) (lf 138553095848026) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 128107132035271) (lf 1013431976714764448)) (node (node (lf 1302559) (lf 3260747) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 100949364644900102929465414) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 3408249) (lf 55528357437477) (lf 55528357437477)) (lf 1135012671898730652) (lf 188022797295638) (lf 62129856946225))) (node (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 109964048269376) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 52232909938767)) (node (node (lf 101715631349909) (lf 3260721) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959873587) (lf 1966192) (lf 3959873587) (lf 3959873587)) (lf 43435877294147) (lf 1603340847750594596)) (node (node (lf 10671579287) (lf 3408215) (lf 10671579287) (lf 10671579287)) (lf 1116998273120665752) (lf 62127843434569) (lf 110016382146554406048989228)) (node (node (lf 1324083581899038754) (lf 3383707) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 69823216705583) (lf 119311441666201) (lf 132506789224625))) (node (node (node (lf 5704458261) (lf 3195157) (lf 5704458261) (lf 5704458261)) (node (lf 3288719399) (lf 125357748158536) (lf 3288719399) (lf 3288719399)) (lf 11953940565911115702338) (lf 140202833862815)) (node (node (lf 10404368998033204142098) (lf 3440955) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930775) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 10625756950164884652056) (lf 3514795) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 104466222637226) (lf 132505178579145) (lf 139104127590573)) (node (node (lf 10920724719606218145800) (lf 1245208) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 105015911309487) (lf 9150593986187843141784) (lf 16712007896)))) (node (node (node (node (lf 13020446866) (lf 210015244632158) (lf 13020446866) (lf 13020446866)) (node (lf 58827831877675) (lf 139649252048936) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568160) (lf 121510733455565)) (node (node (lf 10256777044239291965458) (lf 3522847) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1450033) (lf 1753174) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 193520556703776)) (node (node (lf 10478020867438799962132) (lf 3162439) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 66524816023607) (lf 8707854109071898132676) (lf 13355938164705535279146)) (node (node (lf 2886000675) (lf 3441009) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 186922681532436) (lf 140203907735759))) (node (node (node (lf 13691617436) (lf 3260675) (lf 13691617436) (lf 13691617436)) (node (lf 837765199746654370) (lf 109963645616186) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305052832) (lf 9298154428528259072156)) (node (node (lf 18143619768329) (lf 3522857) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 128657893703776) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 7181475939)) (node (node (lf 6375612447) (lf 3391821) (lf 6375612447) (lf 6375612447)) (lf 106115288719513) (lf 16040730831) (lf 68726792478821)) (node (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244535) (lf 14967054551) (lf 13577312605488510795824))) (node (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 123158187999296) (lf 11611234469) (lf 11611234469)) (lf 42336097181763) (lf 69825364451359)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 131957099724906) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 130307766132901)) (node (node (lf 14966579351) (lf 3359067) (lf 14966579351) (lf 14966579351)) (lf 33539064487963) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 100617059377319) (lf 3506559) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 123709622493337) (lf 1085498367919390896))) (node (node (node (lf 117108257235091) (lf 3211543) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3277117) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835849238) (lf 5167996997) (lf 132506789159081)) (node (node (lf 106113677910169) (lf 3375461) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 1080978823360118984) (lf 9298240007368015970476)) (node (node (lf 101716705222823) (lf 138548666662936) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 190221820583962) (lf 136904768684216)))) (node (node (node (node (lf 145140366901257) (lf 1720444884026638398) (lf 145140366901257) (lf 145140366901257)) (node (lf 10994520702001000833058) (lf 116560447045686) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 139103053766813)) (node (node (lf 118208171548823) (lf 3293473) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (lf 1646665) (lf 123710025179297)) (node (node (lf 14832345243) (lf 3375433) (lf 14832345243) (lf 14832345243)) (lf 4362543145) (lf 6376005711) (lf 130307900137643)) (node (node (lf 11208532131) (lf 3359091) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 14832804037) (lf 1144046262788374734))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 123157785346106) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 10330428896601853558792) (lf 3260715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607917) (lf 139653010145376) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035209) (lf 7181459491)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 14966972615) (lf 68726792478765)) (node (node (lf 94569275629730) (lf 3375485) (lf 94569275629730) (lf 94569275629730)) (lf 35738356211759) (lf 14967038103) (lf 132507192107217))) (node (node (node (lf 1237139) (lf 3211535) (lf 1237139) (lf 1237139)) (node (lf 12685025453) (lf 131954281152576) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 123710025195735)) (node (node (lf 7969822190145161576584) (lf 3359031) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825508373) (lf 136355548954736) (lf 3825508373) (lf 3825508373)) (lf 120410416455883) (lf 129757943210148)) (node (node (lf 35736342749209) (lf 3277151) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051498) (lf 12396716473473078771788) (lf 139104127639757)) (node (node (lf 100067236446375) (lf 102264782405656) (lf 100067236446375) (lf 100067236446375)) (lf 106115691405487) (lf 136904298930377) (lf 24831082546))) (node (node (node (lf 116558702747794) (lf 3375385) (lf 116558702747794) (lf 116558702747794)) (node (lf 91277957943850287122169894) (lf 119860995244116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377247941) (lf 8265145767599913156766)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (lf 104465954168998) (lf 7315497029) (lf 1080992018976014504)) (node (node (lf 123705863938201) (lf 3506533) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026781) (lf 1745091) (lf 69826572574827)) (node (node (lf 101716705222821) (lf 105564391079976) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751483038) (lf 122610379350219) (lf 25502392380)))) (node (node (node (node (lf 13423149193) (lf 17114579134) (lf 13423149193) (lf 13423149193)) (node (lf 129204361732267) (lf 125356540198966) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 139103322218701)) (node (node (lf 118209782210711) (lf 3162407) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446957) (lf 1785946) (lf 62126769446957) (lf 62126769446957)) (lf 1477220814650114056) (lf 123709890896033)) (node (node (lf 12684861589) (lf 3490121) (lf 12684861589) (lf 12684861589)) (lf 8120639529) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 1761367) (lf 1144046262788145326))) (node (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 131953878499386) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 69825498701911)) (node (node (lf 101715631349911) (lf 3522861) (lf 101715631349911) (lf 101715631349911)) (node (lf 450611) (lf 136354743648356) (lf 450611) (lf 450611)) (lf 8560262138234951729288) (lf 59930162520101)) (node (node (lf 10805829787) (lf 3473749) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 1712209) (lf 68727060930637)) (node (node (lf 25841275035683) (lf 3473789) (lf 25841275035683) (lf 25841275035683)) (lf 69823350956063) (lf 123709622509769) (lf 132507191877809))) (node (node (node (lf 46731190509587) (lf 3326223) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 50031738724379) (lf 3522871) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387139474911428628) (lf 139654620758136) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 129207314784459) (lf 136905372803301)) (node (node (lf 53328528777241) (lf 3408225) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 123709085573321) (lf 132507057823917)) (node (node (lf 31339370061861) (lf 117657945423896) (lf 31339370061861) (lf 31339370061861)) (lf 106115691372703) (lf 9150593986187843240136) (lf 25233924152))) (node (node (node (lf 30238650343447) (lf 3490073) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (lf 1026937276964839618) (lf 9371950412022486253726)) (node (node (lf 981886983952621714) (lf 3473729) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465886920854) (lf 14832738507) (lf 61030211084387)) (node (node (lf 1008894837821505688) (lf 3441003) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 8389107771) (lf 1761427) (lf 69826572574767)) (node (node (lf 6789194545579406164104) (lf 119858042454056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260921) (lf 121510733373595) (lf 139104127525053))))))
set_option maxRecDepth 524288 in
private def p2302540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc39386c4893716a424d80b699af057403180b49653001c4508829936a20a2415c82b08b22ca266ac16116272c4c01a4cd3848a08fc2094cd1857e0baa667c72f15f133360ad83b90821332e03182dc9993019c2c64cc786e6103a662c31b05820dcc16d48499092009a661c6330d5133060d48b66997f0e2418d8bbe997b31543fb4cbb977a1f7a577caef135132e6033858a996f117c3624cb586421f7a413cb970d892096413882499670eb41b8842e99631cbc3f94caf95de24f2655c7db00ce32ac4d74cad938232ae5cc858a99530f842184ca787121fda652c06705b9328e3628aef12e532863f98c5598aa26e264fc6c5193b2e542c44c9b806a1e1442e8959130d326610782150bde17b464bc0df192b038c649c4d1099a2c22648cb890d8d24864d98920874f110c27e847e874b0e9c01483a49783323c5d087611781323e4028803191b18946024c078ad2301a5d0c3a11741322e28385030da9322619682f6990b321430f8765100132165e28c84990f05e431086a6990b200440186211741320e5a384e69903206c40f83e516ad31fe286802f0c421dc263ec50908f131ee55585c1151931e663c8a650b82298263cc5c50bae2a2a63bc50908fd31ce63787650ece31ca63acc6f0ec61d84639cb1d005e31c61d0880498df2004401839f163931b618e8013017531ae0a0814d085d2c7630b8b1c98d314d429487d0932f21044cb87d698cf0f8440f4c658bb21aaa5f5c11d0a1a2faa631c2b90855318618d87de98bf2cfc3ed4c5d906e257c3444c5b839a0bea62cc58d18af24ec62ac83718a7269c3ed4c5197ca1f6a48ec9931239313e32f848f0b71313639286d4989718d43444c498c36311e23a859c988b0f145fe4c43971a269a620c25b005d30fe1dd8810987b0c043f54c3b908225142d14c398fe630de5c089b6986b17243f64c338f12206a618c7250f5d30be4de87f2985b21044e28bfc985718fc614c3bb1025309e5b885a2984b26ac4a44c23938e2512610c2a103d1307e01a83cf183b216c4c288f497df21b44d9889092b7145c5f7485f92b620d601a883510bd306e2a8868c983318d42f74bf397e6164260bc93b1376257a60ac0f706dd304e3ae802e915f20fc45748ab935622aa608cb8112dd303e57687f6981b1c943fa4c0b88ea1b52604c7610fa5301e3ae87d2980b1d845f54aed95da233a601caed127930061ea82f897ff0fac1b44bfd8c7e204a5fdc97111512fe64088b03960627125fbcb8112b92ea640e8ba9103d2fd6143803c97e724f4347883990722582592cb2513892fc646688fa907b20f44d787de97df146440748cd937623325f6cb9f101d25c64dd897097d71d8c01748a7960a229a43fc96710fd2fa637587e697cf235c4e388f897cb20e44d448839366220a5f1c9a9135623f25f0c8fd107226a43ee4bdf902614944084bdd8ce200f25edc03501ce215c442c9b511092f661cc8368979f2f3c4654bd78fbe2f565c1881297a7168c291880e97a31df44074bcf908227144094bcd857210c25e5c78f0ac61f3a5e4c3790fed22b641d88ac978f232c4e38996978b1d9c0174bc386761fa25e0c62310012efe3f087f7177b269c5ddc9bb13712ee62e087e6976f170433086ab0b7215f429587e7094e12425dac5c50fcd2ece31c881296f32de40f24bb1857210ca5d7cb6d05b52eb642089c510212eae41f88d4975319cc5d3c79100792e9649d88371747269c3ef4ba1873e00ba5cfcb830fbd2e763f089a71376233416f4b9b8b1a2e6641e8940972f16345cac975132624fa5c9c58d17230b7c4a08b8f92ce234a5c6c9bb12752e2e5c0891697132cdc4684b878fc62e164088b83934a2e064e389c496ff26a44d5898e96fb17343f348a39346228a5bdc3310fd1238e42088e296f322b441d89ad0fc12dde41e891e96eb1d444014b738ba21f9a5b8c9491356272a5b7c8591227268c4894b6d8fc22cf659e88cc96d7222445bc985116d2da6160837f05b52d9e22f86c896cb048c31684ff0a1a1c825b1c5db0fd52d1e27f8b4696c30afc4e289cb108220e446588f911b60b7420780ad05d52d7e132821696bb10dc27784d308ca24844d9890696b71b6436b850b0ebe00ba5acc6d90dae142c23c4b578a722d325aac22d0e452d4e35787270e192d46357872f0e152d3e4db897b938e25ea5a6c28b00792d2e2808253005d2d26113836e968f14044004b45843a0daa5a1c3ef07da00f25a0c78f10352cfe4b88b3d9376269a59dc06713c52ce63628b37907625d259ac08305d52cce592894496631c544014b2f8cde19b401e4b2d906e233416e4b2b90560184594c829000d2c9e41b893b0b152c96420893896471b6c36a86e7036d2c1e00381ab160d2c862c18b1f8b02003a58ec615005d2c6e1ce8afe96331c74391825f0a0200ba58bc795162b1e4c01e4b1390ae2c46013882b10952c3e4138061104b20940034b0d89ca1c82585c06100d22c260038b07804e20944d98848960b271c46b4b01806a154c5808854960721044d287da960326cc4994aff8eb21d5c0174afd878a204257dc73915f30e243fa4af788be299257ac00715e700d441489b510ad2bc642b803495df1fcc576c83913792bae3eb87dd132e271c4d24ae98666035a573c57d0afe003a572c30f0fbd2b8e184831b1425) (q (ReplayFast.packedGroup 6 0xbf26fdc36f06ce045458c4c138ea21c723b5c75f18251da63b4802d0ed50a8e151803510aa230a487c9b3121d37e616383c506b137de57e88111beb0ed45094df3805600a43b64df1968e00ba6f7c9bd12c2363c3fb4ded879a37ae32988129bd30fa45ab4de78c4a188c0174de58c3e18840174de38a2a168a6f0c02b005a0e8a6efc3370fd537761ef809505f1376651e837914a9373e283856c9b9b0b1c6e2c3af05d126664dd89990fad36be24c8684976f06c436b4ba988be29a24bacc9f175236bc4ba8c9f17f62d0c5db88030eb62ae26d7cc9f0e961e24401881d168637124bacc9f12ea16f46d78dcc92eb327c5fd89750e4a200c6d78bb69b9316244a0c9410fae259c4cf4975993e25d46d7cdbb178f1e441f6881c92eb2fec6e689750b921bb43f4830106760cd45e34c9f8ce22d025e3ca7d19ba374464f845f145e291c4ed837300ce2f1c6d74db9855e1e443e849759b9a16f45fd8bb710061d6c3a587251b922f7440f8b411b7200f41f283f312e937263c88dc910392f763398bdc9b9b2fec5db88030eb61d2c39287e70dda1ed440d881d0ce219cc647803d1b930f8c1f88dd11b9e25d666e8dc91b9a06a43638975132624fc6ec83731492344c5234dd99462344c5174dcf947229441b982c11b9d2fee2e28be8976f15ec5fd81231b8a1e3c3c88dd9005a00f4339881f028605345db85730c5137665fd81231b8a1e443c783a31bb219cc01e4ddb8352117c5ca4dd98f1e1e4440f8dd787ca00f25fdcdc50f1e1e446dc88010eb61ed43f487e7060217245fd4dbf87e6207a6dcc2c1057e36fa5fdc7d917f636e46eb8ab8978f2f1c16e4dd786e2117c6e9c9e7171f019c5c785889b8b206c40e86610ce219cc6e18dc50fd21f9c2e485c51ba60cd41fa827d0f961f443b0856c9ba737541a04dc5903a206c33886731b86198436f86eb0dda37146e98dd587e200f26e9c37107ea09f43e787250e9615cc6e78dd185820afc5084dcf9572373666e8dc91b9a0c5c1828a129b9b29f46e5cd2b14d1372666e89f913f6371e22f8b3996721f5a6e2c7c10ada14144004dc387c600f26e0c5050f9d36fe6df8dbb807a2d0c6dd4dbf942236f601e83f31b7719cc40f4db986e2276c6dbc0671b6b0b7446ac8d5120a250c2c54bfb97f629f440087b51b6236ce3f385bd151d36c62b98a9497f72ae45fd8a7c9b5b181c22584e897f71e2466e857517f533763578ac497f71e244008da70f6a097c39287911b5a16742bb857915922a7c3f485d50ba217340078c050602279c5348aad073a18d41198a3b1352288419a8bfa935333744d48d1897f706ec502819d0352004c0de86c717f607926d6c8010f6a36b242ac9b310a92ce659c899c9b5f28bc16087d69b5b2b246d5c5950fcd36a622184e89b4f047c6024da58fae26a42d14da3806a022c42d898510e5368616082da972b16245ca86c89b3f1cf43634d9d815a162a6cdc2a10f6536660338cac9b2f1ce422f8d958fe6364e6018588927b26ac49e4d1f8b4212824b9c9ab12e521ee4d5887a923f347c48f4d8d857e329c1818d8c9b2326f448dc9ab1235363e08586889b1b26f446d82ea91bf241446f4b8787760c3c5c34d8b996620426c4c7390fe5361e2a88d8582c61a3a6c1cb83101d36064c888fe9aff1ce46504d7d99762f226bdc7b11323264c4c84d798fb6310e62185889ab7356c2d14d778dc2302a69dc6391a752e3e4a08b8f05b935d622685889ae70ed44084d718e4e33f26b7cc27101d35b6041830d1a320eec6b5cd2105d51616004800d0b0935a637087d290b3216401a4af3800e070c5794d678eb6200a6b2c7750f9d2fde5fb8688907320e43f1496592ce25926b1c7290fe52d3e5a7870c9ac32ef43fe4d5f8e4a1b5a6aec37f0fed26e64d38837906e26e46534d5b984625726acc7dd0e722bba6abc7f7035227164e18bab05b5262e3d589c5138e262a6aacc370fed354e3f98d51986e203a6a7caef0fb935363448d4b8fee35265dd895e9a8f0cdc06b4d399a7234ca6a2c2bf05b5350e06d85ee9a831c944014d3f875a1eb469ec7751039100620086889a772c0c4074b6f96de00d269cc8390fb534de2e287ec9a6b019c16f4d338aa21a12698c3bb185234be1748d2d9396236e4d588da9a5706a416d8b8916cd34a64e78b990b11349e04c832f01ad34960338ba49a470dcc1ac4d219296347e4b388dc98bb33741748999137623624d4c9471376266249dcc5d127520e641c89a8928b0dc43fb48418106058c2d38945108225743444d1d82c61a2268dcc2313492e965d2858a9a33020c2d3483d8b4e20f44a54d179272020c42089450b4d342e68582dc9a2b0a843d64d1388be16223e6c7750f9934461b882da9a1f1544686c6350d09342e61188ca9a131ddc4074d078b0603e267bc6af0e4e33da682c7751035340e19a82fa98bf317c3634d018fc62cfc3634cff8c16201267bc77719ee203a60dc163183533f635786c699f72db4171483b907625d43634cf9864e1f82481ccb708be2e5a41fc83f120533de4e2884119eb25bc3634cf38eee33c631f880e99df162c60187fa99db0b1c1754ceb8aa21eaa674c5510f65339e0418ce5875e0baa671c725100d3386357873108c21b1246bc8d7138e21da66fc72f0fe9337616387d699b7120c25e85e099b3) (ReplayFast.packedGroup 6 0x221a5f7c12b008e040c072486188b2122a2d2c0df01c2251c4af86850d120554276851302ca2fbc44888930b4a10b4218892110aa2c4421d8371051e1354109873310c13ba619b87e89dcf1acc7684ee58a363b4426a845d09e21b2a771c801100a0e8457f490f88ca241c487848a9dc30f1c1da8eba9dbf168c2d3851b09321a144ae8b81102626cc76ec3c71b453b6e43888589db326cc769c99913913b061608ed3128e257c2d185a70d0a1a2428a812b1d820c1418b831d17de17bc4a9893d1d9e223a5f7c12b01be038c0b28bef01153b0628a81a91db21ac43598ecf1272250c4758bab0bde17b46d080df01c613b47604ecf8d661ac42c4858b08be01847674ed983520b0444788bb0fae254c5cc8bab0bde17b42c589591b42037c276806706f63b5e0b28ed590662252769c2c1171a233448289990b12162c4ac85ef0bda1ac435986af08be1184034806700c2038476885a31846257434286890a26249e0b284d5124e2252768c51b1d9f122c00389149d9b0b045c688cd13320b7c6d086b10d6601a4030837b104a2124765c4610b113b2641689249d8f29e453b863514e93b1654f8a8f0c6a2ab2761c9e31d762782760c37b16113afe41280e11d7b22440b24ebb8d0a1a244ad884f112a059408181090bde162c49e8952979f0ed45e789589d7322145784eb786360c7c4fb4eb593962f94759c7dd1d630c7c18489f292b30dcc4ac4aa995523ac454d864915153ac631c863f15112aa655b8a990c6a2aa2757c2c705d13ab610f871e8a6f14b429b84c09d570ebc754c37908193a9e1168dfa82b30564752c54f0a922c4a751cbbd19bd16ae04185aa9d1f3a3c4f84313862627cc19489d486270c5418989d29d43288c3978a1e9d3f0ca400981e89d3b05140bf4e9b8ed600bc23b86da9d330a14144819c9d2f289c52089b315bd3a561168e5b0e393a4e72d871a9d2300ec2998723129608ba747c9d713662752746c537092926ee6fa89ba9d170ed41e28a129beb204c4d98df497b32f64744cad50e5e2b0a743c9b3144a34245114bd995aa26d456149c799ba1cbc36249bb945a30a450849b58d5e1b124cfc99f159e1cbc55e49b3878a204a33dc53b0cf619e601b879e8ceb19e401c86749357053c05149a388e212ea4d0c9a113e60c344e949a186460c2c4ea499f8e521ce455d499d92ce287a4cdc9e10106286a4c9c37f0e72259c4c2caed0fe925b638d894b0ee525ae36d892f833224ba4b3c1a916d12566160831703520b6a4aac3af061610324a8c5d1129f1b943f6494b8e36094c391493182c60c8c209492f849e06da496cbe7081923de1ea8bd8804f23dc013400791ee001a43ac8f710e900d64ac803490632564418492992b224a244bc959112d21ae4ac886a909f26144274833930a20ca417c985105d249e4c28926918f2614463488b9346222a416c9a31059226e4d1889a90e3268c4384869934621a2423c9a3108d1ae64da86b8924726d449148b3936a22ca433c9b510cd23ce4d988f2916326cc458489f9366227a436c9b310d9223e4d5888e90c726ec431490593762542472c9bb11c923ae4e3894e84972414125413d920a04f2026c9050099230648288ea91032414440410f92ce043a429c96710a522fe4b38954917b259c4a54861932621823ebc9a10fad22ee4cf87d6911f266c3eb488d933a1f5a35cc96b0d71222e4b686b88a4f24c429344f9925a13e2431c92f09f109de4608276849722fc1254861917a092a42ec8bb049504f6447813c90b7223409e410f9116043a026c8630099214e430804c806b217401a484f90b600d2013c853004d213642680269067213c01340079066001a418c831000d20be4178006905b20b40034e858d5e371a5b0c30716c1335e18c8cd69c530cfc7144bc38dce2f0a710c33f1c413a0e1978ddc9d031b9469b4b5f846e2d7a6d4c4fd1b5139fe37387ec9cfb058c18c840e9cf7048c3188e79805a0eaa73bc01901ad39d60cb81d88bcb1aa4351817b0bc939ce3a588029ce30e645f5cbeb086539be271871a9cdb05d42194e6b8a7614b43e84e698f9614bc3e94e67860e2cd24c0c993130135866b087de9ccb006406c48cf9356233a4bec9bb12f9215e088842c909739343c0803510ae26d442587f30e6e1cd40134e63822e0da2730c14b06d1397e2b486a89cbb1e343c5803c97d7200c5f588049cb71d343a7802e9cb32bfc4014e57844a0d9a42ac8550069395612982309ca7198440f4e518a7e1a32727c4fd0db5119e25084a3086a119a726c3910fed392e13a827305d139261e68e478c8a204a031c06307220b72428c02712b22142722c6490b45390e39487f49c831a843e94e3f8f96141c3e84e3d828a10c271dcbbb128d38e608e802e9c6f17243f54e039c061eaa71acd09186e358a719c179085d307660e80349c632114414c829000d38be0138463109a242e4d1890a9c5b09a413382e8921326d44844e2b8732200a714c6f11c3125264d589490b4d389e3938a7e9c4b00640674e2383360d9a710c0190bba035a70fc08313b938765b88d189c3730dc3fa4e198bba1fb270bc22d06cd385609f811102fd384e0b98e1181ea054a707c6ed0fd1383637387e89c171bc469b4e098de21fb2703c56b0fa138163d68e038fea38065dd898c9bff11cc36a4dfd80f2))) (q (ReplayFast.packedGroup 6 0x272c4e7893d184a3bfc44749878d762aa44c38ee115be2adc5078a991e022a1a770c98715523bf453a8a9513fa2a24545831f0fbe269c4d289af171a24145c089650b1617bc409806701c23b8277ecaa9130e3bf27a6cc170b1130ee61d89a49e9725943424efd953e2ab416086bb1e96272c4e7893d184a2f9444789650b461f6c77e8a829e97204c1e483c7076a2b2453e87db135e32ac4b28eba9e931d4438d88011e8f200c5a38f3e930f261c5664f4591ce254c76fcc9906ad261e5478aa9130e3b7c5564f4386f621227a0c7511002200c36a85091e7f048c3144edf95523b7a79ec9d91972292276fcedf117a273c79e4edf8d76168c1608a7d1dbe3cf640989b3076a28845bd8a52930f261c54f4f3b96e2203a4c3c98715593b7e4e589cf127a223c4b28efc930f1b7c53e8f2f158e34cc4b0895f127a3094482858b0b1217bc2f6806700c2038476f488b837e222c4c38aca9e7320fc4e84987959a261c5564f378dbe1b5a79acee514313cce150831708193cc619e89e69e5f1b945344f2d867a1fba4c3caa9151e261c54f4f2b939627244e888cf11ca20fc16e83591cfa103c08180430252039c0358869110d3ca61e282ea930f261c5024f0d9392203a4c3c2c10b0e261c1da831706e62ff44e589c913a2233c612888f11ca20fc6d082dd0b46169c1ac8e7d0342010421e80df1e19261e4c38f289e3734645124987930e294c78d8bc1158d3c6e6848777139627244e689cf184a24144c889650b46120c7968f1b14d2174423a8f2a9e371adc35a8f1a9e5b1adc35a86e514d23c6e2a884870f563c6c38280e30be53cae3f784bf067a006a4c3c2c1133227244c38f299e12294a4c3cd09158e2f04529488b837e1aec5548987154e2ad456e8a97141a2b84160831f0fbe269c4d288cd120a26645c0888a9e431ddc69d4987930e2b3278fc2a119d13c6e00389151a66122a4c3ca8f130e2812783c5d30971261e5548f21130e272c5f28f1a985b1cb45884987985a241446686bb15922a7c40983b5078e0f24407888b149e3c0c55786b50d6e1c1c3c085f310b2038c416488b863e204c1da83c70792203c3ef89a5135e308c4b285a30b4e10f42918f0710b206844c3888a9d8326646294c2d934e3c6a0dfc1bf1571261e4168707130d06fe1a48ec1155206fc6168aa7156a2b7454b8a0d15c23c2c0d48bcf1e3d30b65548c2d152a2a644fe831f1e1606a45e782c1134e26945258971119a2e0478182db1026203c548837d06f60f241e386af0f023c9e3638af10e622c42616cc2d1e413c961be8f2387920f1c5894f218582265c4d28f210fb6282a790c2c1132e269478dcac91e170c7c3ee4c2d9e362aa43578f0b185a27fc5508f03179e2932785cadf141e3c2c78ec959167a3182616c6af1e3a282c5038f031d6e27dc3ee83b5185a269278ec1a9179e3c7452c831f0fba3c7e4d389a5135e23344828c23170225942d185a71e0e204a78ec6af1e3e0c7c3ee8b831e393c7e7818ad09e3b2f3c0d486af1e06204c568831f0fba269c4d289af119a241461189650b463c1c2d34f1b85822aa455b8a0115662f3c18f8a4f0fba3c0c4d38aaf0d5e26620dfcaa9037e2a3a78cc0ad0d1106fe0df8a9e9dcb1fac198833713b106fe55681bf15960eb41608ee5133227244098acc9dcb281435786b30d620b041d68ee51e16256418b83731196233447188fb06b20d5c20680e3052a0a6c41688b504313b960d483ad1dca2ff278bc5d51bbd3c4e03c82f88b4b038c58441bf837e281213bc30105b906fe16081a90b4a06fc5708bfd13963b9444741bf85823c4c4cb88bb1332223c6d2895d119622f445f88d91392239c342868912b2169c2f785ed1026145427681550256297406f80e308763c2c64c835706e20dec216842f10920c04198828f10aa20945158e4b037e09da789c1a90d5e3c4c3128ee510263c2c56a8de712b22bfc465880311d6094478ac5ed098a1c82772c6af0d661ac44e589c912e6309448285a30bde17b40718ec91dc93c4e3578f131e162b544ac831706e6233440088fb0e9610341508ada9e271acc35881a905822ff44e589c9119e309447285a7100a0dc41708da106b20104182831d01c220a4788c86f01151e162ea8ef28b4b06a41608785132e22ec4cc888d1b4a257446588bd117e27244ac85a71e0e29744ac81a9058217bc2f68689069a0b846d080ad06020c142d24f0f90d22132783c137078e203c291884f112a17bc34480df1e0d1e1656586b30d6206a416085870f0a233448285ef01be038c1a682e11b420c74786c06b104a2192785cad51e062972784cf0315893c1e1a68165063a36824c3c0470be51e1635786b30d62251c4af89c90b46169c09b86850a2a1e1456a8f0314ba25641d888cb15e223ac41480470bdd1e161e3880f1e0a00d469989870f093c161e3880f0a462dbc2454f039dc618943118eef95fe2e844014ec19d8228ea762c9050bde3bbc2f64ec19d8a3b02780c31f05821f7c4d389a5135e2e344cc8c231dff25942d18efd9dee1a1277dc9ff154a06a418f87df1d9a269a760cec115713be6232800712193bde21e85150b121264279890e9d8329f45478a9f155a3b045024ef585822662779c33d0fd53bc6475897b19321c32777c5a30b4e3b9c098899901ca3bb61618eeb905a) (q (ReplayFast.packedGroup 6 0x20144018f951d9a3b847d4cc7313ca2a3471bc33d1c6d3e9e1e4880f1f3e06a47d1cc7315713e7e0d081a913a220fc43189cb119e35047c582c1139e25944e488e512e629447cf8f950ea21d6c4028a5514ae0dc47c882dd06b20184094882d109a153c3454f9f93a220fc43189c911ca272c46d82c110063e9c1b88a1306b204c41754f9b8bd2281440789cb139223944e8883f0536233c7c582c11f3e3ea47cd8da105be0dc440288030c2e3e8a7cdc80f035231bc7d5880507423e6a7d5c6171f353ea61e385e9101e272c4e488e513a220fc14d88cf1f1625cc1608e8b1f5236841b888051f2a200a7d4c9cd132206a45288fa70e4a1d6c52b8ea50f553e9e4e588cf10060dc416e8ee100ce292c4ec85c91dc93e7e2f48a05101e272c4e488e513a220fc14d88cf1f160b047cf837105ba0d64030806701ce220c448816517ed3e964b286889f3f17a4502880f1396272447289d1107e0a6c4678f8b058225cc40288030c2e3e547cf82df1f47019c39289cf12ca272c4b98f9b0d9611847d0ced70d113e7e4e588cf1f1606a47cd4f9d98e6287a7cdc9cd13223e663928c0518e62af47cbc7ad0f560a5c7524f958e4a185c58e8aff0ece295452886af03521b1a14dc8cf1f160b041da8373081a368416e835906ae0a5414d81a1116f01840738887111222dc10c8f9110593e4e36f87e89f231ad44474f8f80ce39f45f882dc9f1b088c38e42a593a220fc4e488e51396233c1b983b50bd2368443184c70549231e63a8a090eee3e32431c37302b6103a263c37b058206ac11c8a0306ae31cc1da89f6854b272c4678f8b13a220fc4e488e505820ed41b98f87081a0d641ab8da105ba00cc021818b01ce221c444889b105a231c41981ad08b20a94263873b0a9e218a7c6c34d140d3e2e160837d1f1301a416e4f8793a220fc4e488e51396233c16083b506e60d641ab82dd081a010c07382651d713e160a2842e9edb2214459821906b6010c0734f5b91662bc27aac7550db53d2600984a29e571cec2a787aa9e4f1abc3c18f269df705943454eef83522db46d04e9783521b2a5c8c1bf15962e442ba8a86972315d44fd8b910c7e15ec53a4bdb84de2f6a67bc33108552e4616085e9172229ec6398a49076a0dcc18b8f2b10252e460d48bcf149231d45408cf714fe0d3677186150c2e3bba125c64f0c9a3dac35b882915e20f1c3c18810837f2ab456682c11eaa06fc502824b063e0d3431c86450c8629dc5538b91153a1f7c4d389a5135e2e344668b8112ca3a5c578885910aa22444cc8ebb197216242c5843900d20184588882d09e606343478cc502c93aee18f8d4185823d6a1a6ca05063e29f43ef89a5135e2e044b2834d153d2e463ec8efa869b204c1da83c707920d3475d424b84962a145538add0c722e4440989b3076a0d345148a5b13de0cc471b4b918c720b044e589c9139e274449e888f120a259441f8cb90bda17bc4f780df01c603842e48d4115821f9c3f58f310dbe0c041da8373081a0a8456c424b84963db45c84e97878e20443ba87831e922a8243ec91d10f92e4654f8813076a0eb41a48b9115063a5c52c834d13da3b0e04c832f05f12e46407877510260ed41e383c905820d2453e8b91069a3cc42e489e51d863d244b0895f13d23a3e44789050e0e17b21a6c2c1063a019c65c8939128623ac5d585ef069a0b725c8c1a9172217242e28e8f1d86276c7c1c9611d7f117c49e85889d1f0c7445a4b918fd60c0445a8ee51d1e0cf44dd48b580ce2e4465c424b939e25944e48905139624f41608349116a2a0c5528639111e32e42f785ed01be038c07084c51a822afc1258ad11e921d4440188010e42048c12882850c5208bc284829183321b6a125c43f139224144e88c990d6e13342678705105220944248af106f60694148824a9a8310fc5e786af0d6620a400388931256059434584ed0a26135245acf6d153e273c4b289cb127a350475f88b51f0632e479885c90b8a1a144f489e513b615447a086df13d53cc679887ea9f0729ec53f8f410dbe1b945408d3314bd22d64e8883f1392241447289cb119e0b041da8373062e0d646d08357081a038c0d081a5052a086445a85ed111e3b7e21f882c9d7f3b7c75f4f819a6627aa75fc9cb127a27241608f6b139e25944828a7d111e17bc65c86890d6e037c0718ebe9dbf272448288e505820ed41b98ede9a83272c49e8bcf1a820c0418e87eb0b9217144ee8d1313b535060d489cb119e36841b88d411396233c6d0837b06fa0b0416f89cf12ca272435986b11f0217242e28ecd13ba297c02e882d0d0a152c4264f819396233c16082df0fd629f40338f319e62294a6a0c9cb12e635043634f7f8132034a7bec3b5064a2f5a7bdc803100a189457f4f799d6e1f725c1c7dd170626ca7bbc5bd0fcd3dd63578aea9ee726644d34f718d5e265a7b7c6eb15b53db631c8a9e9ed71ad44cc4f698a961a127b3c155085d3d9636c86d504ba06da7b1cc8b0ad93d865058f3315ad3d7e150840c9ebb026417c4f5b86f63d660d282da9eaf07a40f3818903913d562b981be9ea70a844984f51953e3d3e31c8aac88df1d442378f019bce200277fc2a10f613bf6567855114d511be3b3880304b6094436d871d0e4211bc29a8c82930f2484424488b8dbe3cbc2a88ac6837f06fc44589869dc3) (ReplayFast.packedGroup 6 0x6845844ff7808e169a7fac2c11a820b7441980431fe72224073432b86562b327f3c12d0d110cae0df832b1fce2ab27f8c2c1137a26dc467888f11c60d641ab81950e12086401081a501ce3fbe03082e09fdb2f7c7f5cfd913913f8e1bf884f1112357416089bd136e233c4718fe306b13fa638482189fcf35744db8b811026190c322881106fe0b04471835704de0d644de893d0bd23efc42788891faa039a7f2c06905c13f8e1608f8b05ba01840734fd580d2162a7dfc0610b150cae0df8fbf06562ab25e9c65117a5238629185a286570ed41e383c507920dfc6ae89bd136e270449e88cf184a2e044b28fe51faa1f647cd885511c232e41954fd5876a27dc1e283c707920b046d08f8b05ba018403389d317023f8c0d181ab1fa93f961da8a531fae0c746ae837f13ce26dc5c089c112ca3e6c4de8c25119e24f41da83c505823f8c0d48d1305c201847f2863f0536169a7f2ce371e6a17745304fe39fc618fc34285a31dee265a7f1cf350b922a3a7f0cee513a93cd671b8f349f7f3efc5058c551ab93efe7df8ab31fbf0c7c7eec7dd1fb7269c7eccbbb1ab93efe7df8fd68a331a24407868502aa1464216843110aa095c44883a9020205927ebcd5d138225944db8b81137a233c49e83c707920b041bf8da11f16350416e81a100c23f5622a8f9b8c863e6a05dc06501753f4e40288030ece2c727e8c85515e22e942c4846108b2212402f88289f9f3f344cb86c9059a20aa7e6c6b30d6220a27e5c63f0b4d06fe0df8aac9f932ac43bb8aae837f06fc5654edd889a1b6222ac85510b220b422a88489723066c117429b87923b720dfcb91037e0a6c5664fc786e63e3a7e1c5dd1f313f0652e83af145533d64cb8cf4854b17246ef429b85360a947e08a0b1f863ada7e2cb0310253f0e6398a0305823eb46378aff140e3dce3ed86af1ee53f06152829b1f7f0c7c5644fab906a216448a88710116018424584c788be1632152c29b054a131c56487df134e3eac7d14f95908e005a766c26b04e6078a45bc7df134e2e3445b48c788722662263ca0b18e6280c3ef89a71d9a1f7c4d388e518e6280c26381a3118e3e527ddc855109211842c84f958fbe269c4668f8b134a2e045c6880f1022191432183c7116f215442c884908aa3e7c41642a585360a947ca863f116e3e9a7d5c1a91d993e7e0308ba488ab11542c44f9d97ca239a45bc5e905360a947ca86450c8618fc1da88b71f3a204276dc2eb1c963b6c0464f9d9f3e2eac4d88f9c9f3f0dcc1da82c10bd23e2c16e80611f3e239c1ac8bdb06ad3e7e5f28f9d8fbe15ec54a4f958bd222dc160881307920f1c1da8a590fbe269c4d78971119a25947c586891f3a05940338f9f05ba3e547d4c37110093e7644888551f37256c34248b793962f9445b87df14b122de4e588cf1a823e2c16089d1107e272447283b506e6218c206835906ae368416e8295031622da16bcf9104310a9616085e9141627dc1da8373054a1f7c4088813134e191432188cd11ca3e2c16e835906ae01845ed429b8582281414d8317063a294c7d682d71f3618fc7d48fab1f3a31ba7b8cf7112dd3e6e1608a0505ae0c747d58c6f1f363e1c4b7897718462e045cc881307920f1c7dd85a3132e148c21e86b315e23c14414845f00c216327ddcfad18ea2bfc67b8777151e38dc4f54fab83523eaa16bcfad063a31bc16b863f1f5206a47cecf8712de2bfc7b88cf685af0c1418b831d18de203c4e589cd12e6264416b87251f0e3e747728c7318ea279455e85dd0f56154453342d785ae3ee649e858a9f0f1c947d686c715fe337267bca911c6e27a214dca051f0e0a6c7dc8cf70c7e31bc7d68c7515fe3eea67bcc6f1f3631bc3928cf7100a0dc46d088d1166e3b8c66e86c699ef31bc7df8c750ffe204c1d68fad163a2bfc12c8cf71d0d3efe76689c89f733e1c7dc863f1f7b15ec5474fb9940a0a6c7dc8a051f7a272c7d94fbd92e6233c6d0837106e63e544024fb990060dc46d088cb17023eca14dc1a91f560a6c0d48fb30c7e19147dc8fb10ea21d6c7ddc57b15261ddc5484fb98692200c40086170746294c401825706e2203431f81a90eea3ef446688fb081a3ec41508fb91f753ef6401825706e206940d081a90eea0b042f48f8b05ba01847d88fb91f760a843bb877f081a23ec472835906ae2dae0738b6b04313eee2bd8a929f731b7c3e54fb390263ebe1da8a529f3f200c1b88db6853706a47d5829b079219147cf4fab98de3e6e7d68c7318ea2bfc7cbcabd0eee2aea14dc5e913a220fc4e488e513960a6c5294f87940a3e6c322863f1f0e3e5c4088afd075a3eac7d982c118de3ebc4658c6f1f5a2bfc2bd89971f6f1abc5484faf8582368416f837100ce20147d78fb5867a0cc44ea4f998dca1f9a7cbc9cb139a25cc46789911f1635046d0837106e6201440186171f2a3e644e588cf1b420dc4401872506e620144b98f950c2e35047c589cd13221b1c357872518ea2bfc7cb8ace9f0f3e6c31f8a0503523e1c7d58fb398e63ec62bd8a8c9f5f10ac12c8b1c9f573eac4084f87940a06940d48f9b0c7e190c32289cb139a233c4c88f8b1f0e31bc7cc8fad8c2e31c27d5c3b51f4d3e1e4e588cf1f1617a47c38fa78af6292a7cdca050582203c4e589c913a225cc467883f1a823e6c1e488631f4e368416f837100ce)))) (q (q (ReplayFast.packedGroup 6 0x2e48229039034226640c981e4a0470c7c18b8a58a003408c7d79001136220fc7cad0a114a50b6642c8f9505b13d867b0837320fb23f447d88f9119e23945c08d411b420d6483e8356a1430dcc7af502385821a0456b8a57063e0ed41b990230fba269c4d289b1119a23945c0883f05ba0d641ab8bdf1022103c084813504de40f2811cad7063e295c1b98eef157a0b043ee89a7119a0b7483b805b150231262e58c4885b32bc445988851d760c7c1608f8b17b6265c2c582c105b201840f280e70326408a4abc6490ca223345c68f8b1f7e255a7b0ca5906e63d8284fc1a90e760b7c363909d80ba3f3284dc73f0fe5426614e87b287030e0484bc7410fe93676612893d1b3a169a7abcd490fe5230e42a88591186228c7ab82a704860e043fa50958e6e1fd2849c32302c61042848c44309fa11ea195c3b50655423e7d28d5ca11b211c426508b8a9e13dc3d5508982c21a22843c4850b454216020808ca07b40f40b3508380d2116c7914fef83523fbc7e650818bba253a7fac85111720dfc1608ff4a0ff0f1c1e48ee51e46411c7b6507d97be20440d0813504de409e5788777204d41ee4db8b8110223fc616089b711c60d5c1378035109e22e44448ff0a0f31b5c36d86e508f13e9e7d38a4ca0ef0c74652507588721622576caed05b941ae81f86889feb2da47fa906aa0e71b7c5ad507183be1ec2837c29d0e821eb2836c813079226cc782829b0b59040e6ae8d490d09008601082c10212040c170906b86b6068410c500f8632403a834c0790b4d419e3bb8f6d15e1351e04c85c91a8d41962a887b0a0c723ac4ae5061863a332c6a08b10a0bf0ed4799c3731e6541767b58218a0b70ed440950598a5615c282bc7490da9415618f8a04a0a71b6c828c92f0e41413e56886af157d3b563448685025605942a78ed4a09b0ed4825c3731cf93c2e7858adca0932c0c56450478a9a1cac3d55045802631b4047c0b900ba023a821c0df0bdd41063448f9b207f059481ec84f112940ee272800ea07301f44148999087a168a089c1d105ed0146089805100e540de47288faa06b15d454f50339742201a818caff100d40be2ba8573155140b62b98a4a97b70b0416e835906ae018409a8bda92af0f1c1e283c9171a3b9414d845510b2213c58880051226255c32a85a90b12116c245502b8ea2201a814caf1204f22cc10c5025888e14c4248502384320d72810c1a105bd40463a886da99970b041be8ccaa01f0b047e34fd784161c72794c31f0fbe2cf47c54ee587920f1c5784db1858e3ca2493c813078e0f243fb87f30d0a3e6c1c084f516251466586800e89db13ec2b644cb86f20cae0b1840e816302c456641bf899217b2058c32b069206fc3f884cb060213b450089ff0c7240746ae83ad07920f141e383b5137a26dc4e089f313ee24f46128b8112ca249c4fd851914163c5c4e987eb0b7a1a244fe80b10b4d14664fb8a0113fe18e418083210a31249e31c830119721462276c4cb065606fc182831f063a13b46d88a1d1566249c4f14db1a03a286c55289e1124f3f5c80d44ed955a132c18e8317063e0c14180832b037e13b46d889271aba27044b289b717020f1c1e483ad0fe20d2477285191d15249e2658301062e0c1418f831d037e0cac2768db1078e0f241d683490fe2403c52c44ed878e0f241d683490fe213b46ae89bd136e27044758b8112ca404431c880f124e146452449278c7224f41e482c1111e17b42f7851f0e0e10fc06f85890d121a142798926a023286c52689e10a323f5e1528aa889db0f1c1e482c1154a18e46ae89bd136e270444788eb170225942f685ef101e147c383843f01be20d4427892b112a13540b284ed0d15132e19582c1037e0dfc2658a0113fe18e480e8d5d07920f141e383b5137a26dc4e089f313ee233c6128be511d62e044b28da105ba203c3ef8a0b06623f5c4fd8f170fd6274c2de868913fa02b42d34fd780c2223c2f6818d202d132e556832b037e132c80e8a9e8997132c75ecbab13863572265cfd720420ed41e383c905820dfc6a082dd099618e46ae89b7138223ac5c08965202235744e08965136e2e047cd868910aa042475e44cb878a286c8028f1709962782810c3b5078e0f141e483ad05821fc41a4901f1aba26f44db89c1119e2f944758b8112ca35043ee90212023404431c8f9b0d0a2bc458884ed0bd9408652c8a270c7227b41978518a03f3f745524fd785820dfc7eb901d14ee35744db88e317020d5c408881317be09bc3228fe2a03b18e480dcd5d203330dc4094fd79fae29f24c3c98709a9405e28f843f15e94056098804701cd3fd60998ff4a0272db416e500987ba00f26d8c63f1b6240243f550119c9a2bb40314f0f9e1e01aa7d2cfa51381271e37e89c69dcb0ed41e383c9075a1fc41a48ee50baa40244ec863f201f35744db89c11702259428c500d8082169a805c6df16f50cae19590069b6318fc6d84fff86621faa265c37f0582233c16e805d00c636840d08d41115635744df89b7138226044718b8112ca132c1da83c7078a0f247cd86890d0a00d40598ea5114a23247ff44cb878e0f24160837f0c86203442c8af1105a2c447b684cb0e6a1ad438550098b7a17544ef50078aea29f2802c9bd1ab9400e5f290018fbe2b227ffc2a70392079a7fec57515053fee6d08d411ff3) (q (ReplayFast.packedGroup 6 0x141c5d04faf8c6642ea785cf0b1f5d41f60098067063a0b0449e887b119e223c2c680b705be332c6a0845b087201f47fc50459cb218844024faf9f5e2b1a7d8c6a70d5a14b42b74faf94a63eae18b90a49e1702c45638f0b15952e4e22f8b929f531adc4164cf79ffe2aec5118a9119ee06a418282df00ce15cc53f4f61957235c60d48d709e5317045474f0b990a2ae40d488711dde33744e589730d8e1c9c5624eef9a122b12642cc850c4231c2743c5cd0fd5092e1258a0490e33b8c31090c88497092c81182c11ec10b6683e90a08497092c5638acb016221c416c8ac899c72cdc4464c8793221eaa16cc01f063e1f744d389ad134a2e34466891d17020b647928f0b19c61ddc4088afd07923a1c546857314ce321c53d4e87863e1f744d3897d1dde0d2c5a94ce3863e1f744d68f0b134a2e04792891d134e23345c689711e523ea47d5881115fa0f246438e870c9a338a643cebb063e3e2c856895b0a42411424e801308be27945468c87143d338e18f87dd134a2e0457e8811134e233479489ad132225c453d8e8714ee3bbc4ad860b06e2338c3d54fab863e1f744d388cd1e5226945c08f251d762e344b885251f5e193c7d5831f0fba269c4668ebb12e229ec7778af106fa2c4439d845d1d2d3ebe7948a7d1f5e344c54e4faf863e182c7d88eef08be429a7d4c2c1119a25c453390b314bd3ca618f861b1f523eba785c31f0fba26945c08f25134e233475d89ad123a26445c68f0b0eee204457e83c91e52427c82390b118e642ba858c64d063e1f744d28b811e4a269c4668ebb171a3eac53a8a1715e2321c83089dca15f3aec18f90bd143629dc6438f8b13c242b40099044a13f298452f8a15190e32ac4ed4f298eee31cc2b98a611512411c3268f2302023212785cf29215e3c2c5358a7f0c9a193c7d5cf8b21593ca6857857315213c961e38bc58efe20424abc76517890b6618f87dd134e233475d89a51702308c4d6899112e21a0432886491e520b647d587771022411c7928575213e255c800c45f19b13c9618f8a9d1e4a3bba7d5c31f0fba3ca432489a712e21a0416c8fab20022aec5508a7f1dde117c30590a786e2338c74b50018c9240024abcb8d20ba255a84fc31f0fba26945c08811075a2bf44d388cd12e229ec50b8eef213e0dc44ee817b065e10b2800c31f0fba269c5c690012073344c55c5001869a29da7d5c5751e062a8216cc649063e1f744d388cd0582298c53385750352297c16f806705b13ca6639831f0fba26945c086490c663c2c3bb88110ca2269c4668ebb135e21fc4d6891d13220ff43408a63208e3c8c68f8f2913c229dc0bd85cf0c361a9a785d0af18e62a82693c31d060a27b46438a2696ef2ddc469487181622b2400f831f0fba269c4d28971119a2e0440989b3101e1df46938871003e42bc7818ebb063e3a1c7c58ab91f9e3c8a782c45b09393a1e53a8a7b142e427c64389dc90e30c7c3ee89a51702203c3be8813078e0f2468489b3134e26bc43f8c23135a22b41fe868114d62a447438c8715e2215442c89e9112221c481c4d27863e1f744d28b81101e1df46848c23134e349c785831f0fba26945c0880f0efa204c1e383c91366308c4d388cd171a25c41608a7d1e0a169c2d184851572427c7d54f0b90260f1c1e4831f058223347d781a905be2bc48068f099f9a2662693c31f0fba26945c08d092161321e0bd85c31a4d092e058824b2046321c56c8a5b1e160ed45f190a0990f408c80090a684973c245638ac915960c7c3ee89a7119a0b044b880b1217e321c1258ab9216706a47e790b3133143267718e59218f0e7c6f2424b816218cc160831f0fba269c4d28b81119a3aec6438f8b218a092c2df90ba849726643268905215e2a443bb824b1022038c79184cd0be143166398a9ea17b31cc5444c87863e1f744d389710c6642f40d48eef06e2430c53a85bf190e39646b88a7ea187186c40250bd957218cc85e8a7ca17f18cc24b86810c92430c85f50b38d621acc85950c3863e1f744d38b8d19720b6618f87dd134e233475d89a51702308c4ab82d921831ddc40842d98c921944329831f0fba269c4668ebb134a2e0461189ad115a23945c6895710221dfc16c50bf863e42fc8608a7714f6182c7d4cfa91ddd43062e5861b0d4615945d08804a17f42f46398a76a17b172c85dcc87190942e60f481e504ce0a9a784cac71e122b2a85bc60b0cae1a9a784c0b11e122b2285ac553004e24da7f2c2c106fa3f92859c2c11a823e2c16f8b0f961e21227e7c4610e763a5a784c2c1063e1f744d389a512e223345c08813101e34243be8f0914fa42c455c81a905be01847e78ee4a1632b14857cb7507423212782c81307923c1284fc31d19960b046a08ee5213e3c8a82eccb914f53ebe7818aba9e0b168c4cc843d1e093d86853905d1f5e29641da8f609f5f1f744d8883f1f2b3ebc7ca50ad95e22c44855c45b0b1142a609a9026a0bb408c1608ad714ae0ed41b987dd134e269446688e51702350466282dd06b20d5c5ef8811034204d4021826f006a2bc441488b920b9429e81190a314a642961da90a11e72204a851cad71efa295a822c95b0a42128268fcccb002635043298651208a20443bf884f15e2225483081690a9a347c05c5045901a3c8c2a687ab09ee3d2281cc8cd063e0b040098ccb02d2) (ReplayFast.packedGroup 6 0xc5c1828438889f0f141da8439944a3ffc52b42e184960dfc05882e1194a3f7c21c885f14de113c18e89ed0b86173c54a8a830ca61944552d07b1ab929be7ef837f058219246ae8a95137a170c2dd88cf13da41dc541444f9fbe217c1bf82c11aba26f44db88cf11c62e045958b6905ba0d647928bdf1506068409a844f15e1217e406885f154a0c744f685d90b86173c5378a95150619446ae89bd137e24f44c8906f0b12420c2c54c3d80d23c8a42fc3b5078e0f24340864d0c923b9442a8a95112216fc2e185bb14de27b45418ebd10bd2a96406837f058235744de89bf136e233c4c888e316d20b746a081a1154a2a0c83b8f8b13da17642e18a6f152a194483f4aa58b7636443288a9488733f7c3198439187a0c0418e8305204627b45138aa50c922a546938f5d0132007c1ef83dd0b72123c01e4aa59fbe0dfc552857b152a194c3288d5d136e2e044088ff11ff930f621c8ca506fe0b0461e864d0c9e35744de89b7119e238c5c08b691a820d5c79288110342409a61ecca51fbe2a946ae89b71ffa2cae1bf82c111c62e041ac8f2517be04d47f144399fbe0eb41e28a2708720c0418e89ed1aba26f47ae88cf152a19246528fdf063a27b46ae89b711c626fc4c889bd076a29640bd880d0c660dfc1608aa50af62a543288ffd132e2cac3d5873f0e822e2e79190711fc92cae7728aa5127a0f1c1e482c10a7e1a943068609005e08d447484f30992163c7c886b7165523a67ea8f2289932214160802309e6163c0308f6d01ce06541ad44399d7a3f7c1da8a59078a289c1bf82c116d20b740d0805b1aba26dc21c8649152a15cc541907711d110e647182c105ba016c6a083b514b20f1451383c707922a942ba8a8320ee3e2c03089ed02f630f454a86511dca265c7b686b510510b8612580b11e1610e4652901b1fbe132418e89ed0b86173c54a8a831fd60a6e75e83c5101e34243be82e11aba01844de829b129113267ef837f05823af45b482dd034213242e585bb0b9e29bc54a89ed002636443be8547090e203c5c584a09b230f1c1e48ee5089f21641bf85cb0b9e29bc4f6805d20c220b439f854d089e1fd46c88f489e17408c8518fab1fba2962474c9ed02f630f221cc24b0872406c1d683c511d20c0418f831d152a289c7ae89ec91d33f7456444398162092c65288e9063e0c744f6817b20363af4474831f063a27b418283011e162a0c7f582c1101e34243be82e100b6018406c829b003e125c6ae89bd184a223c2d6843d20d90b86772837f05820b840d081a91aba26f449e888f0b1e10e435c4f0b91d20c7c18e89ed060215d45528feb101e34243be8f0b00b6034c03c85a71f0f3f644a34f0b9dca0dfc16082e1034206a46ae89bd136e223c47586b9087e17b2474cebd11d2406c264cf0b1fd6203c3be8b6903423504160837f05ba3b947ed87dd15063e2c0308f23105235742648f7f936e23ac2f64f0b9fd63c2a61dcc3b0fb93c2e407877d1a120f1c1e48b6903423504160837f05ba3b947ec89a70fba2a0c7c58f6d1aba23044e148e98aea23a44099003139523a67f583c716d206846a082c106fe0b742c38993101e34243be8f0b203e3b9443388b304323dc41ad88e711d2223c45f86b9087e17ca7b8c0e301be01aa785c80f0efa34241e383c916d206846a082c106fe0b74031805d1e1635744db88eb10b23c8c0df882c9e170f1c1e48aa50fba3b944d388e51ed932967ef8ad6987b0cbc7bf424b84962812384c29908190d2e18c8ca485b3186c2ce86ad0d4e14b428187e7095a15ba125c24b058202c4785834b0e122b6452d83b506e60c5c16c47098c660b041a48ac70e12176c2e685c10bae30f47c38a4b14ea277c1b9831720522fc483b4c3d8c1620044028de104be0e8c08a811b0c0e1aa4294856e8e132b1c31983491ee230f438488cd11f63e52814c3b521411c2654f864f0c9a35041608a53076a0dcc8508da111fa23ec47c81a1111e23945c083571e4a204438490289f5f15cc5474f878582194c3288649149a0ed41b98317214223f447d88f9119e23945c08da105ba35041ac8f251022068408290669ee3182c3538801100a33de08d887d84be0e8a1a5c34b1595217e033831d1f1641840b4854d08b631b443e8f4886970b043408ac710be176c2e685c119ee0d2c63d89df14ea06a418e806710e20b7c5488f6191a22cdc6b8434b99ee217c2eb85cd0bb60b0432986510c920d2c18e89e513c206a44388c6f13d23dc47c3434b9ec20d2c46888d3166e2e646b8905d13c90d2e1a589cb12e635c44f28a7b20fa299a1a5c7771e4a20447d781a91ae236844b7834b12f62d4a7d7c9e514f6299c578906120fa263c8234f61a14a429c4698b991ec221c44f44f6190e229fc53584c780ce131a67bc85f0b822a3c32490c490bf0b047ff8faf215a0c141608fff1f5e427c67b89cb12e6233c7b0885e99ef0b047ff8faf215a2bf43bb88711589217e4388cf68cab217c32a50ad943e21c45118ce38d5e338c6b8509f8c660b0432986510c92427c1e290ad1396233c46d82eb1d5e021c0e181c1111e429c35a8af4a14f429485381a9215f0dc46d050ad878a1924328865305823c9457e8777214a06a485383711b42232c58282eb15e2021c7e68996a14f21c467f8aa0a14b21c455d509f9436182c63788050d46))) (q (ReplayFast.packedGroup 6 0x19c5c782dd1196234c611887f0935441e3768340a20b1fac3f386e70681440e16e9101919e43fe4de8ca69a2f32e43248d16a1fb02dc46b82eca1f71bac3f750f98f02215287bc3cd05d604e440950f58e861fca879c04301c9425e1c7909680ff0f3403f82eaa1e3153458950ef8fbe346e68d85a8a1db18e440985ef075a43ae06d836891df0e4c41988eea02f01ec80b4ca58bb63292874c43709a52d8e19e8b629fcf19047f350e78112169a872c667103d438e0338ee4a1c30e641b34e4784fe0af2431c3b310c50f261e48e4684970c8412550dfa1ba103c084858aa1bb04342c550db8efa190c40750d98532392c3d641bf8ca206fa86bc65b103d43561bf8d60a1a7073c1ee82fca1a306ac1c282daa19f0f2c7258810a19b08ac38e50cb87760ba2862cbbb218a1fca864c6c10b1943165c689990d7a162285fc1a91a0142f60a8814b06d542ee3328b40a16701e40aa80cea1631ac43598824a15b1724854c33f0fd5429e15081e2a14b1ac43598b08930b261416e50a385422552685c0671a163462850c1a905423f6c47e840ca13f3a3425d50838282060283fc74b0e3541f60b1893b197141ee1ed881ea0eb3efc0d581a300d241c62308459161141be4cb89b6a0db34645998cb8830b06140be86970286207a833c1ab19f941863aa8753005d417601580290ee140b637584c2a053112429584949883200c40086d702463102811c39b073a408a813d00305d5408e6f3802f0a16200280fc9bd0fe9406e2208494a00b15ac3565003933223627fec2eb165b2cb446c4ff586d209441b74ff18f562dfc3ee4fef87120c5c0d48fda9fdb1abc3bb86c51fcb34547f1c97113193f861c6815d08253f6e4b988cf1f571b1c7d3c7d505b50b6630d8801100a097c16c802f0a0e1a8c35684231f2b05140be42d98236047c16c4f6d87d60d9a79ac6b30586223a583c1a3160d3cc61c787450fe93c2e35982c313313b961bf8db49b2314846b7c13b15e1357e175827105d9349e24285a89a3f017416282dc994b05ec06c4c87856e30f630e8619005d2eb6158803c972717347ff4b8b980a20025bbc1a917252cae1cf8aa59bca2002474c75b1001217e3248a8c8d7315a435644c9899a2c4a227c2b7085d10e615b87ce85c305ec216429b804228120efc1df06ad092e0338cb5167a0b720efc18b047208620dfc77d090e35ba047cc87137d018e0c681ac8043092c058868105c206fc14d802103be176c2e685c10bae0b041bf8063063a27744ef808f0ca6192455243c7975a26da031c2c106fe018c0478d5d137a26dc46788e3170241dc1ac881113be04d43248ff080c7018c7ec83c683bf077c18b831d060a10e41bf82c1089e06a439c87f5137a26dc4b988cf11c62e0436383591e4a2f7c09a8fef15e1113e0ef8317063a0c1421c837f058235744de89b7127a238c5c0835706b23c944088bdf026a1ddc578888f032a41d435c44399fc229f43c28a52878f23ec81441e1833e357a0efc37f05823fb46ae89bd136e233c4718b8116d235041ab83591e4a20440d090a880430a6c0df837f05821a0440680210bb617342e085d703c20c744ee808f1aba26f44df89b7127a26445c0906f03be162c39f8c3c83c30b041bf83b500c6023c75e83c707920dfc1608f8b16d20b746a081a100c235746018454811f1944290851718f2277c009907716ee1282031c9dd14ea297c6ae89bd137e26dc43d88cf123626445c08d1e804306fc14d806306fe35744de88cf136e2e0447189bf1322270404783c703be1cfc3a0872903c219347728f23116601a401080df021d07860478d5d137a26fc4c889b711c62e040ef87410e7e233c18e880d087219440f08b8a88730f141da844f1f4d077e1bf88cf127a20343d5895b1dca0b5c702906f03be3f9458842d789e616220f0c3c9078e2164160837f101a3b9449e888f05ae13cc0f0858f1f221adc030882c85af41bc47441e1804a1322047c80d078e0dfc1608d5d137a26fc4db88cf1322238c5c08f8b16d20b746a081a100c2023c3d5873f0e523c8c3268ff4811f24f41e383c912b61152031c1bf00c60ed41e2831d05ae217c32485750871018e0df880d076a0f1c1e283c905360dfc160868105ae35744de88cf16d20b742ba84390c9a19247728855109e2244439885f20c2018c39f816903c2023a42fd02d089f3cd47f0408f90f6023a0f0c1e11c0910e65268fff14350b5e5248fff142d0a6e0df829b0872176c2e689eb15020c7416b4439889e10e416bc37f058235744de89b7119e238c5c08b6905ba35041ab835910222f7c0d0806105ad113e540844f063a0c144f58f171449113e1bf82c11aba26f44db88cf11c62e045b482dd1a820d5c1ac881117be068402182d7826a09bc42c8035105a22e416b429b889e176c2e685c10bae27ac5408a9314da41f480241bf837e176c2e685c10bae217c80d82c106fe35744de89b7119e2e0453e90770536277a537c0b9118722044a6485f86fe0b044f58a81152629b418e907720fa004c46888cb137a272c4568c23102626cc40785a307920f1c1da8523118506fe80d885f037e3eac18e8f30837f0f1c1e4837f058235744de89b7119e238c4758b8116d20b746a0880f1a1206843be8af1116608641ad810500862c447b681bf1051217e227901a8873) (q (ReplayFast.packedGroup 6 0x49ee19a927986de066c0e95277829e3fba93ac3f124dd49ce33892718f26206a937c795103949b6145879a91af0c0c15f808300ce058c59a88d7016949ae15f8067060e2cd459388d8965b2cb459a526980320822833c019040d3fbe144803c9fdb3fbc50243cf87120f3a010c1db0041342e3938fec8537202c14d4799857e342a3cbc73320cd18ae3cb803b0f31189e313802b0c550f3e1c883cea1430c5c850402190160082772c2c11dc9499e40580b0a1c70b0487150bf863e42fa685c3071a15471635791c4a2070c648814f59862e3d62768c43b1da13b9e21f8ee69d2314ec74850d3865a434a5c8c2811721462e0cc918aa4cb12fc29584c2a2db01548b65263836e1b6a930c4bd001a125292fc337210149761cc8804a4b726945c08cf2a4b30f14757409d813a450a92bc6390d1149561c48d458606351266ac15b19a9494e31c8684a27744ec3d5525180260c8c0f4444b8896139a927c3eb05ed01ce00480729ff742ac2288ffaa49b0dfc4c2524b80ce0c1c16e524986f2428a923c9bd17ca32d2922c3891389490e1bf87f4a4830eec8d2523f9322366a91ec37923d644fc851523b860a06a474b8b891b4148e6116871ca46f0e247f7901ea46b073417b5233801201da676c3af19d948c600a80611c6148be3c4922d87b62072915c2bf05d948a622f8ca2a44f0e2c3fa49898d660624363478793121e1a912c3e11911488e357872718bd11ee2ce857708f5399e15f8e66a4433ffc71b80a0a43f35544084f4980260c8c0b182a10aa21a344b089631156246c4c881e91e921b0c674521d9142072290dc4f50d1d48663229217877e204a90ac04105b9484e19b80a2a4230c943ee520f8e7a2122906c9491395482e61c92098c7230a2903c74b100148164099203826e169a1c6c38d0fed480619b87eca3370a648cd51ff8bda1fcc8fec4c50e4a1c6a8fdd0c508c947e60cd836ea3cf0c340338389057e2cb48f351f78efe47d61e58810a3e7019c17148e18a4a23825e9cc2317022f4a610c013064630822d4c4350b5147c64e589c9127a47be5dd8589189b1fcc2268c4ca3db019c656ccad194d47ae1bc87f4a3d3145c29287aaa193432469a51e787762cd269fcd3f081947961508412a3c7090c20647a78e4a1e9c40383710819478617f81f305f12cfe3ed8b3f0d91477e07b836c98af315c2c551dd8e5e1b1a651c739194536563948d94a3b72eec3f951d982c62fda7f1c55108be1eac7f186c4a3af259469951d591b22cd28e9ced3229540861619020a3a32e045e851cf81b2035c02780a8a39b130480d84c2a3970ae43e551c98dda471e19a87e8a38b1c9c3855143a2860bea4aac3af058e255481bd03706ad470e1168720931320d44c451c18c7e203c2d1852309152f161348bc4a37f178400d84bc9f6b32e47da51bd8a1a048c01751bb822203ea8dcc9050bda17bc409851f0266010c0828275109e21645788889105a3f3407282cd133146de2a286211bca3014479c39b100515164028801073a30121e7c37f071e0f3c479884882173da434286890a8a042c58951b58ce646ce1f2881ea3630ae43e951af804e260c3a351ad8d7e3e9a8d5c7dd167e33628d4c0692112305c2c551a780ae26aa8d2c2bf06060ba28d1c54f22f5468617b82fb029a028a814c4c3205212fa8cfc05300e9467654782eb0106279a8cdc29f1625466621a85a2a32f048c08b836aa0eb41d42c551958a1611ea8c9c649101d464627e84e6a31f045407c518d8c3620028c5c24f045d462622f8d78a30f19246c15185823210ba8c1c11d02fd460608b80fa975f0c2415f8bae9adf145c6b7517f831e071a8bec653077e20528bdc63f0d092c1e2308459160d14862d485210b4d45e62c681a922ee116416f82e30faa0b1486e86c7105a0924426517783460b0c16f51758dd645a28a1d14305f145ce0338b76a2e31bb43f7516f8dda1f9a75ecebd16d145b60a380a2a2d719246844b978f6e1aa25bbc45f172e2dda8b4c5d70fcd459e1c281ab05c5394631a85a2983b394425d43d3983a0f4a8b2c08122c904f607083b30279459632585a6a2c715ac8165161875a207a8afc09f05fd447e88f81d2a2bb09ec218511f8512447a5bbc1a916ee1f545b3515b851e10328acc6490b4d455e0b180b4a2ab1dd438e5153870a454614c8ea4a29f1a246a4cd49194d45361f5881ca297192440951498c6a169a8a3c7930cda208a097c12d025e204a8a2c32f013230028a1c28703a5450615083891c0944fe5dd88faa27b0cbc0bd8428a27731444c7513987c2207289bc271226d06460c8818905b544de133840c85970b2c4cc45578a2a155a89ac451161144ce3928d60a2632e342c4512f88b21622896cb81185544ae1509064a21b01e48864f59870a3d62894c48916532ca40e35127870a0b6c892c23f08190136030804ca24708ac1b7508da11a0052890cb1110dd20de41b88faa23f0a0438e511d9146071a88dc28b07f1446611583ed06dd445e1c483bb057e0c0c4e589d1222b233c46d883f05b60ba40ee9112a033192480c8ca6a2270e242065111857e0c0c1dc808905d53fe60d28ff89f130e1c7c44be38fbe2f8c207510f8ca2121c2d1510d82aa0342663c303075e331a32ac81317be1952885cbbd15c9442631a8d18a2070e2403391028937) (ReplayFast.packedGroup 6 0x4da4565899f0eea07d45638a7d14a62ab4562805f157107d653a8a931b2a2a420f9c1f309ae4b9a0f9c60706c2201a0c0c57503021b4433683eb007600e40f986e903ae06741b286070a6a206a0f9c6d107b60fac0068009075a11e437d802b09fa140c303857b06ca02a40ce81bd03e607d403b93730d5205545658ac915c61f6c4d8883f2666294a9b9c5df01aa2b2498587db134a2c1451082bf05d14dbe006847909fa140c249853c830319b41ed83eb00720eb437984b1095a15d425786a3001a0024226847f074e00ac8e1857b030201dc05480d126e64dd49b78adca6eb267c8ed537391b2269c3ed8a2713da399c54a53718aea11fc23e8503094a14f29b7cad914b62b4c560831b23554db61ce802ea6d719740a186a4a6d34c9435153678956140c23c53658a1a1c6a749c02f09be3a4a9b1c14d028e0dba9b0c28707f14d7e0a3805501514d7639386af16714d6e015802d07514c5e06c8e7f003d07960d4831703c9310e6218a2b039a283c058831f148a2efc1b88389262e388a621c3090787310c3ef43c187820f0c5785359855a4d5e1ee8430a6ab2c741cf86170c1623dc1ea80f5085610bc197817e9edf1c9456183a708fe1c6c2818ad509821c9c7b753538f9e1f2413c824d0dc60aea65dc31b19762bea9a8c03700721e6a632c56b18c94d3e0d88b58a11b05840b1908c8b4b037c2d2534d8e5245027f2cd710e4e3f92730c14b06de39841288230a69744fc7995349875a4d1e7998a3aa68b220c0725343900220141d08956a683026499fc32f05f94cf63c8881ca6770fcc01e5339839e0bf299bc6651035026e1f9809b05fd4cd603389849dcb019c5168ee514b5457e1f9915ea26b116c89a53338712103a998c333003e0342997c9650d194cb6356865f0add4cae1ea8368a65315bc356532784fa1f3a992c53b02a22d3205dc15d017540261ef9008a6471f443e482590575226e44d884c87070e0c1b353218542381298fc11b02f90dde1bb8ea497c32f8484945578f224be224fc49f0aae128a98ec79310452de601581190ade1a92194c32900262de298dc25505794c6600f80d6a62f0f5452e531587d6208a87cc50d21f210bc08e802f2303094c1b350f98a1a0964731802e9c730cec215842d056638e2782c78321f1346e16b8f0491330cbc60044079a361f6a200cbc725f220721ffc63f11321fdc1ff87df134a26bc5c0896508022ff21ffc63f07fe101c5fb8bfc913318fc4de89b713822f945c089650fbe2ff4201868883bb0e2489b840d05b6449c0ee81c7113206b25c8c39b1006094c8c0805906d9252e391894b17214c4e2c1800ea62310345f882daa61f0cdc19a801a9caf0e6c72b530d8de2174419a87eca6174c2c4ec830f13a94c2e193831514253e563568f950d454c268d081cd001d4c1e4ab86cd023e1672982c5d117d14c0e1b8837317fe28ea7a6c45f1e9a34324b3cd711712259a980c25104654bfe0d886d8a5fb3f5c1ab50938542424a97dc32b1e72482297cc78f00794bde01e90e587ca439297ac22900794bce40d881d02a219946e152f184a6200a5b6c31b16da33127cec3b50fba3e741ab52ef839a1bea976c66700794bae1cb8395005d4ba636d84770b2e4b9e40392e5873a0e6c01752e3900a20041ce89568cf300e433c52e196aa1c7458d825f0a021dca647c545191e0e6c6f352df8cca00f296ec3d505ed4b6e4088bdf1935478e12491e2a24b091489252d986160b240e090caa5af03ec017814907364b561108366a3030db41b3814923014b4e3a5871e8c27184c307802ea3bb1abc8ee52d184b606e2967c36f259b045407d52cb86663d72964c3191a3d4b1e337803ca58b20a458882c31eb14b0e40e8fef05fd4b066f3876ea57f2b6c1dd8a569afb0c3c6be52bd8d4e1aac282856e894f1984729881b05160fd494581430b72129c35552bb8cc2394c40d83ef16ae16e42bf80a0a5732e7c8a5486790ce224a7d2c7db135e25944d28b81134e2eec31f8cf11c9a1a246558f9b102604bc13a903e80bf017c3f9815b0c823e9295bcaff0e394ad63198d329cc3054473052b38e421c6c142822ea5630a0c11752af8eb64ab66ff8c40a2e30cec8b844478a62111c27352ab801a138411852a98016028a833c2250e39227e37790669133227c44c4dd587e637521c5c38b254f0a7c20650d99092215415f90d8a1e705ec35541358be217b409a90f2a54b1bbc3e952a387ca370a950c2b708653d5e3e887cb0a7e1c947ab868483f707ec00d4c898a5213b2048c091001d2d7e2b786a296a31fcc61b8c288d331a640bc8e5b0f9d22ce0e78c888707082c386410f9332272440b405f996226fc4c08b5316a226dc4758991137a25cc4e0872f0d5e328c67086c70f561eb422c818b047215241328ea515e222cc491882916be134c071805f20860e0c341810ea53f096c1b3529d8cb200f294dcc3720b54a665c088eb1026203c2f682750a3e326a94bc33105ed40b6375856b0bae43ec351833d0676006c81684c1088231da94ac6eb0bae12e2949c30319c94a4683787f2a51f28e40d489f4933b26744f9528d86060c5c4f9528b829a0fd2944c0290c61132e18683af09954a1e39c8ca714a14a16518806713ad4a0e53e92819972279a93fc52909f615c293ec1cf05ed455e033831922ad))))) (q (q (q (ReplayFast.packedGroup 6 0x4f469ce8a98a12728dc5088a3f13ea28b44eb8305233a2f9c84953cf8bee206438d53cd8e42088c00753cb956e2a1c52e907d13e14f26306802e80bf160402f53c78fee2b2a9e2cd5d15954f0e160824a87f700e41fd405f8aea017a9e0cac71aba358c51e53bb9466020c4eb50498516206a02fd0490da24eec02f53bf883a1aaa9deca3105362a1a9ddc50920f24ee62268ac9276f35e453e4be1864e2f829daca85152e28a493589eea7673adc4d08a58a76328e45e48a50a64f0a2c99343fb80760fea824c57520914ebe0688340a0934eb402f4abf94f635e455f497792ee2cdc5cc89ad20914eb62c08c76a7571cbc55c40f9822e052407c53a988da003a9d3ca251412445c52b53a582a200f20eec19103b94e8e9ca8acca74313f42218478a73f290c14d8ae0a73b0a6c519539b95aa1ca456d5399946634644eb4d238582348a9cbd393272b0a6c51d5393816229129c8c03b07e94e3e1848a2aa71b158c01e404f809e003a9c5c05501454dee07b800e98232b0456986af1821017e02f8b20a6d74dec56e44a5933e1fd2240c4ad0a061202220c4a5088211f26d4c38914a1310e1c48d6083eb0a8452841f3933e310c560405f8aea017c00681f503e61b445a1930b007a03d40a886071b52137c11684790e3a1b843cf530b850e496e113819c9d530fbc01e4c4395a61c9c56c4a41a6161f720fac05f24b612b425284af089a07cc36886e90dca1b840fa8da926e200f49b5815126e200f40a683ad0b724e2c3cf871d03363aa46218e8913962f940588eb314813aa60a683ad07be0bec180880118863a244e589d117ca20fc3f18ad71416290452c8add05423aa29c5d3711baa075c0ce871910354e265208a310496275a9b8c28b05061c720f9c05f24b60034226847f074e0fdc0fa802d007a0a2c38d81f30de206ea0f9c19f03e5496e006847d08f21b4427e81f583ea0fde0a881490c0d07d601e8bf50506067202fc57500be00ec01c800d075a11349b886d103ea135c27185350a5214cc83c8479095e1b8440d83f70af640cc92d5387940a28ec7998a528233035406b811900ed4e1641f936f955a28ec529904b13cd2f5651f8a571562403c4f544b1999227aa0fad3710da2017c01c800d001212c40fa9079005603e430386590cd31b9c119c0b1147507d602f9371007200ec25883fb07ee1b441d6844d17aa4dbc33486590a761c6c1198473206607d2119c00d08f24bbc119536f80720034004844d0af6181c07c802b022a044423c84af095a1a94403936e84670674016823297ab00e402f84b126e2003400483ad089a1b8423c802b01f22f52258d3710da2017c01d8039001a00241d6844d0cda4e0c07c802b00520454088880720f211e425784b1094a12b437486e10d4a14f43c98233033a075c17a82f107c2035c9c28add15b22ad45068a5b13de3adc5f05385a6f63de49bfc9a7171a4a0a9b8c05f007600e4006800908fe0e9c23e802b095e03e49c183fb07ee3ffc02f8039074e0024006847f005603e49c183ad089a4dc430386690cb214ec38d937ea70719b43035371874e0eb4226937117ab181c3198bd51885017e2ba805ea6f325cc55c89c7a6fa1b244e381a9140d4dd639790be9d133dbc40941f3a6fa2ae459f8ac880bf017c00681f30dd61b7c23e41f380be1134744937503e619a432c880126df3e9462150498fb616245414c4395be35e454341f380be3a249ba800d0dc211e427e85030dc61b4401d83ad089a07cc2bd860726de0d943ba819d03ae0f5462186a902aa4de48248810a6f32b7c5708a5d1d6e0e245f14c439f4a2b7c5708c43150d4dd6370866d0f1e15ec9b74e8980be0034226847f074e11f4016850323861bbc9b88e89037614ec319803b075a4dd44039378a6eb0d7c0ce81d707aa4dd25eacbd526d13a26006805f074e4dc423f850308fa1bbc2bd91c3095e07cc351937d1d123e967d28aca9d133a2457053718cda1e3c9b85379a6fa2b2c7448813139625cc5f287db15a2271c55f537585761f3a7d2caad159229f41ffca8f07fe3e92744cadf141e2b0c74490be80bf15d402f53739ede2b32850d37315193dbe556863f151d060656d8a930c7e2ac202fd37900be060437293750cb218cc1d68ac7159a204c4e78965155a34cc7974181a6f2017c00683ad089a11fc1d3847d0a06470c25784b1094a1bc431593770cd219649be8181182238ac40383711ede2b1c55c8a53140a342c5624f6f88fa2b6c5078ac31ede428452e4c1195b22b8454b8ad315822ad439386c5182233ca0c0d37d0c6606029beccdd157106064cf83ad03024df440989cb270325cc3628ab8a6f315d402f83ad089a4de433485330cb2470c9bfc80103e94dee9bd8ad6a6f3017c1d6844d03e615ec9ba84af094a12b49bb84e324b71a8c0fac1f515b22b8456e8a9715a62ad492d87da83eb07d49bc937b0fb6269c4d28b8d17024df45fe8aaca6fb1624543537b95a236545415379950235e456b5377a38618ac29e53758af6017c006847926de13f48e1862a95672a5431f8ab2a6e718fc55553698fb62b225ecc6af167d060649c893f17022cdc4098bd880bf00ec00683eb0cda07cc0c0805f0dca1b4437381d70aea067423c836509fa181a02fc575001a19b40f983db089a11fc1d3847d0a06470c9b884af0af6) (q (ReplayFast.packedGroup 6 0x4252745c58b0fee01a41c78b1295e70e3c3fb424f8aea093c2bd8fa5159917960e08af2874f00b4944424f9d161b8437183a70af617942b485631b5a03c4127802ea97310e4017549d97a62c4a9c5ceb70fba2f9452990ff159544f612d83aa9d171824306802f0dc60e9c2bd824f849e0eb41eb83d907aa2b245668eb10fba26945c088110eea4e3421c424f856e4baca5f842f227a05cc7fa8367271608841278e8b05fd0e9e56586e3074d526e2c58a7c874f52ec4de83a6a8df096c1b543a7a9361fda02fc3a70a1215d402f858108fd3f0601c814125793a2ea4e81d28da335cc51d405f80be1604a3746319d163f0202fc6d10aea0e9c28494cb00be0e9c3188b1d296717f47fa536b94f2154452f4631a98615d41d3850900be11349b594b9296618c2a5cc60d297200baa65c58120f153265dd94c79ac62b12a59c0f12965531634f842ea98715d41d385090dc2160423c54c1994e2952a5fc2b725d610bc215817b068952f62b193eea97352e49f454bb97ca3de456454b98bfe3fd2a5bcb8f13c552d61288720a967048c1b454b1a5d60daaa57c9fb14fe29ec7f28a489af715441508d7b12c55136a269392a93b0a04a4e4b4587362d121d3c581074d4e069be93808f3b14ec3ce54ad95022a4c512879913d552ae3948ac4a9530d9c13c842aa94f29ac5038a7f22e627a2a52c2b1085d4fde9fb8a38a9471c9c35787771fc552860d489fa9b07360c3ed549fa91a204aa4ec27b04c1525640994951a124afaa4dd49715955266296853b0f9d525652a8c29144550765118a910f3227a29fcc1a914094ee655c872f1589360e9f98d82a6ef4fcc4074ea18f224fe2608ca2307762952220c22103390e9ea0e85750b0652641d393e110021102256c2bf144a12066b889f2888315ec2ba93b9292a52649be847f005a11f437881bb0dd612bc0158441074e12042c1941d00be11340f9800f095a3044750836901ea4dda750c37107561fd47ff89bd12e6223c15f8ea0895b52542c194990aea4ee423e86eb001e18ac22083a70902507402f948327de00f4113836f0c0612b2a4ad3b90aea526423e86f10dd611fc016805f0376160ca4a800ea93315d49dc8583283a1b949d093e1100252649dc537786d2388c301937724b552662ba844d15962b1436f9498969f1ca45a78e42a93329f46ca8ac6a92f0e245295495903e20743368e990f354afe95f8a24a9272e04a48d48d1021523e1c48e42a91b294c1dd8a20a5ab00bc1ca92d4a91708b41b754899bda2bc2a43ccf11521521601e81d124b5520e07a865d0c0d520692d81cb007951fe53e8ac71b2a2b12a3ecacd27e62b14510947d10220eec529547d93922eec5658e43158d496e92d803c9d271e24749547b8e3650543cf54799f962a3aa26c0b12896513451c89f5145a1ddc7f254778eee28f2a3ad4430145337e66f8ac4a83b15d4a0e547386761faaa0ed3b928de11f437886eb283a4e8aa37d3b9283a51baa38d43b159951be37386df27455076a0e93b90aea2004401850918ee2c74a36c25b20f151ae55c8a0512b2294aa0ec575283951a6556888b0205508e52983af1441507602f93b921ae1134a0e847f08fa00ac01686eb0de2508c40f881d26b619bc723842b085e0cf40bf54679b26517aa0ed3b900be1b4436f86e5103e2074337866d284250743cd5423a8464a6e49e89bd28c52f2694d8bc8a8cb12442dc5463a8be2b2aa30c37f1475517ea1787f69bb331543fb87f31bb21ca451f8bc914ad51760418db0a8b7167c7d753b98aea4ee2a2cc7c70861515ea1d8812a8ab1ca43d6540b9bee502c4085445955a203c57e9444a8a728ec57e8a20a8a350ec408544f8b0650caa26c29b147d512e14d8a3ca89301540075447816228da9fed3fd1f833f045225443829e510aa22c63f14312ace5598adea887051c30354418cba181c09f86a8a87f0ed4a1eca370c7e28caa1dca5328730ed451d5437951e34644f35435952234644f45433807a50a400742438f62090c3d551e593ba27ec7a98a488e33294c8f28a0486b70d6c1ac826d0431088e4fe8a9323ca292a076c7190446181c076802ea8633574519542f86fe0e24516542d8f1220827f9c8331fe5215e08a8856a1ab1ca486a542ba8122c82a14c1d105fd4dae9db936aa84f269ca12cb8d2847162453e54219d322c828c2c11f2309507e0338c58a83b4e84a0a803c83eb07d4501541ba6fa5066a008a20a82f28ac68c89f0a7334e6450854158e360a14390541386120c844ea5411947626cc510540f839606720d7c1af033950366ae8a3ea53b197494e540b945a0eec5085409a5ea1c72a03c2230e41359631f8bec975b2eb46b2540585ee003c0e8803ca8070f1450b44ad895e12b43515401858e2662750ca1f14463a844da53ff947a0ed452a53fd9d1628ea9fdc61118ed4fe615887cea7ef0ebc52853b1a7621fdc6588dd8a7eb290c55a8a5b209627ba9f9cac70eee2b129f8cd33148d4fbe32c853ca7db0fa49f5c3e700792afe3948a5692ef25dc55f8a7b1502336453f4abf92ee2afc6bc8ad119b22b5a9f4c2250e413ede7db8a8ca7cf4dc411293e58e3a1c84271879ea7c7019c4f353e1a386003a9efc14d00794f76116800ea7b7288c3948a24a7b32eec9ebcca714a54f5658e839b1fa54f4e11285fb0e41) (ReplayFast.packedGroup 6 0x2ae46bf8acaaa1b18242b286a289db1f3c276871eaa1720242198175180902be0578acc9efb1f047be8c0497131b245c48d449f0b05447c2550985060da2a83c2c1132d54161ca92eb267e397a34cc2b10f1a1a62683cd070c0d3ab672d878d1d59540e97583d7085d32ce77a8a3a979b0ce40bd8bcc815f2b24057824f157215d4659550185a63162a7fc37306361032a7ec2c1146553ee1608a36a9eb4acc4d354f3a5d609caa76c2d30b1924d665b8a68893f211449a8015093d5026944803d0f1a5022a37cd5d146d1a7e0b9869f276f39743e7536d867205ec219521181e24cfca618f7d82361aa2793c4df238532ce3778bad8fb6269c4a2cb8d14d2344c53e49378ad253ea057c0af1591101e49a840690c3470c70b84df25d5101e578855503cf056c34540af8aea02ba059c01703d101be037800e815f3c9c12786f9015e281455c80b30e96017c43094f30fb626945c08813075a02c42038a3a8167125c3d18acb03ce13ac2b380b3155a1f6c4d389a5135e2f946f78bbb170225943f9880f10263e6c49b41e79596125c3d1894514a6079c3ed8aad134e26944d78be517762e044b28def0fe6203c4098f9b0e8624de3a28275126d079e3ed89a7134a079c5d68bbb17021c943e187b510261fd434c8cb2975b15ac4d281e71702197432c8bad101d25169088f7d134e269451d8bbb1702204c1d6894504e5489e0588a3890c31d2c26f85670c2a143a203c2731cae4db21c6c06702cd09ce1b4836701e253f2057cf27015e53cca7140afa9ea093c79386f9140a2b2c3ed80af29c509c6766881104d209c40f140af8c66079c5298325015d079e4d28b81134e2eec2b580b328de1dd43de878b0f1a204401e83ad02e6251421740b38e9a017ca7d40af8d02125c2bd89a71776489c53e838d136220fc4d28b81135a22b45c68a8f0ca2194c9db8b1129da224c4888295077a1044408816704e6079c05980af18b2218420353b794fa11849db52278e8a489aa37c56b28de1d3c21c546f805e05e4a3754fd844a00baa7dc74d09be53e6304850ea9ef269c5dd838ca9eb093c55c54f38c16481aa78c4df0a1d53be27b87f2926f009c588893715e21554097868ca9db194c5788b1121ba1fda959cbbb19613f4628e90e898cb05ec6324f27958a093c959937d0df2281455c90bf0e4a1ccc398857514fa31d4502831f0fba269c4668ab9035251ac51d8a530fba26945c089a7119a25c47e8878129da204c1df8f2700d20e1c17154ed8f021f744d8883f134a2e044d38b8d12e22034a7690df1e4d53b60978645081e2ab41b8860b10113f4652987dd134a2e044d388cd171a2fb4408813b077a3f448db8f6ea9d304fca70c11102f93f463198fd10c862ab430593758ad616fc3514fd196263f441618f88a5672b2c1278ac526fa28149ba8ab8a3bb06a48ee4ccf94a6333c55c4ca18aa229a2368c9a517021b4262acc552485314658194ba849f2b3456494cf194231443a886db033e093ca7081b1036a4acc58e84df2066294c18d87dd134e23346628a3aa9c35384127939498a32b246508c7318a13bf65678aaf1dfa1eaa628cc51139653a2630cbe518c2294aa74c24f29c253a2a75c9a5170253a6a1d94baa9cb00e432e8dac849f32841278957073a03c4a70875115922c0ca7294baa9cf26044e654e5875a0da2a70cac919421d6c12794e118ea1b8c51d8a0514a63df4a71c57b1edd53863ad860b10014c861bc9320a9ab024c0074aef958e52ac57753e58e4a1fca0e8d11f29aa07449f254df8e4a4552a6ec6db29b706c49894ca199422b228aac8e713960d5c408820b22a9328665094d994761f6c4d394d797764f12a6ac19b223d534e1bf82c106ad5346055808ca99f1b3402f54cd9e0a2122a65d2eb2655530e303871706d952ee9f98810a6ff27245dd8acb25f32be45294ca19942093a73dc7f3159532863928ac919422b2a309ce3b194d15769bf87da874f017c36d83a70dc6093c4978e7b0aba06dc497861307da0f6c1b08b4305764e0c3c785290f9d184e0cb836f01e203d489e92f9007a19b430952f98f220ac41464e7b83662c825e5c66d1681184e3c78820874f017c36d86e3049e24bc5e583a70c2615740918e7b005e0f6c282836f1d4217e407a92f9104115761b6836701e20fb41ed8b43005e0aec3c7855d0f9d0e9e371892f04b606cc1d391df0aee003a9eac92f06cd2f2e371892f267e095412d836707da0fbc5e5803c9d6b4f544004cbd87362c72127c05f0db63ad4127805f0db652ec65e54bf87b20f5c01e54bb8366529658e8800997b1b6c49781b704b6477c58f424f997a093c2c0858327c2138c3028b21045a522c38e93710f3d32f665e8acca79330e44084cbd997a4f2475ac1b1164132f61278cbd27e63ad45644cbda79224bc1b38ac906e232f4565546fa67e4e2a9e4c05f0db54e2e35484b30d4d3ad61d6938b10220f5475a424f849e2b325c2c92f28de06da127cac9049e433494486e300be1f6c36d892f0e3a1dd45c283ad007a03d41b750cd8f1a433299fc609279143ce2e190f2a53f4a7c0db528989c61e2c38d424f849e2b3284ac3d5267d3a2e1eb94a4849f15ec12786e10c6615d456487db134e26945c68bbb1702308c4078813158a2b2c5348a7d151e09d43c085a7215604dc7454fa5871e))) (q (ReplayFast.packedGroup 6 0x2f605e93cd2a3e533ca008b212a4a2c742c08c732a4200aca918607022a3f4aa92c76703661b6aa91c53509d154864ab88070db6096c1d1551d95222cd44f4518f8c16206c9a8858319fe207c8c7951d24d9547e9e694f0aa3b14d43035517934a4df4a87d50714755066a0c8a3aa9e328ec3ed89a526fa541a9c8c0392721538e1f88822a9bb0fcc41154098c0e1c4e3898800a79b02f4a0093cd27cb200457f87130c0e045440253cd8b06160458e85fb0eb24f325b5c40d081e09940948b6aa637285c65c89d4a5a702245784e6f875e294a586c7931cdd2bbe5778aca817b087c05e87db134e2b2c5dd93c0817b2b2c96994090dd2500405787950f26533c10f857b0fb6269c5dd803d1b7e4f9436d918b26362c3439084df0b0617ec302800f036600bca2f87f707ca05ac1b881530852049405e80a4a8134b4c56594cf043e1bec2c087db134e2eec9f294dc9eab06d47aa4aef95de1f6aa00c81b015d4d96271896ca5a72b2c10f87db134e2eec5638ec99b122ae275ad4011449155e26f9364874f0acc214421f843e2b221a1c79107c6208210fc21f0dc61b8400f80af0aae3ad4764866d0cde19ac32d85750bbe0e9c3ae876b01e23a4c01e83ed06d24bac08d811f0aba0d0c06c4eb58eb63ad2764c21f0aae02bc76483a70f6a2d0c4104ec9979602ba750c5810e3a08b49894557843e1b8405794090cda19bc32d8ea10eb620044018b1d0c2a095c2ab4ea1815e502432d866f0cda18cc56592d30fb626bc4b289a717763a822abc56d0aae1f3a750c7f31d9200f4392853f1d41502610f94cf28121d6c4008803163a529612d86daa81302bc40f9409159551be0a183f4a81302bc9698dc387ca370a969cf8d0fb517de8c586da89db0a0c96985f7240d087e5648ab909da31d43ed89a71776087ca048ac4a8c72ae4a04ccb115953a4e1f5840089db13b474990b78a8a2c743b188f29d27087c3ed89a717762b146678aca89db02bc74984ed0cb6182c86444ed89da1bbc3ed89a7174f233437cd46b147513b60578e930aea087c9be86f9216e19b43378ba709da2ae43ed8a3b134e23345c6940914be291c6bc9075198950263ed89a712e220043928cb714f913b658e876309d942de05787db043e4df44d28bcb103e42dc4cb50c990361ed440050b79baa3742834c3f110393a4e3ed89a717762b2c10f93b09adf490c6b7421f815e1e24749821e9f3b05e43544e93815e40ec40d866d1f392cbe19c8430843f02bc10f8e931cb603c488c8789165e206a7bcc3ed1d4e003a749c21f0e961c943ed8acb134e2eec92189a7177635be57c8a2c89db2c7430a82b50ada1f3a10fc0af0f123a4c3778d6f186619b4337803d055e1f3c276856d043e42da712c3ed1c493a4e05790691d253b26342946e9d273b24a528f79134e2eeca318ec9015e3a4c0788b2128120fbca4550b780563a4a764cec9015d41a63c4903b103a370e5e58dc2a0770f9433788209f3b370c40e4f8d934e2eeca2f4ec98f123e34764871a9e1b269c5dd94629d93160c81d4e2597963aa26b7c0af0f121bce32d881a815f02bc566451780c22c1a127c12b02cd02be1278ab9015e2b2211acaff0c2e3402057c235015e093c2f485170e4a2b1c4f383210fba269c4d689a512e225f44c88b810de64df49f98ac50d8a3fc43d691c51a122044279895b178a43a44918d6e8de708d4a8786f30a2d340658d88048de72bfc08089e70e4a401c19087dd134e23345c680670de61f5486446f38fba269c5c689711a021b147df8b068a2f08d412780af0bd21bcc9be93f3158e279c56283210e4e1f748d58ff11a022fb44d384f30a2e068c4be91c5133243a421b82c51d911bce02f82352a1e093c05786f313ce0c843ee89a7136220fc78690691f3a137c7124f9da0663e72834c8cd171a545c2ba8a7d19924b9c51d82c11dea1b0469a4f9d955a294c826880925ca28ea786c9e70c2232ac53e4e25a9e21564a3d4235846a2b2260ecb1d056610aa5b7cef51e1908d612780af0dea1bcca878f9d216e08d42bd84af9ede360a11ad0b7155a2b1c19c83fd0156125c60e84b30ba612bc2e387db14fa3dbc54789a7134a26bc5c68b81184625942d3823500f241a457f81751c4a016c62c845921b63a2440791c1026e2dba834d4f12065307685b8aad067200642bd8f6f151e1f6c4d289af1846259460e805f15fe05d48344c1d8b4e01e42d180d70906055460e42358c222c7453e82350c7e3f2c2c5868902123b5285bc3390032182c0bd85d9271642dc32c865d239e4d6401e4f9d959202bc7ce93f329c602bc12786f3092e3e749be8ac727e617a43408a53158a0c6c393951ca9c7294c18d94e317d954768d587dd1fe22fb44d384f30a2e25f42a9870b126624848744f9d9f3a2b22a8dc61510013e76a8785e92a360dc4a8e8f9d1002543aa8ecb1b0aea294c53e943b14760c6c16087dd2026269c4d28069119a23945c08d7310262f7c5ed551b9f3a2014a874f9daa1e2c7430b951b07363e74630cc611395514618d8a529f3b3e74a28551baa1e185c72c4f9d8eea294c95b8a3b0636082c1b982c11f3945561da837305824552a8cc57b26112dbe3bf8b6eaa2f1594a78551585a61b22834d06901ad4c262c085832611544e1848cd0aa2308b40ce550f815e093c5648d7f958e) (q (ReplayFast.packedGroup 6 0x266466e8c33159a537c3fa4e41863a45ca0dcc2b9040e08240cb92d1037210cc12e8e40a7630ae41038209032e076414482870fa21a842184b1586060c1c4ec499395962c54aa28c67276219a4180833b067a28ec4c98a3b281a35744de88cf2a91264e53d8a81132627eaaa2d545159554f6a9e8ac6aa8b4ec4aa2830114762b1c55c955513260cfc5025555947629f452993e513cd55169d880bd14762b1c53e8ab914a60b04881954513ce553670c8a68a7632c5440f8bcb25462b2c58a881f179630cc9be93b11baa3744837554b959a2a3c7b792910b463e6c767540d9ba228944f5940d06fe0c1c0338aeca75f223c87f4b158af62c549d7551ba0b63bd44e44b15962a19a2a67c5c9294b0cfc3f653e58582440a9c9c0b1272628cc5188a37145a275c31f907ca75f28ec5658acd1ede3fee5e48a52962b0cec11940f98a1a03e2334c0bd0fd103e628287d2817b15d47fd80bd0cd203e436f8b151efb50047e9881f103620042c0875112ae548c936811527052c5607c8ffb1fa6533c58e87ff294906be5198a751516292c80789de81f33fec33480f90c1633fc400825f1efa4afc1d1918f022a502207ccffb017a19a440d881f05160eb407c86f10dda15ec9d781af1ba254cc1fa928b02860524a0486171cb20dc45638a7d157228845568a8f14d2294c46b83031b6a117c2a889e700b6162419f938b127e004448e84a2835f02f43768ffb103606bc40088051bc2097c9f2876c835f3fec40f83f310360a2c58e8b15035e2c8258ac28b16294ebe05e80f90cd21bc47fd8c67069a37449c3d37d14fa432655c8a692127117c6e440f99ff602f4334881b103e0a2c1d690c90dee15ec9d780f91ba254cc1fa8149158e502430b8e5906e24e1c2ee90932a362684aa582a1262206a455c554b93f6280480789d2aa3729445098a4913ee27640d4830511694e1e7fd866921924ebc07c9533103e206c14583f502924e1ca04d40910354e1e05e8ffb0cd21fac18090c9275e03e4563881f2a6637441d686171cb20dc49c389f5251e552c5165387958e2fc69c38bd597e251aa07cc6691ff602f440f90c910364ebc37b953f2a6249b429a8cf70b0603e41d6877517aa551ca8d930314a5551e51c89f5145a3f9451e551b817a19a440d877521924ebc37b953f2a62207c1d68bd5295e28145568a5313ce551c1608f8e97ab2f5454053afa1921bdc3348ffb017a207c40d8c6f19023eb41a683e524da14d42978cf7163a1ffc12c93af0fca0cf400d93ad09754ebe3f584330bba05fa864cffb017a19a440d881f05161bac4ba8c751682007c86486171baa0fd494581430b0601dc9c587e5275d4e2e3f580cf0bc133de40f88011be6546a334cffb19ee19a43058cff280220043a889572613045408d8dad0c0e14a43544669817a19a467bcffb19ee182c67f88011efa097c95f8de107461db408a811b0c0e1aa4271938b0add4afe67f860b1f5a2e845a385072882341a67bc57b19ed46b654092bf17a942ce21983fb02862fd267bccf71ba23fec05e82330de21bb45638a3b14fa2b3455c8a21155a2a3c53483c5188a55340df89cb139a2744529893d119e236c4478991107e0dcc1818ecb21be449c88891ad21b133de05e8cf7066a4c242bd90b2aaa7294451c8ac314f62aac4f283b5201d55465398a8714ba2adc4f8954f88be15448aac06702c62fca859cab9017a33dc378833522aa3fec51d8a7d159a2ab45478f6f14d2117c2a8954d14a650ec7d9900f1396273c4f3893d123630944b2858d2166128aaa6c7a318de0d34392937d27e63f8a67bd1550f4602f47fd86f70466182c2eb8cff27163ffc67b8800aa7f17746ef5155817a45543768ac6a61315ec9845155817a3fec51d8ac714fa2b3455c8a0505821bac63a8a6914a651ac1b98317119e34ac66e874b22a9376e5398ddb141d42ce7e5868d00b60044859551b87ee341a7fdc575147602f4a9f951b0dce3cbc50295471ff5552e15093109ff729f4565837f058235746da89bd00c201a449e88cf1ff61622aa3c305062e28846338a52aa372ae4a9f8acb1476546c56380bd1aba26f446795472a932ae4502946b1326319c1828a20aa8f1bc4534954594fa365c5655543903e501c40d553f94fa546c5668a3b017a54fc55c95418dce0a6aa9fcacb1476546c56380bd05361bc4a9ecd9714d154ee182831d13a924b649691a4aa73176c0bd833d257a00e48e755378bae3ffaa9aca871b6e27c2a99c81f10364e449365531903e206c93a8793267554ae22f8a72a61354b4984408f811e1fcaa8dc5751596546c619857b14760dfc16080bd0dbe2ae43758a6914fa117c3768a05016254bc4f3952b220328ec529910128d554be18e8b8eaa5754aca2c552d8bb6377aa2cc6eb0dda007c19e817b0bb6035c35591cf029a5162a95c3310dd61bb400f817b0bb6035c06c86a70126183403b552982f6176c06b91cf029a10b2a93c197001d548616083731a55271e22f89c6aa3f3bd451c551b817a1b7c375857526fa546aa01d4031461546e51d8ab9158a29f45348acb0e5e117c1608b38a80f1e4c95154018eca546a81dd35120754bc61608f33107e1f5a05ec0bd159106be0e681af26024bc29e6cb1d0bf61d64a034ffd875e403a28bc0690a2d25b604380611ff9155e2fd855712d9) (ReplayFast.packedGroup 6 0x33fc4008de115fe045408d87e70c0e1aa42eb84e30add06be0d7849b096a0d340ec80bd1da618c44c9856d01562b1c5478a3b14fa2ab4a1d8f6f14d22ae40108e890aa2117c4e5893d1236309479a858d0946421c91849938ea21b54a3386d68adb17842b68c1d0fd918c60d780bd0c6238641194631893612d41a68a3b14fa294ca6f89e68adb37444c986310ad93b4e0d78acc9c330cfc70c4e59a6fa2ae453e8aad158e2b1467b8a689bef024c58f4dd3a6fa26622b6c56d1d11060654989eb03023c6a683d437144131a653a8a4913ba19a450b4be7836a1b5a25ac1af093602f45f384b50fd2307619a823297cf182c67f880104be4afc6f09309074512d60d781d9093602f425a88050af60dc43f48c1d18e62c845f3833f272d2f9e6e883010682264c0d8863125a21b6422694b718d24fcc5f34c6993e2403c52e4c1d893602f43f387e91002201412f85810af607646f9876d168e142c2838d07007212546f0833d067646fa25ac49b017a185430b84b512ae310225ac49b03b206bc05e84b5183a5034a2644b5835e076424d80bd096a30769d18b1d18de096412e861517420cec60e90b3040112d69be81af03b202f48d69553096a1f9c2e2955127e631a45188a37147a28bc67bc7271fc531a60ec93f3035e18c45f3cdf70adb4e144e844b59ba2264c96886311332265c4e489391d1207ee2c5806713e107660d7849b017a31d40fd92070c162f9c5fd81d923923ba49c941d9a40e182c5f381d908ff17743f341d9a40e1d2c4018b1d0c162f9c12b87cb0f1a1f4c12d8c750fd21f9c1a084b504064f340ec41fb893631d40fd860b19fe20046f08c050236045435485631b5907ee24d80bd280e15ec0d7849b017a11fc77481fb0c2e2c74602880304ae1f2c73487a10b0600dc145828901460bfa23fc49b035e02f423f8c6917ce15b451d4c6998ea20044028c050ec2160408a87e90c0e36b419f9523007614a49914be78c2a185c58e8c051006095c298456d9c5202c223fc57b08fd14c63e98e690ad911fe24d8dd1035e31d405e89930c62501c0fd8be7016107ee4008805180a1d842c081150fd21f9c23f86071b5a178463485310a5207ec25e4be7a6fa185c58e8c05056a200c3e58e6906e2096c3ba87a10512080418095351da620424c9ca37146628b452289d7142218fc6b641af835e54c424d881f103606bc1f98b57017a1fa49878ee90fce264c2bd918f24da178429784bd17ce3f4ca008f7d0ffe31025f3c81b0a6a4eb467b41af893602f44c9857b0fd20c0440d881f05160eb4813834d07ea0524a0486150c2e182c72c8aff06e231040d7833f158e2fc451d41af9ba22f9c0d78a311ba628425f3cdd1035e2f9c6e98fc714252f9e50b8a7914ea29244ee904b17ce399a813c49b017a1f9c4c9857b0fd2207c40d918f2a6649b4639833b067a320420a852f0036178440284bd0b024fea4c9c49b1036207c1458bcb18ea37541fa89930286182c5cb88009327126c63a8c3312ea02f43f387e90602206c40f828b075a17a41fa8127280e264c19f90271475501ea00875b1881409e9be95071fe7232ca3549939ba21784957937d1fe628c451b8a33145a264c4eb4ff39fe6292c4ec8a132006399a7f9cfc71fe6409a7e3ca17143a3f1c4ea4ff39c3e0dcca0389e513be25b4a83888f127223e446588e71d96437c8938ff31a45501e1b9900f165a2a2a70fce1f14e9126e2bd849aa367140436a449ba36602f45bd849a9b87279c6cc8d5c893746cc24d8dc31595374e59689e69b8702f479687e9060228ec6e8837f14fa36dc4f34b2d80ce0c1c596449b9596126c35d8dc31ba2555a6e1cdc32366126c05e881f10361f9c3f48bc319020f8c19e85e1280e0cf400d8dd10f3614bc25e844d28c20cf41808dd314f9370e6e891b309361aec6e19557947629f45568a8f159a288431f8ee1188912ae8b882b909561f4a6e1cdc3103d55562ed94a4aa93019c49e88cf19923b7417155458bb64802a70c6a929c2181a828c7490daa1b5c9d09050aa7b176c3f351b3a3662b2aa6fc3730582019c18c8db4a36729f451d849b017a1fa418091b2a11b366c14f908ca8cf4e84a0ad41523161c82a06c33f0fd14b4653c8a7514922a1c4ee83b52493413479c8bfca3673af4a338edd833e3b72880c9d9075e2752673c33f2101264e46b8a108fdf364c3fd449b959615ec55c8a3b017a339c5bd8a7d1326126c67387ef14d2117c05e8f2d22022882796c5db1e59440653e89e7058e0dfc1838b8e8fdf02f42eb91010fde45a6566833b272944062eb87ef21ae46cc1f193bf0abe00f2673cab9147629f424d953d0936264c05e85d719ce2b1c52992010e7247ac4e1883f0bae288492494a51409339e4c985d7093602f45638a53151e279c39c83790fea26f446788db0cd228843f7833528d519a6163830d19cd12e6241853f0971126e4c980bd0cd20c0453e9101066240b419d833d177237448b18a39143e2a344f28a6701060dfc24d5163940a279c7208a68a203264c05e8bb9132619a453e80bd22020cd419b9163147227d44eb8e4122d228ba8b1c66922024c3c19b8335132629f41bf8ab9140a279c1608e412a5e29a422685d722c5440651d866906022ae45298a21151e0ebc16392d1166a279c19f9100a5a30de446c88db1776)))) (q (q (ReplayFast.packedGroup 6 0x4462a26c0f529162c823fec40714fa294c56383890e721ff44de893d119e1624940858b08be145c5348d450bba288419b87ed0de23fb2a10c6f129493de63ca822b1ef21394391540d89c61e4c963cb551641101e3ec8dc3216e101a93dc2f924f60bfa203cacb151e29f49638acd15721e8c5568a53194e26f44db893d1e6a2e045e985891f7e2ff422f83bd080d4f76409880f075a1dd475353af857e4eba9e7c51705b54b1e3ec8dc322bb2f1c5e592c722b920ae16986c6880f18fc65389bd138224f44b28ecb0b1220ac203533989ca4f728aecbc71d533aa440f469785ee1a5c8ae803ca5e3176c8e752e18bae253a76cc2c71db147be5c691ee9f473e8c565866d0cde1fa401e93cd07c62b1c40e87750f2a2b149be87291116023a94bd2971ba14b5e0898b20a547279450f8e219a3234843344dcb87e24cf26e1c1031591134e8e28ce109a51a66199933889db13b499e4103a5ae040c6e58a3b0cb6196432e86331c423e8c547803d159a2b2c1bf8dc30d322b1c14d92a30fea390c3928739158a51ec55c93a10dce1b52951c9bd136e30945c085a7282201e48694699807a2a3c53e8633123e0ac44f3879914420cc480583dd26fa1a642184dc3959a175c6e1829b239b0cec7044e218faa196c32c86331c42182c67f880106e2097c6f083a30236473453e8acd14a63ecc14d89cb119e0d2c4f385db1c524ca28e6d359240e4df2710c65b0c662b345298bc91595372e96b81030cb618cc53e8a3b159a0b0477a8997139225bc7d98e211596182c639834d18de31d467f8ab9158a2b1c5d090010a0e372c5344e219c3228ea6e7c6ed2949372e2eb86ad08461faa6e1c91f0dd62fc62eb856b22e2006c8e6491f9e5a05ec19e85db28121bb400f91cf01b2035c049803d00ee0ac41ee918483730cec0dc917084ef29441a589e483ff0abc9704103a5ae18cc2f481ff0faa2ab453e8a8f1476040c7d18a5306e609dc566943b20b646a44e589c9184a23947e585a306b20d5c21e8ff7202a0654775427794763e8c5298a7d155a1f54319866d0cde09dc01e8ac729be279c48f8ab91b9e4e5c7e18ac5140a29a435a86b7062e0dcc6da8d3300c225844b48829184a20fc43785a72146218c045491f9476294ca6f89e704c60dcc3ea86bb0d6633743ca9275103a28841d6830312da2fc47e681db1c5221144508a69002a071c2a8845f234a247c2514103951e29f45568a3b0c662b2c6e592a30466370c0818d5d1c4226f4534893d184a162424c85a2a5472b2c53e86330cda19bc01e83e3103a1e549be8dc328d23b3e19e87e89b972b2c5568a3b14a6329c4de81031b9624f461285a30a2a3b3a937cd211ccd3e8e639834d26f9373e3a8879526e220726e5d45f020626f449e8c251dee168a493c7d11b9e1f2a13bd35926fa1e24903874b279e20720ffd2d70c662ab453e8a8f14760b040ff8277159a3bd444788bb12be27244de8b991faa372c4938aca9b970d3463a8917958a33cc56342778cda19bc01e81ff07c620743ca8ac5279a2b1c53e8a3b04ee38649378fa3159507fe51d863314a607fca8d8acc83ff2a3c337866d007a098c51d8a5306e60b0453e8aad0c6638646e58ac729be279c0ff8fc3272e29a4502831723520b04a838da525e22574465848707663da46a08b1283ff28ec52994df13ce46a401e837305822ae49378ac524ea1e54510881d075e0c0c4b68bf504fa2fc419f8e2914d2154422f8b89033e068c0d581ff0022128c48c8917171a308c7659087161149be160950719c625bc50290011f5b38a45344dcb959629f499e83ad07e2288446b830313ce4d6499893171572372c5024e9d995e32e26fec3e324dd09de337866d0c6609dc7d68e9d007a31cc1f1881d04fe10c4217833b073e06eca104277858237f45458a97007a277c1bf83e300ce3574847881d137a055413f88cf04ee10c26fec2c11c324a8c4f7881d1fde26644d489471452169c1988dfca8130cf487dc5dd21f54fee8e480b0a79b0f8c99e4e218bba006437885370cfa053c0a28e20a75b0c644ea5397867e38328e3c6f1238d4e4e1b982c1069625644e953598dbe501a998c6ed28194c5e375847ea613141c2b85307807a3754a1452e18dda1f2a96bc1af15914b4615981b519a54b062ec81710d4d4afe1d98d229813159c604484b8f06212a957c80b046503f600480fc965b0afc596409d80120272955c68124cd39860a88e608fff1ffc71552958dc24aba026c2c5009911be2ba846e97b714945ed44a78b7e129a949c80b29293e3e18c8f8e925b0c0c49652118052484207ed2d701f9474632891d085b3173416c5289a8b23cb2934c3d72951493611692e09cc300dc7304b7982422de287cd081262d1ffe3ff90f8a4631604a2751bf8ffe4c1a8ded33101a546ee160924ca35b0afc9494f4188de3d02756c0291d593de63ca8f7888731d8c21c51a7865a4d628c8c50d258143a62b59294a0430c7c81050b387fa2c527e8c4ef1fa1409e01d92aa9fc713bc8744f7d827e46ea2dbc5b7234d3c6e22191909da7097c8de4e19858241bc6ae4cd3867249a260ed08b08c908fe11f824719a61a0c3d94be38766056c5f146318ea21b5a2b6c641096b056c344449b9682375440f41d98e924a220d7c0bd0936076425a856d0af606ba2b6c34d0c16) (q (ReplayFast.packedGroup 6 0x4d5651b8a79149e278c1b9834aa5cf1bc4a6752b595562ac45329001155d49f619a8e08812715ec0495147866a3832569cad314b62b647f28a0ca19b52bc5404fb587ce49f27d1d3f315723e8c52983031f693f2e5638a050e4e34527dacab927e63e8c9be929313922b1416589cb119e25cc56387270d8e26d415f8f89160d3e8e5118a13144a3f944f94cd1860633427b1cd3314d12f9e30b8b1d12ae2f9a793c25b0375074611681d123861c7417b84e305161e7a697c25d037531be12f83aa98b7026462d49418b8a1d3637887e6846b08d465e409381262a3a255c431085605fe08d817e84e734bc40840cd95da1fda061c9411971024e13987d91b86457406680c304e631d43ec8dc301264df453e8aad15722b345628acb0e5e1fcc94889bd057e24f451084ab1f6a0f5478944ab9f9612ac4a38b8d1d95024e06680c304e631d43d186fd012629f45568ab9159a2b2c51082bf218a23644a3895f13923f2c7cd8cf11c922ff41738e4b1935024e3ec8dc301860f54a79874d1e4e0cc417c8b7b1ffe1604375800f0126178248bccaf0b1509ce06680c30fb2370c7b1827307b6207c81d881d0cda3fbc67788c303e64df45658a21057e4a42461c3db10571ffc92e4273819a3d8c9be88c303e62ab453e8acb252209cc3f989bd136e25cc5c0891710562b0a461caad01861f646e1925d18de2c7412c93551ec62b3492e863f1f460cf43ff83ad11863ea64e58c251a0d3e8e1cc842b08660eb40aa863f17ee230a7b1c7d91b86503406680c3069a2ab453e8acb0fb2370c7b18ab9158e288415f8739218a1fcc4a3895f139226f449e954a9f230afc7704f63955a0b941ea8331180253cc03c84eb159a12ae31f8fcb128e30945dd896113961fdc3448cf117fa04bc13a83ce84e7162c49c893d170226f43f9891727350766592858a819b1f646e180cd22ba030c0668c730fb2370c0ec8a7d155a402c35d8acb159a2b147b78a21057e3b846788ded0f021e0c4258859137a24f44478f911f7e3ea20ecc6df03b23afc3a490cd0dae09cc828892f0ada11b497591df007a003c1ec886084e71b7c15c84ab1ec61f4a066ca7d0fb2370c06180cd04e640ec1ed881d103e19b47f78cef0c6631cc5568ac7158a2b2c51082bf20da1ca44f39291067a3e8a677c331249d033613980c318e60332139c7d91b86503453e80c30fb2370c70892eb19de1aec5568acd14423dbc15f8ee11d120eb41394e119c222c82840c0f120c13a8619e90809c231d4c7934cef87aa0cc42c0858305ee003c7118861072e418261bc3eb2469230e31f93f3102917ee49c8c231a0d15b63ae8dfe83cf00ac014876e819b2b2c5638acd27e62ab467894c91391030e54781e70fb2370c53e8aad14a617ec4618acb0712503456287f7137a270449e88cf12ca4a047df856d01862b1c61b87750ef61de457880cd14420afc6a2888f1f22063441440cda4be4c5495a8a6881871b7c3f38bc70fd22f2c06180cd007a19bc1f78e10986f1f646e181e714fa17ec4618acb155a294c1c4940d158a1fdc4de893d0b1211344df8991119e30dc3948a211a8a067c36c888b0f5530de3d18a5311862b2c1c48aad07d6451c562947f291e1ca44de89bf138233bc49e899112ca01a4940925f14d215b4699855108b618f48cd87ae8bf72ab452987d91b862b342fd8c371596329c4db8b8117a62ff413a94a8986f1dd49ac8ea127e517ee5668aad0bf630dc56545fb959a4d6456395230c561d442c0858327c217ec26f92e6aa4718fc35d8ea1158a33cc4e589cf127a30944b291a30b123efc6998ee12332546e1618ef8a96f497c5344ea18ea23a82a54c63f194e41f44de89b7138224f46128b8112ca3efc7e58c290ada368a963c4e3258d451e7bc9147294b513401e54959fea08c2a34cca715c151661c48f52a8030e1c7525179876e0a642084fd38aa2466c3d848439086212400b81a503d13afe36f90569a0b03c41b74b678cde0fbc40f48d78f5a360420948c39fa62116a0092e48ffb380457c41e783ce2ae2203d19b107e10420f3c1e714a510160af868883cf2a3c53e87fd0fb2370c2038aad159a18fc8d48405140a0a844228ebf12c2263c46191a319d21dfc3be81e6908b2814566863f235221144e58cf311ae2b120f3c73d0f4a079c58948d7959a4f7459048c39396263c150863f22fa20543d88d15077a1cf47524845854206a418b8973127a22ac4678c251f9e45e40f485a300c2019c00b8843108a42c496284350d9110165568acd0c7e46a40ed88c30aa2235c4b0898f1396468c346815b080a1dfc3be8b13053e1cf46744405902a10143d848d788be25cc49e891b184a33242c684a3210e018400a8843216220940d18b6691872ab4566863f14d238a44f388c3010601e45108d030b02073498948c3a2ae230c2d34407880e2b1a3fecab90ffa1f646e18cbd046a1c942038a53155a2a3c53e937d28b223f44b0898f158e2b1446b8a05062e0a847f28d9b1a7e1dec3bc854f070a0e1c2b68b1291af235c5348cf71a0a34ca46bd1c71c5228844f388d71081519e14c87ac9a0b18cc68248d791ae18cc8b0545992e624f45638ac51ae240045028a69289f32e471489e6997b200465e8802986f329c61b8cf08ffb2b2c3fe8ab8a81b503488ccb43289a00f47bccf7901ee) (ReplayFast.packedGroup 6 0x197434b8bc3003e30fc3008e1125d619642c1947b00ea180c8308179024930fe19e95288d2f3ffc1ea83310d2d17d61b894ae837f06fc2fa816c90ef08948308720837f05b431981bf1c262b3461f81f310ee2b2a61fc16d0c66384c5668c3f037e024c40283711c9e2ae47d489cb25253ea653e8973283a52b48008a61142a1e644ed4e4f8bb642a437b87e69c2705b431981bf187e08d45658acd293e27245dd8a5315722bec5634c3f82da024ca968605012521168b18ab8894b232c6a241bf812605b432e8633037e211425289a1959a3ea49bb4877a5f24dda422c09302da06fc302c65d0cb216dc9f69230837f024c315816d0c66176c0df954b0c0a2b345659293158e294c4e48bbb15f2523c9ed9117140d18ae42288048c0b197432c8337007a0f9c96b41bf812605b432e81bf094b16042c186030c02003c5aa911b291506fe049816d0cb2160c2c08603187d05b60498cbd037e29f4252816d0c0a1bdc5bd862a8c0b024c0b681bf0c0a32f453e84a506765464315ca2126fa07cc55c8a69057e371a302cf2d0bb642a437b40d3867a05ec2ed80d2837f1294049816d197a2f0c00f81bf01262684049816d1786007c2528cbd0c0a06fe1ea9539159606fc53e8ac714d22b1422d8d948c0b024c0b68bc3094a18ac65e86050126160c00f9539014a384c590940501e206fc27592d4837f2b2c5668a21151e29f45638a0514d2279c562953b057e019c04180130e5206fc4c280b721fa0e441c7887703862c4c5c08dec8c0b160c1988e4f05ee30042c0800f03364d8a252c16d012632f425286051596182499f89a107b20f5c01e83ad27ce4d94392877527922b32302c093197a129453e816d0b06160400786051442484c1d683d907ae00f42718b550a5e1aa40bd89e724d62a3a909c5830b02003c0498a7d159653cc4308e170a0e1c941b886a30bb6279c80f88cf21030afc925460587aa0cc45bd92350ded1296049816d094a135c2718e11297e53ca26bc5810b064f848408606894b3844306933f20c208949f393e90bfe52c20b6c16d012632f426b8a7d094a18140f98acd291a52ec4e58a691572117c9c04605959616042c1800f045a484c88d83f90e46493430294aea427160c2c0948b1d4e385c302877506e24f843928acd0fea524c4db44a5812632f426b8acb02da4e9c31581f3159a16042c1800f094a0eb49bf44a58b06484c30285fd0949484e1b78227033649ec90982f6894b1604249858327e6181c078906727de14fc2ad802f04420d9c1b884a5137e26443d58ac6a74f024c65e8acb0b02160c007822d274e0eb49f684e327c21c8c392877528fb2b3440892f993922eec97c53a78b06003ca458e1701e2181463793e089af024c26b933f0c1216042fe8b21044206cc1b68ed320f12686a59933e89af024c65e89a102da51f41d68b2109ae0fe498581b1159a4fcc565937f102252ac9d344d7812632f41d68b210b02124c31593ed09ae03c430293ef0ab600bc0d990790e4a2b349bfd3f326fe204226bccbd0c0e4e8429484d729b600a411081b306da31bc83c54db805e1dbc36d86a90332046c1b6547d8b02124c2c189a10c5605b40498cbd1c9e003ca0280f10c0a51f41b38221044e00bc01e855b27dd51f61b8947ca80b181c7fa836f2742089c0cc803d0db6135c3b74e4f8b02124c2c180931c9e03c43028b1f20ce4fbc2ad802f08f208840d9836704be1b6a833d40528660cdc8b64e4f8b06024c303836f1642089c0cd803d24f60bdc29480a3017e1aa24d0c0931342183499f906127a526862c18581134203c4302906127c126860498e110b0211e42c1816d197a181c271856f187e393c9b0911b07f208ac9b88b21295e067483081b102361a942ed89a09c9f522c7fa836f0e2e2c8a61fd3ed29b5155e36c825d0da905b60498cbd28ea05b45108acb0aae267c56687f3136e2e045298b79a7e630fa2abc16d007200dc3cf8093197a51342ab84db8b0203d42c183f726264ce4926836c85230afc18180cc82db024c65e947516f205b48338291075a2b3452993f31c9d0a4607a8583014a054c34e948329ca4e8426d8501001e0a441b75067812632f4a3a8b79007200dc3cf80f50b02419c0eb93131343294c4d0822d0e3a0db40ce872506e2067c3678acb0fea26f44678d452a6b285caa489d4a9b7522c00750678b021b9ca6d8b5882db024c65e8b7920ce2b349f9816d075a294c727c81113922eec6538aca82db32f4a3a80f50b0602940a9816d0b020dbc7fa800f267e00bc0cc94830a02393aa21c0f5290653949d091b2a0cf00e401b879f1c2254d40b6906120ce00ba5bcc0390126176c0b895352a96007ca21814d01a22de42c18076a887024c2ed817101ea054c7fa933f28861a9427d94e4aa970cfc73f5535807200dc3cf8e110ade1a94306933f20c2419aa3ac0f5006e0fa493d836f1fea160c1b48095267e51d499c94e500560eaa65ec60b19fe32f492e839d25ca141c5a386a90d46520c2ed817c9b1b29246c68a8489570ac41ee84aa8ee700ac0148772aa670c1c69a4e0f8676383aa98c2af039e081aa91c9bd2a1324f494154afaa120db2a3fc7d30f9209fc15d4ac1950a27bc5608a0d1c8229c2a06c09f00794e6e8f689d4999f333ca60535993ba2a141c48b608a07130425f85030ae1))) (q (q (ReplayFast.packedGroup 6 0x2eec13d8a7d0e3a0aae1298a6884f71c943fa83711b52477c1b58a69138e29f212ece1b102508760df8633014a03b40b68093236e07f410e825d15962b345348a7d293e094c4e5425d806e00eca968692843b08ac38e8d051cb507fea9682ff03ab45b41b741bf814a03b40b68093236e07f40ff81bf05062b2c0ea87c10e3a29a453e825321fe294a0ead3270e4a09745348a7d04a61a520dfc1ff014a03b40b68093236e07f42c1821d0f8e09ec0df8acb14d229f455c8253137a473c14681d51c460dc466f41bf8126160c0528037007654b40df425392e6271c55c421d806e11f499f821d05561f3c769836683ff0294076816d012646dc0fe81ff1596094c13e82870f961c94510869d14d2181453e469d8b060daa302d37d0c0a117c9bc869594a626f457c436b806e00ec2c0874f001e06ec92d42538126094c2b481ff236e473c15a80f1005e0aac3e5828d18de388c0ea427b9d4e2c7a129c0370fa209f4155933f08f907fe01b91b72a5a0f9c2c180a305fe0a0413d836706de1f2c0788c6e814b024c0b6929d04a602940ff87bb0f6a0dac1fc803902861e8435493d3267d0dae049816d236e07f4076929d04a607fc3da87bd0f761dd405283ad2a5a51d4560803d0a6a1e2ca70937d0c1a4cfc2c1817d01461aac3f282fb2286065c0cd826106e2487c5438ddb158507fe052809302da07f4076929d03fe0fe40a1836b01da07f40b68093253a094c0ff80a507f2050c0a6801f0ad21f042fa860d0d36160c53e8ab900ee03448b14605a75e29422fac0f50b06520ca7293390e390dae04986ab0bb60abe4228a7c83ff024c8db952d28ea00f42b182af0f9e0aec12b8029049a07fa157c563236e51d4a96825d20ba0abc63781ff82fa0db42fe86a8814b024c0b691b703fa03b405281ef159600f43c58a6914fa2ae422f8c9d138d0296049816d236e07f407680a503fe17d2052c0ed01ea029415d8257049a0daa2fac093271a024c94e87cf04ba417463782af06cd11f687e85db0d450abe72a8b4b001a00f424994bc84bb484472d40a581da05b4049929d04ba160c07a944d055e0d0405281530fd61a8434e94410f9e1404a7242af812603d42ed81710d4e3fd499f425d812646dc2c1952d28ea07fc01e80a30ac60bfc87e87cf03a63b4c711425381da094c75f816d012646dc0fe80ed04a62b04a3a825d075a00f42b193230eea525c90f8acc84bb51d42c180a305fe49ec0e9803d01e2388c2b18c6f0756095c3e94253aa7a024a0ffc2bb049a095c1b341ef807251343d040ed82da024c8e486ed2aaa03b432c865d007a0abc00e81ef22361f440fbc6950fcd07be15786ed236e1f9c34a81f70fa103b60b680ed055e00dc04986ed2aaa00748e481fd236e094c1d6911b26c207fc71f820304ba4cfc017877101e207ba129c16d01da024c8db82b501e2094c63791cf06cd094e15780930dda555400e8252856b473c1b7425383fe07de01b803b050a3fbc1b78367040603c489e40ed812605b43769555239246dc07683f9007a158c87e860d267e0ad4734825318de0d9a076c16d0dda024c01c80f50bea050c07687a122de07dc35487c90fa2096499f41f78ad21a6ca7240ed812605b42fa83ad01ea1bb4aaa91c9236e03b43a7933f03df1814a6140ed812605b42fa8581012605b43769555239207f48db87e70fd203b415a81f703de4cfc2c1948326264ce40ce40ed8126160423e8937075a03d43e587d30d364c4c076836d0c0b0dc4510860514fa0afc5298697a206279a302ca97150a2cb44f745f581ea00e437695552392160ca2680a50f42054c3f3869d0d425104a7285010f9107f60b681fd0bea3ea40498c3f02d917d604986050cba19640b686df2aaa007401e82af180e268407885f502da024c8db81fd0c0a197432c86df2aaa007401e82af0c6635b4909911b26c207fc10387250d2d484e0b680930c0a1b7caaa801d0cba196401e82af180e268407892128d2f0c0434b924b857e2882909c03d055e1f9c34a87d1050a0dba6b6ca87153228ac3cc89f08d2f2b2c34b8a49142e0eec9ac8c288d2f288434b933513bd1a5e34b879913b11a5e6b689e68c0b07f40b686df0126181434b803b07f2484c61f8ebea427158c36f955521fa183499f876b056a39a287ec6a929d205f408d83688d2f024c0b6860503fa1a5c87e51cf8b06089c58f50fd987e3ea636f8ebf86821fa261fc6df2a791a5e04986970dbe555400e803d055e301c4d0860d01e236b24d0c2af0dbe1dac01781ff036a3fbc10146979d7e4e842c08c7d08f215a435185db29c1181636f8093007200dc3f3860528861e84306869b0ed61f22302cebf0b0251349d08c7d07ed07f6049952d0c0a07f2349c5b7246107f6049816d228e54b436f91b728ea07f401d8563264614d4a70860d267e1dac3e9825516b507f6049816d236e51d4a9693eb0b0606fe051923082db1f64081809302da196432e81bf03fa1a4c304933f007a0aa6154950283fb024c0b686590cba06fc34b8633134200f453e8a2107ae2a3c0fe89e71a32251c5c688cd19920afc033830713320b7c3608ab883fb3cb419e817b0bb6473c37b81fd0861268604981bf02da196432e86970c6630fc4d08f2d067a05ec2ed91cf0dce007a709c33d02f64bc261fc093037e3844975816d0cb2) (ReplayFast.packedGroup 6 0x32f486b83ef20f6206c12985db16861e4c29a852f29c24cfc2c08b210bfa31f40d982210db60a341b642538cb6435c1f583ed10361f9c37381d7168614bc351933f164206cc22041d1a5d610b2081c6ed2aa902962bd80a481db42044f340a58fb2040c04980a501da0744a0486eb17e219640b6902c83a3024c07680a50bae07441ec83d7007a19642af8235a77e1faa10ec27906cd07460768093014a175c41581d1046a07cc3f5833d043908d60768093014a175c8e6944d046a196401e822b04a61fac19e801b29e616042b2850b213d094e60a88610a3108d604980a501da175ca8694f2843b29f456581ff9d3a279a0e8c093014a05b62eb8f9881db024c05285d717d203b207bc1430d5503b6052809301da0eb40e8821d04a603dc0b6860b100a07fc1cd81bb26162c8207bc093014a03b407b821d04a6074411a8a2114fa2b2c13d82ab14a62be41c489bd119e35149fc8ab885571c949b8427b87f200e43cf84db267e089413d87f314a626f415f8303071224f4467898505b6162428b8ab884f71c9438e421d81ee03b41d680a50126107c9da8383292e0aaa0e8c0f701da0eb404980a5043a09ec5658acd0c560eb40e893710e4a418407894af06e21fd44de89c3119e20fc59092e12616294c180819f0961074670883ad07f2075c01c865d01ea16043cf81d10e4a1d5499f84d729864c4c38b837125c206743fa8301033e26f44e188cf107e294c258cd452226289415089f284f7024c10e80a501ee03b41d68253276a09ec3158383950e2a6452e8a2b13e20e2459642f18fe6329c55f427b8706384404980ed075a03dc10e80a504a64ed437283f90072197407a85810f3e07443928755267e520c98994c30e2e06c41b892e1033a0c040de87f5137a236c52991a52a6907469f3933f0be903de07683ad012602942eb927d03a2107c13d816d07d20f9c01e83ad0b02138c07b858316420bc49f0822d1a5e067213dc093014a074420f85d724fa006c07683e707d20eb437292e105e209ec5658acd003652ec4e48bbb0fe6272c49e803d0abe130c22686050e5212c4540460594fe33244f4427b8b02160c814803d001e138c116819d0da6470a0e8d52d012505b656681f326fd03de2718b2116aa07443ba872528fa2b2a076c0f702da024c05280ed083e2884566827b26fa1814a46862ba9764f644e4460594b611f45bc427b959a03b413d822b01ee0aac1b8836685572a3c5108a7d13ce523459640ed84f603dc0b680a501260aac5108253159a5234302822b06ce160c2c0800f01da3a6475342ab81ee05b404980a5197a08d47148633159a3e8c53e427b81ee0294049827b083e29f45108acb159a279c54791e714a509ee07b816d014a024c0ff8a2104f6075c566948d055618169be94bb08fb272c15f888e8557160c58f8e17045a03b40ce427b8126094e2eb942081ef05b404980a504a60aac20f80f7159a4fcc07b81f30126175c93e827b157103de01b803b045616041b780f720cd107e2eb860b100a0e7497285651f290aae19b82f9022637da13dcad314a62b1c8a08a0484a7175c93e952d03fe51d401e86590abe160c051927b05fe03c4a7481d31c460eaca5986a483ff4a7465e416d81260294372821d0556094c155827b0126087405286e503fe107c0eb858302d9107e2c1821d28ea175c051927b246253a42fe86030abe1a920ffc1ff01250aae15583838b0600dc01d8581001e072c0d8925a86d7292c5098d1913b10aae0528093043a1b940ff8b21055606c40f3828d0db2388c2398441005d0aae5db8b20851b079c63741ffa89a00f432c81fe84f73f0c052425384a603dc15a425384a6089c1b3836f01da03c463786d684a74ea47b2421d8c1618aa0ffc4e309ae183443b933e82db07fc10e825308da11cc369816d001d094e9ea86d8843b4f5436b41ff83fe1b6436a81e7227907fe2368473001e03b436b816d88821dba076c92f1a0a44f2052c7d9020602940b6809301da0f641ea83d703fe06e400f821c83ff024c36f803d0ac619640df827b1cd21d7c3b5933f02f22e5a0dfc5630cb21f4415b841f267e1aa2076c16d014a03b40df8093037200ec01b891f055d07f6105828c837f0ac404986df037e301c14281efa5d60d9a076c16d012646dc05282530eea03b40dc801f03fa2b2c0ff81ef007a158c29a878b06d61ed43de805f29f24bac215830108fa0d9c1058a7d26fa0aac4bf93ab0e190dae0b68093236e094c05280ed037207f400f81ff253a07bc01e878b26fa158c565877504f639a4392836b08560c0423e860512fe0e0a302c2ab14f911f6a538aba86d7541421187e881db024c80586df1e5a007407690510f42158c32c827b180e39a49758e330ed509ee15b933f0d52109c3f4425382da024c05281bf0372007c0fe821d855e07fe944865d1c2507f6198952d18020bdc8b6927883731bb40dc9555003906fe049900b0dbe3cb400e80ed037e15a497581fd27aa3cda0fec56925d61d7c3b587c5267e05e40789185024906fe3e887c9056e1d743b5933f25d605e4078919f024903b619d93b122e1029605280ed02da024c8db81fd037e1dd43c6828505160a240ff8acb159a29a453e8253139652420dfc0a501da05b404991b703fa06fc319821d075a0a1c1418acb159a204c4e589c912e6)) (q (ReplayFast.packedGroup 6 0x233411fc3fd15c637445568a3b14420ebc6e2911106e63e2c4b6823f2036168a21ec5750b3e0294a788dc286ab543c4d240a595920d5415a8be70eea401c7bc87db134e26b45c68991087a098c01d8ac5155a2b1c320863d1faa317c53480a5140a345477f872d1d49317e8238fd2887b1f6c4d28c2306aa0fb415a8be7007600dc7f787751ef2169c2d1807918be1f6c4d28b05155a2b1c5108fa9222210f262fc037007648c221ec7db135e25948448ac5134e26b44c888cd04c600ec21e80a5140a3d647528efe97cf0fb44114355a00e3de42ba82630bd21f6c4d38971171a19ac1aa466d8fb6269c4b88b8d0cd72b1455c8ce1158a2ab455c86410c7a1e5c7ea8b1286ab167c7d140a58dd22f9c052423f8c7a190418787df134e26944d88b8d11ca2c1441f90df109e2bc442a888901ce08fc1638eaf046e19ac424423786ea103411b83548cd71f7c4d388cd171a009422a8189198908fe3ef89b1107e26b44c889a7171a28fc51c8ecb1f9a2c4411f873d18bd02ce15080b2856b19bc33682b5007913b66cb8a46856b0ad47bc866b0aea13b41a68dc31b1a2a5c3ed89a7177650c26c6d007056a3de433585751b8613b41a68633155a0ff41318acb0fb61a364d389a5135e2f945c68c2312ca37bc2c585a30b4e1a1434485151f9113b62ba866b056a3de46e184ed0cda19bc6c64523a2162882276c2b509da401c8168a53056a38fc2ba86331ef219ac6e1868d151e0fc455687db134a308c2d3807905ca26c441f89ad1322098c563945106e60b04a6f88632026279c80686991b4628142a485231dfd40b615a8f79147538fe5298e3f158e19ac54785750cd60ad47bc8dc314762ab43ed89af12ca18cc84489a51846169c4d389b1107e2c14466826314420c3c1d782c71d5e021c044901b86e6449c7998191225222da71fc5750c6619ac15a8f791b861a363ed89a5184617e62d18a8e89db1e5427642b58aea017c564866b151e0ad41f186330bf231d43c882b1043e38fc3e587d10e4a14fc7b383010d1a1f7a7b3c42b08624bac12f811b07511a365658aad134e26bc5dd89650fea1a341b88f668bf317e45774ff5958a1f6c4d38bbb1ac62b2a75aceb5147d17e631987db134a308c2d389a7056a01e47fa85f918e64df4a0c4ff587c619bc33692308bf30f8c1cc85f910093f2609580ad207d3eee4d38a3b0582501c6e94f1d934e2eec6b6d46315892a0e5418a49146229ec78e89fa856b15d402f82b497c73a946cd443da11229a47b48487087a1cb4589443d8aa2121c6748d6d0d190ad6564866b151e0ad42ba8a7d155a18cc3ed89a7134a2e344728c230b463f5456286331846169c2f48a5328a228ec1b98be30582541ca6f9013087a1adc0308829105a21bc443808b202a0ebc6be4fa9857e0bfc51041fd851e07f27d1c263158e180e5628a7d15722a3c042d22303461f6c4d389710e4e33843cb8cd906922694611897d171a168c2d385171faa2c1c4248085116224847dd82170ef2180a7cbc7791dfd376e5578aab1ae228025a2ca6d196e2af243ed36b15011c3e402887d1001180e3878ddb13690ad61f682b48bf32c742fc8b44856b180c15a4f61a56a29e279bd2f50e4539e68c1842e9cef0fc4a14493186660064a9841f5957a2aac4f28a0303ea24c45284e558fb62694719cb051c4b2a3c4f38a2114a619a451d4e1f8dd24bfa708d3510292208a6fbc3391ced0dfe1bf8a3a9bb7146c7f144f389e61a126d6ca1f27ee1a4a6aaca3b1aaa28821c5c381227e0e2a6c6ca3b007a355493a8a209a5f34bc56347cd8a7e1f32658cac519622ae26c0c01f019d35f65298d23147535b60ad919a9aab294c6be8aca9a5f2b2c18490d486ff0dfc5654d05958e52ac6b0487d9be621f267bd023100933ce6c090a299bf1c9c89d4cbd870a20ca64ecf6112b1271e4e38a1c987f058420749c7857e0e244e34c15a036140a5f8d16d05fd2de618b89d296e729a42a88aec96970b0451d4b1f87120a42576cac71b362812569c5d52a952afe02d910c938f2bb457c49a18aa2257c34744cb899623f446d8669151d261639c8e02926f1e4c5a1491f8baa42a243bd3851385218646786f88fb3294c9908a048f8b17443a647c1a69a2b123c6c6e516e51dc61f0833105f11d7e5ac8f65036e00b423c475d8d5e33da3a7ca7923ca2a022b8c5050ae11c5e46d8cd08da7355440746a1849a08c234ed49506dd1a562ed954a8d272a3450f8e6713c918ae54c8a2b1cce27c2302c45f0bfb32e44ed45f583f62a1a2c1ca7b083e09da28cc2250e9e1c72285ca6d0eee29aa27ecf971585136e0158e7889af1abc3bb84d6844308841b644d78e16539c40844b188be2982220ca6114ca29b46798a6a883f0afc50f4383950e29cc50789f11c822b0a155cfc9156d09ee3578dda836729245258a4f14ba284c4ec863f0f31029605280f112ae1b5440381af88e64b92052c6071b5a13f48d9405f814a024c32d81af21ae0fbc40d8b5720f632f40d985d70fce1fac37286eb1686157c3c986a30d561da4306805f02fa032c25d41b38126029432d81af22ba024c052865b035e32f40d990d720f615ec72783eb0cb6206c1d68b430f2607cc5298acb15f226f449e9281142e387c6c64253a1664eb20d9c093014a196c0d790d71c4a024c052865b035e) (ReplayFast.packedGroup 6 0xad4018865b06c2463c85d803c86c300c430586f306c215143cd43618062196c40f860b0de614d49c1836119fd19b6018865b103e182c0a483f7168e5392335c2a1038640f420845df8062196c379828b103d0ad6018865b0bbe0ad456445df87e2207a1a6d0491ca50ad6018865b069a1fc415a8d5507c6207a1a6c2b5159600c432d843d231d0ad6018865b1c7d0a3e0b78b2e847f19bc6df40318aea017c0184237950a28c450b8a81247a27ea10fca4b14aa2cd435790028413239469140318af600c20e2ca5314d244ac50240e79476508c9b740318aea087c0188dc2814b2e3446693cf0b1100c601882b524e215d415a821f01ce029453e80bd1ef22b2a052c2b5014a071499d881e838b039c10f80a51aaa375c01880e7056a50b46bf40e78062039c0e287511619071615a8031043e039c3c9834d10464e442ba80bd038a0d3451d8a530fb6269c5c689b1107e0ad43c98823075a0d342888c33155a2b1c55c94511d9608da0e2ca4914621f6c4d8883f134e23341d68a83038a08fc18d82c106e653fc0cf833305ba103c14782010412016c0aa82f50032177c8de423f94f2292482589dc81cf2a3c01882b5043e15d405e80e70ea24ab44c941c594622db452440e781ce029499d81c4846f218c7ea919b29fd071607387db134e401c466821f056a160463393131476294c37c923529be0ccc4f340e780620ad410f8575017a039c63987510daa2b8c22694270fbd039e018834d00620ad4619821f200e17a45108a530fb6269c5568a3b058e26946118f97136220fc58288cd061e371411b81c501cd08de11f8ac681cf294c51d8a2128462ae41878b8d21be2394765912f058e0bac043882f0a4222240738236843f00c4052821f0f262d0ca52421f856a029480d92c7007900c6564821f00625362301ce7519a5087e10f83db056a207a2d4c9a71776358a290c84d109220b429080871abd087e56487db043e00c4786421f843e0ad4291c3eb103d134e22f8ab8843f00c410f8a29197e284a10fc03109a62b1c10f900714a6148c565830f0fbe47bc4d344d39fea00c62ba82b5006231cc633907b1b86134c63a937d1d6a314a269ca8f0aea029415a803118e61e8c81d907b1b861f6c01e8511134a308c4d385e914fa2ab42698a3a80632b2401885a9056a126c56345a98b5200c415a87a3014a2ab452986030a2215d453e8a3b017a1f6c4d389ad134a26c44c8883f0cd5134e4be8971158a2ae46e98cd920020b3c16684591052001c41689111256122c26985a30ef6190442c466b91ca2334562831b05823ef46e983b117cd180e3cd94dd007916a654780310f46029415a93150f3614443ba82e50aea29f45568ac514a6514430187df134e2e347ea89a5184626b44c8840905ae317c66f872b16222134437890b1f3e32e46bc808b0b523072301c7df136220fc4d28c2307d619040ad85a700f204dc59082ff081e0dc47114031959200c43018a21056a02f45638a53061e3eec3ef4603806242dc5634031958a00c45478aad0fb6269c4d8883f134a239451d8a5314423634a11830f00663ef2018c031151d102614f872d0f5900c65298ae3056a1f7c4d689a50062401c5568c23134e2e3435d8991014a40b428884090c061f7c4d38b8d136220fc4d689910a22269461188cd1442437c7cb82bf18be0b5c893872b2336009c3d88411121a1a0c2c491991839180e5108fd51f2e0edc57882d70e5630b216bc7ad0f560b5c8cd4409856a029457187df134e2e344d68991134a2c148038aad205a14444d8883f135e259446687750ef6288415f91111faa216445186030cd6208c1d691a5224e071c75281910d1e10243d9466b9eb22f8a301c6ff15d5021615f8aea806315d453e8a530aea2b8c2f48aad0062021455c8ae30fbe26b44c887270f5a0a643368602810b09d43354031957233840188641010940b63d1879b007a406e1f788229f930dcc16083b1042640dc7994fbd85820dcc4318d2329fe541c809804305321ad435b8af4853b1cb414e87ac8a43215441280870a4133863ef89b1107e488c89289a712e233844d28c23135a26445c690df19be2c443bd88e115e1337e3938cdf22a21eb2577caef14a935b622f8c5895ef29e457b8aaa814b15d402f80a495df291c8008a5086870dc480940a59f7a2b242ba82b5014a2bbc53e8343017a35b27bcd1ef18a535b656591ef134e4da21a1c2b515de02941a180a51afd0d0e3c8834329c63552577c2b507da2bbc3c888228a4735b42918a5295df02947bc8aee9f472b1ca638aca96b72d6c0da802e9f2f190487340a5856a10f40528f9718e6294a7cbcf97056a10f40528fa3069a294a7d1c59f0aea370c3ed89a7056a294c51d8c6728353e5e15a8e3f87da207a335c7db134e2e344b88ac5157219ac042443d8f22206a052c43d1c7e02945634e3f806e00ec3ca8751285502962ba859f200e02946e1843d155a0ad405e8a3b158a098c3ed89a7135a26944d888cd132220fc5f34d8d934a2c144d68991134e0c3c1d782c71b8a0bac4cc808701121ad435b882911422bc40e385491f2d2f9e1fe945105820dcc4319507198a404c35a86b7033e018441486d715e21c942a487790f5510f656385e904c615d42cf9007014a0ad46e1843d0f2a538c3ed89a7136220fc4d28c23160a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29343f58e0d0b922fdc4f0845f22a938e602f862714fa0cec1cc8e2b0a1a38e431483ad07b6047421982b9155a2a7c5668ac70c72204c4e589cf127a259465c8d331f5a279a6a9c6391aa548c69758368a44b017c53e8d17153d487e15f9532a42726ec566520f927a526a43eca8714f229dc43e9252a3f708b41b651e79efe1fca8f2ca1d136628da8efc5790aee003c23a8e1ea39f45b40518141024946f64f8877713d146e631c8a78a36b2b0c55586391539179e2ce85730bcd46ce1d6862a89f713ec38d4df7a5d60f642174b3382f617646fb45f5953217d45999416847b239c4a989bd06b20d5c2f687fb032a10fc278823d0b4930ae4058aa91376272c6128c2b06d5463e4ef89fd14c229d47208a8ca30b2a5c4ef89fd227f329c89f9458a2bb2a8c54989eb15622b6431a914f82c6453a8a8c7ed261e14da085c6391c9244bc0854d2f9a5e2942597cb2f0d452dc68a58b7122b13c3e0d1800122ee0b6c0868f0ea27b29740188a4c886b20a421a858ca27723ac4db47058e0a17b2223c03122761c7438d92b1005a111a89dc0310ea61d5422392b10e4544be4078275102544a63748c0aa23315440475115a1ca37f4889c03d0cca49c21a6d1111ca619841a68c85272251bc95e511196ce255c310839d100944363a88c4190021b542848c40a217281c19a8a22a1fb0d2c8408a12a1db452c547427786e60b6c13b93932941439e3eb8bab0df109de13b8a7aa1af2a3452892a3147143569c8881d0a76207a85bc0ff030604921fcc03b07f1429622f89daa13f15d402f4c2b959a279c5478a2118562ab260dc9e7158e2ab460d8a68a1332e0447590ec9f073e0c6995083945e29844ed8e211429419e1f283e3230610cc12c82bca0bb37f49399053a36a00f2828c661069940f6533872714d5389e7138a7aa0771cd43f948ef85be0b6c086824911dd40de2798588a05b1d44829501b8c96439a42dc85b16cd401e32485ed0b4610ec26a4e079096204440783cb0c8621525e5c2b90dde381a42dcb1b1795082607081570766192c040820910b5234e16080e300fa017468f885311a502e643f88bd0172169c0aa863325793cee8ac86491e75400e4b0893d19713fd61988fdb87c20bf2615c63f1855210631a88409f7b34a49044fbb8c36481a7c6c2bf19c53de6038817701a13dde861861b04be20024d1c56513453d2e0148225256d3c36091862e961f0c5c15081a9077630a415f8d3113964c440e08973119e223c1c283871f9e0b7c3588b0e9d6b29cc523858713b6017c531863920f939d66f98b0c9c7f1cb484c4e1da372203a6ecc01b0985375e5158a9913e229747108a449b8b1a8c3558b2f823a05f24c1c3351cfd1d1e2eb91cc88873b4c09186db0a12110ca5a802e80072eec5c687f70fe61624124810d09ee2124013890d1306371400182d1165e1d1c4cc4003800601148fd4dc5971a16242288b2f971a162427b8fbf165e209250dc63f0c6a28ac0188a1a9b873d2c4e7462d805218b25fbca5113ca2a745fb8a1e9b7f084c1ab4ae195c218e45534c2b9c3a30aa6c6c9ef141a2ad452d8a29154e29c454b81632212004c0418a6e9aff2e049044d559492285c4ee8a8714624bec53b4d2f8d5e29525fbc1630c722fdc9044c278c7e309c5fe4d1d8d5e288a10fc9d9043e2942177ceaf27760bba4cdc99b151133fe50d83bb149933de7bb8bfb16b133964ef8a8b1a3a292a670c8111396273c49e89650b22292453b89dd19bf058c92b41cf839e4892669c61b19ed1c5e61483bb0e2e272a63aca1d0c72286a639d2e506d130b65278a1d0776334260eca37145e34cc51f4bf59e72412a5f3c6ed1eed03662ea80d901aa167408e908297c71cec9074bcb900a1d646f24b95813204625bbc75b1aed2db60d487391fb52dae83e8aaa895312a400f4b67900620041cd8de48e8f42c435a8746965f3c2c161874712231adc4cc4835829e19da33ec835122a169c2d18da30006122a246c02f12ae37fa234c469007a123448846038672006430182068cef19dc018867c961b1434314499382ea3992057c031015d24462ac84bc914300ec01b82ad040e2fd42144837801602a2389c8010a0e1ab2379c52f0a761aaa32dc5770af2003a2efc2bb04f209f41b345a983522e545bb806100d24292244c1c71142229441480350c7a12242d143f78b0e017a1c5c389054220dc206436187120eec65390ff222a270a11fc8db21fd04b6096812b05d506fe543952b158500c62ba805f006102f65098a5113b20b1c10f4031959202f4018865b24e202f40df80310cb630cc56341bf817a17a4018911906c208fc0df8dfd25ed08fe93a823e86c300c432d85df103e00f4018860b0de61c4c1fb42b58f2a538a0dfc6fd1596288452981bf058e28ea0dfc30f0fba26c441f89a5160a269c4728a3b06f20ebc1c58dc519ca53dc1ab8359031e011c5b540bd95922b142d480310cb60ad405e891106c21e3c0df882086c324441b085a90062196c63387f1147634bc51049118b520ad41b08bcb1bb10ad615a891113252a0e84089d6932700c497b8a5292230d842d482b5122208fe11f803c922328841fe8f8d15c916a656282b506c216a45b3803d17962b1a2d4c0310cb616a483d8a528b5300c432d85230b5219be3ee866d861e28821b0cacb0cda) (q (ReplayFast.packedGroup 6 0xdac319881f075a0bac10f951d13364eec38585eb1a450dae1b59399286a33b43868c991335054640e8151103522f63f48c4101f21d2c3b18c7f117a25d48648927262e3bc421ec03d0cee10f2778c7630e96301408e8117163a3b4c39290e706822ffc1f9881f103a18cc3ba937d153e2b1451d86f91de2232a873c3e5085d249e45e90c912ea1f9c3f480f90ec6379c620874b18fe3b4c60285e1067a0cdc4938791007a288462082bf21ce207c1f78cfea1cf05447318cfea19339ac5a04cffa6fa439a45ec0f90e9631043b18de7127622f453e8a21057e4df486448bd8e9631043f387e90ec6379c602811d163a31fc3b085c50bba2aa400d8341117a540c6fb803d0ac21f4429c84bd088a31da49dc0f90e9631043f387631bce2c7463f8b7b1dd224ec2e28a9b95522a6c53e493b87062dac49d8a0114ca33fc4f1493b953e18e449d8a7c96d746d45b58a7aa4134df455c888d166e1b1c90494a0a4e30b045188e4113ad484e0a8881ca413482450389d30d5e030a904c1a9116a27a474289da9b031abca8e427b95862a1c13d8ad4985b482454f48bda6fa374444788bb139622f4683940924252a7645d88bd1a0d217e6c085e0884330b4547425790be2a7207cc8011006048c3f380f9005e095c3e9869b0a6217440498f3e81f31fa4091802d01f2187c3118505084251fc05a83a298831d6c36f8c409fa3279c45a8a7c92531924710451d8a3a085c45c8929006a193c7e84b5fa57a00ac08e8b5e895700dc255456d8dc215b292dcdcb22ed495e890881ca4a70a040e9424d885208741268366843b087415e439f873e3792926c11f00ee48f600481d2a3e705ec8029318a3b344bc6d1439f873e4a828bcc2b126ad45de63390e525bd429685289dc8767186c404437787620ecc1ba8376a17b35ec68741598d1205643424b0d900a2c344014dc39b86416a816d27324ea36f21a6cbb90b8242f4372834ca02f405c816516781063cea8abc9cb1d113cfe4008f3f1005455640188050ece37928a9c66525d9448e40f881d26a2448629d8676a17b394c2e0866107e61fac40d82f316af2d5c2dc50b39a424422844c42d086609f415e502d8ea22dd44008123005e096c2219078a02f1d5c4008f8f968e14248164e7d9e3614d438e4e59845a1b546ad8f1b238538e670b811529150b8e8b382df22ee0b8c162838720e10fe601c83f888af20a422b8b109b0b1e243a58d8498bb0b1c62e4d8595962b343ba8725075a4f226adc71d0a6a1c82697c57d0af6140638e87230a02139a67fce4114f1338623e8c28997b0e248f94c75865a300262fc3e72245140e24a8502985b192454f4bf7958e29a47c18ab895372ab449dca53117f41f44f3446189de10dc424892109aa152428d8d5b1a1902d65568a7d00be189c71c80b51276152c37691c915362fcc5fb8bf308c241f44ef446180be189c8598349057e41b44f08c2d0bea1f9c2f08c5f13d24a544f286af11762e6445e8fbf1f2e1abc45d8dc9132e2e6445f84611196162c7ea85ef0a2e039416d8cbd1111317e3a5878910061f242b392e4985b0afc9048fbd23521c5c4e589c91dc211640438c2508be3b125f9ca4b142641b44ec4a9ba66224ea2a5d1c9215a25d42a58a4914f229dc50b89dd150e4764904454b8dda1fa41808975215a25042cf91c917e62a6c5278a1d13c62adc15f83bb0a9624e45c08b0511d6265c40b8c2d219601fc2f681931c96405a5f9cbf31426276415f8cb91272250c4cb8bab21020dc4401874b0eb634ba5f9cbf71d6a4f2c1dd8c291396273c4e8893d119e236c4b2883f21123da4344816302b60afc6688fbf224e4484046493b816a38e453e8bf318be42b4556893b066a31d25fbd07d13a924ee5568c5f215a29f44a080b51c7238345b5893b14da2fdc4ed4b6b93ca2dac528493b88be338449d8f8314ad33867c189ea9277019c0b1893b0b21317e5568bf314fa02d471c8c5f1c52471c63ac9d520fa284a62fcbf314fa017c54f8ac7151e29a451085511e9a451c55c4bf394fa02d402f8bf31c5242b4556833f14d2383455c845f0b122e344af8c5f153e343c5634c5f9a662a4a5f9ca7d016a38e45f98941155a279c5638bf799722e344af907d27e12fce53e80b515412cc659890bc9543279c8368a8e88232a2c83689e28273293454d907d13c102d671c805f0c4e18cc05a8a4914f229dc31b86390c7618d45438a751036207c5a18941215a25d49398775075a297c4ee8a8114fe361c4b18969132220fc62f83871cf902d63198e391542206c291881f0eea0a2c1d683ef007a2d043c98aad016a279c71493971cb102d60558bf30de21fa418080671972294c4a18b8d02c6220441f895f158e02d409c8e7d0d1e10441c3915297e74a044a18b8d110220fc4af8ac713ce2ab4529825322ae058c6c38139142a104473e868f22f20904a004aa195422b32551cab714ba361c56d4aa180be189c71c8f4f080d152e2c5858900ce2bdc9cb89e2880f2aa44a08a4d1536298c20391c9054a451c55189e12a9e46d2203ca9b1282298c3228643149a31d467f8303057e101c551933113c2019c0b18f8f06e20e1c1c288030e961d6c5508bf708be2fcc670854b2999101e67f894114c629342a89155067e278403381631f1e36145f9838712d2116c203515594c6) (ReplayFast.packedGroup 6 0x1c6a2c1cab914a6281451d83172a41152e05e86ed188209bc6e88633186633fa200c0bd0dd629a213bc523066e0fac17c814f0801087e05e86eb14d2161c84f80bd0dd61bb4620854b0b060a942d48a0314a22dac4f28317236e019c10f88d504ed16a62a58583054a02f43768a051c82279a2c1d09f153e2b3405e854b05ca427c37586ed1882160c8db8aa915722a3c2d480ab22c516a622f8589127223ac2f78c231702443c8ac8ff7026247622c1c0bd0a961bac3768c41151e1924422952d244e294c2d48a0484ef0b0418c82768a97427c1378a9f0a962b343248a8e8a97310405e86ed213e2a7c1378ab91442294c5028acd291a0afc22f854b0352193c31c8a3b10c21be41b988e711962e241ac8b050d62038c2c14873a37229da1b5c26f178202f415f85eb04de1bac3768c4106d621c49be888d166e29a45028cc114f90dae62080bd0dd60afc137836b1dc64e1a212d403150d0dae62080bd0dda1bac84f82bf06d609bc45e88c110e628ec9c38f3f0a0a2b3453e83c5084a249e1828a04884b39cc1b882bf017a1bac376801f05d636d403c805b233a0cf4067842502de4eda460c74b270d22f605e86eb0dda310471587250e961f0c7388301067a4822439c5eb017a1bac4a288d8880f2ea42c4436b857e09bc620897506d623646e988710e961e2461981510cee14cc38d436b92ea09bc5e080bd0dda230c9e682bf0bd61bac620836b075a0f9401e85110f1e2d04299907f10e60c142038a7c90e70afc54782e905d6022453e82bf26fa1f5c446899714762eac59b8939158a3e2c765879716261c360e18a0486d725d45e080bd0dd6310440f881d06d614ec33b87bd0f1205149be8431132e0cf449c8a7d0bfb18142c445eb98822ae2137cc4104de2ae22efc251163109be05e86ed0dd609bc4ba8a691442294c5028acd0a9616a65e78a3a8b070eec2cf92d919a22ab42e087eb105e0d0443994d08a97427c54f91b7191e2ab453e845f1f7909be1378c8f1ba202f484f86ed188228ec54f8a530df2508c1b988cb11c623ac4cb835726fa082c3a58f1484df29f405e86eb14d2310455c826f236e117c2c4893f12862cdc5d58a21017a117c84f86ed14a6281415f8e971eb20c0c39285a909d63cfa137c0bd0dd61bb4620826f147629f45348ab908be37445108a53140a1be4a11830306e6232c695923b11c64df439283570f123f5a137cc411572310405e86ed213e2b349fe88611396205c4738a8f0dd629a453e8dd10b06152c2ed87eb060228ec54f8a53140a1be46be83731196038407183571a56308c7e6826f221e2bc22a5cacd14fa117c51d854b153e294c7de8aac8b0702f437683410fd602f437586ed1882160c2f091b721ae177c8c789e71a322e9c4a345df93e6285c4ea8e411429160e6478a2114a628ec5478e2113cd152e50989f3179e28aa20dd3fd14662a2c4ef8a4b14322fd4614432b8656101e50389f90d5e424a195c1a91169087e5188a3913ea45cc51741f7807200dc3d041b3a1760dac6e5933a81f30b044fa40bd817a087c3f480f906021d2c3928c4115724df4502880506e215140d48a3b1922368205ec0f9180a087c40283a10a8a472405e93fd0e961f9c3f48301266237441b88101188206cc2e085cd03ee232c5828997080e34746d641f7a7fa37442c1827d0a96223c3eb88e711be0d5c6348da1031608e40fb90fd13a907de44788e706b21f5c46f872505d6011c8388b38836703e4602821f100a0e842a291c9017a4ff43a587e906024cc43f38dd106e231040fb85c50ba22b340d9841b080e23e4465935504fa152c1958ed90c7e277a203cdd1160a265c6c08dac83ef03e4602821f100a0e842a291c9017a1d2c3f4830126620dc43928c4103ee4df4203454b8b061abc52a89e9069629fa203cdd10fae2eac2038582883737445098fc71421101e6e8805f0fae22ec5d58b9926aa35546e385fc83ef03e410f8545239202f43a593311ba231042ba8be715524df454e40bd8fd20c04998821f0a8a472407c8c05100a046c1d083710e961c94620803112ea43540fb843d02a21dd49be8a21147602f41d69101075e207c5258633135102f66e8888f0fae02f462e88e712fe237c676835906ae54744cd818f0e16083c64b41f783ee2e5c40d41f7a2a607dc6dc436ba67a0aee8a9881e84fb28445418a30843f03e43b1874b188231fc6f3821f0f720dac4ba881d103605443f4841b04fa19dc15d80b5239243521b5c21f01f21d8c6f38b1d18821d2c63f84070a9602d415c91c926620daa2a5cc4101f21d2c3b18de7043e301408b8ed30e4a24ec9be854b111a22ec55c8b3717322ce4363907514f9152e6e885df06d2106c3f4440781f2087c3b18de718821d2c3928bfb0fd21f9c18085c9080e0cc4707841b1056374490444078fd22fec07c87631bce2c74620874b18fe2b342f584070a9517ae3f385c90fd224ec1a04407816a0cd46e88406843f03e43b18de7163a31043a58c7f0fd21f9c45e9331016a0cd47078dd1043e0dac2e2854b159a101e62091b5080e18e45578a7915ee1abc6e44407880e29da1b5caa91856375a10fc0f90e961d8c58e8de7188231fc45e80b50fd20cd46e88e0f26620c043928975219210f40a8877526fa26643eb888d111e22ec46c8947118226044a98b992636))) (q (ReplayFast.packedGroup 6 0x4fb4a1944ab8af615fc573854b264a522c9668e16851b16d411384ab033a0a349858e22895716d4a9382fb159a527c54f89c9177624149e383711a860db2148c5c102fa0a441a087ea851b136c146907885232ee40be85c10afe15f437684ab0b723f0405041d989262b345108b1513ce15cc53e829114a60eec0ec8ae72976204411687751a5e0fe46fd429194fa279c0338a210cea2b2ca4b829083b3019c0ec447988f222f6379852f165d21e623c87bd82864af23c5c8fb20bd02ee05d8b2710f116d69cf93bd05e63664a2f45838b062de44ec4583863a0c644fb42f393e2079e14d89d682fb17042be87eb066a12ac17985b9013e079c23c80bd0ae617043f583350fce15f425585b9013e0bcc0f384790dbe00f42bd8ae702fa00a40dd8e99290a156e2a5858282fb05f435386ab0ad218ba23cd2bd16be05f20f3c5c10fd60c043f384930ae615f42da86a30d4e14fc2b185290ab614bca74931f02fa1bdc23c880506d2079a2dac5c10fd60c043f384930ae615ec2be8c7d0b6a05f435585630a0a1bdc24e862e8b6b188408e811702461aac37983690a7e158c29486f703cf19d49cf945f137e26440f3871b0e4a2bb20f3d39f28be26f445581e70db6067c4f38ac714d2308450244ab892214ac01c8dc4892715f425585b509261704330905110361e2c6ea853905e51e2e33092bb25164e44a3244938ae612ac24985a88b5f412c79989d285e716e417987ea8b5315cc25585b50b52327c6ea8b430f6a16bc61987bd0dda1fa4180878b0f87279c53e90e314751ef61a087e90dbe160e9be8a7d0b0629a23dac7e7220e1faa2dac5b50ce2207a3cecad914b627bc55a8d8714e116d62da881e8f17296c4f78a29156a2a147fe8a428ceb292477289d88bd70e2465389bd127a233c6a2931a8b6b19cc01e933d0cc216a62b984ab07bd152e57392f51a5d14f65558aaf0e4e2ac2264c70f1cea22f2255c4ab0ae615ec57384c90c6616bc33986710fd600f418083e3103a0a1474c819f153e29f49408939128623ac5d589e70bde34d406d836f1ba113262558a21190215fc255881f07ca02842dc83e3007a49cc40d878f20f637442b984b10afa279c5638a7d158a29a49408a3b060e438c45a893f12862b2c0cf8b37175640048408ab906e20cac5ac8803100a1f9483344b18afe439472985c10cc24bcc9108b5689573ffc2d78c66893b12743b389570eca12ac2b9857b080202f45568a9f158e29f49408acd0c722c9477744ab817a3794402811b265a1a9a24ec5730afa127440088030c3e51b46f2449d8ae615f440087eb18fa0c0436d819f09260cc47158dd11fa1124e05e83de882f3ad452f4401865615cc80b43df94a6279c5638a7d155a29a41ef9280865715cc05e8bc30dce533c1958a5313ce2b1c53e9281171a257c4a08d8714d10f7e60b8d8686d724f4940432b8dce2ee455642fdaa12272a16ccbdd0f390a5626784c8843f02f410f41e58aea2a7c4f38a53041202f40f2821f85b23a1a0f2c9e714a60c641b98ac7092e2ab42a88c1b12c2258c4b488cf1236264441f8da11996412c1d6881d0eea03063d58f2b0d863f4c243849c817b02f45e080c114f902f605e80c1028b15cc53e40bd8182087c51d80c114fa427c54f8401028a3c5c17280bd0dda31045478ab9140a279c529946b002606a418e88d117560dcc16088ad0fae234c0f292510d663f3414a921c84df0b0445d41458182051410fcc8f14f90516060909f144229f42b9836b08422b345e0854a818302f437586ed188221140a280c1043e02f437586ed003e38dc0bd833d1c26176c944839f029e47ca0a2c0bd043e1bac3768c41028a38dc42241458182051484f8aa904dd09ee17c82f7247a26aa060c21f066202f413d88031002431c05e821f066209ec4008fff0b0e427c06082a509563cfc5a3850505fa0be42d9809f0b6a00f48c1853d0f7a10c217ecc41017a1bac06082a5028a1bb42c3821f06620e0c84f827b1c560eb41ef82fd0eea39749be832b236a105c45d8dc91732181220bc0f929f618e49388a628657205c4e589c9127a1624302951e84f71d843e18ba117d5030684f8587043e0cc47ff8145017a1bac55486750bc209ec19580c1012a45e401e841705fa1d843e18ba10865105e10f833122f202f437586ed188220ac216843117421f1c3e18b470e3614f49be8483092600340e99297157237246d284b0865709ec10f833106560bf417c432b843e3ffc05e86eb0b0e17846028175017a1f0c10f83310b0e1bac376801f2716369c21942fd843e161c84f880310023cfc20b8dc084f7087c7ff80bd0dd6161c2f0909f028a2aa419886ed003e31043ba87b50f7a38ac40182fd04ee1e2c9be827b06560be41d68419102e4e2c4e5805b1f710cae03c80c108620eb40878817241a53f217ec28b051245e406082fc84ef377401e4145843e25d40a28c672272496c3b8878f1069051610f93cd028a00f45a089750c6609be1b58a20828b02f4376821f1186161c375815107ca43943de8789103e16a40a28dd10bd610c46e48301067a0cac852421f843e02f437586ed1882211210fc21f12ea23048db827704de18cc40f8b4107de10f2460c401043e161c05e86ed1882152ca9685a90b0522f64018de11e7d16a684f8c4126fa481c3a587891e8e) (q (ReplayFast.packedGroup 6 0x2b7c559911504a641843a9874921aa2b040bb85db1f86007c5af89810cc2454c333881902420a0c39180d1106e139a560cadf222a1d4439291050b822b0473d49a18fe62eec55689a114d108de11b8a4895bf2acc1f783ed2225286e50d901e9583286c4de4ab3903e20743ca9152954707145564a9d94320eec5254a8395962884529842116a129de61c941094e3278c31c89e0949b2aa4517941123e21092517cc391d11286e46d8e24938b1d445654591948a2a1c4f88a0f063a019c8dd457b927a233c2c88edd243d0e0665a89e684a7427c3a8874904a61c941c08ad915ae315451f43818af6427c018875104a641840808a3b15962b345479369134e26945dd8b8117a63c9484d838116263c8c6f546018362503a2c0c3a50249094e129906101e2180459084b3a9164c945aa4253a0c203c401887510e4a15d402f8b21291647ec1d683710246181c2bd84e327da271483080f11642522c8fd81230c0e138c9f687510e9215d402f875325d6046c1b885810e4a4844353856f26ce12cc2ec8e1f0db24ecc565819f1ac2296451382bf04a5271656589c515be4e3c6b049c584ba2acc2ad83091ac126ae0bd85d90d4916fe2df8c4e933b18e49bb499b8796392c40a468d934a1a345c0912e8233385c573409d81320cdc00f809d0231260635386ad0cca15ba11fc23f2349235618588d492eb493c1f5881f103a199c3328fee928b17bc2f68105086e2c2249fcf7b07362c6c780493b80f24562496c63f12722e3449e8b8117a6257c6f78ded225e41aa252c2bf0352265c25248f3857e06a467a48e78a662d5246ac389057e355a001cb8d0006162a460cc0f05b521ce9228ca68f8f5234a4b825c8b6b2c544ea83191425156e50e8a1b1431152e8b881b90bc1094e57c838904a62712219c4330856050c8c1452b94c22a345458a9129462a4a289c68119b6309a286cfe5157112ae7148e4e89234b8c6f3876711e501561f58523103a14ec9a8879b25860a147b6836f073a015407d428786e224b20ebc28703ad105e20b8acc88471b7c3f343d7800e2b9c19b842318b6007a1a6c0070b9242a40508aad07ae02f45638007003e108c5108a05069a1244529434d977202f41a686f68923001c2e487eb0602007c21185730af602f4248849da2224e8a248c2a1057e12440df8ac3035212749888b8927fa1abc42d8ad4893b0dc41b98805148a124e5c88de489230afc1dd829b09220dc482288051bca2e44a3b954689230a84988840d03524a3c47c885b1702430455d43d7955a02845028007003e108c5108007003e108c2488ac70926294c1eb8aca89270c145298acb159a0e2c3309160892315cc5dc86df14fa294c5348acb157228841c4845f03520f5c5c48acd26fa1e24213c6611035108e2e485730afe0cdc5ca43d7857e0c5c1b04291862e2bec1c48b6d1379028671b800781422ab42498acd0ae629f400382438af62a7a003cae709260a4405083d70c72061c211842713d6274c699855112c2257c4b1893d120a26447ea85891f7e17b4228845b000e209449582431091109e31c8067197224e44a18b8d170223ac440895f0bda17bc34286891a66144c0948a09063a004c05b80b1225e3ae45f744238c72276c65c8939171a2e044af8a6d0162342460e93dd14d50f5e2b9857d15ce0f5c20bc63917ed0f5e373934e848738fc121877d09a90e0e54389f120062a8a148c0a1092615cc8cf8ae70af615f405e82910706293c4f18a7923da2ad21c1c0bd070629244ee8a8710e6453c5424383817a0f5c1c18a5b13de2b8483e43d793e229746cc946887070e0c31c8a4d23da27821c1c417030e04e41c18f3d03963efc2c48fd5194e1b7c9a78b5908a226dc4e08583033e20b447589651d7a221c2f7868902b603921c1c0bd0c4e24e45c6893d11d6257c4de85ed0bde1a24a2f87f30fee131406d81550e4a0dc48e1812506da333c0cc907285e70afc45a42918ae60a44805857d0dbe33dc0cf87e9060229f44f3924b11690abe1e2901c8523383c2b982ae83b344ec2f741cb9972162485289e48283374405892850199028624985730af615fc2be8ae70b82072c5dc8fff0fd60c0419d8291017a1b7c1c18ac1014212440a08663007a07646e882f3033e06ec01684e71d5a4df43eb8bab16d228ea179cdd1007a2b9c74c854b26fa223c3eb8a3b11ce2eac4ce83c518ba06f40ce820b29a5050605e8bb90b8215cc2bd857f0b7248840a086a70d5615a43e38f0d18d502862b9857b0afe00e432f8563014216e435586a30a72109c0bc862f0a1a1f3a148c1cb0b821fac19d8bb90522321437b42918b82072c17987eb06762ee47ff849305210bce01c81730cc64af2148c6f70af60c042b9857f0afa028414885b9204a124429593bf0d561a8c21181791efa31f431783690a1a374436d9415033e29f49cf93c105e626f44678d34852315ec2bf8ae70cbe00f40ec93a2851b27ac8718a3e84374d6c2118f0d2651076611383d706de4b341b341cb97720a4432f8663007a16dc2e08ae7051a1b9c37681cb1a0607643f581f9033a520497a821b1bca1c3a146c2910cbe198c01e85b70b8215cc2bf857d051a1b7c3da943327da0a2c2ad428d8522197c33185c109261bdc24e8493007a16dc31985730af615fc2be8ae70dee16d4255828d0682) (ReplayFast.packedGroup 6 0x1d44047809b159605b43728bb5145d026e04d80750ea21d5483087530e921c940a08acd159608a40bc829b14fa28ec3f992eb137a422449e833d250105063a88acb00ea023c1298725159a1fcc4db8b811ea2204a047c09b00ea1d4c1d6808f06c205040f3823325d6385c11b421b938225943448aac83cf050420a8361011e0eb404d807504a641843a887490e4a2ee40bc821b084a2b2c0f3859084371d543a9874925d6385c2178f65057a391c13c93a10e45050620a8361011e0eb404d807504a61d5483087530ea21d24392814125d60874217811106d105061d68141046605e4844842f0fca0af401d8b5f0c662b2c53b859082830dc4786811b088e10c418087e504360504565421b84361ab429686a6888f0af401d80370ade08cc35686a90b8219fa20ac74906c2007c1d6809b00ea1d54830875302ea0cf420a842d023e32941194415867a4bac84441e78536079c9ce8a111a2e28d21b0c6e5011e0eb404d807504a61d4c3a88725176a3a8437285851eca11b400780591f32175c55485f524622934565408f8136023c37285d108ea3a842b98a1a811f1d243a99061013608a403a87510e4a023a114c61d0b9a05e47d8408f95962b345638aad14d215443f9808f138220348eb409b8ea201d43a4809a830715cc210409b958e026c5658183141e28ac52e83050715060e5658a53030627cc946838a8307294c18182bf06c2281204dd48d159901d604d80750fcd03665108a0514a6428c51d40758306026c03a875104a62b0406c87550e921c942238dfd0fd6550c82e82bd067a18cc11483711596341c71d87fa83071d4456087490e4a10540c1905d088f2b2c5568a5311162be47008aec874b278c5278067138d075e3f98c031e79060e20a807501b22b04129906102021d543a987510e921c9437e81830dca2b1c5568a8f153e294c31a81d7159628141d291e7034a118220ac09b0fcd0e963f989bd137e233c4c8925513e63c7c50a42378ebe11147b241d7959629f452980a99b262be204dcac101b21d2404d80a90b9241741ef40a9813601d406c8ac104a61d5483087530ea21d2439280a903ae060e6fe82bd030502a656380a9253608dc5478a53159635bc4de89bf1382246c367899112ca29a45568d330b42154468d8ce9094242344d040a98bc237f40ba833d2a860af48448431023e0f9442f803d01520024748409b80ea036456082530eaa1d4c3a887490e4a1b942ee85c50036026c6fe87e9057a060caa1822906e2105440e879326120e9422692611ec90e9653e8589128624f45d589bd0fea28a484089ee845337f47c2803d0b0a3a420c1d07b245a4bac7c29120813717743728ebf00eb1d441298ac101b2189c83080750452497c37285c516f616147b2846d001e467c02c805724ea074c17f809b07d6060c2c0422987ae01d406c8ac10eaa1d4c3a887490e4a178419b81d71bfa0f8415e8f6683af2b1c5298acb0fe626fc4e18991107e28141508317071234fa03ac75104a62b0406c87490e4a3ffc03a81d7066e497c5658ac704522a2c4fe8a610ffa292a114cac714a608a45008a790fe60e2465682a1062e270c02d883f21f205542094229803e08a44ff87fd14c509ee7008ce884531fcc4de8c25241e452402d807901a9075e56080d90e923ffc00d83df04a6036403a858503ae1b9456087550e923d9460a803b0f263a4411788230e46111c93f84c083af1b9403a80d91582094c3a483eb0b0a3d9460a9151263901d67ff80d91582094c83087530ea21d241eb8ae724be1b9403a83eb1c7101d62bf80750036189c39283a5216e00e48af93090896252c2618775089a08a40eb8ab514b6058c4f742298b06075c56c8a0d14b6290c150837311ad075ea178d6f137a270c49e883f0b121d3a06cc57303ae2b0412990610ea21d243928b1501b217542bc85770b2a003c13d82290fca2c9c40d881d2342028c983853307d6252a114c00f1582094c3a987510e921c945bd86d90b0608a40cf81990f3909ee3ca87931baa09ec5bd8b25163a2b2a13dc7e504f6207a06cc74915821d440eb8fff162a094c83087250af215dc00780d90d9a165c2cd87ed066e2c945658b1d10ee2cbe1f58ea690ef0e948e7887707e642da43bc82305fe252c2998f1a81b3075c7ff8b15003e2b04830887700e20cdc06c487783ae3ffc3a48ac1162a094c83087510e4a15dc2bc800f15962c9458e881d07d60eb4a1788770fe92c9e1f9881c963b04043ba87950f26375401e8127164e2c74a178e031c0a15442a785492336291a593c0eb29152c968ae8a56963b2ac45009141149d1e7639184e70a66208c98a83ad0f3a257c4b48bbb107e35bc9fa479d8f3a3af451a8a370c6a307258ad25f0dca174423a8a1b803640a23fec5510ffa366a367cc25155a452454f422995262a2c8c28a4a83af2b043a887490e4a1e340eb881d0eea2b2c5638a6922322ab20ebc5730f1a007c3a883ad03ae08a436783db1bfa0f9401e8793103618cc299872304162b2c683894711ca534c51d46cf8f1a007c0eb82290ae62b0412987510e4a160c6c686cf285e286a367cb430f26206c2998b550cb508a683080710f0a17543f386cf0d9a15e42ce8577001e3b4c08b811d033a47ec068822925152b065598ae115812bde0bb898095c349d41f991129583)))) (q (q (ReplayFast.packedGroup 6 0x2b1c5628a7d13ce32e449c893d184626f413c948f19de294a1a5cab30b9a175c2ed8a3b0a960d2c3f8887d111629a453e89e706fe0c7434b9147140921f651d887d111729f487189e690fb37443d18a3b060254ec5028e0d26fa267c4cb89b7248521de4fd90e313a51fbe52f90e313b50d2e2a587a314763ca455985cd0bae176c0188acb14d22a7c53e89e7103e18cc348880510020dc439287991442019c43b834b12062ae21a5c2c10bb6279c2e68a7d0bae29a46428957228e294c2c18101140a0d2c5c788d311a211443f748778582176c4f385cd14fa175c5348ac526fa1ad46428957228e294c2c18101140a0d2c5c788d311a21fbe22d88ad1ff203fa2a5cac71476175c2ed85cd0b82152a34bcab92772117c3f7454b93ce29f405e8acb0582438c34b831d14a628145e1854a8d2f2b2c34b8a7c85772f1c15d474d8bae1d32439c5c11ffd212e4de89cb1c92212a42fc77118ce44e429d88348ffb3c5c51040d580de03523f6c635134e26944d78bbb184625943fb8249120a169c6c78689133217bc095804910920d3c9a247bf857215ac95247a1a79a327c829479d9afe26da3afcbc722a6206a3aac1730f7e15a46fb474fa30e1f8a309c6130b451b3e3e58e690f411b366968c4485930b2448846cb8bb24012362c6532409134e2698dc88cff0adc017466ba2a62082320c5ed0e0e266231ec63d028e002231ed449028e03ea313c6850d1213d466a45f590922f8c0d586ca8bd704bc0b445df8fb62ef472645c786120afc87b45b18c9e485a0a6c14d014516863288bd0813b172404e459b82aa351a2c8c3350fd516062ee8ef28aff3c4c8a44579a08a2a94128871c8adf1e2490386211bca177c822452d87c20cb421544c1857215ac3778bcb0fa61d2c3ad8763180a31fc259cf9d02f214ec7c28b4d085d12860da8de489334df457544618fbe269c5dd94ef0785111e39e838503563eaa214c3bf1bd5106e3bf83bd10211056322812f0d110f06162806105bd0e96570927505750e2e7e686c70d8a068c22b4383858e20b44148859078236fa1b0c8cf06950c2e8cc8464857b12642c442b5957229a4565922914f90a7e4458aac851b0c2c335427d9f162f6a05dc80b08350156018805480cb019405d42798b3e341a129c0bd224508de18b838a8453052c70841ff857e25b2057d09f015d03ce18c8cbc81df00c454f400f81de003a03bc0f3001d01b6036800e80b30164007405380a6003a02bc057001d00fe01f800e8017002c03b40fb801603ea004c00901f5028e00480a281ff28144f38a69158e3084529409f813e0be41f9857f00620fac07f82fb15ce39dc5ee8dd507c215f4a938573045208dc24785b90b8e07fa11bcb59193e4bba114ce8107ad086e4e28d5a813f2b9c2bf8031013e086c1f5924f03364b3c711421b8b62086c04f857f006203fc04c85b70ae6319c0ff421d917a206a10dc94f07ad08664f589d913a63ccc4eb41ff959229f44f38a5326064f0c51d41fb88b635e20f3c03b006e19dc15a41d7a4ea45da09cc0710c3a311a054c01915d1026e129906102021d443a487250dfa01d4047809b0272065456586e703fe3cb4aa281d7033e1b642268a83150e02a452e41d7950628ac52e82bf060621ca0cac7250e921d44830810104a601d404786fd013604e434086e70fce44545598adf0bb6451c2da83ad1ba219d49da942f0fea26f44db89c3119e236c44788e3107e09f4634835906ae103c206828d032a04a414c829f043222e444b834b02cd04e653e8bc3158e04e40a087f3137a26fc49e899103ae339c52981fb155a190431a863d03ce298a0fdca891516298431d863703cf42ac8cd8ce883af162c59d8cb913be32e431a89e082832a9c55a8635152d04e673d8acb17862b1c0a08aad05ca27044b286851a661524a5b89bd127a16244e0896509e61a242c589b711d6309409c8ce523ce17bc8a4900d2332367426a8131011621d44954141955a2b1c4e089651a6629a467381d6813701d43a88acb0136260c2e283d68137094c047809b00ea1b9ca6787490e4a050482e81e703af1b9c0eb87f3137a24f42f5819f1aea1b620f3c08f14f9050637394cf0fe626f44e0893d12ca050419d8e8110fa07ec65c81e682831fcc4e089650b6a2b1c4a0887d074a3ad41c18a531b0e079a04dc0750dce2ee2047c0750dce15e42bb800f036236ac36c4075811e050403a8573162901d63a88acb0e921d4c830825300ea023c0a0821d0452086c04d87250ae64f4411b8649053628d211bd42f1c36515a114c5cd0c3a15dc2b98579001e044411486a50ade14a42978b54845308b4114811501d60d9c33f932511cd08a6a4584b30a664fb2088c11b022247ea10ec21b0ea201d40a0809b04a61c942b9823315962aa42bb8579001e4be49ee421b8e921d4c8308075011e05043aa8b93043608ca0a0c75102822b2a10dc33107aa532c9758111043a10a20a0c08f0e4a050492f81ff83fe29f20a0ca7d0e92007c04d808f04a601d483087250282086c54f87f3137a30944f383370bb605dc6a380d712762a3a10dc7251d3905063f989bd127a32e43f989c112ca05040f3c9db13c629c47c041418202377c4e08965136e2e042e48e8915522ab44078275151e086c7cd94a91fce40fa04dc0751599023e03a8acd0e4a) (q (ReplayFast.packedGroup 6 0x523c83b8acb043e29f202cc21d103d014e3ec8ac6802f454c01e80390f79002e11a82bb0fce005c40f828b00161e3c3dd80f70079002e15d87eb0fce002c11a8e4f0dee0cec43c80391179005e15d87eb0fce002c25282350c66199c8a988190f2a1e4414482851c9e1bdc19a80a700a60aec3f587e700161bdc19d83351c9e4df42528ab9017e29f400b8a3b01a2032c02c40d188be152c53040bf85761fac3f3800b0dee07e411e40599f522ce2029c00b046a454c3c88e4f094a199c15d87eb0fce1bdc19a80a703f20cec3ca937d050a09fc14488190c662ae402981f30ed22b2c02c8c3d04c20dc43fd89bd1f52223a02cd37d14fa2b1c5298afb194626f449e860480a708d43ca82850f22002c2528ab9043e379400b8a3b07360d9a00bca7d26fa0d246e88ac7111a2cdc577837321064004a0e400b80622a7c05f82350016454c3ca87911572005c51d8ac70582338c5624017817e01644bf82bb0fd60c043a68053046a002c8a9879526fa1e4424b8775157207541a080ab158e005c065c72516ce07ca00bc1a911e61b1c5098a2312f20a8467191c5115e07a416282c309a238c400b40bf80b225fc4a980bf15721d3402982350016454c3ca937d0f22098c31984a50eea00c44fb89fd13fe281c504948f238a2d4c3938a0d099e134426680cb0692075418689f3057e223445d883b057e068c0d58217294222e44288831006a01a406e808710a5032e64c8a3a80b32ae415d87eb06021d3411a800b22a61e549be8791019606a402c888f03aa03e2065c8cf12e61b1c39281f316ce200c8578a3a817f26dc4de8ab90e9a08d400591530f2a4df43c8950700b2075451d405992e6223c25682bf1445014e15d91cd046a002c8a9879526fa0a2440c84a5157200c43f58b630602014c461821f14764a5c4cb8a7d11962a3c7c580590e4a2cac4014059911a2cdc45d8b390d8e145c0d48b0713fe274c071807d10a5014e11a800b22a61e5414288190cce00c434b836706de0e5c07d800900b1002e11a82bb0016550c3f59175103e4efc2af926c801708d440f828b017e0aec3f387eb22ea1d340658493043a0e941fa834102864b0435586210c3612dc068800b2466014a10ec2bb24da4d449c8952d0439124e40f823501960aec8ba803115be49b42af84930d45032e15d91750fd6207c11a8ab9094e2b7c5a183ef26fa157c37985391b8a032c56384bb089a328c56544a785761fac180874d22ea08d440f828b0eea2ae425383a507ea050c355853f15962b1ca178984894f1a4451d40bf846a02fc40f828b27bd02fe11a82bb0072157c3798dc5017e1faa252c235057619843f583f3094a00e42af85bf0de602fc2588dc4894b0fcc3308bb9103e12c45a18dd5094d0fce340834c847b067432d4235846a109c5474235846a294c2bc834b14420aec3f3864b147608f437684ab0f32279c3198e20847b00c454f834b1442192c51d823514a60dcca118ab90af20aec3f383f30dee281443080bd094a2b2c9be8c330c6608f211ac5790696288415d87e70fd62ae419d86f7140a02f411a8acb15664ee49be88f28f3320849c888788af30fcc3258a3b0e9a207499b8151007a0f8c2bc937d132e3fca2bcc2bb0fd61d341a58799103a054499b803d07c60d0440d866105061f9c01890450af22bfc7698177023e1ab425b80d1106e320c39147998e9a0aec3f386eb15721e645638a05222a2b2c1488a528f331d3415d87e70dd61fac18083f315724df40f98a050c9606a4363897917560dfc16d46978e9a0aec3f386eb0fd60c0451d8ab90d232b1c5628acb12ce28121f9c64b07e63742325c81d10360fb48a943f383aa2d2a1a5d33702a241a401e423587c60f9401e91530576158c11a4323a696523a0eac3eb12ea148c40e8e53066e199c8a98665050a0752186c61b2186087c15d87eb19a6031e972859d018e1c4a15dc5c105762a3a137cb9b04dd0aee1868a3b057617342eb85db06960f841d28323017a0fcc8a38a7d0c964df45628ac715721c9c348464b93b6537c52343f38b9a0c3451d834b057629f41f085db0b06279c52982c107e30dcc6db432385760d2c1f883f3007a454c1d283e1061a0eb42e685d70bb6192c5a08a3b15960c8c5dd8fa2864723ec5298379158e279c50283231ebd192e51d914726fa47240f98acb14a62ae453e91eb137a25cc49a434b94420d2c1868a3b05760eb42e685d70bb629a453e89e70c9628145e18a5306e62cb2325c083058e004c1888b3511ba21fc03380b686972ae415d83ad0b9a175c2ed8a6914fa279c510845f284a2364733430d95be192c9be830d05760fac1d685cd0bae176c1a58ab915962d9c3928a7d0d22276c9358a148d23117c9f188268c970c348888aca869717042eb85cd0d02298453a8a9114322a5c5b391110e4a31ec15f8e84861b0aec1f783ed007a454c40d878f158e17042e68a7d151e170415d83db07de0fb401e915310361e3c56f8a530062176c1d683eb0eea0d2c2888ac50e52358c54f89e7144226f44df89c30c960c3449e8991107e437c16b434b958e2a3c13c94c9128d0aee2e085cd0bae176c5598f290696207415d881f26a2454c332869105120a140ea854b903e18cc13c8947171a29f42a58acb13ce4b8c4028cc915720dc422f8799142907560ea92c28a97) (ReplayFast.packedGroup 6 0x18e42ee85c9088228547c88a6080fb020403e8af481ff1ca407f420980ce240a057d3f3158e2b343ba881b0c6602bc3f3800b155a00c45628a9f04123ba42ee8a2114d20afc69989611d1e257a104c9e727e62b340188a9f0eea0874565881d075a002c556823500aa029c5108209151d08d69f98acd00161dd40578aad0fd208d452989e70fce20741d6881b0c6628ec9b7900f120229f44b285d1183508d64f38031153e0c0440e83ad103648b45bd83e3144237445ee8a8f2166467210ed3f3159a002c5568031015e1dd43f88a9f043a48b45bd8a3b06fe28849e289bd119e309411a89e7210244246d98a7c846b1fc49f98acd015e08743ba922d14764f144e08965067a08f4aa6421d94a62b1c9f98acd00162ab40188ac5153e1ca411a89e7043a058c547863510821a24510895f177624148f587f90bde28ec1b880db17fd08d65298ca7046a270419f89651f5a08f69f98ac7159a02bc0188a9f00162ab46878c35151d08d65028ac7158a1ca43bd8a5327e62b340058aad0eea0e246538291046e0c5c4de89bf136e270c55c83ad119e2644475883f0e3205840ad823524be2dca11aca0500622a7c51082bf1eb2208c14a86330bd9087652993f3158e2b340058aad13ce087489f8a04843b02bca6789e727e62b340058aad158e08d46b189c11386259441f8a530632087211aca55194e0c644e089c312ca20fc10ec7750712058c9998413075a1ea441186330d1507a64278295111203942f841e59272308c8ac417d877e055c99941438c7e45ec34487a51b3a30ba063c5cd0fd6186c66990c3018e087a057d3f3015e1dd4566800b103620740a883ad02fa050c33b8ac7158a2a3c510821d27220afc11a88d91cce279c12c81e50de208f40f44259958a2b1c248891f157208f66718a04846b05f451080af0eea2b3440e800b02a2206c0a18677043a4e4415f82350922374a11ac17d14422b340a1821d057e2b1c0f289990dca4df210ec143151e02bc84f8a9f02fa2884566800b155a2b143ba8151103619dc288881d075a18cc4618a3b1ba208744a389050c81087684f8a9f158e2b143bd910913ce16043c28a6914fa45247cb9087010e215457888290d6e541c4478dc912723d1422d8fd51e85050e0a180af06562b343ba881d10362f741f18a53014e28ec0be83ad00162b1c562829f1442281415083731e66255447f8703247d050e0578775159a207440d8bdd07c6029c2b98142841349bc88441ffa212348459a41f39bce3b4c12c843282fb1dd4566881d103641a41f08bdd02fa54fc5638f1703cb1dd440d86330016427c5348aad0aa22b1454f8a53151e07946868ab912be258c3738905132217b43808aec83cb154454f8a8f1e9a29f20bec0af02fa451c8e381e4827b020409e41e595721dd440e83e107d6050c3ba881d07d628ec40d906917ba0f843198a6903ca2a3a0bec775103a0fac51d881b07c20eb4319800b02fa07a45638a69155a154452989e70b5e058c997890083d31b9455c417d8eea20741f58a3b07c20eb42c182c102fa2b3c5038a5503ab06a41508373262105f65638a05193a294a0a1c00b213e132207fc27b1ac502be9f98acd006202bc37380ff158e29a456593f3159a2b145028a9f00161de43bd8aad053e05f40a18d6282fb2a7c3948a7d0fe626f44df89c11b2a24f44c8896508b6162c71f8d330d1e18ec0848b12815f03fc56380af27e62b2c53481f326fa2b3454f800b155a0ad43f98143938225946878fae81ff2b1c56286e515961bc455c8a051b1226f44b991dc81f3294c46a8a2081ef1ddc8e240dd8c6a18fc89e40d18efa19345f640cb8c6a3c648a440bf8c6e150434240b9805a1d9493140a7903620741f68bdc80cb454c754405985222812029d48d27e652ac9e44017a746002e34082bb00161f9c372834d0016014ca9682bb08462b1c3f5833d0fce1b94373801f060200c45478065014e28ec6e880bf153e29a45028a2128460a841918373159602e453e81ff019625343eb86b50d6e20a406880170c66454c2d3826325a5005e15d800b0fd6014c19e8423002e029c02c881a81a3151c3bc8487099e191c29340cb86e62eac46f883f05ba33b455f840a817f014c15d87eb067a294a05cd18d237e430a053c05305761fac19e8a530c961dd4005911100ca0aec2118ac70fce1b9c502934d1595019656280178016014ca9682bb0fd60cf43f386e508462b7c559819521aa4dc400b405380a6019488a82bb00161fac211881b103e49b420e86f280cb0aec00580531ffe445464287eb06021f9c37386e5084618cc33091530cca2b2c56383e3103a09fc0328155151e29a44f38a051442004c0418a6f1a3101962178371151e29a456289e7140a28843948013010602e44e087fa80a7002c15d87e70dca108c0298adf15660e940ca939126e2454c43c405380160aec3f386e50846014c3308065014e1e649a88478814f198400582bb0fce1b940be40658576075495d40538576002c5478ac5220a002c15d87e70dce28145298423158e0a844f386e514d200c454f87eb0602075451d8209014e22a447d898d01fe06940d08065043e2b2c39480531b363f247f0877921e101961b982c1002629f4469952f00ca44d2053c1d514760aec005837305821f9c3738a0513ce108c5638bbb119a))) (q (q (ReplayFast.packedGroup 6 0x9565618ad523562b6a110c7f900b6166436d8807033e0dc467d40fd8c46379c30892e501fa0882054c31f0151081e19c8992840b0ed48e940a983522e7204ac0950151035600c8333098600bc932846b040a0734a6a80d4840b081412a8206898711c42ac84c290d30ccc7324857aa7e1bdc774476f900637cc586427b8f9e158c2b4827b007914fe1988c0107aa14fc99545578efa2bc2173c93d184a0b9a0a1c95f028512fe2ab86d5098612fc645876e897f1b5426184bf0ea64162429c65b011e396204ed25f0b92260c2b9809c908724bc94f407580ea08f2079c32b017a15cc079484187d6372c749814f029649ea258d05d00160f8425845b3801602f41f08c671ffe20748918bdd0b660a247fa41e588de079241dc03b006e19da41cd04320c6101241bc7611011206623a9028819311d44a886e5205216748ef80c882a3002c12980bd103249b40a84827a2a61aa2316c02d0c5920861f58bf117fd206633b803d2092207a10cca3b076a413410c47f98b3a379ca92865a8fb3279c54f884114410326064801a8faf505436d412580e204923e8c8391a651ef60d2838f175d1eee39888ee8e6f1cdc39a88488f673ac45058305144d0b9e4b283228217161c2e885d513b6278c1738947184a2eec4b089cb0fee2bcc08542e7857e1ecc843910f22923e5c17389c9139e2eec4b28e4d15e63da47d042e7810e0afc5fe912f0d960b9c42c88cf10d220b40c68fa705be0e4403546cb92c21b2a3d9d1d31332223c1e6894712be272488486ca8f5f24145dd8d630fe61fdc2f785ed0e821cfc083843b0a36261a3b3c78d00a512a61c38c3e83cb3d04373901681af188c6f38ba10ece200a069c30503b62a7c5668a7d151e345c4f3817b067a176c21081e5095224e44a18c2311d62eac8ac8e450bda01e406980d700b6007c16f849703423b42254c1db1e5a0cf45658a7d159a108454f858b0b12016c2268ca50952007c87492e10f532b1c0408ab88f332ae42108a7d14a62c3c50240f981f22ae23b8c0af0ee11e46a468a53140a2a7c88b914a84ff09fc4264771951e2a7c8b389e68ed30c4450240dd949e0374525475f9a662b1a07cca0501f22b2a3a6d1c309fe095a0a6c2fb029a0bda292c78924ea2b84335435d8fd21fac2e286f684771c8c29985008003000476d403591ca0b1c57e89b3078a36c486790f70a4a3b6c01a8047117226646fc835d04763fa2381cb9f28211b2e8978def20811afe1ab835d020e4052355c6c5183d020639c91e70fe626dc5c088eb1a12020234bc6c50cf91a460bd86ca8d17207440d937117b919866338dcb17b919061998c5a8c331fcc3fb85ed0bde09242788107235d137648285ee80ef08b4112807701d6137401746058582030a301c0bd159117c637791ca83cb3efc04381e489db13b452845d9a50e1fca2dfc3991ce516be4d389a517762e046c587f48abf0a2430145378c321ae2032c75f178e1e3c03243c785720f1a260c7bf09821d845d043c78672227a007c00f005d0b8619c82e0824305ec19685d90dd22ccc00c8e6525a202541e3802f023e0484450803d0abe14dc4d5458f87c2319c40e828f0a7644847f793408af32f7489045658dc6301a2a5ce8d134515260338c6c8a833a8c3ed453f90ae18f229cc6d70362196a293c5cb2009145e2b18e690fa239ac7698b968a27048c29786a889df1e2497944b98f121c7225bc6e3239512d62998f1b0db5119e2a8846680c7091c44d8062896320743b88793106912b619d8e7e8957173421144a7aa7627cc18389d2894b0ae493340638d7e018a249c7db134e2e347df8d7908f33f54838444385a2162a219c5490c6e1a1220ec7db16fe1eca208c63b09690b3635982cd132d102e3a88b75221a404440084430dd231f215acd01100109060d4831f0166367c12090b1108502ce428884d11e2211c059839284af003412c41e984ae279450f8d19151902062f787390fe626dc5c089bd127a203c409912f0efa04cc5788923010213bc22c84d48103328c2c780431f99014e04082b500a62b3407986e516f60aec510817d93ce489454740f3856a02041cd8acd27e6017c5658583158e2b1454f8a7d14a6358c4e1883f136e23ac5c089bf132226f44678729071228144f382a1046e417c07992c902fa3f843d783bd034a256c0f4416d8dca026c0b643f593d6295c512866915250f1e2b2847309850e6e0408053056b1b9403a805f02db1b5c36a892f08e611b412c40818dca2b3402f816d056a0e6c1e38497010229f21e3ca7d02da2ab41b5896113ce2a7c66f8a52873718c43a8892f0daa39f439043238b12113434284b90b450c364e789651396309449e8589234646647df951b1dc10ad615a816d00be1b945668e2b10560e6492e910d16f60aec3b38957075a04749f98aa9102e42244e589cf067a24f446d896526360c34342853f064629d473389dc8647006c2c4844d0986144c547430d882229e215dc6e517690ad651d816d01610a7e3188751282a1b5478d847308da00ec8c5825885230644416427f80ba20b211ec5770cb608b412c8d5b047909ee0b98df684c3052400442598e3a1c8429a84e6847b136c11a4017a2ea005a11ad3ed06cd08761dd83c7291d014e5668acb24be2b1c750805281032ab4797909f153e3ba435d87e7159a) (ReplayFast.packedGroup 6 0x14fc1b887f70da626dc5c088eb1026041e89785ed0bde04cc28f8c1e819b024c5568587019a152c02f8a9f04de0c3418889c9020e2eec48287f70bde0dc48754311955a024c066854b04de0c34566937701360c443fb8d5d194e0dc451d8a5306ce385c1988c01044a015c2228b22862326f44e0893d12ca2b1c6998a6924be4a02186cacd05ca2a3c5fb80eb092e0c348978311137a26dc49e8c2517a632e434b43118fee357465383711476294c1b38e170662300496e822b06d2074c714916c861b2b344e48bbb158e3624186426f959a03342a58aad075a3a244e489cf177625945638d891a660c34547421f939e2594699830d14c1041e51d80b10dce47c2066c0cd137a24f404982a5250103360668093054a2ab456685870fee0dc4049805f153e18e44f392af194e32e45298939265623ac6a140cd81262ab419a8e0b019a041c5348aad159a161c02f8a9f0c722b1c699836b12c1041e56385c91b12552c55c40cd959a161c4e08965158e017c5348f511a65024e2c380c7155a2b3406689c917761fcc31c89050bda13c43fb82490bde041c4e7896501261aec10f826f086e009c486875f08c909be69480cc843f03344e5893d1392024c2c486df17763132066caad159a18e40498587019a1624226821f293e3e4c19e9282843f2b34407877526ee026c36a86db0e3a1b9c49741058086041407240cd959a18e449c893d11d626f43f987f7049217bc08385ed09e2204c407912f0266147c589409381260fdc54f8aad159a18e410f89cb1392273c49e8bbb120a25943f98cb10fee17b42f784f10dfa041c12484070199087e5568acd0c72203c3ba821f127224f447589bd0bda1fcc8fe8cb0843f40e453440eb815e354465840cd94ce34cc8d7409384de161c02f8aad0126033437587a3159a2a7c31c9409016228ec10f880f10261dd41d68f57056e0ac417987f706e203aa179c5872a4503ae3f987250f92159c2b0802f007a03ac1b4426f955a024c06687a3159a161c02f8a9f0c72527c10fc0031391050e18881a905e50336566858700be2a7c31c80530f51024e0668aad159a161c02f8a9f0c72024c378814307fa288454782bf1a2e24b44f38ab90bba226c862895f0645050e0668e290285033606689cb127a513a066caad159a161c02f8a9f0c721bc4a4f833b1a6d024e67380cd0f46383c35d8aad159a161c0498a9f0c72087c4ec8f3d1426019c49c893d057e245c5c088eb137a030c40786ff0c31087e653879d2735050e5668143155903366738acd155a033415d81438a962fcc65391ed273626dc89689de819b339c3788497155a0ff425685c50a962b3456386bb019a275450c830d23de050c67840cd8d760334033806913be0c348f78cf11c9244bc4af877d20d5033606689df125a162a066c2bf060e15ec0668961139637bc1c7912f02b105b6018816c841348b4198852325ba300429d9276818f017c54f40179082148a003c26f018e2b2c00b849d043e28ec0038a7d06e60b040058acd076a127484f8a9f151e452c4e5836113cd001e24e8006818f09bc1fe8acb002e12740058acd017a216c5b3909f2222031c0578725153e082446985b5158e0eec40889cb127a135c55d8a6b13d2131c53f44d78776272c46d8cd1057e274441f88cf224e27344c88b81139213e453d89dd09ae2d8403f84cf099a0e1c86c44f9857e3dac7c489990d5e1adc4f28a6700f613e458442099596005c5348209018e29f2104cacb002e4444137849d1572002c84f8a9f16ce1c9442d9111159a02f422f820913d227ac4da8d0b12de274c5c0833522d61fac2e089de84134df4104426f9596005c24e826f10b62d9c88880c70e4a22f446b8a4713b2295452888d11491235e84f83990a7d22f65b3872510b64444063849d11a60afc45e48d39446287c4ea8a15142e23463578208917b4444063885b14fa002c566909f153e2d9c392849d0d0202f445e88d114da29ac52389db19c627e419d8d1718f21faa45ec00b213e2a7c888849d159a1a0452888cb151a31eca3988bc91a34df46e348cb9a2e279245ec0bd222222ba137cacb002e294c1378c85157109be24e821f147629f4438849d017a09bc4f489eb214a0b049ae426f94d21aec438845f26fa019c13748af8dee2ee227cc45b0a9a133427c450daa822b3224ec50d0bb6002c05e90a90939143605e8e4e802f2b2c2eb87e70dca1bc400b952d00162b3405e829b1476216c45740178bae1f9c3788a05159602f456380171152143456240178bae1f9c378885b002d14360058acd0eee175c7ff87e70dca143452948a98bae1f9c37886e5017a22a443888af94422ae45028ac71f1a2b12454c5d70fd61f9c3788340913f27345628a5313223f2c55c489b928e30945c689cb0b12162c22c8e1c85cf272c17389ce84e716c48978af083871dfc0e182728d9b1b346d847678ba23822256cbe9095a1d9a429c00b00620324429862d2322302a064c5d10191225e2ee9200911b22342589542911b0f8400591229117065c0e9487d978602c2341c7b10d06104a43cc1150c79188e50089fd0b3318fc31a855981de2b322a5d373155a00c454f84c38c6a2a3a147c3e5051d11ae19089e684bf34ec556420780e2081a062c61b023e097c01787130a0e15dc32d80730d46047c01780c50a95)) (q (ReplayFast.packedGroup 6 0x53020adc04b0016175c02c84230b0e014c71484ad24fa26f44678a531442279c1c4908081db03b44ef89d913aa0eec80c40eda3da292c68b8a1280b3012c2c3805f01da45d402c874702b654dc040c04b00162a7c5668ac7010226f43f98739151a232c50f4081919e30940f480810c92277c4fe8a1902db06a490f415b809601642eb8ef280b3012c2eb917500b22b1c2ec89bd127a50849404059809645d402c40ed97f6012c2eb815b0e8e294c6538389137a233c93e92e701da28820adc04b02b621cc02cca53158e016455c415b8fe228845638a05157203e46c481a9137a38dc467921f13cd04be26a8134825739645734129898a470a066d0d5242610f2025c12b0252012c0668031153e202c5568a21025e0afc5298ca707120c0c58f9103137e27044e188c100d2279c4c88965107e067c2e484232a962b1c5028719046e0a840d2815b076e3a9413786e502da1b5c0578c3084df294c50282a114d2071407f84330f0d04be0958129009603343f88e3720ba2f0c94089e7094e24f487189bd147607d47d1412b825204ac02580cd14422ae456382bf1b12365c39c89bd14d24a4449e937d25024174714805914a504ae094804b019a04bc925812a83eb2f1c64f8dba825f00c454f937d20ba30cc3c4863317ba029c345881d050650bc39287230ff613147bf412b819a223c4de8ca70f42294a094c0cd00622a7c556854b025204bc5478ec9137a26dc4e0893d184a23ac4b2858b0b123efc8a485ed0bde34cc344919903ea04ac4478e191dda04120fac5a31f7e3b9c1a9412f83ea04bc56381290096152c0668031153e09bc3f88a211572294c15f8d1308be24e449e8dc911d626f466e85ed0f1248bc262871b06fe3032137ca692812294a0faca8f155a152c0668031153e329c1c48cad0c2626f44db89c11a9a24f461288eb12ca056c2c485ed0bde34346d784f30a360dac2aa8e191266220c0824129951e1aec097854b019a00c454f8aad03ea04a45298ea114d234cc4b0895f184a1ebc2d141f58096288415f8aad158e4c5c36f939714d23b3c3f48a0514a60c046568613071246a40018061090a23044af8f691ff104a63098ca707121ebc4de8129128e257c49e8352825f279c025854b0bf632e2025c0cd04de04bc2c3804b0bc208443f8830d06020cd40fa816d05e6329c33a83eb002e448a0fac33500960c04066826f025e161c2f0821103ea005c3e1430d819a09bc09785870096178410891c70fd21b9437581f4825f012c2ee8a6904de152c556830d069e101c0978ab8880f352c699434f84de152c0668031153e2ab41a78ac71a6625844af8c250f5e17e21a7c01728c10c36137854b019a00c454f86bb1a2624e449e88eb137a17bc6c48ac7002e28ec3fb8379069e265c9be8a53096230ca108c3310fd21bac446412f866e3e4c56341298fee35344de89b7138224f447589650b1616242f685ef086613cc6998043086e04a42328ef9120e220c4908855020a13543bd8211169d012e02580cd04de3ffc097854b00622a7c1b8830d285e36a45ff80db0bde23ac56389b71b110c361b880cd1ffe152c0188a9f093a257c186893911d6101a24ec37100622a7c48284078bde036c5ff942e861b152c5568ac71a6632e41c489d924be291a025c12f019a09bc2a58031153e2ab43fb89bd136e270449e8c2511d625942f78ac71a660c3424e899700961aec2a58aad19720b0c2038589233213cc77c449d861a1aec09780cd04de00c454f87f713822594556854b158e34cc4de8c25127a32e41a9840793be497c53043538b463bdc686430d819a00c454f826f0a962ab40978fff0fee26dc47585ef0bda27044b289bd184a24f45638d3306d6386451d83eb061a0d4a1b5ca8f0b4634347fb8ee71ded0d4e17c80790fee26f46128323a2922a3a186c337066a07d2097cfff019a005c13780cd1476152c0188a9f155a161c3f891c90fce377c2c186eb025e19d2137c0cd054a0c8c7ff830d23921f9c00b86eb04de28ea186c3231ffe0a94186835324fa07d65298583194e26f44e1893d107e2b1c1c48cb903ea2db44e9435386463ffc152830d0b0e0dac1a981ca86d713b452b426f8b0609ba1b0cdcb193e36f2191c30d019a40b49dc85c5054a161c65781ca86231904573430d813a0c34066831106461b947408b7b066a295c4ec816d1972295449e89bd1ac50c8e06687f10b510c4618680cd0fe20c4400d83230dca171425f844d0b120d4e49e90fe86470ff4186858707bd0c4619a809e861b03348e486df20162fec3f482a50602005c51d826f8b0e21dc3f7945f137a24f42c490ab08a23af47df8fd51ff104be1608ca7071241f465689bd136e23044e989db00c224f447581a5034242ac4a28588819b03340498aad159a161c0978e0f00be2a7c31c80b104dd04be5568acd025e0fdc54f863917920c32097c587018e03343d18aad159a18e4097834906222e044758813101e0f242f685ef06a6265c3839298862326dca2f412f955a2b3431c809305ca041c5568acd136e1fcc2c387f70492257449c8639019a1e8c0498cb91e7a393419b90fb148e42ac0018689139204bc76b4107970223ac4098107101d0c3631c8ca7071226dc3698b8111d644bc2d885ed0bde147c5788885020a32b2137c5871476017c54f82e507fa) (ReplayFast.packedGroup 6 0x40c365434d934e24145dd87f30e0a1fb218ec6b116150c565dd890523fd0c3692b8c6685e70fbc1f6803d0f1e1d2c5a085330e3e0d7c40142a59cc247e417f42a3936220fc4d28b05077204b4207406380c61fd2143d03514f908de05e8aca807f00fc00340b38156036455c8a53158e002c5568031153e29f411b804b0a962b2c5fb84971c5254fc5028a2105420c0c15f81a9016623f44b0898f199a10cc1518d150e4a1cf431388030e1a0edc14342a3901602bc37e87871c96229c766423794fa012c05580d91572294c56390ad054a17241ae8a0514421f9c18086f7092e02cc47e898f046e1dd469e80a7269108de52982a114fa012c565800b00623f945628d150e4a200c79f83711bc21034053916101ff1e545ee40b3857e281455c81a914a625cc45588cf1f9e51ac6a28f591f1202ca06cca53158e002c5568031153e036453e804b1596079405780ff13ce4e5c7e18a0514d20a8489590bd131e2654547893d1156233c4b2809d0b161624208843314420184034845b08a20c0c9628ff915e21c340f140ff809600c40058acb03ca02bc5568ac701fe0aec1958a69140a35ec6c340ff80162ab42a5907c81b3294c563800b155a03644f382a3092211bc3c680af14d2361c4b0896311b626448958a050656451c71240d994a62b1c0058aad00622a7c4058ad3140a0a841798acb01b2329c11b8a69137e270407f855113222594342912b086618ec13a878685e72b4c5028a53158e002c5568fc3092211bc78b8a3b015e28841b98cf3038903665298acb194e270c41f838915a62b1c372857324be214c06c42a39596002c5568163009629f46a486890ae6152a137cab9009629f448f87fd11aa281211ecfdd1475088e1f183e5007a1e3c979421d856e37da0f4c2bf1abd02fe01280bf1e561cec2a7841d0d0a1a3c135863b02c60a8a0dcc6e108ea172c2b591df1bb1060e56592470fe505f606a89310079056e972902b094218c2095c3391cd9040e4d78965134a2e0420a40ed820604ac0768802825703b49f9877517420e64282861f147612943e74103a7e602f4564812b140a040c5d088090e4a1d6c55c937d217d040e9f9876110120e6451d92ab155a05ec08186b882574fcc15c83392a162e843b08800820f2e3453e85890b16231c22d8b0b0d6e2b12081d3f30eea040c6f2869b0871040e9f98bc1017a2b243ba810309d61d842b488090f9e0dc41cc82b914762814160831f0fc2269c4668ef51b420b7475d818d14fa2b1435a8b0a82074fcc05e8ac9174240cc392875b15724df407c90bf140903e615c936c81db03e407689e681f34fcc6028621155a185c05e8ac9191a1d6c54f863914fa4df476980f90c0a28ea07cc11711ee398c51083ad062a2f5a076d3f3180a188455686170eb62a7c31c8117023a4df476980ed147623dc7318a21075a11f440940ed90163b64510832f176202c2047c03f14a501d61168e1709b6095a01fc0d30b9a002c56687f100ea2ae401f80f922de2b1c39c857503061f1a01fc00b159a034c2ba8a9f007e28eca1d8fd91392452c7d7403f81a601d40478575153e2ae41c4800b159a17342bb80ed22de0cd456385730e722bec2108a8f137a26dc12e8c251e6a2e0447583ad27ba203c17c803f0efa01e42f682730b5a10ec41440ed81a601d4047857515721fc450292370e4a08f2047c07527722be44de8ab91fda01d406985cd011e040c8e487b4811f427c54f800b159a4ee457c89b717024fcc8c98fae80eb0e240058acd01a61734255807503b62b4c4c18e7f011e4fcc0768ac7043a2882047c6e7011e14e2076d10b182227a45b094ba80eb03b406984ab00162b343f88ac7140a04ac51d857500ea041a095cfd90f15041e9f987c081db034c0058acd0aea28843c88fae81a7012c53e40c780ce27a2040c04105d50166a46914a80a700f42b1865f21e5012e02580530b0e017c4f380670b1624f44de8d5d194e1fdc51d8a5306e214fa025c0532a5a012a029c04b018e2d8c02580c700162b342c3805306761fac51085c102f9014e069804b00b2014c2c3805f115e0202069c04b00b2031c02981b91089031e2c3804b00162b3406980c70096034c02c87f10bb6373c07c40d380b2014c2c3804b00162b3456383f300be17644db8b810842527a063c7b50b8203b4063405980a6056c02c83f7153e041c0698a8e820f012c0058acd17861a5407640d380b20fdc025800b159a161c3f88a21140a0afc069879080b3012c005812b03d21b9c36f83f7153e2b342868a3b00b2279c2ed83371ffe294c1c48ca7137a26dc4e1893d170220fc2d8858b1f7e016c03490f9020e05544fe8317044501661728a9f00a6012c0058acd0156019c502831d00b20cc460080790b1624e44a18c231102456405b801314c107a6029815b87e6012a095c05300961a041a6804b16f6551417283f7153e014c0058acd0256294a083c649170223ac5e982730bde22140724059953e014c025800b159a016409589d91496192465c8107127104ae65389bd136e24f46128b810b6232e44ef89db2032443c8ac8fbf077a368a02cca9f0096002c56685870fe20d247ec867513920ed49f2914b13bd014e2c380c70096175c0058059095a108c2c3805324fa2b1c5668e290dca17a4076815b28be1fcc6b187250256))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c32d40758b9a020c08540398cb606ec2bb83650aea0984015825900723c0c03a8d8501361dca03ac57300720f6c2ba8acd03760984a5f811702222a7c2bb836501b62d5411d84c50a5201d455485f3120a27249ee403983760d942ba857704c200ac12c8149002e00e4280823b07f230cc49f8194837715d432d822d23f606ec12b923926e2356ca5f8b4309b602f43cf41bb8aea196c8fd809d045a2a7c3928b1b159606ec1ed839725d610645668b190a0e1dd499286a91aa62ab20ddc65b23f62c6c39283710ae608b40068575075a31bc0dd820916861e4c11d8c33032b06543b942099596152c12e8acc8377196c2ba822d001a005c00583f90a0200e46c28678813b08b4769874c80eb1734352403f981a2b2a01ccb172235005e01c8575007e005c19a8039186e196a00bc03f0072005c49f84d6802f005c03a803f0412002c31681bb07d63db45ff81170c7a494c17f401780ea00fc00b83eb0412002c01c80fd0c5a02740dd8bff0452045c00441bb82460eaa04ece17045a2d9203ac03f07d6082427d81bb013a385ca45811518de01d20ddc0390cb600fc00b83eb03760bfc73b8e2324f604541148008837700fc00b83eb007203249278337037615cc05141bba6a2053c98a40c9833608fc711409d8cb600e201fc0390cb600fc56588d7017a001c01c80fd043e06ec817857301920dac198822d043602746094331959602f400380af06610dae19a8ad302990cc605e8acd07ee4dda0ddc21f007206ec2b983351e2e05320ddc21f007200fc56580fd11ae06ec5298ab9066228120ddd5111e4e06ec014903086632b2c05e8ac7015e3f9456242f7a7ba4dda10fc03f1596235c05e8007153e2b3401c819b039a40bc10f82f727ba0dac4e48b1b120a350c8fd42f7959602f456680af113e4dda10fc03f00722b2c07e92e2807f00fc1988c0125ba0f5401c865b0336388c1b79363072e002201fc03f159a00e47a88a53155a3c5c8a789e681e74f7432d409d87ce1e7a01fc09d00722e4c01f409d80722e4c529403989f229f401c88d700be2a7c26b821f159900e602f809d0fe2001c46b80f3007216141f482f7112e101c40e8a9a880f1fc4003840688930bf440942f78fe2001c46b80bd09e6017c54f82f7075a0fac5668aa908922dc403c846922850bde05e87f1000e235c247846905ed123e279805f03a600ec115823505f211a619b83de87d3017c04e858500721fc400384f30eea0f9c0e983e908d20bdc19b85e10fcd11a63f88007017a13cc02f88d7075a0fac5668aa9102a0fde4e6899115462b1a1f4c4f300be02742c283e703a600e40798897003611a41f48de9007a14bc25e844518ee0ad21f3c3e707ed11a617f805f07ee13cc01c88970036027405e916d29160da497280570b6e11a4291867888932a4c5458a8d14ea3e0c53042f59cc62c3201cc4f300be02743f880070b0a00e48a18337056a0bd4203c3ad07d6140c56642f585fe447c0e98aff0456465a01cc05f013a161405e80f309e61bdc3f8800700ae1124222840705ea0cdc3f2930f255212ec15a80390ae1101e02f809d0b0a015c07980bd09e60fa442b92a885eb13cc02f840705ee08ac0e941e5a8f22ab2079c7f1000e017c0f2409d85ea100426b88d70fe2001c17a809d017a03cc1ef42f591ae02f4279805f153e0bd405784d7159a087c86642f587ae17143f88007017a13cc02f82f5017a11ec573822d24724fb43a683f709f61e7a17ac759163606ec573857d045a544470b93ed1eda0bd424785b90cf608ea279c05f09f21fc400380b509f60ad4279450385fa3a2227dc2b509ad13e60698aca89e729f45668a9f11ae087e0258acb017a02bc0038aad14a62b1c562863920fa279c27686bb24be027410f880e89db012c0038aad20fa279c56580bd158e2ae45fb8fe51c52281226bc0bd00a912fe18d90d089671deca334387870e0b72040c1a9217e02a416d810d17c5011690d87f2806b0114040400197be0b1c000803489631b0462c437782c62f847a983770d1d0bce3c482f3103912b6162882c894f45fc35f44a5857e2662250c39907b6207c40e91211f0a1ee4715449d87320f6c83d881d16624482242c39907b6497440191811bcd11f63a88b7517422d1c23987d681af035c9a1447b95ce08b46ad40fd8c4a03f222dce172916052c21ec115001110e618d806917490b8e6bc80690d860b8a1c4d51518b10a8e01585cf00e211ea056c9a5160a334415f89b1107e269c4668971081e0b7415180ad0082059c1c5889283fb1f744d8883f134a2c144d388e5075e0b1c1bc8dcd1d560d5c0de81fc846b08d411fc87906dd07761c4823f057e077221bc7b70f721d846028ba10c4212ca210ce5f2065107615c856482fb0afc86740778ad61b843e4400f8456089403b803d09b2409c007416f8a0e13ea06ac5d3040e02540b7801901aa15dc2b9850282df174c377817c812b05bc04a42d58d8e0b543fa43b987722bc220ad11d10b1101e1b3836f073a18f21fbc2850512317c1b3887905fd0fbe1d28054848f1ec43d6824709ea2c42152c3eb0f1e448441a814b05490fb64d28c23135a264447091e91bc63fc21f2c7df134a2f4c2308b1280db0ce403680ce86ff012c565436b8e421c7433c85351fdd0d7e4d7896502063e6c60f434f97ca) (q (ReplayFast.packedGroup 6 0x6e01c8ac7002e28ec160801b261a00e404780ff123e294c2a58a8f14d2279c60d807f06e6154418c816312c2258c4b48acd0ab204f4467891b132220fc06c883926de2ae41d68d3d01820b6a03fc0171476023c5298a8f13ce50ec924401b9e2e006c529407581fe00fa00dc08f151e166403a801b140901d601c808f002e28ec5668fb31e72086200dc01b007201fc06189e7158e023c00b8a3b06e63d4c43088fc807302f4565809b00722b3403a80a70ae603fc00b8a3b0a963fac6fa40a781fe2b3456585910b7a152c00b8ffb147501d607f8039007f005c1194039813602f4565808f002e28ec98280390b7a175401f91c9014e288201fc08f00ea294a01cc0bd1596026c9828017285e108c3f386ed007e033401c93b90ff621844de40cd811e294c78b8074816f40f453640b581fe152a053ca530996279a049c0170dca0a7a047c0ff155901fe07f8aad00eb03fc00b8a3b0a96281453489e702c601d456380bd211e2b2a03ac7a31e92036455c4047807e007c563804700ea03fc5028aad14a6005c51d8373062e3d4c38c859b13cd01d607f803f158e2ab400b8a3b11fa23ec47f88cf1322071405786f91fb210045654047807e2b1c5028a53002e28eca118047159a017606c8bd5002e4d1a023ca0514a6288400b8a3b007e2b1c07f8aad20be23e42b98b8100be30b201fc0bd00e900e6005801718661e242b980cc802f024c547803f140a02d409480a70126023c0238acb0a96012c00b803914420d241828ac514fa4c143c28a6913ce004c04180d300622b34075887b184a02dc2d5908700ba121c46d8305057e48ac03f81e903822bd2075c9cb109633c2069c083153e44244a3894d120a220446f85ef0bda02dc73381e9026604142678eb8816b023c55640a7811e2b1c556808f008e2b2c01c80930252029c566854b26ee27245dd8111139e25940758d331c6a1e3453540478252023c00b8a21057e024c01c80bd213e230c41580af153e2b3455483ad102e272c4e7893d11b630944b28a8f1cce279c0878aad0f0a29f466e8352807f011c529808f007e02d453e925d06fd00fe04780470126034c0988a531c1e029c5668575007d04c606985d5011e011c529833b24ba07cc71540d3808e51cc529408f800e023c02580d314fa0cec74340d381a615d4003801700722884502813126fa4ee44798ab88263002c566809301a62df40988039002e288436f87708263001c025808f0f0a29f2094c04714a504460258039022229fa053c09300720f6c89140478072029c0258acb017a02bc00380470d76024c562854b09d9029e0538a7c823b3d6c10b40a7808e00e456280a7015e2b1c08e8fe51409047608e804700722b140538ac70e4e1f1455680930a962b1c01c80af151e005c5348ceb131e309448f8278823b0ff407fc08f000d029e1fe80bd1596023c01c8ac5008e02f4565872f002e288455680a7159a482c81a40a7817a2b2c0498a8f008e1aec00b803104de1f62023c3fd0126005c0238acd0062002c0538ab9151e2ab406c84230baa1f62061c5d10dca2062053c047159a0ff453e8ab9009608dc06c4047802e288405380070126427c4058aa9153e0d2402340a7802e28841dd83fd014e272c4e888cf107e0c0c0ee40a78096005c0498039297629f4a4f8ab90956152a049c5730126026e05e84f8812715cc06980a70136024c00b80c306820d72061caad014e02cc02f8a9f0126029c01c937d002e2884566863919c2294a053c093007201d43f8909f0732001c2b9876e813715cc53e803901264df400b8a2100962b2c00380bd015e026c55d8acf057e030c4cc88bb13d226345cc85c928423bf4689903c8137012c5658007007202f40578093155a2ae4563875d128229a2049c573002e03fc04980ff014e026c2b9805f153e00e4057814500962b2c461882b155a2b341d6863905fa205a088cd63150103fe2b980d2814f15cc05380d381a6001a053c0a7013615cc00b83df012702f40fa8acb012629f2053c573014e0cac27c40a79d02026c00b8340813715cc04d85c92a96002c211839b07e5026e03a85731c6e294c05e805f153e005c5108349155a02cc566863901fd01d62b984f8807f00e4565854b015e203c4e48bbb153e00fc5488d63152500fe00b8075144100e601f8039000d00fe01f8acb0073012c01c8a7c807f00e408880a7007e38ac04d805f159a005c510834914a603fe0238a9e814f029c49b80ff103d026e319811d01362b3208ec03900be3d42088c111007e38ac05e8039002e288408581110072017c54f801714420d245668047007e38ac5294047857e0c0c614871719c234c44e589c90326233c48285ef0bda011c098843f105a221c082838701c9044601c805f0c662aa404dc81b126e207a01fc039056a02d43a880bd007e2c6c3ac8aff023a005c08b805f05ea2b9c1b68715013648b440d86331442042e53e8a8f0166027683689e68137017c00b8ac714422b3404d94bf0f31026e5668aa9075a0fe4844833d089100fe01f8b1b15fe47ec08b82b4807f00e402f822d0e9a200201cc93f013a15cc2a58575153e00e432d948b1c2e036c1b8845b01361dd440f8acd101e27245dd8905007e04a42f9409d8072196ca4585751c2e0454004813f013a116c2e686a680eb01d479d409b8072) (ReplayFast.packedGroup 6 0x6a023c00715921f7c4d38047197e2952023cbbb05e100e656580390a4500fe0038ac88073001c01883eb0192493c18080790c66053c5ee80a3065e00e454a8a59194e25244de40398fbe269461185a7197e292a00dc367087a0dba00bc1ed03f2493a008c71d001e1c6a005c639092e34cc4b0893d0395001e84f803914fa002c566801100363c0c2d98a2101ae4df400385730f0a1a0400b8a3b0a962a3c4d489e68037001c2b9868100162b3400d885f0021006e2b98a8f0ae6001c340854b00221e1400b8a3b04f2535c4a3400b800e2a7c00b8a3b00362884005801b144215cc00880bd1e061e143b8401b8022006c00380bd1e0602bc54f8639002e28ec01f8bc326fa2dba01fc00710161a0401f401b8ae6202c0038681002e28ec56593fb153e001c00d801714762a3c5638fd912be343a005c2af1595001e00380390289001e556800b159a001c01c8a9f0022005c51d8fd9128e2a3c3248a7d0f0a2e4c13c40398096001c556804b159602f456380470036154401c801100ba017caa1905d0c66161c008804b28e6001c00d84970bc202ac19d87e9002e28ec1608075151e02242d3807f00f228847ed81f10b1d022600d8947171a40e203fca8f00362a7c00883fd002e28ec55c90870b4e3e5c68986b3010e24e45c6882f11d6257c44a90431df501d6269801a80bf00e400d801100962b2c00b85b326fa3744269405d808e00440258acb017a006c24b86f71d9e2112023c01b0aa2012c56580390022001c2c38bc3202e16cc510804702a201d41298511075a01744938011067a005c6e88a210036125c00f8a3b151e017c2c585891f7e016c228807f12ba1a1c0aa80cf00f235ac2d3407f960a308c5028eaf1f2e179202fc01b002e28ec49c8b05184628141758eaf210e3e5c04385e480bb2a8451040478022006c24b80a080732a7c008804b000e005c51d803910fa2ae201ccacd0c72006c0258acb017a344c5c6895f0ebd006e5348047003628840088fff0b8a084200dc01b008e00e402e805f0de20044005858100fe01d453e8089013a277a044d06d02862a3203fc01b13fa188c4e9906d13f500e60088e370b8a1fac00d804700ba017c375801120ba1bc400b8a3b058e00c454f83010071017e23f8bb500ea00443f4833b14fa027454689df028627f202ec011008e002c018801b1d421b9415d8b7b14420174565809300be01d6005854a80bf00443f4830116f6005c6e88a7d178600c454f8a3b00be277c4fe8a9100ce32e445a8db5127206840d2837d11d617b464a85ee80bf00445bd8a21013a29f202ec0171476012c2a58a7513ba3e1c68c4047803601748e38017147613e43f8804680bb006c510805d159a004402f8a9f0b0229f45478d1713cd0176008805d0b8a005c51d84f90b0251cc45480b080bb17147ff80108037006c7d74047800e02c201cc0af002e28ec5638ab913ce281456281a91ae225bc4bc897b175647145a98d4105be332c26884cd042a09fa00dc011002e28ec00d803914ca002c0038b930f0a17345668a210fd6276c6e883c506023f648ea40398072002c556403980224c142e887eb002e45a200dc011003629a42e88ffe8037006c3c2801080372884340859f0022005c51d803914d21744023909f1e061fac180805d075a0f1400d405d953e288400b8a3b058e07fc4f340479442005c51d8acb008e00c454f8d5d137a309488489e6808f005c51d8acd13ce020c3b486cc8073004419d876713b6020c340801714760c1c01c9109153e00c43668acc80730c1c2cf8011002e28ec4a3894d1fb2237c5658e6728ba3c0c1d6801b84a62b32008ca53008e2a3c00d8a21002e28ec01c88db075e399c00889e68073005c00d80ff11fa039c008c011159a017448f807e8023006c510801714760ebc02380ff22ae011c07f854b008e00e40448a930036288418180171ba2236c8658a3b1b6201e403a8373119e36840d181ab075e0b7401a805b1236023c02e80ff136602ec4e88b61067e20fc43184a9198e44dc8428ea502aa38a443780cf14c2115c00884a2811301d400d8a210606005c51d8373119e36840d188db1ba2432c047805d03b6022203ac075003628840478303002e28ec1b983af00ba076c0238dd101fe2a34850809a80eb006c5108017147602cc4d98075139502ce02380b480eb006c5108303002e374446d90cb037a233c0598a3b06e60ebc02e804701fe26cc05d89d100ea20fc8ad40b3803628840478303002e28ec1b983af00ba076c6e88599013731144e48d3111ca0d5c0c78089988a274441f830306e644dc4e58c250d9a021c044848880eb1b9c00b8a3b067e08040cf8da080bb01d401c80171476006c5638a5328460174502407f808e006c510803901fe152c08540478ae601fc01c808f01fe017c53e804707be2a7c2e4954b0166105a03fc0170036374451080391476250452983af06060aec5638ab903aa281200dc0ff002e28ec00d809b0b8a49f4058809b00fe161c02f804b1596006c01c80ff002e0aec81684c8814f206c8348bdc80ff01fc53e409b94d2006c24b83d680ff15cc00dc01b011e00e403f8ac701fe005c51d8a530a9602cc56680b11b8638a4650407f94a6006c00b8a3b0136277c53a831900fd026e00d808f0b3229f445f808e80ff0b044ef83f11495))) (q (ReplayFast.packedGroup 6 0x774566434f8c6a18e454c434d8fc60d1e4d28b811e9e515a1a2ca37055635ca1a0c7e3134a2e0419d8336867f173c198859c867b0fd451f433b8c924a4a19bca9114322a4c1dd90c0866b2ecc8a58a8a866311148ca432b82f6173c29b431b8276480a18cc37125ca103420784eb02bb05748cd4315a06a0c3631c8bec861300d403543078c762bc2182c3b7077107765d99034829f03c40a78e9503b9053e0a7871a85130a245e641c59ab608949f494bf038a52c2181c22b0f2a1c7217ec17b02a252fc17e8395074d0bf617d814b25d60ad4017415182a20bee8e1814885eb1dfc2ab42f3a3ee39242ab880e85e347dc724880f0efa40fa141c2830be10bae5c08bd329110b6640787cd0d0904ae15c812b18090b562a3877d1316168215dc97117760b5215ac0f1055f47ec0a442a98ed605d41cb842c82570e8409542a594420c2401f429f934a2e0431c834e85132e841d08399180a431c2b483fb264e4e94210428587421232141c3c70dde0ae42af42818c7e34ca13fc04b0642277a13cc03b0da9089e3748bb715cd044e57382272852044c04c86010135058e0b1818f005d09de2b185351f3a52e2137c163031e19fc73487d3297e5312130c563034a1aa2066c6b5019909762b58d6884b31b8c15c8173180e37da101c3ad1799033635b8b0a803b03e437182b9096e007436782890405029e63383e1014e03349a0406d88da12340ba806c84af1b8c36787cb05160a141b34237a5c6200c0de92e4823b09b408e4197839608da02bc1970362026c02b4253857e28ec0148074849b1cb43958848847f126c152914c84770f541b392dd24d210ac71186a0846f06f40174235900620040de8ba0833b4c040ce41b99c4e2a020a6c9e32292277a02bc14d00ae0bea045c5150916245443a808b1fee17ba069c1b901a61dac6bb422395ce11ec5a18e16843f1b5436d86e9125d086e043882884333214816849d08f9085e3ff8dd08423269c1a6873523b508261908a3b1fb227ba103c7ad09ea1ec2100c63506a507fe324889a8017161c00541fd85863c3a062c0c5231907e631f868c827f0f5409f4011a4720042075c7a101d507ce2f4862e83e317a431440098bd2002207dc5e901f507b62f4858483d717a427341dda6f62a7a0eac60f153d072e30b8a9e838b17fc54f40f181e22a7a07ac0f5153d070e3088a9e837b185454f41bb8cba2a7a0d2c659153d065632b8a9e831f183454f417d8c162a7a0b1c609153d05462718a9e829f139454f414b89be2a7a0a4cb21153d02960528db482870c240be41418796070a062c0c5218504fe197824c827b0f8418641398636111a098c32f04ed04a630f8712824f375496141118dc62d6a085c381007d03fe1ee88b281d746dc25040e7a36e0fba06cc5d3040d034e2e98138819b0a2416c40c98dd24b42061c5cb134503062e78f78805b00b415440bda8a200fa007c00f005102ee3038a9e80bb017418d8a5a816b026434c4007800e1eca059c0070bcd02be003904e8147001c4bb40a1800e4e2204ec00725dd026e00383468127001c52c408f800e178a044c00715a101fe003834480eb001c513405f800e2b5a02ec00715b9012e0038a94808f001c4f6403b800e1bea01cc0070de900de0018a7c806300c40078007159232fc565400f800e00c40078ac880631e243a59207100600dc0188ba0806f481c179878902460e8c12892b6806313fc38d400f801e2ab452987a100622a7c261878900622a7c3ed89a7062a2b2a007c7890a4a13bc2b7800f00ca001c3358ac9159628845298a3b061e07f2007c06509de294c0038789084e13bc2929391151e28ec51082c71592003c55c8acb06f20c3c01b803d024e2b946b089a7134a53dc3a28743160a308c4cc86b10d66148201bc0070a4a2b24510830f14762b2c1bc800715922b2c8999370801f1e240188749006e1c6c01c84b7001e50b42998f1b12d5003e00782230073003c3c48749006e4d4c2b1871b006215a4225400f8076011c17987890e9248e401f80390e3613140188a9f0f46003c1f58ae30cb61f7c4d389050bda05040018ec6801f00ec01b87890e9248e438d800f0096415c36d86e31709012e3c487490e3600c478d85332639011e01b87890e9248e438d800f00620f6c25b942d170a12d201dc7890e921c6c0188037008e462c36d8f1b00762d02023c789006e00ec1418822807700e43c487490e3600dc018853310763c6c2fb40398e921e2434540378e9212e2014c029006e00ec1f58031229a4b0c1428234805300a48a68523029e454c2bc4029800e0fac17c830100362b2478e87dc80370fac01c82ff0036388c7b6828103a600e41f582ff0036388c7b68281046200b4014804b05f20c045658c75008d012e1f582ff03a647845ad401b87d600e417f801b03360a041b1869c8037006c1f5837100720be41808acb000e3414564401b87d60dbc01c8acb0096006c02e8bdd103d017601c8e7715cd006e03283eb05fe006c0e9828910764c5200dc3eb06de00c400d814b103d012e08a876b00ca036c1b883eb05f20bfc8f081cd03d61b742268ae70cb600c454f87f7137a26dc49e88eb0b123b1c2f7403987d600c401c823f06cd00e601883eb0072012c142914c80971a7411880290c7900e61f580310096089c01c404ba6c6) (q (ReplayFast.packedGroup 6 0x28843ef8187134e26945568c23229218d44828497010e3b442f640c5807e15cc01294510fbe26946118faf006a03bc647865b018a452403c80df01bb2ae406e8a2081bf03bc1f582ff0336388c1b7839d0452002206ec2bf1ee62b12062d4510fbe26c441f89a5184626b44c889a712e20d24077880b149e2aac5588aaf0a7a376c0628f7307da12cc4f182bf22ca28741e981cd06322082056c03f004a00d464780ef28a23ebc5568635015903165578ddb1ee60afc50e8333186d02be7db8998815b2b1c3e88a68813b0584625409384ea20346118b81120a391418d8bd310b2244c8e0843b0bd9015e0128aac806b009401a8acd007e40d42b98056806b00fc32d94510fbe26945c080fd0a8a00d2039c14f01ea397202bd45101b9009630d802500e606cc86180e71eee20041a583a50ae63784017876d023e046c624865b001a37844c085cf0b2a015c36c8e99013a0672039c57300e6024c3ad918c808f011c3ef409380e646dc7dd9035015a024c566804b147602bc1608204815b40d4a288acd0fbe26945c08073236e3eeca2b864914663edca834073807e40d47d78073159a1924630945680e72b347d7865b206a19240398c6127b901ce3248072808f26945c0804728ae20348764075959a3184a3894ba80e74fcca288bec808f464c4088a4b076a28ca01ad0350cb63ebc566864905ed009630d90c3100215cc0128c050236149c30d8801218615cc0128da711d2011c01a803e808f186c19f8800806b15cc01291b71ca90096012861b10023ddc86180ef006a172c32d80c50b3a003423a847120464354017876d03d6046c3538667162e3cda01ac03f0c36009440090c3054a00d457f8b1b0eae046c3ee8981134a173c7194035804a186c40080350b9e011c4ab876515ed011e32d85cf0c3620047bb80ef0eda1c3c6f9850702521a8c0b8866522a600245a18b48806b009430d88010e4a430c1b880ef054a1f7c4d389a5119a23944be8b05008e4b8c6e88a3b067a0b745108e6f2a3a0ba401a835901be3dac0c880e107061de42a18ff0808f009486183710c3620047bb876d0e1e37cc2838f9514422ebc0cf865b0c96061474c8826804b186c01285cf008e01cc2b586ad02ee2e2a039c573007e2b34152807300e24ff40564071854a40d432d8faf0c922e7c9ee4047807e011c012861b11d2173c30d80710b3a0cc44004071a36e3744152805b00e230141a183b2808f011c01f405981c62ca2023c573159a186c023805900ea4ff415280ada06a4ae47d740758ea240ac972865b25d211dc0d8827880b3011c01280ab054a1a042c387dd134a26c4582883f00b2297451582bf00ea4ff45228cd106e6331c8098109049e219c18440758b9e186c151903115fe0dc4809805b0b3a196c84891c280b30a943ee89a5160a2e044d38047004a02ac02c93fd1376204481a914b0c9e28640008a3280b3016481a4073854a40d45cf8336808f0a943ee89a517022b3419b9034804b186c01285cb008e15ac7ca86ad02362012023c03f0ae600942e582a5008e01cc23a8751044101ce5668a41134a40d44d8883f160a2e044d388cd12e2011c152861b0d0201649fe833d1b5a502c0ae914b1496286451981390f4e0dcc66580ac80b33ebc32d864927b9011e01285cb0c3640d419d847523be196c7d7859d00e601440158eb3134a2e045828075066e46cc6394025804a3eec8db857300b2024c023903480b34ff46e882a50fbe269c4d288cd17022c14315881317be40d48a5815d0c9e292c50c8a911466050ca8992411ed60dcc42c807b0521009601f857306ba40d4152861b0fbe269c4d288cd160a308c012902b06e2016452e89f114e62b6c5158a990c56347c04182bf04260bb46938305032220a202cc3710ea20a943ef89a51702269c47280591ba24ff4a05914b0eea4bf45194059854a1f7c4d8883f134a2e0402c4025854a1f7c4d7887f134a308c58289a7119a25c481a86810202009452e8ac313e22b6c5158a9906d618ac09c91650426020c1db92e510aa335c2758848804b0dc415287df136220fc4d28b05170201649fe8dad067a452c0ab8a4b14320094011873b015901661b892e509d6055c02c8a9c82af05748a5820f17be055c5254101854a1f7c4d28b051702269c466897106ba1bf481a861b2062201c080872506f20db41bb93fc86f30a943ef89a518462c144d68991134e23344b88a5d158627c45398adb14562a64315813922ca084c1db90d90f0e15347f8437782020db41d68e170cb50db6349815d2296083c7e288111496286432782f50272544c03d838a86bb40d42b982a50fbe26945c0835c867729044d28b81054a0cec1a0cac315aa28ac042c6af01090cee1a0833b149501d69fe8b81160a0dac19e90c100e9047608e8b5280eb27a45118ad501063044a89404780ea2b340238a3b1252012a14acadb076a28fa10ad4391599055e2068157081d05764ef914b13e1055e0ab815c84271f8c4d28c2301a229cc54c84870c8e168a107cadb22962a4a06fc2c706ae0d64a8e8215041e084c07080df0b4a0a5442486b510aa1de4385436b94ba27c45158a450cd22a621b3c0db18310d965298ac7155a28ec502837713cd0d8e8c9880f0c722a2a06ec7df134a2e04a2b8335287e03721aecacd066f0cec19b8a4a86a7) (ReplayFast.packedGroup 6 0x1d63f089a5170216c43f089a5059a2e045ef88110d5e1e0c7608859059e20b422c8d7880af1dd403b8a68808f378441b403582fa481a015ca7f0d5e29ea012d1b70011008e2688af4801300fc00493a3001200ac011802500ea1d4411340098056008c01280570ea2022433c800926e211ec3cf4009808e00d408c92e5073a11cc05c80092915015e02b8eb700ae00ac0128243092e1a0456693f3158e294c0518a0480af00ac02b80210622514402fca7d1a4a279a02bcacd14a64fcc5c38a20805702f401f802b1599011e3a886e91bfe056a015c02b008e00ac01180e30ea2009402f837101be1f744d389a5119a23945c0945702020424516829b1b421ba402b41098da21f72080c80d04fa28ea015c02301c6009424b8681006a02243ba81090fba26945c091931022292c1d681011cae1ba4246802b02b504263a78a9281c7038ca7587de8203028c4fe40e3a222008a044c7511e961c746f2821f035e40aa011c03f14a602240118325064e040407189e6820319b4044c08914a5038e1888a0481132b34011824300422b1c340808915721f7406889a51702106c2d8885915e229f417287dd134e228c46680e302023f3450283c106221b04a0f89e681132ae401087dd134a2e04a4f94910fba269c06889a51702106c2d8885915e226c441f8b05119a29f44068a21057e3c2c0718f8919a249040448fcd00f60a32011c023159902fe10380be8047008c01f4101862e06a44d389ad1e1622b40e490a68047294c0118ab8816f13dc2c4402381be02dc56387db134e26b44d2899100462a3a071cb8d12e22664035845929da1b22011c025092e1a045c0917d171a2f4c20d885510b224cc07180231af2154c22c87ab0d7a01ac4cc40b7958e037c55c87db134a2e043bf877d151e02f43ed8429016e269c42a8be3119a0b8a07ec27d1ae503164d389ad134a25c44be8f0b13222e043cb805a816f1f6c4d38971119a04e44d28b81171a10a417a858b00d201841c5408997022c145ef841b0b6210549204025807e2b3452980c5076a28ec07e8025016e1d4406283ad158e00d4084808907760ef41df86810042285c50a87db134a2e04407864d109e2bc442a88950fb626c441f89ad132207ec15284391092466c1238385020104263ba8ea715cd03f601280b7018a0ed456387db134e26b44d289b1120a26445c08c23107e28ec01083bd077e0eb4340803501fa464c4078a6114ea19340fd8e57109e2bc46f2889520560dc4a2884392336091c080c413071a33ea07ec0350dfa1dd43be82f51e96248c6f2902b25ca13ac8038a8e81e703c401740e397c60b5a06fc02114f903160128021016e2fe43a887750e361c749d0901103322b9c3a887750e3a1c6c9d0901103321f6c4d28b8121da052205fd0b50f6102de55c80211759022623d8ae702261e7c91c40358ea2017c17d814b25c90096012803501122b549ff8c50815b3f347604035806a2b3202fc17d100d00d601f8025006a294c3ed89a517020854860403594ae0a5456d8c5100bd009601f80250d020084563803515aa29545358a7f0fb626944d88b81107e090c0fd85b10836514421c80d1109e21648cd8b13112a0e142098167283e092c228806a806b2b345638025004229f4534824314a61f6c4d28b811a1219343bb89ad1322411c01a40a38fba0a840688bed135a269432789911702081c77f841b160100968888024806b3424860813b0eee028a012c349004200fca288025015a00d43578a6b231229fa056c03f0fb6514401289a5170226b44c88a511576299c5468abd14f613f4823842917a6028e20d843908122c4a01ac7db134a2e044d68991134e25f44b88035016e06e422f80a2806b1b1c0d581a3006a016c5358cb714fd016e68490c10eee47a409d811c806b2d145404025837e0952010c03f14a600d40129451017e00845bb91df08ea1f7c4d389af136223344b2883f14760b041b982dd00b61fe42e98364804300840129451155a03142b987a3151e02b453440c58ae600940108aad28a200d406288e90eb6164c2cb8220818b29b40568a92817f124401a40ad81de18d43e88ac68043294c0109035159a0094a28834c80af067c3184021806a00843ad8d7700ad026e5cf836280af015c81a8025006a514401085730eb6026c3ef89a517020d3c0798acc81371f7c4d78965134a308c5c089a7119a0d3c5668ac514d22a3c90c83630f023da404e9087225e2c4c42c838500d60b6c0cf92e880d70b0c2564021804a514401a86bb0b0e2b34237849101360ed41608373004202b41a989cb139227444678be511ca20fc66282dd224e33e469183570952062c0d68043113a21ac03540ad973e0d1204dca37147a28fc3bb8314806b00d401f404181c24afa01cc3b10e1100d655c8a53004a514401c803501de161c05686fd00621f744d389ad134a26bc46688e51322308c4b28aad017e0b041b98ef512b212fc16e86b3158e026c02091491f5d02fe01c8a3a815b4df41aa87dc81371ac4858883110ca22e41ad85a5017e3dc201cc03f018a02b432d8573006a009406f822d001a323c1f58b2f1eda522c58b879325ca2c6c0a3849508e2470c17f82f924fe073404d80391e0d037e01a80251f5e51443ef89a5184603bc06f8e511559037e32d8025006a02b47d7945101de)))) (q (q (ReplayFast.packedGroup 6 0x3f5400b800d0d76202c02b86fd2022067c16d8385158e1f7c4d789650866269c5c68589174a018465c89a518462c144d689911442047408c80bb21162c4202bc7df134e2e9403089af12ca26946118b0500832b1402b8a20802f0024a2880390fbe26c441f89af12ca269c5c6800d01de202c15f82c10586037c7ea8ba5197210441688589089a010451080170866022c1318299081a0eb456289e700ee404404c92cb11163ea200bc009001a03bc0108a3f159e27ac1f5875120220c0c36a80171116210c17f809903d90106004803901de51443ef89a7135a26444d7896501be2e941688411171a3f5416182c1057e26c441f880b011218dc563808b05321dec341403994a62ab400480e105ca0e9406f800901de00348888a3b058245541b894510fbe092c4d389a5171a2334472899918463f5416d82dd008206340308039075a394c40f8633158a1ad454788291e22169a070caad01be00348aa837122223744a2887df0496269c5c688cd13323f5416e8061001a00248aa837122223744a2887df134e233416d818d01de28ec51083af0071032e31d812d0d1102ee4378af1011a07a2045c8b707a64a9a02bc2bf08222e3465c8f6b05922664414882d040221bc443808d235a357c0458074807323941ac80e106ae23343ef89b1107e103c206816704ca224445888251ed6015a006c03f14a62ae406f803928a21f7c4d380cb001203bc006800900620d8466e823f196500363ef89a7171a3f544d78965119a25c408a8ba508223e7c2c48b07198a02ec00684bf022500365c6858908b23b2c7ea890500d6003444389250c6e04ba05dcb8d1faa02ea08acab10272044e3ef89a7171a3f544b881131e163b0416290710711032e0048021019600c4a288ab914fa0454529411d8866162431a8e511a1e466481b890e8233392c3c341158fbe269c46689711e16044c4cc82bf144a04e424941138faa1f7c4d388cd171a3b2c25f8f0b0d622c2c25882de81cf08045554039807e51443f0800900720e94073951680730024a2880ef019600c43f089a7134a26c44728b05107e216c6e8899915722b1c35986b114a6288451d8373075e00e46e64109a4962662065d37d28a202763f089a52496265a045c637060d01de4d78965134a308c4d38905171a294c54784110b12162c31a8e51229234340659199057a022a02cc30f0fbe26c441f89af12ca269461189a7120a2f9453a82c90c6a3e5c7289149013a306434285ed010e14542688c93105220bc578830523c644941068889052621741ba80e4809312cc208885880730b1c01c90a300b20d62004c009007d00365c68fbf001900260048acc801b2e342c484591e163bac03a400980920024006807728a22ab43ef81058f461bf407e41018fb603f631c89a502064a6203bc03f14a62b34006804900ee50e406f800d009201dca2887df134e269446688e5170228ec1b980fd20b5038e1218f6e80ef1d2c039807702960bea03bd2e5055d012601f8acd0fb6002403b8347009101de03b8acc811324142f6807509a201ac44340778692012406f807701122b1203acb8d00e902265818639101e44bc52987810b62022457887df174a22144d3810509b901265628243159a01240718009155a294c54782e50d6a1adc3ea80df1ede51443ef883d2352269c4d288cd17022f4c214912f00fa22dc6d183852429038e566800901be0124a2887df136220fc4d28b051702269c46686b70faa2ab4a4f8a2114a6523490c8643219e12a489388b680932b3412180e305ca037c004945114a61f7c4d38b8d134a308c5c08f6f155a44bc4079219151e07943c08aeb187601246d18af10586019c21a40e3959a294c0048aad28a21f7c4d28b81293e191432180df01c6167c51087df136220fc4d28b051702269c4668b8d07760b2c4088783057e469425491271db611540c4921e81c7294c7b7949f13962f9433740bb92e21e5c5c686af1e16266416290710b1a0b4c5ec40478d5e1ccc0234089901e204c2d8905b0f02100c1398689110a25844af893d00eb24142c581050bdd011e0d386c6801b00fc03a8009159a0084023875116ea2004a28812301761dd40448a4f061a003451683a32556096c2054089801201d402380bb0eea51443ee89a517022b34556830d1ae6022205dc75110022dd4091871d0e3609446f8404794a600840048acd28a22ab43ee89a7134a2e0453e8ac7008e2ae2051ccb905e21a2203ac03f0fb6294c4d28b8100ea2b349f98d7300ee2674044c00d147501de0048aac80eb1f6c5298009159a4fcc4d38ac7155a26945c080df1a7601d455d9451008d01d64d28b81134e486420d90db15e2248c55c897d12e233647f180f6808f25c44668139171a106c90c90db1e1600d67ea88b6801b4b8c11b81cb12ad002601f8acd14a6002400691b70dfa1e8c3ed89a513622e0441f80350b62011a02bc2c106e6077c6624047a87628ec96d881104d653fa006c00d159900960d486af0fc23dd44d382c3058a25c45c6879708f21b22006ca53001200343ad91b700421f6c4d389a5136223345c0883f14760ed46b9805728a20b0477a9127020d00365298025001a008453e8ac5017a2ae4a1d80751475003601287db001205f402389a51702515c3198149100220140068c05022a046c05d826109d1) (q (ReplayFast.packedGroup 6 0x521a02bc00b0002005c01a8057016202ac17287db134a26bc5c08c2312ca3c941e490db06223dbc54782810cf9015e01a800b000228ec028c2e500120ff41a4914500a234ec31c87db0efe1df47e289a5183e308c09b832280a300241cc83d51c2e0522010c32113d1002e2ae846b002e01dc3ee89a5170240bc9bb4001958e2ae400b800b0156015c1528dd10fba269c4d28b81160a2334000805b0042284450b8f8b1e4a0f2486d8f0b116e0dec0d58da08043016c00b800b0156015c1528dd10fba269c4b888cd135a22b45c687f1004202c494793bd13ea2ebc1e08ecb1faa3b0404482408043005c02b82a50fba002c0558dd1134e26945c08b050002016c01081db0fba269c4d28b051702239486d91f721ee2154578885911da2214451807d00b228c2010c9a5170218e45d989b300a21092000ca1d146e008487b83c515fa167c000405b854a005c3ee89a51702015c6e885730042005c2b982a50fba26945c081dd00b60f142ad941080b7005c2b982a50fba26945c0943d282100868f28a8b0c92008202bcac7157201ec1a482a50fba016c02b8a2280b7005c1a487dd134e25c44be89ad132226945c0805b011640d453e87dd134e26945c090db23ee392442a8af111da0162045c7dd134e25c44be89ad132226945c0899d00b72abc155853d0f2e2d4c67e818b00b502060288a7c80b323345c682bf1faa3b0402c8fcc80f70a9451087dd00e20d2401a8051127e29f2028c9a51702269c31c8050806b005c556400b958e2ae4510800b0626005c3ee89a518462c145c089a7006a2ab40408099288a36c416383c5188a0f2400082f500f63c22040c3130fba26945568b051702269c2cf80810c8a190c51d8f251b620b1c1e28afd00022bc403d80ac81030c4c38140519c920bcc4428074806b2b1c0058eb3134e25c40458035143e120451140358016005c75989a712e2022c6ed89af12ca26945828b81135a26444668b8d06920c4c0408a7d00a21914321809309fa2aec4f28a031022019c14e83cb204200d2049c9a7119a015c503816d13d1020600580171d66269c4b8808b1bb626945c088cd062607742b98081157642846844081a06a0f341e5863901a20c3468482f3057e21548de8a0701524274040408b80ee1f6c4d38b8d26362ae44f3808b0fb6269c466816d00162812045c07714f901f692c8db1058e0f14253400b854a1f7c4d28b81001601f49f9945280fb002c15287df134e01f455e8a25159e1abc252407d854a1f7c0058349158a015c55c4051854a342451189e9057e266c1258d35080a09140ac400b80a2005c15287df134a308c5828b81134e002c24b81db0116374403e8021015e060404c8f25288a0f2486d88591146244c04990a10ab620341778f0b038d024e15287df134a308c5c089a7171a024c50b89d5143233248cc91c0815f005c028808b048601f615287df134a2e0403e8639282101f615287df134e233403e8a7881171bf40288017069229f403882a50fbe26945c089a7119a01f431c810301fa01d4407888505e901f61528aab143a278c59d82bf1a6a12c4575400b802e0144005807d14fa090c3ed89a712e23d844d78965134a308c5c0818108820a04295407d802e01443ed89af12ca26946118b81135a26444d38b8d12e2076c152800b00e23744045818100fa0264a228f250042436c08187a510aa45ec3478a8d13be057c5f14099a87a4e6203ecdd1054a2c145c0807d01264284a1e91e91e4a496487b885913124472049cc23170226cc9cc407d80fa285a010caab156228740108a368117005c028800b048501f650f89d5098e2852038c07100120e6415a903080e300240e581bd15fe00bc11281c4801729f43ed89a7171a32e44f589e30016276a028d03500a22c0c2b9801706c60cd4406941080a301440389035002e0a943ef89a51702269c24b857306c60cd41558093015e0afc50c405180123c0c02840779e060022028c0170ae60a943ef8051134a2e046118441206a196c8178faf0b4e443c04d8187210e44bc03e91bc80a3005c15287df135e25944d28b051702269c4b88abd144a2b3c4f58a6d1562171c3cb814303ba0eb41e28a3f00a2070c7cd863915e210147b48b1080a300241cc88010e4a26d422680b300a20da200bc017001221c403b408988be35b42fa8061216101de5668ab9158e1f6c4d389a5170225f44b88ac50eee488c66c80f7218234245a98f73031609b411c83510a39016600483fd0fe201841e082dd048a0e4a02bc72701890106438800880731c943618d11101100863ef89a517023c9458290f7078a2bf46d8865505ea021c0564017990a0022006cb8d00ea3efc7754009807e294c00b8057001a00246b388e9024600c4a2886bb01de008401c868103e21f7c6f089a7134a26bc0fa8b051846259402c8f9f0081016653f8059142d015e00680091ace23a4091803101de00840d9836103e208fc6f04017802e294a024c8290175005e00b800928a200e43ef89a7119a00345c680ef01be162422680492022067c16d8371198a1d4402b82e500ee088c51d40498012514401c87df135e259407780df134e005c5638433174a01845c68fd5135a26445628f6b13321adc4168825049a012202bc00928a200e43ef89a7171a03bc06f8589089a26bc4b28411119a) (ReplayFast.packedGroup 6 0x16e005800907fa0d3c0588a3d146641543f0809b134a3f143c1878118460c6c60f4051807e002400b8bc1006201b42df8041959a002ca238021801600241fe80b1146628c482a8040801700240058c850012005c005875b0dc646c415c806918122e846b3400b80e2005c004800b00420a940288acd01d6374424c803e80a300242608603178213bc02d805080e3005c005802103662b3202acdd10931002e00b802100aa01c4004807501d63744005803e80eb00fc02a82a5002e00841a0807180622b3202ac02100aa005c00482b9065a2b34004849b07c238f409e405b80b60022020c6490fbe4ae40818b9f134e2694897807506be22141754021807e008406e8021007e0a94510804100aa005c37e87a3155a3dbc5c187df147603f4038406d8092005a010c03f0012005c02a806d00fa01dc04086810982012453e8a8f1476192404482c101da0082044ca7d0d024df416080210406043a040c01700ee01b4004832d007e202c15c805500922ae45568a7d151e3dbc8c481ff14d207943778c0900f22e848698c630d9e0eb40958bb3011e0b9a024c049001101de00b80090e9602043ba807704690206020874b00120ae43e785f1191241fa03ec009065a0e641ea8c6280ef00fc020825e80db00245e0801680b705ec14480f880ab002400b82b900ce016c3ad86e3221a46c402a806900fa01b2034c75b0a621414474405580121b8c886875b00aa12da02dc009002e2f0400b8067159a016c004801700d204ac01f8077001203b412f823480fb0c441414077802e019c566801700b601a403e86030dfa1e8c03b407d801204ac11a407782022ab2036c00905721bbc6048ba10be21b3c40481f7051639e2034c0170aba180a02dc009002e01a45e0805a80d300240bd812b0672170c1cf86b92065019e3d0800880b7016c00b804114fa002401f84c10d020084004832d169601860048399047500869be8999132e24644d3896f12721f840108061196a2792030c7a303b63b2c3cb8fd506422c444ed90a5093d016e00b80090982010401f937d054a1f844d38a7d171a26642fe841e80ab002415c84370d9e46c41458569174253148194051950e06fca0f89f0809308d43b18c05032e31c201ad4bf085d005e01f80018002005c01a804900aa01445634055801232141f0813d103a4d448868219007501460008009002e321401a905500921f7c4d78965134a308c58289a7171a035c9a186bb01de0ff40368aad14fa3f547df8cb91442130c0284049958e0024000905d0092319c05386710ce616dc09340498012000401a9055002e4d0c64280d70d7603bc1fe806d155a29f45d2806900ce01843ef89a7134a26bc5c68b0518462594024863300a22882024c0ef0866167c40f83ad0091014621985891a7240dc02a4035958e000400b80092686321401a806d01ae014415286bb01de1f7c4d389a5135e2e345828c2312ca2ab4261805a80db00246e883db042d016e342854f1a7210cc1fe8a7d19723f542c48fbf1442015634480cb207e05946af8891112621b4484830b011901465638009000241742cf8017190a00d415280d701de1f7c4d389a5135e01445828965103e206c83d83ad24da37442888aad00932e344cc8a7d197216247df88c71442032c1748193009101460048001002e321401a934317ba0f8c10b82ad04c618cc06b80ef135e25944d28b05134e24145c682a500120ff455684330d120554218842f06720dc41cc931b0142032c8218a7d195640fa00bc00100b6005c02a8a3b058201449be905515d5016e0048001002e319c1f0881d0a763c0c93a805982621572028c0090002005c01a81cf22ed00d60048c6707c2207429d803526a21e6c89080b5055a469c0bf852c806b002419683e118ce207429d902d106a0be200bc017006a010406e403580022ab415287dd134e26945828c23135e259401a937d021100d65c682a5001203bc1fe905d093a374453e8035151a039c4cc4035971a3b2c0528a2119723f54065803518962a3a01aced706f628ea00bc00100123c0c2428dd100174df41528aea80032b3458180170002002c03e93f301c6203a005cac700ee002c000801700120164058803500b60144036808900120e6409f805702ea24bc4ab88010db611cc0f8406da0aa022a028c2ab146e41548a2809a806b016402d8035001601449ca405b80ee005c02c80b1054a00d402d87de80b3005c040800b00021d4402c806d0fb626bc4b280350c723d8a036c00901921ba400c8bb70daa01b423694d480b300043a8800900160ce4152803500b203243748019176e1b54142848d00da11b40ba8091114200f43ef8d5b134a42641174059806a18e415280010ea201dc3ef89a51702203c3ba871b274240447aa819f00b1022e31c830d0fa2142a044d44b1e4228da040d3f304bd01f63a88235001101ee4d28639170244bc1af881280ef00d431c80771b05016e0408a2080b30a9492587df135e25944d28b81134e23345c6800100120ff416d82df06e2043481581970c7228840518a7c80030004563405780120f5487040019572015c0058001002e01640588311095d016602b80090002002c197801727e60164581880f102250f41d68f5c80b3015c9f980350016000400483d5228a438410587db134e26944be8b8116a6))) (q (q (ReplayFast.packedGroup 6 0x2443ef89a7177639344d78965134a2e047b78a69151e2b148978f691f4a0142048c09120690226556806d08ea1b8482b808b01621f7c51d89a51702269c5dd80730dc20ff4172807b011101ce7268ac514423e9481d80731091024631c87491766203c047d3dd075a1dd428c8011036e3a6c1cb8368811700343ef89a717764f5c045800c811b1b8c3a48538811701b415c86e3159a40d43ef800f15590226605856d0ed603c4a65408587aa0cb437182a90a7102064d38fd9147501f661e817b06564bac01780c126be049203bc3d502f60cac19781d0802730f415b8395002501d678291f510a901ce7248e0680e331d407f940c80db001401f4001800207ca035c00104110176000805c80530004014401b8002006a034c0010305019e0008f6680c300049ad405b800227ba02cc0011509015e00083a8800b001455c4043a292312c5f78c18801f18e40214005800200145658d59001e2b1a002c00d159a005c0028573155a3dbc54787df134e26945f28bbb170237bc87a8f31225e01466118b810d8a5272002c00500022b2c0288ac70fba32ec4d38a5325664454562405180022b2c007c0312772003c6218a52801f2e8c00083fd00624df45658fd91476003c04e4005801a01440028055801a294c4dc87dc80171f3c13d8569045607ba002c017206a00345668055000a005c37e87a30fba26940058a69006a3eba02ac00d158a53d43ee4005959a003400280519ab22b1a002c7dd134e2eec00b93d70fba26945c089ad115a0ff43d18587140a06a41389035000a353a024c73f1a9d011e32490870c92464c8a58f0b063644bc8ac82f50436307a021c9af12ca26945c089a717761fcc39282d88073308c5c080390636452a002c7450fba269c5dd8e4d0e862144464884d12162294588872f134a2c145c089ad115a23344b880050b8e2bc43269298800b06a413882a703c6072400281fd0d663a7c23186c8808305e40044039970200d47829192806b308c5c0914b23261b148878275193500ae289879a802f005c01f402580020b041294017802e29f2011c391177d005e00b8ab8804303c472d8072802f00343ed89a71e16005c3ea90c4802f1f6c4d38bbb1e62177c76082c520e2540459f400d80022b2a005c7bf05722f2c3928e5b0eea39740b585ae80130e5c01a400180120034642803f0002005c004800d10e2002a009c69f085d002e01f800b00260b941528021140602145034021957200348db801305ca0a946e8802114fe28f40d487e1134e2e344668f0b1dea3b2c75d831d05bd008617282a5004a29f2009c00b140a2ae400691b7001a0024009817b0016008453f8a2320aa0cbc1cf869114d6117c1e140218026002c82a800d0d5e00240bd87e1134e25c446681a9004a1b243638a1714620cbc160839f0071004e0058a050016415400691b700262aec53f8a3d13d206a416087e1167a34d2009c00b20aa004c4ee802513c9004e00691b7001641540098a3905821262009c00b20aa1e8c00984970fc2269c4b88047119a1abc0d480250d921b1c51887310582332c7b58e2e8027002c82a87e1134e25c402389ad115a2334357800907fa06a401280210d92297c665845d002500863f089a712e2011c4d688ad119a1abc00483fd0fe200940d486c914be1b1c1948e9f08ba114c13382a711de01ac462400180122f04000400d807e003400480d70002003402d80090eb6015c0288dd1054a002c9a18d6706e22e84275850914761b5437087e1134e23344cc8a051d760b7453e8107019a29aa006c00900022f040008049000201441528009001a03ac0188054801b003402c8051054a0d3c0108ac3153228ac54387e1057e269c4d283c3014a2e940208b8d1846466422f90dd201a0d247624021801a01640008051001200841a483991ce6008a006c05900020144152800b155628045458a1d14f21f8401282bf134e26944cc8aaf1e16308c358803120362adc020864906920032011c2a50fbe00043d180fd054a1f7c4d388cd001600241fe87f1004629ec4fd8a1700560afca5087bb217d008e31c87df134a2e044078781225e2ecc4d38905174a0d7c2f785ed02060b24021802280b300040338acd00a20a943f0800100ce2ab4082800b00b22b0c56a8a0f004a2a1a02cc00b001234ec02c8a7d140a2ae40768025018d016662b8a7c80a3014400480d7002e014402c80090092002c9a18d67174214240f680b880b32ab400b805106c21d6c02b800b00b1016e004800b16ea481c7c78ba080b32b349558a3a80af38ac00440518012005c005803f00a20d8402b8399009241543f089a5155a4264566405780ae005c0288361007e002c82a805915862b5450780250ae62a1a02cc03f00da015c17280591559004e4288013119242e202cc00b20aa00241fe92ab0c7228e44fa8a3d0fba1abc5f689a7134a42fc3c187810e0224145c08bb3183e04cc2f94057802e00242df8009002e2f040288361007e002c036905500ae2b0c5078a45150e1f844d38b8d119a3c2c8988fd51f7e3aec83840578dfa1e8c080944680a3002400b805100b20e641ea88f700ae0184197916d1c2a0bfc745842f03360adc118405980da014401f8009002e0b9402d83e1267a2f0489c878f00b1016e005806900b62b32034caab14022abca7d831f1ee9) (ReplayFast.packedGroup 6 0x32e40a24009801603bc003800107fa003c19089eb13c6002413f87db0c6a269c4d289af17ca37bc8ed8c2312ca1d0476a814c8013001c004832d1f6a00a41f0807117ba4c72007c00b000e003c3ef89a717761fdc1b8801118ea45b45ff400f800a0cb404f800b800e11ac5668013155a00043ef89a517020ff47ee82e5001e00145478f6f147635940fc93770eea002c53e4013959a2ab4172800707fa042c7ee807b0485001e0068aad07fa02ac0098015004203bc003801f1442281415f87dd1fbe008c4d289af1a9e2efc02487bd14762c144b287250e520dc45628223151e032c76b8c4a80432b345568007003e288450282bf0fba050401189a50f7a2e0472490db00922c4a00ac013002a00940108a371fbe2802012c3e1065e00a48a2924f03ce3a0c0e98b171d4d0086009801520aa0f84077832f00421f7c4d389a51fb2308c2bf8a3280430f84761401d947e3f7c5044015802641545568acd002a45143ef83fd003a026453e401d800245143ef89a5170202ac1fe829f000a2a3c7b78d6526ee1dd400540158466004e0068aad00260d2401080ef003a0a9400281db0156007c3ef89a7135a26bc5dd891d12ca39343f98af30fee358c219873f004e20cc426890d125622244238015005a009453e402d8fbe269c4828b8d174a110c2c48135118e1352012c6bb0b0e477c2338a6880430034556801d00022b341fe80ab054a2b1c3ef89a7177639344d78965134a2e0484b90db144247dc724903f008a2c4a00fc001158d007619c801d01de0f8491a801300523ed444c8e8329aa2c5c01e882309c218cc38d87250cb6005c3a994cb01b627140ec87f2803b2ab40068011228a0d2456682e507fa1f6c4d2801d17023a2413a835e803b26945c08f6f101d003e03d8aac80170f546fd822500161d4c0ea8477029605bc287400b81e6532a000c001017a003c005800124b60a92007c001017a003c000800b003a415401f401d80020a9418083e1006200a415c852d0862018408d8110801f002c018800126fa003ca28805d19620094837400f807e002c00082a507c200c401483010642415415c852d06e20184033800f00b627a42a089e4801f0ae43308c67051e526433b400b807e002c000832120aa51444f382b900020a945e680f902f6402428b85630dc6005c2e786f30d5a3b4c3e7400b807e000419089e7001e000482a800b28a20a9400e8acd14fa2ab41ff800c803b0214009c00d002302043ed400f80024154190800b28a20a9400b8011001e279a008cacd0fb6269c006801115724ee49be82ba80231bf43ed89a50f462a3c53480352069003e37780d4801700fc000846b00020a941889054801301ac6294001807e0034004800100ca08f2004c00d0f4601b435d800101de00c4005800f151e2ab400487e0801f2abc54886350fbe269c5f28bbb120a476c6f78af30bda13c48d7400b807e003400081f50479002631a82108007012c4ef8d2514e9000601f8055159a024c004800f0f4600b4000800d00061f744d38037001a01b412c87dd134e2eec72689a51702007c3d1800b00420f6412c81730e92023c00980111985002e0b980770656087403e4003801a1e8c0018009005a00040068093001e01b400e806d0f461f7c4d389a517762e04726800b00432a3c5348ac5007201ca005c7491cba023c00585190e3618cc61e84d904ed007620e808d05724bac00e861d02f2540c010401d883a1dac01781b50039008615c86e3083a00f408885631cd63e72000c0930012003c02083d9009a0004010805b19560162008c3d902e615a43aa92eb002210b4a65807e8003198c0b985c3012e43cc35381530ad2045c000404d8cc605cc2dd85370d4e321c6fb4041801a024c007945b009a017a005ce5d007a52fc15880410ed6002a026c17b00a63a2c1b88bbe805b0034007806d01a600863d1800394fa000c3ef4009807e2b3402a8093069240d4007868100da1aec1fe8021001200345628a0514fa022454784610fbe269c4d689a5135e26c45c68bbb12fa22b45c08c2317a621fc7268fa50d8a2c44424802707ca224c4418f0500ea24340b480e910222884136802d003e29a42a4827113ce068404d80791a4e0134412402d892e00b44f38cc916ba119435a87108113003453e8021158a0ff43408089013a29a44f387dd134e26944d785df17762e0443f903b1f4a028204dc3d502f60cbc84a9179019e4934216402d98ca05ec34881a50376058c016803c80431d240108151297e026a050c5491622224c2f54009883a1b8c00492eb031e1dac137409d832a05ec87985c30d4e15a42b1816325d652fc2274093812600fa044c19526ea02240c7876a811306549ba825d056e058a004c2b9083a4bac12b876b02f2098400440038006269a039c7370fe5003e01f8055159a2ab40068089001e29f43ef806d1a9e08cc4d38bbb0fee09241fe81f9171a26945c086bb1c9a02745478073228a4a02007c03f001e2b3204ec7a30dfa02dc8d7400f80aa003c556409ba9160522007c08914fa003c3ef83fd001a02660fc8a8e801f2ab403686e30fbe003415c800f0485024e51d8fdd00190226044803e811f1d24407808f10250226044809194a632fc006408981122b32045c38f1ac10226006808b016215cc0448aad00da1f7c51d89a51702)) (q (ReplayFast.packedGroup 5 0x415419089e706222a3c172801f07fa0004003812114d21f6c4d389ad134a2eec7ec89911702308c8e88a3b07aa0024324914b225e1aaa004c009002a2b1477794bb28aa411c7218653178a0f3a003c003000a0a9482a832113ce0c44547801f07fa005c55c873900220d2481a800714d21f6c16a89a7134a2e046118046800f0f542e78311151e05ec0008b33003221a406c8095000e2eec95987f5158a0dc470b932b01f601ba005c1d70051001611e8349000a007c001868107fa00040078a8f00360074566800b14420afc01087dd140a269c4d689a50f7a24144cc8991115a2c14611804900462c44012901b004e191c58980130e1a0a5c24b81e30f5a00ec0f04027a03620cc47a8889109a281415f802700660f44a8982e9010e07040728edf0be5009e5888a05057e2c4c009870d052e357c84381e3010e3fe2012c7750c9500860018005047a0074566800b14420f6c007801f03b60afc54787dd00922bac01189a7134a2eec5828c23212e2c44010837105c2279ca1b80831cce43bc6af8d908043018c5d7401d8036003c547864917da003c547801f0efe1f744d389a51776012484b8e4d00a1006e0078a8f003e156400d8a21057e008c00e87dd140a26943de8141170216846f6802516250076001801f000a006c51080230ab2003c547823d000200745f686530ca200840128b130e82022a012c461050d00865cf91f6803b0afc2ac8a8f27e600244f38cb5134a2c1459a83ad0029006e2ac823d01de003c5478349003e0ff400082e507aa00543ee89ad134a26445c08bed0b4220443298c1f04d2098c3d694550e4a2b140a8947b007a052c07a94ca802b1dd49f98ea70291004e5788297017d003e11e801f0006003c121801314422b343ee804901a2008c4d389a517762e04582909723ee171c589401387b6394a007c23d228a279c69281448017075c00d400986720bf483083970569001e3248079128e27242d682f70906013c06180fb2995000e0068aad0012001c0019413003e00840778a21140a279c08580691fbe26943948bbf1476308c562837107b6442470b8ae7151d0026556801f001203bc40580070006504c00287df1442279c03489a7135a26944d782bf0e4a1d04394873f171a2eec4c88b0512ca32e47268433019629f408c8b13225238b48328a6880132ab456680070006504c3ef89a7134a2eec5c08e4d003e425c86d8a2123ee392484d8b128007001c0058009155a41540778001001e1f7c4d389a5135e2eec4828fd9184625945798e4d0fe61fdc1b880130e7e212444180431f5e000a009c0ef003a2a4c1b38bfe801f279c08589a7171a) (ReplayFast.packedGroup 1 0x3f012200fc00680030002001418082a520aa0c844f3817b000e2b340eb83e11952002c17091a70566454c335802b00ad001e0018005054a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2302540 : (runProg 6 (evenMask 217) (s2302540,get4 s2302540 0) p2302540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h44 h46 h51 h52 h58 h59 h61 h64 h90 h105 h115 h122 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u26 := (R (R (R Z4057 u51 51) u90 90) u115 115)
  have good : Claims4 f s2302540 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,Z4040,Z999,Z999⟩,Z1590,(R u105 Z2313 105)⟩,⟨⟨Z481,Z3439,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4119,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1745 u66 66),Z2435⟩,⟨⟨Z633,Z3618,Z633,Z633⟩,Z1375,(R u70 Z1941 70),Z2703⟩,⟨⟨(R Z789 u72 72),Z3806,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1490,(R u121 (R u105 Z2107 105) 121),Z2820⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3261 u125 125) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,(R (R Z4071 u51 51) u115 115),Z1035,Z1035⟩,Z1624,Z2371⟩,⟨⟨(R Z521 u67 67),Z3500,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1181,Z4135,Z1181,Z1181⟩,(R (R Z1824 u44 44) u52 52),Z2479⟩,⟨⟨(R u70 Z677 70),Z3661,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1391 26),(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u26 Z847 26),Z3841,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1523,Z2188,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨Z560,Z3539,Z560,Z560⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4151,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1850,Z2551⟩,⟨⟨(R u71 Z717 71),Z3713,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1422 u90 90),Z2013,Z2768⟩,⟨⟨Z900,Z3878,Z900,Z900⟩,Z1545,Z2255,Z2897⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3408,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨Z1105,Z4103,Z1105,Z1105⟩,Z1710,Z2414⟩,⟨⟨Z596,Z3581,Z596,Z596⟩,⟨(R (R u26 Z1294 26) u58 58),Z4167,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z1890,Z2685⟩,⟨⟨Z755,Z3760,Z755,Z755⟩,Z1457,Z2043,Z2793⟩,⟨⟨Z963,Z4023,Z963,Z963⟩,Z1567,Z2271,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3210 u122 122) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z4044,Z1003,Z1003⟩,Z1601,Z2357⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1757,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3633,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1379 26),(R u70 Z1949 70),Z2713⟩,⟨⟨(R u1 Z795 1),Z3825,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1494 26),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4075,Z1043,Z1043⟩,Z1634,Z2377⟩,⟨⟨(R Z526 u67 67),Z3509,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1191,Z4139,Z1191,Z1191⟩,Z1835,(R Z2485 u128 128)⟩,⟨⟨(R u7 Z688 7),Z3668,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,(R u71 Z1988 71),Z2755⟩,⟨⟨(R u26 Z860 26),Z3860,(R u26 Z860 26),(R u26 Z860 26)⟩,(R Z1532 u90 90),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2869⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3372,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4091,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u105 (R u65 Z1681 65) 105),Z2394⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,⟨(R u57 Z1231 57),(R (R Z4155 u51 51) u115 115),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1857,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3719,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1428,Z2019,Z2780⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z3882,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1550,Z2259,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3415,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u7 Z1118 7),(R (R Z4107 u51 51) u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1720,Z2419⟩,⟨⟨(R Z604 u5 5),Z3595,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1344 u59 59),(R Z1901 u69 69),Z2689⟩,⟨⟨(R Z763 u8 8),Z3764,(R Z763 u8 8),(R Z763 u8 8)⟩,(R (R Z1477 u89 89) u125 125),Z2051,Z2800⟩,⟨⟨(R Z977 u52 52),Z4027,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1572,Z2276,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3233 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨Z1015,Z4063,Z1015,Z1015⟩,(R Z1612 u64 64),Z2361⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨Z1164,Z4127,Z1164,Z1164⟩,(R (R Z1795 u67 67) u115 115),Z2462⟩,⟨⟨(R u70 Z661 70),Z3644,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1383,Z1958,(R Z2726 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3829,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1500 26),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2841⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1638 u128 128),Z2381⟩,⟨⟨Z533,Z3517,Z533,Z533⟩,⟨Z1198,Z4143,Z1198,Z1198⟩,Z1841,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z697 7),Z3688,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1408,(R u71 Z1997 71),Z2759⟩,⟨⟨Z875,Z3864,Z875,Z875⟩,Z1536,(R u105 Z2200 105),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4095,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1695,Z2399⟩,⟨⟨Z575,Z3568,Z575,Z575⟩,⟨(R u26 Z1275 26),Z4159,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1869,Z2583⟩,⟨⟨(R u71 Z732 71),Z3735,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1439,Z2028,Z2784⟩,⟨⟨Z935,Z3886,Z935,Z935⟩,Z1558,Z2263,(R Z2910 u128 128)⟩⟩,⟨⟨⟨Z460,Z3425,Z460,Z460⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,Z2425⟩,⟨⟨Z616,Z3603,Z616,Z616⟩,Z1353,(R u6 Z1915 6),Z2693⟩,⟨⟨Z772,Z3776,Z772,Z772⟩,Z1481,(R Z2061 u72 72),Z2804⟩,⟨⟨Z984,Z4031,Z984,Z984⟩,Z1578,(R (R (R Z2301 u41 41) u46 46) u61 61),Z3158⟩⟩⟩,⟨⟨⟨⟨Z187,Z3257,Z187,Z187⟩,⟨(R Z1027 u5 5),Z4067,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2366⟩,⟨⟨Z510,Z3488,Z510,Z510⟩,⟨Z1172,Z4131,Z1172,Z1172⟩,Z1800,Z2470⟩,⟨⟨(R u70 Z670 70),Z3653,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1387 26),(R u7 Z1968 7),Z2742⟩,⟨⟨(R u65 Z824 65),Z3835,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,(R u105 Z2150 105),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2385⟩,⟨⟨(R Z552 u44 44),Z3524,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1207,(R (R Z4147 u51 51) u115 115),Z1207,Z1207⟩,Z1846,(R Z2511 u51 51)⟩,⟨⟨(R u7 Z704 7),Z3707,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,(R u71 Z2003 71),Z2764⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3874,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,Z1540,(R Z2221 u123 123),Z2889⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3385,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1099 70),Z4099,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2410⟩,⟨⟨Z579,Z3574,Z579,Z579⟩,⟨(R u26 Z1286 26),Z4163,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z1881,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z746,Z3756,Z746,Z746⟩,(R Z1451 u61 61),Z2038,Z2788⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4019,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1563,Z2267,Z3052⟩⟩,⟨⟨⟨Z474,Z3433,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4115,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1741 u66 66),Z2431⟩,⟨⟨(R Z627 u69 69),Z3614,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R Z1926 u46 46),(R Z2697 u115 115)⟩,⟨⟨Z781,Z3783,Z781,Z781⟩,Z1485,(R u121 (R u105 Z2100 105) 121),Z2809⟩,⟨⟨Z992,Z4036,Z992,Z992⟩,Z1585,Z2306,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z4041,Z1000,Z1000⟩,Z1593,(R u105 Z2315 105)⟩,⟨⟨Z484,Z3441,Z484,Z484⟩,⟨(R u71 Z1150 71),Z4120,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,Z2444⟩,⟨⟨(R u6 Z635 6),Z3619,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1376 26),(R u70 Z1944 70),Z2704⟩,⟨⟨(R Z790 u72 72),Z3817,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1491,(R u121 (R u105 Z2109 105) 121),Z2821⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3263 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z4072,Z1037,Z1037⟩,Z1625,Z2372⟩,⟨⟨(R Z522 u67 67),Z3501,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R Z1184 u8 8),Z4136,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R (R Z1825 u44 44) u52 52),(R Z2482 u128 128)⟩,⟨⟨(R u70 Z679 70),Z3663,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1392,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u26 Z854 26),Z3854,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1528 u90 90),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2859⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨Z563,Z3545,Z563,Z563⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4152,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1851,Z2560⟩,⟨⟨(R u71 Z720 71),Z3715,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u90 90),Z2014,Z2770⟩,⟨⟨Z903,Z3879,Z903,Z903⟩,Z1546,Z2256,Z2898⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3410,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1110,Z4104,Z1110,Z1110⟩,(R Z1715 u2 2),Z2415⟩,⟨⟨Z599,Z3589,Z599,Z599⟩,(R (R u26 Z1295 26) u58 58),Z1892,Z2686⟩,⟨⟨Z758,Z3761,Z758,Z758⟩,Z1462,Z2045,Z2794⟩,⟨⟨(R Z973 u52 52),Z4024,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1569,Z2272,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,Z1608,Z2358⟩,⟨⟨(R Z495 u3 3),Z3456,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1769 u3 3) u51 51),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3635,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1380,(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3826,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4076,Z1045,Z1045⟩,(R Z1635 u128 128),Z2378⟩,⟨⟨Z527,Z3510,Z527,Z527⟩,⟨Z1193,Z4140,Z1193,Z1193⟩,Z1836,(R Z2486 u128 128)⟩,⟨⟨(R u7 Z691 7),Z3670,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1400,(R u71 Z1991 71),Z2756⟩,⟨⟨(R u26 Z863 26),Z3861,(R u26 Z863 26),(R u26 Z863 26)⟩,(R Z1533 u90 90),(R (R Z2195 u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3373,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z4092,Z1079,Z1079⟩,(R u105 (R u65 Z1684 65) 105),Z2395⟩,⟨⟨Z570,Z3563,Z570,Z570⟩,⟨(R u57 Z1232 57),(R (R Z4156 u51 51) u115 115),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1858,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3722,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,Z2022,Z2781⟩,⟨⟨Z925,Z3883,Z925,Z925⟩,Z1552,Z2260,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3418,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1120 7),Z4108,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1721,Z2420⟩,⟨⟨Z609,Z3596,Z609,Z609⟩,(R Z1345 u59 59),Z1905,Z2690⟩,⟨⟨Z768,Z3767,Z768,Z768⟩,(R Z1478 u125 125),Z2054,Z2801⟩,⟨⟨Z979,Z4028,Z979,Z979⟩,Z1573,Z2291,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3234 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨Z1019,Z4064,Z1019,Z1019⟩,(R Z1613 u64 64),Z2362⟩,⟨⟨Z503,Z3470,Z503,Z503⟩,⟨Z1165,Z4128,Z1165,Z1165⟩,(R (R Z1796 u67 67) u115 115),Z2465⟩,⟨⟨(R u70 Z664 70),Z3645,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R u7 Z1962 7),Z2729⟩,⟨⟨(R u1 Z808 1),Z3830,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1505,(R u105 Z2144 105),Z2846⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1054 u69 69),Z4080,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1639 u128 128),Z2382⟩,⟨⟨Z538,Z3519,Z538,Z538⟩,⟨Z1200,Z4144,Z1200,Z1200⟩,Z1842,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z700 7),Z3689,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,(R u71 Z1999 71),Z2760⟩,⟨⟨Z878,Z3866,Z878,Z878⟩,Z1537,Z2203,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3380,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1093 70),(R (R Z4096 u51 51) u115 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,Z2401⟩,⟨⟨Z576,Z3569,Z576,Z576⟩,⟨(R u26 Z1277 26),Z4160,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨Z735,Z3737,Z735,Z735⟩,Z1440,(R Z2033 u8 8),Z2785⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4015,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1560,Z2264,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3427,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R u7 Z1129 7),Z4112,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,Z2427⟩,⟨⟨Z618,Z3606,Z618,Z618⟩,Z1354,(R u6 Z1918 6),(R Z2694 u115 115)⟩,⟨⟨Z775,Z3778,Z775,Z775⟩,(R u26 Z1482 26),(R u121 (R u105 Z2093 105) 121),Z2805⟩,⟨⟨Z986,Z4033,Z986,Z986⟩,Z1579,(R (R Z2302 u41 41) u61 61),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1031,Z4068,Z1031,Z1031⟩,Z1618,Z2367⟩,⟨⟨Z512,Z3491,Z512,Z512⟩,⟨Z1174,Z4132,Z1174,Z1174⟩,Z1803,Z2472⟩,⟨⟨(R u70 Z673 70),Z3654,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1388 26),(R u7 Z1971 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3837,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u105 Z2152 105),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),(R (R Z4084 u51 51) u115 115),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2386⟩,⟨⟨(R Z553 u44 44),Z3530,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1210 u72 72),Z4148,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1847,Z2541⟩,⟨⟨(R u7 Z706 7),Z3708,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1419,(R u71 Z2004 71),Z2765⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3875,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1541,Z2250,Z2891⟩⟩,⟨⟨⟨Z421,Z3386,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4100,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1704,Z2411⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨(R (R u26 Z1291 26) u58 58),Z4164,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z1883,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z749,Z3757,Z749,Z749⟩,(R Z1453 u61 61),Z2039,Z2790⟩,⟨⟨Z951,Z4020,Z951,Z951⟩,Z1564,Z2268,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z477,Z3434,Z477,Z477⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1742 u66 66),Z2432⟩,⟨⟨(R Z628 u69 69),Z3615,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1935 70),(R Z2698 u115 115)⟩,⟨⟨Z784,Z3801,Z784,Z784⟩,(R u26 Z1486 26),(R u121 (R u105 Z2102 105) 121),Z2810⟩,⟨⟨Z994,Z4037,Z994,Z994⟩,Z1586,(R u105 Z2307 105),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1001,(R (R Z4042 u51 51) u115 115),Z1001,Z1001⟩,Z1595,(R u105 Z2320 105)⟩,⟨⟨Z487,Z3443,Z487,Z487⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1748,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3620,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1377 26),(R u70 Z1946 70),Z2706⟩,⟨⟨(R Z791 u72 72),Z3823,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u26 Z1492 26),(R u105 Z2112 105),(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3317,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4073,Z1039,Z1039⟩,Z1627,Z2374⟩,⟨⟨(R Z524 u67 67),Z3505,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R Z1186 u8 8),Z4137,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1828,Z2483⟩,⟨⟨Z682,Z3665,Z682,Z682⟩,Z1393,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u26 Z856 26),Z3858,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1529 u90 90),(R (R Z2192 u41 41) u44 44),Z2862⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4089,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u105 (R u65 Z1675 65) 105),Z2392⟩,⟨⟨Z564,Z3547,Z564,Z564⟩,⟨(R u57 (R u26 Z1226 26) 57),(R (R Z4153 u51 51) u115 115),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1852,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z721 71),Z3716,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1425 u90 90),Z2016,Z2771⟩,⟨⟨Z909,Z3880,Z909,Z909⟩,Z1547,Z2257,Z2901⟩⟩,⟨⟨⟨Z434,Z3412,Z434,Z434⟩,⟨(R u7 Z1113 7),Z4105,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1716 u2 2),Z2416⟩,⟨⟨(R Z601 u5 5),Z3591,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,Z1895,Z2687⟩,⟨⟨(R Z760 u8 8),Z3762,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1468,Z2048,Z2796⟩,⟨⟨(R Z975 u52 52),Z4025,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1570,Z2273,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1008,Z4046,Z1008,Z1008⟩,(R Z1609 u64 64),Z2359⟩,⟨⟨(R Z496 u3 3),Z3462,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1158,Z4125,Z1158,Z1158⟩,Z1773,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3641,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1381,(R u70 Z1951 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3827,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4077,Z1048,Z1048⟩,(R Z1636 u128 128),Z2379⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,⟨Z1194,(R (R Z4141 u51 51) u115 115),Z1194,Z1194⟩,Z1837,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z694 7),Z3671,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,(R u71 Z1993 71),Z2757⟩,⟨⟨(R Z868 u2 2),Z3862,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1534,(R (R Z2196 u41 41) u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3375,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1086 70),Z4093,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2396⟩,⟨⟨Z572,Z3564,Z572,Z572⟩,⟨(R u57 Z1234 57),(R (R Z4157 u51 51) u115 115),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,Z2579⟩,⟨⟨(R u71 Z729 71),Z3724,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1431,Z2023,Z2782⟩,⟨⟨Z926,Z3884,Z926,Z926⟩,Z1553,Z2261,Z2908⟩⟩,⟨⟨⟨Z448,Z3422,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4109,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1722,Z2422⟩,⟨⟨Z610,Z3598,Z610,Z610⟩,(R Z1346 u59 59),(R u6 Z1909 6),Z2691⟩,⟨⟨Z769,Z3769,Z769,Z769⟩,(R (R Z1479 u89 89) u125 125),(R Z2059 u72 72),Z2802⟩,⟨⟨Z981,Z4029,Z981,Z981⟩,Z1575,(R (R (R Z2297 u41 41) u46 46) u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z3236 u59 59) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1022,Z4065,Z1022,Z1022⟩,Z1614,Z2363⟩,⟨⟨Z506,Z3472,Z506,Z506⟩,⟨Z1168,Z4129,Z1168,Z1168⟩,(R (R Z1798 u67 67) u115 115),Z2466⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R u7 Z1965 7),Z2730⟩,⟨⟨(R u1 Z811 1),Z3831,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,(R u105 Z2145 105),Z2847⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3328,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,(R u1 Z1644 1),Z2383⟩,⟨⟨(R Z550 u44 44),Z3521,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1202,Z4145,Z1202,Z1202⟩,Z1843,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3690,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1410,(R u71 Z2000 71),Z2761⟩,⟨⟨Z884,Z3868,Z884,Z884⟩,Z1538,Z2205,Z2886⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2404⟩,⟨⟨Z577,Z3570,Z577,Z577⟩,⟨(R u26 Z1280 26),Z4161,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R Z1875 u5 5),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,Z1449,(R Z2034 u8 8),Z2786⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4017,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1561,Z2265,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3430,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,⟨(R u7 Z1130 7),Z4113,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1733,Z2429⟩,⟨⟨Z622,Z3610,Z622,Z622⟩,Z1365,(R u6 Z1921 6),(R Z2695 u115 115)⟩,⟨⟨Z777,Z3780,Z777,Z777⟩,Z1483,(R u121 (R u105 Z2096 105) 121),Z2806⟩,⟨⟨Z987,Z4034,Z987,Z987⟩,Z1581,(R u105 Z2303 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1032,Z4069,Z1032,Z1032⟩,Z1619,Z2368⟩,⟨⟨Z516,Z3495,Z516,Z516⟩,⟨Z1176,Z4133,Z1176,Z1176⟩,(R (R Z1820 u44 44) u52 52),Z2474⟩,⟨⟨(R u70 Z674 70),Z3656,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1389 26),(R u7 Z1973 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3839,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,(R Z2169 u122 122),Z2856⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3337,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1067 6),Z4085,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1656 1),Z2387⟩,⟨⟨Z556,Z3531,Z556,Z556⟩,⟨(R Z1212 u72 72),Z4149,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1848,Z2547⟩,⟨⟨Z709,Z3710,Z709,Z709⟩,Z1420,Z2005,Z2766⟩,⟨⟨Z898,Z3876,Z898,Z898⟩,Z1543,Z2252,Z2892⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3388,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1102 70),Z4101,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1705,Z2412⟩,⟨⟨Z584,Z3578,Z584,Z584⟩,⟨(R (R u26 Z1292 26) u58 58),Z4165,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,Z1884,(R Z2593 u122 122)⟩,⟨⟨Z751,Z3758,Z751,Z751⟩,(R Z1454 u61 61),Z2040,Z2791⟩,⟨⟨Z952,Z4021,Z952,Z952⟩,Z1565,Z2269,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z478,Z3436,Z478,Z478⟩,⟨(R u71 Z1144 71),(R (R Z4117 u51 51) u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1743 u66 66),Z2433⟩,⟨⟨(R Z631 u69 69),Z3616,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1373 u123 123),(R u70 Z1938 70),Z2700⟩,⟨⟨(R Z786 u72 72),Z3803,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u26 Z1487 26),(R u121 (R u105 Z2104 105) 121),Z2814⟩,⟨⟨Z996,Z4038,Z996,Z996⟩,Z1587,(R u105 Z2309 105),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3209 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1002,Z4043,Z1002,Z1002⟩,Z1599,(R Z2326 u125 125)⟩,⟨⟨Z490,Z3445,Z490,Z490⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u26 Z1378 26),(R u70 Z1947 70),Z2712⟩,⟨⟨Z792,Z3824,Z792,Z792⟩,(R u26 Z1493 26),Z2117,(R Z2832 u51 51)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3318,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1041,Z4074,Z1041,Z1041⟩,Z1630,Z2376⟩,⟨⟨(R Z525 u67 67),Z3508,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R Z1187 u8 8),Z4138,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1831,(R Z2484 u128 128)⟩,⟨⟨Z686,Z3666,Z686,Z686⟩,Z1394,Z1979,Z2754⟩,⟨⟨Z858,Z3859,Z858,Z858⟩,(R Z1530 u90 90),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2863⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3353,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4090,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),Z2393⟩,⟨⟨Z565,Z3548,Z565,Z565⟩,⟨(R u57 Z1229 57),(R (R Z4154 u51 51) u115 115),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1853,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z723 71),Z3718,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1427 u90 90),Z2017,Z2776⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3881,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1549,Z2258,Z2904⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3413,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u7 Z1116 7),Z4106,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1718 u2 2),Z2418⟩,⟨⟨(R Z602 u5 5),Z3593,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1328,(R Z1900 u69 69),Z2688⟩,⟨⟨(R Z761 u8 8),Z3763,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R Z1476 u89 89) u125 125),Z2049,Z2797⟩,⟨⟨(R Z976 u52 52),(R (R Z4026 u51 51) u115 115),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1571,Z2274,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1013,Z4047,Z1013,Z1013⟩,(R Z1610 u64 64),Z2360⟩,⟨⟨(R Z500 u3 3),Z3467,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨Z1163,(R (R Z4126 u51 51) u115 115),Z1163,Z1163⟩,Z1777,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z656 u46 46),Z3642,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1382,Z1952,(R Z2724 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3828,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1499 26),(R (R (R Z2142 u41 41) u46 46) u58 58),Z2840⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3323,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1051 u69 69),Z4078,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1637 u128 128),Z2380⟩,⟨⟨Z532,Z3515,Z532,Z532⟩,⟨Z1196,Z4142,Z1196,Z1196⟩,Z1839,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z695 7),Z3672,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1407,(R u71 Z1994 71),Z2758⟩,⟨⟨Z872,Z3863,Z872,Z872⟩,Z1535,(R u105 Z2197 105),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4094,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1694,Z2398⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4158,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1866,Z2580⟩,⟨⟨(R u71 Z730 71),Z3733,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1434,Z2025,Z2783⟩,⟨⟨Z929,Z3885,Z929,Z929⟩,Z1555,Z2262,(R Z2909 u128 128)⟩⟩,⟨⟨⟨Z451,Z3424,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1727,Z2424⟩,⟨⟨Z612,Z3602,Z612,Z612⟩,(R Z1347 u59 59),(R u6 Z1912 6),Z2692⟩,⟨⟨Z771,Z3775,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),(R Z2060 u72 72),Z2803⟩,⟨⟨Z982,Z4030,Z982,Z982⟩,Z1576,(R (R (R Z2299 u41 41) u46 46) u61 61),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3237 u59 59) u61 61),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z1025 u5 5),Z4066,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2365⟩,⟨⟨Z507,Z3473,Z507,Z507⟩,⟨Z1170,Z4130,Z1170,Z1170⟩,Z1799,Z2468⟩,⟨⟨(R u70 Z668 70),Z3652,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1386 26),(R u7 Z1967 7),Z2736⟩,⟨⟨(R u65 Z821 65),Z3833,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R u105 Z2148 105),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4082,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨(R Z551 u44 44),Z3522,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1204,Z4146,Z1204,Z1204⟩,Z1844,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,(R u71 Z2002 71),Z2762⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3873,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1539,(R u105 Z2209 105),Z2888⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3384,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1097 70),Z4098,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,Z2409⟩,⟨⟨Z578,Z3572,Z578,Z578⟩,⟨(R u26 Z1283 26),Z4162,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z1880,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z745,Z3754,Z745,Z745⟩,(R Z1450 u61 61),(R Z2035 u8 8),Z2787⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4018,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1562,Z2266,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3432,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨Z1132,Z4114,Z1132,Z1132⟩,Z1736,Z2430⟩,⟨⟨Z625,Z3613,Z625,Z625⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1924 6),(R Z2696 u115 115)⟩,⟨⟨Z778,Z3782,Z778,Z778⟩,Z1484,(R u121 (R u105 Z2098 105) 121),Z2808⟩,⟨⟨Z988,Z4035,Z988,Z988⟩,Z1584,Z2304,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1034,Z4070,Z1034,Z1034⟩,Z1621,Z2369⟩,⟨⟨Z519,Z3498,Z519,Z519⟩,⟨Z1178,(R (R Z4134 u51 51) u115 115),Z1178,Z1178⟩,(R (R Z1823 u44 44) u52 52),Z2476⟩,⟨⟨(R u70 Z676 70),Z3658,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1390 26),(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨Z845,Z3840,Z845,Z845⟩,Z1522,Z2170,(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z368,Z3339,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4086,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),Z2388⟩,⟨⟨Z559,Z3534,Z559,Z559⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4150,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1849,Z2548⟩,⟨⟨(R u71 Z714 71),Z3712,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2011,Z2767⟩,⟨⟨Z899,Z3877,Z899,Z899⟩,Z1544,Z2254,Z2895⟩⟩,⟨⟨⟨Z428,Z3390,Z428,Z428⟩,⟨(R u70 Z1103 70),Z4102,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1707,Z2413⟩,⟨⟨Z590,Z3579,Z590,Z590⟩,⟨(R (R u26 Z1293 26) u58 58),Z4166,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z1886,Z2684⟩,⟨⟨Z752,Z3759,Z752,Z752⟩,Z1456,Z2042,Z2792⟩,⟨⟨Z962,Z4022,Z962,Z962⟩,Z1566,Z2270,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z480,Z3437,Z480,Z480⟩,⟨(R u71 Z1146 71),Z4118,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1744 u66 66),Z2434⟩,⟨⟨(R Z632 u69 69),Z3617,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1940 70),Z2701⟩,⟨⟨(R Z787 u72 72),Z3805,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u26 Z1488 26),(R u121 (R u105 Z2106 105) 121),Z2815⟩,⟨⟨Z998,Z4039,Z998,Z998⟩,Z1588,Z2311,Z3204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2302540 ok2302540)
