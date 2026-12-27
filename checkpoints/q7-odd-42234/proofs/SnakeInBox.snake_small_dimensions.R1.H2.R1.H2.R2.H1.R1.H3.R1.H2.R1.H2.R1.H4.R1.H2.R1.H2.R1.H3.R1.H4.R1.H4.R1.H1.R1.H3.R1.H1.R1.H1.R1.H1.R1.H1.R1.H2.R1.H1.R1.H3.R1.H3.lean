import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2438535 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826438324327) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 3457387) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 1117012018828214424)) (node (node (lf 99516071190675) (lf 16712130777) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 138549740404776) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 53332690034767)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 123159932829786) (lf 33538661834789) (lf 33538661834789)) (lf 8560226109437932765320) (lf 59930430971941)) (node (node (lf 1335331) (lf 3391803) (lf 1335331) (lf 1335331)) (lf 1116998273120764056) (lf 8781650092566125297862) (lf 15638257833))) (node (node (node (lf 368669) (lf 17114718415) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 3408249) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405487) (lf 121510733439131)) (node (node (lf 87421443301523) (lf 1711436585126035516) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 109963645616186) (lf 7449468971) (lf 7449468971)) (lf 117111747322053) (lf 1008928926708908190)) (node (node (lf 12684861589) (lf 3326223) (lf 12684861589) (lf 12684861589)) (node (lf 103916265447589) (lf 138553766936676) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 1062977070778040516)) (node (node (lf 15235080355) (lf 3211591) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 6107603027) (lf 61030211084363))) (node (node (node (lf 1204243) (lf 1958097) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 3383707) (lf 58827831861283) (lf 58827831861283)) (lf 35738222010401) (lf 51133398294557)) (node (node (lf 88520954912905) (lf 140204310388927) (lf 88520954912905) (lf 88520954912905)) (node (lf 26941189365801) (lf 125357211287616) (lf 26941189365801) (lf 26941189365801)) (lf 127007486189767) (lf 15101321377)) (node (node (lf 10805829783) (lf 3277089) (lf 10805829783) (lf 10805829783)) (lf 1515577) (lf 7315628109) (lf 135805726957799)) (node (node (lf 95119098552483) (lf 3539285) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 1531274456545771588) (lf 1071986469458690218))) (node (node (node (lf 14161207443) (lf 2023603) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064430763) (lf 128653061865496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570601027) (lf 121510733455565)) (node (node (lf 10404368998033204142098) (lf 2040001) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (lf 119310502125765) (lf 15772459235)) (node (node (lf 53330676293661) (lf 3178801) (lf 53330676293661) (lf 53330676293661)) (lf 66524279119897) (lf 7449747535) (lf 57731273498697)) (node (node (lf 2751782947) (lf 3260771) (lf 2751782947) (lf 2751782947)) (lf 139101174472891) (lf 990910679573217428) (lf 15906726093)))) (node (node (node (node (lf 1335443) (lf 69826438324271) (lf 1335443) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 3309933) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4362592287) (lf 52233044189211)) (node (node (lf 117110136283283) (lf 16712016089) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685025453) (lf 109963242962996) (lf 12685025453) (lf 12685025453)) (lf 46734412161093) (lf 69825498701855)) (node (node (lf 4093911069) (lf 3227913) (lf 4093911069) (lf 4093911069)) (node (lf 33538661720085) (lf 136354072559706) (lf 33538661720085) (lf 33538661720085)) (lf 1663051) (lf 13134550210374361710628)) (node (node (lf 6644080675) (lf 3277117) (lf 6644080675) (lf 6644080675)) (lf 34638710399003) (lf 1513254010252525640) (lf 16712016101))) (node (node (node (lf 1417373) (lf 131407411994799) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 3506553) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117023) (lf 120410684874907)) (node (node (lf 1253401) (lf 139104060407996) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 123157785346106) (lf 11879702699) (lf 11879702699)) (lf 954875284611965122) (lf 1843297)) (node (node (lf 1302559) (lf 3277077) (lf 1302559) (lf 1302559)) (node (lf 846777897163571364) (lf 138553901154406) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 1351717) (lf 3457353) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 6107586579) (lf 61030076801067))) (node (node (node (lf 5570207763) (lf 1941681) (lf 5570207763) (lf 5570207763)) (node (lf 96218878664867) (lf 3506559) (lf 96218878664867) (lf 96218878664867)) (lf 11806208975238511067168) (lf 68725987057749)) (node (node (lf 119309428007061) (lf 17114833145) (lf 119309428007061) (lf 119309428007061)) (node (lf 1369129474381430828) (lf 138551351017536) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 126457663258823) (lf 1859683)) (node (node (lf 12819095707) (lf 3309861) (lf 12819095707) (lf 12819095707)) (lf 8120639541) (lf 15906480331) (lf 135805726941383)) (node (node (lf 125905692565667) (lf 3490139) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977645) (lf 1531274456545656852) (lf 1941613))) (node (node (node (lf 1220629) (lf 135255098540210) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 98967321215016) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 139103053766813)) (node (node (lf 102814874558611) (lf 3162371) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187603) (lf 128657088397396) (lf 3557187603) (lf 3557187603)) (lf 114912455614601) (lf 15504007363)) (node (node (lf 88521357631641) (lf 3309873) (lf 88521357631641) (lf 88521357631641)) (lf 66524279021593) (lf 6375989319) (lf 57731273269289)) (node (node (lf 6912548903) (lf 3424613) (lf 6912548903) (lf 6912548903)) (lf 139100906021037) (lf 123709622493385) (lf 130307900350637)))) (node (node (node (node (lf 40134926082057) (lf 13503584176538449985582) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 3309935) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228341807) (lf 12765570287955625000986)) (node (node (lf 117110136348821) (lf 1121531562716496056) (lf 117110136348821) (lf 117110136348821)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953868503918762827842) (lf 12913288357382577569822)) (node (node (lf 6241624093) (lf 3260685) (lf 6241624093) (lf 6241624093)) (node (lf 11363464594523139899412) (lf 126458870415456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175256455500821782594) (lf 128108474425509)) (node (node (lf 6644129827) (lf 3408193) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051482) (lf 14027448521) (lf 136904835899561))) (node (node (node (lf 385055) (lf 140203773452463) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 3375485) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019871287689390) (lf 990912328639266970)) (node (node (lf 10330428900450345598996) (lf 210015244632126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 1026937276964864197) (lf 1585320401457348688)) (node (node (lf 6375612447) (lf 3424537) (lf 6375612447) (lf 6375612447)) (node (lf 846777897163456660) (lf 139653681234026) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 61029808365607)) (node (node (lf 55528894275619) (lf 3178833) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844221082) (lf 14295916691) (lf 13355938164155175485482))) (node (node (node (lf 3422773267) (lf 1712305) (lf 3422773267) (lf 3422773267)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389105) (lf 68725718556749)) (node (node (lf 7969822186296669536392) (lf 17114800321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783081) (lf 123158724870216) (lf 106114751783081) (lf 106114751783081)) (lf 44535120453641) (lf 6778806307)) (node (node (lf 14966841503) (lf 3457321) (lf 14966841503) (lf 14966841503)) (lf 3825541145) (lf 14832738501) (lf 9076870068535266394310)) (node (node (lf 125906229469349) (lf 3277151) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311901) (lf 121510330785941) (lf 68726792478797))) (node (node (node (lf 46732801122323) (lf 139654621749478) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 116559507521576) (lf 3288703013) (lf 3288703013)) (lf 15235326147) (lf 139103053717709)) (node (node (lf 120407194820755) (lf 3227907) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959840787) (lf 1785946) (lf 3959840787) (lf 3959840787)) (lf 128107132035269) (lf 8634112179769926238370)) (node (node (lf 106113677893785) (lf 3473717) (lf 106113677893785) (lf 106113677893785)) (lf 101716973658265) (lf 14027448519) (lf 66527500509225)) (node (node (lf 96218610196643) (lf 3359079) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 119311307448473) (lf 15906676941)))) (node (node (node (node (lf 110512261243017) (lf 16040943791) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 3391859) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 122610379350227)) (node (node (lf 1237015) (lf 208915598770236) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 125907571876035) (lf 140202833862863)) (node (node (lf 14832345243) (lf 3211535) (lf 14832345243) (lf 14832345243)) (node (lf 101716973740181) (lf 139653010145376) (lf 101716973740181) (lf 101716973740181)) (lf 120410282221763) (lf 130307766132933)) (node (node (lf 12013838499) (lf 3178821) (lf 12013838499) (lf 12013838499)) (lf 105016045559987) (lf 15101206733) (lf 15638012073))) (node (node (node (lf 1433759) (lf 16040960177) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 3473789) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 53332555817037)) (node (node (lf 101715094462613) (lf 17114783967) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (lf 1468216364308684866) (lf 1585320401323032608)) (node (node (lf 4228112407) (lf 3244315) (lf 4228112407) (lf 4228112407)) (lf 1396149973103820822) (lf 6241787981) (lf 13208364209916567142438)) (node (node (lf 55528894341157) (lf 3375445) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 51132995625029) (lf 131407411962027))) (node (node (node (lf 12013707411) (lf 679987) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 1245208) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 123709890978005)) (node (node (lf 50031738724379) (lf 16980582593) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879686313) (lf 136352864600136) (lf 11879686313) (lf 11879686313)) (lf 12101532526851584983048) (lf 7181459523)) (node (node (lf 35736342749209) (lf 3244331) (lf 35736342749209) (lf 35736342749209)) (lf 35737953542169) (lf 1695823) (lf 9076870068535266164902)) (node (node (lf 1026919682362613922) (lf 3408225) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 95509714830349899919622172) (lf 119311307415701) (lf 13429720636300764741676))) (node (node (node (lf 46732801187861) (lf 25233924152) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 125355600674856) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 9298167940976811344028)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824099) (lf 1917034) (lf 12550824099) (lf 12550824099)) (lf 128106595131529) (lf 59930162520133)) (node (node (lf 1008894837821505688) (lf 3408183) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 136902151184553) (lf 16040714443) (lf 128108608659657)) (node (node (lf 95668787273890) (lf 3506535) (lf 95668787273890) (lf 95668787273890)) (lf 9298023808194401697948) (lf 136903761928345) (lf 139104127590605))))) (node (node (node (node (node (lf 548883) (lf 61030076833871) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 3178861) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 1117015867454455960)) (node (node (lf 117108257235091) (lf 16712130745) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 139649252048936) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 69825498701915)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (node (lf 33538661834773) (lf 125358956118106) (lf 33538661834773) (lf 33538661834773)) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 2617548835) (lf 3440955) (lf 2617548835) (lf 2617548835)) (lf 1116998273120665752) (lf 1712209) (lf 136904835915977))) (node (node (node (lf 630813) (lf 17114718383) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 3424633) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405471) (lf 121510733373595)) (node (node (lf 10201784466) (lf 16980484317) (lf 10201784466) (lf 10201784466)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 1144037465621479582)) (node (node (lf 14832345237) (lf 3178773) (lf 14832345237) (lf 14832345237)) (node (lf 103916265447573) (lf 139653278580836) (lf 103916265447573) (lf 103916265447573)) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 12013887651) (lf 3227975) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 5704933443) (lf 61030211084331))) (node (node (node (lf 1543675923) (lf 1958065) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 3408255) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779568176) (lf 68725718605901)) (node (node (lf 119307817394325) (lf 140204310257855) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737416622121) (lf 126456722931776) (lf 35737416622121) (lf 35737416622121)) (lf 127007486173379) (lf 15101304993)) (node (node (lf 12819112095) (lf 3424547) (lf 12819112095) (lf 12819112095)) (lf 4362543157) (lf 14027432139) (lf 131407277777095)) (node (node (lf 99517145063587) (lf 3359067) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 1531274456545771540) (lf 1071986469458493610))) (node (node (node (lf 12013756563) (lf 1859795) (lf 12013756563) (lf 12013756563)) (node (lf 1053944578930204834) (lf 136349643374616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644342851) (lf 139103053766869)) (node (node (lf 87421711769747) (lf 16711950529) (lf 87421711769747) (lf 87421711769747)) (node (lf 434227) (lf 123159530176596) (lf 434227) (lf 434227)) (lf 128106595147973) (lf 15369789635)) (node (node (lf 53330676293657) (lf 3211569) (lf 53330676293657) (lf 53330676293657)) (lf 35737953443865) (lf 5302214727) (lf 57731273498665)) (node (node (lf 56627600613411) (lf 3309923) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 972894631594852500) (lf 15906726061)))) (node (node (node (node (lf 1597587) (lf 69826438291535) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 3342701) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8523358271) (lf 51133398278219)) (node (node (lf 99516339658901) (lf 16712016057) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 69825364451407)) (node (node (lf 6241394717) (lf 3178765) (lf 6241394717) (lf 6241394717)) (node (lf 11363464596172608782372) (lf 138553095848026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 2886000675) (lf 3162431) (lf 2886000675) (lf 2886000675)) (lf 33539064487963) (lf 1513262256791076940) (lf 15638241481))) (node (node (node (lf 1679517) (lf 140203773485263) (lf 1679517) (lf 1679517)) (node (lf 128105521160329) (lf 3539321) (lf 128105521160329) (lf 128105521160329)) (lf 140200551866543) (lf 999920078253867210)) (node (node (lf 18143619768341) (lf 2089087) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 125356808634426) (lf 11879702695) (lf 11879702695)) (lf 1026932878649893058) (lf 53332690051153)) (node (node (lf 2214846491) (lf 3293461) (lf 2214846491) (lf 2214846491)) (node (lf 846777897163571348) (lf 139653412798566) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 29139809902627) (lf 3162443) (lf 29139809902627) (lf 29139809902627)) (lf 102816351084699) (lf 12470404363979179180050) (lf 13355938164705535475786))) (node (node (node (lf 1812127763) (lf 1908945) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 3539327) (lf 102816082665643) (lf 102816082665643)) (lf 11806208974138999439392) (lf 53332555767837)) (node (node (lf 6789122479188201341064) (lf 2089213) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526761) (lf 139650862661696) (lf 97318524526761) (lf 97318524526761)) (lf 126457663250626) (lf 6913040483)) (node (node (lf 14966579355) (lf 3162407) (lf 14966579355) (lf 14966579355)) (lf 4362543145) (lf 14027432133) (lf 135805726941351)) (node (node (lf 125906229436579) (lf 3178845) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977629) (lf 119311307530437) (lf 68726792478821))) (node (node (node (lf 29138736029715) (lf 17114800375) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 102265856147496) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 123709890928845)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 483379) (lf 136353669906516) (lf 483379) (lf 483379)) (lf 128107668906183) (lf 15504007331)) (node (node (lf 123705863954589) (lf 3375413) (lf 123705863954589) (lf 123705863954589)) (lf 106115288703145) (lf 7449731143) (lf 66527500738633)) (node (node (lf 6912532515) (lf 3457381) (lf 6912532515) (lf 6912532515)) (lf 139100906021021) (lf 136904298930389) (lf 139104127639757)))) (node (node (node (node (lf 145138219417609) (lf 16040943847) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824421) (lf 3342703) (lf 97318121824421) (lf 97318121824421)) (lf 4228341791) (lf 12765570287955624935450)) (node (node (lf 810733705035423890) (lf 2072701) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (lf 11953940561512800755778) (lf 123710025195727)) (node (node (lf 10805813403) (lf 3293453) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608667668) (lf 128657893703776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175328513094859710530) (lf 130307497681093)) (node (node (lf 87650737709102135901454371) (lf 3440961) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584834534455803985946) (lf 15101206735) (lf 128108474212521))) (node (node (node (lf 647199) (lf 9372022478413690945710) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 3391869) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1144019871287689374) (lf 999919527894007962)) (node (node (lf 10330428896601853558792) (lf 210015244501054) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 1585320401457348640)) (node (node (lf 2080595991) (lf 3490073) (lf 2080595991) (lf 2080595991)) (node (lf 4228325415) (lf 138555109113976) (lf 4228325415) (lf 4228325415)) (lf 5167996997) (lf 13208364209916567371846)) (node (node (lf 29140078370853) (lf 3211601) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844155546) (lf 14698569923) (lf 131407546245323))) (node (node (node (lf 5570256915) (lf 1071986469257216176) (lf 5570256915) (lf 5570256915)) (node (lf 129205167038635) (lf 105563317338136) (lf 129205167038635) (lf 129205167038635)) (lf 12953575609) (lf 68725718556701)) (node (node (lf 7969822190145161576584) (lf 2089185) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879702697) (lf 125357748158536) (lf 11879702697) (lf 11879702697)) (lf 57729796874309) (lf 7181492323)) (node (node (lf 8191210140627843104918) (lf 3522857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8120639529) (lf 15906480325) (lf 9076870068535266394278)) (node (node (lf 125906229502117) (lf 3318163) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810925) (lf 117112149942421) (lf 68726792478765))) (node (node (node (lf 29139004497941) (lf 2039929) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 1376296) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 120409073901723) (lf 3260675) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550840499) (lf 1835104) (lf 12550840499) (lf 12550840499)) (lf 114912455598217) (lf 1876069)) (node (node (lf 123705863938201) (lf 3506485) (lf 123705863938201) (lf 123705863938201)) (lf 136901614280873) (lf 14966989007) (lf 13282128667113555558440)) (node (node (lf 127004935774371) (lf 3408231) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 136903762026649) (lf 15906676909)))) (node (node (node (node (lf 11275534473) (lf 17114718439) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222823) (lf 3424627) (lf 101716705222823) (lf 101716705222823)) (lf 8523341871) (lf 122610379350219)) (node (node (lf 1677910035) (lf 208915598639164) (lf 1677910035) (lf 1677910035)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 10805813397) (lf 3244303) (lf 10805813397) (lf 10805813397)) (node (lf 103915996995749) (lf 126459138850916) (lf 103915996995749) (lf 103915996995749)) (lf 129206375243971) (lf 130307766132901)) (node (node (lf 15235063971) (lf 3195205) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 15101206729) (lf 136904835670185))) (node (node (node (lf 1695903) (lf 1958121) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 3506557) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260913) (lf 68725987057755)) (node (node (lf 119307280507029) (lf 17114783935) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 1572928) (lf 16040583343) (lf 16040583343)) (lf 1468229558850871362) (lf 15101321437)) (node (node (lf 6375596055) (lf 3277083) (lf 6375596055) (lf 6375596055)) (lf 1396146674166186006) (lf 7315529805) (lf 13208364209366475784230)) (node (node (lf 10773132750418941878306) (lf 3391829) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738222026805) (lf 51132995624981) (lf 131407411765419))) (node (node (node (lf 14161191059) (lf 203416228479026) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 123155503644696) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 123709890977997)) (node (node (lf 50031738740763) (lf 2072801) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953460909) (lf 138551887888456) (lf 12953460909) (lf 12953460909)) (lf 12101532530700077023240) (lf 7181459491)) (node (node (lf 53328528793625) (lf 3260715) (lf 53328528793625) (lf 53328528793625)) (lf 66524816023605) (lf 5436465227) (lf 9076870067985174806694)) (node (node (lf 1026919682631049378) (lf 3440993) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115557187765) (lf 121510330671253) (lf 13429788191944845393964))) (node (node (node (lf 10182836931263069331474) (lf 206716307046456) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315365933) (lf 126455112319016) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 9298167940976811278492)) (node (node (lf 981886983818403986) (lf 3449251) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550824083) (lf 2031736) (lf 12550824083) (lf 12550824083)) (lf 119311039013001) (lf 59930162520101)) (node (node (lf 1008911880453079196) (lf 3424567) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 136902151184537) (lf 14966972615) (lf 128108608659625)) (node (node (lf 126455112851618) (lf 3342697) (lf 126455112851618) (lf 126455112851618)) (lf 9298023808194401632412) (lf 1117015867454554312) (lf 139104127590573))))) (node (node (node (node (node (lf 548899) (lf 61030076833839) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 3195245) (lf 26940786663433) (lf 26940786663433)) (lf 69823350956091) (lf 1794139)) (node (node (lf 99516339626131) (lf 136905775456473) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 102266661453876) (lf 15906218155) (lf 15906218155)) (lf 46734412128323) (lf 53332690034719)) (node (node (lf 6241361947) (lf 3178761) (lf 6241361947) (lf 6241361947)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (lf 8560262142083443769480) (lf 13134568226422340206660)) (node (node (lf 2885984291) (lf 3522875) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 53331750412361) (lf 136904835915945))) (node (node (node (lf 630829) (lf 140203773485287) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 3449251) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117051) (lf 122610245066907)) (node (node (lf 10604445847) (lf 16980484285) (lf 10604445847) (lf 10604445847)) (node (lf 7449468967) (lf 1523770) (lf 7449468967) (lf 7449468967)) (lf 125908377215173) (lf 1144037465621381278)) (node (node (lf 14832607389) (lf 3195157) (lf 14832607389) (lf 14832607389)) (node (lf 101716973625493) (lf 128658296356966) (lf 101716973625493) (lf 101716973625493)) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 15235113123) (lf 3342663) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 5704933395) (lf 59930565173323))) (node (node (node (lf 1812111379) (lf 1941737) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 3441023) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568160) (lf 68725718605853)) (node (node (lf 101715094446217) (lf 140203773386943) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416605737) (lf 128655746220096) (lf 35737416605737) (lf 35737416605737)) (lf 113263121064130) (lf 15101272225)) (node (node (lf 14966595743) (lf 3178789) (lf 14966595743) (lf 14966595743)) (lf 3825639465) (lf 13758980293) (lf 135805324288167)) (node (node (lf 125905424130211) (lf 3391835) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 1531270608053633044) (lf 1062978719843958954))) (node (node (node (lf 14161240211) (lf 1859763) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064422562) (lf 138548666662936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 121510733455517)) (node (node (lf 102815008792731) (lf 1843393) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 110514274869385) (lf 15369789603)) (node (node (lf 10625612834976808796184) (lf 3244337) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 66524816023593) (lf 6375989323) (lf 66527500755017)) (node (node (lf 3154452519) (lf 3375461) (lf 3154452519) (lf 3154452519)) (lf 103916399665309) (lf 990909030104334484) (lf 139104127639781)))) (node (node (node (node (lf 1597603) (lf 69826438291503) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 3162479) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956079) (lf 51133398278171)) (node (node (lf 117108525703317) (lf 16711884985) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 1474612) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 69825364451359)) (node (node (lf 4093878293) (lf 3195149) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608782356) (lf 139652607492186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979639883) (lf 13134568226422339960868)) (node (node (lf 3422871587) (lf 3350935) (lf 3422871587) (lf 3422871587)) (lf 94902964506261946789871642) (lf 114912858317001) (lf 15638241449))) (node (node (node (lf 1679533) (lf 140203773485231) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 3187075) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866527) (lf 999920078253867162)) (node (node (lf 18143619768329) (lf 69826438225983) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (lf 1026937276696404162) (lf 53332690051105)) (node (node (lf 2214846487) (lf 3227927) (lf 2214846487) (lf 2214846487)) (node (lf 828761849185206420) (lf 136355146301546) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398212802) (lf 61029942616163)) (node (node (lf 55528088969251) (lf 3195211) (lf 55528088969251) (lf 55528088969251)) (lf 7010609527555859234970) (lf 14698586323) (lf 13355938164705535475754))) (node (node (node (lf 3422740499) (lf 1908913) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 92369177608216) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421881) (lf 68725987057741)) (node (node (lf 7969714099905612644488) (lf 2089209) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751783085) (lf 116561655005256) (lf 106114751783085) (lf 106114751783085)) (lf 1646665) (lf 7181475939)) (node (node (lf 12819095703) (lf 3211559) (lf 12819095703) (lf 12819095703)) (lf 4362543129) (lf 14832771277) (lf 131407143297191)) (node (node (lf 99517413531813) (lf 3277149) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311925) (lf 119311307530389) (lf 59930565189709))) (node (node (node (lf 46730922074131) (lf 16712130791) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009387) (lf 105564391079976) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 139103322218709)) (node (node (lf 120409073885339) (lf 3195139) (lf 120409073885339) (lf 120409073885339)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (lf 119310502125705) (lf 15772442819)) (node (node (lf 106113677910169) (lf 3391797) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703129) (lf 7449862223) (lf 66527500738601)) (node (node (lf 6912598055) (lf 3506533) (lf 6912598055) (lf 6912598055)) (lf 106115557138605) (lf 123709622493337) (lf 139104127639725)))) (node (node (node (node (lf 145140366901257) (lf 17114718443) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335525) (lf 3482023) (lf 101716168335525) (lf 101716168335525)) (lf 8523341883) (lf 12765561280206010400794)) (node (node (lf 954848893111279762) (lf 68726792364093) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 10537361557) (lf 3326221) (lf 10537361557) (lf 10537361557)) (node (lf 103916265447603) (lf 136354475212896) (lf 103916265447603) (lf 103916265447603)) (lf 120410416455883) (lf 130307497681061)) (node (node (lf 11208532131) (lf 3522881) (lf 11208532131) (lf 11208532131)) (lf 11584825526706189451290) (lf 123709085556937) (lf 16712016073))) (node (node (node (lf 647215) (lf 1958125) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 3416479) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1144019871287591070) (lf 1810525)) (node (node (lf 10330428900450345598984) (lf 1720444884026638398) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 56629748359235) (lf 12986944728738600452128)) (node (node (lf 4228112411) (lf 3162395) (lf 4228112411) (lf 4228112411)) (node (lf 4228276263) (lf 139654620758136) (lf 4228276263) (lf 4228276263)) (lf 7315497035) (lf 13208364209916567371814)) (node (node (lf 55528357437477) (lf 3342673) (lf 55528357437477) (lf 55528357437477)) (lf 846779546229620890) (lf 14698569875) (lf 130307900137643))) (node (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 109961363914776) (lf 102816082649251) (lf 102816082649251)) (lf 12953575601) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161560200) (lf 2089153) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953460911) (lf 126457259802696) (lf 12953460911) (lf 12953460911)) (lf 44535120437257) (lf 6913024067)) (node (node (lf 1318945) (lf 3162411) (lf 1318945) (lf 1318945)) (lf 8120639513) (lf 15906611405) (lf 8781695141208057757862)) (node (node (lf 810742502202319010) (lf 3342687) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810909) (lf 121510599237829) (lf 68726792429645))) (node (node (node (lf 46731190542357) (lf 25233924200) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315267629) (lf 119858042454056) (lf 7315267629) (lf 7315267629)) (lf 14161600707) (lf 9298167940976811344076)) (node (node (lf 120409073868947) (lf 3326211) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148170915) (lf 1867876) (lf 12148170915) (lf 12148170915)) (lf 128107668906181) (lf 57731139264581)) (node (node (lf 123708011454621) (lf 3522869) (lf 123708011454621) (lf 123708011454621)) (lf 136901614280857) (lf 13893198023) (lf 15638257893)) (node (node (lf 127005338443943) (lf 3424615) (lf 127005338443943) (lf 127005338443943)) (lf 7084401006900703232156) (lf 123709622395033) (lf 16980484301)))) (node (node (node (node (lf 13423018121) (lf 16040911055) (lf 13423018121) (lf 13423018121)) (node (lf 97318121824393) (lf 3252619) (lf 97318121824393) (lf 97318121824393)) (lf 8523341855) (lf 122610379350171)) (node (node (lf 2080579607) (lf 1711436585126035516) (lf 2080579607) (lf 2080579607)) (node (lf 3154468903) (lf 139650057355316) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 12684894365) (lf 3260687) (lf 12684894365) (lf 12684894365)) (node (lf 103915996995733) (lf 128658162139236) (lf 103915996995733) (lf 103915996995733)) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 11476983971) (lf 3227973) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 1008921229322191048) (lf 9150634525732254580904))) (node (node (node (lf 1695919) (lf 16040927441) (lf 1695919) (lf 1695919)) (node (lf 58827026554915) (lf 3539325) (lf 58827026554915) (lf 58827026554915)) (lf 35738356260897) (lf 51133398294605)) (node (node (lf 119307817394327) (lf 17114718431) (lf 119307817394327) (lf 119307817394327)) (node (lf 8781505959783715651750) (lf 119859653066816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 15101321433)) (node (node (lf 6375858207) (lf 3178785) (lf 6375858207) (lf 6375858207)) (lf 1396149973103722518) (lf 6241755205) (lf 128108608643271)) (node (node (lf 10773348923201055662114) (lf 3424597) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311931) (lf 46734814781461) (lf 129207851638955))) (node (node (node (lf 10403111059) (lf 2023651) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 125354526933016) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 50031738707987) (lf 2072769) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953460905) (lf 139651399532616) (lf 12953460905) (lf 12953460905)) (lf 12101532530700077006856) (lf 106993846205060452603936802)) (node (node (lf 53330676293663) (lf 3309867) (lf 53330676293663) (lf 53330676293663)) (lf 31339638497305) (lf 5436465223) (lf 1908841)) (node (node (lf 1026919682631073957) (lf 3490145) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557187757) (lf 990910679573217476) (lf 15906726117))) (node (node (node (lf 10182981046451145187346) (lf 206716307046456) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 90673421238059478307651620) (lf 128654135607336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8338874188302428700867) (lf 9298167940976408625308)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 837768498751226002) (lf 2064508) (lf 837768498751226002) (lf 837768498751226002)) (lf 8560262142083443769540) (lf 55531981545509)) (node (node (lf 1008911880453079192) (lf 3473719) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 136901614182553) (lf 16040714439) (lf 16712016103)) (node (node (lf 126455515512999) (lf 3359083) (lf 126455515512999) (lf 126455515512999)) (lf 9298023808193998979228) (lf 1008925627771322520) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 141841429446674) (lf 69826438324303) (lf 141841429446674) (lf 141841429446674)) (node (lf 57727649128485) (lf 3244397) (lf 57727649128485) (lf 57727649128485)) (lf 4362592303) (lf 52233044189259)) (node (node (lf 117108525670547) (lf 136905775456441) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686309) (lf 105565196386356) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 69825498701903)) (node (node (lf 2214830101) (lf 3211529) (lf 2214830101) (lf 2214830101)) (node (lf 33538930286613) (lf 128657491050586) (lf 33538930286613) (lf 33538930286613)) (lf 8560262142083443753096) (lf 13134568226422340206628)) (node (node (lf 3422855203) (lf 3178813) (lf 3422855203) (lf 3422855203)) (lf 34638710399019) (lf 53331750395977) (lf 128108608430249))) (node (node (node (lf 147339658756124) (lf 131407411994831) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521160357) (lf 3473785) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117039) (lf 122610245001371)) (node (node (lf 10604437650) (lf 16980353213) (lf 10604437650) (lf 10604437650)) (node (lf 7449600047) (lf 119859250413626) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 1144036915530023070)) (node (node (lf 8117414157133615939732) (lf 3227925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103915996881045) (lf 136354877866086) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 8338730055520019054755) (lf 3424585) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 6107586627) (lf 59930565173291))) (node (node (node (lf 3422724115) (lf 1941713) (lf 3422724115) (lf 3422724115)) (node (lf 10994736881380318609451) (lf 3473791) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238779502624) (lf 53332555767885)) (node (node (lf 119307280490633) (lf 1148553160883421374) (lf 119307280490633) (lf 119307280490633)) (node (lf 1369121227842879528) (lf 136352327729216) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 126457260597442) (lf 8302034753247350751392)) (node (node (lf 10671579287) (lf 3227941) (lf 10671579287) (lf 10671579287)) (lf 3825639449) (lf 14832738507) (lf 128108608413863)) (node (node (lf 99517413499043) (lf 3440987) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 12544200348022960848916) (lf 1071985919098699946))) (node (node (node (lf 7748434236364146507923) (lf 1728691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 139103053766861)) (node (node (lf 120407194837147) (lf 1144052860462039232) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (lf 119311039013063) (lf 15772475619)) (node (node (lf 10625756950164884652056) (lf 3260721) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 66524816023577) (lf 7449731147) (lf 66527500754985)) (node (node (lf 56628003282983) (lf 3391845) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 990910679573102740) (lf 130307900350669)))) (node (node (node (node (lf 13020446866) (lf 13503516619794991923246) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826477860678582280) (lf 3285391) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956063) (lf 12765570287955625001034)) (node (node (lf 117110136316053) (lf 136904835801273) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 12913153249393756454942)) (node (node (lf 6241361941) (lf 3244301) (lf 6241361941) (lf 6241361941)) (node (lf 11363446580124630417428) (lf 125359358771296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979607107) (lf 128108474425541)) (node (node (lf 6644097059) (lf 3375425) (lf 6644097059) (lf 6644097059)) (lf 11584834534455804051498) (lf 14027448525) (lf 136904835899593))) (node (node (node (lf 13691617436) (lf 140203773452495) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123428) (lf 3219847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299262110) (lf 999920078253801626)) (node (node (lf 18143619751945) (lf 210015244632158) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040468655) (lf 128655343566906) (lf 16040468655) (lf 16040468655)) (lf 1026937276964839618) (lf 53332555735073)) (node (node (lf 4228128799) (lf 3277079) (lf 4228128799) (lf 4228128799)) (node (lf 846776247694688404) (lf 138554169589866) (lf 846776247694688404) (lf 846776247694688404)) (lf 1679437) (lf 61029942616103)) (node (node (lf 29140078338083) (lf 3342667) (lf 29140078338083) (lf 29140078338083)) (lf 855787295844221098) (lf 14295916739) (lf 13355929156955920744490))) (node (node (node (lf 5570224147) (lf 15638077617) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 12953575613) (lf 68725987057693)) (node (node (lf 7969822190145161576596) (lf 17114800353) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11879702701) (lf 1638472) (lf 11879702701) (lf 11879702701)) (lf 40136939708425) (lf 6778806339)) (node (node (lf 14966579351) (lf 3408169) (lf 14966579351) (lf 14966579351)) (lf 8120705081) (lf 15906513101) (lf 135805189808295)) (node (node (lf 125905692598437) (lf 3342685) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311917) (lf 121510330785989) (lf 59930565189677))) (node (node (node (lf 46731190509587) (lf 17114783975) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234859) (lf 109962437656616) (lf 7315234859) (lf 7315234859)) (lf 14161584323) (lf 123709890928797)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 417811) (lf 139652204838996) (lf 417811) (lf 417811)) (lf 119311039013061) (lf 15772442787)) (node (node (lf 123705863954585) (lf 3424565) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184565) (lf 14027448523) (lf 57731139051561)) (node (node (lf 10847144907794660253730) (lf 3539301) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115557138589) (lf 136903762026697) (lf 16980484325)))) (node (node (node (node (lf 145140367032329) (lf 16040943823) (lf 145140367032329) (lf 145140367032329)) (node (lf 92919941079177) (lf 3359091) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705583) (lf 12765570287405265141786)) (node (node (lf 954862087519248530) (lf 208915598770268) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3162383) (lf 12684861595) (lf 12684861595)) (node (lf 101716973740197) (lf 138553498501216) (lf 101716973740197) (lf 101716973740197)) (lf 129206509478091) (lf 125909316706469)) (node (node (lf 11476967587) (lf 3547567) (lf 11476967587) (lf 11476967587)) (lf 11584834533905444192282) (lf 14027432137) (lf 16712016041))) (node (node (node (lf 148439304618014) (lf 16040960209) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034107016) (lf 3441021) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1144019321196232862) (lf 53332555817045)) (node (node (lf 10330428900450345582600) (lf 1720444884026638398) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819226791) (lf 109964048269376) (lf 12819226791) (lf 12819226791)) (lf 56630151028807) (lf 1585320401457250336)) (node (node (lf 6375596059) (lf 3195163) (lf 6375596059) (lf 6375596059)) (node (lf 1396149973103820838) (lf 139654889193596) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 5436448837) (lf 13208337187768711561254)) (node (node (lf 55528894308389) (lf 3277139) (lf 55528894308389) (lf 55528894308389)) (lf 855786745484361882) (lf 1744981) (lf 131407411962059))) (node (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 116558433779736) (lf 129204361715875) (lf 129204361715875)) (lf 12953559201) (lf 105181121531399715324264476)) (node (node (lf 1269787) (lf 2072825) (lf 1269787) (lf 1269787)) (node (lf 106114751766697) (lf 128656283091016) (lf 106114751766697) (lf 106114751766697)) (lf 12101532530700077023300) (lf 6913024035)) (node (node (lf 35736342749213) (lf 3195179) (lf 35736342749213) (lf 35736342749213)) (lf 35737953542185) (lf 8707854109071898132676) (lf 9076843046387410583718)) (node (node (lf 1026915284316102818) (lf 3375457) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 95507501207548606221221916) (lf 121510599237781) (lf 68726792429613))) (node (node (node (lf 46732801155093) (lf 206716307046456) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 8265136760400524181660)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12148170899) (lf 1884262) (lf 12148170899) (lf 12148170899)) (lf 119310502109321) (lf 57731139264549)) (node (node (lf 864779649745649816) (lf 3359031) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115288604825) (lf 14966972619) (lf 136904835916005)) (node (node (lf 127005338427555) (lf 3457383) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697964) (lf 136904298930329) (lf 16980484269)))) (node (node (node (node (lf 13423149193) (lf 16040911023) (lf 13423149193) (lf 13423149193)) (node (lf 101716168335497) (lf 3375481) (lf 101716168335497) (lf 101716168335497)) (lf 96114251527134608856825886) (lf 121510733439179)) (node (node (lf 1252017190694215698) (lf 1711436585126035516) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 4228243499) (lf 105565599039546) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 1144037465621479630)) (node (node (lf 14832378013) (lf 3293455) (lf 14832378013) (lf 14832378013)) (node (lf 99517816152213) (lf 136354743648356) (lf 99517816152213) (lf 99517816152213)) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 12013854883) (lf 3342661) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 1728595) (lf 1925227))) (node (node (node (lf 13825851550) (lf 16040927409) (lf 13825851550) (lf 13825851550)) (node (lf 58827831894059) (lf 3359103) (lf 58827831894059) (lf 58827831894059)) (lf 35738356228129) (lf 68725718605909)) (node (node (lf 119309428007063) (lf 17114587327) (lf 119309428007063) (lf 119309428007063)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (lf 127007083520195) (lf 15101321425)) (node (node (lf 10805829787) (lf 3211553) (lf 10805829787) (lf 10805829787)) (lf 1396149972701069334) (lf 7315497029) (lf 128108608643239)) (node (node (lf 10773348927599370608674) (lf 3490133) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 33539064504365) (lf 51132995510293) (lf 1071986469458690250))) (node (node (node (lf 12013723795) (lf 2023635) (lf 12013723795) (lf 12013723795)) (node (lf 1053937981860438178) (lf 126454038577176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 10404224882845128286226) (lf 2040033) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 864788446912544936) (lf 1736788) (lf 864788446912544936) (lf 864788446912544936)) (lf 114912455614661) (lf 15504023779)) (node (node (lf 53328528777241) (lf 3522861) (lf 53328528777241) (lf 53328528777241)) (lf 66524279119913) (lf 6376005711) (lf 66527500755045)) (node (node (lf 1368103) (lf 3514795) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 8117540287063797563540) (lf 16980484331))) (node (node (node (lf 10182981059645553156114) (lf 16712130793) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879686315) (lf 136350717116456) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 1826911)) (node (node (lf 2214830107) (lf 3514795) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 2080894) (lf 1482805) (lf 1482805)) (lf 7969930299079227113608) (lf 59930430971973)) (node (node (lf 1008911880453062808) (lf 3359035) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1116998273120764072) (lf 16040845519) (lf 15638257865)) (node (node (lf 126455515504802) (lf 3391851) (lf 126455515504802) (lf 126455515504802)) (lf 1564735) (lf 1117015867454554264) (lf 1957999))))))
set_option maxRecDepth 524288 in
private def p2438535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17026a4c6e70f7d351e1b38878942f1fbc39149039206285c42d4d458012002c3784c5f86ce058c43c86b31447317c5114d438772226a6a0c1b7062534fe3b8887a9a7b0b8c1864d3b8ffe214a69cc19b10d134de3ff87329a6b1dac6568bd49a670ee44544d3182b61ada697ca2110f534b665687069a572e8c3834b4b90b62d2c43d4d2990f2349e50f8903147e323a692c35510f1348e29486329a43101460d4d1f981a0c4a68ec6f110d1265622289019202265268dc8010e6534660b1801106c602da68bc2eb067134563ff8d1383d21cd25a6cb4d13d134463af88749a1f0d3c43d4d0d8eba21d2685c8010e69342631a85e49a0f122c3824d058c92225a681c7cb113134060f4873699ff192c67ec5a30b4a2db267dcb67067133e636687cd091e1c1267bc33717d625ea476ca2f11d933d60b08b7596ea00da679c2e3067133c63d887ad0a6a1442677c7cb16b133b64008c9699d70574204844899d30eec2224ce786b6339617283bb0615242e485802699c70d8443c4ce1879a0d6c66fccd911352d3e5a78a2299bb01dc2e148eb8ed6123438248e991d623a266dca2911fe170a66cca3711f723ec511887899af0f3444d4cd580ee0c32669c037101e247c4e98a10847708ec12086110c1e036406e8cd18a1e142c5b64ccf98021c1a4d5ca2d13550fe62368545095d0fde1fc802907ed33362d6862c99971b2c3668b2710262cb2664c54f0a961c82663c81f198b07dc3a94cc38aa212a2660c551095d32fe36f8724997b0d7465dc011016d32e665c8ad50ede29ea65cc7610ec629ba65bc68316112e0e3348b82996b13043a84bb9903e2ee2659c77f0ea532c624c8724995f0d6c43c4cad974621d2655c2d7046d32a65108874994f2914652cc4910e926a650a89a899471f243904ca183be1d6a64fc4a50bcd327640d8752993730145104c99851600ba64bc40b1161325644b8c9397f628c2648ca37112d323e20588b2991b0a2c1964c8b97ae2792644c1d10f1a1c8a643c6e110d1321604480f500cd320e0e8878d19031b843ee872298af157c62b4c7f85e60f6c194492186d60b7422c48f7806e23dc4904c7d87860e4263dc8650f8126ee4dd8a3513b131e642c85c498ef202c4574c7585c60c3a639c3e7115131c607a83b698df1fc401749539202254a636cbfb13c931ae252872098a31fd46284c69969a25ba633cb4d13793196365873698c72fec4eb4c61856e00fa62fc8fb13b5317631d86b298b725b44c84c598d0e1adc62bc561115d31564c383d892db28d44b64c538eca21ea4f3ca3513cd31463fb802e989f28a4499c9df12652fae5f588b0989b1294392473b90021cea625c66b131f12842ee497792ee29044c74c4991f6288a49aca2d1269311e5118a25132531163cd8c029887054421a4c41916615b44584c3f85e60ec261ec03701c2246449bca2f126d30ee43c8c3997fa22ca61bc903147e22ca61ac3e7076130ce19387269863129c0174c2f877a226a4a8c971041a23f647e8950985b148c3194c2b89361772614c7fb005d309e44d8c259442308e51a8a329843288447cc63b11f228cc44d4c1f97f625aa60ec42516b9306e34188b297cb2f941064c198ffe1d4a60ac5ad1829305e2928632982b19643164c13861e25d6480897498230b7411a4c0f87d622a2606c96d11f2302e510887891ff23fc4df4c09861e26fc603c9df12e5301651a89ba98070dcc4484c0193d625c25ffc8b117fb287c5fdca41147d2fe63998bf797ae287a5fac63b11352fce25b873297e328fc4818bef943e21e25f6c38f12ff240c4bf4be597ca25425f5ca251489268e50e89a297d31b4c42d4be78b3e17125f2c8fd17c7289c43d4be19206287c43d4bdf90f62e865d0896c97bb24ec4adca0f12b52f6e17283c306152f66171834503d20c3c39b896b17af29044f84bd5891a1c225e9c6cb0e0d2f4625385d9179f0cbc5e6c3ef17970fb401740ab85c628fc522890311f625ac4c7897b061a1114055833897930a541214bc78e4a1c8c2a987f3005d2f1639287230aa612a25e1c57d175d2f064188bbf8afa00fa5dec25b0f8d2eee0f987850ead2ee640e803e976f21b44344bb58d9a1f2c3d54bb38d9a1f2c5ac87ab176328c44feca4113f92ebe15d803e975b14945d5c25b001d2ea612a83b6974f219c1d0862c974b1b944344ba393ce2e8651a8a20973f25f44fbca1513ed2e760f581ed17372d4c0034b9980d2170a5cbc30b172b06a43934b9380be21a25c8c069061d2e3e09283b0971b0ec40a8862c971703d431649eb91fa27aa5c4c48d0b812e1e0f48336970b15543df4b6b800e06e45b54b838cce00ba5c0c2f916ff0bec0074b7d8f821f1c1478b7b8a9200ba5bcc1df0352069a5bbc51d005d2dd648c8b73804e23be477890c91d323a40034b718dda14943e24b6f80f22db60038b6b804e23a4516890a96d30cdc5b3ca1f16cb29044bb4b63922e28b44d84b618fda1fac0174b5f8a461a6c3154b5d85e60f6c1d84b5b882a22c25acc3cd11312d5e2468ad096ab147c23e4b53806e23b4517891896a3246401b4b4f912e2d3647d8a369697285c5208a1e969311c423687be968f07cc3ab4b4583860cb25a1c08f0bc52d061a78878967f07443924b3d96722cec1a9834f03a229b259dc34106522ce61a4834f150d) (q (ReplayFast.packedGroup 6 0x2a0c6808b2a9d0700e435246a38dde0bd4434469f8d4600ec34f4e81907621143df4e7f8b5e1bb44344e7d829e029a73dc6e90ea139e617a886903360ca273bc32b06620bd40eb4e7586960d345264e73961e18ec5814a8f8c762bca4e2c9c5151e225a6eacc010cf61772600c5e3024617725ddc2f70b6221a2516c66114592a3e44c83c3152218ec5474a41811e033a512c00905ee289251ac7271393065c4e44a2f836e2f6a516c61b0cca277c0174a2581122876196832b0516075a4e2c9c5112d286e2f787838f062242507c2e506ae06dc1854a058dc216b424f89e38a4a11f24f0c78f1121277e3df82850f8d274e0b183630895272614081d4938b2aa431d8aa6938706d45e949b78ec630024c6c86d1775009e4c68026800f2634003403793a600da495c9d312551b7650786dc9223283c48848f5941e23d2479ca0f11e5259e507896691e328744784947943a251a496ca1d1259249e50e89269213287448449ad945e28124cbca2f1359255e5178956924b28bc492498b945a262a4aaca2d12a9252e516894a90b7289442d4193944a064a4c2ca351ba9260651a89c492bf28d44c049439482270a13ec99704f9247e4cb8984923b277c4e4485b9436216a36ec9e10db924564f186dc8b5726dc2d5427d92be09f20c9c943032500de48f80369223247401b4027922a009a487c90f004d23d64888026800f23d400348f391e6001a478c8f1000d2ef63778bbc81570d1c0554d4d8ede35323a1c6e90e8539c643c8b149abb018c6ae4d238b6a348a6c1c5b51b0537863658de09c9b1b84726473b8da61cea219c779086530d61798c349ab71d8c6ad4cc78dd6331a5ddc6eb1775384e1408e129cdf0dbc63f4df986d637e25e4c2691791371e2a28dc69cdb058c1ac84449cd7049433e8e69805a0ff2733c01901a53996291862a97d3148c3e24a19946a28645f44cc98a46160250accc90b39280650a8a009cc7392c43c4e61842e140272fccd91a05397620d88b09cb7006406a4e53839e00ba718c9ab0a2137be6f7800e93ff0c2c4b7ca2512dd246651a89fe921b38d44038037123228bc4868e531c6139663ee87bf10a6395e2b78e558a861672729c7d30fa2009a728c24b0579393e25187289c9b1f9c3df85450e41392e5198a209c93052c1d84e479032391640b803e9c87094c0174e418fc21f8c0174e3f84a60eba71ec10f1135245e48b80369c77145c3df4e39850a097a71bc5510e4d38d63278e3387aa226a718c899112e0f541e9864d004d38be15382a5066d38b620e8e2b8d1222ca039c07307aa0c32714c10f0619389e01f8e239702388a712c197075d388e07783b09227009c4e989129c43215438240ef81de003a70fc63b15c123b6476800691df009c477896298f731ec1d74e1d804e1244487899d943a267270dc299052e0cda70cc3b9075d385e034830c9c2b26cc4cdca2f1335384e0cb81da9c2300640654e0f833e06741d74e0d8c76225a519ca3514662262705c5f91121382614083ae9c0f1ffc4634e0583d61b5c39a4e03900222ba5b1c58916c600da700c6831b4537fe12d83ae9bfb0bcc1d74dfb89321c826fcc1d118fd37de09f811302f137d65fb88749be70ee444c4df1948a22ba6f7c0e9076137b625187209bd70edc1d7811716f931be3f98c6e9abb01946ae4db985d610541c844338dbe13043ab4431886600e42184beb946e276c3278db9113527d65f589f49bd313142b8857d10a5379e3398671005d379631b868318bd378e015802d07e937863af887717ee1cda6efc32d0652048404a4ddd955e0ef45624ddb869637661758dd788020cda6eaca1910b5374e0e28722971316845c44dd18f121ca26e7c28907e930060db8c011ab537364358afa9b97002c0068da488f318b431784790a51372636586cd1649245e5168916980330041854dc788da14a2506ca2d14193716172830a9b872e7c19b4dc18f96225a6dfc8130ea136f663385c0937b28944de49dd93ba277c5248c8e93d328944f44931944a24c26d9cdb3148d36ee3de8632934f28944d34db982121aca6dbc6d31002344a6dac089065536ce4fb87329a47002c02e8d229b631ef41db4daf80c603da6d6c7ff0f8136ae1bb845897c3058c35c49f197c227c26d4cbfd115d369e1a78a3f947e22ca6d2c2fd10d1368e65388ae9b4335444574d9f83e61d4a6cecc2510ed366e1dc8c269b330bcc6434d978eee1d4a6cacd2710f9364e43a8c9b0b8136463c58c6a980f1b7c0e8877b0e4926fe4df8c070619363e23f85c09b1b10144584d8b8d9a1c1a48dc91b006d2fe65fc88749b13309443a4b538eea1c820f2c00703ca2d4a51fcbe1147d318e63186b29b0f058c3598a2310f936164ef89dc9b07002c07a8d2297632ec43d64d8190ce14945b883ab0c651d0e24f87210e8611f26bfc7c90e4535f61e1889a9af71d9443a4d7999b2225a680c6cb1a0135de44d81b71aeb28f44ba830a9ae7023c06a4d719926226a6b7c8971adb324c4574d6b8d6635a644d8d67984627626b2c2e3061534de2598d369abf01a46af4d6381120cba6b0c37f011e0e0a6afc47f0bc535766a288689ab706dc5e947b98f720eda6acc7c90e09355e0b186b29aab01dc1874d53948a25ee512897a9aa329146a7ca2513e935360db830b18022f526a5ca4911fe) (ReplayFast.packedGroup 6 0x3dcc3e08b129f071ea41224f8180f20c42761c6870d1219246be8a3718923e047618a7e9f0318143248d7d146e25bc4de82e507862d4449b8f7f01c201e418885c3035623fa7bfc5a500e2170a7bec35f05ca0f0c5108a1f184625b44af8d7d113233f46e28f4f061a15040d580710b76242c48788f1120624d44aa86d901c209141ca4f578d0e3d5a7bdc86d0eb501be48b8b511e1a23fc66d85c1091e121c485806f11d9121648b8b511e1a121447f8cda890b01d4036890b090a23b27bcc99716a13dce36f86e1162232f64008b1292e723dc4ea868e92e33c3466e88ff8b46169447646af92e624cc47f8971135227ac03b8011091a3dcc65e86af09b93dde37087229ecf067412e4f659eda339a62dc879144225b46048f4f1452361450f8bfb03563db47b38419082e22b449f4c598776316a49fc93f02ca3162104c2e510f228844b6830f00ee01c46048f4f1452361450f8bfb144e23f44af88b111661a243438f771eca245c5a88905127a258448589371e1a059407086b9072e161c0c58015059208227bbc29b05420a941048397041603843b88939121200527bac0d70c593dce246876f0b8221545ea4f7185360a94105491585422dd2231c9850b8a118c48a4f6590f228846028f649edb21e450f8bfb11661a1c34488b1144225b47a7895f180a06ac1728f6d12be30140d981ab036e0b943238f0d0a16244c5a8898510122034150891508c60e3c18485c49edb3d8c7b685a30b823dbe23189849edb23cc478893b123603847b5c2a1072d3da648b8b5112163c3424785c89ecf21e4510896d1e9e287c5fd8c05115e22c43448687082e3d9648b891b16a2242c786848511e23d8e2d2807119b512162d184850b813d8662489829ebf0b947af896b16ca25fc19c8ed900960e427afc2e51e9e0c340388ed91ebe25e276cc3391c5e3b6404f4f5f92be0e4479d838e927f24f449f89171e1a3d5e62b86b092b72914624895b10f22b1a4adca4512de30247a782e514962404521895f080a0eec7a9844307220e3c6e2830d0586061403880e1127224ec478895b1eae09127aec59f12053d6e246870c97bb03845ee82449eb31b3457c4f578b461b6442d4c5b80ee39b462d830c9eab1bbc12887c09ea70eec0ae84449ea301144b3c0e11276259c1634f4f85ca0f047a6c07906193d2e186810107213d263d685350f613d0636f87dd1e813d1e37087e90e4d3d1600884dc9e871b7c7a0c7750e453c8e5108a2b12da257c4808f389ab706dc3658d5b101a3c8a775c6cd10123baa79cc2e5080a0eec79c4f3f836e1db45ef8dc49e7b06dc3864eff94962404521895f148a25bc172840507763bfa79dc2a118793ce61868391088639b4222804501fe0b0c03e892712353bf60228efc9e6f237455c4f358aee371a66dccdb10f13cce346868b1e321b6c4768b51082e3cc640488b09e5f0d7c2d082e5036e1db443b8a21180a25b44c28cfd061e1b3c368807900e223a4485863d1d993cb623f85c484fb18dc2d082e504fa33740d581b3137230144a1890313b2184430786b101b20374234853116d93c36325864716e533f61af8c0985ca3c324e0c30f0b7b21542de87088a1706ac0d98cfc877f18dc2d082e506ba01dc66e89b91382250c4ba861107120c32160c48d137a170213ec0771812337211dc46914862604525823b0db6142c28687a511da23a44858b51077e06cc160827c800f11a460f86cd0da223b4003893f135e059435a85310ab7156c2894f2b8b4616944744f298c8e3c42793c5a911e13c962028365147d3c8e3848b510a7e2dca790c7db004e282a25dc45d09753c7e122895b1251357e0db8d5e9e3b1dc45694d5f93ce25b43848d5f061d3c4e3918f13157d3c6e4008b5a9e331b6478bc5a713093c560f381e317353c4e0d48ce69b5336a443b46398c723c462c386b09e1f1c94390828d03a93c361df81b306153c2e4d5890a9e1336143584f07882a3af2782c90114953c0e4bd8ebc9e031e243914eff861a0e44736844501fe01140958efd81c201f477dc92712713be620a83389def0d0c1864ef58afa1312779c6df0eee21b43a84ef18b5e127c23e4eef90f23b6c50f4eed8dbe1c82775c70716a21f345b94ee98832105c5ba4ee786be21e2772ca0f174232ba771c07d11e624a2770c0dd16d93b7e17189849dbb124c003899e9d933b2406f4edb97f63a1a76cc92d12353b5e7438ed5930a290a769c16511ea2502768c00713493b3e3238ecd891e1702765c93d02c9307e2028a0f183e22ca764c93716a13b1e5a8892500f531663598c590c8e2dd2762cec506ca0d6c5344ec594da0d7c5434ec390f23b061a9834914d1283e1dd8a0e9d7f2bfc579868315e13af617583369d7709343e14eb9962a18ec5844eb784b637aa75acaaf158a10041c844ef89de13d44294eb381220fbc1954eb186aa0d4c5264eaf829603e2756c369002208420bcc14502f13aae637802f1d53129c3934ea7856a0ae40d34ea583ee1d6a751c25b1c821f02750ce410f7d3a7e01e85771d3b1f1c4ef825c9d371dfc3a84e99829e029274bc57b0995342e3698d0a9d173a1c7454e919d223a5659887cb16453a4e0a580f69d232cc47448b229d1f3724746c7cb0e093a2e6478a9e9d131b343824e87882a22ca742caad05d610541c74d019646))) (q (q (ReplayFast.packedGroup 6 0x3a1a7afc14b00cd3cee0a586309e670594797c911128114e635b85390d653c8e28487be9dd7045402b809287130e2457d4e29822a179262cc95f132124fe0f48b268c7b004425dc4db09761372304c8dd156d121620a83bf8ece07a443b8b671d790e261df838887830b9471443bf8d0e1a2434185b7077e29d4585835f1dce3c8c49f43bf95fa19fc3318ccd01ae29cc1af8ee71442257c4f38f8b0d0e1a242db82e51e461054458839107720f0445488dd0fde1f7c5608ac5036e1db47754389877e2c5c58a8389090a22ca1c4cae314ee0b9462c8b010d161a347978b0f1f923e2c7738389144218f4304895f16e63f045a88f6b11610e262d08a7706be0b947738f63144230144b68981130a17043648f3308fe2c4c3f28727035227246e287c50f8214243ff8615071222c262cca7706be2b8c3028fc91dce28844b6895f090a22c46208c590776118a62cc2e5061a0e441c78071026e3cea242c40508c7237455f43bf890a082445984051fb222cc2028fcf1fa222cc1df8fd71612192c323846284131a0c53a8b0b15c22c247b28209080a24fe46e8abc890b3d7c62c88b3080a3f644598405127e12147e84fc78fca22a2242c8b3080a192c3238fc708c701dc1ae88b3082e106445782e519c63e2c5108c0512da0c3c0db81ab090a244c63b88070a16118a49fc8b3080a24fc7e84e29878238a249fc8b3080a192c7e388b3080a105c20c8f8b127d316662c8a729edb15045b94f5f9d0e0b94344868718b229fc5388ec110f210545ad8f631442287c602896d16ca3b6475e8e2f00ee33745a8830f030623fa62cc6870d123d7c1ae8fcb06ba18147b28b33082a31627b2c6870d12121420b8f6c9ebf1a1c3448fcd0d0e1a243028f65166610541a28b5b1ebe0eec7e24f65882a08261af8ee7144225b47b282089fb33f4c5404fd79166101420b84191f8e338c2428a291b0a3d5a7eac7e50e4d3f2e5768aeb1f96338a62ccfc505ca31627b6c07706ba0b946718a2112da3db4187448580ee0d741728ce31f162884602896d061e06ac2424fd391ba29b27e7c8b3080a3f3c7e8cf3715d93f3e45984051f8e22cc202841708323e2c7e4893f9dce28a46c2893e9f9b2bb4575835f10f23f2e7918f3698b70d5c7e2420986be316c1044fc986be21e45d08f4e9f170d7c7c54fc796663f1646e8ac69f870f1444c826f071d3f0620c841716a13efe3eb89c29df30bac77c4fbd880a3eda7ddc087024d3ee645984170832226c44b86b11eae0f1429d8b7496d31d9c0f48b6910ed3ede1de8fb582c6111270fc6491c3d3ece5808b151f6628c45fd8ebf11653ece1e182e51afa21e45108a1f12be2fec1c88609116530f658083c3070a2c5479f8b0f1f6630f44ba8a3d1456271443b87c90eba1d9c3b88b1115a23e4e36f8c6a987b0f0c58a8f3f161e2c047d98dc5035230f451b8c4910ee1d743b3877116222b442528cbe987b0f0c6e281ab03520b941868c09162a3cfc5878b01082e10641c289c51afa1f242a0864516e6244c5a8895d14121a2c7da8c3d1f263c643ec4fb59442290c43b88af0eba3dcc3914c3d92be30f27d9cae30c7e35f451b8c491ce13b2e7ab86b3122e041c765453180e601ac3418f570d622d445b988ed0a62169c3074fb1823e03527d7c63b0d0635f464988b2996f19246be8a37146231245fd8879196e22ca7d6c133009603827d5ccd91af93e2636587630e1130f60228049072a261414f8f9a97db0b941e18fab162a2fb451b8a3112de25fc5fd830d072222c44598c41020201147c4813718792fb617283c31afa22642a08bed1f5204140878391061a25bc4c14fab85ca0f0c36e8fab146225fc5fd8391026e22ca7d5c2e5078635f444c854117da23ec7d48983020a0e427d4c655181b23d44e646dd99b20f0c79f82e51afa226447d89830dba043c4e5cc0d06191b762a082e5078619544e589cf139a24d40138c0904de1f4c4b58975072a28ac07088770002000c02987670dba240a48ac2e51442287c4b6895f17f637141c788b104f224527c7cf4b1f1d3e9e4af83909e970b941e18f4a9f47181417283c31f4628dc518896f12fe2fec18683911166011434480e11272249c7d2807c9f4718147c7c2e5078635f444c864d17da3e8c4598a4514862924498896f12be3614186839116e623d40228f8f136624a40198133025601f435b80b5002216227a5ce35146e28c44b7897f1e9501ce71a8c6900e53e96343868905ca0f0c7d18a37146225bc4bf8bfb061a0e441c788b100d63cea7d1c6870d120b941e18d7d113219345f68b7312262d445048fa311622914521896f12be3e3c1c84fa385ca0f0c40482a1071e1f644c1896f145d2fb61728bec9e2319347884f9d96e63e745a84fa190022c9a7cfc5f314b13e763438f5718ae193476986b69f371e9c1224f99894a1ca27cbcaeb0b5a17827cac4a50bb93e4e6e28c0903562db27c8c49f0bb93e3e1728c09061a23d40228f8d927603827c5cc0d19f93e2617283c3101220341508b1316220e3c373877d1306247c4b78a3d1b8a28bc44c81a91afe2c3a7c3c2e5146e28c44b7885b12fe0e441c781910f52091401081b301c201c41884bed981209bc5f6896a9f0b29dc17283c3162a0d7c79f8b0f1ce2288450f8c2312be2fec44c838f11621f243d182390ffe) (ReplayFast.packedGroup 6 0x107419c813b116542063ea8f3d20ff14f444b507d808a037a83dc41d013a0ce22dec3090b7941e62d685e493131a0c459861107fe035c1d843d987b223d44c4444d865a113419750778692082283ac56720e7117c288507191ea26241eb506f8d3a18aa836c903143d41ae1ed83ae9ea7100c7a95069883238aa833c4490212110a832c1b111fd418e20e8b50a0c307d416882bca0bf06e41e4830aa0bb106c71788b0a0b709643e050598cfe3a2a82bc40b066d415650f905397f6325a37ccc230df2225a695c76d1a551be660289850df21702381c30f0e0617220afc58902be1ae25efcbdf061534ae1af81b70d9a34aa828c5fb01a1413e40e8752a09b1db40db8d2b9a5621da825c15102960eca824c0d10282029a823c2dd046d41160b18445132631246a350439e5625140dd50418ea240fe3ab881f03f140f636786d111d11abe0db86af061d26fe4df85c8a07707a4105503990aa171281bc0d501a205040bd50358fbe1efa4ddc9bb0d6540ce01e842ea063123c2438b6ca05f240c518502d8aee18c2815c14502f540a63eb83cf1141362e0dc8d8a8fcf1fa43f3802ea04f0dd4812c08f0655408e01580290ff940861dc832ea03f1e54283447588ea15c4265501d87e20fcc017501b81da18c280cca371131405e2cd8504a02b11ac2655013858e112a808c1190769403e5658401156940361d88283076d0a7614e818b0485402e61f83b5056638e2804c1d10e45401e1e68357036e27a44b78707200b215c1854b6b83622daa6dfc6e71b7d400e1e987d71131400636882e713093ffe5b98ff69ffb0db463f4ffb8dd23fe6375800e9fef15a409e8b509feb17842f1812518612f2e7598bca9fe70064281471b8e361c742ab4e9d90ca3a727f8c76d10ed3fbe3458c769e7f0d7c79f4fed90261d4a7f5c4a716a53fa634588ae9fcf16843084fe580aa024a7f1c2c904153f8603b8ce31fbf2e841864fdd830a09ac1224fdb831206f26bfc1a91afd3f6603888f09faf260c522838f0f4622c27e9ca311286183a48fc91f147933561ac8cd49fa3138c23584aa9f9f16b432c85e09f9b11cc2ba84c498531fe46144fcb804e26d27e4c35f06ae2b1a7d9c86d0efa22427d7c3631f793eae3278fa5878e226a7d1c9db17d63c444854f9b85360a941074f9384f222627c7c3c511313e2e43a8a989f0f083c106827105913e163e988989a6718d46994f8186c6058c2244f7d83d23af27a7c6d703c61cd27a5c5dd1e7711b479cc54509553bfe77f8a8c9e5f0ee46dc4f1f880a3ed2789c7791f253bfe0038afe9dfb359c35c4ecb9212243a761c16300f938de3708e370dc21c9c391883b0f162d242544e7188fe36ce2d085c0996f035c1ca4c698086027a62dc5ad0cc61782003c00715e5059e7978166832306447cd4c3d92de0c32039c5f913c1001e539800707860b9403984151f5e2b7c3248d7d146225fc5fd839111663104458813705ca28c44bf838f05420e4451b896f006e24445a8895d12763e1c2d288ff01c206ac7c04c1f8e461c9c3c784a8981331a46be4a7598d20c32039c00707860b942db8a750d061a2420a8073068a3d2c7c78a37146225bc4bf830d1dfa0e425f6c5ad1d7d01ce172835d00e61a0c7d24a758b6e10547d788b31486308c1a28f8e9437202c25b8db318ed256e25285e2925735f46b386b0800f001c48ac8d715f91e0e2fc87828dbb21b450d4531880a22ca11dce930c61037679d862a800f001c44988e7047629fc1a280dc87131f74390427d85061f0206ecb1507860b9406e841515d632dc3248d7d146225fc5fd8391071e22c413e88b281bb2c5453f843907860b9406e8b091d721a0c7d78d7d0832105c51b8a31147625bc4a18bfb1b0a2f6c1868c09035614c4765423b800e08ec53b835f0dba18141c48ae31ce23e1420c84171ef91b7661e8fb2871316dc1af860517da106436e427d85423b0a11dcec117e2001c20a88b318821a2443c8f4b078628846118d7d1132193448a42098c923eaa06ec4151e9616dc20a8fa2800f0e24522896f1892001c58b8a77162a0d7c43b875d0eda1d9c5878b110dbe1fbc46e8f12800f0e2453a8a7f1666316c495838914ea2bac5998a7f149236145218981148a25bc4de82e51e9e256c1048b090b4218dc13e89850c1e1844364850901ba036c11d8007165a2c7c3f287c51392363c393495b871224ac53a8aeb14fe2ccc30288dd12b529d65228c4914ea2914624887911ba3b12495c3890b6e307c341892b14fe3bfc5994c1f87123f244958a7f16662c247c58c1f164e316c59985b714962404521895f148a353c4b782e518122374563840507763d4c79c8391071e110c6e2830d006a036406e81ab040e080c03e8d0b1e3d307e53f8a4512de237456383bb06ae307c6e28b1f0352285e3ba86df142d3f1659686cd163d3e2e52589011f8a1014773c3bb1cd924ae1c48a45189224ac53acee7150124ae1c48a4518923f2467185b71f1629d452589011486257c522896f05ca23745368ec5080a0eec6738391071e110c186827101b2037414a82c700fa24ac4b44f8b9f160e227e4c389148a31247e48a811dce2cca7e4c6050b6e0e247e48a7f1dff3f141ab8efe9f9329146248f8b195e3f4a7c5ca4518923b9a1c4c38915e53dae37788689ecb260430b43898712)) (q (ReplayFast.packedGroup 6 0x3efe3b18fbea243207c890478390da1e0a752c6eb1d49450e3779142a1e32094878419184de0642778c6e31de13d9e1588f66a2b31c4c8ac50f7832e43da65accb5007d487e0418066a43b192490dcc2710f948661758a18a42f1a0c3595215879a484e1a18d64a42313140fc8756a41f01a42e4520d935a2d42905c3b921e5482617c886899eb057467a52078d0618ec358520586160c4c174807ca407371c3154d558012024a4a8c01112a23552900c00b01ed32464de8c90a3ff19246bc51fd878642328fdc3471aa947e624f85e4a3ef0f3420580ab191d47d63438c76a3e7023c8f8c371065947be1dc8e62968f13145a351ed878622628f5c36b065147a64378868a3cf102c88651e584ee09cc10551e38eea1d4a8f0c19f03f1477e0cf8868a3bb06540fc515d8d9645728edc19703ad47662f885e0a3af096c3e051d5811e0cba725ce4b10e940661e690072031388660289e71c41474e2008d16a3a30dc42f8808f1cb5473e2008fb6a39b058c1e6844b888a112c14c82c69c4338842e051cb85c60cea8e4c09d0169471e1e78898a38b1b440c18706a38701a483c4cb390de206c65951c1922e46fe40688b1054646aa8dec9e70e0946ee02c8868a373002c04951b79ae222c28dac5f31f6546ce13a827b089546c62a0853b0d7146be13982c6a35b1b3469651ab8d961cd286bc35921ad46a63e586cd1a061c1c8d3c3b903520ca28d2c19503ad468e1b28ff0a343102c365876303d227d439a519f8fbe22a28cec8850bb9466e31d8c9523331a0c6475197821611128cacbf1115d464e07a8ccca323002407b4df38f9237ca8c7c3d1231b194c44d518b8ca212242e051898df2124a8c3c5b310d12e2e2da8b8aa30b072c1975183881a20344584ca3948a290c4de8c2319461702633cc67217946061de8898a2ff0254197517d879e110a8bdc5250c5531e61b08fe100ee31e20adc15b0d6545e623b84caa2ef09d4221517590ea2e8c384517381ea0ed28b8c7cb0e0d45be1e1830ca2db1f5444b4e3d92da308c1ea8e3d062545ae0418602a2d3367444b4fcb9f9616228b3c63f112d4596864844498c7058c631516388e212ba8b0c0f50c61457e0ff8230a2bb1924246870513d628e444b515b88e212aa8acc4712201455e74c8066972701845c9515580d2336a8a9c3cd1cc53e462d78f90994711fc65188968eb321743ac515181a6035402a80a6a29f023c2f0514d8e12215c18750158a0a4054283514b88e61efa667c76f036e333c507514987ce37f279ccb491e71451e55a8db7155d45160918cc3001602528a1c25b0f8944ee1968329024244ea8a0c2f3065244fe1f183e5005d44f617a86e5065a0ca439187250242154c89dc28f005d32063ae8c80a27310ac12c882d226f231c42e87c0a26b09641d782bb0f8144ce3c28c02a26321841d883b7024a0a0c017512f86e60dd400d491d923a2922896c6e50e4d44ae2aa8125005d3c9e2d38f26a2530bcc8125127822603e2700c68310ea288450f8a291c02364c4c08bfb1b0a123c2468fe711663d5c3588135054e2d8a764c6170c1e04d40828ec8a24b179438f832ea24727a44b790050e1144863c0911f83ea1d4a683c7d51a0d447678886b10d6616140848b74a237336444d86ad21390a6e4588c41219a0a6c5a84dd79592375c559511985ee1b9c43082f5001e0bcc74e84730ea21d6c88bc78103f1445686282ed11e1444e0138a0b0fb1444637d9004994310545ad83370ffe3282887c089012203e2816c5ad205a3332886c2e306860cda885c1612213192c35944758a0e11d428151078242024a882caf71efa2a92874c4f5198525c6196805b1bbd0f2603b816321d20f2405b8971120e005a881c12502320eca70ecc23130a225c71a84610c9a192470e51018aa612aa87fc5f1012543f62f880cca1f71514293504586ce411287cc11701ed23ee522834f11f543de140825ca1eb046407c50f386920b8c5ef50f18dce21bc3ad50ef86560cbc1b981d691430f344504b6b891e121c5b54b6d8d9643ac5b690ed21dd2db65e989c316d943be78a8b51041609d45b950ed83ce3dc439a50eb836a2db60d68b6ca1d306c4173830e9937326c2e24c0998122f6a873c6e71052416a1e4c3c903720c4a872c2c5036a082a871c3bb05ca26da870c68d1165437e4268458a1bb200445850db8b060afc42950d989061b3c38450d78c92423c42c8cdca1ab103c5ba50d38c5643462bf87bea19f20ac34d88c6a19b04bc09888b2a19720ec46350c998462642863c2e913090a5e1518296831b06340c1830a852f0a5c2214fd58dc23f52862c2ef0b4a26122afc6b90abe1622861c04316d940e6246903911d543061f3832ea17f18fc44d50bd8b4218fc2e150bb88560eba85cc3c9061642de1388442a16b19246be50b38c92335a858c7810ea542be4a381bca15b15a439950ab944242a66118cd6a14f0aec21a50a584b210ac1db50a3879a102c1718343148a292c850c96f12f6240418583370406427e1e684429e9b0f2c7a6509d90f2311c2224ce986861004674509b8dee21da84cc7851121425e24388f0a12b22cc6208972a127168466d5091984a2d02847c3cd00ee1924186896f146e335a357c0770d5d423653a8898a11723fc5a8508983f21d6a843c807122d42162b38616a107) (ReplayFast.packedGroup 6 0x16b4578886710be218c70383eb15fa226c31d92f29c0f003c637802f24fa07241418af90e463d0c0d383b70eba2bdc0ef8eaf0da6381c39a520b8b6216bc00785ad10ce218c015802d1fd63aac57b81a9032e072c97792eb24162a3297dc32f25f3443454652f78052093c975c3af076a10b407c527d84b61f048a1882b0a4d47061ef83dd005d449e3bc8cb48b9f218c39384a70b9e22a487ac3eb1d530fa40174e1990c600bc6148ea88f43386457f85ad15e21e849788a1f17f6289c4fb8a211232308c2d8886710c64bd457e91c1077243d41da83af02920ffc07c912711623104459802b01fa1ffc33f8bed0d1a49f457c86cd0f96370440486430c0e245c3d7826d121549f62d885af001e16b442f8863177a1f04944927d0bd22b3c422876b0ea24bac57b51c19a06226444d8af90f921f5c3ea86450f82242c3ff8813116222bc57b813d0d161d7c8e052f595fe16b446e88db1576457675f8c8e9c333864887c8cb15f938663d092f11442308c2d68867221e2084411915d007e22642168e18a21f2bc443192f715f21f043e492f48f434bc45108c230b6216bc00785ad15e2096c57c87a115fe443c57e92f78f964bd670692f391a62bca887c7a111962bfa764c3291ac20cba3d0c5b10b5e003c12d8af90d9a16b4578819d049e4bc450f8bfb144224644c08c2313ce0e1442f859f10c622ac48192f30ffe201c400880915ee1d4c3c08a73221e2bf46f388db108a2bcc75f8c7318362a3482682e90f423b22887c8630ffe16c42d7800f033a217c12d8af910022bdc3ad87530efe131401d8acf0f0229cc3ae88070b5a065c43385b722e2340c93b81b7077222cc54683ff187e443c19752f3915616c42d7800f04b62be436682390f5a22bc3e58bed11b62bf25d8c6cd1a061f2c5d84c4da5de2bdc3ae85b10b5e003c431819503e629cc3b6877115ea313456752f1a5da21e2977c75d0b6216bc00788630eca1d9c3af8acf14e62bd40e28c4ca5db0d245468341069e0d5455d8a5907b644a2975c5b10b5e003c12d85cd10ce167c43192eb0d9621d45108a27143e26144fb8bfb23560cd445852eb8d961ffc3e087c90fbe2bf443a8d2d144206a4611898511320ee4180832f15194ba64588c4119a545de13d9176a16f09dc85b52e786960bb40f09056a5cb03e4017814907d24b8e12783aea5c30ea494952df86820cb476052dd903200fa96dd2db0dda1bbc00752db8f7e1f1415a8e44a5b3020c8ec52d7a5ae29e43b38b1aa5af1d7c3b68a7aa5ab2c843b68a80a5a709ec83850f5876a0ebc0a490f4a5a3168c2d28b9ca59f1d7c0dc8bd304f60c2a966c77f103a130433c52cb8d961d7c38252c98fbe1f0a963c6650cc200ba962c8670b5e16c419692c38386003a960c08f023a047c81288670bc14afe0478bcaa2e31b348b852bd8dd2003a95dc6e5001d4ae6146832ea56f1a6c95ac69d007d4ace43192b18aa615542f252af83a24024392855322754ab60f48b10a557217442f928e979740941968bcb25530a2c953c12507f54a96147828d06614a8e3248dc0974b2194431885d174a3926371800e98ab2d843e04bd783a20cb24bac1192469254e0a88e4884e70d140f487630d9606dc38489e513de2f5c5b2895312ea46ac39b8337067643b4105830b061e15ac09c82730876043448b8c54a543218443287571cf60ae40fc529f8bc217942f484aaa53b19ac337802ea53735448d552998cc218c294bc7c50f7e0ad412e52958f7e4a543e148c190ba23043df52958dde4a4e159825ca523048c195528f894a3e54390872518021554946c28d005d42664369098a51707a43b487369ebf2194431814f1ebd4a262ba84730a4d4a1e006852104bd4a1628e802f0cbe039c316528390da1e143a9528185f2003a93fc831118d38063af86370b42380291ac147246949f642386c6a4f71b2c47552798ed6123426b52778d9a340c3e58dc110121c1c683811104ee23d45b989cd16a21a243468654a4eb1de43a9527381da0ed2938c801152d489e3cc9226a4df0ef485f494b9296251283ec6150c1e04dc83e526d810e019a935c239052149a60ef91aaa4cf10a4213803ea4cb13d43ce5263829a019a930c37d1cb5497e20a82eb067d4976050800ea4b73bfc5425259912e324c647525784fe0b7a92acd8d19264602929c1f3046535b66b68dc0a4a30a2c1d7524f92162554121524da302492e6498530a49320048d0524797f6250c45988af0c1e0a9c2b38cd2a48b1b34746524385d62a12920c5470a5148fe8178896a47b2aac0db8a6aa477053421752398c6618ac08c80f6a46f00a433e523580ba03da919ca87149e2a148e7c34d239d387e70f8ae30c7e2c02918c5a303622dba917c255075d33761fc86330c5604642a8867c9377058c4dd8cdca45b04841fe522b8996140c282854b095d48a600c8236a44f006411a5225857200fa911d08f14b145763e5881515f132861758ca09fc31d848ae46af86ba1aba747c3611fc1001e17f80069b171e7c74747598f9e362a3aac115005d19e63ac87548ceb19d40158678a22b215c88a46af8ede1aba71bc7dd1c6d001e4558006a09b0d7c8265221870a3a2a6c3c3671b0d438e1ab90e2a11f0d648474feb8fe23faa4e1c76313853a7e2bf8e9e9d5b1dc47564d1b8da6346a3a1c5af0e85)))) (q (q (q (ReplayFast.packedGroup 6 0x21d457d537396b2225c55c93718c922afa9b7c62b0b5a12bc256854b09c616029b6c3eb005d4dae2a584a8a6d303b409083b4a6cf14ec9695365805e1474750536385e61f043f08e4124e744fc9394147829a051c1db5361856e10d29afc14700ba029a9aecb290c7e2c124f8c75f13e246aa8bdc5b322f51046208841316a14d6e0e8836b06614d661b08c52a6af079c9aac8050e693f8e0f18fe2a6a70b743c08234a6a312344f38c0519f248c65ea8f7f0b9248c42e050c185e643029a7c5ad205a4d366e38630a6974c1419749cb8bca01a44e553498b824d1e2d08af0a68b1254280854308f94bfe0178bcd25fd494e0e19252a6871e3495753418bd24cb299fc2f112054cf641288c6a6774c14434533985ee003a99bc86506594cd636f877b266707145e25331839a0cc2997c6df0ef61d4a770c0d91dc136f62468dbca24f1b7c893532d8dbe1de4947532b878647b4994c91f07214c9e079803ea64b25a422553238bc6300404953218d7a1aec2ee531f85a208b2858c81b21614c7629287bea6370f3422253198dd62ee43ad4baf8afe05445d75317928e243a98ac525252d3dd661783910c6a3dd2989c82b118d313e6118e0c81670da4008887d189e02ca988c57109894c3e2f6929d0bc14c360e5832ca61730946175051803e4142362c01f01a2032c36285faa50b1a5c942530990324c1e1698852833f067c0cc8230a60b0bdc981c2f5001d4c063e187bf034a0972843c809210d4bfe045832aa5fb0f9c639832b0116314297dc63f0c294bde01792f5909a2114148509fa13e18b2979c5ad199a427e31580ed16ed252e1e6829708860c2c85c820303de252c0de509b88161cc436a909a9edb0f344c98a37148a427c2228b5919ae09d414d810b1ed94bc643187c713be3d9a977c5b325db16d400752eb87d238fa861c355069e294a84dc3cd06860b8c4588a451486292c4b7897b1846240419b833919ae2d6485c830d031a043c2a090c29d5f0a0c1304da1838a1c9247cc41511f131364008da11a1523e62d68eaf15fa313455d83bd11f2172c46f8afa91f322ac5788af31d7e22cc47c8a429deb070c1944eaf8b96235c57d4d9d8ea63bd43ab4c4d8b96238457d469983961c9a2e5cc4d0d322bfc2e58aa5082a172c5528d9d143e3abc0ef8b651d793abe6ce8a1f16ca2fec510869915fe172c552885f0b3e218c70c87ff05d6105484183371c5e26143988af725d21d4c366877515e938665ad8afe9b3b313443c4d65904200fa626c3410b6216bc007886706920d541a98a8d14b229cc0478b448d3323544698abb1aca1a6457e85cb154a0ef42d68af115e62fd46268d9c993b10041c74c4d90be218c3ae92ef189a327457b4d658b6216bc007835b06ca2a3453981c31ac9095e12b803e9acb219c70c47a190ce071c1f8832e8d33237455d869915ea16b457885cb154a16c42d7800f10ce167c4658aff11b610145798c1b148a25bc62491a314e61e846b28a8d10f238661a08367065a023c52c4d65989225bc172835b19ce426c42d47a18352070c6738a8c8d33172c55285b10b5e003c3d081c503961a623d0c5cb154a173c54688630fde232c3918aff0f1a236c00346999196236c77f45cf8b9e0fc41f98e188b9f219c197927d0ba230a445445cb8b5a2bc443192f11442287c611896d13022fec3d08af50d322bfc2e783b90b960ffc1cd88b1188222cc97a87ff0d1a2bf444c889b0f92150432287c115f21f4c5bcc80916e9172e9788a2112da260450f8bfb0f422bd434c8aff0b9e0ee451389f7184616c42d7800f10ce218c2e580fd07d6045c57e83b71132226c12d81970f92150457c87231e861f4c3ae878d15ee2dcc53988011a16346c86e88af03ce3fda2e5d2f1144225b44c08a1f17f61e8457a86990b9e0ee42d68af118464bb42d885af001e219c5bc83b725ea03e47578afd027e226c31a863b15e6172c0d481cb1aca2a322e5c863178e212c2e54b7990c64baa2e7caff0b6216bc00785ad10ce217c43185cf16f20ebc975c197049e3aaa5bcc3ff11621ffc5bc920b876a052407c45cf95fe16c42d7800f10ce217c43180290b9e0ffc45888b30ffe19fc5f688db253a2bf45bc83b50292044c90581a903962a34975803f0842485455d52eb807a239421a520b90ce218c0d382b725e600fa5bcc25b033a2be486e92ea8b9f16b457885b10b5e003c433885f10c60ebc1d88e0f04aa096c0cb811901ca044c57c803f0b9e2bf45bc8af325e615fc90545cf8fde173a979c5930b95482e33f857b115e1d6c703c80115ed172e43186c70b961c9c422872496f3219c2cf863b13111a663d08af525e228844c085b10b5e003c2d68af110ce217c2cf920b16f24bdc0178e07075e0ec412a80d701ca232c01f8afd1042231c33f8699151e1842703c7a115ea482c43385ad0b6216bc0078b7925ee00bc9788a2112da287c1ff842d084a10ac01f8abb1042381c0d481cb151a232c90983cd15f9381e5b285b10b5e003c433885f0b3e218c703825b033a2be493e8a8d05c6240c36992eba3c62bda93ec86701220cba703c3b5034e04540ef92fa96f31e8457a920b25e2287c5b28a2112da16c42d7800f10ce218c1dc913f151a381c1ff839b084a2aec9098b792219381e1dc87a115ea482c9788a2713ee288461185b10b5e) (ReplayFast.packedGroup 6 0x506c6d39129229e0dc49324da78eba11fc9df867f274a2cdc6d38ac8a74b11fc9df867f274a2a745658e951672454aa0dd41d28362cdaa0ed0c3280e4fc450f8c371d2150063bf9400a833291462493c8a803503469c823b282600fc375940b08564d3c1ce88a90b5a371c315867f05f21084006847f095600b4a0086bd035219fc2d683ff0eba1e040ee92f78bc2023ca0c8b3325ee2cdaa0cd419276e506e61c9406a8332c7c59a8b2d116631b48b8540d9a7208eca09803f05660aec2d6940d0dca1f046e3862b282f22fc218941591ca1a92a09c15102923332a08cf051f5d4f569c893ad11664f54522540183520ffc3ae878103ba239c2279395280222cc97b8a45163e2cb459989e922e15036a06940f8dde4fdaa06c039047616b40068009269e03dc9f1802b1f434f84255423b9a72003411d8fa10dca1c74a05803f01e605443178dc70a3a4f72a05c2f9056e502612a81a6a80b10aca01c42d007d3e8611d8d39001a11fc25783f9095a00b42718fa10efe1e540a8803f0856108412a8c6105f2500c6399405034e1e640ee5407a18621daa02c86311520e7431854038f321d741ff9143277e19fc17c93f30352069c4318631073a4edc4598a4518924f2443b834106514ede59b8b23276e4fa2a00cb2316624e0c59a4fa1a2860be41ff937f0c5e18ac07983a910c6217c01f8c61057610ac0d38ea503521e547d053ff94f22c6c58e93fda1ba4fee6a88db6a7db29cc8d18abaa7d32a0c8d18aca8477003400493e910c61c3c25783f9005608ec31553e99a724fb43c593e8a7f33bfc9e48ab0a7ef0aec15987c0a7df2a0c59a8a9d06be2a0c5958b6916694fa669c93ed09c6003423f84af07f24fac01593e9001200fc07b82bb0c5e1efc9f7863110be3a9435293f711c610c29fbc8db03520ffc7d0c75d27224efc8ba8fa0a77f4efc59a53f5a3022b2a9f9d3910cfe1d747d0870913ca27ac5fd8a2711662a0c56591a316693e867d08b22a7e327944f58bfb144e22cc43b8b34a7df002407b88bf0c5d4fb600684ad09521b9438e802b0a8a4fa69f493eb82a2052431753e9801200fc63080f7056618c443381a6a7c7045407b4d39807634e401e93e3086d4f9e77f8ab2a7cb2cdc5978c4d16514f8e69c803d00764f7a9f0c4f50bc131f61728c7ca3bf21bc8ef875aa7bf235421753dd8f1612a29edcc9b10e94f663698734a7a32c445568ac3152a3b9c52f507795e62bec83b8a8ca70f21d4596536fa70e2b9269cc03d05f24dbc81683a91a721b9438e878d0eea4e4a69cd36f0b5a00341ff847f0eba34e43ca877d095615148a193b30c5619fc9e881a927af2bfc9e6939127ab27a49e9c70915e94f462d6862b0efa19fc8a18797205a0e74454838507fe1d749e18e6f27322bfc9e7d3cb279b291445953cb93d24f0457a53c3807a00ec21a53c1a7224de63848d8b152e06dc53e4d39a6de40b41ce88a907fe11fc3ae93791a7219fc2bb914327764f043c0938b277d4f069b7902d073a22a469c857722861d7423f93790d264eec33f82f907fe4f0c22988b3148a312457d93c1204a4f267608876a78f21d49e2cb2d163e491459953c39152239a9e0d2f715f54e561b69024a5ef3ac451f4d39a6de40b41ce88a926f203b41d485ad001a0ffc23f875d0c56145429184ab005e1dfc3cc8d3911ca4bdc0d481c727224e8c9df8ec527224e5269cc02f11520be447382db10e234e414853bf965a2c7c5938b3321ba31b46c553bda1ba2bda9ddcb35166e21d49dbcba31d214e5643b8a21143e279c5fd8709271e22c27d0d39127764e3c8ba8fa116594e3e58e880116354de681680ed0b5a00ec00693b30a2a12ac27a84f90f32234c017842502f617846b091511dd6071c8a0536f801a4dbc3ca878909594dbe01e803b08fe1d749b786e50eea4de49ca867f0d264e3c9d4c8dd08694e9e762887ca71f0be41ff887110d2167c9c78afd116629144de8c4910ea2bac58a86490b814e3e59a8b3715de4e3c58c5395a6de00343c584a90a8a1dd43c6871d0dca0be401e93950c5d4e8643a8b26a6f31e2c34d882126f14dbe17c800d08fe1d7425783f9095a00ac01691430efe1e649d4886327664dbc3498625274207740cb8c73076a0f6c47353a18cfe0be41c2803d00120ffc9db88a927424e9a9dbc2f907364e4a9d5d3ab15394dbe00683f927661d7423f84af005612b43bf87992752218c8a1939107fe18bc9b783a90ffe4edc0d493af277722c452289e918921c249dcc875163d4ede17c93b5807a4e4a9d1d3a3166d4ece34d882126dd4ea68a186310c560e7433f869b27514ec68ba8b20a75f2cd49d6d17516454eae59a8a83164606dc8ba53a985f20e1400483ff11524e9c4388d3927414e9e9c8939927464e964598a4513d2312443a8b2d1b162c7a9d1cb3515062c8c74a904d15394e8601e803b065e02547fe8434a73f07a4626539d86e63bd29cdc37306514e665908b2915022a6c139c2e304e54e5e3758bb6a72b0ea49c9c1fd034d4e466e48b1d0da62c6a9c7c6491b254e3617c9388a717329c45947458e8a069a9c4c87110d14e1e3248b0ea70b0ca4197837101294e0e3669174a70322cc748537f8c5e0e74454537d86b64dee1718b68a6f31c7437282f9001a12a42a2854b0c5e16041d484c70e8e069a9bbca2126eb)) (q (ReplayFast.packedGroup 6 0x4fdca2b946ca527109c15d8f3928b24a4a94ad13f065d0aee9f594131e7251cc15d942b084e08ec94a8497001d4a5679d8baf28d10aeea39867f27d616b479c8385084e08ec1ff847f0576108421582b327ee439c94a94690d92219407a851d1e760ed427a92d9227e1784043802f07d21e543ae8799273251dc59a8a9914fe2b1c8518c8ea8ef501c50f8bfb11664eaaa3acb8b001d51ce11d84271e7251c65c5917b001d51be40a87c0a7d73ce4213823b07f24fac8b09293252a51b6a34946b8afe00faa34c7bf0f86218c1d48630a52b0aec5a4800ea52718ac317886307521f1279ccf39252a504c213870f27ee10dc94a9413084e3ce4387823b117e4fdc6668e6501ee00a494987c1102a10da94ac4271e721c3c9fb823b252a511e0a88e9f007d4a562138f390e1e08ec8bd878b252939962da8e65007d4a56a2b944709513ce679c823b084e4a54a0984370476109c94a94131e7216b45af803ea82f16b4315862d1e76508c9f04f398476109c94a94130b5a00f415d894b1e7213d42f09423282e3332a33c9e918921c2443b946586aa2972a31c70928a3279c9bb529587f24fac4a5803f25de18ac74f857f22c600b494a5447805a4a5a4a5c2bb1d764a52360c0f5001d109e11d86c10e3a109ca289447129650c4a159271001e16cc24e863107520e74076802f05b60a42a18cb8b286251865c592710c55252e4a594470869514601e82b3055a4bbc6e391610c62003c1ce80ed093a5142a15c03f0aee45862da9160929710ac95b842b288e2e2c938942a831b06344a5545d979a358e17b8d62a89f437455682e507863f5c8f6532b8f460e3a213c6c10f12109a819cb2f165236dc5404fa185ca4caa213c427288e10dc01e8dc704764bbc81986c10e3a0ffc7d088610c5618c4a11844d28b93e8621386c104760ffc7d0944f28bb19fc3ae878d0eea5174a2fcafb283222caa27c23b0d823e842139447086e00f46e3823b25de40cc360871d07fe1d74227945f0682513aa2fc331284618c27d0d2ef0e1e3e828a3caad228e29aaa2ecab505d64fbaa2bc54508da12a2213d0330d8208ec21385ad094e4d3c45d9447284640cc360871d0e1e08ec434806305fa2f342298330884f109c38792ef28ae230ca2dc62b28b3151423693dca20b44145395457a88e3e84a2ac69b007d40ce8198430a8a72ac454c82e507215146148802ea89f19fc57d8877143e51365fd944b91662bfaa24cd511a3540ce45f9032a88f00ec6e393ea9f4f3e9c510544385ca0eec1c84ed58da63b5486e543f9dfe2ad2747c3bb1d1d4bde56290dd158540ce11d92ef0c5a18ac0a490331b8d3e86434862d0c56018c93846c184760ffc3ae86c10b5a3e849a780f5073a0e9c45492710c564bdc21293d527af003c238887ea7ab19fca1f52f78d8216b47d0823b269e03d4938862b0cfe0e7445480ed0752504c1ff847f288610d48539361007a0ab4007846b093611c401782910d4a4bdc7bd81a90eba4f5a97bc1a90cfe1d749ea867f0eba1af43c092f6a7ab4f549df52f783524bdc0ec5443885650aaa1fc47f278d49c6236800ea47b48f45425203a4e22a527d0c6c128263e8421b9203287e510aa22c3491539510e7d086c1282610dc01e86a524054f1e9dd88b3148a27a462493c6a883138ca1d543da87a1782a1fc6bd269e508c7e7543da8464d3aa08d4110a61480e36085ad007a480aa1dc46b098950e65138a3910ea46045635437965e50be4008b28a83f22244734fa1917e3e829d4c37106553e86360934f0292508c2d6862b0a8a11b47d0537f909a1e6446a81d907ee0a42360d41f07f250bc9bf88bf0d824fac9d4543583b20a42a19cb2316621b349d5542f8476507c360942f07f21e5425685b308e218c41d3887ea85f50bc1fc93eb07fe11fc3ae9433284e00faa19c3f9171618aca18c5b3001d506e5d18d8a8d83507c1fc93eb04760ffc210842b05660ab497786310c5603d41ce80ed074e003c45486c0a7e74e4443b8a21143e28a44f38bfb1b0a22cc5918aef16622c6456591750eb2442c0d8890b1e5623a402193daa7e32ce41a18ac6a79b4fc49e6897b19e54fc659a887505c633ea360c47108fe1b0424a802f052206a43ca877f0f324fca360c67f0eba21fc47386bd0d824f149f8878128364efaa16c34f1571506e33f938b15fd4fc61a0801f22a239d4a0d8ac6a78b4fc4a0788b3148a312443b93c490ff21fc434541f8476507ca16542f87f24faca15542d87f24fac21b83f9285700fca14c69b25de18aaa13c67f0d264eec4598a4514863124611887515d62c7c5968b3325462c52a12d0f91151507e1fc823b25de507c315542380ae4f8aa10d3c9163d507e01c803d282d50765918aef15ba2cdc5958e951fc22c62a07ce91166d50365598a9b1592283c54053a589e2152c2584e79a2ea4ffa6d3c1a922e934e6015802d07f508ee69c823b282600fca068e79281e369a73cc6e50e3a502a6d3d40d1a7208eca09803f08564d3c1ce88a90b5a371c315867f05f20e1421083ff08fe369c9cb8e790eba1e5c9d2540191324f3e56083cd15254e969cc93cf16462a745418b2b15963a541718345079a26da932c1c7052139e6445887f1cf1369ea06823b269e0e7445485ad1a72371c315867f282600fc215842107fe11fc3ae9401277e) (ReplayFast.packedGroup 6 0x2c7c59a8b2d14fe2c9c9248ac69cf34e4473c93ac9c8b08ec2a884b10efe08ac226846d08d64e9487484710b6639149fed3fd0c65322e6458db6a84f160401f53fd874e4e22722c22b089a11b423593a521d208ec238847f02a24ff49fb8e4516914ff60a883ff0eba509ca39803ea1d310ac216803f0d3620842c0444d847615442268f598f1a1e642554be982a252025bccf5915e9113611d90e90cc6196422692c704ce176c11585510c6a0ffc3ae8be90e3a1dd494a94a907ba0b6c148825327de2de45968a7f27fa2c9a5bccec1279228845138a1f184627dc5fd9033116222cc62088971136480c1ea94ad21ba2de43448b10a95b2c949bd8a7c96f31f445bc53ef953a0b8c9f754ab97f6528e9de8af897d308ec8748663089a4b1c2ed822b0aa20ffc23f875d09561dfca54842108460f7416d8be905e6528a5f4c385273252ac1298be9286952ae9c893bf27464f249ff8a2113ce4f02a54c23b089a43a4331865911cd529e17c81d8a94b0bcc89f94a3a52a0a040e3947c889b43a422685ad04561c3c5c082baa8fb1b041da444d847643a432c822b084a1994216817b08564b1c33185db089a15441ff847f095613e4a51828b05021e64a3e82f306560ed41c1935f21f9528e216842508560ffc94a947c99931a6c4158cc8a8fb0e143ae877f0f324e641bf80d528fa094c40a87c30a4600faa3ed3df15f621d451089e727822c6c53c937b15254a561799294a88f21c464350e98476109e4a58cc087330e941cc8290857722ec434422b8476109c38782bb27ee08ac006944728fd08ae213823b045616b44a5422b847651f432c822a889b1754874422b84560aec213870f0e3a08ec4a585db086211343c6949a889b4ce4430844c918b21c499c422b8576109c387823b118a1e241155499a92a5262462c61b118a1efa115c2bb084e08eca3f822b24cf19644a54c2d956235f454c48c1985e2ae2115c23b057651fc213870f27ee18d4a3e85ad094a19942ed85d50cc6528ca52822b085230b443488c10a46499a822cc2710e930b66d78c2d007d08ae1ff875d085e48ec8228143019a08ac06754a58576109c38793f7047618d41ff875d003e2354822837f24760342a51c23b057651fca3e92c70bb616b4213870f05761c7440a87c105060cbc4309338a8ff16cca3f548386a62da299cc8690d464ce2a3fc00b0a4a520a15dd47f05760544218844f2829528632f802ea8ff22fc15dc23b0576002c2d9947ea93b2ba4a4e8aee86bb2ac454c83c306b926fe624937486bb2bac5588a7f14c62a6403b835d05ca26faa4ed0dd15cd51ee0918125065d113e01d947a8577527411d947d0bb6109c25286590b5a1c742a883ff0f1a1dd43c494a10862517422682bb05ea113aa50ceff155e2ab45588a6b156a2a14550880106be22c45fe8d3ea93f2f349ad549d8476109c387947d0e3a4b1c331866511aa16b4a40842f007a0acc1568dc7052218cc45d83f7177603daa4bcdaf0c6551f6213823b12971e2c661444fa4e218ca213c4270476113c30d894b02a222fc21b4f39a47a45d2227c4270476113c79c849728fa525a5f4c251007e1bbc5f454978cb216b43ca877f0f3221c4a4e8819086e052431987b7292e526aa4ec4310cb24b1c7aa8453001e2894a4dceff154952666be891f071d525e5dd86a3001d4116a4b8ab3162e2b245998a9b14ca0eec8225497a92e2aa454f8a5115622a141e69044a92f525444d8c2326ed52561e183bd150d524e033800ea8fb08ec213844f09f213d42a8863508fe20545a484af0bb6198c9638f5511aa23343bf879907fe1d74a3e842f2476050c0668383001e28949ef8da729214f7e7628e75158d369e6d38a3727be21dc50f8b65220951f63cc877f07fe1d7415993f70d922194377800f26fe28941a08da7146e51f4a48cab316522ccc1df8a80a8fb226c1dc832f03523df438489eb144e21dc9efcab1185e2b1a7becaab185e2b026d3c97b189221dc5588a7f1efa2c9a227c5511b4e12c2213c23b084e19649ef844f02a251f2a47cbcd0655113e21393df0b5a113ca4084369b4f16b479d8da7095546b677f8aaf15562acc558923d0f9646b2227c23b084e16b401e8dc7089e369e0059482889f08ec213855127be4b1c331847f09561e541598431089e1dfc9c8444f8eba4eec1ff877f0f324efc9ff844f1b4e4bd29efc8bf27bd52363ca84aaa9171b243ad9390a7bf109c2d6823b27be002ca3fc46d29054f7e21385ad290208ec2a884ab28fe4f7aa44cd5d01ed477e8ef9088a90b5214a43cb1f15622cb459987cb287227ac6c5548590ea2884611889b162e2b248228a64a9070aec3195481807605246e38632a8ff08ec21386650b5a00f401c8dc70c6603dc45d877f1ab9109e11d83f91982002c2d982bb084e19743198151117e51f6352947b807a10daa3cc03d0d494a4e80e8da4884f08ec2a884b119820fe41ff847f0eba109c949815128e600fc3ca9426a8e700f40a886bb0d494a4e11d8f3987f2330400582bb0b6618ca213c00b057616cc45f8632857704640a480f6847708ec2138f3905761c3c38e93f72526127ca09947328ef50ac0075473a5e63334129839d0f824fae41f8290a527109c15d870f27ee3ce411d929302a250ac9f5946d8932003a9f5d29302a23ce421382bb0e1e))) (q (q (ReplayFast.packedGroup 6 0xac6a2867f17c5351631780f7246a04fc36393bb11ce46b4a5a836d01a52f2e5e58f97297a3e9c27a93d7095e0fe4318802b1d261dfc6a280630e7e4e22680cb23156a2cd45958a8315de0bac0f4835310f628845138a1f13ce26144fb8b650e12168c68091ab066e06b447684118ad610429ebd34f18b63fc60a594229f4f2f2c7cb94bd0cfe1cfc3ae8f3b095612b4318802b1152237406b8e930772378c7d3878110e235727d3ca250682322c7458a45148631244af887d1b722ac2645cb23156a2cd456593e905d610047d34bcb8e7e11fc3ae8ff10cfe2f2c3bf879917c72bfc5f18b1f165a29fc5998b271916362a5f1d4d115fd2f2e39f8ff117964ee433f847f0eba12b45f1878129a64eea5f1c67f0eba2f8c63693c527ae17b47584c6d95622c7c5968b330f963a1c6368e88a7af4f14758914f1d814f169e28877298e28844f394be97c72cd4a078a8313d60d4c5f14bcb9fe219fc39f847f0eba532427a84f90efe1e64a6194d509424eec9eb94cf27f221dc8a7808f06822f2c5129302a9ab11fc33f94c3198212bc1fc93bb005618c49eb94cf1d2648d443b805706820342a64c67f08fe1d7479d84ab095a4eec01592991d26015c03194c90f02534aa64c009005a1d740eb94c9235a2894197836d1a71530ea6193d7299e3ac443b54d3a7ae534643a94cf9442287c4f38bfb298252fc45954cd95f621d45108a1f13ce2fec457938f286e532e6c58af8a9934eeca648ab114fe298c20a83512789532643a8eb114424f144f394bf298f105455954bf882a52fa7f8c73f1fe252e43bf879911ca52e427c84f508fe1d7466e94a90c6a176ca6291ad296a0db4824c0d5144a4122a5ad4b527ad53165918b31166e503c5a68dc0a9872cd4a078a6713d60d545f154b59d6252d443a54c195662ca478d8b2ea97f52fc5554e2f85d610546dc8b5b21063f0c62083c71c5e2dd2a5fd245155d3fc67f893b9297b18aca5483f8999f2ac458f8b2d15b229fc5998ac715321b343e58ccea9772aac557923d0d9a1c22a5bc95f292a36e2a58caab080a2b027f8c73f08fe1d7466e94b909ea1dfc3cc92df277621c49df94b7235a453c04786351fe22194a5854b99e7612ac2a8862aa96f3ac4a0394b5944e287c4fb8b65228e52ce20a9104a9232acc2028ac8a8d720046c653bf95622b1c20293bea87b2abc2028ac4a7af2ac420a93be8e7f08ac23f875d0e7e217c43385ad0b6a432c25784ad0d3a1a54465802b09ea13e43bf879911aa34e40bd92df27ae0d048a893df012a0caaa10c1b715351cfe465873e9f2f198c660473f9f2e13d4469879909f208ac46a873ea7731964660473f8e7e1d74a48869d0d36371c9dc94a728414ee696f847f10c251ac9dc943ca8d7218496f847f198212bc9eb8631005634e41a0942320560cac06a93dea8434b7c23f946b287a18d42268869146e27a462494b127825082a58cbbb2605524696f847f0eba3374865886129524ee631a85db1fe14b7e5598b3315022b241a9840129213fc69c8844d146e27a462493b91b161c245968a7d03524b7c7f854a98c56505c01d8dc6a94f1bc40d2803f0342208c42682bca9132aac58f8a9305ca525443a8f61072951ae66084af07f241bc318802b29114f5e9eb937715e94f5e5968ddd243b2ba490e8b12a6ef1f2c6c5923393d6289ca1c887515613e5e115873f1e7612ac256802b0aa24a64837862b01ee22e46ae4e8d95fa3a347cb8983132628dc11d82e3154a52549198eb49d1b3a347cbcc4910ea3e5a746c983132608ec63e937715562abc4f38e8c8e7f1dfc437881b1e7612ac25688c7005600b494c884d0d3a1a6c07b8daf001200fc13182bd0e7e21a2919d4951a0643a62008ac0889b3df444d8dc11bb90e664bd8c4927923af4558423ba4662a42115c44d0f1208ac22690e90b6611c411d946b258e176ca2a8be9001a1e5c46694a7086a0f741cc8e4503b20dbe1b7832a873308eca3592c70456113487485b308e251545f488cd294e10d416d800d00160e649eb54a78f2e0ab443f948d9c8a0e62a35c44d04761544a33c7950961517e3498580a1d3113411d85510ae5391617994a68ae71e24a46444d889a08ac2d9945517d2391438e823b0ae62e0c1f490e911ba232c21a50e985660ab414845739c8a1c74115844d08da08ec2a885730cbe00bc35d85b30c660ea41ce92f48ae739143ba823b0aa208ac226846d08d616cca2a8be9093e15cc3c6871d07fe1d7433e80ed024618cc94a867f28be4fba2c9d3c915f515ce2d9842b21d200fc2b985930c66046433e545588e211b42d987c527ee2d241d4863302a251aa9fec42b28a93916226847108da08ac11d8e45258e52042268e450476198c238846b08da16cc11583ff0eba519ca5493d527f952be1a48a92a95308ec722866308fe08ac226846d08d6196496384970b662fa4a338471001a0ffc3ae878111ce10841ee82db007e07e440e875b27aa218431985810752160c14881a903b22bec9ca8875144e26a4a54938315e952a653e8ad71e8a2982a33c84b21d14ec69d8946722ea28dca39cac119ae2a4a722c44d08e211b4115823b1c8a2e0ca39948184a61f12a39ce45045608ec5c1855109621e643bf93a5089a11ac23685b308fe2fa446e83e921d21d7421a83ff05660ab414881a91cf2) (ReplayFast.packedGroup 6 0x3ea2a7ad30f070553c629186930c5501664658058a9d718b4318869b1b8d53a61ca838f026a0382a2dc01d070208b202cd06f00b10a7e1ca8391053e0912837c69d007608ac865885f20de18b42a28dc7102a1eda02cc8d300b133a601f80eb0733507c0174261879a2a7a02cd45b0b5a09845af80930e3a1c3c02c8399117233321ccc81504ae539ca748eaa80b30984049870f102a516c2d68b5f04ae12943c6801f0eea1d7443488d5001e016417b805f0bc20dfc30180cb02aa53ac5588a7f164e2b1c54c834b03d210046748399132553ae9e48ec529d50986049945b094a16b49a794230bc21c3c11582610c0622e4a7854f386fe032aa78c78d003e508c4348daf00c6044c9af80cb11aa53be981837e84c312943c6801f0eea16b49a794230bc21c74387875d0c5650546e38861007a23549af81fd0c0609840bd80cb06822bec43a94eb943e2d94a71caa515761004882545b8456538c34a94eb29c61a54a2d8092a9c7024ca71859f08fe1d743ba878d11aa4b7ca76cafb15be53946c954eb90be432aa74d41f007d539e075800ea9cb2bcc3248ade84c3371c01e802901d609840d39270a9c7024c387878b28ae12a43158631005636bca70c8b910d1537e4bd8982a9bb4c5c0dd54dba7b6043c6c9506da0da21d2a6cc03f29af3a940074fdf9fbe21da02ac055001d53562008ab8a9a70e0c50e54d18c922c42a67c36b06595326a61851d04ae1f041268da6a9871efc15a87c4a97f2d6c55554bd9d0e2ab2a5bc82d1d7552d65498349061952a60e081a6a9132acc5ad8b36a8f343f4068837702f5507e416824d0f81505e078800ea67b21bc99e5415918e322c31553f9839a0ca27cbc32b044e0cba660d4a9269e3fc42f04c8b8af2371a39fc283065d024e39f80931f2e232c1ae8cc11eb21e640168545095a52e449f80dd18b6391c35e8c8a99831cfc27880931f2e232c454883b11b6330425093afa03a526a79cc40b153d33067cb84af07f200b431580dd191751e498040938e7e024c1aec8630b5a0fe474040938e7e11fc3ae835d0126322c2a88cc1258e4ee42558f590efe20ec9fc8f55001e2894a2e834103520a043e086c9275e2bdc57d9175155645d42428a789917024c1ae873f08fe1d7479c80dd0a3a0fe479d8f5909ea1dfc645883f0f7623949fc85e1012202245e6802f24ca003a645c73f1e72037479d877f09ea14747ac83f906ba11fc3ae87b7199a178434b8c8b27f33bfc5588aab14d648f45428aad06be4fe279cc35d0e7e3ce47ac8799005600b42a284ad297218c449f8e930bc2002472386bd0f8651e412e53e987860e5279cc73f1c8e1cfc27884f501260d7479c94170bc224fc2919414a48710545b442578dde095c3e04f39895e0fe4016862b0f7e1f0c377825d007a5052049c35d01264ee44734d0185ea071c9c94be38dde09443e2409386ba024c7ac87990a8a12b4a5c893f0bc21af4a0f48c581ba14743db924319991ede07380f117c5024e1ae873f09e21dfc27c84f50eba340479c87ff01ba0fe43db85e11ac2024c33f8697118a5222049c62d022a015c91a813f01a621c499c80929e73340439f84f10efe13d41ae93e909423ce42f053e987f218ac921c69711cd340639f8e471a0139e60f489f09a031cfc278877f06ba13d4115875d1a0212842f0893f0a464fa437787bd1cf200fc0fd802f059e0af2680d2df08fe12bc1fc802b0c5618c43df8e930cfe035c6d786c90dde01049218d011d16290ca5b8aa4a9133bfc5588ab5281f3b146d44f3988fe1d7479c869719163bfc5588aab14d648f45568ec527f321dc5d18f88a7d31f0412b8da726ff093401f4da79a8a00ba645c09101122f8e5f1802e927f18ac7f8863089e33cec3ce88131a910d7646a873f06ba15447e884ab09e2332449f881519824b1c7ac92df19161a7430d8ebb007d322e39f85511fa212ac2788cc9045624fc40a8cc1258e3d547ac85db0c6a11fc3ae90cb10ba218474087c10c4609341408283065e00fc00780670132028464593df1b4e2ac42008ac686bb23541ae4c8b97963b049e48a21143e279c4b68b6519162aac535923d1f122ab2645c33908022b045368a2f150d0d7664584f50e7e20541ae885d0f7e14741fc85e111723ce6316875500ae2f8e7aa800e86bb322c27a873f102a0d744328e810f820fe40d185e100b2003a1aec22b0e7e432c34e881519161e6449f84f511a64b7c27c875d10d21b243778e7920564fa41bf915106ba12842f0802f28464dfc3de863086bb11fc1fc87c30c6208e406b8be3162a2bac324835c97c74f7c43c8a2112be2f2ca448be31e714fa692193d78bc24e86044800ea48712bc1fc802d1a7218c40eb8fa7a8460cba73cc02b095e17846a2c087001d322e39f893f102a1d7479d84ab095a52e43ce87bf0f8618c4837869510ca08e406b94230bc223543018d3927522bec43a8a2112be2f2c5528be3872a0e5ca4a840115912f2e1719242927f1dfc3738f3b1d011cfe23f875d0e7e2f2c43188670b5a16d466084af095a4e941fc802b005a13d427c877f0f322f8c46e88a9077224fc317867f15fe35147458a4518924e8443a81e914fd24fe06b80f70072003c1308c8b03fa35140d381a91cf224fc53f4e79a72239e48ba94b09a8b2bec43a8a2713ee2be46858af697c7)) (q (ReplayFast.packedGroup 6 0x221e9d38afa8c4b102c55d44f584b60eda213c05904560bcc21384f50aa2176c963913f1c124a5227ac4270b5a01641798625110e39bc27a85d9111e2214255832d10d200b40cd879703ad39be312877d084e16b42f08089001e189402c84270b5a221c115879529723cecaa391430f2e1d7457f954d033639bcaa7d24927ff2b0420593feaa9b0bcc43f55478b5a03742f0808905e621ac34d8869001e450ca53488785e61c3c38e84a710d2221c8a0462580b2109c31284f50bb2551c79d91612a9a553c00785ad18e60bcc37591e90c06239caa8c2f307b64e52aa7c2f30f3a4b0c3ce91f10c05553621385ad0c4a13d402c85d92a8e1af4a5c554b88162b043e58ac4aa8f1c74a95c4a72529189602c8c73084e16b4115847f0bc2024404486250eea552c3c084f10eba491657d88751442279c57e8af9248a2bd2312c4270b5a1784044800f00b2109c2d6875d08fe08ac639914f0bc2024404486252a56551c2a2862b0cfe4a646fb84a1003a1e7406e954f22864ecc9dd954d1242239aaa6c75d15fa0ee41ed8afb280e430c50f8da91cc62fec9c787cb2a93323c562554785e6551aa95c2f30e1e1c742538eab227e54aa312c4270b5a1784044805904565524aa6877f1e7652e406e800f0d262134312554d8b5a1784aa48089229e553479d879d003a52e406e8693001e553e17981c3007e09540f882d3075e0c8c116554d8b5a178404480912a970bcc2509546aa93022404882f3094e551e89f802f2a570ebc5d4c24f001d109e2138ba8a7730cbc0648328975354ac2568795175141be3248ae8975354ac256877f1751189617986eb007e07dc12a82bd076e1d043128868975354ac02c84ad04564ee43ae8799175241baaa2cd8b169a340a90ecb2d158a29f41b2921caa6f2c7c53c8ac1271e54da837cc7308fe4584257800f228600b4015954522fe31cc8a1847f276d2ea6a95822b00b24ee48b0800f22860bcc9d9906f175218aca539546a8c7518c57a554785e65382aa2c2f303ae065c1d783db276f2bd492493b6aa8746fc5ba524995ee29cc55d924915f155065738a711572492457453b7a76e2cd2a9ec0f30d2e18baa95c7890e3a3d0ca955409a81200faa95c71d00b208ac9dc916105e61d743c584a9005645fca95953d2a7f2bfc57d8af710ea287c5fd8abb19da2be2a9ed1612a77450c007553993ee36daa9bc3651b5145fe17983db1ffa45faa95d06f0e1e01641158ba910d222e43154ba990be4bbc865869b0c4a2ea401f54d1902a4d929dcc2f30a8a0fe489f871d075e30fc94a80f50eaa093c938405980b21df49dc805929a216b4981952b0f2a15cc79d802b005a1544a9a88850c5618c406e8e930d4a00246ae803d102e54da741c03d1d0554ce9c794bea77b54cc9de553784ba1f0aa9ac5ad127e1782a99d4c1148a292c4f48d4f1202451ca8b8d8b2a654ee602c94d10bd63f3c98193b90b5a1e5479d893eaa6710549ff55318b5a24fc9a78dc72a5f00eca11552d952a29a46ed8a86aa57233402c5529904600faa90cb651bb5534602c930328bb1e5425653038f12016270cd4e515f9330ea688b2892970cbc19483750129024e433863101ba36ba02cc09300b2330c331894a9987024c3ba8e1900b2154431a80930e3a1d743c5878d1986176c32c952115622c9c53f8b331dfe4c0c5638c2f146e25ec6ed5303a8ba4c0c5e7524ba49630baa90c6350cb25482a93ca212a4b308ca915521aa42526c5e6934aaa4321d45108c232a422bf2985cc2f19263632933d30b10e9386670c8afa9bb707a46ed4e1980b2024c70c92670bb618d438e875d0f1a2354a924d6590463592a92d2df10ea288461195219a865484a91c89b292a2a1466b8a9eaa430cbc19894ef85ee53ba9d7d49504c22a12933c5510e3a1d7433e8afb0c6a2a9443a8afd1442308c6be8a8d260a51ea70cc05924ce024a02cc0930eea01649d780931c32548459a93fb965a2c9c4008ab10eba1e3446e8a7f158e4fec6c6552180b24ebc70c875d11ba2bfca8fc875143e2fec9decaf915762a9420293bca75f024c02c8e190f1a22a438788db1d0215149d754c1a0663544a6055099dfe54249e4551d9e36490aa27c415289d546e9218875143e2fec78d551995622cb453f8b27100236dc6a88b5aa67320046d15243955e490c53e4e19812601643ba878d26721d7457f8afb10ea289c50f89f717f62be470c9146a8d72c44554946b157d545e5578b2f16262b1453e8faf14c154565508405156d544e2f6914eaa234dd4a87ca1f17f622bc7038af8a43b4874597550d916650f440094c8aa1701a41974e1995ee200470c550997ee451aa83c85f01b953fe5598aa90c922a8aa64caad080a2b0a99cc05901261c7438794ff0b5a434c99c94c925ba1f0412b9507199a23942d690d30d49532699c80930e1e53fc02c871d2992239a99cc0930e1e53fc2d684a700b21dd43c6950310e24ce4a4d54c98b5a434c96e94c8aa0f539c9bf8eaaa99316b486982570f8200fc00794c9049a178435e8eab01d633324dfc9bf1489541655d8d8d1549540e34b8ccd2a0320ec3db54ff81261e2c38794571d0153b6a768afca9fb21d45108c2329ca226aa7dc02f011a4c3a869c52321a50b3612682cd0521490e17583532485434629190d0a9f338bc55454f78782) (ReplayFast.packedGroup 6 0x25c06693df28362ccc5968ad915d629fc54c8ac70d9a0f346a6541ba5c62be21d0c78108da16cc31880ed08e2126c0178e45074247a2971c8751442279ca768af49c8b391497a42cba8ee11c423f875d27220b2ca3181a92aa6125457e8af528362cb45938ad915d64b8c58a541b90ea506c57c5553805e092c167955305210b2ea3b882308e2125c24d879d005e0b2c917955391720e844345477893a00bc125871d059e0a4445c83a11109510689f83ae9c8b39141d749ef86ba11b423884ad13de1dd4718c75d1c6150be2058ac6a48b323c5604e3188fe49124fecc8f157527b600681d90cfe116c23f8605005e099c1488239049600fc2ac869327aa4eeca178a9916662cb458f8ad914fe2c543e586cd1e7a27944f689e913fa36147d187af1e2238c2a17c8751442287c62489e717f622bc1538af529da2cbc56b8b13101e28347d153eb807e4ece0fd82bca747480c4008b29079a2b0a9c6d545285d4b8e3e58fe0a45f092ca9e8290982706dc53f4ba7869e0d4c53649ef8eba554a3a2c871110912b62d980dd21a6530c01f435d8e8a0d745d3874511ae1d1446684ac918b344c53c48858e1e21a2256c8c500b2109c3a284ad077219fc1c2847f0eba1e243cb877d276a4e649e58a37148a2264457955b271d12b6462874506ba0164213822b115212b4a30953f05f24b8a256cf3522c20374256869b001e0be4917803e895b3cd433f838508fe1d743c487950f2e1df425693c705f20ebc0d28869273222142f08069271a29ec54a8b1b2aae06dc4f782e3068a304a9c6caff2796291496dc8af1d4f200457c48c58e8a0d744628ba78c5615142b948c58456016475387450f1201643ca8f3b278d1d1696d822b00b21d145d38ea7271a0d744624ea7a286189c27a48c5918a4f1c6d8c8650c4e36c2462cea70a8a0fe487a93a31d4e189c5bf83b704a609643dd802f07be003c462942aa5b71d1402c822b25b637fe17c8dfea5b72e9c3a2835d00b208ac96d53a39be2003a9c6c71d0e1e2e9c3a2835d00b208ac9c692db05f2096c70781a6a5b74b6c3138b7f07614b6e8b080dd25b54e363878ba70e8a0d7402c822b1d4e151431384f51d4e189c5bf83b7271a094c0a7800f005e0484033538d9d4e189c1db825928ed3a9e31883a30f8913d617c84f49be31a7417d80f5214a50aa5d3c35d0c5615147ac8df10e8a01641ae909f04a618b4079862b0a4608ac5d383af18f639149f54ba797162e9c145800f0dde3adc753803ea26f205489b4df180b21d141ae909f04a61c3c3e0871d27d61d1402c835d0c56148c31680f3213e094c38787c1244a1c745c58ba7111e003a3a2c745276651049c6835d00b2109c115847f0eba4e8c33f8f350c620374ab288931be208047ac852f115223741dc83a311b620ec4269567007e156457f8afb272221d45108a1f1456279c5fd8c3712022bd48ba870504f222bc90182a72ad2200456287db081e4832ab4cb1115860d6c207891716ea25840b0844aaacf07c415e4df1aaca01649d1874527664e34213875d115219fc23f83b907c250cca9b8a99165a29fc58f8df1164d54de9d38a2113ce4e44a07953724061c240db8a7b100229f2ab2c745271a558e23f875d2ac32bf457d88751442279ca658af4aabf2264aaecaf52ab71f2c57c53b596462cc4aa28b36a7471d149d9805928820be49c6939106ba0e14213822b08fe1d74a5c953f0f32093c1d783b907d20f749da93a2aab35084384555796524f0458d53b5a7fe4e64aa2945ea76751049c6835d00b208aca7580f3276a1e6479d93b3007e208c12a81f105a60af29dac05906ba51043a2842704564ed446594eb01da0be495b882304aa0ebc46a83fd059e0af40d094e0a76b016417c835d04565054a9f885d049e49449da5555965a2cccaa28b1ea71b1d14387871d28821e349da805906ba4e32aa9c67f2a8f544457f53b580b20d7417c886911720be4315953f1b8e093c9da553f8c5618b42a2953b81da00baa6bc40b158951061ae805928c23cd49e3d161001d1d163a2877509e1448e07983b689e31dfc3c084f08e8b0d7402c84270eea1dfc3c084ad1e7612ac9a79161005a077400782f90dd6448c454886907461d12891c35d0eea01643bf94b91e7603743ae84270f024584a20800f095600b40ee82f922461a4c2ac867f0a5e11fc9dd93c729ae2a5c597945f083a106c1ea83d316e9535e57d88751d8228846d489e7184653b420e94d6a9db4e0c74487cb2841535e4048a93161e2434590545f965a2c7454b945f14f951063bf8f3b22c221bc9d9881b2882535c95b545d8dd64822a04c2f922471baca0481f7007d223e12781a686bb16b41ae945d0f120d762d68059084e11fc3ae888f095a53b4a9d88a907c2232c1ae87992722553c9d54df1836e3f2440091231be154f610c82bcaa7716b444783f90b6a0164a9d888f29da16b421384ad0f32167c23f875d27222bd4a319421278227944818af9151a0c04aa25421a8422a02a76c5ad111e1dfc256545f836e43ca704c40b1585223e3ba871d0b6a1e2c4478e09001e01642d694570952152c016802b098e109c115945f11ca0ff2a2fd53d10ce218c70794091076517a737c9190f5938262d6888f0b3e11fc3ae94ec911f16d400785ad00b222a41f0878b28ae1d748a188cb2a7d))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd760498663258e16b42a8863504561d7438e878d093e016421388851d1a2bf41ae8861075e0ee444d8a371892221a7ecd2c70f8a188c9d14e8d85b647041484885893e4b1c2d68551049e0d74360913086bb0d7417d88849b0f1e24a334c7985061f1261cd1c10765222e445845893df025c4668093012e1e242a887950962196433192c70bb619942ea857300161e5c00f877d0c3a08ac23f875d13de30e473e88e12056033463c4c398cfe18d41c2900d05e65314470938c93df024c04b87890aa21e548ad861b1d0126fe522831592f6538a139cb171552492c55f4179aa42287a04bc27301260c5432e8669170605e44df93b30c3a1544115809684e7232c18a40978cfe11fc3ae809709621dfc3cc827315f621d450f88dd13dd09ce9c88893070a0fa461f93ab11ba54dc9ff8b2714fe09cc54c4097801619fc3ae84990f1a1dd446e85fb205630e400f83e9187e025c1bf80d515fe4f7c57d946315f127ae097911c862b024c2a88179062a19f4092811f024626fc9d9861d0cfe18d4115847f0eba361c46a8e8d09621dfc3cc8afd15ea51444f58c3f27813a36005875d0e3a12643c685fb003e2bf47468fd9066239f4803c0cd07053f6657d8f039b12548a746cafd252a2bec43a8abb1b4b28846118cd71519361e23f875d15fe2bf46c384b115ea51443bf8d8b2a1e4e1a6c3c75d0eea551a4f6c8711b490c5635d809282f326fc049866313da4ecc24f8659258e176c33285d5092e11c4235800d0016186433f85510c6a08ac23f875d02f24adc41188d5059e40ac45c886905fa39f474683b905060c5415e80cf03be361c5998ab12aaa2b1c22687811cea10047818a369d1b0b3c3ae8e8d0f021d6c00f82b1019a0a446c381a916662cb458f844d169a45c2746c75d0f3a07341988371290e361e43a8a211846113458b8ac91b0e2992636ca9916662ac41e1955482f3127c238846b001a19fc23f875d1d1a3f643c091ad179a31b40a281790d4a4e5401e857f10c242224f6c22b01261874963900d05e6198c9d9849f137e18d423f875d13da4adc46a824b07660ee4803878127775554971c87521a3309c57e5007a8be4b8c54c8b33163e2b1c53f87cb1a06401c51b49eda76608ac049861d0aa244c43318497093e26fc238846b001a11fc3ae89ed007255843c0879d03f220ec3ad49ed81261964331855113da470447349ed8126198c115861d258e403417986652766125c24f89bf0aa21d741d9827f2ac61cac3c089ec937f4ecc23880930c361d745a490d129861ffc01f869d0cfe2bfc4df88aea76b22bc59a53b3812608ac02c855127664f7425753b38c3a4b1c9d1d38316fe40329c1c2f9049e0eda1aed2811109024e1ae85b308da024c315506f8be6453a79ec5eb05953a4e1798868911341bc589422384463a2454b42239d123cf453e40938446235c1ae846d08e212b49d1938304461e543cb877d0f1219fc2d9800d001611fc3ae88e1111212c4015802d1a72024c74981d729d650744a583a11dfe29144f494ba9113088c44493b298f34ef463c53b384460d742d9846d08e212b49d1878919814e8e11188d706ba11b42d9847104462334256847f11c22bfc1c2877d0f2e1e2433f875d2a9a4e369ff939927962914457954927464e329c1c8df04454dde5398db715ed48ce17189b6a43b22bc400954884470d7423685b3044618aa7d3d0f91f4d0b2e42586c684470d7423685b300160b2c111863101ba50927ecc47f27764f54a589491287a1b343e592330e093a3623f93bb0cfe53324f7cbfb07422bfa111c9ef0d2a1a6c1ae85b308da037401f800d08e212b4165800b0c623a4c0148263022600ac87c893f08d608ac23f875d11aa3f6411184970efe1e6457a8afd13d74ddc6ee921c8447208c06b847f0eba12c42db89eb0f020b4c9c882bd04320884111833126be032c3018e8c93d7035c23f875d0f3a21bc3ad81df26be4e0c5588b33165a2c7c3e5943913d63a229c1c01f08fe1d7443a8a21143e279c611895f16ca3304301886901960b841a08dd7089a0cdc86f90e91cc63a246ee50e9912a1f2c75a50dfa1d22aaa7ecc823001a1dd43c6884d276531e655a8b37276a0ef45654c6da1be1d741a093bb278a31b261ccaff15f6329c1d0d50d115d0b2e16588cb06ba0e8424a846d0b6618c407682cb28363aa46398471095a11fc3ae8fd90f0222a446d80ed07c240ac1dc9433003e002c04b867f0bf64d7ca2f80cd15f621d45108a1f187230145fd924527064eb463c840b150d31e60db8c7914994eb654581b714e13aa6454849b1d513f661ae846d0b6618c407682cb283631cc23884ad0cfe116c23f875d27220e842978495093651dc1dc83e111b63f645968b35164e2c7c56c8aeb15322b1c58a8801115e29145218a4913d236145ea8759221606c448790c511e13f669c8867f167221dc5108a2913ce36149e68b3115de2c8c54e8acb16324eb4885875903620b8c4878fd91fbd4f3659c9463152e2b1420593f3279951de45482caa8c721dc50f8bfb1b5222cc4008e0887430d7423685b30c6203b41d082caa83712741d0cea911510b2e1ae85b308da18c40768471095a27bc34a80dd0d3600fca3b846b001608ac23f875d11aa208c81582cb0efe1e04437875b05624d7c1d091e90bf62bd400f82e105e6) (ReplayFast.packedGroup 6 0x106c96983af16a2043411c89970b9241cc3d841e590ea28a46c28933143e2fec51389f711fa28846118c0505fe10e41c290331b0e29ec56a8b2515ce2c446618d0506a638b444d8f570fa24b4c08681090b86172435c85a30b4a135405b8a5f1ffa06a410681e103c9361e6c38b8b0c5618b40768e3722fd361e43a8a2713ee361c8198a291b0a287c5b28bfb1442308c60286f30c6a226c44b8f5704f648341ff88b1293a22cc86e880d0d122b5c53e8b5106a607a419b89ad10b2462c3ec520da2c6287c5fd8a2713ee0f6c17986f316ba0ebc07a80ed0c4645fc5d2867d039614bc12f8293001e11f42598d1b0fb238b490652938a3e003a91bc51f007d458e01692369b0f29dc6db8b1289e32bec3ae878d0962458c179809309e22e2c6c389ee89e31d743c684b110ea2884611916305e62bf4049863511360ee443889ef05e600242da80f50c6625442a384f0a2c72bf457d8ec50b2738642c94fd18c66151c89f8951987e0ed4159825e896323942584887964e2bac53f8ad91532298c1a282e303d22542258c4b117161e34049875d1b0e221c179809313dd39467288af893df2e9443487270b66072c007488795fe2bec3ae93a7143e2fec7628c4913de289c4fb8887115a31b26c3cb8b10ba217c43087270c5618b40768d871c6f074c0e5802f1c6314640074d8793921c3c1d783ff15f63b1443b8a1f18922fec57f89efa5ee22c490189ed21ba3db459449ed9eda2cba41fcb2915022ccc564937d15351c3e14583fc8963239457e875d01261e3432d865f005e12c4278d13f03a6450439383410dc61b9427883ff15f621dc50f8bfb29462bfa278c6c1187d12c631a883e88e30a2c1d9409380b21df404943f9979a0a421aec5b3045700fc07986328127024c1fc866300b21544115835c87f3016411584f11c610d763bf84b084571dd402cc22b00b21c3c049422b93da232c02c835d07f2024c2a884af0b6627bc4f68633001619a411580f7007219745c191631d0212c43cc84af001a11fc3ae939104ca5144a4d901d25ea06a49e9422b80b20d741fc80930aa212bc2d989ef13da18cc0798b8307d212c49d28fd104561e6441d84711c8927b602c80930aa2361c049855100b20d7425785b313de337446980930aa201641ae84af0b6627bc66e83f922c618d423f8e371d021d74a6288e513da4efa71bc0930aa201641ae84af0b6627bc66e88e500b2024c2a8835d09621e648b183f9095e16cc4f78cdd0cbe00bca40847f0eba4eda3a2cac7079a2a62387c5511b0d0d76049855100b2361c3a288cb00b2024c3a2835d26061c74006846d1706002c33485b313de18cc07b803910e238dc38e870f04ca154494992f4a4cf105480750ab955e2ad45568ced153d3f6600f94f29ca321d44008bfe8e8b0d74981846d13de1d142d986330126046402c855111a619f2636ca7315ee2be40f493d893db109c57e474586ba4c0c23685b313de002c0498059001a1c74387875d1c6e18cc08c80f700721544017863504ca1d1416d8291179a27b23a2cafd15f6109e552926715750d7602c89ef0126154411587890f1a1e2c1ae94570952432c006846b2262109c0fd811901e600fc0178823059e39421aec71d00b227bc04985510f16515c25485b308d618cc08c80f3005e1d141ae83e9109620ec23892f48e8b0bcc3a249bf83d229c2445ca9719ae2b121aec0590f16515c049855113de12a42d9863302321e3431a875d15fa0d7441fcafb1d8a164e57d8a8d157642ac43b435d8aa2239433e405993de08ac02c835d10d6432a1aec0590f121e5c3ae835d11c2553c57f4573a52a0bcc140944086bb01643c487951e7616b44f7863301ae024c2a8879722b615cc32c8663258e176c31a822b16922dc4a6194810ffe205c41f823905060a0401f813f11160d74197833106822bf41708593137e54149c68aba8b27226c5188bfb12fe54141ca8ab486bb4f9ca1f95231926541202cc35d0126175402c86630cb24b1c2ed86650b5a27bc31a822b08fe1d7486588611fb2002c006846d092e18cc3ce935f0b2603dc01c90d104ca31b40e694cf23e20cbc1dc9555290a21d45108c23089a2b242008ab298db4e443ce82d908fe1d7446a83f718da0a440d48227045203449d850d1902a2d222c9c22b13de0d74049855100b23f447ec846d084e4b1c24b879d05b2432c2d6863310ba198c31a847f0eba5204079803f104648bc1dc93ba884f2084425858080b3024c331849f084e08ac1ae8059258e27bc2a886350eba432c3c68861226203d4007824f075e0ee48688592a70f226c57e50898da61cda443d4632a9111c6125942686bb024c331835d258e176c31a875d110e3f6424b879d211211c42368b4916e252043ff828305024e1c198837115f6501c5108a1f18462feca4495051576226c9c6c3bd15694e1e57d88751442287c6118bfb2a46541459b4fd9910e024c331835d258e16b44f78551045611fc3ae8059084e3d647ec9391235a03d400782f9049e0ebc1dc9555274e2bd451089e7278255628d6c6332706403417d92709fb34b1c1298fd910ca1bbc360900c910f024c331835d0c6a1d74443846d08e23a04844cafd15f621d45108c231753557444b488781264b1c2a8822b00b247045c083b1075e03d45d44885a382094c6ff81d91d19)) (q (ReplayFast.packedGroup 6 0xbac841942596b6506e843890a99fb1d749e5878d0c0a506c5958b35156a50fc59b8b3115062a7417283c30d520d7c7ef88771442308c4b68a191afa47b467e85bb078250762a08fa8a837530457d93c91442289c50f8c49184627dc5fd914728362a5c54a8db714d1506ea8e944f1649370e5e58b27165a29fc54c8ab1068a36dc0f484151b854f761da87b527b94fce1da93efa2e64a029f5c40b15914f768b0863110ce16cc5d583b4a7ab427c31788670f6a0ed29e6c9190f554f2e4228146a06728845138c2313ee225c819537ba85e2cd2949d2c71999373642e90cb0f16188437286e310ca218c3ae8695001e03d41d883b91b9a4e9457d8e1925c53f462c98ada9b9b18d49718afa8c431b94371878d0eba3f441ff8425280a1a6c0078b8b0c6a20fc3108b2714fe2b1c54c8dcd19ad1886762862115193f4642e90cb0d3623543718865174a03d480683b107fa00ac09288bd8a524582362c0ed07f9164e566864915a10aee15d814701261c9c2c981cb0d8a10ac2168711109f50ac5c547119f9200fa362c0930e4e164c0e581d305e60aec3c581470d8a44fc42585570e224bbc43488b90c591c4689f8515039603d407983a30f1a07ec01f8823001e0af428c884f0e351b16179895101ea03b47e4802f25de003c28c93ca8b27024c39382bb0f161e340a3875d13921c440ea800905f222f446988d50e1e03b49b483b707fe22fc216883f199a0dfc05386c527be164a45ec2f901260ebc1da884b117603b4434802f0c52155a388c78d1392051c143828b039245cc0fd8fc9280a11c4388814b117a0af401f4fc9a52650a26e6c1e9146e25ec886462190ee28846118cd715864dec53642bb8f16051c049875d0e4e20ec15d82f303a6072c31083b91f92373445d92ef10d137361798635076e187446392e31b993f2617983a325de21a445c8fd08c430bcc4a880f50c42188c43488bb075e097c01e93cb001d0aee46a88d30f1a27247e481d5258e0be473583b5075e188415d4fc98f1a2724469828b0392458c7e491730b5a22ec45f842b085a003c434803f074e147c3194fc9939211c430e8711875e218486541478126051c38886e10e4e4efc728c6e10f1a20ec4e487c08e232bfc57d8e510e2221940a388dd0f1a3f241f390c106521b94371800f01020e0a7e4ce51028e23743c6875d1f9219fc762946329ae4f127e4c6e50dc621947e493cd17162e929e6c6671b062e927e4c03b007a003c07a8b8b170610d48064e5195fe051c0498727277e23743c6875d1ca22c9c5968a7f158e2a647e481e91b6e0b8c5cf90569ca31e3404981470e4e4efc4e488dd0eba39440e48195170622a4425883b109a0fac01785570a2a4f349e9c2f9076e0af49934e518f1a051c0498727277e237476289c90eba075414588a922e6394433f861d08e20ffca3193c4a2e70bec8b953bf98e6074c5c14e518126051c39388dd0f1a1d74425883b001e4e9c51389f71ca24efc9e6c3ff274e287c5fd8ec51162480c70394aca797132423e53c5a95a2a5a9dfc1d5050e272423880f327d5394628f858109662bdc68d94d71ca14ef689f83b0a77731246864c95992a22c29dbd2c70bc94ece17980f51fa22e2a97fc5b3110f18b431580ed0a3200ba30cc6350a1218aa0f2c0f5171640341d88633258e4eac09285470cf9051e049878d03ca051c37093b70dc24df482d803f01e6221c27a8618910f0ffc9f746198e4e11c64e4847103a9051e0a381e50dc21e34049888705e61c9c0e993b312a60f9489f93650a3a20f42ab88710c3221a24f7c36d25fd221e370905b26fa28d45b887c50c4e00fc0a884f516fe0eda0a3c1e50dc21e2c3c680930eba27bc9db86e126fa416c01f872701e61b840d489c916e21f149dd851d03aa00bc9de82f909ea4da497981470846050c7ec8886a77b27249dd81d5005e0be409283b4a7770a2c0e48b7f076927be0f286e1012627bc9dbc72703960bcc9779446a7671b8482d937d007d27be0f286e120b64df43c680930eba1b8443a89ef0e4d4ec63ff8f5493df27243e087c50ffe2ffc1ff803f13de03cc942c867076d27be28e89c9007e03cc942862d13de440c33e505b9032416a9d5c65b29414e8e92881d4a6fb148c40b87bea50b03cc238928483cb079457f49eb8c6a4b1c44d86b304ce27aa0f2c1e50eba19fca8852db8cb21772258c4b1143d3e161e98f8489632fec96d41e595fe12c40f285ad0f16024c9be930327464e962ee85e5011e180a9d1d2c703a62e94393537d95f61d7457e8af70b5a4e8c315850915f221d451089190da620043d587d326f94e8e43a8a21184618d4963889704ce4df457c538d901a245a9bec875143e2fec51389f71442308c4008d1b1a1643743e88af3115e0a8c5468e351ffd4c0e17985ad001203d45c580891fa219840e99294a41b198494a517fa01a4b1a6c3c91712c20b224f7cccd076613c614592c683cb1e2c3c680930eba12c42788d8710e22bfc17981e50b6a27ba71bc1cb25dd361e57f8af715f62be443a8a1f17f6289c4fb8a21180a200468d8d0b15e622bc2b48e1914e62b7c5678a8d0d123dfc25a8f1483cb0f6c17982ff08720e1430281e5164e2bac53f8b33165a2c5432486d3100207a46db8c4d13e627dc3438689180a308c48c8a471a0a226c86e87d107fe) (ReplayFast.packedGroup 6 0xa667b888b105320a8c105503b922e40ec5ba4b698fc2024c863415fa8c6051c3ce84cd0eba2da45388a81294629dc343868910ea19245108a27143e28a461189a113ee2fec6c28d05237e1f5c5a88917290e52845b989b102bd528e53894a3069e52b2a51c6a90eba1814a5194ad91ca29b2a51c877143e2fec51389f7237e28ac4808a211342308c8c794672882244c5b98c4112d22d4416381310891519e3eb91c696d31d7443a946728c6051c3ce835316d1528634386890c92245c7ce889b207726c408485890d712da63ae8a271442279c47e84cd16d22bb458b9439138606d413a903a96d328844f38fbf13421d7451389f703ce28a46c28c23099a2da457194898d0e1a245a8891716e626c432785891136042435c4b699442279c7df875d144e27dc0f38a1f16ca2fec60284cd0c0a50e45b449e38dda278aa1cca2713ee079c3658a21180a1a1c344806f2872246a5b4d44118822da2a43c6870d122d445b9864f07a2226aa33c75d10ea518ca338afc83cf079c40691aaa90b0ffca4882f3227e0ebc6ff83b104a6075c3aa832ea1cb28ac4808a2113ce4392a3bc5410e09519e56f8a1f17f61d7451389f7237e1aa4302944118820d4c51089e71f7e287c5b28c050c0a2da28cbc2531eaa2dc400750c78fc2147432d8556a0ff28ac4808a2118460f448cb889a9343308c4f387d520fe4b2a0f1c6cb1442279c8398fbf144e27dc61181b7231a1c245b9890b121e121c4d081e31e56431c47854418d96287c5fd8a2713ee46fc456813d28821ccaa31c14715e951465c1909ea89f203472e54478a3a155a8bec2c522f951062b48972a31b0f548c654399346078a8b6c64d22d950ce0138b73136a2d442c490cd0d6d4b6e2d685e925b535663ae847f1ab20162a15c28123b54fee682864917d63ee4969889aa797463c86a4da39b462be2872d177138542ae1b281e921ca2da24e9c3650d121a1c456840d1e9e01bc48d89c3036a09d413d89090422274c00a4f0b915a344a037c68900dd2da65b481e905da3c2a0f1c00503c612e439b5073891e1f543824f0b867a04ec8554da39b462bda73cc8dd1c1137d62b290729b471d744008df51cf24f2c6d14563915e290c48c8c23148a27a46b691711b16340c5da853d04ee04442b18f0b20e54f2e9e588dd14da2e9c43b8a1f17f633b29e5ca8110ea4ede5108a27143e279c61189f717f645c46c58dc11a06346c8df90dd04ee14f40888ffe9cf30d4c73c538999524b764f38c23235139e64008e7888cb15a423284b89beb051c53c875d1bea36da78ac1b706be21dc51089e70e12121c826853f144e27dc47e90ed1456240450f8bfb12da3c544059389081e4b729c4c35f122e280c3ed8021259e0ba45b652dda2ee1f6c5018a09122e244c86683cb08893c560db835f10ee28844f38709090e289c4fb88fd21da0d7c43b8a2713ee3d3c3998735143e2fec5108da9116215a409e8ff71e2a23fc86352ad827e044c0bb5243853a1ec270ec7cb13ce308c3ac937922e23704681853d02220c0470e8fa8a15701bc4b94d5b9016356a819c1b722e1186648c8c231b8218645da4fc7952a2b0c6778b1a9e930d941b38a4c83572ab44008aae828f06ac46e81469aa32e846734179811241e20a3cd51166a06ac3f7814702f13c6e78d8f4882f32cac3c68a8315962ad41b2875d02f221f27a4c1d317063f1a78dc28b0fca1b840e5901d0a3a4a5a728caa31b1a2ae26e1ca01148d35460d5942f0fde051c6e18d510dc21c9c0e981cb17064a5c7e3851d203935466a881ab0fde051c9fd4d5183561fbc0a388dd0f1a1d746a8951b15ed35468a38d512155370e0d588db0fde051c3c6942f0eba370c3f786e11ca21c9a6e1d5091b853ab631981190fcd36b62f88b4299fb022c1984b438b5a2d0a5efc1190c652e564b68c2323da2f6c3e48b94946b28846118c49078647b43e48a3491db0d2454441bf86922a2a0d5d3cb285e06fc37087dd035623b459b8ab50f1a1f74370942f153a0b941e18727166a2a0c54e835f0eba06a45ef48ed8e4e074c47641aba85e06ac0df87dd0dc21c9c0e993cb11db072c94b852511d927462d68091276d25f6075862c91db003c2da82f7271106ae9e581bf0fba1b843c5878d0eba23b456c8ab11dfe1aa454c82e516660f0c53f8b2726fa18140f48415068a3af44bc897d12f625b44af89f7148a2f6c1869453071e06ac02282390f821ffc96e8739116e04a425b84b50d1e23cc4e84a35930629141c788b1047236b2476d3cb037e1f743c6942f0eba23b24a2c3c305ca0e3a476d3c9143e2fec4a288ed15592516370894516b523b65e58ec1279228844b68a1f16ca289c4fb86e114d62a140f48b690676106c47689458ffe28d43e048ed9b521cd47a787391fee1b544768043172a0c3a0dfcaff27961e343ae94c119fa4f2c3c5878d0de61d740df4387878a0f1c1c38f491dd106fea8c887505fe28845138a1f1892308c4af89f717f62d948a38f1b24862b5459282eb06a610548418b5b066e3f0c84381e1128a06fc7568fd711313ab65928a1f17f62d6c1758f1b06a62d94841908712c22024510895f184610547e18a2711fa0ef41e382c92856242c75690330ca2297c31a864d15ce4ab42d69512a48736dc921542f8e32016278dca7b1e3629f2a15cb250fa2))) (q (q (ReplayFast.packedGroup 6 0xffc5b694c7143e2fec4598f0b1442279c7df89a1143e2fec63b8a291b0a31245f594329e170ffc5b68e87155129362668f25150229dc5368f0b149a36b49d38ec5281e29a45108c49101620347b68c231342103ca338e3516e93c962668f25274e503c5108a1f1452202c40689e718462fec6c28c8f157e2a1c5648e352102400ca194f25899a36b443a8a21143e279c6118bfb18ee22cc1ff94851e2a26847df8f25157e3dc454f4f259e4a2aa45288f0b9a220d9c62f8a21143e28a46d4864f0c9a308c5fd8d8510162034a3394329ab718d4963889b04a60ee463d4d158126051c96d879c804b051c3ce8da300420b6c0128af685b71f8428e8597094219842ab40259b46008433f875d004a1f8c96392930eaa32b43658d5920f100960128a7282ef28845138a1f184626844fb8bfb28ce46fca4340258eba329c3ae887501261b2c0a3879d1b46008433f81770eba289c4fb802505b63c2c51089e7184622c468a8eff27ce2a145548fbf1c6a1a246ad4d1591621ffc51389f703ce28845148d85143e2d9433f8dad27c618d4963826715fa31044af8c23099a268444d903b14b60da468a503b8d1240ea68acaa9078e2dcc5a8813729f10b6e68a91c10cfe465c44292f305b6094c7aa9434910b47049638c0f110a0b6ca4640258eba289c4fb81e71442279c5148d851846051c3ce8da3004219fc0bb84cd004a2b2455f8fbf13425222012c093028e1e746d180210cfe05dc3ae919308160d9462488b121ca1ffc0128eff27ce3db454240258cfe16dc3cf84cd1b5a4f8c31a8024a7c733348bd817920f21edc9f1402586ca289c4fb81e71442531458b8a6504060092a62cc23134230bca438aa8a98344fc17983ff1b29464e5108c230816368c010867f11621ffc8cb91930c6a4b1c12987c110ca303c1dc889b107d465e33f913f05e6303c8c9d193232e4bca607d2c704a653143e141778b5a17a432c8c15059653c48bd884510762394089813f012605dc12b85df03c7020c0074021828e1e743ae802103c629ec58d8c0f10ea287c5fd91a39cf222ca607cb2915ce13343ae8c0f1586239443a8b111986288450f8a291892308c5fd8d8517d6341445788b31eae1f543eb82a72865303e21c91a3143e2fec4e1ce091165078e01081471b461e743ae81e3138621d450f8bfb181d349e87a919e981f237492249c38fbe024ca6084cd0eba236c4e18a7110ea288450f8a2913ce2fec6c28a770d9622bc63b880d294618d4323864b13a650cc77f826714d6303c01749c391b61f7c049875d138515762ae87329387270c6938f36a98b188c1da49c3a98213346938875143e2fec457880d10ea288451489e712da36144e14d279a4e468aa60c7df0a3a165c3338556938731dc36587df08c6528c31a86470c96274ca1989c3036a09ec7c485bf11ba3b141898a86a9471acc35890cd122e26c42c4848f0a761c12a50c51d0b2e155a9b6cd9525d64db24e9d01d1151078e0a38af514e6274c01081470f3a13343ae81e315da2b8c43a90639442289c50f8a291892279c4d089f717f636145f58fbf03ce31dca194f719f563ba20f1c3531ee2274c3658021028e368c3ce84cd0eba21dc6d48a21143e28a43ff880b101a279c5fd8d851ab2418ca5194a1005600b429787e10a3a165c9b2855710ca18d430e81e3162e1acc35890cd16c5078e50f8bfb11660ffc51089e7145236146118c491f7e078c44d93fb07720ec4a5dcaa9078e3ba2a50c4cd0eba5282a51c75d028e1e74266802113a63dc443b8a1f17f622cc1ff86cb1442279c6ac8da90ffe368ca51802b005a14bc3f0851d0b2e4d942ab886310ca1bbc37686350c66075ca5d800f03ca531aa5dc877143e28846d4880b17f628a46c28c231892078c44d93fb07722a4400794ad80ae0cbaa51c75d028e1e74266802113a63dc483188771b52202c6d194a195fa287c5fd88b307fe28844f38a291b0a308c62489a11f7e078c9fd8a9116da50e655490ab9dd23e963298fa4a0c721dc50f8a211b52202c5fd8a291b0a308c6248ac9157e26840f193fa9ee3274c21c88e693a70d4c4e94f6996e6418a5b6cbcd05e62db45ae49d38042274c4728aba9e2b44fc1798d9587622db61d780ed1c85274e3ae8d9482bf308c4d093ca8043051c6d1879d28c6057c0108af69337237456142758fbe514412983e916e245cc00786ef05f24df489a9327076900860108a7280df1a243438b51124a28ac4808a1f17f62884602821100de3c340118001040601ec7b44211916220345a8891716e62584163906680431d741a9887700422b7a101ca291b0a28844f3816323621ae429b92ca804b1a2451389f703ce1b2c3438b51135a266c51089e7145624043ed8b7325962f4c0b0849108ba1ccc39b88ad04061122010c75d144e27dc0f386cb1442279c514893311fa301446d87df099a3dc40108025138606d413a8f890422121c4e984630d0e1a245b689170b4a241400a806d0b861ab44c2804d0161274e51089e713861b2c51389f71456240447e8c0511261e7c78a917713a642ac5484f718eba236c3ef84cd2872118c3ae84cd28721b2c449879f1e2a2a443ae84cd287242ac50f8bfb18823dc2855c3ff080a2aa41798c7325d62e0a7b8c75d144e27dc0f38a21143e2d9447e8c050c0a42aa0afc15f15ed) (ReplayFast.packedGroup 6 0x2aea6c4c00f1a6f00fc40c8256837f051c57a81bf15f90b36376852508fa34dc75041bf8cfe16f40df8093059a33346c4805720f13626666917b005200b4a8080f687f316b49d242cd828e19fc2de81bf059a099c010875d0c6a0fe443a8a21144e287c61189f717f62eae44d88970faa36243438689175635f41e39543152936265548d7d15212eae5428bab15590fe631a875d039a21d45108c231a86358c31a85ad05b2024c3cc8d890dda149423e937d09910b362d6802d0cb230548bd950328464a7a0dfc5bd0cfe0b3457e875d004221d450f8b6517f628844af8c2322c645ec1fc8e21001e16d431680d7154a41dc57b81bf134238ba710c2d91eaa50d43ff83b911362d6ca7f43f9a2c645ec01082d9005a073471085b50c5a03c4732824d07f2239a710cd8929fe003c7aa87ff16b536266a19488859b16f433f80210eba38847978d8905993cbe133879f0f3208043ae8b2915b62bb455986cb1a6a21d45108a1f13ce2fec7468f2f140e2a6c2a082e503621f6c4818f2b14053cbe559917b11ca2b249328d8d2762003a166ce210b7a00843ae887527e60b6433f87990eba18145108a1f13ce25b44af9485291a16d431694f101ae03c401f8e47049a1f0436491c31796240c5528f2f0d52099c16681a90e121c1c29f85b9151606fca7b51c387ee0a4410c91c2a91b19fc8bd82d911ca0fdca44d435001d52168bd82d92a46226c1dc9435001e16d431694f101e200fc723824d059a1f040d486c9154a35f45448d35151550d60e0825105214fce3ae88e510ea287c5fd8a2713ee19fc8bd875d24ca003c377825105ea3d54a5487ff03be22c48d594c8a4cb073416c85b50c5a53c402b80f1007e391c12687c1266e08848e1c4310579388613385bd0f3e00843cc82010eba18d48e18a071b124fca503cb2915b62bb454d86cb091a34d443a8d930362288451385a50b4623c47958c051c4226a450389050b921f6c03b9264a833004c26e53f38c6a2394a9151c38eba36248e152ed8dda14944ef51c38c0a1d7401082010f3216f413386a905fe4f540e682d91a86470c14886ed049a4df497653d596522b6c5768ab30d96123469a88751b262884513885912be27dc8218183030a46ac456856d101a0e5c98ec13712e5470e0e686a905b219fc3028d4305220944126800f0b6a470c319852325db00fc09488e525e64bb443a52f3955a30bc56148c191822a8a976ca2713ee287c5fd91bf12e65104620527b954230bc55b51c385ee52b22dec67f028e00843cc875d0b7a1f243f18e4116da03b443a8a2113ce308c8e192639d1a2c828e1c7c9112e226431a83b927a93a365948adb24f62bb22dec1470b7a2bd2314c51d228516f633f93e100421d742de85ad0c522db4129919724c62ca454a88751442308c746863517163334315800f01e6148c9794e8d805a335c44d8ac30772470c74652638cfe2db48cb8253005a498c37781c105f23d54a548e8d2639498e33f8b6d04a64f84007917307ba239a5d5ce352a8518a62d6867f27c2196460a94f1171603cc979800e8b7b1d7401087990cfe2eac43a8a2113ce30146118a2713ee16f450f8bfb27c2498c84f862904b64bb2314c86710c61f043e287ff0c5222c4939c3ff076d498e33f93e124e6096c12c92ed24c619f428e86c10c65498e09180ed0c66148c00781e585f60794931803ea4e719fc9f093f324e619f29f9c0ed024a4fcaa07d2690a3a1f129f0c6ed0a4a4df482d835ca7bb4a4401753cb81da18ca939c51d0f861f1440b8819264e218c319526985e649cc01745bda2c6465c8bd8b8b24d22b545738b2919862a5424685c1113616f42e4526984a6003c37782f91eaa52a43ff9268a63b1ffc0ef8b3913e14bce377905b007d4b6e431861f29014996009853b09b9470e8b981c1001d431e2cc90c6a32f0f8c16c9196975719fc3ae883b23864eac8bd8b8b213e218c5d587c0a38719fc1298f5516e21f043e1886528ea18d431183b507724b8a8cbc2532327073414850e585e644fc9ee436386c63c7a6cac2531eaa2dc46ca506385c6216a81dceb7001e1bb498e4eb78dde0be475b4f2585f60792785c40d279534c60138b73136a2d442c48d308043008457d4da38842108c01f4d95a2e6003a5a6c7d520e62d346824d159f7e2d34a334b6da58e4bca010c02128c5009612892648043051c3ce8da300420b6c01286630fbe024c45489d320f2236c090802f07d2526a012c84500492936542904d14d5221696385ad13a202449f04025804a051c3ce8da300420b6c3ae80931a2a221453d8b29149a3bfc54a8aad036e0d7c43b8da91442287c3ff8c2312da2fec4598d9507fe2b0c6ad83cd23860c4a526c0930eba36b452f836910ee287c5fd88b307fe3c54a5e48858eba051c3ce8da300420b6c01280931a2a29344428a8114ee2db477f8a6b2832365645788b30ffe0ffc6ca4b6d899a34445108a27143e28a46248beb134227dc5fd8d85237e31dca19826713a200ba442c75d028e1e746d1802105b600940498d1516da21d477f82db149a13345108a1f12da2fec45788b30ffe0ffc4428d9520c64f9a6cac2db238236546ff886505f61efc5c8c525001d22165488aa9036e0d7c8e08d95110a0b845c8907896db1d740498a4d099a21d43ae8a27143e27dc5fd81e71166)) (q (ReplayFast.packedGroup 6 0x15ac2b09278837f341c42a918a82bf2bd43cf879904021d74365815f15b62bb40df8a9b091a34d40dc81b1140e15043ed8a0314123cac717415f8d961e643ae8e6510ea28845138a1f145231244f389f717f636148df8c77195a2b7c5fd88b318ee26846118c0513ce1b2c2468d3511d609e40af8e8d27f62a42656ccad159939963cc875d10ea28845138a1f13ee2fec8df8c77116639947b48ade9f1f0f341ad8f8d99ae103c7d4803702164c927b4c9e71342308c60286cb091a34d4475827902be3a344728a869d1b46340d8890b1e56240c182c3050b8939965668a8918462684801918d1ed1286e3cf816b028e00843cc875d1cca3a345948b2115b62bb40df8ab30d96286c69a887504f2287c5148bfb1b0a22cca488fc111ca26b458b8f290fb53a36732816b028e00843cc875d1f1a3a3456a8ae7155a21d45108a1f1452308c5fd8d85070e22bc45982a7299210644728cc31622447444d4f8d85fe1e643ae8ad315ca2aac43a8a21143e28a46248c2317f636144598531296223945878f2927f53a3673282ff02d61d743658e8d14363e3443a8a21144e287c5148c49184626844fb8bfb1b0a46fc4598f8f15c62a8c7cbc3871ee13e3e45989a11846279c36588eb0fae057c9fd94389f1b3a34732816b0eba2da47c7802f01fa329c3658a1b115e22cc40688e51f1a2a8c2988ab89f1b1b2c43a8a2113ce268447587d71dd23e327c7cca704ce1b2c50d88af116620344728f8d0a622ae443a8a21184626848554f8d95462a7c43a815f14413a363658e6505fe05ac01087990eba2a847468ca70a623cbe4728ab696d316645b44e8d959a21d47e88ad11442287c5148c4924962d346118bfb1b0a4fea732c75d028e00843cc8e6515b62bb443a8a291b0a287c5fd8b21037e2ca43658d3504f21e7c0b58a1b115e3cbc4068b171e521f6c5018a09122e244c86691089ccb051c57a8af702d600847328e8d15bd3cbe3ae88751442287c4f38bfb1ab222cc86394c09d1b1d743658a1b05e60bfc69a8875035228845138a1f145231244f38c23134227dc5fd8d851ab223ac8df88b30fae0ffc0af8f1527f6431c55f83db23d53996010816b0f321d7443a8acd0d961d745108a27143e28a44f389f717f636146ac91bf18ee22cc1ff8f15218e32b67e894a315a12eae24689e7180a48c20b5c16b15f50cce3f1919685971a1c3448fab1ee2242c9c688b082ef094c8b9948882d7051c01087990eba18140b5939102ee2c6c9c78ad3163a2c8443a8a21144e287c48c89f717f6342c68d90dd054615a47fb84b512ae265c678841506660a743e9826d1cc505de0b58147272200843cc875d0c0a05dc5948b2f15b650dc43a826b9442289c50f89e7123227dc5fd8d0b1a36437415185691fee12d44ab899719e2105414e87cf04d61c1a0bbc17702d600841658d0c96ef16b42ee45bd87c607341798328870f1f5c7c742cb8eba1e645108af91846279c2d685b70cfe1864400880724ee2b520bbc16b028e4e4401087990eba18140bb8b1b271e2b4c58e8b2115ca21d45108a27143e308c48c89f717f6342c68d90dd054615a425a813d1fee25cc4ab89970c92341444d87d30fa20e1c2889242837f32b4746417782d6051c9c880210f321d746868a21144e287c0df89e713ee2fec5948b2f15b62bb47468d0b1a36437469a848d19f21f3c0bb41bf837e28844f38af90f9623ac9db8ad4837f2b9c9db8ae882ef0a8c0c18fff1fee23fca6d416b908a518c0df80930b7a1e7c33f80210f3208043ae817702d62ca456d8aed15661b2c69a88751442287c4f38e8d04f20b2c17f82e50362281c4818f2b0a82280c3ed42cb95da2b6c59486cb1a6a21d451089e71d1a09e451389f712be30142468ab30f3e18141658b170d0e1a243008ecf29b63c82300c8590b4a410c0c18185235622b44068397071e24440818f8c85972bb456d8b290d9634d413c879f0c0a1aa486393d5005e150407e8f2082ef16b496392930c5614743aa907882d71d7443a85bd037e25f433f80210f3208043ae8a21144e287c61189f717f605ac0bb82cb0c6a53fc5bb8a1f17f6289c4fb8a211846003c3778d37025218043438fab0c9219345738a8b237e245c51ad00312151806510860516223994172944114690b2e44d889704f62eaa0bbc97d012619fc86393ab005e0b2c07e86a90eba05dc00786ef151a0b9420a8a3482ef287c5fd8a2713ee28846118605150a2ab40079003134246fc69b890b288204a4620891682d706fc2de867f004205ac300817716ef16d4316862b01d62dda0bbc75d0f320bfc0bb8e191442308c4be889b0772003c0e182f506520dac7104d378dde4df469b4e6593ce2c445688ae3001e1b2c4d0848d030223ac5ea87d70376410c4a48e2fa9b6244a0bbca2118462a845518aa929fe2ab47f081771135180601085bd037e2884611897d0cfe18d4300889b05ee0ee4717851d005e089e091822728f538be17b85b50c66015c7cb4227844e0caa4bec00d0dda4c52300ca21184618d444d80210772003c0e182f528f60bd40e1938482ef1f545108c0515422a8c5548aad091a05dc2e4810d25a505ae049867f218e4eac017816b059716d44be416b8cfe4eac8bd8093218e00bc007883b0dde4df417a81c30f32095c0b582cb0c02022c8f84e21985e) (ReplayFast.packedGroup 6 0x16ae3ae87990c121f7c04985ab11ba22a483c884b024221d450f8bfb288e00bc1f48e8a8b571e644cd875d11b621d450f8bfb0b55266e3ae8609124b21d450f8bfb0fbe024c45788b30ffe0ffc4928cad26d9249643287c1073e22a2304c7df1706198c30d861d10ea287c5148bfb1b0a09d445988dd0c12532213ac3e904a6520443283b4826f01bc02c8021028e04dc57a41778a6205da09bc75d026e21d450f8bfb04ea2ab42b1c531133509d63ef827510c64bbc12d883b0f8104de3ae8799026e236c2b18875143e2fec45787ff11660ffc49285ab8b563a1c55145ab90ea287c5fd88b3115e203463b8a291b0a1b2c51089e71d0e2a844758d3504f223742d54925a2f62e2c30fceb7001d158e43a8a1f17f6468c43a8a291b0a287c5fd85630c1319745c182670c6a1e7c44988af116631dc40688dd2a2a16ac2988fc1157e2ae4057c925135a02ba2d5caa915462a7c794910b21a901be0378afa88c7279c4c290650e1101be0a38059004201bc57a421181ae510a0bbc8dd158101be33f806f026f1f7c04985ad0cc6333431588a922f641e428e883b0eaa1edc1f4942280df2bdc36588db0eba21d451087df0f3204dc03788630b3e22a44c2883b1d021f0428e828313a600bc1f58bca82d72aa41728a9080df21d43658a1f17f6289c4fb867f0fbe1e7c449816b0c560844037851d11621ccc8d589d302ee0a8c5468af31a6a3fdc0dc8925135a118a09bc8db0fbe024c3cc875d026e218c30f8e808ac72e0c3ef92db02d5120e09f803e842319fc315851d0fbe274c31680d710ea01bc365816b1442279c4af879f112622b42b6880d04221a242418d3511d609e448888f716a23c344948a0b015d120e31680d715462a2ca218f3688c73c34057421195522a44a218462826f21d4037867f0d9605ac51389f7143e2fec31a8669059a04dc4588733235604f4151856902ee123469a8d930306422a0bbcb5b154504de5c182d90c6a1b2c3ef879f0c0a1ffc456856d101a3d5409b86891706099c31a86cb10ea289c51089e71352287c4498605122223dc5a88929141602bc551800f008205dc54582e5120616ac24184b50e0a135c2c387da82ef2e0c13386670c6a28ac4808a1f17f6080480e81cd05ee23741948ab906820dc4108820314ad02be3658875144e28844f38a291b0a26a4602848d1a6a23ac6c985c90fb6169447f80230b0e46c40d884dd015e01ea09bc8751442257c5548ae312e6123469a81371b2606a442c8391072e0ee4935406f8cfe1b2c0b58a2713ee28844af8a1f0fbe1e7c5688acd15421a1c344806f0c5614744e98a8905ca240c0bb88ad082e1ccc47b89a508c905de31680d728861822037caa1143e2fec5c18b5b04ce1a2434386cb144e27dc51089e7143e224c40688f716a22694505806f15120b94481846511fe31940c191c50e1214fc3ed406f901a22b4133820105fe18241a7806e82d71f7c9f0945107d20b640bb40598c0a1d740a3816b00b22bf457a856315ed042e085844a8ac72be440088af0ac651220afceb70b5a40ec00787e31c821494963901a80b32bec0a38af50eba329c02c8a1b02be1e7c0b580210f321d745038875144228a46c289eb15ee28844f388b30b5a1b2c6ac93a5298e31dc5108c23116626845068f97154927ae61188af11660a9c4f54a0d9552283454849eb94462ca44f58b10944722bc45982a718ee531c96382670c6a308c4d089eb2976226a503c05902d622cc0af875d10ea52f4a638a2113ce2da445787ff0f3e1b2c63b8d590186281c5068aa4940f3a1c54240c38cb216b42ee90790122390435e93e280b31d746538a071446057c0b580210eba016459486cb10ea288451389e713ee356452a85ad115e22cc3ff83ff1d6e003c07a82fb1e4a40341d88e83258e213c061814f24da0ff252ac5ad0a4a0b3407686650c6101665038a231436057c2d6816b028e00843cc82010eba22bc45987ff07fe21d45108a2b1892308c4808a5500b2030c70488af1166308c15385b70c0a31dc4d08a8d200638ba061c79905ba356c5bb860306ee470422c80c320f138be7178fa3122e103c55d4e2f9f1e2afa6adc7e1195b1474425855694ab4b1c3f18d5a9447057c2d680210f32051c19992c700b24e92503c15f02d600843ae8b69140e329c57e875d10ea2884515890111ca2bdc61188af11660a9c63b89a1151a400c35485b7040218141a48cad1575016602c8f3b20363902503c333140d286e0b580210f322b6c50d879915422b549dd89db146e29141c38c77116654544728ad11f563dc43268fb8943700843cc8adb15aa057c0b5875d14362a2452a8ad110ea288450f8c2313422fec8018e3515a231dc457880d10ea288ca194a558f322a2456d8ad50d961d7447688771442287c4f38c2313422fec6ac90030cb21aa45448adb0b6e08043028c77115e22cc4068b770bda21d452a8a2b06c224047978cad879a3e3250dc5ad0f320ccc9638a070fc22da404993a4940f4b1c78a9269005e0ea44e890e500b1057e57d879f02d6051c01087990eba286c0af8a06941b0b941e18a21143e308c4b6895f13422fec6be838711663f047748957021e041418881b1053d281e56a8b1b15ce2ca454a88751442289c50f89e7180a308c4d48bfb2006463445788b3054e06fc4858a0d101e)))) (q (q (q (ReplayFast.packedGroup 6 0x2214963909f1be212b45af869d1b1109f601088d504f912b63768525095909f6010875d04fa232c4698ee897572f6c11d427d8042235401088cb0186008440a88d304fa36c46dd8cad01da2eac12c92b72196217c84f4dbb902a39ac63d8259256e205475b93e12196003c42f8f249b63234c215842d117622fc69b93e11b62213c0074db19cd6003c2da82fb10d2218c07a8dbb22e5309e9d38a211846303ea9192de97571f0443283b693a3096401f4885804209f640a82530f821f0c2919405044f21746d890ca8187211401082270eba024c13e887506322354061431980522742061c79901260084061802d0cc232b2061c5ad102a00bc19980c3274a0b640e68333102a3d5450f8b650b5a232c31a831907720a0c5b88b7d0f86003c432861b0c460224033913723e202641ff90c3184e345c5594319839a3d54148824d03fe221418c832f05ee2e4474e4319811e022400e800f045a0c6473f488590ba21843df832f0a4a4e8213ec22700421e7416d871111aa09f2388c885005d09f601082270f3a024c16d88150e2209f460782db0b5a20542f28b5f02f24f8c49f869d0a4a362213ec85d04fa2eaa607c021102a3d540498c0f219e432c34e8f2f8c3652dc01f4c0f8f3a36b401088bf28fe003c1c18a249757217443087c105023b22388cf5505e63c5489f8bab181e10ac2168710844f21141134f2990c20caa6adc86101164ea2113c02111aa089a4f1c5b313c5089e6ad802111961d741138ee990ea3aee5108c231b2938be9b78b209b2b2bf470c8abb0b5730bc5524227844e008440a82f30b5600ac01480ed1e2a49a4852842d28d2096c4278b908b57089c65683330b5532b60498cad005d16ae1138093004220543ce94a1005e44fc6ca42278042232c46a8d5b004216ac3ce82271c5d39de93d8ada9ccb2bcc57e8aa51f6e2aea717c75d10ea288461186351c432a947108afc844f0bcc7178125044d38be8b188151cc916ae6ad9163004220543cc85ab1c5e048c0928ebb0f82476c1c183309c5f212c3cc801b22c6024c010881529a219f442e88630dde1bb428e87c31c5e432c74b85ff09fd16ae3cc8d5b004216ac73b43bf953e0efc5364e8d957e30bc5544e77a2c625f440a8e8d0246049473b8ebb0f82476ca77832e9d77219437781d728f53a368b1897d29a20fec43286ef03ae0cbc73cc081001d16ae3cc8d5b22c616ac1798021102a51ec732d4d10cfa217443186ef0a3a1f0c12c8e2f219e4ad48654e2f917e4b843194d5b91a600826acc7b7075210ba693c08d14452dae0388b6a9a3724fc83c4cff90b23d32653ceeb269d2eae129917297070ac40ce81fe96d317c42ee4a5590b2170a511c5ad23b1286e28e90f4941b2d844544a0795860d6c54a49eb8a2a146426549c18bea0dc404581731cb526ce4ef8b6c935b4a94963499b928e06ea4cbc1f1263d24961a48cf2920f096c0d3488f82360474195488794a2294c6178a64815f279c5ea81b9015d15862d2807a8abb317c0b1864d0c9e1adc5b989b30b1215842ae483d8be2453a3edc35514cd197648586299e564cfc4744609900a493a300c7e10c5116ae0eb819b032e503a010c02115fd161e42288a88ac7093c0e392f489630be44474465900a061492744639c8234da159d28107690a7617c83b484eb368c1d8426b85660ec20c1c2e5120505de146913a828f092c1d741379dd641e2037ce4110323aea02cc9e712da27044c2402195f601bc02c80210eba21d433f8a1f17f6468c33f84b08043051c57a875d00b201bc01088dd2a3d02be17281b1175633fc4c2402195ee01643ae814700421e6403780af171604dc0bb81830b5a333431580f3108a20ec42688a907d243d41d1839d110e14540079567007d060e99c939111262ba469a8875144228a44f38d8511d61f2413c8c73152e236c5898f290fb62eac504864b122505de3ae933915ad04de3ae814700421e6403793910c0a21d450f8acf295622b41358af8815f4e4410086050c6a199c5c1865d0cc6099c43a8a1f17f60a74a998a1f16ca2fec5108893040218140bb81371c0622cc63b8ad716262ba455780af1f8105de60289e704022b545928ae719f2123469a8bab0b92364c0d48a95208601a442c901d1cf20cc40c188dd25ee0d0482b4137943e2fec51389f71442279c09b8465144e27dc4d48a21091a34d46c9827510b2257c5898aaf02ee1a1c34482ff0c010a7643a8a1f17f6289c4fb8a2112324e441c2846316364e3c5698b1d161e22c49ec87331c061a1c15184b51fee255c4cb829d19e1118e5148d85143e2fec5108c050b0e118c7018ad716262ba4794848d1a6a2eac2e481a90ac62a5a2c3cc0513ce2b545928ae719f2123469a8bab0b9206a454a856380d24a52231ca2113ce289c4fb8a1f17f604dc231846584ea2ba2231ca27144226a4602848d1a6a17246c981a900d22164860817704eb20041354177980a12342e48b13152e2eac03b84630b0e241ca0c413795ae2b4456690dd1a36342c343868919f20a8c47b89171216269425c8465090e536a037cafb00de016401081470eba04dc2b18275155621d450f8bfb02ed09d63ef809304ea349c015802d0a3a511c8b09143107a003c376936484eb2e0c30d861d04e9158e3cc875d0c1216ac4928aad194e158a492c75d1249) (ReplayFast.packedGroup 6 0x29ca686c02111aa549c6864dbb999a41e40a49422844f211412c88230856416c11387c282bf4adc411842b02be37c46d8c2fb09fd1c464f38c2312321c425efc523145e2f7c5af49b38a4626ca517ce4126f919763658649113628dc4f49073146225fc4de848d17aa3f842e085c90fae21642d18391071e04040c2865c8f3b0d347db40af95f6008446a80ae8ac70d7c51744659442308c6c440c584ee3ea2061c2e3139502be05780c30042232c46980c508ca158c7c747119b82362c68187cb22e214f41dc811104ee0ebc485823913561eb483a87ae8ac70bcc01088b9117e1a7434d88450126212c46985ad10d2529c23d803f09fe4e942ab87990e2244fc1258e4489ff18748bf44658042232c46980c30eba119443a8a2109fe1e642b18afd10ea288461189e71f2e21d4510936f1e99158e5978a97158a3e3485444ff90ea288470c8f3688cb008406288bf0d3a1a6c4658845109a20ec42580af01861d7430285b71a1a288423284cd0f322bd457c8afd2722387454644658b5a4e4457c8af50eba2bf459c8a211846024c1c28dbb1ed218d428485570c6254ec3ce8d03077248bc01f43f9801614a2062c0af01864e441fc84651a1a2be457a80211442232c57e8c2313ce0bcc3cc8021108a024c425875d1b16340c8b88dc10a7a0ee40d48635171636c442f85b323520cbc865800f070603140648563280a022c27f802f0aea155a6d8cc231b8218d468189e70eba45c413b81110f9624641c286190c5614243d781850542493a6accb8b22c64eca232c3f90f32008405788cb11a6030c3ae8f711b6235647178021018602bc46583f90f321d746d88f71274e288461189e711a60e14232885f21960ffc41f8f978f9645c49b993ad25462a426d8cf71070a16b457a84659ab22bf431a862b0a124e9c51089191846279c9c893791f8e340c3e591710c3214f408887af04ee11926acd3a71442308c6d88d589ee32cbc54b8f2f958a0f34a2f43f98042232c422809311a6030c7978f7107f23e3e6868a2118462be457a8d899c3236227b8cf2f004202bc46588d3070a030c9c8875d167221dc5108f711e6e3e347c785091ed238ba7c7c0211076212c315885f0b66432c263858128093e364448b2e9ee30084465875d015e2ce4797838501864e442d6862b0a122be457a8f69951a21dc6dd8a211232308c4f38afd0eb23f1c6c58d030f962ed48b8853d07aa1ebc40281b1249d3cde9c88f4d1e6e2cbc54b90a915893d365908ac121522a4a79bcc2313ce37045768adb24c62a6c3e793509e5f18d401088cb01863434781ca21184639de57c8e1b95fa370457a4dbb944236c66118d899b822bf26acd473164134c66e094728abb0bac1c840af80421d7446588d31dd200844658d0d1442308c57e85ad004202bc33f80c3108a024c46993910eba113431a8d59274a41e426687991b5a24fc43a85091442289c51489e7123227dc6c28d3116362b045558b0f163a29748c087d30ab934c66d88d890f96362c8b88d03176a46043d7853d04ee0f1c5618abf14a608fc4018d309b132c945628b1314fa36245304db1955a2a7c5548a6b14a236267df855c9ab31d7443a955d110902be01088cb11a602bc75d8d0c995b1134a7f936f11121f2c8c08ab925462afa057ccad015e0084422809311a616b468690790bba287c0478b650c061e6475894e2995b030c01088cb0c6a343464eca211846113457e40af8042232c4228093109a234c06193910eba343451089e7184625b44af8c9d195a35645908ac915662a6c58b8b2f15da283c67c80af15021e6456d4d59889a53fc9b789670f962a5c58990b515d132b62d68cad19cb2b245598a9b19930eec1ad82e5139532b666680d7089a41e40348cad071b259c1c64cad9796225487494b4993b257c4b68c2313ce0fdc3ae8635089a2c845648ab315362cbc1dd8a0f19ce0b943ac8a8103521e6473b935115da4b1c14882391939030e42280c2984f10ac01f461f8856187a526ca4d12ce4b7a526caab155a1b2c52648859442308c4428967a92a2262442ca2118460e365428b59153d030e01088d501850b362d6827d8c5a508c2f240c384fa024c0618021102a232c425888507ee309c3ce82cd0d361a7445f8d371b1212b4a23803f001e0e34017808720f10e364268db1049a54f2166c885109609f42d6809300422054166917b0c5a511c65642cd8eba221461380c30042234c43a8a2713ee28844b6879d0402232c1fb884d109609f42d68093102a181433292c70cc2099c7aa8ce5199236ec5948b2115922acc54d8b170d960eec1ad82e519ce0b3418681a9001e1edc03492f5008208e46ac81291456240450f8b651442257c1ff8443088a0e3470d816112cd36ee3ae80c3110a18d47814d59a196218403381ff0142516a664c5ad102a00fc664852326fa11dc3e1863310ba35648674ce584fa4b1c31a875d110a030c0108875144225b446583f71b6206a459c952515922acc6728a9a984f008446580c3110a0fdc469827d01261e64613869b0d3a34dc0ec8d89095a00fc16d85ad001e36c401780eb010e177c09385f102f936c612692f49b131a7434d8f2f258d309e13e82db110a16b40498021102a309c8bd862d195b1edca119078984f008446580c3110a1e6431a875d184d221613e85ad0042)) (q (ReplayFast.packedGroup 6 0x44de11b823305a607fa79ec1a92425089646f82249c5f1fcc390465da1aa0d34527422595fa2bdc55282cb044a19744668adf15e6192479e8abb185e28dc717897b0fba376c8048a729e7b1b8479e465d8cba233411282cb154a3bfc79e86e10fba1c843919457039e071494b510983962f1261ed45712ef530c87b87c48cbb2a941658225119a197456f8c3d0bf20dd4448885d10be2184957897701ae442455f8b1914ee0ef46dc94df1bb5442655d8649077a30bc518897f1b722bfa4bbc9770c5930f656f8a5915e6192455d8c3d185d197632e8aa492fb2fec745465d919a08941658eff0cba17e41be80191122217442f8f3d0fba25f472287230996073c282884110a21f047b392269e7b3654717ca3117f63cf457f465d95be2964717816b292a2afc548865d163101ce1ba8072a20b049c0a1817ca1d321a40cc8722a1cb0df4039422591be089232ec4050cb943561a1834714a530f651e8901239d25de31991630a8e4a9c948867c844b23341124315862a28da3cecae5176a2ba2112c22511c22bdc3ce8af2923f216c7b6479d95fa247c56f864929360df43ce491f86820dcc1ba879d29fe19244bb465d86b201dc139cc3d1ed908965798af715fa386447082250596197444882730f39197642f862d01ae2bfc5528abb077a30bc48f8db884e717e432e8aa4812b015c08a8094844b238431a860515ee089458b8aa916322afc1398e8d077a1014985856d146220344bf82eb263a0e4280fc37d1121337677c8a8297330b8442c8b99065508964708635044a1e76552879d15fd089647090e5154a08941ba837d1dfd089647091630596224442f8cdd044a3bfc86a8019203e140c2c88851099608dc00681da844b218442f885d22c64a9c1658f290652048c33e85550a8e15344ba8633284600ec01c813f21ee034c3e2883310a6089416f50e5a1ca2a92717ca8d05ca38bc57e50e58c6a4392717d2231575197632e8afe92ef2bb457794d514e2295c55c8e2f12ee3eba872caff21aa17e43cecafd082a2aec6178a3d14b224043ce50d595fe2bdc32ecadf082a2bf45678af515761d841de865c997332e457a4fa3801616d47d18632a18f3bfc55642cb8596235c01050ab836e0d5c6045077856e07fa83ad4bf164541262d686590bd61772686c48d15b9291e1438289065d0b2e57b8021119a2bfc57e8021119a0b2c6868a470f2e1e243ca8aa5003e3bfc6a68af314e62aec52c8faf12ee376a6a6c08f06ea17cc8244a4791c200824fcca7315762a341ab82e51a990b2e16588df004125060ca800e859700843ca9075154a1d741658acf15e62aec1de84050cba2b7a165c02120ea2a9421c8795159e1e5c57982cb13f2250451b897b14e60d44a5949418f2e2bcc3ae90ab0f2e1b2c5798fab070e1d744f38d0714e638644a049f98d962bcc3ae89f313f227dc4f38c231b0a291c6838e1920ed0b2e36587970eba0b2c51b8a31147627a46a78bfb1b0a341c8348a7315be079c7df84151f3a0f1c32e42cb8f2e1d7416589f32157290c70c8fab070e225c3ea90aa85971b2c3cb875d13ce341c5398e191f560e1c1658941a15629246c28a4512f6250434486b3025a07a492f50aba0d229cc4a0c6cb03ce4a2c25b8b7485973eac4fc89f71b0a291c83488f51282059416586b2a0ef3eac1c382cb1f7141d6010878915e93cf657c88012a0934362d68659182a17ac79e8d0d0bc1419620a8aa2a08715d44ba4ea79d4e2bfa81dd38f16453ffe574880115dd3fde1a28a9892eb18ac4ba863296d701e45b54fe185d60ef48c0840126513f463fd81c90e4d3f060e987269f4715e42944c33986622a27cbcb1302c62982756c34f1589348e01d800b0a3e03dc3194bdd8886111414a812b17b933a629e947680bb017469186330a8e18b24bed17b22c614948bd8ead12f9095e12b8ce9001d3e3e33292c70fce3d1c14087c09dd3148c4ef4dcd95560ef456043fb96fa0a0c1fd4d59828605340694b8586d6523a310c51d17090efe16b84588577231c113c03d007610ba057cddb164d008657d80af00420efc46586210d361a7415d8227007d0aee01088cb285e211445f8dcd0575188601080af077e3e3c7748021108a234c15d88630dc61b943108d59001d3e3e37088150fba44e49f087c11c8a096c01f8f69885a003c792c5b51e493ba601088cb00423dc47748f6905753dc63f98c6f01da4a4a7b4c0211dd21b8c37286212606003a774c6e1102a1f743e0825316d93916370937c877f00844658021077e1a543ae88d515fa3ba405785ad0eba0084a17878d0f160efc42288d50d2a21d45108c231c8a4e947a686350e4e226c43283b91d91391650f8b651442308c7629523110a2f2c31a8895139654b454243bf8042232c1df4d0d827e508a1dfc0210eba234c46a8ee9015e008472290cb11aa1e3496f8021015e1e34a17878b10be234c42e88450e4e3d347608bcb035223543ae8875144225b468683bf0c6a41e4034830f150a10045434f4d83a64b1c9d243bf8eba00840578875143e2d94510895f12da50bc42e88450e4e06a446a878d1a1a2f2c7608635199a41e406b80690aba0c3c1df8a851bb629a22aecac3155a0ef42ae4e4587fe02bc3c6875d1c893cde2a386329c8b21d450f8b651c3938be55189bf1d7938768828df186a6) (ReplayFast.packedGroup 6 0x503e430885d04b237aa9fec2df04fe0a241d753fb95f22aec5468af517662bf2942d3e5250a18b29f9c285132a0ed20c9c8df03254fc60068f0ea7d30b8c54653e59716095412592ff001d4f8e37082530fce1f129f0c01d046d2dee7178b7b0e414f768668444a7ab0b8c1a18872a7974ca40798f2509ea003a994c03900764ca29e0c095065d4efe5948a8103d24f927ffcfff15cd4ede0ff8234a767354c74551a9955246a455f513b8c9244ea904c6e5241109ae13583b48d5f2adc5298a6d15822a1c17186aea7631f2c54b539f913622647c687cb26dd44ee44592a322762b027b5c2f91ed549060ed9136a43b29748478a92a277225c66b888b0f962a4a88ad21d1385427e1e680aaa11f0b8c84750978f2244ea831c633248218b2829c343069629a2679c34319e53cf65618a6d273e2b1278ac1cf0e45077614581dc969b0a340ee4995851e0ff2439ca7511351cee8318a44867f148c9778630832723844668abb15e62bdc56f8aff03262be475388d715fa0cfc57a905325450cfe56f88d715fa386457f819315f22bdc3698abb15e621cc1128f3d05e6102c86e8a45148626f44bd8d4f18464314682889b231e1f443e983b9121e242c19f8a7303d24b9c39d88f11e5611742e0433f83a24e6a0c9caff15762bcc57b8adf1e7a21cc11288d71c322bf478a8af50d9618040c98a730ec634548d0834b03d22d34405880d067e2914521897b1846415c8c78859088e243a19fc40b1c5a323c5a8948716e628f40b083d11329064e2058af715ea1b2c56f879f15e60bcc1c2820106e60ccc0c98d0524b228dc51886890d0e25ec5fd88b1101a246c4968447081621642d292d1067e415c1a6809e888f26f442d82478b820bbc176909683271b2c3ea87d7088e291452189bd1846431444d918f0772243c48590ef0652255403481a90326171c42d84872229064e496897b081621642d188f103d60cfc82b8193069a091c018809e888f102c4588c411c5a323c406948716a200dc51e8b7312d224040b083d1088d3c5643982251e7a235c17986e10f12391484d87dd0c024ec49c68723007e03cc78a800f0b6a427c9d98325276d3c5624e94551e294d8e17788f08c030bcc377825b27624d8c40b803f01e60ed4300913ea13f03d42da82f300764ecc9db832722e6254c84f53b781ea16d40338e9903c94ece04080a100cd4ec640c825926c54eb6565816314cd4ce699c803ea75750ac0eb828b22e5427e07a85b505e6427c7928633073614749ee4ded8fe237b2483c6e105e6072c483539d85e64ecc07a8e9912a20c8c033538d8052074c5e35385a27e00bc0768950a6fb165c280537986ea4db29b8c79106e64aba9b6c2f3227e450419581d3011600ba9abc6e10fca4efc86bc72701261c8a79ec8cd151a2aec57b90d715fe235c70c8afd19ae0f3451b896f26ae3a9c37087891e794d5e57e8e1919ae414e8298a30a6a3403412f509b8f120e2248fc2e30686426c48f4efd9dfa228279ec7dd1e7a1c8a99cc42d26714cfea029339214b00fc30fc61f05f603d4852533981e613d401c869d26523da299ac5f9203f1e6c80f53298a4a0d7230fc82d04b2187c37693258a4a1f1a5b5cb6b2425435e46b8a8d15fa233457f8e1921ae2b7a98fc2fb12a640349168066a1af2bdc5798abb15ea335c3658a37146226f44bd8bfb21ae0b8c2058343123e38b419c88b11882013c76c531d916622bc1ff87ff1d6d247e171840b0686247a8c3c6ed230d382e3ca8e0aa62b148c9e58a2e975b00e4079862d0c66151c73591630cfa0ed409181e5175a14a4006825e844b089457d4ed785d63b5a89cc1d122710e263708388a61b1e24390422591c2089455252fd980a308c4c28d431731473e8e78a58844b089446688d70cfe4bf457e5303a3024dc444b509ba136415a771c34324260c340d88ee293f32b3c1dd89f8a5fb224c70c8aff25f7492c55d52e592763eb2970c403288501e603c864b0b854b6e03c85c2921b20244864cc18b5a3302953c019254d4a9617f92a4a543002495052d98d52001a95ac5a125f50f261ac83c8a39b0d648e64cc1998217727a6c5ad1e99079607a81e4a54f17c4a3c4d0190ba340280cc76d20314a961729498a5434b9407d52998de64f02640c1d119012546179895081671dc4059529185e64bf2943c75f237d402e179900a9f1f1b847c74bdf8d362f7a0f3c76303cd15ce0168572a503176ca98527f801a4cd293dc6d326ad49e600692a0a3fb0b948fe4d278cca349a037c02900dd187e416861ea4ef0b949f45275a8fe45ea936c15127f949ae17a939ca16321bc85852698b624b62933c6df24e949963af887aa43f16c490f52638b5a4a62930c86f24fd3a8e3778ea29fa30e14933465d887219726fac6e51fa12dde3318b768a6714cc6fa524f85fe4fc2921c57b098948c617a930ca45f00f494351458bb645127f5c6df1fd543ee23690faa2570a3c895522986ee48a27bbc7e51eed488e0ae86b2a3d720140f693d8888f0b1c2234e458fba39128edc045053d30f637087e50e4230f439151d98776484a112c8d70449470e49a80e09f7b30bc8648fbca35744f40e8823704660b440ff51a99bb629da8d1d2250469465e2a48720a27b072c89e518b8aa21c828bfc5f924c108964708224a27707441b99139a27a))) (q (q (ReplayFast.packedGroup 6 0x4adc5e081f5265d526658a8a91209a29da8cbc9e918921c1c9e481b715312eae51e896f232e24045d58a9ea92b12fc27e5491a69e177291ac9750a52418c0159234a91f1a6c34e9122a91b07d433c548985e64a541f1828107695216463814920c618cca3fc4731cf551e62628750857720bc15d54778dd213127b4c5ad00160bec07a8f69014a2e2c2eb8066a7f710b4079947291430b8c1e688a0a7ab4fec8a84b778b5a2ddc2ee932309fe3c9253ac3cd27a9228653a88a0a86716b4a19546980d218d42f054338d3620ac29189b30c661bb436053fb82f6046c08f85e09f6f460451e89011f6e29625a1c0830bc526b62f985ad229e023c1ba89ad0be60dd45a18093112131162f78c44a32f2f2c51b8a3d12de24048cb823aa62b3cec98a87c2a6a3278c0bc800ea63f460455253159e7645643e3526186e616f28cbc3cd061544ee88383b2a23f0bdc5db48299052447a891c4c528913a96a2384732891348e319862b0232348a737c8cd176539ae006803f098a20c47524e6986ea1e0a6efc6eb05f200fca0288312245370e418800f097e39ea447c88f02f5360e2159260983f20bc26187509767064c0f28bb30dd21bac3738c1f01e605445d84d71a256214a60fc8e111be064c5d986e70dd621940f28ffb01ea307a45ecb6b1cd622f260fce831791305e4bd8cf28f63370c3d84bc9886a2d325d9c8e10f392ec601c800f05f62d325c8ccc7007d2b5e6b888ae8f3b079433f819310da1df446b8bad0f3a0be4663803f0d2e03cc0a88953076e13d489183b9032e1ffc57f88af1486308c57e939f11321f247a1479d832621b40f2877d175a235c33f92ef28c61e74409894b0ea64d940ef80ed15ae2e44007852501ba1efc31a87c915fe27f45228a4312f6308c44b8bc895af2f0c56b803e8f3b064c977946311ae07945d880390d2e03cc5c8800f0f3a11cc06e91631cd6097c825479d832607945d880f302a2235c436877d25de518c5c88697175a19fc3a8875728d21ffc0ef86310a123cd498a8aff115e2914521897b184624645e4879d273e44ec9e78abf15222ecc5894bc99536479c5644bb190da1df45d688df0d492eb62bd857f0ea12e460a78151263d2d369a883b695af20a412c87c718e22e424c6c2af05561d4a15ac2b1056a1d4a0f2c8df03c9252e12987e30f8120e68b88ad683cb064c46b81e510c61bac3738ffb01ea2e2c223863322c600f428a9478888f03d46c18b8a83cb064c3be8c1710da079466384470076238421a4447969a064c436877d03ca331c17c800d11ae305c1ff8bc3084603cc5d6859f1072111c262898d1762252c89f83e32866165c16f8bc90e9a214a5e4c3b910da1d4c3ff8c1f15fd252e17c8009076a065c4a5802b28f611e25d8cded232e072c33e81232529263600483730386377a223c2f903021df41c2886d0ea226343ab87ff032a06741da83b907ca2f1c60f8aef16322b2c5988a83166e2c8c74a8649069622643668bb1146e28f4223890112b22f242214c1f9162290c611939f15f920e60f28c1711ae0be40c9886d0efa2f0c21180f3169a00341ff8e69076a08e40cb819d0eae1d4c26287ff1072307c57f93fb1162290c6118afd22762b7a60fc00d0efa37b441a8c1e90731df443687530ffe20e457f8af511622be457e8a430f961b3473748398efa21b43a987571bda32fc60f84e5107208c2734ce6b08f22dae0158e68969b079417c88d703261df460b886d0c02204c12d8ea328ee1d4c3e080ed178607cc3e487dd076a108c5a683b90b3e386456f8afd112e28dc57a89bd12de170c2e08a8d16d62aea9fdcabf14ee2c5c54890a3116107960c9877d10da4bbc0f2881d288e1d4431984c30d81079646b8c17032621b43be8bc3084603cc0f29463175a2fa431982fb0a12003c23987510ffe4fec98ac77d106a1c820f2c8d703261df40f292ef262907960c9886d1786108c0f254798cfa097c0929172a8ef148c4138bbc9e6f093c1da4d839e6e360a5a6c2f90326518c5d6803f28122d348734bad8326518c5d641e581e64ca400785b503c92f0ea248c6117861d4a0f2c19328c618b43198e6b0a8e149433e800f02460bec13581e4982f235c79281930efa21b47fd8c17007600f440e904f196a1d44261800f05f23adc0f9819d1c1e0edc07688e107721df49fe8de918de2edc2cf8afd273e28dc4de8af515be2bcc32485c1091a2b3a60bc8e111ae3c940c9877d10da305c00682f9198e448c01f881301e640341d883b7032e06743ab84c528ee00ac0928478a8ef0ff46ef837528e7028c0bf81529bbf382c6ef4c1791ae3c940c9877d10da305c00785b328e651a4239835d0c66207c07687530cfa0aac2aa854d10a551ce315862d01e65124a28c473001d305e79294511c82003c07692ef182d51a646b916303261df443687570ea2003c40f92250b66097c07994631cd60eca5aac4c316a9518e1798bb69eb70be49cb4ad79eb62b5aa2dc03d007616cc91b862aa8ab0b8c5495451a796439c01f5279897e49e2891c75303ee0674891803ea8931d5c9128750a88f15e42ba8750a32f18bc23c8545232d4f4e2ba84fc8d8b0be49e983af076e0a243625441850a45caa1cc6d30f594fbe9f7826a98e30bec63854358f962bd2a19d13f073a44ac2a4862ea85f22cca0ccc931131) (ReplayFast.packedGroup 6 0x456657e93a5272216dc5e58b3910f228844428c2312da2614a918541112a437c034810f0092177c30180a900fa24a447a87d70fa62c7286fcb39295a0c349d84223919a2bec45c88d50b5a088c79a934f22c2437c24f9209001d437e15588cd0042232c2d6860521be0bcc43492b722b64564411842b0a96214c1698cb910ea28849c88af515fa1c4457c50df81da11fc15588cd0042232c34a869d0d362ce443c8a2113ce308ca948afd21be167401792b7059e214c3e48fc7259650027e3cfc71649437e24d8b6b199e003a111c2ab119a008434a85ad0446482483c85dd0c0602340418c6f1c921c826ebc0ed024209ac95b42238d2a23342d693a505560084465869d0d3619fc30290790bba01a4301808d0192031c57e8dd70b3a00bc11192d705b2468c86542239bae167459c88791442308c9c895292196501411150cb85b208dc14688529baf2ce443c8a2118464e440168b6b199e4904a028cb904472bd457c87110f963f1c170822303d229ca667c2f9007e0954a0283ae99830dc49574c15952a0f0c5944bc190ea28845158c231202221ca918b1715662b247738a9a968f2c8454d904d15010d760789062855716b4155835d0cb21a5460a8b5f22f64cf40a484c518c243c21aec2ab104a1b9c1ae886f0b5a2d1c99e927517be1314878875118c20adc3c0884502921f04949825103f12d1e15588250dce0d7443788cd0d361a7495b8a2d11aa44845a38ccf291d2d1e41286e7168e149426290f1056221143e04b478dce3a0235bcfe1158d0aee86188788557206c35b82ab06ba16b446a8ad910de231c15d8b470dd22f0a5a3c86f118e10bc15d82b7098a19e256cc86f0076521239ec73d10f123b67fd8b47001d1cf6476876b295d1ade3ba86b68e331c6404946b785560d7443788cd1196432c42280931b7618d43ae8cc085570aac3ba8bc08557232c466869d0d360d7439e803f1062235415586351982327435b8ad9163e1dbc53f46b7a79221e41a98a7885571a7434d881b0e7a00fc46a88cd0d2a232c418886f1cd619fc1ae8ccf098a19e415586b7095644042a58852999f007c2d6800b0dd23a9473d893f0c6211ac2ef80f726be4e941bf86030226032a39ec8cb119a0d743ae873d0c6a330646a8c9d26e91d1e4b68c23089a5034590473da56e1d1c39e910101251cf6437869b0d3a39ac3a3800f119a1a541ae873d19811d1e466869511961e0434e835d0b5a002c42693a50e8e2354667484d81264d3c81180f68e8f1d74466869510ea287c5b28a21184621bc34d869d1cd60d742d693a50dd21e043ae88cd1196206c34e886f0b5a235442688bf1d8a1d1c3ad8bcb03be375c2269019112a0cdca2f8d0321bd40664b38a9f155629ac80c8a848e8f002c23987470c620af407b802904c520c6437883103ea1d4c8b5d4770cf12f06437869b0d3a39ac36f8bc1093e523a4d9cdd9157d1cf68b59078873b2acca218ac886bb0d7437388250c3e4adc4d9940326790d7643788cd0b5a0d743ae881b0eea1e049368d832196232c2168425108a024c1ce8635258e19845aa91df0dd61cf4311800f2966529c8cb54b381125222a53c8751442308c97a8afd26334f3c797cf2f1b822a5a97ac89b1642212e54d942121e51cf639e884b284d477e40d886f24da0d74865842d1b061e042d6803f25ea15d48ef52f590de49b41ae90cb0b5a18cc1d391e896ab1ba45aa803e873b16b4315862d171603b41ce83a9246e00fc00785750a2a4c64017894125e949b61ae886f0b5a1a6c34e8e6b294e4b1c30d926d256e36c62158db1001d49b640d86e924da4adc12582cf108a0af4049874708f9529e437869d0d3639ac34a835d294e4adc46588cd0b5a003c46a884505f603d48b0809304d614a49d28b6aa94f232c34a835d0f021dd440d886f119a49b495b88d5109a211404985ad274a1ba433f875d10d241e41708069294e189c239875b03be0ac411183b308760ee4760887528be272c5108a9b1526308c68154a78dd211f4318874707560af2695d16b0bb90d7643785ad1a56517479d835d0d361a745c8943b1036512473d915b001e03d4931545d8dbe127c9048b7f10d10d766c194b91e76307c1ae4d2b90de16b46958d831036231c216803f183e5174a51c62b1716377aa2ec03f0b5a4b1ca2e94409e5f3704797519795b22cb458f8b3314fe10ec3668dc10ede465c51b5441801e03d4319856f0aea19e40fc82d910a60a3ca204c1f90de1ba460f4ddf90de511c3758fc89b5705b46d54d2b90de233433f869b0d3a1a546ef8bc1103600fc46a88cb117e35c435b4a698b3a214a35bc5ad274a41e42ee80690c06020c00786e910d21d4c4c6912105c2077c11187c910a6160c21d8b3910f228844b694ad0d6e2b143e58ac888772cb458f87cb1665088e1118ac715822b145438d2b14d9088e8298b3910f228845138a1f13ce308c4b688fd16ca52b435b93c9294e088ca518a89152e29a426a83371a0610ec10754ad96424f3ca5a46b78d6e4f263b5876d14dd1ade9e48a2112da1adca53ca9b2943508418746b794523614a518a9129421adaa51c3cd1fbd528650f8b651442308c54b8337087a340a829cb331532414c3a2908c9ae34b1c330861d04960b3c2ce8d7107652f0634a869d0d3621bc46686df1c5e1c94a248f4d03aa)) (q (ReplayFast.packedGroup 6 0x2a545568c1516363cfc3b58a7b10ea395451081491846231c42e88849f931b843ee8e45142a1c8c3e0885321ee0b4c4e44d2ba21e06847a385ad1a564dd443a8a21184629a45af863511aa548a534cf470556233401081a109ae3d3433292c71c8200fc0d0881509ae29a4463885d283d3d362d6917b29720b32534c5ad24ea0ab4a5c8dbb0cca19847208a689a57443c46681a109ae3d1c15585ad15aa2a545568b1b0ed621d45108c231afa47b431a87c922f652e46954e558b5a18cc9498e550fc60b644294f478342135c788c81516da28144a5885d280a231a640c1d31e8d2f763708e2e940b20ac2918bbd286504de2d681370c5922168f68d7d0f9218d43df917b0c5a14743db44d791aa135a34ac23929d1135e46684d715f5157679d84ab0f86152c86f44d785560684466802109ae1574442869510e922169ba87650ece1b843ee900914dd1a5655d8695119a287c5b28a21184616b40d0869b0d3a0aac4658fc909ae2bf44428815004249b4852931f0f9234dc00782f7011217843018f4d14e60d94a71455d89ae06841558ad50aba21d43b8876b14f6320458d455d91960aac59481a1119a1a5434d8815004249b47e490a5155a1a745888ac3110a135c33f879f0b5a18145108a1f14563124611895f16ca24045f591810f9234dc007804105ee02242f086031e9a29ec1b28ac3155a0ef420082eb1d7a07842ae8fc317ba0e3a442c2ab0342233434a88cb0d362054010926d1f9211fc85284c90b5a14942568a050c621f2406b858526ea21d451089e725962c845608fe1155516165618b291fc22ab226bcfc908fe068434d86950556232c34e867f214a2bdc57e803f159e2aec3b28875144e26a4515890114523614510896d184622141498af31e222a945468fab19ce0d6c13c8f5316e62d442c284b709ad429634e869b21493f260d0869b0d2a205415588cd004249b4465869d0b5a4e948528fc8a4db199496386610c3639042ce91f18f8644a613f88529f9300849368fc926ea21d426489e30b5a339444287c91a5734dc695800ea1bf0aa44294d2b8b5a34ac83c4fc98b5a2b0c54a8cc915593d3604793a923e234e40e884aa9cdb073411841a191a6068262cca9928a6316473641a1919a068457d4d71885e50520d0c8d50341259e5108c230447225c57e41a19ae20aac1118967059606843318661258e3d347d18a3718923f22803c2d9039a08da7e4c879068221d415d92bf10ca4e349ba8b4115853e8e9638635089a226c9c681d30dca1b8c1dc8f619ac6003a7a6c1a10cc62bf269dc5831a7535c60d0866312ce0aac31a88d515fa548c51b8c4910ea21e45038765156e0d6c544496791aa068433092c70cca23346b885d50bb6259c179913f0ae6522494a832b085a4d7c0e6817b003e401a4b3c1a11ae223343318661258e18d411182ab0b5a00844b38f71093e0774781c00f1aff03d42238fa30c6615bc429827f051245ca6b8c8cd0342198c33092c70cca18d411182ab004235c489f8d7f1ee23d343944d7f9e0621e415d8341225135c615588cd0042088c4b38f711c5e1ca4371870f050245cc95d49679672259c43c4d31942620424b3ca2118462bf46988af8834323540d04609803e032a0d0c1a1055623340108d710b5a088c316862b0c124a0479d8c8b1b8e151401d856f0bc2180c4b38d7f10ba21849c68cc1005e0b7c07588530e3e3e9a4b3c8cd034218242d682230c563cec6e388cb0556008431680d712ce35fe113941492cf217459c887914420e745468b3912da308c55289671afe2f6a1cecac915362acc2008ac9073a3d846574609919a232c2d693a5055600840d0926d20f201a46728b39179621e45108c2312da1134304838c9acb25b46118bcb25be1d1c80c8609912a437a0d0c2ab119a00842d682230c5a18ac076860911aa0682304c5ad1e765184a9f8c6f03bb1b940e48722834316b4111862b1ae218b4079923701da2e2c15588cd0042068495d8b7a8343233446585ad274a088c3158d710c5a03cc0768b8b070a0aac01085091aca07741ff83a7007e14547e4802f0302099c30482d9038222ec0d053758ebe1d9456941a18b5a41e42ee88691dd6068406382308c132ce443c8a211232308c4f3939119722bd441f94a719d23f1c9e28d030f962ed43d781110c11077646685ad044618ac31680f301da2e2c1558021118e217443090790bba3bac06480c7007e14542b78fc9005e093c86583af03ba4e4a8accc29005e22a414587229ae3235415588cd0042232c2d682230c5600f46e380390c5a4e941668823007a10ac07693e5118e21841d7899507fa2dac39ec2cf14d1088e4668afb11aa0aac46680210d2a1a6c11186610b3a4b1c332863511964adc41182cf1ae2214c8958c6f051a327443a887906821cf415d90e9811e0cc26b8c6950d36208c2158d708447233457d88d505562334010822311961a542d6915924da4a049a7849f094e1a7434d803f0d2a1a6c2ce90e90f9231bc38f80eb001e4dd408b82f5065d4dd657e888510f20d0476281f105a608ba874c82310a622e4167802f01d62e94874800ea4db16b483c85dd127e180c046808323472e945bd51598446232c4668695055616b48ac847f15fa2bd457c87cb2346490668891df97464b2a8d1cac315aa2ab41de876b2a89) (ReplayFast.packedGroup 6 0xb2e46a869b01a61a7401f82fd119a16b40d080d30596232c2ef42fd8016232c07a916105f610ac1d8852911aa2daa069d2b703420bf42508497094a034c34e869b0cfe232c4668823001e0bd47b092811d6a18d433292c7059e071c93a8bcf0126214c8158e7d09e643f46724eb58d361a740d084a1092e003c7b0928105ea23342d6934f107a43e47d3832b038623541c142fd8d3a1a6c17e803e9d3b074c3944dd790361dfc33c42fd81a60c640d082fd174a31bc6c84d678b06359443c8b1516661ac46b3844c9acb28845148c231b0a11345ef4ce595f60aec5108c23110e11347e48b16998b305457d4c9d88563d3217ec8d501a606846d688cd119616b430282fd0bbf2bd457d82bb1442308c57c8afd154a1f2c26bd18115750bf621582f314d2135c57d82bb14422bd457c8afd0e2209563af8af681a74adc0d080d3092e129446688cb001e095431a8665258e18742ed85df11aa40ac17e838103e21d1c510884d85762bea0f8c2cf0f3207c40e0822e8bbf10ac9c1425591aa034c9a780d70342125c0078823094a11fc46688cb0d3a09542ef884d198a1b1636286b795622ccc21d86b68d8b2f2c1ce82bb1442279c611895f1f8e113457a875f23be362c44a8eb48bbf4d3c775882303421a7434d88cb0b5a333c076899507fa0b3c27785e084ab034c9a781a1092e003c79a85f104aa54d217ec5f11cfa0aae06790fd00320dfa12ac1a10be2208c34e869b119623342158ccf01da09544ca83fd20561b1404982cf03e2214c1bf84f322a1034e95b869b034216b4069878b174a4a3c63587251bda38bc2f887c918de4b1c83c8eeb220e18c4294800d03aa235496385ad20f201a446688cb05562f2c8878ce516724ebc73142ab85a63bac03488cd119606842158dd707660e0417082b11e7e443a069c8d50b5a0684155861b0bbe233401092c70cca232c34d902b01a62bec2ef82cf104618d417e8c15993a0aea461d2d7274e1d1c51042fd8c6a0bf2439d2a706fe033a17ecb39179617c42f1806910e6359400c850309663a5c8bc8c15001a077c17e823110d2384c46182bc90e72c849e78872982b28e46f08c148bbf3fec2ef40d385564b1c167861b0c3a18d441188cb034223342d6842b049613fc7a38e7d07660af443282e11d3a11f41dc912b03be0084259885309ce13a499185e301a601a41a0887314722a64599843b211921ce5498873164128e66f08b2516521f2c51c531f845e384c15e4d659aca4b5c51093a690974b5c9d38a2112da4e44a2f92bb0e22212a95dd455295928e67318b288bbf2f0465981f7001d0aae34d81a1119a16b42ee82ab0bbe41e42f88029220e04543188529001a11ec23981db147223546644a398b5a18c4284907900d206842ee85f110462334465842b04d628e4170886104720aa415888d51d36522c1c08021045e4aec21d9053a0a62b1a95dc2bb144225b448c94ad15fa2be43e587aea573070c1c152a5851e0a346b151dfa3be21d2271c69d0d3621bc41294d9256e003c2718cc4a4eb44ac95c4a05940a4ce2936c5f1168547a65b481a0a2df132c27e513ba49e2ce454c4da18f263682896c34906aa293a894cbcb16722a34552916f15f9332657d8aa5151a332455d510f95322ccc3a2924f211910be437862b282a371c5f4842f1bbe2f3422982f7065543fe0e7822ea1bf1de436f8e2ea19f15d423990629ccf0ddc7334b698b5a2da409b50bb839644b20a3c42b028d42969f290ba9ed306842f880091ed1406621680f320193f2662f8ac8982b30545564f3f857628844b68b390f2608bc0d4830f151928e66388f3e94031b34638916105f603d411c850907621ebc1dc8a011472340a7b0d13f199d3d3617984fe9e8f187496393831b613cfe2d685dd20f217c4775913a998b21bc7fd8cc49d3b3fec5e04e559d8221e45108c23112e348c5a34e4588e63a5a695c53d0a6e1ac2691cb2f0d9a2c825efc6b1162d2f0625f847c94d31b248f493908e7f308c80c45df8056128415544d79ff647a2165c0830be2177a155c5ad0bba43fc83c42578f0e08ba0d0c8d30342205415584d71e8e0b2c12b86e10fba391450a87c10e7b1c8c42982a921ed095e46682570342135c4658b33102a3d1c55882ab059616b458f873d007622145e086350cca4b1c3308a99185a39042ce8a3710a625bc46a82d9158e283c53f473d919a095c0d084d711962ccc40a8f4715620aac16585ad14d218d433292c70cc2390439e852317be1cfc3e1885d153208e446a90cf07fe4a9239ec73d007d29a60d084d71e8e3d3212bc8d304ad10a64a58b6c84af135c0d082ab119a20540108429178229a437087dd1c8a0e249c68e4d21a2095c9494bc18b5a00ec4428665258e19847208f550b3a214c13f8289050e2dc47b04a6988523d1c0d0881509ae3d3433292c71c8229a439fcf550b5a00f42918d23001e1f0c74e808921ee1cfa214c1a1102a0aac46680211e8e3f2426b85ad1a5600ec21488c710ba221433292c70cc239042ce91290f8122168bd862b0c5a14740738e410f6d10a60d08815055623340108f471f9222149ba8d2b0076135c46585ad07fe49d421481430292053431692931caa18d43f18f55003e003c1bf8bc10106032a442c1a1102a0aac46680211e8e3f24695803b221e135c46585ad15aa)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1740f8866501a64a040d0849700c623342d6822b118e2fa42d68227246a1c3a115c05d0baa199431a80d32502068424b84a500c6233417e88cb0b5a21bc0438019045600ec2c8870f20861412115c5ad20c648d4387813f21f907c60f8822a84931adc58a422b919a068403185ad00ba18ac6e3862d01ae034c252847f1196089ca0a886f0d8907c60d0805d01a64a0451140d380ba018c2d680d31916208c410822a81a7068402e84a1092e129423f88cd1196018c17e80d30cca4b1c2ed874705661c3c0f8842b049606842d6886f196a00fc375944083e323341c081a109421d1c9638635092e129417e88cb0b5a3c948d688c70c46218443781f1007e16440078581049e139486584ec83e30e0400781f1049213b2159c8cb0b5a4d7c05382fb27e635fa069c063070a068402e84a508fe233446582fd0b5a18ac3168b8b1b8e15d46ef80f301da16449af80d304972bec15d8a2113ce308c57a8afd1f8e1d7ca6540d38be21c3c282806900324e640698a9908760b8c82940d396724b5c43b8a2113ce25b494c92ba80bb235402e8063119a068417e85ad01a61994963824b18de077471787290dc60a1c00782b31042164442942b386ba00fa125c24b01a618d4159839c859721e450382cb1a222a4a27dcb1515322ac45998ac714c630b48648ee6873b232c4668cc48497034c9638665119a068417e85ad049631bc0ee8e2f24da3922125c1a10be2034c31a82b3119a0bf4465824b103620841ce424b834217c406986350566017403188cd05fa232c2d6824b00762b641cec08709f600641ce461da19e18ca1cec0d3258e233446586350566021c16c805d00c6068417e85ad0996003423985e303fe18cc034823501ae18741a0839d19b21132125c1a10be216b401f824b24da48e235bcac70e8a316453142cb9a22338c52e42b380c60b2c46a82b2859723340d082fd0b5a3dc45b4872918d64b1c33081c90dc63c0a159c05d00c623340d082fd0596034c33286b7056620849fd803e856723340d082fd00c6034c35b82cb0cc20174465874705651ade46581a10b5a3da442542b387024b1c332863505fa16b401f85910d6e0acc99146b78036140426084bd001e0be412784ed89da4f7c54c8b1f166610ec3a28b27246629fa276c2bb1442308c96b86f107724c641d783ff107d0ace2c882d92196214c2768995050a1604311923705650b2e02e8063119a068417e85ad0be20b2c330884b0d6e03cc3a38633219e210427e484b888e03d412586328d6f018c0d088cd05fa01742f882cb0cca18d446586b68e8f03cc2169131118d1ade2f8817b007e164428384fd003212cc26086b706fe01a405380ce8d6f4e4430e8b3910f22884611896d25764b5c7978a9b165250845ec8a80859716b4315862d01e600fc125c59127a5017646688cb00c6068417e85ad007a00e446a80d30c6a1994963824b0596002c02e906301ae508c38786b718de437c39481a9039e4f7c96f9523175628da35bcc150d6d1c3e0bd85f110e50b2e12580d30cc2199401c803d00c623340d082fd0b5a48e4294847b16f623340d082fd104600f406986610072018c2d6824b247214a433280f7219e0b2c31a88d51196021c27d8c15162a2a645588b3308762b1c92784011f6d13ee2f88ff2810f230c04342cb90de39ea125c0d3258e0b3c332863500c6235441188cd03420bf446585ad0c0a360c215824b118e0af442e886103be38bc0a383b922561c3c429858305960e045bb84fb046e1bc458a8a99166610ec5638a6302c63bf2378c2bb25ae288461192f4859717c42f180690596187654c8b3308762b1c92788a085972ce443c884b144200644b68503257612cc51c40d380c647a2043c43b0595018e46a88cd0342034c34d869d007e021c4118f3500c61bc464e8635094a19fc465861d19c91bc6250934f22c254d4075802f059e4a94277461d81a6018c04482f7119a232c0d08087094a128434d869d007e208c33f82fd0b5a20f431a92c7193a0b3c93a92bf10a60d046b3406391aa23340d080d30d361a7401f808700c600240058db10c6a129433f88cb19ca018c332902b1196034c004869b0d3a00fc0058db1258e021c2ed85d50c6a068425288230cfe233417e85ad0c3a1bc4439805f29c118763a3861d14fe2a645588b1f166642ac563461d9d8a18723a3c2cf03ea1cfc33c828d09be214a39fc1f5003208c230ec2cf10f228846b287470b0607d400c8853051a08c2031c8d500c50bf63bf802085972a645588b1f158e2c9c8718a7e80c71a6c34e80d3007e068404384a1269e03ac01782cf00c6035c17e88cd1196129479a88230b5a49a4a9a8a6909de1f2414288bf11720af46ae81f515760b2c54c8ab1166610047d042cb85762d1c39f8a20810f034c0d082cb0f16021c17b817901124b1c93a8e9c810f23340d080d305961e2c34d869d007e208c00580090cfe232c04386350cca4b1c6d88c6f059e1ca442981cf0b0624ac46a861d17bf3b1443c461d944228a46118d852a462f7a043c1a10f16208c00580090b5a0bf483c8087127e31bc2948729005a165c98381d48597034c0d085ad05960bdc0bc80891b5a18748ab42cb91aa0b2a495cb1515322ac44958b3285971a6c34e80d3007e0b2c004800b1b6218d433f88cb034223342d6926d19c9) (ReplayFast.packedGroup 6 0x3a3c52e41d98d9a2aec4fc8a8c8343007c02e85fb0d3a1a6c8a8817b0226046c015811f20a218c41fc8e7c83032ac45578aab154248f43668d3481d72bac55c8aa315ca2a2c7728a7080bf10ac46580eb06fe017c57c8afd03022c3c90e86ae83031b343e594990c9239548cb405f803e17ec8a8817b0226046c08e905100be0ec20afc781106103ae5758ae915722b945458aed06b61f2c8a940d393662aa202fc05f1cf9020e36f92670ef207dca2492ef097e4cea033c3b92425018e3c3948c80bb234c46a80eb258e017440a86651c823d5497680d300c6068416d88cb0b5a020c0c0815f001e1edc17b808900ce0534463885d07f61f0487b8d628303017406988cb1409020e07592c700ba20543328e411eaa4bb431a80d300c623340d082fd05b6232c788815f001e1edc0c081f103b2231c1ff81432476020c27d41d9958e2ac443081d9080213ea0f8c1f1118e0ffc0a1923b1672020c15d8a211456089e61189011cca221a041c5f101060aaa0f8c85d10c21f040ff8b3921ee09fc43c8a21184607641c0822f181d0766050921e83032054437933d0dce36fc0a1923b19661f040fc90f704fe214c27482370702020c115415f80ba23340d082fd01a603ac40a92c70cca390401f85910a4647c207bc86f0dce32d2075c5ad00ba2d7c0698063102a221401f40d380c623340d082fd00ba0b6c40a88cb0b5a00e430f88d502be03ac31a8665258e39040bd80d325da01bc12682cf1a6e1b2442e88650dc2188c00788c707fe03dc0448067014a36b48e892bf08fe4b7c1a08afb10f24b5c51089e718463df438481a91a86358a07bc3f7052206a40ec80f70be2020c90f8e5b01320d040c0887915322ac46048b3283032f2c67d40f789f6029415d8067144201a44b6912881d7018c02e881511aa187c01c81a105b623342d6917b0c5a508c07b883d059a17840f880eb022e003c35182f51e524ae419740f781ee16b4031862d01ae01748bd88d50c3e00e40d088cb119a2ac45998ac70802060412440f7834203dc46688cb0b5a018c316805d22f6205417e815f11aa187c252847f0072508c06b82db0b5a06042f082bb03e2288407589e7001e2bd469b87c9259616120afc039007a21bc99e86e7178503de02e861f007216b413e806391aa4adc02e80f70b5a018c0d0883d119a017417e82db102a22e4351815f092e003c17b80890bc207c4075915683e3390401782cf09dd057e2d686a30c3e06842f2817926a224fc6e18e4480c7017495b806301ef4b1c30d806e81a739041cc408790920aa43e04063919a2bec34e81a100ba021c24b818102fa232c03183f702be22fc25288cd05fa20540f880d309c6003c37780f683e3068402e80871196018c1fb84a508fe0b6c720802f049a507c14886c90dce06a457a8af70ebe45d20c0d2691a4e118c007415f85b621241678d37005e003c693817d01a5021e02e8087258e186c03792b681ef0e041fb82cb1442308c4b6912900d2049c31387c729860ac43e4931f1499034e0758fba810f018c46685ad1991018e0af805d91aa017404392c70cc2068406984970bb6529446688cb094a18d4662806300ba021c96386610342034c24b85db294a233446585d505fa16b407b881b1916208c410863312ea120c52091d106824b7c18a8fa2828f4b5c43b40f780c6017404392c70cc2068406984970bb6529446682fd01ee164411388c710c249d4523885281ef018c02e8087258e19840d080d3092e176ca5288cd05fa16b483180f700722fa456c80f1027e003c46391d105ea071c6808eaf065d03de2d68497246a418c2ed92c70cca05ec6d7803f21fa49d416784f310a5034e04392c70cca017446681a105fa034c6378e9c81a7233446580d3034201746d680870c6a3312069c1a100ba36b40438661258e233417e88cb05e644fc80c8147007e2084179913f028e00fc2c880d3252a49d4143885281a718d42eb850700360b6442987c912ce2132043c05d00c623340d082fd0b5a18ac316883d010e371c01d803d01a64a042f084f7030235c49408dc70076068425084a5119a218407b83831e52289487c40f79b8e00f401d80f701d649c40e18fa681ef00bc07b81cd05b200248af4181a50216b40d0862b1b8e00f4250842e81a723342d6805d0342018c31580871b8e164446584a51916128428482ff05fa0e1417994612a7e44fca518a690302071c13383291d920d0410082d901a6214a043c5ad00ba068441e80630c5a18ac46682fd119605e418c80871046208499391a30bbd021e02e85ad03420c64031862b107a233417e88cb010e36ec463885d16f6177a043c05d03420c640bc85ad00c618ac46682fd2346018c02e82f3070a16b40d0831902f220f4315850905fe233417e88cb14d2021c2c8945b0a2a528c2ba800f0a0200bc89f8181038e093c00d826727f20b6414882010682034e3e48afb10f228844f3891915fa2be457a8af70c321ebc3af8805048645c44cd8958810f16b431680f3184e16b431680f305e606840bc883d0c56231c437803f214a021c89f801b0b2e27ac280408785e64f9485282d32ace38c489f405d91aa068402e84a500c6232c46685ad01a64a040f8881b1916208c410862b0c6625d42418635010e0e74115c01921f907c606981a100ba12940f88635073a)) (q (ReplayFast.packedGroup 6 0x3c25f9015226e07342cb802e8d43028400c837701a202043cc837700320b742c88235245214140ca84bd001d132e0e18997007d12be350805d0d490efe18f88688427073416b8799245102f61bb808b02e2396a050c799014102ee9a388730b85028605080bb06ee006405e803b02da46ac8e88213001a48aa109c0bb06ee02f40b68e5b014200640a69137064e248205ec0a106ee006405e8213014e00240ff8c10842702ec41880a106ee00641689229046a070c26540a181760ddc00c87870e96028401f84c1106202f604080a681431e1c1bb801924a602ec050814d02da003c72d84bf01161414281854b179a0efc01740bb86ee00643a7878724a602ec01d80bd179a1c4410940bb80320ddc3a787870e9602ec2f8803f10961e1c3a5803f098222e4053800b095e1644280484b8e9e1e1c00c87110b191d2e0fa82d10469084e050800f097e4df205ec0bb0e9e1e1c3a583770032494c05e8331109600fc050814d001e3fec22c84bf04261d5a2c6c4c10b1a1402388c0bb0e9e1e1c1bb801924a612542a9800f0e220b745dc84ee9173527c2518c0691431404443c55310a522164de9348909b1e4c8d5474f817a0ddc00c82dd0f32489c9148195109a2f341bb80190f32165c3a781c30a02154c16e8853046a0ae40ff48739c3e18dc585484da76e212e01e803905a208d4630845890630ddc00c8e5b0a0a140c0b8854b0f6f2f34998802e8e9f0ddc00c82dd046a48a40ca84cb83fe00f401c84ca8e970ddc00c8c1106ee218419681c3170a217442f8019042620c472d87b703ea1d2c3a79345001e1c4401f858d0a02154c277483186ee115c79444cb8996208e00580a68f6f45fc46a88708e8f053421b4711814205b4708430193ce45c40d8875918461b346e08d0319d20c041ea8985121e3c9c7d4470f83961bc62d785b1001d1b163c785ef2555035604883750be64b0406a46b785be0aa415683ae8d5f0bcc195914101224a3234ed4631eb64af234dc83511511a467458c932a4518861e6840b19ae3db48508a3c8c3f25ec7b645df8cc619b45538683155104be2058bff1a1d04b6097812d0671090e12187ae8b0b2bbc6868b2289f70d3c69444f783a61c8a279c77b201113b60e78bc689d31f443e9890e89c729b41b48a5289070ef4731405d91a6233402e44798076028ca3981530056047c23c447388e61312232cefb00f5118e079906288771fcc429442f8dbe1dd43a8424983e642c202fd1a91621017657d805d1196017c124442b833a07e20d0c1a923b103d66a8887880bf068402f805d11964cfc4158523177a4bbca14863322c603b407a802f001e1bb431043f9a44e48a41fbc19503fd0e761a48a8c834323540d08afa83ef1bac50e41a180ba232c0d081f68733074439441a1873201744658021034222ac3028adf15e6386457e8abb15f22bdc5a0834f0da6288450f8a291456338461190c516ca36144808a8d1136463c44b82f307720f3c3e487d1121e009c485892d13aa0e7401f855910420fdc48b8691080e07b462f809f06790fde0ae8ceb21b61ae21cec0f3085a0ec21ccc05d119607dc437805d1196068402f881b118e10b456f8af31c322bf455d8af9007e2d045108ce118462a349518af50eea449c60f86df10de01747498e3717890c5e140825e862b07441b8832885fb01a486042db8dd607cc82742cb891a4f6a159cae316ae2c3a0d0c8cd03422bea155cae715722b943af8d0e8527308c4af82908343017446581a104910a461de8f7484fb1b7c8f1424991aa07da0d0c039007a017c02e86050c3e360c21588cb04fa208c01088d5118e2aec42e885f10c22be470c8afd16821b4c5108ce118460684546889b112e2bd49c683b90f921c841248ccf0aa24e1213ec05f1b062bda12bc0192271092e1a78ac0849300f4942862b01da371c5bd422b9ca62f1a112c5b308e648e202fc69d0d3600fc46688d500ba08ac465805f0c3e08940fbc1f7157508ae57d805f10de232c37391210c3e017475d8ba710f1057e8c08aa280bf2354466805d00be057c1128abb119607de8488d9483e31924a91415f95f60174465842b02be017c010860515ee2be455d8e1915fa1b4c6708a8d05e607c457a8d11034228820f8c1f10d3a1a6c5d28ded271a3d849c241a18ebe1c420c0cb110eca2b420afcafb00ba232c02f82930cfe2bdc5798abb159e386457e876510ea28845148c231b0a226c35983cf02ba4472075d37515aa1dac58d4083951a2aec70c90a915f9017e02e88230d3a1a6c437805f0eea1b7c66391211196057c0418dc301d63aec5ef8afa82bf017c3ba886f0dbe017434d869d1196512466392ef224250ec0af8869197e0bcc18b81a11d7621320afc69b0d3a017c3ba886f0dbe5124a1d8cc722423c3a02fc86f00be232c0af82fd198e370c0f88af515f62be455d8aa515fa0d3c0c041f1904610ac07a8c71187e0aa489f859710a644ac2a4916083b3308c6568afc83030ef472f415f95ea2be4465869b02be017457d846527d9017e437869b00be0bf46638dc301d606045528af515762bec5468ee514e5060616981f503021cfc1c082568303208c70988bf057903ae005805d01ea0bec46588bd04d5017e02e886f0d3a1a6c73592ef02be017c02e80eb03022f2c1bf81a115f2076458f8a931582) (ReplayFast.packedGroup 6 0x1df446f831b11ae2bcc1df829311f239bc35248f990da0dcc6229261003a494c427c63515fa18ec57886aba5fe51d2149c3bf11c2237c46688d715e60eb470c88d7119a237c4708abb15fe2964552834d05d62bf473288f90c7626441498af0877f238455d8e9911be0c6c4668af315fe19fc64788df119a3a0c34f867f10da1df41b988d70c6a032c4708a4318460efc52e8a650c92295c62285ad003a494c3558a51077a493468187c914c212b44ac46ab8d3e16b41798bb70dd2321400743bf949624042058635069a058c2228e651c320ee417985ad24d6254c5db884f25790c6e46f88d706360cf657e8af300ba266a18dc8d706362bf2102c20506790c6e31a8997063622d431d83be89972be43e584ca8c7b1d444208504877f1df44368af10b5a17842ee83bf0112003c26dc6e913d50efe2d6831d85ea4e5a18dc8e111be265c46b80cb06360c7457e8af315fe2aec2f9872b1cea19342f7840b15ea29cc7cf8acf0ede00441df86ab0d0e136c4c98a3722fa3e04161948689b700440b1893112f6269c05a92e709b63d1431e809b08ba3b421dfc163116650445228aa512620bcca8580b6863b265c2f7877d10da18d4065831d001a1ba42d7904108d60efc2f2431d8c6a0c7443186eb03ae00b425593a10bc90c766ce91a5032a0a1c1468de920810c6e4cb85ef01961df4436888d063a0c9c18d828b143a07dc8d2800d1b390c764cb80cb111a28947fd877d10da18d44cb888d019628944fc831d0b9a21a24fcc32d266e219c17a85e5208211ac00749eb88d641024d9caf315fa266e31d8af0932f2334160497593ae2fec8cc495990da1b9c351911f001d17f674688971b821f2458986e71026439c3a9842b0f810b064ba89591cde032c46b88df0d4a23842fe8ebf15762bd456f8a5915fe39a46478acf058229124bac9591cde235c46f86a511c23afc45a8abb02c61acc4eb8bfb191e2bfa4acc8d711c2237c4ba89591cd222d452c8afd29ca2bfc55d8aa51cea3ef24bac3ad125629cc55288d715fa2bcc4ba835115be19247de8aba92eb2b7c57e8aa5125621642d2864915763654985924b069628dc343868912f63b624acc8df0196238446b893f95fa2bd4a728adf159e36f46ca492b95fe01742fe48b98f922262450cc9715751e761da83af0292429a304c3ff075e0eb22fed34715bd0eb68078fd11e710d8e74a8b36844b2c0c58587cb160d079685e85c501a72b6c2468b208197237c06581cb1e861fc43f787c90efa44f41ba83410dbe2f1c17a886d198e003447088cd111a20d413e81df033a51ec36f937103ca024457f85e1065e4a545f683b91d1629145218a4b12f6308c48080d311320d8a0f2c6df10da2f148938aff15e622843ce80e50d4a3afc1d683ff118622ca065c609044a11ac603886d0dbe1df4390883504fa07e40ef87c911ae233449588df11c2032c7d983411d0617f40f288b511432bf456f8d05110b228451b45fd95fe2bf45798abb23362bc2112c6df0efa21b421788b91109032e46f886d0efa182449f892b0bfa223446688d700161b7c4708c070e42221400f87c918de1fc441a808b26f209f40fc80391d06029c0658155044a1a9475f8af30d6627644eb8c2317f63a2c59b8aef26062ad249fc499097e301c442492b91be233430486df0efa4e344708feb093e16bc01787211802024418c8aff111a17cc2f28ebf0c6a44ac3578e8b118729246c288bf94b22bcc6ab8aba917b2b2431f8ab8914325ec447caa51fa23af2442c6df1109182636f877d10da003c17b9371271a1824637802f0e42128c2a588a1103a207c90846098efa1b7c436800f05ee4dc43048885a07e10ba1b1ca6515022b241b18ab28c13237c46b877d0dbe21b40078bbb05ee21a42da8675119a0194030805b0b3e4dc447088850c1205f409383e5117918261ba8e69111e182245ec6a51d7e1b7c56f8aff15fa328c74548858dbe21b40078bbb05ee21a42da806500b64dc401d8039098a07e446f886d11ae1a9433a88cd1d7e1b7c3be8753106a3d0c390847f09c222d47d98321024e055456f86b3110a276a1d6c3e5075922e641a9008916b237c57948a18ea6214c4c681f884c347f4130908c910f403491683b082f7047409f817a90e7323c2058c17148921365488abf081633ca425c2f91e6d20c69fc802e8f0f3c14773474f8be616c45a1474b832a3672388c1a9062512de25a84b717351a9670f8b0b162e18dc57646a1a07a1b643ec45f9a0020b9c3ec858d8db62612139c3cd04e5132e5528fe1157512560a784ae8427288452188b5166a511443c40bd897e126428040a186ee006405086a1017a1e1c3a59253042600bc16e93532452132c01f816d0196020424a84bf1281132e2cb858d103a221a1fcc86510ce11f2168c6cb1a5902f605e85f906ee006416884b3109a0b7491381df15f62bdc57a875f1a222fdc63242d18d42132c168803d07f11a860508377011605c470844cb80720fe63cc82dd06ee0fe2168c3770032132c040803f0f6e0b443cc8235244a165c45044cb8f3200641bb84cb092b0ddc00c9007005e00642cb8501092a003a05ec377003202f435086a50e221a840508e6702da00641bb87870e9600fa388c799202a140c2a59007005d1a963cc80a11cce00641bb80d1010202f4350816d0996))) (q (q (ReplayFast.packedGroup 6 0x125c017801d1955305e43086e71052219c2a4911908fa2f043a6801d046530563738781182e2e144308829256230525c2c36b06562e1489585530bc9305e43385b10b5e4b0ca674c15970a204c88c4c118c06179a607c897166d300e015901d1ab52fde40986e70fc2214c2a187be97bf039c3184bd98c7e2bba5e2ce1304612f0e2608e9a97771b9c7f64bb78dce3a825dac2eb15492eae048802e974b17a47ca4b9f95861d9c5364b8b8f4244725bdcbf11d15267e2fa8019133d2dde005932296bf168491f4b57a58e20f25a1cdb7173e2902585c37100321e4c0e88cc1227a44e465f82f728d92c0e3b588748f4b18ec42a8c231302225c3d2860e95b34b1c68d47a1915e0a9c45945d19bce17443d04ad781222d82553c5dd0bc2154c3aa4a6985e60f9c905914894c71944530c7d1112d0f66187830b021a09ec1ec4a4d9a561702520c35303d23c1a2b4cc77101615a439c4a398bd2405a512c7671b6d288e3bd86df0ead282e0d88f271309281e30a8535112d28161ad8f6c9403420c4b949f984fe08c24f5c90d116222bc20d8687122d27767ab8f330d65269e9ac80771935267e2cd87990a09266e33f8e8684e7102c1a182e304e5265e3bc8678858324fc16049758f2e2242428d4a116410fde2f98019203e0df442f93d5007600e480a8851244e0fdc11b495995de192459b4941877242fa49fc373010123a600d8506916b218442f80912249213e43093bc8dbb172c2f046a18a1a200c3d5469da2560494376855108da31e4017463d8b5e127c2f2912b0e4d17e63b6887b174645c22dec36b0b7912066118c050b4242fc44b85c104f6043429f890b11ea009c494899f1416120431e807b060617e435089848c7b000c0239188890330142d085c10a7e260424684810fb217e403d8047008a26143d292b48bf330142e0853f1efe17e447445fd8006011495a8fe70acb159428942a18aa219ea149c5eb1f9d05e60bc8227919a2bfa0bcc08106e60a4c46f80cb11c222ac16088b5044e05e457a422791560dd41b9834117da1a0c55d8af114b23ef455282f328c64e5c37386e9001e0a841f1939c82f322ac04088b506e6224c160817906ea0d0414988df0efa21b44708227113637041dc85fd148a29244bd8d850d3a1b9c409875303be223c2f78081225e0dcc46f80cb0efa21b431e82f3001202242d882a10bc6178487785510d5700a433d463d85e63fec3a9863d097e250419780910d562be22fec8b3115e3a2caa483ff0ffe0bcc3738eb7063b39fc5dd800e844f28c4112cbfb13f905e6040837311560b0414988df01961df443688e1044e05e41128abf161e17f45188bfb22b908963be886d11c2032c149808106e622ac160822702f20dd446f8225063a331c375800d05e622ac436946317da36740ce86dd007613143a887ff0f3a0ee456b46dd833a0bcc21a8e0f076e0f9407c42258b6208943739462844b22ac44986dd157a089475f92588dbb22ac341884e8d3b25d4359431d81020dcc45582c1001e16bc34e822682f30bcc2d69463272e05e45218c2311360ee47fd82a1a756358a0bcc5ad28c61b9c1799397112605e41ff840b2a96535c560869d1e4a3d3450041798dd216b4459867f29723fe404493ab241a05e2113c08106e622ac16083750682237c47082270b5a0a8414980cb0efa21b44708897089a1f246df86e71026452c4ac42a1947a240452c88ab075a224c7324227810223841ba83410526237c45583ad11263afc7458a43044e292a040c31d15be233436e88d711be020457e88e101960a4c18e8af305fe265c0548e6915fe2bd43448687159e2aec6ca8aa5127e123451b8a31080a0ef442c85a5137a2fec4bf8d8d07220e3c2e4810105423b1a4cbc8df11ae233457e88e105261b745798aff15762a9452c834d1f791b76040831d119a237c7378ebe81030c7456f88df15e6233457f88e111be235c18e86dd137a28dc6ca877d10da238406588df0526235c18e8afd137a28dc44d83b905e6020419549759f2e2b12040c9bd146e30144ec8af5117e3624045808115f23fec35546dd91c2032c46f829311ae0c7457e8af50dba0bcc7379349017612340348acf065639a41dc89319ad222fa36ecabb24962a92355cdbf10263a8ca288ea0863b237c57991b50dba00743be831d24a6401c7d988d7119a0a4c46f88e1126219fc75f8afd258e2bfc55d8f9f069a3ef43558aa4926346d4466829311be2384427caff157611e64ee88be863b46d4466829311be238418e8aff15e63afc5788abb12ea22fa18ed1b50efa235c466829311be032c4708479109e1ffc409831d0dd223e417983ad15fe22c45218a4b1846240470d9516863b16b4512831c909f16b4512884f063b0c74007484f8b5a21b400686e91cf61d4c23584c30632213c25788f905e6525a427c03903f111e60658a250dba1df4436847928fe3fe4a23947888f3032c36e8f3b0a1228948da88d7119a237c47087ff103a207c40989310862213c03490790c46186c23c803e92632894498484f909e2bfa498c5ad0d3923e62d68bb6909f54145228a43149624c448c89012a2e213c5da8b0f1582297453c8faf1555213e5328a81162e2b2468c8ada877f213c579431b90c616cc2da800f03e63672149c31b11ae21b43be8c03052617cc46f8e188527) (ReplayFast.packedGroup 6 0x1d8c6af45058ec607a44a7897913e6290c105908303ce15a46c3444b92ca112a223c34b088d13c630f910c899700e4651438d86960b8c0db838c888f0f341718d76871b3db41e689fe86c70fbc22c435d8b5a4b1c2ee85e1269e12843aa431b811e40da16dc05d1d4d0af65888cbd1631087e0788e0683b70dcc2d689ad0be6023c8a78861275213c419640f1927e03c20ecc8651b6a3fea078c8e103b233ec07885ef003a087c44681da84772ee433c41db8f0a21b40ed421f83b233ec0ef8a8d11ae2bf46c48abb11ae017410f897912f6308c1e6831b1132102ca1a89ec843f0b8c82b8afe83b708d411982fb05b2076a0cfca8708162a72078c1d90476067c40f881d01e1067e11d87ff03b21e14436909906f236c467d85ad11ae2bf440e8bb9033e087c3ab865d1b39087e02e85ad043e19fc0a582db057a18d4a48431b95962a741b18b5885b728c45fd88af15fd0af644b889b11160d8c6b693ce843f07cc10f82618b5a0d7431992712645087e079831a833f08ec3c290991082067c10f874d0a09067e3c281d9047621b44208c3110862ee467d8db10eae09842d6886906ba003c99184e5033d09863c281d90476235c02e909906f221046188bb915fa1ffc6d885ad0cfe05440a582610c6a0af47ad8bb0857b0eb4667952284c316b4a48423b83b242641bc83411b621e14436826104760af407887530ea2077c0f9821b097e003c02e88d715fa0b6c26f88530f92408c4ca8e3922e622141c642db801e16b48dd85e2857b130433c821f0527164428240f181e200fa11dc26103b21e1484c8379068236c467d85ad11ae017401e81f500c64a0c4328ffb05262bf474182d3088e10c411d82bd09ca2f12149c5ad0526412432c8eeb269909863c282db03b21e14436909906f20d0446b8db119f616b402e84cb15fa17dc43286e91ff603c421a823b1e7612ac33091612a6908ee2ee85e30c6a01a477588872a462f2c51e890115ea2be411d87cb04c103c67fd86eb10ca235c02e909906f22bf46d885ad01e20d7433f81511aca2d3494085dd0c6a1a4457f45f7868216b43a9875103e6086c2fb803b098a1976a1d8b768bef01742d6803f26c22eb4261800f1bd23c943e491011796178c03482611519132e14990490cb2329a0ecc1930cba0df43c1819319aa07643c282db807a07d48b5928283b3238432e819300ba2ecc46b85f705b619fc0ec8afe85b701745d981930f0a19744708cad007e17dc49f886d05b64bbc66a88d70996035c30e867903be23b22fbc37d0bed32b632e837d032617dc02e819310da23843c28bb311ae24fc57f831b0cfe07660ec8e8a91db0eb457e8cad146e2aec4bd92f889972bd42658afc86370c6c01d835d1ff6372c4764cd591c201745d988d70ffe237c57f950503b3076452145f78bee426232ec8e11b7601745d988d7151a0eb457f8afd15be2f2c55d865d14b20f3403b8cd504c225bc57c8fd7154916d602e8afe86bb16d4005803b06b935d65ac83cd0cba35d26ddc93f032536c64369132968b0dcc5a24dad82420a2c19383f49b430ed4135825e905b0adc0fe462185c60d5e1ab8620905720ac416803e9b2b1b949994d898cba43545434d7f8d06380a0f8cac9157207c455f4d719dfe29aa462d03b1189313657b8c4d15f135a68328aee8f0f0eb45528af314b22a3455d8787191d359e01d8039106535967af8ffa9ac72de44814d5d956a0b9454e4d518f1637b26a1c49f0e4d340617a8d0099fb0dc467e4d3781163ec269ac00d0dca4422694c49d005d349e36f81d109e630a44528cfc9a3705442574b538dbe2d4a68cc2df10a50216042800e8ff71fec27b4d0f89be4daa686c57f095d340617982f724e24a5a5bfc6e10fba3c020d1d3ef04d6068c5bf4cfb86fa46d2675c57b029e00fa17dc00d0dd6367205bc6e11ed6321c78782fb093e003a05ad45d1e1d01fe05a80b7008601fa672d04f0eae3674a1d93f099c70bcc1da4ccf94622fec45b8afe99931f043e385490a4d1cee39d8c8e998b15442f14cc1811a04942f04cb58be60dd404780d0995726045fd898899470ed41d781490869318e6319198993b19940c94c9b85c647ea642cb2b15962a0c6ed8ab4817726f457980bb15bd319e6339166853b096c14e4417901a105c4584c798c763f4c7064c718daa3c5a2d8c5b10b5e003c4318c59894a36824fcc1c113f252a2618c4bf092e13f2616c7230e42074c6184c27812219bc2f042d78ef60b5a4b8c86712e1307e4308328982f07cc0d3475b88460eba10cc75104321d6a418d46510f10b5e36f92ae81030b5c3d985530aaa20c41b58081182b07cc0e18b858f020b741174831811216c42f2408181020b5c3d985530a920dac00786e90b5e2f045c2808f064e00743c0904681030b5c1b5832b065202240e1800f05ae16bc3d9855306d640942a486e9178215542ee836b0102239430147b386d63acc5e6883085af0dac17a82f70f02003c16b88dd0f66127c2a990230f6e023c18f8c1e8f671e0417b82f510ca003c433836b05ba1ecc2a4855517821794047831f27c11ece46e878105ae301c811886105ee0bd4432800f06d61edc017808f200e007425f88350ea10b5e60a831f05ea21844338091011e0224373836b001e307c60b802f05ae08dc00e84bf17821ecc3a84c1f8aa6)) (q (ReplayFast.packedGroup 6 0x23843b18c2311260bfc1c288df03e11e1e6c787208ec7257c61182e516b2101466b87c9128a31f411c87630de655744e78e330f0e2b9c0c986cb1eba2b823c3c2e51846335c5ac87c912be10144a282390ec61bccaae89cf12da283c63e81050a823f0c45582ff070a3d7c30287871f521aa46b84787880a257c6118b590ec61bccaae8f5f05ca16b4148867f18fa035c66b8635205a18143e48945047238cc08285411f8610e44b683c305fe0e143cb87870a62292c4808e170bd617cc25793d102521b2c4c2890b00a6470a70bc8910bc20d0470b47878cfe16b421c83c305ca0bfc42e87c11c8e1a5c3c38ef70bc11e1e1c285f30f0d3bde0348ef69ebf237c6118cd71dab224c4d949cf98460f0c2db90b5217e273c0c98e338dce38ca4e7c8df16011d8e6118cd712be101463e810516b215043e482e51f8625b41e1889306862f6c1868913035228243ec879f2aba3d0c4e785b70b76064c76a8762939f308c5ac82e512be10147e18cd70a8231f4082896d0686244c50487d917b625143d38949030a06f41008027139e19566118cd712be101463e810516b215041728007130a1aa430686549ebb18344c24f4d8df63f6a763cec719ad13663b884d888c311847b74f478c8a486a7a2caef1ae62cda79fc4972372178a79cc79703b600748034f379cfe4e82797c3bd24353c9623f920e9e2f1d9c5414f1197020ed2276d2c70cca13b2781c35315053c0697794311e6a18c277ec77500413bee1818a549ddb1e04010433b83c20cea773cc2323193a563708e9521ad3b4606e84af0c553b1e31a85e693e71a144f9469d8bc2178c34e84aa972f21941708b969d873d744e54bdfa5de04940908bdf0a4a524a75dc65901e61a5c6664eb583c6178a757c00d0dde15e274ec28b024200ba74ac1c5039e00bca73929294374bbc360863114362e324fac8190f8209349b241e783ce203420689f48b2b165425185069d1f43dc01e90fa9d1b1b847bb87e512ee1c8487d84a3093200f487b85789cfb2e044344e75a4f24c12646c375032627fc0478c8d204939ae24f89648b5f16bc2f085dd011a2d847544e15811e3852734c1e30bc139960a480089cbf0bcc18e825b16fa0a722bcc7c10f8a15e429342b7875e1e7465182b70ea5396e01e943a9cab21b472a92669b0700f401c84af1b0539562f7932d094a1bc40ca8cbe9ca74e841954e4986f62e8a0fbc8650dd61ba49d081f69c8b1ba437593a09c73103c0ac931a86372af431d8ac881ab0dd42f980d5063538de3bb8eec9c67204c3e04e31810a524a5c6cb8d04d618b43188577007d2e360798b8c9c570f4c7c990049c3f333c48b90871fd1386e77588869c2b18f40e98ff50bc60cac709c49f260918f6196863d0661383e03e800123b523e647c8e6e9b2f3c3c3928721032a20d46cb463d90ca18f49824c33986637d66f383f11be930ce2e78c33185202441f985e50e3e127c9a54c339c26383c6198ca78dca329a709c5cf0bca383e25389d29beb19cc6f38c2903a637d419788651a864c126facde703a619cc61485db0e4e37d46534e078e4a1ca437286e318de1fcc1ef800f1b4137b609083b29bbf0a141d94dcb8c8a243a6e1c371063536f62078e2a854b1cdc15287329b77103c9ee4db5a2ca226a2b4c2e3036e14144c2859f0ad10cd619a89849b6319147194d958d82524a6c0c0f316b9144e7bc85129aef2ee463086789aeb39bc2d690629ae718fc240458d85da1632678c63f0902288211ec23d19e131de35886b30a7633d2482c0491d85202e2a884aa89bb31dc40590ac802712343b5885522ea23ac0db81b903623cac482890b0a8214ec2e484dd00ee004a6b6c77b0041359643a8c252319357e1a482e3210533563c082dd10a6239472b4a0588162812667c68d081e22ca65ec6a3274132d62f991b8995b06540ea4ca78dc64e825d1c5f3112101660d8805920010c1e0868441060e4b4a2fec4931c2a1622019c5a10c22183c2fe80df0066144a387c76b16062e8c74445cf8e1e173a64fc653193301d466d4bc580d2524a5dbd18f14c6242c785908711612ece4d0928716e92ec620688b0975b1dac8b84b938d1243343594b77821a1722240cc05090242f202cc85510b201623f3c7e718592d5e378886889e30d0c2784b5585fe35d23c3c8ab0f0d0fde47083f68e9f224c3a7455d9032157256cc5ad15b1136e00684da968700346ca46a18ece2d0a157c6d30d4103de41280f6810f0abc0434b4581de2ec2534c2f51689294e4098bb693ff16b45ab45b38b662d5207dcd81170103a64128d48801f03a400740e381c6003a032c065001d016e02d800e80af015c007406180c2003a020c041001d002e00580fa81f3002c07c40a38016028a004c00901f1029e00480a693e718dc911436386d60d8a4f6c08d0cde327a4b2cb81190d253e08e8113053923b603490bc91174fac59b48859726028a3c1c08d0be603321a8ce7514a60d445364763a6ba2b9a3a7d4ff23024c0c55c474d92b22c62388d13d010a0caa32ec8a90e520ee4388461f89325252044c1231bce198c044828114d116e642a88970b721c1217bc08109e5050604783750be6007c06a8d73196a050430f80a71a9a0bdc253902519320cb230fccb506ea17cc6b981410e9e029a2fbc64d112d15a617186cb068a) (ReplayFast.packedGroup 6 0x744194886519624c122b1c0311815157e04c89248abb003c01744f79442499220cc41909b347cc0e186f08833023c8f981cd261d0f0e24b85dc87831de472a88351e250d863ee8e3286bf3ddc1af87fb0fca1c844bb8e8d0a8a515c6f389d286bf4d5c78d4347892e178a188c6e109ed0a86018835f1a5d0a7e2af86b284df094c1da41f186d631fa0edc1db0c8a190c48941db9136225c1e887d5122506f62f4885f18950646017929d131d06264f28a310e0e22640d483b9273503861be808f204a453c0ed806b8bc6330415040538a4a2e02024c86d0dbe517471b87250f9206a45aa403183122bfc024803118460f0c070889b12da0bfc96c8ec5000e01ac137404998460f0c04980e1113625b41008049249e0f02024cc2323da0f0c44d8541009209e44af82e511ea07c449d80528063308c04980e123da0f0c44d8541009209e44af82e5158e10144a28c7d030a041448988f5121628244e68191130a18347958031040219520c8c2790df61e9c3ec40e181c201244af8c23078647b444d82790a82064420a8945030a06f410081b722261e9c0248c2323da0f0c44d854104f2242c0c482e505fe15744c28eff1e56273a0decc2323da0f0c44d8541009209e448782e503e2136401889848323024c32788e5162903864b68c230786226c07083490781038661191ed0786226c2a0804904f2257c17288f512762394003820103e2014e4c28191006200040c2838f072a106407040318092308c8f682790786226c2a0891312ba243c4a388f51276257c17281bd1a060a7c02980e1006204d43b1426f87820b940248c230786226c8f6854103e2261413c86a912da0c342dd81911f5101ae0248c2323da09e41e1889b0a82257c4b682e50ac610541af8c7d061a0f04889826f0b7601aa0c8c049184647b413c83c31136150426c8dca80fb3bf47768c13163d01ae3068fa8809325b417283c3062237144af8c2323da226c2a0810f00d61bcc024807d11ea444c49d892903220d844c287a7071e0e5409a8045141603820c8cc230786226c8f6854112da0b94188806b0de6043c03e911300920624049895f03222cd2137cc2323da257c1728191930a10543d3894480fb25b41e18dc50692308c04982e512be3f0c0c48415166901264b682e507860c44611889b021e47b46e2895f0b7601240c8826f1f860e5409a860d01c224e4493807c832301242dd810f0a8223d4494807c80d725b417283c30622308c44d810f1b8a01ac2dd8049032201f61a3807c8323308c1e1889b23da15040c4895f05ca248c494893511ea400c1378fc316460e5420c860d01c101ae4b682e507860c44611889b021e47b42a08dc5012626140c8836100d62c7c81e8a3483230b9461191ed2aba1e7c4b683c30622371404982ff032252bc58f4a0ba17e01f20c8cc230786226c08791ed0a82257c1729003200223d4489893b12522574707829f0c7e06424e7c6a91f511c0637090d68323308c8c683c3113647b44af82e50b7601c44c280e1026a251463e89cf0321136661183c3113619148f6854112be0b9426c87008ec73f744a2470183e226122aecc23078647b444d864509d215044af83c305ca157426c89848abb1b6c3e9855c8d2b2bdc2dac6cb15e915fe31f8ae48313234c0c444678dc251ba18dc4a50b6217920c4c31b00ba024c4b68c230786224c17291ed11361f2431a86a51ce63ae40c48b011c6a119c274892706922f6c18681a91e862c1450c80690b6e167c4e58049094a178403e80a90c05119e611805d03122c0471a80930786226c75c831b1ce6224c3528b0708ce0d243708c230786226c8f685410f92257c4b682e517b60c345ca82790092129c24f890b0af224d434a44678636017461183c3113606245808e3501263ae48f6854112da0b944c283491c56444a0c4c05d0126308c1e1889b1d720c6c73988930d4a0d241e18c2317ea226c32285b723da15043e4895f12da0b945ed830d035209e4489890f12ba249c26c89850d9207c40c48b950e4611fc252875d15a221dc51389a90aba383c14f801108ce3b822aec95f1e321e9c2bf44d98c1a3c9c0c2927688cf119c26c431b80ba024c4af896d18460f0c44982e50aba2c2458085631c6a47b444d90031a0615043248b731226243c4b1895d124e235418d835b19ce0c343808e0f10ee311c8e6457f9dc20e522aec05d0126308c1e191ed1136400c5fa85411d721914487855d11aa2afa2aec96d07860b941ad8ce72222282a0f8c279262e3d32049c0930b6a308c6be809315fe233c76a40938ec62aec4718af303e21d8c4af8c230786224c1728e3523da226c3e485410c6a024c379855d035209e46e88b7f12262524003820111c206f418d8185196e4d3a2aecc230786226c31a8bf503e225b41728dc5062201a457882ff0b5a17842f988e11b11024e61183c3113647b42a08e3512be0b94aae879f0126444c12ec4151f85024e61183c317ea1d8c04988e11579024e61191ed2aba0f0c44d86350f9207c44b682e5070a16b42568a0f062201a42f285e1012617bc2558f3b0aba52e4015802d1da2498c06e857f2322097498a4a0f984647b41e1889b0c6a07c42d690030f3e150471a8bf512be0b940d886fb122623d44ae893b053e035c316867f082a3b5c4a280531fba273e01880e083e3)))) (q (q (q (ReplayFast.packedGroup 6 0x2a921fbc86d032607142f781c9049e0b6c18c88e110c221743cd837307ee32749638a2f1c8249849fc81cd07f60a0c196884116e2176c8b743f790da064c0e285ef05b621ac47081c9049e2bfc4308c8d10be21742ee85e1092e02449d0802f1c8209443008f5529522a941d687ff03be0bac67b835d95760d3452c43198cc6274c56b8c5a85b7235c4368193038a238416d8a8d0f360fdc57e8d8915762bcc1e6886b15fe102c2f7885f14b209cc0b1876285b721b40c982db258e072443586631dfe2a94129863511c22bfc430885d12962e643ff8e470f3a186c1dc93cb07fe21fa16dc85f10da064c0e285ef0bc223840e486c510d6218446b8eff154a10a472380f32826221a127c85f0cc2263a0e4c8e1038a218443681c903261b1448a955d0bde0d744358aff049e18d418c837324c24fe41dc889d14622feca8282db15ed0c669248af4849f21b40c985ef06ba00b442f85dd0bc24d3c24b928100ae44fc12781c7161907264368193038a1e542f7835d11ae21ac57f885f03920fdc4708eff154a0c6431086350e02177218cc79510da064c2f7886b10c2217401e8591278607f49fe900d063213f424b86c1049e494425843198b2212f42be86c110a60a3425841c991c221b40c981c50d8a2454aae85ef10d62bfc0e48a3117f62bdc55d840b05b622c20e4c86110be225c44c863507724ebc5d585e0838b0c6431387f30632217498686250c4e0c6442e90d7039e007c0e481d3038a21b40c9886110be127c2ea85db0eaa524c44187fb1d32098405247fb90be497447093d48eab21b40c98319093e189c42e90d7039e07240e9886b0d82526a312c6270632217486b81c9038a21b40c9885f0c4a4d3c24f80570ff5189e0e2831910da064c42f92c70c4e18949a784a70eaa1fee44085e08c4f07144368193258e217c313934f11022a9a380cdc71da1189e4368193258e217c44085dc8c4b217c42e919d0e41071618c886d0326218442f885d0fba1c0431292c7095a434c768851d005e071404881cb1252539c24a9292838b21b40c9831910be1f7442e8625258e434c768851d095a1c040e2802f10d60754a4d8b6d01da346c27a462586321f74380886b10c2073c0e9828103920a2c5b8947d29350c66436819310d6218442f885d0c4a189c40b84c906321f8c3fd8ed129021f145f18aa512ee2e0c141827f13be007c77f8d4d065e45144f193a093bf1e5c441822e8ff718943138e470ffe235c4358aff10c2217c3dd87fb01e60edc1da83ff02a20ee4316863510ff46dc57e47fb8c4a189c3dd8f3b0a4a0c6440c87ff11ae21b40c9886b15fe217c5528b5b1486308c44085dd0bc618d43fd88e12a462bf23fdc86d0326218442e93a1038e069c0fe83731e710c6631286271c8e1ffc46b886d032621ac57f8861258e541c28e8f3b0f762e54017831926d21fec54646278c4a21b40c9885f10ba10a443f92c713be3b4431587bf15b2189c74f49df90ba189443f936510da064c42f8f3b1102300243fc86110be21743f189df0f82395c13f887f10a510a6436819310c2217c42e8429129628b49b280ed0c622e340908b948c4b235c436886b15fe217c57b8af915ea2bf47538bdb0cfe186452188b111c218925edc86d15ee2bd4567876111ae2bf4aae886b1d4e2be49c88aff10c2217c6268e0303d2290c5fd8a731846246430c88e10312340ca1c8e8307724ebc11c8ca297573bac5c645578942155a5ccc85d0f8a20d43e34b9590be41e42f085ef1e75189e0069100838b218442f8e95039e071424a8627005e3514a494b558f1231bc6164b0d90d6218442e8ca3281637f2310ca8d14e62aec3108afc95132a2456d8a6f0c422ada1abca9328aa2b0453c835716412c061ed875a8e9f1d3c44b4a35a7923c7453c4a0faaba35e24ffd1430a8e3aba4eed29d17564a7a4ccd4bd1655124e3cc84fc88c31f1c2bb8cc8809f257c1758b5b1d0e105477c905d210615b476c8037009e012c4ae89851b720e5c1368f8287db066c73c86e303ad0cee46a89dd067617c44ff83ed14690cee4728a0f01420db405484cd15fe237470c88791442308c56f833b05d611841dc83db11362aca230c879144230145cc833b95e621e450f8bfb16ca41748418a291b0a28847ab891712362d444cc892d14e62bf48ff84610b4a23fc04f833a88c330142e086f908c214fc24949dd91ca283c0548b5513ba2c3446e8f4518152776054843911ba3afc35288791442287c5148c4917f63614459841d15fa27745718d73160127763d08beb13b92d562f8808f146a2f3425085cb0bc52c260069296960f2ed48414ae1871e0e5c0818fac946b28d49ca4a0f86a6283a1a3d30510ce17c41a34abd99e221d251ad30510ce0d1e0478346941f02845394711a60a1c42505c7250e52219437286e318de02141974a0983a20dac16e878d227a08dc11789e526b616ec83b801d018224824f2c36b0f1a074416e8237227a2f341f787f1178e1ca43719337094639e400e49cf9f32073c6f349cd8c76383444d860f0c2209ec29a81032225251e37286e31d692516176936292534bbca739492924b096c12980ef01ca146c01747fb954a2d6c521809315f91e9e3288ecc802f3b2c00b4763a8d236d237dcdf50bca129c24f901d269519562d88f948c1b329c2f245bb8f26) (ReplayFast.packedGroup 6 0x25c0a88b4d10ca017405c867f15fe07140ee803b0b5a17bc2f98afd0442037431a85d5175211f451884c917f603c4457823983f21df460c4221834a01f401d85ad0c36371c2f283fd005246e204bc0f3034a02e402e8aff038a008475d81dd00fa00ec2d68ccd0c66187431a86651b8e025c57e955d175228c411085f302fe054c1ff8c9529561ffc3be8e7a8443017457f85ad06fe178a04bcaff014617cc04b89750c4102e605c81a580fa16b499485250dda0374963825329020a3c82540b980ba3aec0ee802115f644ec0798129017219fc57e8ccd0c6a283a05ccafb034a557405c41a59536222c5648b3711662ff465740b995f644ec5f880b9153a454c56540b9a27622bcaa488b3033e21e47318a21079a308c4868abe8043077407984231b0206940108ccd0c6a198c05c816d11c202fc8968afa817f2bf45d48a37189221e457d40b9884603cc0108ccd0cc230e4949827f034a00ec2d686331b8e0f7403e800d00722d34430886502a611644428097817e02e42f14021834a108c6c0807d001a03cc2d681450042037478085190bca17741fe91c1187200a413f91b901921162010c05d00fa00340d281450cfe108c0798039169a218417088651b02077475d803b0b5a0e1431a8663258e1994330861b04ce0f7461c828504fe11641a080970042478411083791b563cfc2ce88530ffe08e45d48a37146231245fd8879276908e65999195166d025e31a85d5111a11f404b8bc109d6139c6b38852812f0d0421c860306ee465c43c8a21184625b45d48b2f1536348c5908b4728421f341ec4021828a11641a0805d029e19fc2d6802111c208e404b877f1dda178c8cb806910f22884611896d1752214454d423986821d5c3a984bf08d61ffc2f191b906ee465c43c8a35144236a44f3823880430d0401d805d1ace23849c8805d087216b401088530b3a3cfc73384292aba118c59a8b1f164e2a642b48a7e88c74b5c8b4442996664b549df41a5884601f407985ad0a4a037493192c704a630e203ec0f3034a33343318ebb17024a4c806842300ba239c07981a5199a198c949805d17024034211807d04a6132c1f1814d0b5a071457f8f6b29260dfe0348261849e2aea0d2c07d170216b40a8814f09fe189406e407d970203cc01d85ad08c605441db8b45034a01f40e2886884732cc45918a9d150640cc59b407d8b5a2e0401d846302a213fc06e8529005603cc1db8b45032e06940ce8239269e254c33f805d0bca177443482610ffe0dfc6aa85f1098a21c403e867886ff01741dc81dd01e6360461a808f15fa557444c8a37146231245fd82bb166a4dec459426180ba16b4079934f0bca037428483b902a219fc0ee837f04c2360461a808f15fa430c1f0d55d1cc5098602e85ad01e64d3c2ee85e500d2037428483b90cfe07746aa80c90be2031c438826100fa08ca130c42906fe28d46d4826115390dfe59a8b2d1f8a1ec4457407d8cfe1e043ae85ad01e64d3c2f2806907720774214837f07c2517c03e8a370c4e21d450f86c52abe2c82362cd030d9a2a6c1718ec28c4f2ccc6818b1e80fb1d74624807d1f150dfe214875d00ba0dfc54c819f147e2a721bfc5ad0bca01a402e807d148a098445980c326f5098659a8b23150606dc68f407d8eba25bc624831310fa01f20eec0f3007616b413081dd06fe2e04313900d076e2174963929301ba053c3128529168a15240cb90d68c4b03cc1d8900d0a3a13d45ef802e86ff0dfc3ee8b71095a094c963437f893e1b8c006826103ba03cc01c8b4d05e60dfc1fe929286ff38bc6b6837e87fb003401c85ad258e097c06e85e52096146487a812123820ff2130c0f3007216b40e2920904c24b1c94980dd02a218942f286270a321494017825f0242412a313d20912ca2d12312c5ad093e25949a74261838a03cc2d68261093e2e044b28be9201909862d681c5241203cc130900d10ca0bcc717879106ff11c4393828f1bbd09862d681510f12189a0eec0f302a24a4c2d6826103ba189c01085ad02a203cc949826103ba189c6b685e308463334312814d02863aec86f8fd906fd07760798151252605342d6871917d2127c3ee8b8103ba524a1bfc5d521be180a130c0f30846054466692930c4a16b42eb85db0c4e00843bc82611ada007c1bf8d5884c316b40799293199a176c31385d70cca35548dc826112ca1d047c74627807638bc5ee86e308c51896330948903a645046b085db194e35b439246018c0244fc12986c119c513f644b8fab097b1f4c3e8890a88533b047fb8a7e87f716b45c6415d83963ff205dc16102ba470c485406b91be21ac46b88e1038a3afc57f89b31576323c5248d85117e235c57e886b038a238455d88df13663afc57f8c8f1486308c66b8a8d10c2217c05480bb1f3e409c047806b20dd02ee46b8afd10d607144708abb11be26cc75f8aff191e290c6118cd7151a0dd4522889b07723ca403480ba87ef120456f431991e624ea138c20d041e09c46c342db86863db44bd891e849f2bf41398a8c839344d465141c591be21b40c9886110be21740e285ef0392093c16d83f7063218d42ee85e1092e02449d0802f1c8209440e389f527250c6643681c511c20b6c55d886b15fe064c3628861191a17bc0e4824f06320fdc1a88afd15e62bdc57a8a5914e63ef48d087ff0852)) (q (ReplayFast.packedGroup 6 0x216c020838b01be056c6b9406595e62bfc34185a100a2192403280ff0b8211fc84d88e1222903fe579805100ca168432480ff0f92363c71b40ff95fe1a0c3d088af116616843248e0d18f228c42b389430c2204d45a889371d0e170c065c0450202037a032caff0d06168432489b9137a250c51b8897113609ec30881030c1e14d445988af0f4204d42b38b7480a323845798aff0b6e01440658af11cde0eb403280491165032e0328aff0c921684341924500e62e244dc8c05137a250c4ec8a370c221acc44b889b025609ec5c54073a3322ada032c6491486308c039806515e101ce2db889b032639bc16093ae80cb192457f8a4318462ea43cf889b112e09ec4c085a10d06183c30885350206444c3248a45137a2e24567405195e62bfc32485b70b6a064c578868311c24bec470806515e616d457f85b703262bc434185a1099a19245528073146e28c451d8bfb1286361445788b30f42491430786111c12159c09a86cb16a2216c49b805101be008c07f82910d6901ce470806515e6032c2da8aff0b6e064c57888930c9242fc1dc80730c420dd446240738b6e16d40c98af115e62bfc85f83b900ca19245d488e10d06128c3008a8d11664c7417983ff0c120ec4129809521dd01964708af3019616d43ca8aff0b6e064c57886830c9201cc2518a8d00ca180474588af1166445417987ff07fe426c3ee86e1062237ac277825905bd18063248a431492361455d86b302c635ca032c5b715fe064c578868300d62784461806b1d1622cc88a931d05e60ffc84d8b7f190e12641908065076101ce57f88930c9201ac03986208b772fec4a189888b6b23840658af315fe224c2db864905821882065c8e1019601ac99a84a2819716dc065819305822a32065c8e115e201ac99a8af315fe19240658683149e318c54340cb95e62bfc57880cb0b6e0b041b98abb0b42192457b9199148616d497e40cb95e62bfc2db806b21ca23842518601019616ec57840cb8326032c54645bb80d6439432486832332290c5248c231b0a42fc6ab83b9149e0dcc2dd460191c22aea251caf31576423c52c442b8b76301c2518bcc871b046c0bf42f59486260452289bd0c82170c0808610859b333c3d08b508523315c5b1421f856210aa07dc2f5230902d63f8918a81333d6c03586df0eee02d2049c8e1009301244668ebe80e301c45b74049957601ac02e8aff00922a9404c879701f605e4546809312f2290c8f38b5b03be1ffc5dd932f043e2be207dc0990f2e01245528abb0326220c07d8a8d012626448e78af281f702643cb8193110616b40248aa5157601ac33f8373188a3ce400e92c7212e03ec351917b252652e4a0b82cc81f7017457f8af92aba087c92a409980922a94175805d15762bfc5398eff02f2064c57b8ddb12f2308c4af85ad080a19fc148404980d62aec02e8e6f013216b407d8af70efa05e454682e3071a220c02480f0871b2a343be8aff157601ac539838d28ba13fa1c6c40b071a2bd207dc05d15fe2aec205806b1cde026457c85ad004219fc40090dd1486186457a8789241203ec3ab82f31d2602943718ca71b2903ee55d806b151a273c8518ba306fa29ca04cc5ad004219fc5b68e471ed600b43f192ed28e203ec30086c10c6a2a348068cd707fe28dc4bd8cf314ea02645e249df922e12f24e7cabb08162a3484f8a5887f70db487440538b5a198c50680ed2036014c1fd484b8ce2379c33190f52542212a4a3c4a51b22218c4a349b78ce2379c33182511d5d263e43185e090331e642cb850683ff07fc5c188190f81254e00c83711a6e370a149c4c1052524a61e68313200a01a4384847f1d8d247e1e791b31cc514160db82e3068a0c2c4db896d0fae1412462c2f306560ca4a158ce30996025408a800901f239e244ec797110701ac1be8ba291030f445b9487fa53622c2436c9c927451c4e37186e510c631bc3898d45001e179489583b090d723dc698485d87f22e02428c2f320d5210601e8039095d0fce09183f3065503360b7925d01991d2e36f874b0e45140e33f862f1d7d11d625285030a0e15c48bc8475251d20c603582f304b62d5a3abc5f306ea1d5a3fdc7930ce630a44e747e7811e379c45387628f9b1bc42f245d18ba21bc23d8c03d10423462355c02d0d551e6e37087e68f234a742f2476386e24cc23abc08f1c2a48c43784755807a00e48914741807a21a48f0904e8e33127c5c04701811e0dc4962883c8d8b1ba45e0469990ce1362313c08f06e2074431e452990be14a437841c5894e0712312cacf0ed22bda30ed1991aa6415a294c1f305f513fe36f806b1b2d13ae0488ca71f8200ba273c8630d321bc2214cdad0e4d0f663c58f9886ff023409343798be2179a110d30517a1077637186e51cf107163f88728836706cc1e990f2834b070c0f840dda27e09aa05fc75d1cda28d205cc1111f51025e688883080fb231458d40218b5a00e407981dd00fa00340d2802105e62d340a88ccd252618cc31a866307c611ec6718869050201ac60f8341017d00860d2807d001a03cc2d680210cc603746668f010a320ff487a87f7115100860d2802100fa00340ee80f3007216b405c80970cfe05445a68865044207145218c2304723c042ee42398c6a39da0e2c05d15fe0714aa49115115e087c11c422180fa00340d280f30072) (ReplayFast.packedGroup 6 0x47041298baf076a21947744053804201741ff93c3086a429c0298ccd11be0084257405380ba2bfc03585ad1ed6014c57e86350cb24b1c97681a30772226c5188bfb012622ca15cc9950571278637885f31cd11abe89f86ae93b7383444c8a91079a2afa4e8ce3b005d0b367f782cc939f014448a49cd8bba32d42f249c586b6417a37dc5e50df6129c38f89d293233adc1798deb0fba1f343df855d187d26261e6835b19c221e4731864f0c9a287c62487d317f63db45b98dbd081a23124c3c6ef23ad17de8d885f68087011c021404f99b629542d28ed880033104175804f00023b624bcc3bd223630ea306cca70e2e54aa200c8631bea129c30640bb85d610045108a1f1456257c5b2890123a60e3c1c88445088609a402580ba8dfb215437e93da8427243c8188927042525ce1228ae092cf023c9d442498dd609224a9c8a90772272a4a3c6e31a852436451890c924b22a4486cc7b04a6379a462c7d90d0e2d423ecca21143e308c5fd890d115d12e639a87390daa12e21ebc27b130e26c450183d70046043408488c50fb123a61ed82f3065e0cac1b581d6918b1724246829e918719343e89168914b1f4c1e28e629107421c5ad484b8ce6212a424c387176520de6ff84f50296045c004482d8d12287c5fd8b6501634174974409d82b2027405847cda27e129c39381cb064e1f3239bc4b70e6d1cfe197832b01f6074437894f487871bc41e1873e8fc71bc41e187188f4b0b4c3e486bf8d7e214a278c34f1ddd06361e684f105c606323cbce430af10a8e171905c827b04f415189728abb09641298925007e145c917855c8f271f545b9442b86d610aa380c6f118561c6230cc6cb09ba2eca300c0a10b8b17c44a98700861b07440ee8b0a852b4714176833684af0dc43c98256840f0434838412b87760b941ad8a451486292c4b78c4912be2404673830d10ee0e3ca2184452172110c1038107052a04ac7a844ed8dae23c2219c4870dfa251448143fd969e2d02111cb2b00ba2c12109c5c529b601ea0cccaed15d6338455c413599c22a3208ac7790dbe31ac3ee81990f1e129460387790dbe084c94785f10bde4d0465f81a921be31ac3e487ef18de088c3008861086604d408a83b107fa2bf208ac119022a0c6a1fec26315f644b43cb413588661de436f8c6b0fde18044378213268221840cc8c6f04461294603878f197e437c3e484ed16d20c6c33f8e831a8a046c12f84bf0b660ff45528afd026a18241a28215106a19e209ac795026910ce3bc86df18d61fbc300886f10c231bc7f581990f1e12946038213251e17c42f7934121be32fc3e483ff0c320c6c6a284bf178210cc6bb852b02a22da2219c44f245e10ca30cc6350cca3afc4b38619112e1e56a268a308c031de436f8c6b033231bc109928f0bde129460387ef0f1e17c43e48601097e351418d863515f6259c89688788c0306643bc84a5197e1b7c635842f144620dc73045cda88e14aa111c12122560c6a0ccc7790dbe084c94785f12682129465f8c6b1fd631bc11181cb032e06540cc8cb3293610ce21985e522564042219ceeb1d3a0ed21e0c67f1d7e4b1c5b442238ef21b7c6358c6f1fd61fbc109928f0be217bc3e484a51e1e39d404885e50c6a2bec3008a3704450ad615a825e8427173442f85b1094a437c3bc8cbf0f2a32b493387ff0866272437888670dbe31ac3e487ef18de0f046598b910f4a179c2f48bed1dfe2a9407283b5076e0ee41ff8afd1466084a3d2c8670f9218d494e912b02322fb477f83b5156a35bc55947978f2e3ae454c8c091561173642f85b1094a437c3bc8cbf0f2a32b493386df18d617342528c6f106e0234474479790f2398c51083b918460ebc4e24795894a1bc40e58cbe8a0b0dac282478f8dca31623c4c81310a51cfe37885dd0bc212846d347198de24f5a35ac01904621cfc0f9803f03c60332256c021095a2e0436083b7205a2742029c66300a62e0450d46918e322e5a2b3c6430acd1976437827c88eb006c3c785ef08e9014e3318053114a12b232ac9db146e29145f586b1112e226c7dc93668c332ccc6928a648c03312443c82bb0f663ac22dac5f1128d138e7a484e28ad3225c44d918f04f614fc8894567938e28dc503440783da101c19b450583a24abc39293050932007482341dd83ba4cda251c5e500d21972239c78b094a17a42cd84590a0e073c00d44598f1612942f4859b253a1954474438b9452361450f8bfb17250d16424845885a31d7c8bb90b705a10ce60b08d6a85b7386c2f085e30aa219ec08c8b8e8583193453040b791be2b0c57f8007154a29b40288ab905fe0b6c05b8ac10a0a0f4c16040b780d61e2405b42db95fe237c0498f3c85830d1436585688573096c6ff8b6b1d5d09ce205827305b601a42cf85e08523102c27841fd80a22b7a0fdcccf1fde245a0cdd44708e5010e021833882b709649394135a3da2a32081ca751575014646f805081ff07ec0fe882d05723ada06fc01b225e2f5a028c8cd00a101962d08a37146228ec4de89431b0a170c3088d572216011403d40518b6e2bcc0288af11cde064c57f864905822384024869080a301945248d85148a26f452185a100a22bcc32485c10f12192457f8c23112e1a0c2d089810c1e14d444d827b0c22040c3e486f308fe242c4e68dd10e4224d43d2819b0dc6))) (q (q (ReplayFast.packedGroup 6 0x38a208dc10300d639fc1d586ed01ca1f14236851b0a123dac09182f301ae046c4e68af1016e1ffc31a867b11922bfc75f8613023f2474457411b820601ac73f83ab0dda03943e2846d0bd6178c034811e81cb390405b810301ca391a081c0b7106a01ac02980b7067e39fc7b5811b020605a42f185e5049e17ac2f9815482d3126c0b4802e82ab17bc035812315fa024c37688851cfe02dc3ff80530c6a175433d851b10ba15f4264882515fe0df40aa88af149236143598af284c317842f1849b0cf5040e0358f6b00a602dc19f8123023639fc17980692372047c0814123874e2dc2081c06b1cfe0bcc54680530be6098457e89b30246234408142618b5e093e4538de704a60eca091caff00d639fc17980b7049e2aec41d8e48823f01ac73f82f3119e235c4718260823701ac02980b7067e1bb47b5811f0246023408d84ad110a237c1d4436fa0ae2aea08fc06b00a602dc19f811f08da1eec88185e4823f02dc40a806b00a602dc19f86ed06de17cc44285eb1ed61f141d38af11cfe0e7ca6187ff15fe1a7c75f811f1152049c57e8155115e0f0c524411f8baa047c42e8153177d0dbe0358f6b00a602dc19f86ed0f8a0e9c01485e10c6a379c94e811f06de0ea640a837d8d3e054c723436f80d639fc17980b701462054035836f06f720ec448436f95fe0dec1be8620867f2e043dc8e7c82d321945c0846d290104963df8b490a36300401740b7867e04941d58b8110ca01ac0298eb7074e096412986f1016e1efc5a4851b0a4200bc01f8c010bd617cc44288cd0d3e054c08f811b0bc902de46b8125170202dc235833f04b20efc01f88e10756219403580531d6e0e9c37881690bca17742f585f3110a0e341b74169824a2e0405b846b067e09641df803f0756219403580531d6e0e9c12986f1253a15540d1802f0be6047c1d440b7867e09641df803f0f6a1f24470812507560e7c5c082f310ca01ac0298eb7074e094c3788ef107f2125c24d802f11ae2bf40b48635253a175408f8093016e0ea6442836f8752054a05bc6f100d622740fc801f1ef61e0c65c814f118e2bfc92c80b7151905a61b7816906fd0dbe578806b110a11e446f85e1119a046c1b744798bd61764049812702aa276c51d83c39b0a317457943bf877e1f24470812517020cfc12980531d6e1bc403583c308d615ec2f288c70c6a379c94e8aff15fa024c92c8aba87870cfc3da88e1024a0bcc03580531d6e0e9c48a88df119a2bfc57887c90d3e16044ed8583147636149038af2877f235c19f87b511c20494179806b00a63adc1d3806900d60efc2bd88c704c3098457f43bf91be2334423869f0b01068e2ee8dd50aaa151c3df412580d6014c75b833f074e096412986f11cfe2d5c64386e70f7a15bc1d88125077e1c642ee85e10786456c2a58055098e235c5b588d108ae068c2c08153007d0efe46b806b00a63adc73f856f0de20efc2bc9492877f17ac57e809300d6014c75b833f1cfe04944f08253014a053c46388e115fe2aec1df8478824b014c2b783b1077201ac75b86f11cfe0cfc12c82530c6a379c94e8afd024a00fc3e3949324ba024c47089308f8f0cfc12c8125007e01ac0298eb7074e094c6f3856f07624a743788e7f197a015444388d108ae0dbe34f8152824b01ac0298eb7067e094c6f3856f0762049401786f11cfe00ec1b78579997a2384443436f8de20dbca49456f867e01ac0298eb716ae1b9c3de86f11cfe0e9c12c8253001e015c077802f007e15e494e85510a9a178c2f7856e8af301ac0298eb716ae1b9c3788e7f00ae0cfc129800f005e0964077803f0f7a0e9c4c785e50bd617bc2a5856f898e16041d4c8cd0d3d0e9e12c825300422db4963803f0aee40b49e383ab230d0cfe0298eb700d60cfc1d38865264a2e021d3ce7f0d820eda19fc0531d6e01ac19f83a71cfe015c1db43a7874e0cfc0298eb70de221941798b810f8e11b42ee85f323723bac6f643a7867e014c881842507522d841d343a99d6e31ec3e0913f21ea470443286ed00ae221a19fc3a9067e10962aa85470f850cfe02983a922060cfa1d4c0531d6e1bc403585e10bca17bc7359314867f00bc4a58053005e3adc37888650dc24bac19f83a791be19ea19fc98f0bca17bc98a405391c2014c1d4806b074e39fc21286f10d82015c0078149067e39043e1883108c3149c87d85470bc910960358053074e39fc1d48f6b0dde16b4732802b0af220d40358f6b132a10942d68aff00a639941d38da30232253c578859f0dde39fc1d480d7177a1184284856f11723afc30b898114864c724cac053075201ac7b585ad074e39fc3778149067e3324418c8cd278520aea178afe8287096c89589fe80a7235c46688e10286014c1ff8afd11be2bc40498af30f2a18ec5468cd715750dbe37880a50be633144f041a391c61a7a0a1c06b05e639fc0a183db06de0a7402d8cbc8287014c57888d715fa01ac1ff81a310c6167c3788831053a0ee489f83e51cbe1ffc5d7833f028610b457f88b11486308c4c0882b13fe450c28485431172024c547860e917317ac363482b91722bf20d1c06b05e639fc7b58e931b3232f4a49814d03460cfc4158253073643ba415cce30f864acc89f433f9056429a0d1c7bd19c644fc2a385450bc9014e03585ad1ed6014c2d68da3067e148c33092c70c66) (ReplayFast.packedGroup 6 0x2ce443c8a2118464e1c465833c80b7232c02486f300ba22ac3cf805b12561a9415d8a21180a308c57e8adf157615a42e0405b8012016c430885f01e220543ee8113130e1b843df855d119601746c886031176068c1d882db0a8a44fa02dc009102a1f7408989870dc2252c02d8d910de2180c092896480b7205437087dd0f7e044c46580f1130e157412c805d0cea046c463842d07360e9401f817d190e148428b805b024e1e5a08dc8cb00ba1a94455892b00921b8440a87dd0f7e1424578867f0aee183c87d89c727760e22089c6e1102a1f743df80f100ba044c3c587231d1e0e22089c6e1102a1f743df80f11cae1cf446a875d0092232c43a8a2118460cf471040f18fba119a072d55d13b5035646a93fd10a502ae23f91bc81331f042ae87be81270d3c56540758b82170c03a903080d72914624814680a300244b38ec880932bec004c8e111ae2bf44668aff0092237c0048aa501262a340729220809301ac024837511ae382c57e81fd00920dd446f806b01aa2e8c2f9808f135a007c1148a69022602ac19886f1260a33041304049922a03c40288099003a425c02488df00122a94049955d157623349268afe820701745784099939e01ac0288c4515bd014607888d715fa233446f80930131012646b88cd15fe2bf402888df0091026657f800906a24ecc04c40b7863e3cda028c8df001201ac1ba8051016e03545d185f3011e1d5c4648103003e08a453483310de234e434e4103811e17cc1ba806b1746237c06a8009068e13e4812832d2552179a028c10311ae0142089c08f14d21f9c378906e80a301ac1ba8afd12ea01442f98ade820700245528aff11be0dd4078806b11ae2bf402880931d16290c6118e0b0282064c55c86a5185d03960188a4281c3264c522906708923104667816681bf036c1c940998012538a024cabb14b20d340048aa515760ef457980931e3e3c14910400991c2002455d4021832e0c5a004c0b7004210e402480090132492411340998132037c1134099913a237c46b8afd0126002401086f32aba02640248dc908721d844668aff08160394a5582f30311037e46b8afd11be024c00480210de65574035840b159e50bc62283cd151902ae26c80e08133012457b4021844e24542058439022629145218a4b12de308c48081fd00422a3466b8343079a063431a80ab1f3e09ca010c02103fa0024aae804900d61d5c04c8c4508e9026600480212aba01240fe8757003a425c567843902262914024802103fa0024aae8af71a9e002445580991d4e037a04cc76914e500860288adf15ea10e40898a4318462d640108099148a353c54680df8092002417987570206037c84b8c6c804301444558049001201ac7ff903b2406237c08182f30eae0af46278af10b5a00844349209014a1b8c6ca41138092002488a88df01250266028809915bd029e4a2890e8133290c6118899112e0ee431a8b59151a0bcc04c85ef014e0cac57a81038122329c5aa40a780920dcc3128a7281332bd47c887190dca03ec0488b548093012407880990f92029c05b877700d6045471b849f0dbe1d2c672875503f1029e04c80092aba245204cc11b014e03c402480b70b5a0262053c0b702361ddc02480f111c213fc24f8af111ae2bf44668115003e1b7c46f806b19ca1d540ef821f03f247743a58bc7106a3bcc262803b2786029c0818783022604741d941038126040c4ed411b919a1df446f8049016e0024035811b15e216b40108f5b11c2047c25781230d8235d2091c0b7119a046c578802111be01ac00480490efa16b47ad88e1023e048c25788d715fa024c5d18bb901e21ba426d8753026e077c31a8103112d048e05b804901e2237c47080210b5a233457f88d715fa1df4004806b111a048c37484db1d4a024c5e085dd0c6a08e41ab9259151228dc5368ac5150e1dbc4f490328247012447080b7004201ac004877d119a16b47ad811f007e1b047418d74823f00f43a088650dd21b045e4411b919a2bfc47080f111ae046c02486208237181446f88d7136503c646b817915f9012649f88e1009103965468abb23ee2962024c8df016e002403580490b5a0084078945d0dbe448447c85b3170101260728009016e33ec46b8afd15e255744ed8a3b1b0a01240914103946e25ec6c48aff0f2a0dbc171819e81cb2bc405b8cfb0f0a002403586df1fd623342e68aff01ca077c5798d89151a0b8c30e8aba81cb045436f827d1b3a20d43a140b783fa2452004c8d715fa01440048ade80a72ae431b8abe8013014c05b87ff01ca167c2d68af10de237fc27a811701ae046c00488d911922d8457f8bed228622842848f651485002608d805301ca1bc427a85ad1bfe035c1dc8af10b3e02dc57e80930012040c4688aff027e047c8a1413f8f92506498e411f95fe024c3ff8509023e185a004c05301ca1bc46ff84f5022e390402980e50de2096c428811b15fa024c2d68af109ea035c2cf91430a12185c4c089d9001217cc091c9b3117d002602980e50de213d42d691431bfe045c004803b21f6050c05b806b0bce0c8c1bd411b80a6039437884f50b5a37fc08b8009027e050c41b85eb11ae1b1c4718103227e153c2a19142820713d46ff81170571039605b806b1ed6040c07280ef1c8d0396081805300d639fc37683ab01ca1f14236811b2206)) (q (ReplayFast.packedGroup 6 0xec40078c2c89df1b946e944db8dc6127c39044d98dbe1dec78a44ad8f1a12b2265cf0b21b912b60e88c890c1a1ca2255c32b06520254010448f8d061952240c509043511e6458880908e50086671826b004111ce6de840398822d421c9c21b1fe20ff2178cf351b8e54bc1fc42699e6a151479d8c8b07f2274c27781171b9d09060a18d570289037e3d180df210d055e417842f0ae223541148775271a1ec2098c40301b60e4c1c88443088a09a4120885905e2055c0988cd10c2d0a5e369829726a91166369880317e50b6e22c82db18de16d222cc47308b21fcc1ec4475879e2dca238d25d007d11b62d0902f217d0d2e1a7834b02a907064cf84c10032166c61882d90d6a0a340e0885303c603345dc42cb8ed60b2a233c17306f61b1a0a0c64f028107962d081e48133261c04c43398b9e0ce2014c02927c5118630286a688b7181433b400b8c0a002a07cc60501f1112e302852a888f181429344418c0a14b2213c6050d3d0ff63188af087f318b457843f78d822bc21e1d4e715e10efe30d8af08757147c57843a98cc22bc21d3c66515e10e963348af0873f188c57840e781ce2bc2076c0ed15e103ce0798af0873b198c578439b8a322bc21c1c66715e10e0634b8af086fb1a4c578437b8cbe2bc21bac65b15e10dce32c8af086df148c578435f8a2a2bc21adc52515e10d6628e8af086af4bbc57843498b5a2bc2019c63f00650a8e1a482a286a30e24703434d91264e7a17ac5a105e90d0e4328712867f0d6471c42ab8556035219ece1d009106462f4819084571e3411543399bea1bea196c5370bf90c8e1b48cba813b0d3404e431f8eb6132a18bc3711a4d0c46016948885271dfc14942f78dbe0bda186c6e106bd0be61798b0083ef1b7c0fb42db8be227b216ac7790c3d0ae64328d00856320745e142a586d61eda05ec779017909f6373882884e70dc4186426190361972127c2f9109508e63f483108463007c57f42298dbe13ca0c0c1810289089e1ce804882473ab4091411ba5aa046a10ec46b1a1d086e3158af0840718bc57841fd8c662bc20dcc85305aa047204bc09710f20d5452f400980121cfa0ccc009033106c6004913a83470024608419d8012534a057c009015d066e0048fd8832f002441f419380124dea0c6c0092749062600492de82fb002476441798012332a0b4c0090bf5059e004838282ab002453f414580122c520a1c009158d04d600485fe82470024596411f80120e0208ec00911cd046e0048b3281ef002430140d580122baa03fc00915310196004887080bb002458f405184620ddc00e401f80121e7c00f88d31196046c06a805115f622ac495805d0d4a2bc457e8adf15e6019457a8681023a2bdc3af8d11208a364c5108a2907a20f3c24784811b0a3f2c5f0406599c2317c6b989d914421acc35888790882226c51b8a3100ca26f44a189232692183c4d58d2b08be156a028c0d51196234c08d801f00ba014422d804913662bf457a8af700ba2bc4455879f0ebe1b2c688904514420f441e78c23112e076c3ea8a11121e0d3c4a2811e80a3002406a88cb11a6046c00f805d15ee014403f80f716662c7c53f8a991d72111a07bc123067a369457e407f80120804028805d15e2007c46988cb0236035421c807f162a2ccc58f87451d72226c51e890101ed01fe02e88d3119626cc03f412390f234441ad8a9280ff0144465811b026a2bf2028c01f11a6232c08d80d515ee048c40a930500a2012403f860112ce4dd41dc833d25c501fe02e8af111a6232c00f811b01aa2bdc02482ff0b6e26cc57e8af315ea1a5452c875f1a220d9c0b18c5f208a289c51482030d0a1a041e883cf13ee24cc6c2890f12161ae449389171f9601fc26882a480a300240288afa82830f4419c405180ba26cc57e800925ae4c1421c805d208a0ee40288141130e4e84a69414188724b5c21341378de24e8409b4051a60a023c028942b0f821f0c43186ef08c2075c28b86ab0bca20f425541378e32202c2f1411f8ebe21dc50f8b65144e27dc4c284071e4e07ac7028de10ad6204207bc00908721d1444d8a3712de2a6459386cb22760b8c909885b036206e408f8f2702c2112a074c00916662acc5908ee5150103560918815026e261c37390e701d221bc06a813f1f9a1e040fc90f081ab0024091813721ce20544c380e90dce21bc08d84391196234c02e8bc319661dfc74d80f7097e501487d92891702388c4638bf716d6150c06a8ceb028a087410d831d103217fc73c8e10827f066c3a84137824603a440a86e70f8221bc02e81371ece0ac40ce802d2512445c6df4137824603a43738cb31f9a43c2092d1811c1a2aa2091c05d11a601243e488cb02362bf44d983fc823f00242d385a90b42216421c8745153244ec22392151dc606c40dc81631e4e112a08ec76b091a364a08dc8d51575044e3cc80190bea4052078c04900b70d3c55d401f91a6044c46a805b0152232c0788259102a1f744c380490dc21efc02e8af1003e10b41cd83a5167a00fc29088bb1cfa1bc4352887914420fdc57e401f8012044c46a805b01e220543ee89870dc21efc2ae811b07121c9c3c5878d003e11c461f8321227e0f941938547206e26442fd411b8226235446580f1102a1f744c386e10f7e1574024805d21a243ec2a28b810aee4c4c42783b10772) (ReplayFast.packedGroup 6 0x287c1a38c510c0a030c2f085e501ee3cec2148ea9043605ec07983f7248619fc6868bfb26be066c88a819f8f021002061c8db068e18141dc8c51001a01a41f880c31e7610a4754821b01e6078c33f8841007e34342bd81b110f2287c0cf875d0a4228d2061c1b10185148620093751c1252aa200c1f30cf1067e43c8a2112da4e2c69e819e8187030c54643f181ee3bac21485dc868f03b421485e50bba023407b433995762a9457b8ea71b19048609081170bca3cec1fe42f19e76456c3e242698ffe2fc4a82419586923d2c10d40bb8692048408b84290bc90036465800d1575028e58c840515510036006901d0092236c1f883e701e20eb405185210fd619c41a4835904360ff4420814b1c8e4c02051c00d07ce0eb402488db01e21484006901d0ce2028c02488db011e100429783e7077203c41a481950bca1fd4134821b0cfe21e41d68a1f17f6196474580bb15690656338834900d6186c2f040a39196028a0bfcc711739028e00683e7075a0ee402480f111b621e4515890115e62aec7da8a5880d70d2417885e0801b232c051800d068e259c035808f06720cbca15804901e206542c3866d073a379c3398671114614ac71992d710fa287c5fd8b6505f63212051c06b0b0e37d46f3817f0c5e4c1446580a282ff232c035817f0b0f467c035c8cb00d5022643386210de101ae006804901e202241a388db12ce4754619942b00d60e740ca852195fe2fc417d419587fe45241d6406b811200341a391d5011e236c6198967285617c402480f1107a263c3f1885f0692065457f86090d36161c17d875300d5022604488db0c61124e5f88477915e112e3418af2811300340448c330c0a1a6c2c3844b0bc2179424b84e1260a0cbc19581670386085433c80651a39112e43386f10c3e49f2214c3fd1e6a0fe2162c42928d62c4a044c0490576236c50f8a2917f636143098635073a022457983ad0ade0bec290408991b6184c1ce85d70bb617443388635001a0bcc1278089274205f43cc82c500ca21a423b84930b06112a309c0910c0b3144454444b943e28a45fd8d8508962c4c58c8abf19da2c42225c56f0d610b1661882c50b22112a178c34907260bc42ee457390b21852237ca1f17f611ba295c2f325d6094c188831f278603e422386128a434eb4359417f9bce1fb44db93a1014719b41ce84271bce19cc290817f1bea185c05184310016054a290c6ed1c8e3a8462a852126fd0036465800c885b10b407c400d801a37d46f3839d0cda0124078862d011e181451a887d143e2fec295857307fe11ba32cc8b3163118be19781c70c5d18ce58c8abf057a04ba318c39d0c6a012407886248c5f0cbc0e6819c8c5b03c4024800d0c6a19b41ce862590f228a46c285cf95e622fc2b7c68315fd14ae1d6846f85f62bfa006d19f11960032214c68307410eae1d5852a801b236c00642fb98362bca006cc33009222a43e4800d16462b7459886cd0ed61c3c696847f035210a2006cc3311523144048846f108a1f24024800d10be1bc493e86990352065451a82fb272234b49ff400d986622a4628809108de20d442287f70f920124078818d001a11fc79d862510f2173c50f8bfb0c5615bc1d0446f81ee11ba315c3ad18360af4a8245cf8a4a1a0c2e74625961e490458845cf97e24452214c18d24fa31421bcc08f06f1100680e83e70b9e1fe4253840108521792311c701005d11be0d185e108de4402310c32f0c3f0cac0e181668c370d641c946178fbe26dc4538de705e60ccc0be808903390036047914f0bca4404006846b1cf6218460181d72771184e72392c886f312841bc460587e21d8a288c14315822c0c55b434b86962e9c0a144d198ee1a145a842c5892e1b12106c1e90ed24a2c93d820d041613441628cf50d710e663c6839883cb18fc64881e4845f1ebc3d688070a2108b6116822f0f320072301d3051dea4e822ffc8650dde1bb472945fd90ce3bd437845fb86b21f122f9c0fb06561bc48fc93048bdf0ff410d814b1b5d17ae31f8b5e8bab02645ae45cd81da16a475183f68b6733546a445af99aa1efa2d6cb9d1236497c496809e8b530d6c37687be83db106c40681ed10fd169e3758d9e8afb219437683f7076915e612994811b460e7c61c457786de368a25bce050e6a1ccc0f684b68ae3439c37389870f7e0dbc1ad83591b4600fc8e08e228a6f1b9c41385368adf19fc10d45698ad21efa2b5c7bf129615a61ac802e8abb22bc69d86b08ab71c1438686d104ee53722a7cc6f02e20f7c1a2454581ce0fe22a1cb4306ad14de1b787be8a5b0dbc295c37d0435149e1ac821a8a4b03b41fe452386e60d245d2451f87ee0fe2265ca37148a132a28ec37506f600ba11fc6d9047d146607682cf9a520fda13fc27f059e328a28bc67f07f108fe36d807081b3260c5228391071e036c06c87a3047e242c45b868b122d145623f8b5289ff477433c442f915236b42f241f986560cbc0e8816682af08a436f886f0eea3d0c130881b0e42072c0fc842f02ae263442984df142902d617983e718e6008405a811908b5014616e8051170913e63bd86df103e07d4169867910a60874390443b85b210ea279cb810eea1b7c11584ef1bdd115608a8feb0eea136c8e08f4309e6108c21091dd047611546f444f38eea136c5c08f431c4a136c5c086df10da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c443c8a21143e2fec5b28abb0362323c6de896d0d0e2a3420590c505c6326c76c88b0865b0b943f78b5308fe08a41a58879143e2d945fd8a2115763014539840b25ce11e447f85c1130a18d46398bb4860b003456f404f809e012217ec56f163106d636687cf0369013e0278afe85e3183c358845f0a1a134c19640cb9302170c0658fe685072c4c7018b10809f013c55d41b5836a1c1a027c04f09f501ee9688334809f0b9457c8b79001a2b7c57a8abb009e06c443c8a1f17f6325c55d81b110f228ac4808a291b0a24cc50f8b65144225b460289e7151a1a243438809115a421c4888b5112c224bc141876b0eda0f2409586ad1efe027c679404f95ea2aec078887920aa1a1c3448809210e25844918b51115a0bfc0068adf157621e45108a1f145228ac4f38c0516ca361448082830eda04ac0b081630d5a3014862807b009d0a0e4d88cf905e23c34485828319ea1624222848d16ed0bc63e790b70e0d0b9646d8af2858b0e0c293407999fe01e2145c7e50f821efc4e494571fa90a0e67a8f0d0d7109561749031060a1c22127c25515e908962d0864125b508465fd8b65199e02c2063ca1f17f62d94a828c4115762f2c11380c720ba334a0d7cae90d9a2b920d0d2ad07f105fe079838107f105ae55a830d1eee068454e412b889246bc222412193ce30144c2830517a9045e1a78dd881eb0e0401f40db8d524252063c34f160d02ee5b085688147096c711408d8c823262039c1d305f901ae1ab851e801b01244658abb00d6236c00687ef00e602342528d910b6a0f64431842f0c6a1feca1f8eff0bbe2aa462f8a50811b01cc063806b0fde03d400688db036216dc04680a316322b7455a943f1aba2cac3b283bb04021e342778d7b1fbe136c0208a21144e28ac4b6895f18e227dc4808ce701b606a47bb8b3114320a5c22c891b006e249c4788969042206bc80940a3801a06c45f7800d11b601ac051868312f9028e0d8816b155206041dd800710ee1e345108a1f12da2fec18582c503523dda046c073018e01ac3f780f5001a236c0d886f3073a0d2445483b91bc6023443c8a21144e28ac051896d12be27dc4808add156a50fc6ae8b2b0eca339c7a982010f1a254c0d48f77017610a4598802f01ae0a5c22c8267072a246c0c290ae81470034039839d069206c443c8a21143e257c5fd812102fd0236006807300d61fbc1ce88a91bc60d2406388db03622c640b58aa9011a254c003812b1162127c7ac85311ee6456433f811707f101ce063806b0fde003446d81b1044a01cc2528d910f1616d44318879144228a44b68d85094618d42e74073844a031c07a800d11b606c403580730ade21e45108a1f12da2fec1278aff0dc21fbc459847701464c741ff87ff07720fa487a83eb0d223aac726878d10d9093e43c8a1f17f62bdc57c8d7f15fd03864e18b2a80e7089406380f5001a236c0d88b191622060443b8a21143e28ac624896d17f62d944808fef199e460c01b8969049e1e7c03982e30816520c07090b9058d093e5888b1919da2c4a112c0c700d61fbc00681b1073a0d2445490f5094e0b8c4a940f5801a236c0d8806b142e06a4063824f044a03d40d88ab515521a0c5bd424f80d61dd43f784db142e3fac08a800d21ea2e044548de7049e1364143828110da0c7c6f493c31aed08963ba87ef09b6285c7f586df022a0e741a488a922b20a2c05d81171c66204c1fc92431ece19e206dc0db25c108460b0890482f715d4223406b91962bfc035800d11b605ec0248bed03622dea0bdc049001a236c0d8806b10f2287c5fd817b05f611dc55d88ad02ff14c4552417b801a06c443c8a2100d6287c5fd895f073a3a2c090c67f151a2aec55283f9080a0842035c06b0b960122035c06b15fd028e45988af07fe1ffc492406b80920fc446d806b014600340d880c990f2089450f40c7801a2a32051c39d001a19fc1fc80ed0c0a0fa487a84a1078101ae02485cb00d5026e587876b15a101ce5488abf109a026c171840b0546479c0bf92e880d72bfc024806b00e6236c00681b110f2287c5fd83ad05f502360518abe80d702340358afe811b0e7403988db001a1f7c4548de302420fd46e7828305160bc42f285dd072603dc1ad80c70192078c3778b7d107608dca4d406b8092236c039839d00d603dc00681b110f2287c5fd808d0bca3cec061d0590435023600681b1073a01ac2ec808d18a20e745468aa505ca254a039c0c300e62bfc024839d1bce0fa446d800d03622fc423b82fb0ffe0ffc486407395fe0124061839d1bce099c31a88db001a109c05481b117e20bec23b88ad054e21e45148d852a9201cc1d1817b100e0e2c31c86b316a2041c5b94427836218920bdc1b117e20bec23b88ad10f228a46c2807302f60e8c1c586390d6610f40848ed28747323c55f40c391b6003406187df115243d41f580490a42109c57f81b110f2287c5fd852105f611dc1ff87ff1d6e15ec5c0852b0bc2179407b8f3b0a964c5452982590746131ca49858108e114ae75b81e30a5515ee376851b0f7d14ae07b838d1dd646e47f285dd02a63cec2a5931514a6096426394268a430d641fe84018b9a03cc72340c380922bfc06183f191b600340d8819b90f2287c5fd82fb08ee22b44fe407380e62b420bdc879144225b469e8a8c8187003446d81b110f2) (ReplayFast.packedGroup 6 0x340638007016a050c0a28aff01aa017434186371a42168476b80d7148502d67e880b5159611bc5a040b581760e1405a85a1069e2afc5608683041a4e2c37a8ed681771e7c1c28879019202d434185a1157e2c3c17580ba818f031c0a1814515fe035402e807f23321a0c31b85a114861cec06bc9810d9205e4791860e818f2bfc113879f018e032643c8a1f17f60c5c92283a30b42380431b838b248d031e113879f0d062afc5718b0f1522168417188790177102c5108a1f130a1b2c10840078002236c00682ff000e050c0a28aff01aa064c55286830c6e16848cc83e705e629145218a49137a26046c286110482035c61a826b086a04a42e1805500d20d041954055948a25ec4de8a430b420bd42e1806700861192003c00111b6001c1d68ab5153e2aa447d8c1a800f000402787df11b600341f38c7305e618d4003805515962bbc58c85a118be0d3c66d8a6700d243049d4942b076a1e7408c842508b5015600382f3009e1f7c63983e70002236c00680bb06820d2c1ae8b3b06560fcc0e1845b1cf2151c376857b14a607fc4218055244e29140758ca48177001c0644055862e49141d18e0101c1001e00088db05fa000446d844a8003013c00086e10fbe236c00680c700aa05ac03f822702862bfc55283bb000e1e342778c3d1eee1c841ab8d510352073c24c822b1b8a0f0c4b580bb17f6266a0b5c00d009e000406380550dc21f7c46d81b1154a3bfc3c684ef187a3ddc39083571aa2073c24c822b078602ec33f816b1dde2b2a0b5c00d009e1f7c00080c700aa236c5528eff0f1a3ddc2778357039e30f437087210932354411583c3017619fc140816b17422d02140c1b117e24882126c36109f243da02ac6e10fbe0c343c58e8106b2515c4e98c8100a9031e02787df018e013c3ef840121ea0a741ab824d0502310c12c857d27ed0a0687a83b304a60154454424d8fbe100487a80bb03fa094c1ad8f108003000402441838ada21aa063c38306b214848a1835681770b141fc8055874a00ba000caff009e1e7c46d800d000206c443c8a1f17f62d9402a80bb075a2f2c12680c7157e2b045438a9f15861b2c19b818320d247d496840c783620a045e58879143e2d945fd8a212a0a36f462082ab059a0b444c292d1066d02ee02a800d11b600040d88879143e2fec02780c715722afc5608a8715860b8c05d841b083a0b96365875f10f2287c5fd8a2123ea0164845906c858f19fc34483f918d218d466d40c7809e00040d88879143e2fec20580bb8fbe22c445987ff0cfe16a44c3806b074a0e0c017856b21ea094c2be4055800206c443c804f0f3e1cac02a83ad018d015602787df10261b9c3df83590b52100487389870ad62e0487a83b118860e940354001809e236c0068055017609341d68001157e2b0454f8ac30ebe344436582eb03da4e2c8368a1f0d0e1a242d185a516ca4b442d683551e0d000602780bb1682288450f8bfb1d16236c0068055009e02ec12683ad05021e7c15582cd2a0a0b443ef867f05d626142cf82c513a60e9401782670d121a1c8c1891712c20d3c5a09483143e28ac1638b65120211240b1800085a31cc4396811716ce21d2166caab069e2d043af86cb1442287c51581ed271630145fd8b6512021a1c344847305a2246c786824720da4b4482b424790b2091a155caad16820d3c175882d1ddd0a065878aa916220d3c175875f1a2207b450f8bfb16ca420c84a424d95c62ae457382ab08160d3c5108a1f14562fec5b28901154639447438ddb082e41a42b68001122e0b9205dc7df08020f9c6398ce3074a0e0c7214055809e1f7c46d88130dce14dc81a85a90f820d64982901d13a60e941df839f017615ac1288281049a10c4197803f1cf201541c681528197191c526404f809e0122039c6370d06306c1668ccf126e019c4ec8a210d6610fc43c40678b423014065404f80e6013c3f788db001a019c1788acb15de2cc458c8ab50b4218dc5a082eb144228646028b2b0a2a1702178c3ad0de602d4196862b148a290c5248c491302361443c81230b420cd43418637041a0bc49c5432d96a611fc579820d8b42306c31b8d4a816b2b8c55c8aa30d0613c2033c073009e236c1828a1f17f6019c5988ac523322c4a033c04f060a28a46c28a2713ee23f4510898112da301403987ef0de6236c00680b515962bbc58c85a100ce18dc1a7858d1656170466d86d3143211fc03490c505c20b8c54e83e718e60e64860802102322a0c0d480d708b61854297850f0a1a083476e40b580e6013c1828a1f17f628844b68c0511b6003418b8067066a1a0c88a40678b42013c3f788db001a285c3ba86df16a606a405a847f0b8218d431b80531152019c548431795c6466455c43058fde21e415d834103620d2c948936d0aa20e62172c16312c204aa039caf915fe0b943698305009e1fbc1968b5308fe01cc1c98879057606c418b834a87270eb442b88550fde288450f8c0512be2fec2e095050c6a1ea455288a907720e3a039c8550fde01cc0d88879144230144b6839315190cb61968ac2872721543f78a1716a606a423f90051a661702039c2f307ce31cc59e8635074a0e0c66d8073005d0b9657f82e507250e5643c87672a72289a1c9cabb065b0cb457b4335957e2c44196c34f17e233b2172c305009e285c0d482e5065a)) (q (ReplayFast.packedGroup 6 0x225c44c863507aa04a48b6890b16e638b41518917118a31041ff8aa515f209043f08e410a4a03b4041412991ca2bca090c76b159d046e3e482412ab9041e3e4955d102615c4552402395fe21e40998a8d1892008c0aa4101958a1dac18040e9940a2ada011c13300460b743c088e5143e2fec23b82fb115a2bcc023ca291b0a287c5fd8a211846383431d87c90ab9008e57a8aff151a008c099810f008d034e8a98a6c818b333c0b5404794e645a432288771442190c611900312162dcc50f8b6517f6289c47e898112da06dc826829910aa40f46af8c7516a2011434590851b51008e54681290046043c39588771892281443b8a1f16ca2fec53682a30241008e0008129151a004c2db811b15025084564887701d2288450f8a2914560e144f3896d13022fec6c28901004603140c7804702c2034c90b40c580022b2444591768047008c29f85410a6a1c248a688550da21b3c83e861512720114478404790ee287c5fd8ccf14562404510898112da279c062818f079644446a0830b0e12011c080810710b20b9c2b984450c22117c206868b1735063e6678f21121605ae8438bb11c3d031606980c482532a343958439021e21dc50f8bfb16ca04cc1518a7302431f5c43b8a21184636c43ea891312d20b244878b730f96287c5b28bfb144e23f40db820b21e6357c0f0889516a23c9c3459246821f1db453940c98efe166c06440d3821e044418940c5981a195a058c5e90b360d243c080190382141c25094fa81071ed461c407990ee287c5b28bfb1442279c5b99071129a0bac20a8f0720ba0a540f74071882a420c05840598d062faa02ac1110e0e33a406240538b420152009c04915be089c000816b0106004c590936f161e2a4c569887919c2288450f8a29180a308c7738bfb16ca36145d4889b112e1e7c00f83d322262c8c24491b107163d5c2e4807705463cca009c16b01062a3400988d500b1004e000816b01062a3443c8a21144e287c4f38c05135227dc5fd805904aa04a4075848d00a62cdc5948b170d9646fc090885900260b94325838a80b321e45108c2300b2014c04d876b0c92335c55b4059800221e451389a9144225b460289e715b6034c58b8ac90ed601e402c801305963b3c09088570d9e2714038405390f22884602896d1846400c0c7885700a508365b9905d16a1020e1138adf15ea00040b5820d10f2020c510420d82d62a34266825502530a04081801f272204a4aae85eb0206007c1068129800216845948b17165e1d7c93286371442279c60290010eb2089409485c08503000421c88791442287c5148c05184625b45fd8d850502400c8c6820d00a6063c3af8b1119862cac8ff916d07163d5c3818fcb00ee3b4c35c420d800221e45108c23231a400c602885710b20b9c174820d20621d7c66185c08503000443c8a291b0a287c5fd8a2713ee28844b689e7166e2ca458b875f0d9601648df82e305ca26149678689219a0e2c79585390c96242a12ac16b151a21e45108c05184625b49f481330062400c12a805390aa1b4402942558002308c4c28e19154a168444b8ba90f920906409857080a71b3c3d38052841b279c6028c2300b22614801918d04a906c61ea921b021e3f7a0c9c0ed1c8210020c7c8771442279c611805920e6400c8c6890b1e563b7a0c1c6cb09ba05e66af8bb282d701244698133151a089c43c8c4911ca2bfc0aaca0515750516678887882871dac566413380022bf2096c90f21b223c2094cf7f2061038653b8b1315522c643508b1081af1a1c4038da880fb4e4403e40d5a5ae4e445a5400191ba0002064c5e90a0d031e24f83c280531b842bc836f005102ee22990fe816b168431b85ba815f2aac55188eb1541027e74c949280ff168456f40739f9a086a033c7651599017e342812d0d65015663884ed1309014e038830f009f1bdc37e404b85e6059c255400191960002006c75f1585001e31b86830b42288450f8a29071630144c08bfb248e361406585c10c1e1e847f7845f0a25000600088db001a015411380070286051457f80d500fe1a0c31b91990b420b8c4dd88730e76290c30e818f1302183c7f38469009604cc479892f013d001e02a8227009e001c370800111b600340298aef1632168443c8637144230142e0847f07121e2c3c6883b0515014e02a82270002013c3cf88db001a017c55c8abf00a62a1c2d086831ec621e41718eef1442287c1c5898500ce491c36b86d50631017e02a804f00021e7c46d800d044e21e45108a1f17f60c5c66785a100be1a0c31b92471a4201ca02fcb6517f6089c548840b05c6479c45889850e62084202ac04f000e1b8400088db001a0bfc641834b00be050c0a28aff01aa064c0aa86830c6e46642d08a45148629244bd89811b0a183c1208509206a204c72380af0252015202fc04f000e320c1a580010fbe1e7c46d800d00be2b2c5778b191506168443c86371442289c5148c0511fa27dc6c285c113e611fc7ea8b53071206a4595875d0f1607a456e8be50416133c26a82c30e72060c358405f800e000446d800d00be02d455c8abf00a62a7c2d0830507ce0bcc5108cab143d017e000804f000e320c1a588db070a3f44186875d0eea21dc50f938b16ca1a0c02f40b58002013c0038c830696236c02ec879143e2fec20582fa800f000402787df11b6) (ReplayFast.packedGroup 6 0x3d5c13d8279152a2a1c8c79183176e245c88989230a7e46c42e085c902c6158213cca21184642cc55d419990f228ac4808a1f17f628844b68c23151608945738ab903324dcc71a91f5079a26248c18dbd0c9a245c8898923123e09e40b1920483c72bcc014887903c62b7c16e843900261e3437982830266073c546428390f228845148d85143e2fec611879f0fba001c09981930c92226c2ae83b90cfe0a741ab824484eb064c27a87c10f7e15ac2d4825906de0f7c71341cf9442308c6828649113609ec50f8bfb145236147ab838b180a3b9c0e780b10c92444c29f91b1289e172403b8f32848b064c0fe835b06de2e0413a41e3954a2a342b18132834707a4148402980520122058ca21143e308c5fd8e35034500a6014811c81332aec20594aa80833124058402995fe010477f8af3002621e45528a1f17f600a443c8047944e27dc57b8a73144a2be2014c7dd01320d24023817900520e9c01741d59b6e0a2a0e7ce35164a068e7c282c105cd026634187dd0dc2306c457931d07fe1ffc4a5809903aa251c7558b8107be0ec2020c11d00822a320c0c1eb048902ee45288c316e5010609982dd00261e3417a81cf00ca21e40c084a7093e2e040d18aff00820c0463783490175068e3c687dd190e13bc378418190f2287c0e7801305ea0b743c6838915fe0c04a55818106920ffc07b81a30686177437183a9008106061bb878d071221e450f806505ea0b7418094ab06920ffc904854f09b601040f183a90bc9017e706863b00be277a05dc0ed060901065c091c105ba1e34277804103020fdc1da826b07622e0c05d825e8303287c5fd8a2713ee008c58882bd050606045898ad10d1a1b4c25b4305874e10a217ec3a7075200ba0d1c879144225b461180130e421c943e481a9112e18d40d1806918e9073e57f801305ea21e450f8bfb144225b4032878d094a0e243c782dd06020bf443286e306a20fdc0e78715078222cc45783ff0ffe0ec4429859723810c0643c8023057a124a17ec5b1094a1e34635872510d231bc0d482e1074e0c3c034831a85eb21e4510803115490bc64a589d08027004c02442e785ce242a174d0871cba245a173ce2d13d507963978f06800300040f241b9800206e20ccc00103310b96000874c85a7000444542d18002303a166c00111790b2e0008958859300047c641978002065a162c00127cd0b0e00094368557000470c42a3800253fa0c4c00103110a860008cc285330004811428b80022cba08ec00102390a060008ac884ab000454d423580022992112c00115d9082e0008b2883f7000458b41ef80022cda0f0c00115b50706000867c836f00043fe41b180022a020d0c0011565056e3eb8792820300045908e0d161d03a643b8da922d2288430393cc808f0d240c980470aee0ff2009c01315e9011e0bc8193238230e41d88253170200bc1ad83a707f9008e34180468027000401180e90202040c0098b29162218ec00f8a0e8027000400985b701d204040818a8d0ebe007c43b8a2115fa308caae8e0d06022c4a080c13302022a340ad8afe83071f54326916882f30ea43f0852082b71d7c43b8a2713ee287c5fd8a210d96279c611818f16ca0b8c0d8818281d3008c0748af711ca04cc00f8a8d09ee308c55d8cef15f103a609980e9002623940808aff0ebe21dc50f8bfb1442080435485b702f20d241b9810b150e00c41808a9f158a05fc0c983f907fa19fc1be835b116600fc5c0815a82171d7c43b8a1f17f6289c4fb91bf1442268436589e71846063c5158901006e4334207907f11de04aa01bc75f0d9613748df8619006e0f444b4810b243505e63af8877143e2fec51389f70d9613748df8a211342279c611818f16ca03945438db102f1063e3eb889904ee1c1a08fc75f10ee287c5fd8a2713ee288408f83c71e8d047e61183870ebe1b2c26e8bb3020f1054870410180462bda074caff02662a34011814714424b5c5158901143e2fec51389f70026239457b8c23200629cc0db80e90bda38f430c8abb067e2962074c96d1846279c0db89291575039643b8a1f17f607ec48580d387a23d1a041c90b19a2255412140638c76283a011c1330046018c66c8103003e2354072406391a6008e57f8af50002034c04180230266018c08e40b1957e102c7b640638f02004c1a48a8d06e6063c0bf8bb900c602c437381071c8214941b7813f1f9a00fc6bb940e81631aa400985b72aba21e47318a2118920f3408080e880c7004c1a4837302fe2ee43c080b10bd2166c0b5837d007e07d41698063023e08d42729320831f1e040098a8d275e063c1f08813075a2f2c0d0867f07020df4a1787a5007d06861b9834904363cec4e5418f8f0202c42f4859b075a05ac33f838106fa50bc01f87c9261255720b5c373069206843634161881a3cc2069c0010106008c546801301a62c849e78e63000204740008b212aba1f2453c8373010e041c51a82a11555034e0008083004604743548a8d002616dc099816102d61db4069416b90ee45a451089e718462d64801889914da420405c416180260dcc35485b70f9255743eb87d5020e4ebc5e58087146a486c0d88fa8810f1b9c40987c10efe166c429808724ad041e40985370b52439c4c380f500d5020e57a8023151a04cc009834910f2288450f8c2300622fec5b29003020e))) (q (q (ReplayFast.packedGroup 6 0x43748bb85412225036e02c80db155a2b0ca6483bd10f242747318a1f145604240ad8bfb12020a6c22140db80b21d7c43b8a1f17f61b2c51389f7250e28844f38c23031e28ac4808aa5023e044c06d4109880a41fa06dcabb15e60ef42028dbb01b501660998af515fe2bdc1068af700b210e43af8877143e07ac354810883d71d7c43b8a1f17f6289c4fb8a2113ce1b2c611818f03d6044c579405995ee0164106c11f1549016657b80590d521d7c43b8a1f021307fc5524105800e17a43f14059800e0d2421c810906d6016457b8879143e2fec5ad8a2118460e1c51389f7069201943af8801020a044c58941ff882a0bac5fd8b651d0e41746208a0083db082485f8207217907ae10488771452361450f8bfb144e27dc5108c23180a2ab45518aa905462aac9438d0523ea486c6e083d70716245a086c007039a070c94e86228213042457f92d7028e288450f8b6517f6289c4fb810d1636290453c410d98460e1c0868b111332060c7d5906905d60832086cc23070e044c5208a768213001c96b81471442279c5148d851266287c5fd8a2713ee2ab455a8a6b15522aac8a381ed03d23efc0c18e2d23ea27c45d989170ffe03f432789b11c82486c2d483b907a204240869305153e4e545288323053d04163cf88771442287c5b28bfb12be308c0828b1b161e105c8fa906905d63c1c77c841516a207ac7e1893712ae25ca082c0070f3e21dc50f8b6517f6288461185b7070e04141dc83c70bfe21a417081ff162226640c19069041b1a1c10641ff90ee28846118387143e2d945fd8a2713ee420c30c410590ee28846118387143e2d945fd8a2713ee257c90d88990a8204147d5811312262664508868705d641744078b5a820b3ea40828db880b32a7c5568ab515522aac365875f10ee28845138a1f1892279c61189f717f6063c26e8e2d176603f4327921b17520ee47208059000e0dac2ff81ff10c2307c3d9835912ed07fe003836b0bfe0b7443486a3260a07fc1ad897707f608b2113c20916462c3c107c63b091d082617f800683c70f7471f40238cfe008a0ead0cd239100ce2b28032839f38348b38ae28367094c28e419782fe14b401f405fa3d6116402f4007844e001a089cc231f5641a430c40078092065c0898007151a040c0998abb151e33820d1c63b15c506666378e4f005d065e469800682cb1d94567415594ee1dc4568413990f228846118e0d15e5044e46a8006816304543ba84db1e86131427f40ad96b62a9203bc53f079e444a039c77500e619e2029c28904fd001e00380488047308c48c88970f5618d4240400795fe2a340038023026500d62cd8112800f2394003403194e20e5457440298ece1d945374007800e0122011c87918920552003c0070239004e25e890b0c86225a003caf30266004c0038023005200c443c8a21184600d457782cb153a2cc44958cdb1136225c3e8830304f608fc4c24035951a21e40588af88063008c009800710f228846118029006200d470687c908a9010631d8a291b0a287c5fd8c490d0622bc3d0838b1eae334c3ec8654806b04541a48455008231ba018c013000e008c0148879287e00d492d402986c227247a04023800e00a457f801310f20b743ba802300622be40588a8c8063204c3ee8571049a3d02014c2dd0026001c3ba86df1fd60454115852910f2288450f8c2316ca00a454e823100622ad48e080531c1a1f2426d84ef17023514279800f07fe157ca494053822a01061d38346805321e407e8013022a1dd401183a700520d1c43c8a1f17f628846118035150a2a5c8348b5b114a0b04a0d4035944200c40588aae80531dd436f88131cb1001e0248029000e00d40f78b1905962a746708aca806b001c01a804116222a440fd8abf034629da020c0130de600a401a8007008209e41698196808306645714007806a00a400986f30872001c5958aef03de2c641658a9d150650fc43c87671aca28845138a2922d2486c60288fd13ee361413d83b91df6078c59888c3143249ec25e8b731e56142c4b18fe2800f2bcc01480350082004c43c8a2713ee014c1628255041606c43b381d50ece21e450f8bfb23ea2d9451389f711fa10e43cf86e10fba001c0c982e303d2520c6af905d23960ffc48b8b5111ee244413a84f512c2269449787ff06ae3e1c7a78da90e7212e447f84cf134e0b1a029c029006a010443c843900261bcc8ff8053151a2884611864911360ee413d8c05145236143798e3503c610e437981ce80a721e45108c230c92226c8ff827b143e2fec5148d851eae0e2c6028a2713ee23f477f8a6b218e2a143b38a251c6a444c29f91b10b82172442a8077061243b4799404188722a2c1128ae315ce29c43b388771442289c50f8a29184623f45fd8b651b0a38d48fa89bf289e357c0d991cb122e242c6c3893d0c9a083c8b491b1015a059201ac0490052004c379804116562bbc0f78b1905962a7410488791ec6338455a8a21143e28a45658c05184624647738b651b0a0b4444d827b07723bec0f18b310da612f42748a19131626ac79580530b4607ac19b91cb0272107c01a88050479078e3cf91130a7614fc35885c10cfe167c2d082448083078c1418a9103f6010443c4283802600a40f186f3033204cc13cc8791452361450f8bfb1442308c60280130de619248ff838b1136) (ReplayFast.packedGroup 6 0x1ffc5dc816f029608fc0d5c635035508fe00385e9020a1b1c0e3867f047e47520a5c00702de17a494e83790d8e00bc33f814b06fe08fe1dc882a847b001c047859b0efe17a46189305148e4a74987822b85be041442f8cc6841f083c1158086845b0a24143817c8457001c40986e70b361dfc2f48c310fc23904613885f17760ac422392f0841f001c2f48349184e39040434191800e0044089859b0efe17a4618930503422fc40c887ff034e4a740e682d910a60a1493a8e45182e4e820d3c0070b361dfc2f48c31260a045408286eb03e6067c2d3885f037a17744ee84e513f10646a828afe82d72ee4983803e821b001c2cd877f0bd230c4982841906920dcc0b585e1184e04141c08e45021a06440f98bb9034e0b6414286be841b001c2cd877f0bd230c49828813041a04149d0929d148e49d43c4420d800e1b9c982811503e6169c0e1885f037a069c12889dc83cb4fd455a411f823e21e20dcc63f15bd06ae64a8afe83432394089418ba10e02b209cc007155e29ac555876d25b9044e00380110226040c00f813902ca1f240ab955c82cb21e409ecc25039d04e6089801f00220454aae81390205049666c8117824a383455f4113823a001c0088117067621e45108a1f18462fec5b28aa514b2044c215813d05d62bfc57994e515f22d6c83d908709f904f63bf881306c23d043ee8389043e43dc4cb84df0371045e0088115154a044e43c8a1f16ca2fec5108c2315fe2bcc57a8bb5070e41a48b68fab082a41745b984028213001c252808f0be2256c2f386f109ce44ac07d40598b421e1a008c133022600440b28af680230164008811702120b6c08188791442308c098cabb154a49bc56f4117802201640818abb10f228846118af30c7616aa089c01100b2007c081811310f628845138a2b12be26044fb890115ee2a9457c8acf1576116479783bd052e2294321864502622dd2089c0590022044c084810305b62a9456f863f1e5e2aea089c05902062a9455d8a8f1e5d02ee9a180068023004405d876715ed02ee0038109141229ca02fc33b000d004657b80070212282421c8059003e017c05d8af910f6289c50f8aa511fa27dc5b28acf08b229648f5833d14e6104c0f4801104e102ee02c80bb0212007c08182db00fe21ec5108aa524322be205dc0070212282402c801f154a2bcc43d8a1f16ca28846118fab15f20cf453981e90175017e472800700b2007c081833b15f221ec5108a27143e28a45528c2313ee2d946c282eb15e62b3c7d5805e8213016400f955d021204f408b801f2aba044a0c4d181059904f643d8059003e5574084811f9442308c26b8aa4822f1d7c55684831585044e55584831581042646a8058810b0824555818f20e10166003810903de0214140820b00b2062464182c32a0a04bc5228765189207846a382730469042657f8117010a01641d68109155a2b0c08983bd05d6047c573863f217e11b49858a3112fe08443d48e84823f0bac1de82db15aa047c592887919be398c4528c490c86036208fc0070f3e320c1088a7b143e34fa084c117023e0424552411f810a2aea084c879080a288450f8a2b0212308c5fd8901230230bc7f78107082e45dc2a08b74822f001c0428059023e045c5958ab515962bbc1d682eb29062a0c6418b31027a314c6a38add04ae299a09ec6d305d60ef45108a1f20fe308c4af8a1916ca46041c785a31d7a12f40c58628822f2bdc04283ad0342045c09e81a180ca047c042805904d205d600387dd0dc216a43df930510d20d5c0e590bb28b21c8a08bcbef17f62d94a8292f70e5e045c0d5413d83421aa404280590de621dc5138a1f13ee2fec1d081750da6342c86e84dd027905d6a1e8175155d047e57f8007010a068402c852310f2287c5fd85b7023e320c19c411f810a21e451589011442308c35480590de600a408f8aad1586532453d92f3230204248be941c823f2a9455d8405023d0686042811c82eb047c5624113955a2b0ca64897916210216003808503de06841058059141212140d84085810a2bfa05dc877144e27dc05d908908224f62042caa5010a239443c8a1f17f6105417d4085954a021443c8a1f17f62d945ad81e515ed02165528877143e021406dc6a903fd031e003834906e6031c0708c6f01b61794653811281b7001c253849f0e3a036a089c00706e60d2439385e509d64e842cc839b0e35031e0038373069205d41f78091024e179407d80c681c3001c6378c2d09b621943728ca70e32179438b8bd0810b001c0328877143e2fec02c8aa516b61ffc57b8801010a2be437087dd0b521efc3e0930506b221a41ab8349217609440894085800e2bdc032805914122a943c5833b01c21b843ee8723110a36440e58357010907ae1e2890b1106444a042c0070dc21f7411c83891aa21c8c24c82b90302072c04283c3292500a60148ad50ee229ea089d457161212a2070c877143e2fec20b8b651442308c0708fab20d247d45a8893712ae02ec52081128303001c6378bcd005e07040e98239271a1ca443293c10851056e104820e8227287c5b28a2112be308c66e8fad05d6105478383971f86060206dd30527422f3a02cc13315fe016406d8b1b10f252c45558ac11442287c515810918462fec48081131ef9047e43b8f2f1442287c515810918462fec4808113a302)) (q (ReplayFast.packedGroup 6 0x288460280b1027205940c487c900b102c605288d510f2288461180b10322225a058c089014a004403888d510f2287c5b28bfb1442257c0428af915fe1f4c3e880b119be2a9420a8ef916b63a1c1e38c41101204ec5ba40b191aa02140c582a2814b2394008808900e2235406d80c7016221e45108a1f18462fec05287c91c1a0552058c8d510ee288461180b1023e076447281ce83b300440448071010a047c43b8c490eea02c436f87c90e4211fc06c807f1b262b7a06cc5410c7e22545748aef154635a43e982eb01b1047e43b80b1023e45a4472819083470ffca254191800e18d4038808900221dd469a8357143e2d945fd82e505463c1c5ad8e8703be1ffc33f8072823f21dc50f8b6517f628844af80b10022022403880850eea10e436f87c90e4211fc472811f0316486c1e38af915fe2d6c25e84151df20bac3d1893515c1062e47282e51112225420a8b5b05d64caa08fc8771442308c5518aaf0546298c3e98119841221dc5108c052436081c2e440db800e1dd436f82290a0a07444f28cfd18dd02c646a800710ee287c5fd8011011201c47f58bcd0eea05dc017809101f61bc436f80a50f9245a431a85e5116a127c99d40a5800e3fac5e6877502ee00bc04880fb05ee136c98289ef11ca001c3ba84db260a1bc40bb8feb005e024407b85e10232524c052803b007202c43ff80ad15fd031e0038feb179a1dd40bb802f012203ec37880c7074e17cc2f0836d01ed02163ba817710260d847a083891ece43dc72d867880e301c40c8811e80e323540c8808900e2021460580afaaba279c61188991bba02bc1de8ab715822ae436688ea815f2aac36680ae810b01c40c8955d0112021406d80710322557443b91691442287c3228c2317f622646ee84d7156a2a7c06283cf0025036e03881912aba022443c8e63144237744f38c231752036c6e68107800e18d41a485b70d9a3a2402a847f0d52063206dc1f7077a01e2042c1f7090601e655b876b158101c60388191141e06e40388089032201e451a88771442279c0c584391846021450f8a0f01b6041a0c5c5851d21041eaae88771442308c44c83c5078e279c50f8bfb05ca4dbc2c982c90d9a23ac107407980e20644044807910f228846118ba911ca039e9b7876b0b2501e6008820100e210e40c8955d01121cac43b8a2113ce308c0428899078e0f1447282092aba21dc5108c231132279c8b482c905ca4dbc2c98e89091601e2038c089034628d4073843903225574008872b10ee45a45108a1f0c8a190c4f38c2317f62d940428899078a242c57f8107031601c20d1c01101121e0429480e708721cac1158aff10f20104472809a81cf039c0448a350322557443d8a2113ce308c2db84391cc6021457f81912aba07fc8b440e799b2001c1b583490322557404480111752226431a83b90346076404788e5272a0fec79485e5260a3cec214846b0bde086c10c80e71a1908ae003801106d610e40c8955d10ee45a45108a1f0c6a279c6118bfb16ca021444c83b90346076404793951e521794982847f08d6328474841ff878a0644aae8877143e2d945fd811100221cac038822b20ea07fc7168807101219345ba422b878a21dc50f8bfb1442279c08886cd041f0154674906928490216aae8ba9113204445578aab0d9a33a404241a3800e022400e819100220dac3c082dd26a608dc0ef81a910f2288450f89e716ca068c5918add175a2cc20d1c1910112068c78381f795421dac55541a39e0e2abc8b88aaa834328a46c28a1f17f60bec23b8af3054e010431d8dbd1eae334a0c8c79f046204c45f7418995de010457141398c7e068a098cb6517f6004439580711549044e40985b281c7001c40986e7010216ba038c2eb00e103260038357038625c2044c11311a604c404440bda042398a044c00700221dfc0648e7501120684089808701c6059c43c8a21017a04e45a9847f00fe06e40b941399846557409c8189089902f600381a10022038c43c8a1f17f603240b3801b0226021c2cd877f023e2bfc36f8d5102ee02f489e8e8b005e14741ab83c30a2d038e008811303420324043877f01c6047c0bbc0070dbe4e32071c007022617d400881a10192021c044859b0efe047c36f8d5116a63d0c16a802f08fe072c0bb807f01c618d40b9c8791442301461185c11181038e00381731cf21b1c0c882df10a62ee492e80e3019e0c840934191807a00e423041778a3a0d5c0b7c3c30851047eaae811e81930324098c7c9026105ae003859b0bea09cc1b88019200e141c2a981b68193001c008822901925574098415f859a18fc0af41318342047a066c0070b361dfc2fa83710032267c9298293097e05ac73c80cc819302240d081130b3600443bf82310f120b6443c8a21143e308c5fd8e8b0cfe04c428e878905b2204c37385370f821efc0b58f6706b22eec017885f0a89022600381a10226166c008877f022a17a461893050322083c044829902de006c0b380c9094205dc0db416f800e05bc146828f23a905be003929d06f200ba044c0070022044c0d08191041e0454aae859b0efe17a46189305075a052c00d8167019228e40fb84a102de214c3a488690ba647bc044416f800e166c3bf85e918624c1411680070b361dfc2f48c31022a4a7411589dc8297001c2cd877f0bd230c4982823d10a6) (ReplayFast.packedGroup 6 0x2be1048ba9069a4dbc2c9811111121b340c78d0720e1002e00380012aa202a405088e511aa04cc56f820110f2288461180af01ce002c07540af815e2af400840af841221e45108c2313ce0d34aae8ba923fe4dbc32986510566156a008c00700020f6c0c98b5d053a2bfc1ff8357271619fc1224001802203041ae801101822e9c00380af0c4e00441a081d103ba030400081030f1a322408f8bc7167e1f2467e847f0772034431f889f146e26f46d940d1818250b400840af818200445d380110182034401e811f0002007c057800701a20044060811f2aba036c091803d011e1a642f6930f0bc2178c3b1863508fe0ee444f8a3713d23a2412540db8022030408f80010206045c07a8a3681a3001c00880c1023e0004081801f11a655743008117146201fc5da8d62815f030405740cf95ce1d7c57240cd827a21d2060c8d5000102b60038e4b234e34b2044c0e115710186538836914ad01461ba837d06be080a01ec34f00f100ae003878113820334720816a8003004407880011be20042000c8e500020792005cba9112e1f2408940018112036c0f5813305ba00441a080ad02d2038caae805100021ffc5dc800b07fe36ac1dc834d146e28c46248bfb10ea2d6c0fb400b9162325452280e71949000604480db03d602b4008834102d2038c099955d00a202a40b782dd007a00ac00585490aaa01840b680c10002033c9af814d029e140c6d582030772025ca17841503ed0186003803d0112036c0f580ad00220d040b480e302665574028800b0aaa15243c0802b02de018437488230002033c068813f08ae2184093833080c3001c01e808901b607ac0568011068205a407181332aba014400585550a9202a40b793051cf204fc9af80610a060ff40e7809714623b6c0fb413f800e033c22b93a8824f085c3a9405182e62c8a005c03d05ba02243c088530a9a160c0c581eb19aa00441a0816f015a05a4071802d04c600ac06d81332aba02a4028816d01820004067935f092a140c1018139039e025c51d8f0901350006099955d00d2049c0e7800b000228c42818d69186d049e003813300220d041ab85ef15f2049c5d480e727124dba093ca3718922bd409088748183001c73c925d019d01463c0803f095e07d4830823b07fe4c449008503040622cc64981ce807b001c04480db03d604cc0088341015a05a4071955d02de1e045e6803d053206dc15281c1039a401c0348e7900a2307c06086e903ea0d1421b813f02a20524101800115bd00f60038bcd05ba214c2ce803d089e09944908171232600ba071c00705ba1e040898bf71c822f3404581711ab60d8c067827d0e8d02b6003808901b607ac09982dd0f02020407181ff10a61ffc5dc80070d32049c57f80072aba06ac24d818d0c6a02b45d441ab800e4c149ca83b9113202b664980ac824f001caae816d011e2f341528dab07fe05240d5812683ff001c34c808f03fe0a942ce8171089e0d8a0ffc0070a9a152c0c641eb800e0cec0f2c01106aa29620ecce31000d06461a981b0831720742c7885282e72cc456e85850e1d05be60a800682bf12745a94157944205566b98ade826335cc092c15b15c5022604480f10021047e1a7828081eb31241a7851081c30d9453840df94ba0d9c56040af815e32a2044c089026503661be80f4812f2af456f408991ca001c21c801101123ac4781833b01be001c04481250de60044758833b005221d45108c2301b228a46c28f03015210e45528a1f17f641a47d58af7082e47d479985f70682025c0038349011e18f40e982fd000e047c2f983ef01c104960088f03024a3ac2044c0071412022457f8125800e0cec0758875024a2bca044c01101120d545284125943e2fec57b91f514523614510895f184610e40548aa51f56105c8348f330bee3e74175825c81bf00a443a8af31892056a04bca21143e2fec6118fab20d2539404b40d986a629da04bc89703d6226a044c0970fb628845138a1f13ee2fec04480c386aa296a044c35520d2308c7d58a5f14ba47d442440738f1637ea038c591102e214a02cc00706d60b5a008c133002201c4039808511a601cc08180590249021600387c911a6055a039c0df00b201cc43c8a21184602140af8896810b0044044807101be02140398879189201643e48b5308fe036403f817280e7001c038808901be00443ba8d3502ee01641ab80c30262147443c8a21143e308c5fd8b6503ca541474587ff0cfe01cc0ef888e8263016466c874e8187001c038808901be00443ba8d35010a05dc02c87c916a6515c08e851d10f2288450f895f17f62d941d680c3156a2cc45778acb114a0ef43e882eb1a2e0e440988c231f4904c647a92e481870d5c06140bd800e1dec60381d10f36127c04880bc81bf001c0aa805900e200443ba81771fd600bc04880df19b2001c08b8899253a0ee407d86f10bca384c00440df800e00440388feb0eea05dc017809101fa055402c87c909b64c141d688791442287c4af8bfb023a002457f8131154a0ee405687d301be308c00940bda60a02f20aac0070692004403880890eea05dc0428feb005e02441d385e5093e21e45108c2302de072c07d8df31e85047e00385e50bc21c7424f822081632b343b88a7080b3239402c40a595061dc456e4059802201c43ba80a511aa10e436f872b10f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b8482d82391a3100ae104863f0b4200041c28a21143e31246028c2313022fec8b390bf231e333c13d802a80a7102c5cf404f94e21d9c5734045800e0054006827300162e9c08480a902ae21da015cc41176e444c2b3853f0a6a171c83e804508c9005657f800700020034070804f00ca166c2fa827300162e9c3c5810905e600ac43c8a1f17f62e7c20588b111661ffc33f817508ce005463786e30dca214c1fb805305be0ab415483b6809f1e2c36f8177002a010e28e80508057001c000800d01c2166c2fa827300162e9c3c582f310ee287c5158bfb120200ac0058aba8057102c64788b10cfe1ffc2338c6f10a60afc029844307721ada012ca770ece2c4200ac0070f1635449c6913f005e03b404580fb12a10036099800d001602a400080e1005628d45d388771442279c6028c23004a00545918a8315962b742c28aef1d22463c55e81bf00a202bc1bd8b2b1c821b9c409856a802b0094006802b146a03840548097000e28d40058ba710ee28846118001002a037490d4015946a002c5d388771456240450f8b6517f6289c4d48a211846279c35480010c6a0144aae88990222015432880f50e5600545608a7915a6491458e83cf081604bc4878027121631044d189b5210e162c866813b097608142244015841228d40058ba710ee28844f380010c6a0144aae86a91846226402a86510222287c5b28bfb1232301405481130b72013c41c9467035a084c00a90390816010a012c007001600340158a35174e21dc5108c2301c2000404785ed01c6001c1798635253a2ea41f19275148e094c0128ca3039204dc23d806e81c7001c2f6808f0db9021e00383730692544a015c0e1001a00ac043800b174e047c0dc80e31af1021e003800d001600ac07085f5011e0484003808f001a002c070859b0bea0004179877f047a30c4091929d0cd649d494a808710a6071caae8bb90d861aec0a580ef24ba0ffc0a94123800e023c2fa82f306f2544c4c7913f252a217ca1582b68243001c5d3800105e6051c5108c230dba18d494e866f0cd62ea41f18253075e328c18f83b5278601bc07c8446823f4b5c054809681134b5c31f82cd0c8629c4572808915ce34540f380e480570384006802b15fd045e5918c2313ce55745988e910b721b340da858d218a40c2015c00b174e21e45108c23000200ac26680f5002a225c5d487c9010d00560058ba710f2288407a872b143e289c47e89191846279c35480010c6a0144aae8e63002a043e0878af4802b0444aae80550ca22bd45b28bfb00162e9c054811328ce243c013890914260054205803d1162310453e8f9b101d044e01e8ac481eb001c5d388791442308c00092d701ea411406ecba90772064c06e805081eb4b5c5d388791442279c50f8c23000218d402893ff2aba4e44aa085b919d234b4382818f0ca610cc4874051800e0bcc02840eb89ba132a071c7c9010e5572028c19301a2014206ec1b319c5036e01e936e819f49140839548807b08243668897022200041c28e8919d2063c013891320e226bc4ae840b191e04bc29982951012090a01bcba725ae00d401b955d23fe18ca01bc00101a2017a01ac8751442287c5fd8a2713ee308c55c8a7115ca02245718ae71b7a079c68a818301c61862015c007011e0d242f8883d0bc60e9c1d48497005e4a540e383f706210036099803501c20034003800105e6106400580a90056037401e8144805702a455e800700020bcc20c8ade80330314009400d800e000417980e1083200d4054800d006e2af4577400d800e1e642cd85f50032141c23f802b00020bcc20c800b019e18fc6d98c051442003201bc00700020bcc20c802b0402002c05488751442289c50f8a2b184627dc5fd89011ae62ae45728ae7199e519c1a78036806b04cc07080350182036a06ec14315c9036e00380010126557417984190d52080472588751442279c6118ba900aa029e57a804f8412194472581110ab616e441c84870b7e013c13b80a720d9015657281af00a9024e00382f30666064c068851d00a30d5c1fe819706b2037201ac007000203841b8800b00321e6401585f50b36267c8038507096611ac28e80351d2e01ac0e1823303be014459180931bc2088a028d55d0056093c01593910f3200642fa859b0a0e11fc4cf84b310ea28844f3870516364e3c5fc4035800e1e641b88019200e2704017802b0326014401a40d1800e064c068405f800e21d450f8bfb0002064c179835700be338c1358c3f07fe310c21a88b103fa05343ff80da81cf392c01e8e6281c7521c0a040e180160472006cb41001a2b0206dc7bd06b61ed40ec856a81a3096c14e86ef227e1f842fd405f800e21d45108c2300020ee489f9045069a1f8431a852080172354099800700160db4000936d05e60f6c195815d1cf2127418a955101521fc402f8b530052025c003800b00020f6c179831506da4db4195815d1cf212743f88b53005a0ca41f6835700ca21a2057c48d13ce07a43658f891bc2431425a90ea8143301461181ec8017002c0508191000e000405088d52aa202a402f8a3511ca02ba050c133000e000405080a92aa2239446a80af0183048457a40af90ea288462480ae801704cc003800100162354aa880a900be28d443d8a2118922394057cc2313ce10e40008385015e004455e813115dd) (ReplayFast.packedGroup 6 0x308c48c955d175204f42bf40338b4218fc000838510ea02848228d9314420f441e78c051846260485e88970a7e009c47a89af127641f422f8032810f007c02f40758002002c093811f013206fc04a812e80db24ac0368b2280bf017c9c8955d021600ec100800b06ba501c8b48a21143e279c6028c2317f622640748093022216e43d3818f00db34b4043906c80bf1e7c085803b0402002c02f94071442301461180930c7e168485f889704f635cc05090bd1b66463c036853f222601d417686f88127002c52b8ab915de2b940848ae680bf0004085803b0402002c09381930126034443a8a21143e28ac4f38c0518462d94480835d00be2bbc5918b2b14ce2b2c1728b1920521b2c839918f208a058c48789130772091c4b483b1080e0ffc095410b807610e456f810b02934e44aae8001070a21d47258a2113ce308c48c8ba90ca6194405b410b80762b7c21c8875143e2fec06480a190ea2884611863f0142225a064c0010016026408f80c90326091409d867f034502de0b9818f04da2c6c5918b1d271e50e2054c42104b2073a050c5a10c7e00041c28875208a364c510827b0a7e028201dc0b7020600ec05482010016042c9c8835d280e45a45108a1f13ce308c48c8af5027b19143218707031e05f40c381851206182c3d78af88217007c05b40e9963604f459140aba2d2226408885b70016063c10387070156243c0be80f7133a00142668490816f00ec100800b15760d7405b8af6807702640008127015200ec9c880ad15e900ee00081270322047c04c81a5021607c424d81cb035208140a480a90dda39fc28d847d00ca040c0df80f9007613240de88751442279c6118e0d02022f4c58840dfa722002c5918b1d271e037c07440aba2d221dc31a8a210156177209ecac119da2c72054d55d003e02a2085c18d03a504261b3810a8153002c08480a906b9042610080a915ee2aec05bcaff02162bd2054d55d000205ac0d281cb03a6019405b40979bee04f2047c3490002002c093809302d605e40c9814d032200bc1d88091074e4412004c12700124a740ef4087830e05f2015c3a9074e054c073802e801b049c1a48868801704cc00688d3000200340058127010e00ac5d38103015221e451081550002049c043802b001a023c04b82611b063fac8ee8152812f2bdc579800d0206000400f800b024e021c0158ba710f2042457c86d3005228a46c28a2713ee2884611863b1c1a230c44d87d314e62aec4408096809702140b240078096001a103c2090ab508162fe8006804300840034203895a001a0ffc4e7000d07f61cc800683f3175400341f78bfe001a0f8c603000d07ae0fc8006816f02dc00341e79906001a0f2c60d000d077e3e6800683bb1f8c00341d9997a001a0e9c8e9000d00260048006834b069400340bf817e001a0e8ce45000d073e4288006833b067400340fb81f6001a0e6c711000d072e0f880068393282c00341c785f2001a0e1c239000d07066538006837f307400341bb8f36001a0dbd3a1000d06ce6168006835f34d400341ab99c6001a040c081000d065e114800683231ecc003418d8b7a001a0c1c6af000d05f610494dc82eb241c0034173841241c20b8cf29000d05b696e800682d70ccc0034169831a001a0aec951000d055ea3d800682a74a54003415182fa001a0a7c20925a5053689f80068297450400341499d66001a0a2ca1d000d050e6fc8006828330fc003413f98fe001a09ec921000d02460488006811f023c003413b96ba001a09bc209037504c61978006825f0cac003412785e6001a091c3e3000d04861f28006823f0f6c00340f1864e001a077c325000d039e0e9800681c7072c00340e183a2001a06ec1c3000d02661b58006812f49ec689880309a1022e96b955d2722051c2318a21144e18fc321864513ce26144fb8a7115ca2b9c57489bf22e2362c1778c6508ba43aa043c00d11a604cc005800d003e040caae808701e20592043c007001a007caae800b0002040c1798087174e398c43c83b91442475461181a91c1a040453b85f91625021e003800b00020bcc2e289670772039a00ac06500a500360998aff000e005400082f3001a00ac00580a9010e1d74014817701c203745d38d3510f228840aa808b0a3a0d5c5a980510a3210a2043c001001a002c05480870132038404b80dd800e1b7c3ba938d05e6023c7f5913f001102660038087002a0004179800d0056002c5d38877144e27dc04c8065015e02ee9bb8af8815f001c17986e101fe241c18e409980162e9c43b8a1f16ca2fec51389f701322ae45388acd15ce0114667944f03d24b9c5c3885705de1cda04cc0a91579021e00380150002003400580990dbe1dd49c6808b1e862d4c08e81cb010e14741ab945700a210a429282ce8117001c3ee8c6f07ca03b404580fb2015014e02980068133001c006800b000221d450f80650132014e06883571b3101162058ab88057001c1b881d103ba02ea00ac007001a002c054800104e6042407085f50b360054029802b15062bbc5958767157900ae00380010016003407085f50b36014c00a810904e61bcc015804480a7001c3c582730dbe05dc16a8d51227e00bc04580fb001e014c409895080a7001c36f8d51227e1e2c0bb806f12a100ae0058ba701522e7c0278053005621e2037c0070fba)) (q (ReplayFast.packedGroup 6 0x4093801f11a62354aae940706ba288450f916913ce308c48c863b02022c4c0b686cd02ce080409e4005824e09ac06c83f880070044019955d000621d47258a21143e308c5fd8ba90222001432182cd0c7e0f3c5778ae9018a242a002c0332aba002c00188751442279c6118ba91c9600d435480550222004400284e30076045c541403baaba21d45108c2313ce287c48c8af51c962d945fd803a806b0044005800509c600ccaae80031c9621d45108c231752279c50f8b6517f6246416480db05c90016019955d0006392c43a8a2118462ea44f38919040200143548055014e00cc005800310ea28846118ba92aba392c4f389190402001435480550ca2044400884cd06ba00d41e78017007a2c8c59886cd00d900f6aae8e4b10ea28846118ba90222279c32883cf121628a44998a1f16ca2fec48c800b0816310401d8a5d163a0754174403b807a2be2002c1112aba0b24172936f22e21b3413b8ce9121605f44d58005030a08ba001c001024e00cc008800b0006138c43b8a2102ce2bd40b68af8800700ccaae8011000621d45108a1f1c96308c5d486450c862aec1e7890b15fe2fec0628af88007000c3c085b700665574008800b00020d2401d86a9021a0dcc43a817f06ba392c5108a1f177245a401a89e717f60f3c05c853d1d22033c33f821b07f23f340cf8679009b0fdc0fa83ab007d00ee1a4820100660044aae800b280e28844f38c2306ba2be457a91691d121b3429e80aa806b00440059407143e2d945fd8a211232308c4f3835d006655745658113158100ce3cf80350066000c00086e71026252c0088043023900d600080030dce204c4a58011001600d40b380e50016059c00081270f7e261c0ce81d7036e146c0a540358022008c001879f0e56002c100823106ba501c5108a1f13ce308c57a81a1041a2aec56794670816076c83f82111292215c17682ef1a0e04dc09640238002023c049401180020e1421c802310ea28844f38c23002255745d48e4b022200ec02680a10c862b94574803514e101364728023002200ec005955d1c9621d45108c231752287c5b28bfb1232279c16482e526de3ac401e403b8016000caae8e4b10ea28846118ba90222000408f8439070a1e0404c8adf02de0284328817304ce057404a80f307ee05c45dc86e91cf60ad43a984c318c2073a008c003004600043cf86e71026252c0088033008500463cf80230872027c008403782760a4c6d1402391ca000c01180312aba10e4000838510ea392c5108c4913ce308c5d48111006e008c0018031001621d45108c23175218d450f8bfb13ce006c000811f024e0d2401d83ff1b46108402680f702d2065423f867f270101363bf92cd0526164426091dd0a021764098403b8002000c01888751442308c5d4955d13ce392c09d81cf2856087c01d8af9020e2bd201dc0f30efe4b3411d9409097e0fda01bce0d0c86017c1138b13006b06d40b940318002047c00581270f02064416e80810316368c47280970761008e000811f00061b9c409894b00461f8472081830122074c2298dfe8047252c0fc89871b46074c04882f08007000c081803b0016007c758802300fe022a011c003003e557401d800b00023ac40a38a21184622641dc8a291266289c4fb88fd1232040c23186450c864e44093802308720f3c0b3815116e602b409781a914ba29e458d8b1d00d243b4157809d16a1008eaae803b001600040018eb1028e28846118899144e23f408184630c8a190c1c2805102e629e458d81e923c9000e01b955d0076002c0118003006210e47a4808908c500c601880228007008c01b93912aba00ec0058001024e0e142db807509c6037c03e887b08c6398c6968a21144e287c321864507720f3c0d489e7123227dc5fd890b121e04c4382899d00d200d45418b2b14ce2cc40d6927b1e4e020c06a8003009a02cc2484035814603145924031806e4e44aae8001070a21d47258a2113ce308c48c8ba90c86191405b402395fe00c401d802301ea00ec00584e310f628844f380372aba118c164936f006a33e456f40358076002c271887b143e2fec51389f718925574725807d079e118c9c882c9006a03ac1504031807600dc01184390292002c0308aef00622b9a011c001006e4e44aae803b0016049c1a4807509c621ec5108a1f17f603449c8955d16362c8c58e938f0046380a068c167015901f601d800b09c601445604075806e00ec00584391d6221ec51389f700fa014643d8a2113ce308c9c8955d007600041c284631c96063c674811102e500de3cf8075006e00ce0198ade806f00040c9803700a2034428e4037802200dc57f408981122f62068c12304a606aa01bc075007600da04fc875006631240928aee80eb0004005803b00ea138c0a38a21143e308c5fd809315762bdc04f864301a103963f0818281a32bfc8c180e528ce2bd2051cccf0c31024e093834902f2064c0a680930355027e01d800b02ce138c000812708c6486c3e483b903ee44d46518093a856054203ac00b00760004758812700ca39fc0438e4700ea118c3e48987036e05140e9845303c501d603280750c7604a2043c11f038e108c05140758002049c73f811f00160d240c980d1048a076404f405f9506056c53b403b8076017c03a800b010e0d740819391040221ec5108a1f13ce) (ReplayFast.packedGroup 6 0x30146118bfb006900ae01580028073000c3ae800b00021b840e187dd1aa201cc0a6802f02ce0732019c00f007a003400584e3008600440008003009e00a4004812710f228846028c231136225c1dc87c9006600e4001875d001600040938069012a1724010847f0391004600080110239010e0008003009e00a400584e30012049c31a8649004a004443c8a21180a0014021813101f6008407683f718de00ca021c00b0036000c3ae8001029a00fc3f8859501c600cc35e806a800b002c000801100061d740938069012a010c00280210b3e3cb40e4404381e200fa01ec00f001a00240058001024e00f402180450b4218fc1ae80578576336c5108069184625040f540458006019c5734043807a0024070800f00160004093803f06ba04c403480432126003456f4043807a00340dc403d8012038400680030eba002c000803d0086150c0d7804506ea05340a9914503910116070800b0002049c0228131012a0012022c00103ce0384001875d029a04843f88bc703fa1b8c1fb842880870024006803d0002079c070800f00061d7400581270b3600fc09881c900d20254135814100864f0c28e88330875010e23f800f001a002c15d8a21143e30145fd804517ce10a201fc0030eba00040918121033100f6005800d0012079c070800f00061d7400081270576288450f8c0518462fec022803d11360ee40988f25039100f6007800d00160aec50f8bfb008a0b241728649066900ae78b8b2a801f239400740158086225a007c009001a003c00180010286013c014801508720e1401288790c9228846028c231136225c13d87c9006600ac6d9853f03d900ae000811f024e00ac01cc0fb02620fdc073815c8057000408f800b024e02540158021027d00ce37180728057000c3ae8001024e01a407785c908fe0d42007c003001200040a18029023e1d7437080a9038603fc3ee8d5102ea01cc01781cd010e003c01f813b08a201c2006c00d0012000c3ae800b000201440148b9f094a0b6c012802d005618ec2b78c5f14b100ae1a4802a805b02440e08c6f0365003600480030016000421c814300520b6c012800d1d6200f443c401390f228846118c05000600043cf80110c7e35cc6d990bf22ce00cc29f86ff04f6444a004c24f000704cc004802d0026040c001808511a60332009c13300b2002c000800900b60d7401681030006049c43d8a21144e28a45158c05184627dc4998901007207ac0348095217a05045738a5715722ba4a0291eb01a601842ac8917002500e6004802d0772234ca7e402d80b6016400080090006014401688d3000600040a684a70772002c1ae805f2436218c0e08d08805b000400180090016059c0168103024e07ac0a8809101c600e4010842d00ad00e60818127075e0ec412f8057007203e202fc00300020ee40a6921b094e1fc46a8863503fe05a202dc01f0011016646a8008808f00040a1811f022a002c09387751fd605dc017809108aa03ec098871f0de2178c2f2866f01ed002609980090006016c00ac0010016050c758400980ca016402f800910ee000c00a8a1f17f628846118c050de6011c069803515de18fc8b48db30f92145201ac06d006a2ba2023c0471571019602c806480db0314009c013097a471a02cc0590872017c0238ade80b32bfc00180150872017c43b8c4902b600040938059023e1dd47f58177005e024407d81310de21154579871f0f21017e02f8afe80cb000c032801480bf017c00a8003001201940018877145224cc5158901143e2fec03686a900df2aec57c816100162964030840b212901b655d8af915e621dc50f8bfb02c2002c0018a21184600046de80d711862d4448b806d000e0ee472590450c9e12f2036c7750dbe03840cb8bc70f9203f423a889880cb002c00081270eea01447f5817702ce05340178091025d017e472801500be10e40048af315f2230c43b80031442308c000838515be0aac68287c90fa62d4c23f811880bf00540018115018d002600180150002017c00483610eea079c409821f071201bc10e86788013000c00a805f001600040328167005a1b7c00087750fba04740dd80910011019605e87c9032d017e00180150002014e09380590dbe0d843ba87dd1026087c1c482410f7e19e47268b4902f500d631f90bf22ce01dc6d94015802a00d40298aff10ee017c57b8af910ee287c5fd81611442308c8c78a2713ee1b4c86e84dd081e01b2029c0350016005443b8a21184630140018001024e019402a805280db245c5a884bd22d2398c328847480c3002c000812702b2102404e8445077201a40f5405f943e2fec51389f714422b0c56292f70da6342c26e841d00f5015685f83b911da07aa01ac01510ee287c5fd8035008a00d443b8a2713ee000c000805115ee3a9c636402d805a039c0a5404595de0114a4e405181c21e3410181c518de00ee0488152806b000c00081e7006a2b7a00ac877000600040a1801515fe289c4fb80ba802b00ec000843900060054023c8771442308c6028001070a18fc2d090bf157a45a46d98c9f008714fc0a7403b800600040a188770076011c57f403d9892056c57f400d8692019400681e5038200ae01585e480772b7c0018001028600d603280ae806716840464003800604ca008c0430246049c0c9826f0085000e00181030016))) (q (q (ReplayFast.packedGroup 5 0x4bc0238166801b00140878002800b003400486df00061d740708bc70002065c3f8815300a2002c04a812103ce05dc002927f02b90016000800d028600240cb87c900160aec5108c23112e301407087f102a601a409386df00061d745e3815700a2539456f8c6700090036001800b001a040c46a88d3003e55741ae8165001e018c04d400f8002002400688d50016007c1ae955d10de092409386f110d207445078e630c6a0ee40ee85e5025e04c427082151bad0036006800f0022005caae800b06ba0aec5078e631442287c31f82cd0c8a0f3c6118bfb15de006457440178022003c006823100160d7455d8adf14b237940098022802300a4008955d001e002c004800d04021cac00184cd06ba0aec5078e631442287c514811113ce24cca7286a915be194455d83cf004e005c4ea89fb0ee60074598892b0d9a1634862817d20621c2a00ec00b17f6102c6478c4114b2075434740118022003e000800d15be047c21c800b024e2394007863f003a2ea45078a310fb602d4061401d8c7e16840058001024e0e14118801d018602d434189b91462275c35980cb217a42fc1838896803b0024395887900822bca007c0010012239404c800d0236539444b8a3117f60324000811f0016049c09f812f012a0082006c029004a003c006800b06ba00745074025801e0094014c0c10005009631d8635001a0024001875d0002007401185e90b3604140d38c310dd603740f9881d088212c441a8557007600ba011c00b06ba2aec02e8b18803b0034005800906ba08c4106819a801f0034005802306ba283c006800b00020024011835d2aba0d242db80030c6a009400e80791cc60ee408883cf001e03cc07680290d523ea4297802f05b202fc0f9804c8053003408e4025801a0024086811c801f049c135814118860fe2006c0310013000c0008009001a040c007820b0ece1d940d881e100a20894015863711a607ea007c001001a040c001800b001e007c0198025009e001c31f8d9b0575009600780030066002c000800d1d6200a408180090eba049c01682db03d6009443c83b9184100ce46a800c801f0034081800f0c7e168400480010286002c1ae812700ad00ae00681030b420024000814300160d740708127007e4554098400f8002003400f800900a2002c0a180e100061d740938ab9008a00fc5a08131144202546118141280a20842c8800f112e1f24277885305b23682007c10311a604e2006c0090006002c000800d046a082c0f787670362050c0f3828105860b4c5ff8d46801b003c00680090de6000c005803d09c600a40278b9f006618fc01c802b10f2337c5108a1f07a2) (ReplayFast.packedGroup 3 0x5e08e801191ca004200ac00f000a02c4001401180020034004805311aa047c21c800f00061d7400381af02ee002c00c835702ba03b41fb8c6f02be0602003c0150022003400486df1aa200040a6800f000a002c003401580061d74006800902ee1b7c6a8802f01fa10e400b800f00fe002c0028eb100020e1443c8a21180a308c56f863f0b82005485f401980160014758800f001200343958165027221e43e48a2103122d4c6028e70802f000c3ae800d001205dc36f8d51005e003c00580050036000447280ed026a00da008c00d000a002400080530071003e00680050012000c3ae800b0002049c7f5802d029a)) (q (ReplayFast.packedGroup 1 0x5400580051d620034000812710f228846028c2300aa001c0018005014a002c7588015001a004400b80130d5221e451489331456240450f8bfb00dd) (ReplayFast.packedGroup 0 0x248133001e0034002800900163ac4000810311a6012a000c011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438535 : (runProg 6 (evenMask 217) (s2438535,get4 s2438535 0) p2438535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h27 h43 h44 h56 h58 h59 h61 h64 h91 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2438535 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z3806,Z951,Z951⟩,(R u27 Z1535 27),(R Z2273 u107 107)⟩,⟨⟨Z450,(R u128 Z3084 128),Z450,Z450⟩,⟨(R u70 Z1089 70),Z4046,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,Z2384⟩,⟨⟨(R u6 Z638 6),Z3339,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,Z4132,Z1274,Z1274⟩,Z1848,Z2554⟩,⟨⟨Z792,Z3591,Z792,Z792⟩,(R Z1424 u91 91),Z2005,(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2840 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3859,Z986,Z986⟩,Z1562,Z2309⟩,⟨⟨Z501,(R (R Z3184 u58 58) u64 64),Z501,Z501⟩,⟨(R u7 Z1126 7),Z4078,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1730,(R Z2430 u107 107)⟩,⟨⟨(R u70 Z676 70),Z3390,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1306,Z4151,Z1306,Z1306⟩,Z1890,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3644,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R u57 Z2070 57),Z2703⟩⟩,⟨⟨⟨Z368,(R u128 (R u120 Z2893 120) 128),Z368,Z368⟩,⟨Z1022,Z3881,Z1022,Z1022⟩,Z1599,Z2336⟩,⟨⟨Z564,Z3255,Z564,Z564⟩,⟨Z1164,Z4095,Z1164,Z1164⟩,Z1778,(R u128 Z2471 128)⟩,⟨⟨(R u71 Z717 71),Z3472,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1375,(R u6 Z1925 6),Z2625⟩,⟨⟨Z872,Z3715,Z872,Z872⟩,Z1487,(R (R Z2138 u44 44) u58 58),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u121 Z2938 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1054 u69 69),Z4027,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1649 1),Z2360⟩,⟨⟨(R Z602 u5 5),(R u128 (R u120 Z3308 120) 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1216,Z4114,Z1216,Z1216⟩,Z1827,(R u121 Z2519 121)⟩,⟨⟨Z755,Z3545,Z755,Z755⟩,Z1391,(R u7 Z1968 7),Z2650⟩,⟨⟨(R u27 Z900 27),Z3771,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1511,(R Z2166 u122 122),(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z3816,Z972,Z972⟩,(R u27 Z1540 27),Z2280⟩,⟨⟨Z457,(R u128 Z3095 128),Z457,Z457⟩,⟨(R u70 Z1097 70),Z4051,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1704,Z2392⟩,⟨⟨(R u6 Z647 6),Z3353,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1286,Z4137,Z1286,Z1286⟩,Z1852,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z802 1),Z3602,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1431,(R (R Z2034 u8 8) u56 56),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2845,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3863,Z993,Z993⟩,Z1570,Z2320⟩,⟨⟨Z527,(R (R Z3209 u122 122) u125 125),Z527,Z527⟩,⟨(R u71 Z1139 71),Z4082,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1741 u66 66),Z2435⟩,⟨⟨Z686,Z3417,Z686,Z686⟩,⟨(R Z1317 u122 122),Z4156,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z845,Z3656,Z845,Z845⟩,Z1468,(R u57 Z2083 57),Z2713⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u128 (R u120 Z2900 120) 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1031,Z3885,Z1031,Z1031⟩,(R Z1612 u64 64),Z2341⟩,⟨⟨Z569,(R u128 Z3291 128),Z569,Z569⟩,⟨(R (R Z1187 u8 8) u56 56),Z4100,(R (R Z1187 u8 8) u56 56),(R (R Z1187 u8 8) u56 56)⟩,(R (R Z1797 u67 67) u107 107),Z2488⟩,⟨⟨(R u71 Z726 71),Z3495,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1379 27),(R u70 Z1941 70),Z2637⟩,⟨⟨Z878,Z3739,Z878,Z878⟩,Z1492,(R (R Z2143 u44 44) u58 58),Z2753⟩⟩,⟨⟨⟨Z421,(R (R (R u121 Z2945 121) u122 122) u125 125),Z421,Z421⟩,⟨(R u6 Z1060 6),Z4032,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),Z2365⟩,⟨⟨Z612,Z3317,Z612,Z612⟩,⟨(R u57 Z1226 57),Z4118,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1832,(R u121 Z2528 121)⟩,⟨⟨Z766,Z3550,Z766,Z766⟩,Z1395,(R u7 Z1976 7),Z2657⟩,⟨⟨(R u27 Z907 27),Z3778,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1516,Z2260,Z2786⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z2830 u56 56),Z161,Z161⟩,⟨Z977,Z3824,Z977,Z977⟩,(R u27 Z1545 27),(R Z2299 u61 61)⟩,⟨⟨Z466,(R Z3102 u122 122),Z466,Z466⟩,⟨Z1105,Z4055,Z1105,Z1105⟩,(R Z1715 u2 2),(R Z2408 u43 43)⟩,⟨⟨(R u6 Z653 6),Z3376,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1294 u58 58),Z4141,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1874 u5 5),Z2571⟩,⟨⟨(R u1 Z811 1),Z3615,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1451 u61 61),(R u120 Z2043 120),Z2688⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2850,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3873,Z1000,Z1000⟩,(R Z1582 u91 91),(R Z2327 u125 125)⟩,⟨⟨(R Z550 u44 44),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1745 u66 66),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3434,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1321 u122 122),Z4161,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),Z2607⟩,⟨⟨Z854,Z3689,Z854,Z854⟩,(R Z1477 u125 125),(R u121 Z2100 121),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u128 (R u120 Z2905 120) 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1037,Z4018,Z1037,Z1037⟩,Z1618,Z2346⟩,⟨⟨Z577,(R u128 Z3297 128),Z577,Z577⟩,⟨Z1194,Z4105,Z1194,Z1194⟩,Z1806,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z732 71),Z3512,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1383 27),(R u70 Z1949 70),Z2641⟩,⟨⟨Z886,Z3754,Z886,Z886⟩,Z1497,Z2150,Z2761⟩⟩,⟨⟨⟨Z431,(R (R Z3050 u91 91) u107 107),Z431,Z431⟩,⟨(R u6 Z1069 6),Z4037,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1676 65),Z2372⟩,⟨⟨Z619,Z3321,Z619,Z619⟩,⟨(R u57 Z1235 57),(R (R Z4123 u43 43) u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1837,Z2537⟩,⟨⟨Z777,Z3568,Z777,Z777⟩,Z1415,(R u71 Z1991 71),Z2667⟩,⟨⟨Z925,Z3784,Z925,Z925⟩,Z1525,Z2264,(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u120 Z2836 120),Z187,Z187⟩,⟨Z981,Z3835,Z981,Z981⟩,Z1550,Z2303⟩,⟨⟨Z474,(R (R (R Z3180 u58 58) u61 61) u64 64),Z474,Z474⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1722,Z2416⟩,⟨⟨(R u70 Z668 70),Z3384,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1298,Z4146,Z1298,Z1298⟩,Z1883,Z2579⟩,⟨⟨(R u65 Z826 65),Z3632,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1455,(R u120 Z2051 120),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u120 Z2889 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3877,Z1004,Z1004⟩,Z1587,Z2331⟩,⟨⟨Z556,(R u128 Z3243 128),Z556,Z556⟩,⟨(R u71 Z1155 71),Z4091,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1768 u3 3) u43 43),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3445,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u27 Z1345 27) u59 59),(R u6 Z1920 6),(R Z2619 u59 59)⟩,⟨⟨Z863,Z3707,Z863,Z863⟩,Z1481,Z2122,Z2739⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u57 Z2928 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1045,(R (R Z4022 u43 43) u107 107),Z1045,Z1045⟩,Z1634,Z2356⟩,⟨⟨Z590,(R u128 Z3303 128),Z590,Z590⟩,⟨(R u120 Z1202 120),Z4110,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1823 u44 44),(R u57 Z2505 57)⟩,⟨⟨Z745,Z3521,Z745,Z745⟩,Z1387,Z1958,Z2645⟩,⟨⟨(R Z895 u66 66),Z3759,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1505,Z2158,(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z440,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z440,Z440⟩,⟨(R u6 Z1076 6),Z4041,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),Z2378⟩,⟨⟨(R Z628 u69 69),Z3331,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1260 121),(R (R Z4127 u43 43) u107 107),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1841,Z2547⟩,⟨⟨(R Z787 u72 72),Z3574,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1419,(R u71 Z2000 71),Z2676⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3791,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1530,Z2269,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z3810,Z952,Z952⟩,Z1537,(R Z2274 u107 107)⟩,⟨⟨Z451,(R u128 Z3085 128),Z451,Z451⟩,⟨(R u70 Z1091 70),Z4047,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,Z2385⟩,⟨⟨(R u6 Z641 6),Z3341,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1275,Z4133,Z1275,Z1275⟩,Z1849,Z2560⟩,⟨⟨(R u1 Z795 1),Z3593,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1426 u91 91),Z2011,Z2681⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2841 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3860,Z987,Z987⟩,Z1563,Z2311⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),(R u128 Z3198 128),(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1127 7),Z4079,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1731,(R Z2431 u107 107)⟩,⟨⟨(R u70 Z677 70),Z3412,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1307,Z4152,Z1307,Z1307⟩,Z1892,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3645,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,(R u57 Z2072 57),Z2704⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u128 (R u120 Z2894 120) 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3882,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1609 u64 64),Z2337⟩,⟨⟨Z566,Z3256,Z566,Z566⟩,⟨Z1168,Z4096,Z1168,Z1168⟩,Z1784,(R u128 Z2477 128)⟩,⟨⟨(R u71 Z720 71),Z3481,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1376 27),(R u70 Z1935 70),Z2626⟩,⟨⟨Z873,Z3733,Z873,Z873⟩,Z1488,(R (R Z2140 u44 44) u58 58),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u121 Z2942 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1055 u69 69),Z4029,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1650 1),Z2361⟩,⟨⟨Z607,(R u128 Z3309 128),Z607,Z607⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4115,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1828,(R u121 Z2522 121)⟩,⟨⟨Z758,Z3546,Z758,Z758⟩,Z1392,(R u7 Z1971 7),Z2651⟩,⟨⟨Z902,Z3773,Z902,Z902⟩,Z1512,(R Z2167 u122 122),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z3817,Z973,Z973⟩,(R u27 Z1541 27),Z2281⟩,⟨⟨Z459,(R u128 Z3096 128),Z459,Z459⟩,⟨(R u70 Z1100 70),Z4052,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,Z2396⟩,⟨⟨(R u6 Z648 6),Z3372,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1291 u58 58),Z4138,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3606,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1434,(R (R Z2035 u8 8) u56 56),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2846,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z997,Z3864,Z997,Z997⟩,Z1575,(R Z2323 u125 125)⟩,⟨⟨Z528,Z3211,Z528,Z528⟩,⟨(R u71 Z1142 71),Z4083,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1742 u66 66),Z2437⟩,⟨⟨(R u7 Z688 7),Z3418,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1318 u122 122),Z4157,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1902 u69 69),Z2594⟩,⟨⟨Z847,Z3661,Z847,Z847⟩,Z1471,(R Z2086 u43 43),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u128 (R u120 Z2902 120) 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z3886,Z1032,Z1032⟩,(R Z1613 u64 64),Z2342⟩,⟨⟨Z574,(R u128 (R u120 Z3292 120) 128),Z574,Z574⟩,⟨Z1190,Z4101,Z1190,Z1190⟩,(R (R Z1798 u67 67) u107 107),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z727 71),Z3498,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1380 27),(R u70 Z1944 70),Z2638⟩,⟨⟨Z880,Z3742,Z880,Z880⟩,Z1493,Z2145,Z2758⟩⟩,⟨⟨⟨Z424,(R u121 Z3026 121),Z424,Z424⟩,⟨(R u6 Z1063 6),Z4034,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2366⟩,⟨⟨Z613,Z3318,Z613,Z613⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4120,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1833,(R u121 Z2529 121)⟩,⟨⟨Z769,Z3563,Z769,Z769⟩,Z1412,(R u7 Z1977 7),Z2661⟩,⟨⟨(R u27 Z913 27),Z3780,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1517,Z2261,Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u120 Z2833 120),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z978,Z3825,Z978,Z978⟩,(R u27 Z1546 27),(R Z2300 u61 61)⟩,⟨⟨(R Z468 u66 66),Z3158,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1110,Z4056,Z1110,Z1110⟩,(R Z1716 u2 2),Z2410⟩,⟨⟨(R u70 Z661 70),Z3378,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1295 u58 58),Z4142,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1875 u5 5),Z2573⟩,⟨⟨Z814,Z3616,Z814,Z814⟩,(R Z1452 u61 61),(R u120 Z2045 120),Z2689⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2858,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z3874,Z1001,Z1001⟩,(R Z1583 u91 91),(R Z2328 u125 125)⟩,⟨⟨(R Z551 u44 44),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3437,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1327 27),Z4165,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u6 Z1912 6),(R Z2615 u59 59)⟩,⟨⟨Z856,Z3690,Z856,Z856⟩,(R Z1478 u125 125),(R u121 Z2107 121),Z2729⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u120 Z2908 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1039,Z4019,Z1039,Z1039⟩,(R u128 Z1620 128),Z2348⟩,⟨⟨Z578,(R u128 (R u120 Z3298 120) 128),Z578,Z578⟩,⟨(R u120 Z1196 120),Z4106,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1811,(R u57 Z2499 57)⟩,⟨⟨Z735,Z3515,Z735,Z735⟩,(R u27 Z1384 27),(R u70 Z1950 70),Z2642⟩,⟨⟨Z889,Z3756,Z889,Z889⟩,Z1499,Z2152,Z2762⟩⟩,⟨⟨⟨Z433,Z3052,Z433,Z433⟩,⟨(R u6 Z1071 6),(R (R Z4038 u43 43) u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z622,Z3323,Z622,Z622⟩,⟨(R u121 Z1249 121),(R (R Z4124 u43 43) u107 107),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1838,Z2541⟩,⟨⟨Z778,Z3569,Z778,Z778⟩,Z1416,(R u71 Z1993 71),(R Z2670 u56 56)⟩,⟨⟨Z928,Z3786,Z928,Z928⟩,Z1526,Z2265,(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u120 Z2837 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z982,Z3837,Z982,Z982⟩,(R u27 Z1552 27),Z2304⟩,⟨⟨(R u27 Z477 27),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1724,Z2422⟩,⟨⟨(R u70 Z670 70),Z3385,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1300,Z4147,Z1300,Z1300⟩,Z1884,Z2580⟩,⟨⟨(R u65 Z828 65),Z3633,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,(R u120 Z2054 120),Z2693⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 (R u120 Z2890 120) 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3878,Z1013,Z1013⟩,Z1589,Z2332⟩,⟨⟨Z557,(R u128 Z3244 128),Z557,Z557⟩,⟨(R u71 Z1156 71),(R (R Z4092 u43 43) u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1772 u3 3) u43 43),(R u128 Z2464 128)⟩,⟨⟨(R u7 Z704 7),Z3446,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R u27 Z1346 27) u59 59),(R u6 Z1921 6),(R Z2620 u59 59)⟩,⟨⟨(R Z866 u2 2),Z3708,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1482,Z2124,Z2742⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1048,Z4024,Z1048,Z1048⟩,Z1640,Z2357⟩,⟨⟨Z596,(R u128 (R u120 Z3304 120) 128),Z596,Z596⟩,⟨(R u120 Z1204 120),Z4111,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1824 u44 44),(R u57 Z2506 57)⟩,⟨⟨Z746,Z3522,Z746,Z746⟩,Z1388,(R u7 Z1962 7),Z2646⟩,⟨⟨(R Z896 u66 66),Z3760,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1508,Z2161,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R Z3076 u44 44) u58 58) u59 59),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1077 6),Z4042,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),Z2379⟩,⟨⟨(R Z631 u69 69),Z3333,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1261 121),(R (R Z4129 u43 43) u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1843,Z2548⟩,⟨⟨(R Z789 u72 72),Z3575,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1420,(R u71 Z2002 71),Z2677⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3800,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1531,(R Z2270 u107 107),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2819,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z957,Z3811,Z957,Z957⟩,Z1538,Z2276⟩,⟨⟨Z453,Z3086,Z453,Z453⟩,⟨(R u70 Z1093 70),Z4049,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1698,Z2386⟩,⟨⟨(R u6 Z642 6),Z3351,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1277,Z4134,Z1277,Z1277⟩,Z1850,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3596,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,Z2016,Z2682⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2843,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z3861,Z989,Z989⟩,Z1564,Z2315⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),(R u128 Z3199 128),(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1129 7),(R (R Z4080 u43 43) u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1733,(R Z2433 u107 107)⟩,⟨⟨(R u70 Z679 70),Z3413,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1309,Z4153,Z1309,Z1309⟩,Z1895,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3651,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,(R u57 Z2074 57),Z2706⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u128 (R u120 Z2896 120) 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z3883,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1610 u64 64),Z2339⟩,⟨⟨Z567,Z3257,Z567,Z567⟩,⟨Z1174,Z4097,Z1174,Z1174⟩,(R (R Z1794 u67 67) u107 107),(R u128 Z2480 128)⟩,⟨⟨(R u71 Z721 71),Z3488,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1377 27),(R u70 Z1938 70),Z2629⟩,⟨⟨Z875,Z3735,Z875,Z875⟩,Z1490,(R (R Z2141 u44 44) u58 58),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u121 Z2943 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1056 u69 69),Z4030,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2362⟩,⟨⟨Z609,(R u128 (R u120 Z3310 120) 128),Z609,Z609⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1829,(R u121 Z2523 121)⟩,⟨⟨(R Z760 u8 8),Z3547,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1393,(R u7 Z1973 7),Z2655⟩,⟨⟨(R u27 Z903 27),Z3775,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1513,(R Z2168 u122 122),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z3818,Z975,Z975⟩,Z1543,Z2283⟩,⟨⟨Z460,(R u128 Z3097 128),Z460,Z460⟩,⟨(R u70 Z1102 70),(R (R Z4053 u43 43) u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2398⟩,⟨⟨(R u6 Z650 6),Z3373,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1292 u58 58),Z4139,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1866,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z806 1),Z3613,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1449,Z2038,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2847,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3866,Z998,Z998⟩,Z1576,(R Z2325 u125 125)⟩,⟨⟨Z532,Z3231,Z532,Z532⟩,⟨(R u71 Z1144 71),Z4084,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1743 u66 66),Z2439⟩,⟨⟨(R u7 Z691 7),Z3425,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1319 u122 122),Z4159,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1904 u69 69),Z2595⟩,⟨⟨Z849,Z3663,Z849,Z849⟩,Z1475,(R u121 Z2096 121),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u128 (R u120 Z2903 120) 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,Z4015,Z1034,Z1034⟩,Z1614,Z2343⟩,⟨⟨Z575,(R u128 (R u120 Z3295 120) 128),Z575,Z575⟩,⟨Z1191,Z4102,Z1191,Z1191⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z729 71),Z3500,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1381 27),(R u70 Z1946 70),Z2639⟩,⟨⟨Z882,Z3746,Z882,Z882⟩,Z1494,Z2147,Z2759⟩⟩,⟨⟨⟨Z425,(R u121 Z3027 121),Z425,Z425⟩,⟨(R u6 Z1065 6),Z4035,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2367⟩,⟨⟨Z616,Z3319,Z616,Z616⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4121,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1834,(R u121 Z2531 121)⟩,⟨⟨Z771,Z3564,Z771,Z771⟩,Z1413,(R u7 Z1978 7),Z2662⟩,⟨⟨(R u27 Z916 27),Z3782,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1518,Z2262,Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u120 Z2834 120),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z979,Z3830,Z979,Z979⟩,(R u27 Z1547 27),(R Z2301 u61 61)⟩,⟨⟨(R Z469 u66 66),Z3178,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1113 7),Z4057,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1720,Z2411⟩,⟨⟨(R u70 Z664 70),Z3380,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1296,Z4144,Z1296,Z1296⟩,Z1880,Z2574⟩,⟨⟨(R u65 Z821 65),Z3619,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1453 u61 61),Z2048,(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 (R u120 Z2887 120) 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3875,Z1002,Z1002⟩,(R Z1585 u91 91),Z2329⟩,⟨⟨(R Z552 u44 44),(R (R Z3236 u59 59) u64 64),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1749,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3441,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1333 27),Z4166,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u6 Z1915 6),(R Z2616 u59 59)⟩,⟨⟨Z858,Z3696,Z858,Z858⟩,(R Z1479 u125 125),(R u121 Z2109 121),Z2736⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z4020,Z1041,Z1041⟩,(R u128 Z1622 128),Z2351⟩,⟨⟨Z579,(R u128 (R u120 Z3299 120) 128),Z579,Z579⟩,⟨(R u120 Z1198 120),Z4107,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1812,(R u57 Z2502 57)⟩,⟨⟨Z739,Z3517,Z739,Z739⟩,(R u27 Z1385 27),(R u70 Z1951 70),Z2643⟩,⟨⟨(R Z892 u66 66),Z3757,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1500,Z2154,Z2770⟩⟩,⟨⟨⟨Z434,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z434,Z434⟩,⟨(R u6 Z1073 6),Z4039,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1681 65),Z2376⟩,⟨⟨Z625,Z3327,Z625,Z625⟩,⟨(R u121 Z1251 121),(R (R Z4125 u43 43) u107 107),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1839,Z2544⟩,⟨⟨Z781,Z3570,Z781,Z781⟩,Z1417,(R u71 Z1997 71),(R u120 Z2674 120)⟩,⟨⟨Z931,Z3787,Z931,Z931⟩,Z1528,Z2267,(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u120 Z2838 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z983,Z3854,Z983,Z983⟩,(R u27 Z1553 27),Z2306⟩,⟨⟨(R u27 Z480 27),(R (R Z3182 u61 61) u64 64),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1122 7),Z4062,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,Z2424⟩,⟨⟨(R u70 Z673 70),Z3386,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1301,Z4148,Z1301,Z1301⟩,Z1886,Z2583⟩,⟨⟨(R u65 Z830 65),Z3635,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,(R Z2059 u72 72),Z2697⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u120 Z2891 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1017,Z3879,Z1017,Z1017⟩,Z1590,Z2334⟩,⟨⟨Z560,(R u128 Z3245 128),Z560,Z560⟩,⟨Z1158,Z4093,Z1158,Z1158⟩,Z1773,(R u128 Z2467 128)⟩,⟨⟨(R u7 Z706 7),Z3469,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R u27 Z1347 27) u59 59),(R u6 Z1923 6),Z2623⟩,⟨⟨(R Z868 u2 2),Z3710,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1485,Z2126,Z2745⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u121 Z2936 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z4025,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z599,(R u128 (R u120 Z3305 120) 128),Z599,Z599⟩,⟨(R u120 Z1207 120),Z4112,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R Z1825 u44 44),Z2511⟩,⟨⟨Z749,Z3524,Z749,Z749⟩,Z1389,(R u7 Z1965 7),Z2647⟩,⟨⟨(R Z897 u66 66),Z3762,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1509,(R Z2164 u122 122),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1079,Z4043,Z1079,Z1079⟩,Z1687,Z2381⟩,⟨⟨Z633,Z3335,Z633,Z633⟩,⟨(R Z1263 u91 91),(R (R Z4130 u43 43) u107 107),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1846,Z2551⟩,⟨⟨(R Z790 u72 72),Z3577,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1421,(R u71 Z2003 71),(R u120 Z2678 120)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3801,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1533,(R Z2271 u107 107),Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2820,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z964,Z3813,Z964,Z964⟩,(R u27 Z1539 27),Z2278⟩,⟨⟨Z454,Z3087,Z454,Z454⟩,⟨(R u70 Z1095 70),Z4050,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,Z2390⟩,⟨⟨(R u6 Z644 6),Z3352,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1281,Z4135,Z1281,Z1281⟩,Z1851,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z800 1),Z3598,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1430,Z2022,Z2683⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2844,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z992,Z3862,Z992,Z992⟩,Z1569,Z2317⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),(R u128 Z3200 128),(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,⟨(R u7 Z1130 7),Z4081,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,(R Z2434 u107 107)⟩,⟨⟨Z682,Z3415,Z682,Z682⟩,⟨Z1312,Z4155,Z1312,Z1312⟩,(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z840,Z3654,Z840,Z840⟩,Z1466,(R u57 Z2081 57),Z2707⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u128 (R u120 Z2899 120) 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1028 u5 5),Z3884,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1611 u64 64),Z2340⟩,⟨⟨Z568,(R Z3263 u125 125),Z568,Z568⟩,⟨(R (R Z1186 u8 8) u56 56),Z4099,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,(R (R Z1796 u67 67) u107 107),Z2483⟩,⟨⟨(R u71 Z723 71),Z3491,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1378 27),(R u70 Z1940 70),Z2630⟩,⟨⟨Z876,Z3737,Z876,Z876⟩,Z1491,(R Z2142 u58 58),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z417,(R u121 Z2944 121),Z417,Z417⟩,⟨Z1057,Z4031,Z1057,Z1057⟩,(R u1 Z1656 1),Z2363⟩,⟨⟨Z610,(R u128 Z3313 128),Z610,Z610⟩,⟨(R u57 Z1225 57),Z4117,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1830,(R u121 Z2525 121)⟩,⟨⟨(R Z761 u8 8),Z3548,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1394,(R u7 Z1974 7),Z2656⟩,⟨⟨Z905,Z3776,Z905,Z905⟩,Z1514,(R Z2169 u122 122),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2829 u56 56),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z976,Z3823,Z976,Z976⟩,Z1544,(R Z2297 u61 61)⟩,⟨⟨Z463,Z3098,Z463,Z463⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,(R Z2404 u43 43)⟩,⟨⟨(R u6 Z651 6),Z3375,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1293 u58 58),Z4140,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1869,Z2570⟩,⟨⟨(R u1 Z808 1),Z3614,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1450 u61 61),(R u120 Z2040 120),Z2687⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2849,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z999,Z3868,Z999,Z999⟩,(R Z1581 u91 91),(R Z2326 u125 125)⟩,⟨⟨Z538,(R (R (R Z3232 u59 59) u61 61) u64 64),Z538,Z538⟩,⟨(R u71 Z1146 71),Z4085,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1744 u66 66),Z2450⟩,⟨⟨(R u7 Z694 7),Z3427,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1320 u122 122),Z4160,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1905,Z2601⟩,⟨⟨Z850,Z3670,Z850,Z850⟩,(R Z1476 u125 125),(R u121 Z2098 121),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u120 Z2904 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,(R u128 Z1617 128),Z2345⟩,⟨⟨Z576,(R u128 Z3296 128),Z576,Z576⟩,⟨(R u120 Z1193 120),(R (R Z4103 u43 43) u107 107),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1803,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z730 71),Z3509,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1382 27),(R u70 Z1947 70),Z2640⟩,⟨⟨Z884,Z3749,Z884,Z884⟩,Z1496,Z2148,Z2760⟩⟩,⟨⟨⟨Z428,(R u121 Z3036 121),Z428,Z428⟩,⟨(R u6 Z1067 6),Z4036,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1675 65),Z2368⟩,⟨⟨Z618,Z3320,Z618,Z618⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4122,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1836,(R u121 Z2532 121)⟩,⟨⟨Z772,Z3566,Z772,Z772⟩,Z1414,(R u71 Z1988 71),Z2663⟩,⟨⟨(R Z921 u3 3),Z3783,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1519,Z2263,(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u120 Z2835 120),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z980,Z3833,Z980,Z980⟩,Z1549,(R Z2302 u61 61)⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1116 7),Z4058,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1721,Z2412⟩,⟨⟨(R u70 Z667 70),Z3382,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1297,Z4145,Z1297,Z1297⟩,Z1881,Z2577⟩,⟨⟨(R u65 Z824 65),Z3620,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1454 u61 61),(R u120 Z2049 120),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u120 Z2888 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1003,Z3876,Z1003,Z1003⟩,(R Z1586 u91 91),Z2330⟩,⟨⟨(R Z553 u44 44),(R (R Z3237 u59 59) u61 61),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1153 71),Z4090,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1752,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3443,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4167,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u6 Z1918 6),(R Z2618 u59 59)⟩,⟨⟨Z860,Z3703,Z860,Z860⟩,(R Z1480 u125 125),Z2117,Z2738⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z4021,Z1043,Z1043⟩,(R u128 Z1629 128),Z2355⟩,⟨⟨Z580,(R u128 (R u120 Z3301 120) 128),Z580,Z580⟩,⟨Z1200,Z4108,Z1200,Z1200⟩,(R Z1820 u44 44),(R u57 Z2503 57)⟩,⟨⟨Z742,Z3519,Z742,Z742⟩,Z1386,Z1952,Z2644⟩,⟨⟨(R Z894 u66 66),Z3758,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1502,Z2156,Z2771⟩⟩,⟨⟨⟨Z437,(R (R (R Z3074 u58 58) u59 59) u64 64),Z437,Z437⟩,⟨(R u6 Z1074 6),Z4040,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2377⟩,⟨⟨(R Z627 u69 69),Z3328,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1252 121),(R (R Z4126 u43 43) u107 107),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1840,Z2545⟩,⟨⟨(R Z786 u72 72),Z3572,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1418,(R u71 Z1999 71),Z2675⟩,⟨⟨Z937,Z3789,Z937,Z937⟩,Z1529,Z2268,(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u120 Z2839 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z985,Z3858,Z985,Z985⟩,Z1558,Z2307⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R (R Z3183 u58 58) u61 61),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1124 7),Z4077,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,(R Z2429 u107 107)⟩,⟨⟨(R u70 Z674 70),Z3388,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1303,Z4150,Z1303,Z1303⟩,Z1889,Z2586⟩,⟨⟨(R u65 Z832 65),Z3641,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,Z2064,Z2700⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u120 Z2892 120),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1019,Z3880,Z1019,Z1019⟩,Z1593,Z2335⟩,⟨⟨Z563,(R u128 Z3247 128),Z563,Z563⟩,⟨Z1163,Z4094,Z1163,Z1163⟩,Z1775,(R u128 Z2469 128)⟩,⟨⟨(R u71 Z714 71),Z3470,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R u27 Z1348 27) u59 59),(R u6 Z1924 6),Z2624⟩,⟨⟨(R Z870 u2 2),Z3713,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1486,Z2135,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u121 Z2937 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1053 u69 69),Z4026,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨(R Z601 u5 5),(R u128 (R u120 Z3307 120) 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1210 u72 72),(R (R Z4113 u43 43) u107 107),(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1826,(R u121 Z2516 121)⟩,⟨⟨Z752,Z3534,Z752,Z752⟩,Z1390,(R u7 Z1967 7),Z2649⟩,⟨⟨Z898,Z3763,Z898,Z898⟩,Z1510,Z2165,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u128 Z3083 128),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1086 70),Z4045,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2382⟩,⟨⟨(R u6 Z635 6),Z3337,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1269,(R (R Z4131 u43 43) u107 107),Z1269,Z1269⟩,Z1847,Z2553⟩,⟨⟨(R Z791 u72 72),Z3589,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1423 u91 91),(R u71 Z2004 71),(R u120 Z2679 120)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3803,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1534,(R Z2272 u107 107),Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438535 ok2438535)
