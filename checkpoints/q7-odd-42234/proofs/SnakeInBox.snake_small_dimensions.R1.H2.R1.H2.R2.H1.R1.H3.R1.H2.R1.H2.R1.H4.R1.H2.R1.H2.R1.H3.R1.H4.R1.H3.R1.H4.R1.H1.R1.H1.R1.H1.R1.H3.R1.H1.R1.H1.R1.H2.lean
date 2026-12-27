import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 1736788) (lf 1335443) (lf 1335443)) (lf 34638307680279) (lf 123709085573321) (lf 7449960495)) (node (node (lf 101715094462613) (lf 125357211287616) (lf 101715094462613) (lf 101715094462613)) (lf 68723839311925) (lf 14832853147) (lf 1711436585126035516)) (node (lf 1297089473536073758) (lf 141300197744801) (lf 53332287299617) (lf 3260711)) (node (lf 11879686315) (lf 128107132035269) (lf 7047258185) (lf 3178845))) (node (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (lf 104465886920854) (lf 1794263) (lf 1974385)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971885) (lf 139103053766861) (lf 210014103650366)) (node (lf 11208532131) (lf 1614019) (lf 9445746397716005126304) (lf 3424565)) (node (lf 4228243495) (lf 120410416439491) (lf 13355938164705535475786) (lf 3359079))) (node (node (node (lf 954862087250813074) (lf 126455917625396) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288719513) (lf 1761367) (lf 141303419347177)) (node (node (lf 12684894365) (lf 128657491050586) (lf 12684894365) (lf 12684894365)) (lf 4228341791) (lf 53332690034775) (lf 3285391)) (node (lf 100617059360931) (lf 1026937276964864197) (lf 130307497435301) (lf 3277119)) (node (lf 4362477615) (lf 15906611405) (lf 139104396091627) (lf 3482023))) (node (node (node (lf 118209782210711) (lf 105565599039546) (lf 118209782210711) (lf 118209782210711)) (lf 11584834534455804051482) (lf 53332287348809) (lf 8389566549)) (node (node (lf 10805829787) (lf 138554169589866) (lf 10805829787) (lf 10805829787)) (lf 1581121) (lf 123710025195679) (lf 3227927)) (node (lf 163831125229611) (lf 127008023109831) (lf 128108608413863) (lf 3293515)) (node (lf 11363716799950966136882) (lf 13893198023) (lf 9298240007368016167084) (lf 3473789)))) (node (node (node (node (lf 1245321) (lf 1867876) (lf 1245321) (lf 1245321)) (lf 11437260579666835947542) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 88520954912905) (lf 138551351017536) (lf 88520954912905) (lf 88520954912905)) (lf 106115557187741) (lf 14698504347) (lf 141304224522429)) (node (lf 106113677910169) (lf 141300197728417) (lf 12986944728738332016672) (lf 3457321)) (node (lf 11879686309) (lf 1044945627757707400) (lf 128108608659657) (lf 3408225))) (node (node (node (lf 1237139) (lf 128653061865496) (lf 1237139) (lf 1237139)) (lf 31339772813337) (lf 1794195) (lf 13577312605488510992464)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401697948) (lf 123709890928797) (lf 17249050817)) (node (lf 99517413499043) (lf 112713432342723) (lf 7181475939) (lf 3359031)) (node (lf 11879702699) (lf 981897982156300482) (lf 130307900137643) (lf 3506535))) (node (node (node (lf 47832447000599) (lf 102266795671606) (lf 47832447000599) (lf 47832447000599)) (lf 12953526453) (lf 1540282755513507910) (lf 132506789224625)) (node (node (lf 14832607389) (lf 126458870415456) (lf 14832607389) (lf 14832607389)) (lf 106115691405495) (lf 53332690001951) (lf 3482023)) (node (lf 100067236438178) (lf 56630687948871) (lf 129757741613220) (lf 3473729)) (node (lf 106114751783085) (lf 5436465223) (lf 130307900350669) (lf 3424627))) (node (node (node (lf 963870386419851410) (lf 119859250413626) (lf 963870386419851410) (lf 963870386419851410)) (lf 103916399583387) (lf 53332287332377) (lf 7852433461)) (node (lf 10671579287) (lf 35738221944865) (lf 122610245099679) (lf 3424537)) (node (lf 129204361732267) (lf 1035945575865442498) (lf 127558852591782) (lf 3424597)) (node (lf 1387172460931514421) (lf 16040714439) (lf 9298240007367613317292) (lf 3383707)))) (node (node (node (node (lf 1679533) (lf 2064508) (lf 1679533) (lf 1679533)) (lf 105015777091751) (lf 1080978823360118984) (lf 132507192058031)) (node (node (lf 6789122479188201341064) (lf 123158724870216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021045) (lf 68725987057755) (lf 140754468700348)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 123710025113761) (lf 3195179)) (node (lf 15906218149) (lf 58829979639883) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 99516339626131) (lf 102266661453876) (lf 99516339626131) (lf 99516339626131)) (lf 4362543157) (lf 186923151458389) (lf 13577312604388730732592)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 139103053717661) (lf 17248952545)) (node (lf 98967590576290) (lf 117111747322053) (lf 13134604257418583777378) (lf 3506487)) (node (lf 11745452199) (lf 13758980293) (lf 129758144315562) (lf 3441003))) (node (node (node (lf 1252047979033116695) (lf 117659958689846) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1531963) (lf 1540282755446259734) (lf 9445818464107209818288)) (node (node (lf 2214846487) (lf 126459138850916) (lf 2214846487) (lf 2214846487)) (lf 106115691372703) (lf 6376087639) (lf 3162383)) (node (lf 7046832167) (lf 113812943986883) (lf 61029808136231) (lf 3260743)) (node (lf 105564995961004) (lf 7449731147) (lf 139104396091621) (lf 3252619))) (node (node (node (lf 48932092846103) (lf 128655343566906) (lf 48932092846103) (lf 48932092846103)) (lf 104466222637210) (lf 52233044189259) (lf 2097336)) (node (lf 14966579351) (lf 11806208975238511067168) (lf 1008928926440472734) (lf 3162395)) (node (lf 102816082649251) (lf 1477229061658452038) (lf 62129454243941) (lf 3359063)) (node (lf 103366442524836) (lf 53331750412361) (lf 62129856929871) (lf 3506559)))) (node (node (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (lf 104465954168998) (lf 1761493) (lf 1080995317913796782)) (node (node (lf 828750302635262088) (lf 131954818023496) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115557138589) (lf 123709890977997) (lf 25636487262)) (node (lf 1008894837821505688) (lf 9445602264933327044768) (lf 141302345375905) (lf 3178801)) (node (lf 3288719399) (lf 129206509478091) (lf 1925227) (lf 3424613))) (node (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 11511056563710617616408) (lf 14832804037) (lf 141303419363561)) (node (node (lf 10537361557) (lf 138552827412566) (lf 10537361557) (lf 10537361557)) (lf 4362592303) (lf 9298167940976811278492) (lf 1157563658807279808)) (node (lf 3691372583) (lf 954875284611965122) (lf 1603345246266916965) (lf 3391803)) (node (lf 16040452263) (lf 14832771277) (lf 68727060930667) (lf 3375473))) (node (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 33539064422427) (lf 122060220711062) (lf 958515)) (node (node (lf 4228112411) (lf 128658296356966) (lf 4228112411) (lf 4228112411)) (lf 864796144299327646) (lf 6376054815) (lf 3293455)) (node (lf 162734700691494) (lf 127007486189767) (lf 13208364209916567142438) (lf 3424585)) (node (lf 3959857203) (lf 14027448523) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 10330573028833030774806) (lf 116561118134336) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1548349) (lf 1558297154224209946) (lf 2072701)) (node (lf 53330676293663) (lf 106115691389105) (lf 53332690051105) (lf 3178785)) (node (lf 837765199746654370) (lf 114912455614661) (lf 7584161895) (lf 3490135)) (node (lf 846777897163456660) (lf 1513262256791076936) (lf 7449960551) (lf 1490998))))) (node (node (node (node (node (lf 1597587) (lf 1753174) (lf 1597587) (lf 1597587)) (lf 30239992635415) (lf 132505178595529) (lf 7449927759)) (node (node (lf 88520954929289) (lf 126456722931776) (lf 88520954929289) (lf 88520954929289)) (lf 1423205656265465914) (lf 121510733373595) (lf 14020088509751603462204)) (node (lf 88521357631641) (lf 106115557171377) (lf 12986944728738600517712) (lf 3375401)) (node (lf 11611234469) (lf 128106595131529) (lf 7584161865) (lf 3318163))) (node (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 1761475) (lf 62129856946257)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 139103053766813) (lf 210014103650366)) (node (lf 11476967587) (lf 13624729795) (lf 1153045214564843680) (lf 3473717)) (node (lf 7449468967) (lf 129206509461699) (lf 13355938164705535475754) (lf 3408231))) (node (node (node (lf 954862087519248530) (lf 128654940913716) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953526455) (lf 52232775720983) (lf 132507057856721)) (node (node (lf 14832378013) (lf 131956025983066) (lf 14832378013) (lf 14832378013)) (lf 4228309039) (lf 53332690034767) (lf 3350935)) (node (lf 127005338427555) (lf 1630279) (lf 129757943210180) (lf 3375425)) (node (lf 7583703087) (lf 8707854109071898132676) (lf 132507057873101) (lf 3506545))) (node (node (node (lf 819742003801809042) (lf 109963645616186) (lf 819742003801809042) (lf 819742003801809042)) (lf 11584834533905444192282) (lf 53332287348761) (lf 8389566517)) (node (node (lf 10805829783) (lf 138554572243056) (lf 10805829783) (lf 10805829783)) (lf 35738356260913) (lf 123710025162959) (lf 3277079)) (node (lf 163834346455083) (lf 963883583378350274) (lf 131407143297191) (lf 3178833)) (node (lf 11363716799950966136882) (lf 14966972619) (lf 8855504637150434525356) (lf 3506557)))) (node (node (node (node (lf 1638537) (lf 1884262) (lf 1638537) (lf 1638537)) (lf 11437233557518980268054) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 101715631349909) (lf 116561655005256) (lf 101715631349909) (lf 101715631349909)) (lf 139101174472891) (lf 999920078253801626) (lf 139104127525053)) (node (lf 123705863954585) (lf 106115288670369) (lf 12986944727638820388896) (lf 3506473)) (node (lf 12685025453) (lf 1044949476249747592) (lf 16175145191) (lf 3440993))) (node (node (node (lf 1269907) (lf 131951596797976) (lf 1269907) (lf 1269907)) (lf 4362543159) (lf 981902380739608722) (lf 13577312605488510992432)) (node (node (lf 102815008776339) (lf 138552693194836) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808194401632412) (lf 139103322218701) (lf 141304224686305)) (node (lf 125905692565667) (lf 125907571876035) (lf 7181492323) (lf 3408183)) (node (lf 11879702695) (lf 1053955576194228418) (lf 130857723322570) (lf 3539303))) (node (node (node (lf 1252030385236410391) (lf 105565330604086) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 12416622745) (lf 1540282755513507862) (lf 9445818464107210014928)) (node (node (lf 8117414157133615939732) (lf 128657893703776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405487) (lf 6510338127) (lf 3514795)) (node (lf 126455515504802) (lf 1468220762757857351) (lf 1892455) (lf 3522881)) (node (lf 132503030849709) (lf 6376005711) (lf 130307900350637) (lf 3473779))) (node (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 48933972287513) (lf 17248886969)) (node (lf 12819095707) (lf 11806208975238779568176) (lf 1008928926708973774) (lf 3473689)) (node (lf 102815948431523) (lf 1646665) (lf 1071984270166769830) (lf 3473749)) (node (lf 103916265447589) (lf 16040845519) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 13691617436) (lf 98966247473176) (lf 13691617436) (lf 13691617436)) (lf 105015777091735) (lf 1080987069898670284) (lf 131407411994831)) (node (node (lf 720660063086346376) (lf 125357748158536) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021037) (lf 68725718605909) (lf 139104060407996)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 141302345490593) (lf 3260715)) (node (lf 15906349229) (lf 181425459019851) (lf 15638241481) (lf 3539297))) (node (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (lf 35737953542169) (lf 1531287651155116117) (lf 132507192107241)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244535) (lf 9298167940976811344076) (lf 17248952513)) (node (lf 125355869642914) (lf 125907840344261) (lf 1603340847951945826) (lf 3522871)) (node (lf 12819226795) (lf 14832738507) (lf 130857655943338) (lf 3457387))) (node (node (node (lf 87421443301523) (lf 119858981978166) (lf 87421443301523) (lf 87421443301523)) (lf 34638710399019) (lf 14967038151) (lf 9445818464106941382832)) (node (node (lf 4228128799) (lf 128658162139236) (lf 4228128799) (lf 4228128799)) (lf 105015911309487) (lf 6376087631) (lf 3211535)) (node (lf 162731479400486) (lf 118210990497987) (lf 13208364209916567371846) (lf 3342663)) (node (lf 131953275027628) (lf 6375989319) (lf 132507057823949) (lf 3449251))) (node (node (node (lf 1261038684137005078) (lf 131953878499386) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 855787295844155546) (lf 1558297154291458122) (lf 1900728)) (node (lf 14966841503) (lf 11806208974138999439392) (lf 1004422578034032798) (lf 3195163)) (node (lf 129204361715875) (lf 1477237858288345158) (lf 57731273498697) (lf 3408215)) (node (lf 103366442524820) (lf 62127843434569) (lf 7584211047) (lf 3539327)))) (node (node (node (node (lf 1695903) (lf 109961363914776) (lf 1695903) (lf 1695903)) (lf 104465954168982) (lf 1794261) (lf 1080995317913600174)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 139101174472885) (lf 139103322218715) (lf 25636487230)) (node (lf 1008911880453079196) (lf 9445602263833815416992) (lf 1153045214564942032) (lf 3260721)) (node (lf 4228259887) (lf 120410282221763) (lf 61030211084387) (lf 3457381))) (node (node (node (lf 117110136348821) (lf 119858847760436) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 14832803989) (lf 132507192074449)) (node (node (lf 12684861595) (lf 123159932829786) (lf 12684861595) (lf 12684861595)) (lf 4362592287) (lf 9298154428528259072156) (lf 3187075)) (node (lf 6912598055) (lf 1026932878649893058) (lf 130307766132933) (lf 3440955)) (node (lf 16040583343) (lf 15906513101) (lf 68726792478821) (lf 3408241))) (node (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 34638576050203) (lf 53332287348821) (lf 811059)) (node (node (lf 4228112407) (lf 131956831289446) (lf 4228112407) (lf 4228112407)) (lf 864796144299262110) (lf 105784551419033653416149022) (lf 3326223)) (node (lf 1333122668064800806) (lf 127008023060679) (lf 13208364209366475784230) (lf 3457353)) (node (lf 3959873587) (lf 14027448519) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 1261056277933719577) (lf 117660629778496) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 35738222026805) (lf 14967087323) (lf 1711436585663037532)) (node (lf 53330676293657) (lf 106115691389089) (lf 53332690018337) (lf 3277089)) (node (lf 1053937981860438178) (lf 128106595147973) (lf 7047274569) (lf 3539287)) (node (lf 1499191) (lf 1513271053890756686) (lf 61030076833871) (lf 1523770))))) (node (node (node (node (node (lf 1597603) (lf 1785946) (lf 1597603) (lf 1597603)) (lf 34638307581975) (lf 132506252353743) (lf 7449927727)) (node (node (lf 101715631349911) (lf 128655746220096) (lf 101715631349911) (lf 101715631349911)) (lf 106115557187765) (lf 14967070923) (lf 141304224653533)) (node (lf 106113677910173) (lf 106115557171361) (lf 12986944728738600517664) (lf 3408169)) (node (lf 12684992683) (lf 1044949476249747652) (lf 132506789404901) (lf 3342687))) (node (node (node (lf 1220755) (lf 125354526933016) (lf 1220755) (lf 1220755)) (lf 35737953558581) (lf 1761427) (lf 62129856946225)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 7084401006900703232156) (lf 123709890928845) (lf 17249050865)) (node (lf 11476983971) (lf 1630403) (lf 1153045214430625952) (lf 3506485)) (node (lf 7449600047) (lf 129207314800843) (lf 131407546245323) (lf 3424615))) (node (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (lf 12416639129) (lf 48934106488855) (lf 132507057660081)) (node (node (lf 12684861589) (lf 138553095848026) (lf 12684861589) (lf 12684861589)) (lf 4228309023) (lf 6510338139) (lf 3416479)) (node (lf 127005875298467) (lf 47834058006599) (lf 129757943210148) (lf 3408193)) (node (lf 7583834161) (lf 1695823) (lf 132507057873069) (lf 3359091))) (node (node (node (lf 963857191877664914) (lf 116560715481146) (lf 963857191877664914) (lf 963857191877664914)) (lf 105016045559979) (lf 48934106505241) (lf 7852564565)) (node (lf 12819112095) (lf 35738356260897) (lf 123710025162911) (lf 3375385)) (node (lf 96218878664867) (lf 1035941177416278210) (lf 130857454854342) (lf 3375445)) (node (lf 1387172460663054386) (lf 16040714443) (lf 9298240007368015970476) (lf 3539325)))) (node (node (node (node (lf 1417373) (lf 1917034) (lf 1417373) (lf 1417373)) (lf 11437260579666835849238) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 101715094446217) (lf 117661166649416) (lf 101715094446217) (lf 101715094446217)) (lf 103916399665325) (lf 1810525) (lf 140754468831452)) (node (lf 123708011454623) (lf 141300197695649) (lf 123710025212065) (lf 3522857)) (node (lf 15906250925) (lf 1044949476249731208) (lf 15638257865) (lf 3473761))) (node (node (node (lf 99516071190675) (lf 138548666662936) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558553) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 120409073901723) (lf 119861129461846) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 139103322218653) (lf 141304224686273)) (node (lf 125906229436579) (lf 125907840311491) (lf 1876069) (lf 3424567)) (node (lf 12819243183) (lf 1053962173263995074) (lf 130857723322538) (lf 3359083))) (node (node (node (lf 1252047977422454807) (lf 109963377180726) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 12953526425) (lf 1540279456911376406) (lf 9445818464107210014896)) (node (node (lf 1302559) (lf 131956428636256) (lf 1302559) (lf 1302559)) (lf 106115691405471) (lf 6510338079) (lf 3547567)) (node (lf 126456052375714) (lf 1468229558850879559) (lf 61029942616103) (lf 3547567)) (node (lf 132504104607919) (lf 7449747535) (lf 139104127639757) (lf 3506547))) (node (node (node (lf 31338296188951) (lf 125356808634426) (lf 31338296188951) (lf 31338296188951)) (lf 855787295844155546) (lf 53332287234073) (lf 2097384)) (node (lf 14966579355) (lf 11806208975238779568160) (lf 1008928926708973726) (lf 3490073)) (node (lf 129204227498147) (lf 48933703852103) (lf 130857387475110) (lf 3490133)) (node (lf 101716973625493) (lf 8781650092566125297862) (lf 62129856929895) (lf 3441023)))) (node (node (node (node (lf 647215) (lf 100065759117336) (lf 647215) (lf 647215)) (lf 101717107859607) (lf 1080987069898670280) (lf 131407411994799)) (node (node (lf 828746454143238280) (lf 126457259802696) (lf 828746454143238280) (lf 828746454143238280)) (lf 139100906021021) (lf 68725987057749) (lf 1153060608667254972)) (node (lf 123708011454617) (lf 9445602264933595545760) (lf 141302345474257) (lf 3309867)) (node (lf 8707709976289488486564) (lf 181426532761675) (lf 16175145161) (lf 3375461))) (node (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (lf 3825639449) (lf 186924762071125) (lf 141303419363565)) (node (node (lf 981886983818403986) (lf 128657222615126) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362592315) (lf 8265136760400524181660) (lf 17248821441)) (node (lf 125356406571173) (lf 125908377215173) (lf 1603345245998456930) (lf 3178809)) (node (lf 16040452267) (lf 15906480331) (lf 1941613) (lf 3285391))) (node (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (lf 34638710399003) (lf 14967038103) (lf 9445818463007429755056)) (node (node (lf 6375612447) (lf 131956697071716) (lf 6375612447) (lf 6375612447)) (lf 105015911309471) (lf 6376087583) (lf 3244303)) (node (lf 1333122668064800806) (lf 127007083520195) (lf 13208364209916567371814) (lf 3375433)) (node (lf 131954281685164) (lf 7449731143) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 10330573028833030774806) (lf 138550948364346) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 103366643761306) (lf 1558297154291458074) (lf 17181769912)) (node (lf 8191210140627843104918) (lf 106115691421857) (lf 1843297) (lf 3244315)) (node (lf 129205167055019) (lf 12101532535098593321030) (lf 7047274597) (lf 3424599)) (node (lf 101167217803412) (lf 62128917192783) (lf 7584211023) (lf 1245208)))) (node (node (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (lf 101167352037526) (lf 1745091) (lf 1080995317645164718)) (node (node (lf 155035032076315) (lf 117661971955796) (lf 155035032076315) (lf 155035032076315)) (lf 139101174472877) (lf 123709890977949) (lf 25636356158)) (node (lf 1008911880453079192) (lf 13356277955) (lf 1013431976714698912) (lf 3375413)) (node (lf 7449485359) (lf 129206375243971) (lf 61030211084363) (lf 3506533))) (node (node (node (lf 810733705035423890) (lf 123157382692916) (lf 810733705035423890) (lf 810733705035423890)) (lf 101717107974297) (lf 14295802005) (lf 132507192074417)) (node (node (lf 14832345243) (lf 125358956118106) (lf 14832345243) (lf 14832345243)) (lf 4228341815) (lf 9298167940976408625308) (lf 3219847)) (node (lf 6912663591) (lf 1026937276696404162) (lf 130307766132901) (lf 3522875)) (node (lf 8781505959783715651750) (lf 14832738501) (lf 68727060930661) (lf 3441009))) (node (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 32439015923739) (lf 48934106603593) (lf 203417436569650)) (node (node (lf 6375596055) (lf 138553901154406) (lf 6375596055) (lf 6375596055)) (lf 864796144030826654) (lf 123710025195735) (lf 3162391)) (node (lf 162734700691504) (lf 127007486173379) (lf 131407277777095) (lf 3490121)) (node (lf 1482805) (lf 14966989007) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 88520954929301) (lf 119859653066816) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311931) (lf 122610379350171) (lf 1711436585663037500)) (node (lf 1297071879269629976) (lf 141300197744825) (lf 53332555800609) (lf 3211559)) (node (lf 1053944579064430763) (lf 110514274869385) (lf 62129454227529) (lf 3359067)) (node (lf 34638441930775) (lf 114912858317001) (lf 61030076833839) (lf 1572928))))) (node (node (node (node (node (lf 13020446866) (lf 1835104) (lf 13020446866) (lf 13020446866)) (lf 11437260579666835947558) (lf 123709085556937) (lf 110620845065368920025317422)) (node (node (lf 101715094462601) (lf 131954281152576) (lf 101715094462601) (lf 101715094462601)) (lf 106115557187757) (lf 14967070875) (lf 141304224653501)) (node (lf 123705863954589) (lf 141300197728441) (lf 12986944728738600452128) (lf 3424553)) (node (lf 15906218155) (lf 936859236700815496) (lf 15638257893) (lf 3375457))) (node (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 3825655861) (lf 1794243) (lf 62129856913457)) (node (node (lf 102814874558611) (lf 128657088397396) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808194401697964) (lf 139103322218709) (lf 17249050849)) (node (lf 93469629776035) (lf 1663171) (lf 6913040483) (lf 3522869)) (node (lf 91277957943850287122169894) (lf 129207314768067) (lf 131407546245291) (lf 3457383))) (node (node (node (lf 47830836387863) (lf 138550545711156) (lf 47830836387863) (lf 47830836387863)) (lf 106115288703129) (lf 52232641372183) (lf 141303419314385)) (node (node (lf 14832345237) (lf 125359358771296) (lf 14832345237) (lf 14832345237)) (lf 96111964126363120197550110) (lf 6510338135) (lf 3449251)) (node (lf 127005875364007) (lf 56630687899719) (lf 127558718357668) (lf 3440961)) (node (lf 1369155863667154990) (lf 5436465227) (lf 139104127639781) (lf 3391859))) (node (node (node (lf 963870386017198226) (lf 117660227125306) (lf 963870386017198226) (lf 963870386017198226)) (lf 105016045559963) (lf 53332287332425) (lf 7852564533)) (node (lf 14966595743) (lf 35738356162593) (lf 122610245099727) (lf 3408153)) (node (lf 102816082665643) (lf 1035945575462789314) (lf 130857454854310) (lf 3391829)) (node (lf 1387172460931489842) (lf 14966972615) (lf 9298226494919463764140) (lf 3359103)))) (node (node (node (node (lf 1679517) (lf 1966192) (lf 1679517) (lf 1679517)) (lf 11437260579116744491030) (lf 1008921229322191048) (lf 132507192058063)) (node (node (lf 101715631349897) (lf 119860189937736) (lf 101715631349897) (lf 101715631349897)) (lf 103916399665309) (lf 53332555817045) (lf 140754468831420)) (node (lf 106113677893785) (lf 141300197630113) (lf 141302345490641) (lf 3162411)) (node (lf 12684992677) (lf 1663051) (lf 16175145189) (lf 3490145))) (node (node (node (lf 117108257235091) (lf 100067638165556) (lf 117108257235091) (lf 117108257235091)) (lf 3825655833) (lf 1531287651155116117) (lf 13577312605488242360368)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808193998979228) (lf 139103053717709) (lf 141304224555201)) (node (lf 125906229502117) (lf 125908377182403) (lf 13134604257418583777378) (lf 3473719)) (node (lf 16040468655) (lf 14027432139) (lf 1071986469458493610) (lf 3391851))) (node (node (node (lf 1252047979033067543) (lf 116560447045686) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 864792845495992472) (lf 12617996333166656798742) (lf 8892402629997261095088)) (node (node (lf 2214846491) (lf 138553498501216) (lf 2214846491) (lf 2214846491)) (lf 106115691372719) (lf 52232909938767) (lf 3383707)) (node (lf 126456052433063) (lf 1468229559387799623) (lf 56631493189671) (lf 3227975)) (node (lf 132504104607917) (lf 5302214727) (lf 139104127639725) (lf 3539315))) (node (node (node (lf 48930482233367) (lf 126456320278586) (lf 48930482233367) (lf 48930482233367)) (lf 104466222637226) (lf 1794139) (lf 17181769912)) (node (lf 12819095703) (lf 11806208975238779502624) (lf 1008928926708908190) (lf 3522841)) (node (lf 129205167038635) (lf 12101532535098593321030) (lf 1908841) (lf 3539285)) (node (lf 103915996881045) (lf 1712209) (lf 7584211051) (lf 3473791)))) (node (node (node (node (lf 148439304618014) (lf 102264782405656) (lf 148439304618014) (lf 148439304618014)) (lf 105015642742935) (lf 1080987069898653896) (lf 1080995317913796814)) (node (node (lf 828750302635278472) (lf 128656283091016) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115557138605) (lf 1567305453124927572) (lf 7449862207)) (node (lf 864779649745649816) (lf 9445602264933595480224) (lf 141302345474209) (lf 3457327)) (node (lf 1433647) (lf 120410416455883) (lf 1080992019110461640) (lf 3391845))) (node (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 4362543129) (lf 186924762103893) (lf 132507192107217)) (node (node (lf 10805813403) (lf 131955757547606) (lf 10805813403) (lf 10805813403)) (lf 4362592311) (lf 9298167940976811344028) (lf 141303419248833)) (node (lf 1368103) (lf 125908377247941) (lf 1603345246266892386) (lf 3359035)) (node (lf 12819226791) (lf 14027432133) (lf 62129722712165) (lf 3309935))) (node (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 33539064487979) (lf 14430036119) (lf 958563)) (node (node (lf 2080595991) (lf 138553766936676) (lf 2080595991) (lf 2080595991)) (lf 864796144299327662) (lf 6376054863) (lf 3260687)) (node (lf 162734700625958) (lf 118211393167559) (lf 13208337187768711561254) (lf 3408201)) (node (lf 3691421747) (lf 7449862223) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 1261056277933662230) (lf 109964048269376) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 104466155389082) (lf 1558296054712582170) (lf 17181769912)) (node (lf 1318945) (lf 141300197744829) (lf 53332690051153) (lf 3277083)) (node (lf 129205167022243) (lf 1477237858288402505) (lf 62129454243913) (lf 3473751)) (node (lf 103366241058964) (lf 62128917192777) (lf 7584210991) (lf 1474612)))) (node (node (node (node (lf 13825851550) (lf 117657945423896) (lf 13825851550) (lf 13825851550)) (lf 855785096552431766) (lf 1745043) (lf 1076488969238724782)) (node (node (lf 155037179559963) (lf 119860995244116) (lf 155037179559963) (lf 155037179559963)) (lf 139101174472861) (lf 139103053766869) (lf 210014103650366)) (node (lf 1008911880453062808) (lf 13624713411) (lf 1153045214564941984) (lf 3391797)) (node (lf 3154468903) (lf 129207314784459) (lf 61030076801099) (lf 3539301))) (node (node (node (lf 954848893111279762) (lf 125356405981236) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416639157) (lf 120960574849172) (lf 141303419363537)) (node (node (lf 10805813397) (lf 126458467762266) (lf 10805813397) (lf 10805813397)) (lf 4228341807) (lf 1826911) (lf 3252619)) (node (lf 1324114369164197927) (lf 1026937276964839618) (lf 128108474179749) (lf 3178813)) (node (lf 1450033) (lf 15906480325) (lf 132507057873125) (lf 3457393))) (node (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 11584834534455804051498) (lf 48934106603545) (lf 8389566565)) (node (node (lf 6375858207) (lf 131957099724906) (lf 6375858207) (lf 6375858207)) (lf 860289795624386718) (lf 123710025195727) (lf 3211543)) (node (lf 1400875) (lf 127008023044291) (lf 131407277777063) (lf 3195211)) (node (lf 1387141674337476658) (lf 16040730831) (lf 9298240007368016167116) (lf 3441021))) (node (node (node (lf 84122774184073) (lf 123158187999296) (lf 84122774184073) (lf 84122774184073)) (lf 68723570860085) (lf 14832853195) (lf 1711436585662906428)) (node (lf 1297089471455674392) (lf 106115691323553) (lf 53332555735073) (lf 3227943)) (node (lf 1053944578930204834) (lf 128106595147913) (lf 7584161893) (lf 3391835)) (node (lf 31339772698647) (lf 123709085573325) (lf 7449960527) (lf 1638472))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fc36a87d10dfd0056101856f02c604dc03680d7008a200c09c87f900a225ac36f86e10dc61fdc35e86bf0d821bcc36a8701013a07644b0871d0d9e1cdc00a80170342097c13f827b10221ff44b6c6a907f7090c33740158ff204dc2b78015078a04fc4bc85790ffa203c07d83f192c6201a09cc1370ade01bc07b8205027a04e440589590ffe160c40785690ace0d0c1b085eb0c22007c34d87e70d9e1d541b883f1002e1b4435d876307f603ec3fe854d8d6619b212ec66903c9080e0b1813700da03dc06b8045040601243fc825d02ba1c0c38286cf0d8a1f9c38f83f30ff602744bd86f304420f1435e82b10da6005c0d1869a83bf077c32c81e887e725ac3fb81d903be079413c827b04fe199c3fe88111012090c4bc86a90cde007418d858f0d1e17740e9425d826e1fe42a6819912d61fdc12e80170da61af4379809d03b20fcc4b6825f12fb1b3c39b425d878a25ec12e87fa92f71bf4110425d878a25e43fe82e905ce25ac3fb81d912da1fa412e49798486087c4bbc2d1059e007a37ec2d505a6007a101c163026e01b406b804504061fe402886df0dc21af435f86f30daa02744b587f712c21c7c36287050dfa05724b0c1d903ca077c331827b12a720443fe874f8d521c3e12186708dfb04dc4b587f703b2066400b83f312da1b3c12e854d85620b9c10f82430ff90fce0df80f704f20ba413f87fd1022090c354831a84bb06fc07b87370fce097c13c82e90ffa090c12e831a869f106440042039006058c09b806f00da035c1018205027a04e440583f312b21ffc401880b0a9a005c36886d30daa1aec35e86bf0df21bcc3a7809d069e0dcc3aa87570d9e1b1439b87e70ece097c174870e8a9b06fc07b895b0eaa1d5c36786c50e6e1f9c38f854d04be077c3fd87f712d21ff412e828504920c6a2a6c1bf01ee09e417487fd04ba0c6c12487f703ca199c40484cf8b0e19b212ec6b3101e17d434d425b86e60966365875c833f171c3474163826e01b406b8045033e254c12d825d04b2058c267813d0ff21bf42a6896b0fee077c38e895d8d9e1f9c34d46fd8ff2035c4a9825904ba01b40228960899f058c06b819f12a6096412e825b026e01bc0368045101625743fc813f0dfa1bfc38086bd0d7e1b0437986d50dc6027c00b8051099e25842b7896b0fee077c38e86cf0ee225524bac7fd01f6201a4b9c6a312df1dd43e987ec92c3057438286c50e3e25824aec80b026e01bc03680f70092200c1f9856f12b21ffc2c1880f0ace15a42f5861106861a6c307801f0fce1b3c38e875503be0dc43fb83f1002e1b4435d876307f603ec3fe871b84921c46359866e87e30fbc1f888070d621bde272852287e7200c405815d0e161b2c3ae89590ffe256c1b98017069e1b541a4c7d10e9d058e06b819f12a6096412e806b001204dc037806d008a054437b809f07e61fe438d880312ba25b436787710f8a0d2400b86d30d7a1c440b1852b0cba25ac3fb81df0cd2199c331871f1002202440886c50eae25bc3ff8971868e0dca4b7c3350b260e2433683430d4e112426088068693133c1a4844892db1c744b0c1df12d61fda4aec7f9033e04dc405813f0dfe1afc36a8017099e25ac3fb81df0e3a1c7c36786c50ee21d5c4ae858d12ab11241a185688e371fe409b804512d61fdc0ef87250d961db420c88010e2719a421a43f381ae067c4a9825d04b21bdc04f8151026e01bc024813d1006202c4a9825b12b21ffc1f980170da21b5435d86bf0df21d3c1a783730eaa1d5c36786c50fce1d9c4b4870f82021a7427c8419098710c440043f392b61d5436787e707e625a40b1870f0d761be408084c30d390fce4b483f30e361b0437d810107e2130c1bb87550be31b3c3f3869c87e7071c1f985f08def05440cf8137008a1bc437986f70d761af436086d30dbe1bf4389801702c625543fb89610ff225ae11f821c92c31c6437c8151026e01bc024813d1006202c4ac87ff12c225a607d81c5100e259e40789658b16258e358866c92c304040e383f50be30ddc3aa86cf0fce071c2f888f692bf0a6c3474955826e01bc03681df0e3a1c7c36786c50f421d5c4aa8049027a200c405895912bb1ffc4adc37307920dda4acc35b0b1a15a24abc35b0b1a23aa4aac051027e0d2429585fb0aa5254e04e81610dee1ed4389495183b209fc0f0494f8fd21e824a6c3bd0025252e33285349293149c29849478072092c34481f2928b025404c80e30235250e14b8012924b0ecc49249118fce1b3c48849418a8e15141df85d5002524fe2a38545077e0ce249ec3e9126924ee0bb85b2927314a42db85a2926f1f643d6c7e90f5924d60dd801e91e7198c47943a7874e05dc0034933876a24c60c38012925f04dc093492d8bda2322495c1550f4224a63f48702924f09140324925876a1a32491c72f0f4f1f043d34921823e03d248fc6c90f3524760248208923704f410349198ee2245e3678764922b04c42a449138ade19b2488c71d03c5243e214890d884e001a485c4a10025242614a88fa920f0a541498012920b16b42d9819312070ed400949018bda155247fc7e90e5123f63d0855291f7173c2e6801291f30a1413848f7857a1a6a47ac5bd11e70a0433e48f18da6005a477c6c70fbd23b618f85aa91d70e2c1c483b7082523a621188e7884a001a472c0b90025) (q (ReplayFast.packedGroup 6 0x1d1c37286cf0fce04044ab49ed802e027c36989eb8fae1bca4abc6eb0d921c2433681a78ade04f40ae880b038a162c407410185e2066434e869b07ae005c36986bd0de6027c26286a7100d0056022806d002a040402481a712ad27a6145827092af1ff43fc89cd100e255c15884c70d3a1f9c3678703048626ec0ac49e78be21c724abc9570ff927363fe87f90d2b090c35a867087ab11241ea869887e70a6c11d8314834f040402487f9002a01b402281a705ce0b941f94497852209c21f9c2b113b21fdc0ef871f0d8a1c140a941a781f6201c170810100921fe400a806d01ee125c0d383f30d2a204433189df0fed1a564ef87f70cce19a44048801094e19b428f85250b26163c1ee84110dfa003c00885db054a1a521f9c6a71022197c33188090fee08fc33985871382202a0d3c49701f6201c08080490ff2005403680d701360fcc40881a713be1fdc4e689e58502077a4e6c71f0d8a27324e7c56f02b1069e40386b1101e1c5c0d387f68e2f0a040ef871d0e3e273c39041a78d62203c04d823f13ca09e413e82e90ff6027437e82750de60f140af86bd0da6005c2fb869b034e1fbc3e0871693cb1ac440786730ade05640e2870905d61b243a449e38eca1d9c3b489cf8d9e1b1436387e70e8a1f7c34d82eb0c4a19f21f9c6a7139e27843fb81e503be076413c83f30ff5278635389df847e19c224bc0fb100e040402487f901ee011424b89d90fee199c33186691012204440086a7094e19b428f85250b26163c1ee841113bb176c3464781866e004a24bc101008a026c036806f002a01243fc80fb100e035c4ec87f713ba204414081df0e3a1c7c39087250d9e1b1436386cb0fce1d143ef876d0d361a74175867f09ae13440ce8435002e125c36887d50f01277602289d90fee273c0ef827904f6276e13887fa939f273c38f49d9847e086a4ebc27d0cfd275633187f693a31c8c0ac89918d921c22313c65d0e3a1fa43e241018136011431382b1020225a43fe89d10ff60af43fc8243133e1fdc331899093a323e43fb86670cc619a4404881110021aa414589cb8d221a3c25784b1136f177400941018c4e0ac4401804512d21ff408089578ff2090c10d41018ffa0ac400a806d01ae026c0358201136e202c15e82c30ff6027447c86f10de61fdc35d86bd03ca1be438c86d30e3e040400b86c509ea0f14382800902a605640e386210b06255c3ff49c78d661a642fa880e936f1ff4158809b057a0b0c3fd809d0de21bcc35d86bd0df21b4c08080170c06132c47c87f71357079438e86cf0fce1a624b4c0d7056a0adc04e80510de61f5c36f46c18fba1f6a313c803002a01b406b804513561964360880b0c4e081c3fc80510dbe1af4379809d12d21ff412189cb0fee199c4db49b38b0e15924b4c96902a6272c38287f70d8a1c7c4b046278e521cb436786c70e061fb40a98159037e25a42b787fd0d3626cc2f586270fee203c33386630d66193440485d11021271635a866c8ea3204433088008d8326ac32c8657002a01b406b80450a9625d43fc80510dbe1b8437186bd0d7e1b0437986d50ea2027404f89d1100e03ec26287fd0486271c4e287f70c06258435189d38e021c724e8c9c10fee2584331871f1022273e36286a7139b1c144e149c5802e181435187ed0d8e1e942aa855b0ade0d2c3378577136125d610387290d9e1c0c4ba81589357200c00a806f00da035c02289ab0ff2014436e86df0d761af437c87190de6027404f89c51016273408084c513961fdc0ec81e50e3a1c7c36786c50fce1c14351815302b2189c0ce81c6939b272c3fb81d903ca1c7c362870512d2054a4e5c96b1393051447449c58a96271440380fb098a1ff44e387f703b2079438e871f0d9e1b143f387050d46054c2f98605038d271e121896b133e06dc0a5812103e20bdc33849c593821fdc0ec81e50e3a1c7c36786c50fce1c144dc89c3922605624e0c23f0ce619c42b789b9137f056449487e6937b07640f249b98d621a6c4d6c5f3101d26ae4d387f7135a202c4d982070cb626ac3fe8249137226ee2b786729373056438286c50f2e14d44dbc809136b161c33949ab92d226ac0a949b38e521cb436786c70e061fb40a9815912d215bc3fe869b0492189c33789b18d66203a4d7c2490cdd26b64d689758ade15e4407866d0d621acc4ba49ad82b226ae38286c50ece26a621a834e934f075c0f28207134b23fc38e49a38be61e5c2aa89a18d8a1e8a4cfc23b0435267615a87fc933717ac34d47278d9a1c9a4ccc29d0025265e3ee871f03c9265621a89938d961db24c8c811131f1aa4338498d8a6a262e21a89898f361f043b5498783ca1db44c2c7910e49260e3ab89818fba1d9a4bfc5f306ee1a6c380875492f3079429a8931923e1c8a380c7e90fcd1bfe1958006843f124433f42039012058e2938534802b04dc03680d7008a058c101856f02a2005402487f90dfe0f1409b896b0fee026c10f87fb013a1bcc10e82210d7a090c15886d30ffa005c07d81a3100e1a6c3f386cf0e3a077c13c828110221a9c1f9c69104ea1a3c25683c11261087e4b587f701ee0fcc0ec871d0d9e1cdc10f87fd04f60ad412f421f92d61fdc0ec8243043e0ac4337825f0d5209fc40846ff92d61fdc07b897912f61ff43fd827b07e61c7c3628745027f0ad41754139802e) (ReplayFast.packedGroup 6 0x17ac2f787fb101a108447488051276124c1c78476942308fc33949ff81f601ec37386c50ece10c42478a188dbf1064401407180de1b7c03849f582b2270e37881628e1b174c00943c585361a42102c6cd0e1901c64018071078a1ff44fa8a290fee1c3c3fc81d713fe08144e187050d8a1c7c5098669069d27fe03889f513fe285a4bdc673026e273a1e2c80300e228443fc83c512f528ee3e9870693fb1c043ca497b941228f21e2ca110ff2200c038806f008a28ec06d80510dc21afc36a82b113b21fdc15c82b5002e1fec1e2897b026e290436787e7148e1a642fa880f13fa29263588806948f134c50c4a418e061c740a982e303bd28ee5208a3a948b03cc0db82da94871a9c4084a4192d608fc52049c99392202a520c6730ade04dc0ac87070d8e1d1c1768a3f84f207c4518c12111d128464018a31056e01c44ff8a10947b10643ff846b100128c6401807100de011415b8a3083d307a44ed867e94771fdc4fe88070d4e1ac4408880f0cc61c5a51ac475100928c64fe88070d62203c0e282f10e861d1c36786c70fce1c1c503815d0b061ffa50cc42110091bce19a85428203174c32a409f8bae286200ac01502021b7c02487f9008a027c15889d90fee1bcc3fe82430d7a1fec12a8a3093b723bc39046f38562026c119891704f209544ed425b84b61ea206bc8ef0ed1027e06b8015020201243fc86df013e1bcc51a4a398be628de2938552946b277c29cc2350fed14ce29986570a711bce04f82230de61ff435a86a90d66201c408880f098e1a743f386cf0f0e1e5428483f70ffe19cc2b7859313db202432f85bd0a711bce11b809e8da7149c2f985710aa9027e03d86eb0d921c2437286cf0fce027a35ec2c90435027e34e89ed0d36135c268809f0de61af436980170346054a519c4c70d3927b634e869b09ae13440ce89ec8dbf01243fc804508c611942218071100e1ffc50486b50d4e1ac436f87fd1022203c15889d90fee0a0433181e90e3e1b140e2874505e5282633889df0cda090c3fb856f0b2a16342c987fd101e202c40481c50cce149c0ae85350de3286c38246df8d6a1ac43fe880f14121a720ffc35b0ac9040606b810103f6014436f86bd0de6027400a804503fe0ac412a89d90fee1bc4518c235122d260e4c18376945f1a644b4c7010f0d245e03d81df14161b9a378c10103fe245c33882430de1245e0ff880313ea1bc64b487fc83ff035c08081fb00a21b7c35e86f3013e027437086bf0daa200c00a81ff0de2088c48b8670945b13142824a2b836e007a4b0c43107ee1da428586c70f15245e37889170d6a1aa435988071022203c26284910a0a1e1c36787e70d3e17d42fb8016922f08dc3fe473f922e1f9a378c07b0dce1ba436286c70e3e1d1c3c589610fee277c37886b50d52201c40884c509221412378c7fd05da09f440886a7100e131420c8505091e20020ffc0d7020207ec02886df0d7a1bcc04f809d0dc21afc36a8803002a011403881ff048627d433841ff83fe200a161c58b0cd90a0e505874483ff1ff4141896103fe1fdc09b896a85071c7438f86cf0d8a1f9c3a2869b0d3a0bc4269819d002d07fe12889610fee25ac4ec823f036e19cc16d80f308321164400856108d2202c4e088068203200c00a80d70ff204043fe81ff03fa081410082c305050f361e6869885071ff451487f713861c14362871f03ca077c3318255013a1bc435d873f050528a612486709427079433882490fed282e3ee871e85871ad440382c3057a027437986bd0da6005c26589c70fce1b3c37289f500f507fe00a80d7008a282c0ff89ff00f61b9437586cf0d921f9c3ad8a12944f15bc4fc837707ee203a509c9f114261ffa512c4190ce22004124825d0fed284e509869d100e12fc4e284590ade0d0c1b94a2383ca1fda510c9e703c9282e5058a17143f088c3384a1d8eae286e3ee8796943317640094a178ce219b4124856f0fee075c0ac8207142b23fc3814a0b802a035c50581ff13ea01ec37286cf0fce1ad44038a138d3a1a6c26584c5034627b2505c01513ea282a376c7910dd9282e11789a980f61b9437386cf0d8a1ca43b389a893eb0d3c23486b5100d04064018015008a04044fa89690ff2200c505822d14231064400846b0ffe26fe336856f0b2a16344df880f101617cc34d4a0f8b2a19b2506c9bf0d39282e3fc822d1006280c234846b100e1ffc3588a07101e28263f386cf0e8607141784a0793721a7440584bf140b0d6c22c49f78e521fa43a149f5900604043fc8015040a27d44fb49ff8832200423587ff13e304dc4f849f5900627fc40889f50ff208b41788a0308d2201c35881c5101d280e1a7880294030b740d9827493ff1a9c40389fd88d20d3a4fdc661086d27de09b822d0cda27dc36787e713f2203c34d85f30832202c400895908d61ffa4fcc58b12ad27de38181a693eb1d143628767083220042108661086e27ce249880493e325644abc13d101504063fc822d002a01ec37286e70d9e1b14394876712ae0ac408089a8833303cc16e410185621ba436387470dca1b3c3f380d70202204415882ed05e209f40cc809d0de61af4369801713df1a741eb869a92af1b9c36287670dca1b3c3948957056e26a610386591351255e06b82050202204437486c70e8e026c176827904fa276a080c6e90d8e))) (q (q (ReplayFast.packedGroup 6 0x1e162c689570dd5110e1b884430f0a15bc17080450d76245c358880f038a057438183f50d9e1ffc3f3858d1372202a48bc0150fea092c022880714661f9c36787650f2a10d43cd88010d7200e44a38095087e0e0c0054443802a1fd42218737849619c2221c371002a1fd4125804508861fe44b587370ce604dc40386eb08c21ffa221c37108860adc34e87e70d9e1c0c3c281a78ade069c0ac4785802a1fd43aec24b0ce51d062bc86f886e300543fa824b008a200c33886730e820dc43ae88110d4a1a9c3548419101e201c3fe88010cca20242c985870e131ffc40589750d770ac415b89d90ff10dc63a08803002a1fd41258671008a1aec1b846f9838a057235dc741100600543fa824b0ce219cc02287090ff2013c4ec896b0dba0ac409b86bb0dd61be43ff89170d4a1a9c407880712ea2722384c56f0e120adc35286a7101e201c0e2815d0e061b3c3f384dd0d391d0640180150fea092c3398671008a1e143a087fd12f61fe44ec896b060204dc04b86eb001525ee00a87f5049619c435a88070f0a19cc20c880108ce1ffc4f886ea92b7253c3ca474190061e1400a87f5049619cc33880450e821fe402789d912d61b7415881370d761be437587ff122e092c33886a70832201c23388008dd715bc2c9858d0dd6273a48bc2e10ade00540ac87050e0e1b1436387970e8e1e6c40786b9038a13d417880d101fd1e6e2b7858b0b1e080e101880a8e831e1400a87f5049619cc3a086708f0b00543fa824b0ce619c43ae88110d4e201c20c880108ce19943ff859310111d7600a87f5049619cc02286610cbe200440480390b26002c04a4741856e15bc38486a50d4e203c40381c502ba1c0c38386cf0d8e1f9c3a3869d09f60bc2364c5f30f361a6c36487ee8e130adc170856f002a1fd40228709101e1ae40e2815d0e061c1c36786c70fce1d1c50382f1001603dc04b47098ade27e42c5858f02b21bae40589c310110b1e00b82c70dae1ed43a046db826e1562361c3ff0785130e15182a1098514e61a38552879b0f2c1e644c38bae004a223c28503e101c63c28051802e1b0c36d40478d8a149c33387970a690056022805100921fe400a822300e2011c33842e987ee14220e0c73f0869011e0238538827317cc0b1806d93fa1a62023c2230ce615bc4ec896b056206dc11b87fd0d6a1acc17b8807101e07c451981210fce052c367858d0eaa278a00ac071008a01440248015008e01b43fc8139038203ec40380f713be1fdc3368a090ade1ffc174815d0e0a1c2c36286cb0e3e1d9c3ae81df06ee0a041f788110a4a123425384c285d315bc17481c503be203c391858b0b1e1b2440588090f36199c0b143f58e061c2c36786cb0fce1d7434e844706e504e63fc813903831c3c3fe413980f61bac364875b0e121fe43368a090ade1ffc4ad837302b205740e08347027101b63fc83f5100e1ad435386b10ffa2044407806d122e1cdc3fb49178502198c0ef87170e3e0ac417386c50e0a088409b81528e6f1ac440786a7102227644b5823f0ce60ac409b856f02b22704382880b0d8a161c3cb89ec80db1a9c40886b50ffa01ec37586c90e121cdc03687f68e6f0a0448b43f58ff20fd407d87fd0d52090c40886bd098e1fec39b87f70d7e19ca39bc66303b209fc4a8871d0d9e1cdc13082b104351afe2b7899f12d60ac409b8a0c87eb01ec37586c90e121b9436787e70ff20fd43fe86b30486203c33986bd098e1fec34e8699138e0afc2f98139139d0fd603d86eb0d921c2437486c70f161b9436787e70ff201b43fb891705022044352880f098e1a74284869905720b8c1fa85f30272054a036c96b047e25ea028c80300e2014403686bf143d26fe50e837693530ac44ec49618d521acc408880f092a25824bfc7670fba1e224bac3f70aee25fa35fc2370ffa1ad4354880710221064400849508621d9c36287890a0a13762628a1888ef1d5c382856f144e0562028c477100601c402887fd14521fdc38787f903ae106451288010e4a19a44ca4051808a0054038880308ee137406d82b105720adc3fc805113be1afa26ec419100226fc3ff8a4b100e19c4336856f09ba10d432c86690cca1fdc404823f0b0e1fe4405813d12ea26a226ec7650ece1b3c362877d0dce1d5c03d837306ee03dc1a183ef08b2149425f84dd091a28d2525c0fb00f61b9c37486c50d8e1d9c3a3843105da123424a82790d222042523c8110eda0a04365872503bd26fe336858d1412202c3fc813d137d285e15882b704361fe223bc4770562200c0388a170ffa1ad43548807102210644008661092a10c43b387690eda1b1436386cb0dce1c143ef872500f619fc07b8279148e19cc188856f037e0572523c24304921fe43fb820103c9290624a8430947b12444024a1788ee036c1588803008a0adc15c87f900a2276435fc6e104421fdc35f81370daa290400b86cf148e1f9c4e48a138c061a6223bc80300e2011423b83718ffa1ad435486b3100e20444078a130ffe0fdc20c8801092a10c43b386c50eae1e241b88503068612fc22c4a1388322004330849508621da43b686c70d961f7c392867b0b7a20242c98673048609243fc87f713ff075c0f249e38ffe0fdc1bb4477900601c400a86df100227fc40386a70d6220444078661086a1d9436787e70efa19844f1869b04fa) (ReplayFast.packedGroup 6 0x78253ec9a5041129ee3c2871c94f317bc34c4a77885202c253ac5290b6e17bc036c06d0a6129ce0a2856c94e305142b4474b89361a42174c0fb05d11b36366874a94df17e42a94a6d898e1a6203dc0fb046e01ea535c1db041123be477879894d308fc0f84a6787ee18a2532c3f70c61298e2fc855494c316ec33e4a5f8b161a943374a5d80f21ca43f486e494b7076c32e4a5984f207c252bc343089929561a383f70c5223f63dc87e911f9294e0eb820894a312fc2904a4f931614ba526c3470891292e3f187b7932610ca36cc52f131210ba303c0170c0e1b643c187b6948f0ad434f42a9863e0ec419f42a7855200341534a3f824208540fa4a358d221a3c258809e944f19fc3ec86cf0fce23da080c40b0201266614f8998944b0eec1db8542943b18440a1856693bb287425589dc943b26dc346868f095a266250bc92507511cd61b08734941b0ef419c4a078ad218440a44a03877a0cfa4bac9750b0615fc44949f9916215c4459497592ea23524f8c9e30bb617744f845d793c617642eb89f19216004c4f6c29f0d21278e346868f053a242a4d3c23500f525d62c0889892c315d42c0889492ab038c07783169217128c485494786b215923cbc037095210fa3bac655035e192a3b3c19100251d6e3e0875a8e6b183c2b2471f828a087238bc3430ad91c1e15e8a328de320342dd88088dd7063c00946dd856e1a6a364c1370acd054e125866e809f054c0278a1e8d8b04dc10e4371844619ba027c153009e0dc40ab46bb8d521ff21b8c3710fee198c40886a904621ff21b8c045128e200433086651022202435286a70d52164c2c3880f100e1ff43ff880b0d76119c4ba404f82a6013c111804504621ff435a86a9100e204411387f90d7a1fec0ec827f03ce1c8436387df0cfe125424888010473106c40241a7827219ea0abc2230ce504e638087d8809f1fdc0a98223002a1fd40228673009e055c3fe86b50d660dc4403880f0ff2131c4ec81390602002c04b4157844619cc2b780150fea0114170822b0ff227644b58137034e203c0e281570e0a1b143b3879703d21ffc005809500722004101c45d0869013e0a982230fee19cc00a82030ffa0dc402782390dba1f5439a43718d66203c35a8807044600543fa804503fa0dc43ff800b012e025407b80391002119c4b043718b1a07a4364880a8407200c0a982230fee19cc2b780150fea0114170822b0ff227644b582b1026e069c40781c502ae1c1438386c50d8e1e5c3a381e90016025c07b8a3f05dd07a62b785930b1a080a0d3c0150fea011435885950016025c04a80bf01ca046a0a9c3710fee054c0f486570cd2199c40088090ce200543fa8245049a1fe43fe8419100619b42b785930b0e069c3ff880b0e060d1c09e86cf0f42155a0f4c1e90ce114062de880e83d300543fa83710fee091412687f90ffa075c0f2871f0d8a1c140d3866c82a70dc43fb80150fea07a433486670cc6200440488110d4a1a9c354880f100e1ff420c8803098e054c33985930b0e1ffc4058461068e1d0422487850e05054e26382450cd61fe44e182b7038a1f9c3f686cf0d8e1c0c3a187b90eea05743a0815305e2160c40581370ffe25542b383350a0217ac2a184778b6a18b21fac0e7023507a61b887f7008a07a44d383f5100e1ad435386b10ffa20444078a170e2d0fd64d383710fee01141fa87fd0d521acc408880f098e1bac339856f02721ffc23b83f70ff20ddc35e87570ff61b1438f89508dd7131c23087ff0ce604e62b785930b1a202409c880a87eb278c3fc86f1134e19cc2b780450436087415881370dd61ffc1fa815893c70dc43fb81d703ca1c744e7c6cf0fce270a378c9a708c21ffc339856f0b2a164c2c6880f1012202c0b186f10e81269e1b887f7002a1fd4122824d0cd61fe43fe81d703ca1c7436787e7056e269c34d8137027a17ac2b3880a9387131c4dc41e986e21fdc0228803138627b420c880103d2201c35a86a7086a291c3fe41e9883220044e78811148212544fc876d03d21ff4365827f0e4a1fec0f286bd13e1273e20c880114061b143ab86a50ce6203c2b789cf13c5280e3b3843493f30a0424a81e888ef075c4cb847693e3075c3fc49ed9006270c1b887f7008a19cc50189cf0ffe119c40386b50d4e1ff4408828103d2124c50c49cf8dd604dc4f8821d0ff127264fe8536938f1fa43ca49c3802a1fd41b887f7048a09343fc87fd03ae079438f87250d8a1b2c3a2876d1386201c35386b11022203c14081c5056e0baa4e1c4191002108421b89c1891e20124dcc2b70d390dc600a87f506e21cda384c4c714661afe4b7844888871f4c3ba437188860dc440386a7102219844a3880086e30dc422186bf002a1fd4022875d128e200433086651022202435286a90b26161c40787090ff9251e00a87f5049601144a346bf802a1fd412580450d7e20044a3c039012a002c12586730072164c1c18809087e197c4a388108d7f116c3308a43100d110e22187fd0d7e28a24abc91908911e163f487708d7f110c3fe8371002a1fd412580450d6a201c26389570ce61afc3fc87850ffe002c04b809501ee00e44b0880092f710d439f869892af0dc422187fd0d6a201c26380150fea092c02284610ffe19cc35f858d0dd6255c3fc44438886005439b87f4922f025c04a80bf0235)) (q (ReplayFast.packedGroup 6 0x1874276c01909e113ae276801b09d52fbe078806497db2a341054beb81e201a2496c92d11952fa611b822b10292f9e2dc85bd11a52f96231850497c7231c24888bc97c325444174bdf904201244294bdd915a12444574bdb83a606340c085ac964700045914bd98b7a20fa4edc27f0b7a25444ed867c97af16ac3f485e897ab049410c47d782461f5a5e9c813048a20ba5e8c857048a2092591c033151307d40f9818f026528e62c6867293d3076411881e093bb0acc11582ea8fd316ac0c385b28fbb03ec11b82f28faf060c09847d383b60acc115813d040e1f464fb82ea8c63141c3df86308f9f199459347cd8aea2c8a36cc6650db11f2635789dc8f8f198454446ad88ba1ab23dac57114711e0e16489e88ec31e0c3b040178f6a005a370c7d10dc11d7e3eb875e8f8b1f4c3e447918fba1f1a3bfc7dd0efd1ce63ee87388efb1fa43e2474d8fd21df239ec74d0e791bbe3a686ee8ef31e443bc465d8f9e19723e5c7cd0cb91f263e4865c8f8b1f1432e46d78f96197200bc6d7002d2c9e2948b28952316045484b238cce2c9a590c66516412b4e2938b228db315cc36c4a898aee2b4a356c6651511175e35685d691eb197c47a4a618cbe298216cc58905b12cf61208b3c959f198c56749c78aea271a4a8c66312a12f3e2c98672971f1aa45c74bcd8492111a592c3b11649295e106813714ae15aa5e5c0fb04660bb25e4c0c9097a2f1e00882ae978b0d842b64bc38fce1a6a5e0c64d07be19525dfc3a50c2616aa3e0c77110391ece3e087b28e431f4c3904bbd89a2227a3d7c7dd0f5d2eee05b8314977317242d583b10a852ede05e8270976b03b41384bb38b8617140094bb182de09ba368c6d1002d0e661cc85aa975f061c0bd4aad868e2ab25d6c3b10a912eae0d281a3040d133616284cd0d392ea6091826e974f134422440ab8156001a5d2c5b90cf92e8e248889e974319341dd86528eb31d643f64ac187ee2b0453647bf8f7e1f043c64b9f83ae0124114820b151a113a5cec6c10ee51d663e9875906e92e6e31487990f792e6609c8ad4972f1f7c5cac7d30e42079a5c9c113062d2e4629388a2971f0a2c3474b8d8b6e229a5c5c0230172010a5c4c3ef170f0d0c1c54b85824a09ba5c1c5eb068615925c0c7e70c552dfe248867a96fb012440e4b7b958619f25bcc96f0ee12dde09c867c8fb71f743ed867c96eb038c0344b73880e14725b8c5f90d312dbe0bb826e8dcb1b9403c4b6b86862daa5b6c10d015a03d25b5c3ef070d2afe31487a1957e1e825b4c62b0cfa2d9e36087ba96cb0ccc2a14b6384ee09bc05d89048e1b171c2d645e18baa1c322efc5df002217825b0c57f15012d7e47b869b16bb0ad44254b5b828a08825acc00f001a178a16cc3590ad10b5e16c801905ad2d5e56088f696ab0124232844c96a7196c580cb010d352d462ac87a58f4a1f4c3f6869a827f233443581c5027d2d3e1b183db07d2193a5a6c4b1095e004a5a5c4ab095a004a5a4c30705ee08625a3c00f00220a925a2c0f305b52d0e1fb85ed0aee16e43144b4188b610ca59fc1f503e2031401f4b3d85a2015c10d4b3b90e209f444246d98a4e1b6259cc22b166f076c15982068f8f1f1c32e4b358ade14ca599c58f10112cc6233842e965f1db42174b2d83b2075c4244b2b8cd2199c4514b298cba14bc48f87ca964f2c9c4e34a8b89160c9c1d54a5b8a4e14a446c47d594b62a2c3b846d18faa1b42593c93103c12c9618f83aa9647154c4ad852e8dc7197454584488097005c02586d70f6a1b8a590c42f131214d258fcafd08912c7649182069637075c48e4b198b7619ea58bc1c50c612c560f685468f331f4c3cc852e962719842de8b11949619ea3b4c7d30ed12c3e2318aa2961b23bc2984b0b8fa61e62374c7d30dd12c0658087ee96131acc1614b078d6628a2582c5270aea14d2581c7d30eb11cce3a6873296031e9c2a94ad38a4e2b4a579c7dd15e52bfe224855315fb1e9c3bb474995de1d2257dc57114722a5434e4a9d88c22a7257cca950d312bde158821895eb161c2b34af38fb619ea578c2810cc619fa577c7c10f7d2bb61a38aeb87ee0dba4c2c6ab0a451db63b6898503c52ba615a869a95cf16dc56d4ae58be60d1c571c6bf0d312b86024822d0ee20adc546820895bf0004002842a95bb07640f14adb8a5214c236ac6d5002d2b662f5865095af25a4282478f8f221e3a56ac5b90cf51b1e363872103c524de49b85a295a716f42974ad181f61dc45668504959f09fc33f4acd8f0a1e1a494c65d02b224a43e24acb8be61a62564ca950ab12b1e4a787d8958b19fc561c7e50e4e0782560c6290fcf1f9c55fc7e90f712af601c8098957704e433f4ab982721a6255bc5050cfe2ad63608788956719cc12186b89563091404b4aaf8bda2ab629585529557075c0f04aa9813611d2365c6cb0f1d271e33389488e53271c3944aa786b616341c54aa588d22a8e07d8504954304f42aa4a9f88ce2a761fb8502934304f432e855513421f1a54dc2b713722a661038a978fda1cb63e9872c952b1fb4549c7d30f492a4633281e11262252a547c7b70fe11b2e53286cb0f852a363bc87910e612a2e3b987dd0f8d2a261a38a8792ae10ca542c1c502b52a0e33484328ee3012422546cf8eca01243678771089529ee53d81e2950307143154a7f84f2) (ReplayFast.packedGroup 6 0x4f454d42558c12159209fc255180e22844678a1f027e231c6258823196626f44cac9950e49328e2f788f6989719b433885870b1e093412288c9119a21fc625885499231cf43f9413f943e07641288ca30e3a1c94505877d13261d1429385291192232c09f848d1972208c33882c3049a324265cc43308d6315c448413f8dc21a44346887f04f2170409f4cb388d619b42c98890994b23242f988cc980f09546528cb3180d32de2f988f6996b24c40f24c078d3a2fcc15a8c0710a61c3c43e4c078d3a0ad40ec82511002123c3388223130e3154603824d17e9261e4c38caa996713144024cb1953e20aa657c8810b0e220a647cc8f0fd932b61fb846d0a0532ae2348432995316d453247198d1e1a4425888fa838f1c640e34ca787ee17bc3144ca58fda1c84651c671044626f2650c0fb00f1327e13d81e2993b151c2a181910261326e0e282ea9933016c10d42558832095264bc1c50fb9285e2e38a17192b2d343464c93827a298a648c87f04f604fa647c1d9191b1c840f24c3191be0fdc44b4a178bba1a3c0c781850a9216b42d8832f07ca285a33bc5870b1e31b41fb88da84ab095433b8c31102132063c78502986330c44014c538be628bc54f4c31984e32046188837107a20ec22d848f151e1a745f982b5105e0fec4194c31991a309c0ec8c31190e315c629845b119631bc4644c53914a31bc4534c31991a309c6298c31100d314e44f88c103821a7462982b510f932362e3868d0d1e150c1de8c83819212d2618cc2718621dcc3bc89810fe21a745f982b5191a0fec641884e991b320c43c4c8b82920014090893e9903164c6438c8099132b3454e4c87990e228422e8890990f116c230888a9903164c2c3858f1902223c4618ae5117d32164b786989903164c2c3858f190223344648ae5112132062c78c8118621dcc3bc89810fe21a642f988a91907123c2194c818b0e163c4528c6d11b6123c63fca9f18fb1e2c63ac769086519de12a8c270cee233c45c8c7508c2316444d4c7598ea19b263dc6cd0fe531d62c785870b26238c46e8c5d95ca226a33bc6770fed30ce1a38afe8cef309c0ec86771866279c43f4c358b1e1512619cc51119631bc26788c88cef309c6198677186a1fb43908a9318ea0b8462888b518ba19b2632c2bd123531762b785870b2622cc4468a6308da04f462a88508cef1184231867698b3164c336467783b2316463282b504f628cc3f687f30e421b3463d8c5d0ced31ee2c78593113231e60e2823105d531960ec8c5518ca1fb4396887717fa212c62b8227040e04f44414c5998b231bc3368c6d8b0e164c44a4c5998da31642c98c77849a19da619cc271866200a63ac9e910f531ce113891a98e30af41044c6f8a5617e43c88c6b8fd61a62619cc33056a08c413d8a3318b71fb43908adc9867316c2678c3298d30fa41b14c678ee22172619cc330a56202a62dcc5b18d20b0c2c785d10a860cd41978c6706ce31bc1a3857b08921ddc3bc875b0fe20dbc34c83ef0bd6192a62dcc5b18d531be6378877110a0cd42c985c70a8531be63683350b2619dc1c4824d001131b6628889698d71a642f984cf18cd30ce0ec8c3298d3237c628888698cf220c62888d8986b1a7434c82b50bd621ec62888b514f217e445b88b30ba216142a1864b0aca0cd419b83db081d09564048251186a309c40182551009314e5f9869914f2214c2fc88c3048622fc61ec58b0cdd095612a8c53119e211c230846303b2279c44d8c5518ae217c61e88dc98a7314c41e846108c620d44098c571082149c631882f18ca31860ed8c3898a7314c230846303b2279c62a8c650fda1f142938c611106315c43b4c6584a22fd461f8c0698ab19c412182451031095612a8c5498c709143384c618a5230fc62c425584aa1fda62fc0450435317611181e284ab09545198c5b8fda110c6184c5998a220a2619c7cb0ef230c212ac81103b230cc505877f18b211d412a81e698b312343488279143e2b7262bc58d0cd93156467883d18a7279c0ec887f18a2232c29487910fd61c3c5f9885498a31b8425884af189f23ec4cc868e989b1df43b28432989709ec3e9c1c50fa531263998206988f07643c84c458ed210d261acc350ff5310e614809c81a3034404e4c41848a19ba61ac7f7186a2002370c68d0d220a7c47d46d58dc21b5261acc27186a310445789e708d221ec61f881e9883117c22d882313ce21fc61fc24d0ce130f62938c3b97e630e63c887ea986b309c61a8802986f16d43464c35985e30ce3b98c31809e112a617c981086903f61fb80fd0a1130b6450889f09822272615c0170df603f24f3c2b513ce27a2614c9eb11e127a613d89e8984f309c45d84d1115d309e26284c7115930960ed820682d305a42d74c2387ba0f9c1c54c21856609f41754c1f8afe221a60ec17716c5306e01d829903e53066024844e982f216c2dd8856982b0cdc2a44c13836a06e40934c11828615b2607c177176616b2606cbb30b55302e00e83e30b661fa40bc4c099056209c5a1881a980f205c5f98814980b0f7420a4c0388ca1dc2600c3e706d1298e2958a6297ff232c24888c097eb2d745fa4bfd856a0af44254b5d8d3a2fcc5ae4bfb97e6217453c885a97f317b42d04bf794b616ec2974bf590c226e44244be797ce237c2dd88d497e70af434e4bf187d6)))) (q (q (ReplayFast.packedGroup 6 0x35444e6495d92ba1f624e6ca7d0462089c4e64a7d83b229f40f281fb141627343a28d249aaf1f7c6aacb0b0a65354e35a851a9aa30af415a89cc9a9f1ad461f4cd9809e079466c87f49a9b1f643a684728e7b1cf43f24d4b93261f2a6a4c5290f89351e11981e29a8b1a9c253843f0a4a147c1ee83b70cda0e042084d25856a34926a1c0c11a83064c15242538f2a094c3d6893889b715fc573407180e2136a69fc8f70ff134f628f852507ba1042694c2311a5134ee2218465149934be35a8d2e9a731a6453c85f311b127b635a8c588f931f2425689ec9a6f1d8c1fc4d2f8dc212b46974d3593fa29e2699c2530d3534c648f86d6857f0afc2fb869a936f176c4db4d2f8dc2312c14e8b4a9a5b14ac3c84d2b8b6e14ba694c2b51a4a31ec34e4d27873e1042692c27b193534862308a4c9a37162c3394d05846e33aa676c0150fed339e5818376999708dc07d82f0991b04f46124bdd856a339a5cbc5890de52e561a3836e947b348c1b74015802a201a07fcd0501fd1bee360872a802b346c00a86fa944315142a48593067103f613f80fc933b08d40f146fb84fe07645cb8acf092a200200acd1b002a1bec263899d144208c467c49bd8832106c61349b184fe2e5a4cec2b519f11bee13f81d9133a03f434e4015991a005207ecb950fd9005e577862c802b346c20d80150fd61b0451e401593621a642f985f50d3a29e468d841b002a26f466582e1147a1f643a6801701fa33b43af839508e503f651e87e30f1e348420c888f153a22b200bca3d0fc61e3c15f82c10922348400b8419111e1bec5ee846101f9332e669824d057a338441049b1936200524dec6b304fe076411a880f1996244411a89db0d3217cc4de4ccb84fe0764121891117e6332c4294d238f0a1d52690ca39101526f669089bd08da19cc6368892937b08d44de87250dda3372690ca39179e203c4ed85f311a133c61198cf095f70d0c57d4d1b802a346c4084d1f87ee17cc3144d1d8b1a07fa68dc1d90d521a9468d880e9563016c5584d1b8ffa0ad413d82311a330714363c6c705d5345e15a8c7984f631e268ac2b50d39344e1ed84129a23089c0f24d0f8b7e150a686c5491a171f5c2d84bcb856a09ec5e54d098bde2332683c77f08f11c5e09b87169a0b005c37d4d03828e15b2680c38f0b5533fe0a0821899fb02e4011803c99f71ce43a24cf9883221ea67bc58903fd33d62e3869299e7171c2a44cf183b2068a677c15f0b59005600a87f699db0b0415f88f098e3076c6384ceb856a33a613e8ce781f60bb25d1c495174528f651e8ace99cb030c04c4ce1892213145678cdb82721a72665c491143f2b3c3ef872112a100564038ccb002a287c4008a2183b232345104a7d809e079453e87f8991b131c36f413f8fc61e3c2824015827e005415e82350ff20ad462a44fd91de19f2039c58f07f5005667081d9191a1f7c4de8acf0e4a13f43768cdb002a01ca670c9bd0e4a1bb466d8cdd802a01da66dc2b50fea30fc3fe4cd98e4a335e3768076999704fc6658806999b1e9c36b43d589ae0f52665c495159e1f7c3908cc583b209fc0f344cb8fbe1da452043cd89960f3209fc13f0fed330e04f868e997f21142f988409973210c2f78844991f1a4434785dd12152cd6263844a827f04fc4034a75919217e446549a7919a17bc465413f827e204236ac7250dda264c391875b08d210bc4d384ff06ed13e64d9835f127d103e0928178827f29d4207813e834709ec65f419d833a068c0aa404d84122eac36a804c879b0f34281440f881e08c43fe81d909f12b7622d843493571e2454f44f9999208d44f18ccb13561e5447d84f90a521df24d5c5b5198a14ca27ccc3f1051103e4d5840f09f2131c4f18cc90bae23ec66e85ef084222d227cc9e319ae278c2da8c8f09f21a4413c8add0e46175c48f86e117f62cd41fd44f993c6323c2eb868b0d3a0ac4664890b11f6063465c8bfa881f26ac66c84c70d2e103c6618747199a1a4413c8add0e4a264c210887b05da13ec27c8432999b128c671827b013e3382207c2510bd60764347868d04f22d1c2518add054a1c74505818b030a1d146728cdb081e3332672c5eb19c2221c2f785ad1109338617581c519b9103e32686510b16165420783d90b5e296c3be4cd999c2330c3f6869d056a338c2518ce519b22202672c69104f22b74391891f19861fb434e82b50b6a07643e688830b6a0b0c60f853299c7027c47d8cce99872c2c3908add04f209ec661869099c31a3c13c8add0e3a1c044ce869c99bf17cc4414cdd884222da66dc58f0c9933662e385d1110a29e44434cd7999227c42eb88fb19a323542f788d2999f22142f78886935726ac2638c8f19a2333c0ec89bd0e3a278c66488fb08421df466ac5291169334e1268243102933464ce869a999f27c4666c4211161332e4f88cc69993128c4f64a7f94fe1a3a4d5c1d91355331e61f8824998b14b42bf85750bae25d462b88da998716d4251890b11f6027c2ee8885110e2204294857f0a613306577876a997f1b1c5e54cbd8b96152265dc5850a8929d609f8811083629d4263842111391b1e36387469973090c1894cb395b6229a53ac1d914ea228c4f88879056a09ec11889110d3929d64f388790bae22a42bf8a75114e313e37084a10946313a625c8fb0d1d04fe09f87f6980f) (q (ReplayFast.packedGroup 6 0x2a3460c4ebd89a2293275dc3470899036e34e80db08953ae612286729d6f01144ec4eb585ba049413b4eb3947605721eac7850e020f52758c12d03ed1be611b86f89d5f198454743d784fa19f21e5c3cb07ae18a2756c2b712393aae0bc85b29d5307141794ea78aee14ac72e4ea583ea008459f46258b6a1894349827905d53a8e05782749d4316e43308b109d3f1e9c3f78a6c9d3b09e40ef4e9b81f62b5a74cc6650afa34aa74bc6611686125474ac7bb1d271b0456a4b9b87ee2e6a748c1db19993a3e395891c9d1b30e47054e8b970a0522744c28116f53a1e09b85689d0b026404b802100d13a0e158869c9d030e2c6bc838c9cff0b2473f80b911f139fe11d81f29cfb09f44244e7b852209ba73cc5b70b4139de4248c9310e139d63f98e738d9a0baa6ffc21d1bfe086a738c003007d33ee15981db13ba33ec12f4e6f82ee16c2733c1f503e203147334e6d83e239ae146828f002539a60fa81f10a8a151c06283bf1ccf064c0094e658f0a1122731c24b001139861248cd3105e2a0e22f8a829cbf197c5b44e5d88ca30ca72dc3c10192004a4edc65f13b5396605b80b29caf39542568b4b013e0a4c3474e558d221a3414a809e9ca723ec15186909ca32c2c3908d450a6904163598e51062a04140094e518d66073c1894e4f881a1adc2924e4d8ace15941aa8145000d392e019803b0165392620f8e47883a001a722c02917dd370e0eb86671b85390e0eb8225040d390610c821d01de01926c1c38d1b060e2271fc0250081351632b8d449c7b32341038209027a01244134c8d916632344334e3b83ea009459f4e39819202f41394e37877e0cea71ac4d10d3138ce3548c509c630ec41d44e2f830605e2716c29b01861a42715c0bf062d38a606181189c4f02f40594e25826607da528c4c70a05067609d819d0aa901d62258a5100e9388e02480749c4318546d94e1f81d2019270ec0e90165386e2688a789c3318dc290498b8cce16044c589949c2f1a9c3364e15808a08824b8c57512e1384e50d894a9bbf052c0dc8dde932b265432d894a9c2313442254e0f8bd616b2706c4951955382e268869c9c1313042254e07892a10ca702c6a90cdd03561f585aa81a7034c06a869c9c07090402d86bc9c0300640324dff836e052a6fec663038a0a045b44dfb85d619f46fcc6c10e8937de546844c94a303dc5284a578e5a110c52b4df5852207da6f9c48d0a3537c622f87709bdf1984249867e9bdb1a941614deb892610ca6f4c1c51bcf0fdc3174de5892a2b3a6f1c17504ed37863a286c115e1312632e813d1891377e0d885ac9bbb05d42d94ddb83760b72488c28103ae08944884dd98926134466d8af09baf0a0417544d782f609d21a2c4d7068a11226eac5ef0d35374e3ef8af09ba306d413b476d8cd21db26e7c24f0ce13736334845f0866134436746d58cd21b526b7c13d1add2e7e09e8347173d372e35985950ce92dee3318b7a9b9317bc49c45ff829215b2162c5ff0da10376162820901ba1a726e3c4c50d3a11d41588dc5813609c26e1c5270dc537064d281e29b7f1ccc1054ae78afe2b9a6dec5ed1b7714ac4d04db98bd61a8253ec4d714f936de2608a9c9b6b1abc3484db382ea16b26d8c2b7040d36be4c0842e9b5b03b41394ad98d6a28a20adc527027a3094395872f143626443ad87a70a5e056c1bb85550b6a06fc1f78ad88dab1b540f249958cd226540f24dab8be62da26d4c1c513b9369e3bc8b549b4b0d1c5574a7b8cd2117c53d87709b4715fc0e28d610e8e0baa6d0ca4d159a2a7a6cfc45b01f610cc6cec97f0a09366e2c6836295e72bcc3c44d998efa1f626cbc45b0ee224646554d9581ee14126c9c52b15fd36462638bf49b1f172c2e480129b1b092c6c5c03903e53626007800d0bcd361e22682e795fa155a03cc13d00920d1c2bd8b550eee1dec4c886ef0e66056c03c82e7041936162ca838c9b070c941ed83689b030a841518012929b1a3c34682a1054625326bec293052a35f26bfc7330cb935f65a68013077e1a326b8c18f1ae135ee22f84348edb117c3b684349af30c741b44d77881a14926bac13d13eb15d44fa4d738bd619326b8c0bb055d35be3d185549adb09c40c28276934715c429389c7027a268a6b5c27d0fa535a6138827503662eba6b3c65f050208c46b04d658afe14a42f7852f1ac72d8450d87ba95cf199c2948d3115cd358658587210a62351632d81e09293291c3f38b6089ef129c3468691032613dc00983bb0a361494182876381ce045a27bc0c1018a35121fcc23f12d6086401082d500c90b8e2e585c903e207d4062801283430ecc009406d8b7a197c2b885f315a615c42de865f129201b20cdc23f043101b62f981a10d320f4c036869b0336037c2b885270b7a197c31486d10ec614bc48f87e10cf613dc1fc41a18ae216f432f81a10fd901b62f985710a4e16f432f806d097e17cc2b885bd0cbe3584314862b07de0fdc0b188070f2a247c38087e10d3619ec33e82e3091a354c3fe4d618ae216f432f89498f7a06865858948833717cc2b885bd0342066c3698d5f8f4218aa597c66904fe124c5974d5d81d2018a039c6b300e5240629589009ab7045404c44d389a6284a6acc6090acd35462698698996716d42e08cb29a4b13444584ae3839e194253ec5f5068a2b8a4e6cced101e) (ReplayFast.packedGroup 6 0x403e2d987e9081d40362148006a0171acc5075009848a00225d8c29317611d8e29287630a35401e4db853b018a10fa261ca3509864016347868d095e3602801c18502f938162c68e0495f317e457c8a62a00307146654fff8d22130c3464ffd93d2199c293862698d3159c634856884af1fb43f587af0f8a095c2d14ffb80120e1a0b9c173003d3fe609482a103ed3fde2b685670b120d8a60acff705420a8c60a4ff783ee3fc421d89b70d25191e323851e9feb09d407580b29fe717e44594ff1807607da7f7c289050e004a7f6c589128d3fae2a483370872241c3494fe98d221a3414a89b6982b004c4db8c149fcf24ec2d6890903260ed42f44e578d56395a7f2c52914c216ec49b4fe38166004c075829302d609ba7f0c65f0cc620fa7efc60b0c1a007a713c27504de03ac7134fdd84de09c40b780a900253f6e2608a4c9fb303046c54fd7817602ca7eacd810d1e3f4e0c881f69fa32d342f24fcf856e221a7e6c855027a2322580c6570be615dc5804fcb8cc627327e4c51f0a460ee42084fc7884a018a7e2c6b1141d3f0e0c780c905553f066758fbf9bf20f5a7dec49516313eee2c683849f7323ec2d64fb7852a0a4c133801312160e7c2454e198c6a3862771c6611dc53cde10e85691e6e159a7dacb670c512ed60798bb49f670adc15e8889179a21d27d8c22712f315d4293866712f13ebe0dc81489f5b129425480129f5700044b5823f00422a227d4c6a1152a3b82773c5f31dce1b4a7d3c2b70d413e960bb8e2482f316c42d581b502f13e8e03380f49f4306cc0bc4f9f8942128c6c08c4a9ca7394c3464c4f8d52313a7cec45b1e413e6e3d387ef0be629b27ccc4c715c93e5e09e857b0aad113e1a384651b4a2bf42274f9587c20c8c1d44f93800601927a6c0e91e993e462dc88429f1f16142b34f8d892619ea7c5c5890acd3e2605482749f0f17e44214f858b6a0fbc3254f838286007a579c6530c9a0fbc2da8af30a053e0615e81db041d3dfe22e8b1280a7014c0034f7d8822146a7bdcab90cf53de667688309eef19ec09c89b89eeb01b44224f73830207427b8c51102262ecc3284f6f8b6a1b627b6c15f0b453dae574813907ad3da63ef8b0b0a6d3d9e0a385669ecb1e443f586a29ec72ae458c4f618d6a20f27afc4df003d3d761eb8f5b827234523afc5f91da50e56478875f07293d666cd85669b0b16542068dcb0a3609340048d8507160c745014f57868e2b4e2b98ad29eab20c40ed882e9ea7116c26085029b33366433d49a390e621b443789a310913d4600684bc97b32f644224f4f90e616f44364f4d804e02c27a5c22d056633a2575c57d08ce2baa7a4c5730ae222623e3c845106e21043e388349e8f3d1c4524f458a4e3d127a3c84111922c6c4134f458aea154a7a1cba31142124c45d4f4187b20ebc2094aaf999a2aba79fc46901f636747994ca18466328252ec277024a052a51ec45b0ae20d1c1fb8a3d14991bb6112845b03ae012407d8a5d123901d60eb804908be08a448e872b0e62260437687790866123403a4dc19b82247279ec38907160edc19f4f3b8b6a16ac5f34f3995e21f7c3908aaa9e6f03bc49e4ead8372007a706c057003d268e2de89a2973719945cd4dbd8af236f26d1c6671b45279e33389e68dab08d436a407988ca01e26b2c5b71ac936461708d90802b077400a4bf7845a3ab258dc6691c1929ee0eb8a7a89f3161c27c46198b322fda30bc2291635136e33384da896f185c00e8618896712cc00784b6973715f45cd4f358cca36ba6d1c2311b45397e2de8e5e932b16044ca46d58b021b5203cc22b00f1367e3348d9e98eb117c63a49cd83ba27324c3c669130d3a9e2f68ea692e3117c4b84b2f83b22cba6b0c6671ac1365e3348d9694f708a453d4cf18cd233c227cccf709f12fde32f8bf69cf314a473c4f338cd232aa4cec6691339302e1f58c0a94df14ac5374b198cbe2c626d2c5771b493a662948e989e6317e434d4deb8cc237aa4f4c66713d1103e0d8840e9d8b0f847624e2f824638ba6aec0271ab93cbe3b48b40928f251c00f4e1f804e387a796c8ab166a22e25c3cb8708913cae1228bce9e530a2c3484f2785621a6a792c2bd18493c8e000812d167d3c8624a8eae9e3f198c1408aab844a2aaa78ec1490ad13c6e190841906713c66263834706de39943aa49118cc6244278bc6a90d193c564b48a509e27131424885029e2308dc0ae4f0f8fae09ba786c4c714f13c2e4b78a329e13016c11e821c807b000401e49d18cd227440f24f07967e3a940008dfe9e0b3abc5364f038b1e1c6a653c583194d3c065c2821896f709fc5bd4eff8452078a77ec27d1b513bee331827f0cf93be66df87aa9def1acc63b4ef5824604ca779c2910d253bc60bb85ac9ddf00040214a6b856629aa776c00102422cfa775c1d704150cee21f841d067528561058a1502b13ba63878c3f00c53b9e54a86a09dcb2aec34d4ee3892a19ea759c581046e03ec0e283f70a123acc3c54b9d898e12542248b9d0cf53b8629385549dbf04d40934edd891e141259ac45b16693b6e32f8ed98b762b6a76bc12102653b563338cec9da70adc2938575027a1e942aa4ed18fda3b3e221844a9d9b17bc765cbc316c13b2624881a71d8f13144dc4ec586460d92761c5c10d193b0622187ed13853afe2638463123a))) (q (q (ReplayFast.packedGroup 6 0x2f9c86488d682fb05f400290b520d214fc868801f015a03cc2458b25073e05dc19c85ad0b12164430e50d1836e433e0b88126a0d342d40be8005056215bc19f82a9067a0044737837b20d203cc00f8a2b02e20b4c2c68595219e3bcc76f50cf897e41bc83b90cd0d3a1fb4585852f17ce432647085b711c541a673782b10ade41a4245906f015a007c0dd82cb05a630442ca90a9a0ee433429a90c90f2a238485488dca19b234446988571e62432e54a8c92a19314d43ca8701218e01b479888dea18f236c46c8d65110542e6453884f10f2228c45488a50bde3b4a85ac17d2172164c85a50c58d3a1a6c5f585f320c5430e0dd81b30b5942d60be90b906f6001419f82a9216e003c85a8011000215bc00f80b10376122c2d584bf084230442788595026a2b6416b89df0d4e41bc83b82b1059e1a743f687eb16161b0429a886d11a6235c44088d504fa2e92860c5350f2a42fe3808d388d6f1adc328506fa0de235c33288aaa17b1b3480050bba002205285cc005067a0ce429f83b1216b42d485bc0f301d6122a85ac01f145606cc093417d883605f276ad0b310ea235c76a8846a1673f8467690b190da21bc0368872a15f02e405850ad8ade163c84090ab0cc633b4431886710de21c44358873068e3e6c53750ab908220e441e88451f364262854c7011e61429e4708af911b942966d287a11685426642088391086369441a417d800a426429f817d072e2882851c86f110631e4420509d812a025c05f8042a13714ac2aa4ea790e6221c42288cd19e220aa273c8a70a5622921fac435115105f684c853f07ea007400d800500020b7c16d909d1442090c00780110162122c25f84e709be0fac2d5817d024e04dc10b8f17001e164c005858f000215bc8409067213607c4021809521421984676886310ce21bc4388ea7102d42864538af91149427e4a1823b03e1427629f801d000a2efc2c481450672049c008817ca137412c17a80971e4542661fa801d0036001400082b10ade0cfc154833d001e02c416f82db0b2a163424584bf09ce137c1f585ab0e1e41dc354907917ce41bc34e87ed0fd62c2c360852f0cf641c683888a287eb106c1fa50978fda1a7284acb0b15264244849d0771fc214d2848c8d311622344449908f868e29ba123c2471b15423646985f911a10fd61fa80050b2a163c19e43f588360fd2845c13d15f1420644d908111c5422646b88dd10be211c7d8c1d71f61421e09e8fa8a0e722e426388cea0cb41cc45850639192131c4594beb916e131c46643f5800a0004158856f20c6164c29f858706724194005800f00220ec425f84e709be39bc5f58b8f1de61a4c34683f5008609943358099024e41b409b907b210617cc35087ed1526298c2ac8897210b0d1c45a50839106232445988d9104e3c347a3cc7b20012fae25f85930016161c00e800117d63d1a840c8b911c2233c46e8f9b1b4941ee45b8d9391b6237c83e85f91b25419e46d8af911bd3d1e000803f20f607dc7a3889b11c622e447088dd1d4e20b27a3d06d056241ac34e87ed0fde1fcc3b4844315de1b34225844920fa3d1c16490670092208c60488289e8f3d1c1a3889110ee400440d507d91b60d1c44c507b84ca049c0a782c904223c1c1575063800a0ac42b7833f05520cf400883b71cde0dec2c69075097e139c26f907720c641e45c78ef30d2604d41328127026e41ec83e907f91a62be4468507d9dce220c45288d9108219a46b2507b91b6237c46a85f91f5141e647188b911c2235c45588cf0b6e199429789fd93fa3c32831d077097e19e4831507794b6234c29588d097d7007400d907705ba2fac5e6824d0086025283bc2c90d72318a831d06f17ce0ac4831869d0fda2c2c549852f11a623446498856a0c7203c16486b920c6277c420806d107d418e831880f0fd634e283ace6f096e0fb2832c4210a7e001419c9065076239bc24584b704d6157c0935073898e231a838c495118d41be32f8661114541b6836906f103a118c450506f88b6117c411506d915e2274234881ea0d722bc44e88b7116a125475050698916099c3495067909a217442d885916862152832c53f000a0ce41d883b709160fb413583670ac2049a831cbe716561b04830c8f30cf621e482fc49510fd417614a8012a0b70edc19c5059878216aa82bc013073e303282ac5ad0b862ecc7c4ce6b1f11414e07780e904ed41460db82dca09f237424988bea09b0d1c1b782590f95412e0078011055941260058098955f08c40ac47838b221bca2fec13b0bfa155214ec52b155d0906485829d0946126c3c182c9015a0c4c18b82410231176615085d90d1d293e3328a4ea08f06dc0a450458b7237f2821c4db0b6e358a39ec73d04c141062478f32a07f33c4413503d90c22cbc444503b86c21bf281ccead0ad140de29284e3082140d61648270a06710442925031835a1942817c3eb01e624d2816c6150c26007a7b6cf6d04dd39ce0e28e730fc940ae0e28b68a053030408b502784fa33a43a286c1043d4096004838aa047003c05f84110a39408659f803f203f0034099501d8312074a80dc3db06c5406609681f4a02f04bc7338548a02b0d5c22c50138356074a300c3c10d52180418b80c30026061c1374601878206345db8012858b180416249438532250a808c2930d1e061c713802b04e9) (ReplayFast.packedGroup 6 0x1cdc1848e8523ba025a59ec9d9167a011411d8ad9097e4204643907b20d63b4469c50e1801e436490e90ada226163c2c384b70b26108421490ad06ce45b4870919f2362487e8c591d1048a391290ec4292415268e4d18830a437234444189e9108148668718896a42f116c59052158f7618aa872c1c51cbd321e643888d21ca2272909d1af114948468dc88b8a41f238c24a88cca35f46bc46e520d848a086a905c1f703e2092c01f4f5b9eb6275a904c9d702722ba2903c36508b148162f98ae8967304f459c52038cfe44cc4188af110c1472689991c91061480633f867b167616e443989d7110d47fe63d8ae8a30b345466f8698a22f445c54a9184a2fb2324435917d10fd47f643888e1119622146828828a3f7326478351f98c920c628fbc219010208828fac863056a21da8f9c8e11196381c45351f18d3a45ec2fc91e2a31f16e43154bfb97f6463c43851ef885247428f6cac110d547ae43989cd108947a643889cd1085009e01380069f233e4442251e784b21f0a8f2c87510d6125443251e390de0ad444151dd81e247728f0c2b710c1477e536886aa3bb03a424551d989c2476424551dba3521a628c7ca7910e545668c78ae922b221aa8ecc0e10a4103561d280d4a237131c4334cdf99be221a842d0af0672446c2d585b1235a003c00080b1003618721b7c8d9112e30c4842836ea3af232429c8890a3ab22cc3b88826a3a722d43b88828a3a3007c8e08006a39f207464b8878a39b10d445051cb906e381c41e51c9850221825cac84d10aa21441fb8b94977702ec5dd51c7868e3e5a8e2c86710a221ec1598c8ca38721345268858972b21345ca8858a383050411051bf914a22744508d21111546f64658901119146ee609890e9c57031471551b9915e125444e51b3a366213a8dbd0c90c5546d600f8c11000d46ce1598878a36313848cf51af892a2322058c0b102e60fac24551ad8b5606d42d851ab90da23dc42b51a9a34e17cc42e8bf310e5469e4378bf310b1469621a88aaa347006430e51a190e62b3c422519f8916147407080b0a33b215c036885ca33701b44434f5f89c23d7a8ccc861056e21228cbcc9104bd46560b985aca32705b42d85191952a2ba28c7c87b14da21fa7aac8b911ba293444d4b2d965a3d528c6c8b5119645ec519518b8432001c0a0801ea3130af4427518790ea0af442f4ed9a3060af476c4b7581322c8c5ba809487030e0428d518590ea2374470885f0bf223da76cced910d9460e8c188569db33b64438518390b6305c56d518190da0ad4440517f90ea0ad4444517d8bf22ba28bdc871056a22128bcc49f140545de898867f16322cea8bad1730d362a548ba5173a2e617cc2f788d8a2eb1a6c3f78aef0c5e236c44c88b7155a237a8b9c8db0bf2237a8b8ca9f10ed45be12481f2a2db137c1f6516b88360cfa8b4c1b3035a06528b3c5b9110d135e16984d6a2cb05bc2d84cd599aa22c28b1d0c302de45862d685b1074a18728afc0ef003d457642d85b910b9456e2f68dfca29721144208835229620e28acca6d10cd455e4fb900093e31aa44f85155995a20728a9c969153d454624e801282fb109c0be514f90ca273441b514d911622a444e88a522970d1c5804ff39fe622d28a4cacf228f211456a8842a28b07dc0f8823d007d450e06380c903ed05f620d817ca257006c895514195aa21c289fc8670092205a84cd0991089449e470889b117223746d288e282fb449c29f817d077a288289ec2fb05fa148a89dc127000d44e611e81f4a26f33b48598874a26b131c7bd513384fe09f4419513190da275c44051278836449a818c1bb206144be0948006a25b1ae44ef4ae38d662b8a895c01d05bd44a62c8867b21b61f7c3a28b0b0a5e21b442b88811dfa235286dc59121b5449e0be8427140544963548c3ea18f431c46851238a460bec33850db94361b0433d90daa24339ac0fb511f90ba221c4888844a23b16542c6861ca23742bc19c801102f1446654a8f309abf07142f685b91abd445e470885f1926237288ac67f092a229c5d288a8a227444c4558669108d444e3318661106d43868708b2d139a21c4424886f1b7a21ca870c845106220bc42190e11081444673b886ea21f105c1f6510d90ea273442350af87620c7c19c509f90de17cc439423ba13e08ec1d881f5215e122a646cc8d10a1442e46688c91196438c42a510990ea22ac42391078cd22732882c8671f9620e2881c45d15c9337666e87f4889f229c44e884f1116229440e844f1151440643d88771106369444350ff83b209ec13050fd8bf21a8a87dc31f000d43de5858aef21ed43e667690f19fc243c287bc5331126234c4638ca711a93e1e7c38840a1eb00840034d3b9a761fb2879c23512a143c646b8667108d43be359870e806700cc00350ed8cce3592834d0691a2943ae18e8362a1d32384873c5f911b9439623388aea1c704f4480507991ae2384294907882fb05f448750af804642ba870c1db1b79437e83b907917d601b483150dba1b6235a86ecbe70cf9436e4708d2b11c50d061c083b706814366007801105550dee1bd831d0679435e4408281107d435644d88e111ba22e4471882d089e217a869c5ed0b722da25cfc8db113221744158b9f116d113e024844e82fb106c0be50c9838a220285ac6b90ce141a663d8d048b23)) (q (ReplayFast.packedGroup 6 0x2c12c80ad23ba122c84e821b097e41ec7508a7906de1fb212ccc8702364124032821b22e63a84295836f0fda3cc434c8fcf097e41d4867813712021ea43d38259172a075c15b86d70cd221e2750c8db243e420a49bc41b0a7e28841db8011001e1084913859306ce42bc2c780b1047605f42b789372019354e0eb8dbc926f12dc210841b2226354c643908120d645cc7d9922f1d4243340568271091609dc13c84bf02be24dc83d522f912e237c7cc88caa19b48b413c841b0842321c8408fb322e63a8486684bf090e41ec13b815f126d433683a90cd219e0dbc09b87df15f22e945f5522d84e22e142439075219d354e5a8916d003e433c0b88b8504ee0abc2438d52926f16e449b8ba49d43139c29588db1d422372913c5870b1a0cf2911c1d715cd3f3e7e7885ca43f220c15b8858a0d741ac45c5215a41e22a28fdc2811749436e8e18850a19b122c83a80ad22f13aa646f8ea91109431e0bb82768477106c11d4ac790ae220415b90cc8d070a14123423b8476280c2c98a0c847702c40be823b08523bcc2b78ac7067e0cf41a0837b20de003c00885950b1a431c0038e6f23f609e414290770b2241bc86d852f123e286c3f087bb0d06237447188e1111217b45b051fb84de048c905468394c21a0c8dec807092a229a86dd0770b2241bc46888d711aa220446990710bda071486d9214a18f10a47798b51000e39bc83b84b722da007c0b8826f04f20a140ea9173218e06f409b81410aaa42c43d186c121b9467e30c88ef14c145e600f8141219d45ae2438276a22b22cc43d88b50ebe21425a8c0ad09c2122a563c0b102fa08ec2148ef30a5a14fc2c785870b2628845e6800f076e482c13c8b5121421ae44ef8421190e42048358ac7227644a433082b710f12b1e8409173158e3f34536813922293ece46d88a511b23a868d78ea096a310a477990a108420d9c25b916d179a10a45a8913b22d644a415b8fb30cc221e28b5c9d9047e47748c5513ba2e6453434d86610fda2a4c8935129909e198442f4b5188420d9c25b916d04f22f342148b5109c2487c5638137219e243a5a8cbcd04f210841b384b722da10a4245851b015a09a4335918b158e04dc89d4ac78ade45cc5a88ac722521a6c7e78fb3056e2e9465787df15262402894c7ed0fd62a4c360912714c62e9446d4ac790b2217442f8901158e2e925a8c885112e236445a885b068e2d4287dc5ef10b9433e867801ea14339bc0034b3d8b5646b430e423b87620aa4735853f04de09c489080af11ca05ac87d40b1967a08ec8bc868d0d261aa40588b4722d53d36436886f1f622122058c41b04762cf48bc8693054636041d882a104f21a3435486a70d4a19ac0be856f067a16347a6858d0ade10840589077217244a433290c721422fec3f68a930f8a44440ed884b10b6359442e5129a3024332850cbeb218221ac43f87d310a93d364ec819b008a3d3409b8ed7091647ec25f8bf1201e41dc8339173214234e43f68443152615548de8b35116543b667691e923d621b441890ed10c1445e2f78870a1bf477403250c197d6131c458887b1aca22d2276c01d09d91e663f6865f0f3142c646e88d711c6222442f90a98be63b4a768c06d10d908ee20d823a9347051c10c423b967a41bc19e85950b1a08ec4d19136816346b42d581790b6210a488e801b0161268e11d8b3d067a16342ca834114063b4435a8525022a1a5459692271686268a768c23b167a0cf42c68595067e004400782a90682280c0be90a90ade3b4491150a98b5605e42d88429236202c2768d0ad043647747a6848b09be10a48c5423b967a0cf42c6859507060cfc501817d0ade467c00882a9215208ec1248ed103e204cc09184210b6241e485890770b2241bc85f90df165243040ed885ca17f215c15e90cc9da341bc13c8ed10b22445c8b9867d0fbe1f645858a930e02460c47b91109da309248d685b1084210a47178ed1167d08ee12482a920de27640cd91dd026e3b5c11d91fb03e212fc5f882790b5641e483390dd217e1f62854c011001e436435c89df20de487409981230b6241dc88b90a922522ff48f2519f967a0cf42c68595068205f456c8a0305520cfc008800f21b2075490e81330246048400085b12362467c25b84df037a007a59ec41b167948ae42e908598f2212a59ecb3d0b26161c2c7853f02fa15bc5108a0d215e003c0088f17210a1a3434986a704f20a942108c87245648b4435886f10e644447cd8866a45b45cc5af87ed0fe61b341b788db110636a442c436f96062a4c885836f14de298c916907d116d48b6581813d172948ae4ec819b008a3d3409b848b097e45cc85086990fda1da42218a93086a112c32b8555116548a65638ad4a44f2cb443a88dd11c6211c42f9187027a17cc47b822715312d0e7e588451082204c417813d0be608bc15e8a9911ed23f632b8663106a2114420883d108623f45a14b51856e2d4259ec41b16792e7e44c88b7108a20ac2328b9ea44b2a844175223a22e488c7e59133108a210441987d3105d488e43788731062218443885f3208948864198b39105d4386442885b0fa6236259ec5930b0e163c29f817d144228348428b3ca15b19ac1228762967b0edc0078593215e283429f90e1215a164c857800b0b0e163c29f856f049248740fa8421085200fc59e8ed18492) (ReplayFast.packedGroup 6 0x3e7e7cf8e529e4f3c9c10c530580da2332981c177024d48164718889240a21d2980c0bf018207ca97fc8171032275c41652fd8932101c28d52fb915201b445552f9916e01b445c52f78b864b5297ac13302464b4a979c6ab0e954b5e32192d7013d265e0eb82271926265c3d152f1836609c2977c1d90ef94bb61cb92ed07853dc60e6860d1ee129de53b848aa5db18cc1f652eb8e660832624c1db18914ba63c8872b040d3fee08a8ffa82d32ecc3068168862f3fbc1658316a5cf22545b88896a5cb219c0ec8838a5c721ac0ec883ca5c322342638890a5bf20c468a88329fbb3fbc7ee52cb88164b2a96ec86f13ae220a96dc86313ae21da96cc0a922a24a7c96bc0c10a414b561cf8e6ea5a73e241cf85b09f133e2400952d188fe45925eec23717b94b3e7378b6f073e3fba82ece6b1fb92ec67ee8bb120b94b366c08692a597170c05892ca9dc321fc263842110f504ee09d86051dc14b2e2e1839f259312641e152c7873e0f0a77ac1831de94b1650d8edaa5870384960c0b7022d4a26550885684af1fac12b9288a57f236c53188dea02f004480b52bd90de17e443852bba57604bc4858cf4a577063c2e3812d1b020e7c0bc52b992161a4a95bc8df119630c431452b590e623dc42e52b38036138454552b18f661fba957d1cb15d245f4263887aa05709f481552ad80aa001a171c53d05c507e601a81f8a55717cc42c43cb87960f4c3de8a9314dd45866ef92a902824582707c73b0fda097c34d815f1c1d4aa60928ddea54f09fc0ec825ea54b14ec0584a2784fe289a951c1c51b554a867f79034a53f122c2d48274a53b1a7434c8fcf0be6487a94dc89b2533222c24a8890a52f075c8e38834a52b226c1a388b8a4d7063c8b1926b19e94a4e149890aa52304f464981d7124636c2947cef3025e242a946ce6f02ee049c1d285ad03721872945c1a70d354a263608ba4a50f146c184851c9c7338e425e4db38c1a36ca8a8c49922a14a161d2860b0b55071e36881c6a50717e457f43a18742007a7a8c0111ea14a064658c9310a949fe1388275036605ea93bc22703ae04f44e851e7831e0aba1bbd1e706ed43de3ef90f70fc102c620d80b1077a49dc213833ea4fb22cc45a8851027a426a93dc4811ad949e645083f7111549de29f841b01620ef42138a20a2cf39ac90551478cfe19ec8a392730502459a93ac13d109d49ce4218af1110949c6202916ca4df487c71e526d8a4e14e2935d165090635b2934c5bb1101499e26388b4a4cb06142d85263847e07ca8aac8a122aa222a930c8a9108a19a48f5506791b6217409e9066a4bf238c32f88d4a4bb3fbc139525b914e228c43c9043106d496644b88cb11b2368445350eda1da495e59588370cca20fa92ac6a913c5494e18b866b062149464318895109a2ce443b524f836a06c42b6524d9ace1f7a925c16b04ed02c621380b0a493091486f52478d6a147a922cc8710ea226c46e88b9119e217c1a384c703b61b8a867c591219e238a91dd0772475490e30c9090a4830fac30d5101a202221291fc855092a213a867c8e1113622ac46b90cf119d48f645488b710ba29ec4155237850a092491b523b96162a4c2979090a47316443f687eb16161b0429988d711aa234c41f91fb110148de13781a90625420e44b88b51086229c918898aa0f32b1c84490950fda1a6483a908320f148d6585879aa307238444d88ab11ba460c45c5233a4622234235881ea463117422f881aa45b224c451846b104947c634c85f920e92c362948b0d14c1191e323851ca30717e48c151cba3e21a628c1c34708ba2bfa873c5b7219f14a42f78b9a9943210c44288cb194220a2866c69d20ea29e47e750c1910226e442b50839f0e17e446e8281110541e68cf90e6a0eb22144dc885a9f67075c5944f8390b622d453d8828972b16ec4064b8184d216c250ac1d10ca124de8b9869887eb216c15b8884870302b413b436f844e012450a434194f217bc5c0425987ce0fac2b6423b9f06433a0bec16b024d02c6058841b0852096415490a104b2106c19f801104760cf409a85950706003c154922708521084058817d0ade0d045c7868d0cd61a9c806838123ba086c84e836e8703010c08d809900ca086c1b7cea1158e0dbc4218fb110b50dbe85c8ac70cca45cc750906d20ee0dbc09b8fcd024e43040af86990fda1fac3b487af12720fd21bdc1d709b621721b7d06d15f2155486087a3130247321a0c4210836489c12c9077067e004411d833d026a1654007837b05520d0421480b102fa15bc2c8800706de41e449b8671070209c4056922c870343c413c82af0cfa1c3c12687df20da2c2c3b483810f8924de2b784210836096419e859506de41e42149227000e164411d90f1067e004409a800f00860e0c1bd82a9068202c40be866b0d7224dc0568271091609e425f867d22e62ae249bc42120ee10a420d922d04f20c2433e80990fbe01948368b0b0ed21f1410d8381a306075c8e5436f8852096420d9227067a165400384b7067e004411d8135001e0dec1548341016205f45a8916d245a007c15781710d6a09dc243838084b3106c21480b10b2642bc850841b0a7e28841db800f0842489c2c98367215e163c21480b1047605f42b78937171e1a3433586a7190e403412c889711b222d44658c311e3109668558c870086))))) (q (q (q (ReplayFast.packedGroup 6 0x318c3ab45578b1e41bc30c85270b2a1084358856f13be2ccc424886710ca218c09e834708ba155c61787a29667163c30c86b10b2a10844ef906f02b6149c2b78b3324a22134991872a9667149c599889d10f6214459c8e130e552cce293906f26c6117490b46418852109c3208f0682b71fec293859508422b640ad92ef106a1c74662415b8d6215bc5998b2d23f24dec44e8851103e11ac0ad537b8a4e15bc9ae897106df213c93a883706de20728fcc6b10b2a002c1268115012e148c74280ef23f12cce293937b1666227440f883903b209fc9bfc23515212cce293856f10021d5e3ab8b3292e3352c21a475792e21e6c3ab4b3390260764599537b848616540058115012e0264323805526eb1274021535d88ba119440e52a9822a025c74280ef0629485e1a38527131a4d744274b338efa1e544a546419c8218e609080068c33163c8378619166619ac35986410c72108490b886d20e222048328f5aa42f16542c7921721f245642148427250a16b40039195255225ac02b8e40966716545998421242e163c837937526fe321c9bd537f90ee4a649708f5aa6f7201c9bd82b510064df61a38708a6f721e443d8495211d4dd62ca8b330842485c3879158a42f219c432886310d6479484751598b2a1ffc2c7906f0a4e4de42ca8c870ade45643b993752422485a9bcc8af10aa0d1c9ae5375898e293290bc5271006485c40051598b1e41bc3cdca1b0f353c9e67687fa8c33163c2b786190d664dd430c86b30b1e41dc2ca856f1e4e21d444d90e911122ba43f68a930a72108445c4f278c321ac4359841b1e4d25de3ec870111df46342fc91588c33202c408880d0b2a1ffc2fc856f0b1e25dc30c88ef20ee10648ef85f921f24b149bc87a324da49f28efc8670a721e9c3f791dea6f34b143d187eb14c63cc48c4c1370562066a477c86d217e277c87c461992ee163c2b7906f0c32234446488d9114a23742dd8fbd11de2b6a30cc58f12ee41dc2b7861923123c9c47088d722fe3cc43f693779616252a793c58f20de4c6c91a87de8c3325dc2c790770b2a15bc30c887511c243a4455889b119e119c46b906f1e4e217c0ad8c3f10593c9e46b88ab0486252c3ca8701129e3c9a30cc58f0c322022793cf2714c518662b7858f12ee41bc9bb86191019056e15e822f02b518662dd8619123e1f847718806a6ef219445388a326ce33b412492c50f461fac6498a63109e3c9e09b8f26a11f131c3564977883625dc2c7856f211e4dd643788d111b22374441827d233d423e2c789770b2a15bc210908ea6d7076413d8a90a11f2044837908f112e21dc431936b1125423e8379077211e22c4846909123020d1c3d1937396a61e42847d06f211e20329b7c7df0cf9423e2dd908f10f6219c9b88f6aa11f18643ca894f211d462683788ab10f2219445388a326ce46229b5d369231316ec7b549778b1e16542b7842112ee106c9b588b3117222d445893710c321e544a7927d14c6090c8c4536ba0ee4dbc83b906f1db2090c9b5887511c222ac44d90e9155a11741a387a326be311c02289d9108d4dae83b936b112e218c449937503b22b6441a536b848641dc1a3936b0a721e8c3d48a1b0ef24dcc22e8c5f08994dce4538edb11454dae1a3907726ce117462f935f9b0e462609b82189db341bc83b936b26e63a448c385390f46286c76c512ba31221924bbc56f0b2a163c210841b225641bc83b935f116622e445a88b126e216ec2978795129e25dc93e535f856225dc9b5935ea6eb16ec594536ba0ee41bc9b9936b1d23225c431884d1d22324a9b9d369257a17e41a3935d10b54dc62fc88b4a6df234446c88a5112a23742dd845d149d4db683b936b8f4a14e2895c69522554da62fc8896a6cf17e445353658e5a2a4c9b2532990ea226c444932910bd4d7e837907710de23649af88dca6cb14e4928536390f2222c994884ea6c3176c250868ca6bf234442c85bb03b62ca29aec1db199a3e5a9adc22f04154d66485847f0b9e464a9abc7ad0f71416623f905917ad4d5624a8d988e7b076c13e83d705661cf29a9c5dd025615229a8c873150221829a7c3e507554d3646d934b910e2ce442e534991b2221459c885aa68f26dc3498549031e0a929a2c8b5123a20a29a1c8cb01f620a29a0c8b1116e39e499fc8b30bda22da99ec8a3114a17b473c533b8566247299cc855109e20bc7998814a66f20fc2938840a66b221c13d8844a1c32cec87053339b1e169424e80a50915468699285aca29304b40034bf98a562fe28a0d14922824682998c3a517ad44c607280ef012d3d3e898867b0cfe3d3c2de827d110d4cbe46d88d1242616f433d532da646217282cc39f20b14cae00783c114ed4ca61a38b3912463e5a993c86524ea309442753259c5e1522677c27d0d821ce41eb825f0b6a33ba991c1db0f214c869908892a37b46f44705319a63222d2990c8d1149a22c2977d2ef10694c7e4378867149a218a98ec8a5113a49b4445531ba2ee479483891bd0b760f5c43c8fbd10fd4c6644288cb1052216c07d8e22a62f44cc33e52db82de16b294dc89b25364b6a98ac8b9242221ec4eb8866a6274b6c44d5311915e22e44338ce910f54c3e47d84a3261b2424348530b82be24ba7a0cf4108260f7c2d5530982de3a8a983cc4718d545f615a827b03b2383a88dd11b22f9) (q (ReplayFast.packedGroup 6 0x3de467691e910ce21ac4fe84daa2fb22644668467116e2fac83e86e295230b04038933d10de236c45288d1108207642ca85d7112a220c90d827b04621c845488a5b0b8245f299ec42125e70b0403892d70b2a21cc45488d5108a199429381d90efa1e5438e89c713d216d492a8886a5af01c42cb86a5267a4bcc24d92d70d194cf603885970d4a0b042b793412656149c643933d19da1234433886310d63b0c1a384c7257a2bfa9a0c86d107e2cac00a533da65633b4433886510c6423c435532b8cce199441b42c18582202a963c6a709361d2c3468d81076a0eec8ec932a947b131c51e50a98cca26327cfd2c725993b3e85b8a76858301c49b9856f0b2e3e7c76782c1210e42a421081e8a1531a9c3a592fd1b01421e92a86a90492421a7d5c19103e10b068b982c09d9f3e7c03889e108423eac03fd37322e642a42b7939727263b3c9b987370b2e08fc83b856f15d21fb43f587ef08862a4c3d78aef0aa615541a1813712d6011477080450ade0714540862f0b6a0fbc058838700fe07cc3448d8107860e3c2db933d26822cd44634ee1914e22d459a88ca9d9f21ec43c887f110a3b84957845b12021fb40228ecea7274e4c9cbc86710da21ac4388861098e07142db8340a7271ff49c99181118e20947a38ae8a7270ad49c9939591963b362db8ecca7270ad457487ef0fe62bbc3668a81200216dc4144fab80e242a47cf93730ade21cc454888722e62ba43f6844315264afc09b896b1f56066c0778421008a22dc0328b350e6e4e4635388cca15308fc92a86a9210f0f141e08e670322242a7cfc07126e610847cf8c4f0cd61a9c407937903d307a44368849215221820f4d38f0ade421c0f4938d0cca42a4427538f918e2154854887e83d3165c2b781e9210d4e3683288572717076c09e938984562a6a0f4c7f916721cac50d81e8a10f220443d884b19be2ff42639086a6f3313c7cf93730852109c97780070b9a23ec3438e6703e6048401a8e40a6e71a942ec890b1ffd01c6038880aa65f23744528661265e1f7c3ec84430e02232445990c5166a3ade1588eb6a3bf49f44918c8c8fa3089c11a881482b71f447214071883601c40ad911323be44329b2cb2d168620c294cc6b5022a09347e4801b1d09477e0ad80712299468e29590e0a29b1fdc7e587faa1c3333429c4ad3a5f201b444c907d15a51d5e3ab87dea19743c4930910d1be601b47e5883ea14b17cc4714ed18be6235274bc01b23453a4635a83128f8f1f1c41f4e77878217a2709c5f31f6935be549936524f901c620d80708797229c1e5888a9ad70d1c09e85569a6721546b5887e95fb3b4443243cb9142429444e42c191be217486592b480e3108457e8e130b26056c2b7807111c622ac45c889b11c2449c840845d068e14ac3d48779089a01144808ad9265101c657e8e130b26056c2b7846f05820f2c8a68071112e14ac7484071a2e635bc03888711cee16e45498ad90f7a4d42038d1731ade13d48708d33116a49f454a80709a6734cc74b50e18b723a5e56c90e09adf21cc46f88a90a5619846b743cb990e364c8b9914d23da14ac2dc929923be4de46998e9711390b063ff8ebb26e645cc9c282c10cc244ec43282b515b221e2160d389100501c634c869b057e0f2c1608070a71308fc1a3938910e22194295845d053a4c8c1588b52a7132034699c52b1b4a1e8c3d386c10f5e1fbc5d28d330b454e162dc880ca6e745cc11f88b711be22a444c907d08ba2ab4295866126461e8c15893729d77321c8b98d9323da16e448080451d762244445888d14da48be09c8ee29d7716e48b98ebb0cc22284560889c920325ac4ec8137056244644804ebb8b7245cc643922f15aa3ed43ef83f708863aec457522f8b7245cc9088ac1100d47b691788b49b27321c45b8beb1b252bf67098593254a056c2b7937b08422bf49af88e31172226c42f8d8f0be60d1c09e91870ab2155c7cd882d2702233a57ec15b1c2647b42c9937b254a4d7c6c79381270a17cc2e591510b6a15bc8a68afd10c621347b58b5710ee0fbc089851c95fb17cc2c993810ade4e244338849102e0d1c09e8b5515fa15629c4c5f30b264e042b78f6b27122d5c1f7851d02261ff29c4c84b121e4e1e1248f22a70b21cc45b889920fa2174415813d057a155a9c0c24b006a044482451ed9c26056c9bd859323da4536330912b229947b62c9937b270217cc64392a50ade4d7c2da9299270a47b443353858b6a17cc7b59384a5334b8494c8f7aa70b4dec171824910f62ff49be887ea70704b44875381990e21cc45b889910ba233415e937ca6f74a9411f82e326bf10a421391490a9143d687a8a88a6472764022935e9f6b3ed433d52efa2c225ac0cd80ef25d7430c16d4e139c2620426b7c85d265a35ba96ecb0b03d1485e42e932d110e1cac59c4ed19152213c6b588789c27056c6624df39da221ca5ccc8d511a6231c83888b117323c32320c23f0e6e1902662c80916eb01b4407415b82b6202a599c43301ae4b723abc7690861056e408841b02b5186601c824b16e9056e2c7815b1011155e5aa8049045e4bac3bd415b8c3210842c7906f02b6155c3fd85270b2a1d5c43b92ef106a1c744f44757900244cc29386b10ade2ccc22e8757165a1f1482687df07de37cc9014b3390f620e411881d915211d5e29386b10ade) (ReplayFast.packedGroup 6 0x21224cdc86b10ce21c4477c4c718dd055e03888ef02ae21d446e88891336258c8528ae90fda1cb459c8a1110bd266e0ab88dd111221d40389113108e076413d93bb13363ae44168d470e3a1c04902499b911221d4423827b2226237442f822518b648120abc071229a28443fd87fd00e21534477914d263a35cc6b78bfd02ae216446d81db1dfa1d143a18cef0e02266a0abc15717fa09f490b8429084e49bc7b585b52292151290bcbfd0cb6485c2f993c3838a39d4574526f8bd617cc677872b269535ce3308afd114935be9de917315d23dac3f6915d03b64eda599d39d17fa35ac6b78661114a2ccc44e4d6b910621ec42588191ad621da6b7d39d17d235cc3968d6f10b2076c9374d6f97d235cc39693b72692494432d85f90af635ba6b9c2b504fa1d1c3ef87ed05d60f5c34d81bf0b6a35ca9e0c45f188945369dd914ca77f3f2c3fb53bd91b2236c8b985b91ed54b0629092c109154eee98e88eea77317e487053638b7e150c2a290cba15e342a5a9cb5321c12cce273936292ef44dc116881291df204447788a524262324459866108b62cca477c977190e23bc865886510d64794433886310e6131c6d050cb80e24ef447786b9273a432c0388977277a23bc35c939d27724eea477c0710a9a25dc9de8e0f1002201c24a8c8711dd383e2df85430a8a42bc097812d02f1132e24a86610996383a9dec977222633b48898c8710d647944339203098e1f7c221931ea777321c450889d111646cc9be53b9990e1ff424a866109954ede39687c50a564d229d9c12d127d4eb685793a9a35a38bc2d849778ff601c49db875d12ed403622d8e0e92ef4edc9dc897691df3abc4774e0f892a21ec4258eaf0e0d25de83680710a9a4edc9dd8977275a2ff459dceaf218925de33093b312ee22bc43f885504fa0acc9d4933b03b614ac39688cb0b7e383a4bbc9770b7e150c2a2832b025a40324bbc4950cc24ecc8368977262a19fc4eb8b3b109614ac26387d4a7771d744328ce9277308fc59f53b78a9a4ed4889886510d6479443388611062480c26387d91b3e1c0440b8f2b17e94ed68898ceca767208c40c881f2657125499553b19142227443c8837103a0ad45e58c7b14654ebe1258bce9c0f41b48898e0723994eb690a84951a654eae40c82b31029464699d882299d346cc4278879103a08b467446ed8dda20c2674c8a1113a21e4427881d19d227de4fb933a8f6b222447190a523221ed2666c45d0a4e33322a6c54d102131de35a8c76a74744f4200801e8a9b202c2a68cc4a73b08fc337533b83b608b499d5399916648c442088271f0a22522a6c54d263b1ac48f64c2f985e1dca7c2c235131525c60ec8970999b33347c25137844a08a440c49db914620dc4ed88a8a19734cc4664df38a4e20222a6d06f0a9a4e8c89b8df308424c726f9d06f226e37cc865823f216137ce8379137260a37cc865822320de08fc125939927394c1646788c7260a232289bc249226d2dd65ba84951da222c45478a6ca5f74bec451454d884215329ccc4950ffa275c3ef87e50e5a1b346758b39102915369d1854d20de4c74403906f273221d446b90731112149c68a87ed0fd61f1462381db108e08fc42f5399a73e088c11f824b2732479424a939ca753076c3c8872b17ed4c76909931ca74f3454826cc470fd52cfe21484271c8218e459f454d80e215327c2c5270dae247c2b9926d209a14bc2f58f84a74b008c05c803e8997132c4eb53998ff641b48379398a74701c433953a19072211c9958832a73f43e43fd4b1b81ae2c6a9cec8ab2366207443c932713ee34129ccd39910be22e4839882d11124e6e0ed8ae0a7332ff43fc87fd1eb6275c26387e5103e1b341168ce8a727149c626532b898e3d6a3afc8c710fe232c3af8854a63b21bc46e90631eb6220a979cf5b0ff9423e4268851211e215a96bc865114622742939362a3db01c43364f55a0e63d52038c41b00e14766433889d115e21ec678881ea2fb089c4c3517590da20c4430904310e1446e458883910f6410c45a4f19907e16dc4214ea7907e2d844194d939d4e22a20f4c1910d1d01c603881e91b261a9c24d874b26c21a342e389b71ccb02ec0608a8b09160f642904d9380e207a4210867680bf017c6ff467793e2163c2c9856f0cee49846c988a5108219a49cb4d93990e17cc580886710c621ac4308347098e0fdc0e28e650f7218ba580cc8719da364c58088390cd22272580cae5068e131c58082b510fd364e4458669106919de2c98c8713e2163c952856f05823c646c9911b243e23244418677038a45d288dd17323da14ac6b787ed219a2d7c88d4f198b8e4d7a647cc8f26c23602160d2a5047e10a42138007025a3c8c80c8549006a26da0f4c071058207a4353849b0e961a340c98a91054a030428f4a918e96126c6648999124a0eec8ec8a7683d310840f449e791b622a446a85270cca45f20f4ca91058201c44f385951e324e4c995939713fa313c0f44f19a5e6236a4f3c2c100e2165c96b85d710de2344420906313ce220a6a1c5272656321c2f98d43100e4c747cd83f71e32200a98ec839147a20d27cdc86325c24c1a6a1c89d11423e6c98e4a9195220b0403893990d4e126c3a5851f0e1e350c3465399a67a4e4a9cbcced10dd4e4e310886d107e2cac4e6533da6563c9a4fed32b0c42))) (q (q (ReplayFast.packedGroup 6 0x41824e8c23513a136862338da098b719a462d45118a223fea7f3d1f918ed3f6e11892909fab05dc7f34fd1818e408a345cbcf2091180634586009b0b1acc6c24f8d80223f52728c6671ca139861218e609a8f19a46a34f578cca3d5a7b8c5131ee13e1627093329ea70b2c91b413b8aea04ea7a4c42723dd3d062358f849cb71a2c80345fd8a5617f272cc6611f1939162478f5296f707645bd4d9184a236420b4c00d02d138c622e8a4c9c5b152c8b94d9387823f426a1c4611fb533c61808e2c92ef0b844bb4a3d81c2396222ac4551c8927e618f8e3093cf064c72d44c98b8e151207cc4c901f214124cdc4c716e105762df928482af01c40ab8e1708420572389d1f5112221dc41a8cf1103505760ab899b189e4c74038815d190e3a7438988a523c62344862866503811c4e98e81571336313c0ae89f900e23a744f38a3d0eba4c740ab899b189e05744fc80711d3a279c6c98712947b2194435886710c628f443649f9990e43fc46d49e793ce202c4fc8c871a86419457288929a873d246a149e793ce211274ec5c70a864eb42a2415d80e205743ae815713360574627931d20da203c6c9871310de21ac4338861102e21242f984c716f23e9a389d06d17fa1c4c86290631c8321643f6844323a9364e0ab899b047e4de2389c5f316be1fb439693cf100617cc8c8470388864f1a0aec1571336313c98e807123da171c2a2871324c21f5c2d685eb1e56428c676886b10ce218442484c7038a3e9c38093971ef208c42bc870302b91c4e2e3854306663d046278d931c821c4c9d88cdf197e17cc15a903f11913906836886510d6219c43088171062131c1198669086a3cfc3b7848d0e4e3a7467a47138b8e150c2a2832b189e1c4c21486391c8240243eb838b0e1a0fa46bc4713a76241b45af8bfd0fda47643b484430e264f528f6d33d2681364e6c98872988f171c95d85449337108462380711d72266a87fc8cd10e622dc4438899056a4df2648c2b515d2324487f4f0d884e24fa4cdc071188e1d740ab91ed0d4e2cb47868865106219a44cd4f0da63a47b40ab86a922e62d7c3f687211e1a4c1a9e9cb3910a14c1e452888310822164334827b15553c368f681570d521a9c98e917316be1fb45968f0d260e14ac85187c4a60f45cc5af87ed0e5a4d22786c8a911be2fac422866918dd311e210815723da1a9c98e807120da4f4c5088c4710ca21ac433887310e220c478686690381311e0ab91ed0d4e1aa4623887b056a4762623d31d23da055c35486a71b264ec48368c47255f195c6764c47a2e64c1c62390c50fe61b349eb87ec988f45ec15a92af10661fac3348c46a7af3114334883d200220ca983c8271046204c41484c70cd214ac98353d382ae47b4353931d27a6055c8f686a70d524c745fe90c50fda1fcc22186cd18ce4f5c43d88af2002207a9ebd31d02ae47b435386a917fa43143f6844318ce1cb49e787f30d9a4f5c35386a9109642ec42a53d788861cb435386a927b24f5c41353d9a676012459a887ea7af1aa459c8818a7ab20f4409882f00922cd2633d06d116e20ac5f58c66a65b2354332932ca7a741b4435886710e6205c4248871098e2de478653d1a3aa21629e7c89d10f2207499d884e9337266c43753cd876a178a9e5c66508654f260978544a3232d7c3f684430e5a4f1c43f919110a94f1e0278b3493f322cc4fc8d4311614b1e0ec8c4c93cf21cc0ec89e6a44321fc44293bb10ed364e44382b51b25428e85188650cd220c2851cbfd16be1fb43f9872d0d9a428c963866924414b1e43c883704624c9a732c49b258e1d2c346819315222d1c73282a499bb1fb43748cdca71b4e3444053c591aa211441586d511314eee2db8b9aa6cb1a94336531d82ae1a948f651d9a3b220e20d1c82f10aa068c40a4b7d96fa22720abc42102ad49be4918c9299d7275c6fc8ceaa42f15ec2bc8898a29b2ce442f502596722152734c3b50a850dc6452889d103a213c895888b24ea0d1c2ab415780e2055c1b88dc1849219ca3e0c89d20da1f02520c12d1cd1153e22d8a40841f41b4107886f10d621cc4248817098e17cc5bc8698841f41b410788c910b2418c8ea896f0e0d083e8368cb70be645343f6820f03b6205491f8c74841f1fb4221872d0f8a3abc8d4923f10460af4024844d0a9e083a65bd1a911990dc60ab807106e2289e12186728a9b035c5414371a226055c2a68a27102201c463b8b2d06e237044598867116e214441c881f04fe08a40f1871d0e0232da6e0c3710ff601c463b936500e231dc59687f904fe0af462d87f486e301c463b8b2d0dce0dc443388511072207c15e827f0452078c38e88ff19191b9e63b85bf26c64a142a1840d1af240921b8c07118ee2cb41b8886f10ca20c44248871102e34b422f822900921b9c03b437180e231dc596837110822164413827f057a316a1b8c07118ee1ad45968dc1105e210c40982bd1a5a012439583710411370613f8dc110b614ac32e872703cd370613f807118ee1ad415e8c5b105234b43958675044638f262dc2291b81289e4088c5b144e477e432886b2352219a513cc5b2226477c4599211116e214441c85f3144d477e62d8801100e46a622d8495098e3abc8d48a6ca29b29b447b88549ae722cc45b857923bd316e0ab8071165a3bdc9da881710ca21ac8f2883122fa) (ReplayFast.packedGroup 6 0x164c6e04b759002421c982845b0cc22dd24fed0871022200c0ab8299097e20043308cb70be61a643f691a90f8a076c42a42998ff61acc3878157053213c41f583dd10021acc84384bf1e0627f445788b910a222c45f991590fd6192c36085b51dc527f684381571e0641bc40084bf13fa3c0c40086610e3616544038495211e076c33bc7cb1326153a14cc6b3210e09240ab84bf01e603c407389d9062a0c6413c8299052e3c0c83786771172484442892390cfd27f6467885f248a116c3ea8711a4da20b233bc7110ade165431e90571db1132e0ab84bf106220e441e9247108a17cc34c87ed099627c462789fd107d132e3b488370a9e211a03fc80b0ff601fc29585270cb6195c0ab84bf01fa132c2768b45255e3bfc7858677188e139c45a88cb23961fb42218b35008a27649db4f0b89da2d1425f88a3116222044638d150fda110c59a804513b24e3277fc15717e2149c32b84bf0d7220047858eff207e403443f91a9111140fe9ce856f0b263aee9bd8ebb2101403632b852b0cb62ff480688cb119e345467787eaa01b204432b932a97df1f7c3b4854e8997149c32b8157097e13b45a28bef26e6200477f858f1e16132c11f819b1482052a785d03f1171132e265887f201a2222265c4cb27162152265c45b0996204277fc8d71102231c24a8f5a97df20dc77f91cd266d01fe40587fb02ae12fc07e88011e1613b45a2905f00fe20e443d88b7033634542f981370fda2a4c580c5790aa901fe0ab84ed168a3c2c5f884bf252e2c0411f819b13b2052c0008125147e2fbc01a89df0ce61ae41608fb900fd2c0641e883319da0ad496f8b0124ae1fcc79586cd253740044095297908a221c46689d9056a28cc02287ed246f110c59a505f81fa20047858157097e48dc43d885120be4a7291bc157097e48dc43f88551f9a076c9c4523781fa055c4008f0b097e4a74381c7030fd947b6716884aa3ab00b4003517ba53a4cb43f55107904a4e6c42b50ad930242b43c85103956a2a7a7c1c0fb027d3c2e0ab8f0b26e6473492b8cec9e1713b45a284bf1dfe3e0c4ec8045220622e4467917f1e163cb2881c9d9008a08fc330903f212e321c22587730d824a6c1a389bb2645425e2ca86729f0712fc7c1888910be2d7482fca9716713e0e5fe86611f0619843e290969f07076c425923f1eb53bfe41e8847222612549d0499da65222e24b8c3d720be19ea373c57116c21e8455040fd82ae47b437380fd0ff50b3e24d86a70b8e1a3207ec65709be138425f80fd250a25c446e827f139a007c45988a50d6a12fc0ee8ccd039a209c53d8859048601cc16790771ee20c624b8d2850cb6195c293852b100225c44ce89cc9657149c45888d52206224a4cec1dd199a2674039858f26c63e0a4cec8d71162224c412827f1c621dcc505899c92e307744b889cc81fb195c07e849b0d4e27348e68ec320ed03f640584bf1002196c32b81dd0a4e14ac5958eff230a1fb422180fd117238c444d40fd81fa461277fd1070b1e4d8c8bd88b51dfe225a883d1811162224c77fc69d12de38c2595c4bf0cae137c2708b2b139935de2898e84965714ac32b8df3165616d42df88e11eba2212595c775003d1b9e40586e70ff5274e2f98b2a8dcf055c8f684bf0dce126c353868d0d22274c4cc83bb0a4a0c1433849d393a6441c43c88a9056a17cc35187f30d9a345a595c5770a71274e353849b0d2207743468193054a03042da81d9239a170459588011aee274c43d888d11624dc415a85730d4648ec3f649d38f961e443bc87eb1c6221dc9b48a468dcf055c8f686e7102125c666685951c9d1b9e0ee84e109be12fc88989cd04fe07748ea880122260764666897113a61f2c3bc8e310dce163c2ca88928dcf393c37349d383b2207c458807310a22fcc4e98a908dcf48c43e587910dc61de43f5834726421b9c9734e4f881a00247404ccd8d6a0454126926d00163a1404c809700aa007c02181cd059e38aa4b8c27f03b233342ca89711dfe207a4b8d23112e1333613f81d9199a007c40f8e4f1dff4dfc4464e4f8eea372c2da9236999b1ad40ec8ccd0efa1f645678efb091a16d43ff86b5081a393c77f8dcaa3ab0774889880123aa200a91bc2230f9947560ec81dd23aa1f2c3be87910ef21f643f58e31262e007c2da9297246e1dd63588595081a1dd294bcd1510ed317662e88e29f07238413f8f82a52338bc2d6528593e2313c83b4f0590e621ac2f9845b10ea4794782526d849a372a923c5d7276948e609c8bf2a46f41348c251f9923e058a8f7c28313d147b63fd88010cd200528eac669274e22228e6c6a50b1e19b2871c3bb082540fe33c92111eb621ea77fc30b0ca92a463348efe93c72a444f142578b72095a4cbc669132d01d633480749fff02f481f40b5800202d25cec66117393ace2368eb289ef1a9c27b4c5b83ae316a59fc421167d017e000805e8c0318045c74e7f8ae649b2716c57921c535ee3348d7a942f188471647c9851e39fa355c41b142d176635585d916963ffa357c6af0f9143de4ba90f69f3719a47cd436f8ae60dba8d8d0f12471469633493c0999b199466651918cc24d5287fcb51236142b632c843282b708940ad50a388c24df2830c65b252d412600692d8a07f044c9235023a0da4732803c24321593f8e88991a4816b3f8c05a4ffb8cc6)) (q (ReplayFast.packedGroup 6 0x4a782c45b0d7246bc24a8889214a41cc78287ed088637c47aa882d0b26054a806c85f109e215424a845b098e3abc94e4c8f825a05dc94685cb0b923e22160cc8f05223adc160900d0d0a128c947921ca01b0a4477989b70bb617740548f89092e35a40b882dd01e6006c54542c19d6e0a4411f82c1148207c494789b7015235a275bc5c7251e379e2a480b10a8913fe27f88029b3f120c1394add8aee379a302cc871e5641b227fc605101511de24682eb05e209e427f84770d25181640387fd100201fc56e8eb7201a17ac30186051b3e3e1c65f85bf0b5616b421483a69b3f131c24a845b15e2367c3ef87d90fc6110c380878f166a26e407c804aa01b01fc56e8eb7201a17ac852858f21d216fc2a287d70b5940362f591cd22e6171c80685ab0b5a42bc0b78177122940362e385930992150c199926b120e4ae275bceb7100d3e9e6b6817a9ee30a0464b4eb79d6e1fb45364f2d90be3cac44d4f0b898e3e9a782d0731f4d3ade75b87f69a1f163c6874eff815209da75bc801100e19a475b4ed98462213c93a81d71b613aee9b0890695bb2b744044d639ac6271a5f7c5ed07ee36942bb8abe95bb2fbc40388031002495c407880b0ae22b748fc876a9d6f116c6224e0f8d1a4a4c3474dafa18e001a6b7cf511ced2fbe03f8bef19871a9472a84a10946241c6614bef8fee20445f7880298c348dc3c54c5d94ba08825f7c80117de201a61dc69d0d320ac4605c5eb18392fbe3fe849517de2bc25dcc89d114a21e4451884f26ce222c15b857326d92cce44e88a110f222ac42789c315fb04e457844cb8b2619d2206c15709c2137c34a908704921ad425f906f081a007c26588a51166234446e885911b616f48d387ed0fd6110c3608df10cfa209c13c8115063606b418a44cba10e132a4e9d2f91161132e4ce906f099526768ce885e899737cc073440da10e41bc0ab84e109be1a5412486b5097e103400f854f20ee132a206c69510021034401454f839a18347b8831b12864b2c5d0440d82ae137c12b908720de12fc20685271126215c718896f17e510360738857109a15cc22e90a8841f083c3fd4299845636c212bc5950531083e0ab84bf0fee083c2068257114a220c46e82b50cc23d7434e85b50fe61b342a788db277a4bbc3bacefd10b1153e20682571106055c25f88dd114a19847ae85b509c2137c00f86b10b1e153c3ba81530b322cca206c6a7191d095e0ab84df097e1034295854f230a1fb43f584430d82267411f8bcf13a62bf471882571169274e11f8bcf113a22a444584e715ca4dec75c935c933b1034295854f02ae12fc8c287ed0e5a14ac32b84df133a274c5bad14d1111274e25f91850fd61ff432b86c107ae16d42428b3c933b22146b788e08a9f055c26f86b10b1e054c14c8e0f16662382206c15709be12fc20691850fda1fac2218a930d82153c11f8bcf133a2bf4718887b117222dc330827d07ae2e942da89d311692bf644c889b10ee198413e83d7174a16d444b89d3a6be42bc59e499d913a22a44e9888a8a9f10340ab84bf0a9e46143f6872d133a19848948b391111267607387f88a9f2bf4455440d82ae137c358858f02a64e7414c8e0f1666267214cc6b1081a19d47318e8084af4dec75c8b3e841f202c3fb820f26e6126c353868d0d22394c5ac8d8107761cdc3b1420f82ae12fc107887b1162345497c87ed0d621cb44ef93d2841f37cc107906f02ae137c27084bf04ae0a6440891850fd61b042a78b01a33622022a7c23f003e09f47ae90dd0b6a035421381b7037625ac8ca90f4853341bc8bd80e710be01b442b4257841e055c26f84e1097e1ac44ef906f17fa1a7407387ed1096007c42f84431eba38c42da87751099083e0ab84bf10f2228c107937309361a9c34688a90b6a17cc4a4420f82ae138426f801f10f212fc83788ab25f63d7435885b50eea277c96b40e783b630ea06accff121d01fe07e8157097e01fc12b92850532035446488a51166237407381059302153a073c7730fd62cd48d38eb70d39035603f80fd0532092412b928502ae12fc293852b09da035445c88ab119e235c470845b020a2fc462e859314822ee4605894309e203cc0738bdb06210416124810481ab03f403f825705322c045ba91df02ae2fc494284ed0a56195c25f8cc5041e22dc90888b50be63dec2da80d5167a468447685ad073e38bc510420f9002055c25f91a910aa2fcc3f684431c6222449d7820e960303f403f82570532149c3598c610e1e2c02630cf0310d92c0607e807f04ae0a64580852702ae12fc78188b110ae231c15e845b1466428c3f68893088649b43b888249603149c124815709ce228c082c5bf02ba163c2a184f11c1e0ccc0798943020927f66d787728533095c9428831107220dc41e9247108e116c24a8eaf197e29b212bc157097e0a64452886f1082421c46e8661099627f499788db1b824dec46c893722e6095a4fed08711ba232445286611166116c359807307f623442b7898c899721bc42c8c61234d0a662659087053227f44338f0510c927f6843829902ae12fc4fe8b75119e238c85286990fda110c5498f2d008a25ac09b8b0096eb055c5f8908709da092425f88010cc22dd445788b7242217cc34c87eb0d823b8c33f8ad50b6a09e445a929103e12dd68438b75196e37042b78eba996f) (ReplayFast.packedGroup 6 0x221c91088809b673c644224a53844a294a6cac85710b616dc42e4d4ba35e487c8d78b7107e934b654f92191129317e7ed88de985f220c84588849757216c4258f0510b92a662a18693065a241a039c42100e5266e0c781348f9705dc8b08e6f0b5a08641d281bb0c391bfe0c881348d5b2aec94e467783260aba303d30f1c1d175e5778a808ae3367c8b2407380e6200a160c6ff1939090654c869a83fb352c799407f9dea09ba039c1fd0582092403f828500e609042eb906f0d66181c45288c911ba484c831845b086615c44c082b10f12365418a4607900201cc30388c70a4e01cc46382c103fa090433b8961190e42a2303c1fd0582092403f828503e609045e680730bae41bc22d8ef504ea09bc9d282b124da15c446b8607113519de2ca871a8c0f149c2b9898c83fb01cc16082410bae41bc03f81fd20ee19dc45288c91082234446c88dd242616ec33d91910fbe075c3b488590f9639841648c5e879b1acc2ca83fa83fb0b0412080730c42175c2cc899b0cee2294464884111a2484c42c845b03ae3cd439587730f121fac59a83cd14da133451981fd1756181a33bc801100e09044cd80730582175c4088809098e125435685270bae41bc3ff926d185e1fe40eb8676985f4f540828772933743bc16047119da229b2120c0731336090498291a70e222042120c80710020b0403f86a91e524954485818d0482266c22d86a91e5212342638c2f049a180415892451c820934263845b248a1fb43b48443152639847498c66985f116c3548f29091a0a2c189831b056203dc2638ad72489266e03982c1189e25ee40888ef998a202a3e5c45b185e2cd2039c2c100fe01cc9c18bcc8e23198422d849508661d9438084c7126d15c63308495098e0576547869c80e70b042b8807313e2444c03f815d0e2222944508837114e213c0eb88ee8e2301cc2c791130e22232441e88cb1f9a21540eb8d2d044e1cac77580491dee208a388c80b222601cc22d87110f9625ec936849508b604147578773098e266c8e9497b892a116c0828eaf0ee6131c69092e68f97116c039900c8e232374423907311c2217c0eb852b0f961de47aa8df10e2105762c7815d1a1e16fc6d9854526c61f5c8bd832b1fde3a8c4bd4b3b83ae45f24bdc01f000e0b34967457190020b044f88571100e116c8899173098e25ea2b8c8010ae2201a320c641121d15c62b882c100fe2cec158890f259e45348634b3b892a116c59d514d8152363a5a9c24d179d19062e492d48ae30b044f8881085830b0440144ff88b6220442b88d720ca453441242c1900213fc2b893730c820b04837880708b62d4c408849516212d4e22d8b53172a20425a9d077118e235c846849516a629b2754c88526863aa285cc8d11102235c4698579038a17b45b445718c820b042b89305234e16448b984c70d321fac3f786c115de3b8c44488d716c2238a2b8d1a100fe13fc14885710002128c4858129241515c616091a109fe01fc1489247246e131c32090b908b647e43328005000241dc77985b516b2482c09481231f124f3473d83bf07760ac485b82dd248a00743f683691616110c2b885310ade0e12923d1a109fe01fc1488641096e0b0411f81f10252048c090890b1f1239ec13a896b1de60ed415886fd090e01141dd923907da46a41a1844d0eee110c3d387ed22e646bc8328f4520c5468632082c109fe01fc8d0906f0b224c1435c91a724b242c424a867b0fb21c049235259847e37fc54487371d4a387c77a81ef04e9491e263929ca48b131c8d7523990f2228c4548ecd114d477e8b9869aa353116c43f88c7272a23322b8c665089214c483e85710afa22528d0c42900fe13fc14886410582468485c91a90152482c77a81331cf606441588ef3091a47e4332923708b6131c8ef523791924e3c46651f991a223542bc8ac6a3bf10cc3b28701235f45cc35051a9a4fe09d4008800d1dea459a8d0c23f1bfe109c87a464180fe13fc320890f20ab05dc8ce90550c16007c056827525ee39aa02ec2d500ba27628cec60d02ea4152320c2c100fe13fc4878177233a1ae48d081270c82053c0db81b916c5469e97d88a4a34301fc27f82c1121e467435c930520de05dc094864125ea3e242da8e77076a24ec2f58bf1091602b46ed8b6f04f242c433e87d90e0229b28cec17700020a4473d8275015223ec905916325e945ee2e98b64a15b003c85651598a8a151c1df9167215b00342f24c8f825a4c0a160c07f09fe323c160858f079642b28a6c49515a142b6847890f000a04b44a0800f22860a3c0548f8904e205c416e801b075642da847c00d025e250282bce6b1cda07cc09793a524fd403642f885b10b21254757899a96a71fac33090ac8797163c50842c1991e01fc27f82c10d72277c1e58ea116a6228443c88a9114e22ac26385b90af23c160e2834096a72d4c4034e939c5a474a5a9c4c7219a1fb422191730796131c836900d1e0a1dc482b881887971ae412584cb190e42045a988a5079622a25a9d1730cc23a4c464887f119a232c42a88910a560adc1a3857716a53a4e330917314da3a4c24a87eb11b6237c29590ac9d27198453684c7092a1fac7499258991f13fc647858f0b7e4e0c2a24c8f89fe01fc647890ea0bf092c81f505788b6131c7858ad10fd60414416503f9cd639b40f9812f006a)))) (q (q (ReplayFast.packedGroup 6 0x1c89d899d229a0ac416682cb003e0e94850848b127616d413385eb07be148408a82fb274a45140f989d300ea20d441f8f571081274e4e988b2a29b10a4213800700e63f749678b6f07764a1a548c1d715214516413882b00da209289dc59707f5120e03983ff09063f441d2864125f23f727e8c427085242848a6848a8907190424e91511b1e05bc8b19165090649725d6c8b911ba238c44d888911c2468442f43ff975a01cc7078fd120de20441ff899d2276164489391df0fda48dc91d513b933a41bc40884270852001c0bb913b1bb60b742d98fd509124bba89dc429084e431c60e8b6f091217ac13c90a10b6a19f43ec87010d36449e90f8fcf056e48821ffc0731c1e3f448378811175a451425b8591084e10a400383ff056244ec89343ff8852249c244848107fd249e13b8171024a3174493821887ff109c1b3842922e6122c05492d122da0fbc1ff801302d609bc13c818f21ba05f43ef87e1026e2a4c57792370c524afa8a2c0731c1e3f4440884270852001c0bb914505621bf41d290a10b6616d42f5913b0d361fb43f58b0b0d821f1c4798b019602220a910c06d110145162148007218e2dbc0548489214219dc89dc23f167e165c75c4fd180e63f448a88499084e1204487816b025609d44f38a20a23349ec8a84fd180e6383c7e88bad22320ac4487913b05ba434409691732442449c34d9385223d44ee0398e0f08520ac4487842706ce12dc37e913b01521224133916d07fe004c0959145144216d4893d1730d361fb43f58a930d82440489388f3213144ee2148e0f091642bc1ec8397227600340b5812b04ea28848b38676a277004c2f285490a3a048c0608274a233109c1b384291fa212dc5d680731c1e021400393290152122488c826f02d605c4009801f07fe45b288cc42704f2446415791e70cee00445105119825a3c3495285490b6a4464990913b114a236c42c92a311b14c8643c888710962214951c66126422e9289dd119246e4a8c99082b7227619f2951c85d22524a8a88cc8dd11c214ac88c5329891635b413b90af02e2048c00f8549072e1792042c42706ce10a403980850152122448692d122da0ffc009833902d604ac13781930a914b468c591d1048a387a042c42900e6122c13b890f02e2049400f8c5d04320f6403280850a3946861a3857723413f460398fd1093a45446c792d09fa310a42138fd1015212246c790a09fa301cc3208427067210a45d6848b074a10446d78fd105ba430c9778d8f2647030428e4fd1a18e41746b682770b5224526d7c6fd1b5d2f9e2a381910a852eb60398e0f263a02b45d6906f133a20447e88be720ee45cc99090dd0cf609e4246842916a24acc1cd800f000e09c413a81230562482c34d87ed16161f140eb87c6a6431f7c3ec8a930e02440485bd1730db94166056932316a13f460398e0f1ad62eb400d80190c3a4164693c0e5003642dc693851c933b267442c4d6b884e02b42148dae975b01cc707931d1fa202b49909173175a0ac4072913b1ad61a6c3f687eb15261b048939329264642da994c48d093a4544578867f085200fc84c8279025e07da5d6ce0f263a02b4214806701ea041c21382771ada001c8a8801302462d441da8baca643006c00c861d0c824c840838d8f25b6004a7e8c01b00e6042c990800b265244c4077824b01263f442148042a65301cc8eec10b015a03d46b6915123ba4c8e28e83af25654c8600d80190c3a1904208851d093a45446c792daa63b02b400c82d518ba09dc6b6842904e2015c8a8842721be001c1d381252566066c00782ae9c1f1a9c24d874b1c1e241c1dd851aa173164485c88d4a17f42fc43649d19f9a27427bac841108e3dd441f5317801e00342f4530f95262a82853c8dd10be04f48535307a6ce229297dc3c10bc94be616682cb003d4bde35486011e514bc654b8bf4a04b21ac812887e96eb2dd443a4fbd892a3ef2977d2f104e94b9e43c8911106d4b7e96f8892a50323242bd9280a2332374444889b21d2238442f857b15420adc88c52df912a4da4769884ca4432374444889b0af6488236ac84b10ee2064440883303ae1b5296cc49516354b5e455882d108e235c7a0889aa57312544178b1b102949ce3ec870123e141c6837867f0cfa46f42dd90709f7b49cc7de92b911012c6e58d8af092b7256c53152b98cf62bc493985bb107d47c68f8921f0d394abe957888b08d2206a957c46708da207294bc69b1e6249cc874529390be2bc44174d33a6a218a41fb8d33119d4a469a688729dcf44ac45192751dcd4a3e4408b3910ad4a361048c7123c14a1643588a110fe208c41e827b1a8d49ae43c881d045a213a389c71310c546be8d78884a4b721e45298836a4b3165c33952479bd2218a922cced10d548de90b88db0b062252910c8e1108e23747ed885ea427238442388892086238a8d7c8cb268630c428451a1856e422a806d17311a2220446a885711260adc2bb900c9e8b2a4c5778f4511063d567aa88d8a323496c454517d91062be44424f6d8b6a1a1c7b650a992ea231c46a88d3112629e43f38de8a1174464537500d91a2234c3d28a6e985f45cc8fc8e93185e47e48b98e931a963cd63f78aef1e6a3b4c7aac8db0b6e2d8279aced311b13bde4418833132e2212749c82f10b6212c821885c9cc31a4c1e189069c83) (q (ReplayFast.packedGroup 6 0x2b4c5dc90951d0a4032530c7610ade01fc02080731cae0b7c837842902ce19241ff8ef721122b1c84a90930fbe1e5488a894f20ee0e4c0de814d170a09e43be867d14c2305c83088d8a01b220c4198885132e212a77bc04100e610a403f8019003a1ac463180651e91059e358851b22a2059c0e5865113ce09ba75dc80912c2425477b8e858fda1f7c4798f870d350ffe60e890c8303454428d407f85be010403986b11ebe1d840c089df07fe18ec74282dd0852146c24c849d1cd601fc8b34e858c76006c29b861f01ca415496584270a3a39ac003930922a10ffe03980410d620b7c0c089df1ebe1d841ff840b080a190c00f8e6b015a062c13a849d1dea48721ffc6b107fe0b7421487150a36194424c849d22a224ce0c8916687ff1ac475d80ad0e2a09c46b682770ca20a3c8a8893316a1060603980411ebe1d8435883ff030218ec74282dd1d7703942914e8580e6010472b8f5f0ec2060431d86b118c64c7400f83e52582127408b852283030ffc039804105be3d7c358818105ba039429182df008201cc72b8f5f0ec2060484483ff05ba039407782b10ade002c20586430316123424e915125b610a45dc8ac70086024c84a93990fbe1fb494b418b815a10a45a892b3074e16b20c0c0731cae1ac4631931d003e101475d865103a2062c00681811d093aee2028e57263a1ac46318ad31b1236bc33b8e85822e09d4240851c87ff01cc0208f5f0ec21ac41ff863b2232146a1ffc0730082395c16f83ff0e2a3a12748cc1707ea0adc9344e8580e63a14202801e9d0b01cc7af86b10ca22b4c6c4867704de36be5d78933000a007c5edc36724e12b4e8248bb287ff01040398f5f07fe1d843588dcf00e6042c88c864692074b7c43b43ff80e6395c21486b118c64c7438a801f00ca101411083ff0ca2052c4f38b848f8f22e445588dd11ae3d5c44d47618392010238ac1d10302062c1374537803635ac30f450d80922062241c39304ed11ee0028c9c889f1ebc3b943ff8a424b0c08b80c104e10e4e214817112190dc62c7896285bf010414bc58f0393258c039408588aa3d22020c073008203f410787f70d2a0214206908702ff21b4437887300da21d2042c07301fa083c3fb82490d6a055c27084df097e27c41c98f23246e0dc404291731ebe43540bf81c9037e3a4415886a30fda110c549927d2462240c8e18c9327a107260e488b7116a16e41a041c9a2e648c483d8d390fda1fbc2218aef231e240a0bfc3710cc245cc25b9237029a09e414b817f039206fc0de82b10d461fb43f5844315261b0493e923112062e9483d41c98cc2072445988b721a622d20e4c66122e648c483d8d3916d21fb42dc81618886240a042c08502c207240d690c30636044c6c741c9862a0c4c08981af0352363c2d6416185be18745ed8312810b250c14b839f0b9205e2020c073010a137c27081610d6a0104286849922a2007c0e48316808301cc04284df09c2058434a86b5097e3ca4020801f234e26747a9881113a60ffc8a28df10ee6286c4c08d7b0f8d0ffe2cb8c76808301cc0b086b51e5202142708695097e01047af8f530726113c8b99113246e2e7c69c87ed08862a4c84c927d2462470c24193d08727093408a800b1d0902fe12681151d09010603981610d6a19047f78041179a09247a9812f203a07cc00980bf0635010603981610c823fbc042869500160bec24286411fde137c2148b3d0082121c6c7811301950bee35a824d255105860b0847b0109065e0b78d8f0b610586039808509be138425f825108de0ffc17d8ad320ee45cc6d7801f20de16444e981971a961fb43f58b0b08861ebc48185a10b46058438a876120ee0e4c1e78537201936be1ff80730d4e35de2cb866c95a7021425f83ff05f601cc5d691a710222b4c4e9899d253a1fb42218df1228a2cae125925895a726748d3906f253a1fb43f58b0b0d821f1c0eb87c51656220c46888f511b50bee1ff8085097e0bec56989d3102224dc3f68b0b08862a4c91b924312052b4e04280730d4e318c5698072975b1a9c3034903914e2364718889687ff01cc04284e1097e240c5d683ff089e45cc49b87ed08862a4c91b906724fa48c48e193d115ca48625d6c90300e60214569c4e109be115437e8f48920701cc6d3808509c212fc481800b15a62eb46a587ed152644046d78737049635da6d7c7eb0d821fb4549909911e624448ae4da78d4e3aec3484ad389c2137c122801f05a60352481c073010a138417d83ff884e10a42438485000e24ec6ed90c685f701cc04284df0852109c2438dae810b01cc707808510220bec1ff86b5246e165c1fd89af133a41dc2c8906f120623447d98840920745cc2c8906f15a620223d4cbe71206150a042c2fb00e60ffc707800b010a12646d382c925321ea41248f2320ad369e0399119010b01cc1ff800b05f6383c04282c92532243c9c387a8810b01cc1ff82fb096e383c04280730852002c94c806716da243c99493a50f52092480c47a9a2261fe44059173246e120c84c8835102620e43d483471b4d120e0eb8483116e237c8d188988907075c6de880c810b10a4121808504321af42138007024a414a17dc3ff00e6383c24182fb1022123424c915122320b34165801f056241bc8b193310b6a17ac94542fb80e6383c24191a710220ffc35a8429084e) (ReplayFast.packedGroup 6 0x422a24ec427085212746c145378af237f224ec01f000e0e940bb81270a8239ba1d0c04100e601d416982d505623cac631824524ae1a9c00f836f01ab16448b980d486df0e94487893b0f9617ac2da80d581aa0b7e34d87eb0fde1b04577867d21ae05841408ea7108905868cd888281ab237446b88e31112358c423408383ae30e203ac0d5010601d492b836f133a42c489382df02ea09bc2148427000e05846098c1c86df035400e808300ea01cc02086a70936383c348868d0c0e12fc1498907096e075420383bf072606f40a6800506d20e142b78c2e86a310041a883a122d90356041807524ae01cc0cb899d029e42c489380d505bf41dc2c8917323be1fb43f7911f0f8a2bbc0eb8ea681ab10a44868b6f02ee0584093408380ea495c03980410106006406a82df0852019216fc019003a3d22057c019003a05d42138277015e4b42101c6a709361a4414a8907080e1d8a06ac24501a9020e0418197263a007c26f84010852019462e822101524b0c0a58b85055e49ec28e41979ebe383a041cc631d720914353821904364c740a5801f170a015449384df080209e405484810cee14748b080b10106164485c838722e60d0c909867d0fbe3d143f0407580e601042c9829705be01d403982970082164c0cb836f029e10a4101436f88520a5c98e806518ba3d249618481090e100428e4197832e01ca17fc87b109637c440c42fba15a19da0cbcd6b003e137c0cb407580e60a5c020859300ea0b7e16f80af09050b7e160817104de09dc0b080a90cee151203ac07518b10a5e24d8da680eb3cac0a785930d4e01d400f84df0852080c0cbc3a51fa212740cb915084070a5c16f82fb06560ccc2a08203000d0bee787854685bf3c3c2a24297852e151c2a190ad23cd0a5e1958333000e05842a2820382fa17920b0c7d71dfe479a042c13d00ff17cc120407589c235ac8ee404180e60104358807501fa055c10787f7097e137c27082491e061034433886f10ca218c00f886d08ba15cc293854f257a30ca03ac07300821ac403f8075179a0a1412481f3010a0b24781816103934e940b3cef504e9058600582fa810b0a1447c8315022a4e9203ac07f008201cc72b86b12226021415882cd05920b2c0b0800b2112080c00f8f5f06de101403a860b15a60b7c0e4407594c2059c7c3863d116a216c03a882882c301cc358858f003e101426f81c902c22f042ea85e122a2044c70c41c9880a137c32981cf05fe45442904085808201cc72b911300fe021400e8019199a0a5c96b869506de07242f5860d14c2059e83b81670c3e4e648498795129e14e493e41c9808201fc042829700e6007400c8ccd1cae1a541b792d7039a444c35889630ade3bdc0e485b50bce0c4c11181cb0c7a14dc322813702be06f231ed08d0bf24e622f3c5b504f2179a29bc16720ee14dc30f939912b6424a2f3c5e726dd187e45888d1107e187c42b453791b222d47ab88d28393073435b840b1fde04061c9826e810b01040398e57222601fc35880850bd6040400581c92112080c29b801f080a0f9430587610ade18cc31e80b125923fbc1898223039609bc0af864506df213c41b81d706dd191683b85e702ce1ec42d19077182e16ec45888d1107e187e0eb90e08bcf41dc54985e712c242522f3c8b1112623448e388568397420c46941678bce20d2080c0730d62163c9b1861f080a137c0b0810117823fbc5c985e082c31ac40e791510a420c2c3374085808201cc72b807f0d62021400581610392072c1018f5f0852019c5b6801f05be36246d781671fde09ba1b7c89d114a222c1b788a28bcf22544268997112d0b7e20286b115c602c48a884270a420d9c08992ed0025080e7f384e1017d072e9658fdc8393090c63186bd0432387c52e416180e6021472b86b118ee0fec7af842902c2019c5b6801f080a194c32581cf0bce059e213839717b505867af8d6b003e1014569864a810b01cc358858f010a102c7f781611e1e30d20b0c40b1fde17542f0864522a2044c0548e2b01950216329864b039e17848a881130a4901fe02080731cae1ac416f807f010a277c0b3860d036a06ec0d7907704de09e4735840b0932146c25f81c90ade05820e4c6b10caa16d40e4864c82cf01cc02086b105be02144ef807f1cae41bc0b381ad0366072c2b7919d20ee2b1c4818bb912961e744c9820322291f1e735826713ce0ed4245464da1d21f1a0e5cba10c9a39ac7c48ea3001a24ca0b3c0731d0a09e4735840b02ce12fc0e5856f1dee41dc0b0d183158e44548f8919f02c21fb20e5c0731d0a39ac20586b102a6072a742c27104de02a40578ef52415072e03986b10ca6192c0d481cb1d7636248a887628393240c0e489610af623420e4cac7233e2032042c07f008201cc72b82df0d6202142f5860d036a06ec0dc8e852112240c5dc81c914c3258440441c9958e42543f6869b222a487c7488f56810b01040398e5705be41bc53084bf010a0ac40e4869d246a1fb2806cb770d39021653084bf00fe01040398e5705be1ac4336856f1dee41e403f8019003a010403986b118c6021277bc1750b5a3aee77f8bb29d0b318c1108b959c3e09da530c07f008201cc72b82df0d621d842b78a6105620b4c8448e850c861fe477b8bb9158e2e5475d4ef7803a00648ca890e9d0b0b4c15890310b6a))) (q (q (ReplayFast.packedGroup 6 0xe7e214861307fd0e4e1cf8429022a01041c98d6f12661634241895b06aa001c4f0c3810902374430d4933822a0e7c1c98d6f126641bc8678591091a265e87b867a92c32ccc41b49338082120e6b58e21003d0e4e1cf84290d72010449389330b1a19bc4ad8355000e0e0430d91bb09060e4c054826f03d6479a4adc5690aca06e430d49339266109c1b14933882a0e7c08a89270bbe10a421386eb8082001c19e86550c36120c1c991bb0152122413783c30dd5249e21480411ad6109c00386d58daa30723e5c3630ec346d436ac615003d0e7e107839e8d9f22a42f788a68d6f0adc120439f822a0104214839f0d6e163421380070702186c1c991bb04de0a4c73d81348703159c0a181250702007a30fc58d1c9a051430f46b780820e7c2148115082a109c1b1833d000e195430d8483072646ec2448e611cf61bfa32ac56d236a04941c0464d828a29cc30fcb5b0432186c1228e008ae315c40e5861f0bde22a20e5c88517d2072a30fcd090bde4f122b8d1910ae21b5443f4571900e2fa40e59257190e4f1488d85111386187c6a487ec89471284483890b094623ec0b785708a0322c428088568c8b21e443d887f1066212c40c84c714f5190644e88a10a02213a31ecbeb247a2112280c4c70a01187e458906510ae2b84412439f976217341cf86931702122a303c5cf0d2517a643c854d910222142948e408a23213c42a884d10b6215c2948b9a8a031afc78544cb95d6225a206c5691d5a159208ac42102290e862c3914922b1045608a86b907410e9e19180068743133c020417f86c605fc49f41158082161c08a801b003a065c12b83591fda0f7c7dd8333121e241c5c2431787ca0f842b242578852109c31c8f0c832f159c1f48568822b01042c38115032e3adc12b41978b0e083c0ab80a9136e150c0cb869284af181c2e384c904ae1a243eb8d9f0b61095e2e38cf50a86065e1998906822b01042c3820f032e3adc08a420fa4f6242a0cbc42902ae02a44db85450a862a64875817f8c7215a20abc48b15160ec473441158b8e1324865854281fb0d1c6e1407d8fa2072a03ad369112901062108073008201d407e8157041e1fdc26f86b50492421c12b84cb081a05fa03ac073008201d403e926d0b2a393c26f89ed1b0901f603980750d6a010403e8bcd050a09247a9901d09960c6c0f98ef5022a4e9413a407d80e601d435a804100fa0b34165801f09be100489140af85960b349d1407d80fa01cc05784e100ea1ad402092f709be007c0cb85df0cda19c4058824d00120c5c2138c00862f14441c384071fde0c5c080c1a904dd02be03a807300821ad497e8fef25ee10a403e81970b221a547ba8671049a02bc033848d16da146c2008101003d0ca68a2882c832f01d403986b525ee01f40cb84bf0d2a26747ba91a70ce20934844914513a6117c3678d7a832f01cc02080750d6a4bf47ee40afa34e444c84489d3228a153433d407d80e601d435a8c59008101d603980411f8a01cc03a807d015e0ac41948197074203544ce91f922e6477c79a816087431a9c24d82910d21065e020807500fa02bc0cb832980e62eb41d08329074e39ac2f4800d261224ca1d3c499073e2d446ed82dd036616ca1d0c6410652172c8a88f8902ea16a45a882dc8653430c8b192d305ba454421483a716a102be03e8075015e3a1413c82911cd62674858906f065247e486e87d90e020d4685b8160865342c421483290b6a2674893867d0fb2109c380800718161a6a194c42925aa2432057c075008202bc0cb42df91b60a5c46f42c18406221214bc52b0b45080e2bc8a80832f164c2148073052e243c096915881ab2374471888910be238485b8a951c5902be320905c80fb01d4039804113c208fc98e8bcf20de02bc15882d30dfa137c20080d5096e16441a8818b047e477c3f586c121ba19ec13c848d03e207cc214851d0c720fe403e896a8317235c47188891d9a238206ac07309be08fc21383a508522cfc48790a102ee1f1c0f8827503e60484240896b00fa1472057c073008208fc5e789e10432086c7428e6b051a12642038ed71d4a07d402a807d0a3a137c00f918b015e0ca41cd85df259101d603980750562062c92b820301aa1a9c24d8691032e0a4c09a90d1121d080e03980750406062c92b82b1175a267430682c10a022022160c2df197e337c0eb822b1d11062e1018075056201cc0208593052e444c306818b0742477c24687eb223e127436082dd003a06cc9c2867d04f23a8c160800521a20da4977812b0152004c20383330709062e158818b218616d46c780a90c3e4bba0c5c64105620b7400d84e1015a18740c585b50b96454494f861f84f22f3c33e82230fbe1f643f287210e021b3434d8cbf19be2aac6eb81c510b9183646e888910be211c852822b0bcf075c2eac13d0481127627080e520b10e868ef87eb0d82451a1b7c2792019062e8b191510315080e03a82b100e601041d082032226127406a82d505a6007c1588427074a0dbc214890f042242842a7c1770dfe049a24ec07300820e841019113001201d416982d50562164c5e78211093a153c00491df0fd61b042ea867b091a007c26f8401071614741f092c3091517563f687691f2217542dc88a9116e35ec41545d5914e22d46bd88288a9f237447188e1003e10042bc838b0686) (ReplayFast.packedGroup 6 0x49c0c781350f8e4b4a2cdc1150086010410782cd126515c6425885f247e4a4a107c40d145624f42b34043822a0104214890f000a1bf421083030946083c2c3858d00160d8c8da856d059a02b407780e5026e049413a8279052a0a44021420f822a010448783030946159c51582cd015a083a251c1bb0c35083e0208115121e1084002830312b60d8c1a186fd056204dc092827504f20a4448384a102ae122c1c792572472083c51c82230946056c29484cb067e32e42f781d7116e2fac8d486e2899743ec749415b82b6216a251cd951b6615c40ad81d70b364ba219fc5a125621a6a181cfb726b205dc3498275015223ea08ac421022a330c21480410b160cfc00d801d0c1e065c4a3856506ba0f6c0038c1d028a04945c282770152128c3598653060619ba251c2790686162c38a8b4f0bc2321c24190710fbe1f643b487010946227445088791386213a251d06f190e10d2241d073119e22e4444885f1d82112219fc4290082162c19f86b3121e287400f80ad04e20fec337824d060a3e8a19fccc3085201042c5890f000a28741c0801f0c1202b46b6827104ee04942b48363067e003c0648a8a867f0abc0cd909704960a1e033892084af232c46f84cb11a504562108041022a4bdc2148257050e0cfc251890f0906065c2c6861f090209c2241c00514064bdc5c28fef0772187c1c9c3591f750cfe00e8f510b0e065c19f92fb0a8a150c09083bd02f638e219fc613183a26cc1ae8006850f095c020811525ee3d44214828725f60e4c19f8005090616341b1861f0caa09bc0da861a89072784020433f850e010408a92f70852095c7a892fb07261644837848d000e0cfc2c6839f932e433a19fc59120de256c1a18355190e0cfc8678b9921ee2c621c9c5870a8a150c4ad831d077a001c7f78ba8850f095c020811525ee0a1c6b78482850f120c2e48fdc84af0454020842903960a1c00d801d073e109c00382570726122c05486450b1a0d644a38197153217ac31c8b85179a09e42c8906f124e29ec5cc90710a521f7c3e28b0b06f614cc548c57f108929ee46b88e310be488c4234927919622d447091bd226919160e585df067a187c5c2826f02d6004c31ec3c307be0f6c2b6461fa19e16443224393803a0f941cb83e114e63fbc745856c84af109c21480410b0e065c31c8b8504ae151c1998fee850f04542148041084e249c00383930c3e16341c0861b237606d41378285050e04d230fc1150396249c1c985df084e10a420a83630dd50e4e02084270852249c00381150396161c0bf83a102ae256c1c08b530c3e02a41a185eb0c3646ec0da812b04de004c13c83330c7a150c2da906d22260cfc1c9889d114222ac536813917490e4e8898393174a1f7c3ec87690e42110c3808a790f6629ec4579211103e3ccc41c4a7b898e4f5454888228f6748fc99c4393a0e622e442f882d14f6211a19fc8a7119622d45ce88e083971aa4794411588420e4c00e801b022a01040e5858d06b2251c1ef833f121e00145018fba867f0e4c020801d0036072c2c6894707be184c2f58197026e0d6408a8429084e001c54c8b8504f23eec19f83bf0f663bcc499c6b90cd913fe45184ff118d1ece92b8571041e3a4c0ad85290f66075c4228d6510651ece5948791183e1cac14c415b82b6210a107c85714ba083a2b8cdb31b2a075c107815b0a5216dc3c888b7119a221c3f58f0a82b7221446f83f5038a056a107c88120ca4e220e5cc870726045402081cb091a128c107842920de1644867867b17321f843ec87b30e0215c41ae8007090209c413b8bc902be04940cd90cd17d62c4c6e488a68ae30454107906f0082128c8678591091a19ec3f08aef0852109c003848112ea09c413b827902be04942b685eb1fca4ada251cbbf094635ba0e5c393022a0104214839f084e001c19e81cb0bbe15c4499901b07c20f0c7358e849267433c2ef859100822a644ba8e8504f239ac838839707861f843ec83ef15de1c048668beb0c52269c2f792668ae304540208393073e433c2ef8591084e0cf421480070ae2406c1f083c3091602a4009816b04de191613c90f720e115c6867859100822a642b88cb921ee3fea2b8c59112ea2aac8c8854d056e14468d8869a839701041c9839f08520454003833d0a22406c1f08e610916191400d8b59023616d41a18b8b126615bc2b0800b15a61a4433580990432072c2b8865b14ba2b8c0eb8aaa95c720f44228837106a32e49dd4aab90a221542638baa94bb20fc0eb88569267065c09b8b85028a09e4343866f04462d642da8c87126632e46718a5d116e2fac224896f2199297652e8aab07ea368a52ed06510ae075c54d4511822a1444322c2911d0914461c9801b085201041cf8007153201a452e800b022a0cf432285eb0abe0f941ef848b1cc202a45c585b502362b4c3488093039615c432d8f6d0f621ebc22187bb18ce3a9c0eb851095a70a4c1348ede8c8b0e4c00d842900820e7c0038a9900d2002c08a856d026e2e1413c82950236010e0218093039618f43228be9155717bc1ff85b712652a660a28a7316b608641f2924894bb01042148393000e045419e839f032e0c5c2b28a71026e2e142f583df052239842da86870ce2088c499d1910a9a0ffc74982b704821a6c0eb87ef107a211441a884315de329a1ffd0652151)) (q (ReplayFast.packedGroup 6 0x2c2c25e4571a426235a27dd11b116d0be60a2800104322a641ed900684d3010402181150036007448783a11c1e056c04785870bbe0014913858d05ba0be40b5899b024e09a424583e107ca15b20b5c26f04e205ac05484890d86004a17cc2f917090e868a8848102d649ec13a82dd031e05140be408f921e00140008041008604540ad801d0036383c0cb8317028a048409282dd04ee2e14240808f07420bec2a2408f8bbe023c19e82f90d8639aa17cc97504f241bc2c881e10cfa1f7c58584fb1f9e0be433e87df16162da429990c889f725d42b8408f86b210043398f3d0a3a023c00444cb91520e4e46a882b1e82226211dc4010725056e181890e822b010408a858b12c6010a08ac0430082045448780050842056c35a866d0b0e16341b1849d003e08ec7a9899b09951276002800100320b3430d865482b710844878005022a01040ad858d06c61274265823b003202b430d8275024a15b2265c1210246132c2b6449d8842243c002804102b616341b181150086383c2c3859120de15bc000827909f608ec00c861b0caa29cc15881e10cfa1f7c58585711cd6126424e457185f2190227dc2790842243c002804102b616341b180431c1e04542c385df0b2241bc2b780010242063c2b691510bd6128c375864d07de078433e87df0fc21f645858aef0e0218a47e784bc82b7243c08a804102b613ec11d8019015a186c13a81250acd13ee09081230ace132e251826e82b701040218421121e001408a895b06c619cc0008e0f09f641bc0ad8e6b051e07ac7318499080e08ec87f8b250719056e2c88279044600144ad83630002266c11d80190c360e042b38e4d056204dc2b886410cfa32e466887df0e5a056c2f784cb1c86221a27dc043000a0004707804107420bec2a285430256479c1bc9151264512f617c869a83c3078442f42f98a6633420f0c889056e062a08ac041121e000400281e10b1a10841b187610082010c48781e1084216342c38e0f022a1bf40bb8001015a0b3413a82791faa17ac2af84fb024e1f1c14692f483c301040218e0f121e04540bb820f05aa02b413a827905f217ac25e81e10f8e4b5473541e1856219cc11181e08c83190439a883e8c83190439ac69b0fd6447c36086d58b7a19f2320c88104ae215a2b8c8e310be211c44481d71a31078683788110d361fb43f587210d8219f45ec81e114ba075c2de885c89f7039407782b1001613ec6939375012513ee83792d70d361fac88f86c10cfa16f445188b1107e215c62d8824897b010408a820f01ca1084002800102fe3e1473785450a8611fc090851d06f215a217cc177022a083c056827501ca1084002893b0aca159c7ea847f06c604842a382ed86f2147208acd6b0da9010e02080430b1604544878005143a0bb400d860f0e6a065c4a38565028a406c16e86b30ca60be433a42ed85da0104021858b121e28740028cc3022a0ac410782cd015a108427d864106c612f43e08e6b051a1f1c20481d10ae2158c327457184f2159c2f585708f83000413a81232416003c8a18a8a897b45ec0ab812d097a031c89046418b1615942b485eb0242049413a8279051e25042b8c69b0fd61b04838881089f7243c08a86fd0086330c020858b041e0b3421080ad05da0014158911309f609d409181250ad2159c1a183630bd61f04403869b0fd61b042b886410f663ef497347b38f6622aa320d11309063ef432088788f8300142c5917b144218f631a866c89f72f2454583ff801e2f1a176c90f0086330c020858b022a0ac482a860904aa05dc60783030ace0d0c2d680a9041e1bf409b85b504ea0b3413c8421222618f44b083ff1a36088c3d9867b201a1f7c3f2872d0d9a140426384fb05da21ea3d9c8cf08b622e21ffcb1107fd140643f850110a90ffe1ff88b88c7b444c908863d119e22ac22d83fe8c7b19f4806923f0fbe1cb4263887f0a03390c41e43ffa0e6217c423888908922a34721425792221a6a041c8810a02231a021c043022a0ac4020890f000a095c1ff82c908420c0c3d985870b1a489c2ef861f01062f340948121024609d47c48489090218f23d9c0410606108400e801b032e04845e687c10106251c2f587b3073f093451c4083a2260e7c8679215237a48fc5cc85290bde1a6c0418ae28f8310840208f0d1fda2d4c2f587b3a0da41ac889869b0fda1da42218fe30f66408c70384c70f810c0e1d283028f9714a42f7833e873f1644889839e87ff095c4878043003a006c08a82b100820b740a28715032e161c2c6906f0842321c18185912472433c5cc8b11241e46f424a8ecd10fd0c0e309893a84af243c12b81cb0902191212bc115121e010418184210086007400d82b105ba05140cb856f0b0e163438a87cb04d6099c24081270d221a4c33585b5032208742f1804507760ffc2f583ed0686095c91c45318a52293a12bccd1190e199412b85291319095e12b8d231dc10ffe91c854d07fe199434d87ed1616110c29885291dc11f2e322848a8e2b0f941f08a728c8b128448589070b3705ac13a4043822a4be402180410b36161c837858d022a243c0028001056219142518591219e10846438363173248e48da856d015a049413a827920e240343ef8beb25c22c2c3b48e9923e51916020859b0b1a161c4878005000204540bb84210f9602b413a8fd50abe) (ReplayFast.packedGroup 6 0x1fc43b4878f086221e444f881d01f628b2054c5670c9e02a40a44eb5894e2b4a078c9b9056e03c43f64ea590aa13144294a238e42288a751cb5f23321a6a749c83d10fe215415b8a529d2318a43de8b0b15b53a2645f84c51191078e33381e29d0b01242318e089cff1a442e78b4a9cdb199c6224e6980b64272732cab1060232623aac7550f0a350a730c12118d1393e2bf85bd1ac1390645188bd091e231a71cc4230c7207c2718cf43118a233c24788aa9c574abc448846b1045388e41f88bd118e123c79f437f86fe002a70cc4e32029383e3538e078d1e1a341498b4a9c03123424793910d1937de4f390049bc31dcc6ebc9811bd537462478b409b93363401c86891b020cc421f4dc38ade28426d7ca810fce2d7a6d3d12b24711cf642888670e7a21ea6d1ccd123550eae18b83aa9b3f012c2254d9b877a12d25b2c013136e2d926c4c3c1096936162198f43091e23126bec5890a8535e634683bb0a4935be1ef83eb0a4535b60968e489ad700ec11f8a1103ea07cc29f80c9087d306e1248c1a9a93002c04cc03b04963f6404c492b845604f44958aa09a831a9c347868d1a4f12ac6c0476783e639b401d87669a13161c0cb8ff699d32fd409c920299c70a040e28de105d506866c78549025e04b40d081789823212c440881903b63042666c0cf01fd1b263648206998744cc4184ca798ae321a4edc9db10c9316e4558865109e22a413e8efd1bf21a0261cd22b105d30ce8a1920a86470c8c1b14c1190f62214608891c985f22bc42a88cb10fe208c46381db26761994608c5291afd2df644e8865109e2df46fb93ce8ef31de422647c18f822a822c2c5850ac9302e4418de91129302692d884e980340944644aeb90fe2bac4434bef824a0522599c05716652f6e07d881a96db2db440e4aeb90ee2bac4404bd98b6a16dc2d688a69793161c2064bc79efe21da5e0ccef0e892efe42f923f13ad0ab618983191fde250c0c980c105592ee64328ce911552ec61228a389757199440447178e5a110c103871708912ea626d888094f7215c53d882e95332a644354ba19196231c26d883c973749e44544ae38d222b8c3464b93919222844488e31115d2e2e947886c8fbb2354463882521921f744404b818b122f9a5b6c0fb045a388a5b4d2cd1b023f4a5a8c8e10a52235a5a7c843108a2e944234b37915e39fc4634b33847a086a593c8d9116a225c73f88d2964b002c0484b1782561512588c9b700261a4c0c7854495db236445a91c7112d2b8e5ac8d4095a735f43484ac5a6ae18a255dc8e31502222254cc855166e21fa545c83d108a299441a4a7b93d224c426d428da2420a340c1827494ab0c8c2b24a0386c61592488c8e31222221a4fbd0f1111221d442381c504f6076436349e19af223aa4cbc2811e71263646d9237162d258687890d7217124f63d082029243197c45849119056217446688b710e627dc7a547c794aa20ac46f8bef00f221723e0c7a11bd11ece441881910f621dc329884a8ec3486c43747359812208a375c66315891b0e1a38b548cab118c2bc8aec8ca70d1c09e822f00923be47cb464d86c61032322c93f193a04c400883388c8344a49e786611112187e45c933b105914463538e6489e32184439887110ea411441844e9862e0c8c20644cba0422a2225ec86d164e21c224ec86710ca21246f8881685ff0bfc43c44998c2a16ca243c873184a2172241c8791116228c240ceb3103911f61258a3888274c0408d43e78a524eea1c0d0c905d50c0e45091cf115104561dc841281e31cb452940ad808201f4584804301e202b40798115218e243a0b5cabb0d31045602180f101e602b4274801900fa010408a80190036186c002849d1b360e02078c043008203c42138429084205ac003830309e105ae2438421084e010426f816b121d03c603e8043008203c497b81cb05920b2c23e801f248219141f385fe81e3010c02080f10b0e163421384290842121c003816b04b2137c092861f04e903c602180410302007c107808f22d501f602184bf008201f42c58cc30302243c0028a1d003e138427480ad01e603c45da8277218e0e045ad8279024604942f5856906860d8c2418e6b22f641bc2404483a226120634c87eb0d8209a4838867d0b6a32ea134c7b3090506be44482b710bd06ae224885083030f9c1f5856480fb010c020807d0852243c0028421090e05ac00c80f3218e186c1c08d9b0ca905ae00f817104ee083c0dd858d02b70d8c60841298cf619fc2de90d6822b3e9c13b40bf863a3272054c1af0356159a047c1b1036a159a03ec0430082096400e801b121e121c0a28eb48087010c020811500fa162c358860f080a194c325818d030101f60208043022a056c00d8e0f121e0014210808f138a161c2c692270bbe002c05482b1059202fc0b5826900fa2f3409181291f1101f62c882f9090217bc03e8cb8890315bc34d87ed16161cb429983a1907e22c442b861710490be6265884482d712648a884811fde166a054d11904d23fbc0b5408f921e00140208043022a056c00e801b1c1e023c2c392270bbe0e8405482691cd63a1416e8715047e122c0f881f302522392134c3970d8502a60208043022a006c00e890f0742023c2c3856f0842056c70782690e2a122c05482f90562062c2888cb90b2246c466788f30fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fb43f587f30d821b3433f917725fe4c4c98885570c1211940248a568dcb131446246c9a6862212320cf950b550e9e12a8609181e0e9c60643f187e220b231fc65f0896209402488568c7b25a4763460f90fe2154411933b10d50fc644483f110bd17c652a831714050c762c58a110639174e45788b9092222b2265c427121e0514634402195120084265458596f2270a1f8d07316f226e218ec1ab1bda25942c5871b1a36088c1258a49063a20b4444885f08320fc22b5c7011d8d0fc607d82b720e622e42f8846300921b9218ec1ab149212441f8831c89ff159431f838a863b292468d824b0446162c38d841b10a622b4410887d08c60c721f8c41903550c7666e89c284db30bc43541ab9bda027e2c5809f0eba259438d8a4907e238c424e858b0e361ff44b28e31008641bc2c5875d035620544128821098a3b1c76487eb0b6a16ec3bf831d105106ae2c5875d12ca38c4021906f01f613fc4278ea510a611a428287890d821dfc33d84730b6a09b40d544ff81f6162c27f88a3113e13147638ec90fe216ec3c788a70a0a09541ad92ae89ff11a47908ec710091276416888910be22ac46280fb08d2131456b8ec687e3108404f404d93de013218ec47304db1824680409f8b160fc418e826d015a010c04f89651c62162c38d906f184e1ff424e889d103e214423e89b9190e2a3a24ec58b0e36010c13680ad12ca309c04f831d0ffa1fe44e187f50fd61b043f684430ed22594718804320de162c23e8c8708920d0c12a84351156228c58c88a6863b09b40568043013e2594718858b0e36309c52487fd00d641b407d85050f0e1c0418e89b910a10c76035906d15a21fe204fc6a51caa0a44347809f228602f40b3426d92ca010c2c5871b04da11f4836831d26e6297c6138223093a13fc457887f10aa4e6c43544ff893a309c836820d0b0a15ac2e884ff1102199443c45d19162199444e458590ce2194424886110d2123c568456ba0da15ac425887b1822076c12a83431d7d15ae613856b09ff4e6c27f884e8ad721440ed80e7137233543f686090e5a1b2227fc0fb2736214c6c8848f15ad1276613906d041a205440b882310322074412881f1042076c4e186651d1a1fb429487170c1220a218ec58b0e36010c4b2826d08fa41bc5dc8a49063a205c40c881f265620b218ed06f041a0c745dc84c714661fb43f584430d82127417f8df1177d0c7645c91b910f6219c5f48cea84db2594021858b0e360c741258a5f09fe321c403906f041a131c51987ed0fd6110c360844906860954136931b16a2039c43a44ffa0de321c45c91b9113a292c98a431d92ca010c2c5871b1bda0fc468d906f04460c7445c91b9103e21ec6758866863b41bc643820d09fe15ac1a1825504da131c51987ed088612748e98529063915ae643820d0e1109b62ab826c86e7348c1b94557909639f442f44f984ea09bc0758dda86730ac4137820c863b08340ed865d0f8a1ccc3f680a9026e15ac2f58ea284db41bc42b885b109a217c0d58581161908365fe91988357305c42f40a9984a44fc106407d89264a2a02ec853056e21f2021c58b008604b465d805d0c7a161202ec34305861ac4021812d1976174c2e885b50b162904125823f0446250450e80050e3618d47c78137024a017420c84f880bb017401d81f72242106c4de827917ea1fb43f587f30e5a1b043668a9917ba1a0433e84910cb2214c4568bdf2519017649f8fed100e41b402e807d014638c4613826d05621a743f687f10ed21ba4221878f086206ac17f8b6d0d3d01768368bb91dfe2ff402e8c250c82212c42f8fc110290176395872d0d821fb4771907317e9010e2c58a1100ba02a41af805d01520c74161858b0a8618d47c78149003204dc2f085b50a8e1a941a188e70e7a1ac438d8d1b0446092c0f581ed09da04742ab804314920ce43074a4994920b0a307c85f0c1e22e219ccbb9092a3b8c51683390fbd155e64384b30196026c2ab88b9113a22bc43d8851115a198476440a98b1602a2503c70117e9239e1aa80a88e7b107402e469f903e22bc551887a8aaf1a7c429887d111e208415b85568d3f1344224877308861dfc3f684750c2226e4427849310bd1846444849310f1183e44d882d22fe155a1dbc8b9113a198439e43398e5a110c134881710c62d54433426997fa309202ec58b00ba19b2054ca070b090176473858b211e01742f080130a860ccc1db8a110152183c30883631e39017635886a50b16001c20f84291c62239c6138029004a1c6c00782690b0a15a44038ef70bd6184431a81490a8608fc02e89d90c0a0ce40f982b1275e09e434f87f10fe61e3c366850517ba3abc77cc87901f620725eec82d11122f7443a42698d621a942c58007083e10a471884b311ce309c0158029004a1c6c1a18ef9164a047483680cb051e3c2c0fa823f04d12c96125847d08262c92785c4b3023a032c0f589b484d32ee41348eaf17e93be62c58007083e10a4473802b0052009400d801906c63be450881489dff219c4328b9d10e93be635893af20da1a9471884b3184e162c847871b0ace25ac304863519760fc468d822303d6032c93f80f7145a14143c5878708861c044dc82fe9def16143078bc89d773a8c3f6872d041a3e048f04a2d90aa212c42f9129102a33ac424426d851e09b2327c69b0fda) (q (ReplayFast.packedGroup 6 0xa440c180ad0b6a008c35286a90d4e059c9d2827504e249fc0af82b1000a3c8c09681250cd624fc21589590c9e0b068b9869b0fd61fbc3d78aef052e0b0416f464f904e22fc45288c922e611a4247864e8ba3059c148800902f63bcc2e38183015a16d401186a50d521a9c0f98df5047e19ac0968541000e108c192906d184e2b741c492371d4245cc6a58aab20f61fb42218a9317264864690927c830705ec7798183136e00ec6fa839d8a8210fa0c1c18302f63bcc01186a505220e742e886bb0f8e004c2f1803b1f491f1e0118167077e0eec20d8009164619ac1c646bb80461aec77985b50d4a1aa43538167175e106420d841d164619ac4ba8a1118d247e483b8ea122e6445496f87c70ebd2ebe47d85cd00760cea2e8c291036204945d78e25007623ea1cec02302f63bcc35286a90d4e0a4473d827501d60e740f9841b1c950e7613a80eb047e398c33584f905ba414400e90e3083a106420d85671d02392c71b843e830705ec779800d030e106c26b417b8046059c14886850ba2389c0bd8b4d030610ec0fb417b9866048c0c1800702f6031c1ce81f30cd61956190854282f700fc00981f31c4a0ef4335854280470a44348802302f6174624f80ac80470a44347869107823afc000839d1896004c6b480231f190e7600680c71c4905ee148868f0d220f0475f8e27030e2d340098c33018e048c71241678522092c6c581f103e602b401a802d09ae060c00981670d1e0f0434841678522092c0f980351b1602b401684d703e2048c0c186a902ce174400c817b11f6001c009801b0d4a0e742d5861d136a3bd22e8c0b325de0b7413844d785223bfa0b3c291049607cc01a81f11b1602b401685d10d4e38e4613816709ae3bd22e8c2911cf609d416a80b289af0a4412581f3005a00d46c580ad03e240fc096812f136e001c779832d0766150c2c38dff00ae02cc13884d7056236e42d5416784960a446c580ad0d4e07c40f9802d1c72309c01a87ed0ed2110c0b3903f275e04b44db8605000e3bcc196848d0a86161c21891be82cf1a9c40386a5101e1fb43b4824b0522362c05686a703e600b471c8c270ba2059c44f88bd115a116c9e545d18d761fbc57786a70522092c0f980351b1602b42468e411de616d447d85d1118217bc5b045d184960a446c58dc3098a0a4412581f3006a1aec2e8848d091e3bcc2da88fb1e0a229a2e8c4c50522092c0f9802d03e21aec35486a702ce26e42e88e0b05623bd473d45d1898a3c2c32a8e390ba23c3423e8c8718fe223278ec97f153d3c3656588b28cab131432a90c108fa19944268ec19d822a7a71cc24b1c713c2e125889d109e38e671c8f0882cf1fac3bf8291049607c423a809b02cd2c8e14881f103e62c8c77a803b1dff3fd473d4c23984623aa77bc665091e32b4760c97f16613afe148868f0d22067c4db85dd017a450c096927e9d3f31a4192856883f326dc29e81f89d1b197c2de8b7e8a1703ec236850a86ff1d7458c805b06fe116273fc4c51a292e3644985b7112d284e5c688a28c07284c30183d30ab117b62f682029a1b171c6864e7d91f61a4a723c48f130d37b670789091cfd34460eb8d109b2304f434d82411ac31fb432d930e9a4707647fe4b1f963e1562642ce1109a23212680c4d115c9143e5e785930a1e19b2675c0491d822cd21d3c4c7074d30be5478ec68d8704f411380490d862a347754c1789a22a6a287c66b0a1e0e2a606c00d02de3ee2023c575008d2f964678e3109390fc627a88b9105a118c1f84b73819212ea252c4a516e52f761ad83211e791c4e41a8877085a13d440d8713015a223c5dfc48f1773131479f4b898492066c4cf814500412db613c8dee8357346c11f81aa937f160423483f7137e3a6258cc24b156232640728412961b0d6c5538d1d07be256a581cfbf18412b764d98ad79f5e15a2524c541143b00241c64a0790ce02a439687ed146517ee28d85230b43030c08b4391872217ec2d0431f93ce03242a483bd063e499400948e78caa13143aacc810fe1195642c85f3098a1a622a8c7550ca90dd60e2857707ee03ec285878b0f1a28ec5818aef150a0dd42a88adc8e2f11847cc46c99d3e14e22c2cd570cf50c763318d6126dd027e33c8d1b049608fc4b280430b161c6c04f8a49137a281c18e88b11102209442b83a788c6161218eca491a3608fc33c809f04960c742c5871b140e0e9c425881510a203ec23185050f121e1c360870116322a8a1d3cd1b047e281c5248679013e1c5c731824b04460c744b2858b0e36287433f8b1904f22a8c3f687f10dd21cb43c786c90c12159c09b83a7041a02a21d3c2c31a36398c125823f044625942c5871b083e0e9a364c6c9116a2f9441444ff801a12e21d3c56709fe0d5431c81f700760e9c4734aa38d3a1a645fa9075056217ac52bcc1d1c9128763ef87d90fc6110c380878f1372206443d846314a22e2460c4a079a3608fc33c8419013d1c5e2c5871b063a346c11f8679013e1c5c20d8965083e281c50e8005083226f4634812514ae006c1b185650bd613e452fc27902d5295e09282dd170a09dc14780b2940f346c11f86791c8e027a501ce851049239e45a882908c64c6238bcd1b047e19e404f841b1a3608fc2c5871b0cf2027c1258223063a259402184190e2d1cf650387d88e2f083433c8c2717ea) (ReplayFast.packedGroup 6 0x54e8e68152893b01245f68e8482a720043309113008601042c781530d621acc4678e311422200433091130eba12720a9c8010cc2444c02180410b1e41ac0a989631e062f92641c68d19061a3a841c9231235388e3968e22a0f71a3c34889b70a7a450a75fc02d047a07ca0cfcebf0b8e394c0cf894d0192068283cc68f0d2217745a540318062001a82dc5dd27910de61bc905aa0eb04dc23d4de98b0637a2838c24b136941be0228c848533213c93a8298a0d7444c837858f273941763f38a78986b16fc61a5059862a0c6c0d681d2a0af031c8b7431f8b8e067c34680c90026063c18f8a20a0ab37a43f38ae8a0a317343468925077a3432824c7e70d3105e6002832702f12d962c98b64a08b195c29c8a951c693c4651d8f1099cf339c3c547a98b0e1ea281fc657067d40c60028c68a04b2ad46db50238a8615149d487d7204327e41f285aca0372dbc803c0bb218d326633986710b2a1ae223dc1970ad231a4875847a948b001400086390abe15121bfc24519323c24522837e9ffb1a9c6314e4d800229c472683e90c353fde3548c569feb1a9c3464d4d9a9a19ea7f6c82b10ba22dc7f3c04908be1f1a36ac69b1dca1fac24986c111861b5445e40f9803603e27f2c83b106620bc41c883709a2124c7bb472983ae271c394891a9fbb248c5504fd98c6a18cc3364fd58966032a7e9c1db1afe30927e8c5ad07ca16c25e2c61317893ebe7d7801d02ea09bc0dd8fc1884610847dbc5ad0b660ed41d44faf9f6e3ebc0f84fb79f6e08fc7dfc2dd02ee23a27dbcbcd050a09247d7cef503e609d420c93a493eb1acc61f8823107a08d433388c90e1e3f344fa4fa7941e38aa7d2c2fd04920c1c1268cfd04e1378e1698de29f47241c35284af1ca93e66125803901293e5e11f8b3e9f1f006c00e82da991332246a14db99b722282693ce531a4e0d227c6c4d110093e26022896a9ee331143c54f579662226216ec27504de03ac16e4f518b32309c457888d126e25a47a84f538be638d2797cf2f0fd9365e43d88331096365c40c4e238fda3b1a218cd9d08621c4a6cec8251c462202218cd9d086221f477b88869b3b3b04415443181f636742184f51953e22da799cf3313021e2479f91709e972d643474919907a22bc4118a83123237c27a4c83b10fa22ec79f88209e8b222c44f88a1113a321c6db8acd14991efe3df85029e870fdc2854f3983ae07f279ac4c51ef5387600783ff1c3a09c26c2c4430ed2321c5c98d85237d3c3672c80d781ae37aa785c23f1bfe0064077814b03353c1698081189dff05dc13a4ef3892235345bf4eab81c6032a750c1431826159a3c0c5450a8604bc3c04e81803e052412c4e7ba01a20b2206c181081939164108c85103d38e600e86131d55389e26288a09c0f13144484df9918e131445e4df58a6620226dccb9b0a050b36166826e9ad3124c4564c9fa26228aa5efc567032e186a4d7c6a9135d11363c287011c162f7c22646fb84d21bec1eb4995891a19ea498c46b044e075c12e8931132931fe3329392975f13444624b8b90de220c42c933b104d2de640f888d113a3d044584b6988924d74918888a964722e42e9881f10722bc46fc8f70962b15fc412413f918622dc422882b119a238c23184c101f6124409f8af095a308f464c4aa3826e09024f0ca8d1c2116862d0851a92b304840a447c79c1625bc70846bf89a21afa37ac4a70d21069634c81a50d391aee2c589cc8ceb0fdc2488fb48c17385c35385d11092216442e85f31d461fcc366820d109615bc8428daf105e16d46a045d19c0e26dc25682950d21135e2689282896b38d442844979096155c1068e751d4510ae35a86748793134470d8aa2869b164c5e7833518b2398c1c68515162a10fa1a4c691095a312a148c1dd24ae327a0e4c6a70b823b0c25584ad09361a3c5a58185120a182c2d883270751064639687c50a4e2e2a0b3c8b11102441c43641338492263a011c133083e008a07cc01d05b9008e0118133004a0722011c0f90a96060c099800100461a9435486a702ce0a440c88009069a0f249778271069233d42e380010296000c012802903e625ac33582dd0a86006c4f08a0c879300ac099434d884a04ca1a4c29104ea49fc006834881f304cc21280f8869300440c384b51de507260c181330002008c35382911c4a004400684b516d103e607c81c885bf3b3445a41c982ce207c01186a910f6060c45686a5116e1a9c4578c2702660a440c8906d113a123c015869f04e21e4c15890bc81f3008c3538183184e04cc35481670522064407c887d0056009413881f3056208fc705896f05fd064620f813281f30a4409980f9004a07ca07cc16700461a9c0998183184e1a94128823f01f20ac401584968307106c05640f9a0da03e445d882310aa2de470540f981f2208444f8ceb10a505ee2318ad081f3382c3f687eb0fe21fcc221877f0f1e1b3422480f9103a400445440f9891e391407c84750a0a0f2404e80fb0dea20ac1a48db7069904ce0b3829103060b7c09981f1039207ca099c02305be060c056817b1de61a9435486a702ce0a44111823f0cd604cc0fb920b274a2d6413a92ef0b4e05dc0a48567000e108c613929d20da3372099c29103223bd40998e7b04ea13e426b800501d6003c5ac82dd0b6600741d442df8ba205ec77985dd0b8e))) (q (q (ReplayFast.packedGroup 6 0x47349b2858b0b2a42840eb81850b8203f43cd860081fb321c15e80fc8c03075c113891b1015170685093650b2a162c8e68e5703962e3c30085b50b820ac474c479b8392199c9b2879b0e551ca683b8790839306148e6883f14ba215c8e693650b162344113813d0392081c15882bd25ee21b20e4d1cd26ca15bc2c588d1027a089c0e488c7214222f4352872b0e5e26043d38c9311a6331c62890411145072672b8d2f10da234c15e8c251246298a0c2d0a126ca162c2b791cd0d4a072441f8857110222f4468813d1fb60adc72188d30e5a3b0c2e087ed0d1e3b1c35180c9118e17ac5a58185120907269b2858b1016072461787291f62212a394c1c9185e1a948e693650b161654394823121962c84596897896434d94293856f0d4a395c72a8a3510aa123476c84671641432e11881d7217b0adc48d4c2f8d4a47349b2858b0b2a1ca4850883b105e20cc15b8b39045620c448d8e57146a196441e8837155f119c61741c98a4e4d942c590a10ade1cbc39687a70fda2abc41d882f106648947638f87039220f2557c72b1436149c9b2856f21962abc85e8b2d146a252c42750cb8e5e2644425813d044e056285ec72b1416286c35291cd04622abc0f189c704f216d43474aafa6ca15bc53fc72f132204f45574729912620d443b884d112a199c0eb8227027a0adc6d887290e5616d45058a7ea17322c4433883910f6348c45950b7912620d443188771a462252854c8a310ca229441b8d2310f142869b2858b212b106c0205087905e213c40a8f4110993e8e8438852946b1a947d18a34a1274224676508f8f1e1a7a828ccd50a524142844c6670fed30be2478c2ea10f22f4447883b104224c444f428393d20a0c5e54b7996f220e2842c2bd123941ee418886510da262c4315057902e207c414881b104e076c9dc505190b621c42ad8828a02700b46764fc7903220cc7a088789efb0ad43fd4f51918e28cc4584209a5e2013c10441a3805a2cb442581a3109103f6418886710da21bc435886910c6130407e4c11982221827a5c02d18993b8679f88269d7f20647a088769b3b37e46ce88a29d33298483b802d0f221fac74c908d1bf21a8a74cc02d1651368642d888511963b1c4604d9b857a43f2692c8b309a222fa3b0cd2511790646596872103221d820f1c82f03c6215a545c1c50c4220d42c18a8a9b1315fc2db8a811aaa1ef2672c8351d3220da665cfc9001e030c7be43f384360fcc0718f049897404c10c4bfb90e6230c45b84d11a292d165a282db0a3a006c2084ad795ae15925edc2b51cfe31ec66546cb8d963d0a5d5c22f0ba92e4e412858d118e215c67588b106b62c96004894c954f1a446c4868e934f0a8c7a549738d520a6c370905718951d563aa8d14805b00b45d5492f856e20ca3a8c4c7107100b64008669005a1fda2adc049045e1dc45468c70863f414418f4413952a2a82160c7ab040a2a120f7c049190906862608da0805b00b43a841538496161c02d8f0915a20b8c6ff812522623f44515402d82a6008c01682c10ab615bc2c384130082002c12587370d521a9c58c81ef125e33d44b98d9b034125ce01a8ce4925f171c10682791b0224bc1d88cf3025a23a2497c6590b5616c42f5815f1d461fb43f587ef0e5a1ce45778c0104be491c430455b805a0b043bc88e8858300b401181530c42164c9d78bcf1c2e0924731823f084219544a68343041a054c310865711d204b426485450b6a45cc8ef864f0fda0b04549815f125e156a4a6cc2311d6116400d8fc68cab164c553835b19ee0f7c475432d8b0641520f7c1530c42200491b865522e60cb424781ee8ef300149d9441388261c0e0968f230cd641ec15189b7129a152232acc011246442a196c20d0659104e474802c865b054c31088010cae45cc8ef87ed0fde1fc43968a9315de1e3c600925118162a7c5508ea483f3131462941ef90d221f482a888e80ab2f6c43b402d8e0608fc0168f2300aa161c7858dff0052019202aca110e0500b674d87030e9e08fc0f78a4100aa00d401689b7000e416c2a1832d0025015611f8a41273a3cac0f9800b0d0e01546ff89d901220394592405580aa195400341ef8e063a6c3a7823f0b0e07bc80c8f0b08261a2a0f7c0231d361c0c11f86050e9e3cac2c3804103f20a8c4db8d8103de00b42a4832d15be001a0fccc2702a6188440081f11d7e07e4097812d000e37fc022869302f212348e587ed0886112c7a88ee08e071c0c125898f0ef21c0c9d78e9b10f621fc43b880108b6131c011820d14661fb422184490686092c0a9866515ca220c6578a4115b91de6011820d1d36054c31088010ef201048628c270fda1fc439684430f1e25cc2c98c8721b62e4c98f9251153e123c59c88be92e71d7438147798e06092c74d802302a6161c23e8a41190e3a7456e83430ef2243c613477997ea1fb43f7844315de1124457888d116a17bc6f447039d36008c0a9880120da200c4b9820d0ef21c0c5194779841a188443f860f10d61de439683430fda431457485eb136525ce4018e9b20da008c0a986210d5227c40cf8c2717f6269c411885510d60af44b9877097f7309c0a9862110021c0c5fd506ba7520c5c4fc47799046183c42a873100921de274dc6a71a8241e415189b697db09247024be5910e3a6c68a4153901e054c5d5cbab1001) (ReplayFast.packedGroup 6 0x1a4406090370a3d0c8e47484190e06108c19186a71fea1a3c2558b4b031e2882191c419005a10842c3856f16e203f4191868d0ce21234111870b04862e3c596899313a2248c4c38cd318ab20a46de882693a300b445488a7114a36f44274987930e248c42088431b7a20ba4c9c8231142274441e470b805a161c2b780fd12ee3154466882310fe228471586f90866264c3854c5581fa1c4c6178c55110e21e4419887d190713147994323883210842c3856f16e203f43548977100e1c4c6178c5510f20c8c43e4c2f985e207262acc5519051c4e389888a990703f446188a9108a38045dc4c55942e31460e28de91e221ef2617c82b1042309624781f896e303f42e38b710b0e10640208c25063e1aa44748423084a30bc8578cf30fae3f442d683a90c3a003c1d98019037602cc8639346985f108c47485c71a1a39bc78d8a0d168e33d2612c41916e2067c3358bb59e4623a25b8c41915ff171c2a184c91d3a42bc0118d0a946b00b421a49779106209c45f88db114a232444a85c1091e25da4d2c52b1e7125fe26280fb1db925e642a883d03ae24a494289a5153125de4bf8f42925325dc89b88329247230c4158e4710891b8e2628b708d4b20a446090411085170641388bf1192410442045af81462ed413880ef08b113de4348865102e410441844c394f23a8c26280ad10f90c8e43f848f03f2221a0e8c87f098a108443e41b38366340c1918498830b03f427b867081fb1a9407e870f0309064640988391f0e39720c2c0fd0d4a277c0e8818503224d942c591cd083242a20e8c191146a20020c2c19121424d942ca858b0ade473435281851cae395451a88a1190e00b4451888b113e229444e84c11a86149c1a38aff0ee617ac50d8cb31906004449283b90ca207440d485af26cd06163fd80fd03224d942c591cd0d4a06144ef90a8830b42849b2858b239a130c0c288bd117e21f4691883a830b4d942c5880b239a4d942c58185098642e41a386a501fa318c2b784d10b82129c76190770c32119472e84d7211a3e1c69188848c33209462a8d23102517062e0846108ca208a2e0cebd08861fb484991811ea1130e35289df01f90b9e1a382e71499061607e93650b2a162c8e686a513be42da07ec6e309864d948e68595001603f420c8619030a162c51a90a10ade1a942e084d112f1130e37184c301fa06449b2856f0d4a213c43c8737106e29fc76c46e381fa1a9461f44c381fa1a9461f819126ca162c452841903224d942c588a501fa42842ca800b239a186469281848393119457040fd81fa4d942c5880a81fb03f40e486a50985072607e80230322473401688a3109e207443292750a4e08bc8958fd281fb06449b2858b0ade072407e8a35005a2294427881d106e49d4293823503ae24a207ec19121424d942c586e31082216445284191a4a03f2371cb2d039206449b2856f0a4e1b8c016881d106e49d411a89288dc707242938b2d21424d942ca8419124621344298851105e20541a384650cce13443714923a6ca165420c81c90a4e2cb409e8923111a20d440d80490cce089c6bf820a924710640e48527165a248c4c2c8130ca620e2491d3650392149c596856f0cce089c09e8928839306449b285950b16473441f889311a2228c42b882508321b0c4584191a6ca16542c5856f239a10b40168191124626140e48e571a5e2cb483b87290e561e8c8888c251296263c1118c2f211a4a22617c42d18ca421a612d125032107260c89125039226144918191085a4d942ca858b239a1a947d3894b210e309459681d703962e3c41a848d1edd30968e693650b1616544c2894b0392149c216892321423e8c0c8802d0d4a1e4461287a3091a123c3709281112107264c28923214247346fc81c8984b10b43528fa71e9526160c886a51451248e4918190929723444c288948e4b41dc216802d1f0e4b1c95e45d990822344441886f04624daa148c2b31fa506469b285950ffe064435289df03220a449b2858b0d4a1fe43388223101610b40168d748523008c85093650b16473414886a513bd0a46468886d117a220442b928f0e5a1fb476385d9118d0646216802d21424d942ca858b239a1a940c88c63129620fc4408d9d245a20941188e5720f60764148871d0e4a1df44c9907708661234761494b8d4a064463193650b16252c4c24b219e8220824c2c8411e82209a4a5c42d0d4a06446318fc70fee10b40168f411a462c1440b879d1cae39544c98823091a2cc2148c1d904660a420c8d3650b16202c8e681911102212c7d88832832347349b2856f0b1642844bc8185097e10b401686a5129620fc52e88571bf2395c15b8fdb032221b433888d30e7609ec1278ec304be12b40af8fb90c763f7c085898492974d942c590a1239a252c4178ea51cae348c7a6494b8a4e10b4016822b1296131415b813d107a3f4c72b883092974d942b7894a92f3214c45f887d1076252e0eb813d045629fc6d84299909e388c14c49238d4a1c3a3cdce27113d18064598af91169170643d88511166219c59c8a7f098620e207ed3650b16075c0e48667030a16542b791cd0d4a03f46288a3520ee1ca439587a3187e44440eb9057057a08a48428c8c81fb4d942c581d70392199c0c285950ade47342e080fd1a5e41dc39486d70f461fac48f911115da366c4a588a481fb)) (q (ReplayFast.packedGroup 6 0x46d4817861516b615c2256c56f003e115425f84190842109421188e90b2e1b142ec84ad126b093c37e91d08bb3108421288e9064640bc8638fd716dd12b63628171095a049c4c990d1170912b63628639043a03548f8829d0fda1fac39686c10efe12b413c8275013611d43088493050220da256c0d5005a1ab46f78b4f0c223b6445240c988321084212842311d203242568935049e19c435886a70b2e1b144ca84591d8a0d941ed801b003a0fa407c814f1276269409385d905b926963eb899304e228f40598bb70a39264e1ff8992932b018c6ae80ef20a609c48638e1d0fae264e17d8a20926b03242d0492d96022222491c8e923be1a6c0bb85eb1f8203e45b145afa40a2372256c0c9095a16861278672895b1094064829f0a96106401688e90842162c2c38fa3049e1a9433886a7095a15742b88fc102ee2cb410685af13b6124c9018a230fbd15c612786710d4e1064352856f0b22202484381e1124615c42d0892e9247333c65c8281063912b635284190b0e162c2b78425053e152c016842111d211640318d5d003203bc256856d024a09dc7e0820d095615c466892611d9a47a2256c6a51f4617ac30d90c7041a12ac25685af93ee238a256c6a5005a276c496849305023b9214fc01b053d032620c88e90192152c0a289230b16161c25682b1126a1bf41b08bc514e616bc2f586a70ae316444c685a10ae126364218833108a3b3441f45a18ade00b42d08879103221dc7a08cae8b430a0486e8dfd0fbe359c46a44ad8b1623a40a28b5b0432115c030866b14e612b46b783df0b4124d62c588e9028a3e3c4c6866b043a115c030893514e5263625680e51f91248e06488e9028a106421089631c2e29c40cb856708ae17ac5ad820f207606ec25180e51245261e2498ce292471a9415884ab221200b449189db12ea24b414086d4927b1d1468b492d908a330c872883e9247442401690230b6a17245a289950fbe1c844f287f68193032435886a708421064362892310211f0e210842508461f0c4744923a46e10844748419084a108c3fb8923115221e445285f31bfa16d42dc87c3114d248e3fe8421083223a43fb9237005a109421187250926413c46185f31bfa16d42dc88c10f8705dc73785ad1fa23b141d4861d0376387422c472595e21c2e3ef87038ed210da362c6a5005a44341dc84ab022e27cc90187df0fb21da439087010d8a20c465f8ae88d8b0a046a3843303b211ac43146a58d4a206411888128d4b08d411b88328bb335c413b411790263f2c40b40c9884617642d7845900c2032425680fd083219c433684230bb2116403085af019212b42c7801f044600b421088e9022e003409a8c1322f20c8c25590770a1642a485b84f108d641ec30c89f30e4a482230cc8471e82235a278c619102d045e08b86470a46102c25d44ad9f92332c08b40c98ce2088c336856f083200b421080c90a36147c1f7840507b20f7c96190290d2209c488684ab09e227cc1dcc02d229d032633882230cda106421080c9022e148c20283b90b2e074425d40c9891a15bc25680c3017a03242918d6f04e20fbc20283d909e212ae43c881910ee11ac25544f1805a443490187e115de13c42d585b5131a384c93044f1805a443490187df147613c441386f911b513c60169261142e13c47da8a1f1f2117661b283db003617ea2d7c459042619c2285c8a50bb2225227bc215119512ae43c8833207a21f20eac8e3105a211c4678f33115506f642a88cb1aa623320c4c1bd024e06240ea432391d205cc7e0429f86c2018c22c429d917e227c41d927710a50a5e4228ce5107d085635288a683a323a420c8703005a10842c3856f16e203f419185dd136e176c255821506860744354898f04860a7c348848d0a16233446488cb107a21540eb829c83a308541a183230bba26dc2ed84ab0b6a23a420c87030842161c2b78b7101fa25dc0e888cd10fe232c496893d14dd074607e8b710ade161c47484190e060c8c2da85dd136e176c25581d1091a10844bb821508ae0d0c016829719da13dc3358fe9229e123c43444f781fa45cc2da867104361a1c15884f721164ada10ac0fd0646176c2ee89b70956105c210842316e20eb429e85b50b0e12dc47484190e0600b42b782150d5219ac3438977100e0a5c676917309ee23a495b93510b5e45e41f684bf08aa1b1457c44f78f7a1ee43b4870123be0ac478084f6852f1c4c4bb9173052e1fe41fb86290f7a1ee454987011b423cc415b91ec842b0c8c2ee89b70bb612ac2da88e908321c0c21085870ade2dc407e8671042a12340e88243100e142e28588bf11b622942e084c50e7e34e2285c50b22e60a5c34c87ed0fe21da4549878f267234b48aa450b805a3a94262879b104223044d2883a852f230c262906683a310642108977052e1c4c61781d11186221c4548bb91089074650b83f70c521f0c3c78cad0a16074214bc02d119a21fc450892d1c56080c6608432842b19c419185dd136e176c255853d0b6a23a420c8703005a10842c3856f16e203f47f48691133225dc6e792611ef21c2c25f8459008a0854093815f052e27344354297942e4abc38983f70c521ef43dd86e90f5e0a5c650470b805a3de49308a170e164abc38983f70c521ef43e187690f1e13dc8d781d918dd1c2e46592e318dd12ae07e86a71696) (ReplayFast.packedGroup 6 0x21cc7078ded0b6a1f3c46f429f908a075c443933513d2394438e873b11fe097c9858e4284bb032435386710446385c00581d5083200b412e884b105e21640e2858710ae359442d8ded0692083459682790d8d09763fe825d0d4e19c41118e170832108435380fd005a0a7c2e8858708a90a7e01681d7056e273468c827906921a445a59011222e45d212ec0c90d4e19c41118e170016075420c802d11d220cc4208587038a20fc0f48d65108637b41a4883104f236a467d874702be1cb4093813704d10746064800b03aa201c068806b08321084212842311d20744417883310762104423822b12ca21140e28837092620cc417802d042a19fc33d920304f216f413d883e842b0adc3ec87e50e021b344dc89ef0d360bc426a85f701fd0746064800b03aa10642108425084623a410a880f03a2213c425885310be2164249823101ae338c42b82b1041a161c13d893f23ce048c05d827683a30854407880b083200b44e6822703ae032400581d50842109421188e903a221e443b887d1112218424980cf110209ec13c8ac31bdd033e2c180ce83a3089c064800b03aa10640168425084623a40e282b704ba44340e8827904f6062c5b78177053b03e427c8fc084f7161c49f8639024613e457a425d838a089c016828103a108564b2880a83ab106421282451cd107460eb82b70d8d059607c8fc081af08c447a82811c9e1f7a068c0c9083200b42108c3f224a093435986b51c62233c33988cd119215bc2c388c7019f16f42c240c98192201c47484210832035c3fb92af02ca032406788a901a217ac36785f3114a07442468e310d521b820e8c89f0f3600b46dc87890efe11cc1c7893b201e219435d856681a31e6c5cd888b255e03445178db881a322a4016848d1c621aa437086910d1a229c4cc85b50bb6228c2be8e90819f286420c87f701924abc01687f5098a123c82087650ede2604380874d0dde1e2423984750a0614141e380cf046a01dc67681a5185203420b2c7f701ae032420c842102ca085421084190192035c0b2871303a238c4957825d03aa1314372887d163620820eac1d504f62064799888684f73cfc57891031055097671888790f3622ac6dc8ab515e1085638992af005a367410a8879103a1e6c75988a8842b2c8424784c50861074620c842316e208540e8893e842b106406b81650e261084212842311d218e410a856f246e15a457a819708ae128c3398b5b049d085635292af042a21e440c887d110e123c6414215842a230c4158bbf1151085610a881d0d9e314210ac2150eca1dbc380874d0e4e077c13c827b04ba208440b848f1b8d09763b589910df108560168433042a123c2f78c5110410596064880681af032420c8e3f11d2108407e8e3102ca1fdc12e887f114222ec4678af11c56035a12ec0fd0fee38c4957825d10f220743cd88ab1f062bc212ec0fd0fee38c412e8889105a1b9479f425d8fee0974262887d25b2208212ec0fd255e1fdc7188f49053e03f42598e31005a1d944c087690e9a1e243ef847308ea14149018ffb0cfe0e3c04d80f70b6a09e473780cb04ea3ef4091858f128105a615e8ce082cb1acc0648421083203f471888e90e1e19b433882c30ade163c1118fa304ba1fdc14e8169098a05943f6876914760a7c93a8158853f4abc016842e82cb097461d81650d310a7696b810d04fe2194715907a84bb252c45241698d6619b42c782c313ea231a0b2c075211a17e49b39087126220a2086c02d165a1bac7bc40c9883200b42108425084623a406489c50d6a1a542b786710446043407e858b0b1e4b5c0b2836504ba12fc272801f02e22cb414e813500220ea40b490770e52197439587a30e4e44444a88be118ca210214ecb2d003e106401688e918260c8c39490770f461fac3e2865d22221cec3938be1057a3f4c35181371f0e049c0af92a684bb03f435a89c50832108421284591dd2038c3238523081619245b9895482cb106421084250036138c202806308b2148c28d83e90616044c25d83c10ca1043606486b50ce21a544e2842504ba1abc2cb81e9021a138c14f410d821a23a400f8143024e493c0b2845316963f241828db483d304d44cd81e884bb032435a810d0ce2088c4e2856f0d2a10642108425084623a412e8587081a114c271801f236a05c430a829c881b106421280630ade10844748459053e157400f832302e20a762c892d71f46276c72c87df0fb22c2c38085331b45043600d810d09ca3f2212ec5970842088c2b78419005a10942118063053a1164762836507b644f4291851b060a044c51e848d141a12ec13883c1165a15249d489d1221a45043ef87d90e422a4c380825d222220bc65f88f6853b165c210856f083200b421288e9097e138c00f8171081a0c8c2f58c13053a44341dc8493095a14f4239838f275112b63bf8c6a881b00b4206884108ab2734437440d965a31bc8f442cba0960c145b9903282e305c416582771fae09ba064c4190842109421180c908a6115427284e3095a258c70b840d0ce624d436244ad8192138c272801f08aa12fc20c802d0842109421186a5095a03f42c5858f0d62373c8e886fd037612ac19190770a1642a427890b708d6186483d89f31eb512b606484e309ca15c42cb81d1095915c606484e309ca007c22a8453084a108c474854b1792)))) (q (q (ReplayFast.packedGroup 6 0x2b401690df20da05fc0ab80a5003e083c7508b5b025a08345be86a519da47640d1881710d61bb4430417f81fa106c020803f121e00140b3858702fe41b44ad8343015a00b425f84ed1c9a08345be81c10d39059e020858708421a9c62b817e807f106c05680fd007e2b8c35390ec807f03f401f800f16b24b3201fc90d083600fc004804108423fe400981670d221a4c0f981f7077e0eec3358121071a40c20b3c41b007e020c7fc801302ce350435383bb0ec5059e20d80fd008200140568ff900260624913858d0ade1084016906d1f2e0e6c10690031b4e09b41d583c30b6a1a1c5558671044607ac0938137050e281c2638fd320a2059a1d5c415180a006c53b418981fa106c02080ad084200b40c483bf1fea41b47cb820d1b4e09b41cd83ab0036060453b43ab92b6186c1a185670e1219cc09b8223050d0e6e00c84ed14ed06260c483978d0e19b2143c85119aa0a1a0c4c0fd083601040568421005a3fd41e1906d1f2e08346d3826d0ce6088c0f58c111d42400c09381370312006c1ee8a76831306244ad841506862e4c294870910a20a1e7e98866831322d44148ceb10b5020e07e841b008210341d5800f07621ea407e841b008210341d583970736001c4ad8343076a3fd434980ad24aa2d1c210906d091212140078279071e3e5c16b8287003e023c0a181890bd63a8c04187ed0fd61fcc22187af0d9a319c73c888517d23aa2206c3b501fa3fd492a841b008202b42c390ed081a0ed4346866b01fa106c02085870b1a1a4c13c8ff524aa02b496682a307360e5c01f800703ea10840908b3f06c615b42f58da70a9a2fa475187ed0fe6110c3668c670fba16dc754440d876a1a3433580fd083601042c3858d0ade1a4c13c8ff524aa0e3c056840b259a0a8c1cd8397007e001c0fa842102422cfc1b1856d041a17ac75187ed0fde1fcc2218aef0d9a319c95b87cb0fb90ed607e841b00820ed41d585870bc6064c34886a70cd63eac354840b81fa106c05690ec8757102c52a83aa86bf0d7c2b2440b87ca186c9a7801909d10f1e2db857f196a14ca182c6a70ba10a666de884284f720cc0eb83c683d30324892862101a213d40ea84190842109421188e903d20c1413d8879113e20dc452884f03ae0a62182c877111e20d47038895109a08c40eb8c0684f718844748423084a108420c80c903aa034489281e904f60c14247840a860b108406880c9224a23a421184250832075431081e904f60c14205c83b117e214c202c23103ae0c2a182c0d103aa23a42118425084210640648621224a07a4262846707ee239c210830504f721f4612888283d313d435c81e9136a088c2c3893f0c7215a41a18af50bd62bfc202827b10ee221c442846707ee130c2c1875884f7161c49f863915ea17ac202802d04f6230c44c8aaf10b909ee2c3893f0c722bd42f584f504f6102c02e8bc31bd109ee0168835109a075c0e282b70d8e33b413c827b10c5102e262848f153e1e345778de8880b22a443c888b113e213c6f487e71d8d07a6016897503d222a443c888b113e20dc42788a31d8e08c40eb81c5056e1fbc363914f24722bbc13c817714ca13e45ec41e9805a07a443b887d110e123c2628ec083d325d427a802d03d212342478e411186223c41d885300ba119c11881d7038a1b1c13c8e6d0d261ef465441e983d2230c42e8f570e7e3b1a0f4c4f503d221347528ec083d313d40f48893117a37e4182d1531d8d07a611581e9107620d4763873f166107a63ff8467131505c601684f519da49841dc886303f221a2068c1d5019210640168421084a23a4068854b03d230fc892824d0d6a1acc3399305107a002c67681bd213a21ac02c817102ee007c0a781270a7a3f420f4c40503d203442a58419081603f44668845110e485c353830518bd102e068840503d2201c40781d50192258c358858f0ce21064016840b106622040eb85270efa1e54582440b827a10842a58223083200b421188e9081620fc99b82b71da63f4c2f58f871062303c60e893b001e03e41d4440b844610640eb840d08163f7c31d810b0ded102e20c82230a96075c206842308160d94191843180b2139422c440b89c6102a206c13d0a9600b483b87910e5636c2205c54b08321084211840b08b20d941ed801d07d2148c28d8111097600441e08a14881704f4111856f008a29fc775440583d20754064806b080a212c417885d0462215420c884f0842214c42f84930502258c358856f0b1e19c45e88e511ba50756064800b03a9101607e88cd1ffa21720f4c0d10a96032431081e90016075442a84050d4e182c6bb44059096071441782310842214c20c884f10be124c6718419109e1084429885f0926212c41782810c42485c2a5802d041a36ac35685b522ba12fc3e141e983d207ec20c862101a2152c01688070d4e19c46bb830504461744596830b078f36f4442430b827a0a7a182c66d063e165a14fc5f30d6d07a60f480d084bb152c4198cbf04b907a631092170a9607a44198cbf0456097615b8d9083d323a421184190c42152c01681d70be627340e88861027a089c6de8241110a0ac48638b6f01760ffc8f38677144224b20e8c1d704620adc2ea40d181921064474800b01a2201c0ea81d101fa385c353856f0ce2088c12e8fcf108a22a446d885d03ae161c46a81e9053e) (q (ReplayFast.packedGroup 6 0x214415b887a8c7319247e786390be64a743f687ef08862bbc10182fe8c931384323c6390be61a6c3f587ef0d822bbc2bc8203157621f472c88788c7300b446e8859110622948278d251eed189605b810714010e7601d84a9073a448212cc07f0b9239ac2ec861911d2417c2458d8f0b8e16fc2da86250562392429e82588c4b096461384eb0b6a09c413780a7014605d42d485a7000e007c20e8325005a38c483683ed0cf60fbc3f18c81100d18660bb812d0c172dbc86882dc8bb301fc2e4905f1cd6171c24585cb1b1e16fc2da8c1b04922f3498081f3035a239435a827105623c8c4748e31005a14f486288ab117220b463a87ec80ff363c03f8c1b00fe122c6c785c70b7e35ac2da820d0bb21ae462c8d49246e180c20c90c512221fb43f785f30e5a2bbc69992508c07236c43788bf104e220c46485f1838a2f6a2ecc20d007616d4254834d270210fc20c92370a3614ec2a086731fe2088c13c85d90cae19643d985f110de349442c88b3104e2254232939a8be308342f887ed0d3617cc5fd45f1a46e1cb45499291238a49442f985388bb319f480687df0fb2349439687010bb2382c8e245e990461314410407f8b8e122c2df85b500fe0b8c33945dd90ea2374416918710be076c8528baa80ff00b41118249047e083428d85a50b5e01fc24988c30af2176203fd27500fd1766461886910fa17cc6d745afa09e22922d2c67b25161f7c3f28cdf0e5a1b3494885f30eea21ba2b8c5f31a49153643a885f1172156c41641ad863606b418a453d805a431471881a68a3723745ba8a970b5d13864548fed1185122e052848b083601ca245c2ed0916031e12489b48123031c048448b8b0e171c2df80a5126510a68f283d712e221e2176c41b05da171c2df80a5030616d42148117805a44340168ced229e045c8f28ee308d21d5a214c02d10d620f446792e313623bea176c02d212a171c2df80a503060e941769244874b315c1cf86b885db171c2df80a50306203c210802d221a441401684c719da453c8f28863020a26aa0b9c86310d61c5c433407f90ca22a4895884f114a076c03f40a58852243417681831b1e029420d80410b0e12240b98613201e065a176c5cb22a2363c20d84210082161c270848b074a16942f88af513661444090801f0a8e041c17644e189c2137c2428173803e05cc24c4511800a050c684450ba18e40bc49d436f85620dba27ec01f0c26251a278c44109db13d45f541ad835a407202fc05b048a002c02f8b19213913a620e84af169a173c8c9816d1fa20ea2265c0990025130e0058f9904962af4071841f083201a225ec0392271071e2488f3482771e442ba813d0e0a1cac3d187eb02aa037409d8603038d0536090814c8977091402d8ad10dfa386464c42938e320a4c4848c9489672e5c19a8685136e00dc21f44a1854607ca22bc0371cf911561f1893a88a716341ad81ff0ad217ac551440d848a016c38f88e881e703cc107440b86b629c447443f1807225121f3c5f910190ed646588d9112e1b2445a43aba1d2197c846439b924222e2143c5330cbe13f212cc3f1119d068e4948815105e08cc425416790aa131c428415b8e023a8a0abc36312b500fe20d803f1216056c0ab82a10345056e01f890b083601042c385dd162e243a0abc157007e126c205415782b600fc250849b121603f420d8041015a00b44f892550d5226640c681670492315c0ab416786360c4c0728e2882b7059c4c7803f1216056c150841b034505fe44688b1115e05fc45a41a3884e10a48978c3282b700fc24d81a3091a03f420d8041015a056c21082590b0e132a12ccc87050e09644658c31231a3c5445a4287990e21e444e8b9b10ca2284263875484b300b412c888710e623545f588451a2a14a48264259990e17bc2f48259118e224c436906504db0fdc3aa42598bde321c29482591f3620d212cc529005a0f9c9718c4c82ff439c45b415b807e126c0d180fd083602b40ad4167807e126c0d1841b015a03f412682450496056e106802d19da05fa01fc0fd08360104056803f02b61a9c26786710e6e0934571415b883600fc0d1815b0842091407e8041015a109c2148007028a087410c805702ce1c547c782590d523324767416786c6128c8da415b884200fc0d1841b015a00b407e815b13e2495435489750b6a0f140b3415b807e068c07e841b008202b4016820d02b605fc8388cec82ff21c4435887310c2218c2f78dd50fce37a20adc20d02b621c4439886d1d9a21820adc97502b6235444088c719a24154449415b9b4e08340ad802d11be21745f5852901cd056e4ba818902b605fc3f787f3110a232c42d8aef0d9a08ac0e290550c4a29920d1c41b008202b4016847d1e4d06266ea918c82ff17bc766854c82b721dc4498ecd112d00fe214803e82af33b44388865102e21ac439886d137e218a01fc41b008202b4016803f13e2495435485b50d220f144cd8427000e055c2b7858d02b61c3c0b3cb2d202612f20adc4270842278c7af84df1826056a0abc03f01071aa4336403f88360104056803f0b0e020c4db8b110d2615149c18b468107106c020803f0b0e020c056802d121e00140ab8181032e14442458137028a18e421080b9017608340fb8ced0d4a25e4503884882af108407e841b010600fc020890f000a059c2c3895b0686) (ReplayFast.packedGroup 6 0x17242df85b50202238c46e88c5214a44342bc811315761ee43808e350d3622e4158901b11d1044e12182c925423fbc05b8c4b06210406016807d0b8e122c03f85c90b7e16d408088451076210465f88370926396494585790fc21f641588aef0e02080c3158699106606fc26282431ec20ab2080c02d00fa122c2e385bf0b6a0404089811702e2056c4614117805a22fc2d7811682e3122c2da857902e106a639081de82e317cc6fe802d179e090c43e815b8926045e3858e58822701f408085bf0b6a22a445285f30af237f443c8243179d0406016807d091601fc2e58d8f0b9216fc2da9237020222a445283b9113e222c2f98dfd0cea21e445082430d6a044c7f79058820316fc91b800b005a01f42e3848b1b1e16d4080811702b6124c72c87df0fc21f642218aef0e0206a440785f302e106a644a8827048a044455880971166011422e8e1082e307ec6fe862b0386037c34a888281bf134c7e5928b0d32037c163415b918622fc2f98dfd0d2a21f208bc5b50b7e171c6c7848b00fa002c91b810100fe17240ad8f0d118622fc4478117046a17cc57286ed1bfa12fc43e8fff2541056e91b846b0d2a226444a857110ed045e0ea88ac820300b4718867b0fbe1f843b48aef020201ac38e8deb022e230a080c02d1c6219ec3f1878f0fc22bbc086880f0202045e45f81711175043640d88230bd232c2080c7df0ed2318c35c810f156218146f5407d82b601f428385b50b7e122c03f85c702b6040403e81a913da164c016853d19da2f3c5a9866d05fa045c1838b6f11d1021604288be80fb04040ad85c7091601fc2e58d8f0b9216fc2da810d0352133408986b500fa3f2c0e888bf114a22544378e591fde1f7c82c8769049a209c2358dea80fb00b441d8cbf00fa20da0e8c1a9135a133401686b52516123414e410d8202171c03f85bf021a06a642388dd10be42942d2410d8b7e48dc080807f021a195c3318841197e1e94912410d8b8e16fc91b8101091601fc2da810d137a1a743f687eb0fde1cb43608aef035220f4464885503ae31ca0d4cb7f118622fc0b8cd1f111d0436718928b0cf632fc3ef87d90e5a1c0434e8ea503ae089c48d8e888203056c2e3848b00fe17242df82b103a2191c080810d02e23fbc5b78644821b04044e2815a820306a432381d10562056c03f848b0b96363c2e485c70b7e16d40868fef0202494c05b827083a7170445241018202074a0d3c6eb1171043615886c7021a05c4089925303a600742088ccb0a4a12fc246802d0bba069c8ed4171805a05c2086c6c704f22dcc06083150632088c1658e31021a1772165c2cb0a4a0f7428f4315a46e06fc0e9801d08221494016939724c236ac2ee41a98b7e191c91b800b03a200b4158815b00fe122c2e58d8f0b92171c2da880f021e09340d486c7055a0c540df8279018a356c9cb8dab22191b1e01686b502e338c4676939702e221aa0d4c24d1fde0c440e981a904e623943454697849a19ca323c59303a200b4158815b00fe122c6c785c70b7e16d45a98647138a2f3c4748ced0cda0c1c5b78117822e21aa323cb531c7e164c56f8c9d0656001c015830d8b262f3c336830d060e1ad47ea41d182b60744283c593066a2d4c20c86c683a316fc2e48d8f02b61334170807f0916171c2da81d0899b1ad4254829d822634f20e8d23703a2238c46e88c5214a226c14e88ce83a348dc0e88425908a20ec65f8835107a0a76262904914cd074691b880f0cc6201c0e88895111e17cc0e341d183a2124445f8717083222b20e8c3f70cf63ed43ec87e30be617dc2fa86970e021e3c42c8507099a32b4615415b8b8e16d42df848b00fe056c91b81d1084a06bc29b8fcf243e01742f9829d109621dc09e841910f638d41a38ac8884b18342128cdf110620cc42585a583ae089c2ea4425901e109441788590ae317cc6fe44258456109412e8840884b198c47982810fb24034380869b083215c20e8d237101e109430685a503a2214c417884f0462261a0e8c1d10c1717cc40541d18b4a08ac016928b0b5e074412e45a5805a337c43e86112515056e2df85c700fe16d4407815b084b06bc29b8425243d14de497882e884b1ff414ec5f30a6d056e2df85c700fe363c2d2880f091616d432385bf0b8e01fc3068d8f0b4a16d4245815b053a0cac2a0802d084a001c3ab817704f2182a14ec5bf101e16fc2e3807f1b1e16d424585a502b6164c64e854702461cec306802d0e521d5c13c829d16dd1d5e33e87d90e02248a39dc2b1200e0ce2394c5b50b7e171c245864682b7056c93045a5866a2f3c62c824f0f2e1ae20adc51b23920834016914f0cfa169482787d90be6056a393c859110636a4437471f81ca032a38ed2af1c562282389c57911651916322832119391c3e51d8a848def299c5408876827f04fc4434551908a20ec42088130aa220d2376c83b16f621a2375c8e311ba2314467889b0aa220b2367cf2b0b260cd4363c0091b05019e01480668d8b22dc4578b2310f51ade4798a8a8d5b00dc0494649a7a2470c2258a4d0092206a31ccc5b10f117665f48819045e212a1cec12d191e3074868814e85c704b40934259805a22ac44f8865103a21e481388a080ff01fc11f82e3142101fe2ec807f0b92417c735848b1b1e171c2df85b50c3223a412c839d0c92017431c869189a2))) (q (q (ReplayFast.packedGroup 6 0x3a542f640d381a6487c15b83f5245247b2069d17323be4a2c3f685b90e5a2a4c44288d904561cea026c92f0e6e1a9c6a7804d01a6103406e80ff03c10376206875d01ba1854309855d0862007a07fc0d3081a24bc3ae87370d4e0134056802d0ade353c407806b09ea20242de80ff10f2213c44f81c5056e08ac91c821501ba19f430a82791f7d03fe2de80ad01fe070c249805d1d9a230406e85eb1d9503fe2de802d0b090376474817702ca3072069cb2b125d01363fd804d125e1cdc35391a7008200b46a7880f125a0ad4521827d0c161b52026c92f0eba1cdc353856f0496353c407804d110222242de8d55111200b43ef867b0842070a026c40d041a002c35387fb005a15bc407806b09ea013411588570aae217c0e283d70b7a397c3ef87d90fca17d42fb8b0b12fa1b3429782ef0cb63334130404d881a1fec353880f10120714106806b088213d4026827d0aae062c06e872d0e8e1fb417889ef057e034c07f40dd83b636c46388137008a2f1404b8513021611642ae8322809b0bac3a387450e861cb4360870107ae217c0ed80dd009a23da498c5bd101124be27a80d084bb20cc420882f04560972306c1af0c1924a646c84051109249e45a933f1ae5248e6af8da488ab16e422a407980f220a21bdcb0b0f8a0dec0eb885a924306ec8af4911916e071458143d78cbe16f41eb490d905e261441a490b920e10fc0458d7891ff2a2471d8025203e39c2473c5b90bd923963b48306863f124c4eb419f833e0c7a05fc47b11ca007400c81430c9a02fc5e448e5991611ea43ac5bb085e262456d4291827a0a42439c0ad106e396441d4871a1e21fec4e687f690db273441947159c42392473781770e2a1bf400f905316b521ae54087e78fce38d22cfc4911de6167c6cc457385920862074c6f100d603a442b885b0cbe14a42b9926d109621ac436824b17a63da4479486d9a3615d442c486ba4da212c84b806b04961b145e9457381d2215c03586f1109a15cc126824b10962f4c2c086c48ae703a442688570de2346c42c857310d6212c26186c5105d21ae3598c3e8d9317e436440e98de2091463190ef1a3619cc84b86b120ee15bc00580e910d221b44358883110a21fc2fc86c919f121b612286730ade3e1c41e88410d92106441c486b848a19cc2b786f111e61f7c549886b03aa4242435c2450ce615bc3624869912621dc3628834847b08f46c5456b8ad61f62433c493150d219611f8d1a90c72a5c38344d984861af206dc4d901b503a601c8c6301321ac44a24027804e03a40004027804e03a40014861909e396442948499e6e0862418c4d505761a7240bc2811bdd1f2e3538c568f8716345598c568857090c21547a998ae0d6c35a8b248f4b1a9c0c247978b0e0cd41c4838d06b21bb2259c4b318ad15060f6812f0a823eb421f47919ada15123c6c23f1472318c01c84bd1b1a002c04a818f01322af402b80130612046c35390d88eeb08fc10c896b01de3e4a3b5c23f028a08644b5876381de01923acc34d0d6d04c609081308eaf161c74e473b8af21ca648d865b15411c6663e8f428e13117468041a1891e068237cc5930de51bb687186f28dd71c646fb8e528dcf123c5478f528d9f4ddc3ef41fd83ae07f2363d3a91bcd1b1692688f28d6f00242c6835b071210645ee46759ada305202cc4e500b22812334c5f705721a6a332cd8f0f0119262dc85ef098a4174533436d86da10ba323c1451c9106460c8884080bf103402f4645805a249a214c679085118463338fb28c0b00b46c245dd805a3f922e5c1fb1d7507f633481fc859748dc16545a59c9219122b8c4410c91154622d870889af14ac26b453d8cf22582283c5270dcd13a61188ce284d307ec13444cd8cc6265a22ac57922b510960ed9084872314ac1c8441f8cca2cc21eec45b17390dd605984e886332eb401f431588362cfa188c66323f50b3e167803e81674d6448740a7989e00fa003c0a7000d02860508006805f00bc003402b8056001a012c025000d00a601480068007000c0594001800202ca031c00100c50196000806480d300040344307885a28d2165c82711b61be444142ad846e2a1214ec23706e9077e40e88211bde20b20e8c02d2402070c13e8869092621920e1c61110f906fe6c78fd0834f01f47e8415b9f1e0b6c0dd8322822f20ac40c8c79102d044e78688ac82031344429407f9a0222ba03ec07d020201fc20c86ce80ff045c08985bf0b8e17246c7807d0202122c2da923702b601fc46e90a5240a1f9c55d407f8b7e17246c7848b00fa040408b815b022601fc2da8419220a069c268883b1f9621a20d3d1c9246e44140b987ed0fd62a4c360867d0cae198c4208cbf0a7220d20b9c699230a427a0adc4a9083a106420f8007027e056c28e841107b20f7c49d415b82ee056c05d80a304de13cc817845482b7431c28583e30df904fe06080b71dfd045e08985bf0b8e01f4080848b00fe16d435c8c6318b210640ad81a7246e04fc61386c5083a107c0038c3b0fd61fbc3608aef0d6e337c43b8ac110fd044e2df85c70b92363c03e810100fe122c2e585b50d2a141c91b81130832045c46e88c5214a443444d8171a08a22e208bd237022e198c212415b98c610640d39105022e198c2a8883c822f33b49cb817323d50406016807d0b8e122c03f85cb1b1e) (ReplayFast.packedGroup 6 0x309c2c9818914021cec4fb836b1e56203c86687ef0fe62bbc3668997140a281c43c884f106e0adc11381c508ed281e407848f1182021441d4a05940a203a4cbc94d0b2606241a98a01101e1cec1b58997140b200446580851079280626485c70fae150c81085b0932f3cac4078353129a309c4fb8189005a43343f68769152620045a08839115a265c4c949ff984e27fc45d88a1104622bc41e8e350e7e2a0a4ffc6990e7e41b401686990fe21e3c282842f1df127de3548c5893eb2464450455b905621742ad88b68c9f00b40c4864f0ff525362c98e168c9f164c70b8cec86a7062401682cf054702b479341898b26008c0c48c47007d06262c9905b16ca0a8c0c48a690046151c19581f1049208340fb80310a8a16d44f9873b0ff64ebc0048e9b15be19543278ea30fda1fbc3968a9315de4d2c9a485ed23d906262c989f5135e284474d8593004627cc9d7800906a617640c4435386a625324fac0230b26416c4f9812d16ca0a8c9d7803122de07cc9318223025a008c74d88e903130834270906d19ba06224f9c4c90b8e4ea42a189f906660cac00e8e2f135527c62c983770b8e1bca4f7c06521e91cc666b873093db161c57f49e9806245ba4f1c2490d71011e02387a292bb1074724817713563f444ae49db8d4e067e355819e91ff08fc3b588fe937f03ac00049b99c9205dc4828efe93631ad467649ab8b5a16c41f283a892bb0ffc2884873856a4f0a3f3c27b11051906268887c82d70a0424984d102d518362f5873b0c8215922eec7e70c5d154613784f905ba06dc2b345118dfa09ba25ac01d003213ca17dc1fb108220e441d85371c16095e54b891a847708ec21689ab05f608ec216802d13561cec7958b5304ae4574429884b015a3dac3fd4257901e08ec216802d13561cec795859307ea11f44da89a504ae16e425a80ad0ff63dac43644b58b7221f44ae85dc87eb010406e8579117d0bee01688c5008202b423e910c8477203c39d8f2b0b2615444d88c7705f622240d788ab069a0cd434d88470fe618343668b971316151c11d8d1713710bee2c98551136231dc407873b1e5621cc1a6833504ae12d4331882f106614dc0b2869b172e262c2a3823b0fe60bec25187d70d9a09bc77e87fa84af216c44283f504ae210a25acbcf08360d34407859318ee1cec795851110a6212c4178455062221643ec89a50e0212d2288c5b9066a0d3439d8593137e3f2c3fd895d0de632742a3841905f6048c13d82dd09f21444441495d856e257418849bf866a0d3439d8593106605947b58b971316151c11d89b98ff60bec2518f0e90e7203c39d8f2b005a213c45388790b720adc7b5869b0ff61fac36088f3275e21ca4d8c37711411546407873b09ea0ddc2a8802d1156227c45389ad8b72071a4d5c36b085a00b44d684f5098a123c4d583a513623cb447088dd03ae31ba4d8c42d005a26e24d6c42d005a203c4d6881109262b543ec87011c3626c44dccf2b101e2d4c06949b18b2626d44d28802935b10b4016873b1e56164c46588e118ee124c44283f51dca0a049d78842935710b4016873b275e26564238f91038d15461d28040810b00fc39d89950d52201c4d5888f10fa164c795823110a601740eb8241010a04dc2b484530686154445649ab93563cac3ff49ab932a1aa440389ab132e1ffa4d5c4c51a961fb4549880b1c5a1fe24cbc593091e1314216802d0e7626d411189a50d321fb43b48b41132e21424d2c35b161a256c04381812029265e39089fe932b10b4016899511223cac62b81bd837a23224cac03f0cda15bc2c98c6d111e131457c813d18c621324c9c71324f90dde62c831316a61ae218dc37714cd0c4e00483da82331aa4124829b06260c6c0728cf10231264623e84c293173e2c19a8e490242151a4c4c8b9113a2c4c45849879162199c41c49858b722dfa4bec547024232724bcc885112e232c7a1882889831ae4267417b898205ea4b8c6c11bdd2586528862318ea1f7c771495588ca156a485c6a70ce2129c75a86f5121606124a8c48f1ead24fe42d8a7b109524d644c889711262e3442683f31069247646588c710aa20f42db83f38a521842168ce85151a24720d6c3f3035a0b4478247a188d6293a39dc73b10191e662328e108e7717bc40743f1961637d204cc24b01320fc2368d0a511b917de3538dec8bab161c2a1458587ee3c4a2aec5ef1cf106b614d81ad03e10b1641886d1058a3542297c4651d7910c67a98a950da50f6e19a8593071a0e241ed86ec873b382c268820d187643321a8c04906863a1c7c042ef993a151c2a181210c6a2bd215fc20d04c3076c2ea425d909a37a44254215826e09a20f0c0ad0ff5059642088450af209720a9c455101903fe3cc8350809b1064497875d0ade1cdc353824b1a9e203c02690712702002c02080ff02a6146c06e807d084623a409681f121b228820a9c24b00b627647848f8f193d03fe83880410eba15bc39b86a70496203c07f805b13b20b547848ab102a637fc1588001024a03dc13a827902ca237448088e082cb00b48b991df1dca1fcc0e186cd038a0bba07fc04101fe037406a40ff91d204b40bb839d182606fc30e40dd805a45cc06981c30b5e071406e849309ce213c93a88a7056e2be42dc8471067d037642988c1231e1e8464940d381a6212c42c885b22ba)) (q (ReplayFast.packedGroup 6 0x19b44da8fa5061901be4d88c568063164c029803100de2f3c12780930816084a06fc593014b01f40c44093810a01bc0188053179e093c004873b03a20104049881103f6203c06f8107014a21e40a988a4820f21f40a988be81bf22140a988d8814b124c01685b915aa1f7c3ec8a930e02029444185790bfa037a052c1531015024e4238833108a20dc41d8f911086210472c8b670bd901be02980310d4a0214016806f0e76024c05680cd014a211441b883910763e444218e1b01bb04e472c40cd918a238c45588b9105a238470d845f0fda1da47f140a5805a029406688a9118605ac44340cd819a070c43e887910322214541873f1c35033614080cd114e227c2dc80dd1c35033606687df0fb21c048d28e351041033614083111bde2302052c02d113a21ec456881f050237bc0f787de81271cec3fd910d0126203a037c0a50062014c042859300de010405682ed054e379c6be8e3f121e1f5c09593a9066616b4009848908fe185406587c3020e13f2037c031010a00b403787fb221a21b41dc9105139a20ec24984d11eb501be04280a503f6014c018859315be062464e85b500fa363c19580070052378c27e80cd05aa09dc13885a704f203044d980f5068612fc352802d00de077c4238813107220ec22f886683bf00b406e8699034a077a037c02d115221e4455889d103a071433e87df0fca110c366844908a201bc17941df83be19f43ef844303de207c41584510bea012a0f7c769234a35a421b41df917220b422f89571af5037601687ed0fd61b0433e81df1156469445c40a58062014c1278bce8063014c00480850b2628442ec80310e76029402080ad03a21fec1068b5f0fda1fcc39686cd01aa1ff406e861f10bd037613e8c9a81ab20ac443885d267622da052c0310e76164c0428a1100a6002401680a503a203740f780d507ea230a06ec0d5115222942bc80dc83df035424980d31f9e1a6c0f6c7030fd907462c98b0c814b00c439d8593010a284402980a5118a217c45588b9105a117c0f740a580a6164c508810100621cec01680a5074a017434d87eb0d822014268849315aa22d202ec69100b904067e784e0814b00c404280530b26284486687ed08861fac36082ff014a040424687f30d9a1fbc577800901421cec2ec802d038a16e45d2820310c218b413c81d10b5e0adc1f782f1071603dc1ac851d09e603cc076801904e62fbc5ef41019182124c45340a5805a19ec8ae82b709c22b5445388291be222d2050c6b918b100c62c980851266164c0428a11058a014c2ec8009051a0834018812d0a8a3a842da80a509fa006c050856913660ff42878459026e17ac02285cb10ba217c42585571ce62182050c593025a1514052835b15bd00c62c9808514220a3410687fb00a600241a982c5179e19b42ec890f15ba0d0c1aa835b06b23e541bc803103ee0f7c097809b0026028400f8615011e2bd42d681370b6a0edc08088c510be22240ed8c168203176401681ed03861bec0808f5c83db08342ec802d0c7219ec3ef87d90e5a1134134845f102900c60f680311b1e15121efc00906a60f7a1bcc02d04f207ac5b985470a8a0de42da8d8f0182147425f900d0a9a39ec455845f11710f7e0fb812f2752004c52485150a32032a146c59300a600241a98a11058a02b4735861915ba23a41a18355004a00ac1464353880e0ccc1c6428d9cd60a3497782710026052415886251f16032c2f5848d0d361fb42218769005a0d4c21b83a5977a22721a9c02d086e227440e884f00921142162c07d0b2615142a1812f025a0d4c1998013065603e41628e6b06fb001c13842c580a6021403e85930a8a150c097812d06a6002416285ad07d20f7c1c54353808227e459e42c58ff601040af840f1f42066c2ec851b041a098413e82c5252222a446189710e550986425888319be0982162c27d038a33ec955849680a74ebc042823b0b260b141d280530802060418b83590c260fb2029c2c51e5602141a9823b101e164c0298af512fa00b41be87fb221a2cb410689cd10da44cc41781c5178227721bec0ad15be27e46ee814880a70b142c98f2b010a08ec1a983a507fa0d5451c8223101e00b42f58615003e042c1be80ad00a50df63fd910d012721b4899887280a72b7c0128c9d00a60df404943fd95ba15a44d98bc9148a3e1456f43538476164c62c86b91a3a0d6c02c861320710b16042823b0427164c03e8041031315142a187d706660cac4d540858b2606241a9894d0c9e27dc500847704263cac1fe816507fa203c795836b058a0214494885a87fb2f3c2c989a4858b2f3c1118879106e213c15b81d7080a114c452421398b22f3c2c98a010e762534004824f0caa0b141fe88a9114e22942698a9304250ff62c9894d14021cec5e78c5900121954162824f0cd21da454984f7101e1704109c52b0af2154c1a18c2308b20e2c475821307de0ff4483826f0fae15142da8ac51ed919a63c587ed0cd21a6426284d3118119a641388bf110611a44bf44d38fda1b8c40242c5849e00241b5802d119a232c45d887f114223240e28579132e1ef43f6862f09a619a41628d36932f14ac3b48a930aa60d0c6118459071623ac10983ef07fa18bc48384370f7612343d78f6d0d2511de2c9818906a6280439d894d13ee11dc4ff88071382200223bc353129a) (ReplayFast.packedGroup 6 0x15ec420473f8ade1a4439ec8350b06211217dc56f0ce6198c01683350daa0bec420834b0e531e5c5c080090dc6023421f42fb8cc615bc36a802d066a19cc11186590a9615e4422900b0df610646c182fb201220ba37dc41b00591b9e01684cf05de0cbc1a5863519761b9463481211c911b9620c802c8dc71bcc7d689f11b25096e12d845e8dab00b419a8691805a19a6724812d0a8d193e01b80ca8c8b00b42f58cd112763922320c675005915de44d88e311ba15dc4709295211645fc34a91868c7317ac2d6873a87cf0f9c40545e9843a086c09b85e88c4b22041d388c68c3f17cc5178cac8c330ddc0034615809e3212202cc27253a1fb43968443080a013c2258e9308b621e415b8c08880b22cc43d88b7080a20e22fec497111917d607e867911b6149c2ab45ed97222292146c28d116517a61588fa88b9720e441a850f102516be91b8b9f0be611122acc81d113a222c287c57b0a1d155e46a80fd11ad14d611587288a5f203c91b852f0be614d414fc2b7053d14d643d887d10ee21e4268813d068e117458f429f8be604f4115829f1ac21a6a297c00b116622fc6928895114a220c90f845d045607143e3929d008a1fcc04b86cd01ee0bc228dc8d11102101441f4515907220ec409852f1069143e1a3813d009211941178b551b0e1dec32d8dbe81e3200c7c6804f01e21fda1f8c3f10fd913ce44a88b3117e209c270c04908ca3212222c13d0d321fb43968443152615542ac865b100604f41a38571103611149ad44d393a6134409c88c289770e9c4094499809e03c224bc877074e206a244ca9d101d121622d86e688ff036462144778b1e17843c0445f8af614e2226c2fb17a510a614282cc881f10a433d42f382460bca200cedb0801101e378867a8803235c5a8853485e70bcc0c443b39cde0ecc0c443fd843a1d8c10c43fb84fa1ff21f1c5b307c63eda100c4c71466080422543f58b1a0e7c3e187a887d316241ad85691462151a14cc845053221020dec1bd10790f8611f88ff004237fa1efc89d091e22ba0d9cf8f05b606ec0d943d38ea220f21dbc0190036144416e41af856e06bc5e3888087172ebc45c429b8716217a0e1c129038623d414d43a583be02b4751439d9d1a224a1c5cb1310ad0e06005809909861aa44ef43798d6630f21a5c58918ae262c31a8b9686672eec013430d89920c3482d85c70a864ea44f983b1215e2d34966430d9d6e4aea17fc0fd05fe280420d803113d90bfe2e385430992008c623906a85e70ecc2d842ed8d4e349a16bd02d0ad90b16474832506c60f843f48e38855316f4451429b9146124c45e428d8a4e22c2079c18101e509fe248880684d3057c0928af704bd08ee879881c83cf0764505827f0cc6079a109c54317ce17920f7c34b079e0f4c23941e1a61a1a320e8c9a31c1a086a0c4c0051355019e85586632101016e037800700b61ae40338c570e6e277c40891a7260a031c194929d08d23c820b5c73b0b222e647b1864481bf1cf47a7406780de016c35c8c570081016e407805b000e11f435b800900de16345088c5701be17ac39d856702d602b448782d700ce050c80784fd05521224242838d0a3203d20b5c0df0e7617ac02d800708fa1adc037858d142220040b5882d035e217c45c8fe7118905ae400802d100605ac3f687eb08861b040c485bd1cb220120b5c567100a13440b585bd218105ae2688493073a2fd46a68149071e05d424c40df80b6001c23e86b700de163450880df02d6077c3f6844303c2074440041e190f6190417f41df8d32017434d41d18fda1fbc2218aef031216f45b041898ec2209442b8df1116105ae06f85d9015a1fec1068ea30fd61fcc36086cd0ffa0f5c13e838081bf22ac444882d035e217c45c869b0092117c3f68c850e5a231499d81e080b7001c02091a700b6203c30586990fd61b04408802d01be202202dc80f097e001c020813900b6202c00391a700de24b402085f300da22f4249857902d6267415b822b027a1a6c14f87ed0cb62a4c944416b925a00b490487fb008208fc47484bb1dda066c15886d5251609e47d7859080b7001c037892d11ba42c411f88e900b61fec25d80091e0e3bb477a819b05621bf40c5840106ae3ebc1c38fd1077e39aa02dc23f11ae094415a87b503160d0c22c805b00c2056e776815b033504e64e987611a4a134403688c480df2b640374107a5ba1fb206fc06d0b7a413c33d406f800e37042c6804100de25ea066c80900da202a063d3051bf2041c26286e500da22fa037c29b0d5225cc4d38aa6800f00c465b8031005a01bc04280070476002401880c703a203340978e3101bd04be35a8c5681bf1cec61380df0d31031e0428007006200b409788dd179e090c063412f810a00c462c86b51c62001c11d873b005a2f3c1118243027204bc41d8995107904e601688a9114e227c4d688a0825f1cec01680df0d3217a475281d7037a11a466c41079186131446640df805a1fb43f587690d8213dc56a880e818f238c42388e11aa6217a003c031012600b4003806f808202b403787fa800f00c400380938b26092452080c700fa15142a1812f06660cac4a189e90025001e0188593005a037c1cf800707f6090c20586b51e4e1af40c48e1f0b924a82003c031073e02142c9802d0f5201bc3fd818915be363c64e832b000e))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c32f882510ae220444986e50736119457084b388361d821c5c02d083202a42c6889b0492222411f885f049620b42c3802d0cb20e6c232841b07162b82054c0a9096618343398a110492092c3228811005a1064315464594221e5c40841c9805a10641cd841b0cb218ac44d882d10be0e2c0e488888c57197c3da88248c1b00b425986d5083205342da80430152020c1c786590ce6284411182491c92106c74f8691024204dc19b843d224207dc0c985e5201e17ac10686df0482212c42e886b10a5178e4678663107915fe46286631075127624e802c8a83184c2d94533803a006432644b38152150224ec47b066a1ca45e7448791c6198c4224457908a199c2ab418786ea059c0c38e850cce204a228d08910110efe753862b0cce43221bac83b0cce22f216fc8b105be21ea189c1c50d950ba640783f70f7e299a16ec5b71be9098e02787c6842b207c43d82e91119045e4b686790aae43240168eb90012261c70b81e3104a118c44080fd01060e3c20d8c27117a2f6c3fd86450bba1a641f783f70fda224c2218b8681530b740168e1701fa392420c80a91d7225b43b5814514e2261c2b38197068617ac4de86990fda1fcc22186cd089211440228b5b05621bf40f18463022e204a0f1c8c70cce20f20b3c8570cce20ba093c02d0832106c32c881910fa127443d40d590ae212c42e881502ce3acc42640a9805a106416e8e1701fa19b433989bd0d52088c05481270046092c3fd820d17ea1b7c3f687f30e5a1b3430780d503c642ec42541e3884a1fd20c3c8bd1406215a093c673044619b4354802d1c2e26f4127880901fa203c0168e490cce20cc29b869d1d9a07143f988430d9a0dd4175843f04f2115a081c57f106502a601684390ce6088c33686a91c2e26f420c8e4905ba03f4041838f02061a4c13c81271d3e04dc09285b10e7643343f687ef0e421cb457781870046092c1068487153202a412e41878cb2078c1208db10a6e199c4404127805a10e434982790ce6088c33686a90832106c72480fd0cb20cc46c0860d120e266c0ef87fb041a203c75087ed0fd61cb439c821504be057c2d84103805a10e421e866d0d52385c4de8419083a392407e85b51c6e0efc34381270ff62fd43f687ef02062c2c3968aef1b1a3fe40fb80d51dae159c29985eb236d040e37f8102824f15440bb81870bc5040e0168e491d4219b43548673049e03f440786870b6a088c70b89bd0836107432c87fb041a2fd43f687eb0fde1cb439c8aef042a23ec27e801b0206193c04d826302be049c7db81370bd6081c7538c911095085649f821517bd0b7607e802d0cb2190437d8313066a199472484191d3e050c092866d0ce604dc0908a010d52088c2a2873b03be1a1c3f9833905ba1b341208c390ff50c4e320802d0a8e10641898e49083a04846348bcf09661f0e7fb824e862700b470b80fd1d720c4c33244f195de1dda0a6c7910059020e278814d0c82020a3bdc02d0b8e39bc724457f905e12ee25d883885ff208c457885500923a4a041c14d0ade020c016814d0ade385c07e84f105fe00241ed92370afe19ca2c1c7fb056a2f2c08b457f81fa00b470b800907b6199412742ff829a15bc70b80fd09e2196475c880f0ce6088c2bf84410e7e48dc3b182ff098e11ec39d90cd026e1fbc577825d1536160a39fc02d01fa0cd41ed808d0e2710fc5a693531c91160e2c188768aff053407e880f0b0600b40a684f10dca03f4407871309662232278c14d09e2202407e8667152113c60a6802d083213c22adc57f0aea236a278c73f00461fec2b78e1701fa19cc508824b0ab613c458a880e8ab715fc45b44f18afe233427884630ab51cfe2b789af1c2e19e42ab88b10ce628441258b150c4a215a0a6c811029a197c39f90f11376092412588250ef623544ba857911a21adc3dac39b0cbe235444088570cb22fdc39687470fda3bf486087fb03061d823bdc65f21e226ec125882504921cfc42b802d0f2e29847e2877a8f2f197c42b865f005a0924125882512ca1dee312841911611cfe6e190f08ccb392420c81451d3d15064ea881087d322342c188b682f7209c45f8859092205ea0a8c88d0af622ca0a6c8110cc615bc0168673029a27141b88151066a1b5420d8845106620ec2bc81c510822e5c1f4898b170216d441c85eb0dc638d421f87ef15de18b41f7838d05f702340044151829a0dc4016856f138a19cc11188110cc61cfc91b873d066e0cbc508824b0f22150417d802d0ade19cc3c8854114220dc44e28223071e160c7e7888710ba19943fd81510bd61cec807856682a3217432c92b504821fcc0a886cd1841199601686590cc90bee0168659103622644268877038a0adc17d8665a24200ec019866500261cec551817c85f721dc01687fb18421d1c20c872d267622320a6c56f0ce619b4408866305f605344f1873c8ec722442c188cc8dcf15ec464414d805a204433182fb0e7e1b9c19b856f0cda1acc50886730496053401684770076010c32c8e49137a04b41718c35224207dc0af91f10ff6083413c9196829b010c016814d08ee00ec89087fb137a1b7c5ae87ed0e5a110c9288c011a422e2a373c02d0ade19b435986730446196441e8835106615ec42086e70ace04dc724841b028a20ec4178ec7152e36c239fc56f0cda1cfc348883505de) (q (ReplayFast.packedGroup 6 0x38c15380c1055e00040be82172495004633880830152035409c801100ce1a2c184810880cf020c05480d5027200b41c7841d0ce21ad4339858f179e062c01b802f021e004c19b841900ce065603e85b11cde46b4992410f810602a406a8139005a1074017818b0ce21ad4339858f179e04ac0168419087a32f40334109805a2f3c00586710ce61a2c04a8419087e04240878301061e392419b853b0a7e01a40098bd50329004601686710d6a2f3c005818b1c92106c20c843b0872004434580950186042418081e300d20f0410c81310a91078e84a84b88317092c0c54139a1e2092c01687370272497c3588b07212e05b60058098827300b4878824b0ce61cdc01c841b0c42165c6c581f51512063c0908419022e10fc73b8fad05e6188487881390d722d2414290a70cbe42fa08bc24b0ce60cc41c184ca81ab045c0b680d5032611420b3c16702ca199c28d4193805a09a41768380822f03f4407802d0f4a03540b680a90326078c1cb816d005a0354719818d0562166407e80a90106195c1df829305760ae415b816708360dd4262839511a23b4434c87ed1526155409b82190cd6106408b43958106195c3338841197e1a643f68a930aa60f3c1ca418d831a22021dfc7fb23020ad40c64397856200b471980230ff62ff48f191810be6066c09b86d30f4e1fbc4de869883c700b471981e310fe008c7be4193805a1e9406a8e3302da02a404186570326008c1df85f30d361fb43968a930aaa04dc2238419115e183c11f839712d5111e01680d5032602a471983bf0be6020c32b869b0fda2a4c2aa813708861b9437d844710fa21ec40c84631d0a32147c4884a888f1fd401680d5032602a471983bf0be63d1c34d43bf80461fec01687a5110623241df8e7f0df622fa1dfc8271e8e23220c9c02d0f4a05b4054819302da078c2f9869b0fe61b3401680d51c66111c33383be888f4a6c41944299d2e0b6a1dfc16d10110b768418e2c854b195c46d885d1fba4d2a12ec269070103560b681870dca03520c9c8d10cce21020c3c0fd005a129c353890b0dea3fd40c2819316b21cdc6a782a481ab00fc07e873b02da02a4041802d0cae309c12e8187126e1fb45858a9301aa008c13486030aaa203c3fd82dd1182221441481c517b6232a16ec137077e0b7456343bf847e24041cbc19b0eea03bc4f742699b921cda06ac0fd015224dc3f78aef02da061c0b680d50cf203f422b873b01060efc2db8808830f00fc07e8679224a04cc3a7845701aa261c0f1818712de29e208cc6a9187e046212ec03f184e03f439d816d0152020c49b87ed15264244407825d0b6e2c9a12ec083184e0fc449b416d81fa02a4041838f005a1bec37284ed184e0974214816d0e7624dc3f687ef15262bbc13485b50d0a0bec278880f14ce1ffa17dc335179e164c6c182fb087d09a612e842901fa1b94054838f0df600b42768c2702da24dc3f78aef0fda2a4c51d86a90c821a4c24682690ce60e5c1ed873f00110e5e0548c27126e1fc43c787ed15261cec04184f1101e1ffc54e880284d31cec05480830cae164c85584f104d222dc44c845f11b509a605491010e76020c60582310e8105b601685c719ea16c45a6816d1c91097613c86e5071e1bec01684ed184e190432c839704ba111c3558e331a1a16ac2d8866b066e17ac0af8699120e39243f587fb0e7209a4106825e888f09742c982790dca1bec01684ed184e190407e80a901061cec85584c9095e1a244cc89070ff605cc3f687ef0fe62a4c57786cd220213c42c18c63101e111c3e98c0a899303f42c9802d09da42ac39d839704f2195c78b868d0cd624dc3f687ef0fe62a4c57786cd220213c44078c0b0aaa04dc09e8231038a111c57b82ea84bb0e5c372838f0df600b42768c270c8203f405480830cda1aa4264873b0de624dc855825d0fda1fcc75c8a930d9a44042788583120e0cdc2a144f18cae475c457425d8cda1aa407e86e50df600b42768c2701524a743f78aef0fda2a4c320808304b913268d685b109921dec717425d8cda1aa401684ed01fa195c4078a010e76442c93e825d181614e490c4397805a396c1cb44ed894e1a9c70b90791cb63fd2223c25d10b910a64e5802c878b17cc4354011802213fa189c48b0d8d0826657818d8cce20ca06ac8430cce234a054c0a90b0e0354228411982320f140c68b4c839316d42d88590831700e480c8e4881ab02a4041838f005a161c2c6858b062619c406a925f039200e426184bd24c61e343238ef51692086415886fd0a821cec2c8818b0d36197c3f785d7110107260168419005a0e2c1048ad903910826016838b039200b41c5820903060a1422381f31dea09d42148e4a84130e6c3fd82090cbe20b444d907308ca1532104c82510ae224c832895481ab0c4c33880a9005a161c2c6800b0b16196401181330d4e0264372838b0bb2083406a86fb184e08221c5c76b1c910c4e054858b0b1a161c016866b049208fc125838b0046106c37590050b6a10643fd802d030a035439d87f50626233445b84ed110e2264230939a86270c4c446888f112621dc4488e8509e22d82189c0830c1a191445788ad10f63acc238831281ab035442a464588ca0124322887f10fa299c2788e088c8b4cec2eb872e8c1b215c31288b08717092c11f8249015216342c3802d0cb2) (ReplayFast.packedGroup 6 0x7de396842483c70124396844317ee21dc3cc887c83931cec1b88965075505f62328049131e088c398842482370af416e40d5936a278c26740a982fa20b2041c8cf0cbe231a033c0fd101d003606a881101aa0724878806703c608fc054811b001a020c32f889324b2197c41290f1021200b412d88c708da07dc20c839a84b71ac44ef41f78cae131c851918905cd078e42b865f10bd072603381c90152003408d884d10b22054041802d083610644298851068e11940f184d710b5078e08d8067039221340068815005a10644288465015221641a38083071e195c03e85ab0bd6096a0e4c00d01aa02a41c7802d03ee10640e4807d1cde464c2d591ad0b624ea40928c350a920cdc21e84390026078c1fe8243054e10a41108e1f1d5601920f1c23f2031072601681f70832106c08d800d01aa02a404186570526072439d81e3047e04b480c81f1087a19c42a490170b6a399c1dd82a50d722d244de8137076a2be440542a5805a00ec39d80050152046c1b3800d01aa020c1c78ad9096e0aac1fc8137024a0a9415886fd23be0fb43f784bf15de203c540917c854b2e544ec41e38e76198c41a88391082121c1a381e30d2a23f20e4c58f005a0dc420c811b001a0354054808314220722149c82d11ba226c47088b9252a231423284d683ef392401641e38cc620d442188391082248c41941c98bc6195c0e48663105a237444d88b921d241cc72e41c98cae20d43a8819082370034054802d0012046c095c5930255046e0168e4900ce035408d885f005a43c400681c9033625ac077841900c9072606a80670236217c01690f11422165492f88d70152237409b841b08322314218839a823700b403380d50152020c1c7865f023643c4084885713be28442ca925f0dca0e6c724841b117a078c4b589d90242049453481c905ee0f1444041e3805a02a4006838f01aa019c08d90f10cbe215c372841d1c9228442ca925f001208fc084808300ca006c0778369043204dc0908125147e072421e838707de078c2d883bb1ccd078e469873b157e426a0b8c0331e163e4a08dc663005a2f3c08d8593105e0536804812b8832049e19a8d828237164c36a40938cc612ec419406783f6003406a80a900ce024c08d865f0cc604ac44085d911060dc409e812710fd04ae80586e502563c0c08488250736143c449412b8b96210208dc02d0cb2195c416888911ba402c44d865303c5024e00680d50152020c32c8657012620b446e822f027a1b9445c804904161cbc3d386d11541024e08d806703f60034054802d0cb2195c32f8093110201f437c84190f65024e01684190cc6046c00680d501520e3c016812b11b6209c0848841116601f40498ad90b622254464802f062622fc7428491159a36da095c6630236003400481fb01aa02a4041838f005a196432b812b0d6a07dc03e81710b5616c448685eb17e200bc0a6844500e2309a0fbc65f0cae4c141cd8ed108261c42095c12b18b228a4878412b8cb2195c514890c8237195c041873b02362a843d18a1b01aa04ac2c88df48257195c041873b02362a843d58733027a003406a802d0cb204ac416822f041601240f1c419117104ae32b80830e76046c5508a930f7a019c00680090152198c09588191052204c56c81710e6904ae32b80830e762a843d587330cb208bc09e804f0415046e39d8067001a002406a80a90106237444188d911b6209c08486630b72210456c8171119222541fb846d0635019e06a80a90106019c08d873b0256237446c88db032b16e454087b90e021b72095c08300ce046c39d800d03f62fa432c8657027a04aa0b8c3db0059046e033800d03f62fa406a80a90106046c0b8417d8cbe20920b8c109027a196432b83ab02573f746d8411b805a1064054800d03f60dc40338be90cb20adc08d8db104821cb453a87ed14663fca08dc1fb027a3f3441383a71165019e054838f00ce046c03e858f186a16c40a687d68237019c00681fb17d203540548083071e00b432c865721e2042485e872b0e5e1ce43d38aa10bd616ac2e285c3176600ec15b90f102361fec32c812b04f2097c0af85b2825707dc77a85b2823724ec7358e2480cf003406a80a900ce497c08481fb0cb22fa4185410991a2197c46e406781aa00340fd8be90152020c1c7865700fa16ac2d885eb00ce2374471813d05822a82033c15f05c207ec016802f0ff60a940e28010805f05dc724401184fa33ea006c02d0832106c006824d0446020c05480d50272062c03586591022198c226400d805a020c05480d502722f3c338800b0022003421d868b012a030c07185170235003604180a901aa04e4016841d001a00bc1c7843d032a03540168083015204e40c5867300ce106c2bf8bcf0b1e24bc008880f0e7604242da810f0cc6226c0b888dc821f20cc43588388213020c05480d5027200b4339858f0e76003421e818b00ce106c2bf8bcf125e107401780370022203c338800b071e15243eb91e70256004c1e183ef0a32025c01382750aee1b7c33185dd038a20ca033c0830152035409c80110ce6163c85a400d810602a406a8139005a107400886730b1e19c45e7800b03160e3c3458095083210fc07183671c92106c19b853b0a7e01a4033800d0026044435c400d812a038c0069193128a146428984b707da007c8b48cfe80cf))) (q (q (ReplayFast.packedGroup 6 0xc6400381ab06820ccc4018ce908b604140568eaf0ee620141a4c69917062e9a1a0c58d18b20d6c67b8add0ad218d452243198b1a201c330867906320d6c1fa84211a3a095440285eb0de2071a18cc807085a125433083330632037c05688031012203c402845b0b7a3c3218cc42d092a19840d5880319d2116c056880513fa013c704416b900e1254330842d0cf205aa159d273080d07f624a82b3103207f44254313916e21444588bf30b7a48ba182c4c5102620bc419863d1549010e21080410086040a167c807052e108440287fd0567077424a8af10ad64ae214bc1dd100e12541998d9715e24b6495c87d9139e207a114c679076d08166ef819a83df122c18990af0ba901fe4488c8700fd061e12189b4830b124c403880b0ffe1fd4262861e82cf059c116842d005a0acc813818682cf10b438e87ff085a00b4247871882231c7440e88251046123c63f40af902207bc05781110fee1a9c4ef86a70ce21fe411186a71a4e03f439d87fb11ee1fb4396804f14d50446057881102ce044435381850ff600b407e89cc830f019c40840af90220c142fb802303de0b840b380fd040a08a40c38845015e210a114c0fd0bee1cec485830500460b848c8420581fa1cec44c88971b12224a0c3c81102ce0c140f78111101217dc182818701fa3d044148d65105507be408816702221a9c07e82050bee383c182890b0b6a07bc1298877110e206444288810afa08a443c425383060a2c0f941ef8d4e383c2da85f7060a061c4858023022203f412981ef03ae20cc4098835108620dc14b8f2908d61e7424687b684a7217442d8857102a2134427857d045314a43d041ef9c1e16d42fb890b060a008c07e81ef0452211441a8843107e15f43e7422980460c1448585f703de383c2da80fd0452094c44c8ae7112d094e08880fd12ea0b3a114c6a703062014182811104a608a445842cf8f9e3d0441441ef914621e40f7883684a722044128f29091a3732114c0230451081640881670ffa081456c822982220322102c81102ce1fec3fe817d15b2029c402811112a61abc41f8825112622c442b8229084a012423289e0823720e445a88b710a222cc3e8811a833b161c4e2417d95b214b405388051a5e1fec08886a701fa067470b84190d2a15bc3388b2d044624d41028813107205f4417420581fa1cec333820509a2094c294885b02fa20a2129c52d16523d9415e8d94840b199c45a83c7116d06760ce87fa83df34bc45380fd15ce22a20cec02d0a5a03f470b85970d761fda088c6a70ce20934088819d0ff904463538671049a1cdc07e849b007e0c643a58ff5168e23ec088851f0a4a137c208419d81fa203c0f7819d0d4e35dc338824d04463ff40268e170ade1cdc40282050bee383c39d85b510d6446a102c8050d4e1fec1068205015e20e40e288430692382c13c8e74840b199c35d41ef8d4e19c412682231ffa03f4026880f0e6e174416784cf13b61fec1068927100a059422384d11a5106763538671049a03f40268e170ade203c39b8d772192220441f819d0ff61aec69484b3005906762fb8e0f0306234c2da87610681059e40886a701fa1f2c70b86710b2606740358737049a3ff440781670a362f420b3c0fd02ca059c3fe86a70ce2088c07e89cd0ff617dc707873b08a216d46b1419d90221a9c338822314120142057c5ef107e362441940518d4e19c41118e170b261f2c07e844d026634bc39d845100a20ac497b87fb165a0af442e885b1b2a20bc42b89c704a61f32028c0fd0f96385c2c986a70ce2088c22681331a5e11442b7805111be21744228c93027a075c58e405181fa1f2c70b85930d4e19c4111844d026634bc228873b00a2216c2f3884280a3113407e87cb1c2e164c3538671044604cc697845100a2297416e885680a303f43e590951c2e164c3538671044604cc69784510e7641dc2b7880506d616dc057882f09b61e543cf8701129e1eb43a682050d4628dc0ce855d0722134426a805108e21d4c0f740af81fa1f2c70b85930d4e19c411181331a5e114439d856f05ba04f45968fa925ee12fc057445190b2234446d884111b2075c33383c6889b1f2c35386710446385c2c9856f01fa093c0118d270ff6083439d8447089a234446d8ecd11b111361068447089a237c9a5926f10b911361068ae90fda42fc3968ecd2691111e44288871096220c0ed82dc87eb0fd435c8c56887b17ac2b2443b90620694478443988661d943808785106206940258e108827218c63843cf8a4e011e0238aa0878703e47db43b78b2627148058618876b06c45f7439b8d6e19cc7318654872f079c3b94395870610fa1c4c5b90f621f7c5fc84710cf50e0605d8026813f346c0218797013d024e33c80930bc50dd6006903e8667201c2638802866316344a3431b91222cdc46440b5895e2d3424f8907016a166a187c68f16b22a9a0f9c2430d7a0b2419990348173197c2de81c51bf5000e0f981f11dea09d41db93a50172000400191d486171e34261430980461c5472485cf028a0c060bb8ede85e72f9c2a1838d05e628942f242f38a860e341c485c91a250bb6795841900bd0b9e358812b00610b0603e895c857703f420c8030855f110c69042ab9cc21512153c22f12350a961178425152e328a149c8dd1192209c8348882835b03f411f86a90359) (ReplayFast.packedGroup 6 0x203c0e68c41194e04a43ec87e30e021e3c519869e839f10b40528105030a19e40e785870b1a21c464380ad100a073412186bd008a07f439d8c8502fd07f60e780a50cf204142168807092a06142c38871039a090c2b985610abe051435e80ad09d620142c6866100520c9c79d8bd70b562dfc1dd87df0fc60fb43b4878f03a2040a0e6c8070b1a161c0828333085a029433c8495030a21c40568805039a321c0fd8661101e04a44c48699034a1f7c3ec87e307aa110c3c780db12c2367a0e7c6791266289c0524185820a201c33c842d092a198402d8c87151e0414216867900b6321c0c280a5047e0ccc4038661039e1a7434c82b10bd61cec4ec819b03a2051448792ad100a13ac1d1835d07da0fbc7b88f12839f08fc3b589b500423a0c4ec4185814a041419988070cf210b424a805b039e061440741cf885a010419986790c0a1fb20c2d0c50d320ac42f989d9112a22cc0228c61153d0416052842d020a061411f867900b6002c50889df0b2e1ae47328bb4830b029408288070cf210b424a8661081a0fd438e81cf084220140c289df039a3dc435c850317120ac4350880f0c463c320e7c4dd100d04160528807092a19842168679020a1f7c3f187690f1e073c20683f50546040a0e7c1050fb21c043ef8769014a201c21686610082201440784c5039e2b2c2e041cf8cf207f2082c0a50cf219840e7810503fb318c35c8e031e4d073e052867907ea07520c2c679030e1302082c807092a198433c842d0cfe09e40528041100a131408280071eea0ca476a8af1208224b43b290350e9a2aa2082c42d008220140c28899100e10b40208805098a12544078a9f0f161da462985c082072014407810d098a410454f8834814b10b40828805015a1fec0208661014a06ac67640a5900e10b40528103020a20140f7873b0082161c33080ad0ff6073c7908d3e83df010405681ee839f4abc3ae8cec820b04143f68769014a201c24a8661085e119c3ff4105900e041424a89fa820b131424a86610eca1da43a687df0cf616d4239838f0d3217ac2ce85ab1019040e0528105100a201c24a81cf0fda1da40818808839f201c26284950cc21a642f581cf0eca1da43a687df03d711cc33d8407071e16d42d541cf900e125433081031662224a0e6c4950cc21fb43f587f10ed21b043c78951153e0e72089c73b1572101a082c421085a01040e681ab0226041405687fb014a201c24a833317e60c4c4268f7f10b9073621681cc82d705ac3fd41cd8cc20a8a0b5c66119d9044e082842d015a1fec40384950cc21fac360867b0b7a33b402081ab101d041621680ad0ff601040528807092a224c08987eb0fe2079c3c7883f035623540828a9e8227215c21680ad0ff62fcc082c4210665040e20f87fe814b201c24a8661085a04140208805098a07349798807020a10b40208805098a12543fd80a50fb21c043a686990d3a0694239847507a211fa04ec9eb013902960e680a502d6201c0828113085a010440284c5092a19846f78103039e3cbc40141cf8c421a74860921f027614dc1259096820710b40828041100a201c6f78279014a12543308407039a05ac262906d052e0704081869d18760ac419c827102de4e9471241cd885a0414020816b100e044c2ca8805098a1254330871b0d6649b4676906d0ff6070434c869d0bd60ac457981cf039a07f46f7827903d507f6216906d188a1f7a0f5c67b0b6a192c20484030026007c0518270814b19e41db816b100e041408984950cc2029416781eb0205070633081c083d710b48368041100a13145e781eb0fe23cbc84741eb97ea1a748f88c3b0562343c61a832b03d600ac13840a5822616542168041100a131424a8661275e200c79780a482d7201c08281130b2a10b40208805098a19e40b583b703fa1d7410080a5814a47c2100c7eb0d8237bc3fe82810fed07f60b58bcf044619e41db8807085a04140208805098a12541008815109628b455287870e0207f2100c67902d60edc4038105085a010440284c5092a198410087fb17ea08341498f5b03b61fb440c872d054d080626284950cc207f43fa87ed0ed232aa0fed1f1187623a20b5c809100e04140b58113085a010440284c5092a19e40fe8859104e2cec420900b0526220c11487fa83fb201c082816b022610b40208805098a198429381fd160e080407387fb0ffa08a63308ec71d921fac37886c116da3eba100c807020a05ac0898b070bb210b40208805098a19e424a8661102a212c516846901f62a9455b878904f21b047d7840683fb149c4038105022610b40208805201612540fe830482d7044c2ca849524da1d743fe87f9099a1fda09dc5270502212c0eb82270275044e216800711dd041633c81050226402c1fa4113845204142c688070cf210b424a86610666044c0b5805b10e202b4100835906aa095434c8c3b0bd6159c7db81750291095621688070452044c33c805b10e202b440284950cc21fac360880f1d1a3cbc458420195ae15942b481250bd6184c7568a5f0599044e1998229020a1634403842d092a19840d5926d19da41b43fd80ad100a0c6412a86f1080e044c3ef87d90ed2110c380933909ee1a64100859e86330d0c1ac8355063216d43788e211ab218240a48341824a3eda18cc3dd022508a611481058b1a201c21684950cc2)) (q (ReplayFast.packedGroup 6 0x1ac4330866d00320fbc03192350096036c4b2842d0082201424986b10e6e19843ef8def080e09e47d783fb0ff5018e02580db0d621cdc02c92330251006600c80cf0096036c4b286b113be10b4020880509261cdc02c80632466033478685b5012d033e02580db12ca1ac44ef866d085a1cdc02c85eb0c76018c1d280cf0fd9018e031801b09ca148c0718423240d018e00f84e30bf5006602580db0d6225942168041100a124c39b86610032018c2f58fdf080e1f643808699097e258c56c863b0bf5018e0258b07085a012c06d89650082201424986b10e6e0164330813b13be23a400c801d000a018c1b28459064612fc159413b80b2036c02586b10e6e48cc2168965008212d400c812907de17ea094c0db12ca0164530842d0082201424986610ffe260c217410b8ec24302067c6612469033653086610de2240c56386d910ea236204bc5ad1ee6194203bc10b00ae025a025c0590cc210b4025813b0252033440284930fee033c412922d046a2cbc21a87fb0ede1da437787df00ee2bc402284d91101033e3fb80cd100a124c067813b01b61ac409481c303d61f7a0e1c805092601645678af11bde1fec13c81f31d7d033606680cf809610b433c80cf015a21c2067c04b00b225d409d80db019e226444985bd0d2a21a2067c805092604a402580590cc210b40e1922d019e203a0e1c805092604a409d804b00b2036c0e6869503850736249883f162621120e1c661085a19e41c98a4b038504a602c80db0276318c358804d101e1a540258679025221c209dc0db010e1ad461f813b01b6012c02c842d09ea1fdc7e587fb015a03440ff416383fa1f7a09dc04b00b2036c09d89650fee19842168809210e075c3be879514c2058c4a5413b81b6012c02c89651be6252a066c42d01b62594020408781b6021c31087f700960164216866112ca0104530880b10122014293849302761b3c33f4087809610b440780cd015a021c40240cd809619e4438404b80b208a406d83711006095402581cd00b210b405f80cc84ab0164401823388ba1ffa066c80f00b220144058d010ffd012e0e6880500b203342c3858f0466012c41a8839108a1c24420404b81b603342c382330b1e15bc0e688050926016421686610096203c12a82450d2a0a5c40b87df0fb21da4380842f054622347a98c6c8547205c3f08aef0fbe2a4c3b484930cc2117445984e9038a17cc158862f04320db436d429790ee21ec384888284ab207c40d882726ba3402025c1fb01b601ac11a8695009508ce02c8229925e036a066c05901b613d406880db08563ae40fd81cd0d4a1fdc025c80509260164066804b103221ec2688a8301b21d92025c4930cc2205c3ef87d90ed2110c380883100962a0c219846b1119012e216881f10364d746ec83451c220ae402540cd900a0164216867904a244cc0f384ab0fd60ad40668e0b103d073606d842d008202b43fd858712c64efa05fc587017d016621680db00b20dc4003405981b63f1402c87fb0cc22734216867900b61fda066c1d904661db4401405981b610b433c80ad00b23f1402d81cd0d6a0334114869503fd08a662b8f7483ff20142498661101e07f43ef867b0b7a22c442b8dcd104907f624981eb8cc21c0a066c0db039a3f1463b880f0b1a0332094c42d015a201424986790cc204a43ec87010e9a04bc2688e0b1c6a044c2398475056217ac1c7809b0b5609c498b8676825f04bc41c41cd81b619e42168fc500b602b44028087101d04be45880d710f5021e33084930e1604a202cc0db1f8a19e421680db039a02b440284930cc2016437880871eea41dc0978695133a075c6cc412f8cf23dd4378892d0a7a156c36240878b1a0d6c097840b0ce6108c4ad824f1e7a021c70c40598cf210b406d81cd11de16341ad812f081619cc0ff8569049e184c02c8eac839b3f1402d414f91d205dc64785ad0372053a0d2c38f1cdd06865b78177030b26fc13a416b8342200a082c81f1e56223206dc0db014a43bc06d80a50cf210b440387fd02d62014082823f0796061423384691932206c02f8c86830b131424a86611e421a7434c85eb034a1e2428282e50309069626284950cc21b043bf81ea830b292c6f7416f8d3a1a6415885eb1f0e30742df8d0f0b5a23b4015817500523172082c7f7100e04143fe416b81b619842168041015a06ac79340d98e021d3434e80d90d31041624a86610e4903660d2847308ea03641e882c681b7201c21684950cc2041419981cd008220140fe80db0fd605ac360877f0cfe11d413c8dc481b7201c0528105066606140e681fd01b6125433089370d3201f465f82290cfe379457882790ff6337c1378b6f04861af40b7802906422452114c42d00821f7c3f187690f1e203c54f85f3112a3cac2e040db885a010440281fb0cf212543308f7513a6044c22d8f9d0d32069411487df0fb21da422183d52082036c6cf4229892a198433f8de515e209e43fd8cdf04de2dbc1218573040305d40a541fd820a07344038679092a198415890c503fa3cbc4e941fd8cc2201c24a842d020a0ccc0e682b1218a203c00381cf8fe21e3c54f8f2f111905ae0c2816a839b061408280a50cc210b433c81cf039a001c2c3847b0422085c33786b90d7a3c9a0e6c1cf056210b44038495014a041419981850cf2198443882c90d72) (ReplayFast.packedGroup 6 0x88c12287dd1d5224e4033416381fa1cec01f86930b6a054c0af85a3110a237c10188d882a70614137403d807a053e05a8e48807b03f463180230d1a2b4c5ac803c829741f420c88b682771cec71a911a807b00f421f41318fde2bbc3f68b0b0dee2e82095c66719b100f601e8e48825308747768dfe821723a40bb8fd0816b12c405a40d796de431c07680bb000103161f58e9709dd023673583371ada1522045c511070209da044c2c9133e1f2401388f8810309bc13b8295004d00de0da81b91bc609bc1c08220802f0cd45c08589002e0d2c371843e802f0cd45c085890a8e042c0988f8b05b21bcc0448081002e00dc8fb8d8f0945005e2c486f3066a2e042a3810b02623e2c044808102520b643eb841908363924004803d19fa0e34062827507de1bb43d282230bd616d42158811100a1fec4078b7b107220cc71a81c5002e1fba044c3350bc218dc01b8a1c81030cd42c4810b0de6020406b80dc8103162419a808105e600240468bce8103162408586f3076e2f3c044824f011a022c04086ad1b1d022619a8b810b12151c08581311f160b6420c841b1c921bcc30d90ad042612d401e835301121292094c5890c8e2122085c3350cd104062d885ad1d2e0f9475640f1801204aa071c679015e03f41ed40dd8f8628e206dc8c9275e062c0208895114a22fc2338003091e131446e802301fa21bc13688da8097012c05740d7936e00dc38940d387ce1a6204ec1dd00b21ff4331841b1c92201467687fb01a61a644188c3b14ea124457887d90e9a11cc23a83d1013a10ea069c1dd0cc6016433c841919da1fec20d88050ffa1fb43f5872d15261b0457888f3091a174c24885b511920bfc4ae8bff0de229d429582fb08be2242066cbcf18b2402417340978f4e2a4c3f78389126d018e0bb8b6f07fe062202cc7fd0097202c02c801903ba19e402586b10cda018c20d8077012e1fec20e8e4912ba05dc5d986330c860f8c254813f0a39025e40282b503ce1fac705880280ef106400c40638032106400c841b0ff20774078404b8096331202cc05900961bc447987df15262c2c00c81dd00c63f144e3853c80c729844e384192121016602586f111e61f7c46880d711b6359c7e28a60809700641b8866303ba19e40258059139a1fec20d82c102a60dc4407405980320dc446d80630ff6012c0ee867900b2106c160406383ce24f202cc23111b60a0446c831103521f7a025c0190836202c00c83710cc627343fd823103ba19e4025885d0be615e422a8dfd10b616d47248177031216b41ff84f880970a0433181d7056e346440740199002000e001804b15b2036a001c0031432058c249804b00b2006406d8003009a018c3308def080e3d3c13c8fae8007018c00c8059000622dc43d88b1111a03342de857d100a355c72c40038032203c0258003047e018c00c805901b610b404b82b1043601140698805008202b4066918100ee47d44ba88850b7a117429840d380b208cc6f08e10812f018c02c80971126220422e80cd100a070470540cd8006018c00c804b00b2036c330842d008202b43fd807712ea1bc439d902a812f10b42de80cd100a02b40318059003225d421680410006012c06d87fb00ee025a066c0dd1c1501de005823f002201dc47f40978032198439d869b1ed61fac9628884802306cc48781450335000e031804b012e033412586730ade000c3fc842d015a1fec00c866101a62204864822b1dfa0044581874302be16d438086390749034e3fe85bd1aae0f5a067c87b1162214413e822b0171000e40188050926012c125801900b219e433084d101be000c3f5810b1c163dfc0d7884c800710b43608def04f2000a066c09700c6016433c842d0cc248cc06688050926262414d84d1035e0572066c063003210b433080ad0ff6083406686f10e763dac2ec8c10819b1fe43fe842d015a1fec0ed820d012e018c33080cd0bd633bc3a28efc819b076c2168661074a3dac3f685bd0e5a20945fb88b0812f006440740638096016406680970b0e10b43bc88e9019a0164025809720e248cc216801900c6201405681ef0ff61cec5af88e50fd9018e06680590096025c83892330b0e10b43bc8add0bb2018a04bc04b00b210b400c80db008248dc40280970496203c026852f109a21643848850819b0164025842d0032036c33080cd20e2203c0268041100a124c14b80cf09a23d6c3fd80d30fd6382c49b8c3b056201f410240d38926198406940cf81b6016402580cd20e20064407804d085a010440284930cc2033c069c981086d033e02c842d0082201414b88b30be6071400c923700961eec3f58203231e1a6c2da88b50562066c56f8dde819b012c11f89b50032203c3fe842d00822014025823f1e4601640668dd711d248ca066c04b085a08fc02c8019246e3c8c38287a30fd60b2c2f9869b15d20ac43fd819b026e052c0dc81b1019a298c5b18828819b016400c92370559025e3fe8059003210b40208805012e203c2168041100a124c02580190cc2034c06687fb063e09f490487e50be61b3439340cd80fa053a04bc42d2466040414b809711660a7c428409789a215c44b7929c80c710b402580590ef2006433084931d5e0e942f5873b15ea05240db81b1003a2d8c87587fb041a175470585b510f62444428401981b60dc40258b0701b6)))) (q (q (q (ReplayFast.packedGroup 6 0x162c75c81fb04a20204199880701b31a9424880d9092227944098b0f107103165bf867d107a0a0443f402980261064009806d0cf2012c35c89130666203c0628e49110200a441940898e7604c409d406d809619e411f8865011242d2025c679100a004c34a804b00da259408a888100fe235408f823f13761064458886b0bd61cec38a802f1c924c5c4828152823f235444080c580fe004c20c80c4822b004c082c587002e1992036c0130d2a19e4402805900da0dc40669237020a32fc42282c11f221064087410580260dc434a80cd246e201411f818b01ea1cec724812d203207c404684190b6a0fe4082813709a2203c435917c820b22dc009818b047e392420c83fd116622d4092890120a6019207ac01300fa00bc724810105c501b6009869500b2012c33c8805107e2204468825b142223542b7806d078a10644e9406d802616d43788e49005e3bc47e88036809701b44b3804a80ff004c2da87150de1012e33c807f010214b434a804b01ea3dd442088390d623f142ba8c63106a204c28a834708ca0dca07ac06d04b6203a036c06d010201fc40585bd0a5a004c34a80c514220e2c2b7823d04f20a1a062c6210cf22014009812f01561cec38a93171c9219dc0d040ab9c6a1fac3f786c115de23cc75340818832004a03fc0130d2a201403f86b1110e058460f8419002616f432f869510f613447248145005220cc1c5819b06de08f2014c1450a5a004c0ee8029110a153c38a407f8a5a004c34a8679100a19c44ef866d044620cc2b7805912ca221c20c812f0b7a134418e82791c9200a4442871516de3bfc98b89be805334d476d4013836a02b4402867901fa008c0a780af018a004c39d80670102228401488c900fe001c0d84081818a004c07e873b029e008c0409191113a02b433c80af185a03f40d480850d32229444582af0fd90206062801300ce03f433c80af0e76053c01180ad100a00b42478029184e1a640c28c53010201ac7978105223502063f8878f091e00b48368f2f0d3d00a600980ad02fd004e05680c50cf202bc0a7802301fa201400980291d72309c407906d100e2004247808119be32fc2f98ee081031a644b480578366123c34f40298026067c05680c50cf202bc0a78023100a2b7c0408c2709d6015c5d8906d005217ac0558045190a3914457887b036e2272055c14f0cf202bc00980ad018a2b7c04084eb033e015c5d880290c26002407e82210ac623aa014cf670aca251c1aa80ab005209c407a8295023d015e33c80af190e02b456f814f004603f44028c2709d6024406581151c82015c12282f90372123c43c8481111506e641e88a111223d04411405780ae086a08ac805005a07ec6dc8115119a21fc463883d11223d0453e8438822b2014281880f07ee20d443b89fd1e7e384408680452419032e3c5878708861c041a44091916e22bc458889d07be223478e841e810302b40628adf0026067c33c80af029e03f440282b105aa0b4c10784fd184e184c0cb831712ea321c2b282110b5616cc1a183250cde16d447d89090d0a09ac01280cb101e03dc01588af10f60f7c44681c507ee18c2015c6bf1c15004e0cf80ad018a19e4057802301fa2014040858d15be002c00981e1005609140dc82d505a6007c275861300ae045455380c3012106e60f08219023a157c08a402b818a067c040801303c219e4057858d190e02b4011880516f219c4015811d022a17ac2af8e15190904765db8aa6822b241c48489250b5500ae0568679015e201415882d505a6084400f8c270c26382c2b687ed0686110c5b440138b1a002c0568adf0cf202bc0a7802301fa20143358c2709d6015c10e821b0abe158415882d51456303448b8b791c7e047470587eb0efe00ac47d8399002500ae0078295082e0fb41c7832708e600ac24680ca80af321c0148325064e045402b82d7205a085c2d581d10b9a443a08ac04516f2387c7c98c8501de17ac13889090b55020607e819f0b2e02b40628adf010237fc111866b1411020605680c515be03f40cf85970cf202bc0148325064206e40408245201219ac7c9838703c2006c08a4081815a020410082188373031433c80af01fa067c2cb802d0562041c862419f818a008c0568adf033e28042e3866b0b0e377c10e8029064e0c8468640c5829e031401182bb03a9042e43c88a91142222c14e881c818b19e4057814f004603f40568805005a031439d81b1098a464424781ed0d3103160dc81af0cf202bc01180fd015a031407e810b11d23bc401bc6fd006e1872062c5cf121204d4474842302ee4c0c5b786fd042e0d5c22c80c507c5040e40284c50e3a040c6dc41b9804607520dac019102105fe0018811029e008c402842d035205fc5d881af036906de41c83df1e7d06d6001881101fa1cec05781b109f606ce247842d20da00b45478e348363233443f88c7107a410c46541af8b1a102a0bfc42d000620440d4802302fe1034064417f8006204407e873b015e10b44028c870c2a05fa0d4c02301fa161c04281d515be16920c2c003102203f439d80af1192220c46d884111b213142478f3f104e061479582ed039e1a620c2c003102203f446d904311a1053e3548252807b41dc01e86a9007e19e40578c2701fa24dc3f587af0fde2bbc0a78e4902c609e43f986cd0e76057c09282650432) (ReplayFast.packedGroup 6 0x140bb802f121223ec5b78eff017a028c0e5803c805f009c0568adf0046201400987f91de22e3c2f5802f098a20f443f80d103ae0adc11284531f9a0902017c027015a20140bb83b30d1a39bc1c78fd11de22b7c01180fd18761fac3bf880f08f2026c86390c3205e248430e845906b607a2013c013005e01f42f58419083620147248b6f218e02ec04d8037004e38cc47d89bd1cde077c1c78d070fd5009e01b802f1c92431c20d8b6f0176026c13c8805083201f44088333004e023c0418e6e811f16d46c78fe116ee30ea041c3330bd60e3c2568478804f00dc20c8333083620140178e49218e2dbc05d800101c2026c13c80d700fa17ac73586990fd61b043bf8027034a11e201bc02f1c92431c20d8b6f01760004070808301ae242c28e851f0d6a00dc73583bb075e39ba01bd0c716de02ec01b408b8d721cda044cdb10416143443d407d94ae00be724802f083a09ac20d89bf001e26ac0448e3325f2022c7ec861300fa4c5a045c4190112106c01789bf25f202f409f8805083a09ac04d893b07c60e3c1ec851d184e11e43bf87eb18750226017826b083610740758013007b376c1e1402f8562004c3fc841b005e39240bb8eff0832020c04481891cde3bc48618fd107620ebc2f5902f003e4be407283ff0a3a03f4613880f0c3a1a8c2ea87ed0fde1cb4577808b007a04dc2b18fbb011a075c1138206811b20cc6f488348117004c28081370079022620d8e491dfe020c0bb802f100a16d4484881101124be414482f71fde0bd40df890517660eec87885eb205e184c29081c7260902267248eff121216d413c8419005e106c40282b1011220441998c3b201a1fac06c85e28113392477f8909005e19dc09f83ff0836020c0bb8005002603e41d48fb70a16376c7ec851d1d2e4c5c00b8410810705dc4f383b280c74a2c006866308e6134441c402f883a00bc142916f1dfe0092017c41b100a008c408841d0562004c7248419005e3bfc13c8e6b051e26e42f5902f0376376c00d80e50d361fb43f58a930d821dfc01383b31cde02341c783b1075e1474199847309222f8c041867d0b7a233404f8369063644741c24027902216d42e483c1077619f4340865f0a3a2f8a009c0130836009a01bc67700c5009e00980271c9100a64468de9116d009e0148811029e03f40578013016a009c4de8419020a0bec0448177034e00dc3864089902203f4057873b01fa24dc3f68a9322021fbc5779237101e02046f487fe8103232c46488af0a56475a025c5870cc9009e02580130052204405a814f004603f40578805004e0c2439d84190116203c07e89750112020461b408b802600a440880270612012c07e858d1c9a065c169808f01164702040d11b01fa06c433280890cd62e3410e846120dd009e02580130052204405a814f004603f40578805007a1cec0d884c5004d00f6981899b0c0e04d2013c04b005220440a7802301fa031c3f580811436266c98180271102221c41984db1109009e0258029102203f40638081004e00f2040c7ef15de1fac3d78013016a008c34980810b9e0c02013c29504ce009c11040c7987624da01ec04b00522044011803d1dfe266c981403d805220440a7802301fa24dc3f587ef0fe61ebc57786cd010209e414a803d04ee0ac44c682311936203a01ec013083200f2040d077002602d40a780fd0d262d640b1404b805220440a780fd015e20140098137028a04944de8419009601b403f8c3b02021fac3f785b512121dfc5778b6f1dfe085c108809b08f20e3c2d985eb101617a48db855680ff01b440880fd0e7624dc8be907f101e18043f7843115de3d52036c81101fa156c2ab857911a1012e01480af0026204420c84eb024a04840a280b5000a03f47f4804b05f63fac25b83670d0e176c2888417075a0fb2014c02904861af42b982c9002639240928b8504ee414c14480008097004c03e8e4902ee0402014c029009619e4402807f00da031c49693050d721244631914501f602044e984630a0a1e2c3c4878708861b043808e1115e2431402289a91ee901b603f804b0052004c0fd825101a603a420c806c81b31b043bf80d880db1bc433c8805066601b43f687eb15261b043bf80d9010629d418d80c5047e326206cc49116fe0276006847280db0ccc3788679100a1a6434e8a7507560ac4248867b01b21f7c3f1804508861e3c04e823f193201d4036846108da207a04ec699013a3e1a06cc3330de207ec4ec8fe1018a1f7c3ec87e30e421c043c7869901b229d2069c6790026034c4ae807f01a63f84009804b100a16d406287d90e021064009833318763922069c013047e034c2e18e6b0ecd034e009802f1fa21bf404589d880ff00a433c801300fe01f44ae8e4901ea04b461a407f8cf2012c0148805002601fc1bb923701a6045446d88d90c92225208ac805246e034c26284910cf21ae463189370fe21e3c08a897911bd045620c8805246e034c26289370fda2a4c53787ef15de4404473814a81a7233443f88cb119216e41e28419115d01fe02580290026034c03f880681a7163c0a68bce80ff004c20c858f142200a440284c5092201fc3fe8afd01a501fe2c78eb9108205bc4b7851480530454014406d9c221a7a014c0130052090c323857280532014025807f00da3f8406287e30f1e1f643ef87210052)) (q (ReplayFast.packedGroup 6 0x1dc40880fd004601a440785db077a07a4346402f8832004c9d7805d1022021c400401f86e2353c029804c801f00bc007801f00d3417c20c802d0002001400987f901fa4494407805d0fce000407e880f000a1cec056880500261fe402a880a80bb03f404240558af200b40de8027091e01540468de903ae36f444b4055805a1c0c3de402f883202b4016852d003e03f401189b7171e203c47485490a863bbc091856f0b26054c0058279128a088c017800500261fe413d8cae805f203c002873b005a000400987f9038a202c09e892b02aa196c382829914163512013c8a509ce21e43e0888a803f01dc40840018002007c2da802f004e161c00980170baa0cbc20c82ab08f614cc0a4402f803e16d4000800500261fe43788811015e03f401f8b8f0e7636cc40281b1098a1a643f68b0b00aa203a00fc0890b0e009c00b80010026392420c8e9f028625f419b866d0ce6007c7f782fd1d15007e0448587004e000400b84191d3e25f4336833700260ed400f802f00ba154448386b8805f009c20c80270112161c000801316120b0c177832f100a03f440880170016017423d8533026e0ed40a489590556250431a89b306c6006c07c8069005e1ab405b80c104e500be19980130ff2024c01780c48113022400f880481130224584801300020224047858b0b41023e0028001011203f48788811011e19ec3ec870108de162c02e80130ff21a5c6d0809110fe20cc26281c703ae167a048cec7100d023e04480fd1022017413f4089800a023c01f80890e76017400080130ff2309c34c87ed0fde2c2c577807d01ba163434b880f1d4e015624c805480fb25d449a807d14ce2472047c0270836022402e88110666000487880050e76004c40281130d32071c5ff8be30fda20f4294837a80fb211404788de80bb007c40280130ff2001401389650e7602bc000805d002e06744da8223125e203c0ef87ed0e4201f40eb866303c901f639e810e80bb007c002802712ca1cec057800100261fe420c805d0ade163449a807d000a00040578965003e201439d8d4f101e1ff405584fa811f0fcc46a407d900a01f440984e1107101f67f0880503ae0fc434c8e350ec2335445a88b71a62136a02ec01f100a004c00289650e7602bc00089c503be13ec40787ed01562c2c41980559752221200fc41b004d000601380050046204400f80010471007e2da86f10b0e1e42000c46f00261fe402a802713222b642ec802312ca001439d881100ba43343f587ef0fe61dfc57786cd003e023c24680010ffa0adc03e880e80030014011802700aa2b644b28013219a1fcc36687eb0d821fb422188111322026c0008419012209e443d881910ee19f4232863e8137009c02a8965000a10742c381810832055a048c0130ff2015415b802713222b642ec802312ca204400082790cfa0bac0e2925e811f02747bd4001802601540138ad9083212d40cc827101da3a047258001001e0cea00fc0050046009c02a8ad912ca004c02e90cd0fd61b04237899110220d343ac858d0c5619f413c87fd011e12d4079818117be007c1da8dac811f01544b2880f00462044002802700aa2b644b280130ff2017486689910bb21d641a6862b056e044c24687f30d9a1fbc577873b00fb071431682f107de03dc28e405d88de01540138ad912ca004c4c8800509a201f43f78aef011e0d343ac8cf90ec2017445a8ecd116d023e02a8ad912ca001439d808910f622dc1f48a8081131064013407d802601540138ad912ca001439d841903bd01560118811004e001402a8c1b049228e41bc873b0306201403e808311961d8c04486990832309a044c8110fd64b1406a88c68107131406c8c6a80fb16d437885870f0101560118811002600143fc809f0e761ae462b807d00aa060c402407d9196233443f87630329015601188110026027c00284c5219a03543f586f101b100f61998c03115d00de281850507ee0152017c7df0e5a004c0d187f919b602240eb8536804f2004001881101fa02bc0568005004e1aa414584cf061d009e00987f91002000c408802301fa02bc0568805000a009c419888510fe221c01281d7098a2b9c86688810fe202143c79170804f2004001881101fa004c3fc80050e76008c0568805056e1a6c3f687ef15de203c01384c509320234018898c804f2004001881101fa008c057880f161600140098ba1010a034405f401d98ae163435986970f51001600280af0006009c4004005804e06d400e800511d1009643c848f10fd0076017802500261fe424c801d171e1ff2017c0230fed009601380ad184d0076009802701fa008c00e81e1091a001448488fb11d2171c2e780c3017a0094056811d25de09d42d385a9015a004c01792f9007a01f42ff803680fb3d641b4402f984e13ac158880f0ff2006c07c9059049a41b44fa869d0fda1fc43b4872d0f1e0e84081850306620fbc0e98afb07d900961da904704e500763548909002600742d384f8803b001448488fb11d21aa42e3802301fa009c0568013004a007407c803d06f9009634288fb0b8e24240028027005e05d400f80a300fa09c4012871e80fb1aa401180fd015a004c474803d900a309c01b87f90bfe0d0c1aa8c87012200ac5d382b70eee21e43ad8aea806f10143fc402f804e02b47db83270b65001601380ad0026) (ReplayFast.packedGroup 6 0x1fe400f81d7001e000400288af1192232c295900b187e22443298822809b01344088005001e00040238333126e007c3f687210cc6004c68887f8809b008c02380130ff2007c0eb8001001e001407e803f03961aa497b873b100a123461382b1101e1a8c3f687eb0e5a2a4c3bf89930c2e11cc0068c3f18a9011e026841b000202bc00f8059138a15bc00980050ff2017402390770de2184446840478002003c02e8d25015e007c02c89c5008e1ad400280130ff2163c62c873b00a9017600080af003e01644e2856f0cc6004c3fc81d7001e001402e90770f8a1b5c3f687a700c6402c6498aec80c719e4269893680bb201400080af003e01644e2856f008e1ad433180130ff2075c0ee800f000a163c62c873b0b5e2684268852b1169013602380af0006000400f80130ff2075c0078005114a15647e289d0808f007c05780011a9e016200fc0470002004c00f80af0cf2000c026883310f201740c584c3049619cc2ca892c80bb011c0268819003e02bc001887910660004441800f10f6004c00287f9027a017440284d10a1e45f443b8575069a220202ec01f015e000c023804d083621e2026c01f015e000c0078001000a004c3fc8ad91072210c4208837138a15bc09e8af9005f134411c401f803e0004009800f0ff2008c3598b071082402c61f85ca8047011c3fe401f808e1ff4002873b001e004c3fc801f007e008c4028839107a38d489287ed1026110c742401f809a2044002800f00020ccc49b87eb0d8200bc124801f0ce500be0018005015a229c017889e803f004c000800f10220ccc002856f20ce1cec49b87ed152649f488582490fde2bbc22187f90d06002402e8bcf0de2007c2ef83290c522014058846316d6306202ec0050e76003c00080130ff2425402ac4f3246e1112026c8110006003c00080051eea20dc1bb90aa808f0b840008013001e1fe402380ad009a000c40880af01fa008c202404d9002011e02682e1001e00040028013222a011c07e881100ba0014026852d0de2197c02a800114b60b8400987f90ebe27244e1405d808e03f44088055009a14b4170800f0002001400987f900b21ac47e2857512060adc88a83472116210c39b8078808f001439d80550002013452d852d00261fe42ad805d0b22008c0238db280bb001439d880f00aa013400985070ff1015602680050002236402a88db00261fe415b8ecc80ab003c00088b3009a14b4170800500261fe407e881100aa01643588841141e0adc39b92df104e119402487c704710156002800111b2013407e88110b7614b408480130ff22324764823880a7164c093404d801e000402680af00261fe415b881101fa43143f6872d05c2014c0278a5280a7008c07e800100260592026c0130ff20adc170805d0fda1c843968a93009a00640298f1f000a1bc42da80130ff20adc0078001108220e47c887830456418448d4053809a006400286f10002062c07882e100261fe415b805d0fda013400c80050de2062c5498001001e015439d923700ee020493e833300c6118402940558026001402686f105c21fe400c818b001e0dc4031841b05c2004c3fc82b700ba1fb45498001009a006400286f106e24a040c5800f100a01540bd88b280ab2a4c0008371002600149408443001e15ec6a1937100a9018e2fe8890809b000c400800505c2004c3fc82b700ba01340008ac705c2004c3fc82b700ba1fac00286c111e601a4026877f0fda2a4c000800f00d6106c1b8880500ee4264031848d05f501de20d8a930e5a004c3fc82b7001e00040c5834d0a6a13ca035c2e100261fe415b805d0fd61b044798069009a1fb4549805515261cb400987f9056e000429a884080ab0b840008013001e00143fc818b01e249f404083a7092e0154556882680d3000c0078001000a1cec983908d06e20ccc53a80d9047101760008013001e00148ef869b23e242341b88332809b19e400987f9056e000400780050fda1fac39686c111e6013432b8659001a01a402e806b045a2fdc9a288b326e20dd2034cf87067e210a02ec02d00261fe415b8001000a01541ba81c9211a17e406d882680ab234c0c58828809b000c40087eb0d8219f433d8279091a23cc170804d0fed014e2218570809b15bc336800f0002363402682fb246e3924758803b08ed01360078001000a004c3fc88b123f220943588624801f106400780fd0369003e02680050e76003c00080130ff2014c408806d0046015402e8883079e20ca02ec055001e001439d80531022008c000806d00261fe4407805d11b2410c420405d8a0e0f3c6d94055801e2022029c005001e1bc4026800120ee004c3fc91f90ab603fa026c00f000a013433c803f05161aa40578419061d013600780011022000c20c91a6803f001439d88110de200040419304801f007c007834f0006204401186a918b20322017c8a9114200b44c2401f883202b4402802d0002001400987f9003e00bc057800306e2229c45284e711524c1c91b8097154100be00f800f083202b40008005002600bc07e8811014a1e6c45388a5111649d42bd8af8805f02b4402802d0002001400987f90e7648dc01780230fee25dc0eb804d1b76237a026c02d00aa09ea017c71d102238c4001810b1149007e5e7800f0832004c12780230369003e0078b53005d003e20c801f001e))) (q (q (ReplayFast.packedGroup 6 0xc02b40118496002c0028001009e004484a8c2700b2097401a8adf11f6377c78592eb0335016600280010ff6204402c8e31000600b402bcf5b10f1004602780010ff60014125800b00222044001833317ea1fac3608057212e130c016804110f238c44eb4057800a022a008c001041a1fe4005804f0ff6001403580fd0326097440790c500821fb44028c270ed2039c0088dd10519013e00087fb000a092c005806b0e6e0dfc03186b90ff20834407825d03b6010440284c517ea1fac39c877f006a23ec008848f08e60e3c03b85b080233b9c452400b80d6000400880fd0016013c2f5873b0102015c2c3824b081a10841068805098a2fd43f58739010a3ee401ac0350941021600087fb0ff2076c03bc15f1dea296412f40578022002c02785eb01fa1cec68e8b710832015c210880500d64abc01684c500ed02062f580fd0e763474000843d06be159c1b0842106820b12027c00b002203f40028001009e161c3ae830d073600fc33a806b100a1314957800500021fec34c87f10f1e019c247810d006e2f92033c0691151013e00880fd009e203a02bc0670021013e005806b00021fec027802d00ae11f420687f911ee1fb43b48421100a01a403dc48f086d01a643c832d1115015e00586b7009e01ac95780010ff6108440284c50906123c01b87870e02291c40c88771dee2202027c4190017002c4014011801601ac00280010ff620440018011009e223444e887b066601c4034827d103e22dc23682150f261b3464b404f809e001489680570b0e013c40880050d721cdc21080010ff601ac002880500561244262865f01bd015e027805680f3176420c80759022000c00280010ff646cc12c4057800a24ca027c81110ca027a008c00518ae01a435c400b80f2002c2c3804e801703f4407807500160044402806b00021fec02b881d0be221e202bc07b002220142208075000a002c836802d00d6123c2c684c7088200144fe80cb00ae2e0c224404f809e19ca03dc44100ea0014005906d00222014016806b098e01de241848f18fa00da005c075000a110423e8c8700222014000800b041a098a00dc5090a0a123c93c400b80ea0014220847d190e092c07e80010022201456f800b00361cec642804512d627640a3913105b5006e23e824b000227b4544803523aa23ec193817927520a84534401180ea01ac2638441000206ac027807708fa006c03d803f0022002c8988b3280f7203c016800500021fec40886b90006133c43c88a30b7a3d7200dc0750356203c00087fb000a00b403584c716ba1fac360801b10221ae4001840f099e0aa200dc06b098e00043fd800516ba1fb42218075088201dc23e8c870356013c01f87570166109c225833d008a002c48b8095003600d420a88fb1f3d01de027806b098e00043fd831500ee2d7203cc0750356013c00290b480ef1fb43968769088201d4002906d00021fec18393ce809f01ac00087fb044608fc3fc804f082501d620d80750ff22014000807100d61fec38387ed08863a143fa4075800201c4220838a80e31e344c8406980d2346a006c5291cf200343ea406b800a201a034c0fd102208fc04f4063800a03f464c803280bb2a240b88dfe801f003c68b40599d7200140008099007212f400592631f860e5202ac033101e1ff400580051632011c3fa404d8be60cb2023c0010ff60ad48004033901603f440884190006001400087fb005a21e445080411746275c3ef86e90e5a2ce43fc805f103a1c7403d402f9cfe1ff2015c881118e20946fc9068803f00049cf4005815e000c40080010ff600144b286b10cda19c4111801f04b6092c106841900461cb43f68b5d097e01c440284d11005008e00087fb0ff2076c71e401f80021fec057800512ca016441982b510821ac4507883506e219e487893370ce2088c20d8419100a20e41a38291005611945e94005815e00043fd8fcb0fee1b7c3fe8005101e062c00087fb015e09f415a81c50836201470587f30d9a0bac11b87f4801f17cc8ff40058ffa203c00f800512ea106400087fb015e19e415a827d009a106c402800f10e208fc3c6876b151200cc3ba81370046382c38787ec804702e4458400f8836201400087fb015e007c407804d04fa0ad400284190cf21fe406781db1f96382c00787ed0616078c0548046803f203c3fe800500021fec057827d056a088c3398597083219e411582370ff221c43c688250152207c2de802f2019001605786790002001400f8023044628e4496822b046e1fe419484bd047a00e47e1818f022e10fa011c0af0cf200140118a39125a00043fd880f009b09f415a80b9038a23441758ed123fd008e00f800500021fec057823f04961fe4106880f0832008c067827d1032109439687ed079208e2011c001003e08fc10687f9049600143fd80af0832033c023865f00462202023c0231032220421285bd0fb61caa011c0b91dfa20940fb8746803f0014057867900270004438400f906620fc15a80b8800b02bc1a6801700b203340b2400180261fe40028001001e011c0118333009a007c459900b027a0544300401f8002202c02a8023009a1acc002900b187e007c414881b0a5615ec364401f8046013480580130ff204f400f822700aa075c000800500921b0c105872d0fda01d453640558046013435980470026) (ReplayFast.packedGroup 6 0x3c9409b849c804f000401380290016003c59687f900220014115802b07a6059454d80170b0e41d2015c0270836201400787f900d6131424c40298016001400087fb0832404a007c00b000a00043fd800f085a404a007c0290832003a014c011001600041dc400f801e009e016802580160014010c0011e4d003e010800f0ffa0044407800b000a00043fd8ced056a43143f986cd004a3cac63c914a804b00043fd800b00d6261c011c4c7004d003e3fe800b0fee01ac00784c70042004403580010ff6461463d8582801f0084008800b00021fec459883910f6003c45b40218046012c00087fb000a152c008800b00d6008475c880f004a131c6768209004f34a43fb4025907221ec45891ef1a2d0086000800b002221c433c806b00421fea011c011001601ac00280010ff62ec462b80170d7219e4010c0211072207c43d82831161008600087fb000a0044005806b098e33b41df8457031a34a434e8f471025006e00d8021103d006e2308024802303f440880010ff6002c00289d519d9002e035800500021fec005801b0496004407e9097102200a4001802d008238c4452888b10f2275c40287df0886350c019889c8023006c011801104d200e2008c01b0016008c1258bcf002241dc407806b000a00043fd802d008220140138003098a039c3fc837f00fe24dc09b87ed12d6066c221804505622cd416f402780160104402801b0496008c5e780110e76203c03580010ff621e44518a13098a2522011c0110e76203c005806b00021fec0148041100a008c24780688047006c3ae87ff001615bc0148041100a004439d801b101e01ac00280230056017c3fc81f9004d00ae014800b00820014407803500d605ac4024029803600140b6402188da223200dc02110220014005801b005200cc1998011000201348e587ed0fd61fcc54986cd23fa28442b7858f258a4242014c0210022001400087fb0e761ae4011867113be088c15f87f8804b118c40d402180021fec01087f903b61764008803f001603f439d8005041a090409e86028043002c405806b002200fc40284c50036002c07e873b00021fec3fe91850fda1fbc3f9844315de1b3402a80291a86203c023881a8037006c010823f179d008600d800b03ba01ac01280fd01e2010c01040258012006c01280e30061009600280a08047002c405401b8016202c005806b0002008c402801b085a000c016881101fa009411f8673098a041c0b940258046201400d842d005a00443fc800b20ee00043fd81db0cba1ccc3be87950006204407e806d26924a44695928e80470044005800500e600fc64c823f009d006e237801b004628442b7859500221cec11f800b20ee01ac00084c502e61fb45498555026e25ac0cd80ef0832019402e4023847e004403588a710f22074451803b01fa1cec45485b716c21d24023401b800208342ec80010ff61fe40ed846f0022002c48d872f0f4e00bc83b867901fa1cec0368aa08023002c03580010ff6004401580410036008407e80250046229443c881d115246cc8ab932680470094005802b0082008c008801b0042015c3fc80010ff600b4035803708d2209c41293ab0a4e312201bc00b00560104402801b005a01ac2478001041a13140ae40258022006c2ec4023804a0044015800b0082006c010800516e2309c0114025801600ac0208805004a01ac2478011255e006c00087fb0ff2076c01b888318fe220201bc00500160044015804100021fec402801b0ff2076c02c8037004901664028111104d00de3fc80010ff601ac0028166804b00ac4004021902201d4001926a803700043fd800b00560104402802d002201ac0028021255e006c07e88111c62000c43c881d04fa03ec2628ab680370084005802b00220104402806b000a00043fd8037098a4abc2478025103a22a415a80fb003625a434e403780d6010440284c5000a4abc00087fb005a01640b987ed0fe21da43c7803712a1016643c88a924f21d52010c23f001600ac02080110076008402b804115be0f8202bc0010b2627ca010c0110056002c11f8001179e04a4030815b004100ee016800500021fec4088e31000621e413e89d70fca1b343398595060500ae008800b000200ac004841900a6015c11f8a1100ba16541fe8121024a05040fa8a690076241421489d91d2e019202bc00b0022013e20c804d800a0ccc011402f8002083400287fb0ff2076c2ec806b100a1314149825717e900ae20c80010ff600ac07e8011001601ac002802f0ff2176410680230bfa09845f5804d20c500be07e8675047e4962015c02f0056002c00283330022277c011402f805600444ef841b00f100ae00580050d7200cc00286b9001600043fd801100d64254402802f102201ac4028491001600043fd800506660a4c02787eb0d82015c339858f0056197c4eb92ff08c621ea02bc7f30d9a1fc43c787ed0886124434f8d431036341443b4023800208342ec8022809f00040058005044608fc019820d0666008e9788022807300e41258673000a026400083831b1607d47e1843e806b22946168f44802301ac00280010ff600449d7818b03de00b440284c5006a0044005818b275e01ac00087fb01fa203c02788a50be6019a027c00100d6002c00893af031607bc07e8805098a05cc3f68769005a01ea01ac8111c62)) (q (ReplayFast.packedGroup 6 0xaf434e87f10f1e20440098805000e1244244400f80321fe4005800500060034719800915b2005c00087fb057a1a743f8878f1022004c402801100e20074003836b115e22dc00d8584801b007c0078009000600040088071003a001c1b5800d0036002c39d8013100a005c4ba80211022164424882e880430024001800515b204644af401f801e0034005873b0026201400286a910221644041400f8012000c00880050492161c5208e48801b00240018001002201c400e800b000a2b643fd88cd104622bc465800d001e0a943fc400d800a00240018ad9119600744578001002201c4411800b119a1cec463800d00321fe2006c00708ca005c00087fb001a113c3b840198012000c000801100e200741c540138836000a008c0030472001c002800900062b6400988c90016236c1fb80010ff60064468857d003e2044719912500221cec46c87f90b6e2d5a00fc0130032234400e88b30016236c002800915b223240038491204a3a3200cc013003a22cc002800915b2232400384610016236c1fb836b003248dc408849119ce36da00ec4190005005e0018419000a002456c83328027000c36f800b000e004c00b4019800619d400440178a9600140048ad9001632942208017000e0ccc69d8698802f1fd42a5800b00060024003836b000a1a5c0c5859680271c5c4074011800a002456c81ac801700145838008800700140048801000604cc40840098002002405780130006002c1dc400980260022005c00b002200140ce801301fa204400180050022162c63b881d000e20dc11a80010ff6079c382802d114608ec2c081590e4604dc48f8d590802229a005c01301fa204400188370002002c3fd4015807a208a009c015002200043fd801301fa259487c4013901e005c1118005131e004a00bc015000e0dac4ba8419000a000400b80131c6644940be874f123a006c596812b0ff2106400a800706d625d448e801b0e7600043fd88391e32210c40983d300fa4d5c0064013802a004a00bc809002b106400880050b0e067434b80150d52204400b81870ff1005e1998011000e00043fd8bf30fda1fac396844303ce20e441e881308c20d4460c4015899e004684a80111002106400a8805000e00043fd80170ff20af400c881102d220e485188408033005c3fc8419100a0054262800706d6001407e8e33224a1cec2d784f2802f201400a84c50832001c00280010ff61d3c87788110922005c00c8c891a860e5c4224019902200048824017900a0054248800700021fec42088b311b6079c3c48db6802b004400a80170832228200bc0050d6a004420c8019187e005a00cc0010c420ee200bc01100021fec057883703b200b445483710bda189c11d4015900a001c0028019002a007400b88391082210c6a784d1138a14ac2b78190803b201400c8015000e001446488af119630fc1a3882308ca135c37380068033001400087fb0d521ad43598811107a232445788cd03ce1fac7a94015900a001c00280010ff6005400b88391a9e134434a881312aa1fe200bc0010ff602bc0f3872b03b2001461f86950ce21fe411182bd1c7900560088007000a00043fd88a1107a23244578e33187e2044411833303ce11943b98a4c8023000c057842d001300b401040078ffe0024016800500021fec0088593138a001c7818cec8023002400b801f000a00043fd801112da006487c4011803a007c01680010ff6165400886790029007e00283cd00dd007600282431c0a007468d805a803b00141218e050b1a007c00cc42b0009005e0048017003a20440048018803b0024016800500021fec3e58bed19d9005e3fc8017005a00140208805003a0044354912500a241b46138023004a0a342fa907712e61b8499b848d123237342428826804b010461380010ff61fe401680e6804700b400087fb113a20742f687d4803b005c020802d00021fec07e8fc51022309c00185ed01cd005e016800500021fec00b8b071f8a33b200bc005002e007401680010ff60044892813300a233b200bc00504861d3c0d78dcb0023204400191a6801300243ff8419002100560578cec8023001480580010022001480580170266005200bc005076e274a00ac00125ca00143fd8e33224a1d3c08d400b8cc60052004c00500021fec0058009112202bc34a86b51a9e2b643fc867110362cb441a82bd0446079c7474009800a000480580090023005c62b8a390d5209244384009800a402c2208011049a0024029800520160044121800104922cb43fc824d04461fec0118b43015d008e00087fb057a001446688c9260a0b7471988ca802300145e78671131e1ad4982400b800a002c12187ff20162f3c51c874f0836201440788110c1624c4041400f8b0e2842005c4c7000a00043fd87f90016449440882bd0d3a1fac36081e7001e130c41a400f800a30fc35986970ade449440884f500020e7c5a990b3048e106c13c88050272087a005c7f9000a00043fd87ff0016029c4c78223057a20143fc80010ff6076c16887f48017001480580090ff213d4220800b00a600043fd8329009208bc209400b800a00043fd80171472092487c40058052002c000801100d61fec0128005130e0634011880e800b00043fd8025001e00a410680050ff20044005806b004e20cc43d8707044e1fb4130872d0b0e) (ReplayFast.packedGroup 1 0x321fe40028003001200040088071003a005c56c80070ff60af434e87ed0886005400780190ff2002c0028003001a38cc00b80010ff6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h59 h60 h61 h63 h64 h84 h105 h108 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u20 := (R (R u2 Z3905 2) u84 84)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),(R u2 Z3917 2),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1334,Z2042,(R u63 Z2821 63)⟩,⟨⟨Z556,Z4095,Z556,Z556⟩,Z1494,(R u105 Z2309 105),(R (R Z3182 u61 61) u64 64)⟩,⟨(R (R Z763 u8 8) u14 14),Z1623,Z2453,Z3503⟩,⟨(R u70 Z1086 70),Z1837,(R u20 Z2663 20),Z3742⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4023,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2102 105) 121),Z2859⟩,⟨⟨Z607,Z4115,Z607,Z607⟩,Z1525,Z2363,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u65 Z821 65),(R u105 (R u65 Z1675 65) 105),Z2485,Z3566⟩,⟨(R u7 Z1127 7),Z1889,(R Z2721 u61 61),Z3784⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4057,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1407,Z2170,Z2896⟩,⟨⟨(R u70 Z673 70),Z4135,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u63 Z1550 63),Z2383,Z3324⟩,⟨Z935,(R Z1745 u66 66),Z2586,Z3610⟩,⟨(R u20 Z1168 20),(R u70 Z1951 70),Z2781,Z3830⟩⟩,⟨⟨⟨Z519,Z4077,Z519,Z519⟩,(R Z1451 u61 61),Z2228,(R u57 Z2952 57)⟩,⟨⟨(R u71 Z714 71),Z4160,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1587,Z2412,Z3425⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z1789,Z2630,Z3668⟩,⟨(R Z1291 u18 18),(R u71 Z1997 71),Z2801,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u2 Z3925 2),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R Z1345 u59 59),Z2049,Z2833⟩,⟨⟨Z564,Z4100,Z564,Z564⟩,Z1510,(R u105 Z2320 105),Z3200⟩,⟨Z771,Z1629,(R Z2460 u64 64),Z3512⟩,⟨(R u70 Z1095 70),(R Z1849 u108 108),Z2676,Z3759⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4027,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1378,(R u121 (R u105 Z2109 105) 121),(R Z2880 u64 64)⟩,⟨⟨Z616,Z4119,Z616,Z616⟩,Z1530,Z2368,(R u124 Z3303 124)⟩,⟨Z876,Z1720,(R u57 Z2493 57),Z3572⟩,⟨(R u71 Z1139 71),(R Z1900 u69 69),Z2736,Z3791⟩⟩,⟨⟨⟨Z484,Z4063,Z484,Z484⟩,(R u124 Z1414 124),(R (R Z2191 u41 41) u59 59),Z2904⟩,⟨⟨(R u70 Z679 70),Z4141,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1561,Z2389,Z3335⟩,⟨(R (R Z945 u67 67) u84 84),Z1763,(R (R Z2592 u113 113) u122 122),Z3617⟩,⟨Z1191,(R u7 Z1965 7),Z2785,Z3837⟩⟩,⟨⟨⟨(R Z526 u67 67),Z4081,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1462,Z2236,(R u57 Z2956 57)⟩,⟨(R u71 Z723 71),Z1601,Z2421,Z3434⟩,⟨Z1034,(R Z1798 u67 67),(R (R Z2644 u113 113) u123 123),Z3710⟩,⟨(R (R Z1295 u10 10) u18 18),(R u71 Z2003 71),Z2805,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R u2 Z3935 2),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1353,(R Z2060 u72 72),Z2839⟩,⟨⟨Z574,Z4105,Z574,Z574⟩,Z1514,Z2332,(R (R Z3207 u122 122) u125 125)⟩,⟨Z778,Z1634,Z2470,Z3519⟩,⟨(R u70 Z1102 70),Z1866,Z2685,Z3763⟩⟩,⟨⟨⟨Z453,Z4049,Z453,Z453⟩,(R u20 Z1386 20),(R (R (R Z2139 u10 10) u34 34) u41 41),(R Z2885 u64 64)⟩,⟨⟨(R Z627 u69 69),Z4125,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,Z2374,(R u124 Z3307 124)⟩,⟨(R (R Z892 u66 66) u84 84),Z1730,(R Z2563 u18 18),Z3578⟩,⟨(R u71 Z1148 71),(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125),Z3805⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z4067,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1428,(R (R Z2196 u41 41) u59 59),Z2909⟩,⟨⟨(R u7 Z691 7),Z4147,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1566,(R u63 Z2394 63),Z3382⟩,⟨(R u20 Z958 20),Z1773,Z2613,Z3647⟩,⟨(R (R Z1210 u72 72) u84 84),(R u7 Z1974 7),Z2790,Z3854⟩⟩,⟨⟨⟨Z537,Z4085,Z537,Z537⟩,(R (R Z1477 u89 89) u125 125),Z2278,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨(R u71 Z730 71),(R Z1612 u64 64),(R Z2433 u127 127),Z3441⟩,⟨Z1041,(R (R Z1821 u4 4) u34 34),Z2648,Z3716⟩,⟨(R (R Z1317 u89 89) u122 122),Z2016,Z2809,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4019,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2093 105) 121),(R Z2854 u127 127)⟩,⟨⟨(R Z579 u108 108),Z4109,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1519,Z2357,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z787 u72 72),Z1638,Z2481,Z3545⟩,⟨(R u7 Z1116 7),Z1881,Z2700,Z3778⟩⟩,⟨⟨⟨Z463,Z4053,Z463,Z463⟩,(R Z1398 u60 60),(R u105 Z2148 105),Z2890⟩,⟨⟨(R u70 Z664 70),Z4130,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u63 Z1543 63),Z2379,(R Z3314 u127 127)⟩,⟨(R u20 Z903 20),(R Z1741 u66 66),(R (R Z2567 u18 18) u34 34),Z3591⟩,⟨(R u71 Z1155 71),(R u70 Z1946 70),Z2755,Z3826⟩⟩,⟨⟨⟨Z507,Z4071,Z507,Z507⟩,Z1436,(R (R Z2221 u108 108) u123 123),(R u57 Z2918 57)⟩,⟨⟨(R u7 Z700 7),Z4153,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1583 u127 127),(R u63 Z2401 63),Z3388⟩,⟨(R u20 (R (R Z975 u4 4) u18 18) 20),Z1778,(R Z2619 u59 59),Z3654⟩,⟨(R u57 Z1223 57),(R u71 Z1988 71),Z2794,Z3873⟩⟩,⟨⟨⟨(R Z552 u4 4),Z4091,(R Z552 u4 4),(R Z552 u4 4)⟩,Z1481,(R (R Z2302 u41 41) u61 61),Z3158⟩,⟨Z749,Z1618,Z2439,Z3469⟩,⟨(R Z1051 u69 69),Z1826,(R u20 Z2654 20),Z3722⟩,⟨(R Z1321 u122 122),(R (R Z2033 u8 8) u38 38),(R u63 Z2817 63),(R u2 Z3909 2)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R u2 Z3919 2),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1336,Z2043,(R u63 Z2823 63)⟩,⟨⟨Z558,Z4096,Z558,Z558⟩,(R (R Z1505 u14 14) u22 22),Z2311,(R Z3184 u64 64)⟩,⟨Z766,Z1624,(R Z2456 u64 64),Z3508⟩,⟨(R u70 Z1089 70),Z1841,(R u20 Z2666 20),Z3756⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4024,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1375,(R u121 (R u105 Z2104 105) 121),Z2862⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,Z1526,Z2365,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R Z2486 u108 108),Z3568⟩,⟨(R u7 Z1129 7),Z1890,(R Z2722 u61 61),Z3786⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4058,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u124 Z1408 124),Z2177,Z2897⟩,⟨⟨(R u70 Z674 70),Z4136,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u63 Z1552 63),Z2384,Z3328⟩,⟨Z937,Z1746,(R (R Z2588 u113 113) u122 122),Z3614⟩,⟨(R u20 Z1170 20),Z1952,Z2782,Z3831⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4078,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1454 u61 61),Z2230,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z717 71),Z4163,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1589,Z2413,Z3427⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),(R Z1794 u67 67),Z2639,Z3689⟩,⟨(R Z1292 u10 10),(R u71 Z1999 71),Z2802,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u2 Z3927 2),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R Z1346 u59 59),Z2051,Z2835⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,Z1511,(R Z2326 u125 125),Z3204⟩,⟨Z772,Z1630,(R Z2461 u64 64),Z3514⟩,⟨(R u70 Z1097 70),(R Z1850 u108 108),(R u124 Z2678 124),Z3760⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4028,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u20 Z1380 20),(R u105 Z2112 105),(R Z2881 u64 64)⟩,⟨⟨Z618,Z4121,Z618,Z618⟩,Z1531,Z2369,Z3304⟩,⟨Z878,Z1722,(R u57 Z2499 57),Z3574⟩,⟨(R u71 Z1142 71),(R Z1901 u69 69),(R (R Z2747 u113 113) u125 125),Z3792⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z4064,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R u124 Z1417 124),(R (R Z2193 u41 41) u59 59),Z2906⟩,⟨⟨Z682,Z4142,Z682,Z682⟩,Z1562,(R u63 Z2390 63),Z3337⟩,⟨(R (R Z947 u67 67) u84 84),(R (R Z1768 u3 3) u33 33),Z2594,Z3619⟩,⟨Z1193,(R u7 Z1967 7),Z2786,Z3839⟩⟩,⟨⟨⟨Z527,Z4082,Z527,Z527⟩,Z1468,Z2238,(R u124 Z3096 124)⟩,⟨(R u71 Z726 71),(R Z1609 u64 64),(R Z2429 u127 127),Z3436⟩,⟨Z1035,Z1799,(R Z2645 u123 123),Z3712⟩,⟨Z1306,(R u71 Z2004 71),Z2806,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4016,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1354,(R Z2061 u72 72),Z2844⟩,⟨⟨(R Z575 u108 108),Z4106,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1516,Z2335,(R (R Z3209 u122 122) u125 125)⟩,⟨Z781,Z1635,Z2471,Z3522⟩,⟨(R u70 Z1103 70),(R (R (R Z1874 u5 5) u33 33) u38 38),(R u124 Z2687 124),Z3764⟩⟩,⟨⟨⟨Z457,Z4050,Z457,Z457⟩,Z1387,(R (R Z2140 u10 10) u41 41),Z2886⟩,⟨⟨(R Z628 u69 69),Z4126,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1535,Z2376,(R u124 Z3308 124)⟩,⟨(R (R Z894 u66 66) u84 84),Z1731,(R (R Z2564 u18 18) u34 34),Z3579⟩,⟨(R u71 Z1150 71),(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125),Z3806⟩⟩,⟨⟨⟨Z501,Z4068,Z501,Z501⟩,Z1430,(R u105 Z2207 105),Z2910⟩,⟨⟨(R u7 Z694 7),Z4148,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1571,(R u63 Z2396 63),Z3384⟩,⟨(R u20 (R (R Z972 u4 4) u18 18) 20),Z1774,(R Z2615 u59 59),Z3651⟩,⟨(R (R Z1212 u72 72) u84 84),(R u7 Z1976 7),Z2791,Z3861⟩⟩,⟨⟨⟨(R (R Z548 u4 4) u10 10),Z4086,(R (R Z548 u4 4) u10 10),(R (R Z548 u4 4) u10 10)⟩,(R Z1478 u125 125),(R (R Z2297 u41 41) u61 61),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨(R u71 Z732 71),(R Z1613 u64 64),(R Z2434 u127 127),Z3443⟩,⟨Z1043,(R (R Z1823 u4 4) u34 34),Z2650,Z3718⟩,⟨(R (R Z1318 u89 89) u122 122),Z2017,(R u63 Z2811 63),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4020,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2096 105) 121),(R Z2856 u127 127)⟩,⟨⟨Z580,Z4111,Z580,Z580⟩,Z1520,Z2358,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z789 u72 72),Z1639,(R Z2482 u108 108),Z3548⟩,⟨(R u7 Z1118 7),Z1883,Z2701,Z3780⟩⟩,⟨⟨⟨Z466,Z4054,Z466,Z466⟩,Z1402,(R u105 Z2150 105),Z2891⟩,⟨⟨(R u70 Z667 70),Z4132,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u63 Z1544 63),Z2380,Z3318⟩,⟨(R u20 Z905 20),(R Z1742 u66 66),Z2579,Z3593⟩,⟨(R u71 Z1156 71),(R u70 Z1947 70),Z2758,Z3827⟩⟩,⟨⟨⟨Z510,Z4072,Z510,Z510⟩,Z1442,Z2224,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z703 7),Z4154,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1584 u127 127),Z2404,Z3390⟩,⟨(R u20 (R Z976 u4 4) 20),Z1780,(R Z2620 u59 59),Z3656⟩,⟨(R u57 Z1229 57),(R u71 Z1991 71),Z2796,Z3874⟩⟩,⟨⟨⟨(R (R Z553 u4 4) u10 10),Z4092,(R (R Z553 u4 4) u10 10),(R (R Z553 u4 4) u10 10)⟩,Z1482,(R u105 Z2303 105),(R (R Z3179 u61 61) u64 64)⟩,⟨Z758,Z1619,Z2442,Z3472⟩,⟨(R Z1053 u69 69),Z1828,(R u20 Z2657 20),Z3724⟩,⟨Z1322,(R (R Z2035 u8 8) u38 38),Z2818,(R u2 Z3911 2)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R u2 Z3921 2),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1339,Z2045,(R u63 Z2824 63)⟩,⟨⟨Z559,Z4097,Z559,Z559⟩,Z1508,(R u105 Z2313 105),Z3198⟩,⟨Z768,Z1625,(R Z2458 u64 64),Z3509⟩,⟨(R u70 Z1091 70),(R Z1846 u108 108),Z2674,Z3757⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4025,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1376,(R u121 (R u105 Z2106 105) 121),Z2863⟩,⟨⟨Z610,Z4117,Z610,Z610⟩,Z1528,Z2366,(R u124 Z3301 124)⟩,⟨(R u65 Z830 65),(R u105 (R u65 Z1681 65) 105),(R Z2487 u108 108),Z3569⟩,⟨(R u7 Z1130 7),Z1892,Z2729,Z3787⟩⟩,⟨⟨⟨Z474,Z4059,Z474,Z474⟩,(R u124 Z1411 124),Z2179,Z2901⟩,⟨⟨(R u70 Z676 70),Z4138,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u63 Z1553 63),(R u63 Z2385 63),Z3331⟩,⟨Z939,Z1751,(R (R Z2589 u113 113) u122 122),Z3615⟩,⟨(R u20 Z1181 20),Z1958,Z2783,Z3833⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4079,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1456,Z2232,(R u57 Z2954 57)⟩,⟨(R u71 Z720 71),Z1590,Z2415,Z3432⟩,⟨Z1031,(R Z1795 u67 67),(R (R Z2641 u113 113) u123 123),Z3707⟩,⟨(R (R Z1293 u10 10) u18 18),(R u71 Z2000 71),Z2803,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R u2 Z3929 2),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1347 u59 59),Z2054,Z2836⟩,⟨⟨Z567,Z4103,Z567,Z567⟩,Z1512,Z2329,(R (R Z3205 u122 122) u125 125)⟩,⟨Z775,Z1632,Z2465,Z3515⟩,⟨(R u70 Z1099 70),(R Z1851 u108 108),(R u124 Z2681 124),Z3761⟩⟩,⟨⟨⟨Z450,Z4030,Z450,Z450⟩,Z1381,Z2117,(R Z2883 u64 64)⟩,⟨⟨Z622,Z4123,Z622,Z622⟩,Z1532,Z2371,Z3305⟩,⟨Z880,Z1725,Z2541,Z3575⟩,⟨(R u71 Z1144 71),(R Z1903 u69 69),(R (R Z2748 u113 113) u125 125),Z3801⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u9 9),Z4065,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,(R u124 Z1420 124),(R (R Z2194 u41 41) u59 59),Z2907⟩,⟨⟨Z686,Z4143,Z686,Z686⟩,Z1563,(R u63 Z2392 63),Z3339⟩,⟨(R (R Z948 u67 67) u84 84),(R (R Z1769 u3 3) u33 33),Z2601,Z3620⟩,⟨Z1198,(R u7 Z1968 7),Z2787,Z3840⟩⟩,⟨⟨⟨Z533,Z4083,Z533,Z533⟩,(R Z1475 u89 89),Z2241,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨(R u71 Z727 71),(R Z1610 u64 64),(R Z2431 u127 127),Z3437⟩,⟨Z1037,Z1804,(R (R Z2646 u113 113) u123 123),Z3713⟩,⟨Z1309,Z2005,Z2807,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4017,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1356,(R Z2062 u72 72),Z2845⟩,⟨⟨(R Z577 u108 108),Z4107,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1517,Z2341,(R Z3210 u122 122)⟩,⟨Z784,Z1636,Z2475,Z3524⟩,⟨Z1105,(R (R (R Z1875 u5 5) u33 33) u38 38),(R u124 Z2690 124),Z3775⟩⟩,⟨⟨⟨Z459,Z4051,Z459,Z459⟩,(R u20 Z1389 20),(R (R (R Z2141 u10 10) u34 34) u41 41),Z2887⟩,⟨⟨(R Z631 u69 69),Z4127,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u63 Z1538 63),Z2377,(R u124 Z3309 124)⟩,⟨(R (R Z897 u66 66) u84 84),Z1733,(R (R Z2565 u18 18) u34 34),Z3581⟩,⟨(R u71 Z1152 71),(R u70 Z1941 70),Z2753,Z3823⟩⟩,⟨⟨⟨Z503,Z4069,Z503,Z503⟩,Z1431,(R u105 Z2209 105),Z2911⟩,⟨⟨(R u7 Z695 7),Z4149,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1572,(R u63 Z2398 63),Z3385⟩,⟨(R u20 (R Z973 u18 18) 20),Z1775,(R Z2616 u59 59),Z3652⟩,⟨(R (R Z1215 u72 72) u84 84),(R u7 Z1977 7),Z2792,Z3866⟩⟩,⟨⟨⟨(R Z550 u10 10),Z4088,(R Z550 u10 10),(R Z550 u10 10)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2299 u41 41) u61 61),(R u124 (R (R Z3103 u108 108) u123 123) 124)⟩,⟨Z735,Z1616,Z2435,Z3445⟩,⟨Z1045,(R Z1824 u4 4),(R u20 Z2651 20),Z3719⟩,⟨(R (R Z1319 u89 89) u122 122),Z2019,(R u63 Z2814 63),(R u2 Z3903 2)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z4021,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2098 105) 121),(R Z2857 u127 127)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z4113,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,Z1522,Z2359,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z790 u72 72),(R u65 Z1670 65),(R Z2483 u108 108),Z3563⟩,⟨(R u7 Z1120 7),Z1884,Z2703,Z3782⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4055,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1404,(R u105 Z2152 105),Z2892⟩,⟨⟨(R u70 Z668 70),Z4133,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u63 Z1547 63),Z2381,Z3320⟩,⟨(R u20 Z907 20),(R Z1743 u66 66),Z2580,Z3596⟩,⟨Z1158,(R u70 Z1949 70),Z2764,Z3828⟩⟩,⟨⟨⟨Z512,Z4073,Z512,Z512⟩,Z1445,Z2225,(R (R (R u57 (R Z2929 u41 41) 57) u59 59) u61 61)⟩,⟨⟨(R u7 Z704 7),Z4156,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1585 u127 127),Z2409,Z3422⟩,⟨(R u20 (R (R Z977 u4 4) u18 18) 20),Z1784,Z2626,Z3658⟩,⟨Z1269,(R u71 Z1993 71),Z2797,Z3875⟩⟩,⟨⟨⟨Z554,Z4093,Z554,Z554⟩,Z1485,Z2306,(R (R Z3180 u61 61) u64 64)⟩,⟨(R (R Z760 u8 8) u14 14),Z1620,Z2448,Z3500⟩,⟨(R Z1054 u69 69),Z1829,Z2659,Z3733⟩,⟨Z1328,Z2038,Z2819,(R u2 Z3913 2)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u2 Z3923 2),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1344 u59 59),Z2048,Z2829⟩,⟨⟨Z561,Z4098,Z561,Z561⟩,Z1509,(R u105 Z2315 105),Z3199⟩,⟨Z769,Z1626,(R Z2459 u64 64),Z3510⟩,⟨(R u70 Z1093 70),(R Z1847 u108 108),(R u124 Z2675 124),Z3758⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4026,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u20 Z1377 20),(R u121 (R u105 Z2107 105) 121),Z2866⟩,⟨⟨Z612,Z4118,Z612,Z612⟩,Z1529,Z2367,(R u124 Z3302 124)⟩,⟨(R (R Z840 u89 89) u113 113),(R u105 (R u65 Z1684 65) 105),(R u57 Z2490 57),Z3570⟩,⟨Z1132,Z1895,Z2730,Z3789⟩⟩,⟨⟨⟨Z481,Z4061,Z481,Z481⟩,Z1413,Z2188,Z2902⟩,⟨⟨(R u70 Z677 70),Z4140,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1555,(R u63 Z2388 63),Z3333⟩,⟨Z942,Z1754,(R (R Z2591 u113 113) u122 122),Z3616⟩,⟨(R (R Z1187 u8 8) u22 22),(R u7 Z1962 7),Z2784,Z3835⟩⟩,⟨⟨⟨(R Z524 u67 67),Z4080,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1457,Z2234,(R u57 Z2955 57)⟩,⟨(R u71 Z721 71),Z1595,Z2419,Z3433⟩,⟨Z1032,(R Z1796 u67 67),(R (R Z2642 u113 113) u123 123),Z3708⟩,⟨(R (R Z1294 u10 10) u18 18),(R u71 Z2002 71),Z2804,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R u2 Z3931 2),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1348 u59 59),(R Z2059 u72 72),Z2838⟩,⟨⟨Z570,Z4104,Z570,Z570⟩,Z1513,Z2330,(R (R Z3206 u122 122) u125 125)⟩,⟨Z777,Z1633,Z2469,Z3517⟩,⟨(R u70 Z1100 70),Z1852,(R u124 Z2684 124),Z3762⟩⟩,⟨⟨⟨Z451,Z4048,Z451,Z451⟩,(R u20 Z1383 20),(R (R Z2138 u34 34) u41 41),(R Z2884 u64 64)⟩,⟨⟨Z625,Z4124,Z625,Z625⟩,Z1533,Z2372,Z3306⟩,⟨Z889,Z1727,(R Z2562 u34 34),Z3577⟩,⟨(R u71 Z1146 71),(R u70 Z1935 70),(R Z2750 u125 125),Z3803⟩⟩,⟨⟨⟨(R (R Z498 u3 3) u9 9),Z4066,(R (R Z498 u3 3) u9 9),(R (R Z498 u3 3) u9 9)⟩,(R Z1422 u84 84),(R Z2195 u59 59),Z2908⟩,⟨⟨(R u7 Z688 7),Z4145,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1565,Z2393,Z3341⟩,⟨(R (R Z949 u67 67) u84 84),(R (R Z1772 u3 3) u33 33),Z2610,Z3645⟩,⟨Z1204,(R u7 Z1971 7),Z2788,Z3841⟩⟩,⟨⟨⟨Z534,Z4084,Z534,Z534⟩,(R (R Z1476 u89 89) u125 125),Z2276,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R u71 Z729 71),(R Z1611 u64 64),(R Z2432 u127 127),Z3439⟩,⟨Z1039,(R Z1820 u34 34),Z2647,Z3715⟩,⟨Z1312,Z2011,(R u63 Z2808 63),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4018,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1365,(R Z2063 u72 72),(R Z2853 u127 127)⟩,⟨⟨(R Z578 u108 108),Z4108,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1518,(R (R Z2351 u14 14) u38 38),(R u63 Z3231 63)⟩,⟨(R Z786 u72 72),Z1637,Z2477,Z3540⟩,⟨Z1110,Z1880,(R Z2696 u84 84),Z3776⟩⟩,⟨⟨⟨Z460,Z4052,Z460,Z460⟩,(R u20 Z1392 20),(R (R (R Z2142 u10 10) u34 34) u41 41),Z2888⟩,⟨⟨(R u70 Z661 70),Z4128,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u63 Z1541 63),Z2378,Z3310⟩,⟨Z898,Z1736,(R (R Z2566 u18 18) u34 34),Z3589⟩,⟨(R u71 Z1153 71),(R u70 Z1944 70),Z2754,Z3824⟩⟩,⟨⟨⟨Z506,Z4070,Z506,Z506⟩,Z1433,(R u105 Z2211 105),(R u57 Z2916 57)⟩,⟨⟨(R u7 Z697 7),Z4151,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1582 u127 127),(R u63 Z2399 63),Z3386⟩,⟨(R u20 (R (R Z974 u4 4) u18 18) 20),Z1777,(R Z2618 u59 59),Z3653⟩,⟨(R u57 Z1220 57),(R u7 Z1978 7),Z2793,Z3868⟩⟩,⟨⟨⟨(R (R Z551 u4 4) u10 10),Z4090,(R (R Z551 u4 4) u10 10),(R (R Z551 u4 4) u10 10)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2301 u41 41) u61 61),(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨Z739,Z1617,Z2437,Z3446⟩,⟨Z1048,(R (R Z1825 u4 4) u34 34),Z2653,Z3721⟩,⟨(R (R Z1320 u89 89) u122 122),Z2028,(R u63 Z2815 63),(R u2 Z3907 2)⟩⟩⟩,⟨⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4022,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1373 u123 123),(R u121 (R u105 Z2100 105) 121),(R Z2858 u127 127)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z4114,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,Z1523,Z2361,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R Z791 u72 72),(R u65 Z1673 65),(R Z2484 u108 108),Z3564⟩,⟨(R u7 Z1122 7),Z1886,Z2712,Z3783⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4056,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u124 Z1405 124),(R (R Z2169 u108 108) u122 122),Z2893⟩,⟨⟨(R u70 Z670 70),Z4134,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u63 Z1549 63),Z2382,Z3322⟩,⟨(R (R Z924 u3 3) u17 17),(R Z1744 u66 66),Z2583,Z3598⟩,⟨Z1163,(R u70 Z1950 70),Z2780,Z3829⟩⟩,⟨⟨⟨Z516,Z4075,Z516,Z516⟩,(R Z1450 u61 61),Z2227,(R u57 Z2951 57)⟩,⟨⟨(R u7 Z706 7),Z4158,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1586 u127 127),Z2410,Z3424⟩,⟨Z1004,Z1786,Z2627,Z3663⟩,⟨(R (R Z1290 u10 10) u18 18),(R u71 Z1994 71),Z2800,Z3876⟩⟩,⟨⟨⟨Z555,Z4094,Z555,Z555⟩,Z1488,(R u105 Z2307 105),(R (R Z3181 u61 61) u64 64)⟩,⟨(R (R Z761 u8 8) u14 14),Z1621,Z2450,Z3501⟩,⟨(R Z1055 u69 69),Z1835,(R u20 Z2660 20),Z3735⟩,⟨Z1330,Z2039,(R u63 Z2820 63),(R u2 Z3915 2)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
