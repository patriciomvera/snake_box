import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1821197 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 3959857203) (lf 778271) (lf 3375473)) (node (lf 1253401) (lf 4094124077) (lf 129758144315562) (lf 119859250413626)) (node (lf 10805805208) (lf 1468220762757849154) (lf 1777849) (lf 10805805208)) (node (lf 128104447402121) (lf 1761427) (lf 3195179) (lf 128104447402121))) (node (node (lf 1695903) (lf 101167217803412) (lf 1585317652275527712) (lf 3359103)) (node (lf 50031738707987) (lf 4228309039) (lf 1957999) (lf 125358687682646)) (node (lf 29140078370853) (lf 129207314800843) (lf 1720439936224313406) (lf 29140078370853)) (node (lf 129205167038635) (lf 48934106488855) (lf 3473729) (lf 129205167038635))) (node (node (lf 46732801122323) (lf 3825655861) (lf 128108474179749) (lf 126454038577176)) (node (lf 6241361941) (lf 1441185969646010416) (lf 131407344877774) (lf 6241361941)) (node (lf 1026915284316102818) (lf 15906480325) (lf 3211529) (lf 1026915284316102818)) (node (lf 15906218155) (lf 12765696389844770185290) (lf 3490133) (lf 15906218155))) (node (node (lf 47830433718291) (lf 1531963) (lf 7047274597) (lf 117659824472116)) (node (lf 10805829783) (lf 1663171) (lf 974899) (lf 10805829783)) (node (lf 127004935774371) (lf 16040714443) (lf 3195163) (lf 127004935774371)) (node (lf 16040468655) (lf 6241820701) (lf 3375461) (lf 16040468655)))) (node (node (node (lf 13020446866) (lf 3691405347) (lf 122610245099727) (lf 3482023)) (node (lf 119307280507017) (lf 103916399665325) (lf 7315742765) (lf 1736788)) (node (lf 2886000675) (lf 117661570228418) (lf 1007675) (lf 2886000675)) (node (lf 8560118005452542083208) (lf 1744981) (lf 3473717) (lf 8560118005452542083208))) (node (node (lf 1812111379) (lf 30239992635415) (lf 6778806307) (lf 3473791)) (node (lf 120409073885339) (lf 516127) (lf 909415) (lf 126459138850916)) (node (lf 10773132750418941878306) (lf 5167996997) (lf 3195139) (lf 10773132750418941878306)) (node (lf 129205167022243) (lf 14967038103) (lf 3227973) (lf 129205167022243))) (node (node (lf 99516071190675) (lf 3825639449) (lf 127558718357668) (lf 102265856147496)) (node (lf 14832345243) (lf 1441184869865881632) (lf 7449976913) (lf 14832345243)) (node (lf 30239321546787) (lf 5436465227) (lf 3195149) (lf 30239321546787)) (node (lf 12684992677) (lf 14832853195) (lf 3473751) (lf 12684992677))) (node (node (lf 47830836371475) (lf 94905178115550791936065562) (lf 15638257893) (lf 128654940913716)) (node (lf 12819095707) (lf 1459212463857246274) (lf 13651140118578578866226) (lf 12819095707)) (node (lf 127005338427555) (lf 8781650092566125297862) (lf 3178789) (lf 127005338427555)) (node (lf 12819226791) (lf 14832804045) (lf 3408231) (lf 12819226791)))) (node (node (node (lf 1376393) (lf 93089501971846011145191444) (lf 6376104017) (lf 3424627)) (node (lf 7969714099905612644488) (lf 12685107357) (lf 15906726117) (lf 1884262)) (node (lf 11208532131) (lf 58829979639883) (lf 1941725) (lf 11208532131)) (node (lf 32438747504683) (lf 12544308436063486509076) (lf 3522871) (lf 32438747504683))) (node (node (lf 10109040946669330530323) (lf 93696104730989123407757334) (lf 1876069) (lf 98966247473176)) (node (lf 981871590655615122) (lf 4228309023) (lf 909359) (lf 981871590655615122)) (node (lf 99517413499043) (lf 7315497029) (lf 3293443) (lf 99517413499043)) (node (lf 3288703019) (lf 5973401625) (lf 3342663) (lf 3288703019))) (node (node (lf 117110136316053) (lf 12416639157) (lf 108203214782563847118798886) (lf 119858042454056)) (node (lf 12684861589) (lf 5033746499) (lf 1657385142991847472) (lf 12684861589)) (node (lf 56628540153895) (lf 5302214727) (lf 3211535) (lf 56628540153895)) (node (lf 3288719399) (lf 14698504347) (lf 3490139) (lf 3288719399))) (node (node (lf 10256777031044749778962) (lf 103916399583387) (lf 128108541542568) (lf 117659958689846)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 974951) (lf 8191210140627843104918)) (node (lf 1035923583082487970) (lf 1712334) (lf 3211559) (lf 1035923583082487970)) (node (lf 1450033) (lf 6376087639) (lf 3359083) (lf 1450033)))) (node (node (node (lf 1679533) (lf 93091568025198314593222676) (lf 1585318752055656528) (lf 3449251)) (node (lf 7969822190145161560200) (lf 1564735) (lf 15906726061) (lf 125358553464916)) (node (lf 1351717) (lf 129206509478091) (lf 1720442135784570974) (lf 1351717)) (node (lf 10994520702001000833058) (lf 14832804037) (lf 3350935) (lf 10994520702001000833058))) (node (node (lf 1237139) (lf 104465954168982) (lf 107598382910851810972958756) (lf 116558433779736)) (node (lf 2214830101) (lf 105015844192414) (lf 7449927759) (lf 2214830101)) (node (lf 125905692598437) (lf 15906480331) (lf 3514795) (lf 125905692598437)) (node (lf 7315365933) (lf 14564368537) (lf 3342667) (lf 7315365933))) (node (node (lf 954862087250813074) (lf 12416622761) (lf 130857454854310) (lf 100067638165556)) (node (lf 2080595991) (lf 13624713411) (lf 958563) (lf 2080595991)) (node (lf 10847144907794660253730) (lf 14027448519) (lf 3490067) (lf 10847144907794660253730)) (node (lf 7449468967) (lf 6241869901) (lf 3440993) (lf 7449468967))) (node (node (lf 118209782145171) (lf 103366643761306) (lf 131407546245291) (lf 128655075131446)) (node (lf 270365) (lf 1630279) (lf 7986798647) (lf 270365)) (node (lf 89464347826477860678582308) (lf 1745091) (lf 3408169) (lf 89464347826477860678582308)) (node (lf 401449) (lf 6376054863) (lf 3506539) (lf 401449))))) (node (node (node (node (lf 1335443) (lf 3557187619) (lf 6376087639) (lf 3408241)) (node (lf 84628054252200188107210772) (lf 33539064504365) (lf 130857655943338) (lf 125356808634426)) (node (lf 1335331) (lf 1468229558850871362) (lf 15571026104) (lf 1335331)) (node (lf 128104447385737) (lf 1794243) (lf 3244331) (lf 128104447385737))) (node (node (lf 1695919) (lf 103366241058964) (lf 6913040483) (lf 3383707)) (node (lf 10404224882845128286226) (lf 4228309023) (lf 7449960551) (lf 126458199326806)) (node (lf 55528357437477) (lf 981897982156300482) (lf 14093861976347205419070) (lf 55528357437477)) (node (lf 102816082649251) (lf 12618104422856315822150) (lf 3522881) (lf 102816082649251))) (node (node (lf 46732801155093) (lf 3825655849) (lf 130307497435301) (lf 128653061865496)) (node (lf 6241624093) (lf 1441185969646010400) (lf 131407344877742) (lf 6241624093)) (node (lf 1026919682631049378) (lf 15906611405) (lf 3227913) (lf 1026919682631049378)) (node (lf 11879686309) (lf 12765696389844770185242) (lf 3359063) (lf 11879686309))) (node (node (lf 30238650343447) (lf 34638710399003) (lf 57731273498665) (lf 119858847760436)) (node (lf 12819112095) (lf 1613893) (lf 1007715) (lf 12819112095)) (node (lf 100617059377319) (lf 14966972615) (lf 3244315) (lf 100617059377319)) (node (lf 11745452199) (lf 14832853205) (lf 3391845) (lf 11745452199)))) (node (node (node (lf 17716936713) (lf 3959840803) (lf 122610177982670) (lf 3506545)) (node (lf 119307280490633) (lf 103916399665309) (lf 7315693645) (lf 1753174)) (node (lf 3422871587) (lf 126458200121538) (lf 8255266907) (lf 3422871587)) (node (lf 8560118009301034123400) (lf 51132995510293) (lf 3359031) (lf 8560118009301034123400))) (node (node (lf 3422724115) (lf 93696104730989123407855654) (lf 7181492323) (lf 3506559)) (node (lf 120409073901723) (lf 4228341815) (lf 7449927759) (lf 128658162139236)) (node (lf 10773348923201055662114) (lf 5436448837) (lf 3219847) (lf 10773348923201055662114)) (node (lf 837765199746654370) (lf 1777753) (lf 3342661) (lf 837765199746654370))) (node (node (lf 117110136283283) (lf 3825541145) (lf 129757741613220) (lf 1376296)) (node (lf 10805813397) (lf 4765294659) (lf 7449976881) (lf 10805813397)) (node (lf 56627600613411) (lf 5436465223) (lf 3244301) (lf 56627600613411)) (node (lf 15906218149) (lf 14832853147) (lf 3490135) (lf 15906218149))) (node (node (lf 47832446984211) (lf 94905178124557991190806554) (lf 128108608659625) (lf 102266795671606)) (node (lf 12819095703) (lf 1459221259950268482) (lf 7852564565) (lf 12819095703)) (node (lf 127005875298467) (lf 1712209) (lf 3227941) (lf 127005875298467)) (node (lf 16040452263) (lf 14832803997) (lf 3424615) (lf 16040452263)))) (node (node (node (lf 147339658756124) (lf 93091568025198314593337380) (lf 6241853521) (lf 3473779)) (node (lf 7969822190145161576596) (lf 12685058221) (lf 130307900350669) (lf 1917034)) (node (lf 11476967587) (lf 58829979607107) (lf 1941693) (lf 11476967587)) (node (lf 58827831877675) (lf 12544308438262509764628) (lf 3391803) (lf 58827831877675))) (node (node (lf 10403094675) (lf 105015777091751) (lf 55531981545509) (lf 100065759117336)) (node (lf 981886983818403986) (lf 105015911309487) (lf 7449960551) (lf 981886983818403986)) (node (lf 125905692565667) (lf 7315628109) (lf 3326211) (lf 125905692565667)) (node (lf 3020251173) (lf 5973385241) (lf 3195211) (lf 3020251173))) (node (node (lf 117110136348821) (lf 12416639145) (lf 131407277777063) (lf 125355600674856)) (node (lf 14832345237) (lf 6644359235) (lf 1657384043480219696) (lf 14832345237)) (node (lf 56628003266595) (lf 7449731147) (lf 3244303) (lf 56628003266595)) (node (lf 7449485359) (lf 999920078253801626) (lf 3318163) (lf 7449485359))) (node (node (lf 100615582834835) (lf 105015911211163) (lf 1925227) (lf 119858981978166)) (node (lf 1318945) (lf 116561924366530) (lf 974935) (lf 1318945)) (node (lf 1035927981531652258) (lf 1712332) (lf 3227943) (lf 1035927981531652258)) (node (lf 401455) (lf 6376087631) (lf 3391851) (lf 401455)))) (node (node (node (lf 13691617436) (lf 103915996881045) (lf 1585318752055656480) (lf 3187075)) (node (lf 1269787) (lf 4228341815) (lf 15906676941) (lf 126458065109076)) (node (lf 29139809902627) (lf 120410282221763) (lf 1720442135784570942) (lf 29139809902627)) (node (lf 10994736874783114616866) (lf 14832803989) (lf 3375425) (lf 10994736874783114616866))) (node (node (lf 1269907) (lf 101167352037526) (lf 107598678076773038304034852) (lf 117657945423896)) (node (lf 4093911069) (lf 105015844126878) (lf 7449927727) (lf 4093911069)) (node (lf 125906229469349) (lf 14027432133) (lf 3547567) (lf 125906229469349)) (node (lf 11879686315) (lf 119311374647448) (lf 3375445) (lf 11879686315))) (node (node (lf 954862087519248530) (lf 12416622745) (lf 127558852591782) (lf 102266661453876)) (node (lf 4228112411) (lf 1614019) (lf 958515) (lf 4228112411)) (node (lf 10847144912193109418018) (lf 14966989007) (lf 3277077) (lf 10847144912193109418018)) (node (lf 7449600047) (lf 6241869853) (lf 3490145) (lf 7449600047))) (node (node (lf 963857191877664914) (lf 104466155389082) (lf 130307900137643) (lf 1523770)) (node (lf 270361) (lf 47834057990211) (lf 7986667575) (lf 270361)) (node (lf 89464347826477860678582280) (lf 1745043) (lf 3424553) (lf 89464347826477860678582280)) (node (lf 11879694508) (lf 778327) (lf 3539307) (lf 11879694508))))) (node (node (node (node (lf 1597587) (lf 3557187603) (lf 52232909938719) (lf 3441009)) (node (lf 84628054252200188107194376) (lf 4094074925) (lf 1941613) (lf 126456320278586)) (node (lf 2617548835) (lf 127008023044291) (lf 1007723) (lf 2617548835)) (node (lf 6789194545579406164104) (lf 1794195) (lf 3391797) (lf 6789194545579406164104))) (node (node (lf 13825851550) (lf 846777897163456660) (lf 7181475939) (lf 3408255)) (node (lf 10404368998033204142098) (lf 516151) (lf 909419) (lf 128657222615126)) (node (lf 55528894308389) (lf 1053955576194228418) (lf 3162371) (lf 55528894308389)) (node (lf 129204361715875) (lf 12618104422856315822102) (lf 3547567) (lf 129204361715875))) (node (node (lf 46732801187861) (lf 3825655833) (lf 129757943210180) (lf 98967321215016)) (node (lf 10537361557) (lf 1441185969645944864) (lf 131407344681134) (lf 10537361557)) (node (lf 1026919682631073957) (lf 8707854109071898132676) (lf 3326217) (lf 1026919682631073957)) (node (lf 12685025453) (lf 12765696389844702937114) (lf 3408215) (lf 12685025453))) (node (node (lf 47830836387863) (lf 94905178124558541550665770) (lf 7047274537) (lf 125356405981236)) (node (lf 14966595743) (lf 55531042021443) (lf 1007667) (lf 14966595743)) (node (lf 127005875314855) (lf 16040714439) (lf 3277083) (lf 127005875314855)) (node (lf 12819226795) (lf 14832853197) (lf 3424613) (lf 12819226795)))) (node (node (node (lf 17717067785) (lf 3959840787) (lf 122610177982622) (lf 3359091)) (node (lf 119309428007061) (lf 12685107381) (lf 7315693613) (lf 1785946)) (node (lf 6644097059) (lf 1663051) (lf 8255266875) (lf 6644097059)) (node (lf 8560118009301034107016) (lf 12544308438262711230532) (lf 3424567) (lf 8560118009301034107016))) (node (node (lf 1812127763) (lf 93696104730989123407855638) (lf 6913024067) (lf 3539327)) (node (lf 120409073868947) (lf 4228341807) (lf 7449927727) (lf 128658296356966)) (node (lf 99517145063587) (lf 6241787981) (lf 3227907) (lf 99517145063587)) (node (lf 1053937981860438178) (lf 5973401685) (lf 3162439) (lf 1053937981860438178))) (node (node (lf 99516339658901) (lf 101717107974313) (lf 1892455) (lf 116559507521576)) (node (lf 12684894365) (lf 5033730115) (lf 1657385143260479568) (lf 12684894365)) (node (lf 30239724216359) (lf 6376005711) (lf 3326221) (lf 30239724216359)) (node (lf 15906349229) (lf 14967070923) (lf 3359067) (lf 15906349229))) (node (node (lf 47832447049751) (lf 105016045559979) (lf 15638257833) (lf 1490998)) (node (lf 14966579351) (lf 125907840311491) (lf 7852564533) (lf 14966579351)) (node (lf 127005875364007) (lf 663631) (lf 3309861) (lf 127005875364007)) (node (lf 16040583343) (lf 995415378645057692) (lf 3457383) (lf 16040583343)))) (node (node (node (lf 1417373) (lf 93091568025198314593337364) (lf 6241853473) (lf 3506547)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 130307900350637) (lf 117661971955796)) (node (lf 11476983971) (lf 12175328513094859710530) (lf 1810621) (lf 11476983971)) (node (lf 58827831894059) (lf 14564368581) (lf 3440955) (lf 58827831894059))) (node (node (lf 1220755) (lf 105015642742935) (lf 107598678076773038304280644) (lf 102264782405656)) (node (lf 1286173) (lf 105015911309471) (lf 61030076833871) (lf 1286173)) (node (lf 125906229436579) (lf 13758980293) (lf 3416479) (lf 125906229436579)) (node (lf 3288703013) (lf 14564384981) (lf 3244363) (lf 3288703013))) (node (node (lf 810733705035423890) (lf 12416639129) (lf 128108608413863) (lf 126455112319016)) (node (lf 14832607389) (lf 6644392003) (lf 974965) (lf 14832607389)) (node (lf 56628540137507) (lf 6375989319) (lf 3260687) (lf 56628540137507)) (node (lf 3154468903) (lf 1810525) (lf 3375457) (lf 3154468903))) (node (node (lf 100615985504407) (lf 104466222637226) (lf 109412288176133265261609034) (lf 125356540198966)) (node (lf 270367) (lf 125358017388738) (lf 974903) (lf 270367)) (node (lf 1384489) (lf 1761493) (lf 3309863) (lf 1384489)) (node (lf 3288703017) (lf 778331) (lf 3441003) (lf 3288703017)))) (node (node (node (lf 148439304618014) (lf 103366442524836) (lf 1585318752055590944) (lf 3219847)) (node (lf 50031738724379) (lf 4228341791) (lf 15906676909) (lf 128657088397396)) (node (lf 55528088969251) (lf 129206375243971) (lf 1720442135784439870) (lf 55528088969251)) (node (lf 102815948431523) (lf 990910679573102740) (lf 3408193) (lf 102815948431523))) (node (node (lf 1220629) (lf 104465886920854) (lf 130307766132933) (lf 119856968712216)) (node (lf 6241394717) (lf 105015575691422) (lf 131407411994831) (lf 6241394717)) (node (lf 125906229502117) (lf 15906513101) (lf 3383707) (lf 125906229502117)) (node (lf 11611234469) (lf 1794139) (lf 3391829) (lf 11611234469))) (node (node (lf 1237015) (lf 12416524441) (lf 130857387475110) (lf 1474612)) (node (lf 6375596059) (lf 13624729795) (lf 1007735) (lf 6375596059)) (node (lf 96218610196643) (lf 16040730831) (lf 3277079) (lf 96218610196643)) (node (lf 11879702699) (lf 51133398294557) (lf 3514795) (lf 11879702699))) (node (node (lf 963870386017198226) (lf 1548349) (lf 130857723322570) (lf 116560715481146)) (node (lf 10805821596) (lf 56630687883331) (lf 1908953) (lf 10805821596)) (node (lf 89464347826477860678565896) (lf 1794263) (lf 3457321) (lf 89464347826477860678565896)) (node (lf 11879678120) (lf 6376054815) (lf 3309933) (lf 11879678120))))) (node (node (node (node (lf 1597603) (lf 3959873587) (lf 6376054815) (lf 3457393)) (node (lf 119307280507029) (lf 4094074909) (lf 7315742821) (lf 128655343566906)) (node (lf 6644080675) (lf 127008023109831) (lf 1007707) (lf 6644080675)) (node (lf 8560118009301034123428) (lf 981902380739608722) (lf 3424565) (lf 8560118009301034123428))) (node (node (lf 1543675923) (lf 1499191) (lf 6778806339) (lf 3441023)) (node (lf 102815008792731) (lf 516143) (lf 7449960495) (lf 125358956118106)) (node (lf 55528894341157) (lf 1053962173263995074) (lf 3187075) (lf 55528894341157)) (node (lf 129205167055019) (lf 12618104419557713690646) (lf 3178821) (lf 129205167055019))) (node (node (lf 10182981046451145187346) (lf 3825639465) (lf 129757943210148) (lf 100066832859176)) (node (lf 12684861595) (lf 1441185969377509408) (lf 131407076245678) (lf 12684861595)) (node (lf 1368103) (lf 1695823) (lf 3178765) (lf 1368103)) (node (lf 15906250925) (lf 122610379350219) (lf 3424599) (lf 15906250925))) (node (node (lf 47832447000599) (lf 94905178124558541550665754) (lf 7047258153) (lf 126455917625396)) (node (lf 10671579287) (lf 55531042086981) (lf 811059) (lf 10671579287)) (node (lf 100617059360931) (lf 16040845519) (lf 3522847) (lf 100617059360931)) (node (lf 16040452267) (lf 14832853149) (lf 3359079) (lf 16040452267)))) (node (node (node (lf 1245321) (lf 1482805) (lf 122609909481630) (lf 3391859)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 13429720636300764741676) (lf 1867876)) (node (lf 6644129827) (lf 58829979623499) (lf 8255135803) (lf 6644129827)) (node (lf 1400875) (lf 12544308438262711230484) (lf 3506487) (lf 1400875))) (node (node (lf 3422773267) (lf 93696104703966975552176150) (lf 6913024035) (lf 92369177608216)) (node (lf 837756402579759250) (lf 4228341791) (lf 909391) (lf 837756402579759250)) (node (lf 125905424130211) (lf 6241755205) (lf 3260675) (lf 125905424130211)) (node (lf 1417261) (lf 48934106603545) (lf 3227975) (lf 1417261))) (node (node (lf 117108525703317) (lf 101717107974297) (lf 108203214782563847118798918) (lf 117659019165736)) (node (lf 14832378013) (lf 6644342851) (lf 1657385143260479536) (lf 14832378013)) (node (lf 56628003282983) (lf 7449747535) (lf 3162383) (lf 56628003282983)) (node (lf 3288719403) (lf 14967070875) (lf 3391835) (lf 3288719403))) (node (node (lf 10256632915856673923090) (lf 105016045559963) (lf 15638241449) (lf 116560447045686)) (node (lf 14966841503) (lf 125908377182403) (lf 7852433461) (lf 14966841503)) (node (lf 819750800968704162) (lf 663629) (lf 3162407) (lf 819750800968704162)) (node (lf 8781505959783715651750) (lf 1826911) (lf 3539303) (lf 8781505959783715651750)))) (node (node (node (lf 1679517) (lf 93091568007182266614972436) (lf 6241787937) (lf 3252619)) (node (lf 7969822190145161576584) (lf 851282596235411612) (lf 15906726093) (lf 119860995244116)) (node (lf 93469629776035) (lf 120410416455883) (lf 15839494332) (lf 93469629776035)) (node (lf 58827831861283) (lf 14564368533) (lf 3506491) (lf 58827831861283))) (node (node (lf 10403111059) (lf 104465954168998) (lf 107598678076773038304280612) (lf 1245208)) (node (lf 1946378261) (lf 105015844192430) (lf 61030076833839) (lf 1946378261)) (node (lf 99517413531813) (lf 14832738507) (lf 3482023) (lf 99517413531813)) (node (lf 7315267629) (lf 14564384921) (lf 3260747) (lf 7315267629))) (node (node (lf 954848893111279762) (lf 101716973658265) (lf 130857454854342) (lf 128654135607336)) (node (lf 8117414157133615939732) (lf 13356277955) (lf 1007733) (lf 8117414157133615939732)) (node (lf 56628540203047) (lf 7449862223) (lf 3293455) (lf 56628540203047)) (node (lf 4228243495) (lf 6241869909) (lf 3408225) (lf 4228243495))) (node (node (lf 118209782161559) (lf 104466222637210) (lf 109412288176133265261609002) (lf 126456051843126)) (node (lf 2214830105) (lf 125358554259650) (lf 7986798679) (lf 2214830105)) (node (lf 26940786663461) (lf 1794261) (lf 3375401) (lf 26940786663461)) (node (lf 401453) (lf 6376087583) (lf 3457387) (lf 401453)))) (node (node (node (lf 1433759) (lf 103366442524820) (lf 1585318751787155488) (lf 3416479)) (node (lf 50031738740763) (lf 516155) (lf 1067481769849749676) (lf 119861129461846)) (node (lf 55528894275619) (lf 129207314784459) (lf 1720442135247568958) (lf 55528894275619)) (node (lf 129204227498147) (lf 1761367) (lf 3440961) (lf 129204227498147))) (node (node (lf 29138736029715) (lf 1515577) (lf 130307766132901) (lf 125354526933016)) (node (lf 4093878293) (lf 4094107681) (lf 131407411994799) (lf 4093878293)) (node (lf 810742502202319010) (lf 14832738501) (lf 3178761) (lf 810742502202319010)) (node (lf 12684992683) (lf 51133398212635) (lf 3424597) (lf 12684992683))) (node (node (lf 30238247673875) (lf 833265998702641304) (lf 1908841) (lf 116560312827956)) (node (lf 86441664369572614550798358) (lf 1630403) (lf 974947) (lf 86441664369572614550798358)) (node (lf 100616656707747) (lf 13893198023) (lf 3424537) (lf 100616656707747)) (node (lf 11879702695) (lf 6241820749) (lf 3539297) (lf 11879702695))) (node (node (lf 963870386419851410) (lf 4094124085) (lf 130857723322538) (lf 117660227125306)) (node (lf 10805821592) (lf 56630687948871) (lf 1908921) (lf 10805821592)) (node (lf 128104447402149) (lf 1761475) (lf 3162411) (lf 128104447402149)) (node (lf 3691421747) (lf 778319) (lf 3285391) (lf 3691421747))))))
set_option maxRecDepth 524288 in
private def p1821197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10bc18147cf8c361f362e586248f9310a42138423071e01043e447cb86a21f2618185b1800216c23e3c3df05ce0e323e2c6810c39174e13f85d28d03142428386808f87142430e47c187ea0fec34f47bf840e08aa30ec6230c391b060d486c08f7b0dbc1b685488f770bc422547b983ce07ac08b47b782d211723cac42b09e21afa3adc61d0c46186c27886768c470a7c28e461f894611d230ec7050cd5186e27a82ab0a3918663428677040e0aac132440f86ce131c206c01f081d102e20680210815185e076807a8c2b185432382450c5d185612582430c65184e03c82388bff000c2ff443b822610ea308c63104aa1962307c4610ca917fe02585dd8442087c0e481408ba708042e8c247024a084a2e7c29b04860b022e6c47d0382120a2ccc0fb04960b2221dc1bd027d0776230843a837707740dd40138b32004a000c599000115162cc8544803b174c00e45318ba614c22a5c5ff0a9514be2ff852e8b6f17fc2db452d8c2e14b22b5c6170ad5150e30b85428b6718742d945818c3a16022bfc61b0afd15be30d856e8aab18642aa45cb8c3e183a2d2c61f0b9d164e30f85928acf188c2e640df8b4a037a018c5dd006115662ee85d08aaf17742e544e98c2a13a22aac61109d1153630984e881bf159c06f40318ab200c200ec5570039152e2aa801c8027153400945338a96004a000c533000114c629880008a5f14bc000452d8a5a000238fc4f90eb51436286871e8ebf13ec3af474989ea1d2236cc4f70db110ee278843a8e37142438d470b8a121c2a35bc4610f29073e28486b6836306c40e747b588de140a0ddc1bb03f51ece07d824905851826310851a8bef18242fb45878c32161a2f9c61f0be51ec60d082748a9f153c00e4319863211f23d7c1c103591006200851c8f5b100c1d145298a5200022d4c6170b511eae243869c8f5300cc062805a8f4f045413a47a58c42133a3d1c0670c711e860a381868f3f1b5c39e479d89f2055421784508f3712cc28c4757835209d22f3c7570bcd1b0613d8275018e1b023ccc49108fd16b630d85ac8f2f10dc21c842705d11e5621184f1095211423c9c165046d1e46233873a8f1f081c15582668f1b13d427986708f1713cc35146ed82d608f215cc017002a127a15bc2b9003e0ada2e1c24501f61cf416186ed0b851e2607d80828f0f0fac1f4801a8f0b0fe420f834b07451e0e00b8019052d1e0607782ba8eff0eb41c6477d8442087406880568ef7090c3bcc207053608aa307c60f09d11dde10081ff0cd51dd627784ed0d311dce1e982e106491dc621184250d59153e30d854e8edf0804109476989ee1da23b6c1f909a516fe30c85be8bcb18642f2455f8c32157a2c8c5a50b211dae282851a8ed30e8c22785ed0b911d9e3a185188ecb0a6411b476388d21162303c6090c0d1d8614f851a8ebb121c3ae475f80ce091439e82a50b1e08b21c3c003000e0e1a3aec425086d1d6e11686c90455154e2a9801c8eb31bc420d44218842176e2ee85da8c4318843abc6230c011d5602880988ea7095404b475183fe084a3a7c09b07851ce628287388e9b03ec20d474b82a2114229ac15109d2114429a860e8e930a94382874784561d16313858d8c3216323a1c6270bd718642f547418c5614e41c6458f8b9617742c7473d89f61cf239fc4ef0a4d1cf603383a48e7707e42674739894a146239bc385015d1cd637c84368e67094c11d473184fa145a2d1c16b08b914ee29d85a28e5f12cc227472d84a20872395c4850a2d1ca625084568a53187429445498a920072393c1ff04591c9607a82a3058d1c8e02183908e4309fc16145478a8e004a293c043071d149629385248e3f064c0cb83c307820274050871d86260c3c35d471b853e147a38cc16503151c5e0b4845a8e2b0cfc17947138c96119c34746c58d421184351458587ce1b122bcc5790b091c4628387048e1f057c11d470d82d608ea385c2ab0de91c261db85028af3187c2bc470787f61c1627a82a50a391c0e1fd86f50e031b5c1d145c78c32171a37fc6230b851bf612d85028b7b16f430f85d68df70944281457b8c3215ea37cc5730bc10ffe1ff8520887712a4211844e887310e426c843a8def059422c46f587f613cc28e46f38a321bc62b985d48ddf07a401245bb8b7618822f1c59d0c3e16122c5c61f0bc515de2c585768ddb188c2cd46eb8a3a0d5c28d45618c3a1582374c28d04ed15f612882388a6f14dc2be46e7893a006a372c46908ad0ed61da85028dc7059411d46e188d2140a29ac5350bd11706126823a8a7314e42e0460d8bc214f629e860d09d11b7e30f85bc8dbb096428146db8276061a2b9c6230c41086630b85728423084426d82188db30bfc1d18357089d1b5e2e386190c4d16be30b85ae8dab094411d46d3884610da0e7c1cf03311b46224844706820bca365c3650d951b3e212848708ed1b360b0846d08b517c631185f08d9707b401246c980da01ac36445ed8c1217b2364c15502ae1ace35980008d8f019c11645bb8a7a16ea362c3e500351b0e14886b88d8311fc24181cd0aa30ce400d45498aa214ae009852b0a911afe25184508d7b149c02085258a4a000235dc0010026149430d85468b17188c2c546b98932125c00d46b789ea0aac28d46b589ee113a359c01d0a5218742a846b18aa20072357c12d0441) (ReplayFast.packedGroup 6 0x12cc39f488f89e6223a473c4f3111922662768898808313bc020461b8a12186a2e9c4ed0ba51e3e284878e90870b3442148a38226228a44bc037112d239600181350ef91d4612087508dfb0edc37e48e387f61ce2470c077049e08ea02ac00300a9237e02882570441237618486cc91b70a9445b48d98226050246bc28d0a2d23560d4847e91a71b7c1c648d18852041421b48cf895e134217ac39d06f20bd2466c7430a4106de0db81b9059115062a0800a9197108c22848c9828a045a404c3ad101117be24685468b23090c27a82a50846118c0a884510bde17b42c8862910ce139428d48c78c4e171c1d24609894a18243c84143831a062c08881428e230fd438848c58b8e189c383439385c60e4a456c1f31159101e15e811504f50d5e032840707490d361a683570999230e08c86d2918306ac24148bf83f20b22265c4850996145c13e82c0917b03ec3ac48bb8f9a223a45cc28d04e922262438474901708ec44482388e7f13c43b5454b83521202068c221043a03442a5428b843a0a26144828b00351596110821d088e112406883410a97073400d43af88da1b721a9c3af0e7d0d0e1a180d50035036e2d284eb0a0e0f041e1851d06a6036c01480b703b6152c2a986b10aca14b440580a30416172a2dec04b00a602c2022c3ad09de011445985bd071d16de18a85b70ac9185e01c8616916f07fc120822a916b0dbc1ef889c916703e41f0841a916308dc11d80eb00f5016601a8058915f167427d822b045a054403386408b3b1a8c33f84f90b3922b60fb854891570b2c1d14807808603ec14e8085100e150400648a986820bd2453c50708061462452c335064507160e281fa914706f40d540c9819202c2450c21f044609640a0489f880e0aa4290489d87f6106244dc3a706aa0e9205fc391024a226417282170422139c10280bf086e14b40dc85329133047c10182168107019c0414869897e21a244bc0e700f522562018738853b0a14093821081bf027c14e80de90fb05c40f5887c912707c4160489189ca1462447c50708061472446c3f1074920262798808911307a40b841d783ae2222445c10b020a084a444c1d10581221e1468222910b0ebc39e4883850a04841094881850a084c0da82c090ff069c13d487d83c611fa43dc1ed057921e60d68278854713ec0ff8241054601b4116472184820a6c3904877894a1daa43ac46d0a0521ce0b7845c85d3169c29f800b00860ba2158c4f50562018c116487187ea141c28e83c30532026c13b486f894610ac29a43ff895e0ffa05dc2c701760b02436c0bf058602f405c838e817f030c05f838e8e631214398486b89421482434c1a708fd219e152822a8ec314243b048658716085a431c42708521492430c189031a077c0fd45cf83f2173a24ac42b0929217e1d7875e8d8f13ec363485d8132025407080fc90b716f420d485985ce0b9435d40e581ca03f235ac3fb0f85125625186b489271254249801a90af014410f485585fa0bfc359485385260a5400d4723875e1c8a0dfc277037e09ea428c27704f207943d7484f8276111a426c7911097162c3014849845a08bc151854e908f17942c3843709ce084a422c71b0c421e42421c32905d118363068434908310a41018554907f10a410185ca907b094411b422f845a075c11746bf88561afa29cc53909d120ee21285548ebb119c3ae47f7848e1fda3aec1250eb91b9e24d86e69073179421b48378856172a41ac6bd0a8d20ce173848b08711fde284829f0fee1f9428e47f784fe1fda409c0dd0cb91bae12580fb058d16760a887be885f1234267414b885e052c2284561853e204a198c36f06621332141c37506ee1f020cdc2490ac1046e04a8097019603f206ec64b0a12080414f827f048e07e4160859f0b3a166c2c385930ae608543b7828304ce147428d86eb016e046c06e83f5096212940cd86b08ea701dc1db87528c47142431145678ace1752418c29f105f09fc3f1482d88461552415c62d0a762082414c44b104f10ec240482587c2208e022838e903b0f6c40e4821853e207e13f87b2903b02741e1481b8b4a0f1220fc41f065a106a40cc16d08b9205e2488516902b12442254561840215823f0c2070fc1204e07d82c2819f033c04c40a581b200b40524811804e0e92407c02d07490106020838e901b12a4333480b8852109c294480987f60e92403c7fd0a4d2016179844a8ac309fc2b048038a7a178421b41d383a607640bc4283850604843b7456180861ecc2f1821484d3019c317419b8ac216040cd826900520292400c48b06de133221cc12508711ffe0a887488ffb0f841ef852a8a4f0ecc29347fb829e052c35947f9889211140e5813e8fef07e416047f580ee08e23f9c1f90b311fc60a887948b5b0eb4313862b0b7e171c2d685548fdf176c20c47ed8a5e15723f5c3ad0d111fa636b85188fcf1bd43d987e58a7618b23f1c1f9048e0b023f0c2ab04591f7e21584b30b96156e3128518855f0d9418442ad855e0ab42a44047808e14bc2ad47dd840e1f323edc0a10d751f662d283c30f960f023ebc6a107e21a9a2d6c5db074616b420c400185d600042d545ad85a60d2c1c7838d00820cac2d647d58402172a3e5c3a3074a1f2c06c85cb0146080c3e9c52d0ac51f4627986948f97108c21487ca8b5b0bac2d385ad0a4a)) (q (ReplayFast.packedGroup 6 0x197c2758664933319ec32586910ef619b2057c383015d265e12a898e93230d9c26249698f1620124a4c9690a3124d639c87050cf109c61388480900b259c28c47a5854a19e2220c0ab04f503b639c84a50f4903961b1836708b902be1bb82f706ee0e14057895513220ddc2208805002e0df44cb895508de0e14057894901ca117c27e84ff0d261e2c02d8011133202ac07683d3127608e41f7891b0e7224d431349998f1603f4495807b0472246c49a86270e7e0a94336491b932a246a4cbc46905ed26561528676917f22fc32b4993835209ea4a4c37712911fc633a82a50fe1252638a8992811b088c046821c82bb00940ae894891eb1a8c32786a511ea19c24c9c8d7015d25264a480249323152c00440af86ee02ba4c2c813130a1a0c324865b094a1cba4c7c0ed00f51036011840c91df05b411b40af85ee0ddc0574297905e191a057c46f08d2110407282e308be201438a8955002e0064057851709fe09f414b837d04421fac3c5803d11de19ec4b387610c4e18b429d89350caa173c33b49358bd6253c33648ef8f1625342be883d00ba23bc0a383d307de259c49a85190c4e16fc2e385eb07220e9426c84510d4526361c28988929f1a4c4a7864a8fd71fac345498b84aa08e24c4c223043a096c02b43a187420e323bdc1510ef5261e14f867a92d314744b484b31305261634380dd0cd100de01b800893070a7c34240ed81da039c1e9495d87f619fa126c24d043902be4aa82f312ba11f42408975002e000c0578021098d2606351873d0c8125fe437862e92fb22fc32a459d8cfe19c414d859c8f731ee4493456b8ad604a24bdc4cf12f307e43294977804a1edc00441a582ae01ac42a40af815e06941b383d292eb11f40f3848092e7007c2634971826e08724b7c2a50cd523ce0cf84808eef1ddc479496d8d4a25a437a496b8e86148a4b4c29f0d0d259e25484a50d5921e6159887892cb25140d0832188fe120419084c6878f0f1c23e8367098d03961c180e481ab034c06a822281cb0ddc0724963849a08824b0c67f00ce18d2072c71501c9257e40b828f052209b400d8335090125764aa82f312b700640d549598e861cfa4abc37306d1255619a82d905e5254e25486848b3b19c42ce864e81cb03944934951826e1e5216bc2d70611095e12b821e90e711b4439494f82a21afa4a6c5090a0a1a1a4a5c20710dd03961bb80e49293068c08b47f18ca61aa435586750e7e1d0c3f8493d8d3a19bc34c869b11ea1932072c0e51279251e28e851b09520cea4a2c1ed03ca11fa4a1c4f109ea19da4a0c6470dd618ca49ec00705ee0bcc2208335127a24fe07780e907a524f601286ef03ca045a49dc095012e032c02d493988561142072c0e5126f008c01082ba926b1a743b3869a81cb0ddc072412d84b204b23cac259043910261fd86a086770fec35140e5800e000c14c845f126a1104234846f05e60cec0088017066a0fbc204854b11ae145c072805b04da13f427f8099022e051c48d878b0952148431385eb0f2a1a4a48dc6a30caa1ab4320891b11c51e2e278878a8df31dc4355842b0d510cee1be8441000e0bcc19d83350a960f4c260827308a6045a21ac6f9086924d600382f6926724cc1d683b10c7124ce34a83b30c7524c649884fb09f21a8a498c67109ee19da19dc441000e0bcc19a833b07a60da4139830b08aa045a497c291003515be144856e925b03ac073827a925702643da8010925304bc36848f991f20b1a3edc09d0fb5213626f84d5024a10da397c72f090e213247bc4bf097a00922b5c56b0a651cae47b82748de70f543954569831606240e181fa86b30d6418441b3826a0882095c011012d041608281d5036604aa20ec6f3083904ae0ac85690255249e1c18925870a0022491c2c10bc6084a3d8c28f0f61248612680d0923f22c40af80088ecf12cc3b38794923b0dd4345412d825a087248dc62d0a761bae0fc86ea855f1164157845a834b0694012491782620a4c11147bb922e0a4c14a87ba922f088c48b839b0dce145a48cc27901d202c248bc0530445245622582f10732145c489c291051e006a488c30f0a911eee00d86e70f75082612182090292219a487c0b1003603a4147819d04e9243613c8275019303a406445d1819a215a270c4e109aa1742485c1cb04450d0609d884f08920d0406849098d7211fa483c291051e09bc00d8585063e0f4a475c23b08b623ac22c490583d605ba466c4f10952233435b4903854a1482480c4e507f61d7a0d5c48108fa079c0d5442f83ee10ba47fc35f05ba0c8a47ec46d08b123ee002807a91df039c477456f815209e22b4c56f0ad123e607a87bc91ef063c23b48f589661642479c65b040e19621f8c3ad07e21062478c241048e191a477c037015d23b62118461089d216e1d980fb10b6149a0b1c163046d1e2602182490f1123ae07586ca91d307ac01247d989da1f62437c46510dd1f7e0ba88128ebb13c43ef472f89da1d72261c4f10e5d1306260802309851f2e40787ca8f9313643e4486f89f221ba2e1c3b10b851ad627986b48fbf14143ef48d389d6234a423c4ed108d066e277819a8f8709843e148e389e6238a444c42511110d5e279835690cf13d44334883848e220a420c4ed108120ce2338832907f13b441f452789de149a40ec50f10391cbe215872e8e7f) (ReplayFast.packedGroup 6 0x13bc324413992ce1e2c4a68a0b053e1d8421886270c4a161c2c6859302721a6c333867709de09fc3ef88b70ea2041430c41398f16259c3b086270eee1a244a68693085627342aa413786fa230c09b855b027219ea2adc2510ab504e609c829f13dd04e64a689f7027204da2adc3bb0a0504e63c589670272253414f89470c5a14ec2ad8253102613bc37586448ab7156c27786eb123e19122adc91f102504e632086310c860fec277842b0ab504de2e1878b026e253414f89470c5a14ec09c863b13de1584375827d0c9e0b3609d8794827325343c5829f128e189c2c686830cda171c31b8067101104de1be82cd11a624cc3c582cd0df204dc4a688c312ce170c3b081390c4e00642c689af0d06072c0e386870cea18fc4f986a08d0f1d8431385eb0c521a1c35188f50d6e09643d046878b8e217a2e1c9330cfe18d4335868707f61e7c4714139929a1be43c5896712660a7c3b086270c5218b42c685c70a7604e413e86830ac2170c42fc85f0676260433b45c38cea18fc20485c28ac319c431d82450ac1217e2f581dd08c213ac2e382ff05fa1554103820b041a18cc33c852906ae121c0e886b08d071a5431c89f30cdd04e616681370a2e04e41e989f1114204b44a8891a859b0df43ba86f9129a1e2c4c28967059a094c48f46498d0a281433f42cd8eee1a0c42f41398672127a09bc8c30b0a14542888139059a096c0438709117a250c12d89d90d0a25c4324408784b614542c281370a06087410f8131010e202a4ecc9670f161be44a687610c4e1a244a886a90cee13ac4ec4a0f89d60e3a4a8c9db08c21a3a166c1390a22161446182cd117b04f422342cd82720df428a858507aa1e2c46982cd0d0a254432442cd92ce24cc16688bc91a709443be42cd8f16253414f87610c4e18942c685eb0be6283435186c50d4a19c431d86a1119607744448207048a0554116806300be055c4698351059a1aca506c7610c56176c31385eb0b8e0fec404889d08360e8c1b680fb0b631904319863f08c216c446548bd92661a5431c869d07f622f447141398a2216144618a0d06fa04e43c589e6941b1be43ba837d0f1619744b389b6827304e42234a0b92ce250c3ba86f90eee2534341c7cd0ec1059e0b386528c931a0c230864890bf19f433f86350cd60fec42f49ef93de19823d1c7a30d292826232864a940f0ce42224565826a1592502c68707f61d72501c955104d280612082450c6127fe1c186d093fb04d436849fb92aa27e64ba88a3090127de34a865f0c720a7c4fac8210fca1bd24f9c207048a1b1a458c6230faa18923bec385070622c44e3877c93e300cc062805691870ddc46149ef8cfe1a540cd863a93db1a84330864f0e5e1a924f5c665090e19a24f4c6650f221912461c8c306fa10f203cc079101510f6237878b087a279e33d89e59026278e34489cd89de197221ec46f087a27844e6895d92ce25343c589c30c4e24d43b0895c939b12444e649e1887a09441c28383001204d447281b30896013437348c386fa230a4efc6830cca1a6431f829f0335230e34788c30d221e2c4eec42313ba12a432e89b78cf626dc2ad49dd89da13ac32f48c388be230c1be89db0d21230e461869093b71a3c4a1867b137712a421187eb0ec2189c2e385eb089e11444db868b0cda26ec1d249d9840e1552461c45f06fa230c4ebc9670f161a4c35f805d0cf61fac3b086270b8e26dc490c3a50d15230e238837d07060bdc347845f0cf6108c09b878b09521d8431385e50bd61a2422884eb028e1b5441e80eb0576008c1b889d5090a125c461892093ab26a44d749d3839608724e8c69d10121a92324c67f0d06192434383fb03f2121c07649cf8c4e1794369484589520fec42247dd8ca6191c28484a90ec2108c3ee4167881219d4284820702a2090c3a440d1870a0e0c0b38009092e1ae428980d1043e044402688b092e708e403a802492b300844b946bf8daa15f40a3829912b21afa4e6c44b139704d4493416782ce1b5441e80eb1393251415d45578aae13a24e3c111001112ce25986a4938b12cc34949c38b1a26621e4c5850792126447949c186c20c924dfc0fb0c85258e09d89628d8f0a6c36349bd935e0c7c23e424d8cca108c33341378b0a145409b824c8c3f10ac30f49bb85fe16c617e86c8812f038c075809681071a8433a863f01f6020a0e8c5ed0c0e12b446581d1099d0c062d883008a8b15142d5455b8a12156c3eac5090fa906160af818484af145c12b804d0d71247e1c18385123d03360d481168197032c066821e9367050408989b29373079413b47378e6e0f4a3cdc5050f3526de1fd868a936b0c7c2a549b38ade0c7c240456f8ade006a25cc4b905fe113a4d8c00b02f926ae1a5844e925f26ac3d8892e935f214c28b49ab84ee09d405489aa935b053c25d88ca9357068400d49a9863e0d1246cc1bd11b1269e4d3813d0b0a205a4d3c1c9092204d4429831f0355130e2fb8628885b018442a4355809a08921a6c42d089d0c861a683550c0a17ac261416790fa269c0b38320934f045443e443d887a02ba4d2c51d0a3212a44ca49a3856a0acc01249a191ae04f42c2499f84ee09e40f281ac85e70bcc2c2408d90a602324cec64f0d461a94338815112710bce1e581be815f0ddc057833f07060bca4cdc9390d2526164c287758eea))) (q (q (ReplayFast.packedGroup 6 0x2c1fd81b90a4219a414c849109c5002e217800d0d1202fc50486270c0a17642cf800b0c9618dc123873b03f20fec3d084bb01f6134402281b70f79002e27784f70862020432582470e7607e41fd81b90f42146425d87e109a20114272836d003a153c2fe848f110615e4005406f854207cc163404387f6240a006c65d001a1194325800d08be170c05f400d8d1202fc2178431001a13dc1d685bf09de1ff42f580850af610843258043048e07e40a583df00de002c35e8390810b13dc17e834c801714fc2a3800b024205f2037c5eb0b0e13dc218824d05d60bfc2d582051106004a021c5eb09ee192c0a581f9048e171c1d685bf09de15ec218838d0082093419885250a5e03d429f855d001601bc0bd889b0ff5003627b83ad0b7e17ac2af8043049203ec1a987890e4602141ef8061049a00340a58000885f02fc216c46f0b85108627b83ad0bd607fc3ce83fb054a0692006c00d0a8a0baa198c5250b4e0004198836f0842182a17fc4310002052c325424d89ee0bf4167844e817f1e2c05f86670cc2197c332824d08c20eb440683fb0ed20bfc2ec88b3085d0bfe17e82ff075a11842e385eb10121adc02e81470d921964399823b0c8a1844231814b06ae10b205fc0bf0d1d138e497838309c503de07b841a817f02fc34544e3936a249205fc6910d12179c1fd84a9008a10bc2f586b7028e171c404805d0b1a11841d6842307f612a43b482fd05fe178c05f84e30c8e18bc12a823a817f091c0fc812508c20eb42f285bf0af6161c41980bf0a5605f402185408bcf1a242f383fb0952011421745e7875a118421185c70bd61b6440481dd0d6e017417e81470d921ccc33645e383fe0a94120871e89c716fc2af8587100d137e0f984ce885f108c1d684610ed20bfc2ec86050c4e1f8425d87a10a9e10bc2a341a5848216342e382a3116e08b40d283a2887b147428c829909421b02207c46f109d0fbe28482070f9d05ce09d856502cf06340c481df02e5021e04383ef09c60ef420784df02ce1a6c35186850cce0eb420687810c46189c312862b0c5a16342e385930bb614ec40483a30fc222cc02e82d30afa19dc03580a50d52179c32a82090b9e14b41408532814b10a4431852d0a8e158c14080a50f1d103e04383ef09c6059c34d86a30d0a199c1d6840d0f161e04284829f0c46189c312862b0c5a16342e385db0a7620241d187e1116601742be8677040e01b403585cb09d61aa42f38655048608242e787bf0502053430c41678cf6138c34481670d16021c20687810cba15f402e878b07de0eb41d285c70c4e188a0b3c4e30f16021c1f781670cc219c428489a50c4e16343bd864f0bce1b144ed41678bc6138c043865d0f160fbc0b3843d027225344d283c79386189a0b3c5e309c6021c344865d053e103c3c5840d02ce13ac3ee8649108a12141e389bc8c93271430485910cf1178e271865d0bc6179e12c8087081a10f409d856502e6061c0e2821c8bc71e2c324458f8e7a163c4f9456188c21e442f3874a89c7021c1f783bd0bc6138c26f84e70ac21a6c3518685075a09fc4c18623008a189c31285c70b2620241d1826704ca0b4c40780a5021e1f4a2b0c67b041e136426f88130856158423782c50d25178e3c5867b010e1a2427783ef1161011e1208751042a047c02345d38bc6174a3fec4ef104914ae27787c7116a14ac3fe8822916b123409386d2900f13bc40340bf89de02fa304c4870c112296248895e8167000c059482d8a0e20b23bec37d0ef901e6001807887c314141f0446389e2118a391c4ef0e451f2e27687ca900f092440345ad89de16b244fc4ef136d1afe27886be90bf1e2c4a346098a0a182242ac931133902ce48780b2905b13cc45d41d188c207423b3c4f713350f862788766808b0f8402247e1875a22d225dc4f1097506e627981b8897313cc25c474b89f21d2a231c46313591f1e27587c68f130ecc3c443f187ae0fc23efc3b112011e86279889e8d6b098435a479b89e21e6a3bdc4f90ef5185e27a87e087530ea430b42d985b222921a1c1cd068512b629585470d6212b4292433186620baa2d8c491088d0ff61fe80f5083512b6256815382a6114225dc2a7097614820dcc3fb0f35021e1be80868337261c32e8137833618da068c65d104218da043c691026e230c16285b10cf606e412d8951010e03441c1825705ee144c429829513aa0c7c39b802106e119263478461137506e609b88c3058a16c446981b88b631e2c348856193ba1a3a162c491088a27ec22341b992661e2c284829f0372251c19d86770c4e171c4c041b989521424499878b0ec20a7c313858d0d0606e433886a1040e13ac41641b989521d84316853b0c56176c3138629141a171c2f5858d095214241fd8809116a0f841d182ff05fa16c407d89f306ae018433a84eb084611842aa820b10aa14b40f981d10a6606e416241398922269c223413786fa04dc461813904aa15843d086490d211e862b289ff0276202c039868787060022324c68f08c2275a2b0c8c30f16158433d89e50b870e141c189ff025e00222b0c65d12ce1e2c37c8775136d04e63c58137129a230c09c825b12ce1584342869b0cee1d8410386250b86159449346198a66152417d852c8b871be435484eb0b9515864a888c3027227fc09d895c82731ddc09c867d0cb6) (ReplayFast.packedGroup 6 0x15c42ba8529003a0fe417d83a28927124c225813d026a06ac19b801a8bdb1ae44ea4435884a121c21a873888d711ac4274297852e196206ac0d513110b7616e8308891f123c33745bb822a05ba117c5330a8e14b42dd806b045d179e05d88f88b8707dc24484ce87cb01d41f241f5891207d426745bb8a9e1494035889a8b4703ec31b4541915a0b1a261c161067912fe0fc89b0825713f409544418c7e194c4bc8598880f26bc429890a86570cbc195841887cb093c11c43cf8022023a099c133088d0f2e373801b0a2e072422340f981f20b0a1c8c2dd08ad0d9e0b2856886cb091c3174363877214aa1aec3090b850d660b2825311d61e4a18fc59105ba170a0d1c67f0cfa19ac4428634833b12fc24140cb819603f2077c58d06a502a61b1836708ad016e02d800b01520e14493800706fa0f3c0ce801f01de264c26283090881067601281a304f607b418487b6801b003413d40e583c6079c22c40a980b6002c07280230042249c1e7816b080d024621284a50201016e0488927001602a41be805b0046008414c82bd02d60cf422f846d08d20bcc0ce827304de0f2c08b8517023213fc242823b00ba102418f834d89e61a2a18fc34d0d1e13ac29f851b0c4e17942e38437084a27420cec19d07a50bce1b0835f0b4506761f285851226052e0ce82788157170c37786cb08b1016e048800b070a249c00389a306fa1e340548271029611b42348011061225dc22e80ab01d6038c0a3811504f20a44146805a84e307b4262414b80160244493837d000e02a40a541018a0a11d4261876a8153241c1e481a90a2e09e405486b880fb01f408080f082970c2419840ad88d20d92048c37d05e60e0c00582710a820e140a5800905ee02441ac835f07220f4c18f828d025a02b218fc021057203f424287a906ba117c2368455002213f427f8099046e0c7c3c6865d03fe06fe33883fb037d0e9e33281ff0ce90d7619e85130f4d02461c280090296002c3668091051a02b2048c27100420e1400585410012179c03f85bb0d9a00440a582f7074e12841b0835d07a60e4405487a9090a03f427e80910d260c7c27284e7084217cc30189e903fe19b21d3c27100420e1400585410012179c03f878d0b761b34008814b08ba051c3d3829101fa016e02d84fd01221a4c30a84a5074d179e0b585a30dda08dc1b089968b77002c1c282710012052c17b833d0b22115c3d3835d0a260e421d3c68f074e0a9429f81f30aa307fc32e4541870a12f41c186c100110cc622d845703d61312138c2f3001609c41c285bb02960dc41c1830905ee002422084c50aa215043dc83d1072222e4198444188ba25dc08a8440863f0c7c204c4a50d250c7e34987750f1a1fac28289ed0cda1c1c18f883b0c4d010e3c686a10cea0fec021431f8d42102433a875f0c7d09c64978497063e145c13883d28b93126428b45bb8b76002a021c701008516ee1c283830b75170e22d88e908ad16ee18486cd0011052e1be814a86cb0c242e186d08297002c234814b06ca0cf22c8c36106be115a1b2c3850706271c4ff433d88b20d9422d414b801611a421682f3067a052c2c8433d870a16ec05486e7088e111419e82d70b87271c22d45bb87a61dcc19a8a068b2312442d88a03088915e6012816384a6058a2b7c42b08ed15760ff87cc815b09dc13a80a9015a23644c445518a8209ea2a2c0070ff115061c281a30d0d14fe28286928a5f14bc2a884448a73259c28d452f8892072c222452b84ba1ed2293c5eb0e95138e4dc827889771a3c34889c50c96164433643b38d120ecc31b44b384ba1c220cdc19b0cf5123e1a9865e88c7282434843e787ce1ab2217c6a907c21aaa210c4850a261caa0b1c2b302c50f9e32a84870f210f7e12082430c890e9e32c86790e5e191a1c8c517068a244a1a9c2410e4d09361268995049a1e6c3d241bf8cf206fc323433d888a145c176891280170df4005433b83920512198c1cb02890bfe03b870e83e71d1c28d41b98a72149a0bdc5bb071d021e463879a801706e435181f30d4a10ac259878b0d2a021c005828d02f61a84362848709d60bfc33888f5054a1e5439f81190e690bfe243828d0a0a10ac12886bf043a017408c84370bc217c419886cf0532063c45c4289937e22fa0dcc927010e002c14681b900060f9c2c28131131106e60dc89270016021c146812d067607cc49e828900061e2c37c88d7090a0ae44c48119022622e414c83530c4e179417f433b924e002c043828d025a07cc260878b0372094410e8131022604442c2856f117209e436a88d706720a644d183cf00ba0cf41a68369075a0be41d385c90b8e17b43138967049a1024476833a86a70fec126434d8d321a74304864c86631bfc2b989670ed6274217fc4eb086e118434842898d52194c23287f0849b259c29041f38372021c00589270352000c14688b9025a09e405486b9131225944d941bf83f203b20dcc00b02f6021a0dbc2890516087c09e804d003505ee146814b02f606dc28883e7134226320dbc28d11ae1b9c24d849d015215bc374885103460af407780210ee505ee0a5828d04a227842b2821d13421b9c0548850829712444d080af889602bc223400b8d16002c3484121808216b445580f584060002005c4a9001502fe14287bc801b06fc0d6400b801a189c27b80bf010e)) (q (ReplayFast.packedGroup 6 0xbaa0d6c66310b618f20c5c613036d05c6128880b003e03ac0b8883c830706a413c417f804612f4460417b88da1af20a0c6810a3104b61bc800881bb18fc233862e81a704440b740c9911e1b5c47340b588da0372029c6710f1a229a00cc05306f6006201ac0230579006600c8053006a032200cc15900a6000c14680b501a6006440b8491000a00d410f84ff0e2a1112069c03b00a500661468279133e005400c81c107da235a064c15900a6000c14688a1003200541f68406816b0dec029408391660f5c1f883fd07860f041a580a305a2158c2d7830280a7032414680d311ae1214029805b025a020c10e821f007a015c4f88017057209e413b8479035211ec46c8009016a0ad42bc837f05be102c4ab40b58532046402d814109fa0dfc16f84570169050608c852106fe02d60bf80b50d3e19c435086ab08c2273c38840b582fe1f0449980b50d2e19bc3d1850709521c7a05ac0b50ce619d41eb888f09d605ea05ac70f0c7e18f427588cd0846141c41684a904521c7a041c12d00a6016c06988d7090a0324146820f047e096412884ff0282088c4c4803d13e202d415c827909c609dc23c81a902de0a6422c800906fe1c4c041817f8c821a8c34d870f0ced020e3e0808302ef12a426e40839266189c31485e50b7e157c30380830d1213ac46687c7095205da0a0c28d039623640a088b904f21a140c1800701d2005c15c82bd0906008c191412d825a034c46b849d09220a3402980c913e2267c00388e5026a13fc368412d81920a3416680d311ae1244029805b090a087c443825109fe04d4004837f05be1f043c686e508c6246c12681bf0c4e17ac4a7405381a6235c146812d0dce126c029828b110e1404221839c825b05fc06988d7037a062c0d688d703760dd41bb812d06f217fc27f86fb055e12ea0ddc6b9092e014c17a41ad851a078c08a87af1142014c35c418b83760324146850109fa0874145800f0226236424b81ad03c6062a0dec0d311ae0a3445c827901d206f410f83770b7906f613c80e90a020de41bb85bd11520e720bfc0d311ae00540e083770305034e064828d0a22095c48680d30f0e06f41cd822281a7035408981bd00120c74069817f043e13fc19fc2db08890c7602b801b043e228419f84ff0889095e1f1805a82ff005406988a081930a3412d821f0092087442b805b009a060c0898009037a006c06482570f821e3428f801f035a1ae418e847d094205fc28c84dd0a0e18620bfc6270b7e0a3412d821f009a215c02d80490306087408981bd0192147c00f81ad0d72002400d88d7067e008418e847d098e148427e844507aa095c3e0803d02fd148643a86e111b1147e05884e3057a09da12bc25b043e01240dbc37f0011060e146874c81930a3412d821f009a087442b805b00921d640de801b022600240c187c10dd206dc46c8163035a1ae412b831d08fa128406482770532137629084dd0a3d032606483e501611d6614688b904f20ad405841b7851a096c10f8049009a215c02d821d036e0b3409a813d0dce002446b82ed066e1114234878b101601d4058827710f20a64435847c8dd3096c146885700b6087410f804903061f0402686270b8e1ba40db82cd026a1b9c3f5800905da1114234878b10160174490417f8eb2141c0bf47598d2e1a9c34f83ad141d1ba6146825b10ae016c346825b051a215c374875387ae1a22374c50707ea0a3412d821f0092013410e805b02fe1c143a9888f05321ba405883e50cd91d4e336868b03071bf43808183002105fe31285a50c4e16fc146825b043e00f410e83c3013609e4271827711b205fc3448a0f0d1d05fe12d83ab0fd61bf40bf818311c2025c15e45ff851a087410f85ff11b2014c3a6c919117104b61468259025a25c410f828b0096014c24b88510162007c07481ad11711d2e15782df08b510fe373843f06a9060637e870111c20604008474787ea188a3a0c68f0e7f121c349473d8f561a6239cc50b106d1cd624888288e57071c0fd472786e226a2391c6b90a2d149e0a8851b03e6189c27385268e3f13cc47384030fd11c3e03387df118a20220d0c7410e2102fe00a81a1121101be392806f017e0b220a4c24703f2049427a82a50e0a07fc3a48627124605242f285870aaa0a141438833042e109c41a47098cba0e2431b819b00b61a341eb83f510b5036e28380db0a311c0612d87530fea038c06546e58dca241422d46ff8cfe18d411887df0b1a189c37a46e384a61ed225ac311096a11d236cc7ef0c551b4e33b894309520fd428385188d9715d431f46c98706249c362c16b055d1af61c183850d6b00240b082ae8d571a8427586948b1f163c33780fb0b1e19cc35a83d70eb11a1613c827501d221ea33ec29904ea192614f896e84631efc4b082308c330a9433946118e9a18ea1e7c25b01960f3a305c3bb0dc103be38282a501de189a2fec76112de146a2f7c4ed042917463f2881e8aeb019c27d83b11119122e24585ee8ae301dc49d456b827a006a0dac111055d03de1ed80f682ef1b4c26788d1036a05dc2b5409984aa01441dc88df0a0605fc0c182370ae202621acc46d06b1059643a81650dc611b404485688ae3025c06543258b220c92294c33f07d90fe6029825b0772174404c42fb86ee002a145c21f0516014c0e5801a82b30ddc02d401d82b2) (q (ReplayFast.packedGroup 6 0x464045865d0c9619b40ff81f909ea0a94491881304fa044c33d41498d12022c336868f0c96197434683f50a0e05220fec1ef02ee09540fe82ff0021091627c844d0c8a20341528526822711a436889c702261a143b141fd876e0dd41c082550ae107be1ba8244823b19a4331811d0cc9070e0e183650c61070e124824b0c89045e0f78117038607f215ec16111f90aae321897f0c81091638486888437071c1ba81e5892211142d882c512aa006441341c786fe0dd42378381125200220d1c311122106760f2881905ba06720d0c6a307c21a920ccc6490cfe18ec33086710ba21c120b9c3d7034104f6331888f0cc1048e32c86750c8e04942768212823b121c233873b0c0215cc1fa84dc819f1cbc32d80cf02b2198a067c72f019e0a9c1548467090e1cec30285050c0617cc36788890bca109418886b10b02047409e84370116100c1ba8660823b048c08e8198819f119c243873b0e5e18042b984dd0c1213cc0678660827b07e421284870e7603b430284d51071022e34484eb01161a3a09cc6d90c45033e1fa837d0cc5032e1fd86608117022c4f1408f84b204ec235818d038e04e2045c019011604f4234846f0196002c008825b076e1c040478173102e033c2948492819f013406741738922192413e885302e60cd440a813502ed05ce26d84d509ae11f424084a1031e17f4312859304ca19ea09ec225011504e609d886081c7001c4fe40cb819613fc472408f8c92023a065c1770115023e26a84d7078e14e2045c08b04a2023c47280cb08d211bc0b8880b007201ea065c08b0ab6023e045825101961594047804d00921b9c004828d088a0bb400d408f84a215944b1821f0022144c039857d011e038c1e7407380e60cfc00440cb81160944234846f027206cc0b880cb09fa24aa09cc019011609443f5846908de002c09c82950dce214c10d804908960bb41c3800882731f0426a84d7043a0af421f813d026a0024405805d0356252431385c71241022e00c864909aa135c0d1885f0c4e1634045846f1331022e26b80190c92217c313858d0272096c122813b0a56022c0b9424589aa26620d1c13904b6006423485650fd60b3c37282f90346249c3e041a389aa135c30e86270b8e0e8c345413980321a2426d84d509ae24cc09c864907f61bd4313862b0c5a171c2ed853b07461f8445982f9034611a422d8147048a1d24319835701f61e142a04245847e182a0d1c139003224cc1fd84d70c921bd431385c70346002c2c78636827319c400c867f055618ec499868909ae04e4005885f0f821a7c31583d70bb6184209cc0190cfe0aac23482450d4a12442d88139088a27e42c882d8848b091407d84db09aa135c252887703e618b40a3853b0dd60b1c32781f104b21b6a167c13b08d61b9c2898354859b136426b8489032611da14ec04d05390af6024829d849e087a146c49d11790a2e0a381bc844b05dc1bf89fc81170a2c04582248517214c24d840e84af15ac10e424d88da12ca114c05d0b8106ae00382e10355080e234852e83bb136c26b8267078a15642cb41cb89aa136408041c1800e0aba0dfc2d906c211fa0dec33d08b60abc16b8544837713ac14e821711320844102828710b106de23084ab1356133201ac021006906b623f83610901062e23f848306720c8a0bcc55d0e0905de1c081b682cb0acc43f410b83f2119c0bc40f58772096c0288094810709443be402f88460b9417385eb0a0e13c435b84a903ba155428c810b0c4a16942f983c3078200bc1a8852d0b0616d418a848701da1b3c28681b0808b006432e40418032197400c86890e121a24020805b07aa09741db87b510ea01141fa868c808b016c346839f0a0e011434884f102ee20144d28299087a062a022c04500a713c434840458a0e18942d283c10c4e17ac277868f0d22108c0ee883f0aaa0d4416882050601010602d851500320f543e08053126606ec02086970fa218e407d816480831f040d6804110b618ea020c50709de098427981bd0c4e189431585bf0b8e16942ed80410ffa1dfc1d183c3078222ac19580830f96011407a875c837b13cc453888f05320a9442d81bd04a61e4c2548640837724cc31886630cc203ec27981658836175c2ea85a50ae621c2029c0190cba014c02d83d504c21a243e087eb0d161a340df866c810f09e413a80e90579014e029825d00b60f540b181650fd61a243c587c10d161a44277868d112a021c3ae86270c56017410282030b7e171c2ed873304721dfc3f08147053222ac466800080a7016c1ea805302c61a240dd816584ba05920ddc7c104c21e2c348868b0d1a0114038c4a9114d014e344805b0f1a1f0428883d504c201c433986710cf20114369805308da128423e8457066e23fa022c507075a011427786270c4a18ac2df85c70b4a176c3bf8041115602061e183c10fc20702038c05b0d1a020403886250e2101c60ff84ef00b61e343e083d50b4a06ec120850701de172c1e183c10e9200b406c807105aa04343f641bb84c2016c1ea878d0f82141c36f83ad0ffa0104277877f0b4a07fc2e583c307820b3c19481c10bb2163415181ba83830ff420c80a3069216da0dfc1ff09de13ec28387110342011407786270c4a16b4172806b0b8e1f620dec65910b618ca0ddc5a509de172c1e182cf0146158c2d4852d107e) (ReplayFast.packedGroup 6 0xd6e009835a86931f044d286270b8e1a2c04585550c56176c3f5868907461a341eb83490cba189c2df87c90b590e161d283ad054a123a1c0c3670d1503e614380f886f70a641bd437f884620b21bdc96b11950db6173863086cf0b9c31b402f875a00ba19bc54b066e0c8a175c23b05d608da1b2c14d02ae19520f6c3d70d29067649b82bb03da06721afc01f00420c14043435b8b720c521abc01101510a362d8828d092211144fc833512aa1e1c4d7430991ee11720bfc17705be0c241af85cd02fd0d06237834086ab0b8c1ce434b831e04543b2826486930db41f9841880c303dc03084ac867f14cc2a184be867b23bc4b94323800e0c8a03cc5190a3601e430c41bf8b62124421d8445037e1202090c62b0bb6189c2e385bf0efe0eb43f0812083cb11a40f2400381d2000a191c47f09020d841914303860613420f4c2750d0a021c0f48458860b268c13a4131826221520f0c3050e3207841b3433986ea0de436280f486571a8427686608653095416c4325889204443fc431f90561d1a071c6930c961a3c34587410cda197421284fb01c5037e03280de8153096c1dc83f901510c7605c8548863711a422243178a0a1294444407180e21d0c35b42458cce191423286670cb20f7c122430588da1bda179c86901ea152c0d482f31346009449686ec860718840d84301880a01941d242ff85521002073c7450e1500de01b80e7000500de01b80e700090bd6219886480ff020c03f40fd84a2020c1dc8051002202541fc875500ea03f2176c0f504a205ac11b86d505d703ac03d42c588d20b1203bc3b700ed0b9e3ef870707620fec3cf402f87ea0f5c23080710c4e16fc017838c815f27e405742d98772140a16bc7bb026a03d2167c46703f21c9405d85e70a9e122c3b6422f89f608ba0d2c4f90349011e276804680ef031403b40e389da038a0dcc4ef037104b61cf812c857b0eb438141b7884606da0f9c4f503e50a56211856084e313e44a7424989ea0fba038c4f100e1088e10386c6843f10ac25a420389e61eb20e6c37d0d91070e23088b481c3012c07041b189e6229a058c3770ef9012e1e489268013012c00440498092002201dc03b001100ce0198008807300e40044005800a02c2001c003016101ee001807a833712440d6417b8c5e20bc31a41798a32188c4a94149854a1962098c6a308ca193a096c9310cda0e9408bc0670c6d03d61bd812c80f3100c152867080ef01dc12a801100f21c0449d40e186f20fa43c3849911e6067c0d6832280ff004407a825b07721d54070837b06ea01fa082c50702f1039614a821e809f013c39140e383fe049440140d58436010a062c25500ee1c340bb40ad8b4e16ac2bf854f002606c41fb881c8153014442e4091940218cc124865880af0ddc02b40838772097443a4057870a0e0c1be800b08da1ad2021c3770086161402b82930105015e02b837700b6066c34440578086161402b829306ee020e1c1838501aa04c4004405786ee002c02d805706fa020c23486c881071a24349834d0d1e1294212889f0cb9015e1bb800b089a016c29f805702ea093434987770cba19ec324878d0cda21dc313858d116e18942c98587011609fc3a882650106041202bc9e709ea19b2021c3770086015c1be82550016016c1c18385001205ac11d823700ea24dc184827112ed015e1be8056810719243c6808b084a1f34041405786ee002c0bd878d06ee002c02d808b00ae11a433d80911025015e32480568123038c493408390ee25b202bc68f0d2619b432584f50c11010e1c283770016016c02b846900861b9c1e58517088e272c3c1404386ee002c02b84690086016c0458083124e001c04880a9067a0f4c0a3816b138e0df406280c70f1a1924111881303861bfc335409186fa0ddc0058057124e001c056408386ee10b202bc3770016010c02d805701060ae428b80c707a60ea41be8383081a00244c887810dda1e3415e898481070ddc02d80570016010c1be8083131e02441c1898500121e34376893f0575020e1bb800b08da016c1be8091124e130c0b084c511f9015e02b8017057226ba02bc68706ee015c005837d0106087c11184ff02220702041c37700ae010c48b801b06ee001c17b80828123007c20687368107144c1bb805b068a0dc4010835b0e6d010e1bb800b00b6073428b80910292005c18d878300ae002403e83350406010a03ec2590d5d010e1bb800b0122052418b831b00120cc417c81cd0a2e016c3c1837d12660f441e6801704fa0c3429f80830f1a0adc03e802501ca05a408b84a10bfa010c312862d0be614ec4448615051102461bb800b00b611a404882cf0e7e277a167c091039a13fc1bb800b08d211b428b827d00b614fc4d7829506360c5c02b800904420df4088877d061211743c684a10c2a17f4316853b0882121c1444091839a13fc1bb800b08d211b428b827d061a016c29f82cf135e0a5418d831700ae0024110837d02221df4184845d0f1a192425085fd0c5a14ec3498091088107361bb800b067205242368469093e073427f89d3059f0ddc02d898509e60df4345414982920e44192424b860a115a0a4c361098a270400f831e81df13d4077411383de07f41db837506fa0e041bf817702261a3432e864b07ea1a44336850711e207fc3ff411382921b8411f84690da2))))) (q (q (q (ReplayFast.packedGroup 6 0x22c027c05106ae01f407a403180c201a4006808b006211cc02782a9054e0ddc06e83f50d1e034426c84d509ae13b4333880d0a32189c31485eb0c0e113c400835105a20ea418a40698032261a030c39b009e0034018806909aa135c34884a90a36189c06884d90bd6113c13582d106a218a430386250b4a006433d84730f82018431e863f013a2074400828106b50186034804f001a135426b86910952146c31380d109b217ac13587c108a2051c2e380190cf6018434583b1015e1a34114871e815f0ec4096406189aa135c254851b0c5a14ec37580fb01a2136431385eb089e0b441a8862b0bb618a430386530ca2193c400809d0762037c14080610e3d027606884db09b2135426b86270c4a17ac2c98451089e0994133835105a2075408480a1013e1aca034c00d077d00c6135804308120034027868f09da197400c867b0e7e034426b87c112d2189c34786290c0e200431285f30b4a164c2e3862b09b6136426a868d0d26133c2668313062220742e184770a8e22b4286868b032e149404f841300d22044018400d809e034418684d706420e6c13587c1015e057420480d512d2189c314858d0c0e0034242865d0d1a1a4c18983110e761a2c348864b0bc61b8c336400d89ae02bc135804f061a0e6c04587c102ba25a4316853b0c52181c31385eb0642145c1ea83e90f0e06bc0a8813309ae013c3e089690c4a169431385eb0b1a1304204840b01a20c3426c865d06e61a2c34686910d2612e424a80850786178c17c809b013a19b41b4867b09c600320a8c46f09fe1974027840901a2136426a869108a2192c0a38151048e07e40a7866d09a208dc14c85e682bb022c248881709021e1c0cf80f4815f09ac186839b015e13f406a849102b9035604583b907561f0402780d109b2135426b840912d2189c314862b0b8e17ac30385db0d1a1a44345869306260c4418788e70b8618dc1808060815f09f4135830d0736022c3e0832109b6135426b8513015e11bc06a873508fa120427f82f10942063c28c891301ea189433d85930696192413240d5815e09ac1cd87c10642013c068865d081211bc13e84d909aa135c27f89690c4e18b42f5853b0d221144325814702a2091c0fc866d0eca0b02057c51304d60c341cd808b0f820c8402784d702ba25a432e80af0c5a1b8c194853b01aa05ea057c4d704d60e6c3e0804f09aa269431385eb06420344057815282bb25d424085b106da228a0a9c3810cd902be29581bf0cda09c4348409d861e0c4c06884d909aa027c3ed809d034612dc0a940a9892202ba027c0a9009e11a41df411780a206cc07a40a9809e11b4045801109b6135426b8019015209ac17686150c9219b41cd87c10c3a189c2c6822d022e24720a4c1110441007e011801f06b904be32984ed0c89021e1958087043613b4173863e81bb198c27686a6809f022c19c804e810f19d42768658809f022c1ba804f0e96051c0b083b906ee021c26d84d70c2a037432e84ed0fae1d2433a40dd81160dd402780f50e9604441cb85010441013e045837506ee021c06884d50a060a0c11f815d01ba013c00c825b0cf619243e2891d0c4e18b42c6853b1282088c118863d0c5e051c0a685cf03f2116414084a10bce0c0a070c6a70d9619d2027c15d0a0608fc045828306ea0ddc1bc84db04be013c3538675025e0702027c08b01ea135426b84ed0292191428e860903f218b4334853b01c20b041ce827d009d0576045812386ea058206ec08b0732140c11f828306ea03d4043830d09aa135c06e851704fa1d2c0a38115090224d431385870b1a048c00c825b0c9208c4336412389b6219c09140dd81160de445440878116136c26a84d706420e6c06e833901ea0dd41ca874b02c205a408a8503028e04440df823f088e102403c85130c5a19f4043853b03e60a5c33d40dd81160374224412f828e0aba06ec37506f20ab206ac91305e21112068c0dd064204bc33d808b01ba03541b1837509aa0e6c3e086230c5a14ec068412f8116117c06e80d506c6003c097816304a615a40af80f4825f0c3422f80dd06da102404580d506ea0e6c3e0840b09b2135c16686250be603d41bc8161025e0c2c2608449088e0bc4242851306e61a4c1b4847702ba063c1af436d811612442a580f4859b022c1ba84d509ae05844d2421b8cb20db433040d58116117c06e80d508c6086c1da82cd0a0505ee33d829f104205ea10dc08b0672097a06ac08b08be037426d84d706520b6411f80d5073e118c1fd81bd028e1d2433640d58cba022c06a845f065219b206ac68b0c9607e422f808b054a0b6411f80dd09b6135426b821b01aa1024349868d0ed607cc316814d0a7603e439282c1050a068a06ec0dd077f1a3c276865c81bb022c1ba80dc83c3119c30740dd88be022c34780dd07721184389800f04b218dc345869105ce078433640dd8d1e117c28186dd0df6096c1e483bf01b90f26233864e877f119c1738646875316cc35841c18e221d14433416181ea05840e042cd837a0e5419242ad855e044407a426b86ea022a02ac05501e901a618782cd0a1a0efc26d84d70a8e0ab41358195032e153c034852486430b5c04540258856141425484f10642146431386250bd617cc22783510c3d003601282b500190dee278823b0472051c1bd439b86ee022a1c8c3b90c81) (ReplayFast.packedGroup 6 0x6a00bc01705220dcc1b4830d05c20f0401d83d501ad00e63f5803905be0b840448075061223dc11a847d067a125c4ab408980ba141c345889711f61c7c07584a104ee1b0c23e407380820054238406f835a1b0c13c404181da006400a805b070e06fc24884ff08d221f411d803905c20b6c39a401580b6094c0b1801900820d64037816509fa01cc0e384b3001e02243918517002a1cac0a14089851e07140a1407380820d6402d87c100de059427e801902c6094c1dd8073047204b424888a5088901ce044856902be08d43d881fb02861244039416586b2016c12987b501da1f043f5812d00ba1a3434881618a0e12a438f868a825b094c3998239028e0a6434788cd0d2103b600c81fc80df022c3468507003201bc21881c70f821e2c4b486890d1a141c1eb80b680030bf4000406f81161a3428383f5025a1a6434e869b0e7a11843cd84f107c203b421a86270c4a18a40e881f70bca16942f9860711a201ba096c01903fa04b20adc019025a03140f7412d88120064130838901161a3428387c10fd61a2c38f84f30362189c31281510b7e171c2d2820307ae02dc1d083c307820b943e5865c810b1be402187c10f1614fc40286250be6021407a80f704fa18b429d8409031e04541368237047e094c12a84410d9e0a2207bc4090a7e010c28b848501ee063c23b869281ef05ec13a4085806603d202ac0f7077a006400283750f821e2c02a85070a32189c2f583db0d1e0efc32e868b0d22122c21180850aaa2104102852481ef0f541de8003000a0dd43c587c10d16015428385190c52181c266841301661a3c348871f04a6058202ac4a90d2100161ac80f68007141c1de8019000600141ba8156800b145c1488913051e102400c86250c5204942f9860706ea058c34984cd0f8207141b5800501061be43c5868f0cba11d42768435061a0b8c1a2400584a6003c1ac81430f160154347865d09fa13b41aa84348007102428383bd00320dd40ab8625024a17cc349800306b21be421082990259000e1ba87c10a260ae4204801901060ee437c878b0d1e197423b842109da10d40c782b505c609e41ce80030009055e1de84090a0e06c420487c112d20d644f6412d8c52181c20484cf03e2189c2f2800f0d26045c092835904a61be434784370232061407a41258c52181c059410b894e137a068c287042900ae45684ce804f00ac01340c3849e214c14e825680670fac01940a5884e0292060c1e703d6059413a812d047902f6240847f12b20d8447440b98dd6098c3f940af86ee1a32037c21f0159018e0ab82a1045500fe3c580af1285004e354803f02ea0784092824709da0f54208841700261214264851704fa25f42cf859b0b0e15cc10984e11121004e20b832d03f20494123817500c6030c14280130b5601bc2cf8605058e1e440ed82a90f7901be092824709da17942c3879708720e2c0dd406392fa211c2cf403f83f21aa40ba81e1024a091c1ea806f007e1624303853709a21db40e984850666123428b84cb04fa25f425782a9017a152201fc06f00c607e4354817503c2049412384ed07aa02e426980d10c0a0b8c19785e5108e10dc061828509ce10a421382f50a66085c296869b007a00fc1c8839c81730494123817509da0f542428333091a0304302857b0216145c13e81d7017103060fc8125048e05d41ea84d10eda0ccc24680c0817325f4108888b0172056c10c85328183121428b84cb04fa076c4be8211095e0aa418e406f83f21aa40ba81e1024a091c27683d50b3e16842cd857b0b0e181c2b9810b09a21db40ec84850666123428b827d0426138410884af09ca030417f854880c71aa40ba81e1024a13b41ea806300de167c2d085870c0e1d44398876c80df1aa40ba81e100c607e412383d50e4a01bc2c4860709a21db415284ca80df1aa40ba81e100c607fc11381f9024a13b41ea88830ea209f40618517090a134c06889430c020cbc15281950ae60ffc2a4406383f2091c03785a10c0e167c2c383d5024a13b403187510e621e42031c4c9069e13b4092832d03fe091c0fc85e50af6161c2c68847109a10dc21c817d03a6085c44180c3084e0ba43de833f00c62122037c4170592030c0374195848e04941b282a1021615dc45b41938dae080a0c6c59105b906260ce892702d620f2013c027045904d609a81b3089600f41c9417b800609e20b4c66d0d22192c4a5869281c3038435040b78d16048432e40a98016016c0544029805202dc0514167822a062a054c4910152255418d416180ba0dea0aec5f10a7a11d423b820b06260c3c0c986ba81b713cc2e285c70dbe189c1c6838f05ca036a0a8c6250b4a189c2df83dd071e02dc1e1414d896205340f940e781ce185a0a5c6c101e900d601a818a827713e423084230b961534274860d0bd2180c2fb81d10ab21e740db85c3015904ce0f185ba825b031c01b4117801a072a059c73b0c9500ce1f4878707c6244c059814a800b001401940ad8a16128c30f856f1002133c056884281ef006417980f5093205ac06ec1a91191035627a82ff0fca1c92068c76d109610e2057c3b70dc60dd403b408f827611bc12c8189031a077c04781c50e5a059a04ec9390ece1a9203ec1b5088d01a640e856701ed01860ca819303450026004817111f500c612d8116801b003401883bf00a3)) (q (ReplayFast.packedGroup 6 0x1a34009801512620a9442f8625008a07fc20480250d26045c39c402580321974242800700861a3400a80130a7e000c33682a510be18b429d86250b4a189c2c687c1126209840ff88b7005205541ea81a50a2e09f420a82c2802b0dd40098691002a007e001866d09f2001c00c80130a7e022c37c82a50cba157429c4015838e007c1ba805b0d1a004c003853f000619b400c869109f219740ff808b0d120aac1eb81b9002a10ac32b401f876e14ac00c8112802b022c32e81ff10de1a4a009c025003200d42428015002611a4001831b05de0dd403e81bd003e05ba00ac015006a121400c80070a7e000c33682610086145c20489eb0d1a0f541fa84f50a3218942d28028802b004c1ba8025002a001c01b845f000614fc00c80e2802b001c01a80370026000c33684f50a7e1024021868d004a00641fa85190c5a14ec13e8375002a0b6411f82a5058225e40fc8041890e195a01bc035090a0064012801308d20c6c22382ef039204fc1ba807c806b00d42348013003200941ba874b064a0bc40018133122607a2014c3c1001a00a201ac03502b21a3201ac0030cda13d40038409004a14fc38983f5024a1462019c5a308350096009846d02450056001866d0122001c20480430f1a14fc03c86270b1a086c0ff88670c5a14ec31285f30b8e161c346808701c200542ba8555084a190a00ac1ff0d4a18ec3678317054a220407c82b103aa068a009c68900b60064001866d09ea1a341eb83f50069001e0038177002a0064009805b0d1a000c336802500660f5428b827d0a0e0a94382862d0a76008c1ef82c103f20f5c326402382ea1a340f6866d09f6141c38286270b8e16341c2806b00da18b429d858701160f5c32f81ff0ea2090408288db0046041c0eb87eb003900d602d868d0116000c336826100521972019c033004a004c02d868d0116000c33682610f1a00a628381ff04821c1407781050e92189c312810d0b0e16941e183c1005a036416a852d0ac600a406880a280670094009805b00321a340458473000619b4130865f0cc20eb41528507027a005c06481730c4a18ac0a8806b059616942ed8080804b004c02d87c08047113401940158d86000c00a84790d090056003817709220064009805b000600940118014804b12440038013004a069c00c805b000605dc00ac68d011619b400a803303fe0e9c32f8661005e199a00ac66d002a0be43f5868b054a005a019c68d0a0e19b427a8348804b004c02d818b05c2120a00ac87308ad001e009805b0006001c0d480250d861ae43ab8183014e0052012c01300b61a341fa801300b61a340d48507000619b427a854b061a06b446a8387003210f431285a5078a026c4c98945098e07bc12681128027000c009802509420dd41bb868d01ea1d5c4c980c701361ae43c682830a96141c03c830d10361892012c0130295006e2ab83a48027004c139837706f203a4001801590f600d2009c299000619b41bb868d003203d40d4818306ea004c00a83230a9623544a281ad066a12843c685070f82131c291831b0c4e163400d8059028e236c32e401b86ea001c46e401581ea1b0c0c1401383520d0c19b4003802a0ddc00a80f500321a3428380150066004c001828306ea001401b80250352066c00d8798804b1024012865c806f094c1b182ea804b25a431385eb0c5a14ec314860708c601cc34880250c96095412381f9029e08dc34984d1053207d42f340258166192c24281f90a2e18dc13e8598800b11a419c4003802a00643468003000a0dd41ac87130e820102001c013002a00cc3468507004a0dd4129878b0f8208dc175808513460ca4312845f0b4a000c0d480550e9e01ba001c0150e82000a012c013002a00cc00c868d04c201641fa80250d5200dc32a4059819a0cec2e48144806f102406786ac804b004c00c868d0a0e13c404280590676033401b86250b1618a430385f30b4a01d40818015071201c4322812f0ca6070c32b8487004a042c056843480b318942f980150066006428b80590932037201bc29104de00dc11e4085887a2012038c013003201c40c1833b019901c600c868d0a0e102440286250c5a17cc29d805904fa0a44038827b05321f8c08e4071802a0dd404240598df200540198517057203da009c0190d1a141c00a814702d604540af828306ea1e2c02c807500e210f405e86250c52121436185a50c0e1d5c0c182350466026c1e183c5061a120c250801306f625ea009c66700261952038c0750a0e10244b4842f034218a4038860707cd01d60f086a908ca194a039c78b08c602743484059802a0dd42058115022205ac0038059122a1304185851309360c141b9832706d1016600a849101ea06a405e4041881204940ab401b8036131a00ac68901da0054204853f0032016c346808b07ae01043e0878b0a321a44345802f016d010600a805b02b5005607680150082016c01dc68d0073022c345868f0d1200bc348401b8566030200ac04101da00543f5805b00321a343e0868b0ea6022c344868d0d1e197406d885b11ce18dc02e898a802b016c07680150d1a0a6415a80ab097a1fac22b82f90d16005e0c9888e802b03b403980150022016c1c380190d1a13fc27e87c10816141c01c823b0472114c22a8299056a1bbc05f811b0d16016407f888f0c4a169400b86b90632) (ReplayFast.packedGroup 6 0x1e330864f0d42174c418400180220024005868d0ea60044004800b0d1a022c0098409000e14fc001867b001e1bf434487eb00761f043c581410d220a7c09c81610862189c312869306de1a2c2df8739057a0e84105820d0001003e008800f08be0024005868d0116004c003853f000619ec348869302d201dc3f586bf00ba0582007c46f0022002400580130df21a340458007000619ec00f83f5049219b2004c04f000f004400383750049001e00980110f16000c29f8007002e252431486070c4e17ac20480570d1a003c34886370d1e1a2c3a08461036e0ec4004400f800e0964007846f0aca023a00bc0430f81002637c81750a7e083c001867b07f613dc3b482fd0c6e1a4c34780fb00d2002400688890bf217ec2f985db01be180c20f802a80130024105820d0a6205742b685e10c0210dc2e181288013006c2aa80650bea005a003c0090026010c3468011081214fc4a183f500420dd4003400980221a4400980430d1a00c4008846305ae0022018c0130812010c008805300410026009840904a2004437c853f00060fd427881790c4e17ac22881470daa20f4075837500f60022009c0110062004c012c00b0d1a000c33d803307ea0ecc28783d70d3618e414f84f101f60094378851c8067002c34683f50766000c33d850f0d2213c40bc862b0bb600ca018c37500221a44018801302a6000c12c83410506261c34788cd028e0bac07a4031802600440a982d704a211c40048503072e052417540078006192430a80070e8a1d6a009c01300621a24001867b0022004c0188491081e02a4284803f0d1a0fd40bc86250b4a189c2c685bf0116096c1eb813507822664186895b0185004e001867b0022004c17d868d07ea007c3368051049200a634884230d1d007e00882fb0d1a060404c80388027096c00880030026007c17d835700820e1c35c887d02e2272441e401f8006192400880130f1619ec28483c710bd004e00980118006004400f84a1081200a4236803508d2096c062837d0cda1924346868109ea0fd43e286250b2600dc4848041809a039201bc0030cf619b4103818f11b2099413e821c806b004400f8029094210241ba84fd09fe0df434683b30116000c33d850907ea1a241eb80330bb2175c2df85a5071e0f0401e830d04421484241402989421024001872904961164183837d02ce05fa00fc011003e11a416b822480431a341fa83b30006050431585db0d120f5c019401f8022000c33d801f0116008437e824d018a117c33681cf0c4a18a42d2860701660df4346868907ae0fd428483c30492207434780a110c6122a010c011003e0ecc001867b06fa1a341fa868907ae00cc2ea85730e35007e1ba8010802f11dc030847480231a2c1cf801f002224cc001867b00421a3428783fb07760ebc34483d70066175c2ef85a50a760f0c31b80b90c950046279801f073e1fac12d80210d1a022c1fd80030cf6004433686490f86092400b80c90c4e189431582d305f20174035806d0b1a164c2ed802501e600d422d81470ef200a41988347057e00dc1b783d9113900de103850f0f1e0994087852d0fb606442a9402984b60084346801f073e1fac00180110c92032402e83fb0cf61f0c31585db004a03cc01a86250b26189c2c6801705f219b415b840b005100d6236812a805303cc001867b0e96115c0a384bd11d21de4078809b057e1e3a012c7530835004600f839f0fd6096c001867b00421a34287838706b20044012840903621c7c313805d0b8e1b542be820302da24dc15d82f9012e13f4198402586b2096c00181e50bba013402486b905c206ac4fc82930e59008600f839f00060094014802100860d640e68189002213f404b83e480430fec27980030cf61f0c31486070c4e171c00f839f00521fac0128043058a249c025838307460e9417b82f900ba1b340088713006a13f408d8095004201341b885ec806b249c36680430096140c3a587170e52115c06980b3097a023424287268053007c01284f307f6000c33d80b10f8618ac2ed86250b26189c2e3858d073e007c49984f3077a022c1fd80030cf619b434183a5110a1f84459824900d60294021863f08d20a32012c4f301160fec1cf80030cf608fc12c825b04a224cc33686490f86081c07386270c5618b43d1806700da16fc2c685c70bb614ec1d1862f10da09243f082090b9e0b4c140822e803f0094336801f06cd009600f839f05d9007e07e807e80330ec431b40098bba0024405401589ea204a009c4710df9001e001867b0cda081c457861704d21672001c02900060094218801e800700640128431000e004c02b868d002a102401483890a7e000c33683bf0d2600d432e4015804a001c39f4013800e10240148013004a1dc42188003002a24c429f866d03c200dc00c89eb03fe13b429a8040806f001c2048007004a00a4001866d052a195c1c484310a7e010c00c868d0c8a04bc01ac1ff027500960098003002a24c4003853f0086006401283490032000c2a8866c804b005400980070a7e000c33682a510be18b429d86270bd6163402187c10d1a1024498804503fe22dc1a98241004a1a8c35086a50262018c0aa842b01f20d8c31d87b3056203ec02f827d050a1c743de81010de61072012c0030cda011412080250053004c3484025800619b4003853f0086))) (q (q (ReplayFast.packedGroup 4 0x1ddc336867b0c921e340088509001a0cac09783fb0e16090c0fc814d0fee18a431680d50cca181c29d84670b9e02ec14087bd119e0b3a006c0030cf614240078001000a1ddc33683df001a032c122874908d20a2a006c01306ee1a34001867b04fe0004002866d07be00440068509001e1e34324877707ea1d1c0e080ef0fee077431386250c5a00b4327809f0b8e164c2d2853b04ca0f0439081d70212105400ac1a50039004e0458010801f00143368001000619ec1ba808b001e13e440981c7000619ec1ba800f089a002c346850f000a19b427c808b00021ddc1fa875b0c4e00a42aa400f8d220dd4045800f0023001433680010006005433d400f80021974001867b000a0dd4324824d026e1a22002c005000207f2002c0050d12003c3c5800f0d221a2c002800f00161a34001867b0012022c1fd83d70a1e188c0178120801f001404583590002000c33d834d10250026000865c800b0004002865c800f142414f87e6800b000c33d8201000e0014000800906c60ddc346868b130e0efc1bf868e801300141ac80af000619ec3c5831f0c6d001e00283590002199c002800706b2000c33d85090d4619044c189f4800f020c3484005800a0004001867b0a120a7c42f862d0a761974417864a800b0014001867b0002001c27983bf1025) (ReplayFast.packedGroup 3 0x4642f7803d09ea0034007825d0126061c1d583b908da04e4005802280271a3c002866d000619ec00a861b0026189a00ac00f0f82005c1bb80a88027001433680090482000400187770b1a219c0a38587002a19ec13f829b001a003c008861b033218b4009853b11250056002866d09ea002412080030cf609fc14d800d02ea00043bb801107f61c2c07386270c4a18b4036806b0e92161c2c9853b028e075c13282c1021207c400980190b8e005200dc70b0c5a14ec120827f03ae189c2e380e700d601b427a829b12660052009c46f000619ec12e8363030e022c08c876e8023000c284867a801b003c0008003000a)) (q (ReplayFast.packedGroup 2 0x13b4001867b04fe161c3b7811f0536163427a80010eee17bc0138867001a05d400783fb000e1c2c312862d0a7603e4005801b0712011c21387d48017001433680090482000c33d829b04fe1c2c316853b058207c439080f30b0e004c276876f024e163415180010eee219c0eb80f90f7a0fec0a3861700ba) (q (ReplayFast.packedGroup 1 0xc33d827f0536003c0008777002213d400984ed000e1654313826510be1d840c780b509421024394818d0905001e007868b0012004c002866d0482) (ReplayFast.packedGroup 0 0x2866d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821197 : (runProg 6 (evenMask 217) (s1821197,get4 s1821197 0) p1821197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h36 h48 h56 h60 h62 h100 h105 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u126 := (R (R (R Z4111 u36 36) u62 62) u100 100)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u32 := (R (R (R Z4090 u36 36) u96 96) u100 100)
  have u63 := (R (R (R Z4112 u36 36) u100 100) u127 127)
  have good : Claims4 f s1821197 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z1223 57),(R u63 (R u48 Z2392 48) 63),Z3826⟩,⟨Z527,(R u32 Z1483 32),(R (R Z2751 u113 113) u125 125),Z4081⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R Z1768 u3 3) u36 36),(R u128 (R u124 Z3097 124) 128),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨Z987,(R u121 (R u105 Z2106 105) 121),Z3519,Z987⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1319 u89 89) u122 122),(R (R u48 Z2461 48) u64 64),Z3880⟩,⟨Z599,(R u32 Z1539 32),Z2806,Z4125⟩,⟨Z856,Z1892,(R (R u63 Z3236 63) u64 64),Z856⟩,⟨Z1039,Z2179,Z3617,Z1039⟩⟩,⟨⟨Z431,(R u32 Z1376 32),Z2583,Z4026⟩,⟨(R u6 Z651 6),(R (R u32 Z1609 32) u64 64),(R (R Z2853 u120 120) u127 127),(R u6 Z651 6)⟩,⟨(R Z894 u66 66),(R u70 Z1950 70),Z3352,(R Z894 u66 66)⟩,⟨(R u70 Z1093 70),(R Z2297 u41 41),Z3713,(R u70 Z1093 70)⟩⟩,⟨⟨Z478,Z1428,(R u56 Z2648 56),Z4053⟩,⟨(R u71 Z717 71),(R u105 (R u65 Z1684 65) 105),(R u57 Z2922 57),(R u71 Z717 71)⟩,⟨Z928,(R u71 Z2000 71),Z3443,Z928⟩,⟨(R u71 Z1146 71),(R u48 Z2342 48),Z3775,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1231 57),Z2419,Z3830⟩,⟨Z562,Z1512,(R u56 Z2757 56),(R (R Z4102 u36 36) u100 100)⟩,⟨(R u1 Z804 1),(R (R Z1794 u67 67) u100 100),(R u63 (R u57 Z3118 57) 63),(R u1 Z804 1)⟩,⟨Z1001,Z2117,Z3568,Z1001⟩⟩,⟨⟨(R u1 Z373 1),Z1336,(R u57 Z2497 57),Z3884⟩,⟨Z616,(R u63 (R u32 Z1544 32) 63),(R u63 (R u56 Z2811 56) 63),Z4147⟩,⟨(R Z866 u2 2),(R u6 Z1912 6),Z3319,(R Z866 u2 2)⟩,⟨Z1048,(R u105 Z2209 105),Z3635,Z1048⟩⟩,⟨⟨Z450,(R u32 Z1387 32),(R (R Z2591 u113 113) u122 122),Z4034⟩,⟨(R u70 Z668 70),(R (R u32 Z1613 32) u64 64),(R u56 Z2862 56),(R u70 Z668 70)⟩,⟨Z900,(R u7 Z1962 7),Z3373,Z900⟩,⟨(R u70 Z1100 70),(R u105 Z2307 105),Z3721,(R u70 Z1100 70)⟩⟩,⟨⟨Z487,Z1453,(R u124 Z2675 124),Z4058⟩,⟨(R u71 Z726 71),(R (R Z1715 u2 2) u36 36),(R u57 (R Z2929 u41 41) 57),(R u71 Z726 71)⟩,⟨Z937,Z2005,Z3488,Z937⟩,⟨(R u71 Z1153 71),(R u126 Z2372 126),Z3786,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1290,(R u48 Z2437 48),Z3837⟩,⟨Z575,(R u126 Z1517 126),(R u126 Z2784 126),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u65 Z821 65),Z1866,(R u128 (R u126 Z3198 126) 128),(R u65 Z821 65)⟩,⟨Z1006,(R Z2141 u41 41),Z3579,Z1006⟩⟩,⟨⟨(R Z391 u41 41),Z1347,Z2541,Z4016⟩,⟨(R Z628 u69 69),(R u63 Z1553 63),(R u63 (R u56 Z2815 56) 63),(R Z628 u69 69)⟩,⟨Z876,(R u6 Z1924 6),Z3325,Z876⟩,⟨(R u6 Z1060 6),(R u48 Z2230 48),Z3651,(R u6 Z1060 6)⟩⟩,⟨⟨Z463,(R u124 Z1405 124),Z2616,Z4039⟩,⟨(R u70 Z676 70),(R u1 Z1653 1),(R (R u56 Z2884 56) u64 64),(R u70 Z676 70)⟩,⟨Z907,(R u7 Z1971 7),Z3384,Z907⟩,⟨(R u7 Z1116 7),(R u105 Z2320 105),Z3739,(R u7 Z1116 7)⟩⟩,⟨⟨(R Z496 u3 3),Z1462,(R (R Z2696 u100 100) u120 120),Z4067⟩,⟨Z735,Z1736,(R u63 (R u57 Z3010 57) 63),Z735⟩,⟨(R Z947 u67 67),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z3500,(R Z947 u67 67)⟩,⟨Z1163,(R u48 Z2383 48),Z3801,Z1163⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1295,(R (R u48 Z2456 48) u64 64),Z3861⟩,⟨Z579,Z1534,(R u126 Z2788 126),Z4116⟩,⟨Z845,Z1881,(R (R u63 Z3232 63) u64 64),Z845⟩,⟨(R Z1025 u5 5),(R u105 Z2148 105),Z3613,(R Z1025 u5 5)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R (R Z1371 u89 89) u123 123),Z2564,Z4021⟩,⟨(R u6 Z644 6),(R (R Z1583 u96 96) u127 127),(R u63 Z2823 63),(R u6 Z644 6)⟩,⟨Z884,(R u70 Z1941 70),Z3337,Z884⟩,⟨(R u6 Z1077 6),(R u124 Z2265 124),Z3670,(R u6 Z1077 6)⟩⟩,⟨⟨(R Z471 u66 66),(R u124 Z1416 124),(R (R Z2642 u113 113) u123 123),Z4048⟩,⟨(R u7 Z697 7),(R u65 Z1673 65),(R u57 Z2916 57),(R u7 Z697 7)⟩,⟨(R Z921 u3 3),(R u71 Z1991 71),Z3408,(R Z921 u3 3)⟩,⟨(R u7 Z1129 7),(R u48 Z2331 48),Z3760,(R u7 Z1129 7)⟩⟩,⟨⟨Z516,(R (R Z1479 u89 89) u125 125),Z2730,Z4072⟩,⟨(R u48 (R u32 Z755 32) 48),Z1746,(R u57 Z3014 57),(R u48 (R u32 Z755 32) 48)⟩,⟨Z973,(R u121 (R u105 Z2098 105) 121),Z3509,Z973⟩,⟨(R u56 (R u32 Z1181 32) 56),(R u48 Z2387 48),Z3808,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1225 57),(R u63 Z2394 63),Z3827⟩,⟨Z550,Z1486,(R (R Z2752 u113 113) u125 125),Z4083⟩,⟨Z792,(R (R Z1769 u3 3) u36 36),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z792⟩,⟨Z993,(R u121 (R u105 Z2107 105) 121),Z3521,Z993⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1320 u89 89) u122 122),(R u57 Z2490 57),Z3881⟩,⟨(R Z601 u5 5),(R u32 Z1540 32),(R u56 Z2807 56),Z4126⟩,⟨Z858,(R Z1900 u69 69),(R u63 Z3237 63),Z858⟩,⟨Z1041,(R Z2191 u41 41),Z3619,Z1041⟩⟩,⟨⟨Z437,(R u32 Z1380 32),Z2586,Z4027⟩,⟨(R u6 Z653 6),(R (R u32 Z1610 32) u64 64),(R (R Z2854 u120 120) u127 127),(R u6 Z653 6)⟩,⟨(R Z896 u66 66),(R u70 Z1951 70),Z3353,(R Z896 u66 66)⟩,⟨(R u70 Z1095 70),(R Z2299 u41 41),Z3716,(R u70 Z1095 70)⟩⟩,⟨⟨Z480,Z1431,Z2651,Z4054⟩,⟨(R u71 Z720 71),Z1693,(R u57 Z2923 57),(R u71 Z720 71)⟩,⟨Z929,(R u71 Z2002 71),Z3445,Z929⟩,⟨(R u71 Z1148 71),(R u126 Z2361 126),Z3776,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u57 Z1234 57),(R (R Z2429 u112 112) u127 127),Z3831⟩,⟨Z568,Z1513,(R u56 Z2765 56),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u1 Z806 1),(R (R Z1796 u67 67) u100 100),(R u57 Z3122 57),(R u1 Z806 1)⟩,⟨Z1002,Z2135,Z3572,Z1002⟩⟩,⟨⟨(R u1 Z376 1),Z1344,(R u57 Z2499 57),Z3885⟩,⟨Z622,(R u63 Z1547 63),(R u56 Z2812 56),Z4148⟩,⟨(R Z868 u2 2),(R u6 Z1918 6),Z3320,(R Z868 u2 2)⟩,⟨(R Z1051 u69 69),Z2223,Z3641,(R Z1051 u69 69)⟩⟩,⟨⟨Z457,(R u32 Z1392 32),(R (R Z2592 u113 113) u122 122),(R (R Z4036 u36 36) u100 100)⟩,⟨(R u70 Z670 70),(R u1 Z1644 1),(R u56 Z2863 56),(R u70 Z670 70)⟩,⟨Z902,(R u7 Z1965 7),Z3375,Z902⟩,⟨(R u70 Z1102 70),(R u105 Z2309 105),Z3722,(R u70 Z1102 70)⟩⟩,⟨⟨Z490,Z1454,Z2677,Z4063⟩,⟨(R u71 Z729 71),(R (R Z1716 u2 2) u36 36),(R u57 Z2954 57),(R u71 Z729 71)⟩,⟨Z939,Z2011,Z3491,Z939⟩,⟨(R u71 Z1155 71),(R u126 Z2374 126),Z3787,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1291,(R u48 Z2446 48),Z3839⟩,⟨Z576,(R u126 Z1525 126),Z2785,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u65 Z824 65),Z1869,(R u128 (R u126 Z3199 126) 128),(R u65 Z824 65)⟩,⟨Z1013,(R Z2142 u41 41),Z3591,Z1013⟩⟩,⟨⟨(R u65 Z399 65),Z1353,Z2551,Z4017⟩,⟨(R Z631 u69 69),Z1571,(R u63 Z2817 63),(R Z631 u69 69)⟩,⟨Z878,(R u6 Z1925 6),Z3327,Z878⟩,⟨(R u6 Z1063 6),(R u48 Z2236 48),Z3663,(R u6 Z1063 6)⟩⟩,⟨⟨Z466,(R u124 Z1410 124),Z2627,Z4041⟩,⟨(R u70 Z677 70),(R u1 Z1656 1),(R (R u56 Z2885 56) u64 64),(R u70 Z677 70)⟩,⟨Z911,(R u7 Z1974 7),Z3385,Z911⟩,⟨(R u7 Z1120 7),(R Z2326 u125 125),Z3756,(R u7 Z1120 7)⟩⟩,⟨⟨Z503,Z1468,Z2700,Z4068⟩,⟨Z739,(R (R Z1741 u66 66) u100 100),(R u63 (R u57 Z3011 57) 63),Z739⟩,⟨(R Z950 u67 67),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z3501,(R Z950 u67 67)⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u48 Z2384 48),Z3803,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1312,(R (R u48 Z2458 48) u64 64),Z3866⟩,⟨Z580,(R u32 Z1535 32),(R u126 Z2796 126),Z4117⟩,⟨Z847,Z1883,(R (R u63 Z3233 63) u64 64),Z847⟩,⟨(R Z1027 u5 5),(R u105 Z2150 105),Z3614,(R Z1027 u5 5)⟩⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R (R Z1372 u89 89) u123 123),Z2567,Z4022⟩,⟨(R u6 Z647 6),(R (R Z1584 u96 96) u127 127),(R u63 Z2824 63),(R u6 Z647 6)⟩,⟨Z886,(R u70 Z1944 70),Z3339,Z886⟩,⟨(R u70 Z1086 70),(R (R Z2271 u100 100) u112 112),Z3707,(R u70 Z1086 70)⟩⟩,⟨⟨(R Z472 u66 66),(R u124 Z1417 124),(R (R Z2644 u113 113) u123 123),Z4049⟩,⟨(R u7 Z700 7),(R u105 (R u65 Z1675 65) 105),(R u57 Z2918 57),(R u7 Z700 7)⟩,⟨(R Z924 u3 3),(R u71 Z1993 71),Z3417,(R Z924 u3 3)⟩,⟨(R u7 Z1130 7),(R u48 Z2333 48),Z3762,(R u7 Z1130 7)⟩⟩,⟨⟨(R Z522 u67 67),(R (R Z1480 u89 89) u125 125),Z2736,(R (R Z4078 u36 36) u100 100)⟩,⟨(R u48 (R u32 Z758 32) 48),Z1757,(R u57 Z3015 57),(R u48 (R u32 Z758 32) 48)⟩,⟨Z976,(R u121 (R u105 Z2100 105) 121),Z3510,Z976⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u63 (R u48 Z2388 48) 63),Z3809,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z1226 57),Z2395,Z3828⟩,⟨Z553,(R u32 Z1492 32),Z2753,Z4084⟩,⟨(R u1 Z795 1),Z1786,(R u63 (R u57 Z3116 57) 63),(R u1 Z795 1)⟩,⟨Z998,(R u121 (R u105 Z2109 105) 121),Z3564,Z998⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1321 u122 122),(R u57 Z2493 57),Z3882⟩,⟨(R Z602 u5 5),(R u63 (R u32 Z1541 32) 63),(R u63 (R u56 Z2808 56) 63),Z4127⟩,⟨Z860,(R Z1901 u69 69),Z3317,Z860⟩,⟨Z1043,(R Z2193 u41 41),Z3620,Z1043⟩⟩,⟨⟨Z440,(R u32 Z1381 32),(R (R Z2588 u113 113) u122 122),Z4032⟩,⟨(R u70 Z664 70),(R (R u32 Z1611 32) u64 64),(R (R Z2856 u120 120) u127 127),(R u70 Z664 70)⟩,⟨(R Z897 u66 66),Z1952,Z3359,(R Z897 u66 66)⟩,⟨(R u70 Z1097 70),(R Z2302 u41 41),Z3718,(R u70 Z1097 70)⟩⟩,⟨⟨Z481,Z1450,(R u56 Z2654 56),Z4056⟩,⟨(R u71 Z721 71),Z1701,(R u57 Z2925 57),(R u71 Z721 71)⟩,⟨Z933,(R u71 Z2003 71),Z3446,Z933⟩,⟨(R u71 Z1150 71),(R u126 Z2363 126),Z3778,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u57 Z1235 57),(R (R Z2431 u112 112) u127 127),Z3833⟩,⟨Z569,(R u126 Z1514 126),(R u56 Z2766 56),(R (R Z4104 u36 36) u100 100)⟩,⟨(R u1 Z808 1),Z1852,(R u57 Z3123 57),(R u1 Z808 1)⟩,⟨Z1003,(R Z2138 u41 41),Z3575,Z1003⟩⟩,⟨⟨(R u1 Z379 1),Z1345,(R u57 Z2502 57),Z3886⟩,⟨Z625,(R u63 Z1549 63),(R u56 Z2813 56),Z4153⟩,⟨Z873,(R u6 Z1920 6),Z3321,Z873⟩,⟨(R Z1053 u69 69),(R u48 Z2224 48),Z3642,(R Z1053 u69 69)⟩⟩,⟨⟨Z459,Z1403,Z2594,Z4037⟩,⟨(R u70 Z673 70),(R u1 Z1647 1),(R (R u56 Z2880 56) u64 64),(R u70 Z673 70)⟩,⟨Z903,(R u7 Z1967 7),Z3380,Z903⟩,⟨(R u70 Z1103 70),(R u105 Z2313 105),Z3733,(R u70 Z1103 70)⟩⟩,⟨⟨Z493,Z1456,(R u124 Z2682 124),(R (R Z4065 u36 36) u100 100)⟩,⟨(R u71 Z730 71),Z1725,(R u57 Z2955 57),(R u71 Z730 71)⟩,⟨Z942,(R u56 (R u48 Z2019 48) 56),Z3495,Z942⟩,⟨(R u71 Z1156 71),(R Z2377 u112 112),Z3789,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1292,(R u48 Z2448 48),Z3840⟩,⟨Z577,(R u126 Z1526 126),Z2786,Z4113⟩,⟨(R u65 Z830 65),(R Z1875 u5 5),(R u128 (R u126 Z3200 126) 128),(R u65 Z830 65)⟩,⟨Z1019,(R u105 Z2145 105),Z3593,Z1019⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z1365,Z2562,Z4018⟩,⟨Z633,Z1572,Z2818,Z633⟩,⟨Z880,(R u70 Z1938 70),Z3331,Z880⟩,⟨(R u6 Z1069 6),(R u124 Z2252 124),Z3665,(R u6 Z1069 6)⟩⟩,⟨⟨(R Z468 u66 66),(R u124 Z1411 124),Z2630,Z4042⟩,⟨(R u70 Z679 70),(R u1 Z1659 1),(R u57 Z2914 57),(R u70 Z679 70)⟩,⟨Z913,(R u7 Z1976 7),Z3386,Z913⟩,⟨(R u7 Z1122 7),Z2329,Z3758,(R u7 Z1122 7)⟩⟩,⟨⟨Z506,(R (R Z1476 u89 89) u125 125),Z2721,Z4070⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1742 u66 66) u100 100),(R u63 (R u57 Z3012 57) 63),(R u48 (R u32 Z749 32) 48)⟩,⟨Z951,(R u121 (R u105 Z2093 105) 121),Z3505,Z951⟩,⟨(R u56 Z1176 56),(R u63 (R u48 Z2385 48) 63),Z3805,(R u56 Z1176 56)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1317 u89 89) u122 122),(R (R u48 Z2459 48) u64 64),Z3868⟩,⟨Z590,(R u32 Z1537 32),(R u126 Z2797 126),Z4118⟩,⟨Z849,Z1884,(R (R u63 Z3234 63) u64 64),Z849⟩,⟨Z1035,(R Z2169 u122 122),Z3615,Z1035⟩⟩,⟨⟨Z421,(R (R Z1374 u89 89) u123 123),Z2579,Z4023⟩,⟨(R u6 Z648 6),(R (R Z1585 u96 96) u127 127),Z2844,(R u6 Z648 6)⟩,⟨Z889,(R u70 Z1947 70),Z3341,Z889⟩,⟨(R u70 Z1089 70),Z2276,Z3708,(R u70 Z1089 70)⟩⟩,⟨⟨Z474,(R u124 Z1421 124),(R (R Z2646 u113 113) u123 123),(R (R Z4051 u36 36) u100 100)⟩,⟨(R u7 Z701 7),(R u65 Z1679 65),(R u57 Z2919 57),(R u7 Z701 7)⟩,⟨Z925,(R u71 Z1994 71),Z3427,Z925⟩,⟨(R u71 Z1139 71),Z2336,Z3763,(R u71 Z1139 71)⟩⟩,⟨⟨(R Z524 u67 67),Z1481,(R (R Z2747 u113 113) u125 125),Z4079⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1760,(R u128 (R u124 Z3095 124) 128),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨Z977,(R u121 (R u105 Z2102 105) 121),Z3512,Z977⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R u48 Z2389 48),Z3816,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z1229 57),(R u63 Z2401 63),Z3829⟩,⟨Z557,(R u32 Z1493 32),(R u56 Z2754 56),Z4085⟩,⟨(R u1 Z802 1),Z1789,(R u63 (R u57 Z3117 57) 63),(R u1 Z802 1)⟩,⟨Z999,(R u105 Z2112 105),Z3566,Z999⟩⟩,⟨⟨(R u1 Z370 1),Z1322,(R u57 Z2496 57),Z3883⟩,⟨Z609,(R u63 (R u32 Z1543 32) 63),(R u56 Z2810 56),Z4133⟩,⟨Z863,(R Z1903 u69 69),Z3318,Z863⟩,⟨Z1045,(R Z2194 u41 41),Z3632,Z1045⟩⟩,⟨⟨(R Z443 u2 2),(R u32 Z1386 32),(R (R Z2589 u113 113) u122 122),Z4033⟩,⟨(R u70 Z667 70),(R (R u32 Z1612 32) u64 64),(R (R Z2857 u120 120) u127 127),(R u70 Z667 70)⟩,⟨Z898,Z1958,Z3372,Z898⟩,⟨(R u70 Z1099 70),Z2304,Z3719,(R u70 Z1099 70)⟩⟩,⟨⟨Z484,Z1451,(R u56 Z2660 56),Z4057⟩,⟨(R u71 Z723 71),Z1710,(R u57 Z2927 57),(R u71 Z723 71)⟩,⟨Z935,(R u71 Z2004 71),Z3467,Z935⟩,⟨(R u71 Z1152 71),(R u126 Z2365 126),Z3784,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1269,(R (R Z2433 u112 112) u127 127),Z3835⟩,⟨Z574,(R u126 Z1516 126),(R Z2778 u62 62),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u1 Z811 1),Z1860,(R u57 Z3124 57),(R u1 Z811 1)⟩,⟨Z1004,(R Z2140 u41 41),Z3578,Z1004⟩⟩,⟨⟨(R u1 Z385 1),Z1346,(R u57 Z2503 57),Z4015⟩,⟨(R Z627 u69 69),(R u63 Z1550 63),(R u63 (R u56 Z2814 56) 63),(R Z627 u69 69)⟩,⟨Z875,(R u6 Z1923 6),Z3323,Z875⟩,⟨Z1057,Z2227,Z3645,Z1057⟩⟩,⟨⟨Z460,Z1404,Z2615,Z4038⟩,⟨(R u70 Z674 70),(R u1 Z1650 1),(R (R u56 Z2881 56) u64 64),(R u70 Z674 70)⟩,⟨Z905,(R u7 Z1968 7),Z3382,Z905⟩,⟨(R u7 Z1113 7),(R u105 Z2315 105),Z3735,(R u7 Z1113 7)⟩⟩,⟨⟨(R Z495 u3 3),Z1457,(R u124 Z2688 124),Z4066⟩,⟨(R u71 Z732 71),Z1727,(R u57 Z2956 57),(R u71 Z732 71)⟩,⟨(R Z945 u67 67),(R u56 (R u48 Z2025 48) 56),Z3498,(R Z945 u67 67)⟩,⟨Z1158,Z2382,Z3792,Z1158⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1293,(R u48 Z2450 48),Z3854⟩,⟨Z578,(R Z1528 u96 96),(R u126 Z2787 126),Z4114⟩,⟨(R (R Z840 u89 89) u113 113),Z1880,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R (R Z840 u89 89) u113 113)⟩,⟨Z1022,(R u105 Z2147 105),Z3595,Z1022⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1370 u89 89) u123 123),Z2563,(R (R Z4020 u36 36) u100 100)⟩,⟨(R u6 Z638 6),(R (R Z1582 u96 96) u127 127),Z2819,(R u6 Z638 6)⟩,⟨Z882,(R u70 Z1940 70),Z3335,Z882⟩,⟨(R u6 Z1073 6),(R u124 Z2259 124),Z3666,(R u6 Z1073 6)⟩⟩,⟨⟨(R Z469 u66 66),Z1415,(R (R Z2641 u113 113) u123 123),Z4043⟩,⟨Z682,(R u65 Z1670 65),(R u57 Z2915 57),Z682⟩,⟨Z916,(R u7 Z1978 7),Z3388,Z916⟩,⟨(R u7 Z1127 7),(R u48 Z2330 48),Z3759,(R u7 Z1127 7)⟩⟩,⟨⟨Z510,(R (R Z1477 u89 89) u125 125),Z2722,Z4071⟩,⟨(R u48 Z752 48),(R (R Z1743 u66 66) u100 100),(R u57 Z3013 57),(R u48 Z752 48)⟩,⟨Z952,(R u121 (R u105 Z2096 105) 121),Z3508,Z952⟩,⟨(R u56 (R u32 Z1178 32) 56),(R u48 Z2386 48),Z3806,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z1318 u89 89) u122 122),(R (R u48 Z2460 48) u64 64),Z3875⟩,⟨Z596,(R u63 (R u32 Z1538 32) 63),(R Z2802 u120 120),Z4123⟩,⟨Z854,Z1886,(R (R u63 Z3235 63) u64 64),Z854⟩,⟨Z1037,Z2170,Z3616,Z1037⟩⟩,⟨⟨Z424,Z1375,Z2580,Z4025⟩,⟨(R u6 Z650 6),(R u32 Z1599 32),Z2845,(R u6 Z650 6)⟩,⟨(R Z892 u66 66),(R u70 Z1949 70),Z3351,(R Z892 u66 66)⟩,⟨(R u70 Z1091 70),Z2285,Z3710,(R u70 Z1091 70)⟩⟩,⟨⟨Z477,(R Z1422 u96 96),Z2647,Z4052⟩,⟨Z709,(R u105 (R u65 Z1681 65) 105),(R u57 Z2920 57),Z709⟩,⟨Z926,(R u71 Z1997 71),Z3434,Z926⟩,⟨(R u71 Z1142 71),(R u48 Z2340 48),Z3764,(R u71 Z1142 71)⟩⟩,⟨⟨(R Z526 u67 67),(R u32 Z1482 32),(R (R Z2748 u113 113) u125 125),Z4080⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1763,(R u128 (R u124 Z3096 124) 128),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨Z981,(R u121 (R u105 Z2104 105) 121),Z3517,Z981⟩,⟨(R u57 Z1220 57),(R u63 (R u48 Z2390 48) 63),Z3823,(R u57 Z1220 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821197 ok1821197)
