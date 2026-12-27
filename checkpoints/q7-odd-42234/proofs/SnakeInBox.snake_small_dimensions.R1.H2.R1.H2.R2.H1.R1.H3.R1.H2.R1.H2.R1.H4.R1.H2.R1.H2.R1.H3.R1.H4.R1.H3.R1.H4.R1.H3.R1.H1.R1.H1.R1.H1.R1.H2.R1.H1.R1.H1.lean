import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9298240007368016167116) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3342667) (lf 1351717) (lf 1351717)) (node (lf 68723839311931) (lf 117660227125306) (lf 68723839311931) (lf 68723839311931)) (lf 8855378520966094717072)) (node (node (lf 647215) (lf 679987) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 3506547) (lf 1400875) (lf 1400875)) (node (lf 140200551833759) (lf 138553498501216) (lf 140200551833759) (lf 140200551833759)) (lf 136904298930377)) (node (node (lf 6715326495144419672198) (lf 141304224555201) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715651750) (lf 12080021511) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 52232909938767)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 98966247473176) (lf 1515577) (lf 1515577)) (lf 981897982156300482) (lf 1612345298024710182))) (node (node (node (lf 1597587) (lf 61030076833839) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3211609) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187741) (lf 128655746220096) (lf 106115557187741) (lf 106115557187741)) (lf 14295802005)) (node (node (lf 1187977) (lf 8120893496) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 3441023) (lf 129205167022243) (lf 129205167022243)) (node (lf 11806208974138999439392) (lf 139653681234026) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 12765570287955625000986)) (node (node (lf 84628054252200188107210760) (lf 3326211) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 15033491552) (lf 132504104607919) (lf 132504104607919)) (lf 963883583311200390) (lf 12986944728738600517664)) (node (node (lf 4228112411) (lf 3178801) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119897) (lf 98967321215016) (lf 66524279119897) (lf 66524279119897)) (lf 14832738507) (lf 1117024664621220008))) (node (node (node (lf 581639) (lf 1144046262788145326) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 3309923) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356244511) (lf 14363033686) (lf 35738356244511) (lf 35738356244511)) (lf 14497276102)) (node (node (lf 1220629) (lf 1711436585126035516) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 12483338298) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595480224) (lf 68725987057741)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 10201735192) (lf 1482805) (lf 1482805)) (lf 128107668906183) (lf 1153045214162190496)) (node (node (lf 53328528793625) (lf 3522871) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288703145) (lf 100067638165556) (lf 106115288703145) (lf 106115288703145)) (lf 7449731147) (lf 1071986469458493610))) (node (node (node (lf 368669) (lf 141303419347177) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 3441003) (lf 128104984289447) (lf 128104984289447)) (node (lf 96114251522628260181950494) (lf 136353804124246) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 12691900403601495359512)) (node (node (lf 30238650343447) (lf 140754603065534) (lf 30238650343447) (lf 30238650343447)) (node (lf 3154468903) (lf 15704563818) (lf 3154468903) (lf 3154468903)) (lf 55530236715075) (lf 139103053717709)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930791) (lf 14630920282) (lf 34638441930791) (lf 34638441930791)) (lf 50032947060803) (lf 1603340847750594596)) (node (node (lf 8265006124671624773776) (lf 3547567) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 32439015923739) (lf 105565330604086) (lf 32439015923739) (lf 32439015923739)) (lf 62127843418185) (lf 68726792429645)))) (node (node (node (node (lf 548871) (lf 9298240007367613317292) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 3342673) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860077) (lf 128655343566906) (lf 68723570860077) (lf 68723570860077)) (lf 5839151171)) (node (node (lf 1695889) (lf 2040021) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 3187075) (lf 58827831861283) (lf 58827831861283)) (node (lf 9371806279240076607646) (lf 131956697071716) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8265118743802991411352)) (node (node (lf 7896026205551422750854) (lf 141303419248833) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672361) (lf 12482723847) (lf 62125695672361) (lf 62125695672361)) (lf 56630151028807) (lf 69825364451359)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136309) (lf 109961363914776) (lf 66524279136309) (lf 66524279136309)) (lf 1679437) (lf 132506789388489))) (node (node (node (lf 73733) (lf 69826438291503) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3440987) (lf 1368103) (lf 1368103)) (node (lf 139100906021037) (lf 139650862661696) (lf 139100906021037) (lf 139100906021037)) (lf 48934106587207)) (node (node (lf 1204243) (lf 17249018073) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 1105925) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 141300197744825) (lf 138555109113976) (lf 141300197744825) (lf 141300197744825)) (lf 121510733373595)) (node (node (lf 101715631349911) (lf 3482023) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 1106022) (lf 132504104607913) (lf 132504104607913)) (lf 48933703852103) (lf 123709890961617)) (node (node (lf 6375858207) (lf 3326257) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 109962437656616) (lf 66524279021593) (lf 66524279021593)) (lf 15906513101) (lf 61030076801067))) (node (node (node (lf 1630343) (lf 1657386792662171728) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 3424613) (lf 1384489) (lf 1384489)) (node (lf 69823350956087) (lf 1736806) (lf 69823350956087) (lf 69823350956087)) (lf 14430027926)) (node (node (lf 10182728842672787832836) (lf 17249050813) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686309) (lf 13422862408) (lf 11879686309) (lf 11879686309)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 50031738740763) (lf 3178773) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834773) (lf 12214255633) (lf 33538661834773) (lf 33538661834773)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 53330676293661) (lf 3359035) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288604825) (lf 14228553780) (lf 106115288604825) (lf 106115288604825)) (lf 14027448523) (lf 62129722712165))) (node (node (node (lf 1286289) (lf 141303419347121) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 3342701) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117051) (lf 125358956118106) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043093)) (node (node (lf 47832447049751) (lf 17114710206) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 16644087928) (lf 7449468967) (lf 7449468967)) (lf 112713432342723) (lf 9298167940976811278492)) (node (node (lf 2214830107) (lf 3490077) (lf 2214830107) (lf 2214830107)) (node (lf 34638307581975) (lf 15302008932) (lf 34638307581975) (lf 34638307581975)) (lf 58829979607107) (lf 15906709733)) (node (node (lf 2617548835) (lf 3293509) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559979) (lf 119858981978166) (lf 105016045559979) (lf 105016045559979)) (lf 101553901283135817486237712) (lf 139104396091627)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856929839) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3342675) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311925) (lf 139650460008506) (lf 68723839311925) (lf 68723839311925)) (lf 12470404365078690807826)) (node (node (lf 1433759) (lf 2072757) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 3416479) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356228129) (lf 15704342630) (lf 35738356228129) (lf 35738356228129)) (lf 52233044189267)) (node (node (lf 31337759301653) (lf 9482761497348356702400) (lf 31337759301653) (lf 31337759301653)) (node (lf 91882494582086001678942224) (lf 13422362631) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98530627489893313900199942) (lf 1843297)) (node (node (lf 14832607389) (lf 3424553) (lf 14832607389) (lf 14832607389)) (node (lf 31339772715033) (lf 123155503644696) (lf 31339772715033) (lf 31339772715033)) (lf 5436448837) (lf 136905372803273))) (node (node (node (lf 1122437) (lf 132507192090799) (lf 1122437) (lf 1122437)) (node (lf 30239724199971) (lf 3318163) (lf 30239724199971) (lf 30239724199971)) (node (lf 139101174472861) (lf 123158724870216) (lf 139101174472861) (lf 139101174472861)) (lf 52232641470487)) (node (node (lf 5570207763) (lf 141303956185273) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 10200743941) (lf 4094009387) (lf 4094009387)) (lf 141300197728441) (lf 120960977551514)) (node (node (lf 101715094446217) (lf 3178765) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497287824) (lf 16107233392) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 99135164195684672269221896) (lf 141302345474209)) (node (node (lf 12819112095) (lf 3473717) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974297) (lf 123156577386536) (lf 101717107974297) (lf 101717107974297)) (lf 8707854109071898132676) (lf 13355938164155175485482))) (node (node (node (lf 79791760605864921497911300) (lf 1657386792527724592) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 3359079) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638576148511) (lf 16913170556) (lf 34638576148511) (lf 34638576148511)) (lf 53332287348761)) (node (node (lf 99516339658901) (lf 2089087) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 14362386518) (lf 15906218149) (lf 15906218149)) (lf 5570617411) (lf 139103053766869)) (node (node (lf 102815008792731) (lf 3162391) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 12886089792) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107132035209) (lf 6913024035)) (node (node (lf 123705863954585) (lf 3277117) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405433594024) (lf 125356405981236) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040714443) (lf 59930565189709))) (node (node (node (lf 1679533) (lf 9445818464107210014928) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 3408241) (lf 128105521225897) (lf 128105521225897)) (node (lf 140200686117039) (lf 136354072559706) (lf 140200686117039) (lf 140200686117039)) (lf 123709622509721)) (node (node (lf 100615582834835) (lf 141304358969585) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 17046741118) (lf 12819243183) (lf 12819243183)) (lf 117111747322053) (lf 53332690034767)) (node (node (lf 2214830101) (lf 3211553) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579116744491030) (lf 16107315312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 3422871587) (lf 3227975) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844155546) (lf 128655075131446) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085573321) (lf 130307900350637)))) (node (node (node (node (lf 1204359) (lf 69826572574799) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3473751) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810909) (lf 119859653066816) (lf 68723570810909) (lf 68723570810909)) (lf 14564368581)) (node (node (lf 139273) (lf 1135043460841767092) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 3539325) (lf 129205167038635) (lf 129205167038635)) (node (lf 11806208975238779568176) (lf 17046683750) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 51133398212635)) (node (node (lf 48929945329673) (lf 3219847) (lf 48929945329673) (lf 48929945329673)) (node (lf 106114751783085) (lf 14362001415) (lf 106114751783085) (lf 106114751783085)) (lf 118211393167559) (lf 53332690018385)) (node (node (lf 2214846487) (lf 3195179) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542169) (lf 131951596797976) (lf 35737953542169) (lf 35737953542169)) (lf 7315497029) (lf 1117024664621449416))) (node (node (node (lf 1105927) (lf 140203773485231) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 3440993) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9298023808193998979228) (lf 131954818023496) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 12617969311018801217558)) (node (node (lf 10134659219) (lf 208915598770268) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 12080021509) (lf 7315267629) (lf 7315267629)) (lf 141300197630113) (lf 68725987057755)) (node (node (lf 7969822190145161576596) (lf 3293453) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 16912539772) (lf 3557187603) (lf 3557187603)) (lf 114912455614661) (lf 1153045214430691536)) (node (node (lf 855771900802187414) (lf 3408183) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 136902151184567) (lf 131952670539816) (lf 136902151184567) (lf 136902151184567)) (lf 6376005711) (lf 131407411765419))) (node (node (node (lf 7379454313395251101828) (lf 132507192074449) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 3506535) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 69823216672815) (lf 125358687682646) (lf 69823216672815) (lf 69823216672815)) (lf 66526963769417)) (node (node (lf 7822122132367603810436) (lf 210015244501054) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719403) (lf 15301910628) (lf 3288719403) (lf 3288719403)) (lf 13624729795) (lf 123709890928845)) (node (node (lf 120409073885339) (lf 3375385) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685090997) (lf 1736849) (lf 12685090997) (lf 12685090997)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 123708011454621) (lf 3375425) (lf 123708011454621) (lf 123708011454621)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (lf 53331750412361) (lf 68727060930661))) (node (node (node (lf 647185) (lf 9445818464106941382832) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 3359091) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551866551) (lf 15033221216) (lf 140200551866551) (lf 140200551866551)) (lf 123709622493385)) (node (node (lf 118209782161559) (lf 141304358904001) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 10200743943) (lf 16040452267) (lf 16040452267)) (lf 8412634141899923931268) (lf 69825498701911)) (node (node (lf 6241361941) (lf 3424547) (lf 6241361941) (lf 6241361941)) (node (lf 104465954168982) (lf 16912621692) (lf 104465954168982) (lf 104465954168982)) (lf 120410416439491) (lf 61029808365639)) (node (node (lf 11208532131) (lf 3424585) (lf 11208532131) (lf 11208532131)) (node (lf 103366643761306) (lf 139650191573046) (lf 103366643761306) (lf 103366643761306)) (lf 132505178579145) (lf 132507057823949))))) (node (node (node (node (node (lf 548869) (lf 9298240007368016167084) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 3178833) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064504365) (lf 123157785346106) (lf 33539064504365) (lf 33539064504365)) (lf 8855446076609906966672)) (node (node (lf 9961593105864873607174) (lf 203416228479026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 3539315) (lf 58827831877675) (lf 58827831877675)) (node (lf 7084410014100092207262) (lf 139653010145376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709622395033)) (node (node (lf 7895918115861830975622) (lf 141303956250849) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 12080701492) (lf 1450033) (lf 1450033)) (lf 47833655337027) (lf 69825364451415)) (node (node (lf 12684861595) (lf 3326245) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558581) (lf 100065759117336) (lf 35737953558581) (lf 35737953558581)) (lf 1053955576194228418) (lf 1612349146650951718))) (node (node (node (lf 1597603) (lf 69826438324303) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 3227993) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740)) (node (node (lf 1319057) (lf 8120893496) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 3473791) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115691421873) (lf 136355548954736) (lf 106115691421873) (lf 106115691421873)) (lf 12765570287955624935450)) (node (node (lf 84628054252200188107194376) (lf 3350935) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 15301640199) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 12986944728738600452128)) (node (node (lf 6375596059) (lf 3211569) (lf 6375596059) (lf 6375596059)) (node (lf 35737953443865) (lf 100066832859176) (lf 35737953443865) (lf 35737953443865)) (lf 15906480331) (lf 1925227))) (node (node (node (lf 1122439) (lf 1144045712696787118) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 3342691) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 69823350956091) (lf 14631469146) (lf 69823350956091) (lf 69823350956091)) (lf 14497276054)) (node (node (lf 29138736029715) (lf 1711436585126035516) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 12885426181) (lf 11611234469) (lf 11611234469)) (lf 9445602264933327044768) (lf 68725987057693)) (node (node (lf 32437673631771) (lf 3260687) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286643) (lf 11274616849) (lf 33538930286643) (lf 33538930286643)) (lf 128106595147913) (lf 9445746396616225063072)) (node (node (lf 53330676293663) (lf 3178809) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184565) (lf 102266661453876) (lf 136902151184565) (lf 136902151184565)) (lf 6375989319) (lf 129758144315562))) (node (node (node (lf 630813) (lf 132507057856721) (lf 630813) (lf 630813)) (node (lf 101716168335497) (lf 3457387) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691405495) (lf 138552827412566) (lf 106115691405495) (lf 106115691405495)) (lf 12691900407449987383320)) (node (node (lf 47830836387863) (lf 17181958334) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243499) (lf 16107044869) (lf 4228243499) (lf 4228243499)) (lf 55530505150531) (lf 139103053717661)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638441930775) (lf 15033171985) (lf 34638441930775) (lf 34638441930775)) (lf 58829040083011) (lf 1603336999258325028)) (node (node (lf 8265006124671624741008) (lf 3178821) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11584834534455804051498) (lf 109963377180726) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62128917192781) (lf 68726792429613)))) (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3162451) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (lf 5839151123)) (node (node (lf 1302663) (lf 2039989) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 3219847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1581121) (lf 136354743648356) (lf 1581121) (lf 1581121)) (lf 9150562459341049888920)) (node (node (lf 1253401) (lf 9482770506747171700960) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 12483354682) (lf 62126769446957) (lf 62126769446957)) (lf 56630687899719) (lf 69825364418639)) (node (node (lf 14832378013) (lf 3326247) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558569) (lf 14228324376) (lf 35737953558569) (lf 35737953558569)) (lf 5167996997) (lf 132506789388457))) (node (node (node (lf 172037) (lf 110620845065368920025317422) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 3490139) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557138605) (lf 14228717640) (lf 106115557138605) (lf 106115557138605)) (lf 52232775721031)) (node (node (lf 1543675923) (lf 17249018041) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 1089543) (lf 1417261) (lf 1417261)) (node (lf 106115691323553) (lf 139654620758136) (lf 106115691323553) (lf 106115691323553)) (lf 14765744330)) (node (node (lf 119307817394327) (lf 3547567) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 15704342535) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 48933703852101) (lf 141302345474265)) (node (node (lf 86441664369572614550798358) (lf 3375413) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94300641436780481776779288) (lf 14228455464) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14832738501) (lf 13355938164705535475786))) (node (node (node (lf 1122313) (lf 1657386792662171696) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 3457381) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956079) (lf 15705210986) (lf 69823350956079) (lf 69823350956079)) (lf 1777753)) (node (node (lf 86321931657363) (lf 141304224653533) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 1736709) (lf 12685025453) (lf 12685025453)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 50031738707987) (lf 3195157) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286629) (lf 12215001142) (lf 33538930286629) (lf 33538930286629)) (lf 128106595131529) (lf 6778806307)) (node (node (lf 53330676293657) (lf 3391803) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 117659824472116) (lf 136902151184553) (lf 136902151184553)) (lf 14027448519) (lf 68727060930667))) (node (node (node (lf 1679505) (lf 141303419314385) (lf 1679505) (lf 1679505)) (node (lf 101716168319113) (lf 3285391) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691372719) (lf 14630568026) (lf 106115691372719) (lf 106115691372719)) (lf 119311441764505)) (node (node (lf 84022336846697872777953286) (lf 141304359002353) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 16912449541) (lf 7449600047) (lf 7449600047)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 1946378261) (lf 3522845) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947558) (lf 835601) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 2885984291) (lf 3342661) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559963) (lf 123157516910646) (lf 105016045559963) (lf 105016045559963)) (lf 101553901350691461298487312) (lf 132507057873101)))) (node (node (node (node (lf 1204357) (lf 69826572574823) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3359063) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311917) (lf 109964048269376) (lf 68723839311917) (lf 68723839311917)) (lf 121510599237829)) (node (node (lf 1695903) (lf 1876181) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 3441021) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356162593) (lf 16107044966) (lf 35738356162593) (lf 35738356162593)) (lf 52233044189259)) (node (node (lf 18143619768329) (lf 3162371) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494649641645491191824) (lf 13422878792) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 98531217785703672605851654) (lf 53332690051161)) (node (node (lf 8117414157133615939732) (lf 3457321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136297) (lf 125354526933016) (lf 66524279136297) (lf 66524279136297)) (lf 6241787981) (lf 136905372803241))) (node (node (node (lf 1220741) (lf 140203907735759) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 3342687) (lf 56628540137507) (lf 56628540137507)) (node (lf 9298023808194401697964) (lf 125357748158536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 47834326425623)) (node (node (lf 1812127763) (lf 1153058409375531192) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 10201636888) (lf 7315234859) (lf 7315234859)) (lf 141300197728433) (lf 14698496154)) (node (node (lf 101715631349897) (lf 3195149) (lf 101715631349897) (lf 101715631349897)) (node (lf 3691421747) (lf 16643981319) (lf 3691421747) (lf 3691421747)) (lf 12101460469257547055112) (lf 123709622460577)) (node (node (lf 10671579287) (lf 3506485) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 125355600674856) (lf 136901614297269) (lf 136901614297269)) (lf 1695823) (lf 131407546245323))) (node (node (node (lf 110512261243017) (lf 141303419363565) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145828) (lf 3408231) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 69823216705591) (lf 17047388286) (lf 69823216705591) (lf 69823216705591)) (lf 66526426882121)) (node (node (lf 117108525703317) (lf 69826438225983) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 15033171973) (lf 15906349229) (lf 15906349229)) (lf 6644392003) (lf 121510733455517)) (node (node (lf 120407194837147) (lf 3211543) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 13422362641) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 123708011454623) (lf 3277119) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405433594008) (lf 12080431156) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16040714439) (lf 59930565189677))) (node (node (node (lf 918828892453732484) (lf 9445818464107210014896) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 3441009) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200686117023) (lf 138553095848026) (lf 140200686117023) (lf 140200686117023)) (lf 136903762043081)) (node (node (lf 118207768879251) (lf 141304358969569) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 139271) (lf 16040468655) (lf 16040468655)) (lf 125907840344261) (lf 69825498701915)) (node (node (lf 4093911069) (lf 3277089) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 16643981329) (lf 105015777091735) (lf 105015777091735)) (lf 120410282221763) (lf 15906676933)) (node (node (lf 6644097059) (lf 3342663) (lf 6644097059) (lf 6644097059)) (node (lf 104466222637226) (lf 131953610063926) (lf 104466222637226) (lf 104466222637226)) (lf 132505178595529) (lf 139104127639757)))) (node (node (node (node (lf 1335431) (lf 69826572574767) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3490135) (lf 125905692565667) (lf 125905692565667)) (node (lf 95509714830349899919622172) (lf 123158187999296) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14832804037)) (node (node (lf 270353) (lf 2039929) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 3359103) (lf 102816082649251) (lf 102816082649251)) (node (lf 11806208975238779568160) (lf 131957099724906) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 52232909905995)) (node (node (lf 48932092846101) (lf 3227907) (lf 48932092846101) (lf 48932092846101)) (node (lf 132503030849709) (lf 14362402902) (lf 132503030849709) (lf 132503030849709)) (lf 118211393151171) (lf 53332689952801)) (node (node (lf 4228128799) (lf 3244331) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 136349643374616) (lf 66524816023605) (lf 66524816023605)) (lf 7315628109) (lf 1117024664621449384))) (node (node (node (lf 73735) (lf 1144046262788374734) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3490145) (lf 96218610196643) (lf 96218610196643)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (lf 12617996333166656798742)) (node (node (lf 10403094675) (lf 208915598770236) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 12080685108) (lf 4094009381) (lf 4094009381)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 7969822186296669536392) (lf 3326221) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959873587) (lf 17046683655) (lf 3959873587) (lf 3959873587)) (lf 119310502125765) (lf 1013430876934635680)) (node (node (lf 1318945) (lf 3424567) (lf 1318945) (lf 1318945)) (node (lf 101717107875993) (lf 136350717116456) (lf 101717107875993) (lf 101717107875993)) (lf 7449747535) (lf 130857723322570))) (node (node (node (lf 237585) (lf 132507192074417) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 3539303) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 69823216672799) (lf 14362132566) (lf 69823216672799) (lf 69823216672799)) (lf 53332287234073)) (node (node (lf 7822230220957683957892) (lf 1720444884026638398) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 835589) (lf 3288719399) (lf 3288719399)) (lf 111063963566275) (lf 123709890928797)) (node (node (lf 102815008776339) (lf 3408153) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148056213) (lf 14362001425) (lf 12148056213) (lf 12148056213)) (lf 8560262142083443769480) (lf 59930162520101)) (node (node (lf 123708011454617) (lf 3408193) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064487979) (lf 138550545711156) (lf 33539064487979) (lf 33539064487979)) (lf 62127843434569) (lf 62129722662989))) (node (node (node (lf 253959) (lf 9445818463007429755056) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 3391859) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200551866543) (lf 128657893703776) (lf 140200551866543) (lf 140200551866543)) (lf 136904298930389)) (node (node (lf 118208171532435) (lf 141304358772929) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 10201653272) (lf 12819226791) (lf 12819226791)) (lf 8412670170696942895236) (lf 53332690001951)) (node (node (lf 6241624093) (lf 3522851) (lf 6241624093) (lf 6241624093)) (node (lf 101167352037526) (lf 17046683665) (lf 101167352037526) (lf 101167352037526)) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 11476967587) (lf 3162443) (lf 11476967587) (lf 11476967587)) (node (lf 104466155389082) (lf 105565599039546) (lf 104466155389082) (lf 104466155389082)) (lf 132506252353741) (lf 132507057823917))))) (node (node (node (node (node (lf 155655) (lf 8855504637150434525356) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 3211601) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504349) (lf 125356808634426) (lf 33539064504349) (lf 33539064504349)) (lf 8855446076609906933904)) (node (node (lf 1302673) (lf 2072825) (lf 1302673) (lf 1302673)) (node (lf 58827026554915) (lf 3252619) (lf 58827026554915) (lf 58827026554915)) (node (lf 9371810785588751483038) (lf 15301656676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904298930329)) (node (node (lf 7896026202252887867526) (lf 141303956250817) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695688745) (lf 12214255623) (lf 62125695688745) (lf 62125695688745)) (lf 56629748359235) (lf 52232909938719)) (node (node (lf 14832345243) (lf 3211559) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813353) (lf 102264782405656) (lf 31339772813353) (lf 31339772813353)) (lf 1053962173398221003) (lf 13208364209366475784230))) (node (node (node (lf 873787397950718084) (lf 69826438324271) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 3359067) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665325) (lf 136352327729216) (lf 103916399665325) (lf 103916399665325)) (lf 1761367)) (node (node (lf 1450129) (lf 8120893496) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 3506559) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 141300197744829) (lf 138554572243056) (lf 141300197744829) (lf 141300197744829)) (lf 12765561280206010400794)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 15301927012) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453701) (lf 12986944728738332016672)) (node (node (lf 4228112407) (lf 3244337) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 102265856147496) (lf 66524816023593) (lf 66524816023593)) (lf 14027432133) (lf 59930565173323))) (node (node (node (lf 1237127) (lf 1974385) (lf 1237127) (lf 1237127)) (node (lf 819750800968704134) (lf 3375461) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 35738356211759) (lf 15034122336) (lf 35738356211759) (lf 35738356211759)) (lf 118761685827734)) (node (node (lf 29139004465171) (lf 17249050861) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992683) (lf 12885991488) (lf 12684992683) (lf 12684992683)) (lf 9445602263833815416992) (lf 12839366271999406604316)) (node (node (lf 50029859676187) (lf 3293455) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638579237) (lf 12080021521) (lf 31339638579237) (lf 31339638579237)) (lf 128107132035269) (lf 6913040483)) (node (node (lf 35736342732825) (lf 3211577) (lf 35736342732825) (lf 35736342732825)) (node (lf 101716973658265) (lf 105565196386356) (lf 101716973658265) (lf 101716973658265)) (lf 7449731143) (lf 130857655943338))) (node (node (node (lf 630829) (lf 132507057856689) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 3539307) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691405487) (lf 139652339056726) (lf 106115691405487) (lf 106115691405487)) (lf 123709622509781)) (node (node (lf 47832447000599) (lf 140754603065534) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468971) (lf 16107217008) (lf 7449468971) (lf 7449468971)) (lf 55530505183301) (lf 9298167940976811344076)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772698647) (lf 15033573472) (lf 31339772698647) (lf 31339772698647)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 8265006124671490523280) (lf 3195205) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 11584834534455804051482) (lf 14228570166) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62128917192777) (lf 110016382146554406048989228)))) (node (node (node (node (lf 548883) (lf 62129856929895) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3227987) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221977645) (lf 136351925076026) (lf 35738221977645) (lf 35738221977645)) (lf 6107586627)) (node (node (lf 1433735) (lf 2072805) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 3375485) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 35738356260913) (lf 138553766936676) (lf 35738356260913) (lf 35738356260913)) (lf 9150593986187708924056)) (node (node (lf 18143619768341) (lf 9482770506747171700928) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 12885426183) (lf 62126769446953) (lf 62126769446953)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 12684861589) (lf 3375401) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558553) (lf 117657945423896) (lf 35737953558553) (lf 35737953558553)) (lf 6241755211) (lf 136904835899561))) (node (node (node (lf 303109) (lf 140203907735787) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 3178845) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557138589) (lf 117661166649416) (lf 106115557138589) (lf 106115557138589)) (lf 48934106488855)) (node (node (lf 1812111379) (lf 16711884985) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 139269) (lf 3288703019) (lf 3288703019)) (node (lf 141300197744817) (lf 139654889193596) (lf 141300197744817) (lf 141300197744817)) (lf 120960977551514)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855234388183685070992) (lf 15704580202) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 44535120437257) (lf 123709890961569)) (node (node (lf 10805829787) (lf 3391797) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719541) (lf 117659019165736) (lf 106115288719541) (lf 106115288719541)) (lf 15906480325) (lf 13355938164705535475754))) (node (node (node (lf 40134926082057) (lf 13577312605488510795824) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 3506533) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956063) (lf 16107864176) (lf 69823350956063) (lf 69823350956063)) (lf 53332287348809)) (node (node (lf 99516071190675) (lf 16980484317) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 1736837) (lf 15906250925) (lf 15906250925)) (lf 5570601027) (lf 123709890977949)) (node (node (lf 10404224882845128286226) (lf 3227925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 12482723857) (lf 33538661720085) (lf 33538661720085)) (lf 128107668971721) (lf 7181492323)) (node (node (lf 87045020344130017658339344) (lf 3440955) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184537) (lf 119858847760436) (lf 136902151184537) (lf 136902151184537)) (lf 16040730831) (lf 62129722712109))) (node (node (node (lf 1417373) (lf 141303419314353) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 3309935) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691372703) (lf 128657491050586) (lf 106115691372703) (lf 106115691372703)) (lf 123709622509769)) (node (node (lf 84023517438318590189256710) (lf 141304359002337) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702699) (lf 16912523388) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 4093878299) (lf 3522847) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947542) (lf 1187942) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12175328513094859710530) (lf 15638241477)) (node (node (lf 6644080675) (lf 3162439) (lf 6644080675) (lf 6644080675)) (node (lf 103916399583387) (lf 125356540198966) (lf 103916399583387) (lf 103916399583387)) (lf 114912858317001) (lf 132507057873069)))) (node (node (node (node (lf 1335429) (lf 62129856897103) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3408215) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311901) (lf 14228652096) (lf 68723839311901) (lf 68723839311901)) (lf 14832836821)) (node (node (lf 1695919) (lf 1876149) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 3473789) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738222010417) (lf 16643981414) (lf 35738222010417) (lf 35738222010417)) (lf 52233044189211)) (node (node (lf 48932092846103) (lf 3187075) (lf 48932092846103) (lf 48932092846103)) (node (lf 91882494649641645356941328) (lf 1736711) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 113812943986883) (lf 53332690051153)) (node (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (node (lf 66524279136281) (lf 10201382936) (lf 66524279136281) (lf 66524279136281)) (lf 7315529805) (lf 132506789159081))) (node (node (node (lf 1351813) (lf 140203907735727) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 3375457) (lf 56628540203047) (lf 56628540203047)) (node (lf 9298023808194401697948) (lf 13422608456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 12617996333166656897094)) (node (node (lf 3422773267) (lf 2072701) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 11274616837) (lf 3288703013) (lf 3288703013)) (lf 141300197728417) (lf 1810525)) (node (node (lf 6789122479188201341064) (lf 3244301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 16644104312) (lf 3959857203) (lf 3959857203)) (lf 12101460473106039095304) (lf 141302345441441)) (node (node (lf 12819095707) (lf 3522869) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719529) (lf 11275124776) (lf 106115288719529) (lf 106115288719529)) (lf 5436465227) (lf 131407546245291))) (node (node (node (lf 6198790635083801870468) (lf 132507192107217) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 3424615) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 69823216705583) (lf 119861129461846) (lf 69823216705583) (lf 69823216705583)) (lf 48934106505241)) (node (node (lf 117110136316053) (lf 210015244632158) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 15033475168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 13422960712) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 106113677893785) (lf 3309887) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150418326558640242840) (lf 128654940913716) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1071971074416656582) (lf 68726792478797))) (node (node (node (lf 253969) (lf 8892402629997261095088) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 3457393) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 105015911309487) (lf 139652607492186) (lf 105015911309487) (lf 105015911309487)) (lf 119311441666201)) (node (node (lf 100615985504407) (lf 141304358969537) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 1105937) (lf 11745452199) (lf 11745452199)) (lf 125908377215173) (lf 53332690034719)) (node (node (lf 6241394717) (lf 3359011) (lf 6241394717) (lf 6241394717)) (node (lf 105015642742935) (lf 16644186232) (lf 105015642742935) (lf 105015642742935)) (lf 129206375243971) (lf 130307497435301)) (node (node (lf 6644129827) (lf 3375433) (lf 6644129827) (lf 6644129827)) (node (lf 104466222637210) (lf 136351656640566) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353743) (lf 139104127639725)))) (node (node (node (node (lf 1597575) (lf 69826438324327) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 3539287) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187765) (lf 125357211287616) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253)) (node (node (lf 401425) (lf 991320) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 3383707) (lf 129204361715875) (lf 129204361715875)) (node (lf 11806208975238779502624) (lf 136355146301546) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 52232909905947)) (node (node (lf 84628054252200188107210772) (lf 3260675) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783081) (lf 14630469639) (lf 106114751783081) (lf 106114751783081)) (lf 927851487757353094) (lf 53332555800657)) (node (node (lf 6375612447) (lf 3260715) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 138548666662936) (lf 31339638497305) (lf 31339638497305)) (lf 14027432139) (lf 1080992018976014504))) (node (node (node (lf 188423) (lf 1144046262788374702) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3514795) (lf 100616656707747) (lf 100616656707747)) (node (lf 35738356244535) (lf 138551887888456) (lf 35738356244535) (lf 35738356244535)) (lf 12617996332616565440534)) (node (node (lf 10403111059) (lf 208915598639164) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 12214255621) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545776) (lf 68725718605901)) (node (node (lf 7969822190145161576584) (lf 3162383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 17046757502) (lf 3959840803) (lf 3959840803)) (lf 128106595147973) (lf 1153045214430691488)) (node (node (lf 53328528793629) (lf 3473719) (lf 53328528793629) (lf 53328528793629)) (node (lf 136901614297257) (lf 138549740404776) (lf 136901614297257) (lf 136901614297257)) (lf 5302214727) (lf 130857723322538))) (node (node (node (lf 368657) (lf 141303419363537) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 3359083) (lf 101716168335525) (lf 101716168335525)) (node (lf 96111964126363120197550110) (lf 128657222615126) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 66526963769369)) (node (node (lf 1237015) (lf 141304358887615) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 1089638) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 139103322218701)) (node (node (lf 120407194820755) (lf 3424537) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 14362484822) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 7084274890716363292816) (lf 3440961) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638576115755) (lf 139650057355316) (lf 34638576115755) (lf 34638576115755)) (lf 62128917192783) (lf 68727060930637))) (node (node (node (lf 385055) (lf 811091) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 3424627) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200551866527) (lf 131956428636256) (lf 140200551866527) (lf 140200551866527)) (lf 123709622493337)) (node (node (lf 118209782145171) (lf 141304224751809) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 11274616839) (lf 16040452263) (lf 16040452263)) (lf 8412670172895966150788) (lf 69825498701903)) (node (node (lf 85837127663781805736280084) (lf 3178789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552431766) (lf 17046839422) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314800843) (lf 1612349146651181126)) (node (node (lf 11476983971) (lf 3195211) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 109963645616186) (lf 1548349) (lf 1548349)) (lf 132506252353737) (lf 139104396091597))))) (node (node (node (node (node (lf 286727) (lf 9298226494919463764140) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3244369) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860085) (lf 12483084346) (lf 68723570860085) (lf 68723570860085)) (lf 6107619411)) (node (node (lf 1433745) (lf 2040037) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 3449251) (lf 58827831894059) (lf 58827831894059)) (node (lf 9371810785588483047582) (lf 128658162139236) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136903761928345)) (node (node (lf 7896026205551489900678) (lf 141303956119745) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446959) (lf 12214919222) (lf 62126769446959) (lf 62126769446959)) (lf 47834058006599) (lf 69825364451407)) (node (node (lf 10805813397) (lf 3227943) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 105563317338136) (lf 31339772813337) (lf 31339772813337)) (lf 1053962173398212802) (lf 136905372803301))) (node (node (node (lf 1089541) (lf 69826438291535) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 3391835) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665309) (lf 138551351017536) (lf 103916399665309) (lf 103916399665309)) (lf 52232775721043)) (node (node (lf 1712273) (lf 17249018089) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 3539327) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 106115691389089) (lf 139654083887216) (lf 106115691389089) (lf 106115691389089)) (lf 12765570287405265141786)) (node (node (lf 101715094462613) (lf 3449251) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607917) (lf 835591) (lf 132504104607917) (lf 132504104607917)) (lf 48933166964805) (lf 12986944727638820388896)) (node (node (lf 6375596055) (lf 3309873) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023577) (lf 105564391079976) (lf 66524816023577) (lf 66524816023577)) (lf 14832771277) (lf 59930565173291))) (node (node (node (lf 1368199) (lf 62129856716849) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 3391845) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 35738356211743) (lf 15302557796) (lf 35738356211743) (lf 35738356211743)) (lf 118761685827734)) (node (node (lf 29139004497941) (lf 17249050845) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 13422362629) (lf 15906218155) (lf 15906218155)) (lf 1597507) (lf 123709890978005)) (node (node (lf 50031738724379) (lf 3326223) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834789) (lf 12080783412) (lf 33538661834789) (lf 33538661834789)) (lf 114912455598217) (lf 7181475939)) (node (node (lf 53328528777241) (lf 3277113) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614280857) (lf 109963242962996) (lf 136901614280857) (lf 136901614280857)) (lf 7449862223) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 141303419347153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 3309933) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691405471) (lf 123159932829786) (lf 106115691405471) (lf 106115691405471)) (lf 119311441764553)) (node (node (lf 47832446984211) (lf 140754603065534) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 16643981317) (lf 4228243495) (lf 4228243495)) (lf 11953832472922519257092) (lf 9298167940976811344028)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 34638307680295) (lf 15301640209) (lf 34638307680295) (lf 34638307680295)) (lf 58829979639883) (lf 1603340847750348836)) (node (node (lf 1335331) (lf 3227973) (lf 1335331) (lf 1335331)) (node (lf 11584825526706189451290) (lf 117659958689846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 101553310987325458780586000) (lf 132507057873125)))) (node (node (node (node (lf 548899) (lf 69826572574827) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3277139) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221977629) (lf 138550948364346) (lf 35738221977629) (lf 35738221977629)) (lf 6107586579)) (node (node (lf 1695879) (lf 2072789) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 3391869) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 35738356228145) (lf 139653278580836) (lf 35738356228145) (lf 35738356228145)) (lf 1794139)) (node (node (lf 13745439023113) (lf 9482770506747171569856) (lf 13745439023113) (lf 13745439023113)) (node (lf 91880723694654925561987088) (lf 12886007872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630687948871) (lf 105784551419033653416149022)) (node (node (lf 14832345237) (lf 3408169) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023607) (lf 119856968712216) (lf 66524816023607) (lf 66524816023607)) (lf 7315497035) (lf 128108474212521))) (node (node (node (lf 565253) (lf 132507192090831) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 3277149) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472877) (lf 119860189937736) (lf 139101174472877) (lf 139101174472877)) (lf 52232641470535)) (node (node (lf 3422724115) (lf 141303956185305) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 1089553) (lf 3020251173) (lf 3020251173)) (lf 141300197744801) (lf 14765744282)) (node (node (lf 88520954912905) (lf 3178761) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497320592) (lf 16107044871) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12101460473106039095364) (lf 123709890896033)) (node (node (lf 10805829783) (lf 3424565) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974313) (lf 119858042454056) (lf 101717107974313) (lf 101717107974313)) (lf 15906611405) (lf 13355929156955920744490))) (node (node (node (lf 79790579942186610048679940) (lf 1657386792661942320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 3539301) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148527) (lf 16644735096) (lf 34638576148527) (lf 34638576148527)) (lf 66526963769431)) (node (node (lf 117108257235091) (lf 1153060608667254972) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 14362001413) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 12885426193) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 119311039013001) (lf 6913024067)) (node (node (lf 106113677910169) (lf 3522875) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614182553) (lf 123157382692916) (lf 136901614182553) (lf 136901614182553)) (lf 13893198023) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 132506789224625) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 3375473) (lf 101716705222793) (lf 101716705222793)) (node (lf 140200686117047) (lf 131956025983066) (lf 140200686117047) (lf 140200686117047)) (lf 136904298930391)) (node (node (lf 84023517546408279781031942) (lf 141304359002305) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702695) (lf 17046683653) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 53332690034775)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 11437233557518980268054) (lf 16107044881) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410416455883) (lf 15638241445)) (node (node (lf 2886000675) (lf 3211591) (lf 2886000675) (lf 2886000675)) (node (lf 105015911211163) (lf 12214648886) (lf 105015911211163) (lf 105015911211163)) (lf 132505178595533) (lf 130307900350669)))) (node (node (node (node (lf 1597573) (lf 62129856897071) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3424599) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810925) (lf 117660629778496) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237781)) (node (node (lf 927837191354318982) (lf 1745077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 3506557) (lf 129204227498147) (lf 129204227498147)) (node (lf 35737953509409) (lf 16912449638) (lf 35737953509409) (lf 35737953509409)) (lf 51133398278171)) (node (node (lf 31338296188949) (lf 3195139) (lf 31338296188949) (lf 31338296188949)) (node (lf 97318524526761) (lf 1736839) (lf 97318524526761) (lf 97318524526761)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 2214846491) (lf 3162411) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542185) (lf 128653061865496) (lf 35737953542185) (lf 35737953542185)) (lf 6241755205) (lf 136904835670185))) (node (node (node (lf 1613957) (lf 140203773485263) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 3408225) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298010295745849426076) (lf 128656283091016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 12617996333166656897046)) (node (node (lf 5570256915) (lf 68726792364093) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 11275378728) (lf 4094042157) (lf 4094042157)) (lf 141300197695649) (lf 53332555817037)) (node (node (lf 7969714099905612644488) (lf 3260685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 16912449543) (lf 3557187619) (lf 3557187619)) (lf 12101460473106039078920) (lf 141302345375905)) (node (node (lf 12819095703) (lf 3359031) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 128654135607336) (lf 106115288719513) (lf 106115288719513)) (lf 5436465223) (lf 130307900137643))) (node (node (node (lf 7379382255801213173892) (lf 141303419363561) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 3457383) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 69823216705567) (lf 123159664394326) (lf 69823216705567) (lf 69823216705567)) (lf 66526426882073)) (node (node (lf 6641530511650192507012) (lf 210015244632126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433647) (lf 15301640197) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 120407060603027) (lf 3277079) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 1736721) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560226109437932765320) (lf 106993846205060452603936802)) (node (node (lf 123705863938201) (lf 3350935) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150449853405299277976) (lf 131953475846196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1712209) (lf 68726792478765))) (node (node (node (lf 385041) (lf 9445818464107209818288) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 3482023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 105015911309471) (lf 125359358771296) (lf 105015911309471) (lf 105015911309471)) (lf 136903762043033)) (node (node (lf 118208171548823) (lf 141304358904033) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 1187975) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 4093878293) (lf 3391779) (lf 4093878293) (lf 4093878293)) (node (lf 104465954168998) (lf 16912449553) (lf 104465954168998) (lf 104465954168998)) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 87650737709102135901454371) (lf 3408201) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 855787295844155546) (lf 138550679928886) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085556937) (lf 139104396091621)))) (node (node (node (node (lf 1335443) (lf 61030076833871) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 3178841) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187757) (lf 12885737536) (lf 106115557187757) (lf 106115557187757)) (lf 14832803989)) (node (node (lf 663569) (lf 991288) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 3408255) (lf 129205167055019) (lf 129205167055019)) (node (lf 11806208975238511067168) (lf 138554169589866) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 12765570287955625001034)) (node (node (lf 84628054252196339615170568) (lf 3293443) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 15033171975) (lf 132503030849705) (lf 132503030849705)) (lf 963883583378350214) (lf 12986944728738600517712)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 139648178307096) (lf 66524279119913) (lf 66524279119913)) (lf 13758980293) (lf 1117020815994978472))) (node (node (node (lf 319495) (lf 1080995317913600174) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 3195235) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244527) (lf 139651399532616) (lf 35738356244527) (lf 35738356244527)) (lf 119311441649815)) (node (node (lf 84672462880915) (lf 1711436585126035516) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 12214902838) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545760) (lf 68725718605853)) (node (node (lf 7969822190145161560200) (lf 3211535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 10200743953) (lf 3959840787) (lf 3959840787)) (lf 128107132035271) (lf 1153045214430625952)) (node (node (lf 35736342749209) (lf 3506487) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297241) (lf 139649252048936) (lf 136901614297241) (lf 136901614297241)) (lf 6375989323) (lf 1071986469458493610))) (node (node (node (lf 630801) (lf 141303419363505) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 3391851) (lf 128104447402149) (lf 128104447402149)) (node (lf 96114251527134608856825886) (lf 131955757547606) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 66526426767385)) (node (node (lf 47830433718291) (lf 17181958382) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 15704342533) (lf 7449485359) (lf 7449485359)) (lf 42336097181763) (lf 139103322218653)) (node (node (lf 120409073901723) (lf 3490073) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 14630469649) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 1603340847750594628)) (node (node (lf 8264866511433774596240) (lf 3522881) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638576115739) (lf 102266795671606) (lf 34638576115739) (lf 34638576115739)) (lf 53331750395977) (lf 68727060930605))) (node (node (node (lf 647199) (lf 811059) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 3473779) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140200551833775) (lf 136354475212896) (lf 140200551833775) (lf 140200551833775)) (lf 119311307448473)) (node (node (lf 118209782210711) (lf 141304224686273) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 11275395112) (lf 16040583343) (lf 16040583343)) (lf 8412670172896167501956) (lf 69825498701855)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 104465886920854) (lf 92369177608216) (lf 104465886920854) (lf 104465886920854)) (lf 129207314768067) (lf 1612349146651181094)) (node (node (lf 93469629776035) (lf 3293515) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738222026805) (lf 14228602938) (lf 35738222026805) (lf 35738222026805)) (lf 8265082710607389065360) (lf 139104396091565))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21043dd4e8f8f8e1d7a746c89f16e93a2e117877e9d13179438f4e87845e220c3bf8d5d9aba29ea742c36b1d072a84740ca87137539fe5508e7d950e295273dc0f9076e04f273bc0a301420e041d08e769cf3204c5b64e77968203e409e4e7587fe0f92739ce3306d629ec54889b89ce30ccc53cc92d14f2220a737ca15152229ea736c0a301420e041d3813d168139ae1d388a09cd30ff445e4e6784160d5a732c20b1a7d398e28085549427284c4968a350e412bde05180a1010a2bdc0818109076204fa730c0e50c6d397e186884a9cbb202c3be4e5b901e235272cc80b11bd395e3a387609cab160c3594d5b8886356a4efcaa7093624ae49589de9ca729143b04e51903a1df2727ca93124e29243b04e4d8df22352725ccc71c69092e125884a9c932304663ccc71491391e2f288509c8b20743bf4e4390161dfa720c4e50ebd38fe30489149c7b1f3c4604e3b81ca38e621e836c9c6f08bc3c04e358f9e22ea719c33b110538c63a38e2f8f921d7a716c1c5018e0472715c011130a245e545891699df33bc0414e2981ca0dba66ec50b0bca212466e8a6e9c4f0ccc1b64e258f621eb42c7856a9c47031c1a84e2187fe126a70fc39b066a0ffc1a749319262019a666cccd126538765ba8e1b8c962272673c88916b1245648a8ce69c33142c31a4e178f9e22e270ac61516b1384e23784c29993104445e4a6d8ebe3324524482b810620ac4a28a3114d9384614182890d421a7c0a3814b0ad2159467149fb951227ea21ac4d70b3e13f2219c43500da10ca707c7451929383645e8a8d125a2a6c66c4d858bf636126a5c4311a95382e1da83769c13076436f873c9c0f237c47184731a2138162d780730dbe201a701c5ab09f933de36b8cf69c03146c26d4dff8ba2172443c4a5d91822a344968a5d14f21eac34d88829bfb11c4473c83511cd37ee41985f310f137e623788e29bef0f240ed813c9ba71a0c3a049ad9ba626b26fac66b0c8937ce329889c9be3196444e4def865212f26f6c39b114137ae327889c9bd3193c4514de78712228a6f2c381113d378e11d827a9bc308f41bd4ddf8a32191a6eec4531b29376e45c8dd99a8a2a326ebc82d1a1d375654988b89ba72a444c74dd1953a29126e7c44911b1373669b86349b972a1c50b4dc9953a284a6e3cd2914893716041845d13a7250c53589d29b871d346e0c50b0ef936fe1d088a0822b35945738115113936de4a88a8912dd362e2dc8d8a9aab0f046aa4a33805e00a46db49479466248e0418923128d36f620383e49b77181c37786a09b732b6c6d38ad69b6f179429b4db589aa14726d9c16107f51fe63fc80729b630be41f941159aca2b9c08a889e932b24ac4ca4daf904e23524c8ca87132136b66a28a449b57369445e4da9936e24b44c682569b4f00bc0168d3e9b0b1fe443d47fd8ffa36126acc46f1ab1369666389ae9b47204c6d0c7450ef9367e3a287809b3b1d14409877e9b371f3c3b24d9988c60de26cbc47907e9365637c88d89b27351451a4d91805a00ac014812306ae363e6c4895a9b1b0bec04b4d8b8b7623526c4ca911359361e5488a469b0b1ffc0394d83947a257a6c0cd3511ad35fe40988d693b326dc54e89d892c32a244b04d7d91b2171c46b4d7b8106053c49f89639516258a6bcc7d91a4d35de6b889aa9aeb108c1fa4d73903223526b8c92d153623626b7c329098535b66b28ae69ad72a6c4968a6f1095264e20088bc925324a44c94d69910626ac54e8a789acf15f43594d6591122b2a6b1ca91151d358635c8925924a2a3c45e4d5f99be26aa6aec92514a5356e37988d89ab30eb41bc4d578cca190a6aac3290989354e1de837a9aa315fc3594d4f8d8e1aba4dac92b136935361e5832904f9352e21780729a9335144fa4d47949626c26a2ca9d1535350e35c88bc9a8314243be4d3f8e8a1d8a4c3ca85130d34f61f189c9925a272269dc02d00560d4a69cc78909ea157269bca171a6b2a1c55049f1950a27c2699c74d110534c630387010a1e18d2697c5010ef934b63338644933b29ac4ce4d2b866a101c1a74d29953a2942693c7450ec134963ee87df00cd348e1998a9b154224b449389ab13b226ec1a8849b021a0db2690c2d90515347e4fd8a8913c534462e98d109a3b0a843e24d1b8e8e1f243d64d198e8e1f3c3d54d178e8e1f3c66a87ab1a2b2a34689ca9d14b9344617f80969a1f23c446f4d0d8e8e1ec2685c47d08f6025a684c8331a0f23ac46f4d0581d2039c6684d03937a340653b8a5699ff11f44744cfd82c21aba525c929149533ee072836c99f308bc1b54cdd925a3372670c011041a338267bc6d500e533d63de87c505a6168c0394cf38cea1912678c839106e025a677c93f19db019c48cc919126533ae4068c7899d320343bf4ce792260042672c57f0f85338e0088ce180ce244c544893099bf2a744db4cdd94a21df23f9c7f50fe601ca66dc57d0d55336622988d699af1f6466ac4111175334e28a857909b533461198235199f00440418917151624fa666c919199724fc0414cc99172331e4938a92998b0e3c44f4cc389ae1eea660c3bb027932fe07c8644997b0e3c4504cbb87362f8265ccbe1074a2e8a65bccb718ae19646164cb78c9e194c6184cb599662f841cd8bc099670e241c78bc4996331643278c76995f313c620864f1889) (q (ReplayFast.packedGroup 6 0x36647ab8c4f16b22c5c1bb8f5918a63cec624823d045203745668a171ea6221c7b38c4d0f260ca445984bd0256222c0c4841f03be0894340805704fd3d9e7a983b51b3203741bb822918923d5c6278b171eb2314c79d8f4b1882285c7b18c471b3a294c5488a8f1ece22cc09588850206314405e87d907ea0ff445d4f67988e0ed41bb8261097a0ff42118c511ecb1f6445d4f63876a36640d78f539e9631041da8d991eae313c1bb8f5918a63cec624822901ba285c26184bf06060ca41fe8c4d0846204c6288887188e3cfe3ec8f48942f24144838f3f189a311455088130df22a1c50b8a550c6e21f43bf4f4b962e2d6456683b51b3203e41bb822918923d5c627823f1eb2314c11e80ff012e03f40128f4b00ae146c320866f188a3d4c45488871116311c3a28f630efe29545438aa111aa1bcc62185790d56136c2d584fe9ec72b344058813103a3134625832910e609fc3f682249ec336747afc8491d5b3ab45284f53915e098426184bd0312077a7a5c51b0ce6190279dc3b506ee312411e823f0452192c7a98c411eba2e2c79d8c2b0c9a311448381db116609842614f3b876a3d4c6208f5d1716192c58b8b59159a1e5c7a588b3188e24143a28f3f189a2a844098f3a9ebb192c3288655188a30ac4838f5b8f2e22ca7acc8f511c53d5e1da8377047a08fc6cc8b1716b22b3444d889d0c963d4c6208caf0ca6195c6158b8b01e2014c79481db004a04fc04b85150be2156c13084bb1eab107421080da9ea7192c58b8b59159a03fc07e8097004a146c3204f518af6136a7a7c60718853d3648485fd10f13d2e1da80f100a63ca401280970a2a13b42ac4f4990963d1e45d8d6314e136c61fd83f3030633d2685c38107122f2420e84ba900720fc6858db08ff31fec3fc4801900201c44014f4587360e2460a846317c93d0e54489ec9e831d843b3874909cd3cfe482890711ea31346228c531c9a3cf64098c489e772a1c52a877e9e730cec22983e49e6f2a4c51c86c3117a05cc3904f3588b63cce38688d89e63039432a86389b0321fc52b88d68dc7360452a46e18dc61b8403946df8dba1b7c0394f2f8dee1c942db86349e5b12c425283769e57179440687cb10913ca62368f2781ea0de2792cc0908023082791c38b067610f41b54f2194f6220a78fc5270a4a1c7a6c6c0471b193c7641a847b11c13c6e19a833317bd3c6624088e29e27082c7898dd09e2f06dc3244e6f8e8a1d1c6484e339c6639bc7304d5d8a16220c6ae877c9e2b2a2449e4f139a8e0d3a788c4d70b05371e3be8dc70ebd3c3e4418e6f0c693c3647488df08d22442785c08301d6250c53589569e1310ec4744f07866a0d3a782c47906fd3c0e09e813f01720422780ca9311813bee3a28ec69cef2a1c52440699cee2dd444280689deb2a1c4ae4a5794ae2a8a5b0c44900d70ccc66483831df501a65b08ef51cee2dd4034806b11121bb2496c7d9125a368a77fca9313f32a1c4fc4e779cee2d725b4c89316d13bf63a6881d1d153bee5498ef99d020db24e0c9e113813bde5b08ef58d8e2d62755c021017a395273bcb590c2a3aac73b8b471de7225c5ac4e779cee227a778c80b0f793bbe0808eed817a0fd25b0cb6116b13bae28086409d1b340450c4b61911e2d82744c745102634d644188d51a6a29f273cc64d1d1138564938da296c33bac5b48e1516c2029c051806900d61ad45bc86e90e823a3457b8b710fb222e45498a8714aa3bbc5ba88f31cf22df47768b5c9ddf2de40538e15014601a403586e90e823bac5b486b51d1a2bdc5b887d911722a4c5438a551dde2d7474a8b5111f62df4776c6410a023bb2777ceeb16d23854034806b0dd2029c05187411d1a2bdc5b88b790d6a2d843ec88b915262a1c50b83810142181c44e86530cae2d545a0813d027e037430e80d50aaa2d1c280839b0c7a2d4438188fb16f92bde484890316a22dd41cd8e9515ed3a360538e15014601a403586e90e822d8477586b51dde2d747468e7996f22da448188f316e22df43ec87031cf13bbe0538e15014601a403586e90e822de47758b690d6a227c5ba890311e62dc45be86410fb2140445c8a93150e2954776cda316d93bae034806b111a224c3754ee990161eea753cea71cee2d2a773c43b06ed3b9632f88a49dc72a8c4278ee194ee29d257bcaf7168d3b7e22188d69dbb142c6d04edb8f92395a76cc36d1a0a0daa4a0c94101053b5e2858ed58c6a286452bca7714ae1df2769c80b10ed3a0e229833b11b23a0c1b64ed191de37e251dca3d14753b3e3e588b89d9b00840b08e549d9734543d64ec989d61e62763c7d90ebd3b1620388bc9cdb0e6c44f4af7871e0e9c7368b4b168203c406a8af69d8739a41fa4ec191420e9c5a04ebf9b9228d2496ca51125a2a3445c4ebd8cae228a75dc1fd05493ae632988a29d6f22245ba4eb59a522a32759c8bd04162a64758c9b5069d3abe4248a9b1d5b2a745374e799cf222e2755cb4b16b23aa644f8ea7814602841c08389072a2d1c5a0866b01aa04fa752cdd911793a8e45c8ea19bb2235273cce7915193a7e39088bd1d3b358c51b4e9b901a1d343be4e9986660d3a74bc5011cb93a5605180a107020e3c1d38b4b168203e4335813c9cd719747354dd18416349a4dbcdd1136d249e52a89271d272a8446a4e79925a2a6c73c88d49d23) (ReplayFast.packedGroup 6 0x17947d8434d962e2d64566805102562f946158fa91f5e3ecc62983cb110a31444438c471f6a015c5c587d9111631245e48745069a31143378fab06d20ff445d8a9312bb2a1c5248a550ebe14946d143698e8a12f41308a171eed0d362f2865b070e1d143ec884914e629c45378a8715222a74524895d14aa2a3c54d87611b3a22ec45c88d711aa0d3438b836902393ed61e58887188e19dc4428c4918a23eac3ec85e5188a076c26184bf06060ff47a44fb39f5e238a7d8c3fd1e8f3d1c4244faf9f52014447a890511fa241c6298c4d18a231146248c2b0bca22a47d5cfab1f5b221c6234fab8fb221245398a8714aa3dda7d4c3cb16b22b344058fa51f5231343c9832910e612f443c8421083e16a40394fa9901623847d3cf3d18a53e9647a890518a63cf46264f878e8a311a7c1c89f189d3dde7758da293d313244f44f758cba227248bc917002127a64258849061e16444d384e7146227a27aec65d1145014602883cb1eab37946274eed8d723b3a48cc30f00ce24644d149bf950a279a1f8c29f07e501460958be507e222545e48eed17160e1c0288887137d3af64408e6093cb2a2c4f2495f9eee12fa1f8cc4700a23bb44af83f11716313c32b8f8a87e30ca4626805107e21e5c45988850d02314462287d91eea0ca462683031e7a3e1a4afc12b17ca01447768b8b07e212f420e8bc9070e257c4dfcebd189d257e0958be5171612f420e8bc9070e0ccc26181bb083e0ff40728b59159a1e5c7ae88b31abe1a040258f5302420fec4af8f8d147a09dc4df8f829ddb0fc402886251f423d547764fa38f92312a7c5c89d189d3d561f88fa100a601445668f8b0d06076c09f8f55097d3e863cb8f9f8d0e22ca7cec7971f373e146274f978176060406d4f8d83f608927c4c1fd07e53e1e6b58e4c9e071ae445c4d5f866609fc13e820104520d3c6af836e87e33c0c1f880510c4a221c7764f6381ca2e2a7a5c36f040208a413b4f0387e201443128f031dd93cee6ce8c489e07311c0958be500a2148c12488f5120a314c6268f9718913bb66278f4b11391efe029855c87e304ac5f28f6307e112ce6ec88ba87e33e2418e84b3162e0144312812b1dda04240d981050652313425c8c470f7e3e1c6298c4902562c5c79d824703fa0fc23dfc0530d0e1efc7814f899f12314c7c68c489f332a4454788ba9eab02e47aa49bb950e08a44dd836e9ebb2b347ae888b1716014c13f827d03f208941678f9185860fca7c6c0511f1a313448289091f153e36623812b17ca014429182491f2e313c7c58f8d1f213e5e409848b16ae2b2c47e890718a231143ec8e4d15422a7c5518f57150e2a4453b89e7149229545478a75150a349c6ce88bb1096269411a82bb061d3e2602888f51f12313a79dcc4f0c4a3cec44e4f958fb231427c3cf87189d3e4e40588e89f232e2c7c7c65711393e360958be503b624f27c5cc4f0c4a3e127c4c6251f0f23ec7c2ccaf113901460288c489f0708a41b749ed93da2f227c0c88d18a13dfe11987510efd3de644a8f6893a717dc39d445f902a205c04189d308bd3dde7a983f49a171e5c33988b280a33ddc028812b17ca3de46858c4e9efb207446a4f7b85420fca7bccc410ce6190a7bbc0511ee631027bac8e318a53dce33a86429ee322445e4405182562f947b180509edf19740904f63912a2f2444389ed9ece313a3dfc1b307e901460958be5188e014462787bf1a15200e40987d9109622ec18183fd09791efe3df8c471006314c0958be500a2313c6208523159a03dc0298f6318a227b462683290f2a12f413f827d083a107c7b6c1f904493d8e0298675162e2d645668423097a12fc18e832303aa025c03985190bda15542748e030b5a233a4f6c12b17ca2b2c58a87d913da227c622838903b62f2420e84be8f7f04ac5f28c4700a2313c3df8d0a9ddf06bc25a8eee9ec304ac6858be48f7f311c4018c5302561d146208b17159a19d402980f31ec63134194879504fe09f4100822903f20094123851705ea0bf42ac855b09ba10d443387630f7e29146258a9d103a29443bf49ed902627b446b88d5113e22741b087191ec13d8e623880302562f940288c4f1ec63dae62888911ed13d8e6298c410cea2c5c5ac8acd0fb23d8a401c80311c53da65e48f678712227a401c12b17ca01446278c411006342e5c58cf1872a227a401c8f902562f9458b8b5901ee19d444f83891792107432088e90a3233c44014959860608a413a493d9a16227a028c0dd1882148c1248b1716ae2b2c58a8b59159a1e5c33988b31116241447a88fd120e2f246268c5318a2311440987d91ec62e2c1c389ed11ae235422d84590dfa020c320893d0a022a246d1892d125e294438b871300a22a744ac812093db204c3a28aa115463d5c5438a7713c6292452a8a7515121d7c6d1884913da13242db85109ec7204c3a280f700a603cc32085010a32145c6d18097004a08ec50b4f5790261d145508aa3150e29dc5248a5514ea1d7c6d188490b2213242734f53835a05fc0ef4f4b989e31043258caf0cae2e2c0298df69e771d144098c4f1882192c65786530cae24046158b8b18a2014c3ec8a171b46140431588d515422a8c5438a77149229d43af8849148f13742eb8554942f294c5288a91153a291c537876110960804181827482573d8c7a58c41076a))) (q (ReplayFast.packedGroup 6 0x3442080c0450201040e0228102820f01140834105808a0412122c047048904260228108865f02941974227806a089a0f0c0a303c1091e02382468487011c12144fd806e13f227cc03709f113fe01b84fe844b00d41124223806a088a110c03504412a6e0518f52951f00cc7cb4a7b8b3e3c4221ac037086925f6337864092271d143a78751002208444898a8912f929de160832e94eb072c1cc849a94ab064437689ed80e210e249ec053027923f62f685548d171cfc39c81db0d151e365488a7b1a6501463c688fd00a22c5c5ac846508ce025c566893d188a27b4627889f00a2118c5f28f45072a2f245c5841d03b635524f6c3290796221c3c988b313d2222c342868100ae09fc13e82d11ed924f649e838107960f246278f5d171524f6028846317ca24f46288885112227b2524c57d0f7524f63c68051162e2d642328467012e24f45244a5183aa1312524cc4f0e223d5a49ec05108d2314c3c6832911fa2c5c5ac846508ce025c21d88870f2637fc445893d11ae2a7c5488a8f13d21f1c45c86b50d721aac62149e990e6173443d493d86522c5c5ac805108ca119c04b8dff189211a46298463159a202c40e887318961fb468e8225048e09da3c6cc49189a23f43c68c4f127a31146f28c4900a231344f48c51113e3d147b849e980a211a4629881308c62f9454d889f1e8a0e545288bc91716311c20e81db0fb21314181884a927b3124626878d189e01442318be51ed601442348c531026118c5f2843b091609245ab8acb11ae2a6c5508a9f150e2a445248a55151e227c4f48a51188d1e3647e805108c62f942348c5308762d5c5658b15079624f46158d0b1f421e5c6208b8b11660394442888b0d0231445e48c4506661e341c38ef8927b221c623893d0e8a01442348c53102610ec46b8aa115462a1c53b8a4914aa29d43af8da312bb1494424493d910a3e523c6ca9315421e3446b48fd80a2118c5f288fd189e24f402888fd189e2c5c5ac846508ce025c4ae8909188a3d5e7da8c45189e1e542f9889d0c9632bc32e85191716281e029855a93cf15f42ea495d98921d1447e8c4f00a2118c5f2846918a610ec626881313ce30ac6f88c45120231443ec88d715362a844ae884893cf312402888fd189e118c5f285231ed601442348c53189a204c3a28c4f08c62f9458b8b5908ca119c04b85b308762d5c56588b50fb2242c46b8a9b10923d5c3888aa1153e279c5438a91150a29245478a070ebe22e42cb85e691fb3124028846317ca11a4629843b091609245ab8acb120a23f44838c4d18a2311440988d715422a7c5518a87152229dc5248a55151e29d44f48fac9f7b0e1c67d49e9902636743a287d91a4e368c11a88490ebe22ec15d85e513d1364e6c9872494c729dc5314fbb8cda19027dcc053027d29461c48a509f6f0d3c4d7ca87135d3eae3818c4294bf2a4452f493f82fe12fa499cfb11046020c49f8a8b12663eac3eb87d500cd3dde40e8c48869b0a44180412b8c0e3102028c34d189e01446158f7702553da62fd873e9ec3030c08e4d258fd61fb40394ccd85320fca3c6c819103634947d38ccd1f5504ae1a68c4f02562f947b48fb7188a0d34627878d083a12fc0ed8f609f6f0d3462780511f6b37c46154f159e2a020a692cfa71f6234927d9c5710f75200e32f8dbe8f1b0d346278803189a014461589090f193ec63618faf883222f27d5c8bb1172106420b86c100cd3ea617582e906d53e9e22d8fa58dfe2362692cccd1a493de6063841906a1200e1a68c4f00a230ac4018f7787922e2c32f83c11b7e2f22401c34d189e014461588031eed3cee0bc835090070d3462780511856200c7d24a9b94e629bc5438a9d14aa2a6c44f88d707120d845e48d9d112a311a401c34d189e04ac5f288030fb224f67bc8c469007200c6298845069a22d44858f3d189e04ac5f2893d0606212c5398a6f150e2a7452a8a9b113e235c1c483611792225479d8c469f4b3144480878c9273019c51889389eef37cc6204eef8e06285e30386349377063c39d493d97ca2c5c4dd84b5127926ee25d873503b63bbc3214803869a313c0288c2b11f61e366f88c448e5b1f2c45d46898d72310a1a6c05116b22b341e5834d142e2214628878d1006314c4dd8c4d065212f426183fd0842107c03983291abe31041e58b1716b2221c4598c470e5a2a7c5488a8f117638d43e38c4b10f620c44178733012e073c344472d9abe202c46a8e4d0e063114621872d0e661aac2d1887a9d5f1ccc43d4d5f90e616a443c4a51912a2f224ddcacd16b20f2c50b888518a2200c629878d02562f941a68c4100a230ac58b88871166311c44587d917920ccc5288eaf188a1a145c5805701ca0e1c4dd83fd1e920c0c6af49bb897a0fcc181832310963e3453989bb04f53abe2f28eaf1c9929467d38803942e238a3c6c3cb142e2214628834d18820144615878d0f26311c6248c4d0a16238c6298da314a629445488a9d151e29bc4014a17869a31040288c2b11ea241447e890718a631346288c450bca3e947268aa314ee29d4424895f8fb23eb21b4cd6314290d361e58051162e2d645668faf110e0d346268793065222cc25e84c30cde19dc445841f1ea6015c1fd8f8d04fd0d361e58faf110e311c5ac888518a23ea40288c2b1f66314c3ec8fb5069a22cc3378c4512be) (q (ReplayFast.packedGroup 6 0x407e3268c2aa03b34dc46a501b92562a9a80cc30d072e126280bc35107ca29d424d8169015a065c0a780c9129a259269ac74d103a34d280aca9f11a9404e3a68c94a023321c3a68c84a01f321c40e8c84a01b2224447900b97b6402665490031779401e22b845519dd401640e8c94a0070e7c44f5001819224744a74fff8e8a32627fec0dd06f13fee40e8bd29ff3052c6714ff7929a24d27fac09f01361c927f9cc7718b21bbc6344a89861a2a227f8c74517a53fbe19a8a249fb33f6444f4fdb9fb605327f6c88518a13fae3a885129fd311547854fe7966a3f965128a9e9b6f06640a3814b039a36dc0754fe3839a24844b94fe1979a1bbc5e54fdf988a310c3778c409faf1d247eb4fdd92de07326bbc4431aee2a727edc96319953f661cf8bc89faf1d2c6674fd58c0e18da7e9c8a11fa33f441d2839b17413f465d3839f17893f3e46c844318293f3644f8fcb9f960e4c1cf8bc09f972e841c48ba2953b0ffc54e4fc99f923f2c633870318ad3f2e37986f918a93f266418c650dde31d27e3c33b06d53f1614987c09f8731fc35c8c709f830a846d84fbf8c9e2eb27dac5e30bba33ba7d0ca77150632f45404f979f2e2e8c1d48b829f2f0e541c98b7e9f2b2fc43e78bec9f1b320c35c8c749ee30be417e81fe9b37322c64e8e6f1b353db61508d250f793dae69287ba9eaf012402286449ea7072c3914e458e9a3912675cceb1e8b32843e78c8e9e4332846538c991aeb20343d54ceb99422ce46474b3d9cde1f3c3af4b398e8e1d7a587cb0f19361f3c6444b3588a62362598c09110812cb642b88610f752ca65948b2d0cb2197c5c84b2d986219745c44b2998fe2e6c32d8c3a964b13c42aa4b2189d6155256acaf515a92c6e6758c7a962f028402b4b1396262e8c1c68b7e96270e8c1c58b82961f1f2c3ec8c8696172ba45ba8072960f2eec6068bd9158a322a581cc770cba2e4a57fcc770d7231a257dcb8f01ca2fa257acae518ae195c5c84af181fa0de2576c2c10f792b96327865d17192b8653e864f150d2b7676288b915b31f645e84ad598fe31843288b9a95932f3c5e5864f17b12b1620387d915522b066d288ba955f01bc0b146338c660dba555c7bb15162022110cbf514ee07f41bb41fb83f60882554c20b1a552a7619a839704160d3a548c57f09b52a2e3dd82c70f890886161822095130cec21e838b045e0dac4ec849884130824693402595ca0092543cad115212a165668a8a95072b145444a81957e2a1a53fcaed150929f656a8a8294ef2ba45404a6b95e229fa521cae114f929065648a6a947f2aec5214a3d95662902518cadd147d28ae56c8a3c944f2adc51849d7958228aa052c4631ae9025e5578a26808700c40214039955600e2013c02713ad00d601a8a7680b30bb405240578062016202ac03100a9013e01880568077026401d804e803b007404b401b8036025a00cc019012d0096598802495232c6c0124a8b962e0092544cb0f00492a1e5838024950b2ce40124a8396420092540cb35004929fe59e802494fb2cb40124a6b96260092521cb030049290657d8024947f2ca40124a3d964a0092518caff004928ae5858024944f2bd4012408d811a0092045c08b004901260248024808f011c01240438086009201cc0390049275e5548024811f023c0124045808a0092033c9d700cd00464eb80109353275c4d4498393ae260a4c5c9d71315020e5188082923f28c448f49ff946227fa49bca6b126d24865358920923b29ac48e496b950a25aa48dca851235288e5428a2292ff2a144bf4955950a25524a6ca8512991d5e545875693fb2a2c4fe4999951626624a5ca8b129525d65448974932f2a244cb495195122542505ca87141525a65438968944b2a4479041f7952207da50dca91144d272e54889ca92872a744a149e1953a28924a2c9e1128906ae4f081aa82fb27840be49cf93c2273a49dca3d1275284651e8a2a941f28f450d48839506220a506ca811105282e53e888292f729fc4414757947e1d5a4bcca430ead25de52087568c23283c3084975941618424b6ca110c2125ae506861083ef25dc0fb496992f207da4a2c97b03ed250e4ba81f6835725b40d5417d92d605f249dc96902f9020e4a28082926f250c04140679276019a49ac93500cd248649b806680232484008491f923e004248ec91d0021246e48d80109a470e1c691445f9026117a6e3c7451b8d341601e8d0499a300fc6684e078092381a489c02d122538b61cc8e2c9e5320346e14f11879e3e8277cc3b71e51382647c8dfc9c0724047044a338cb228ca6dac64f1bd903b601e80ec862702741894311813a0c4218ac09d0629073604d81cc819300ac064430f813a0c3a107c02d041d0846016821081df00f407740eb807a03aa11bc03f046d08e601f82388a23010428845138082144a273c02f09cd179e04f85e6809f00a402745eb813e17aa2f4c09f0bd129de1618f8c814b029453b4d33809236d201bc0371c05181605386048a430124290451f8092147a28ec0490a3913ee01b84fa80b3010c02c45ff814e17fa301c0a70c051806053860081af00cc06b40d98066036206dc03301b50cb6052832c865702941954331814a0cc20eec0a303b9078e05181e280ab010c02a41e58146079202bc04300ad34861568d2083bf028c0ef4d118092) (ReplayFast.packedGroup 6 0x2e6c4c58b7316662b9c22a8457066a101c7628fb111761b044498c8b041638d43f18ced124224c4665894f132e41f45508a9f135e272c1aa80c9001602b484850ada01a0f64014839f189e114c5fa839d1736262c2218c2516e62ccc1c0845508ae10ec19a8407116a37a473b89af1b9641845468a971a8a28ec2dd86c10d8640be856909f1ba240ba830c381073e0e746278de91b9626bc2298bf51736262c221845508ae10ec19a84071d8a3ec445d86c1215a28d46a2906111a942de1038354a163176439250ad873e0e745cd8b7316662b9c1c0902918c2427c10587e306aa33b449089711996253c0e680c90c163cba84fc39f2149418620388bb1d8a1b047d88c4f1bd2372c4d7845317ea2e6c4c58b7316662b9c22a845708760cd48148c61214a082c3f1835519da2484665894f0b8a0324055863a9bd3114c5fa8b9b13162dcc5998ae70886115422b840715263cdc84c8ec511761b0484f8cec93171be481d8c60805325dc7b089770052262c34789cd15262a846f48ec5136226ac38989291aca4274856402980523d864448b568053262c014456388aa115c19a84070dfa234c4a08ccb123633b483085630faa1d4c3d5498b935e2aa408fc8891f59045637e90771b161b047f1872480531a3c4e68a93154237a44d889ab136624a46c1898b213a00a476286c1080e22ec7d8868f1ec242b2014c02b0052045408f50ad91aa1a3c8568889210d42b622a8457126e332c4b390aca10f36bc6244f6188aa114c22b83350dfa1be438b8937199636444b3895719da0acc1f3814f210e3d824c5d09d15263b14360840711763ec4444898aa15b3b14360840711763ec422a8457066a33b4499820705661f8c15c83e7029e02dc005800d14f242b43ab498b88a61a3c5658be51716262c85850b597ca42ce5c590b1a10231026f4ca93066a34ec6f4909d91122c524bbc977213a2a4a857c4f50eed42ae07c813aa15324dc665894f20c2032405880ad14161ea41f34977a0f625dc84ec9af1552227c852507b913e2dca4bbc33512ee41ec015802915ce045469d865d213726cc6c1811ea0f725dc83d8f5d166541ee4bb8aa1080e3b147d8845508ae426c36088bb0cba1c4c83d8c4ea137273420388bb1d8a1b0435a8fb11142313c84d909d213f1f8c851509d9542115422b8ced199636bc817509b88aa115c19a84070dfa332c67682b320f20f9a6f4caa1139a3b143608fb108aa115c19a84071e0e409c853820319da24e41f38ccb133e1bf4146893311a925de6f48977113e2e6a6f4d09d213637a4573509d9bd22cca84dcaa10df2189476286c1080e22ec7d8845508ae1a3c4c58caf0c9e41ee4498c8b0fc640ae676907d1995262e37c89cd0886115422b8335213642646769027056626ac1f38dc9029e25e630580b30c6d25de4bb889f18c125de2218453087625e44bb8b0d20562c124bccac320562af24bbcaa1139a3b14360840711763ec422a84570d1e0cd484f909d0e262354499897707ce0acc67689391996267c5338819051a1f940fa8d69155125de46a844308aa114c22b8335080e429c4d889ab125229e485482070fc60ae4855814f001600344bb8daf12f2262c83d4977810625dc856c77b04a542ae4b28967130e24dc6d7825303e608e2854cced127224844c289a31996299c4b38daf1032053c18987e50016082c83d50a7866a409c1a88921015a259c0a7509d88a64272852cc4f2147224c645509f88a6427c84ed09d113e2fd284fcaa1139a3b14360840711763ec422a8457066a1c4c46a8933213e0f9c15989391242267c14690a18016003c308509f88aa114c22b80b7029e25944b3898712d624dc490800f1b5e081c81382b9047226c44948252a1332a8451c89712132332a84ed03b1146313a84dcaa11472259c4b0893712de1bf484ccd8b039a1c9269ed027056634f44d550979a0225ea84ac88718ed424e3c888b29b9b1c2c6e68daea1230a341f345bb8e42235438f81bb0b7612fc2618f15059625bc21b8167039941de37e9076a11f2f6c846c88f1791422e3a58749122d422640e8c7aa10f02cc077508583fa0a8a7f4c4571fd1420e4dc836d01ba190a840c6772071394e53c8e52a0ff15f43e2507d9b5e325283dc23904a541e60a086aea0ef362c38f50758a4a1c92839cc231026307a838cff51fc61c82837c2970f7941b61ff81c3093541ae8289059a0b24022834d0031951419e00e8019008d41961a8816b07c9418e3d6858f0f6141864b18999051a0f9c056814ea0bf26646654537809a14da82ec81d192d416e4478c52a0b3223c5d59057a006313a82ac7db0bc62122821c20b0e8a37444149042a0a7082c3b35051910a413e4448c50a02f2a9c4958a9f13962a844d7833508860ffc80b4d7b85ca35ea824cd95209e0f92806d00d20922f22827c9cf154d412e63c881318f94126806904b209141361cf9027866a409a825d003175541266288885189d411e307891aa08b0e9444f50438ec6332c2cc8ceca083223c64b503f9fa2227a81ecb6b164e33ba81dc66b207303e432150378ea640d63068a24a06708b41158ccea063177c38f502f992a38445da502d861a1262815c3b7205303e41bc50278806081c1a750258c1e18340a48ccea04727ec4984e11873e2282514c9cd145238441f15021988a)))) (q (q (ReplayFast.packedGroup 6 0x10ec19a83d9116a31c47e18ae716662dcc5fa8c2517363b145498a8d152e372c4f08d45147623542dd902918c2181c3268a0b0d3e1a842e084d30296332c4a08fe9122e27c47f5863c8ef310ec19a86891d8a2a4c5468dcb1a8a310c37988d517ca2e2c1bc80dd01f23104303863d14161de462449ada1023f224b8c029201a26b45d88baf20ca10ec2298443174625c485ecbbb1edf22245d5497192e22ec24d6cf6f135942ce4448c44a15b227c63f4f6f805240347b7888921593f767fa90770e423c540b88fdca15b3dbc85686b91d8a2a4c4d78aa9113e428a856c89f18e1419635c86f3203f3b147fbcdd911b13dbe7c18c430d723b148568a929b1f221c591402980522efc6298d8f1af70e7c6bd4ef5833e02cc0a74d8f8052363a6c8c88918a5363e629889f1af7222465545318bb2141c29846f783521bdc66541239126323a014c02902462ec269ec335080e3b1445d859b1a7a1ea40b7817907ca0d444d789cc824731144d6839f024526b6622889f0247222463f4099866a101c76288bb0b3602643d4817502f23de46c781228f531b144908a2e8133081c81382b9135a096a014c68f201a00a404c8bab0f52421c4cecbab1f960e845bf889d0c9e40ec5d6498b8036289a3d4cab516860cd4203807f0f5223645508a9f135e358c4e58f0706a23b141f283e3055e07ac05686c1126a24e4490897f133e259c108814f1c6a25e603e828c8f5301fc57e8b43066a101c37f86fd0f522a4c54689af139235141a883e507c6235c0568d7a8f533b1438988a1210d026619a840712f202641c2839f073a065c46c8aa1153e26bc4e583e507c6358c19a84071d8a3ec445d86c1056622245738b73126a25344498c8b04160d5438bc0ad01910b9600d8a76832f2224090cbf513162e6a04cc97900fe2224004407f866a101c83240098d1e0cd4203809900fe2a4c54689af1392351469d8f07204e0d441f283e31b2a235c46c8203015a0b9437f814f12ca259c4a6899d01920a343d48a0b12d600248488b7301df19746df407f8d1e0cd42038ec511761b0469e907b01de23645508a9f154a3bd44d78e81139628ec69d8f0706a20f941f18ced126a24e410180ad214e28144a6899f00fa01fc0cf819701920a341b687cb17ea197409040ef9d8a3fdc3898ae71bce2af204cc68f066a101c1af871715262a3477a89af1392351469d8f07204e0d441f283e31b2a235c46c8203015a0b9437f814f12ca259c4a68955133a0324077828d0f52282c4b580092122026c04c8f6f16e51c5e3478335080e3b1445d86c11a7a41ec38b88d915422a7c5528ef5135e272c51d8d3b1e0e0d4455483e507c633b44988921040602b48538a05132e253c03e807f033e065c064828d0f96048432e90a482431c94090804d0bd11c5e76284070df21c4c38b8ff71b222b3c81d8ab09fef3b143898ff711422cca4bcc68f066a101c5658b57162a415c8598381070a0e745f28b8b2102310437c8d9515422a7c4d78dcb1ac6272c7628fb111760f943608f411262248449a8961129e25e4325901f1f5a22cc3ec8791189925e64bc80c9029e0d540cf82030c7618dc268891aa1670cd420390b317ca42ec832cfb115262a344d789c920c942ee5ab8acb0d1e0cd420390bb11b22a8454f89af1d02358c4e5836d1d8a0f940cf86c1214d42ee58a8b5715961a3c19a86f91fee42446208d63171619dc84150b3962a2d5c565868f066a42ec6ca88d92166426484850bb954242b64d78aa91f5942667d88da51ef1424637e86ff066a101c7fb8a93151a26bc4e48d4506a20f941f188d7018635ea7fbc6fd0dfe0cd42038ec511761b0469e8ced1272332c5338ff711ae2a8454f89af1396429c1f24ff7866a101c41282e510360f8c3f289cd135e2aa269ec3351a79366e7fb80c8805300a45d58d9b210f22245dd507f952e28ec39050318d8240c259ec7a31679366e2298ba30876366c815c38107422dfc4a8889c9e5f224c5d94d9b88a62e8c221843b12e33d745d38b7f076e22844a8c64f0b8b40a45d64029a01a366c4448029073a0e04229840717ca2e2c8408c410b8a192c80f88b31f5a1e441058c4d18921f646938cc71175171637c8443182a2d5c5658453213a115422b843b066a101c45a83d912e22a4c5468a97135e372c6a28a3b11aa16ec36086c3022a081c1aa8f2f019225244a88f1501d6171431d4f2f8156182c31b411599da045466549718df2110c2298b571596427422a8457080e3b147d888bb0d823d04676895312e2426466581cd1b96421c5528a3b0e4a3cbc2db860b01d618ea7a0c7e31f59366e8068029073a0e7c1c0844308aa114c22b843b066a101c6278ae716662dcc5fa8c251736262c856909115262a3454b8e77135e27246a28a3b11aa202c11086b52052366c63080630c9a41f449189eb14124294105835502e21c8c2f487d91e81366e1ce839f1736114c5fa8c4f08aa115c85d902a8443192c5fa8b75205231843268c3b1126322c10583550182188c26e84eb1df20de41bb80f1044229dc1208d9b20fe006a815c98b16e62ccc5ba8ae915ce1b3c3698073055640aa85dc065073e313c2298bf5073a2e6c4c588d5135e2dcc599845508ae1a3c19a907d21520d54105909ea15324dc854894f0016032285cd00519394246627845317ea) (q (ReplayFast.packedGroup 6 0x429c2f38259009a443a110c60708aa115c46a8e5b102620644a08a230442030409f813900ae037429186630c6e28546b18ec521b6445a110cd7b080e0cd411083550406082c88b8ec515262a3450589e10eae134c34f51178d7a1afc8035115951a278434f5113939e2a62888c407066a26ac4da89c91a8a2a6446c88d51cb63b1445d90db113e202c40c8c9d0f8e1f745738b3316e6401c7f4c16f1fd1443e0a58147019144360ed873c928f14f426a84f88e1f251c3874edb84163b6a885ce311b5a396a884ca4b12f5441e7708848a20b082c12b5059813e4162881c4551037206c46b5101971643fe0ed83b7097d43f60ed86711cf543ee05180a70e8143e64478c46a1ef203c46b50f584b6095c16d8312a0d341a480190f0a1e7223c62450f1911e313a877cca521db223c62650e98ce240e2872d0e721d24394875c89f1849439622190e520362362874cca3208a308a873c39f072e3092872c3ff2059438e8018ca2a1c307bc14650df9126314286ec64d0a1642563be887d0c693b8e40d83051dc5102e361840b11793d764498bc8935b42547ae89aca1b7102486cc7df1175092e6ce87d90496349a4d6d0951359435e6f88bc6a16b42d45e450d5857a22ea85fc3130572102445d4ee39dc6235a5a3c46d168d42ee33a9038a16f135c2cf84f8a16b2e0481d8ac8a12b002484a50999d3a1c8a84acbbf200642466c88caaa03341fc7625017887e11046674feb8396032279ec5e30b322122281c503216d081e4d78350801300241038c4492f31f6484a40098012081c5d545639fd6235a03fcd63137100a65468d45217d002680c80090052081c2b18979120a3cf48328c1518860e5c80b807f1b2a42ec85a4f3d873a419460a8f3d202e23624bcc97921221be48328c43216a0e1403f90baa123101c46c8a9f1ac643524bcd06512f23cf446c50279b4a3b1279ec39d16ae0cd484c906515962c548484979873a2d5c19a9099080e2a8454f89af1ac6272c83e8d2b204e3b1445d83e507c6313410186c10f9624e4853899f12f1158e2218c1508a6241479e86f9216a2d5c58a8562909b36941a84563866a0e7484c86f3080e21347628a93152a2a344d78a63139241f46958351204e158a426c335073a426446986fd0d821c54565884d18993cf679e840721ab22ec4afc95f18993cf65468d451e79295e413850914ae36ba85bc6090c6942b66b19082a0fb00ac0168354a0c340ec5f95059813a213a426cd7b200e2c2c18487df13623b8442645638186080c2b14fb5813e3ed281ecadb207940be3f084e6a03300241038feca00b27bc2884fdd8bca213a6f4c7bb11961aaa585c39d1c46409c676499d87fe40624b7c44311b1100e2e5860284430cd420190b6840f222400441cda0762e720b4c5cf0b0500264ce8c4f133a2eec82c8009070a2fd41ce8b9b07022dcc5998ae718fe04840b48c711f864194762843b08ae115454690291a8a318446a860707be428a0b4c99d20b22eec004839d02d22a7c6b18ec518fe1b0420388bb1f622a844d78b7315ce0cd44498c8b0416383c3f18355144a24d4058894d019105a6347899d1776416401488b5121e00241c28c7f073a04845fa8b9b07022dcc599890b108a122c203833511b2235421d845708aa202c6f48ec515262a3454b8e77135e272451d816904421b3c369902916163184155864d214a082c1aa907d1e2a42a4501806302e217a4391416991b2115422b88d516e62ccc19a8fdd20ee1c841aa8d7b1e2a080c103899912de07340b483e7200a0a326f4c99d1776416401488b5121e00241c28c7f073a048446a880b11b210ec5cd8381080e0cd435a86c10d8637a48178a931cee26bc110502f9126322c5b98b3315ce22ec3f18ced20fa35ea6f4c99d0052416445a890f177600241c28bf5073a31fc36186c10242236422a84570876122c203833520c237a454b8e77135e372c51d902e8013313c63f8bbb00123f0c7628a93135e2aa4851499d933a2ec41cf90ac933b227c1cf899c92ef37ac5d6400992ee01fc4bb8008a19b1aec86650d3993a1d1c64550d18886433e1ff8a74a19b051c35045138a2618f2865c56d0d4d25ce0e6893712e5432681c8b94a18f09041bb50c5830202ec06b50c3911e32a2860c9cb13b53cee19a8f3a9e7b313479e88d4a17f3fac46a4f3b880a3cea843c59b19d9407e7088c4ea01b13642e7851c9c470cd42028e229fd7204c5da4fe987ce3f5e14087bc9f1b102445d82b307c53d764448bc89af7115c22a8cca805300a45e488891af508263f182089af700a44d6cbc9179e2e845ec8d7b135a2e026bdcbd9113a227c564903b1f952d1e2358196935b0ea47ae43df95262a344f086a10d3e052c1ef85c11fae282a4b8c59d0bfd254620081cb0935065e5a38019003a006c51f4029a01a00a40cb8bbf18a635ec5df8c531f1a3b1454989af1552048a2ddc64f18c9065e01483d9201a22d44b8819717622ebc35c90651d8a10ec22b845308aa110c5468a971746351451d8bab210e2e9c5d88baf0de62bf45a1838107422dfc4a885ba832f25c4014900d070a0e7c1ce81970ef241945f48c71171e22244d68689203d065e4b8839f032e1de68598c7e832f25c41ce8385070200a48068779111225c41c08397070a0e7c1ce900d00521de40cb845508ae) (ReplayFast.packedGroup 6 0x2a5446b88b911763bfc69c817b056e33b277fc8130fb20b9c16e8d9d1dc73ab44254e1191f6238a6b2c1b3020134e62e181a9199533a6061833906a12c2e2088399135e39dc1ab834f018e030c43f83370ec21d8c3f087e309c2338a583c78f1447014c2ac49298e9a33a212dc88f166d015e5858029135a015c7718b0704b6288c708425b908a096a3b9c01b003a01122edc6830cf22e2a02bc029135a0f6458588b5125210cc4848453087643ec8018bf500ae2c2c2ed83d9116a24a421980291aca26b202bc0571c21176e2ed8029135a0f6458588b5125210cc484845308761dcc58b88931a713b960ed813e9a7310cc5f28b8b076e076c261813f0596063421b4773805226b41ec88b5086624242fe889317ca2e2c1db81db09861d0c1658191086d1c1e3838dae8bb70f6458588b5125210cc2ed88931a71176e01489ad121243ec08580550bb62b340148773135924a65858029108a26b44948ee304b6384433e90569c23400c5cd425b8c96110c22a839d1f0619e412d8aa91c22322a771c64b1126407a494c4431252439c8754d4991263072494cb0b08a610ec01489ad121235244948d6588861154422839d1aca096c5548c8b1dca30ca6b2c9090bfa3bfc5498ec50d6a1ce26a4c90921f6114c21d8893159a2f946a490ff00aa34e43b9c90921f617f43c4855d0ee613cc43d832700e607643a049299aca227c771425b873a101c19a89b1135626d449489c915323b1445d859b113e2b9c5b98c3b191601341058e350fc6095c12d90bf1342268c4cb8ced02de43841f34eff873a26bc554889f19153b8e5fa90ff173535961c0839f097e076c5cd4d49a2022f9269ec65f0caa318269cc39d189e3b946154b0ba0a241a2583c64b1c21015e0ed83b709860b2c21b8191031a1d0c09f85fd00ad26462fd87429033076c1db813e8eaf28943a68c1e8d2b0c9c43b45db8bfa34e22b1cb37111e2c520fad041189100a64d6906b01022ee401481f521790c260f582af051907d655a8b430e22158c203833515422a7c4d78d6313963b1445d90db07c60f943ee87d902de248449c87a9129e260434b8a0b03ea08441a783550742443a014c4070876114c2218ba3174e00a41dc8bb9110e0ddc5d982290fb222ec5498e7d1b3a2ed2014cbbb00520c245d5864b0cfa36fc5bf430991a6110c5d384531746101c44f83a116fe40e45d68703175e2eac0ed8bb90d8e1cec2eb83091e8d14de8838a9486132ee43ec8f2e847307b41084029977200a45dc840711761f645d988931755020683589ad010208e426f83091aca3d8484e8407066a1c4429b8a9f220635f408f820b0fb222ec5498a8d1cee26bc4e4876106aa0f8c1f281f50e92068c0568cce8a6f101c19a8d6313963b1445d90db0d2a0f943ee852d82de1ea2184c4df04723d8484e88d3080e0cd408f820b0fb222ec7a48a93152a2a341848e77135e3b846a2876120a641f41aa88491b1616446bd8ced018a422a1efc9070e7109561ce8b8a8473101c26f823911b22a7c6b185da8473137c3ab8a8d1a8a235440c88131cb62a547708537073a11542298457080e047c3ec909d0472027c04e885084732a4c73b820b0ec21d2443e9053135e0cd41aa907d151a27844e48a951dc2332c11c894b13fa0f7c8878597219508e673b820b0ec21d243a59053135e0cd41aa907d1322332c4a089e52116261c06282392152019418484e710a214b412a4757880e176e45d87d9023d14de562811e89bf22246264099897e0bbc165832c810341ac4d6808121c6400c2ed84df1616026226fd0030a6d0266801809916e62ccc20383350eae2a4c54689af13923514695835107ca440c6be8c4f0406068c26f8cca8eaf400c69e80998a6e2c2c04c45378e0631843328c4e8133101c19a8099152626bc69583510406313c33285370e16318204cc64b16e62b9c3888c4f0cf219f461d8b9b009a02622edd0031a92176c1ce838517362fd458387030ead2c1e8719003080e0cd46388b07151a27241f281411a9e313a34ac7090e0e101c19a8ec521b61a5435e86bf07ca33b44e78ccb154e440a69ecb7315ce1c4469e4d49a006114c5fa85db073a2e6c81c8c610e06438c801839d17362c1c54a8ee1088630940ed88d318e2313c363873b0bae198c64587d910912c1e20388bb0fb242923abd03918c1176e871900307b22c1c80186628443224c6444081a0d6101c19a89ad0e224394110864b0eae400c2ed88d915422a7c4c889af1ac6272c76288bb21b60f8c1f287dd0f962c2c04045dba006176c585c39d1736288e33e8c4e8bb7400c3258407066a444469583510406313c33c86650cfa30ec6308b9b009a14dc40c85db0a0e23546a485348a6f115422b8b73166635ec26fc94116e62ccc573864b080e19e433e8c3b1736030c585891b0fba178426f88bb1dfe14da3abce11194508868358407135a438c11088d9153e358c45d87d9213e1d5a110c75707020e7c1ce8b9b03b6313c5cd845317ea10ec1bc80f918c22dcc5998b7515ce101c19a87111126322c10587d911762a4c5468e77135e3514829822106aa137463880c10d8e188a3abc3d9113e2c1c331c893189d0c164498b5684b3224c626408182de0cd4203907d1a560d4444f820316e633b44988921140a265c4a7828d00fa02041828ee305c2))) (q (q (ReplayFast.packedGroup 6 0x67416f8ccaa38f17f44848742a38b00bc016876694d3019c53487e4a3871d6c80f51c19682006c00e80191479454e1999152a3370ccc1c1836aa30720345ea515f97422f4c5e08bd7178a2a245e1495d861633ba009c01312b91dce00987728fdf004c3f750678026419a7b6c0131ed93f060098fc0811b004c0464f6b80263daa045c013011501160098044811f004c04740478026011a7abc0131ead012600980488dc3004c37047f980261fe236fc0130dbd36c60098db09a4b004c6924e05802638123fec0130ff9352e0098d4a99ef004c67b4073802601ca67ac01319e91fce00987f288bf0e1422f50ab8e062352574c5a30b052b4633f8136957f167c2c04abb8306058a55bc2a905a914ae00984dd0bae0124021864b0a56460a559c411118500ce102833706a500c61da837c802f0ef400ac7931165004e55d919b22be2ba41c0864b157e00cc0188017002a004c1cd839f07422a0c55b8ab321562b42813d0271a5546fe0d98102a37b1c0c72d485590aa1cfa8ddc50b0c0e1bbc31a51b987fe0cd478951b78e1223628dac82d11c146ce20c80c706ad46c63858daea35f092c0125169a2d2090a8d6c1d3098546ae2378e10a2d30bf48b4513f8c2a1aba497c607125d2ba689f8ae8a353207446b51a789c21d243b151a5845209ea497c7030c6d1c562258714807724bc01d51a388f223828d0c70311b1467e47588e2a33b181c3778636a337005c00a8013150a22248ccc89d14ed465e2be882f0f75465607c86710c8946468c88274a32720dc474419d8336067446c519185e20cba8c7c8e910ae238a8c6c3b701f236628c5c1dd0e81462618684111e91461e6b189daa30b0edc0ed84ba9dcb23e477251838aaa29028c0c1a91b8945fe35a88b89dcb11bc4704ad18c96005c00a801315a22b8432b8ee5156545f64c28236a2f30b9c8bc517b83e207a41a7517985b612628bbc0ab19c545d623d83f2a2e710341a782b5093145c64168910a2df0a7c1fd516d92fe08428b5c5c30ef9457e00b8015002644fc8af516985ea1ef28b3c29f08f60fea8b2c4110931458e1998383088e03a41b6516191ee237a710c383087a38828afc89f14ed457646c8d7d0e1d456e5498cc8a127241484941a788b60db40d388d8a0a71f8482991598b2e22e28abc64b1141436620b90d8a2ab116c070836c9dcb0f2477249d18de62364350843b02820fd220dc41b124227426f7c8ff1bdd454e3a28f0e9dcb00cc0188ee4a2a31a14772514f94163c028a6c5c12297132c2b55149894e1cf2566c0e90c6d2afe55f8abb9576225c5664abf957e005c00a8013227e3d9c53b514582be4514359514782be1aba8a2c7b907f5450e2858f30a2832b84450513f91122b3289ecde504e944ee1c9889ea273108c1f9513790922274294877ca26b386c2aa513388d2238a898c66b020144be406874d1d0d41b6220906c9f4b115c7d2512d91da237a73cc6ef1cf144ae11f846b06f944a6224836aa24f076c26151258e921d2c48a4ee3861a08bc771877ea247448c0124ac195820d4284dd09b06a5448e1258a30a24304fc09d81af03c13a763f487ba88071564201855c8e4f10443938e9d1185447e2348f58a23b1e040719032a2371f64012511994f22a3288bc1b30d5d395e28e86488fe3083472b47ef8fe21fbc039511180de01b4403510f9d1a1e02884c7910ab9441e286850f199d44065298780a1ff18e4875ca25142943960ac86b0a1c7282c870ca931175432e2fe855aa17f135429050a99526429e73b875ea14b181c505509f8d6a230a83ec3f5058a0fea22fc3330e8a3744789822f148a10446948cdf0efe0dbc1b581a508bd41ae2008a88a0d306b439d42e185c207bc145505988220e5c1059040a0af1d1c407875f1cbe361c53850419cee26bc3b0901f90fe0d3a797c47907e53bfe2c584e699c344243af49f396ca006c00c8a7c92bb1abc35981910b4201ca496c74b066e282a2f0c20519c1123646b82291dcd0d9e20b82518fc622ea125c7d90e8a204c12588d711aa06a477f83670efa371c4968a531cfa00bc2cb8d871ac629cc69388bb20b22124425817b057624e44988d8b091a269c78a830f04a2227c1efd09d16650d9e409824b11ae3bfc21d88d50e8a1f641ef85c30bc229cc5388e771cfa358c693875f1b4e367445c88bb099208a42cb817b05761c544ae89ef0a2218ac317836692bb165c4f284e686cf22745058b7306ce0d1c5a48b4507660dda38ac0411e5d1786409824b11aa170c1ef804111ae3bfc0d487450fb241644248f151246280c4f985e10ebe292c54a88b90b261c542f345e18b8613242c885110df2179a125c8130e8a1f645508a9f154639dc73e8d631dc2349c3af8da71b3a092c45c88bb20b2212c15d81e90b2e0b6c0bd8ced1272268c4c0830f19aa083a1efc8130e8a1f641ef88d515422a8c73b8ee112ba1d7a1efc50b0a02204c3a287d907be41645ad8a731cee1d7c2938b57113a2dcc334864087bf142c40987d9203e212442585e10bae17942948da715a62b3c5228a4b1a8a2a5446b889d117222ec2468ae70d6a2b0c33783dea03f010440987450fb229cc5388a6f1cee358c6a28d270ebe369c45c88bb11ae0aec272817b1dfe3cbe6768d388bc3010440987450fb2212442585e10a4a1d7c5228a4b1a8a) (ReplayFast.packedGroup 6 0x3ba4806855d09b2173c45588f501ba1894828888b11ba48b404880ff01ee06cc41f80550d5e15dc3dc86b50dda0fec036832f24a63d2c56c8bd69e97221c92c88891e36419c7628a931e96047c3ec8c22a4b3302c3ec8c04a4a737545e48f1b20ce30547a5ce81135e10441c18f4b1d3148b692d883905f2160c03780710b4210e435783f312bf02f40b147b580d2238c91688de8b0f22248288641110e221444588f50b0e257c3da45878d12496454c892b152639f432180dd0c82140431285cf09b2161c2c0806f00e2168c21c925f101623743dc883924a60fcc92d80ff01ee4974931cbc517822e045e19261871a10f44a8525f91d21ef40db82f724b5496645c92590fb22f446648c1ca4b32f5c6648c2292bf4144444895ea4af1f6462647b59112414477486890c8622ac45388f50a02221c442888b11722a4c73b8e7d24ae200408f92590f6a496c2e987c5006a01645e48c491ba21d143c0822904ee2eaa3dace7d0c86037431281b7036623a440587b507f649746d08bd2a4bb1a248338c1500d610f45ff525b80d200643b95259907223a417b87c4a4af047c8288ee911121a2445c8a931cfa14046248c4d0e8a1df474d880b0f76312a92ac7450ebd460e5eb918317a5494e63c8da118ed1a263448c44a4a301a43b98f57020248ac8634ee980d2190c45388f51112221c442888b2496493c35986ab036602f40c286b514aa1bb40b185af1dd2157428c851724a21dca774c8ab114e23d428090511112222c08f8c4d18921f643a28ee91792311460a8ab315262a5473b8e7d20b23b846bc87811756391c1008229060609da774cbc718262acc5498e7d1d361df47748c36a4a3010c23d829b07e5493e92686b30d5606142d386eca49b17242ce8602a49710d435986ab030a16ac3765097a12e3a6a924c23f06ed491e034829f1b61491614c9243831a10e2920c47f247948fe41b88dea47b20e4470523b85fe20fa91cc5190c8148de034801b003a006453f52358a4248ce2ac855b0b4a13f2917c8f3245e238a918c2f104f948be034866f0c86237c320922d836e3442915c069090211fc6c6801b003a00647ab8773115a0dea914c05304fd489e029827ca44b0bf482b520181fe190a833cc410c8603fc5f2505780d2419a02bc34100ad02061248080907b1f2482b402991a200a2004c34100111fc61c692008fa71f4c3f8483b80d2060403946e79076025441e46e58dca01bc37340578492015a040c8d10101441e020910680530d04014400991a20022819c03f206525ce04d8972a3c31d1c8f051b9872e46e2298c64d0a6139463a68e509a73010469c512b876a44aa77fc4cb1dfd421617a90849acb02f46b252238ab2172c2ae4a3180d2006c00c801d14614886034801b0032007454151bf817a46fa6c6c0691b19419e00d9066a43f2e2c4478b9ca43b2a4c45e521b875a11bc1bb4fc788a63f1a90cc4111d330e0c74c52178816401a90ac6f30d721c7a909c34f06ae0ce40644f5f8bca20347af8f28a42311e41bb520f8df218ec69b8d94a41b101c5604d239a46373a905c6fd1b5d43ee20388baa16334bc2aa4fbd85421ef2779c41120b24382753c23d06ed38ae00f80da99cf0f1433f80d51f71117e3ec845e85bb126c25082dd06212dd641688f916cb11a44704b5d86660dba5acc413117510263a581e90ec102267158236810f11bc70540859052235c1738b5080d3022404380851de6065c6738b7500d22d9444e889f0c96193c5ac8ea716b9094620482509b5336a41b74ef786663ef2760c02101ad3ade75288d69d53442485f855a9d2b0adc1884e1d8dfa42c25bec6ff16ab113446c4b518e8a1dfa57bc4490e8a08bc371877e81471ae46ed80a2814f09fc13e81f90449028e3798dce814319ac321406981463bdc0538b5900d22d5433c873a80d302845be80691c3a23cc6f98b7481432d6475b80a116b22bdc5ae8e95113d2d2e199835095ef02845ac8af70ca619f47604b418c0e1c0c70c406996b22d743328068814338745ac80a116a2241c5ba90fb0cbe194c5a08b5d21fa3aa45a550fb9c3a2d44483889d16e938765ac90fb0cf638724aec30712b948263ef830b109501a605380a300d21cea903c0e30e1a18da902c82911ad480e20088ba8b7316e42e38848a403112467d51ff8afe1aaa8fec37f04ca0de28fdc7c91b8d47e60b083f8a3ef1f3c3b051f58fc222e2502ca050bd129b63ec8a6c9daf194c76b51f3952639f43be51f19d6a230a8f7c6f9124d47b68c3849aa3d70e1478951e9944a26e467d4b6d8c0e3f948d04b69827e04f405c810895ef2db45ac8af716d1479e3b1887f06a52de62ad90bf0ab92dc64c4823695ef028c0508087010a022444f889d0702193c5b290fb15ee2dc4125865716f22d04480813f16a203541cd8196a3cb0ca443951e388621fca8f0c7c90f5518ce4408632a3bf2f7c6088efd1811477615087c2884f10942138072a3b711ec8ecc83911d1206e16e881aa23b34a46e490950c6a18ec413887d0c12182c88e50959a52372484a51d78caa3b5a8eac5af032201ca823c60d208d474e0bf81649fb71a9c34f81a102de3f6a8e8ce77135e407c3b151cf8bfa19e439c51cd8fc239020b9d0310e3e1c842ec817319dd472e23988e2a3932d2c00d8019003a2a026bec8d71afa)) (q (ReplayFast.packedGroup 6 0x3a04505874f1db133362148ccca2f745ec5c3838f170545ee1d3839517c145de20883830666235c5508a9f154e26bc7408d6312560dac1b68cc919aa45cc1a8917b02f2166c8bb52f183a2120407a81b8a5df20744938e44a5db1b6c6924d69953a1d146b452eb853a006a974c23d0f414b9e435873ca5cb20fc47452e38842107c0394b3181262cc2970c7471c6a1f3c76552df88c60dda8f1c82f10620062034c06923c5475603491d4802701a4009477380d21dca3f7c0690fdd3db60348f6c9f8301a47e04f6b80d23daa00dc069003500660348018803b01a400e46e180d21b823fcc0690ff11b7e03486de9b6301a46d84d2580d23492702c0691c091ff603487fc9c0f01a47034d4b80d2352a67bc06919ed01560348054809f01a40274d1180d23442039c06900e51fce03487f2a5bb01a41f983f50532056403952db80d21b4c3678072a5b324d40a18940a3ef1d1c8fb52d7859e089296acd570cca03f407f88e90c82174c92d92bf05f20fec0c18164a5a70eec81452d1873233a2172c069003a0b92967c8e1244a0dfa966c73d0e82169c300442780d2109a965c0690fe61ef2964c6410c9219d4080485590a621524c5c069003a262a963c5d1258b1acc32486ab258706144af52c18172040295fc47b07e60be447452bd80d21b6436d8072a577193470c52b991b64ade73f8b50a56b1f0c3dd82f905454ace034801b003200744eb49539296254a958c2f7054500561e5890500293a3628586551e523a3431d52af8b9e13642c052ad804615ec15252ab80d215dc03986cd02a61aba954c0fd06fd257e0d9895ea54f1cf4433873aa5471f2c5ea5291836e06d4324900d0d6549ce3a38e350f9e385c4128761239a05ec15d892119da28bc66586ff0e121b1267ac15907f12d1e14c87bc95bb49945ec92a1113e46449328bd9168e024c04a927317022b74243929100d22d1c049809523222b74243926517b23f449398b810702192c5ee92a300a62b242f88bc91126223c5e88bdb17a6092c5eb87950aba1884278813f0276075c1ba8073064a09f256ed26517b22d1c9398b8101260e04325919117ba2b747e592a719ea49945ec92731702192c32c8bcf1792076c449888f0c822f445ed85cb17a61d04125890917ad2b769328bd9168e49cc5c08add25232f1c3298bc920762f2a56ec463178649945ec8b4724e62e04325919117ba10ec9518bcb1592076c2f88bc91126223c5ed87410e76242435a86c717ae4a4456e52a381f2377a939c64b0cae197c5e58cf5a4722f1a5a3d26517b22d1c1c0864b24ca2f6467a81b70362190c09e8bcb0ca62f1c0298fd11df23f2a67ac38123222f749328bd9032e36341788cf508d60dec7e880f91796194c5e38bc9244e224c4478bd717a249cc5ed4cf585e20bdc17f83810c9649945ec919117ba2f047e58cb308ca2f0c9518bd3244e2f1c32c8bcf179224240ed888f098a2f6c39e806907fa1ad436d8e0d19ea20745ea52278f2a489a953c64b17b22f2c564865303b62f1c952c05316d14a8e5eb8bd31792224c4478bd104962f6a950d265113a2f625a3cb81074e0e545e28b4717814a7e1ca8bc0a52706d43575291979a2a346a291a0a323423485ad29108de2f1423f8481032e11e45e1929317ae2f6c9328bd917a64a7c529889f216a22741c08fd1074e192c5c090391796194c5e38bc90be2014c4498bd10e8a1f649018a931cee35e43af820109ba155428085d30b9e3a6c3c08bd504522a2c8c8529f97ae358c94ad2030fb24a52948d29117814a5e1178233041d104e209830b09314a4694888df24ca2f6444f889d196623ec2389296a52349945ec82ff11ba4a4423981970b9a227494b889f113a0e543258b81253b076c3a05291a4ca4a445ec529b932e24c2949d26517b24a4c17f8833032e11cc2409299a5222f0294bcbcf24ca2f64325865d159219643218b810c822f1c07b8519032d4a567ae8bd0a527237c47c8bc511ee4a4c5e090b5a4ca2f6444f889d074e42d2949d26517b2237c47c92919966227a947c83311bd4a363ca887aa517014c2aa528988e611c40cb5287864e1312942c069119a1a5436f5283836e02fa754cea9250301a41378054a4ff17244b8527d953e336272ec7451cb90dc6229833b06e149ee41c883117a62f7493cc24b17ad49de11f8e0aa4eb02d40a6527384962f4a938c8ad04f949be339900c9dbf3b7c6ec9202a4db03ec0ae80be9d433a8470b526b8ce60cba934c2cf07e53fee7fd8bdca4cf1c3446c81a50c793fee7fd8bd4a4cb22244458bc8a4bf480c92ecdd912dd496640e8af6905735144f088d911aa1a7c17585c11055494e03487910bfa1a048498739079a0f2c02a91090ab6135401b525197860cec5e0522d8b42160a915c3831c71457e88c88b89613302c6028ba5180e2d345ef8b0908bd419e1c1839717453d2e5e28bc30802457a774c1b70905229e35986ab030a058a2c3c55309b21482197c889110e221444586410c861ed445385872496493c77485cf201a13642ae832f11d206dc6c6922b24b60bdc1788f4b01e6014c7ab81ff044e01c4168925f0b053d2e034864109b2173c32187b51156229c4448887110a222c92880551aca007c13b86af044a168456cc06d0dd90cbe0348885110e222432086430f6a161c92588a7249e) (ReplayFast.packedGroup 6 0x21b43ca88f9044610cc16a53f384460b52891c019004929ae53f8a6b224628aa9f8c01d00322a129f7c22f12514fb665d8bf50706309265dccb319754fae740889f1c4e2fd29f4cc15071e2f92557c6b1003a006455784fca7cf23fc43b53cb99564f2c5ee539d81764e729f2c3bb0f354f8e6de89cf11054f863af8a4b17fe2a5490153df817a040c9ce813ea7bb092c9c34e2f991a327c7178ca4a7b72c3c45d53d9998e480a9ebcc9519564f561258ca299d733ac65653d38a8a169427f42a7854e4a4c00d93b727a53d166478bdd17f22efc64c8c291e8a0ccc1c284111e254f4e15393d194f61aaa9e7c21305a94f366138cc517ed3a360728e8ca7973d9c5fc53c983b201ca9e1cb0f278632323b3cb0f0ece22ec602840717a14f1e14d81fea78b11ec23e801aa787327c3e48ca4a78345ec44f53bf87d6233a9decbb3190a321c5f691a91cfe3bf241ecc93192220f460f53bb977e32b464c8ca1194e2fe4675822f148a34a449450459b5a40446238763113a29146a28d2927762364822862b189639446245045975a411460b53bb977e411461453b991b2235c9c28813270d4ede17f93b585ee1ef29d9c9cb1b790c365df8cad191e32646088ca11852329c186880d08023cfa9d8c90910ed36b66d68caaa73f2efc6149045195545de44f8caa9c63120423f801a854f13748bb939f054e38c42a4853d0a8a13d466d8093012a1224242801f08761abc0b1939d02fe223c44b888915ba007c320873b273636b49d6823d076a3ee4081837aa75b00248018ba4a16b42d44d68c11180a301c1258c0aa73b06040b14e318eda38c285ac9ad181d3f4e65b8c3b18c2193463f4e31812645dc011801f09f201bc4a8c1630d5d0a9e9cf9177012a024c00f843b09ba336c35586af0ade173c2e885c90282058c036818102fe223c9d685490a9613d4320873b112e222485a88df20220a9c9d189110f363c6c2548fb915aa4db46c389cb12a232347188ca492a32c3c6de875f18090a9e153843b0f2a23e4113848303fe0dd45688ad5271e4e744ed8fd31776303463f8b9b184a439c4a8539d9b0e272c9ce8c05275f0cd46de4e319c62327a9d6c0230eda13e2756cf291d5a3caa9cfc76d273d4eae39c84af0e75061e09d813d030e036a9d4c74d0efd4e9e625874d18914e966548bbd22762fda9d1c46f26014e862a4853d0c814e7e8bb8093086a007c01184fd00de058c35851778eda4e4c4449176a73b40449bd5395990e31646428c330a1639429bdc763167a2f541058bb6a2ef4dec9c986af07d6223c9ca815907de008c00f843b09ba1aac2b785cf0afa17442e484f900e615242a58795273a1ce4484917704324e0c81f8daca73b01cc01184f9111e10ec26e86412736225c310939d08c63f346d6539da7360254049843b090e243c0f08877059207fc1ba8ad115aa3f4c6d6cc9d1916325465491a91b5a2cf29cdccab0b7622729ccd00f11ad4e563578159012a024c01184790d56336c2b785cf0b9213e42a4854b0f2a19048088245272a4e5e47b8738a72b007c23c8109004613e423483ef087613740f088970c4242d40ff8ad104022b549b68d870ec63f3464553938eda4dd29c8c89d19154e3e44e8ca8a71b227464e538b913a32aa9c1ccab177e400c5ee537ba6f622249c15389995a318c37c8c80a6ef4ddc62c538798f21be462d5385994e317c37c8c7ca7074dec4439374a703324c2858c38a02339bc808537b8eda4dea9bfd1dd0dce17529becc610df231fa9bdd3750d5e0fac0ac83ef0f3213c4039879b04260b5413081fea6f332c464545bb990616ec65553778df231da9bac4350d554dce6208b8b0ca231129b8cbcb17b24dbe6f98bc6a6db26e444e8bf517363bdc6305299a5322f629b5ce6d184d4da61c0838906f6472215bc2b70f514d9e668836aa35f46bc51553658b5e1eea9b1c0730aee3daa9b0c7bd0fd634949afc42719e94d760db81b307f54d6e17d8486a6b306cc05e8108a6af01bc0388436a6ab242494e444f889e1144665535394be294a9a8c22d269f20843bf531980364c624c8c9091321425e3a69096a69b0c749a5c46b09854d26417883124b54d1e2ce84daa68b0244049883e9ba717f46e9534381f619229a0c21d06b94cfe07b925a88c32754230533d912e2f927fcc1471ff140b61d2902ca67703c41eb5339890223a299bc7cb23114cd620390fb2667444c1f2533181f219c432388e311be120468850c98c961974864532f81f20edc1be532d880e1cb2995c66724714ca623f848100394c9e18e8274a64b15fc3dd53238822126a990c3bb162e04da98fc0ff08da0dfa98ec46307e94c6e1788876a633006400e8a6aa62f11b46c683ad08d64c5692d837aa62725fc49a53118afe4ad2987c30d1e914c3600e801900362a1a83cc99307ca1ad483c4d61880225446b089daa61720d44198772a6130ebc92453079ac63c0a982c2c906594c0e23f8376a603244446f52ff962e04f239ac13b026a05fc0f0873511bd4bf623c88e8a5f720c418f8874a5f30bbc19652f7876e366297ac81d0e9a3b5a8bbc095012601cc0b2857d210e0cc440082d4a10f21b443082d4885b10b421580729afb1abc35581590aee01ca3bdc4490ef61d3c8bb49dd882227745498aa122ca126c66a8cc9057235f40ba9086a5e7))))) (q (q (q (ReplayFast.packedGroup 6 0x19049cd8dad275a225c9ff4dad981a30942218daca8eb30345fa84531b5951ce3688036a8df00640b154698d8e00da9c6ce77167a4e32a28c2a7231d508682b925b06fd4eee85b84f90b561aaa931d421117a385c7924e2fa4c62f3a153c76d054d216e42d8813101e324242dcc93103a326a153c2a70c3638bca28946926ea135426b885b054e16ac35a84dd09fe4f4c3c8879728de1b9c442945f087611d49dd93c3202245045728a53282951c60ac86b2a8df008c23d846906621acc0c283ef07d601cc16a888b044551b62d5861b09f951ae8088a93152a39dc531875f190e32246ba8c8490b71db442d4ec985ee0bc416a4d7f8f96308a42dce2f28a251a442d8ec91afd51a626b944b0f8535fe15385ab09fe1524a2884d51afe1b2ca33c6411f3535fe717945126ea0a9c2d593d310b6135426b86b5087613749e1924b0d9a01cca33901122822b9464b8ca5195a2a7c6bf536d991632743a3936ca8cf1acc1f583ef08f600742ea880b0f36404444c821d05aa0c0ca32d3c3188e518e3af8a4b1b0e2a54538884b194a385c64d485b90b6186c15354619cee1d8ca2ec89f208b2fb41c48bd090b7514426b8e2f054e411467b885b28330a643e1485ba08a38bc1538cf7085216ac27f879527a6514426a84d700464dd444882230d660fbc42d5045854e16ac27f8e2f28a2135c26a93d328ba1e542a4843b09ba492c35986cd02be0fbc1f5807319ca190442d8201208a118c9aa90111b5a5064550943890b7421c16a931b10b6517e2ea801ca8bb11ec23e801d10661752a28c2a70c365142763cc8f194e3b1c656545b8f161e5427c545998ba1be463d54578c82344446f5455906e279aa29c0e500d55146153944f8eda00daa26d3b705321ef43e1857d1081511ea238ca8a8970fbc3595449836e496a9f7ccab193a2eec64a8ca327de2fd2a23cc9d177632546518c2517b251163e5880d231138be3b68e2ea853509ca144f4b9e962f6aa21cc0d1d8a2f62a20c993182928f6010857f147950fe3668072a80f50fca0388b8a87f3b14a1ecbd71d9e2f52a1dca8d1a8a227446b8caaa873314c62591a91891507e049941ea86f327c61e8c63192e3ca4652543585fe237aa19c9ad17fd129e25384a90e8150c60ff808ca85f2ffc629802917914a7647d929ca85b322c64a874526d950ae6f58c62a83b0ffca0e54299d8a444c1f15427880e10045e254259fa22c4c6125423913e32a2a10cc0513263072717c2a70c3638ba98dc2ff26354ffe56489ad27fd507e04a8488a83b303c5fb8c27192e32945448bbca773007400d941ca73332043278c6295cb4f0c5725375812606d453d86b2a6db322c6548a6d194520f65da883d190938be15384351c5e00da8a0d01111722a4c5468e771a8a33ac3af93989c5f008451eca3d0d652b966c38d63117238ba51ec185036a058a153c76d054d1296022808f05ca227444f8657070228f444b813d032e076c1cd9220854f4dd49499141094a0a9c8ff8cfd1afa1aac5158299216e223c2a4854515ca1ef402480450c8e0234047941f05ca4ee439d8739095e215c4864ae5854e12948a08cfd23fe02340479293111e48dc2a485451afa0a64036847908d247fc0469293011e01245188745008a191c021843b09ba1ef446e882d0e7200944f981e10fb2225c444862115ba2b443af82e515ca4db2a0fc791108145063b69140a837336c00c52b5a16e1ac40b1806d25694506a0d82a7094a4dd49498cdb1b1a007400c925b0092192444b88890c322b741729369114e1abc85b81630a8a05fc39d9140a83b00649dc541ba76e12929eacc8b195632a49ea8c94a83339dc3b1889f17da0e545c9536d9b0e4db2557c435155d12963b684a4a7df4fbca0bce7f23514cb66068c9d1952328c9968bd8a82b327c5fb8c971dfa2ef2a09c3352669504632486410cee35928efcc0723be2e92a07cc2b0ca631028a4c4a9229150366068c9d19462f6419a87cb2669502e6068bd9066a0f92a04ce7f1ca1501e60487cb18154ff665087cb194d3a366258c4117ca30ac6248b8b1d1a31329facc171826307c7948c229ceb0cd473a4373826e0dcc09f53d9984246a460f53d1812a120a252c2a7094a4eae357816127561aaa9dccae111394eae53d84d7011d12969ba888f26ea4a4c15384a527ea4ff49e893b911124f643558a7b0b924eaaa02c66527f54ee6235929308761374a028889202236b49cd93b9154239dc717889d161e1d7c6585405a7f615243348798a21730246028c011806302c37c910aa8072fe41c48bdca7fb4dd49fa93fd1212473c85b86aaa8030cd44e48dbca7fb129494993fd27a34f4424453fda7ea12949ba82a711124a4c21d84dd27fa4e6c6d6889715ba1aac9d68795216d4ffe44e8c0ca7fb11ac30c93fb8c864fe6320925b01fa4fde28d8048a7eb129494993d109094f966f98c12a7a302549e853d98a921e6282ec0bd020521b654a889d240630923b3d05d193d1cd65878c9b1816322461193d923ed12b644f8c0c894b4dd435781b5273a0a9c21d84dd0d5629ec2cf85d109ae172404a85cf09f2023c15485490a9602f40ab864100e6225c4448add11be21b439a848311f612b425484af094a0b5409f820115aa4db46c38d6320221d9c7174735836a4e7423793a30e7607749f2873490db) (q (ReplayFast.packedGroup 6 0x1e442a484fd00de10d49e980371eb20a9c74894f1061a2a24a3f54f1a9e25216a428378a7ff222c25251df95262a3473b8e7d1a8a4ffc66c91dea8ef48ac5d353379e36303c64b8ca5177a2f6c5fb9477045e204c66c83851d0941ae0148bd717a62e845c08bc1045e204c1c884531d0a3362544d06b266e00a4a138bd717a62e845e28a89178153ce35586af14f6024c9ce5337974a301c6088c0b17862fec6048813266d3a466f38cdb1d2141ae6088c99194e2efc614906b17f153c645887389eb33d6444284a49eb312944448f5896132c245e154ef990a2ed460f8a9d17a553b603f8992a9d72ecc60e906b17d93d6615384a50eda13ec3c887971eb22ffc4458c4718a2312462694e9975630545e487d9237140868108c40a83b507461354e791e6238a252c76d0949497692e8992a9cb227ca71c3a517553c8e1178f22a9c322f4a6fd42729562f0aa6ec0f524b5536e45e88b91e4a1f2c60589931845536644f94d797560e4c1d28be0a9ab0e0409e547fa82a39fca3f54d390de130aa68c377024e0dfaa43d4871a7a195c61654cfa0ae496c1be54cd8f96212aa65c89f07363052a64cc0b00522f5a15bc7cb0e5a3b3c407884b109205ec2c982b6a98f02f402252a3a5462f5aa62d37d1955530e357948f035a215c42c873e86330c6416a52eba5d607faa60c045008e00c2a5fcbdd073630a2a5ec2cb086d50c63de922528622102a5dc3e3297306840a754b7809e0f4c13a538198722e645f993811e610ae642782b9109152d662794b39882195c5c554b187ce0f94171828ca95f054c03954ad8032055c93d54ab88222feaa54cbe31be62f9a49fc183127d529e13084baa94b09041bf54a19892310462292bb18550a8e0368157011a0a8aa39c1d5026d4eb6611843d17e514f629e8be4a0d30cec5fa45458172011229ec43d18291296a39853d28d212949dd86af0a921514834510ba75a31426f3c7bb05f21f0a252c4a5221614f4a509469054e4eeca4086ab0d5e15242a2890d0afa15dc21a873b02fe076c25b889700e6257ca37837905261ef49ea889f1bce528e1c483a117055286a348cdb27761aac35785490a8a15dc39d81ad02fe51bc93dd47500e546be56a889c9fff32cc44f4f99842609d277dc0191df53b1e6478fff1d8d3bee91b8a31003646bc98c4de797b649ec5e84aaf97e62f5c1c48350804b0064012490ba9320232012d2371462006c5158efb004914f6252910b155e1e6429e854b0a920a9c92584f11f324f54a368621112e190435586af0afa379c485895f113a4e4456a53d7842607fa9c8cad102760f240f04de781222104a47490b9216054c0c1815702fe4e6c6f38109011a2b44a4c8ad505e613049c88ca9114b45ec4525391a72222749eb4f99a496186c7cc54759072518614987bca8ab05740454f99a2162abc25287990a9214f4320854528aa492c278854b054e1aac3578621112e23a4471880b10721ee44888de7035a06cc0a9815d15a201cc0458ad50646084c16a81ff07fa08a444e8c8b195232546518b510fb23e6452954218fb243ea6f3d41b273647240cb801b05ca2b846f3510b894a0a9c8858aaea737527ca10538d998e43ea885d4a128da4f0c26e93bb27421aac35785490a9615142af8a7b086a40440498095112e442ca40873b121a12e40bf84b712be058c1bc801f2796091ca3a885b04ea0804a308a6115262a843d5947f181243ec5ea510ba71a40449e1939b26f22b24885885b0ebe29145258d13152a1eac87d8c9ea94351b4a4e538d913a322c654932d271a2a4aa4fc23f06ee0dfc1dd905ca93b23a495a86aaa9232fb41258bf2a8a3092c6115299a7da4a629e4d0fb179d4eb6626824b18914ad62e88a7a955f1e6c252d46d292251449d684a50d5615dc21a90b728b615246968897155d34b60e991c6955f26b4a4e44a5a8a24eb49e4883123c620bc9a4801b256601240218aaf256a186444b87951a5a26b4252930ca7935244a2893ad0f7615dc21a90b728b6186444b8545293a4f244d6549d981a2e948018bc2a937101c1f353c99212471c34a93c8a9334bac3de5491a8da5242a49c2970f855246a48879527755246a2893ad054e1e7ca4886ab086a225ca4c88572902524aa4cc6ab0aee525e357948f82a60574a478072a9235244405883123c620bc91293492632006c4c58a31244228ac1bf8af7239152463dd87bd0afa15dc21a92eb112e5244046829300e652560ab86aea6770dfc1bb933b0089524e4d6903f1819524600c898b05ca400c0cb548fa0de022a928c43d17ed3c6e78d9250a91b1be4977548b86f20ddc022824124b54eb69d69473a8e61aac44784348c6734a466f86330f01522644f88971fa1521e5c6865317114e2e61f8cab18ca194c9c5548592be1ac2a41c89718a532ce65993ed178151de607845317ed4eb6a28947727761e549d6890928d25202675cc8f194232b46758cc71c2d4eb69dd924b0a7a1524320939b112e4eb2a40c5490a8a1ce2a3fcc0f192e327c5fb881d19b151f661f8cab190619649c553ff97da2fc47ca8b38a75b4ffc4d693ad181951dea3b94690d561abc9dd8a7b0b3e172421a85490f2a024c04a91cf0e76225c0bf843300e6058c00f82230552421aa3dcc0508863072a3cc15d003151de9dd924b0f2a14f42a4945109ba) (ReplayFast.packedGroup 6 0x54cc1528db2aa731e84111807100da54e418c903e8a9b1cfc2a6873caa7354b483e81612a660a541f9841f207d54ce1218cd324b6262c1bf913b2391334e669808eaa5b40fc2318fccaa231e2c44a9510aa4706dca91552780320b92a91c18f017d54464498fd8a9ab006c9f8547fa87e35f2a33d3b707e150fe364943ea8cb19c49aa53f5a76e4fd2a31d00d0c914fd64189246a77b007492d8e56a3bf22548ef539f88ca548a8efc78b1126313c7eccfd9175533ae67588d4a283105c45e4f8b90523c52189cf1513420c4a76ac81d1da9080e10183370456250a732c579011d36b62bc801c95b301c456c4ceb903a312a572c91b13352a063258f8a928f19c4486c1db25cd239e34a8072907b3914625476d984e39b45ed4549859e10e21a6ca8114ee44ec51343178d66058414a82910092146c153430d992a394464e42a7803a057c3594223844622149fa876d061a16ac11186cb09fe15244a3946684bf32545dd8c8b1cca2f62111d3f50eda0a9c12f822329ce492a111c22327ea0c342d5876d09fe097c3cb952d09fa008c010854927a610d435a82a709ba492c35986cd12be058c0498091035a41ac12187411162241c675837d28fe216c8ef926284474fd418685ab0eda13fc12f87972a5a13f49e98435128e1ad415384dd24961acc366815f00e6506437385d5003a0a4418b89072a4e088a18bc6e7278640446758ae510b620f45298a710efe08a4180830328c6212c644425fa7ea1db418685ab09fa008427f854b0a924f4c21a89470d6a0a9c26e924b0d661b3412f9537062e257c0b181ad0e8223dca16889d113e5354a5a4317854e0c342d593f50eda13f4925894704be54dc3668073086a1acc27f854b0d6a13740af9419062e1e6c9e1901100e631447c594b51132109c10e83c507e60b044748275188e202c114875f148a292c6948a9516a2385c6484317aa6623dc473801c84bf0c342d593f50eda13f492586cd086a1acc01084ff0a9615249e989470d6a137412f895f02c6190404981ad0e820c5c596906a862f0c5c3cd8f8b121a37dca5a431799d61e54484951d1b59097e18685ab27ea1db427e924b0d9a01cc21a86b327a6251c35a82a709ba057ca0c9011069a4f543cd93c30dce314467588b92282175442d8a93003a227ca328e77062e097c247875f25c630721a6d539061a16ac9fa876d249613fc2a493d3069a4d54a5a8f8a869b4fd418685ab0eda13fc3ca843509fa492c366807328321acc0af80230a924f4c4a382a709ba4e7ca9f842707e60b0ca88834d10ae1d040ee93bd07620dda9ded259277954fe628903f2a7b540ca9dcc2508222f62a9cc30d0b564fd43b684ff0a92251c3205511aa22090aa9bc8e32a6b1cac320543d80362a126bfc72f098121be45e88b9287a21bc2088d7ea8bf2eac1178be490df2f546648c20869b1acc0af886f28be0d3400e545f8bea1752437c86f0636517a928d251181d54ce41988e510d61752a98cc370cb231eaa97c32725c60b52a96c7870f2213faa95d2e307ed544617a9510aa532f646548c0d080e540a9fac61b06191dc69fa8c2084471dc40118223063213a43ce5527883a0f0ca92c3f305da12f23b8c77109de0c66971831900e5548e19084c0aa430ccc789459f91aa20742cf430d861a135c35554a7876a529c705551f86520ed425d52e7a5ce1ceaa8ed4e51829546e1c98be4aa332274a8bcc2b0cb23112714cbe51c522e2aa8acbc92a27082c5d5551185de0b52a2dc41f06330a4418c543197ea112461253bb847e0c0212fc29104be0b5265cccb9071e0e4c5d353ab85820fca9c9c29107e5167e6108dcf17e10c3618686ab0eda167a65dc8f11e39167e4448434861b4eac1869393054e1aac3578d7d0b3e15f414c876d2776251c2a4951128b60fcc14c815f19fa107c167943102be476c32082e5032e4e6c65d889eaa234e4c9d5830d1afa0a64357815f0d5615f415383f319fa107c16795111f823dc400d5511a07e29daa87c82d11d1542e11d8300aa0b3f4c44e53abaa16541418693ab0eda4e4c15393bb0d564ba43ca855f052a0fcc214841f270640fc5ec8c9d195230946458c95103a345aa85c76d2a0a0c349d59393054e542aa86c85b11a9542e974829507e610a420f93d50f364f5ca84c23d1ffd541e66f8b5caa0b0a9ca4e5503993a32a47258c8aa7574eac18652e98d561abc2cf815900e53d6614a94fb07e608a497483fd083e3ffc5fa8c9d19463d646545501808a011c1c0838906fa2a02a7fcbd51ece2fc2a7ec385009a03946d44d6b9cb6203c6b554fb852a07fa765c7cb1d961cb212fc25f06011a2e484868aa9f3307c2248beea9ef297c3d654f588221cb2a78c2a107f54e4e44b9392a77b2fb460e84492779513e60e87cf18414e4ea2793929c97392c59e53c7803609049e3525998922eac60a8c4b24b22f92a54ca931cfa24a2a42c80d261d4f1e9e3801aa7ff30d43298c5aa66f20b49b150b5a3ba023c835c7bb1bce21027acc72d152639f44948c951513331460f44a5a9522fd2186c4a5110a0c3227dc24b18090c3625288890eda3d6425284fb0f221e5c9ff90b527fe12943b684fb0f2e1e442a484fd00de10d49e980371eb20a9c18689070e86076c5448c531e364cdc8358b0895130ee4a42430da7fe12943b684fb0f2e))) (q (q (ReplayFast.packedGroup 6 0x2d0c12688d5154239f472883dd11222ef21eec8d5153e297c6b18aa11cee3a848fb8b3d1c6a34642cb82bb02f616f4811914a849b224440e8bbd113a192cabd8a531ca2140431586411759073644f88910726207412681cd1692565c5bb424d903a23549778aa1049a39dc8fb87b0839b0e4c1d2881d2022148c347845d14a62a7c728889d235207345228a4b1a260f7222ec68f1b0e358c6d3889d08ba1ec644b8c5088bb2cf41048e171c6a165c389817b0f510f762e1862b07ba0b8c6869063099e14442b589fd13dd0f762e180410352020c4a089d513e21174aca851112f6133c1ee87b0839b0ea47228e51049a18ac8fb8c63282a07346285597aaf63b9aacac5c30c5e13462688510ab27086c7ec9591912e311aac7c90903b6374aac6c423119d56060d6943182fe07729bdc5fd0cda1ce27ecd37b111e3f629bdd431207e086c3cf958126f62f548018bb6ab1727ac27355879212550636391cea6f7550480885230d1e2074ac3937b14a62a7cac48e51113a23543158bad20062f2a9bdcd871ac6297c9bd91f71b4e385c71a8d190b2e0aec0bd8eff13c627ac4fd806700f2452aac4ca531ca21404abe55879766400c5e85581ab02312a821c82720855606ac095409dcf294c54f8e45113e46a411483811dcd5606ac0889d0c9632bca5a85fd26a95606ac08a531ca2561644e85012b07192c3205581903a55ec623557f841647daabec6670c8155ee52f8d631c2e54cc68c412f9a9e17f433c86c7239e4b9c43081ad02fe088c0ee8555025e188aabcc21b113155864069560aaef03f4abac517009155ce5c5865f185555c66498e45193555be484864b1c021cf439c81d92adb17ec039556b874a0e9c5bf5569980e20746045567aaaa3f4a059c33b1cea48ac0cf80b319a15596355855f0f55558e5318aa2aac32a4c54a8e7d1dc23a6c44e85291091086e10d8662aabf2bc4a45555d8d6606143f7530f88024c3aaadc0f100891c3e5ad8b190e1d086e44a821aaaaf1d3c3be55538b72170c5398e7d1ca125b6008896c8a8319242a08642aa9b061435951dfaa9e227a10dc21b23be55343c795531126555caacd40f1139555e44e95558c96190481c8643201a2ca435586b30d9a257aaa9c89f1126553aaa8cbcf07122faa5f1cbc707122f8aaa7cbc907122f92aa6c893285d552e4918a090a6555269db95269de30a0477855478d8e251aaa2c1fd22d1550e203833507c555065da900317a554e61cf83a91701548e4498bfe8a6714cc29a85910bd553ee44b8c4ea71f318c329938ea8b327f46bd544d974a0e4c5ef476b8ed6088aa1bc141281550c65de900317b5086e3b4821aa7fb4b8c98e47b7a5c61ac43db83f8a70f216c46b517f883e0b1c1f950b5a86232aa82ed2db0d5d0da61b48cc89ccb39943554f59a3920b9489d898a9e4320cc43b4d719066239210dc88d0435210623b847500350c066a28d71270e46a4a2c426587f60c040af801a8437088c8ef826504363d64790421ba3ba0a846d985770afa1ef410d8073108205649db94f09e43376c7908a769eb322548ef889f04ca088c6ed8f210ede42d42be8db3147e022c0468045008e4da2790c16126fe33f4359944d276e15dc2be80732a4600626edc57f09b61eec2e9906a9b67477415081ff0afa1ef417e884084cb477c1ec8265195632b46d9889517b936ce6508c99194e20343a693fd15de2dec6d98d6314be3b3c39694f521b23c843d6817b0b1a24e44cf89a705c224a473e8a73113e212c1cf82d9061d36ce5298a710efa212444f889d0a520e7c61f878f177d29fe6ed88d684cb225413247718a2e136a132cdb30f1e477c42d82650876235c5508a9f1cfa358c52f8771192a328c6548c9d0e9a1f2c76795330f551dc644f889d14fe1dc2700d2db287e545a3b8c64b11262b74a8b839b287e1abc3558159201a01cc320859d296a1dc40ed873a94ff2274325889f043e224c56e8c4b2a2e0e6c1d08a7f0d5e1acc35a900d0c8250dc7678c4c94ff057c1f583ef1d920b5419184870ee243a45c3426584ca198a41ec6af0d5605642b9807287db2a548bf86aa84cb1dbc1328db30f1e224ca23815902be01cc41e8a7f03fe08ec1f64a7f82b201cc0af829b07db006c2b783ec907b05649bf883d07e6014421c486f8a023a6a41ec15900e60a94046857307db1aaca1f951884cb36cc3c791df0446087c7ac907d02c2057c449886f07fa0fb420f82cb14fe09940238c5104523ffc11f94cf0af21aac26d86b50a3620f445e4a7f8dce0c047ff91fd06ee1dcc02283bb0af23804081486fa0fa057c0b083f305220b0453f953923fa53ec3b98045045215e435584db0d6a2b6418b905d230a21bc41eca931cfa20f4a9fd3ff113929fe61e923714fe37cc2bc8e0118c554e60288ffeaa671ad4a96c55f0d5553ee148907d02be05848fe83770ee601141dd857902060c5c26d537f82c233f483e83f50d664b6ca1f81910b421bb26d9d1df26fe36cc0af9447a0fa54fa9bfd52d26fe511a6d9c76f1b6534e64cc8d389b67477c4498db3189d4fbe20f8f8929f54dfe21d846327dd36ce3d082232a5a54e4a9f815900e636cc9bf93c71f994dfe2f6856f0b624dfca1f85191f0936cea96953f2a6636caa9fc01307e954ce0b08159011a01cc2b986ab09b650fc28b8f9a9b67) (ReplayFast.packedGroup 6 0x1e54a97886110ca218c628889d0c96545c39c943f058e0b4c7bb889d113e556432595172ae61ce46bb90e90d6a32cc99e935f198a0fcc54f843b27b154be10d826d025e1e54a97956f913a227caac95172ae655bc8748cb3267a331460a4e018f2a2274aac864b1c02559e355900d0c8154be192952f18a23ddea8c8899064a01c444e95590c962ffcab99039267a33142298f77153e4f64484842d1aed3dde6258f772af554be44c8425043a54bc16a5551811e160aa97c89d2ab2192c320900d062d4d7e6b18e1718950a4e21d941284db0a4c69287ed10c62184136812f0f2a54bc96d905d02fe1cfc9af552faa3250fc39f83a582fe1aba149c29304460e9496d905d0d5615dc41d95099c36188a1d2c293044604bc3ca889d0c96545cab98e0125ce0e940eb8072a9870d9c4985461a32e518400d531180464c42a30c8312931512e61e8df1190151062bf84db1d2e3daa149c26d052639a4097879526bf225c8f1c89d113e559c5f186592aa139a603680710d8e353c8ff94c31cd2058a149c293025e1e54a8c4e69a3c65184a0d4293852639a298dc213052e0b52734d1ff1cd22a1444e906f0c96215c42c87389cd31abc66d815d0032478ca30429384361ad414988989aef0f240ed84c4852709b4097879505262a346a2889d2ab2192c5ff95732aaa4cf466c880b20de275c6aac57f1515275e7ab80f30c850a4e097826d18a208741928e6913ae0b5414991971aaa00724ebc21d064a01b473482d5052e0a4c4eb8a830d6615f400c8d559aee24240e98d549aef51045ff4a8382ba465ca3749d793ae022c0478043008e264c13a83c1244109b6097879504da1fb4acf947f2a3128fe6f88c7693cf15dc8ee426d825e1e544f3826d147d29f661a8df118f128feacf825f053201c451f821327ae54bca844a3fab3e097c192829900e24d4451f816126fe47e4359841f059e15f448785ff10ee4c6c8f1928308ee033c12394b6947f29f46f88a4084db4d443638d4f19b633f46be815f04be35dc51f826d1cda2a0a136c6c719b635dc12f8a3f064a0a6411183a51212107ca97826d098a12f40ed84632946227a4f3c12f0f2a279ca8c5283a6fe4a0c00c53518afe465c9fa82a6a0474d7c03949e7843604bc4f388989aef4fd400d49e784be51fa1d2c5fb2045097e21283250532087416a412fa6a204ba0e6c1590d5d04be12f8861039a086c3cf812f181a313caa0959a825f0734654821b1776322c3cf83a5189e04bc2458d76874b0734654825f0f8e2eec10d8c8b192a1fb469287eb189e4b6c44b8bd9074a37444f38c24a6fb066c391425f84be4d4644795aca30322445ec425f839a2eec10d8c8b0f3e32a412f8c4f025e122c6bb8c0d112e561c4d64d778d1e414c64a8c9d103a1d141ec957b14a63bf46bb412f8d1e414c64e8c95103a55ec5299589061a4df4280812ea0a7325464e881d16e62b9c1ee88d51cfe0c326bbcc9d192a2dcc5998a53153e0c349a891a90b8646024f3ccc719a9097e0e68ca90436088c5dd8c8b0f3e56c45ec820b2af2279c6bb825f181a26b420383350cf21b1cacb8623154203044d7835484bf35dc10d879f039a56c45dd8c8b17b2082cabc89e72b3a32a464a874516e62b9c291959525c631fcad18aa1153e39dc6b1825f04123ec4829806713d6139c2668a0b06664b742318bf49aef086c3cf81cd2b622eec6458bd9041655e44f38ca9184a54ec8738d772b6a30348fad1f526fe4c9441788312a4e057c83e905ca64b3f049928a76a3eb11dc23a95270afa20bca2587c093cf56745ec8ca904462eecaca89ad298a303433389e723ea2fd41c295bd25c656a47bd95baab7b2f64a9d95b4a3eb150407f934923e956ee3db937f14ed56e60ce8722aaf356c4abc559791b2565c02b8c0cab2f17f4a0a92e32b2e2362adbd1dd1ef615dc97155b5984a2dcc5998ae717ea42d474c95b3935e2772ad8c8972b5956be413850f0ef956b60e68c4eab572d441148376ab531194233952693cf20bc2f9851913cd569e23b84752a4d56968ee816114ed2d661048cc716b1567e96d8d7c8f6f15fc3b843a582b21eda0e6c21b0f3e07341d2959d2b3e5224ad28897135a2e949718fcd08c64b72ad1c8d90876568aad2c1cd074a567ca448897135a227444f8fcd073e54e4564918d1785568eace95a1a5c64b72acfc21b2b2a1e7aacec7eb0aee17e427886cf0b61566e44b89acab33225c5e2559788764b72acac6790d8e353c8e792e719b647fc4308857121205fc0d68223025e0774a4c8623019e01224c5c019131517a62db877c874b2eac1d2889f07260ea45f28b8b113a192c81c8cae8bb7280c2f443f1a5c60fc21d2c21b039a1e7c2fe9415113e0e041d2839f075230545e48b8b0bb6242421681db238e1314193943e91cf3494473559390162d1aaafcccd19ed50563f5822320452d663f18b58a62f31145f28b8b0df242ec62043ad875a146428b93172abd47d632086430a32145c07e94991ead08b6116882916a145662cd875ea0c70a6403950238fd615dc36485b09fb3358c6c387e122b24952747ceeb0f01343667b8d7c93fb15dc2d849ef8d8247d24eac4dd1d1e088a0e6c1cd1fb2225c6254265852a11d413241cd9fb2073422ec897189109362df914a839b3f6410d879f0d1e2074ac981cd156a)) (q (ReplayFast.packedGroup 6 0x31446248ceb153e312c40e957a81af028410d812f0f2a035c1368ae716662dcc64a8c8b187632a43a28a57022631fc12f8c0d05ca31847e9850b0a062a8454f8e771b9639f46b189cb0856473486e863b04a2102c44b882919da2f64665819f275d140e285874514ae2dcc5998ae711b225bc59a843b085630945fa8a1514a636c431d42e584da097c606811318fe04bc3ca8c3b014232a464a821b19161d1452b8b7316662b9c06b87a30d1e1894172850315422a7c73b8d63139610ac8e68251081624e4490899f0a661c3e44b8bd88a67259c19a93af2a86282c05b814f0c2201f4007828c8a0731fc3ca8c3b192a1d1452b8b7316662b9c46c896f166a10ec6128bf5076a2bc48148b29085628dc529903102422a4c73b8ea714ee15fc59686b1127e2754a20442b9b0e358c8e6812085cb303435a92db0da6497461282e5153e358c44b944285cb1fb446a88d9166a202c21d8bf520de0ed45788a770afe3daa12fc12f0436035c1368ca904be2a7c6b18c9519161d145508e7d1cee27544eb82e5085620bc41891472a4d10ae097821b01ae09b4654825f153e358c64a8c8b0e8a2a8473e8e7713aa275c1728d3919fa29da172c6b525b622f43f6832507fa1c3a12fc26d01ae028446a88d9101610ec9bf8fc1264a29dc3f68d250afe4b6c8724113825e1e541368c3b014232a464a821b19161d1406b894718c2044c606825f15422a7c73b8e7d1ac6272c8e68dc1101630343888b7315ce1a3ca7d8bd9080e0cd4a21836721f61ea43e38fe884bf235446c896f166a202c21d8c2508562fd2089c12f0f2a09b461d8c950436035c4a38c610a161b1c66d825f0142322c3a28a5716e62b9c49d889702262a846e58e7d1b3e37044eb880b05ca140c31d80dd1a0a2fd4ad391fc85cb192c69e86231736033c0698f6d01160234172411397b2142c363871119521d1452b8b731666092442288d511b2202c414843b1046192c33e873317363094a9d90b50732113449180831412269c70089db13ee28542998e190c76044c087888105ba1f8c5604e019952358c66a87c723e936c66cf80dd045200c269ccf6d00da567a4ebc57f2882056436986b0928f1b1c33295669277088c85b90e51a49239e5e3889d113e3f4c594838107362f8c07c8d9918251cce194890925c6130439981d911cd208e31192dd1b624b8c92240d781ae313a215c3b506521e5412f8909098612f40ec81d303b601cc473804f059e17d413a823f20ad035e10d80d711310c3610294b081af086c6238c49025e1e5406b95188243094490b40d781ae028410d812f0f2a097c27f956f0e8a01b43f6832502422a8473e889d2ab2192cab9955528822f944eb8cc5263610ac60a412191b210ec0908fcf17fd0486192812084bf17eca0a4121878210ac48484bc81af04bc12f8e008143086c09787950d1e035c5998b73192a322c61d8ca90e8a028464e87cf103a313c44b8bd902423034a9490fb09ca13845498a95151a39f45318d45061a1eac46b85c328b215aa090cc9d053a325440e874518762dcc5998ae707b2208c5298a9f061a391446b85c305ce06a40418f15133e048214ec7d3198e0d9a090c7cf05c24b843d6841914c224c473b91cc8143035c654821b191632543a2812f128e3b9c5ec80a1181a0cd409092db20ba47fc35581410aee15f4039815302ae549c53b8831063e0a74a85946108761f1c99a4121981a2f6410d8c8b192a1d14097879518762dcc5998ae7055601b43f683251cd2088c63f86fd0dfe3ddc5498e771cfa4734a2081210d861c4c69c4121951a272454989af152e31fc37f86fd298a0aac19a84070f4632545b98b3315ce3bc469c8e0d17ea048481d8f79018e071c027838106aa24ec100814104ea1acc6b3823f047a415c806934314ed383619a840708a6383479c9543105205ac0418355133e0c22778cc7f080e30ec32d812108a6383477895429eef1bf45ec8c0d066a2dcc5998ae728861ad436086af242e218c0a093b3153d02865ec8ca916e62ccc57387952b3e1fb419291f526a21c3c5fa841f059e0ccc61290b527da27749f58e8114160374318919b18c208a405094b69dcf225c4a34d399262401c78a88292875251e06b8c4e84bf1fb412f48638dfa1bfc205921712623e2c46b470f853247e498d8a7687db569435940d7843604bc3ca886301ae30cc44e889f0ca6196432f8c5918ee0fb45c940d790c604bc3ca80d7187a227444f86530cb2197c6318c81173a0fb63638947112e40ec65940d790c609b410d812f0f2a227444f83ed25b6035c5b582230b5a201a06bd2db0c964ba467e905d0d56225c3118159201a219406b86411076208c7e993ff0b3a4d547738cb287db086c808812f0f2a1c3c11189d5216e1f1c52583ec8e1f227c44e87950e1e225c5b586c723c52dae44e88970c96188c8f186af25ce43140e8939c8e1f0aac3ca83d9112e21944118a53153e1c3c70b8a93152a39dc5318b3d16d630d45e993ff0cb2197c1cd8c79172a551c60f4b6b8f9e20747228e51235202143d6852705c22d4c69c470f8c961a3c35a87130d56403432093ff1ca246a404285c30c5606a43874865986e2f54a9886530cbe0e6c3638c5d172e251c61048239ac6361c3e7957b238a20744118b6b164e49cc61a48638436311c136821b025e) (ReplayFast.packedGroup 6 0x39f477089d49cd343c405c4e0d859e0b2c13a4e01817202848764db18172223c49d8d47a9962f224eac8490bae1d1440989d5216134f60cb8d399cda488267acc1f07362f4a658c3771ffd2c0ea9691e09277224405c42b78c06155205cc21b01424f5405c82b71906520c5ee893b01de2e7a49dc0b9043602849ea82b70f32520c629867f113a4f2c81c85ba88bb2a2cacf42b7817232b40508ca70436323c64c93d50f3609243cc868f0e22227444f864b070224ec15b8bdd27960e841c48b9f03b6014c874813f18ca117452983810fb21d1459d8aef16062a4c73b8d79040a0d1450586290c1618246cf877d122e205c8be4b0395de2dec87d8367117622e460883fd08321ea4231931d0b120fcc25d82c1107511765ee8711194e323c65687d919322bbc5bd868f1b0e3b1c6bc820d1ac622ec45c84190b2e1ea215bd4830173028410d93d501720adc22e8cb11139117605c821b056e02849ea845d113a227c3258b032072411222ec21b2b220ade05c80a104364f5415b845d113a326c12588230c9e320264dcc790c9e316a53ec897195d117663e8deb18bd0ade05080b904364f543cc82b708ba29f444e8b2d0496320432e8b9c965b31e432e8b9494fb086c050879927aa02e415b845d0cea29f45ed889f071240e45fb4a7d849631e45e9889d113e0e248648bee8edb2f6c7b38bf688bb31f45eb845d01de2e6222ec675113e0e2481c8bf2856f225c8854265849631f205cc76d0142086c9ea87990f361a3c388826515ae2d9c6448c85191a204c22e8c590172235444f8a9f15460e046b18ee1113a192c32b8c47056e2e4c3638c87112e076c0298cdb208a04fc09e80d301ea496c18e846b047e12ec13a83fd25ae0b3c45d84370f8e56da05cc265043602843cd879927aa1db422e8c851912326c5e88a7d18b232344098b6715ae1c4434783c903b61a0c029813f027a02e467a8aa1153e2a8c73e8d631dc2227444f82b70c5641146238c870f0603d43638b2d01a6336c8ff822900e61abc92d8045273a0a449eb4cf591ae10ec1e4868300a6076c09f813d188e1b1c59680d300e60c8c25d86af25c606cc9ce4c9b84ca086cac8445dab222f4422e8a7d972628fe1d0889e88bb43a4a2e42658eda028410d93d50f321e6c132845d18b6227444f8c490c96195c3638b950702225c0ed805317a604f439d83890be22fbc07a8d4f27be28c49cd83eb147d117644f845d17a60e841c48b9521d22fba51fc31d03b6014c09f84bb08ca4e723b9c89717b5099605082650eda086c9ea87990f3628fc3638679113e0e0444b8bdb07420e245ce8bf703b6014c874813d0e7603d42f8925b1a9e11aca4f43dd84764c9a132c7450eda028410d93d50f321e6c347824b16de2b8c51f86c70cf229f444e889f0702099446a8aa11cee39f44ea8b510efa188c11483dd112e326c5eb8cdb07420e245cc8bf3019e3be41bd8e0b08d61dca53ec24b0e8a227444f8265165a29f4411862b0c4e1df452988971ac628945eb83350686360460593db08765682596c6790d8e13c42fb86230e76225c6a781db218909961c086790d8e202c42d8cdb23fe353c355857714fa208c32b8b9903b6014c09f813d030220ec0d9925b0a8a257c9ac83230476099253ec89717ae0e841c4906117311db6050821b27aa29f444b8b2d0eda30747368bd08edb1db41258c231cda2f5a675c9d7188d2cb65e98e6d183d2b1e1cd8b8094fb312410d8c47147f02844eb49f38d9217dc39c49d7989a092c628482398be092c6314803876a118c1be453381620322050c0a1195614cc6418a7d014214cc4f988232b363042299c9f30142275c65589090d8e550461f889717ba200c2998b9e904702844eb8cab147e2f749c1879518a630fca3e8909128e2b1c63288230ca622840ed83a1173d2b1e6298329195624246bb8947173e521c6df49e78fd6279a53ec7951be230fa51fc89713e5086614a8219210d27ce0508c5293af0284655893b98a6227c44b94be924f1d8c6a38e98921b33d40ac88e785ee0fd2432c33514f1208e20f92e3287e3da2399cc3b0d8e322c64a87450d56251c2af8c610f564d4c6e145338cfa2432281c01d13e5097e69288311f8903661ae8247003e0362097c3c1043a09d2050c0a1111e313c09787950142097c447889d113e192c329957318822244136d0392a9d097e09787951856223c050425187fe39d424e81c9029d067e1da8ea715e25302089cc01066a2f2a06bcc03066a2f3a050c21b0d1e028406b81131916414c654411381ae028410d812f0f2a1a3c12881131866227432c8c47128e31da089c68f043604bc3ca80a101ae09440898c51128e512a089c68f043604bc3ca80a101ae09440cf8113186a324460387cf24be307c44e86590cbe312463c95471729044e44e868f025e1e5405080d704be086c128819f0cbe09b45508e771cfa227c089889710ca2cf4172c5271ca109b646a88d9103a55a42299531172e43a45f8425184da0944807892727290946128953e84db4e3c61e425184be37cc62e8acf16b6094212fcac716a630dc128c81d11aa0f74a04419f81ae028409787950436044c4a3819f147e30ca0cfc94714fa251ca25868f033e2a8473b8e7d112e369c44e88e72a62196440e8e5116c60f720cfc8d5103a54c444e4113988e)))) (q (q (ReplayFast.packedGroup 6 0x421c10c821317b254ec5dd93ed1e2541ae3e787450d6a385c8af8a93153218244d78e811256225c8354fe98b662fd464a8069265630ec7f486b51c2e2a4c54c8e77135e3a044958b3d09c2225c5ec833320d730945fa8b7315ce2f64a9d93ed00d6466c24d8351015606646684fe999fa1aac80690c887db15f49a883ec8167215c87880b29f9f23ac7e740b380d2463c03480b311f2215c7acc47308e2102272cc33b080e47aa399cd25232d02ce42b8c4f00d202cc47b88571952322caa08fcf193a1f3c72c87328167215c0598c4e9a0b3c8c5fa49fd890211fc204d28f2a4d02ce03480b3231d02266828088816727f442b8ca91916303461284011c6a2a4c73b8a8d139239f474089af1ac6392c63f8c951eb23fa4630843b195247dc3e78c0d08021e5461d850b1b8613942708d9f1042207c20480b30d5e225ca1b40b388763034654840116e62ccc57392db055641ac5fa833b01660f9494b897f25b141ae124843b181a2dcc5998ae706be08dc44b898725b2502a7acc43b184a41ac60649fd90ae01a464e8fcf00d2215c64e950f10ae32a46128c7f193a21840348c8b1eb244c452989b9044621ac4168c0d192a27f48a68bbb232e3c8c5fa848123eb11fca93514d98c21d143ca8c3b0a163b746cf82e9112e45324fed1ff13fa336c357948f2a9145366068bd9066a10ec64e8b3315ce1ad496d8a3d288650a4155906f14ee2a4c0f780a914160a343048ae4a26301a44168857181a23a421d906b8e1e276c4dc90cf066a2e6c335903b0c862fd406e922a9eb330346548c250802358c4e589930d6a3d627f4cbbb153a1c3a7acc6af112e0504835940a946311a48c7485780d2215c47c8f5914624184aac85fd113a192c94e94b49eb328c4034885711f2442a5b5c83524b528c6034885711f241845188c5916d655046f98c3296d74de444e4a8388762392518ca8300d2215c47c888f20c23d643638d4f2a821aac85b8b6b08d2057c4728835106628c491b8a532af6202c4724f599eb201a442b889711f237e47e64f5980d2215c47c90610f2a5412541c06910ae23e48308a8318ba3d64aa08df3186d3db61cf8aa89eb301a442b88f91506418462e8deb18f5215e0348f6d1f8a3d64a6c806910ae3d648308fe89eb3225c7ac50f3803600745154fc588f2463a7accf6d10ae3f143ca8069231e11ec23c847d251e00647ac4fc59f8a01a442b955920c347d48304fc59f8a01a47b690f30d8e227444f864b19664e5c42c92fca1e701a442b90f32a0900be70b8b3d1c6a1f3c8fb802f0b2e0ff40bd82bb07e624c414089fb0f5a45343d750c9a162190497e913090af01a486488571eda01a497e925f912e3ffa922ca9d175547d646f8541251e463c41a94489463202c41a8a310036006400e930d14823b7451551e39892310476e8c2aa1cb51bc00e8e54a0c3237c947918f106a43b49de4f6da3c63db4034906121ca47d48f19558a42f396476e51f591c6237c8769457251e20d433693bca3c7439483086c72a821aac85b8b6aa1cb418403490e5221722743258caf0c821ed432150f9890248da872c06920c24394879c8df251e463c41a90ed28ae199c9de50ed836e06d485886b2a1cb22747e98795291141860349061219323dc44e889f1b62192c864951696cb2ffc6238c4b0f9e2d9286ecbb3183a3c8c5f650c9995e1e5481c94d6a0c3225c03488f720c142c62a09462a0d710ec8c75061a07e1e548f150538d9a40c60ec873ea047237c03450158792130a748c47b1f820232541ca8300d220b4748500fa84e22ea541c069105a2a0c5a3c8f911bd2a0e0348fcf168e403c541806911ee478a151c2a302c5403e5418fc58f2a40fa5a3c0691f8a20b45a3959e9f8b01a44168fc511bd3fa63ca95589f9f20b446f4fc580d22a0c47588989f1734ac7174a83912e01a44168a831d23218446f4b65a4063052541ca8300da01a441687bd1d224c440378b651f16525ca304f8b85461aba541ce9116ca01a499b882d20de1eeca3a857f150a2a0c3574e9196ca01a44168e9100de01b481187bb054233f42bf8a849d2301a4416933705324d825b2ce9100d222444168f8b15b223e45b287bd11ca4ac423994609f173a447b695189eef11f49e293f09edb30543ca94e49de303cc0224ee78cea3d5c07985409d2301a410dc82d22c102e66808ee1102e2d4416d884a80d301a482d80b880d3086c05c806921f139ee8a589ff134d277e4ef91a880d302e403490f09cd3223c6d8c89d12772e2c32e8c4480d301a449d80b9111e2f246d8889e9c030e9c44f4ddb95ea22726d8c3a1171533665e7865d170127565e183a1170909b617a81fd048d01a60348e6883033fbc80a4069817201a487940a1911e32ba034ce1b0142086c3cd8799017236c470080691dce014c085888f102601446258bff0f9227547be8cd9262d01a670d821b01421e6405c8db100d2086c050879b0f3202e46d883c900a609b46ed87f303aa04fc0c086ae9bb709b410d80a10f361e6405c8db11dce014c49d8223111e233c6ed8e9119b649342aa8521113e553c73d80f9095e47f2136c21b01421e6405c8db11dce1b447c2893b04da227a36ac161011d01a66a580690daa15dc11185b10bda41aa773c6cb1202076c2a64ec79cfa39126d8cdb11cd127565508aa31cee) (q (ReplayFast.packedGroup 6 0x3e142a08af5008a446e28b918ea1f3224c7558f84a0d70094449878f2a313aae2e992c695eb02f475586b30b421aba39acd75004a1dac034883710722bd43c787350ede3e143db854124b606cc07d80ff008a1acc12287b903fd38c656c8e30a047224ca8c4e318afe47fcaae93109aeb01a40598219004a2bd43c788951f992c0e6268c2b188231247948c4a95eb1cd4a8c4a2ba93252b4046473591260092295c74d1ae910d62be8a8a84334e8c474402581661e6410c843515ea314403480b30f32086421a8af50f361cd41338b03113a227c626864b296a0e04029802511c60bfc773913503b6120a012c80b1966238c5498a9505fe4ca471884811cee3b8400c8a2b004a14ac4244e6385fe150a659cdf911c60bfc99484811cc52c0e57a88370b9a174c4008223252d2bd63638d4f290215340d6906a84cf099c471477397ee227c1c487728e6f238c17f90f88e6b086481147318afa2aaa21ac21900d210d4885454388e65352254d3290902446a21ac06901661e6410c88e311be099c17f879b086a4ee4239848124bd10d613388370b9a174c2e888010d56088c8a6426785fe43b42a08d11258e496a10cc26718a212a41338219016610d440093c30446227403480b30f361e6447d889f0702192c8088c490e6223a4405883f05e6024417e85430c8249cc6a394b50aa21cdc9848b688a8714042a1877d04ea294c1008d871ac61cd46bc93db180a100460e4731913e0e04325806911f602cc57a8c4d17fe305462594b5101a480c0299135152a1cc4531956495eb227c1c0806921da19043218b031b1a150c29f82f108fe2bd413a8cb3043a50fa21ac069095223ec133821901661e6c21a883911ba227444f864b07022c0ca5a913d23d730548cdccc517c944f6a6780f523f92c0e321925b01fe03dc9e0443580d212a447d8267043202cc3cd879911d22c0c44e889f0c9652d41c08053226a1cc439b91ff0d56148421a9272a26b3b9c09e8b6908fe496a773c1b1036e04f2731d2b3244228ac9014b0381661e643cd8069274219b43db90ed0a8219046c6925b0a860bc423f889f27820e046598ee7042a09d257ac6af0e76257c0eb8d648953099c62880b315ea2004111901104ce08643cc879b0952312440593c3249e398c5308a9311721ad46268c471606312a731ce7d0efa22746d885010c964a2a57ac0b30f320864133806915ea20e473151318d5e06cc2a0511b803250f2731c89d1b6232bc99f85409cab495c6234a2b8032006c88d8a2a95eb02cc10c84a8896315dc9b244a992221e643cd806911d211c423984a924b61502133c21901661e6403482671002088c2588d4f20d602440da92e4896302cc1338801044608643cc806912222bd425888e9107e02447318c8128561b3c36986671ca92bd605982671002088c10c87990f3644c4405883f01222bd4731c6af19374e74a844af59002088c9e190110d6a1b4c36788b90c062a4c73e889d0c96395464d8af51cc61df272ac5410c82257c28b8e54a26302cc4888069226211cc4745131816624441338801044608643cc879b00d244c4357939d0c4623a433384a8a2631b4c36790e50a9711c44744267843202cc3cc879b00d2099c47d86c70d5615dc2a591018d8e1aac8ff8d4f0f661ee4111906b2556057444b808b0866084c0ff82612635152e6a7854b19e306d4474454ba0d6088c2a588e91012363416682d1227912c62388473246d099e03480b30f361e6410c8911096212a413342c5864612ea133c4b111d220e49dc82c523fe1abc355852102ba054c92685770f661ee4045807304464f5c1339134858b23a441c93b925b61b3c1918603113a192c57a83c900a6073c09f84bb0c3a0b4c162855519ca1482596c1af06f112a6488847311ba4e8c25484af220112c63338541274219043db85010a8644c4474880b1072496c07b80fb01fe06cc7ab86af0d66417414b82130d6a1ecc19182d507fa12c47068229165a2a4c45e921f19e22fda596ce7d0f062cb444e513188e243b492d421980d202cc3cc919b1f7617c447d913104322004111879b18a247ac35585cf252f2274939c64b251652d2792cd6314be22ec79287ab101a302c9018c22a3d71ad43959263152639f444e8c4d18963124a5a8e9b1cc7014c7314fbb8a323eea8cdd1311f0a02cc3cc91978a32463e70d8640a26302cc10c88010446024c3cc879b00d241ac898932b11d217342e985d10d56453630a855500a6376a898c09320d6244446e93a3095212bc9959101a10e2272864c89717a5421e32592a515e941ae3638d4f0cf24e743114219816601a441b857d04322aac2d786aa843315f403488370f7502ce0598219189d3fa6117874d0f1a4402682cd0519293c8e2858f231a0638da7e2c47d26fe022a518c6af0e7e215e0d6817f28dd02cea8880b28e1f168435944099892517c7144219912602ce03488570166086447588e308f611f42044219816601a451880690432463a017cd871ac6297c017421990ae01a4059847b08fa549c10c928e88bb15f4399954d19b50fb62be845c8433215c627886100d2215c059847b08fa549c419843b1f8a2fd46548c8b192a0fb464e8fe918c20864199870e843311ec23e952710c20fb464e87cf0b6610ec7e2906b19fa1abc3558e6502b20fac1f7856f00e6) (ReplayFast.packedGroup 6 0x311c6298a650df2393452b8a9f085629da830c4a918a230545ff8c4b188e314c53287cf1dbd3cfe5ff8c4b17ca311c5d58bc90f9e3962791c4a9004a1e4c3c387911e1222246208c4918a230ac8088a651b82294c6c38c4b188e2eac3e78dd124c93c263378d2f8c861904806820e95cb0cd49324abbaaf62a7a53bd0111b823404551943894cb312c40e8c528e631b242b786aa89530094444802511e2237c41a928f20c2238c2a184a90f0e40443c98791188231245ff8c1518562f947918baa8963237c25888e28e570e145ec44b19d5648ea1aec6ab0e56083e35592c30d65050e10f82d4804b050c4498025189d050e0128c95016601a43cd8143041e1cc41ae420f8286083c0128069106e20e4a93847309621cd647788e28963050c0348025041e20dc41c952708e606544058c9519161d14059879b181a328c5b98ae719521f6425891ff0d5e1aac0ae8153036615dc3d98a77216247f403981e718c22fd4191833b26360ff445d8a93152a39f439a8a0a8963009464580b3195230341078069106e20e4a93880b0f321ad42588983a9f62f62258c0b319461f6445c8c95152639dc6bc8e7d032a1d1419a8205130612c462749838fb222e45498e7d152a32543a28b7315ce31848af873581721df43059106896334bcabe4143804a02cc258868f194630343cd8249184a43c40a144b189621cc601290f0896300941078069107220dca9387a3184a3254645874501661e643cd8c0d194632a43ec920308022a4c54682a31cee27246bc875f15ca12044718911220201a441c88372a4e120464a8c8b1cfa202c44c83af2b55083e01280b30f3601a4258820f0e6a32541aecca90916322c6518c9d0f92203460682490d1e55ec538884b06061cc435a86af0d56157c68c8a6114c639dc54a8d79265a1cb410083c107fa0d749ce8473035a12ea398cca3193a203464587c910962124654936d1d9e16445498a951cee298c6bc852b1a360ad455d420f80d202cc0128c0d0d1e328c3cd8249096230940a18f09191632743e48c95041e1abc35581410abe14ac53289cf1cea4602107c0250d1e02cc6518c0d0f3609242588c250e62050e6458c9d0f923254406874516e62ccc5738ca92406100479f8a93152a540c76582a3061639dc7708a63051235e4424852b0b22132c2da914b1402260c03389230022083c220814306724cd2258c02521e212c2398c069118e237a258c025191602cc6518ca90fb2303403488e90962336c3578f85028206d45fa8ff12a4e11c461244b191d2322c6518ca90fb230343d18c950e8a1ad425888b9285a1cc45498a95151a3e1473b89c91af202e487c8c25221711c42399526a1f310045724ff186761004901843d26653e1699c91f511d12b965998ae717ea0cec21e83e507c6282c0f58309099a02dc57242a3860e205c79f426789ce178c4284025816601a401282a31cf622341334ed98ba2160a73dd12d0d9623b435585d12476238a55dc5b5050e39ec187426781660a8c55d93450f3200947f882670d5e1aac2e88ed9111e3e127f8c0b305462aec9a2879b0f32099c35786ab0ba248ec41f949f0d561abc2a0895f00de446c2c14267957602cc3cc802500d21b447cd88c704cd2aee01280691122237c4778abb1ffd3b662a0895f017a01bc96485170b052aee034802511be231c44780b30f321dbc7c2919715751536623854d189137a66248b1516ae310476c8be49813024c9e8476f88fe23a23b4c3a71701153640691e08547009405982a3111a1e6a151c025111a009405980690f320a8c47686cb0a9a44b441b883910ae1aba151c02500d20a8c41b88390ed223bc447854311c51da603482a3107220dc01288910ed21abc35587b30ede3ffa55dc5412262496a3b7c76f244a006492d8abb06fe2374467476fa52606cc8fe4769804a223c03488c722151cd647788de8547009403488df11d2231c4628de90d5e47fc66d92930f7a15dca56949905450bce2cb915884c33fc45e84025804a1cd41308069112a0bcc81f44a58762040a179d1ab1f990986012889318a2009444a876f0ed2224c3c782610e6a02cc03490f9227a0bcc47d91ab11c612947b3919085e701a4059873504c200943c788930ed21dbc44a90f9227a302421993711ffe4d148a685d1247620fc9cd82f905e61abc16a943ea29b229c35586b3017a1ad40a091fd280e10eca008a8ca27b3aac91d883f1c220be4179843305aa50fc88bc6ab201a463a604cbc30f723024755923b1c2143e646f88e911f6532c8c84c09980e302c5fe8c0917f61f2cab094f4a0d7174441f4d398ba6174426d808e996319c408047b997fa37cc60042618e6a009405980691126098413887690ede225469c883929aa35d43b5833108660b543dc95450d56445c3598a3d03660dfc7e6476b91f6472a138c8370afa10d4a1f86aa84c334e403480250ed21cd4449878f112a292441c94d51aea1dac835851f1522445c3dc876f21f2238c47d843305aa09c41308cb0a22f1acca499454a1f311cc2408ffea0d743b4471906b201a1acc35581b30e571cac321506b8c9254dc88b4d3980d200943b48a49112a1cd447493b7232201a446f88fb1a724ce47ff4a49906e29226bad43f25561aaa3d0c1d70e751cd601280b31aea1cd4449876f20d61e8487c883f1ee2))) (q (q (ReplayFast.packedGroup 6 0x47c624804f15962d5c58a8c15171630ac6208c530732142c6c1844313ba39f45858d9f040246924cec90329ce375c687928f08fe12044a848af8856009448188b30d0a19bc34087110a5b1a3c6248acb16ae311c60a8b8b0a7a2f946158c410e8a100419d838d19f626e46c38d63139647344c98f8d0a5a0f92215c42b20a114d66238bc9189a2b145d5442b97fe10ac29a926516ca101c4578a8d1caa22ea457c8f524ca238c21d88df13924ebc0a086b30ba2398a29ad05111162d9429a8c4917fe311c6228c15179231349638cd7077a0f3c54c853d115e2e2a29acc490a6a18945b2868f17fe2b2c58a8c47182a2f2462692c7284e1f643a28cd7066a26745498b8b1cee26bc505839919d235e43af8271899a09c229ac535188922ae88c8cd68a6b31245b2802517fe2b2c5ab8b15188e310460a8bc9189a4b1ca13874519ae0cd4151853515262a5c54c88ab1cee26bc5058a3b12564dcc5c58d790c12182c1cc8a751c46072c1068205122e41b47da86f70e4932ce339929127792d962158d0f106a202c6eb88f1251e238c8288951036a11cc359855f16ca2a545318c471a32312a4a8c019003a229c76c806f0b422542584d197189109966408c7718f20994641442b9892314c2158cea933b009433b8d2f11571a1c029924b249e1572431ca0b13b910ae2158c44840f081c4ee442b885631223d9c383210510ae6288c53111610ac4558bff15962d5c58a8c47182a2f2419a84430d5e05046de93351396273c3f087e3153e2a64431896e8857222c6598c4511561ecc2158c488f67009448288b30ce61abc35592a5201a192407f895f00de01b449f846b24b615f42e885c9100e21c2215c025120a22cc455888b24ca1abc3558141188210ac3438a9b18a22ffc19a840718a650cc19484c308764122215cc51286610ac19485770afa17fc43d87b310f125b621d83e49157311458489050d6a25b444588a9115634bc321820f0b421bb40c7818b17fe26b47dc899c92db2c2448286b512d92c26584888b1cb2009445986b5188a2ffca1983cf1339396644586b51cb219dc622899d17fd396635a8c4512db25b45ff4b09911600945848cb3879650ca584c8b1065241824cecc5118a62e2c60a8bc929c2461c868496d98a2314c6208c150df24972458c8b112da1bb2458c5af116125b60c8818b098922c62d3887a915f24ac867478797a21f245ea417580423b643594025804a22140ba45e1a036434227dce771a4d05d60128889189200944438025111205d2138c20512d905d67918175004a4ac413884fb0bc21e5c2a0867301ba19043da88f51e9622bc3c39181191122bea0e8c0e8f0f3d2c78d8b09189a1f648078a931cee3a046e8947717451786876802489f73c8c138817509f6314462380250f2e31343ec8bff17922eac72c8be489f7314462382711e4605d427d8c4d17fe1d14a1387d91e362b2c5ab8b15179230545f28c2b19ae0e0c7f88a9327c2410490680ad02d6138427285e089f72ffc0ba8f232562009447a88df101631343ec88e308e213ec89885d10d561ad439bcbc923c6101c8f844fb989a1e1c7564271a5620094791817509f622bc96194e711e610ec46f88b10f2e09c46078c8d177a2f6c6138737237220dc9e1427190164b1c6448c0517662f4460e930f133a2c3c4ed82711ac632ca458cc51188e202c89e8c4c915f009445785410ce603f407f86410a32145c3da925b1eae22c423f90c6915f00948a68d2f115e238c920923f09024ef2961d2c318a2311c3cb92c7989a53a45ff52c38f3a0ef46288535988e4084620853517fd446e88d8c4ca56305d48cb52ab951a2302952c6af0d564034a085297870a2b12945d4c9194d495e17d8246a3fb32944098caca3eb16bc404519799d6314a8c8c08b011e02348725181a9d6301215bc049011e0ada8acc85b101a32828a6c0251a5e22bc2584ead98963ab461551238036448a756cc451d5a3102876cd2f115e238c25888df21da48fc17f93bca27b1f645ff8c1523c63ad490151318ed6535288dc24b18a544062bb86c90d5514de29b88b8a1e712346084959803243ca29acc45189a30ac60a85e50fb2142c9018a93152a39dc4fc8e7d1dc235e429a8d9f1c8e080402589588f0f23d447188df08e211cc41b94d489f723d46fc448d89f6302a0bac025111231240128889004a12346eb8c53004a22246288025111200943c38175188d42c6880863082eb009485881751e462ffc3c98d8395962d5c58a8bab1792305454e8397088656ca0bacbff004a1e44784888b185605d478d863118821e4c4d9cbab17ca517c5e4951529fa2e2a318c9030f221e4c58b83cd03b61a1409e874116d206dca6941758e221a3c8808c410f26142c87c811d8e8a2b2c5ab8b1517562f24a8a8b8b066a101c1ce8f131e0e409c7a087e1135626cc3d4911d14f2360c06381750c620472880c3b90f221e4c58b81db0d0a04f409f92e701e21b3406d50f98caa2e2a858c025091a375c3c99061911650ca791c88b004912360128889091a3122254ccc71671123624680250f0e4182246cf23095200943c9848d2162303a246c0250f0e1e4c2548f23091942c644589ac891b2ffc6258c471756314c53289ad078655ec5298a9f1dfa39142468be4885740446228c4117fe2b2c5ab8b151856) (ReplayFast.packedGroup 6 0x2c545ab8acb204230ac915850b14ae2b1471b8de914a6340473e845b1b0e2a8c79b8209208639328a2cabb113624cc23183b906f25684037807126c645149a453339576226c499911f264d4ca64428b0895ef312c57b8c52a64f2214992c88716112bde37c945f25dd2aee4458aba8ecf32b43b38af6993f309c64f8bf7177a203477149e7990a30745d98c8d290a321a213c2a1264a4d84417801b02be0fe44f3842695ef325c6138c8d195a2ef457b8bf6a64b20c414f9360a3933a4400d93c525d13c1682b925b1e0a4722990d07d05490c1e2228307093d4c5e28695568ef70ccc1c1877b10c54c3e1998a0a9577221c55d512997560e5c5f2945f066644a255dc88515754c26183884a95772aec5e4516788fa4ba2748ce9102c2459a974c15f29e202447e292e58afe0a9a748c839053e3a442bf87c49eef11ec7bb4abb98a22aec5848abb113624cc6208c49188e31343ec8c1508221d1458a8b5715960a8c66b8a931cee39f482c8d79175608149588be508f20ef49088379045208fc49492c72326312a963d2c324b54ac673e8e810666458c50586090c16441c48d877d102a25027e0c8d911aa10ec4058fc090c70ccc224838310c537666ec8e349577310444292b1258e226c499873318a62aec62852dd8d6a312c355881d0abe345a399c57d28e21cca96ac33322bd4b1e44292b1113624cc9618c5329aa29546288c41157731246228c4714ca312c55d8e4c94ef31046248c1517ca2994615844914ed29569fa87ed1a4a35f452a890ca58702440af86af0d66168452a8ad90dda0fe40c7920d2586160c01182a4a58715fc150808aa563226c4998cbb91e24a3c4788cbb1eee238a411c82318b14ab6a488bf6a523514460e4fe786763f9a7acc8f91eb2238a177c27f04f60bbc123507f9326072c83f4f5b87963d6a3bdc77b22511cde3c9873696cb0f2c5b28014a5074a0c6245285910e3162941c7451f5925be54f896ea47b11c491e5093879a1a1c849526fa37e0de2520c019003a006c520526b87063a641a882052001494e4068c4aa49f1f9c9db524b8b52180a915c6090a1a3c3a73ac323043e3c8a503c6830bfa281a4fec9fd11c511062208e74926704746274825904a24ca8eac05323a929260ae8a48a3a7496c8e952298e2200228acc84522b13fd61b680e901ce4d9a0b9cff502e537a65658de896cb24245b2520d82c24a0a8f8cb0f28d5475633f93908ef700fc3bd5087a10e32da15bc043056d292652494aca3a7415c9b451bb9122423202bc8d100ad37362878dcc8c6318c42534313813a0c4a8d2c4652a49465e048949e9df7007477d518192124a1236bc90524a50cbe917832e81030d0404041cd8dae07328a6c61d29e5452e9908138a29348bc935513d88f24b52898c3352419446e199922aa0a723ec829425f80da097a748c8391d2104be191812e84071d4410150ed866a526a868c6650c8128f651e91fea18f0ed49a650838c9a46ea126c58b049941861a093eca093226ca434fb5812a4ab27b1c89715b93d2e2c5914a957f06b48e944d789ae2afa79fc2d323a93c8e1e492289e131bec0e187209d5f205466548db889620a446d4ead8df23df2754c0ad2961398e88c94e09cb323a41bc88351066537208ec885023939568088a249c7f190c93786489c77310460a8b8b0a862f92711c5cf0ab537f633986432aee19026dec87b13d217fa6c1d0cf13b23bda687c35110ca26aa67dcf6318810476443811c9707072c4ef49d791be238c9478835196526763058e3e924b1a1439b48af8e7e50c43564737879e22ca296c74d223110ae2ad855d217e174c60488e8878f2e1c21e8b82823b047462843c3920617f429688b28767240c34088b3078e0f0a08ecc4718920ecc215811d245e275c62943b3988e2ffc1d98c48894f241c34283cd11650ece21583b3023a129c4838c4d04961f6462994e711be11c440591310ba21aac35a888b0e6d129e21583b3023a009488d89070d0222cc1e683cb00aa539c703876b08e2452425385590be20074a34454386760e3471d43b3823a10ac0128bff1892311c62689d7182a1d143ec8c53080223cc46f88bb10162a4c54a913d1cee39f477086810ebe1df442484dd0a02175c2a9411d88560ecc08e452d878e1d0439c818b035e07721e3c9030bfa374c39c81332212156c26a94688787240c2fe87410e72062ca1f81dd01260244754887b10f21fb442143b39206312462383b30772494c1e183cb079a3c6c61589b31e1231021d9cc47162a2d5c5658bff070230542a183b30c8603744459265245e0cd462984431b0627741de8e8124562f921d9cbff188e0f1c1d983bd1b06267462943c7989231045ff8543182a10041c089030e222f9429e833b078e14b42fe87390d6a22ba1e3cc4717fe0f1c1e78d831e7e375c62948af971633ec49289b88a8730542008c4718920e0438886810cde1a1429683b3077a2f246c18bab066a3c4c62987cf1bae312a08ecbff0856009448188b30cde22bc2a186850d02013c388868f11162d946248c471116192c6158c4118a6142c08e4b65865209f413f81f925ae089426282d11d5d2b163a289b9137a3a045128d011542182430595af1b3e3cd466845439206539c9478dfd0a8522be21588af004a240c45986850cde1a044459265133a)) (q (ReplayFast.packedGroup 6 0x1acca1f83251bfd2bc69379446924b496c57846eda64e2214009947f0fda4fd4376473392061e4c49246ed8e6653540af86ed1aea1abc21d82990fda1ad462883f90f7a314c1fe8fe590163ada77dc3bd1c6d35f62e78552879f01c43648d7c830f014c1e781869c874d2469287c094d700d403993ef28b629ac7218efa9ee31d343d64e8f86663f92721c5f10a2a36b42ea49b397ca2f241998c41189230ac4d98c4696cb240c3c98b65124a013a71fcc49182a44a45e444b3896623626fec8bd152639f49ca8c4914ca478a148c90315ee50fc148831b10ee3cfc1f94af795ee1a1439c4db39d6e359e2088c1499670b441124c9fa72601ca5c1cabb27251526048809505f248941fd83f304f205642a44b67858e2aec1fc4af78e7e5604357483d99fa0a6c148883d01191e766028c071822302c1258c0e84e71e7413984c295e30ef46a98d8d06f12b169a987aa9523351479a48239046316a52acb951732092c5c949e7a522307a4ebc19d0935256e5fc92ad17dd22a6199838308111bb6376815f26fe53c404546ed8122024c97245df82be11dc83e943f0d5d0cbe64f8ca483bf4f0c4f38c888027077c009811d223e2214445832f0dda23c44eb945711c50cbe442832f11ce22a446f88e308f611e468885df196501ae60a8c5100d62f22473c09319fe11f497493448ddb024c96145df8ba22e0a009c013023915be82b9314884f2f4c5ee8bdb24f22f42122c06f00da2022009c1df002619cc44284270ade177c8a29093264900be5328c488027221452a856f0bbe077c9528ad91116221c1138013003e00bc2338465048a07fc1f786b31c7e403408086770c8100be2138887202215bc4428c5103be1a3ca2394110a0231245ab811f18a6312c0178a531ca1168656b8b2316ce33ba009c88503be15bc9528ad9084e177c2d0846708ca4ef415280130c7e36b428d8b828027058400991f88b43109c44390110ade221462885df264e24140ef92a515b21a3c9bf85a1288e18fc0ac94110dda140428d85af0b4e00741908877101631245ab811f18961df40178a528c7f01240228648884f22142b785df03be109c33988e72126190c91c8db31aca18fca23801f08ce0402473c1df084e221452a85df0ce6190432185190a2e18fc150935d1116221c77d846515ee491c8bf82271ee118fe7ab854526fe11949064427910a29542b785df110e4c9c0ef92a515b2256c31f80230542109c39982270a3a07fca0882450026239a31fc1df0c7e15dc3f58b8326a2012231fc1df0c7e4a9252ac0510bbd1686049809102be022c15382a50b4254aa4add37f02c2119c2328d67277918fe37681590d6638fc2bf80448adf256c2ef8463110a221c1dc81df2052366407f8c5106ee29548089447153608a45848905098612fc19083fd25c6415c856856f0bde2a4c73e8c491d1e18fc72185d494ab568403885771afa16bc8ee916892b7077c2ef83b91b3203fc2318af106ee38dc7539057298215e428d86b30d56056444286ed0b4e16ac2d785d515221b9c48283290f2621ea2efc5df0239210618f8767847e09f22efc841110a221c44581df12b619cc2ef932714aa1d9c92c8f449083256c0ef85df110e222c44286731bfa48e49618841278e00d4934822691cf239c1fc495b8bbe4c9c0ef888511162b144ad8c5324b3496408f4ac58bbe4c9c0ef9081158a3054443888518a249942088c2b215a2a4c716c88b24ca2b2c5ab8b15023e2e2ca8a8b0a958b222c71645df83be4c9c2ef92c7269a2214339888b158a48e43208643079e4b0c28b80f324b63d5c18f823b244d4d7e3e78bd4a58f077c99385df0ce6222c4428a5594aa48e49638642a69b19cc1de935f1c6e48e496ec0ff24b5177e629888b0bbd42b645d8ea198961f3c6234b83a8221aca2efc5df110e4c9c44281df1c5a2e0c33b9265182a311c6258be518a2104471a844906660e0c8564b839892311460a8c4b17162f946288bc9249210445c14e2d910a077c4adca5526991c5611282ee8bbf31240ef935f01ba4c9c1de8e37110a222c9a692652102221c5658b57188a30546238c4b14ca2e2c6158c512686072c3e7957b0732104496e872712b6294c4ef829d1d42177c71687151ca14d7e1de8d530c9238fc1bc823d0d6611dc6c6816127ed4d3639992c32779167e2cf94f911b1451632086431b6614648a253439856196c5c553358c82190c8068cbaa667156c2ac85a50c05492660a8b8b071a2f92916cc151bc22f228a2cd651d0b1acc91686ae958b190c91c8af51589342e1de8d0a9c6f11d49244e27a82e39426f4c38307162e826f0c3831c4d2e0e2248b829b67190432184d9197735943594af79b66519c1678226958b190c91c92c302012aee1698438937b03e46f041df83be3102458ce8511ad102642688bc83bf4ccc44d8933197631240ef8abb113624cc204805115ee3112204c1df1576226c499846307720ddc1148c451896523462941df910e2aec9998885113624cc8a28c4924ca077c5658b57162a102462241df910a24141948793079622c43998d7d0d5e01c403687ed083e057c9fa887b098a415c2ff922703bd10266238c511756314c5f28745070a1be41998ac521264dcc20489b9137a3a046c38d0115423cdc1048e8b1f4e410a562cbe50666311437c83850e8a) (ReplayFast.packedGroup 6 0x245c37b8ccb0bb21c7a3d7c3171112223c5788c61192a30ec3d786b525b632ec5fa8897184a3274654874d16e62b9c5ec953b19920ccc4548a93141602c47408e7d0c12458c851850b1dba367c40f8cd08f5f0f6418b8889184a223c5788c61193a32a464a874d18762dcc59986ab0d5e33f42af815f1126225c64589b317b2276466a9527053a2a4c54a85b3106639947408e7d14c64bf40f38dc10f5e2fd4410828b22c6417a258c91109610c5e44b8d831d4a38fc7178d8325b611a420f889d0c961904806831707e538fe6c18e3f1d4b386c6974e3f9c5e1b446c192db11ce32ec688ccb5113d32ee23c8e3e91cf22244888f0d11ce238c23c923b1a22515c2e886490cd632ea72fc325043a09fa721cc1307362f1a0bac161030e05d435985c910ea0b0416591f89c7f0d7c97e907d106a20cc0af8f049c5f445c6c14e2d91f2238a714cbdb1902318c6da8c269bfb23e48994de980363e826d9cf2d1e5d360e444950493b320d423d88e886370c6c4ec4089984a325464589b30a1632743a68ca916e62ccc5738bd92a763354a818a93151a138473b8dcb1cfa416484a91f7257618ec3c0881f03d2182c0444d53864a09fc16888749a7332f460f4cfb996a22825c1cbd3080e325a57bc4bf297a130a578cc9d194632a43e58af094834c346f98a4095e330ec6308c9d18fe328c7af8c9495674b8c1fa4a7782ba3a12535cc251fe22fd2154c01f08660aa2532c8df08e22442521cc8b19522eec6068bf5252e2f624f9d3c9180527b644e952693b317fc43a49b3993a322c3e78ca893172fd46548bd91bd254ec560497d98fe2f3c8018bb08a3f2a644d7851f12563e2c5fd43c7878e2e124acc20f0b063a14037895e8c2f072424d4107804205847e2810719fa185c05f410588fa057c082484d8666104442642a985524fca492d0bf2665230e20888a8915f39dc6bc43ed906e0fb2456c019003a010a426c84d15651c3e4068f468ddb08144ce40e59e3603922efc0b9256103966008bdf170a2f0c07281cb0bbd1b9e60484831b1a48c2366c0e50bbd01fe03f8542865f4f0c808832f192d147e78d8a93153226bc495851f1c5d18c66078c2719022fdc5ce8bdb1b06318a2efc36d13b24c8a2a4d4ef180d147e208834e89ff15fc45343eb82be11f41f5449d8b4e180a1f5c091077d0f3e75288d487870b0415243bfa6420fea1d9cc6517ba2fe477b8b9e85ab38a4620424185321fb43de418782c2061c67e41e580de27b20c3c70f1d9904763d5956311ad041608281e5037100e600e801b0c7d009e009802711e6539c08e8039251e3dda01cc02720a2221c4459265110a004c08e83d929ce23cc46f847908f6447c91780390d023ddc2f888370ba21ce43a088010d661ad4a1f816107de4d641f59581030e0cc416a820100d6307c5868b4f174e30745f0845f184501ae208806a8073009c828888711164994442801311e6237c08e94e708f210ec88f922f1eee00e441b85d10b9a1a149e188010d561acc3a08c150d6a1b24a1f816107de0fac0dd841109fe34e45598a9912564c8c24e906706064f3a0efca731526397c7678bb680d74f0c80888c31c9e077a01cc47911be11f421d8f770ba2173445786b517ca33ec0354027913624cc443888b110a004c013866f12fa190c1398039120e0ecc91c86d713e6496c23282408767190c1399567201a1b24a1f92e3062e0fcc2318465266a4ef40ed82918b961d0201cc013004e19bc321888700724c9c3c883c284e7057c0db94468073009c009897d0cde190c443888b24ca2214ab3900d0d6a1b34a1f86b3062e057c01c933516121ccc7218c511ace3d1445e8a931d0238fa01cc013004e25f480686b302be19bcab386cd0d6a4994442908103ba4c9c48187410bea00e46288c15185638b48ad40478a16454a013c0270026221c44280470dae2c22120d2e3288e4dfc13983f302be0564373880114d5011e0138047110e222c0098241264e18c44d94273879e5682120c051004d011e1dc84630026241c578804703b61a0c4f98097a5c612fa023c3b908c6004c48388871116511c5788a8f094e076c34290b104e604fa01ccefb1249009e99388871116221400986ed0072009c0238c5114ee3d12023c0270026221c9938039110a1bb4481888b24ca1e4c399804f18a2011c21d8c53012e1ad4366943f064a36cc405887305a22aec163827907f2057c9ad40978e661e4c48186af02be5604243935b0e7a0c7c93840478e661e4c481888711162214a23815f02b2560402394d50bea2bdc3a0943f115a0c9413f82d113d1011e18f854910e6357c5c18806804f314c0099327110e00e401388850dda17d44818af70d6a31449328c15082237f201cc7910765009e4429265110e1bb400985df1aa6009c23a937f288e4c9c481851f00722bc4ac091bf115a1d0439e837f0bf61aa412084ff09b6011a01cc51f1aa6221c44292650dda004c2ef802708ea4dfc99389030d0a0efc459948b06ee489414893d309b6157c442926518a2312460a811f1896299468b4027803a48dc4ac925b2442006c98c90570032262c2088a43004e00e404b837f04160e5c3e7843b208227726a9c0130bbe4c9c48188870f263bec39983b3124a17d485681612b0246fc39f8d530d9250fc11e84ff064a34e443c50ad8d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177422e86b50d56157c54e83fd0dee3c3222ec7471d9e29b454a8a63128e346218cc08911122e0c96d86cf0da2186c786831908f24dfc471891125c61174797883f052a334a18cc88901122e0c30a8319228a46ba18cc0891706185430d88890da23c344368319107d21b62e985cd10d90a9e354815f054e006c570431997061ad436986cf0da240449e188010eda375473b889f208a32d43b0820106312e0e44486ab0d5e223c78692b517064314a844b838d5e057c444888f1e1a1aac2e89225256a202c9e1855f011219fc3119011107e48ec95f94d107fa1db4a7f8a9d8f5634549ed4a31994a2f5c2038c0a92e32e0c60349479dfe347c7a546ed8e8e1bb443245918b2e164438f490da0063efc4be486d8aa61554029879a8bb31e6c02a855688bb243464f443f97aa2f5c3968bda8527033c33f862281130a4c044821b10d90a4e4498889087e02244368fcf195220b42ec8c0d004a322c14980931dee225c35a86d325b61b3c5ec94431a4a17fc549887110ea26bc47c8325184a0c6e54e8bba8527222421f808910da20b42ec802505261b4c96d86cf1a4a117418d95268527222421f808910da3f3c654882d0bb230340128cdb0d5e549c0a0889712e223a45ec87c7052521b644989470112176488086c719b618046a78cf1035a1cec3258091146223ec444843f1d4a31844478ca9187632546518c0d191633743ec880b10da340476e4cf1928e02242ec91010d8e336c3008889087e223c6548d4f028247fc606952710723e145fa8cdd14561f1c3f78ff120a6309266ec889087e02244a386c719b6223c7c28bf51952353c0a08ca30bb2303464587d911be3fc447d8c24928f224c4a38889087e30ec6518c7f0bca322c66e86b50da232a43ec8537101638fa66ec889087e32546458745128e024c61d8ca318fe02247528c6119e2202c66e87d9218533c667886ae928f224c21f88891946176460680891916251c66d88370afa1b44359889711d232a40a08bd908761f64a094947911210fc04495270a9720e42a58e2e8bb310fc04488891d220fb444791672a4d10fe0448d3d043634f404486c719b61aac2bb86011a9e10fc0d68e1b0e7510fe69e86c70d56353c2ec939d1c3610fa2eccd3d128e02243638cdb0bb134f669e8ecd111202cc044882d1b0623a451e8f050a3a3c5c77d4f05905a336c2be86d325b64b1469285cb13f93bee044882d11d228f4697866b0a3a4ef4324847f1aca44fa77bd1ff0d561abc2bb81531a4a523a766c0891cc720b4120959e9a7b225c69e4e3f91d2237c23989109a7b38fc0448e631b0634bc69e8837277a1854752d1ff0d5e14740d986489a7b360c7318d2f1a7a38fc04488e908e64ef430a8cda9caf26745124d3d9cc6223c044888912223a9441b8d3d1b06238c51e81b71cad34f671f80891d4a20dc69e4ea5911e22249804d399a722fba731c089111e38fc4448e63106e459c92d801d1cae5412731c88f11123c3271fc0891072152c4448089107238be44793009bcf1d3c9154af18f8e1f02562d4b907cd290660f8c97180e3fc45f749fd8f820b0443a49719bce1ef44b882ed10e9239e281930d244236d40cb4413a1b6461c20945d99d222902128c3b106f1022604486c70d56403486880890d8e1aac2af888f111209442ec8c3b193a32546548c6111ce3d6465145d9811209442ec8e09096227f4419895108e638b24fec8fb11bd22a633e910c8bb3022412888a9096323ec899425181121b1c355855f1a9e0504447888904a230ec64e8c951952318461288e7194623dc25885d913fa17d46068bf508020cec21e88df07ca20d44e688571d021cf42a1867d1735239e3a6880d0f962b14794425181121b1c3558d4f04a223dc25885fb0bea160c46f88351b5a06d4471425181120944454ce1b0d8e1aac6a7843f10434e743d7d34519e1094644b82508def4afc83545d99a9e057c36386ab11ee12c42fd85f50b063c746d644b191ee353c36393970e7e19f4ac0443f8d8e224c18bd0b70c45094644480890d8e353c355815f1a22049e97e84790ba24ad4912837727360dfc1eb81270cfa188a044c889062e30ec64e8c7f192a223c65480891eb2328c2f2880d0f963cac5388a5f0a56157c35586b50a6d02260448889062e223c6548c7f184a09446978c0d0962100430a88891a5e19ac5cd86ab0d5e40340a08649036602f498588e90876225c138cbd92816430453a4251811218944448317111e327434788e704a21ad496d8cbb1126322c4d9889717ea30946548c950e9a2ccc5738bd92a76332454990611cee26bc19988a9069e457c59e80b104e1094635586af19fa559c806815f0cd619246b2930b25f902264478889062e2bc47ac889711120c5c3d78c0d184a223c578884518c23f4c64e8ca9192a1d3463f8c3b16e62ccc573868f17b20cd404486b525b6510c73182ab15262a3454b8a990c12182c73e89c9147624ac784850b0e9a37043c0880b1042207c81988e9010624dc21d89a712ce0c44128408991120c5c3d78c0d111e32a46308fd3193a32543a68c7f18761abc0a085d90d821b0c4498bd9184a32a464e8b7316662b9c64589b328260a7421f8ced0dee02222eccc0d17b20cd4612840118fe2dcc5998ae72886398c5468a970c12182c4e48a3b21da502c78482870512) (q (ReplayFast.packedGroup 6 0x6c28f82a51e5d1aa604480bb111202cc08082230cce192c1e9888f25fa23a4310c43b15ba41844528c7f195231846128b9b17ea072c19986cc8c0722946548c61184a2e6ca298bf487a7222404480bb016619fc2a783d302be11f467f86b311c6326c42e85528a9f061c0b0821f0d650f4e05d8089111202cc080867f04464b6c65d86d30d6a223c2a782a726560424564816320c2030444f83d2854f0074a93801b1d0a3d5c153454f8cfe078428f85f30aba014c2a7932b07a2030408481388a9f33ec1e9451f803a37a2111c6ab0d5e33f40af8dad043e006c2c18049115a17e4592421f8be635f2080c8890176223c04480b3012a024441a8e0904461ad436992db0a9e1dbc080802115ea3a140a0939d02c60a5c56a845d0ff21ddc100821f284a4e94a70851f15250a5e04486672289058e0f0867f052d04064498889011202ec0598835044602442a788a70da6058c64d876f0d6a382444785470bb20404324807f95aa01fa2ecc67f1445153e4ec80ba87a72f6465489b3184a2fd4830884c844702ec70488350122025444480890166223c35586af112623a4178847f08f64e74311867f07a6151c11186e702c6153c0108ae910e9151e81f89b30a8d152e02982788a8f2f646068c8b184a32548dc8bba80ff22946068ca918c230945fa8b9b00fe498a22ec8a5181a32a44d98a6a87db11fca524331aa7a32a218fc13915a2014c1e842a98776014c4204297a3aa0f4409c429395aa2292111c31f00da444443a854f0e2a08ec13e4131863e4eea093c98b184902ee09382930d8e1aac2bb88890112224c4478d4f19b619e4098815719fa02ec0ae862328de225c26e88390c0623a43e3847115ba11fc1989061113d06b686e8c048263225c09382931a9e0224449888f0d8e336c8ff8223111219e409884dd0552459c6ba808b035a06cc14b873b0e7a17642a388fb0c422b4481f93d7047a4f02154c19724b6549c00d8d5700862a1c8cc8657200647045138e6d055104c609382931a9e0224449888f0d8e336c8ff8223111219e431190c507da459c3b581b50366355c01285210ab2014c09883791a2211721f6c1972a4e474c44f42a99bee4882111c0911072088c1544293912e0a4c093888907da186c2a58cdb28f21aba301ca4928ea41722dac05316f10fb6044829309d613d426e812711120fb4447861b0c32152c35785b522ce4a4c0d681b30bb2238c3218911235e3be449e8fcc8b6b549c92d801b0c862b848cc43ed87da16d22eccca3191632a43ec8330886b52bc82e433197b230346458ca9192a4e3492a4293912e0a4a197cc8d1b42325a149c12705261b4436792db01120cbc30a861f066200843548025086a20dc30180190aa649b42904435824e222471788e9086a11cc00c43319112049c14988930c2a0cbc36886cf25b61ad40448331004a16d430185530aba140437b87b71eae190c00d829701fe03dc71f805510164f5c2ec82290eda322c6548c9528863ad46cf476d913e528c66c46f78526185409386cf0da20cbc1988025011216d430185530a021574444889325b61ad42908a3d09fe3554471880b1222176456a80531df23f3422e46a987da459c00c45d9913a322c6548c9528861d148f945b5812615f4453445d9486328a198c12701120fb48e491670ded0cbe09388890a950c6653288e8856f0f4c13b4293912e0a4a154c0911d22058a149c6af024e22242a5829302ba506a149c0890d5e0a4c86286230cce192c44481270a96224c44786ab249a15dc8ff8cdb0552009429085570bb2010c00d8153036a01cc4748213052e202c0ff8229113a328c5ec8c0d191632a464a87d916a23ad487d42a98d5e0a4c86286230c962224093854b19b6057c4f6429381121abc44786ab249a049c2bb91ff19b619fc1498623056e034c8e4895f0c8600942908552844701bc0368aab101215fc48540e581ca2fea10cd4a3253e2e02093c0891112086436386791a9e224c44786ab1002049c26e84f1256a29ec1118093012a17c42e787390e76156c47d817f03ba01cc44b805306620c64154816286334bf494c832f113e54f2093c2190d8e02246a786790c46208404482190d8e19e435586231a9e225c862855f1112224c44793c302be12c480881271a2232746518ca9192a54ec4068a9c824f40ec0934219912e0c64044888908ba137427a8219193a328c64587470f92223c854932c8433117430d8319111e022422e84f52786137444486ab0abe4ad453d821926561db48f8889d27b627cc564864f080e300222ec8930632022429188890d1e2e0c35a86d127861aa464e8ca319162f646548c0d265a101c54a8a63192a2034295870f0b6a1172354cb8306320224012890d249a1aa464d8e1b0aa5326e2e784d91d0924365c186d30632022444486b3041e326c0ae80bb0c2a190c44e8ad5159247544864c9b86321acc3d788a697070c6444486ab0d5e157c0a0888f27862e0c64e8c8b17b232a4606940d0e8e101c21d8f9315392e0e35783190f5e326a49ec3c91279251e669857300e655440a9801c8ae701bc2b9808b02c50c6644b831890db11ec9c9483d907a45d218cc89306311bde00e82b6820f0224333867f003e041a18cc0890a4622243478319193a328c63f8c8b0e8e1f244478ca9192a2034abd8a711092) (ReplayFast.packedGroup 6 0x2544ac83ed0119049e0ae82711072237c0938091012a2314a4c4127852620e447488df05ee049c9db4293812213fc0464271812a05740ba82238446227212ecc0317d610f460d422380fe192ca8b86410c86145c4ac415d88f6088c0ae847b0122025447488e3244a0be44888db302ba11ec03f88e312222f94028913b1755057623d88e311920572113c5172591088e41a88e8843f1bec566420f86ee12941bf417580fe3e6a0b1c37f06ee0ec457a810282bb20f44368cf6824f4b2c4659494820f13644534105807a3c2a07dcc15197a2f92072c4bd09864b8c21682d3031210da05dc07f188102ce7198b9a8113313c03fc089017601fc47b954080ff02ec03f882d111202cc08386d325b6349407288f902b9039644b810725b602ec03f882d0da634948378d550d6a03944448089111e0414093808b02c605d433380fb0c85058e474843b03621204774816304b905d647481b109023ba414981638cfe033c18f412780fe222404480bb01660394083882d25b61b4c692812720de3554a9380190c7e239a093c5f30afa27f2083c89700fe336c44480e5017620b477b888f246e006c35781410166506c8ff8197020e23e477288e5087611a41a692b323ca1f1ca09410780fe336c07280bb105a3bdc0cb925b283647fc00d80490c924c342818889024e549a082ce630175039604480bb00fe567407286d3020d039644b807f1d220244357814123fe02ec416876f111202240598e09012a223c78d80e509ba13d40b18cb5020a199c32088e90c8614e421d82fb05e22b7406e80bd10ea02343e392eb148208040ba941317be30141b689b724a905d66468c0f184e2fdc3a283ff124d058e357814100fe47fc05d882d0ede38247488091012a0224ace888f11122f646068ca9184a2fd421e94130f8e28aa082c08901ca13d444480bb0d5e01fc8ff882d0ede02cc7048e9101220254ace8619020e28ac46f88e900da055c0bf886705f6023421592eb044e09ac843889c81cb01fc74880910d5e4e740a091ff017620b43b78e09012a0224ace888f111204143118667145623a43e3843b15ba18c4a09906101c905761938872824f36d491040e581ca300a083cd2524f5041605d80890cfe188c0698d2528ea4cda080cce10c66291203fc8971112022405d80b3111e040427a84f100fe041430d86aa820b23e495a8a7b0be637ec4388327100d01fe044810109e213ac27a80bb111e2224082914d020e4ad441a88330d561acc10788570d6a1b4ca37854702ba4dd48c8812700fe08f41bf412780a62b42083c1050112040427884f51112223c08386b50da6049c03f876f11d210ec9ba8270824f040408386130da604148a6808909d613d4444888f11d24dd40f0812704460dca093cc0912b2058a083c101020a223c04488890d561abc53d81412656041c56a949d0876049c44e821f18fd049e7148ca8820f022408086ab14f602ec2f985cf020a223c27a8889016619fc111855a820b022408084eb0176222408292b5106a20cc35586b3030e4b6c309815f19760a9c6f441058112040427888890176223c05992fd020a1ad436992db0c3a33fc0838163052e2b5430188e8820f4bf405d888f011223a423d925b26564d640848b6702e9041697e8089020213d444480bb111e02cc35586af14f6173c0af81590be64cac9ac810515aa1884a4e41058cfe058c2ad80c100a634445ec89b317ea0ccc093410181760404082810711f20b1c41983d30da61b3c8e590e487a702ec41986af1c5a06d44a842c7968e02ea083c893020d057653b90e4820f057408392db05561b3c36986b5020a040405d888f108a0224444807f058e23a4405883321ca0f4c333920087a7151c1248ad5113a2b9c5998c9d18fe2f646068c8b19523184612953b1736510cabd839903962a344ed902705ba1bb44d042c7820a041c35a815d00fe1b3c36981011112223c044843b090209c6872932b15aa227412ecc7f17b230346548c251736510c8c390ce80ff223c444829700fd057644980890cfe041c36786d3020a040444480bb0166223c0ae903b04ba439424088e911c621742da854684bb17cc2ae822380a6151a0aec0890cfe041c36786d3020a040444480bb0166223c0ae88330a8e43942ec80530aba217447187b50362187c568415d811204140808889017602cc447815d0a8e176447481b503cb326c359415d890623a2083c1050176223c21981011112022405986ab0d5e041c86286230cce46fc0f28223106625440ae81b511c60dfc1bc885310be0f5c11e825d156e251a111c6af011202ec44480b3020a1aac08390c50c46192c0a0888f11d210ec44e8c7f1952087e612953b04e22e6a0f2c0890d5e02ec44480b3020a1aac08390c50c46192c4498141111e1172083c67f0c46087c069939d12be06d432188e311d221742c341058176224c6fe8101111202ec05983d303ca1b4c96d8cbb052e2b5408382231066041428f42239112022405d80b303ca4b6c65d810707a60a5c080888f19fe088a083c0bb111e0224083854e84472b5496d86d30d6a02cc28f85f304460c9443a8abb058e0fcc301c43b0c062b72111c8a5284a2f646458ca9136654ec5fa8c952a422eea0f2c1011112022405d80b3111e1aac3578cfd0446057c3258dad0d523b642e8807103ca))) (q (q (ReplayFast.packedGroup 6 0x129633f86871501117634488bc86eb10ac13e84bb06ea091a215c09501220c7413e8d8d097510a61e480531f72156c2ac81d50b4a0fb6216934100e50e36123809501220e321f5c82318c90f5e02281090783085411e827a871b1484010810886bb361c8fb82050fa6358c3a38e171c6a0bcc1a38419144a24d482387a8869b17343a04293a67e190a111cc0d22622f620e6c8dd03710666444802681f7223c3b9408991263e0203fc19b03320db2012c07f004e00940444039871a2e6a012c039004a48fc07d41278fda2bb443940fb8072009403f812701f607348f5923d06990736920842881f7122c03f91eb24823c64a6a4025807203ec2be81cd024e088c03f88fb004a3052111c35d024d009601c812701f623ec0e68127004a464c51e873100fe227470d8d4729ca52cc44a84fd281e17c43df41cd8afa20dc0938d1d28fe1acc6aa86d482bb007489140fb824e01fc47d8c15007203ec1f54107829e52c207dc0d900fe5354240889f07360e9c5e482511715036641c876e817734547b8403981120574111803901763aac46f40bb80fe312c05d80fb02ba00e41118107024e46ac012873100fe2f946f991df227630ac2168bab0be20f048298073064608746bb80d904ed03ee111815d007216cc0e6807f0d1e47ac1af88df251e202c62483ed0d6a536c5498a95151a2a6473e8a6312561d345658b57162a2ffc60a8c4d0526227201cc15d020e03ec47183d7007103ee08380fb00fe0d340934429824e46ac78c9220869b53543b58c1481f7088c0ae810701f63c644a888de81f701fc620807f024e122c1a694d501f652cc32981d11ba630aa1a6c83f11bd088e0ae8222858f1f543eb89348447083c03f913323d5083e23c88e282bb088c0ae812711ee041c10787af0072386c91c8d2e844701fc625807f1882049c47d807f182a049c47b807f189a083c0e681070446227c1c785b30f9601fc3478acb16ae2c545ff920315262a545468a991cfa298c495889d274e3124406829392523a6c98b8629058d088e093807f113e0e0447d88f7107e47ac99c856e841f01fc625820f039a049c47d88f700fe312462691eb08f2227c1c09211045252a445a937f1d9e1cb435a83fd1f123992107c12711ee01fc083883f19fe53520e6c20f05260d340838127039a39ec684801d0036088a0e6c34d024e238c365912d085220fc00e81cd0ffa4efc7424429824e1b2c89683ed8ba21aaa1a6c12711c61b2c949420f824e01fc4768c50820f041c1a6807f041e313a1a6c47f11c5083e083807f23d611c447141638bce0c3c4d48a08820f024409388f711f623b40b18107193a32a46518c250f9605740a0820f181a480c7f88a9517ea298c23f876f05fa3254954852b0abe229a107c163024e23b40838ca911ee328c64e87cb08f60d344748c9515262a54405874d1cfa298c3d5855f0d5621bca9b415d824e1abc0f29534820f058c048820f08fe1dbc17e92a907da0574083918e87db083c3b782fd05ef3794908429380fe3142107c163024e23b447d88f7041e4f3414983ed05ed0a4e6058c2317e60cec1c78293137238e465e80dd0c96190a149cc0b275a358c4e5829287db1f2c1f6874d0852294cac28e9a8853358c792953329b50fb669c8a410c9605040f286408527302c611829317e5083e03f8c4b024e23dc47d820f184633145f9420f824e23ec476809102c611ec9bf820f0a024f342148e9b07da294a214c12711f62a245f7420f824e1924658864082c701fc09388fb0852083c0b1893300fe351a0b1c76f05fa11fc048809502c5083e09384290ede0bf417c847f11da23ec47b809126fe0fec107919700fe314403f8c4b189230546268bc9288a2eaa214c07f07d6313a1f6cd6306990fae093807f11f647aa1a6cecf0e5a1ad41fe883c8617073c80a412780fe009c09342978a6a2ffa111c0191d0a229c00c85730b05049e03f8127189d05d60af8e84824f05d48c7812702ea01fc28c9518830f48b45f2412782ea049c01c81870446459c0128297090203fc47183731ab21924321834d06160fac29d837906fe0ed425b8243037207e40a987ef0eed0d3603f8898852f088c0c3812702ea00e403f82971b620c2e8b3807f01ee0f6c3248ea51c62147214bc223030e049c0ba803900fe0a5c239834d061636c21f5c07f0d1a34ba185d16700fe03dc1ed86491d4a147456c91f526210a5e1118175024e00e40c38373036e190c3258296844705d40938039030e0c2c1118a3d036e192428e83db0c86192c24084731149088e0ba81270072088c07f8e1b0c85088e0ba8735024e00e411193c107b703dc7b94223830e05d447181270072231c752418782ea061c11143d7836e06d40f286488073006401c430b9a1a1fd414c842923f233941eb8f7b0c7d061e0ba8127030e0c2c01c43d788fa4f1400e863e87a7053c0f583e686e723a48b888e284e3205c138434d91f246d218fcf2303f2091a18ccbf307122f5a185c3eb02be008c74242f7984233145f842c794f20cfc19e9017067e0cf448b8011130a2804712828707b640b411b42a786161f344254271846a2d42128c0f504a1049e03f802700fe049c62742278042089a093c07f04e220e43b781271c1247aa149c33b05250a5e03f80fa824f09c441c812706310a4e200907882bb) (ReplayFast.packedGroup 6 0x4d60ed89ed1446006423680f5097e0df451386830cfa2c5c09a818d01b6007c1214a2783b6471c97f4a2383b617d43a1867d175527f6217928693db0c849a549d983b61a0c3a149d39202233a4dbd23f24823c6400c498b97963f8437c802517b92566195887492a320bc4188018902b445445c45e9902a17a44244947922e138c676493b867639ca499c7bd0ba21f0a2d1c7bd0f8a168c2c049279d1e373a486c3b51b31242e23a916e91fb009c7e44487987230f4619824b18690fe61fc83f3036a121a24ec49d16f1239e40990aa919711f423d801891931bcc75148c7951e0bba462c2a107f122fe414845511ad22b635c91151e05229e4849030914b1d3c81a486d88e611c400c46998f9614ac34c88c090bf13ac2a94857a09231845cd86551875214e0d7873a909b24ec627483daae6313a410c6f31889202661886f3187d1fd6233801884d332ac630857318e1023e13484c4811b203c651408b8116023c04680188fe3412444e415382a61ac23f7d2e308ce13023e6c1db0d0624f23dfc9011a9612fa3dbcca9079e32aa2a5c4bf098624fca5e42b78a960ada196c2c106591dce600833b17cd1dc61d890288edf1ce46ab86db01fe462a3b6c8f711c9188634180530b4905de77e8d030c4100ce102800b00660d3c0bb8d9a8ecf30a40128c188e6b278454647318d7221f46b18a1b11721e9434f471591aa0bac46c46fb879235ba37bc5e50d7214da376c6071ab91b9e3b588f3247a1b5691f80188d9b1c0c76a46a9920e22ca346cb3f16862dcc7888b528ca3120400c41ad9d02282c3a281ac8c7f494c626404391ea48f491f91cb008518ce3ec8f028c633e8c623441b86a60d3c0bb82bf083518861c9822f1f8d170e6d788270b861e0a30dc87f066e0ce448d9033128220a43bf4619840a411c5124613838a0b72301d07712e61c822d2c5fd0f2a156a00cc0432a4e006444e458786521e547a64585866a35a22b9c92f0e0640722b7c537148e29b2024c7931a990076340801c80330064021c88929a900763c890ca803717dc5924019aa4e227c325801b003a0064021925b07020124910839b074e065c8e0813b01aa2a12024c64b0036007400c804924b615bc51386450c96007400d80190086496c9868ae10cae37dc8e0456f8702192c00d801d00320124021925b0752470409e864503b62b822acc5fd0aa910763888c63173a194420e45578db2274a2a7cb790126077639c8741031607722a3c5d30ab514ee2b3881f0f5514d648386811eb514265af802516f5140e37c86ef17f200945f444e9a3de370225bd04121c112ae03686e8894b0a1c1f1441d973a309c20e8bf68913315c63186b918a9107665693891b9e2a847408dcb1d7a1fc21f6cc53004a0f5e7a78c40871b3e545fb437595f631521adc401117d0c7e11f808685f744c4a558ac085df41f492183f4843b082c3ec9040842b14142848cce821f0ccc5228a4f19be26544da8b5d04ae043c1a942078822081a079c4e9003a145425b40d18792014c18f827c808b129402283c900a604ec6fb80d1127a035406681cf042a03cc10e82ef1f3a2de42ac93330b4a397c03942ef808a014c1e4813b019a24f40e7821501e6087406a8df71f3a011449e8053079204ec0668215039e03cc024801d22560bba10ec6470a2e3d5a10ac0451bbe0d04932804500a60f2409d80d51bee3e6a097c68918a103ce10a83dd0035011644883ed043a0dd407b80f306b61e5c03484a501a2059407c83c900a60e341eb831d05f609d4097821500e6011427485750ee10f5e92d84890a3210741fc8299054201cc02284e911f90e36238838c843b0fb4252835b06ea1e3c07b80f30f2a0f24029880107ae1294068837501f2225c1ad879700d21e3c02980230a2e12ac2aa84e9085a01cc10e812f1d92091a068c3c901a213fe0ea8fb889574f4c26d859d0b9216121f6c37501ee03cc25283c900a612ac1eb85170aaa4d1c1f644b9994632544948c9c87db12941e484b91f7207541f644b98792034409284fe87af0f5c02244ab86ea03dc07984a50792014c255812503aa48e492d83ed09d2011410a83dc89570dd407b84a50792014c7dc80d109fe13a42a283d7842a0f741c6d23924b50dd61e4837501ea0e34068812509560f5c2f885f724b611ac27f43d7894a0d6c44b889109561e543c783d68957225c7ce835a885314542aa438d912e0d6c3cb84a507920e347dc4375912e0d6c3cb84a50792014c1ba8b69071b076c7cd4069804a01a21bac35b0f2e1e3c3ca84a50792014c0db81cf1f72034427f807106ea14fc1c68f9b0dbe0f5e94e8b08871b1cec7cd4375836e13fc3cb83750a8a13a42aa85f71f350dd60db84ff0f2e1e3c0118f9b0bee155401b873a86b712940298375012603dc0e7889519ce0d6c011923486b712941e48375039e3ee407a805305df0d6c1774375894a0f2402983751f7210a444a81d5071a496c28c85150ba6172c1eb855d003e03c444882ef048e087413e8073065212e425584f111ca2c221c6c4a508520f24029831d1e4609f410a823f071a03ccaba4375894a0f2402980d5019a034409285030a8a0dd42ac85150a2e496c084851f863a1d9a281c023042a22546f1801b07ae146491943758a8a13a4216807306460dd227fc42d058a01ca25bc5ed0aad)) (q (ReplayFast.packedGroup 6 0x22d41c68cee99e319ac3204cdd819e04ea587c51709d617621c6ccfb19e222d45878977113e227432e8ea119ba225c66f838920760e3267dcb0f1bd625da5dec90906523482587c8b519f62c3c48487c70652348467e8bbc9a4317f49464cfd99fa337432f889c9a3f1afc7d74cfd961e242445a81db1d4219f468a935500e20c9c2fa8cfd0df635dc671842d071a347c44f46958d2a4af268fc38919bd345695e88a89a2317d468646358b9e1aaa1b4c64d0c0e1ae41b486349a1b23e47904d0390e627a44214cfd916a33ee3d8889e92ef31dc3e78c7a8f631ec44bb88971d4133de34191c699e331743e78c5892ef1ec44bb8cdf073e33be4d98ce791123a825decc370f9e30ca3d8cbbd0f622f6c1cf904f1365338e235846d0031337e9af8bd099bb2e5c3e78b9299a7334c0d9801e99a7531c0d98164998323ec7094c9b81623faa602cdaf104e45aa5d2c2050ec52d564138d40871f2ffc6048c0d071e2ff444b8bc31be6227c44e8c0113aa0e243258c9a895b1c245aa438f99822edc6048c0d071e39b45fd438f980a30241a088b52a4622646038c0d071e12b42fe8909113e19e41a08c09181a0e044ea839f03b627645d2861f1f7112b6a9190f2871f30146048c0d095a2f0c1c78bdf1cda46ac5fd4cc58e8a361c6b18a251af20d1c45d4cc1895a2f0a65dc1db12121bea256c89717fd0e3e1c78c09095930166048c0d180a227c1c7cc09181a0e3c65d8bfa997b21b44714cbb86be30246068389072a51345e18045170906960d288d88d530ee43544cb58e1635ca658c0dd0c79329636a94e694271ae45094c9f9d7e420a509c6ef1426420a32ac6550a16181c4fb8a150c7234c4071954a993740e45ef4c9783b60edc26145c78b8e0b7c78a4c8188de0ed425e47ff865217f43ca887b0fd21fdc3ff87fd1c0a229a607c44d1e6530166028c0b981a30264448bfe980b2ffc5ef8c05170a300c44e864f20763002602cbff112e2f0c0778c0291db23b44db4bb7981e223c5ff4947a1161d843af8205128d2ece0d181a928152ea687d84a5a226550a227c33b1236245c4a0844f09492b363a289fe80d722d40354a9d80562b321c8c7a31539043e1c8810e8bd31d142f446cd8e9a1b325d3c7451dc52e8644d80568a77066403441618e9a14ea0aac0252279022e0aa808a82b7056c04540fd81fa022a065c0cb0115033e067808a819b033404540db82c2022a054c0a90115008601080da82cb00840b2401f803e0592081c01f0205042600f81089707014c6604b7f831205fc4624b6782a253c236ad24109021b525a3c8f329ce11f423d86d495f731446218bff171630546b08c4495db131457684be95eb47f464b415782ae022a55fc1db0d061cea196c66d1bbd02f62319139014a108c8d284bd097e0cb41608d991d4e02f404582a5157e557c8ff42cd8b5e12fc25e818b059a01ca2e1c6250e221bbc2e1938495db0bc49824ae989be37ac6514ae199924992464c50b0c0e3fa22e1c02518dd011e303804686271ae44644253845e263c4dc8a53153e094c0d3822d0b860c4a56cc22f070a4412568c14919dd2a264d282dc87170e2c5444ab787160ccc55b4acd8d421a7c0b584cb19c52aee1bc813d02763b9c06981e0956f082c5424a8f8666082c7294a8988220ccc7594a879b560d3a542c9dd08223eda540c9e313d6265c78a891500ce348437a860f219929de06a912094d731e48448c8294cb42dc53d85c900a6388a524ccb3044a01c46de441d883a3202281cbeb0a062f9a523c47d0031290e5e28333174e44bc610421d872e335c208821d15252906229906493cf279c6134a3d83624b32515c7cb0ded289e41b8839003127fe285910f1c3127b611492ee90431b746a545c59042310a2dfc0930122210a05fc0bf011506160c283f48ae7304419a8bdc8a9313f42a941ad9e3626bc0d6854887ef16fc145899f13fe020c384824c826b076c48484c481e311c4261402980522e841d08b7f07120e6c7e88fcb070227b45d780f1174a26b423785c51762193c09a8ed1177904d630386ef0d7240647628a93151a372c4f0919d1b6e1a82078c9ed175e00a45d88ba107422dfc7e88fcb0702118c8148bad0c9e1bbc30380f122722ef435c8135142a3ff48ce41359ac6286c45e86a107fa05041fb40f187023f2c5d083a116fe3f4423180f100522ec48148bad0c9e27b45d78bb5145604d415081fd0ae504d67e88fcb08c627b409a802917420e845bf8381144e5402515c2f5053e15ce1be9211176e03745df881d0ae5289e5da8bb1175e40a45d6864f04860df490880dd01ea2efc6f98019175217cc28a8573101620742ea857b176d03c600f80f114560df24f6c029176200947e58fd1174226b45d28463205525de5db87cf176504d601483811f963f445d083a116fe2e844f6902912ee2ec2014cba11fa20e047e583a1026a24045de8909177223ec5df8029174a27b45bf81db144e0ff420f84211df24bdc1bb80f1045228f40b28a41176e1cb45498e7d12522ed2520d43f19b60ddc00c9225248d28f61fd81fd14570bd41214a2789764eac97c8376826b2dfc0ed8ba1026a27b426184bf05964be41bb89ed88de118c5df8029174904d65bf81db13da04d45d5867d257a0c9c261846d003217d43a04a2390664bf24fec9fd0dbd) (ReplayFast.packedGroup 6 0x31ba12ac88904a917fe1c38e8284ab009c12a4539971614e41ce8baa8a73544c69542cb825e3b1212ac11f189214e419a824b0e8a289460a8c431ac63134762890507ae272c6c48407116a0cd41a083d9025e1a5c33483e5002a10eca8a8bab0596095478345399396358c19a844319924ebc08f88891892009c3a28c0f188514266b18cc91396110c9d7816f19aa166c19a8009144a1c4434b86c4886b084411c87d9165e395c62f409b96ae026c4448b72860b266ca58409b813639b45a7409b80be016c03b807900ba01d418285a11ac60cd45ab90fb0fb22dbc20388bd0d6a0e343e38d891eda2d0c4e5853916c61ae45af850919b6026c00c8951276e1ef414082f507c6382c2298b488137226c0348cdb16c60ca420383410d5615dc21a8b5b0c9e026c40587bd10ea00d42ff8dbf1e462cfa21ac3d9086a1abc036814112be3ce431a8b488137026c04f86f90c9e364c72645398d6a226c5ab8af300f201dc03a805f155a016c02e89cb07b21c445de890916a62fb45bd8c33101625440e9903d0e8a289461b8b5f0d8a47fc29c8a2d1a9e2d6ca2a81e7133930de376869716b63ce43329201169130ce03c807700ea017c02d805d139647943de806905022d7c81e83e70e8a303e34b8a2497db1dac4a888de8b331f1c87d42398eb608e22cbc5990b2e2302101c28904052ed6038806d0dd52e8e21d8cfa968f500c8484b039b222efc1cf8caa95fb2fe41c98bbe8e971774378871e880b1014a58465d9956320c44e865d0b76314c5cf889720764f2a19ec74b067a29e20a9c191031a054c2bf80be95cb1b1c8a34ab5859e063403946e382ae417231ac3b506f2338c31a8648845b08b4414844b0dc513ce2fb84f30ab9290e7d58c40915f18cc4578a928cab142c4d88d891a02337c32a455183a61fba165c4a7079a076c26184bf26ae0b2c0398191031a1d0c8a88551162d1f0e3de87c30ba2160227ec7d91ace3d1a099c3f308ee11d400c401d8d02240c2fe873914861a043c88903116613f42fe888728da1354099801c94871e4448185fd0d0222cc27e9109026704cc3a044fd8bfa240c3c8868100aa00742ae84d519de221c44484fc8bc317846ad4a3d981e34dc903410d821a4c8a50ec44d037e4c8a49dcc190d72309a31fc831111218fa418c889189114e633286c70e7620c46a786c70cca43446ab95671aca257c29c88f381a6188a418cd4f0d8e199490086412ace4e7429c86228cd319a433780130d11205e41887bc8fbb203c8f04767882e435480f46e7a076317a346cce300320b1411f8e0c8cf7431417745df9092214415a82df123111ee37786f90ecd104e3ec8d4886eb03240058ea88523239c73f8d9c851b1ae48a041df8d7e24d2035c88700d506b632082912599057640b8eae80d7222c468922f11120fb4828926500d6104c08f837511e6238c17f815d035a006441b834d0b9a404467381bb0e721ad462681dd182a44cc6fc8c091e36101c8a741dd8876335c5498a9922be39dc495833506664c8c604834508f235e45f741ad812628f20aec41305fe0dd447988331bae0a3400c901119ce06c4240847d0e7a3c6ca6f86b5229d01ae209806b11e60dd47ad802511122214471876b1c0e0bfc00c85f1069a1ce494e81d900aa1bac2d5855480d7148c91784131016047c1ba88f311a2226ca7382ff1112222c93283ed02ba2d1c23c847d20a2006467385f110661ce40ee86b502163c4426f81ad00d6307c5218be080d7339c8088cd7231201ac0ef8a95176a2e8c3468ab515fa08142ef41ad982e46245d6415d835a4994604833511a248bc44483ed1116104ca7382ff023e0dd447990512022339ca6f8a79151a230435a8c150e7a1ce466b81b10be217f40ae41ada4ca3024468922f11120fb4445841329ce0bfc08f837511e63294416848320a206c4a6f873d0d6a06b4788921d245e3a0471d41ada9be11ec0d687d91e0118e617f94488b0b181c8f445438fb2480a23dcc2317721614649441391e6237a146c47108e60064479928e82e30e0c209893b144a282c53c82350466276c4e68a93135638841f18cd506a205c414687dd25350dd6337867b1882539c23d847f090200644798ca506ea19bc33d868111a20fb4443928f0a86294c581454398122b9472a447b910e19bc1ba8c0911a219ec1f686810d0a11ec6198c8517da2e4c285833b1e62285450e8e551382150c3738c1c88f719ec624866f0cf623441f6837518121d145f2833b144a23cc33d868114a6485c615437586ea19ec7f64375a9ce11f423d801911e6237c4198b4708f22344337867b07da1a04342864b004a3a346978a5314b2283c6208d631a62312452f8c370f9614ac6158d310a1618e41ba86931d9d34c69c08c5e9a5f1a0433794e708fa11ec00c88f311be20cc5a3867b160530de61b8b9722862fc2252c4a51d8934865498aa11f4e2092523ca4711c529de54f8eac8a9f1e442fe868110f622cc940854e8f6b1ed46ab40e38c0e1c14071863687b712841818876878b4cac1ed801887830f1453b40cd80a60f042fe8683140e157426a80cd19fb556c09d485f8a2e217a673c8b519ce26cc1c6cea1071a227a66fc78105d21df24ebc44d13ad1ed63da8640871b22d467389b3071a513c1cd889719bd33ee8f688bc99df17ec2d58738871b)))) (q (q (ReplayFast.packedGroup 6 0x46e12a8c4f11260442058c1111b120cd420383551ac622f40bc90fb1e0e095404d89cb016209641598f8d07ce068434b814f12ca253408d4259816205e42cd802b1242253c08dc0c90742198a088cd89066a101c1aa8d63117a05e487d859b0f8e08e40158f07035e095404d89cb19ce1e8c12c80b10c3203241d08387023604445998cab1916313c5fa8367127232544cf866907ca43b4a5890070502003c0f788270d321a3c7e182690cca48044a887bc8d33209c498887d0f5225d4905850f154239f43c246698d6a050434b86af18e118666b18407117a43ec2cd81af0136272c19a8949129e2584490836705663e3464783e708ae1a5c0a742599b120cd420383551ac622f40bc90fb0b3600ac78382550136289412c83a101862ccc64591252985096619a8a251ac643ec67387a31b12101c1aa88bd02f2166c01581230136272c12c8b2314d20acc1f38c85015a1d443a7900084b3358c20388bd02f243ec2cd802b0136272c19a83670cd108e66c48335080e0d540158f070246095404d89cb1ac6328c87d88bd0742166c0bc823919ce1b143d1866884730964091c2550136272c6c48d63080e0cd487d88bd0e5a43642cd87d90c321a6435f81231e0e0d5401589211272253c4cf83750742428a091c6991396358c20381af108a1cb486c88bd21f6166c04d86bf005a24e44cf87550d2e260430c87d9066a289411c808102451a666b18407035e22f487d859b21b2026c6c483410ed61a64016876704920e7c4d68f3b0edb1c443d447678ed61a646b190fb0fb2101c45e90d90e5a272c3b3476b9ac6095487d87d92146186612a8c4f0c32358c0d7884521f61f6486c84070e5a22f44e5869918a602043b3c76702de43b43aa81eb22da266a3b3c02d1ac643ec3ec8407117a166c86c872d0136272c19a892112720b2c4b38981133e28941088755016e07aca5d46999ac6101c45e90fb0b364364396809b1396362419a8f0706aa0e8401581790cd3248449c894f133e0dd230ccd63080e09540d78845117a43ec2cd90d90e5a026c4e58d89066a1afc6278c5315962c544908939126a253c4cf80810a963c1c1aa83a106e9152e6b18407117a1afc87d859b0136272c19a86690d31104e1849542835f358c0d7854b0c32104c44f4755880e0cd41f290ed05c60c22209d0fb0736308c2098c148d330b2c51246199ac606bc12a8c4f21f6328c3ec90a28a9706bc30c802504aa297c4e58d63080e0cd42a58c71194632543a98c9d0d3225b4708475391f648f43aa454b8c321d4c2a5875591f648fc3b580188a97101c6b181af0a961d523a9c4071ac606bc2a587530eab4f6c4498c4a8ea7186447d923c8a97186447d81af1ac6101c45a834107b21cb43a98381073e0e241d08bb917e62e6423781db192e152c25f90c706464bc421b801911ca06442e6873e8ea700940d784071ac61cb46378b2f15c6362469582c78136358c20390fb117a1afc3aa82c6835f1864012809b1b12358c203833521f622f43e381af155a1e8c67387530ece34ec6958f3b058e1db458a875518851db60d7875715591d9e47b834107020e7c01483290f1634444398835003211cc8d647579ac643ec3d187568eab166c04d89cb080e0cd43aa866914491d4e6b190fb035e2ab43d18ce704aa198a0d7cd6304aa06bc62790fb0ea61d5e4498ce68ea7086c30c41af8eae06bc6b18407117a43ec2cd88450136272c6c483350736387c5128d3b06a23cec3b391c303da24d4534878d0ea61e9c1f380ad164e246a3abc1af1ac6101c45e90fb0b361f1c30c88f7004a026c4e5833515862c3460c8a250eae1d5461087bd05022a0c1f147558eaa1f5c49d4757905a1d5c61041af9ac6101c45e86b50c3223dc01289cb066a2cac60a8c190c0e1a5c60b83e50cca355c21d87390e7a1db42fa81af16d52cae6b18407117a43ec2cd86190e22095404d89cb1b120cd45958c4f0736387c69d8f3b057a1ea449a8b150cd12cae30c88f716561ed633287b496571864388802504aa2cac6b18407117a43ec2cd809b1396362419a839b1c3e34ec79d82bd0f5224d43038b190cd12cae638860718c12b7e25e935701c92b463a28c588fab2ccc5738cce889f297c4e58b3315ce31c45fa8c95206e05240a58ff9089e1f540b047df8fbe31c2556c619004a095404d89cb1b12358c2038335155a2d7c6738c6d16562b7c6438ad1118234ac35e86bf041a24d43348e5496bf186457fc8f717d92b4647b8c9d15a20e840ed8b9695e720b43de4ad1868232741cf8389074200a45f88b9708de1bea556c61911ee224c5f68c4a945b1e2c8f2428784aa2b9c599809b1396550c9d78287028e2b423efcc610fbe325249dc9cb206e1e9c51646698d2e411c0f590ec8c33358c01288b5080e22f4097861911262bfa30cc02504aa358c20388b50cd218646388c67117a2ab447c8e6d12752ab601286690eb2358c87d8ce7105a1f1c4e588e108763f5caa14a2d9ff20f9a30cc0250cd21d6412a809b1ac6101c87d88bd06ce350c673859b1f861afc58f8ad3105a24d430c8a2d183518666c48407066a0e6c30c8e1e945b3b944afcf6717d518668e186188cd3358c20390fb0fb219a23efc6070f191b161b387df19110b2e15e931304710956444825518a606646b188b500d60b2a334cc7d1a86) (q (ReplayFast.packedGroup 6 0x358c12a800521f6101c45e859b00560af401681230136272c19a8c250886550c9d781eb02de24e44908a67145e01ec5128697000e0924284407b857a1d6c3d387e4800b09540918005166602a4015802d0136272c6b1840721f622f415e859b00f60204aa181eb01de0924105810794d200ac0168d6321f6101c45e859b057a026c0d78341058e1db44d640ef9ac643ec20388bd0b3600ac15e802d013624d412a8b33066a0b2c2a5800714490206015802d1ac643ec20388bd0b360af404d80a9000a01ec49089c7129e0954085848b1b120cd4229805705960eac1a88533144901ee12a81231946272c6c48407116a0cd41a083d902ce1b0c0b78f3b18fe0f941c0890903b610ec57b40058152122c015820104aa272c6c48d63080e0cd41a088bd0102001436186bf02de3cec08d83e5070200a421d832905660964633806920523c8c62b8df3186100166b190fb080e22f42cd802b057a00b404d89cb066a248449a893912ce25fc4cf80ef001209241658a25000a077c003800b03d60f8c1f38457029d001e0158d6321f60af420388bd0b36026c0168939133e24d44bf892112ce272c19a82111c6a52c405b814f00fa06842094005800a01ec0038b1f0422350c71a810681df1c4408d8618810302a40918b2f0102077c0778123165e0d046b190fb080e22f42cd802b057a00b404d89cb1b120cd462687a902f205bc55790ed0dce07ac1108111857a00b44e58d631c6a1d6ca588a25133e182c304891e81df048c0408b2f03be31bc1ec81af06824a2c6b190fb080e22f42cd86b500560af4054810b005a026c4e58d89066a3ec44908935127224c4165894f12fe267c51280ef040a38d421a8375155e03e431a40ef92fe0af4108800b001e2ba44b540a9824609540548ca3165e2e6404081df050d02a66b18407022209e40048249015203bc6a18b1f03bd03be5c780ef18cd02a613c868f0152224c1438b8a8153358c87d8ce70f461a3c13c8407117a166c01582bd005a026c4e58d89066a02a4a5183511e76248449c894f133e0a1c1ba40a99ac6095408890fb080e22f435a8ce723fe09e400480690d1e0ca42cd802b057a00b4100809b066a0ed413b823d01520a1c57c8b9117263ec4102875b126a246c5128609171a03f431a42879ac643ec20388bd0b3600ac15e802d0136362419a83a11ef203bc3d442799ac6095408890fb080e22f42cd802b057a1f1c0168201035e026c4e5833517363f0c63f868f00d23ec46278939133e09e45dd82cb065228941438bf5076a09fc02790af1916081471a866929610a1e015802d1ac643ec20388bd0b360af404d892112ce09544e5834107b23ce405b814f1dea2ecc2ff4279868209244d641118056095434c844f04aa1a645cd84f7050e22d41a083d9177604445fa838704f1044648483b5022109e634c8255173636242038335189e33a47bc8b3309ee0a1c388802b005a026c4e58d6317ea3ce4229954303d60abc13c88c10e2e24d43d4897f12361a5c108874914491c5e6b18407066a026c12a802b050e13dc34c8d8917363de46748c4f13962fd479c84532a8607ac15782791182050435e8d4f18e109e65dd83291666242410087c723ca2ef40278279244a065438b87e121451c5e0168921126a0b2c4b3891b144a18340a7469989ee0a1c3888d891ac6101c45a83d9117a046c34c86c59e76186234cc90906820e04a5181110051186619a809b005600b46b18407117a43ec2cd82cb144a0af449c899f0e22272c3d481df0d2e001c58a87572961046e0158d6321f60af420388bd0b3600b4091809b139636247b68ba1073e4ebc79d8a690236186227bc4f70d31077e0158d6321f60af420388bd0b3600b404d854b03bd1a66015802d04aa026c4e58d631b0e101c19a8b3300d231c434c8bbb0f161e546458c3b192a083410288a50e8a28948e690471ff2266c49a94b10d7e38f234cc2550056113e627820b21450a1e48485f5089e13dc12a8b330b66024c015802d0246026c6b1840721f622f43e3859b057a01a463886bf200e0a1c64e8a6912a2082c43b8329177513de015802d0246095404d8d63080e43ec45e859b057a01a451f8af9171e0b1c35f8a69126a082c2a5444f8bea242401582011ac6101c22790fb117a1f1c35a8871105e339c39c84f70c9636fc5c5444f84aa313c12a8b9b0bea242401582010136272c6c48d63080e0cd434c8bf51e72114c1c381412a8607ac15784f719162aa45dd83291bfe21ec43c87c7105e230464e86b50d5a113a34cc2010d8a2eec1058c8b09ef17d4484869913d21ddc19384f7257a229c03946c58bea242419483b504fe21e4027882f265655043ef8c9c8d331fec3fc92bd114d08e60ed80b10269046e34b87a882230ca467184c315be074c5de8019009e2102058c5f513d221e479f88548057362419a840706aa00ac78381230136272c6b190fb117a166c0bc81110eb202c411c892114d2253c08d83a1144a1e9c38b83e68c33358c87d825513960cd451280570f4e550a159c341073e00a41c486988473362419a840706aa272c6b190fb05660f9c0568f8d034210ec08888bd02f208e478388b50682046c1cf8e1f07120e8401480c9129225840a7868f1a86186434ccbeb17c232eca51461991262e2c60a812f04d30ca412cc909192d) (ReplayFast.packedGroup 6 0x2a0242ac05b007a251a2e3c05b007a171a129c03d04a520ae01e805b1b89209601e805b15391fee02d803d156d1f9602d803d15090fde01e805b07ed00ce02d8032842b00f402d82148c37016c01e861a840f00f402d820686bb016c01e835c8837016c20d47df80b63fd2082c05b02091ea601e899c8f4f00f4935477b80b624623b6c03d00b64ac23b5c05b007a218a3b3c03d00b61dea3adc03d00b62572090c05b007a04823abc05b007a552a3aac03d00b63fe23a7c05b007a27723a4c03d00b64bca397c05b007a4b62396c03d00b620aa38bc03d00b63f6a387c03d208d1b9e02d803d223905ce01e81728dab00f402d8b0a8d8b016c883445f807a016c22f469980b600f48214697807a016c6bd466980b600f4803463580b61ea208ac03d00b6045230cc03d12e5180e01e891e802300f400845ff807a24722efc03d122d16be02d803d1451168601e805b2049166e01e891a8b2700f448a458f807a016c6654563807a016c4a0455380b600f478a454b807a016c4914509807a016c49b4083807a016c04144f780b62482267c05b1271019e02d806688f7016c49a444f80b633b221ac05b126110a601e89128827016c01e88248817016c66843f9983611ec60b43e79cfe3b721f1c73300390f7e6458ca9193a26cc72491f687a720b436a88e4879741a460643938f2a154a1bacbe517fe171459a42cb839e03dc09c425b91f24a3c12d42c78b26179a15fc03d0e2a3cdc30142af913e0abc1c9933c857b24bc1b191a0855f225c0228baa850f076c67b425b9c12006201ec03d164d01061db846f205100fe1dd89bc807b00f41438b00807b4274599803d1632227c44e83a10712192c57c9039160900f61578b1d0c0e00fc01e804104b62ccc15e863d143234046cf8d8e82db016c35c8f03117a1a7c35082bf0b1e05b453442bd8e061bbc6c8806b163d096e1578b1d0c0e0af401e8041162a2274329864f16222c7c1638a5314b2283c31e87031676224c591874504b6223c59b8d63113e22ec5128343112e2c0212dc25b0f8e2c8c3ec838d165e20b42fe88f710e10b1e01f80411b3e0b1a157c19916660abc6f58b1e855f0abc0cc8b331be62c4433c8b14855f158c58a82af165e06645998df3162217f444f889d0cae2be49aa8897161a0e6c58042af804a2cec12582af16450b1e4498b22857b0f7c312803f007a010444d8069163a181c1438b01113a192c329864f0cae2c4458a8b1f15f20abc5918d9f14b2283c31e870316760af42fe879526aa40fa15ec89b0f3639b458681db11f60f2404f82b59a2a0c8c66042af91262c52143c897162909e640e8e27099e0472134c98b179d0966150829902b605442ba807284430244049813307f106be44290f0835b1e548f2404996ca01220bcc64d1425016e02d8f6116e5053e17e80d0824717d439c411b8db22642079c8fb035902a647b91611e3a20cc523408b8652022a04fc0530792076c3e68b69036e3454191830a813b202c2c3408b8792489a03cc08b00e501de0ed83b50d061e3c3e680531f7239d407a84f300e606340c7842b003217c455f405b913e016c5b1838102f22d0c08d8b4507420e2459f8b49113a192c327865916b62d4c5ab80f9137a32fc029851719b901d635a85af1da63ada02fc7cb0e1d01763c58d8480b7227402d8b4f0736053a02dc05b16b601745a9865f167e2d5c81d8b490712225c5a2405d82f22d0c02e8b4907120e545a28045167d017602d8b5b02f22d0c02e8b3f00a643f202ec3a1029d016e325838102f22d0c32b8653167e2d5c5a9804500a6076c3e68b45027e0e240698b4901ea088412c805b257a1a342f8842880b705e45a180530f9a076c09f80f5008a2d1404e807900ee01d402f805b013e01740548b6f035e224c2d0888f16ee1f644288a7102462d3423183f51c6e529c16280f3107509662a2823d04aa155c039425586463e62110c4f109d601cc2a281df864608f47cc41af83b602a45b781791686014c09f80d3008a2d140d78179168601e403b807500be016c02e8d4b25c601cc55a8b77169a0c8c706812304fe33041148a530f1e2dec81e8d9d0b4106be0ed855682f33d845b981791ec241ea0bcc39f029f2d1408dc89716ad044649f8cd2820f206c187409b83a61cbc4a893b081030c8c039407b856a177c18789a113f63c542b681450dea1a8a024c3cb120a0ca43c98049111609fc0fc8a488057172426b400784aa06bc0028cab000e3624203833516060d440158bbf209a3db459d802d0246026c6b190fb117a166c0bc8106800f092403d861900f609240d78005005600b404d89cb1ac6101c19a8c831a8643ec45e82bd0b3624841658967144a0204003800b03d62b12077c4dd0c4502a633c91c680f706bc0918005194e095465589cb1b12358c2038335068222f4205816f1e76320c1f283a1297e500c21d8269173d0016054807b1ac6101c00288bd1b120d049148fd10012046c36240a980f6358c2038255000a22f487d802b1396362419a83d9049202a40b78f3b07ca43b41c083a120c20e6c21d81eb170e30545869029182e0444449947a8153358c00290fb080e22f42cd802b057a00b404d89cb066a24841658967144a020422b8443161a077c003800b07a502066b18407117a00ac4e59543275e07ac34b800680f7))) (q (q (ReplayFast.packedGroup 6 0x1fb416180cf04264c6ca308f2302ea10ca161c06d00a6077c4af429191260a44355858314f613642ec429180a6488c53286aa8143226c05042678b763f2449342639bca1ad444d8ad5196e014c07d8ac901aa193c657864b04ce098c96d86e100e6319c9cc84f10b4e181c2ae878f0f2a31dc63e8c790e8a227c3ec88b922be2a4c1a284fa84c70f043258cb7113632bc56a826701f62b2406a864f06460b0c63c849d0f1e01a463b826312be10bc06a864f18ce181c3a28c7d0646226c56a8cb700a603ec564854b0b763f244098291030208a4601827508c63e422a5c8ef19011276029849d012a078406842c381aa193c1e08cb711362b543ca8e7518ee014c2a582d10586080404581f90452122c3258caf04ce03ec5648c790e8a223c9cc82630b3e1374275861d0ec6077c09d8a4517d6495c15980dd2a0d167e63c8c7700a6176491185010a42367c5298d871a4e33944bb454b8f2a0c9413f451f911e4e621e0c89b01f62b2406a864f059339b460d426781a6062c7dc40fb913629f206ac89b195e035407d8f6717cd035644d8caf01f603548018bac8227224c65740fb912e2b2206accb711362b54657864b0776014c089854b196e0b243c78795078203ec44d8ad500a60eec657864b01aa04ec8908623111e0fac374846f063e169c7538019164a1454aad40d5996e0b243c78c5918ae1e5462f891b18b603ec62a8249113632bc567852315aa0354564851f0916223c63184890fb218cc457889f14da2a4c54a820d040a0d145058ee101721c3c306860f134a164c18789e304cd16361028eff0ad700444f54551901a14ac7b890551096218c77f454b996e0f0444d8ad500a60eec657864b09e213ac03981df01aa033c564823d04aa147e7368c1683bf0eec09d912103be556a164c3c1113632bc56a8cb70c960b241d243c181f6226c56a8cb700a60eec657864b01a6144409d81bb112e062c0ea8ac90c46305c1cd84eb111e556c63184891d4e10445d143a580a60eec0f08019047e09f418e82f129a24482164c89b15aa32dc02983bb195e192c089c0f5027a04ec0e780d5182e39b456440fb91362b5465b8053077632bc32583a500d2044c0f080fb0032081e07a8b8283c3014c1dd81e100e6488c2758207047a556c66e420784f60b2413e41e189e217b42ae4113847e09f4178837681f7226c65b80690c9632bc56a83a500a60eec07d80190a3e078207dc64b196e226c56a83bb00a600946328caf074a2b3c07d80f5039e300409d8c170782223c22180c11592044c631839b040d0e9636980d3074a14461dd8fb8819b1e54066434f84160ccc1c2834f1e2636243f1825289574ec42fa85fb0aa20062088c3b91b32118c088931c892b1b043618914890b2224621447fa56e235a212c20f1bae490446f827311c510762b18987046d0f466a589d28767142c36643018126024428e8023048d0b1e64f8e7884e709cc41b81a8856f1b0c3904279835223742ea427396621212137c09510662562131c0710955093e2e18c5e84430064a1a88e2835311fc328417b8cca1dba0b1c0d30325000e0bd874d1026058c0d48e5b0006298452f8e7d14e244da0d4caa1154639f4770913682f71d34409955311aa2a8454f8e7d14be1df42de852a82c7204c11082631cb6000c5318a5f152a29c444e88b910921c64163400383ca058c0d48563130e152c500858f102614ac7b8800315262a5473e8ee11c8a227c425836103de093c11b4003917622e40bd82b10b1a1a4c22780030ad5098e54f8aa31ac6297c770889d117214ac424858d0e3a179a110c16303ca204c5018a090442154c4d488d5113e4bbc6b5844d153e093c6b18a5f061e22ec1588f7082c707943a6881311ae29fc713889f023a2a8454f8aa30b1a16f473e8d6314be3b84722889d11763dc442588490e3a0ac424a824f0a52058a110c74d1e86154c0d4870d1c4e09e428841e58e9a204c0f28aa321ee206c17186bb299907964098ee11a02212c16d8e44811b18fc04641b1972a195c62d4153993a2f541c48bf081f7057c07d8467288d03ee012888f15ca2224139889702ea008c449815f02a610ec0d884770d5e35440f286b50c3e1854110864100d2098c13580fb195109ae67388b884c72a341318139026e0f44137826b056e0c049c54263951a35145498e8115aa0ecc44e88b10b3d08860ba8023112e223c139815308ee495a0a9c15f012241f41fa83bf02a610e20bacae502be00940ba86af20ba1ad4368907d053210ec0d881b708ee119c11083fd084a3cfc16788891ec6187c30a87bd20c202fc321880b03fe098c20e8eb722ed098e09c813704c60f420bac09302e902360468c9c925f32a471a8c8a92470f2c53c48b198fe3184a6286ef004a31c235dd4f714e11a9e35386a30e1e1aec23d472b9f962eec3958bf48a8f17342a341738cb60e1c1998aa1153e2a947408d631476455414688bd02e611647d4823511610afe51c82be9243134c2ff89668c2f33e4214440f881e185a48fcbcb0c0e2f3248ecf871891246e5688c5a92330e0c3a78e810ecd245e2c98434922b154c21a407b8e8a2db202dd2e3097900f601e805b00f51f5602d87d49227016c7f1465580b600f432a48e5807a016c8ae417180b605c20aec03d00b6057243cc03d00b63482431c03d00b6) (ReplayFast.packedGroup 6 0x499419a88871b223e9453c8027202212143d186f30d3e1a84396871509a6052c90587450ea2158c56b859a8283050498e42a7815a05ac0a6429191ea083a141c5690aca0a0c48b4273895a1c542c742699b16154c2ed42678bce019c5044263815a1a82127ca5314e236847bf85e9044b177c80241dd8e8a28944bd9097141a33845298a7114c602e42648a111efe17a4153855082eb32a464e8ca3192a1d344068eca81af32e444f4013910e222c009817501ae364447a91331812049411281dd004a3fcc3a388890d123b3c54683ed10ca09a20bac88902ea234447e41759b2200940098125044a241409b817481af035c9bb41259112004c02188fc81af4f740ee4013910e004c7e483f9024a099c06b88f103ba3fcc10e888b04d108864cc858e83bb093c63e4125802604944438ff28277060c669412582760924009848501ae3f2447883f90e8a222c26f82690fb2335c2088a93152a2a341518e771cfa3b8492a8d791b4e16e4102812518ae1bd42b1858f0e1e0774987813b083a1e020eec4c90bbe0ce453c41259cfa181c382876d1416107419c86c50f01004e444801281af035c0ee82251bae04920bacc0924ca0cd40ba41dd8332035c7e481dd026e30220eec0d71f9205c444583d91e3605d63d18889110e0f5c3448ce72022457a0b8d28f0352238a06bc3f902ea0884604840102e21e8c31f8263004a121409d874d09be221c7f983911112499447180d70d261a6c27e871b03b904ee63c813b18b5099e5d8813b1759098e0b887a30c7e0fe41108c0902ea3b7c6c84171844a098c09d88b502e23f241f58893004d05c611282630276316c567824f07f20884604840102ea22d401288e3084a1214244843b0a061dcc1ad888b15262a644c589af1d0224ac1c182fb28262a1c8b980ad0d3a185c0b8426387f20884604817515a6315c1318d91004a238c46f8485087620e41398c790c0e1c04281833b11162f3c4f983830e922a4a131c221181205d41fc904b1dbd08860ba81991f92121447188df041e11f42818221106e08941318c5718f2181c444874d0d12457c199888b179d098e09d825f91123102112cc7b027631720bac17512f231f20bac24f0fb24a1409dc6f90dde36440128484826f238c46f847d10660882092c1991f91035e63d802518ce2224445888711be1a2406b8ce710162972084c3651b3d0406239830a81f7146c7a840d5819e3bc409d40a181a60402008c87f066e0ce43b180112b1501a6015889b01f6400c564402b913603ec56480d50c9e2b546578cb70c962ec4015806909e201cc0698101059101a606a864f0c9632dc44d8caf1762098c4498c7715aa014c015862301a601cc0848c7d00d231ec07d8ac915a602849cc838d06ba0a7452981750bb2140474d8c7882131e542fc855c80d3226c65780690a3d04061e484fe80d300ac06a864f0c9632dc44d8caf1762098c56a80fb1592040431180d300e6042463c889318ee014c44d8745026e488c2f6857100d216c45928c670f8e174c3038d1d024904de3a2802300a6226c29085d9164a1e54034924d249631f463391dd0fb2181c092c0d7223227ca084c62301a601cc4498c7700a60894067857509b6140428a8c790d561d1463386071bca04241148d9f14a628941998beb047e006477c80f51575042663b8c791bca22d4029827b02121e540928c7d04ca1f64662913514a63974474410986f6257a080c02b01aa193c3258cb7113632bc5d8826301f62b2456a84f109d601cc069810104be014c084813b026e51cc1dd81bb16fe306c5f58c03000e276c7104109916a04240ea82c8821314447dc935902120f240c981b716ce10ca12fc95f04270eecaad837a8203226c56a8caf005632dc278807301a6059c27584dd01aa193c3258bb1112631dc02980fb1592040410983bb19f9084e123826d012a0bf437185a283bf091c1368816820308a43278ad303ce08f463c8beb0e8a0ccc1c481010fc61f8421a87a9110625ec4e08d0106de18b46cf417580d2077c6334101845208f463c8beb24aa0ccc1c48100805703543278bb101424e64155864b196e226c657889318ee2b5402980fb159205d4633860700560e340ef8893071a31ec036807118ee014c1098325112631dc63c8c7b15a60d74529889f07020e241cd922717d6306c11481e116a2338c72c8a6a84271d1c20184dd19c2227c1a18e4a83bf31ec3a38bb115a61e5463e8c7916360d745298a711d364ea4a668e6d0a020b6c187856f13461af435f844e8057035432780a1196e226c657889301f62b2456a802b0f2a0994736889f18360e245f580d908de3be48c98018805705d4038889b15aa32dc0298caf0c96077c95785d90056156a0efc0d50c9e05d4633860700e2192c65b889b195e224c63b8ad500a603ec56481df09d6100c54587ed105a31e440594190b763f243a28181071d077e3258cb711362b540298caf01aa193c050821304be033c0ef425f80da01c4a498d25124a100a0efc64b196e226c6578ad501aa193c13180a1042605d4633860700da224c63b805301f62b240ef862315162fac56a80530c9631e44928745064a097c41680d104ce306a109c893151620bc41b826482eb192c65b889b195e2b54131807100d20a440508025112603ec56480d50c9e1aac2bf8265064a)) (q (ReplayFast.packedGroup 6 0x7b47bf847083db282c35281ed09a6166a055ce8107060ccc005860f0156282c5ae8745045e48241084187830e183c13141878706111c0c38f530396178c2ee8306830f061c0644447839205ac39184a10d421774423887d0c1a102c3bf41879292252c2a98a2102ba1d2c2ee86610e46124c7ee4125982a2f241c18187081e02bc53a80c912a603b203fc07f088e33ea056c885209e222460a8acb004e1214097806506ae0f641eb81251882222c5e48333199210441c188c315262a345438e81141627848b181ed0d421a7c0568921054d10e6442904f11123054013812f00ca0d5c6c885c51b9e2a7c6b18ae0879f173439d43978c0e43ac31b406591120192148c1910871083e0fe813b1f1105367e0950c82233c0c45d8bcf0822306a032c88b00ca2214827811f2a2a2eac013848524ca044460a8017082208740978c4d19923bcc5498a8d0fc21f8c4d789e1029a0e5c543820f23a2399c840888106720cdc7e48824829b22148278111182a009c2429265002e04bc6648a8d13c235140328bab023e0874626888b2a2a2b2c5c5839d05f636442e2814c822322144438065004e0a44584890502210ef644580171791043608691a084e73ecc0394065910a01920c4c70704e50196013904f00a2195c217820f1b221714622812f182a12141de888b24ca10446648065079e2a4c5469081101600bc6e58d4513c20f5ca50824111b22744343843b087206244638fb8885f222c2178bc88caf221c32b806b1611195e8278887188e31343ec8027025e22e45498e7d1612221c6238c490e8a0ef4624921104521dfc40592fc8ca3070c226849a881b03241aa43078eb60e0c2508307081a24522b2c5690aca245a30fc81126110ee62278a04815f02bc1dc461b9de237d230bc519003116462c884e68c2b08142cd46138672166a2f6c469233d176e477923f1979176603488a08b871164902425b91f2472c12d45c1912e04ba2dec069113916e60c1801e8077154c01d8756826704cc09dc13b07f516be83187c28a4324247b483d080bb0ca402e44ff80f21eea12cc9092302233c45387fc80f30a7c14c8259003215c47da8078890b14842428c72810324046a587bf097a0764040446588ca1fd2242c48518e213fc44f45758fc2113a27fc4ff0ae9167e54d951e8aeb12146388bcd07360e7c1c483a1175e2e3c6218575090a2fa460c8c710b3e227403480f922560f121d2c67f0142081c1d245a38cfe1e541fc4207839e081a2cfcc67090a31c46f88c2e8aeb1214638839b18320e245f48381073e2ebc1d08b8f0aea310a2c1c761069622ea2bad03b18aa19f40ed848518e231ac6f98c2f00ee563c050855718d231bc039824b0646330463a456f865204d22a8c4470b1d153e4258f3d0ef510a698b84290efe1df40f486c50bbe458c8be454b82760fca290c88f1885147e4d083108a07467c68481a889ff225c62144fd98d2009464744fb989e37b460a44c9aa7605d2256c29f003111860418460894f1d146cf8cdf0839037e19c80df0186426a1abc88917c905366648da508222a1c813835711020cdc350869f079e05ac2e0814c89470cdc19c89af23a227844128356893b14ac0b085690aa1122650585ae88e7065400c447195961c3a1b5c235088a0daa219c831192910be00b9050884b11c4239801909463cfc686440388e211cc00c88f7251d0fe60f082a900310f8e1e48a5087830ca46bb433b897621a425f414d99922a344f088d9089a1c5420882730ac6258c38786a1054e102419c814c80cb09242088889023e009c6228c491716092c34485c503960e6466483cf19f63a7c5468a97153220a4413844d0cb6351451d892b01063d4c25089a704d20194188432591123052086cd371ddd00760df844d13bd005e4448887021a01ac6c88c49004e310c60a8411159622d46238b090e8a00743998b8b002e2f943b584490d22348a00bc73317160924481874500d636441af80170c961a043378c2b18820f5c5218a3d1b9a142c56691d71e1e0ba40f8841c803b22d40358b09188e009c621810d0d7a1afc6c88c49182a104456583411756545400e8397045a2d6461584f7086a253c1928aa1135e1b549094325895a1c1c2a9410d80d636446248027188630542088acb068222d46648a93151a358c73b8dcb1cfa3514256870707821f1c7d687591612240c1928c2b07f2043400b8bab2a2a0e5c54391a70c3504360358d9119922a644958a931d022f948948b61118611241c18733021a2e2a192c903182a01ac6c8868107c6153c19d832517c90fe603583f91b210f0666483c11f590fe6325866f168231021e0ca931d0239dc6b1806b1b2231240138acb116a1d641258dd116122eac48187330f262e2c1e08c2b0d0222cc1de8be50ece0c941eb43c188222a4c4d792d1073239dc6e88745153224ac3af86d5239a138410682050b262684309843487231a140138b17079a129c0ed8390877302ac1b64391827e4b9c3a08bb5031e55b21b7c1d101ea04f21adc0190bea5192187c0211de10446088830e8677240c685801c864b0ccc22487b282230ee4231811106f20ddc2108cd329e2242c121430f8772118c088837906ee107c2108cd307f60bd475d42fb91e204da107c8f1041d0b263798d4513c2236438a920b0d42068441542c393c2) (ReplayFast.packedGroup 6 0x32747e18c9519463b3c3e580ba8227437c0898125804a11e410792110702079c06e88a1001200942428ae7193a31847e188b118fe181c7ea8a151b96286c98386a10d3e1f5c3d28a251e6e02d42b241138012044a08fc3f30b720fea087c3cf0522061400f8d968147002423c80a281570024051cca91bca0de2035c4ff0f79012606580be808723dc39f402f853e11d40984027906a006200bc0530f2a0eec01285fd0d060dbc3a087390aba062c2d585a30dd5004e0098485002a228400b87691789005e1cd8dbf170d00560048c7f184a2e6c5ec8ca907323582009cbfb178637b460540099116066400a888917923124009802f002e30244438885209e001c53880090086312c795825b1899002600b8c0911122f248278007153e005438880270026148c0178d91161200241ba80492102013a013c01718120cd462480130a460f5c62090211fbe386450a92831449005601390b31062414445a866f005e241c0098523111201ac62680150722028a035d051116a01ac422932481472e2c00b8c0920a22f24003898f080e0cd401784850026122c6268887002a24746238bab0a725454026839d1356095c7898a7904563d0423880aa804f42cc4429265106212140358d9104be1c0c3038017181241440038a150026148c017850b1682192c31e80dd111243e40ed83cd027a221c58b8b6519d5004e4448c2b005e009c47a80131bf20d5a009c889004e221c00987910f2e222c442926501460e145d540a3802e0a5c8274013805e23d400b888b0146004c33988b31eb60e04828825b052d028e01783cd1f3d004e46883ed111601ac8289373002e30240098c4117162f240518e60804f221c444802f002e3024087811f004e0f5c0928535110a04bc932904f1612001c2038845153e311445e82c3151904964458017181207b409289ac83db1e449944125805e1a04354411f91120d5c994810f004e0f5c6c8802f002e302436b8fc9123a3f9a087c02f002e30243399329002a222c36b89ac8147001c50a402f864a00bc12f810f1136028c8488025090a181c08f888b002e3c6c4438a0b11122472087c89b0146424400b810f24ca30241ff8025090a2a4c6a19050814700bc12f811f06ae499400b8c09021e37740518a9e805f221400b8c091112009c08f83570c4a222c087802f209e04bca6f845d0a7a2f2460a8a9315320e0c4618e81125641b4092411f823e137c44588891792305408781ed0422148c11090811716072c9a185e5004a221c6238885021e00bc827812f0fb21c9a110c1ed1116043c00b8c091b2222245e48c15004e12142f09081171508460f6811f111222144438c2b22922c220f6c11f002e30244449265066a009c1eb84df182a221c48e8c4714162a4c4428cd7209d077628586071e1d05c6003896e823f2224442904f182a043c017888b1792009c09780171812264c54989af113612140ee909103da047c478817083db005c6048885209e001c50a802703da19dc34383d71fbe52820f6c8f1002e30244438737248a311a0eec6f324b9061e0128484823f492408f41738d4e1adc351411f805e005c604853d15f5043e01790b2815b1d1488c85428147001c828407f8dfa295a017c889085d005e051825f005e3dbc00b883080cb2a8443c8e4c802f49940328357070a005c0878333014601fc1178889004e0f5c6218c4b274e289446489b91856424c16a4017802e2214827807f0146043c88f8d910026543454f8d63111202b2087c10f064900be08783251112014200bd26520a2005c035806506ae0ccc051807f1112009c02883d7274e00bc6248e87175502b603f8027189602b4621408f811e2bb2087c10f116a4142087c07f023e1d648278ce711123124565802701460f5c737806506ae043c6c8844912324992087d04f0146009c1eb806506ae01ac445812f25aa2f22070c2210515028e444807f110e0384442904f19ce019417d8d91014640441ab8027005e310c5658c4b18922eac62383131d16294c445835d1791038644480e100fe18fc051888700ca0d5c6268c491756311c60a8631174d038644288871112447c58440a3911201442178051182a221c6238c4900fe312c5658027090a18940328357188a028c31f8c4d0c620384291888b17920ccc0ee860d0c1e093c6c38a5f24aa349c2c6854c81c301fc62686310c7e3114013848518561bdc82840a3910e01fc0328357110a0bec8278d9119ce028a056cc4d1dda3112055c9a521e901fe443807f20a222240558051077902ae4448c4900fe414444483bd00fe4144442806b1b2222246758903188e092c5d5806528be2b2c1ab848b11161b5c5e483912a2a30ac1998385069e2e2c20c8417009a043c56c8da9131a0384694869916a101fe4448027090a1e8c032835707b22214827812f1596311403f848b00a22eac418945f110e311c445874517925454199838508be31345ba8d910b8a0d3c20c841704a6361c6b18d89114a289469f89ef0c1e10d403389970b2627ac0fb803309ce0a3c0b9871480ff222c4448885209e10e405682fb189a189460a8c451596009c242812f00ca0d5c1ec889b17920ccc66484110706230c5498a95151a2a5c54c8a871d0239f477089e1147624ac624836b00fe049421d81870de223a42b1858f101625fc4b182a70156))))) (q (q (q (ReplayFast.packedGroup 6 0x43c46580390266122c41687bb0482062a087c82d11d204cc245810f105a23a47e7821b0266009424281370c91062e2e4826e826f10ec07c918f026d04beab5889e81d7002441688e90876237c01c8fcf043604cc2458013004a1214435879f01d63ef409781a92656150407c81372ad62bea09bc00917762e6c1d181ec825f23a4087cf17090503ae004879f11d210ec24580250a82190478b864b0cea199c0f18019025e1b942ea857b01fa531c2a28483113a0024589857b0ae231fc6548b9b039633ec1fe810e814700240128ca9181a3f0c0888735132500e600481371f9e086c09980250072028c10891af00122b546548c0d1f862e6c458907e8147002401284850026086c7e781330f8e04dc01c822106be042c2de8ae718fe32a46458c0d192a3f0c63088b10316028c20087450c0e4c1c74f8a93151a282c19e8a1503860cfc50b8fd501d614342ff8956844316f40048ca9191632547e18c6107961d1405dc60722bd00e600481371a4a059c3f687eb0f8e3f3c10d8133002620b40128485108a00e41108c7f1952322c64a8fc303161d145498a8d153226bc49580bb124653ec0cc4221804a2274325822101f2191495787c5210a089c81d9516844f14640d4837e8443466c004848b24bd00e6004821b1f9e04cc3e38137007226dc1078009113a227c426839b112e3362108c00918fe38045c8420fa9f6005201cc00909160094242803904ba0f1c92893071cd6276c606926117e900e62458039113e07b60048c7f195230346b08b9a8317480c7818c02826f1fac10d8013105a062c0f6813725fa2184433889d041e00243258cff04224cac32086431652403428d8d1d1de1084632595170a32089c2a4420f905a33fc46581fba48e00620f6c21b0b7a062e0048d250f8e3f3c10d8133002620b40128485108a31fc6548c8b1e063f0c5498a99135e24ac0f68e0f031507b60048167004a121462792fd112e06660048bf50c1a183c4408ae7091654ec5ec9299071648643d38205041a072c3878a88831700247e78ca9004a1f1c10d8fc3105a457c97e8bf50666260a099c0090266096c612413384b6086c0998c15113e2f840c58b87074256620c5d03b0b7904ce60a889f00120d7c44b929882631e542da41258f2a014c3418b78807300248bd8bf500723092059c00917ea31840598c0c808f00246308c3b17b2011c64540138436004a087c1930b5d004e0048893023e004c034882d112a23a446f8add11f213ea009c11f105a1f9c3dd810f0026049481140138fce20b446f88eb04b61eec087802511d2493c009847908fa0fbc1f4801903c6224c2bd85cf0ae2192437285af2582064a009c82d11d210ec46f88eb04b600940048893112a2134009412d80122ca444e41258f12009412d8675024a16742e492af09ae2c1c3bb889503f5049633a887505da0b0419580530ab6157428c84d6823f00243314111801200942428c610c0e22c46548fc30d3d043e3f38af28177002408740a38012028c05d8fd3021f40ec62740bb8c9620b405d80f90c8a14640d488e8817700240858025090a20b47728c25014631fc1af8c61116232bc30388931916341c47488df195206a47e184011a8616cc2f98a93151a372c73e89e10d3e1a842af8149029609e42808c950e8a18f466f8104802b23ac4168014814723dc1e94087801200946b18007181602a47e188bc802b00247728025090a23a497e88df0876303447b801480db00240518479004a0494036820f24220e04a118087004a11e405181250221021e0048131004a11e4051812500da043c140820f023e02ec2428c9d21a6328c0998087235604b2099c009194623a4a9d880b1d9504c6004802508f2028c092806d041e48441c088971f05049601280a308f2025409982f925f9047e00480a308f2009408f8897024a025409982f51eaa4842092c479004a01b4107921106b2365c0d98a230031047e00480a3015211e4012811f026201b497e8833003203d407f8ad5024904c641a92fc823f00246548bdb023e062c47c936a823f002465480a308f20094088c06d041e0bda055cce70221028e004847906f20e041bf80bb004a028c0fe8f89047a0fec08f83fd06b21ebc05480ab113e322c7e18bbb17b2082c1ef40a38012066405d847906f20e041bf82290486243409883af014607b454993db113e54ea0f6c0091cfa227c25c419988f20dfc17e92fc8317024404a8479004a468c96782f9026506160048330827700246548c9d25c2322a036c3bf00da152a098c009121a02a423c837907760ebc1c080bb07b20d7c97e880b106600640ca80ab113e54ec0048025090a23446548c9d191626cc64a8c2518fe3f0c5cd88bb25c2072c54a8cfb14c60b8c0b08460825b00246548c9d19162eec63f8bd91dda331cabf40bb88f202ec0968378817711e401280bb02760fca05dc0bb004a11e403682f5242204b61c088930253227c089c009189d01b61df82a500da334a05dc479004a043c14d80ba821f4d7408f40bb912a0a0405d91ab25fa0a540128479041e484408980f5025204b4087801882270a0405d80a923564bf40128479041e48441c090df00124d1441f84c90206174cac188a08177009423c820f24220e0486f92fd1016044c07f80f9003220cc05d88930012213445040bb8012) (q (ReplayFast.packedGroup 6 0x1b1c24242b18afa12120f2c57f0909017e2bb8484807b1f2c388880d0bca21245388a5f1456061c1b581e514de351446a86ff241629cc4fc83d31ee2017c15884950a6d00b6016803c80eb169c03a4449855a218a1a7c24b069d00ce224891880030004019409f8cfe027a22ed1c510a904864f7812083c319fc0f043b38c0e0eca11cc9090471111e1cc8a1c887f0ed434643b1a3d6044a043c087026d0ace1cd82b2819b0ec406644398de61cc2217c90113f910562359276814319fc05044118cce217a166cf3f0599103e48087fe87ff23e46fc43fb8cf2155a154c78f1ce9006e33c801a85431e541544079854201e20d8c1b108650fe667a843287df275460543ed99b204ca1f0cbe303310f7e82280a287af553c08943d5a7fe10ca1e9ca331ad900a601490bc86ef13b458342f187223f4411f8381260501ee1c88fd1178a0e845c3838d21d2305c11f805319ea0e0498194bf20e60ddc21d82f11b0209f429d878f090a01ec60e43cf8c062dc20cdc19b10550f2e3558484871b06ac1cd838d182637c460d438d83560e6c1d08b8705b60e421bdc6b309090b6e85d85bc832f11dc1bc402585b60e447e88bc5074e2e040bf90e917960f1c67a8381004a121400992fd17ae4ce40cb936f0d0616cc5e190e9123e2f2c124835f00a617c41c68a93151a39dc6e58e7d1792224c5e887d924aa0cf426e85550a02367c25382290e0a32c41bd438da52a2f0a16dc3911fa22f141d38b8121d22f2c1c0838d1be62f1c029868305b60dbc2a38196871b05fc5e283a717020e441c08a2709023c9a16dc7950f1e109a0bfcbc5074e2e041c881ab21d205fa0d5cbc5074e2e041c88bcf1be22f1c85d83cc82ff05fc5e58bc5074e2e047e8839103563fec8c1801726dd05fe5ea83c719ea00940bf83cb297d06ae5e58bc5078e0e9c5c08cf51fa20e44242891f079e2f740368bc329be06ac5298d63201e3d741c641ab874e2e041e78bdd00da2f0c5ea824906be370c5e381ab002f23dc00b41ab97aa1d345eb843f25463d1c3be93a91e923b2c5498a990b6e0b6c24784970512282c20e889d07c21c1431681aa879f2f543a690ab0e062a8476b8e7d178e014c3418e510a0216941e5cbd72546000a0bfcbc5074e2e047e8839107020f2c5e583cd26de14ec0298a070bfa1a0c5bc836f0b9e174c6a9943f0d5a1cec0bf83f917910f3612f889c879743a485d90d7179d0f1e5ed81e30736309a1decef119e501267788048800b2cd40028a9e8013002485c43a38012404a0a9c00902a50e460049298871700243954385801222c21c1c009125d0dd6004892282eb00240ba437380121f521b5c0090cb90d6600490d286af00243db43318012215a192c00910790c6e004884c84470024111430780120dca17ec00913650bee004927285ef0024ad342f58012442a16ac00921690b0e004953a8583002434542a780124f5214dc00928150a5e004932c852b0024a5a42918012510a145c009271509e600485ba84df00247e942638012439a02bc00900ad097e0048ac884bb0024594425780122b52127c0091c1d08be0048c24844f002464e422180120f5210dc00917e908460048ca2841f002448741ed801222620f1c009195106a600489108333002461d418b8012318209bc009195d04ce0048bd8825f00245cd410f80121e62051c009191501c6004879a807300243cf401596fa1c542a940138436005400980091f35008e34f86a5034649d2009c01500723f3c10d8133105a004c2de80090f7615ec2af8023004a32a408880a31f86284403588cb152e3b0a009c009002a00e47e7821b0266122c009882d004a225c03885bd1952322c5dd8bd91f860e2c09b8bf51f7a036423c8243267501c60048249112e0094242801304363f3c099801500e2122c4168845025e31fc6548c8b18c254ec5ec8fc30e8a181c45e8a931532282c4958335021e4bf4605412f843600542de40eb97b61ae45e740d7882a072474f4071801232540348ded219100560048015043604cc24580711ffe086c099801500e2225c8cd407180e2225c44e80878012213485d951680e301c47368bce80e339ac6f88e6d170242ec5e34015801201c41248fcf043604cc2458013004a12144228c7f1952322c7e180d72a762f6404389db021e03ac00a8112821f0024245953b117a2a4c4d78bd9192a1d145738bf525320ccc74c8a0b040a08340cc870f03922a22075c82d25f900560048fcf0266122c65480d72a76004c5ec808713b6009410d8fc3191631fc242884501d626dc81d801481d70024606848b2a7622f454989af151a2f6464a874512462fd494c8199087a103a06bc00929f501c6416807101d6491c00480eb004a20b4009821b1f9e04cc06b810f026e1dc4470812f041d04de004848b026e40fc5ec41378012122c09b94e1152626bc81f8c8b0636303209bc0092011043e0048025090a086c7e7810f026e1ae48054137801225f2087c21b1f9e00942e040d78012122c9d2810f01ae3f0a087c48b01ae00246068bbb29da3412075c07100724eda038c009002620b447480eb021e00640db80710a821e7a038c82d01d600e4099848b004a04dc95780710b3a256209bc82d00721eea087c009007204cc2458013105a14642e785cb0f3e1f0443a82c104dd03ae41688e901d6) (ReplayFast.packedGroup 6 0x38ac18740d591262f9201bc3910716086c10c8381006e1e540458053065209fc0fc80d5048d053e04587950652053a06ac0530436192c0348be5161e035204ac79506520254068427d843608641c5805307220e0413e83290f2a022c47c81011bf609fc9128d5f1b1a07e48f280e50fee32ca13ec1870436086401b8beb0716014c2918bc1157a0e441c08319042e2fdc35c824700d2193c5f28bef11260f141ef831d0fb218cc457874515262a541008205068a39f4770827522be17a4114860d0c1e08961128d9e848f227410d4217911e2f92047c67f07ad00de1c5805304360e441c081db0d0614d4047813f006e17dc040821717f223ec24b84bf064606349718436842f23441c583910436023c1c08535006e17dc040895b031f224c1eb408f843214d401b838b00a60e443418df703b60e0410b8b47011e063c048831d04762da42618bef1de22404956851706ed063e341805303b604fc55f8741031e2404123895b112638aa047c08f17dd085e10c929d0721023e341805303b604fc0478323036e4ab43c784f30ab609ec2ae8073042e135406541b792021b7c3a1408f84fa130c3c78901255900de34183810716014c1c881db027e37dc0db8bef07ba00dc1c58391070217dc2f8801910da0c745a38d8d04fa09d43c78ab5255a240404740378d06014c55f855b0aaa063c30e878f004200da1eec38b00a61a0c1c0839103b637dc0db8b6917de145c28c8ef100323634436831d07ba2d1c13e82170a7e4ab448087408a6b0864ac7839086830d041cf802889ff062c1d08b8c89f711841e541b383660dfa27ac3f3181513b6874832489bf2ef402788411a050176484805c85f30c8417c887689b724244f4887b08ca35fa26cc15f090113262fa873e870f04cc484821b07160e1c3c58329025e27a42328cba897310b42fd946487db0e1c097436d8c82192433880dd025e0e1c1b6416989b205a2171c74d0a1643fa0eec3850332062c13781dc81c30b8c07043e7823e028a1e6c333181601b410d4255822609541e1c89301450ef62af83ca85fb118c1f992df234a12f47c483c285b3192c81c8136850b23fcac642318e8e0a14102823112d10b3e099821b07222d2a130c227086600241f38eac84bf1c3c23d41c38392070c48a42558eb206ae0d782fc82ff089c3e58210804b04cc44f802502fe03ac099839111da06aa012c13301d605fc25c8025035505fe25c813301d642340bf41eb8e9a45e49a741618e9a207c6a040fb998603ea012c0eb02660e4406c802481d72f2444984c92542097c0998bcf059e2f5c6f88bc707da2f241e283cd1f9a0c740298bd3113e0e04325818717a209840b085db17b603ac31988af14da2a4c10084dd1cfa0f7413a82291b3e14042aa83bd249a136a0b0c133079a0b3c2648bcf17ae37c45e392a107da097c5e4826117a23f34050805317a6227c1c083c50c962ae40c38bd523061e1c0b0850103d62c84592861b00e608ec12a41eb859e13245e78bd71792061c2eb8849111e29c49838bda82c33a6c6e38a531cfa361c50d8a5f14e61d843d58d1b02c2415442585691dfe07ac16c42cf8266227c7ae84df11f20f34099838104320e2c19480530f2a37ec79180a725120b3c25e44df89922f3c86b8132879b0f34264d1ab0991135e10c8cbb0715132626f81330992086425c44c9a51223ec0ed84c90bea1cfc21283c1071612e2264d2890992076c26b80f38ce203ca26bc4d709bf12e4099838b043223ec24b83231a2a2f2226bcbcb097204cc10c928926de13262f88683253912e644f8132879b11bc09984b9079a04ca25cc89d113e0fb41c09028892f0e048938218892b03fc9fc449386820e841f78007173904e61e484c5031a04e2224c3351a1d0bc64258595109d04167dd801880f72f141c6839107422e1c249838d07223f445e283a1170e01ec1c086251be6304c3ca80530c421a0c2fe8b790ba6354c60a81e1257a1e82005c78119be1074005810480f72f141d08b8707220e3424993e5178a0e845c38fd107220e341c082f100f61124249d0e9182d1126341805306de006422484dd092e124c27a8c148927307c6118c1d099212542498c28892b307c6118c1d099212544058837097113263a285d10992134c61492fd225a2fec61383350fb23382269cda31cfe239a264c1870562456425cd1fb1841125e26e8c1f1846181c60a818707a613d46148c1d20e6371c3e483cb05623082224c5f10aaa15742e985cf0f1e12543038448892b307c60e87451846124c61492fd225a2fec61388650fb22a3487d4493983e30746118da31a022a8c4738449982a0c561e983ca85e30e441c68bc507422e1c34183811fa2014c1b78501232a305c60a84930892155458385f100320bc418a44938c522272224cc1f182a13d460e874509ba2f142249255148a292c54a888f184e29e41a188ba8893308c3ec888f078d0c56614888f13cd00b6016885085b30b642244107820e0c521b4c6ef06d1000619b80008047220401140d78d86035a0bdd33102f501ae7de806a80071f2c001401f8d1e007a0b2c68f02c9123e34786e4890b1a3c2c044838d621212240c6af0909036e06d848482af055c242447d8af2121223ac6cf090911ae369848482b30564242415f82be1212230c6cb0909117e364848487a7))) (q (q (ReplayFast.packedGroup 6 0xe441c58247011e068c0f18381031e0ca41ef8153046212f41fe8e4a8463063c1ac8153026a1de407383910716091c04781a303c604cc6b683df0f8e00dc21d81130cd6062c1c282310d72061c5a38065096639dc1a587648463062c09a877907220e2c123808f0346078c01b813306661f1c45c80bb151a061c6a28d95168d04d61c8838b048e023c074c90904fa0f5c4848d1481cf0e041c58247011e0e4419484dd0226039c48481db026a19f413e811b1e7e23cc03940e7848e023c1c8825b01cd02ee05d818a81cf0e041c8838b048e063c047803702660ca4212811307da1de40cc83df09ca13740d181e31ada1f1c085848b168e039c33580e904620adc692815306b20a740db82ad153e149478f8fa70e4a1b0c48942b780de075406981630c462364235824da60e2a7a118c18f07020e2c123808f07220ca4212811301ce2d1c3bc86f319e2140480682ad1a4a11ac1e540e9831e0e041c58247011e0e4419484250226039c3358b47006e04cc3bc819907be139426e81a303c635b43e38a37146a358c52f8d4506ce22e47d88f031f4e019c35a8a010c46034c692815306b2104c46a824d0f55039e5a3838107220e2c123818f011e00dc0998329084a0fb43bc819907be13940d181e31ada062c1c280e7147228dc51a8dcb1ac6351454883671f62365438a844f06c6163c283863a81cf0e140c58b4707020e441c58247031e023c01b813306660ca421283ed0ef206641ef84e109ca068c0f18d6d0f8e039c0dd81d5056e34940a9835900ca0a745058e7708f6182c30a876081cf0e44123818f07be023c1c581a302660e0419484250332078c3bc83ed006e0ccc5a38385086210dc0c584e109ca35b43e3810b09160cec21d84b31b2a0434907841708322a8406a80e901ce11ec21a8d251226166c0a98e1d0462154a21bc18b0f8e0e0429292150e4a06ec19d843b1b2a035454f8d2506b206da218c385031610c45a3838107220e2c123818f011e00dc0998329084a0fb43bc819907be13940d181e31ada1f1c085848b07fa12d445d84b302c62a4c5468a9706c6116422d87eb1cee372c6a28a3b0c76054c78f87d30d860452218cb4707020e441c58247031e023c01b8329084a0fb43bc81a303c606643e3843107fa22ec5498a8d152e372c6a28a3b086e062c1c28d9508760d8c37d863b037641d221bc247011e044c79f84dd0cd6188c0698d251dd60ab2218c38107220e2c123818f011e04cc19481a303c60f7c3e384bd07c610ec692815306b210cc8d481b7153d068e19487fd11fe068a1f6c247011e13740c7838107160e4419484250226223c0f1864b0ef21f1c01b83ed00261fac6928b4703aa034c0b186230d6a11ac45c86f31fed10960298795014e0b4413f43ed848e023c1c881990226149c12d82ad911e078c0c7835902a604cc1ef87c7168e06dc5298e510865091e01b821907da04ca122c18f05660a9a047c2b3011e10920a3cd6d0aa60dcc0628434811f063c04782b303320f7c1c883d7111e20040a387530ef1051e44781e3030e084409987c70c661bdc5498a95101639dc7708e4711d210ec2348c0b28262ea40a3843302960524156845d02b9023e04782b3031e06bc400408f89aa0acc1c083910716063c21884370ef2061c01b8133066608441ef87c703c609143198a8d092e023c123449782660ccc0f181870ef21ae424b81cf095e12fe51388e8848f061c7dc893d048e062c303824f14f1091e123932b078a0bd48ec4497830e10cc3a2915f0c0e044c0c5923d078910de0ed88fb0d0609f40c9843723ea1cf221bce030fe5064e0ed8193100110c61598425831e0f960d782a687bb08141fb43199b0e358c5128367117627bc7d8860900ce0d2c4f584e70ec906de6c38d630b05064e480827d100a16a40db40cb82b223140c980cb03ca120a159c4d5006e0e240c78025084d063633a805305660b4c09f8019048e063421542d381ee0ace33a893c84fb0c8c1698d76842f17c434189bb1f71068e21883e282c710ec22984bb25c6302a06ac711070a23642598a9f07fa101c6b18c0b1172044c0ac86b502c5009e47c832923ca27a4013404385620f2a01bc0d5043608641c8803703b6010c1c581a3120235dc19186df092d068e10b827d12b500de10d803703460f8213ec27d09aa2fda13ec21b042e0c6402183df006e0f8410c8bc107160e441c088b51be22fac0ed88fb1aee12fc181846904fa101c5ef4217806e0f8410d82190702010c1c8838b065204d40d1cdf117d5010e01b83e104360f7c5e0821907160e441fe821717e60ca45f78745086e2fac15981db121210ec0218b4706ee2fdc1ee86b500ea22f475b92e3151a20a478d8bdf1a8a272453c88d91be60f940d1869d11c90f7648488a917c90dde21887fd10421482021c2190722076c43685f5084a010a10bc217006e2114087421787fa00dc1f0821b07be0e445f783dd0632085c5fb895b0fb20ddcab081531be21d4c5f544d5911e0f5a1eec38b07220ca410d8bc104320e0421b8beb0566076c48480b1087621b45a383dd092f0c3c44e4437806e0f846f8821a87bb0ff435a842f1e7e2fdc7f2887286ef3d945fb430f8c961cf213ec03707c2086c5fb87d911762a54770889d1be221443258beb0bae1d0201bc03704fa063c10b895a848f) (ReplayFast.packedGroup 6 0x24cc1ac40658056019421940959542062c381877904de1ae47d382be80cb00ac08f802b026600dc19980210316181c5058aa1152601f460583910716091c025809f004e2d1c1948d6d07020f7c04a80530f2a2ef4068827f014e1de416b8201055601947d889ef241606e204ac18b02660ccc38181dd008e076c2b7864b0226046c971407d805600840c583910716091c025803702660ccc04f8027168e1c0c00240278652004c47c8101004e1e2c3ca83590866077468882f5197500861c8809f04b602541c58391013e0ca401b802b02660ccc025824707022d1c07381af03c610cc062856f19760ff421d802107be03c49d885fb0bea4b8c6058007137201f40c6851d06d901f60cc87450266302c0038a5316aa26e421d8625066635b408581390296273450580ed00fa20a40c140ed8c1a189408580ed032a4ed400c40ed8816158c1b8895501d9052e0998c0b000e294c5aa89b91ada0a6caa181490502060c3e08829090a158c2638955081603b41b841398c1e052c9f140f18ce232ec2b7832912a220bc31c84670596191ca329357156a0c0442c8276804319c465d890903b60ca43c58a2d112608e44a886390596191c09c80210a390316015838107220e2c123804b013e02540738433035e078c3d18b4703320ca40998d6d006e1de4078806f0f160f7c3a2807f039e018406280cb03aa3e9c2c7844f06ce1f8c1068e4e83ab012c0c6802b035e078c0998247153e001c6058fbd1de2036c05f80cf07ad06360f287ba81971164414823508fd03167d88a8d1a8a170c7d88a8d1a8a3e9c19987451526282c4d78e770d8610640b3807f0c4a163c28480cb234e0d540628610819726643d183090196302c22984a480c31d1403f81e3066635b435c86f31482063403084191a3e0d5c5498a8d1052282c6a2860f0c1a3e9c1b9858f081608144a18999051d06363798745039e01fc0c68a9315420a347d38715122906363a281cf1cee06343f1820d0ec10636199874514162904267847b031a267c3878829051e08141198968839f27bc66391cc8373133c23d844f133e163c1478fa715422a7c505870f031f08cc0fb418d8de60c4c46a818d154101be194806f10e9063673e87450fc2282c7bf825e81e306bc3bc81e3101625444178135039e03dc605846509760ff40dc815f0d721bcc1ab406f835e078c194813324fe03c403785ef031a302c09a880b1ed5063619484651ed6254442e830a81e349fc6de885d0f75039e01580e709aa078a073cb4700560024219825502a604cc01b83e70e9a06dc5298a9f01cd02561c58391013e0ca401581330096091c01b83810f2a053c04581ad01a23c8c43a826d0476495c47c88ff012a17e45a381e301e24b5c3de800909ea04d6003927c81e31e54154889300e607540c6409f813e0f5a05dc1cf05a5027e015818f212204d4123838b07220e0444980bb03b623ec04f83c5063a03c205dc02b031e42440c384d503c61de435c8247071604d40298523042200dc09983331ada0e441c083df0fb218cc5498a951cee39f477080bb0c4a0f14219831d115e1d1492a85e9040208148af84cd04ea183c11482248177061c0f187790d72093c05d41cd86322a7a0c7c02b09aa23441eb8893054d03a648080e9104227642fb8d4a82c70ac4232413589aa00ac0f18211026a0f7c3ec824502c60e442348187033212c43bc8f930ded04d61228163072211a401581e3033208440258247071610cc09a8153007a38443bc4135826a10cc0c381e3033208440c7818b09621de435c82c6831f11a47088187226623a48c98a270c0a073c07b81cd02a201cca3191dd02b6224c277848f0b61060e7bf877f0efa08d410a416380560f9c01581e30266302c0038a7114a609140c38199042235b401b87d921f62a4c5468e77086609c42f487451a4e49541ba820509c2183c2d0837308a2504a0a1c671052504d6191841f0532050a08acfb10d864262074c9011aee233c19186de81cf4ea41b088d681971eec120805f00e502460af895100d500ae15983d7006e0e2444e839100562b7426b402b87160e4419480370712091c1248bcf005619641f08795011602845878f2301a207e40488ef1019e4752047c14f0359012e123803707160e44047804b0712032c0748bce8197012c1c58391048e023c0c78381065210946f883e080970e441c58247011e068c0c783df0f8e078c07381350ef2012c0c3801302a612a4781404b87ae0e441c58247011e068c09a8b4700961de40f181330702063c19484250f8e00dc08a87eb1a4a07540698163030612cc46c83fd080e2a7c605930708d6032a0c1c6f308d60c5c1e5411587220e2c123808f034604d45a3877901ce078c0c781331ada0f7c3e3810b006e122c0a98b39148a29345258e771a8a28ec54a887911aa0d9c45c89ef1f621c4c46b80d588b2116c08a404b826a1de407383910716091c04781a303c60e040c78329084a066401b8133066635b41ef87c7030623e44308b47022619ac0c5838501aa054c1ac8065141639dc4fc86090c161d94100834b040a09fc25985df0096116422d85310b1d03560c587c707021fac69281d502c603541268d94830704d43bc83910716091c04781a303c604cc19480370462004c6928b4707c610840c18f3f18162904240423181ce)) (q (ReplayFast.packedGroup 6 0x4cc10d85ed111e0ccc09b80b30346009a076c1ad049a023c2818c65035a023c1268503044a320c076827904f64044448827d849a099c3038c992122071419488ff0ae62f741cb8f0f01ba142c451912b187e0e843ca8b9f0346340a13dc88f0026314a112c1ad030e416a0d6c24d035a08940e2840f035e023c448888f004209c6a0788a282a3054414285f5105e4602112c1af011e06b444880210bb106b60d781c5049a023c44781ad04e2103c1128277838a23fc19483b503a6103c0478461082a00642fa82c084e306bc04785bc835b09340e283b5065223fc0d6895108da2cb426141ad849e1fa40e2832911fe21dc0d6927f1d39099e0e283b50846118c6f740818102044a047c891111e071412688ff04e2068c04782672a32044a047c0bb011d09c60d78db104cf0934138888f04cd09c60e281db03460f24338842f13220f42136c25b0389099e0e2824d081e06bc19280e91145097e0e2842305f9057e0af8bd4849f07143f4832911fe0ed420a81d312a200642fa93e683a7074c23684c2849b06bc040c891010207e476881c4848f1794273423ba0ee1c7c390826900c61862040c8910101087e0e284632271020611d821f010207144478247135a227409b9517017703e412680bb2256185a123c88f0102087c11d824717fd093633a8cbe848f0714122d18d0b7908ee0408e6882bf0e845cb40e997160e845e440bd808612040af80188103223410f889d0102224444780e9017a43a41928fbb02a250ba074c1c5111e192c20a809903b643a4a0780e9119a091204cc64b052a091c1924081843e0714480888f010202f411d81db076e43f407c8b17065a338c64b8099265d091e90081048477223c10f80811122064e014889e817b22740e28901052a0edc44880bd285d020644e864b032613b40e283b5120208ec39c86dd010248e4671423b838a0ed42f885f7047500a6a9c8028848b0714480873c8477338c0404151838a24042328ccd22721b7c0a84169838a240423084fb0c821ce42ce81688327192c0e2940f03260a520a8c151095908e61d090e9173d064e0c980e8846f0ef43ee42338042228a0a8c1c50846119c46783f502a21fca0fbc233051e07da11ac91d144908c60c1802480cb1bc403241dd8dfa1bfc04181c3134e0772112d40f1896312462083b31855087e44881f98042227a00fc01f29e107c6117839921d204ba0efd0e9170901ee874807a83bb127c74a849a836b0bc40da41d583e208da0e6c3a71715072619b841c838b22444478d470225038607091a8837f056403941b9921600620dac267109d06568748b8a8307040444f416d866e184a0a4c1490881054e19a870f0eaa266c202847a829f072464d414b8fb6390209cc05f0122120a08dcbd5178e2f2c5e986070e064bd2087cbc70cbe2e0203dc07b074e2b1a084c89f1be6390a080c39b00f503c6ab88ca68117126424d81bf011503b637786f318c9039e23e83ca80b309ec13a879500b10356027810f04fd03464f68432818b180c4c440af80123b7421940a783b619f408d409f88c6076c64b867d1032046c193883b27f9025673b8a0b0ec20d1444f408b838a1d6a037c0af0191019637a858e809711142a8403b8f4609546b687ab05061eb201bcdf317f900ae13a82770f2a013a010c391071600dc123804b005635b40998333013e0ca4010818b00ca061c5a3803b0ef20254037864d026e09bc44987950116034404783df086608ec47f81e303be054c12a81cd1d5901be015802100760e143bc8065030e2d1c1c58391013e0ca4099804b048e00dc1c0806f00a61e540a7808b01a2023c43a823b11fe175c2fc81e3014e077c00440a791aa04d45528c0b14764b8c39281bb085501be015843300ca061c5a3802b00de202c0cc8095004200ec1c2818b014e00da037c02b03320254010803b070a01940c38b47031600dc03784330012029e2858e931b9639f4053863a80df00ac219803b00ca061c0158391013e06bc0f18199012a00841c28779168e062c0998d6d0096091c085803709160e2c285806f0f160f7c0e780c514722a4c5508f3706ce03546ca40c59b9639f4084863a812b00ac010803b070a01940c38b47013e00dc09983330096091c1c58391012a21f40a7808b086609b469a87bd044d025604f838b012a039c3c580c481cf00ec03281870056066443e8021070a1de45a3818b101623545508dcb257610ca062c02b013e0e44025838b00760ca443a927f0f760e8c0a940958056093c1ef403b80ca00ec1e983d6807700ac1c8809f07020e2c123856f03b601940c38cbb06ee078c099809525c6302c0038a53142a27dc0258bbd033224243888b470042062c422810b006e09240628a2d08660f7c2858d9f0e8a337c1b28b55061e00ec386863a818b0e4404f83810716091c2b781db00ca061c65d8377012a4b8ca0f82ff003206d424040a786ca1e1204ac90908be4d5c264846480cb00ac032807d835e078a032c02107160e4404f8329108a00dc01581330666012c123810b0916009c5a3807d1816019405380950f2a022c068843304761d340ef8226812b1de435c818b0e06181c6b6826f012a372c10f82bd153e2a946b18a1b08724c1c51d8fb1051a05b43f09070814f027c015804b048e0e2c1c883810ade32ec1c383e908ca) (ReplayFast.packedGroup 6 0xf7446a40fd86260a743a289ef1c2e3ec435a84cf089e267c07e86fd0dfe0f2c2c7855f023a34641738ec714c103f67be92ef153e0b84a7b40fb8e8a0cd40038407026a3c4c5298a9f096e301472280851f4a081420e4061801642443a288450c4a122c3bc813303c61e8c0b583d9049e1bcc07d93071e060c4c51b8a9f15262a3454c88271052236473b81770ec21d7c102814500c203f20a2c00b03c63c0c54689e11ada162c27188ad02e6183c0d0837281fb002c0f18d6d08f6113c387858f1f4e096207dc00b0ef2424437983d90f461d1442286250916078c6b687e101f62a4c5468a97153239f46a28a3b180a021446c806700c303f42a9882b143e018400586f303c61ae413492150e46071c33040fd8016078c20c86b9037a05147d3817d0436031c0ac40678de6351446c89e10fc21f8c35c806704f628042c78fa70342099c16440fb8016078c3f087e30f8e1de435c83d90f4642444228d6d1f6222f413d83fd0046018410d8463231a4c747bd83f315360a7ca8f824306fe4c7c07e895101f60062011c4f712ce11ec3798745004628dc5298a9f180a021413cc8d907724df42c74023937e1d146c38023114a28942738ba50e1d008e50d8d891b0e008c1a483471dfe479a127c25f0122093c232416b80161d1409981e31ada302c19a8007080e294c54f8c05010a3e942b180830b1e25344cf827904fa22ec11184b715262a341848a0b139243b40b5853284fb101c19a87e304f63ec43618a8d08122a1c4e4816b061909e600581e30266302c2038d6d04f209ec45d8223096e2a4c061820d1cee117213dc7e30ae909e620383350d86031c20441fd977a4bb40fe422b8456199490089511f7a09e211ac909046909e6484809b045619949009405035a00bc01c41638122097c0b1848284ef0f4c484866521a21cf439c88a9239e07642fa8d330a3a3b043114271827202449fe41f786661d1423d84cf0e1e267c10281f684db46345cf42678c1a1ae42b686a284bf0244559813988ea1fac09c42598d720b22127c2b106f509364a8802e82a718340a94235a76212ac2fd83f084671f8c45d82bb0ec108ae3328d250db60764953422192120882112c5fd0b0e3a5c1c942218782029c971421f8166080c19483b520764344015900d040200d45788d26840724249bd92ed177907f633c85871a5a25420f6cfbd27ea50120d6c90912a221c443985f50359071630381b387a6473a04dd37b257a1b643f683270366026c3f78950836717f434a937a824f1ef4093887305da0caa0d7c0cf0c4506b6190801883470d6408d8a7882ef105c106904082d308141b94159a31a04ba0a8c59f2639050e194858712120ed40e9802b2472489209bc90908c62ef42c38329076a382c16681d30246489208dc00b066a0f3208cc463181503b620b820d096d02ce00581ec8133019c21a8a090b2617ac27085050a5d02460ac8d250121020633685fd26f61cec24089092b01009e005821b2122078c6b682d50ff608ba005c88d1122223c04081af016602640e281af004e046c3f48aff1202002c07688210dbe0c9c04d84c509824edc08c941f0442050cac782708233071436f8327104224043f4809b09820464236872912a20962076c1af22ae03b208dc1c50fd2054208cc1c512021d042fa8ce281db1fa40e2890107a217ec39c40a58136130204cc1af01320294059c00b068246ea052c027114611840e2864b02d20a54143940e813302641368c528133002c5d58c4701320d7c01081c5004e240405281db01660f64211939f179203b40958c4b0666082c0e2848b116a1d1c5658a8f14f21f444d5841a81db07140ed89010ce2050c2fa834d04b102ce04c80b3189502961af802111a2071401389010016088462580b30846469405285fd11460a547dd80190b7e0962059cbff02ee312204cc027038a02640ed800b01660e040108341085e0a1c58b90fd023502ce01381c503b62404451864b17ca0edc217873c8133002c5d58c4b1716009c04c8c47001600a402a8845004e071424580a51146192c5658bc917fe545462483350166183c30680ed148a293c1018995136a11c48268353134a046487a40ed866a148c3a387630ec213743e8855909ce14044f18e510b26296c144822b128902ce5ff833518921d1c11a8a7914a6291472887630a0213742ac409997ca087c0e28423001600a448080a50bfa228c04c939f05f207643fe40a5801600a419288a2804f2244013407986360abca8b4027911e044c0fc8891038a002c0d78079004e4634447831b0052228a013c24d0a06002c013408f85b20c6a03cc1c5049a23fc03c808f0846118c052821f04be0edc8df8a9b06fe4e7c26081fd064e0a92047c1af00d2002c059808f004902ce034800b135a2f0c047c341114501e60e2824d0016223c00987e9011e108c23180a5043e3dec03c8e9d12a245a40d9408f801650ca013c9ad071d002e4468891001609340e28027081e023c010888f04e2044a005c24d038a009c20781ad0a06093c8088c3f016622440478c650c0e093464c850b2122194c650826706be09242b98bdd0f1a3ae4376827d05c6294c1d0881f0e0a002a059c88f04ed009e0478891004e223c6204027811e009c03480ed0465009e12681ad01da089413d8607011e0714848838506b2)))) (q (q (ReplayFast.packedGroup 6 0x35b4388807d044e0d74529866508663bac7284001913e42441f280010166005444f813304ee028c0138c0b00fa03b4219822b0e8a086c19980cb007a22e48af8a93151a183c3068e771d0239f46a28761034e30140b4403d8f4601f46b686b50d7a1afc01e802d025d009e3d1807d1ada009c219403d921222a2013c745066a001c20390fb14a62a7c25b8a93151a3014042820d040a39dc50589c901f60bcc0a940018166005444f807d01461f6410882770fc21f8c3e387a3026635b42198745004e0194115821b0666032c01e8a93151a26bc7408e7d14163514602860f0c1a069c2a98373086a08148d98000807b08ac10d890901360f6421987a3014601f46b68d1f117a0ff4016812f044222a468a8039064e136a016c43501960ccc3a2803d03ee26e4529802c80cb04cc03e8d6d18160a4419a902715262a341028a0b1392054a013c0a308661d1403e87d904221f843f187a3091635b445b86bf04f610d40138c0b0456086c19980cb069e42f4110812f007a07dc34889b9153e36bc8aa858e807b220c4bd8a2513823404016ca9f22aa30142a940278e8a001c5298a9f180a021433491b70b1d005644f8779014600540c3807d004e08443198a9714762a547708a931cee2a343ec86b9026635b40bb802d045e0b0c8208205007a089c08d81a31672187c560860f0c1a164c2ef894913c601940a787230bc6091a01ec1a1042210cc3d1822f0ef2061c03e8633151a272454a8ee1152639f43ec86b91ada1d1415185e901f6302c91f88cb04fd00b644f80a30266009c1088015016610cc03e87d90ef2061c3198a9302ee2a344f08a9514c63b8473b8d6d017235e492a8205005a089c01e849c805b01f43bc81870c662a4c73b8d79040a39f454a8ee10fb217a46e8925501721d142458a8d13c21ae46b687a3005a03f40c581110c0e36ec77f84cb141602d42b540fd830e01f435c87d90c662a4c73b8a951dc22a344f0848b0e8a02e46bc92551ba239f42f487a3005a066485e820502ee27246b6932b05ea03f420c8f930a9d03f63d1818700fa35b407d80fd181500b62f2814b09c200b207ec18700fa4cac15b821b0666457c307860d23b611cc1b940fb866a457c38785a10609009e44f877900fa00540c386b90146004c1ac826b15262a644958779086639dc0098255026637440c3807d0d72046c8af860d0c1e21146b681771a4e08143878593134a252412d822f05862b040a782dc802b227c00a83e4804704e4048907d07ea01cc0c880bc802b008c0d4889f00fa0b0c11790910ef204cc0518d6d004e0e140c584330e8a00545508a9f154e39f46b1892b2b5e0184328858f089620a48bc92b8802b1d14422920b16fa373c38a80fd002a158c7798cd5096e26845498a99041a08141888e7d1256129c250850d0d8a070c0b6860b0d82457a013c0230352227c3bc889f00fa0b0c11790910266028c059843301f60f640138255044e00240c28cd5096e0a7468b92e115262a341028e7d1a8a0214037c3f71ef9009e03e82c3045e04cc6b6802715422a7c55389af1d02358c495836713de3ec466484f70d6a1ae44a780bd0122242c10d82d5059e29d40374027908a08bc848807d24162df40138ef319aa12dc85e8a931532083473e892b010a154c4d0831105ba45940e5843b05aa4b4c0974027908a08bc848807d1ada1f8c3f080fd0de604e4048848106f61ad423582b1199201cc5498a9920fa39f4495843b05ee021401381dc81fb1f843f187c716fa482c46d88d5002a070c2c7880b086a018408a8a990bae24ac1ed406186ce27bc7d8844e8047227c1f2889f00c2062c1c290910ef2028c059813300fa35b4219874501f60f640118067044e00247568a9f1ac603f2033c3d90916019c5468d4511b210ec12f86b90c0e457c19982c880cf22e478186b502c5008e1ec8745091601f46b6825500462a346a288d90876019c12f86c30c0e39c4164402380fa1f843f187cf04aa0f643a28d6d1f6210d44cb802304360ccc065828f02d62a8454f8a0b0f5208140c7416ba4163cd42a940239f6209ec3f087e307b2211423180671542372c13886b92106008c45e40678fc21f8c21a87cf07b22114245920b0e2a154c0ce825f02f2019a07dc13300fa302c0b587cf103a03ea030c89f00c20f9215dc2b7033e17cc208400580fa001c54f88d9000a10ec0cf821a856f243420a92dc80cf09ec37986b90fc21f8c90587150772019c2c78a352b7109e651c8aa124161c5413c4061913e028c05980610865005e73b91cd0ec21d7c23d820509c21c3c0b68a0a8017002c00b42b38016124a156c00b078d0aae005879c8223002c088406d801601b20c2c00b030904ee005813a8553002c33d42a780160e0a0bac00b02e90a9600587b0853f002c57a429780160d5a149c00b090d0a3600582ee850f002c1f54285801625c2141c00b1461039600580e48503002c197427f80160c1a13ec00b1045099e005842684cb002c584424f80160992121c00b2785083e005829683c7002c55541bd80162baa0d4c00b041d068600581a882fb002c6284173801632b20acc00b187905160058c62826b002c403411d80163232030c00b21221de409981e31ada1d140308255044e002414e80fb01fa2a4c54a8a8d1cee39f45318d45167a1d8468c8f71010a) (q (ReplayFast.packedGroup 6 0x26bc73e8a0b1256399cad783390192111c2c74017913e062c05980151ada01f40518133045e0b0c422808d1816002403786070e060d7c21987450492026c00b40939816424403e86b5257a22f414b87ed05322a4c546880b104e20a43e08a0b1a8a27842af83390e2e236200bc249113e062c05980151ada01f40518133045e0b0c422808d1816002403786070e060d7c2198745002e04bc04f809303320cc42858a5723ae3c3c4ff8a3d0131027e66a84b3152610ec73b82a901de1d7a049c5fd00de1f1c04f809308ee214c154862309d613c424291dd02b602fa04fc7950bfa1f1c97d87e3049221144a88019013e059c13d873b134606240dd901b05b9005e0598015113e35b403e80a3026608bc1618845011a302c004806f08661d14048819900d61f1c6928cd501da059c00b8a9280d702cc052847701ea07448a5828d00d6217439d40a592a2093400c87bb013e42dc479409f848209ca048c5fd0f2a04c43d081e0805b227c00e818b016600546b6807d014604cc8488001045e0b0c422808d1816002403786070e0610cc3a28711010242f41058ef316b21f8404b86b5012219f433c802c812f22f45438a9309462a32048c89f01460004099807d045e02cc00a8d6d21220b0c422808d181610cc3a2801d0012020485e8ef30f8e01bc3888091239e00b2048c0b3239e00e40488951024d02060c5806f0c0e4244381835f086601f4161822f0266092404b80810137192c33e86791b9a04bc0cc8a3d0a16475c4ff8f0f013320a40e440978d6a4af414b87ed2b250206124818b00de181c381835f086608bc0998081025e473c0cc83310a16295c8eb8a3d13fe3c3c08682eb03910206048824d010102460e8873c8103048c00c406f87a60202004c89f086601f4161822f002a1c4409980a31ada09541138009030a03b425b835d1a2e04ec10289db14a62a7c0f5806e8103136404880430371007644f8d6d00fa028c0999091000208bc1618845011a302c00a80b30cca025c900801d217a3bcc3e3825512a207b200ecd6d00fa028c422808d18160204219871121d204bc04c8255044e002407684b706ba007468b813b040a2a7c2b380e0813319949008951049a4fec00c86410b9e3472040c66507a6190487483cb0102403204bc22f212201f46b6821b05aa1d3c7408de101ba355a046c335000e110c4ed8a9f11b2459446b87e513ae171c16f820b041a147a02bc46303b6029c1db8096809b434423182b70a36067a016c18b0332142c303870304161d1403e8d6d025e0cc402691d70dce3c3c32a80df104e29144fa8337236608248e68098805702cc11083d309b20ca402b8463076a12f40328803005a00aa032c4d9047e08f400c83bf01ce036a02bc2770165011e19483b519c6325c015837d097a074c016c10325ad0006245889f212200543888133014601f46b680b30002062c0168255044e03b41ae8a71153e011c108808d237a396c65a884b07a61c3440d85531342041c76d8a451a2608da023c89f026635b400a8711014601f4113835d153e011c00490aa808f005448480b3113e04cc6b68711014601f4113835d14a60f4c05791cf033100b644f8001212200b41f2403d9a8a372465a8512805b005448487a3113e062c09980a300fa02cc2198745007a015c60580650e06181c01686bd11722054549858b214d00b644f818b0166005405181330f462424219803d00ae302c032860700fa03b43a2848b1ada00b485e820b1ba22a3c25b8a45083235146948dc914f211ec8d091b1010a05b4415850d24cd00b644f818b0166005405181330f462424219803d00ae302c032870300fa03b46b682210652011c0978d2502ce0764210802d098a0ed410d406587a6058a02bc07d01da1d146b68335000e101c87d8a53153e12dc5498a8d2b5e02141028e77141627240e2875f0c12182c0cc84e50b36266c39794b0807b227c05184330e8a21143d1818b09160054099807d01661f1c3f187e1007a1c0c303805700ca011c85e820b013628345128253150e284410d83fd02821a8204dd0bd0416062c303870300fa35b419983370672086c231809f013605b423d84191a3e2a4c54689af23a227844128e66813f242495e8327083e0292023c89f0316181c0518745002a02cc1108329177a04bc198819923ae011c405821b08c608d2032c18b0c0e1c0c03e87e10fc61f1c21987450f46122c6b686b5116e1afc13d847b130a019485e820b069e086c04d816d1d62220a04dd0bd086624240c58d6d0a1a026c0cc8b17234e027c522812f06621b9a04dc909239d01961ec818b0c0e1c0c3a28d6d049208845de812f0662066401689ff0a16475c17481d51e1d015e30387030e8a04cc03e8d6d1816019419a81810d7e2db44138668807b227c03e80a30fc21f8c3a280150e2204cc05983d302c6302c19a800714a62a7cad78085013642f41058aa900ae409c4d588d9007a29e431787808137227c051807d026602cc00a83d302c6302c0038a53153e02143a295af13ee101c19a87e10fc61f1c3888329177a066476e850b10161e040c693b10bae17ec27c803d204e10243ae80c10a5e192c311403d80fa04cc6058407066a35b431a8f3b02de26ac4e48a7921da0a6c304860b03de115c1b94001913e424400080b3113e005405180278266) (ReplayFast.packedGroup 6 0x1d1401780290fe21c0c0d9402f87422ac490f838112120d0419481d30e220acc1ae81b708c62e5c3e38951046900a654f87f1013a2352013c909065200040108cbb0782076c67180b10bea1e2c059867d069a1d0c79f93b08047001401490910ef2062c1c28023025e095c08f813300020e64117839d217a10cc6b6807d004202cc0518745004e142c13084e914ae20a40178d63000e0184605858f04e207040bc402f942a294c54f863b1b3e236406e8229087600c2013c0a30e8a0e641178d6d00fa009c6058035044e09547568a9f1ac60c641a182a6804f1d1419a8007080e379c51b8a9f11b236bc34b812113ca2a4c2c88e77135e282c30585df040a1d941aa80c704f5008e0118029023d008e085800500520e140c58779086642440998d6d00fa000401080b301461d14013819904de142c0e7826100fe13a44058829007e013c131822f058642f41b4817101ae302c017802315422a7c73b89af1b9639f46b182331c32367c27b84351102182c3d481e9129e1032011c8d90876008a027c50b0ef2424403e800100420d7c24583ab049226b4605827102f2066c086403f938627142a9806115262a346e58d45034a18ea013c0a301660e140c58779212204cc6b6807d00020084291802704c608bc16190bd054205c4605803f044e3764756403f807e2a7c6b18cc90d6a1ae405e403f8e8a00044228b7d11b623646d7858f0ac610ec248802300c21ae43038a93151a2a5c50589e1147605b434f87230ac209a2013c52301461d140598779212204cc6b6807d0002008401389ad181600d41528227036e29da01ac48b0e8a0d7c422827100ce1ae430382590fc21f8c5468fb100c222f413c8343141500a600285bc804f1e541d24005800200840028029026642440f8811f0866028c000802121d204cc097839d217a02cc03e802700020e0401090e9016601341f7800714a602a40278034805300140008021007e43a40148051019201ec05f40c9800200848748029016602a405fc10f113902a633285fd04062ef40248143072616b4168813480a30004002802121d202a4028407b8bfa19b45de804902861dd41c940518002001401f802104720e0487483a1243e2e5401480b3172601343a283ef0566101c529889d00a22e2403d815f05ca392a03dc0010702008401f90e9009e00a4059804d0566294c1f783a1172a2e4c90f803592120ca40e9895121a214048068d9f0452087c13a8a4b006a2a542cc87c080a3199419489090406161c5de932b044a210c17f85ad01c900fe03d8020803b224c0284005800a00fc08f4005807e1de42199091026601f40008021070202cc0518745207604bc1ce8399217a08bc00e86f3000a02d40cc825d00fe073c05f82b725be025c06880cb044d02fe379807d0d7204bc0998d6d07de0a448328335080e4064549845508ae071c08b89af0aa610d41068354800b067c0028118803b04cc000812f073208bc1ce90bd0ef235b403e862500420d7c05a8199017e302c23182b7003a067c23e92e308ea0f2a05fc74500fe0cd4003840714a62a7c0428fa50b1e14244cc806115262a344d78a0b13924284253841d042a391406180b706aa0834a5840b5809255f201fc001007e02d4054c89301d1012628b851919c6067a01fc0a917920004010838d231a02a408580b507020d0485d803f188a05f4a8b8001071a122c4228c490d7201240038a9f1be230fc45f8809000e2a7c51b9019033a08ea024cdf117f900fe01f83290f1603e4324902919c6174c28d85cb10ea1fe40ab8048816b02cc05480bf016a000405980a900520e34010838107422e7c5c88b950de6032404b8463056e4b7c0cf822925de2e5c065c9510af63dac210801c81930e8490f8b91173e00a41c6802107de419421d889d033e192c12e85170c8102d605980a9016a02fe5e78f75170102d605980a900020e341d08b93173e2e445ca812d000200a431280210a461e5405a8463057502d63a283a11562487ca9c802106be0fbc159833514a62a7c042920b1f4a158c2c7850913e201845498a0b2142134425340a98002029e81d8020814b100c65d409f880e438a016c02d1791026e6f98c3e81331e242fe8683011a188402983bb0ba613cc6a9807303ae085a04bc0ff032d02362fe8124806724243c5832903a61f9c0d64001800204a2016c17d000e2ffa00ec463231a0542000c893113e000400a801d0152302a00ec89f00fa0074161822f0002004c0d583590266046c0c380a3002a02cc00389b9005a086c88d843d01ba355c0c585850c0e04bc0d18ce1089219f454684dd0182427c311402d913e01f4099800714a6028c000801500260d640d58433003a0b0c11782270236061c059802d03320584019818b0c0e142c0d18ce10892220c7298cdf151a165c27089cf041a08140a48146806723dc3da402d802606ac47b818700fa17f433c817b03161ce430386b503464aaa00ec25b0001005e9128046801319e409b4001913e0f9444f8001045e424409980a300fa35b42198745003a062c004821b05aa0ccc019874f0c123a0473e95af0fbd002644f9091000235b403e80a3026608bc1618845011a002400e818b08661d146058015016601bc3818607005a024c00b90bd04163bcc1168b590fc2025c35f827b08f606244a68aa1154e))) (q (q (ReplayFast.packedGroup 6 0x52c4184845d016e550c00688d30079000e001802500023d741334003800a227c010800906820e84001801f003600748d58c650c0e00c401a8c8e80631d143ec8095152622ec1a1834b1ca50076258826c8037227c00f8341003a001444f83410742000c00f80310496204c010846300121c4400080b314aa09f456b90ab0e06181c6f98aa1153e2a8c1498dcb1ac63b843e6805321b2347c06e863d0a02143c00d81b525c60c0c8c24031913e0084004918d009a03a200fc89f07420d040108009003e00c401991ab006b2e7c6328077013500ce0048005113e008400f8031000600040198607235630442b98c8f0e8a1f6404f4033a3560a1a018d0e9074246ac5cf401f8006227c1d0839f06820014010835f0012122c409801f006600d45298a71153e227446a88e70e0e1c2427f8c0100ee22fc6168553134200dc2948030806f0ae4083884e806b0d0400382b300ee1ee2019c81306be077c0038a53153e227446a88bf0e0e192c38486410a0200c200fc24b11a20e841cf802106be00040598b93014e00ca001c89f07420d040108009030e000c5cf90e9003e01dc145401f8012227c010801f0682118c1c080b307a600b403292de8007227c010801f068200141c080030496007400480b3190e00b61e980279c6e02f200fc187113e0e841cf800500420d7c004801f182215cc5778b9f000e294c44e90e918ca314c44984fd0e8a1f6487d8a93152a39dc50580b91af218a4304860b040a0f3c6cf401f830e227c1cf800500420d7c00480010006204c0138033006a007c386870b113a18ac01b8a53153e1e0c3be88d705ce00b201bc3410042001c1598077006d007e40988d5003e2a7a01ac3410042000427f8c5d03b601dc44e8c410c960f4c18a873b0086017c3004033902643cc143800714a62a7c44e88d5117e00a465a862b00631e0c3be802d83e61072013c34100420024874889d0c961904024900d062a0c9200fc8930059003e1ea80770361001644e800117ae005c004889f004246ac0008009113e00845eb83a11732009c05980a718be194c61c80a103b6192c28882070f9a014c6498c890e8a2b8c65380050c0e003c2468463005e28941a28343003d00be303870301ba285454f863d029a14042a2801b02ca4ff200fc0011b0e358c7ec93db0022131c00f955a801f181c3818745066a06045b68a0b104e1a5c54990fb1a3e09ea002c00100122f5c44f83a11732076c010864b004e02cc0538c5f0ca630e428880c10142081c02983890702003c23183fb25c60b14002402b87a6543446a8043101607ea007c001194e30e46498c890e8a02cc5eb800905560a0c19a800714a62a7cad780850052158c4df802b001e08141aa89b114961d84817876280570f4c1248c93094e107428080f10036010c21f807280531c3422b88d8804f01dc6268c392076194c62f4023947e487a004c0090046086444f40238012064c0048ddb00122274325825d0092190200bc341113d00260048fcd0012005c07583410082176200bc009135a227c1a08245178500260fc80090b7a004e23783c9205100262de80090176408a004c00106d6093c44e80690cb202ec1494005837e4ff2000c001004200140c38013004a01b400b88f700120ab408083f9045e089c12a8c0b07321d3409793310316181c4328a8d19a9005e000801700120e3408f4017800a0094009818700020084059901100120e34156822f0156046c1cc8a93025e40ec852818a8013000401083ff000b00040108381004600a40998027025e0e741cc90bd045e0ca44848005006601743c584df12121fe407281d919c602c42624005804600a40998001004e04bc1cc822f12120e7485e8005031610cc848807d0042028c3a2800903320cc400b8227015e0ecc529802b000e0fba00bc0a300020e0448480210652074c0c5813300fa254400b80071816118c01787eb0469005e28580b3121200040108a1514a62d046cf83d30452010c0234009816604cc000812f073208bc484839d217a062c6b6807d00420e040fe8587177a19e4004822707de0cd4203801702461ad41e982cd0c0e1c0c21d8488802f00041c0890900420ca40e98016804f00a408f8029026600040138263217a00140c590911ada01f40118711004202cc0518035033200c411380af06ba294a018c029086600140c580010042008c099802704c642f405980350332142c05187450cfa01f4161822f21220d7c0188c0b010201bc30387030126295c03587c719aa06dc2598a9314a6112c226892d083a367a018c7450cfa110c19a800702e22db4529870d0e160f4c18a84a7216e07940f381ae804f009c014811e804f008c0ed802712120014014818b212204cc03e800100420e0405980a30cfa015c605800714a6563c0cc8b17007202bc1b7813f035a034c6924029806200140148bcb1f1e2e02018c029000a2f2c0118001004200c47e8803f01324dba01fc00100623f4401480051796008c01080b3021200d633e808d0f2a078436d8090806300a40118005179637ccac78bc68053008c002800107420d040808027172a2e7c00083a1068204040138b8d12120ca40108381005200cc02e815f103a00bc1598a53153e370c8d48b89087603945de402f88c6016a014c00107420d040808027171a242401080b31726) (ReplayFast.packedGroup 6 0x5a002c001112a227c006801d0002001444b800d23d50016000800f112e43a4aac8001112e05f444e8001000a003c0058897001a30546268bff00222a4c54a8a8d1cee39f45318db9188e000444b90e917fe003460a8401000a31240058c4d030e04ac1af8249113e0e0419e80ad0fb21d146bc925505460cfc10084dd0032312c494852b03aa15a406240198002014c341836f21d2225c06c80190be20bec28085150f0208a4109805903fd003e16d80032a31003600088950002001400d889f003e3e5c006802307fe227444b800e8047003400f812c801b001400d889f003e3e5c8d58001113e006c00f80051f2e356402a800d113a192c034831b01fe0eb499580712665003600685bc803f006c002889f0006008c8d5801e8047000c00d889f003e00040028d5901f216f200dc89f0046006c0008045004a000c0029519001e2272012c001008a000c00280a52a31008e0118003002a0004002831f1ab2227c1c0846f1d4e386c24a4023800200146ac80f9235616f200ec003003900865d583a91715007ea8d8baa800b000444a80050027000c1324005800a004c44f800327d1004e00280130006547200ed4e31829004e0028003003a00040098003000e0334aac4013800a001c0018012803b227c00bc1cd1829004e44f8c15074e0652003c003010e2272002c007002e000400288972ab2563c0094017800a000c00ac2951139001600080131212227c1c08015000a3e5c57e82af0ce2076c58b813d01ee0d6c19084c509860ff4216843b00ea2642002c00500250056009889f0702005400b801b80062f941ca8b8a802f000425c856e802b004c00190e9113e0e04194890903a610540828014800b000c8748005002b0c9444e4013913a004c000800300f1004e0008897011d003e192800f281d00462a18c46801f076c079400d800223e4237921b1ab23b9407f8d712449002644a8000800f000c0be4005800219b490083ad0c81000e44b80018012044c0028025000e002410d8333086600041088003045e01f40c3800d0316181c1e18745115500364498005004a001c004821b066610cc000821100fa000c161822f1ada0e440c380150146355c3a287d919ae03745498a951d0239f48208a0b1dc23784102860f0c1a17a42ef804a800f00140128009000e003c1c08003045e0e640978011001a044a008c47906f223a407a8a26801f00240078112800f00140c38009000e062c3038433004a0004113811b00da14b4107400f800a061c00480070316181c2198001042201f400182c3045e35b4012800d08f2224c05187450fb2087466b82a3198a2a4c4dc8a53141641040bb88e90672202c214400d801201f4001822f000208442198007000a061c0c586071816009419a80ad0785001e0048113000600241178005004a001c1cc903b025d001e00484330002084403e8003058608bc6b68005004a061c0068155181640ec003812f13b6003c0bf822702ea083c111874d101a0a2454a80c3018e298c01d400f8cca19046ab80ff00020364513801911d216cc2e7843b1126022c2c481e2801b224c00a4009800a000c1184005801e00140018d46800b0004002889304cd00160c180038006047c00180090042001400091ab07c9001600181131126000c3bc807d000a061c21980010012084409980a30e8a1f6431988af036e2a341a28a71001a062c3038a78801b000c09980a3000208440c3807d086622bc10590bd04021f64059800900420e0400980110332003406a4011801202d4010400f8002047c1f2400980060024089400d8606391a004c893000610cc0028001042204cc0598015014600242588c0a801301f43ec8745030e35b419a8007080e2854529800d0316181c7298a0b19c2220c1068a9309ba165c4da88c106a21ad479d80c1089e188c33c867d033200240ae8edc801b1d4c332864110de089a004c18b025e0cc407140058006044c001800111260f92001c003211e008c001908f002e000c04480030166227c05381450036000c00090ef01660024847889f014e0514002802123560a7c0b9800d023a0f240fa81bd113a003c5298a9f050218ac46a400f8a461d1401080b30002361c51283450ec2090c3ed802d00221434269400580062edc0078005028a00240fc8077003737cc0ac400f800600140a283c90012076c059889f0042003c47d82b4801f07d408e8745211e0cd400090ef053e05cc0068e89113a3fbc3158a531b45003608e81f5113a18a43138e14800b002487481f88007002444f8021000600148d58c98800b000c004889f00422f4c1a083a1172a43a4002800f113900160018009113e00845e9834107422e548748c5b0702001400080b3190a1f64006801b003a37cc61a401d88c619f48748c5b03b62f4c56d871100021f3402985110142081c0178d6306ba22ec64883fd1ef64c740b280ce8037118c874835f09160f4c01383d309b20f643ec8c5b15b61c44648885b06ba29c454f884b196a00ac9c3881b0e1a20aa006c005000632143ec8009113e2f4c1d08b95016619f4010834121d2316c0ed839f0e22122c6038285066a001ca108a71153e2a4c546889d1be632d488180291cee26bc4e483d50aa6020c2b1858f0f9a14444d08a03133e27c406e80c106aa0834102810710a2212c2f3880f00c6)) (q (ReplayFast.packedGroup 2 0x6c00093c100062274002800b1c6e025c000831b020a0c92000c01f00060ec4002800700da11e400084be800f0024003801280030944000400b875e0002003c003000e007ca8e4007800e0034000800b0002225c8749558801b001c00080cd0015001e00380010017007c44b91ea800b227c00680050006) (ReplayFast.packedGroup 0 0x2000c0894001800a000c0008021113d00160008003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  intro h42 h52 h58 h59 h61 h64 h111 h115 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3670,Z845,Z845⟩,⟨Z1485,Z4080,Z1485,Z1485⟩,Z2060⟩,⟨⟨(R u7 Z297 7),(R u57 Z2928 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3840,Z1004,Z1004⟩,⟨Z1579,Z4145,Z1579,Z1579⟩,Z2266⟩,⟨⟨Z521,Z3306,Z521,Z521⟩,⟨Z1158,Z3947,Z1158,Z1158⟩,Z1746,Z2393⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4016,Z1375,Z1375⟩,(R Z1900 u69 69),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2819,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3726,Z892,Z892⟩,⟨Z1510,Z4097,Z1510,Z1510⟩,(R u122 Z2163 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3883,Z1048,Z1048⟩,⟨(R Z1613 u64 64),Z4161,(R Z1613 u64 64),(R Z1613 u64 64)⟩,(R Z2299 u61 61)⟩,⟨⟨Z552,Z3327,Z552,Z552⟩,⟨Z1198,Z3964,Z1198,Z1198⟩,(R Z1798 u115 115),(R Z2458 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3545,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1391,Z4032,Z1391,Z1391⟩,(R u70 Z1940 70),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2857 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z3773,Z935,Z935⟩,⟨Z1537,(R Z4113 u42 42),Z1537,Z1537⟩,(R (R (R Z2217 u105 105) u111 111) u123 123)⟩,⟨⟨Z421,(R (R Z3183 u58 58) u61 61),Z421,Z421⟩,⟨(R u70 Z1086 70),Z3912,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1637,Z2343⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨Z1269,Z3980,Z1269,Z1269⟩,Z1833,(R Z2486 u111 111)⟩,⟨⟨Z746,Z3579,Z746,Z746⟩,⟨Z1412,Z4048,Z1412,Z1412⟩,(R u7 Z1974 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2896,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3805,Z984,Z984⟩,⟨Z1560,Z4129,Z1560,Z1560⟩,(R Z2247 u42 42)⟩,⟨⟨Z480,(R (R Z3259 u123 123) u125 125),Z480,Z480⟩,⟨(R u7 Z1122 7),Z3930,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1696,Z2372⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨Z1327,Z3998,Z1327,Z1327⟩,Z1857,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z789,Z3620,Z789,Z789⟩,⟨Z1445,Z4064,Z1445,Z1445⟩,Z2023,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2805,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z858,Z3696,Z858,Z858⟩,⟨Z1490,Z4085,Z1490,Z1490⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z303 71),(R u122 (R u121 Z2975 121) 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3866,Z1022,Z1022⟩,⟨Z1586,Z4149,Z1586,Z1586⟩,Z2271⟩,⟨⟨Z526,Z3310,Z526,Z526⟩,⟨Z1176,Z3951,Z1176,Z1176⟩,Z1752,Z2398⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1379,Z4020,Z1379,Z1379⟩,Z1905,Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3737,Z898,Z898⟩,⟨Z1516,Z4101,Z1516,Z1516⟩,Z2172⟩,⟨⟨Z368,(R u122 Z3090 122),Z368,Z368⟩,⟨(R Z1056 u69 69),Z3896,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1620,Z4165,Z1620,Z1620⟩,Z2311⟩,⟨⟨Z559,Z3335,Z559,Z559⟩,⟨Z1207,(R Z3968 u115 115),Z1207,Z1207⟩,Z1804,Z2472⟩,⟨⟨(R u7 Z706 7),Z3551,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4036,Z1395,Z1395⟩,(R u70 Z1947 70),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2880 u52 52) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3778,Z951,Z951⟩,⟨Z1541,(R (R Z4117 u42 42) u115 115),Z1541,Z1541⟩,(R (R (R Z2222 u105 105) u111 111) u123 123)⟩,⟨⟨(R Z443 u42 42),(R u122 Z3197 122),(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1095 70),Z3916,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z596,Z3412,Z596,Z596⟩,⟨Z1275,Z3985,Z1275,Z1275⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨Z755,Z3589,Z755,Z755⟩,⟨Z1418,(R Z4052 u42 42),Z1418,Z1418⟩,(R u71 Z1988 71),Z2754⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2900,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3817,Z990,Z990⟩,⟨Z1564,Z4133,Z1564,Z1564⟩,Z2252⟩,⟨⟨Z493,(R (R (R Z3263 u111 111) u123 123) u125 125),Z493,Z493⟩,⟨(R u7 Z1129 7),Z3934,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1720,Z2379⟩,⟨⟨(R u6 Z635 6),Z3456,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1339,Z4002,Z1339,Z1339⟩,Z1869,(R u122 Z2578 122)⟩,⟨⟨(R u1 Z795 1),Z3639,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1456,Z4068,Z1456,Z1456⟩,Z2034,Z2781⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3706,Z868,Z868⟩,⟨Z1494,Z4089,Z1494,Z1494⟩,(R Z2086 u42 42)⟩,⟨⟨(R u71 Z311 71),(R u122 (R u121 Z2979 121) 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3875,Z1032,Z1032⟩,⟨Z1593,(R Z4153 u115 115),Z1593,Z1593⟩,Z2277⟩,⟨⟨Z530,Z3316,Z530,Z530⟩,⟨Z1186,Z3955,Z1186,Z1186⟩,Z1768,Z2435⟩,⟨⟨(R u70 Z679 70),Z3510,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1383,Z4024,Z1383,Z1383⟩,(R u6 Z1918 6),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2836,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z909,Z3756,Z909,Z909⟩,⟨Z1523,Z4105,Z1523,Z1523⟩,Z2183⟩,⟨⟨(R u1 Z377 1),Z3096,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z3903,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1626,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z567,Z3372,Z567,Z567⟩,⟨Z1214,Z3972,Z1214,Z1214⟩,Z1821,Z2477⟩,⟨⟨(R u71 Z720 71),Z3568,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1404,Z4040,Z1404,Z1404⟩,Z1952,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z164,(R (R Z2885 u52 52) u64 64),Z164,Z164⟩,⟨Z962,Z3784,Z962,Z962⟩,⟨Z1546,(R Z4121 u42 42),Z1546,Z1546⟩,Z2230⟩,⟨⟨Z459,Z3211,Z459,Z459⟩,⟨(R u70 Z1102 70),Z3920,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1655 1),Z2361⟩,⟨⟨Z609,Z3422,Z609,Z609⟩,⟨(R Z1292 u58 58),Z3990,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1844,(R u57 Z2503 57)⟩,⟨⟨Z772,Z3602,Z772,Z772⟩,⟨Z1423,Z4056,Z1423,Z1423⟩,(R u71 Z2000 71),Z2759⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2906,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3827,Z995,Z995⟩,⟨Z1569,Z4137,Z1569,Z1569⟩,Z2256⟩,⟨⟨Z503,Z3295,Z503,Z503⟩,⟨(R u71 Z1144 71),Z3938,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1730,Z2384⟩,⟨⟨(R u6 Z644 6),Z3470,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1348 u59 59),Z4008,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1881,Z2583⟩,⟨⟨(R u1 Z806 1),Z3645,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1475 u89 89),Z4072,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2042,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3721,Z876,Z876⟩,⟨Z1500,Z4093,Z1500,Z1500⟩,(R u122 Z2157 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z2998 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3879,Z1039,Z1039⟩,⟨(R Z1609 u64 64),(R Z4157 u115 115),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2285⟩,⟨⟨Z542,Z3320,Z542,Z542⟩,⟨Z1191,Z3959,Z1191,Z1191⟩,Z1777,Z2440⟩,⟨⟨(R u7 Z691 7),Z3519,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1387,Z4028,Z1387,Z1387⟩,(R u6 Z1924 6),(R Z2694 u115 115)⟩⟩,⟨⟨⟨Z88,Z2847,Z88,Z88⟩,⟨Z924,Z3760,Z924,Z924⟩,⟨Z1533,Z4109,Z1533,Z1533⟩,(R Z2194 u59 59)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3907,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1633,Z2332⟩,⟨⟨Z576,Z3378,Z576,Z576⟩,⟨(R u57 Z1226 57),Z3976,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1826,(R Z2482 u111 111)⟩,⟨⟨(R Z735 u111 111),Z3574,(R Z735 u111 111),(R Z735 u111 111)⟩,⟨Z1408,Z4044,Z1408,Z1408⟩,(R u7 Z1967 7),Z2742⟩⟩,⟨⟨⟨Z190,Z2891,Z190,Z190⟩,⟨(R Z976 u52 52),Z3791,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1552,Z4125,Z1552,Z1552⟩,Z2240⟩,⟨⟨Z469,(R (R (R Z3234 u59 59) u61 61) u64 64),Z469,Z469⟩,⟨(R u7 Z1113 7),Z3926,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1679 65),Z2366⟩,⟨⟨Z616,Z3432,Z616,Z616⟩,⟨(R u122 Z1308 122),(R Z3994 u42 42),(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1849,Z2541⟩,⟨⟨Z781,Z3614,Z781,Z781⟩,⟨Z1428,Z4060,Z1428,Z1428⟩,Z2016,Z2764⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2910,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3833,Z1000,Z1000⟩,⟨Z1573,(R Z4141 u115 115),Z1573,Z1573⟩,Z2260⟩,⟨⟨Z510,Z3299,Z510,Z510⟩,⟨(R u71 Z1152 71),Z3943,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1742,Z2388⟩,⟨⟨(R u6 Z651 6),Z3481,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4012,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1889,Z2606⟩,⟨⟨(R u65 Z821 65),Z3654,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4076,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2049,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3689,Z847,Z847⟩,⟨Z1486,Z4082,Z1486,Z1486⟩,Z2061⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3841,Z1013,Z1013⟩,⟨Z1581,Z4146,Z1581,Z1581⟩,Z2267⟩,⟨⟨Z522,Z3307,Z522,Z522⟩,⟨Z1163,Z3948,Z1163,Z1163⟩,Z1748,Z2394⟩,⟨⟨(R u70 Z667 70),Z3496,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1376,Z4017,Z1376,Z1376⟩,(R Z1901 u69 69),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3727,Z895,Z895⟩,⟨Z1511,Z4098,Z1511,Z1511⟩,(R Z2165 u105 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3884,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1615,Z4162,Z1615,Z1615⟩,(R Z2300 u61 61)⟩,⟨⟨Z553,Z3328,Z553,Z553⟩,⟨Z1200,Z3965,Z1200,Z1200⟩,Z1799,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3546,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1392,Z4033,Z1392,Z1392⟩,(R u70 Z1941 70),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2858 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u115 115),Z3774,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1538,(R Z4114 u42 42),Z1538,Z1538⟩,(R (R (R Z2219 u105 105) u111 111) u123 123)⟩,⟨⟨Z424,(R (R Z3184 u58 58) u64 64),Z424,Z424⟩,⟨(R u70 Z1089 70),Z3913,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1638,Z2345⟩,⟨⟨Z583,Z3386,Z583,Z583⟩,⟨Z1270,Z3981,Z1270,Z1270⟩,Z1835,Z2487⟩,⟨⟨Z749,Z3581,Z749,Z749⟩,⟨Z1414,Z4049,Z1414,Z1414⟩,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2897,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z985,Z3806,Z985,Z985⟩,⟨Z1561,Z4130,Z1561,Z1561⟩,(R Z2249 u42 42)⟩,⟨⟨Z481,(R (R (R Z3260 u111 111) u123 123) u125 125),Z481,Z481⟩,⟨(R u7 Z1124 7),Z3931,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1699,Z2374⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1328,Z3999,Z1328,Z1328⟩,Z1858,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z790,Z3632,Z790,Z790⟩,⟨(R Z1450 u61 61),Z4065,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2025,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3697,Z860,Z860⟩,⟨Z1491,Z4086,Z1491,Z1491⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z308 71),(R u122 (R u121 Z2976 121) 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3868,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1587,Z4150,Z1587,Z1587⟩,Z2273⟩,⟨⟨Z527,Z3311,Z527,Z527⟩,⟨Z1178,Z3952,Z1178,Z1178⟩,Z1754,Z2399⟩,⟨⟨(R u70 Z674 70),Z3506,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1380,(R Z4021 u42 42),Z1380,Z1380⟩,(R u6 Z1912 6),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2829,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3739,Z902,Z902⟩,⟨Z1518,(R Z4102 u42 42),Z1518,Z1518⟩,Z2175⟩,⟨⟨(R u1 Z370 1),(R u122 Z3091 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3897,Z1057,Z1057⟩,⟨Z1621,Z4166,Z1621,Z1621⟩,(R (R (R Z2323 u105 105) u111 111) u125 125)⟩,⟨⟨Z560,Z3339,Z560,Z560⟩,⟨Z1210,Z3969,Z1210,Z1210⟩,Z1810,Z2473⟩,⟨⟨Z709,Z3563,Z709,Z709⟩,⟨Z1400,(R Z4037 u42 42),Z1400,Z1400⟩,(R u70 Z1949 70),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z141,(R (R Z2881 u52 52) u64 64),Z141,Z141⟩,⟨Z952,Z3780,Z952,Z952⟩,⟨Z1543,(R Z4118 u42 42),Z1543,Z1543⟩,Z2223⟩,⟨⟨Z448,Z3198,Z448,Z448⟩,⟨(R u70 Z1097 70),(R Z3917 u42 42),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨Z599,Z3413,Z599,Z599⟩,⟨Z1280,Z3986,Z1280,Z1280⟩,Z1841,(R u57 Z2497 57)⟩,⟨⟨Z758,Z3591,Z758,Z758⟩,⟨Z1419,Z4053,Z1419,Z1419⟩,(R u71 Z1991 71),Z2755⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2902,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z991,Z3823,Z991,Z991⟩,⟨Z1565,(R Z4134 u115 115),Z1565,Z1565⟩,Z2253⟩,⟨⟨Z495,Z3292,Z495,Z495⟩,⟨(R u7 Z1130 7),Z3935,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1721,Z2380⟩,⟨⟨(R u6 Z638 6),Z3458,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1344 u59 59),(R Z4003 u115 115),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨(R u1 Z798 1),Z3641,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1457,Z4069,Z1457,Z1457⟩,Z2035,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3716,Z872,Z872⟩,⟨Z1496,Z4090,Z1496,Z1496⟩,Z2154⟩,⟨⟨(R u71 Z312 71),(R u122 (R u121 Z2980 121) 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3876,Z1034,Z1034⟩,⟨Z1595,(R Z4154 u115 115),Z1595,Z1595⟩,Z2278⟩,⟨⟨Z532,Z3317,Z532,Z532⟩,⟨Z1187,Z3956,Z1187,Z1187⟩,Z1769,Z2436⟩,⟨⟨Z682,Z3512,Z682,Z682⟩,⟨Z1384,Z4025,Z1384,Z1384⟩,(R u6 Z1920 6),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2840,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3757,Z913,Z913⟩,⟨Z1529,Z4106,Z1529,Z1529⟩,Z2185⟩,⟨⟨(R u1 Z379 1),(R Z3103 u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3904,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1628,(R (R (R Z2328 u105 105) u111 111) u125 125)⟩,⟨⟨Z570,Z3373,Z570,Z570⟩,⟨(R u57 Z1220 57),Z3973,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1823 u52 52),Z2479⟩,⟨⟨(R u71 Z723 71),Z3569,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,Z4041,Z1405,Z1405⟩,Z1958,Z2729⟩⟩,⟨⟨⟨Z187,Z2887,Z187,Z187⟩,⟨(R Z973 u52 52),Z3786,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1547,(R Z4122 u42 42),Z1547,Z1547⟩,Z2231⟩,⟨⟨Z460,Z3231,Z460,Z460⟩,⟨(R u70 Z1103 70),Z3923,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1659 1),Z2362⟩,⟨⟨Z610,Z3424,Z610,Z610⟩,⟨(R Z1293 u58 58),Z3991,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨Z775,Z3610,Z775,Z775⟩,⟨Z1424,(R Z4057 u115 115),Z1424,Z1424⟩,(R u71 Z2003 71),Z2760⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2907,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z3828,Z996,Z996⟩,⟨Z1570,Z4138,Z1570,Z1570⟩,Z2257⟩,⟨⟨Z504,Z3296,Z504,Z504⟩,⟨(R u71 Z1146 71),Z3939,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1731,Z2385⟩,⟨⟨(R u6 Z647 6),Z3472,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,Z4009,Z1354,Z1354⟩,Z1883,(R u122 Z2584 122)⟩,⟨⟨(R u1 Z808 1),Z3651,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4073,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2043,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2815,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3722,Z878,Z878⟩,⟨Z1505,Z4094,Z1505,Z1505⟩,(R u122 Z2160 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3052,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3880,Z1041,Z1041⟩,⟨(R Z1610 u64 64),Z4158,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2287⟩,⟨⟨Z543,Z3321,Z543,Z543⟩,⟨Z1193,Z3960,Z1193,Z1193⟩,Z1783,Z2444⟩,⟨⟨(R u7 Z694 7),Z3521,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z4029,Z1388,Z1388⟩,(R u6 Z1925 6),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2853 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3762,Z925,Z925⟩,⟨Z1534,Z4110,Z1534,Z1534⟩,(R Z2195 u59 59)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3908,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1634,Z2333⟩,⟨⟨Z577,Z3380,Z577,Z577⟩,⟨(R u57 Z1229 57),Z3977,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1827,(R Z2483 u111 111)⟩,⟨⟨Z739,Z3575,Z739,Z739⟩,⟨Z1409,Z4045,Z1409,Z1409⟩,(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2892,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z3792,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1553,(R Z4126 u115 115),Z1553,Z1553⟩,Z2241⟩,⟨⟨Z472,(R (R Z3236 u59 59) u64 64),Z472,Z472⟩,⟨(R u7 Z1116 7),(R Z3927 u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1687 u105 105) u113 113),Z2368⟩,⟨⟨Z618,Z3433,Z618,Z618⟩,⟨(R u122 Z1315 122),Z3995,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1850,Z2548⟩,⟨⟨Z784,Z3615,Z784,Z784⟩,⟨Z1433,Z4061,Z1433,Z1433⟩,Z2017,Z2765⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2911,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z3835,Z1001,Z1001⟩,⟨Z1575,Z4142,Z1575,Z1575⟩,Z2261⟩,⟨⟨Z513,Z3300,Z513,Z513⟩,⟨(R u71 Z1153 71),Z3944,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1743,Z2389⟩,⟨⟨(R u6 Z653 6),Z3486,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4013,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1890,Z2607⟩,⟨⟨(R u65 Z824 65),Z3661,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4077,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2051,Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2802,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z854,Z3690,Z854,Z854⟩,⟨Z1487,Z4083,Z1487,Z1487⟩,Z2062⟩,⟨⟨(R u71 Z301 71),(R u122 (R u121 Z2973 121) 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1017,Z3854,Z1017,Z1017⟩,⟨Z1584,(R Z4147 u115 115),Z1584,Z1584⟩,Z2268⟩,⟨⟨Z524,Z3308,Z524,Z524⟩,⟨Z1170,Z3949,Z1170,Z1170⟩,Z1749,Z2395⟩,⟨⟨(R u70 Z668 70),Z3500,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1377,Z4018,Z1377,Z1377⟩,(R Z1902 u69 69),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3733,Z896,Z896⟩,⟨Z1512,Z4099,Z1512,Z1512⟩,Z2170⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3885,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1617,Z4163,Z1617,Z1617⟩,(R Z2301 u61 61)⟩,⟨⟨Z554,Z3331,Z554,Z554⟩,⟨Z1202,Z3966,Z1202,Z1202⟩,Z1800,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z703 7),Z3547,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4034,Z1393,Z1393⟩,(R u70 Z1944 70),Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u115 115),Z3775,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1539,(R Z4115 u42 42),Z1539,Z1539⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z427,(R u122 Z3195 122),Z427,Z427⟩,⟨(R u70 Z1091 70),Z3914,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1639,(R Z2351 u42 42)⟩,⟨⟨Z584,Z3388,Z584,Z584⟩,⟨Z1271,Z3983,Z1271,Z1271⟩,Z1837,(R u57 Z2490 57)⟩,⟨⟨Z751,Z3582,Z751,Z751⟩,⟨Z1415,Z4050,Z1415,Z1415⟩,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2898,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3809,Z986,Z986⟩,⟨Z1562,Z4131,Z1562,Z1562⟩,Z2250⟩,⟨⟨Z484,(R (R Z3261 u111 111) u125 125),Z484,Z484⟩,⟨(R u7 Z1126 7),Z3932,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1705,Z2376⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1330,Z4000,Z1330,Z1330⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨Z791,Z3633,Z791,Z791⟩,⟨(R Z1451 u61 61),(R Z4066 u42 42),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2028,Z2776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2807,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3701,Z863,Z863⟩,⟨Z1492,Z4087,Z1492,Z1492⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z309 71),(R u122 (R u121 Z2977 121) 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3873,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1589,Z4151,Z1589,Z1589⟩,Z2275⟩,⟨⟨Z528,Z3312,Z528,Z528⟩,⟨Z1181,Z3953,Z1181,Z1181⟩,Z1760,Z2401⟩,⟨⟨(R u70 Z676 70),Z3508,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1381,Z4022,Z1381,Z1381⟩,(R u6 Z1914 6),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2834,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3742,Z905,Z905⟩,⟨Z1519,Z4103,Z1519,Z1519⟩,Z2179⟩,⟨⟨(R u1 Z373 1),(R u122 Z3094 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3899,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1622,Z4167,Z1622,Z1622⟩,(R (R Z2324 u105 105) u111 111)⟩,⟨⟨Z563,Z3341,Z563,Z563⟩,⟨Z1212,Z3970,Z1212,Z1212⟩,Z1812,Z2474⟩,⟨⟨(R u71 Z714 71),Z3564,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1402,Z4038,Z1402,Z1402⟩,(R u70 Z1950 70),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z161,(R Z2883 u64 64),Z161,Z161⟩,⟨Z953,Z3782,Z953,Z953⟩,⟨Z1544,(R Z4119 u42 42),Z1544,Z1544⟩,Z2228⟩,⟨⟨Z450,(R u122 Z3201 122),Z450,Z450⟩,⟨(R u70 Z1099 70),(R Z3918 u42 42),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1649 1),Z2359⟩,⟨⟨(R Z601 u5 5),Z3415,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1286,Z3987,Z1286,Z1286⟩,Z1842,(R u57 Z2499 57)⟩,⟨⟨Z760,Z3593,Z760,Z760⟩,⟨Z1420,Z4054,Z1420,Z1420⟩,(R u71 Z1994 71),Z2757⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2903,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3824,Z992,Z992⟩,⟨Z1566,Z4135,Z1566,Z1566⟩,Z2254⟩,⟨⟨Z496,Z3293,Z496,Z496⟩,⟨(R u71 Z1139 71),Z3936,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,Z2381⟩,⟨⟨(R u6 Z641 6),Z3467,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1345 u59 59),(R Z4004 u115 115),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1875 u5 5),(R u122 Z2581 122)⟩,⟨⟨(R u1 Z802 1),Z3642,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1462,Z4070,Z1462,Z1462⟩,Z2038,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2812,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3718,Z873,Z873⟩,⟨Z1497,(R Z4091 u42 42),Z1497,Z1497⟩,(R u122 Z2155 122)⟩,⟨⟨(R u71 Z313 71),(R u122 (R u121 Z2981 121) 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3877,Z1035,Z1035⟩,⟨Z1598,(R Z4155 u115 115),Z1598,Z1598⟩,Z2280⟩,⟨⟨Z537,Z3318,Z537,Z537⟩,⟨Z1189,(R Z3957 u42 42),Z1189,Z1189⟩,Z1773,Z2437⟩,⟨⟨Z686,Z3515,Z686,Z686⟩,⟨Z1385,(R Z4026 u115 115),Z1385,Z1385⟩,(R u6 Z1921 6),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2841,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3758,Z916,Z916⟩,⟨Z1530,(R Z4107 u115 115),Z1530,Z1530⟩,(R Z2191 u59 59)⟩,⟨⟨(R u1 Z385 1),Z3158,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z3905,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1629,Z2329⟩,⟨⟨Z574,Z3375,Z574,Z574⟩,⟨(R u57 Z1223 57),Z3974,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1824 u52 52),Z2480⟩,⟨⟨(R u71 Z726 71),Z3570,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1406,(R Z4042 u115 115),Z1406,Z1406⟩,(R u7 Z1962 7),Z2730⟩⟩,⟨⟨⟨Z188,Z2888,Z188,Z188⟩,⟨(R Z974 u52 52),Z3787,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨Z1549,Z4123,Z1549,Z1549⟩,Z2232⟩,⟨⟨Z463,(R (R (R Z3232 u59 59) u61 61) u64 64),Z463,Z463⟩,⟨Z1105,Z3924,Z1105,Z1105⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨(R Z1294 u58 58),Z3992,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1847,(R u57 Z2506 57)⟩,⟨⟨Z777,Z3611,Z777,Z777⟩,⟨Z1425,Z4058,Z1425,Z1425⟩,(R Z2005 u111 111),Z2761⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2908,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3829,Z998,Z998⟩,⟨Z1571,Z4139,Z1571,Z1571⟩,Z2258⟩,⟨⟨Z506,Z3297,Z506,Z506⟩,⟨(R u71 Z1148 71),Z3941,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1733,Z2386⟩,⟨⟨(R u6 Z648 6),Z3477,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1365,Z4010,Z1365,Z1365⟩,Z1884,Z2586⟩,⟨⟨(R u1 Z811 1),Z3652,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4074,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2045,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3724,Z882,Z882⟩,⟨Z1508,Z4095,Z1508,Z1508⟩,Z2161⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3881,Z1043,Z1043⟩,⟨(R Z1611 u64 64),Z4159,(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2289⟩,⟨⟨Z550,Z3323,Z550,Z550⟩,⟨Z1194,Z3961,Z1194,Z1194⟩,(R Z1795 u115 115),Z2446⟩,⟨⟨(R u7 Z695 7),Z3522,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z4030,Z1389,Z1389⟩,(R u70 Z1935 70),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2854 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3763,Z926,Z926⟩,⟨Z1535,Z4111,Z1535,Z1535⟩,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3909,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1635,Z2337⟩,⟨⟨Z578,Z3382,Z578,Z578⟩,⟨(R u57 Z1234 57),Z3978,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1828,(R Z2484 u111 111)⟩,⟨⟨Z743,Z3577,Z743,Z743⟩,⟨Z1410,Z4046,Z1410,Z1410⟩,(R u7 Z1971 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2893,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z3801,Z979,Z979⟩,⟨Z1555,Z4127,Z1555,Z1555⟩,Z2242⟩,⟨⟨Z474,Z3246,Z474,Z474⟩,⟨(R u7 Z1118 7),(R Z3928 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,Z2369⟩,⟨⟨Z619,Z3434,Z619,Z619⟩,⟨(R Z1316 u89 89),Z3996,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1851,Z2560⟩,⟨⟨Z786,Z3616,Z786,Z786⟩,⟨Z1439,Z4062,Z1439,Z1439⟩,Z2019,Z2767⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2926 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3837,Z1002,Z1002⟩,⟨Z1576,Z4143,Z1576,Z1576⟩,Z2262⟩,⟨⟨Z516,Z3303,Z516,Z516⟩,⟨(R u71 Z1155 71),Z3945,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1744,Z2390⟩,⟨⟨Z656,Z3488,Z656,Z656⟩,⟨(R Z1373 u123 123),Z4014,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1892,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3663,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1481,Z4078,Z1481,Z1481⟩,Z2054,Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2804,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3691,Z856,Z856⟩,⟨Z1488,(R Z4084 u115 115),Z1488,Z1488⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z302 71),(R u122 (R u121 Z2974 121) 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3861,Z1019,Z1019⟩,⟨Z1585,Z4148,Z1585,Z1585⟩,Z2269⟩,⟨⟨Z525,Z3309,Z525,Z525⟩,⟨Z1172,Z3950,Z1172,Z1172⟩,Z1751,Z2396⟩,⟨⟨(R u70 Z670 70),Z3501,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,Z4019,Z1378,Z1378⟩,(R Z1904 u69 69),Z2684⟩⟩,⟨⟨⟨Z35,Z2823,Z35,Z35⟩,⟨Z897,Z3735,Z897,Z897⟩,⟨Z1513,Z4100,Z1513,Z1513⟩,Z2171⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3089 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3886,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1619,Z4164,Z1619,Z1619⟩,(R Z2302 u61 61)⟩,⟨⟨Z556,Z3333,Z556,Z556⟩,⟨Z1204,(R Z3967 u115 115),Z1204,Z1204⟩,Z1801,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z704 7),Z3550,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1394,Z4035,Z1394,Z1394⟩,(R u70 Z1946 70),Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2869,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u115 115),Z3776,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1540,(R Z4116 u42 42),Z1540,Z1540⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨Z433,(R u122 Z3196 122),Z433,Z433⟩,⟨(R u70 Z1093 70),Z3915,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1640,Z2356⟩,⟨⟨Z590,Z3390,Z590,Z590⟩,⟨Z1274,Z3984,Z1274,Z1274⟩,Z1838,(R u57 Z2493 57)⟩,⟨⟨Z752,Z3585,Z752,Z752⟩,⟨Z1417,Z4051,Z1417,Z1417⟩,(R u7 Z1978 7),Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2899,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z3816,Z987,Z987⟩,⟨Z1563,Z4132,Z1563,Z1563⟩,Z2251⟩,⟨⟨Z490,(R (R Z3262 u111 111) u123 123),Z490,Z490⟩,⟨(R u7 Z1127 7),Z3933,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1715 u42 42),Z2378⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,⟨Z1333,Z4001,Z1333,Z1333⟩,Z1866,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z792,Z3635,Z792,Z792⟩,⟨(R Z1453 u61 61),Z4067,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2033,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3703,Z866,Z866⟩,⟨Z1493,Z4088,Z1493,Z1493⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z310 71),(R u122 (R u121 Z2978 121) 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z3874,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1592,Z4152,Z1592,Z1592⟩,Z2276⟩,⟨⟨Z529,Z3313,Z529,Z529⟩,⟨Z1184,Z3954,Z1184,Z1184⟩,Z1763,Z2404⟩,⟨⟨(R u70 Z677 70),Z3509,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1382,Z4023,Z1382,Z1382⟩,(R u6 Z1915 6),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2835,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3746,Z907,Z907⟩,⟨Z1522,Z4104,Z1522,Z1522⟩,Z2181⟩,⟨⟨(R u1 Z376 1),Z3095,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3901,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1623,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨Z564,Z3351,Z564,Z564⟩,⟨Z1213,Z3971,Z1213,Z1213⟩,(R Z1820 u52 52),Z2476⟩,⟨⟨(R u71 Z717 71),Z3566,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1403,Z4039,Z1403,Z1403⟩,(R u70 Z1951 70),(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z162,(R (R Z2884 u52 52) u64 64),Z162,Z162⟩,⟨Z956,Z3783,Z956,Z956⟩,⟨Z1545,(R Z4120 u42 42),Z1545,Z1545⟩,Z2229⟩,⟨⟨Z451,(R Z3208 u125 125),Z451,Z451⟩,⟨(R u70 Z1100 70),Z3919,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z3989,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1843,(R u57 Z2502 57)⟩,⟨⟨Z771,Z3596,Z771,Z771⟩,⟨Z1421,Z4055,Z1421,Z1421⟩,(R u71 Z1997 71),Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2904,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z3826,Z994,Z994⟩,⟨Z1567,Z4136,Z1567,Z1567⟩,Z2255⟩,⟨⟨Z500,Z3294,Z500,Z500⟩,⟨(R u71 Z1142 71),Z3937,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2383⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1346 u59 59),Z4007,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1880,(R u122 Z2582 122)⟩,⟨⟨(R u1 Z804 1),Z3644,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1468,(R Z4071 u115 115),Z1468,Z1468⟩,Z2040,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3719,Z875,Z875⟩,⟨Z1499,Z4092,Z1499,Z1499⟩,Z2156⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 (R u121 Z2982 121) 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3878,Z1037,Z1037⟩,⟨Z1604,(R Z4156 u115 115),Z1604,Z1604⟩,Z2283⟩,⟨⟨Z539,Z3319,Z539,Z539⟩,⟨Z1190,(R Z3958 u42 42),Z1190,Z1190⟩,Z1774,Z2439⟩,⟨⟨(R u7 Z688 7),Z3517,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1386,Z4027,Z1386,Z1386⟩,(R u6 Z1923 6),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2846,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3759,Z919,Z919⟩,⟨Z1532,Z4108,Z1532,Z1532⟩,(R Z2193 u59 59)⟩,⟨⟨(R u1 Z386 1),Z3178,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z3906,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1632,Z2331⟩,⟨⟨Z575,Z3376,Z575,Z575⟩,⟨(R u57 Z1225 57),Z3975,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1825 u52 52),Z2481⟩,⟨⟨(R u71 Z729 71),Z3572,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,Z4043,Z1407,Z1407⟩,(R u7 Z1965 7),Z2736⟩⟩,⟨⟨⟨Z189,Z2890,Z189,Z189⟩,⟨(R Z975 u52 52),Z3789,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1550,Z4124,Z1550,Z1550⟩,Z2233⟩,⟨⟨Z468,(R (R (R Z3233 u59 59) u61 61) u64 64),Z468,Z468⟩,⟨Z1110,Z3925,Z1110,Z1110⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨Z613,Z3427,Z613,Z613⟩,⟨(R Z1295 u58 58),(R Z3993 u42 42),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1848,Z2511⟩,⟨⟨Z778,Z3613,Z778,Z778⟩,⟨Z1427,Z4059,Z1427,Z1427⟩,Z2011,Z2762⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2909,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3830,Z999,Z999⟩,⟨Z1572,Z4140,Z1572,Z1572⟩,Z2259⟩,⟨⟨Z507,Z3298,Z507,Z507⟩,⟨(R u71 Z1150 71),Z3942,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,Z2387⟩,⟨⟨(R u6 Z650 6),Z3479,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4011,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1886,(R Z2590 u113 113)⟩,⟨⟨Z814,Z3653,Z814,Z814⟩,⟨(R Z1478 u125 125),Z4075,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2048,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3725,Z884,Z884⟩,⟨Z1509,(R Z4096 u115 115),Z1509,Z1509⟩,(R u122 Z2162 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3882,Z1045,Z1045⟩,⟨(R Z1612 u64 64),Z4160,(R Z1612 u64 64),(R Z1612 u64 64)⟩,(R Z2297 u61 61)⟩,⟨⟨Z551,Z3325,Z551,Z551⟩,⟨Z1196,Z3963,Z1196,Z1196⟩,(R Z1797 u115 115),(R Z2456 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,Z4031,Z1390,Z1390⟩,(R u70 Z1938 70),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2855 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3767,Z929,Z929⟩,⟨Z1536,Z4112,Z1536,Z1536⟩,Z2205⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3182 u61 61) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z3910,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1636,Z2339⟩,⟨⟨Z579,Z3384,Z579,Z579⟩,⟨(R u57 Z1235 57),Z3979,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1831,(R Z2485 u111 111)⟩,⟨⟨Z745,Z3578,Z745,Z745⟩,⟨Z1411,Z4047,Z1411,Z1411⟩,(R u7 Z1973 7),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2894,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3803,Z981,Z981⟩,⟨Z1558,Z4128,Z1558,Z1558⟩,Z2243⟩,⟨⟨Z478,(R (R (R Z3258 u111 111) u123 123) u125 125),Z478,Z478⟩,⟨(R u7 Z1120 7),Z3929,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1694,Z2371⟩,⟨⟨Z622,Z3437,Z622,Z622⟩,⟨Z1322,Z3997,Z1322,Z1322⟩,Z1852,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z787,Z3619,Z787,Z787⟩,⟨Z1440,Z4063,Z1440,Z1440⟩,Z2022,Z2768⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2927 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3839,Z1003,Z1003⟩,⟨Z1578,Z4144,Z1578,Z1578⟩,Z2264⟩,⟨⟨Z519,Z3305,Z519,Z519⟩,⟨(R u71 Z1156 71),Z3946,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1745,Z2392⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4015,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1895,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3668,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1482,(R Z4079 u42 42),Z1482,Z1482⟩,Z2059,Z2794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
