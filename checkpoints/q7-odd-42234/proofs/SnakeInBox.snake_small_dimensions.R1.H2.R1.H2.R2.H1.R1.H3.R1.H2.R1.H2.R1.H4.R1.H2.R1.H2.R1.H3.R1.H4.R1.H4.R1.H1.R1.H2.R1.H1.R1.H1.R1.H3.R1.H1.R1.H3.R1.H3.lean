import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139650460008506) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 8120885333) (lf 140204310388959)) (node (lf 1450129) (lf 31339772813353) (lf 141302345474209) (lf 3375413)) (node (lf 102815008776339) (lf 8523341879) (lf 1908905) (lf 12483338298)) (node (lf 8412490009117514285188) (lf 120410416455883) (lf 17248936145) (lf 15033171985))) (node (node (node (lf 1613957) (lf 123159932829786) (lf 1613957) (lf 1613957)) (lf 12819226791) (lf 999920078253867210) (lf 70926889590881)) (node (lf 29139004497941) (lf 136901614297257) (lf 8634112179769926238370) (lf 3473729)) (node (lf 12684861589) (lf 11806195463340117327904) (lf 1941613) (lf 17046741118)) (node (lf 100617059360931) (lf 15906480331) (lf 2023603) (lf 102264782405656))) (node (node (node (lf 630801) (lf 138553766936676) (lf 630801) (lf 630801)) (lf 12550856883) (lf 139103053766813) (lf 3187075)) (node (lf 47832446984211) (lf 103916399648923) (lf 1612349146718330950) (lf 3408231)) (node (lf 2214846489) (lf 55530505150531) (lf 15906676909) (lf 14630469639)) (node (lf 128105521160357) (lf 14966972619) (lf 140754200477928) (lf 128654135607336))) (node (node (lf 1302673) (lf 1499191) (lf 69825498701911) (lf 3293453)) (node (lf 101715094462601) (lf 103916399665325) (lf 15638257893) (lf 3506553)) (node (lf 8338730055520019054755) (lf 15503843527) (lf 16040911023) (lf 10200743953)) (node (lf 129205167055019) (lf 14698569923) (lf 70926889492573) (lf 12214517814)))) (node (node (node (node (lf 1204359) (lf 128657088397396) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 8120885273) (lf 1153061708850118878)) (node (lf 10403094675) (lf 8120639543) (lf 9445746397716005126304) (lf 3506485)) (node (lf 837756402579759250) (lf 140200551866551) (lf 131407546245323) (lf 14630821978)) (node (lf 1368103) (lf 129207314784459) (lf 15906513073) (lf 15435874321))) (node (node (node (lf 581639) (lf 136354072559706) (lf 581639) (lf 581639)) (lf 1450033) (lf 999919527894007962) (lf 141304359002361)) (node (lf 99516071190675) (lf 136901614280857) (lf 1603338648727093284) (lf 3391829)) (node (lf 4228112407) (lf 11806492700915523780640) (lf 13429788191944845393964) (lf 11274616839)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 135255098540210) (lf 128653061865496))) (node (node (node (lf 1679505) (lf 138553901154406) (lf 1679505) (lf 1679505)) (lf 12550824083) (lf 139103322218701) (lf 3350935)) (node (lf 100615582834835) (lf 105015911211163) (lf 135805189808295) (lf 3178861)) (node (lf 123705863954585) (lf 15369543875) (lf 139104127590573) (lf 15301640199)) (node (lf 8560081976655523119240) (lf 16040845519) (lf 140754200363192) (lf 100067638165556))) (node (node (lf 1433735) (lf 11437260579666835849238) (lf 123710025195679) (lf 3244303)) (node (lf 101715631349897) (lf 139100906021021) (lf 15638257833) (lf 3391869)) (node (lf 55528894341157) (lf 15637995717) (lf 131407411994831) (lf 12080021521)) (node (lf 3288703013) (lf 1531274456545656852) (lf 140754468831452) (lf 136351656640566)))) (node (node (node (node (lf 1597587) (lf 14630469718) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 8120967193) (lf 1148553160883421374)) (node (lf 12013723795) (lf 66524279119913) (lf 15772459235) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 140200551833759) (lf 131407411962059) (lf 15435874309)) (node (lf 56628540137507) (lf 129207314768067) (lf 1153052362330144976) (lf 16643981329))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 123709890978005) (lf 141304358969569)) (node (lf 99516339658901) (lf 1116994424628740248) (lf 130307497435301) (lf 3318163)) (node (lf 14966595743) (lf 15235326147) (lf 15906726061) (lf 12214255623)) (node (lf 89462576903014139050622984) (lf 1695823) (lf 17114783975) (lf 98967321215016))) (node (node (node (lf 1417373) (lf 139653681234026) (lf 1417373) (lf 1417373)) (lf 1387139475112755220) (lf 9298167940976811344076) (lf 3514795)) (node (lf 819742003801809030) (lf 846779546229620890) (lf 9076843046387410583718) (lf 3342703)) (node (lf 11208532131) (lf 15369609413) (lf 69826438291535) (lf 15704342535)) (node (lf 96218878664867) (lf 15101206735) (lf 1024059) (lf 123157382692916))) (node (node (lf 1695919) (lf 7010591510958326464662) (lf 140202699612319) (lf 3490073)) (node (lf 828746454143238280) (lf 1135011022429913260) (lf 16712016101) (lf 1089543)) (node (lf 99517413499043) (lf 14027366537) (lf 140203773452495) (lf 12482723857)) (node (lf 11879686315) (lf 990909030104334484) (lf 139104060407996) (lf 12482953274)))) (node (node (node (node (lf 73733) (lf 15704342614) (lf 73733) (lf 73733)) (lf 16040468655) (lf 122610379350171) (lf 8658083965)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 15504007363) (lf 3350935)) (node (lf 14832345243) (lf 1144019321196232862) (lf 1071986469458690218) (lf 16644087928)) (node (lf 127004935774371) (lf 7315628109) (lf 1153052362061512880) (lf 17046683665))) (node (node (node (lf 11342651529) (lf 139653010145376) (lf 11342651529) (lf 11342651529)) (lf 12282405043) (lf 121510733455565) (lf 17249050849)) (node (lf 6641530511650192507012) (lf 105016045559987) (lf 1062975421309026468) (lf 3391845)) (node (lf 12819095703) (lf 14161633475) (lf 139104127639757) (lf 14227767303)) (node (lf 89464347826477860678565896) (lf 14027448519) (lf 2039929) (lf 119858042454056))) (node (node (lf 253969) (lf 846777897163571348) (lf 9298154428528259072156) (lf 3227913)) (node (lf 2214797333) (lf 8389107771) (lf 66527500755045) (lf 3408249)) (node (lf 12013854883) (lf 1630279) (lf 16040943823) (lf 16912449543)) (node (lf 129204227498147) (lf 1843409) (lf 876635) (lf 136351522422836))) (node (node (lf 401425) (lf 9076653869361651826838) (lf 106390194929471084095471648) (lf 3424553)) (node (lf 102815008792731) (lf 1564735) (lf 136904835899561) (lf 10201636888)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 17248936173) (lf 704529)) (node (lf 11879686309) (lf 120960574849172) (lf 141304358953151) (lf 126456320278586))))) (node (node (node (node (node (lf 1204357) (lf 14227783764) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 5839167513) (lf 140204310388927)) (node (lf 1712273) (lf 66524279136309) (lf 1153045214564942032) (lf 3391797)) (node (lf 120407194820755) (lf 8523341855) (lf 16712016041) (lf 14228168788)) (node (lf 8412526037914533249156) (lf 129206509478091) (lf 17248919785) (lf 15033573472))) (node (node (node (lf 73735) (lf 125358956118106) (lf 73735) (lf 73735)) (lf 16040452263) (lf 999920078253867162) (lf 8658067577)) (node (lf 46732801155093) (lf 136901614297241) (lf 1876069) (lf 3522881)) (node (lf 14832345237) (lf 11806492702015303909424) (lf 68726792478821) (lf 1187975)) (node (lf 127005875298467) (lf 14027432133) (lf 1859795) (lf 116558433779736))) (node (node (node (lf 9887797121271134814212) (lf 139653278580836) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388643) (lf 123709890928845) (lf 3195139)) (node (lf 47832447049751) (lf 103916399583387) (lf 1612349146718330918) (lf 3457383)) (node (lf 2214830105) (lf 55531042021443) (lf 16980484301) (lf 14630838362)) (node (lf 101716705222793) (lf 16040714443) (lf 1153058410315186360) (lf 136350717116456))) (node (node (lf 1433745) (lf 1396149973103861798) (lf 69825364451415) (lf 3326221)) (node (lf 88520954912905) (lf 103916399665309) (lf 15638257893) (lf 3539321)) (node (lf 1351717) (lf 127007486173379) (lf 17114718415) (lf 10201735192)) (node (lf 129205167022243) (lf 14698569875) (lf 14020102025498287898684) (lf 119858981978166)))) (node (node (node (node (lf 1335431) (lf 136353669906516) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 8120967253) (lf 1153061708850118846)) (node (lf 12013707411) (lf 66524279136297) (lf 1153045214564843680) (lf 3522869)) (node (lf 981871590655615122) (lf 140200551866543) (lf 131407546245291) (lf 15033475168)) (node (lf 56627600613411) (lf 120410416439491) (lf 17248886993) (lf 15436226662))) (node (node (node (lf 1122439) (lf 138553095848026) (lf 1122439) (lf 1122439)) (lf 3288719401) (lf 1810525) (lf 17249067261)) (node (lf 117108257235091) (lf 136901614182553) (lf 1603340847750348836) (lf 3359063)) (node (lf 10805829787) (lf 1450199766641705027) (lf 15906726117) (lf 11275395112)) (node (lf 8486322024707362447494) (lf 15906480325) (lf 17114800375) (lf 136349643374616))) (node (node (node (lf 1286277) (lf 139653412798566) (lf 1286277) (lf 1286277)) (lf 1482805) (lf 139103322218653) (lf 3416479)) (node (lf 100615985504407) (lf 855787295844221098) (lf 9076870068535266394310) (lf 3309933)) (node (lf 123705863938201) (lf 117111747289283) (lf 9298226494919463764140) (lf 15301927012)) (node (lf 8560118005452542083208) (lf 8781650092566125297862) (lf 1040509) (lf 102266661453876))) (node (node (lf 1695879) (lf 105015777091735) (lf 140202833862863) (lf 3293455)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 16712016103) (lf 3416479)) (node (lf 95119098552483) (lf 13356277897) (lf 131407411994799) (lf 12080783412)) (node (lf 7315267629) (lf 117112149942421) (lf 140754468831420) (lf 138550679928886)))) (node (node (node (node (lf 1597603) (lf 15033172054) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 1794139) (lf 2105473)) (node (lf 14161207443) (lf 3825541145) (lf 15369789635) (lf 3473719)) (node (lf 10805813403) (lf 860289795624386718) (lf 131407411765419) (lf 15436128358)) (node (lf 56628540203047) (lf 981897982156300482) (lf 1153052362330144944) (lf 16644186232))) (node (node (node (lf 1122313) (lf 128657893703776) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 123709890977997) (lf 17249067233)) (node (lf 117108525703317) (lf 1116994424628641944) (lf 1062977070778040516) (lf 3490145)) (node (lf 10671579287) (lf 13624729795) (lf 139104127639781) (lf 12214919222)) (node (lf 89464347826477860678582308) (lf 6375989323) (lf 17114783927) (lf 100066832859176))) (node (node (node (lf 1679517) (lf 138555109113976) (lf 1679517) (lf 1679517)) (lf 11363464596172608667668) (lf 8265136760400524181660) (lf 3547567)) (node (lf 819742003734659206) (lf 855786745484361882) (lf 9076870068535266164902) (lf 3482023)) (node (lf 11476967587) (lf 15369674949) (lf 13503584176538449985582) (lf 15704580202)) (node (lf 102816082665643) (lf 15101206733) (lf 1040491) (lf 125356405981236))) (node (node (lf 927837191354318982) (lf 9076653869361651925158) (lf 1008928926708908190) (lf 3440925)) (node (lf 828750302635278472) (lf 1135011022429913244) (lf 1908965) (lf 1106053)) (node (lf 125905692565667) (lf 15637979273) (lf 140203773452463) (lf 12483436602)) (node (lf 11611234469) (lf 120960574963860) (lf 2089087) (lf 119859250413626)))) (node (node (node (node (lf 1122437) (lf 16643981398) (lf 1122437) (lf 1122437)) (lf 11745452199) (lf 121510733373595) (lf 70927023808609)) (node (lf 1220629) (lf 101717107974297) (lf 15504007331) (lf 3375425)) (node (lf 10805813397) (lf 1144019320927797406) (lf 1071986469458493610) (lf 16912449541)) (node (lf 100617059377319) (lf 14027432139) (lf 1153051262549885104) (lf 17046839422))) (node (node (node (lf 6198790635083801870468) (lf 126459138850916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550840499) (lf 139103053766869) (lf 17249018081)) (node (lf 7822230220957683957892) (lf 105016045559979) (lf 1062977070777794724) (lf 3457381)) (node (lf 14966579351) (lf 15235375299) (lf 139104127639725) (lf 14228185172)) (node (lf 101716705222823) (lf 14966989007) (lf 1693423836756508728) (lf 123156577386536))) (node (node (lf 385041) (lf 828761849185206420) (lf 9298167940976408625308) (lf 3178765)) (node (lf 84626873552489231146975240) (lf 4094074925) (lf 57731273498665) (lf 3424633)) (node (lf 15235080355) (lf 56630687883331) (lf 16040943791) (lf 16912539772)) (node (lf 129205167038635) (lf 14698586323) (lf 876603) (lf 138550545711156))) (node (node (lf 663569) (lf 9076653868811560468630) (lf 141302345490653) (lf 3457321)) (node (lf 120407194837147) (lf 4228341815) (lf 15638241449) (lf 11275378728)) (node (lf 125906229469349) (lf 127556637982856) (lf 16040960177) (lf 1187926)) (node (lf 12685025453) (lf 5839052823) (lf 141304358887647) (lf 128655343566906))))) (node (node (node (node (node (lf 1335429) (lf 119860995244116) (lf 1335429) (lf 1335429)) (lf 8707709976289488486564) (lf 8120967255) (lf 140204310257855)) (node (lf 1543675923) (lf 3825655849) (lf 1013431976714698912) (lf 3424565)) (node (lf 120409073901723) (lf 105015911309487) (lf 1925227) (lf 1089622)) (node (lf 8412526040113556504708) (lf 120410282221763) (lf 15906709713) (lf 15301640209))) (node (node (node (lf 188423) (lf 126458467762266) (lf 188423) (lf 188423)) (lf 16040583343) (lf 999920078253801626) (lf 8658067553)) (node (lf 46732801187861) (lf 101716973658265) (lf 1603340847951945796) (lf 3547567)) (node (lf 14832607389) (lf 11806492702015303909408) (lf 68726792429645) (lf 10200743943)) (node (lf 127005875364007) (lf 14832771277) (lf 1859763) (lf 10201251864))) (node (node (node (lf 1286289) (lf 128658296356966) (lf 1286289) (lf 1286289)) (lf 12282388627) (lf 139103322218709) (lf 3219847)) (node (lf 84023517438318590189256710) (lf 105015911276715) (lf 1612345848116068390) (lf 3506535)) (node (lf 6509830169) (lf 55531042086981) (lf 16980484269) (lf 15033171975)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 140754200477880) (lf 138549740404776))) (node (node (lf 1695889) (lf 1396149973103861782) (lf 123710025195727) (lf 3162383)) (node (lf 101715631349909) (lf 139100906021045) (lf 16712016103) (lf 3187075)) (node (lf 29140078370853) (lf 1035941177349128326) (lf 17114718383) (lf 11274616849)) (node (lf 837765199746654370) (lf 1744981) (lf 141304224653533) (lf 125356540198966)))) (node (node (node (node (lf 1597575) (lf 138552693194836) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 6510256153) (lf 1153061708849987774)) (node (lf 14161191059) (lf 3825639465) (lf 1153045214430625952) (lf 3359031)) (node (lf 1286173) (lf 140200551866527) (lf 130307900334251) (lf 15301640197)) (node (lf 56628003282983) (lf 129206509461699) (lf 17248886961) (lf 15704342545))) (node (node (node (lf 1237127) (lf 139652607492186) (lf 1237127) (lf 1237127)) (lf 3288703017) (lf 68725987057755) (lf 141304359002337)) (node (lf 117108525670547) (lf 833265998702641304) (lf 128108474425541) (lf 3473751)) (node (lf 10805829783) (lf 13356277955) (lf 16980484331) (lf 12080021511)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 16712130791) (lf 138548666662936))) (node (node (node (lf 1417349) (lf 136355146301546) (lf 1417349) (lf 1417349)) (lf 1387141674337476644) (lf 139103053717709) (lf 3449251)) (node (lf 100615985488019) (lf 855787295844221082) (lf 9076870068535266394278) (lf 3342701)) (node (lf 725166411895472272) (lf 125908377182403) (lf 1957999) (lf 15435874311)) (node (lf 8560118009301034123400) (lf 14027448525) (lf 1024107) (lf 12080300084))) (node (node (lf 1433759) (lf 105015642742935) (lf 140202833862815) (lf 3326223)) (node (lf 720660063086346376) (lf 139100905971869) (lf 136904835915945) (lf 3441021)) (node (lf 99517145063587) (lf 14027382921) (lf 140203773485263) (lf 12214255633)) (node (lf 4094009381) (lf 121510330671253) (lf 140754468700348) (lf 139650191573046)))) (node (node (node (node (lf 873787397950718084) (lf 15301640278) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 122610379350227) (lf 70927023841401)) (node (lf 12013756563) (lf 8120639529) (lf 15369789603) (lf 3506487)) (node (lf 10537361557) (lf 1144019321196298414) (lf 129207851638955) (lf 15704342533)) (node (lf 96218610196643) (lf 1053955576194228418) (lf 1071986469257216176) (lf 16912449553))) (node (node (node (lf 9739988966106397196292) (lf 136354475212896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686313) (lf 139103322218715) (lf 17249050873)) (node (lf 117110136316053) (lf 1116994424494424216) (lf 1062977070778040484) (lf 3514795)) (node (lf 12819095707) (lf 14161600707) (lf 130307900350669) (lf 12482723847)) (node (lf 89464347826474012186542088) (lf 7449731143) (lf 16577781943) (lf 102265856147496))) (node (node (node (lf 1679533) (lf 139654620758136) (lf 1679533) (lf 1679533)) (lf 103915996881045) (lf 9298167940976811344028) (lf 3178761)) (node (lf 1253401) (lf 1548349) (lf 9076870067985174806694) (lf 3252619)) (node (lf 12013838499) (lf 125908377247941) (lf 16040943847) (lf 16643981319)) (node (lf 129204361732267) (lf 1712333) (lf 1040475) (lf 126455917625396))) (node (node (lf 139273) (lf 9076653869361651925142) (lf 1144037465621381278) (lf 3375401)) (node (lf 828750302635262088) (lf 1135011022429847708) (lf 15638241449) (lf 1089553)) (node (lf 125906229436579) (lf 127557309087940) (lf 9372022478413690945710) (lf 14227767313)) (node (lf 12684992683) (lf 117112082825364) (lf 141304358953199) (lf 123157785346106)))) (node (node (node (node (lf 1220741) (lf 16912449622) (lf 1220741) (lf 1220741)) (lf 12819226795) (lf 122610245066907) (lf 8658083961)) (node (lf 29138736029715) (lf 136901614297269) (lf 15772442819) (lf 3408193)) (node (lf 12684894365) (lf 9371806279240076607646) (lf 1062978719843958954) (lf 16912523388)) (node (lf 127005338443943) (lf 13758980293) (lf 2023651) (lf 92369177608216))) (node (node (node (lf 237585) (lf 128658162139236) (lf 237585) (lf 237585)) (lf 12148170915) (lf 121510733455517) (lf 1157564759124410592)) (node (lf 1237015) (lf 105016045559963) (lf 1892455) (lf 3539301)) (node (lf 14966841503) (lf 8338874188302428700867) (lf 16980484325) (lf 704519)) (node (lf 97318121824393) (lf 16040730831) (lf 141303956299961) (lf 125355600674856))) (node (node (lf 647185) (lf 846776247694688404) (lf 1826911) (lf 3195149)) (node (lf 88520954929301) (lf 4094074909) (lf 66527500754985) (lf 3449251)) (node (lf 12013887651) (lf 56630687948871) (lf 17114718439) (lf 17046683655)) (node (lf 102816082649251) (lf 14295916739) (lf 745531) (lf 139650057355316))) (node (node (lf 1187977) (lf 1515577) (lf 141302345490641) (lf 3522857)) (node (lf 102814874558611) (lf 8523341883) (lf 2040041) (lf 12080685108)) (node (lf 125906229502117) (lf 127557309087880) (lf 17248936169) (lf 14630469649)) (node (lf 15906250925) (lf 1540282755446259734) (lf 141304358887615) (lf 136351925076026))))) (node (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 6510272537) (lf 140203773386943)) (node (lf 10134659219) (lf 3825655833) (lf 1153045214564941984) (lf 3473717)) (node (lf 120409073868947) (lf 105015911309471) (lf 7449976939) (lf 14630469637)) (node (lf 8412526040113757855876) (lf 129206375243971) (lf 17248919729) (lf 15302008932))) (node (node (node (lf 319495) (lf 128657491050586) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 990912328639266970) (lf 8658034785)) (node (lf 86321931657363) (lf 136901614280873) (lf 1603340847951945764) (lf 3457347)) (node (lf 8117414157133615939732) (lf 11806492702015035408416) (lf 68726792429613) (lf 10201653272)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 1728691) (lf 123155503644696))) (node (node (node (lf 1417361) (lf 136354877866086) (lf 1417361) (lf 1417361)) (lf 12550824099) (lf 123709890928797) (lf 3227907)) (node (lf 87421443301523) (lf 105015911276699) (lf 1612349146650951718) (lf 3539303)) (node (lf 123705863954589) (lf 14295802051) (lf 139104127590605) (lf 15033491552)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 136905708339384) (lf 139649252048936))) (node (node (lf 1302663) (lf 1396146674501730326) (lf 140202833862875) (lf 3211535)) (node (lf 101715094446217) (lf 139100906021037) (lf 1908967) (lf 3219847)) (node (lf 55528894308389) (lf 14027382981) (lf 140203773485287) (lf 11275477032)) (node (lf 1053937981860438178) (lf 5704818709) (lf 141304224653501) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 139652204838996) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 8120868889) (lf 1153061708313116862)) (node (lf 10403111059) (lf 8120639541) (lf 15504023779) (lf 3408183)) (node (lf 4093878293) (lf 140200551833775) (lf 130307900137643) (lf 15301910628)) (node (lf 56628540153895) (lf 129207314800843) (lf 17248690353) (lf 15704662122))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (lf 11215841098488869093392) (lf 68725987057749) (lf 17249067257)) (node (lf 117110136283283) (lf 1116994424628740264) (lf 128108474179749) (lf 3490135)) (node (lf 12819112095) (lf 13624713411) (lf 15906726093) (lf 12080701492)) (node (lf 1384489) (lf 8707854109071898132676) (lf 16712130743) (lf 139648178307096))) (node (node (node (lf 1679493) (lf 138554169589866) (lf 1679493) (lf 1679493)) (lf 1387141674337476628) (lf 139103053717661) (lf 3482023)) (node (lf 711652314142883974) (lf 855787295844155546) (lf 8781695141208057757862) (lf 3309935)) (node (lf 1008894837821505680) (lf 14295867589) (lf 69826438324327) (lf 15436144742)) (node (lf 8560118009301034107016) (lf 1712335) (lf 1024091) (lf 119858847760436))) (node (node (lf 1695903) (lf 135802505322663) (lf 140202699612367) (lf 3227927)) (node (lf 828750302635278484) (lf 851282596235411612) (lf 15638257833) (lf 3383707)) (node (lf 125905424130211) (lf 15638077637) (lf 140203773485231) (lf 12215001142)) (node (lf 7315365933) (lf 120960574963908) (lf 1153060608667254972) (lf 116560715481146)))) (node (node (node (node (lf 1089541) (lf 15435874390) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 122610379350219) (lf 70927023841377)) (node (lf 14161240211) (lf 8120639513) (lf 15772475619) (lf 3522871)) (node (lf 12684861595) (lf 1144019321196298398) (lf 1071986469458690250) (lf 15704563818)) (node (lf 100616656707747) (lf 7315497029) (lf 1153052362329948336) (lf 16912621692))) (node (node (node (lf 9740061023700435124228) (lf 138553498501216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 797232803100295312) (lf 123709890977949) (lf 141304224751841)) (node (lf 117110136348821) (lf 1531963) (lf 1044961022799544484) (lf 3375461)) (node (lf 14966579355) (lf 15235342531) (lf 130307900350637) (lf 12483354682)) (node (lf 89464347826477860678582280) (lf 14027448523) (lf 1144050661371723958) (lf 11274993704))) (node (node (node (lf 918828892453732484) (lf 139654889193596) (lf 918828892453732484) (lf 918828892453732484)) (lf 846777897163571364) (lf 9298167940976811278492) (lf 3211529)) (node (lf 2214797335) (lf 4094124085) (lf 1908841) (lf 3375481)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 17114718443) (lf 16644104312)) (node (lf 102815948431523) (lf 15101206733) (lf 1040443) (lf 128654940913716))) (node (node (lf 270353) (lf 9076626847213796245654) (lf 1144036915530023070) (lf 3408169)) (node (lf 1269787) (lf 1135011022027194524) (lf 16712016101) (lf 1187973)) (node (lf 99517413531813) (lf 114362498449544) (lf 16040960233) (lf 14228267092)) (node (lf 15906218155) (lf 990909030104334484) (lf 141304358953183) (lf 125356808634426)))) (node (node (node (node (lf 1351813) (lf 17046683734) (lf 1351813) (lf 1351813)) (lf 16040452267) (lf 122610245001371) (lf 8658083937)) (node (lf 46732801122323) (lf 101717107875993) (lf 15772442787) (lf 3440961)) (node (lf 14832378013) (lf 4228358193) (lf 1071985919098699946) (lf 17046683653)) (node (lf 127005875314855) (lf 14832738507) (lf 2023635) (lf 100065759117336))) (node (node (node (lf 368657) (lf 136354743648356) (lf 368657) (lf 368657)) (lf 12148170899) (lf 139103053766861) (lf 3162371)) (node (lf 47832447000599) (lf 103916399648939) (lf 57731273252903) (lf 3359079)) (node (lf 1318945) (lf 1613893) (lf 15906676941) (lf 1106006)) (node (lf 101716705222821) (lf 13893198023) (lf 136905775456441) (lf 126455112319016))) (node (node (lf 9961593105864873607174) (lf 846777897163456660) (lf 53332690034775) (lf 3244301)) (node (lf 84122774184073) (lf 8389107765) (lf 66527500738601) (lf 3473785)) (node (lf 15235113123) (lf 15503777987) (lf 16040911055) (lf 17046757502)) (node (lf 129204361715875) (lf 14295916691) (lf 2072701) (lf 102266795671606))) (node (node (lf 1319057) (lf 3825655861) (lf 141302345474257) (lf 3244337)) (node (lf 120409073885339) (lf 4228309023) (lf 16712016041) (lf 12214902838)) (node (lf 6641602578041397330052) (lf 127557309071496) (lf 16040927409) (lf 14630920282)) (node (lf 12684992677) (lf 6510272597) (lf 141304358756543) (lf 138550948364346))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c3c185d91042159444c45f5914217ec41985d31072173441b85d910421e0c3a385f50bfa22ac1e18425057a17b22fac8a10bf620cc2e988390b9a20dc2ec88210f061c2c453886f05d2015c456859f0bea1084457c3a10bd10b062d382c1084522b62fd88330ba620e42e688a5106d229e2fd88330b9a20dc173886f914217ec41985cd10de20da450c5fb1066174c41c85cd106e176441087830e8e1c2c21f844100ae0b9c45085a1114e22ac45688a90c1922b644c841903a60b3a455c30d061601ca454c5fb1066173441b85d30c5620e2453c8a104921d1c3858247002a169c2d085fb1066176441085cd106e174c41c846f071610a416388a58c561832450c5fb1066173441b85d9104210fc3c1870b0882015c17385d31072228416581f7110d22862fd88330b9a20dc2ec8821087e1e0c385844100ae0b9c2e988390e8e0c341858073113222842fc88a38a8a17aa450c5cd106e174c41c889d8c5622262b1860890ff1ae443ec6eb0db121ae06180c110d521ee13184c30d261b0e36986c290d706440c9886b000117ee2fd889d107117ee44488370bf621ec0f081e303b61e0c3a3870b0baa21fc4108391071e0e2443e801500e6015c08382490882226a44ec889106e21ec2fd850f03b61e0c385889d05d2015c1cf8882913b222441b887b0bf6143c44e862b0bdd2276444883710f617ec289850f03c2076c3c187470e160e7c02b8119113a22841868073078218ac30448a190f617ec2878889106e076c3c1870b073e015c08c889d0a26227e315860a911317ec43d81e103c6076c3c187470e16172c2e7883910420e441c7838910fa005403980571112041c124830d024a0b3244ec5a10bd617e4166489b859a04f421148898bf621ec0f081e30f061d1c38585cb0b9e20e4410839111320054333c107084517ee43d81e30e8e1c2c2fd85a310fa20842e788370cce227235dc64f0d75220605f826490ef063c13146678e161d1c43d81e30bf621f444045fb90f607840ed87830e8e1c2c2fd86671072172c2ea88371042041408380ff00e621dc29c80570a2e10fc1e484208ccf17ec43d81e103b61e0c3a3870b111220dc2e78821020a041c07f88990cce21dc02b8421112b0eb428b4889911222442fd887b0f061c2c08c82c90a7222522fdc5fb085220842e788370a5a22242fd84291042175441c85cf110e20da440c8210baa155c41c450d8a1a16a22fdc88910f607840f181db110220842ea85cf107220dc44d85fb113b14b428b45fb8a1617ec2f5489b8b4a14342f585ff0599224e16685a10c1522063c187470e16109c44c88390b9620dc440844100ad222643d81e103c61e0c3a3870b0586222441c8893106e173c410887d08522266238846f00e5224e444883910f60aec3c1870b1126225244bc64b0d06093a44ac62b0aae182c446c59d0a2d222643d82c303c6076c3c187470e16172c2ea883710420ba402b8881887e109c43ec3e307c2005243dc7830e1621ec43e85a30b4a0b4444088891072172c2ea883710420ba41738427111710fc02b4889910221ec43e85a505a20b4c2d187830e8e1c2c186830b0cce01cc28d8893106e173c410846f0851220643d887d0b4a0b4416987830e8e1c2c43f8839061a0c2c0398383071e222243ec87b0f061d1c385887d10722254333851f11020b4416782470492223400a48818e8e1e0c43e8839112a199c28f851910f61c2c449888b106e173c410838f00e60c2c44082d2912b21f441c887b0f061d1c385830d059e0b4c2d3824704920054445851d112620dc2e7882108e210a2449c2e90a71222e3c1870b07220e1c444c8210b9e20dc17482e700ad21f643d87830e8e1c2c2e585d5106e208443e839110fe0b44440c2470492005243fc5cb106e0ba4440487d8a3a14e4174844105a2169c213487b8f061d1c385887d022e21ec082810710ee221433388390b96220441b853910fd221628c851f04060e8402b487b90fa045c3c1870b104222142e7887a90fb1e0c385887d020e03f441085d50b9e20e441b8539110f18ac2f5487d8f061d1c3858877110e041407f887d002a091c16588890a32147c29c838f106e01cc2e5888a910f221c08581191042173c41b88918a5a17c2443c8210b9e20dc2ea88390e161d1c43b878301f214e4443487d8f061d1c385810501fe21e41c885390a3e20dc2e5887c911f08840b0488d8f061d1c1c8838d104201cc2ea888b861620e2444c1350f061d1c385822500e615b41e1883910fe172c2ea8837104203fc29c48859042173c41b887f0f061c2c08b82e700ae0e7c44248878aae1462442c8210b9e20dc2ea8839110718ac2f448818f061c2c2e585d5106e2084173838900ad21fe3c187470e16147428d849d093e005408381011042175443ec8390ccf15bc2b680728cbb199c322c0430c8a197243dc539106d18fe31f800090f312741c8851c90ef127424f801490eb098c36b88738dde1a32438c54500ad21be2e988390a7718ac2f645398a7614e402b486d871e11bc21048638b4a1684431486b80be190c373866690d3199c02f48678c9a1bb2432c331065e145a431c19f09a1218605a83f490bf0a543d9485d86a60fba3e4c289051e1f2242dc815080a20ba42cc85910b6200c202880690b7102c200881290b3202c40d83ff1069) (ReplayFast.packedGroup 6 0x153e2a7892c8d2f1a9434b47238022023c35145e58a2a0b4a22cc0950211114e048808300fe011402485e508a6250c22c46ef8c5622f22f2c5e50f26253c22286008d1b020c03e872300ca0df41bf834706c917964a785e50f0e0244023804512a2254c3cd85ab0c1a17142e0860904fa135c2ae84ff0aee1e2c3b385eb05aa24a4177876b0612059c3b7818f049a1bbc34649538baa1dfa463c5ad118d254631a894f8efe173c3cb494d8c76122a4a5c4910b512506319848a8bcb1794024804512821162325c4f70c952506279864a8bcb250427985e492830244041807f008a012429e89410922250c229894789e6238a4a1c6390915250629e8083010201140248941091e1384259859b0c720d4c22949418a7a020c040806300ca15d431584f30b3522f62d888bc90d7099443582628cd319a402f46b38d6a1aca49fc011020e1a8a300c6010f0522ce319862f0f061ba63c98601880a1dea286c6010a2d024649f877b012211ec3178783080a1e4a048c941128624fc21580910ede14343c984fd0b661702286c79712a21432325c08300fa22ca286c5b3010602042cc850d0db2192c374894705b21dcc184860a8a1b135c2dd8295129502462158091127e250c4a08797010602044a7879312a616642cb894d0db2192c374894705aa0b7c16c85cd0b9e1dac3b9878f0efe08ec1ed8419059a0b44302850c92a725443cb494f8f2e253c4a8c5570b9a1e3a4a7c083010213f42cc494d89ae16ec145894b8a021d9a4a4c18f04cd251e04180810bc6173429089458f1e155c2cb494192861e5c4a086230f25250649f85ab1281250e048806500c210ec22284729283184c46c493f812201940308475086211da49ec5cb0f3524de11d82cc8d7f026c49b468d8d1a1afc13184c305f21534305493b815e097249cc2af016a0aca49bc33f07e902ee05d85a8926b059c25348f391e61a32499c1670951179604180810b3217942ca493189ca1662497c521094924b60c784c28d231b74348492b8a7a12d205dc00f00221282048c7770ef624ac3bd877700fa024403f80bb01e624b205dc0910ef61ddc041807f00fa019439180450dee236c23d892f08061d8c07680bb002224c42e085ad06ca0df2498c08300fa019439180490dee13dc1ab84eb06ca0dda497c2a91259236e3bb86510ef502463bd8777012219461ff878281231ddc3bd892b0eee117423d88db0ef624b403f807d008a1bdc04880c9054602ec07a4091817a1dec041807f00fa018439180490dee1dbc069800f0022021c047809101ea09f41558767125e1a5432886af07fa0d641be84f706ae0dda497c063008e099c132818f05f20c0417d878b0f361dcc2d6860b05a6159c0f348db80fe01f40308723125e24c43c988db01a20aa407a493188021dea497c77b00c21c8c04380d31256236e2d788da925b100c3b1492b88021e4a046c0450dee023405d492980c6018417288db06251bbe3778680924f21fc25344d583461352492c1a309a1248e21a85ec8d470e5421446538ca61a8a490c29d0472095a48fc0bf123b0bec13246e7831e1312321c6e70c85197632e805e92370b5c192465b851e0b5c12646418cb6010a31fc6410c7d2426040890885e70cbc1ce835685e30bcc02882f092330f6c21149178bda17ac2278870922b067c0e64913874e0e8c2594911914e0e4a487c3ad00ae112c2a5490d87520d5a485c5610b31242602380490106152c2cd4907891e12da445c44111151a2e1ec848c8cf7139c266464f8cf6193c36f85ba8cdb1a2c33685ba920b0f641be490387b2120a480c59b0432164247fc4e9099923f60c4826291f707fc02b48f98552171247bc5af11eb13f42e348f38dde1ada355c6ef0d5523c60ff825a91df16740bd84f5096923b61ec88b28cdb194c371464980be192433648eb8b4a1462474c29d0b8d239e29f80568cfb194c33e46798dba19e2150c2a111cb13fc2e348e386a612ca438c54310e1219e433868491c3090418482cc91bf1ae433b48dd844201ca46dc29d0b891bae34e86838dd61a0a35cc6eb0d7119d643986748ce31ad433848d591aa16ea46cc4fd0b81235e22186db869e0fba34dc68d0dde1a6a326c64d0db5235636d86dd0d3d234e235889c91a30d5402b48cf8c9e19ea466c55d0b25232e2a480569193157430548c789ca1702462c62f0b81230e1ec848a916b22d433d48c1872210a245fc6530d1522f62ae860891771b64375868304a10a6611c829904ed1aa637586a891731aec34348b791521b5a45ac6d30dbd22ce1a9837e916318d42e0487d90fa1a0a457c63b0b8122b630a85ba91570a040c78251098a1a04454c6ef0d7d229e1cf88ae914312dc25a83ab0a82015a2fdc3c70bf522662b983c700e521be0f1851e8bfb16b42d445fb844a01ca2fac5ab0c5e182229dc5fb106617342e988371072228429d85fd0bea22842fd88330ba620e42e688370bb220843c187470e160ba4173805710de108c212859f070222ac308486f8bf620cc2e688370bfa17d42e98839057a18ac30745fd8bf620cc2ec88210bfa03fc3c188a10b9a20dc385886f05ce015c45485430bd117f62fd88330b9a20dc2e988390e161e0c2ec8821114217d43a38899061618ac449860b0bd20ba4173859f00ae0e8421345f58bf620cc2e988390bea)) (q (ReplayFast.packedGroup 6 0x63c43ac8750b75283e2a285f0941b14cc2f849e3856e1f444f14a0b85b20514192476b8ed60024006800b0d61282608f80f4929302f44a44a0789b612a2502c00b0ce5280e00586d4940310143bc49ff86a612ea4fec3db07e527ee202875493c7278c2eb8838936b16bc4da49f9892212d24fbc15703c927d633b81b293c7278c2eb83ff103d083e17d87ec837301d403c81b88417082c10781b293e7231c38949f18a7a1c3a4f7c49f03b21462052c0a5049d278e4d982b70bae1e6c4f1885693db0034004802e93d710443d649e7891e14ac4f349e9892214dc25c49e789c212d24f2c16709be19b6336824c93c70c5c40743158bda17a418a842293c314e42f549df8782253218bc43b0bda17a410183db0ca20c5c4ee812100ae229c2138089132527761ed843b07e51b362058854808714a402186cc93b71e243a6865c93b3059c35f49d78b761b6435fc6b90d0612a435f825093ab12dc259820102fd05960b2824c93a720e440f89d187fe203a4e7c4f10969273642a8839080a207a4e5c53d1393138424788e2938f20dc4298405103917162d782a30b89271629685e88eff1dfc0068009001619aa4e1c5ab11b1270640689bf906e26f61ff881c93771fd44dcc7ef136f0ffc3f849b58546170a4d9c5d70bba20b24d8c24303511ec614a828f0f611cbe16b872e935f175c2ea87f2935b075428d43c587760f141be49ab85f60b6419149a983c6239a4d3c1370215269642184df0f8d268e10f822302c126860f1897f0a31267e4bf8516933b01c41e0851f0e4e07924cdc5d10b9a1fea4ccc3c506c9265e2e785cd104d26464c8899590a2148c4214993826e04224c8c4a5108525e629184a48dcf1f1c42586e70fd9254e00f801d04b521be035806708e9206e2be85830a2d1f462e885cb10011f3609d80ce8f670d3c1bb474b8eae1d2a3cfc13b01a51e7624c84ca85270a4c3d982870f390a4e14982850f3d1d5e3ab881308121e9a3d5c3f502460fba39fc09108721cfa3afc5cf0ba21fca3adc1f10a311d5e20284110f491d4e379840500291d3e335842d0de51cee007823f0e751d2e41a881b080e1eaa3a3c7d10f9a10143ec474380a6042238ec1530e391cfe20b843d0e4e015a39dc0af0e6f096c12c81ff03011cce27585c68e5f0a34395c16704991c9e28b81f70a3d1c760f9817e8e2f136c4a940158e0a0052384c7030e651c0637f872e8def1c7439546f38e161c9a36ac7190da91b4e39086d28d6b1c5c35a46b18dfa1ac2357c6f90d5d1a9e38986a68d331c3c34c46738df619ca337c7010cdd19ae384866a80e71bdc039402b803600aa01dc01b0075006603a8018806f01d401b40198046006201bc023006d01ce3798072801b0034039400b801601ca004c00900e5005639f80148e671cec00a472f8e660052395c75b00291c9e3a380148dab1d5c00a46d38ebe005235ac75300291ac639780148d5f1c9c00a46a78e9e005234cc74b002919ce39580148cdf1cdc00a466b8e860052034c0690029019e0338014806300c400a402f805e0052015c02b002901ae0358014805b00b400a40438d32010a02fc6b100bd000636a80008cc71b5433746598daa196232fc6b50d5d0cae36986a706550446339811080bf19ac02f40438cc6010a323c65f008500063238000812f127c4374095812a025a391c3e30e4524fe1f1893e92db0aac4bc48c98b62232249ac5b512d9226626d8934845f00c444c40c5804a031201ac079045d006600c8034806f006401b490d804224321b2c03106c902e600e80b8846f020411b414d80fe053201dc02b007517ee01885fa819f00b406740d1805a03420d5c02f0355069e01781a681a700b40694187803e061a0a7c07f029d06b601781ac835300bc0d4435780420d5a0c2c01f0309060600f81808307007c0c1417f803e05fa4a6c39d12990bce01082f2931f049422d898d80aa0bda4c5c38f084126261c7851c930f164c1de859a8ad30e3c24b85690a2d26161c783ca8dbb00e407a46858dba1a124c1c5b10c15260609b82cc92ff14bc298805692fb076c16546658cca017a4bdc211041e098a330c0430d621982475c8eb0f45190e321800091d71024401420991d60b2a103c209040e098a4bcc5030b9125de0ac8157059525d60f982ca92e7078c165497187b216624b7c3510965239e16982cb022e221205dc54111cd025e04b80ba92db067c139431787b610ec2f68919062b10841018117114e015a13cc31700da0c52138c2790b4209c2492c49b0b6a24924b5c44f089a015a4b4c4490896015a4b3c05300aa0bba4b2c13d063123162d588c492c713642dd88b709892586142895f85f6098a4aec62f118d237601788dc92b71594185860a92b308cc2b2859892af007401083f492ab13c425d495382ce254449a46e58eae01ca19cc423084a0ce41ca46658dca19924a8c8b90499253619783948d4b007409088708ca3007401083f688a70c2413d404988a6012421d87770ef610d432840498d4a0124346c4fd0d190126048804891b7020c03f848a8d4b114c352843b129a236a4a7c77b07fe1dda352c7970d4a24f2459c55509951a9635285ad0122159c4598608929b1a9427280830102155431d85989253159c30446a589ca1e3c2d688b10b9a1e5a024c08300fe0114024894d08b5) (q (ReplayFast.packedGroup 6 0xc00280070dee1c1400e84030e1228ac528c5cf0cd5293e003800500060b5416f86f70c6e17b2525c4070e09291e0258021003a013c1fa8a2d07b6115a521c59f11b1195e38584fd0cad288e25b89d18b3a170238fc021003e135c26e871e8caf008400d86569367008400e843b124f0f6c1fb46518042006c26b8656885f001c0028003085e19441ed870891f7104435746818b3e1a0438248a98b3e182243dc2cb0a320b5429085e28e3f241c38946e788e21082340c021003a001c002800308021a02355c3ff0e091a760c7887b098e09f414089530df90afe15f81e48d13119c306468187ea1c2233fc1e10a3119460038005000610ac21786510e1114de31186270dee1c2c29b8a248ce31abc05fc0bf0029035e09f80bd003a006c06b80ed0df1152e1808262898f001c00280030b4e131c2a5465787b20dfa32ac4df0c83059c49385ba8c7f04f409b82ce8bc311b403943fb87660fec0a744c7800e001400184c70b7f1b542dec4010029152e4ab87088a6f1004382453588121aba263c5a111b218ec263452788061c12292c0f501e204b40a744c78e0a169c4ab870b097f0ffc38144ab8782109a1fdc12f0c190ece098814e86bb14dc29a8056866b02d412c432b80a601442a5431789fa0dfa17fc33507720d9206dc2eb05da015a019c5ad0b5e207c2df85bd0b3a09f43cd872113a20cfc01980db0f5e0aac1ae884306a214f4106c5eb0bd212d409288fa81b700cc4e8881f0b7a29643cd872101b626cc400891701ef0b9c174896b00ae0eac2f440db862e10ec2f685e905ce0ba41d58056813b03fc213403588061eba019c81f13a200cc4218353101e215c2d787ed0b5a212c2df85bd0b3a09f416f84030f5e0aac3e3818f013a058c01a824c813b12d429580378b9a214201ac6870d021b0c439826707f60ffc41c85cd07b2131c428854d0a561642019c85713a20cfc2d787ed0b5a207c2df85bd04fa1e643ae835d05561ebc16f80bf006a05a4195824f0d0221cc04e80370066195452183b1080e02844828838806f09f42d785ad103e274419f835d035e00dc04e40a1865a0d9204ec5af0fda09f42d6881f13a20cfc1ae82ab0f5e02fc16f824f0d0221cc13282ff041a1a1437686890ce216fc2de87990eba1c7c05080db027e05142018839101e027429085250c8a03dc1d88868813b0b7c2de809d0d150cae04d80a3101e101c41c8a2b0223173c416409d8856178c2e78625105a10c441c4035903e02fc42b82df035e212c19f827d0f321d7438f824d0d0e1a0434486830d0a1aec43986ab0ce21a7425584a904ce083413285210a4e149425f819105f20bec17f8801006a00dc05086450c8221a41d880f7013a18fc19583b307f903de40f827d01b605142018839101e0f641a3859b06ca070c1be40a18142050c06d403585be092c32b86590c8a19fc08680a1028600d4528832901ee1784088435d90961fb43cc875d0f8e063c0b384db140e1adc35e88a910e619f437384c304ce06d41ae897b018602fc51149d18b5e1fb412585ad109616fc2de85a10b3a09f44e88857149e0aac3e3818f14960b7c12686870d02233c361887304c60be417d8801148e210c38b84db0a4206cc26182290a9a164a523c4b713aa05cc38e82cb05a6045c17b49d18b5e16b442585bf0b7a167413e8a470f8e27444008a530a4214f44218a5585ae1c5a529c7c71496212c3f6818f0bd612cc16a8843049a136c34388cf0d862952526ca4d0dcd274640f85bd0f361c8452985eb0bd20b9c4b4896b13a220e2529ca470f8e16b4425827d0f361c842908a5305aa0ba438b88cb1085294e523859d0b7e16b42de85af0b4209f452985ec948f16bc3f6881f0b7a16842cf827d0556291a529c5210fda092c425879b0e421f1c0c78a4b14a6210c26d88990d6e1af4454867d14ab1b9c52681b494a712dc465871d02320b42525c16302ce294a523c24b0f361c843d780bf148e29544008a570d1e099417c8a4b14b1295e3d78a4704961e6c3908683049e0b542f585ed14ae2966201880e94af0fd44b58a1303ee0b4252ac2fb05ae099444bc8970d1d294e25b8842949f167c3d78a47103e16bc3f680bf049609f442b8a4f0d02100c439880f04ca0fd43d582f91426294417d880094a3168416682d303ea0bda527c27d05be093a526c35900660dea525c3f507de284c4b58a49859a07d41694a478136028c1fa880e948b05ec25a4a4384ca083417f8664948304c40a64a3f853a0a6c3a5453b8a7617743fa4a3d8ba228ee29d87f494731e0c00580090de522ce24b88b2946f0a74139420d84ca083413348d187e60fd409288d0946b00e41bd4a3389be16ea518c00b001a00b24f2c29113c928be2aa84cc945b007401083f890fb18e42f6409f90fa093a000c09f000128ae1ed843107e528a601180270e92289e0b381b49197151c46548db8372059c3c240918122236a512c01d00421c0c22283f8812301fc04180910919288e33286550031278e21889e28317062c26140c5818a0adc3e849e387b62172062c5d713c6215c31a85d71399021604280c494430e74213486790ce093a50fc5af054623d24dec9bd101928762d687329437264c2134a15942a108250cc52b096524ae270848f1255285e24f85a8942b04dc2134a13822a022405c4a1189ba) (ReplayFast.packedGroup 6 0x1b1e14a8a328a971b1c34b854a8dd31e4c300c0910c0113b604887830dd201242e9878f0b961e5c31a89c4838b13b40d681c481230244382879a91170a8c2e34269851209a2442c275136209c243dc0830102157449840a3850e028c16f889710f5199e1f1866690f70c04440487187221082191c33706c907ae0f5832290df18b42f64721820e0b4238cc523094d1c3e39087930e321e6c387877a8e331c843c987190ef5094e16a82528e9f0cc41ab47218e4218d4317893d0f2d1cfe08384268e43167446c471f8106020429085231289024e04980d28e3310143c180918c660242389c0f501e6021c06944d38b3a134a387c4050f061c1638280908e1702d41f947058c72172c3cb470386fa02841bf401f84ee007c13a46ff83c6147237ec23b04ae1bee17082e300ad1be624f85090402223c1a246f5848e092438046f18c22167428c46ed8b420b34169812503ea015a357c2a7055200ea355c3ad024a015a354c11302151a76340844b06ee08ac349c2e70bd51a062f685e905d208aa176c14305da17b2338c4e9033a1332336c76f0016002400687008cd7188c30e88568caf16d426684cb06be068c01844ab87b612ac48c46518ec6002c00680090d5d178e13f826285ff0dfc17f837a81ef21dc40b4003800603da06dc00301b517860018a308b7f000c465435d80060d722b5c00313c10836001820c8a73000c468431580060c5229bc00313d9149e00189a0898f000c4d44069800601a2217c00310dd0fee001899e87d3000c39f40678006019a016c003005901ae001806a805f000c0174031800600c21ccc00312d502ee00180ba86ef000c4b443458006239a192c00312fd0afe0018916845b000c487422b800621c2105c0031115063600188a080af000c02b4145800622120a1c0030a7105061ce8392825b07d415f40d98c7217a206bc1f303c9033e141866c809f096412e82a70301006e31685e8802f0b7c2f14007892e15542674005831a082c2614003800e001400180170b7e005c3558656802f000c00380050e1228b400b86d5009e1d4a00bc003000e00143848705002e18ec3384017802e1c2c20386f90546006a05fc4970ad619fa039c133019d013e0038005000610c4222804e80970f641bb401d86b2258a00dc04b003a006c292404f94a21bda026c4210792145a010c6110afa183200fc2210351005e09686fd0dfe131c025801d000e00140278003003e005c17c82fb060219bc390804d0e16097417286f7148e116c312842f00e6013409686fd0006001c00286ff002e0bec33784c7003a007c12e82e5148e1c0c37b870b0c4a096c01086ed0c9a035c38c82a9081a1aba039c2d5098e001c00280030bc617342e785210d6a19ac2ab80bf08e211bc03983e503c2107c28d40bf8c2216742cf887b0586108a026c6ff002e0c043908633000e00140018017009a1b5437f83010e421a044d3404d8dfe0c0439085ab0c62269a00bc021025a1bf437f84c7009a012c00e8007000a000c00f80170c26096c12e80bf0e320a9c33980d90dee0bd431286190e161c8446386510b56256c353869d0a9a17d423585e081b3001c0018005098e007400f812d0dfa096c05f871905521abc06c8a4b0e15036605f8719144a04b437e84c7003a007c0038003000a096c15485270d5d02fe0108017000e00140018536804304b437e84c704fa254a00bc12d0dfa131c00e8007000a000c00f80bf0d1e1a4c34886970d721aa4361869f0dc6035c38c825b04ba0a9c15482d50ce61abc1928323045608b40a0814502861c2c1fd863b0ca2231c35380210e1e005c3388708802f1bd43788017098a130c1da88690c8a0d14252839901b20fa2010c021003e13c451146719486255a06bc4c7003a007c09686fd04b6001c00280030b761c4c37d82a50e9e1aba05fc6ff000e0014001826501ae1a7c32686710daa04b437e84c7003a001c0028003003e096c05f86f9054a19cc2dd871389be1c7c38740bf8dfe001c0028003017d19c637f8265025a1bf4263801d000e0014001801f04b60aa433844bf8c6a231a06bc6ff04ca04b437e84c7003a007c12e82d501ad0fee09686fd0dfe131c00e8007000a000c00f825b054e19cc0c7871305b718ec463412d8e0a04b438583fb0e42001c00280030b961bdc2ea866b136612fa0b2c2db02c907a60f4832287f7000c003800514b21c24382812d0e160fec20286d487f704b452986f90096007400d80030b56291c31483fb14ad2966382812d07fe1c2a527c1e105a5035e06b8324825b001c0028003025a00524f9c2250635269e37f84c70096001c002800305f20bec306860b0cde11ac2368467134d0f960f0830b05a504b61f2812d0e42270e31889c2825b001c0028003025a27c62e586f6825b001c0028003025a1754335412d87ca18dc37f8301000e00140018a530df204b4155867304fe27c4131818f13e527c631b84350bd2293c3478683049a059c4f84a5781da034c3cf81390c190f961f28703000e001400184010da9029616e80a4923709fc17d891a87cb001c002800307ca289437b8a2d08622942096c01d0036000c07880f5025a034a3a7c409002910be3858007000a000c217874e94a7000c003800514a600524d3c9a700e6087c1694a5394a6101c3854a538e0a294c2018a2494a7)))) (q (q (ReplayFast.packedGroup 6 0x20fa206c40d0f4e1e8c20388068f4f0ffc20187a6881b204c20688029503109415e85f094ff10841ed835707460da41e54a7d85d2015a53dc05707120fea099c13902660b4a45bc133011e034a261c4d9098622dc2dd4a798802207a438c3e110e1298e0058a6291470bac4514a7787b612ac4a6842694eb165c2c8821303e213d411b4a738c46186442a45678ace1842538c48f09c60eb2537c02f04f5227e2b2889e81730fd43d580b894db13bc1af886294d70a7c53549818ae22602535c31114d3032c13848ff8aba23fa533c3910a2d299610b859694c7002400686d294c30f2409e82250015297e2cc859103fa08da52ec11d0299296e00680090016005252cc62710250d5602b835507dd295e22183f294ab05d412d4a53834a0c3c1394a51861218423cbc4690f2d05660ac81550391057e28d851702be0792525c0b104b1291e0cf85b504ed290e02b8a418b1a160c1024a319462108a51bc3db123228c621080ff0712015a375c6eb049925f6173897c90df11144374a2d891a29042414a238bb617643f94a03857e280c5114a2589fa2312511c5eb0bd2113406d4a0b82de12da502c5ed0bd2280e2a180da93ef17443f849ed87b2165a0efc1df00152786222801a933f0f6c408899f0bba1fc24edc59f113d26ce2e7881c93630ba44d4c2e700ad269e2f685e905d216fa4cfc99f103e0f6c2ea8810933f267c40e89a18c5607bc15f82e70731267e1ed869d8b9e20420f7c62b0d0107b631c869c83d707bc0f541e983da07a242ec2c910b920ee2ac855b00111ef63de849d093e19ca3dec5170a3a087c2ac890e8dfb02ac1f946ab8d561ef426e883a8d57136426f87be808b011435546af808a1aba376c0450dd91a9602286fc8d3b011434e4681808a1a02001c0450005036e02280da8bc301142f045bf808a16fa1aec04506b915ae022856a841b01141064539808a14e218ac0450629149e0228526898f011426343fb808a0fea005c045001500260228008801b01140064399808a0e6205dc04501750dde0228376868b01141a24325808a0c92323c0450d490afe02282be845b0114116422b808a08aa105c045041508be022822e831b01140c6403b808a00ea2fdc0450bf5015e0228056828b01140a24143808a050a087c24d04a212a408783970c8d05a626c8169094e07bc126499d89ce157c4c0c36108a925fe022807d00120034005803108a925ae26c84a492d314b428d4957808a10f421c805692a7169c1ee83df04b605b40164931816a24c24a7c20104b92516022800d14051b96022846f08e21b9249ec59d0b3e0eb237dc0450df524c619a825b03fe049417a4917808a050c28c490f808a00345024671808a16d413b84d10ce2133235bc1190e3d0c7e09e898083670a040c784db02ce12a435b86bd10e619f445f826303660c7c12649098b421694268879d0446069a221c0450886111c02b411191f2044442b48f98b96175441548e98a3a145c10f81e491cf01140058009001a19ba468c51711a2146a301c59d0c06145a435c28910d52376022855707f6146c30588d1893e217610e81e485db011417685e88cd719ac42943ad808a0d4c42e84b3096e1eac1d6820100ad21ee1df833307251e6e009838d03cd1e5e022838900ae10dc07d84228f2715cc308471f82661c7a3c5c1130911073611a81cc8cab140432a47338e6601140e1803a8f0f031c033478383e208da3bdc1ff05951be60228391071203fc08380570df201a23bbc39f07291dce3fb81670f691dbe09c83128ecf10a4210811902111d8e028845a8e3f023c0844717808a00242f0471185e610a421081190752116a387c12105ed1bfe187856f0c151ba6022800b001a002437b468d86f60df41d183568ce304e42fd465580720732269c22300f9103620687a480fb011403e44cf808a045402b445589a6133a228c45100a61152325c2910ca918063128a0a8a6f1c444ed44ed851a29520b2c28d02c907161e4899c82a71584338412d893e1bfa019c5ab0065035e10d89f681270574096409182a6035a046c37b07720dfa041c0450016002400686a680e7023c03940818156026203fc04511b901f60058536808b01143c380910f0618043c9864b129d019616f806384fe0932030c0b5054a096a024c3010bc5011e27084cc808b13b43cd86e90c5e1ba402284fd01050116276879b0dd216ac3bd876311f21ba4276879b008a16ac38785a90ef61d8c03f807d00c2011c2e2809301d9011e37484ed0f3601242f480450b561c3c2d4809100c2019404685c107b615dc43d4045808a13b43cd86e90b561dec3b1862f11f101160e286e9009213b43cd86290bda0b542f4852100ca018c030876b0d1a1dbc2518047008a09fc04082ee838b1ba4276879b0c5e1e5c38f806500c601843b5868d0ede1ba4276879b0946011c13f82df0ba21dcc040c247030a02043b387170eee1e2a040c6e90ef61d8c040807d00c60aac0e281ce85cb0b942f848cb83c61462450c19704e5225e15280b50db91c7e276871f0f351dee0488783080e1dea041c4ed0f36128c04180810b32155c484488f868e0fba43dc47311511dde317887a8cf716c42ae867a8d1b1a343744733862e02841be468d8b5e02443c1877b080e0ffc3b1877705461ccc346478f8b5e23a2382c239146d) (q (ReplayFast.packedGroup 6 0x214a55ac2f3002a288648683e100220af615e8428858f004415e83e1085204f42ff860708de299400642bd823204d4084426f8afe081200ac4f30029021e37d825c802b021c56783db002a17c417382e9057a288402b4015858e2b3c54f8087002a2ad4563826f068e27c64f886d2858f2b3c54f8087002a2ad456382c704de181c23388650ea62afa55acacf07b6021c163826f067e0894185821d060a2a5405f8ad315aa1694083838905a21bf437d83f3015a015c17384fd0a021e9c55a8ad98b96215255ac5cb0a6b207c20487ae802b2b3c54f83db010e0b1c13788710cce28dc48c806900d6076c15e801509fa14044a28ab51482060c3858534956b240c55a4ad7851216ea567c087058e09bc17986170e7e2b3c5698ad50792003427e85bc95ab145c28d85a30592109a569c22510ca01a2567c421084a168c164851c810f13cc043498b87c6262c0044acd826a019c1f18422810f021c13782c7159a2a7c567831895a3119c3a94acf84de0b1c5668a9f010e0f6c436800d001207042338ab5157f13f436a4ab5801a290e004875283830f6c55a8422810f09bc1638acd153e0f6c0388225043a085c54a8acb10ca16742d2838900d20dbc37e83f3022a02bc0568919148611d40438503030628b431b8abe810f0f6c1f980d904f2021c0578217043a088413b8abf03820ad2566c2f30c2e2b2c3a18aa7084207141e4874f00aa23423a1c2f30e86003421383570b4601544744acb844a26b44684ac98cce2aec2104ac780120f0439fc3e30e7d16f636a85bd0e112ade42a8ab70b7524ee11f893a95630e8c2328a63001a002455886e8958b2164232800d00122b0e52d84010e1103de3f080f70f6d2b063d885ba957f02bc05682f1040a015a163c4f3058d2af623388589547203c352c81f08022152135c0ed04d603d2250c07106250b1e3528aa304de29dc0838abb057a17c41638a9f157a128418d834700d112861ed842106162aac2338605001a16a4250875309ca1b9255ec309006d2aee4a6832f00d52ae611c825a8ee71dcc3e54ab78fda0a0c3ee4ab5822a0fca559c07108e92aa6152825895471a9453b8135150304544fe458d8b1a14040c182f104091a9613782f30d4a2a8c54085e90bfe2acc31b85f1057a2aa41f0842695672a8c2f4863910b12aa61798aa907c610ba554c427020e10ba551c26f15462aa2558c6150da92aa65548036955f100452d497990fe25e2554c2f30c2e2aac00680090e12296c20084fd12892a8e35282f30c2e09bc038830b1546109c21082bd006e2aa42f74a93851e09fc3f446a584de2a4c17986170d4a0c62556c4fd10251a961798aab0e861a92555c46f08422a9e1f083e300d51a963528425001a00242338709002a0ffc51c4743801a00243a18356952701b4179826f15462a4c2108aa7042e0894038836f1555214642885d70ba61fea428c8010bb62142555c597155318e423a4aa78bfe17a2549c2f304de2a8c5498420822b022408a4aa593361ffc2ed884e9527085c112836f0b2e17fc5494aa387c20f8c0344aa1901a102c41b4a9d901a100440e4a738ffe1f6c39787c49437014c02a82f484df09bc50d8a9f00162a745394a8985be1f4a539ca89143629dc15e85f104de2a7c5394a8984de286c54f8a8900152a7e09e813512312a2654e8a1b00da0f6c0078a8914ed2a7624f8a94943713cc50d4a9b83ba0582547c30b061a002a50dca1b04de004c1ab82f300aa2a6c09e800b0616077403f8247153a0b9454f8a8f02c12a7e2d185f1057a109a54ec12d006d264642b884313222a2a54dc12d150210940828a7380160c2c01bc03714e52a6636387b695171b1c3e34a1b8026003c54585a3095a0d5c179805314361082545c4f315152a5e3e885d70ffd2a56112821d0a312a2e137836f00260d5c179861700a6003c0058109044a109428b8a8b08ea0364549c7d114e729cc42b4a9194f2203a547c501030d2a3654188549517003c08484250016290e10b82250bfe165a30bc13d026a1092255c311061e002a08ac11502110e8e30b88551486215a137c3a307b609bc037800f09562a26084811507e52a1e2d481610b6606aa1d1c4f30745290e3108838874713f4137806f001e004c1ab805302120e8a352c46f08490e8e1798813084909be0388247074612ac1ed82c90d4a125425784f509c205842d4826f03551a9627e86a490b712a44bc87d702ce1f02352c501074612ac15e8a43078204b4352846507b6216a539c5cb1511216e19f84d710b5185e539861710a529ce30a861b106d290e1d184ab057a17c435280ff05920f6c26b842107020e3c1db80570a0229cc2418613148605c454380371513174c4274a8790aa1f1c428885710861f74291864a94e70cfc42dc5f107e6216c335ca730cd5216e4e68a83150e1ec43a3885b0b761b6435c84a902ce172c3e24a87816a1d2a541c5d31099264643f89908d4b12ac07f83db00de004c2378a8307020edc1b985010d4a29fe31984828d4b0c2402b814f0d4924e6076874a8d4b0fcc49c8713142605c435243a389fa13cc409801305e60d5c1d18a7f0afa120c42c4a85903a101441b4a8388de158c53f481388ca216230bc6171069201e11b88038c7a165a3d3c84110921f143f581b30fb517f624d85fc806f172c01b47a390b6) (ReplayFast.packedGroup 6 0x14560b5816088b3053c07642b58ade075428c41e58b62159a0c0c6110842057e1e1894c81172b7c0458ad302be168c1ed89c505e6206a0afcadf01162b4c44189c50be215f431c815f069e277406d818102420bbc4f7842f01561d2a0efc3010fbd057e569835705e601542108a151566057a045cadf0116168c1ed890d06ae0bcc02a85170a3a206c474855903be21642348ae481af127c0ef85188117022c06b8a430569035e28080d682bb04dc1f94103942a0e2403680dd123204ec234809902ba201a06ec0fb0206057402b40d789ce022c06b866b0fa2262206bc08b15be139c00a80d7069e0fcc06e81e50afa116423482b488b32b9415ac0c50fa21ffa0f2c66b067e135c0c0846908b203143fe87f70f6a1dcc3fc87b10b76039643f8a0681bb2b7c045866b09ce1d0c00a80d707e604dc1c7834f06de070423a87cd08b20794178859d093e145415a818300ae2904102848d145a08c406e80e511091f362ad8a9714c50796335851908b2077c0f281d50b1b1e0c37441e580ae0794056806888b302dc057805713de2a5c369413788422ba421340d786ae0bcc02980550842109c09b899308b21c7c007883b11d2146c2ce80d704f5022e56f808b06d20dbc4c2801509ce155c486895713de140452183ed10ca16344c487cd08e20fa420b85a50a3626b40f981f504ba1e0a3e6cadf06d20dbc4c280150aae24344ab89ef0a02290c1f680210c1e16742d0881b0a32106c0ea81f303ea09743c180670132031c3a547838012243c47389450ed6178634c82d913c916362ab85b30e8600842388417135a1782045c50106de2b7c2ab808b0b3a145c28c838905e60fcc0c085f70b2e084c3c1418188460704267808902bb27bc033408b86de2994432858d0a02005456f84e70aae182c0c085a510361464179815d07e6022c35386730cde1b5438082890f99060600a8adf004211c428084e70b1a0dbc532886506e616a424f8a6f07660604157880283032b8c1ab82f300aa286c2138181022a0972537c05306ae0fcc05980ad05261a9c339866f0daa1c043e6c2fb142116361b78a650a0221942c687438472090c12286b10dee19cc34c866f05b2279436a458d802a2b7c2d9802108e2155c305850110da16a424f82b50e860d3c1f98057022a109c3e685150b191f3638580af0f9a29ba3a1c2f30e86146c213821b0e3e09ea15ac05306ae0fcc05980b7015a0ad413a8273005a068438b4ae9826e0452573c81d08121eb24c8c66b132221522f0c0090bc201f413d4ae586de120a56fcadf10a12b8e385874a95c3059c3ed4adf954a220c569c43b12192ae6237847115b92ab6004810894cb119c3198483148710c448649898ffe214c3e287eb05160bec53247a594861b922bfc4650795005627e801488f708ec55c40f5843a085c1024015802a0d1c07a409583b6147200ac095002a0b1e21a8858812b025407a832f065a0dbc16383e108f610a41648879006d11ee04a80f5065e0cb41b782c7002a04f4409847b00190b1e185830d001a11bc2b183ca81eb140407a42b9827a2b4a07ac7a506a600541d484e706de0dcc07a87a512ae10ec1f6843d08620f6c04a863d058e262455685b7063604e4082813d15a615fc2d482b91573091c0c1457f8b4a127c56f42b983b616a428c857f05712ab61838aac944314741c785cb14c52626218895704761bec12c808703e60b440828a3f0635219643288370c4e214a07ac0150f4a10c404a843d061a053c184895707da0ea41b9898903fe07cc28080f50476096416882b3116e03b24c4c309010e03d24c2c46f0ada261207ac501055e03d2432c6230c4a20d2043c23b010d1e9600a873b89e62432303c2c908510ae616282b904090af61f082bc89570a2c50842bd80220e4415e4415818a2002207c43700ad02562798094863b103c20087a4838b0a6c55c4095802a0254303813d082e2b2c0e28865079200320e2c095002a181c20b8acb027a07144ab83ed087a10c420c841506e604f44c484fd095611d418e842f15b60264064874a895704f423784ab062507161d4890d0e9e004c0e2800c8c0f00541b9836f14420fb439d860693130764005849f1311181e21d843109fa181c13c40f581ea1d2a303c607025e09ac06287f50f4210443fe4adf8132019a39dc015012a0dbc1b983a906d2155c4328357086210f41f6843b12ae26142ab85f509561cec189876f15c11cee28084e70aae0be410e8217152a165c24f861300d2163439d827d14ca17443ef87f90ffa28443da4a658fd621244298a110f8912ae188830f0956053c0048a39128a09ac47d46078c0e0c62163c22514c9025627e82c706e6025400a843115be0fb418c813915c304bc49c4adf802a0b1c218836f012a10ec27e860690071c4c3a54607842e08944014095802a0b1c218809506de13f423786070bfe04f45328add8dca2ad60068a438016290a04ac2c707b62b4c00a83ed087a10c41b9809509fa2ad256dc243048a01aa55acab506252b4e0378135129a10a255ac311155b053c135874a812b0054163836f087a0f6c038806d044a085c4a6842902122ab42738094955b17e42cb42c7802a24341b782f3058e2ad409e847b155a003223dc217044a01c409e847508f6165a510c2f314412b3e404840110312afe406881d0802))) (q (ReplayFast.packedGroup 6 0x10c4256c3db07dd10de5248956883f0f6c045843107dd0e2e1c5806a86df0e2c006436980aa1d8a198c8490f8a214c25587ea85e707fc17b41818e021a9c36a84ab0ce5024e1f0800d020a10a2045c4e7002b13f40458093058e0052072c8470f860cc441f401589fa022c279809307520d5c1f0801106de0bcc0c08711085210dc20f8015021204ac4a04015802a024c1d4808b09e60d5c1f081810e220da420f82f3085204140728633001a10be2b2860e883f024c1d4808b09e60d5c1f081810e2210dc179842900220dbc3a7841f021204ac245881b06e62a3220fc08b01260ea427985010e9e0bcc1ab83e103021c4421b8057012a0cfc26b89910b962afa1d1c2fd041d0dce55f85d11109022e27e8347011503962b1860f0b160f2a045c0e5002a060401085b301260ea421883ed087a022c3768373020a22dc0a7893881cb0d1c049843b06a6005419f84d701161a242808037087610c41d1895703b6107c2d2849f1492041c072441f8876255c28e841b03ae12b4524418189fa024c0c08435095d0cc60d987e8830310bc42c818108ce00da0c0c41f0662024c20b8743030212be42c842f868e107e049801501160ea420f84f306ad107e20c89570862075c5248249083d075e12381d705a5107e0348ab9085d0eee2d7870483031194234800c812713f4049832f07c210840c084670776024a0c0c09303020cbc198804d10a110761a588550c3e20d21a5c61d0c4e20e20c0c18103de024c19783e10302285420e834b102607b423a441d81260cbc1f0842701fe06044d485f08303024c0c0846707770d1c42c42c38512217a0c0c093065e0cc4026803682b70eec1e48596809b0f8450a804d0e860032081c5ab0c5e256a049c4fd0206056c20e808b002a0604049842311f60b0c257866a81270054045841d02b6040c0c086130bca024c20f873f084e285403482c30a3617a42ab8ab0883f184c17980030cd6119c4324093802a022c20e815b0206060430985e9012619aa0c0c6130e7617bc0c0866714621b5437b81db0c2a12bc36941818e76060439f8a150daa1bdc03486211562119c37941818e76184c20f82cd059e09240f0851300ce224c55841038a021b9c00a808b02b606042f284f309ce107434484d706de040a2f2c12d083e0b02081c2d5020616742d2847b0e7e1b54358802f005a19cc34c827b02ce033c380447b8b4a107c2f24103867e11ec1ce82f313621bc423d841f095a0b4c0ed81e10a26015c09080e502062b1a373c15b0116005439d85010dcd1cee12389728dcf139c279818102b6022c344801509ae17c419f86e70de309bc07246e7867e1b9c20f82cd04920392373c73f13e112b612489f088f7109c161851c81271074256804d0116155c238826f0a32035c1b780690126252c2fb88028583091c39d426f88e2092408383e5158d060628081810d12056c045841d1462076c211810508420e3c2738015067e135c16082cb041211ec13742c18cce0b040ff80e5093e131c4d1800a81cb1b5435886990d4e19cc560816701c912be2ab86f08303022c0ad841d1462076c2568519095e09bc0ad808b083a10841c78423020a28c40ed84ad0a32134c25788fb0cce0b042bf86f700d212b428c85571441056e0ad86130bd21b9a0adc5010dce022c20e818113be109c07f815b09e61a2426b85f1067e0b9c02b834f15462a0c56086d90d72174c41e87d712661f02373c15b006d06060ad808b126e091c20e801512c2075c16582e7006d056e280808b083a24dc27984e70d1200541b78181110629943e680ff048e2ae42b281dd05960bdc11882270b2e056c2fb85a88303022c123841d002a06044b0859d03ae1dec3734975909a173442946e78116107412385a90dce25d423785f706de264a4bac247084225844a681d700e22a1a4b0c42108460e7407f8056926f10740458ac913be1cfc35a89370ba61b4a49bcad10da923ee20e808b14620b9c2f847e7909a20f43eb87c10fce059c067457f83ae058220ec4fd07b6022c20e81ed10b1107600a808b09e60f6c1ab80550d1214040c3805306d20bcc1b7857f083a21622decae10f8915fe1ed83e30b79107617b89850b4e168c1668977083a2584241857d0afd1cee0f182d28d13022c00a823b0d121cec1d483ed12ae1bec4ba80868e7713f4045868907b6005438583f3016e02bc39d834f04761bec02b82cb03ae1b5447d86f28e771a2404582e5002a0f6c1f980b704760dbc1a789370df6015c16581db006d1a2639d84fd0d11264e0058961134608542cb468990b2022c172836f002a1a2439f8937132600da50dc84d0d8e1f024f2c3010fd1264e09685bc930b0414234842492c32a6c005493788ce29fa475c55714f51a2611d839d05e61bec25782cb126e021c08384cf03b6075c55d415d87b605720d2c1a504e504de1ed813714ee25340378114811713f404546318b5618c434448858fde10043f8483b831e2582403c0cb0e2d083e1078800900729d428c47f98166295a026c38f00991f9614787dc8fa70e3c23284208f9b108c213846f12990c7618e88ea8dcf11c403780150042167c3738423073a25342ab80dc8ee70ad402b42fb8fe21f8417d80f6811713cc045450d8a1a108204fc09f0b751d0e28b821f0a39159e2b789ac849f1f943e98283049d) (q (ReplayFast.packedGroup 6 0x42fb805701fe14a40108783061a035a294c5ff082e14a42d2881a8f07000401086f1071e2a9c21445f78aae16742d085e50a2e1bc41cf852886d300042ab89ef11220da4315850d0dea182430584710bee105c44145f795961dac006800911ce1ef439786988a1b01442ab859d122e07d44434369800224cc448855713de060c17883690bee0ad437a86090c1611c407a800d0012162a15ac55713de01542ce859f0b6614342f28519056a26241c882c9125e1e0a2fbc00112660da444882f10aae27bc0c18055148207542fb893708de11c4374800d0f0524de43880210b162b344c545f78aae16742cf85b30bee17944c48871084603743c149338aae119c31983d90c12165c2ce875a912300042ab89ef03b621e428c851b071e11ec17c830b06120c34004818088f7167423d80208317062c1ed8933064a10f444849338316022c25787cd0ead237647588dd00ad24be238860e8b171bdc2e8866e8593167c30285b30592108a087c08b0aae23ac02b859d0712043c56a858b0c1523762ce838911b9062e0c5885890bb17fc42e842883170004233863303160294319855708ce18242d9859d1152183c3018a950a320e44164892f08450b2606e82c9062524be20781f113d923ee05989fc82af086c0ab81ac90ff041c03547278e4e107a323c831080a205a20ec28304c900160f181608003140400084f310aa23ec32387c71086135c20e82950b761b6435c800507ce21fa323c639086a191c54848fb8a0213cc00087c710ae210c42a866b15160a5436c86b90d06001447d8839152210443d787cd0fba1cae16f872a91f712bc55148b985ca160c340457f848e15fa43fc0011545211619280d682cb091c16840018002211443f8613083a22e40b248e9886a17a245cc4350d01018e25488b900c5087610e82cc8f171e2c21148a183a60b2a442c43b0c8f0afc4e285e90456191c08b8a77124d21fe3358000908b1874000480b801a28e23fac3250ab626b22f7c9b10bdd1fa612188a0813b131c1ed86650daa14c4192839112ae02720c5c3d7031500062808000814b16140524043808610a23eac06b0729035e24f85e50016156c06b47c18ba21fd23a7c49d07221c9a39dc0ff081e1d3c08e8488872f0e2409640e5893a0e442f2861f0125000600080e5072e14b454146cb90a6181e2e887fc87cf0f6c21d83ee81cb00045418397011600043d480e5087617c449381210bae015c17387fc81cb000407281658bae1ff2072c4f300020e5c04587a902ca1f641f380e504821b2c09e83050cfe0e3c2ac896915aa076c10543e780020e5c279808b0f5205943ec80e504821b2c3038305060e168c2f2867e81cb1f0c146883f02ce202c42387e90e7603940c785e30d1e1a0c1f3825082cb036c36485eb041615f40ed89ef10f205923dfc5cd1099199626386d5093a299a303c307060a19fc1c785590c0e146a263c49f048e131a22dc24908b50e5e00085cb10a5059635386d4808704b408386d48003010c279800102ca0ebc3df843b0cca1f041cb47bf89e6010c2e58840883f255c51b4043800205941ed8043087614b444240438002059426b841f0a4214c42c18585064a255c42288e900861efc3ea82910c81010e47484d700862b0443f80048f6b1f2c32587b491d3255c1ed8891816e0fca422c48d023628aa20fc41f0b96212220fc00102ca107c04580438a0a172c1a1871b0f2a1f1442287db0b7a010a422c7cd13d50ebe297838907aa0d3c21c83ae901310443b0425380ee01e419341658002059412947c1936222421cbc0c50fed0b76004890e82cb199442c40438c960a5436386d90d721a0c1268165140e0b741cb80428f5314b41c483d5087e0eba365c52912fa29f2364c0db0be1199621a8639138919863ba855188021de2294c2cd059603fc0f543438bae28ea0c5c52f0116062a181c77508161e02129c5cb153907ae0ed8056831714bc1c48433075d05a601480270989043e1c483ae814b120c298840e800313cc00085d3107a2b3c50d86d90d7200143e687a9095e1044419400589ae0cfc4978014800313cc26b80370bbe174c3c687510e2a20f442287d70f82192c0b382910a4216ec04586d90d06094c4048167052216ec36c86b90952192c1cb86df0d86233c00286e30ca61a0c0008551021e0c0c0f585290d960294330410f8522199436481690a5100060b382910b761b6435c84a906861b7c36186830c96062c0b2810f00020942129c43b124e17c404d8252912710d4444c6391205221604583ee90c310c4481485f82ce1c6241ac3ef101d05d60ba817d041628320bac1ff0a6612440ba80db071223a2409c06f08d20ce206cc53d086a0362064c0c90059200e42c874b0f9b0f6c430477b823210a23b1c3db08621c2a3a7ca31084a169c28782d08e77279442a472192ae2462388c43d081e2162378c30d06120c2c00486f08e0b03fc17b46f185f20c2c18686f087170e2c55546f18cda020c4a2890f0dd20a2c37847018d22178a37ac46f11111bce166841900411bc63118a108a9f0c1c182800a8a97063c2a5854e8dcf091c1698227020a002a353c2490e411a26172817d0415116e083866714920b342148957081e04941cf845a8cff00244a2462184821bd230fc55b0cfd103e219840e8bcb0e3c2ac8516895f) (ReplayFast.packedGroup 6 0xaa42e4458b8c02162c05286b10c811bfe2a084b28c8318ec1ec85c10b92122c241859d0de6052c207818d017607e42cd46318e86024428e460193761ac406242878c021a6c143432d8c76172419686f2850f0a1c48f458b8b1616bc320863b014a1702201c7f108061e822c5c6410b160294318832d8c760f64461848301d20c5c1be832d148518c605286310de718ec1ec848b0906047c207814d00de01b439986b78b36166429885748c6318ec31885f50aca0c4c09788c28b17190431d858a8d63029446246a38fa2199654b88568c8319944de86410ba226da332ca3d106d196e15585c68c831fbc2e8880c8bdf20e42e988328b1702942e4433980220f8c2f78428822f045c08e8339084a0edc24445858c6a228c1058a04844308840d645478b161eb201ac80f006a207a1f8c06700d601a4286436980121612052c4fd01490b9e1df8602858f04bc24540a580020b1c1b48001002a0b1c30988650aae22a4304859d07e2183c05283d912662a5420782e6858f00543098aa50a8e0b1c000454787b610ec18a443f8a8e10fc2f4460388421adc21445f78a9205cc25c45ef87860e52250c06f094117963b5865b11cd023e047872308520e7c211435d887a255c1ae89e903e6146217ac14503ea0bd22f0c12f027203ca2c6c3891129162e40684031039005627980148b0718ac442457d861a019c22dc3e308b511ee2a080bb01fe1c821c0c4910bc90b9e2118489059304ac0898aac857b0e0402b40f5873e10a200ac00101ea0b9c00a426f84161514349402187560fba00ac015000203d401086e512ea09bc2c1832501fe0af2137c1e10aca0c2c30f847b0a3502763728565061602741378043849210da010c015000203d442980430042167c22d82c90b0615f4332801512e9010e00a800101ea214c185830d0cfe158c02186f5115216743df83f1871e141c3bd886c81cb0e3c3934043800218cc42c8001002a03d4429830b061a19fc2c183db0f7e0e3c072804281eb000407a862b110a2af4000862b110a0b1e16383f086d318ac2ab852d06d21822283c3250bc90b2630785570f7d0706319850681eb1b2c00ac0f5038217bc164858b002a173454e40f5802a03d4567458b9146082c45c40158bde000400a850788ce218200ac1c105920f6c3ab88030e1602d400a83ab12ae080404342c98002141c55e82c88b0b002c00686988593141c00081c101ea135c2808585159e162c18482c88b0b0004173c1ef0416151417388868a0f00042c2846700021614238846f09ae140456086df0d8617bc44281c101ea163442086e90a0e16cc4ad458d81ea17342f0458589ae140400085ef110a070407a858d0ac61bc401085b30b0910de20c84368bdf0004315863301ea17bc2f045078a0e17822f7c5cd150917864198405103116362b385858b0a162e56086df0d860e5c283c5cd10921f6c3f587c5125a141c3254585909e1f5c2bbc2df0fcd159e2d98a50872f173442041c1800207041cb856708ce10d41f8456783820e5c44288588a5322742d9806f00e2158c189860e8a1b2ab400686a287e30fc42cf831487e318242bb8882872f03d455242fb861e182a164c5b30041070600080f50c562a920c5c00b0ea503d607a8531064a16142c180010382062c233873a8317062c42c42bd87ca16844ad418b81ea0c940e080ff0002155c29885210316135c1ed843d083e21b4213847104de0e4415a876b00160a3c34c85010c82243a15ac30b098e01a20e0c0f50b0600040e084670149070642c82b501ea0c9400085830a5a14840c583db10da07042388501057a17444c486e90b661bfa15ec7b50fed07061ed842301f6070215ac0f50a621c44192410f8012239c3b585e1121d03d608782bd110a1434000818b021e0af416482fb009a11c406b846f011614042c680d7030601341ed806901ea0fc446e40f585e2155c15a80f50c150bee23880d70aae10ec28082fa8593000415e83970aae043c1ed86090c1e16742d085b3152a180c28c83130ede0e4416480dd0862255c4f7806701021d5a15ec0010c56062c29482f1021e022c2ab8501057a11bc23880d703060bec026858d075e0f6c034856700ae0fc605683f08acf075452042fb88e211bc4ab841707d2159c24e858c857b043c1d7852907b6022c0008557057a21c421180dd022a249a15ec4d70316140456086d710e61ec429480010c6618ac15e80210b66262417d84050f810af60878957000218ac0c5852905e214042ab89ef030629040ea84d715821b5c43987b10c660be415e858b0bde0024188898901ef1f0420280f68bdf0f6c045838f085202241fa4529800218ac286c501021e0f6c0c5800109ae2b043d888910db2255c518868304de013423880d70d621a64339872b0ded0e5e029805511b90da62868396809b12741c8804c821f14040c5800109ae2b0436c868306d2043c1cbc20b11050dce1ec878a821f0dcc0c584d715821b64341836901160004087862b0f52082c2f7410f8316135c56086d90d060da40008557072e043c07f85f70f7a1e0c23786f30a511ef606b830d05811bce000863310b117de2ab859d0b3e146430f842303c611c456243978002155c207898f0bee0e5c37a85298de2182a1cbc0010bee155c294805307120e5c475851b0b46169442e86f28a53))))) (q (q (q (ReplayFast.packedGroup 6 0x20f23ebc9630c8d16f63558ac10db21a0c3f3824f0b9a16f43eb48db8ed2236c3b248fb80721c0a2b7c47108de127c005856f07d1239e022894e91bb03943c9800891430ac40e344fb89f6282a43fc3bf06661dda433c30b1141218618681051491024e20d81050126062a3ebc7db019e1faa300c3090c011f5637d86f28f6b08ec21b41d78832255c0eb80428e4f1c9c1af833c8e4f126424d8068883f119420f45fb8b6617ea38fc8710842108c1c480fb064a0372072c56d071e025c07246a78a3607c42ca442f861610ba130c30904c1114e21d8aa48673041c07a833908520edc2ca81f103f61a9a130c2610b6609042b38a490aca158c08284528da31b442a94705892a05cc25a46f3848e002c0ee8a8f0595192e42087db0c961f122bbc683133629cc420438b871617343eb40438616010c034438b8b9a15da1b1c5b109320d8a10fc5b1043e126c1c54523909a20fc2918852849f2104544824e8dcf0b7c04f46418c060e543bb80530e3d18de11d808705c207cc16845f58aba17d22fec2470bf9005e16f80168ae315c438943818ece0dbc1c087d48c03090421b45fb861e18422c5c46f08e2003200bc867002d03961ed846f0ada0e3c0728429093a21fa2c2c009001a00aa2b8c14f0236047c1f9452781560fd2137c6711269040e05185ad04de040c31787b0820709bc05185ad09ca18bc08186f50aba25fa26ac2a91439132e185852686c715c41b184ca89a70c043f544c189820b4a137c0a30b5a1394457826e88cb076c298851881eb041c07a866688b7014c4c6426f84de274c2c285cb137d0e061e183bf09a903d607a893e865b0f841f1832c858f0b1c03f85fb09990cb6017803109a10cae1af8726858f134426984ca843f0f0c1df84ca8147028c4e186ae838718ec4b6417f877e0dd208bc2470dce0b2c16981fb0e09028e35785b90146162c08b40a38d5e18ec27e83d90b9217042d7817f014618dc30084650de505fe4308469058d028e1c086af09fa18ec2e085af0b4216742e481ed07b205fc196846508d21c0c3da84fd12da070c05185990b36087c19587cb059505fe27e863b0c821194234817f0a8202ec20780ff0d16047416643818d5e13f431d85c10b5e16741ec845b07020cb4234886193e6218418d438189fa1904234838088b71abc27e863b0b8216bc2ce85c903da0f6422d8381065a119438188dd0f6b1ed4074868b0866106437648dd89fa25b40e180a30ab616621c0c3810a5605fa461c493092a01a222dc46908b522e62d0859d03c20d122a5c76b05ba0034041866d0a961ad244ac59f0dda108a449c2a70b9122460fb87cb05a100ce01987dc90c3085c2cc40a38dd2296c3c18a630cda1944051876a90bb1bfc25983a100ad1cce2078a3088b71c54082845b0582019a38ac06d00de1cca32ec7150ea21e3432e470d8e1a1d243c2865c843b087416842198b36164410c82368fef091c50b477788521ddc21147f584fe0992220c441041616fc0bc84b48fdf07fc0c347cb84060bda13bc02d005e09da3dfc38f154e109a2bec2b500162a3c2be453f8a7e25ba344c4910a661a243dec4b9011612d2310c5cb1039114e03e800d0e2e19b43108452898329240f3435b86b6130239dc4f10e751ec623887a9861a18323d0c653064d1e4e186857c856b0ad4124810707c915f608282c100da11c4399857c8ef7140c32d47338722024a15ac56f03c20ad424e83910a3d1abe2dc87330d5e09be31a826f0d011abe4e08a250b96274a2c2c80d0b96203a08bc5850f96045c23284fd0c6f18ec1ec85c90d5e1c0a2c2c6370b0a1e8408b46378ba218dc3ed47338e66216239dc49114311cce4dd8733144a1dec2c285d70fb90a762d7829d11e91cce2c587330e76119c3fe85d710a91cee2c5885882ff18ec27e85c907b21e4c2cd84b5001607e40df817e8b171ccc39d84670f522004125858b0c6f10d431b85e90bda080c177811d0c6e1a2a3d4c73b0f621ea23cdc79b0b811ed62e085c90b5e0ab23d8c637086a17b412585e904060bbc08e868a8f531ccc39d87a188ce1dea3cdc0330b911dee2e8877a8f2718ec27e83d912011e2e1ff8a5a8f070024006800b0e111cee39d89ba8ef7175c42b473b944a0312399c73311261cea3abc6330aae1d0e1ec85908e77045c3654733822e216222cc03908b113562da84d48df318e445183771409152e146854a8a1f143c37c435d89220d72294c62b0a5104de1f681368e5704f4566472780262422391c43d11f51c4602887f4856b15bc15a41a58b6a069237ec5b111fd1ac61ef86fc89ab126c26a46a98b66294a023c48f008d02061ef80808a4f16c43c943a3893e149a15bc2b7074517de24a85f68be708f452a42a18b5e0a822f7c0710f35162e2f98a96887f04ac3544141865e0502022c20300890ca603b80790651100e29989f8870314ac1c04161877e0df208bc6b10b16029431a8117138a10d421f8161136a100a21fc491087d058629686350bd6271410581f510f207ec4c383650b26156c0ff8ad30bde25b40d585c10b920dec2ce859f0b420384073851d02c2106c04c802a8bdf18d44e284350807031420141178b16161431a85ef086a248c2f48967022e08aa2f7c6b10bde03144dc440388061fba358c58b014a16ac31485c0887f10fc29e820c8c03) (ReplayFast.packedGroup 6 0x5e04e8957002e155c21e832513de1d3c0458043075e160c1ed80810126023c03380dd047e02bc04c81390c22167417a8519012224ea049c081002e155c5128195013a255c21e832501ae27bc3a7808b00860ebc2c1879311ba024c2c2803107da0dea040c09d12ae005c2ab843d064a27bc3a7808b008628940ca83af01a2023c03380dd0102184409783110ede1d2c05580ee810316843a580c70101023e00b8a25032a022c04e855712ae10f4192808f01af0f3c1c786a681a3255c2ab843d064a27bc2c18a2501ca107c3c981db12fe16742d2807d0b0a146c308841b0de20b4411a82f3039102761ed801710da289404580430aae1c7c047cab50cfd022e0218a25032a005c1d785570b060f6c03682b50bf6022c04e843d12ae0c940a7808f0e9e1c440ea823101ae16742d28491083601a430882f9021202bc04c80d1112e24c44c4827d0c0e043c36b887301ed0426178820503061d2c05580810dba02f413e81090d96043e0ee85ba82131b5c43982650fd617443ef409d87b6010c2118017056a01b4540408b80da01c42d881e5092e0b1a021c47108de289456e8017013a010c51283db15c5010e00b8043011602764ab84170e21010e0218347144a11c423787a4811f0c943b9408b80860d1c2388017144a1d2c3588723108a01a2021c47108de28940ca80170aae160c02184ad087a255c2b7835d082e0c943a787110a361b9403e86e90b0a02440f881c9021d010e2378a25002e160c04e82b50afa23742c58752802f160c51288650086005c045843d12ae10e4047834707da024c22940f58d5616ea049ca2504761bec13080870c6e218412c817702e2041c0a782b3005600b4076408f8342005a045ca2507b62b8c00bc01706a6010c2c18a2507b6024c09b80f50aba057c2b285630852180c164808b011e00e407640f5811e005c07a843d012604dc1a7834706a6010c51281950b060f6c08486110572053c08a830f04d614341b5837100722b6c1e5808b083626041c0826d010104561ed84a10c820572084c017087a024c09b834706a6010c51281950b060f6c2d885b3011600e4084806f079e0574173837c82130f6c3bb864102ba04ac07640f5802e024c09b89fc8127005c0218a2507b604240af85650ac6108421480f5020a024a084c017069e289402181950ace042421e895707da045c0e985670b060f6c45b80d30492224419c41098086159c00b8353067e28942c1819507b610842118667129a0efc10f810501fe0f3c45b874b02ba0df404d80390f4e25d43e486ab0b761b6435c868310b6093a00bc017011d02e60cf8980811f28943a54017895a10e44ab843d0212010c512819507b6005c05d87050dfe149c24983f0802f12b421c843d0212023c0218a25032a160c1ed80170b6602e428683110c2218342ae858111f6022a05cc3cf06fe0dd401c83610115005e2568a250b0610ac08483db07ea026c05c80168213010c0848a25032a0f6c23d84ad139212ec4718957087207cc0bc81ff02e61694249826106720b2c17c8180821328943a5808f008628940ca83db022a10e4084817f020a0c3408b84290dda183443f858106e9042607a8107021210a20bfc043144a0654047811512ae098421e842b0b060f6c04983cf06fe0dd4069803906c2057404d8017150a1aac1c54093801a19fc0498776822f041418686ed0c2104561ed84210846199c082836f0212002c1ca80310b0a0f543d94109879e05fa047ca2500860f6c038806d0aca12b421e81170bf60424008808f0eee04540e9c74b02bb053c0eb4109822e12b421c843d00da01c40218a25032a0f6c3b383950676217451281950aca01c4256843900da010c1ed81170ece0e5421e810910fe05742c1808b146a1d2a045c33d011505762d8879c822f12b44ab82310856010c2b28a25032a160c1ed84cb0616159c0e98611044e16742d081890dfe219c16a874b07ea026c00b87c90b7a00e43d1811706f5005e3ec88530a462a4c00b411786b21f5a045c52302b9010e512874b0116010c512858308de11c400483db0e16045c4ba80b993362a12021c0b90b06022c007846f08e200240088043154907763d184d90c8d074601c81c8832b139c00a415d8fb21ff441f884709da1f0a05cc46f08e2022c0048195017205720cac08b144a0f6c293874a817300442c181070e7e092418582cd08b60e52045c47108de289456e81dd069e0d1c05c847108de28942b28069047a1f5409b82af087a255c11881d111ce0654045859507661e7c1b88938855f11bc238834f068e01a43ea815d93be05720eec0b903432894401418b8176251a08bc30b0f6902e6238846f144a2b7405c8347144a15940348117087a255c1f6823103a206541d9818b0e95065618781a1044d045e512874b017229dc1a3806913be045c0ae418b8f3e03be07780ed00720aba08bc56508e211bc2c18a2506161bcc07f81dd0f960bdc1d98117011608c40d081950b2a0abc1b88712817311c42378a2501721b942c5818a81730f6c05c84f311860eb205cc4ad087a160c1d980b915490cf63558ac10aee1b620ebc459055e03ba05cc4ad12ae08c420b84190aca160c51283db061618040e9843703ae1e7c16782270b4a1c9c19e8045031200541ac859506da02e4079827d072e1f5c4ba4397872e)) (q (ReplayFast.packedGroup 6 0x4542988325005e207a07dc0fb084d04562aa84970b2a11fc23e83d100120454196871e822b125c0c0405387b2207c2cf885504d603ac00384e90aaa16541928531005f1004204880f0ff21eba003c6390b1e161c11a8007090200bc02b814b0a6900be2aa8497005e167c28b8115103d00be2748555092e00bc1184007846a155424b800700ae13a402984cd0b3e145c40f839f022b0e74200883480a708d42aa8497000e015c274802f837a145c1ce837e800f08d442b84e90aaa125c029802f00de1f4428c851703c6001c0de82711166167c3cb814106f1001e2748555092e001c266859f04d900be119822904c21fb41448857001200bc400811503122672017c233001215a4130831b00a613a42aa8497098e060428b887b07820e34003802f01fa1bb424240eb89d2155442a8277046a08cc0dd805701d600241e8881f08120a1c0a587ae81d709dc11a855509d206ec02b8855092e03ac00384cd0b3e207c13681470a2e1624143c401101e110c24641bb8a5e0f5c2c840eb84ee08d427481bb037a21542aa8743064a16240a3848b091a04ec221812301d60c7208ac9ab0d36045213bc4e90aaa25c2138c4c904e109ae135866a84e3125c43d832d04db1e5c43d426b8c26125c42a855509d204241a58377138909862da819f09d208c2127c5610abe0022118c497145d089e56c8852843f0744450420f89e60eb2102c0b5026d06ce4ab870a81730c3c18880b9001105ce012802704ce1cc20a7c4910a6603ce2f484b3016f0ea410640838622002203ec5ed089615aa035c51b028a165c19d83d1072501a605b814280cf0fbc1f983ab099d013e0288123009d012e035806900ce0022018c4df10bd00ae0f881c88017050c2f8400789d2001a004c717001a002c03e800900960814328802b0b5e1714151827704e218bc12083188057012c0158a2514c500ae004800b001a012c107866d040a1944018802b01e60aa4155876b05ba13f41bd833f06a61a642e5804b001a002c00486f7036612fc04140f3840a1944025820f02e60034005800900561c5c50e80f301e202d42e5811b0dee053c31c8445038627142a542058012002c006804b14b600c401584070409083e025800b001a0024018802b0e12296c1ff8205901607f627e890483bf21bc2228203003507761e987b2826f11141f9404b8cfe002c0068009158619fc0ee81df0cfe0034005800900021d4c005800d001200c4015804b026e19442048a5a826f050419f877f010605cc006800b001200ac38b820f040a168c1f580ed01e213cc280834f029610fc13e869905ba015c09b8477043e07f431186f70456220a10fc00d0016002436c86d70d7221cc50381670ed60a6c31b866d107619ba09bc00d00160024279869912062224309881b0dd216ec4bc8136841f11142e786e8840b0cfc006800b00121c2c3b584f30a021a6416e829102ce281c35e86bb117e1b7c0fe861315ca11dc2f2824d05be07bc37b41df8cfe002c0068009006200ac1be83d90ea505ce005800d001200c401584d702e6020c10281df0cfd0816005800d001200c401584d7040a1a340b980830d32136c33982a106fa0f644058a5b0126101c328420580160034004803109ae00ac1be83d910160dec1a9878b0e1105ce26b800b001a0024018802b00fa11540ee86d50b5a05cc2e041fd8b76135c005800d001200c401581df89b20da41bd837d06a60f64384840b10150776005800d001200c4015875307b2139c1be41cf82fe20da049c0390ef625b4155859f0ae201bc03687030b1e195404981ce83af044401b8957092e1554232414d8e0601bc1e284830916047c0a641d5933e0fca0e9c3dd069a0fdc02284b883831df400a87988343173c3f680150fc5065616d84e50b9606544628838832b172c0ca895d103d06562e58a1d0552139420388c50f5d06360288456830322cc2aa887b0a2d05760ae88390fda215c40f87af10020a4c143417f8f5a101c40e41738b020df20afc2d1059604d44f9415d841e0adc0ef4117932a215a08ac2b704c5043e524870f059903de2e985d5104d03be1fa837f0b460f7c2c0865705fd0396239801508e9000600a800081af004406940a58bd20e9c2464081877a0f24245403587ba0f7c3694017802e172431d89d2802f0aac01a4015802e020423380d7002a0394040846701de03dc05285570c1222a42ce8109081e0dcc47541098a621d6c2c940f78102119c2ab860911521674232873281df16c4494401581ca03dc00a86f501de25d207bc01501ee19fc072810912e9022e0bc818c802b043c4cd80f7021e039408a81170c46022c0408467002a0f4437a85630b2216642cf81fd081e1224210842302260af209bc00d0012002c35a410f81ca043c00b8a9c822f0204233830d020a1ec444a859f0866108a08ac08108ce22f2087c10901de03dc040801711a62abc3c141098102119c077860d086a04d430b88a7102503de040846701ca03dc08480a50aca183c10b8970821316c42b9860881ef03940408467085d03be2cf808108ce10d418a40e58c66020206ec5650085035e2fa80a281a304143bb40c783321bf204ec18f036d024e0a881ac811f100439e408b94b6005c20087828103005c040895d0145020600b8858808716cc17d40178382005c2c18a2510c9) (q (ReplayFast.packedGroup 6 0x123c27c801712ae10f40454259802a10ec40784351072110403186cc843300bc17389df084d039650a80e5084103ee0178125024203ec1c88098834b16d40d2880704e907c6218810508d224620aec0ab07e9040e009849f029903be0ff812100ad024634d895e80cb124420185330c6212cc0a08351069201c4048814c80c7004442b825901021f1c421815d0fba07c44258103002213f442b80630b5e222c01d81bb082a13f42d7888b0fba004442b82df0f360a340b38065067e25445034065848203bc1bf8a13079e043c12183070011018e16f884310961f1c26d81670fda01940318687067e233c3618a4d0431040e12f85df020507c604089d3037600440f883db022107c627585ad11660d7c24b8081082a09242d4415d82ba13540f842eb84720cac11e415d81020bac2d0823904760c14008815c860b0aa447a42eb83e206cc008811083670aa405181b3016a23c419a41f18102082a0bec0b502f904d60c7828102ce088c4fa400f826a003a0a6c5190a3a0f0c1c940e985960c1c18280088103020400889c305b6028c0884081829a13f431d85c907b223642cf808107ea039c18b40818c7623642cf859d09fa0b6c0a685c907b2270c1a3834f05d607f407380e91456295c245808100e201b423b408194be02041c986b70aea15ec0f8851c85d7028403883c714bd05361ec863b09fa00ec16d814c84b313dc462801103761cec1a981038ba20cb40818110808f16b412c804684bf004442b425994e20d4c0858151120d02a60548098843b155428c4007894616e44d284d9000e212a0e9c1d3043a108c21383c10011074e082889a82fb074c0be853907ea09641a6823c83a7096c12f85a503a608f2025c39905d6113c1cc85bf02fa012c12e85a5047a0d3425c404b873205f422785bf07da12e42fb804a85670a8c159436d82b20664015436b8aca0a8a106c2a504190da605580f086bb00042c843598886240a08bc5df0b96045c00a80f686af18cc1aac95b06970a8c30443418546183a19ec541128d0cee2778000867313c4457404b8926012a196c01106390c562808958825f04bc4a1407d863a01f4027c315009d0c763ff86a3002a1d7a03ec07d100218b4035407d8c7214b447489ae80d700542968557138a112c1bb844900d601f218cc19f0b6a02bc13d40838b66020a18ac01510a10c4637784e905460f644ac42fb8c461b9a0ebc1d70d450b9e0178ac883670f6c0d942dd888a2222130c0151521091600a8a788487090413040af94da02ba085c3dd048902be121810a809702bc02540fd81fa012a080c1010095029e053804a815702ac02540a98152012a083c107009509161ef804a81130224025410b848a012a007c00f0215034e00780d2859318cc24442c78166111c1a983f8857b20342e788048227047408981148573134c42b42b38f520022156c0f9058109de1608a61012d09261238248845b02d40e242238502136c4ec4219831e0a0426d8a26841b02d42924161929a0edc01c816084171ebc40f8407107106fe53b83ee837b0f3c1be4017802a005a0ddc1bb002a004401b41bb802203de4cb80f7109d05ae4d383990a921a4a07bc5d91055037607c82d2802313f4008406b83ea07ec035408391a6033406e8082802306f431a80110d0214b445885ab10a103ce2cf83f28133026402540cd913e0a8c45240118c6a00442e0402d819a00b2027ca230ff617744134011837a08ac0918545073203cc02285430b42004407b804f056606fc009803b06ae0c5a07bc1bd0a8a0e6410580f30a5a08b41158119008a14840dd80f6802306f42a2839901e614b411585430c6a00440de85450732082c079852d045a16b42d0822b023201142908635079e05ac07b804f0566004c01d836506f503de2d585af0b5a168442882cd05f203dc13b87dc837f0a9c12c4011845a16ac2d785a10246047c08c8045121a0dc400880130b92013c0b582ad01da034c09c86ed10a106f631a85e90bd606fc02a8449089a0e940de8893043106f631a8125043206f417741bf916218d42f485eb024a015c06d89b103f6166c1ec86350b5606fc2e489af006506fe2d68635110a1aba079c63509e214f410680f30b3a170c2f485eb024a07ec02b83a9074a25540df821881e714f4278863501e502de05b85e8841b18d427889d10a7a18d4278859b1226083210ac223042a164a11fc4f30a7d02c60588a08847b08f411f804a856f0ddc00d42a388d60a8a15ac3c901c90ace1548a4a855f124429589ce854711b400442498492012a149c2ab14390a1e14f8a6884f315642ad800884ef210c42587ed0f8e0a0413b42718c860d04322426d8a5a156c28585590a12155c0048135027a09b4138827905a2169c214811084ef2264479887684e30c1c33283070fa109b60228617022109ae28c851f07420e4a130c305149d08ce059812507e508a64318a46837b040c22881bb8c6a05aa0c0c2d1059604d418d416b92da10320b2c43d014502b6056804a82a721c4333804a828f0f84460411583c60592075c3df07ba012c2d1835309f500ae0b5802b0a29014e2218354806b168412b402f87c60f840254007939a13a42aa826b10aa03ac003802f0a5e0f5c2ca402f90aa09ac07584e900a608c40cc802f006a2a42017c4e90462001c24b81530332) (ReplayFast.packedGroup 6 0x233c0db818f0eda062437186530c2a01940b182f905fa0ca40ba877105aa1da411d829b006a09ca06cc0b70361027604e8769042601cc02c805b007e017401e8041009614dc05b879109ba186c3278073016e1e4430d809d0ed2016402d803f00ba00f4020804b0a6e1374084805900b600fc02e803d0082012c29b807900ea02dc3c884dd036e063c3b682390372058c12b829b1011027602c805b007e017401e8041009614dc05b879109ba06bc125809d0dbe233c46d82eb00e602dc3c880d90bae1dc40b5830281b307b43b880d90bba1df204ec0b70f2201cc02c805b007e017401e8041009614dc26e861d0b7501ce05b879103ae1da414a879900e61e54315805900b600fc02e803d0082012c29b84dd043616ec3138781010607b43b68771013a19d441d421b83ae1da405b8791052a1e6403987950c56016402d803f00ba00f4020804b0a6e13740d786df0dc6233c32988db013a14f43b6888701060b543c086270651075e05b87910f3201cc3ca862b0df2280c1814073816e1e44311807283631e440d4c4090ef101ce05b879100b2016c01f805d007a0104025853709ba01cc14a85ba80e702dc3c8829503521da437186530dbe233c3cc805900b600fc02e803d0082012c29b80b70f22137403c807500ee06dc0c4818f0eda08e42d98329064e0b5416c82f90ee209cc13d88e1053601ca0d4c6e30ca602dc3c8829102e902de05b825a82eb0b7c194409d80b2016c01f805d007a0104025853700f201d4140809c816f02dc13e828511ee1db205bc0b70ed2075c02581af02ea0ca412982d505b20be43b8823b03521db418087990b56270c317860d0c160c7c15a41a9847624841dd8151035201c410d80e882eb02dc3b4805900b600fc02e803d0082012c29b807900ea1a7c33c817509ae136c3c288c50f3208dc3c781630eda063c0d8423780b2016c01f805d007a010415781838ba619720bac6790ed2016402d803f00ba00f4020804b0a6e01e403a81b7031e0a743b640b783ae016402d803f00ba00f4020804b0a6e06bc125828d05be0ca434f8679016e1c3426d88da816f17343c682df051a075c194869f0d0a0abc0b1824c8097012c05b81bb0f2102de11f8769007e0174020805b007a0164025865d016e0b940aac5cd0f2902de11f8769046e058c05b879505be188c3758328816f08fc0d7817502aa060c27085a513aa12c405b82eb8c72022a0c1c23f0ed205d401f805d0082016c01e8059009619740d7870d06921e541728155030508fe0ba81af09ce0baa11bc175046e1e4413e8a1c846f0a44145876904721db20bac32b0f2a00fc020805900b6017401e83210e1a08fc3c884df02ea058c0d782370ed21fbc14880650c26154415f8774846f0c8411f879102ea058c11b803f0082016402d805d007a1c3426f829500c90cae01f804100b2016c02e803d06421c3411f879109be05d40b1804b0cba1c6435e867d052a06e2190c77906421e4416d8781008e0ffc3ba404789c6231c023857913910c863308779139202ec20484050ec20b1c3c04175807e0174020805b007a0164025865d02ea1da411f879106421e541a4832b0f090d26148816709be00c446f81b8865708fc3c884e1120e0d4c330432182ea1da411f879105cb0a4401f805d0082016c01e8059009624ac386816709be019402781ed0c4e1e0212dc0110f2908fe02581ba83af189430c81d6830f00443c8417582ea1e44008818682eb05d413e832b04b505d61958175046f188c3ca862704271be43c0417582ea135c26f8785091e12d411f853d010e1e540cac5d10ee105d612e810985aa2354194404b892e04243c8804b0f0a14ac4a3866080cb01942dd404b80f204243c8829500ea137c273804b02ea1b1c36f88cf036e062411882130b621e620c3c1950f2904260258795032a04220bac7950c4618943c882db0f010426084817513ce1e120bac76900961e540d784a302ea16b42d887910f32137c1488187116a236a0bac55500961e542738231031205d416f88cf0d4201e403b828d06520c84309861905f2260c3cc418785221854519417582ce01e403a828d0361042624b81af0e3a04240c38201043904260d7871d092e14ac10e4065916a06e2025c1090f0a139c29980110f2208dc03282e500961982032c40300ca1a240ba4237835e139c0848785092e14cc201871d0439042627381af00221e4426f81090c2618ac3cc8213852a139c03c807500ee16ec36f86e3119e194c0db832703120c0411885b50ed9042624b85550a5a14642c98109042608da19ec34707e90cae3bc8317881210043ba80b50ec10aae2ea8740852700cc4e6426192ae0982105c59f11ad018e40786a50067082c031863b09fe170401985c88417274c105806309fe0a4c15588e50b5e024a173c52b05cd0c160858a5685cf12443de42a782160fba13ac6230ea9097e311882884b316743064245892e08720ebc79913861e02045ca010f0100ce03182a70065005e00b80150116018c0b280a30176255c0bc835312a9022e00a808b092a124c2d1885503ae20e42058411101e1ebc1a9815c83af00542188a908117005400b81d7101e028c04541d7867a255a00bc015091e005c42a82451072138412c840b03ae203a122c0150862203c00b808b848a215200bc01500c6)))) (q (q (ReplayFast.packedGroup 6 0x16e0a281e305e9014e39e80830eba014c317805301061d742d580610b81014e02d875509b21d2403a874100a614ac2ec875080a7016c26c874909ba1ca403084010e7227fc1a980eb02f210143a287ab00a5020e03a82aa80b701d43a08027004a00a402d875501060ff435686c30989020e231845f0066270c3a2407988121c9202dc0750e82018425e80250052023c39c840508121d1439281690d821b1435c865f07fa1174231875d00b61d2403c896b067e020c045c5cf0eb1020e3168445090e0fbc1fc80e305fd01e6290807913c21d6203cc5210eae045a02dc06109460d4c02d806b075901d603a875500f201ee202874480f301d43aa80790eb218e4442807a80f301d43aa807900f7100439c407988620f6c03a8755002a1d7430a80270052278c3a4896308121c94385828f0e5901de31d80a3086228ac1ec868b023628b203ac0150eba00442e5875880c3018427e875480c3135c0138025005216e40308401080a1ce43a284c50d8a1b0c32f86df07fa117416e85010eb209d456040618b72135c01380250052100420284090e721d1439284f30e92131436286c30cbe1b7c1fe845d00c21ca416e875904ea1b1a030c0b5112e018401c82a5029208f411c80d701e101ae24a849302b9016e2cf85a3097a1d2417f84b3096e016c085873907fe10043a283390ea9016e3a4816f0076016c3aa852b0375016e20084050e72016c3a240658e7a100420284090e721d14392805d9392016e16380ba80b3139c48582171191012e3af85dd105501060f181db020203e41c38056807f01b403780e9030100f60088828806b00d43bc803d080e1e0201ec03d0f22270c01f8798806b1d8401e8791006a1d9401f87990b561dea01fc0b7030e00f6045804b0f2a00fc020805900b6017401e80fd0e1a019426c878900d61e64033819480d7012c05b40678b620272025c1ed007e010402c805b00ba00f407e870d00ca18e401a876509b21e24035818900ce1db402587710622257c3cc86910c3a1a7c03a406581b2012c2dd80650dc6194c03a4065809600fc020805900b6017401e85bb00ee013c32e86e30ca61e6403282f900f617342ae80790f2901ee035804b06520b544bb806702ae06b416585a10476227c03d4077807e010402c805b00ba00f407e870d009601ac0c480770a6e130c2a6806702ae16ec37186530dae21cc3b6895f065201943b882d505f20b2c104823b0a5a01ee3b481750f2901de02585bb0dc6194c37086b30dae21cc035818900ce1db403b807b0aaa04244af807500ca1dc43cc81c105f2027403c80830c2104262d880750f3101e6025807900ee16c408482f9064d0426305862d011503f602e805b00b2010401e803f01fa14ac29e81550cb903f6097808b006a1d9427a806b0312019c3b6804b00f201dc084879901fa0be4193869f0d22257c2f187710ed223bc04e4109825e00d43b284f500ba016c02c8041007a00fc0848769148a12440c140fd8c6608541a082a30aba096407e81ac825f184c04580350eca13d403580670c3a188c3cc87950a7a085415b83110e0a06b2084c06b0312019c3b6807506021c0434f40fd82a212d2066c49b02b901d6033876d009601e403b8301064d01ae045803f00ba010402d803d00b200d43b2806b0f1213bc03a82310cba03342e98798819b0f6427786330199036601a876500d61e2427780750c26187431387990f020f64066c55d12b20d2a035c075019a189c3c0861d0f32184c02e805b00b2010401e803f013a1dc4311879500d6176c32e40cd80ea022c01a87650a02019c3b680d90f2a18e406687990602019426c87850ba6053c3c640cd806a1d9428083d901b21e5431c8067019a256404e8313054604ba06cc5cb0f32065404ec63306ae256c2b182b2810711743ca8781085a11e203ac075010607042ee8770810701d42eb877080cb019c3b6804b00c901d6025807900ba016c02c804100ee00f401f809d01fa14dc041807501b21a7c19340d9806a1d9404180750a02012c32685bb09b21e1449e87750816036207ec7790b621e6420280d98f0207b405bc5cb0f2901960328ad6813b019c3b6830101071e640e08779080a10043c087750416020c2e78794810726c443740758c3618543c081ed0f2901ce07e805680cf01cc02580350eca1de420484010ec21dd414f80670b46167c2d3810b032e1fa417c82530d3e19342dd84d700ea19c43c440738116184c30e86230f32020c3ca40678ef210043ba808b00e61da4025807900ee0274371865306520c9c0ba82d505ae0be43ca8771088a17c412082cb059a07dc033409d806a1d943bc84090ec200e414f84010eea01cc02585bb09ae01d43c4819f14e224540e581f9030a126c057826e80eb135c01a87650ef210243b0803908021dd404584d911da1e12039c07303521d82039c239006a1d943bc840508021e043ba806180c201ca025c04b01150186030816d021501ce05a806102ee295a025c0350eca0a5c144828f0ec21db43b482390ef2100418b877500c205b40bb8304806b02dc3c88295006a03643b0403580e602dc3c8809d0f2a185402c805b007e017401e8041009614dc26e88ad006a019603b80790f421b8a01ac05900b600fc02e803d0082012c29b807900ea02dc3c884dd00e602743ca88ad0dbe) (q (ReplayFast.packedGroup 6 0xd7c1b6815c809308d401c82830b76027c36c86d705aa1a0c439825102c607240c482df0092207440f8545110d02063db84df02ce094434186d914b216ea00cc99f07ea026c3f08283003e205406a84d70a02139c3db8817031e059c1118135115619dc34786c1040e06d443b8267125a006409483b50105007e4cf835300d6083a00ec5b910b2267c3a5801d00f61d1c050835314e213cc1fa893d075a02042d2849501ce037c00f40a18f6e205452c8a990db220540b384df0522267c35f407b8e1628fc03d801b016a0cd40e2873707ea04940b8834f00ad007628080a30b7221644cf874b003a0282051c5b90e9621640598093023e0752050c039053e0284004819b039a015c1a7837f074a0fba00ec5b90e9600e414f88590bc2032c18c828701e2205c0408189032e02d440a80ab14b21d1c1a3828f003a0dea050c039053e028402b808d068e07340cb80c906d102861a783cd06fd024e14f86dc811f1004408405f822203dc1aa805f011722e41a0405b893e016a01eca25007901d627f8074810719640304075806a196a01ec1110b7200f202fc5df022203dc3af830d061600242b683b10b9e0c243f182f90e0e173447c859d006a16c42fc882904be209440884ab0f72017c411852b09ea145c1db859080bf0a2426c8ad70dbe1b5c361887304ca098c03a80c303260d6c02f86d081030d4c1bd837f07720c8c17f83ac80ab01540c6407b816a05f42f9810a80db02d415280390e16254c078403b893e147201bc01500da041401d8013010201ec11d84c1027a246421d803680f7020401d8013020a0f6c041843b142a246410c838500f626c4507408380de020601d83db0e2a0e4424e8a1512ae076c04a82030c7d01be00a8036807f04140368a49059a130407d82f6807701bc08280810e42076c48c80150492292401f804501060c1c01d8015048a16da041c1050102246421d81f104921c8400a803b0c7a01bc0ed803f03f601141ed84290b52125c28880010b2500ee0828081123210ec39080150492292403781f102720f6c01d80330fee020a040c06f04920f6c09e813b086e020450a406f87b6092403780d1027a10dc08281be810304141668a4907120b0407d805680f7004c03683db12ae079c50a83f70c7e0e144d8870e80f300bc083842680ef088c3474035802216ac01d81108043167c221802100ad000e01a800304e101d6001803510d501a6001803510d1018600180350cd1017e00180350c91014e001803500bd00ee0dd80610b5a00ec0e18076807701742d680a3095e014c2cf87d3014200ec0fe40618b5a028c03085ab037601ec03480330b4206cc040406988761b2403489dc80c300442d685af01460184281809300ea073a030c5ad014601e44ab81bb0b5610ec062832d03b6059401985af0b42167c2ce832508ca018430f887904f2057c20d81ab02660bcc2bf8083813202ac040c5cb039d01e62cf85ad01460fcc0dd85ab0b420044062832d00f209e40828a9f021d01ee2cf84390db501e62d680a30b42167c2ce841f08ca0fa453d80ff03a6048407940758b5601962e5803280c316842ce851d0a3e0c9413680dd04f101760e1808080a710c4051404b825a0e7c081402d8a3e0f04135402980960c72013c5b914661e8a012c5cb0341008e09e8476803708f42d380b50679000e00180290e89000e00180610eaa014c3a6801b0eb209d401286970dc61b1c0328748803701843aa80230e620a240b98083000601843aa80530e9a1a5c371801b0eba187436389cb0e91006e0418445003607bc39a401b8106111400d868f0d06000c37c853d0e5a1cbc3a4400380061ca2012c0610eaa008c398828900a61d34013802504d22474180873500ce1d72001c00300c21d5403c87248053023c39e400380061d74030875501061cf420285d50e8a172c3a087590c722212001c02900c21d5404180530e9a1cf420287450006019c3ac85d10e6900a6030875500461cc4144808300a61d3401280290b46267c08583db03321d040b986950cbe0ff4231805c8047014c3a680830046042c0d185a3005a017633d875c804700b43ae80530e9a16d404180610eaa022c392802304fa0a5414787290e5a067c11c822d053229ac354816d0012032403a83628047022c392873d005a1d74030875500f6014c3a685b501060184001875904ea29c40118729033e0a7c27780b9015e09ca001c62d03be1114437820507de08cc00182ee805b1cf4030875500f600b402e87288047020c0308755004e008c3a48a3309be1b7c4678a29036a1cb40b1822c80bb01843aa84090e4a0a5430e808300ba1d2451984df0dbe233c51482ab0ec61cb202ec0610eaa1024392808300a601743a6408f80c227ea03cc4090e7900b6029874d033e13bc057802d06c20d7c03c808b0e4a0a7c0d280c9093619c2045c73d00c210243aa40798e7a014c3a680af00c21d5403c8a46805b1cf4029874d09de067c03087550b6a13444928455093200b41148079853e01e2016c0530e9a00b412740838e720184047875480eb014c274874c80c31cf4029874d004e009401480610e6201d43a284070e4a1354396827f04ce1a5432f88c701061d7423083fc81070054314808b0e8101d602982db0e990186029874d09d61cf42d682a111161c9404084070e89) (ReplayFast.packedGroup 6 0x1ff2019c03310a9010e24f88ca807b126c06340398c16229c44640318aae18ac29688870072182c4d882e90b3a229c1fd401f80aa00f4414808f003d008e085888f0091007e402801f00620b74415401f806220ac00f882d03da175c3f9401f80861f8c01e8829051218cc151806b07b20c5402c87b9104a063c00f86d710e6257c3f981ed00be20aa00fc03d10520a8c31983d900b2209418a87b909ba010c3f182891022008c03585bb0c461004415880513b6007a021c633054601ac021401f90de278400f8136804701cc10b82f900d600f441480230bfe0c3c18587e30fe601c441183d9062a01642cb87b9104a148425584ed0c4601843e74071842e0f642798598804701cc038802280e70a8c4b281ed022101ae03589af03da23e2036c1eb029901ae1b5882c80cb04f41e48008808307840ed804100120e0c2f7807280c31be4415405d8546007202ac03d003a20a2018c0310ebd014641180151085001612380048093042c1f783f3069e02b402b404782b614a201cc30d061600242b1852d008e22741e080390a35011e296859d0a3200e615d85ea806b1ee400a87c68063177c08889970c66155c02f4027804e146a015c4fd118a019200dc02b00ba006c2a3402b9382006e01a801b106e18ec46c401b803605fa013c38f0011006e03a8a1f09fa1fac01a85c705521f6c00d827d144a0ae43e2884110ae175441583db004e212403b8876804f00d451288570b8218ec06287ff0baa20ac39183db0bfa06ec1188325017e069a00dc035067227040238a2510ae009c02e85d510561abc39180bb0035009e01a8339039d008618484c6803f179c22281210406015c05283a7090604c41d583ef07ba008452e84830262048402b80b501c60bbc0ee8355045e266200dc353128e168c03540198b72006c3a3800b05220064202874b10b2007c04d80b3015600ac417816704a21a1c35d8027001616e400d874700321014192822b106600c454240278b7221643a5801f0156009c30985e910c900ae24a818a804f16e43a588590166026c005801b0e8e006420280270056062c417402b8522059c45d8a32804f0a440d785a3092a126c41786ab0055007600c8405004e005400e40278b72006420283431399007e00585b900361d1c1488019080a21641fc8353105e0cfc0b384df09521aec36f8a330d7a22fc12682d50c260afc432400b803210142dc88590e961eec013800b003e0d3c28080510039007e00c84050b7221643dd8027003e1d2c01c83f90166015c28080608017006420285b910b21eec013874b0072002c02483ef0a020bfa024c019080a16e43a58049150a216400f834f00ae1c8c41080270a5a220c2ea89cc801716e442c8049150a007c00c84050f76009c00d874b09de002c1a7805701660fcc2cf810b033208c2005c4ef00720fe41f7837f0166042c02b800b02860e6c09682ee8093007c00c84050b7221643dd80270e9600e402483f90166015c1538055106213bc030c3d506fd015601c8055097a004c1b2850114690156280808c8093007c00c84050b7221643dd802700361d2c1a780570166012401c805500c203b202ac5df00aa018608987c080ab024c45b80d3024e04e415682f0809302cc08583f2803f006420287bb0092007a028c3db00a203941ca894d066628d2028c039011a0f140b08420809316e442c80270e9600e402483db06760f9c4ee8347015601440b080e5078a1082028c0510286127c0ec89ef0bd2141c10e85810e05012600c84050039009e2dc8019080a2164013843b0039009e00c8405003f28f4542401b803210142dc874b10b2006c3dd8039054a009c036401b8b7221643a58019080a06bc00d807b07b6007200dc5b90e96216400c840500361f3400ec53b1041006e00c84050b721d2c0d782c310b202d400d833f06a60d3c41784df147a2a1406d825d02c612a435d86df0b76184c50140198b721d2c42c899f003a296400c87470e16006c05a83f5067e0d4c1a78049103a01543db801f02c6021c4fb405580720a94013c0b10419007e40a87e10512137c00f8026809320544cf80b507ea0cfc06d825d1552058c3db8a9909be007e36c86b90951006652c87e1133e0a0c00f881500321edc26f802b82ce275a00cc0190092026c01540498a020cfc3f08283003e205452c80d50092205c26c85bb0db21ae4254816300560754030818903a208d402a4061850613642dd86d710e61b7c36184c50986098c133897b076a04a4042866300c1012652c899f07e6012402ac39912ae1a7440e404989de00e43f08049046a072410081f3048a206402a855d0ba6207a02ac59506ce1152024c3470506267c0ce8199031213bc01c808300121e1c076813f0256026412487f10122246a015c7e10092205c2808039068e0d3c4cf808100ae08d402a83f3015605640cc849b005501561a787e10102015c11a8049102e007c280834700aa151456988110baa207c31588cc81070d840de405580aa0054310881e81031c8c059881103aa113c4d940498506007c280834f102a136452c804900ae02cc0ea844f05f6207200cc7e10506007c40a899f07ea026c04080190a0200e451a808d066e033419140198fc20a0c00f8815133e0fd404d808100720fbc3d58019146a0dfc1d28057046a296402484d9102e))) (q (ReplayFast.packedGroup 6 0xbb406d8039073e2342001c0150bba007a000c00100de03da000c0010222155c0088001022200a40048003000a127428c81e105460032002c011000a0024000801f0b9e214c014811104920f9402e40058022000400f85cf10a600a400280030016127404485a300120444003851b0782016454e400b8a32010428b40098002007c2e7811100121674304800b1039002600081110012003c307400b8022007c2e7885302221014319853a801300440018519000200a400285170082078400f85cf0222159c3f5800b1082214c17c830d058a00241c683b707060a2403680170b3e16c42fc881d1092136400986970dc62b5c4328a9d088e120a009c265110202f400987ac802f00040888609001f004400f85cf10a604443198a8480170044000801f0b9e214c08880290016000c2488519000a145c02081db103a003c1ce80170c221bb40118018802f000400184910a2e003c0a083b70222146400b80110002001400184910a2e00a400f85cf001e0cbc124801b10a5006620082bc801f004400080030922145c014851903c20444007830d00120edc162801f0b9e001442980190037252c0858a9c8033044400bc5f914e9004e0538098801f0044000801f0b9e214c08880290016159c3f582890006124428c80050a2e0104307861103ca184c2cf85a1109212e425982cd02c6135c16a80cf15ae1f6c36b86fb02f6095443983870f8a252404c400d803e173c4e3400b8022000400f85cf10a600a4088800309221464003c1e100b9000e29580110002007c2e788530052044429880030c26001c432800d0c0a0d6454e400780220d5c43240038022000400f85cf10a600a408880030b660d5c00e40038022000400f85cf10a600a4088800300ce2a12001c0110002007c2e787eb1082214c47c85051092000c00381af0516063c07a896309861b5c1da82110aa621cc36782670252014a003c0010052044417c800a80070044000801f0b9e214c42484d90fd60c9408685210e3600a408884ab05122b5c00386d90dae1b8c0c981910d7221cc32984a7094a09940f4800f06160c3400483b1103a030c0608002801f0004014811100170034008801f0b9e002c429400d8c66022c04e4007851221d2002c0110002007c2e788530052044400981e3093e008404b8043098e00b413587eb076e14841d082f90512003408a82d50096051437d811d0fb6001c00788410c9600f442484d915ae033c36b816310e623f4002400f800200a42958042801b000401484c7012e004c0f1849f04d600b41db8001022200a400781190226004c16480110002007c2e7801910a5001e008861309122192000c0150d46000408280070492041c0f1849f001a147c1a280430a1e0e3c2a7831a801b0054351802b0001001e00a86a30002041400382790e9d001e1f08391093a00543518001020a03fc02b8007084209e42c64007802a1a8c00080ff08320c940264001802a1a8c000839107c2018421385cb006609840a383910019000600880150d46092400082d1022a076c01781d3081e255c42c4001802200ec00a86a300020b8437d82e30712016c03c8045081e0e942c6863d092e0d72000c011002a1a8c01d80270b9619ac01982d50fba000404b804300d20e3c2958025006e210c0b18007019d000600880150d4600ec013845b0cd6006c124801702a61efc0008243001204f409d803e800300443df8153005e00542e587dd00660b541248413004a000402b8121013202f409d800903c20b4c17c87f50d1e1a5c34186e3049a2adc0b1800705ce0142000c011004a1efc01780150b961f7401982490826076c52481fb03fe080c28c82f90e5601fc24b84910002212c42184ab000e00d417d81c70392026c15880e10131005e008802f002a009c2e587dd0d4600ec335801b00660b541248055008a005c03281db1492210c04d851b05f2001c04c838f0b7602f409986d7001221cc121841d0049006e00a80270b9600cc3f28015004e172c019803b0d46104c17086fb05c60e2402d8295052e0a2403c80350f5e1fb420783a50b1a032400d4027802200ec00a86a30492214c0138297051e0a243d687db0fd601a4035802f0151009e00880150cd600ec351802705c21bec171838900b6017c03c402780760054351824900c6090c034802f00d60264090810f0f960aec183802680d7004400a86a3007601a442980c915cd01a604b82c1071e153a031c03b002a1a8c12482b900c601a201bc0150d460b04002803700fd01a60088853153a28ac54240638022116c3ed885305aa026c09080ef021e027c02b87cb00b60aec26b81fb0a32125c110821f066100ee00a86a3049200ec1c785110a2614241698a95001200de01b806280cb005401980170fba210c003809e80c7004400a8abf0b96018a01dc0150d4601942148425005e078c01d80450229019600880150d460924032827700f2103c00e822680cb076c52482d1044a080c28e85a300ca10a2030c0150d460e441f08147084e017c006c00d0e9d017e0088853081e255c550400d879212740ed809504060b3c31f8225001900ae082827880370044088802f0d46090419d849d013218f409183250b210046008802b0035000e001806880b30e4c0a0839f07ed012e0f180450095015609282f6800b127c0024049865a) (q (ReplayFast.packedGroup 3 0x2400580030091002e4d08009801200541494009801e00242eb80488013005414980090baa002a004c015052600242ea800c80130024007c01500390036008852d0be226c40068019001e004c13c4015888a005431c83d9091a052c11585e8802b111431c83d9145a123408e887c801f005400783a3002d003e007849d0a2d00262e980088033109c00f4017820e007a00ac0ff003d004e082801e802310ec00f400f8722007a006c389003d002e1ed801e80130044426400780222162002c0010a5a221c31589c5000a14b40188557002a049417781fb03ea011c48b849d122225a2002c52d0c5600c42ab88a30bd6) (ReplayFast.packedGroup 1 0x2000c00480050019000e00180068013000c0038009001600ca004c00303da0024548400d83da013a005c1ed0013175c03e4003801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h96 h100 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),(R u44 Z2226 44),Z3254⟩,⟨(R u71 (R u70 Z344 70) 71),Z1377,Z2477,Z3563⟩,⟨Z618,(R u32 Z1541 32),(R u120 (R u100 Z2692 100) 120),Z3912⟩,⟨Z894,Z1880,(R u120 Z2893 120),Z3999⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4132,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1153 71),(R Z2323 u125 125),Z3276⟩,⟨Z433,Z1410,Z2537,Z3617⟩,⟨(R u70 Z676 70),(R u32 Z1608 32),Z2753,Z3938⟩,⟨Z935,(R u70 Z1941 70),(R u121 Z2938 121),Z4018⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4151,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1255 121),Z2365,Z3318⟩,⟨Z490,Z1460,(R (R Z2615 u49 49) u59 59),Z3786⟩,⟨(R u32 Z745 32),Z1699,(R u120 Z2792 120),Z3961⟩,⟨Z992,(R u71 Z1999 71),(R (R Z3099 u108 108) u122 122),Z4043⟩⟩,⟨⟨(R u71 Z301 71),Z1322,Z2388,Z3378⟩,⟨Z561,Z1512,(R u120 Z2674 120),Z3863⟩,⟨Z840,(R u100 Z1778 100),(R u120 Z2839 120),Z3979⟩,⟨Z1045,(R u121 Z2107 121),Z3172,(R Z4067 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1118 7),(R u44 Z2233 44),(R Z3258 u125 125)⟩,⟨(R u65 Z399 65),(R u32 Z1382 32),Z2485,Z3569⟩,⟨(R Z627 u69 69),Z1573,Z2729,Z3922⟩,⟨Z898,Z1886,(R u120 Z2901 120),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4137,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1163,(R Z2328 u125 125),Z3291⟩,⟨Z450,Z1417,(R (R Z2565 u49 49) u58 58),Z3708⟩,⟨(R u7 Z703 7),(R u32 Z1613 32),(R Z2777 u56 56),Z3945⟩,⟨Z947,(R u70 Z1949 70),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4027⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4156,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1261 121),Z2369,Z3328⟩,⟨Z503,Z1468,Z2640,Z3810⟩,⟨Z772,(R u100 Z1722 100),Z2797,Z3965⟩,⟨Z1000,(R u71 Z2004 71),(R (R Z3104 u108 108) u122 122),Z4048⟩⟩,⟨⟨(R u71 Z309 71),(R Z1347 u59 59),Z2412,Z3385⟩,⟨Z570,Z1517,(R u120 Z2680 120),Z3874⟩,⟨Z863,(R u100 Z1828 100),Z2844,Z3983⟩,⟨(R u6 Z1069 6),(R (R Z2142 u41 41) u58 58),(R (R Z3205 u122 122) u125 125),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4123 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R u44 Z2242 44),(R Z3263 u125 125)⟩,⟨(R u65 Z408 65),Z1390,(R u121 Z2519 121),Z3575⟩,⟨Z656,Z1579,Z2738,Z3927⟩,⟨Z913,Z1895,(R u120 Z2906 120),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u120 Z1193 120),Z2356,Z3296⟩,⟨Z459,(R Z1424 u96 96),Z2586,Z3756⟩,⟨(R u71 Z721 71),(R u65 Z1676 65),(R u120 Z2783 120),Z3949⟩,⟨Z972,Z1958,(R u121 Z3036 121),Z4032⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4161,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1293 u25 25) u58 58),Z2376,Z3337⟩,⟨(R Z525 u107 107),(R Z1479 u125 125),Z2644,Z3825⟩,⟨(R u65 Z821 65),(R u100 Z1731 100),Z2823,Z3969⟩,⟨Z1031,(R u120 Z2045 120),(R u61 (R u57 Z3112 57) 61),Z4055⟩⟩,⟨⟨(R u71 Z313 71),Z1369,Z2424,Z3437⟩,⟨(R Z577 u108 108),(R Z1529 u96 96),(R u120 Z2684 120),Z3897⟩,⟨Z876,(R u100 Z1838 100),Z2849,Z3987⟩,⟨(R u70 Z1086 70),(R Z2165 u108 108),(R (R Z3209 u122 122) u125 125),(R Z4080 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4127 u107 107),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1146 71),Z2306,(R u32 Z3268 32)⟩,⟨Z417,Z1403,(R u121 Z2528 121),Z3613⟩,⟨(R u70 Z668 70),(R Z1584 u96 96),(R Z2748 u125 125),Z3934⟩,⟨Z928,(R u6 Z1925 6),(R u120 Z2910 120),Z4013⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4146,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u121 Z1246 121),Z2360,(R u120 Z3304 120)⟩,⟨Z468,Z1455,(R Z2592 u122 122),Z3776⟩,⟨(R u71 Z729 71),(R u65 Z1684 65),Z2787,Z3957⟩,⟨Z977,(R u71 Z1991 71),Z3052,Z4039⟩⟩,⟨⟨(R u7 Z285 7),(R Z1318 u122 122),Z2380,Z3353⟩,⟨(R u44 Z540 44),(R u32 Z1485 32),Z2649,Z3859⟩,⟨(R u65 Z832 65),Z1746,(R u120 Z2835 120),Z3975⟩,⟨Z1037,(R u120 (R u100 Z2054 100) 120),(R u61 (R u57 Z3122 57) 61),Z4060⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1373,Z2459,Z3510⟩,⟨Z609,Z1534,Z2688,Z3904⟩,⟨Z884,(R u100 Z1848 100),(R u120 Z2887 120),(R Z3995 u107 107)⟩,⟨(R u70 Z1095 70),(R (R Z2169 u108 108) u122 122),Z3244,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4113 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),(R u44 Z2227 44),Z3255⟩,⟨(R u71 (R u70 Z345 70) 71),Z1379,(R Z2482 u108 108),Z3564⟩,⟨Z619,(R u32 Z1544 32),(R u100 Z2693 100),Z3918⟩,⟨Z895,Z1881,(R u120 Z2896 120),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4133,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1155 71),(R Z2325 u125 125),(R u32 Z3277 32)⟩,⟨Z437,Z1411,Z2541,Z3619⟩,⟨(R u70 Z677 70),(R u32 Z1609 32),Z2758,Z3942⟩,⟨Z939,(R u70 Z1944 70),(R u121 Z2942 121),Z4021⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4152,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1257 121),Z2366,Z3319⟩,⟨Z493,Z1462,(R (R Z2616 u49 49) u59 59),Z3789⟩,⟨(R u32 Z751 32),Z1701,(R u120 Z2793 120),Z3962⟩,⟨Z994,(R u71 Z2000 71),(R Z3100 u122 122),Z4045⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1344 u25 25) u59 59),Z2394,Z3380⟩,⟨Z564,Z1513,(R u100 Z2676 100),Z3864⟩,⟨Z845,Z1784,(R u120 Z2840 120),Z3980⟩,⟨Z1048,(R u121 Z2109 121),(R Z3184 u58 58),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1120 7),(R u44 Z2235 44),(R Z3259 u125 125)⟩,⟨(R u65 Z402 65),Z1384,(R Z2486 u108 108),Z3570⟩,⟨(R Z628 u69 69),Z1575,Z2730,Z3924⟩,⟨Z902,Z1889,(R u120 Z2902 120),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4138,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1168 32),Z2329,(R u120 Z3292 120)⟩,⟨Z451,Z1421,(R (R Z2566 u49 49) u58 58),Z3716⟩,⟨(R u71 Z714 71),(R (R Z1661 u41 41) u49 49),(R u120 Z2780 120),Z3946⟩,⟨Z949,(R u70 Z1950 70),(R u121 Z3026 121),Z4029⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4157,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1269,Z2371,Z3331⟩,⟨Z506,(R Z1476 u125 125),Z2641,Z3816⟩,⟨Z778,Z1724,Z2804,Z3966⟩,⟨Z1001,Z2005,(R u61 (R u57 Z3106 57) 61),Z4049⟩⟩,⟨⟨(R u71 Z310 71),Z1354,Z2416,Z3388⟩,⟨Z574,Z1525,(R u100 Z2681 100),Z3875⟩,⟨Z872,(R u100 Z1829 100),Z2845,Z3984⟩,⟨(R u6 Z1073 6),Z2152,(R (R Z3206 u122 122) u125 125),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4124 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),Z2276,Z3264⟩,⟨(R u65 Z409 65),(R u32 Z1392 32),(R u121 Z2522 121),Z3577⟩,⟨(R u70 Z661 70),(R Z1581 u96 96),Z2742,Z3928⟩,⟨Z916,(R Z1900 u69 69),(R u120 Z2907 120),Z4010⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u120 Z1196 120),Z2357,(R u120 Z3298 120)⟩,⟨Z460,(R Z1426 u96 96),(R Z2588 u122 122),Z3762⟩,⟨(R u71 Z723 71),(R u65 Z1679 65),Z2784,Z3950⟩,⟨Z973,(R u7 Z1973 7),(R u121 Z3038 121),Z4033⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4165,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1295 u58 58),Z2377,Z3339⟩,⟨(R Z526 u107 107),(R Z1480 u125 125),Z2645,Z3830⟩,⟨(R u65 Z824 65),(R u100 Z1733 100),(R Z2830 u56 56),Z3970⟩,⟨Z1032,(R u100 Z2048 100),(R u61 (R u57 Z3116 57) 61),Z4056⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1370,(R Z2430 u107 107),Z3454⟩,⟨(R Z578 u108 108),(R Z1530 u96 96),(R u120 (R u100 Z2685 100) 120),Z3898⟩,⟨Z878,(R u100 Z1841 100),Z2850,Z3988⟩,⟨(R u70 Z1089 70),(R (R Z2166 u108 108) u122 122),Z3211,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4129 u107 107),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1148 71),Z2311,Z3270⟩,⟨Z421,Z1404,(R u121 Z2529 121),Z3614⟩,⟨(R u70 Z670 70),(R Z1585 u96 96),(R Z2750 u125 125),Z3935⟩,⟨Z929,(R u70 Z1935 70),(R u120 Z2911 120),Z4014⟩⟩,⟨⟨⟨Z188,Z4147,Z188,Z188⟩,(R u121 Z1249 121),Z2361,(R u120 Z3307 120)⟩,⟨Z472,Z1456,(R Z2593 u122 122),Z3780⟩,⟨(R u71 Z730 71),(R u65 Z1685 65),Z2788,Z3958⟩,⟨Z982,(R u71 Z1993 71),(R (R Z3074 u58 58) u59 59),Z4040⟩⟩,⟨⟨(R u7 Z286 7),(R Z1319 u122 122),Z2381,Z3372⟩,⟨Z548,(R u32 Z1492 32),Z2651,Z3860⟩,⟨(R u65 Z834 65),Z1760,(R u120 Z2836 120),Z3976⟩,⟨Z1039,(R u121 Z2096 121),(R u61 (R u57 Z3123 57) 61),Z4061⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1374,Z2464,Z3512⟩,⟨Z610,(R u32 Z1535 32),(R u100 Z2689 100),Z3906⟩,⟨Z886,(R (R u100 Z1849 100) u108 108),(R u120 Z2889 120),(R Z3996 u107 107)⟩,⟨(R u70 Z1097 70),(R u44 Z2179 44),Z3245,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,(R u44 Z2229 44),Z3256⟩,⟨(R u1 Z370 1),(R u32 Z1380 32),(R Z2483 u108 108),Z3566⟩,⟨Z622,Z1571,Z2700,(R Z3920 u107 107)⟩,⟨Z896,Z1883,(R u120 Z2897 120),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1156 71),(R Z2326 u125 125),(R u32 Z3280 32)⟩,⟨Z440,Z1415,(R (R Z2562 u49 49) u58 58),Z3620⟩,⟨(R u70 Z679 70),(R u32 Z1610 32),Z2770,Z3943⟩,⟨Z942,(R u70 Z1946 70),(R u121 Z2943 121),(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4153,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1258 121),Z2367,Z3320⟩,⟨Z496,Z1465,(R (R Z2618 u49 49) u59 59),Z3791⟩,⟨(R u32 Z758 32),Z1710,(R u120 Z2794 120),Z3963⟩,⟨Z998,(R u71 Z2002 71),(R (R Z3101 u108 108) u122 122),Z4046⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1345 u25 25) u59 59),Z2410,Z3382⟩,⟨Z565,Z1514,(R u120 Z2678 120),Z3866⟩,⟨Z856,(R Z1798 u107 107),(R u120 Z2841 120),Z3981⟩,⟨(R Z1051 u69 69),Z2117,Z3198,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4121,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1127 7),(R u44 Z2236 44),(R Z3260 u125 125)⟩,⟨(R u65 Z403 65),(R u32 Z1386 32),(R Z2487 u108 108),Z3572⟩,⟨Z633,Z1576,Z2733,Z3925⟩,⟨Z905,Z1890,(R u120 Z2903 120),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4139,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1174 32),Z2332,Z3293⟩,⟨Z454,(R Z1422 u96 96),Z2570,Z3721⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),(R u120 Z2781 120),Z3947⟩,⟨Z950,(R u70 Z1951 70),(R u121 Z3027 121),Z4030⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4159,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1291 u25 25) u58 58),Z2372,Z3333⟩,⟨Z512,(R Z1477 u125 125),Z2642,Z3817⟩,⟨(R Z786 u96 96),Z1727,Z2806,Z3967⟩,⟨Z1002,(R u100 Z2038 100),(R u61 (R u57 Z3110 57) 61),(R Z4053 u107 107)⟩⟩,⟨⟨(R u71 Z311 71),Z1365,Z2418,Z3390⟩,⟨(R Z575 u108 108),Z1526,Z2682,Z3876⟩,⟨Z873,(R u100 Z1832 100),Z2846,Z3985⟩,⟨(R u6 Z1074 6),Z2161,(R (R Z3207 u122 122) u125 125),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4125 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1142 71),Z2303,Z3265⟩,⟨(R u65 Z411 65),(R u32 Z1393 32),(R u121 Z2523 121),Z3578⟩,⟨(R u70 Z664 70),(R Z1582 u96 96),Z2745,Z3929⟩,⟨Z925,(R Z1901 u69 69),(R u120 Z2908 120),Z4011⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4144,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u120 Z1202 120),Z2358,(R u120 Z3301 120)⟩,⟨Z463,(R Z1427 u96 96),(R Z2589 u122 122),Z3763⟩,⟨(R u71 Z726 71),(R u65 Z1681 65),Z2785,Z3951⟩,⟨Z975,(R u7 Z1977 7),(R u121 Z3040 121),Z4034⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4166,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1312,Z2378,Z3351⟩,⟨Z527,Z1481,Z2646,Z3854⟩,⟨(R u65 Z826 65),Z1736,(R u120 Z2833 120),Z3973⟩,⟨Z1034,(R u120 (R u100 Z2049 100) 120),(R u61 (R u57 Z3117 57) 61),Z4057⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1371,(R Z2433 u107 107),Z3508⟩,⟨(R Z579 u108 108),(R Z1531 u96 96),(R u120 Z2686 120),Z3901⟩,⟨Z880,(R (R u100 Z1846 100) u108 108),Z2858,Z3993⟩,⟨(R u70 Z1091 70),(R (R Z2167 u108 108) u122 122),Z3242,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4130 u107 107),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1150 71),Z2315,(R u32 Z3271 32)⟩,⟨Z424,Z1405,(R u121 Z2531 121),Z3615⟩,⟨(R u70 Z673 70),Z1586,(R Z2751 u125 125),Z3936⟩,⟨Z931,(R u70 Z1938 70),(R u121 Z2936 121),Z4015⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4148,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1251 121),Z2362,(R Z3313 u96 96)⟩,⟨Z474,Z1457,Z2594,Z3783⟩,⟨(R u71 Z732 71),Z1687,(R u120 Z2790 120),(R Z3959 u107 107)⟩,⟨Z983,(R u71 Z1994 71),Z3085,Z4041⟩⟩,⟨⟨(R u7 Z287 7),(R Z1320 u122 122),Z2382,Z3373⟩,⟨Z554,(R u32 Z1493 32),Z2656,Z3861⟩,⟨(R u65 Z835 65),Z1763,(R u120 Z2837 120),Z3977⟩,⟨Z1041,(R u121 Z2098 121),(R u61 (R u57 Z3124 57) 61),Z4062⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1375,Z2469,Z3515⟩,⟨Z612,(R u32 Z1538 32),(R u120 (R u100 Z2690 100) 120),Z3908⟩,⟨Z889,(R (R u100 Z1850 100) u108 108),(R u120 Z2890 120),Z3997⟩,⟨(R u70 Z1099 70),(R (R Z2196 u41 41) u59 59),Z3246,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1116 7),(R u44 Z2230 44),Z3257⟩,⟨(R u65 Z396 65),(R u32 Z1381 32),(R Z2484 u108 108),Z3568⟩,⟨Z625,Z1572,(R u61 Z2702 61),Z3921⟩,⟨Z897,Z1884,(R u120 Z2900 120),Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4135,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1158,(R Z2327 u125 125),(R u32 Z3283 32)⟩,⟨Z448,Z1416,(R (R Z2563 u49 49) u58 58),Z3627⟩,⟨Z682,(R u32 Z1612 32),Z2771,Z3944⟩,⟨Z945,(R u70 Z1947 70),(R u121 Z2944 121),Z4024⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4155,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1260 121),Z2368,Z3321⟩,⟨Z501,Z1466,(R (R Z2620 u49 49) u59 59),Z3792⟩,⟨Z769,(R u100 Z1721 100),Z2796,Z3964⟩,⟨Z999,(R u71 Z2003 71),(R (R Z3102 u108 108) u122 122),Z4047⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1346 u25 25) u59 59),Z2411,Z3384⟩,⟨Z567,Z1516,(R u120 (R u100 Z2679 100) 120),Z3868⟩,⟨Z860,(R u100 Z1826 100),Z2843,Z3982⟩,⟨(R Z1053 u69 69),(R u44 Z2132 44),Z3199,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R u44 Z2239 44),(R Z3261 u125 125)⟩,⟨(R u65 Z405 65),(R u32 Z1388 32),(R u121 Z2516 121),Z3574⟩,⟨(R u6 Z650 6),Z1578,Z2736,Z3926⟩,⟨Z907,Z1892,(R u120 Z2905 120),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4140,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1186 u56 56),Z2341,(R u120 Z3295 120)⟩,⟨Z457,(R Z1423 u96 96),Z2583,Z3722⟩,⟨(R u71 Z720 71),(R u65 Z1673 65),(R u120 Z2782 120),Z3948⟩,⟨Z951,Z1952,(R u121 Z3029 121),Z4031⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4160,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1292 u25 25) u58 58),Z2374,Z3335⟩,⟨(R Z522 u107 107),(R Z1478 u125 125),Z2643,Z3824⟩,⟨(R Z789 u96 96),(R u100 Z1730 100),Z2817,Z3968⟩,⟨Z1003,(R u120 (R u100 Z2043 100) 120),(R u61 (R u57 Z3111 57) 61),Z4054⟩⟩,⟨⟨(R u71 Z312 71),Z1366,Z2422,Z3425⟩,⟨(R Z576 u108 108),(R Z1528 u96 96),(R u100 Z2683 100),Z3881⟩,⟨Z875,(R u100 Z1837 100),Z2847,Z3986⟩,⟨(R u6 Z1077 6),(R (R Z2164 u108 108) u122 122),(R Z3208 u125 125),Z4079⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4126 u107 107),Z35,Z35⟩,(R u71 Z1144 71),Z2304,Z3267⟩,⟨(R u65 Z412 65),(R u32 Z1394 32),(R u121 Z2525 121),Z3579⟩,⟨(R u70 Z667 70),(R Z1583 u96 96),(R Z2747 u125 125),Z3930⟩,⟨Z926,(R u6 Z1924 6),(R u120 Z2909 120),Z4012⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4145,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1210 u96 96),Z2359,Z3302⟩,⟨Z466,Z1428,(R Z2591 u122 122),Z3775⟩,⟨(R u71 Z727 71),(R u65 Z1682 65),Z2786,Z3952⟩,⟨Z976,(R u71 Z1988 71),(R Z3050 u107 107),(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4167,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1317 u122 122),Z2379,Z3352⟩,⟨(R u44 Z534 44),(R u32 Z1482 32),Z2647,Z3858⟩,⟨(R u65 Z830 65),Z1744,(R u120 Z2834 120),Z3974⟩,⟨Z1035,(R u120 Z2051 120),(R u61 (R u57 Z3118 57) 61),Z4058⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1372,(R Z2434 u107 107),Z3509⟩,⟨Z580,(R Z1533 u96 96),(R u100 Z2687 100),Z3902⟩,⟨Z882,(R (R u100 Z1847 100) u108 108),(R u120 Z2886 120),Z3994⟩,⟨(R u70 Z1093 70),(R Z2168 u122 122),Z3243,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4131 u107 107),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1152 71),Z2317,(R u32 Z3274 32)⟩,⟨Z431,Z1409,(R u121 Z2532 121),Z3616⟩,⟨(R u70 Z674 70),(R u32 Z1589 32),(R Z2752 u125 125),Z3937⟩,⟨Z933,(R u70 Z1940 70),(R u121 Z2937 121),Z4017⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4150,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1252 121),Z2363,Z3317⟩,⟨Z484,Z1459,Z2604,Z3784⟩,⟨Z739,Z1693,(R u120 Z2791 120),(R Z3960 u107 107)⟩,⟨Z988,(R u71 Z1997 71),Z3087,Z4042⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1321 u122 122),Z2383,Z3375⟩,⟨Z555,(R u32 Z1494 32),Z2662,Z3862⟩,⟨(R u65 Z837 65),(R u100 Z1775 100),(R u120 Z2838 120),Z3978⟩,⟨Z1043,(R u121 Z2100 121),Z3158,Z4063⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1376 32),Z2475,Z3547⟩,⟨Z616,(R u32 Z1540 32),(R u120 Z2691 120),Z3910⟩,⟨Z892,(R (R u100 Z1851 100) u108 108),(R u120 Z2892 120),Z3998⟩,⟨(R u70 Z1100 70),(R u44 Z2224 44),Z3247,Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
