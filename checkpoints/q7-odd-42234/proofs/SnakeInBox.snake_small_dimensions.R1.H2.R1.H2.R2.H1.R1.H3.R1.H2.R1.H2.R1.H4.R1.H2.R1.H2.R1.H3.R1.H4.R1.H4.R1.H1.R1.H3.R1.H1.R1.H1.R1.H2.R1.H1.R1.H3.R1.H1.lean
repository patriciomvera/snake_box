import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1490998) (lf 286739) (lf 286739)) (lf 167129056133164) (lf 121510330785989) (lf 16040927409)) (node (node (lf 100066162565266) (lf 139654889193596) (lf 100066162565266) (lf 100066162565266)) (lf 136901614297269) (lf 139103322218701) (lf 1153060608667254972)) (node (lf 123705863938201) (lf 105015911309471) (lf 59930162274341) (lf 3277077)) (node (lf 89464347826477860678565896) (lf 120410416455883) (lf 131407546245291) (lf 3482023))) (node (node (node (lf 385055) (lf 128655343566906) (lf 385055) (lf 385055)) (lf 12550856883) (lf 991329) (lf 811091)) (node (lf 50031738724379) (lf 33539064487963) (lf 8523604059) (lf 1153061708313116862)) (node (lf 8338730055520019054755) (lf 6644392003) (lf 13208364209916567371846) (lf 3211569)) (node (lf 102816082665643) (lf 13758980293) (lf 68726792478797) (lf 3391869))) (node (node (node (lf 12013756563) (lf 126458065109076) (lf 12013756563) (lf 12013756563)) (lf 846777897163456660) (lf 122610379350171) (lf 16577781943)) (node (lf 6241361947) (lf 855787295844155546) (lf 123710025212113) (lf 17249018081)) (node (lf 125905692598437) (lf 117111747289283) (lf 57731273498665) (lf 3277119)) (node (lf 7315234853) (lf 16040730831) (lf 16980484269) (lf 123155503644696))) (node (node (node (lf 117110136348821) (lf 138553498501216) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651826838) (lf 68725987057741) (lf 8255266907)) (node (lf 4228112407) (lf 139100906021021) (lf 7181492323) (lf 3227913)) (node (lf 100617059377319) (lf 14027382981) (lf 16712016101) (lf 3195235)) (node (lf 4228243499) (lf 696403) (lf 16040911055) (lf 128654135607336)))) (node (node (node (node (lf 1335443) (lf 125356540198966) (lf 1335443) (lf 1335443)) (lf 97318457409704) (lf 120960574963860) (lf 15906709713)) (node (lf 84122774184073) (lf 101716973658265) (lf 9298167940976811344076) (lf 14093889002893577404478)) (node (lf 2885984291) (lf 140200551833775) (lf 13134568226422339960868) (lf 3244315)) (node (lf 128105521160359) (lf 120410416439491) (lf 131407411962027) (lf 3473779))) (node (node (node (lf 1695919) (lf 1736788) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 6510256153) (lf 2023651)) (node (lf 102815008792731) (lf 94905178115550791936065562) (lf 123710025195727) (lf 70927023841377)) (node (lf 55528894275619) (lf 15235326147) (lf 128108608643239) (lf 3424565)) (node (lf 129205167038635) (lf 14832771277) (lf 13429720636300764741676) (lf 3359103))) (node (node (node (lf 29138736029715) (lf 139652204838996) (lf 29138736029715) (lf 29138736029715)) (lf 11437233557518980268054) (lf 999920078253867210) (lf 140754200477928)) (node (lf 10805813403) (lf 33539064504365) (lf 141302345474209) (lf 3195139)) (node (lf 1026915284316102818) (lf 15369674949) (lf 136904835916005) (lf 3227973)) (node (lf 12684992683) (lf 14966972615) (lf 69826438324327) (lf 136349643374616))) (node (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 123709890978005) (lf 68726792364093)) (node (lf 10805829783) (lf 1135011022429913260) (lf 15504023779) (lf 3260685)) (node (lf 127005338427555) (lf 15638077637) (lf 16712016041) (lf 3457381)) (node (lf 7449600047) (lf 679955) (lf 140203773485287) (lf 100067638165556)))) (node (node (node (node (lf 17716936713) (lf 138550679928886) (lf 17716936713) (lf 17716936713)) (lf 3557187619) (lf 778311) (lf 17248690353)) (node (lf 101715094446217) (lf 833265998702641304) (lf 9298154428528259072156) (lf 141304358756543)) (node (lf 11208532131) (lf 1144019321196298398) (lf 1062977070778040516) (lf 3309863)) (node (lf 8560118009301034123428) (lf 1053955576194228418) (lf 1071986469458690218) (lf 3408249))) (node (node (node (lf 5570207763) (lf 1884262) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608782356) (lf 51133398278171) (lf 1859763)) (node (lf 102815008776339) (lf 103916399648923) (lf 140202833862815) (lf 17249067261)) (node (lf 10773348923201055662114) (lf 14161633475) (lf 9076870068535266394310) (lf 3408183)) (node (lf 129205167022243) (lf 15906611405) (lf 15906726061) (lf 3506559))) (node (node (node (lf 10182981046451145187346) (lf 128657491050586) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 135802102669479) (lf 999919527894007962) (lf 140754200363192)) (node (lf 10805813397) (lf 68723570860061) (lf 9445746397716005126304) (lf 3293443)) (node (lf 1368103) (lf 6912794691) (lf 1908967) (lf 3424599)) (node (lf 15906250925) (lf 14027448525) (lf 69826438291535) (lf 100066832859176))) (node (node (node (lf 10256632915856673923090) (lf 136354877866086) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 66524279136281) (lf 121510733455565) (lf 14020088513050138345532)) (node (lf 12819095707) (lf 1564735) (lf 15772475619) (lf 3211535)) (node (lf 1035923583082487970) (lf 114362498449544) (lf 67627415085163) (lf 3424615)) (node (lf 16040468655) (lf 14295916739) (lf 140203773452495) (lf 123157382692916)))) (node (node (node (node (lf 1417373) (lf 119859250413626) (lf 1417373) (lf 1417373)) (lf 12282405043) (lf 1540282755110715414) (lf 1153052362329948336)) (node (lf 828746454143238280) (lf 1116994424494424216) (lf 69825498701915) (lf 140203773386943)) (node (lf 12013854883) (lf 1597507) (lf 1062977070777794724) (lf 3162411)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 1941613) (lf 3539321))) (node (node (node (lf 12013707411) (lf 2080894) (lf 12013707411) (lf 12013707411)) (lf 846777897163571364) (lf 104576584816600607743361050) (lf 16712130791)) (node (lf 837756402579759250) (lf 105015911211163) (lf 1144037465621381278) (lf 17249067233)) (node (lf 99517413499043) (lf 1459212463857246274) (lf 9076870068535266164902) (lf 3359035)) (node (lf 7315234859) (lf 7449731143) (lf 16980484325) (lf 102264782405656))) (node (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 7010591510958326464662) (lf 68725718605909) (lf 8389615675)) (node (lf 14832345237) (lf 103916399665325) (lf 6913040483) (lf 3482023)) (node (lf 56628540153895) (lf 15503777987) (lf 15638257833) (lf 3490139)) (node (lf 8707709976289488486564) (lf 1712333) (lf 17114718443) (lf 119858042454056))) (node (node (node (lf 100615985488019) (lf 138554169589866) (lf 100615985488019) (lf 100615985488019)) (lf 66524279021593) (lf 139103053766813) (lf 140754468831452)) (node (lf 14966841503) (lf 69823216672815) (lf 15772442787) (lf 3326223)) (node (lf 1384489) (lf 1663051) (lf 109412288176133265261609002) (lf 3342701)) (node (lf 12819226791) (lf 1744981) (lf 17248936173) (lf 136351522422836))))) (node (node (node (node (node (lf 548883) (lf 116560447045686) (lf 548883) (lf 548883)) (lf 11879702701) (lf 121510330671253) (lf 17248936145)) (node (lf 1253401) (lf 101717107875993) (lf 139103322218653) (lf 2089087)) (node (lf 88521290514584) (lf 140200551866551) (lf 13134568226422340206660) (lf 3277079)) (node (lf 101716168335525) (lf 120410282221763) (lf 130307900334251) (lf 3359091))) (node (node (node (lf 148439304618014) (lf 136351925076026) (lf 148439304618014) (lf 148439304618014)) (lf 12282388643) (lf 794649) (lf 811059)) (node (lf 50031738707987) (lf 34638576115755) (lf 69825364451407) (lf 1148553160883421374)) (node (lf 1351717) (lf 13356277955) (lf 13208364209916567371814) (lf 3309873)) (node (lf 129204361732267) (lf 14832738507) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 14161240211) (lf 128657088397396) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 121510733373595) (lf 1144050661371723958)) (node (lf 4093878293) (lf 846779546229620890) (lf 141302345490653) (lf 1157564759124410592)) (node (lf 125906229469349) (lf 125908377182403) (lf 66527500754985) (lf 3309887)) (node (lf 7315365933) (lf 13893198023) (lf 139104127590605) (lf 125354526933016))) (node (node (node (lf 810733705035423890) (lf 139653010145376) (lf 810733705035423890) (lf 810733705035423890)) (lf 9076653868811560468630) (lf 68725987057693) (lf 8255266875)) (node (lf 6375596055) (lf 139100905971885) (lf 6913024067) (lf 3178765)) (node (lf 127005338443943) (lf 15637995717) (lf 136904835899561) (lf 3375461)) (node (lf 7449468971) (lf 6107603027) (lf 16040911023) (lf 136350717116456)))) (node (node (node (node (lf 1597587) (lf 126456051843126) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 117112082825364) (lf 17248919729)) (node (lf 101715094462601) (lf 136901614280873) (lf 8265136760400524181660) (lf 14093889002893577273406)) (node (lf 6644080675) (lf 140200551833759) (lf 128108474425541) (lf 3277083)) (node (lf 101716705222821) (lf 129207314800843) (lf 131407411765419) (lf 3539315))) (node (node (node (lf 13825851550) (lf 1785946) (lf 13825851550) (lf 13825851550)) (lf 1482805) (lf 8120868889) (lf 2023635)) (node (lf 120407194837147) (lf 105016045559987) (lf 140202833862875) (lf 70927023808609)) (node (lf 29140078370853) (lf 13624729795) (lf 131407143526599) (lf 3473717)) (node (lf 102816082649251) (lf 15906513101) (lf 15906726117) (lf 3383707))) (node (node (node (lf 46732801122323) (lf 123159932829786) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835849238) (lf 999920078253867162) (lf 1153058410315186360)) (node (lf 10537361557) (lf 33539064504349) (lf 1153045214564942032) (lf 3219847)) (node (lf 1026919682362613922) (lf 125908377247941) (lf 15638257893) (lf 3227975)) (node (lf 15906218155) (lf 16040714439) (lf 61030076833839) (lf 138548666662936))) (node (node (node (lf 3691192343) (lf 138553766936676) (lf 3691192343) (lf 3691192343)) (lf 66524279136309) (lf 123709890977997) (lf 14020102025499227553884)) (node (lf 12819112095) (lf 1135011022429913244) (lf 15772459235) (lf 3293453)) (node (lf 127005875298467) (lf 14027366537) (lf 1908905) (lf 3539301)) (node (lf 11879702699) (lf 6107586627) (lf 131407411994799) (lf 102266661453876)))) (node (node (node (node (lf 11342651529) (lf 139650191573046) (lf 11342651529) (lf 11342651529)) (lf 3557187603) (lf 581655) (lf 1153052362330144976)) (node (lf 101715631349897) (lf 1116994424628740264) (lf 9298167940976408625308) (lf 140204310388959)) (node (lf 11476967587) (lf 1144019321196232862) (lf 1062977070778040484) (lf 3408169)) (node (lf 8560081976655523119240) (lf 1679437) (lf 1071986469458493610) (lf 3424633))) (node (node (node (lf 5570256915) (lf 1917034) (lf 5570256915) (lf 5570256915)) (lf 11363446580124630417428) (lf 104576584825608357357961290) (lf 1728691)) (node (lf 120407194820755) (lf 103916399583387) (lf 140202699612367) (lf 141304359002337)) (node (lf 95119098552483) (lf 15235375299) (lf 9076870068535266394278) (lf 3424567)) (node (lf 837765199746654370) (lf 8707854109071898132676) (lf 139104127639781) (lf 92369177608216))) (node (node (node (lf 99516071190675) (lf 136354072559706) (lf 99516071190675) (lf 99516071190675)) (lf 105015642841239) (lf 1810525) (lf 8523849851)) (node (lf 12684894365) (lf 68723570810925) (lf 1153045214564843680) (lf 3350935)) (node (lf 30239321546787) (lf 6912860231) (lf 15638257833) (lf 3359067)) (node (lf 12684992677) (lf 15101206735) (lf 69826438291503) (lf 102265856147496))) (node (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 31339638497305) (lf 139103053766869) (lf 14020102025498287898684)) (node (lf 14966579355) (lf 69823216705591) (lf 15504007363) (lf 3244303)) (node (lf 1035927981128999074) (lf 127556637982856) (lf 59930565173291) (lf 3457383)) (node (lf 11745452199) (lf 14295916691) (lf 140203773452463) (lf 125356405981236)))) (node (node (node (node (lf 1679517) (lf 123157785346106) (lf 1679517) (lf 1679517)) (lf 12550840499) (lf 794709) (lf 1153052362061512880)) (node (lf 828750302635278472) (lf 1531963) (lf 8523620447) (lf 1153061708850118878)) (node (lf 15235080355) (lf 4765294659) (lf 1892455) (lf 3195179)) (node (lf 1400875) (lf 7315497029) (lf 68726792478821) (lf 3187075))) (node (node (node (lf 14161191059) (lf 119860995244116) (lf 14161191059) (lf 14161191059)) (lf 846777897163571348) (lf 104576584825607806998102042) (lf 16712130743)) (node (lf 981871590655615122) (lf 102816351084699) (lf 1144036915530023070) (lf 17249050873)) (node (lf 125905692565667) (lf 13758931139) (lf 9076870067985174806694) (lf 3391803)) (node (lf 4094042157) (lf 14027448523) (lf 15906676941) (lf 1245208))) (node (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 9076653869361651925158) (lf 68725718605901) (lf 8523833451)) (node (lf 14832607389) (lf 103916399665309) (lf 7181475939) (lf 3547567)) (node (lf 10847144912193109418018) (lf 15503843527) (lf 16712016101) (lf 3277149)) (node (lf 4228259887) (lf 15101206733) (lf 16040943823) (lf 123156577386536))) (node (node (node (lf 86871620378770) (lf 139653681234026) (lf 86871620378770) (lf 86871620378770)) (lf 11511308765289750265880) (lf 123709890928845) (lf 140754468831420)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 8634112179769926238370) (lf 3178773)) (node (lf 31338833174565) (lf 58829979623499) (lf 109412288167125515646877738) (lf 3285391)) (node (lf 16040452263) (lf 51132995624981) (lf 16040960209) (lf 138550545711156))))) (node (node (node (node (node (lf 548899) (lf 119858981978166) (lf 548899) (lf 548899)) (lf 11879702697) (lf 120960574963908) (lf 17248936113)) (node (lf 3825410069) (lf 136901614297257) (lf 139103053717709) (lf 70927023726655)) (node (lf 123156108132508) (lf 140200551866543) (lf 13134568226422340206628) (lf 3162395)) (node (lf 101716705222823) (lf 129206375243971) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 991257) (lf 679987)) (node (lf 10404224882845128286226) (lf 94905178124558541550665770) (lf 69825364451359) (lf 2105473)) (node (lf 29139809902627) (lf 13624713411) (lf 13208337187768711561254) (lf 3375413)) (node (lf 102815948431523) (lf 15906480331) (lf 68726792429645) (lf 3441021))) (node (node (node (lf 7748434236364146507923) (lf 136353669906516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579666835947558) (lf 122610245066907) (lf 2039929)) (node (lf 6241361941) (lf 855786745484361882) (lf 141302345490641) (lf 3162371)) (node (lf 125906229502117) (lf 14295867589) (lf 66527500738601) (lf 3350935)) (node (lf 11879686315) (lf 14966972619) (lf 9298226494919463764140) (lf 126454038577176))) (node (node (node (lf 954848893111279762) (lf 126459138850916) (lf 954848893111279762) (lf 954848893111279762)) (lf 1515577) (lf 68725718556701) (lf 8255135803)) (node (lf 6375858207) (lf 139100905971869) (lf 6913024035) (lf 3195149)) (node (lf 127005875314855) (lf 13356277897) (lf 15638241449) (lf 3391845)) (node (lf 4228243495) (lf 745555) (lf 17114718415) (lf 138549740404776)))) (node (node (node (node (lf 1597603) (lf 128655075131446) (lf 1597603) (lf 1597603)) (lf 3691421747) (lf 990909030104334484) (lf 17248886993)) (node (lf 88520954912905) (lf 136901614280857) (lf 9298167940976811344028) (lf 14093884496544365527102)) (node (lf 2886000675) (lf 860289795624386718) (lf 130307766132933) (lf 3227941)) (node (lf 128105521160357) (lf 129207314768067) (lf 129207851638955) (lf 3252619))) (node (node (node (lf 1204243) (lf 1835104) (lf 1204243) (lf 1204243)) (lf 33538661834789) (lf 8120967193) (lf 2023603)) (node (lf 102814874558611) (lf 105016045559979) (lf 123710025195679) (lf 70926889590881)) (node (lf 55528894308389) (lf 14161600707) (lf 131407143526567) (lf 3522869)) (node (lf 129204361715875) (lf 14832738501) (lf 16980484331) (lf 3408255))) (node (node (node (lf 46732801155093) (lf 125358956118106) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579116744491030) (lf 999920078253801626) (lf 140754200477880)) (node (lf 12684861595) (lf 68723570860085) (lf 1013431976714698912) (lf 3227907)) (node (lf 1026919682631049378) (lf 1026937276964839618) (lf 128108608659625) (lf 3195211)) (node (lf 11879686309) (lf 16040845519) (lf 69826438324303) (lf 139648178307096))) (node (node (node (lf 3691175955) (lf 139653278580836) (lf 3691175955) (lf 3691175955)) (lf 31339772715033) (lf 139103322218715) (lf 14020102025499227553852)) (node (lf 14966595743) (lf 1135011022429847708) (lf 15369789635) (lf 3326221)) (node (lf 127005875364007) (lf 15637979273) (lf 16712016041) (lf 3359079)) (node (lf 11879702695) (lf 6107586579) (lf 140203773485263) (lf 1474612)))) (node (node (node (node (lf 11275534473) (lf 1523770) (lf 11275534473) (lf 11275534473)) (lf 3959873587) (lf 6376022087) (lf 1153052362330144944)) (node (lf 720660063086346376) (lf 1116994424628740248) (lf 1826911) (lf 140204310388927)) (node (lf 12013838499) (lf 1144019320927797406) (lf 1044961022799544484) (lf 3457321)) (node (lf 8560118005452542083208) (lf 6241755211) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 10134659219) (lf 2031736) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 135255098540210)) (node (lf 120409073901723) (lf 105015911276715) (lf 140202699612319) (lf 17249067257)) (node (lf 99517145063587) (lf 8338874188302428700867) (lf 8781695141208057757862) (lf 3522871)) (node (lf 1053937981860438178) (lf 7449731147) (lf 139104127639757) (lf 98966247473176))) (node (node (node (lf 117108257235091) (lf 138553095848026) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 53332555817045) (lf 8389615723)) (node (lf 14832378013) (lf 68723570810909) (lf 1153045214430625952) (lf 3416479)) (node (lf 56627600613411) (lf 1468229558850871362) (lf 16712016103) (lf 3391835)) (node (lf 15906218149) (lf 1712335) (lf 13503516619794991923246) (lf 1376296))) (node (node (node (lf 100615582834835) (lf 139653412798566) (lf 100615582834835) (lf 100615582834835)) (lf 66524279119913) (lf 121510733455517) (lf 141304224653501)) (node (lf 12819095703) (lf 69823216705583) (lf 15504007331) (lf 3260687)) (node (lf 1035927981531660455) (lf 127557309087880) (lf 61030076801099) (lf 3359083)) (node (lf 12819226795) (lf 14698569923) (lf 9372022478413690945710) (lf 126455917625396)))) (node (node (node (node (lf 1679533) (lf 125356808634426) (lf 1679533) (lf 1679533)) (lf 12148170915) (lf 991317) (lf 1153051262549885104)) (node (lf 828750302635262088) (lf 34638710399019) (lf 69825498701903) (lf 1153061708850118846)) (node (lf 12013887651) (lf 5570601027) (lf 61029942616163) (lf 3309867)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 59930565189709) (lf 3219847))) (node (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 828761849185206420) (lf 122610379350227) (lf 17114783975)) (node (lf 1946378261) (lf 855787295844221098) (lf 1843297) (lf 141304224751841)) (node (lf 125906229436579) (lf 14295802051) (lf 1908841) (lf 3440955)) (node (lf 7315267629) (lf 14027448519) (lf 15906676909) (lf 116558433779736))) (node (node (node (lf 117108525703317) (lf 128657893703776) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651925142) (lf 68725718605853) (lf 8523833435)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 6778806339) (lf 3383707)) (node (lf 100616656707747) (lf 127007486173379) (lf 1908965) (lf 3318163)) (node (lf 7449485359) (lf 1843409) (lf 16040943791) (lf 125355600674856))) (node (node (node (lf 100065759912082) (lf 138555109113976) (lf 100065759912082) (lf 100065759912082)) (lf 101717107974313) (lf 139103322218709) (lf 140754468700348)) (node (lf 123705863954589) (lf 11732412989545260630046) (lf 1876069) (lf 3195157)) (node (lf 89462576903014139050622984) (lf 58829979639883) (lf 109412288176132714901618730) (lf 3309935)) (node (lf 16040583343) (lf 46734814781461) (lf 16040960177) (lf 139650057355316))))) (node (node (node (node (node (lf 141841429446674) (lf 123157516910646) (lf 141841429446674) (lf 141841429446674)) (lf 11879686313) (lf 990909030104334484) (lf 17248919785)) (node (lf 88520954929301) (lf 136901614297241) (lf 139103053717661) (lf 14093889002893577404510)) (node (lf 123156108116120) (lf 140200551866527) (lf 13134550210374361710628) (lf 3195163)) (node (lf 101716168335497) (lf 129207314784459) (lf 131407411962059) (lf 3424627))) (node (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 8120967253) (lf 1666398938913718322)) (node (lf 10404368998033204142098) (lf 94905178124558541550665754) (lf 8523603999) (lf 70927023841401)) (node (lf 55528088969251) (lf 14161584323) (lf 13208364209916567142438) (lf 3391797)) (node (lf 129204227498147) (lf 14027432133) (lf 68726792429613) (lf 3539325))) (node (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 11437260579666835947542) (lf 122610245001371) (lf 1693423836756508728)) (node (lf 6241624093) (lf 1548349) (lf 141302345490593) (lf 3187075)) (node (lf 810742502202319010) (lf 15369609413) (lf 15638257893) (lf 3547567)) (node (lf 11611234469) (lf 16040714443) (lf 1957999) (lf 128653061865496))) (node (node (node (lf 954862087519248530) (lf 128658162139236) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772813353) (lf 105180088500219139439820828) (lf 2072701)) (node (lf 10805829787) (lf 851282596235411612) (lf 106993846205060452603936802) (lf 3244301)) (node (lf 100617059360931) (lf 14027382921) (lf 2040041) (lf 3424613)) (node (lf 7449468967) (lf 680003) (lf 17114718383) (lf 139649252048936)))) (node (node (node (node (lf 13020446866) (lf 136351656640566) (lf 13020446866) (lf 13020446866)) (lf 3959857203) (lf 120960574849172) (lf 17248886961)) (node (lf 101715631349909) (lf 136901614182553) (lf 9298167940976811278492) (lf 141304358953183)) (node (lf 6644129827) (lf 1144019321196298414) (lf 128108474179749) (lf 3309861)) (node (lf 101716705222793) (lf 981897982156300482) (lf 1071986469458690250) (lf 3375481))) (node (node (node (lf 1812111379) (lf 1867876) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782372) (lf 1794139) (lf 1859795)) (node (lf 120409073885339) (lf 105016045559963) (lf 140202833862863) (lf 141304359002361)) (node (lf 55528894341157) (lf 15235342531) (lf 131407143297191) (lf 3359031)) (node (lf 129205167055019) (lf 15906480325) (lf 15906726093) (lf 3441023))) (node (node (node (lf 46732801187861) (lf 126458467762266) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091735) (lf 990912328639266970) (lf 136905708339384)) (node (lf 14832345243) (lf 68723570860077) (lf 1153045214564941984) (lf 3260675)) (node (lf 1026919682631073957) (lf 1630279) (lf 16712016103) (lf 3359063)) (node (lf 12685025453) (lf 8781650092566125297862) (lf 69826438324271) (lf 98967321215016))) (node (node (node (lf 3691241495) (lf 128658296356966) (lf 3691241495) (lf 3691241495)) (lf 66524279136297) (lf 123709890977949) (lf 14020102025499227422780)) (node (lf 10671579287) (lf 1135011022027194524) (lf 15369789603) (lf 3162383)) (node (lf 819750800968704162) (lf 127557309087940) (lf 1925227) (lf 3408231)) (node (lf 12819243183) (lf 14698586323) (lf 140203773485231) (lf 116560312827956)))) (node (node (node (node (lf 147339658756124) (lf 116560715481146) (lf 147339658756124) (lf 147339658756124)) (lf 3959840787) (lf 5570617367) (lf 1071986469257216176)) (node (lf 828750302635278484) (lf 1116994424628641944) (lf 6510338139) (lf 140204310257855)) (node (lf 11476983971) (lf 9371806279240076607646) (lf 1062975421309026468) (lf 3522857)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 1071985919098699946) (lf 3473785))) (node (node (node (lf 10403094675) (lf 2064508) (lf 10403094675) (lf 10403094675)) (lf 103916265447573) (lf 104576584825608357357895706) (lf 17114800375)) (node (lf 120409073868947) (lf 105015911276699) (lf 1008928926708908190) (lf 141304358969569)) (node (lf 125905424130211) (lf 1613893) (lf 9076843046387410583718) (lf 3211577)) (node (lf 3020251173) (lf 6375989319) (lf 139104127639725) (lf 100065759117336))) (node (node (node (lf 117108525670547) (lf 139652607492186) (lf 117108525670547) (lf 117108525670547)) (lf 135802505322663) (lf 68725987057755) (lf 8389615707)) (node (lf 12684861589) (lf 11658900734477227884572) (lf 1859683) (lf 3449251)) (node (lf 56628003282983) (lf 13893165251) (lf 136904835915945) (lf 3440987)) (node (lf 15906349229) (lf 15101206735) (lf 16040943847) (lf 116559507521576))) (node (node (node (lf 100615985504407) (lf 136355146301546) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119897) (lf 139103053766861) (lf 141304224522429)) (node (lf 14966579351) (lf 69823216705567) (lf 15772442819) (lf 3293455)) (node (lf 1035927981531652258) (lf 127557309071496) (lf 109412288176133265261609034) (lf 3391851)) (node (lf 16040452267) (lf 14698569875) (lf 16040960233) (lf 128654940913716)))) (node (node (node (node (lf 13691617436) (lf 126456320278586) (lf 13691617436) (lf 13691617436)) (lf 12148170899) (lf 696345) (lf 1007667)) (node (lf 1269787) (lf 34638710399003) (lf 69825498701855) (lf 1153061708849987774)) (node (lf 15235113123) (lf 5033746499) (lf 61029808365607) (lf 3178801)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 59930565189677) (lf 3375485))) (node (node (node (lf 14161207443) (lf 125358553464916) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 122610379350219) (lf 17114783927)) (node (lf 4093878299) (lf 855787295844221082) (lf 6510338141) (lf 17249050849)) (node (lf 99517413531813) (lf 15369543875) (lf 66527500755045) (lf 3178813)) (node (lf 4094009381) (lf 14966989007) (lf 16980484301) (lf 119856968712216))) (node (node (node (lf 117110136316053) (lf 136354475212896) (lf 117110136316053) (lf 117110136316053)) (lf 9076626847213796245654) (lf 68725987057749) (lf 8523833403)) (node (lf 4228112411) (lf 139100906021037) (lf 6778806307) (lf 3211529)) (node (lf 127004935774371) (lf 126457663250626) (lf 15638241449) (lf 3514795)) (node (lf 3154468903) (lf 1728595) (lf 17114718439) (lf 126455112319016))) (node (node (node (lf 100066162573463) (lf 139654620758136) (lf 100066162573463) (lf 100066162573463)) (lf 101717107974297) (lf 123709890928797) (lf 139104060407996)) (node (lf 123705863954585) (lf 105015911309487) (lf 59930162520101) (lf 3227925)) (node (lf 89464347826477860678582308) (lf 12175256455500821782594) (lf 131407546245323) (lf 3342703)) (node (lf 8781505959783715651750) (lf 6241820693) (lf 17248936169) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p2444153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c04e47298f2a1ca2378c7a30eed1b963298a150b9a008c378879d0dca28442d185a1002d287607982be943716bc2d8801e943306a415e46ef8dde008a50bc1cb036928562318a1385aa19ba508c66d0cd60b541698461002d283e0f481e70489283606282308dd7005c3ae86ea9417115c41d4a09884a1ef2503c6530cd91b263648006928b251415e4a05802e0ce437387498f1a1d22501c56d0ca12806089814c93ff046408b82bc93fb004c04d49fb8cae115c33549f980260dda4fbc1c7057927d62e4868693e706c415e49f184360af24f7c3e510750d1e1a3851093db0b1415e80cd116524f62de893c9313010c4c449eb82ca096a3b8c7950ee2148a4f4c21505e60a9a4f3c16b04c527961f784730cfa25dc188c44903ae033446d801e861f0d6c29b426186220094187425984c218b412c49318c8224c23c0c781045d278e2438485003d27862408483003d277e07c831293bb08f411c80d700c9276e3c2862693b31ad439f49d78bce0c1434e49d5840a179c30d49d38ab614624e8c20f041a1ffa482c12d120a2542198c44b089a0cc41c8486f89b2136c43746ef8f361bba482c905045d273e1928390939b035c491470381ae1022038c02300e21bd43bd87029397083c11749138c6e244a4e4c6550b3619aa4bec65312f9271e329866a938b17a434d49c3844218d24e0c6bb0c911d9e3ca8766937f156c32749bd89b215044cb474789c217244c847358e8e1cd24ddc65b0d1126e62c682c4936f010405c490392061a1a39fc6390e7d26364c68686936b057c2994915922a191a4d9c2f104b526c610d8798935f0e3c2ca49ad8aba24da4d5c4db0a091bce37980229307002c05b89828eeb1dd42bc49a98cb20b3433746938d26163a4d3c3030d3926963b6879e9347255c33749a18cd6255c343499f813e10d24cec2f10d392666023899893370a4c02f829693330cdc2054989931218d24a8c12d11d91cbe4a8872e932f04b428349958b120b124c9c5990a0526460ac85228dab056431385230daa1e124c7c7af0e671e54399498d8f5e262e3ca87709313002400584fa930f2354282498582d614ea4c1c39108a1260627d863492ff1724290497d89361a1a449c8930ecd25ee2e48522915319542cd866c8d931e7436446e39152008a363c6e3002d1b1636386c492f30134118477d8046175437b875d0ef90bae19283a106990ba6175801905d125de1f7844a92eb19f433d8487124525ce1d583a70a2125c62f181690a6525be1d8801f090617124b6c3ad069925ae2f1861a917f13a428a447988f222fa4b4c35b0a611cb62a885328db71cb436d864692cf0f7426549658c3a07c4309496383aa007a4b0c349081d257e0e9801e92bb159c4adc2650ca12566335895792021e7a4aac5670c9d254e2ec88de92a31eac3b147518f2a1d423a7c7ab0e9d253e0e9823c8e83008c17e86f50ef61d024a6c5c105c619ea3ccc4eb0c691be60a1855f09d616ac28946db8db61e62369c0230da61be24a5c63b0c99252616682a6928f24ec34349458c6216424a1c5d10d0d2506106823285bb0b7433f493f816e0b1249ec5bb003d1c5e36d8716927724043b14939926a19ba49bc3490a21248e2df8922926b224c394493389b21492498c1650a6524be1108303057d24b624d868a925718ec49049298be21a6a493c1f9005524962ad86488e7f153c32442d78e7e0b5a393c7a30e4d1d963d187649247170400f49218ace19223c9c34508091b5e36b87928e0b1e6c38249078ada241a48fc023014e1bc4383c79d0e0d1ea6481868a8dbb1b743d4868a923b0f5c30c47158696007a36cc6d90e29246e1a084049233177c34e49178cde24563c887a18f461e82489c6b50c911b5636a876e92230f74269490f8b8e14ca485c3ef121524361c68450921711a422549098db61cb2483c28b0c9d24163b4872a92071e3c480c7ab0f5123fe3b6878e91fb115c33747398dba1ce247dc55d06920dda3a5c78d0e9523e627086268f031e0439348f78a9e23d6360864891e7083c166822e91e31a9c323476d8f561db2477c3ad003d23b626c850491d7036c24783a30762165246dc3a311b523a628a8513075e16f400f48e787962382472c6390c69238e35386888aef136c2cd85768eeb1e7c3d5877491c307f401548df8c6e1ad434d48dd89b615f246dc3a50cf10ac631982b10895236618383050055235e2f2869a91ab1d943c0c7a30f211dce3c08772912f225c0034107820e03ea469c0db057d234615f80f90895233e05b844a8ed31b643b448cd80d6091a465c2651193056412248c7896a12cc01548c58a2e14442b1814691870fdc460c3f5001d22fe23b801e917b0b842da48bb85c222e616f801e916f089c45ac229001d22ce2c8859703ae0e9400f48b18d6219ea457c6b10cf122b61c3801e915717bc2f6802a91531bc4365c0170d961b92362c6c5000d229e27b838d0b29229627b84f9001d228e00380170d8a1e6c37148a1848a227e3c7889d8f561cba2dac5b70b6a007a44dc38b09661122447c6310c5a223a44cc2f30d110e261c48334912f008c364879d0de12256378802291271b5c3d2489186520c942c7488f82ca14da446c05f0815222e1a484049113200413587ec910f108442c48839106221620e84211079220e422841b10bd) (ReplayFast.packedGroup 6 0x1bd4273851d0a3e05fa36fc7a50dbd05f6166820f02fa1e943948231008e1e6c2108ae295cf0d2428c4ae3908a21a41f7883b8692102a0bec20f059a26a4229817d0e5208c402384210ebb2114390c3ef081105f60be808312091b7e3d7873d1352118450a82f505ee083c16689cb10762b8c09286cb0dd60aa444a871d093a067c372868682fb1ebc3ae85c7093626a42308453059a19b450a82f505e60bdc372888308420fbc4078877111621a4096879b0b4e1cac36586d90dbe1c8444a80110402250c0c0817d10e214f40a8864109e214ca572c34308092b8e107883b04621b44017870b014d2b8622f89a915bf1e7c480892c809f013c11a45b38b6620b256ec117036501c617b807095b71c4c0bf45b3883616ca56cc6f50ec614120f3c223044a003a0eec1dd03ce05fa569c26704e62b4a56bc5b9105d2b562ad882e95a72a7c4004ad189f2069c2c84acf80d61eca566c94b0fa102f611880bd054d2aa627485470a25173e26d85cf15512b2e13a883495930a6c56446db825a151436d89ca959311cc33e867903ae0fbc1738311019a035c227840d078a16b44e74509825a1422563c7af0e52247e11888db808e10222d9c5b3106e236c41441e383c6247a188c67d0cf20c442254ac58b6a19ea46dc29b11b527961e289ce91b711cc33e867903ae0fbc4f28ac301ae007c46d844f006e2932561c3ef08e61022560c5d70a6120ee107883a87fb08cc31083fd0a0d290e11286348a93192454f8549148620022a4c82f0a9220c255dc3ed0d990e6e09684d912a2250c283889507361b2a55cc833090f19ec33e84870b6926660968998956b114c21b49998eca1c9c283899904652a3e1f5875e82ab055c0aa88969207240c3234a7f8a2a14440ea814690770b24095822e8b6729fc55c8a91110616cc3f7c863083621222d9c5610fde16cc53c8a8f041e1cfc41d83e10836217455a885a907720ec420884307ca2ad22d9c4eb0b6619e433d8511075a036c2454ab994fe29e45478aa515761fec3f288810ac21cfc55c88731022290e52182f304ce05644c78a76957f156c2894abd8c72192255dc3490ac21924314862b0a2a14444ed85c312c52ae631d8648956f0bcc1234ab589c217243af8ab38f5a1a1a558c87f0842218a557c42110592ab62a384e9126d29fe4178a7f15492aae430842110f92aa628288950b3a1b2a553c2f705ea1b8a552c82d1543108441a4a7f94f229fc4154a838a9e192a53fc3e515421fc421187b50e7e1fd426c8a9d0ffa2a3c3f48a7f042a2a0a550c3e5105a108c55088389547159c3284aa1841e2a3c54f8a7f0f5e1bdc26c873f106129fe14d8a7e953f18ec32682870f752a7631d82870c992a6e05188a2953316b433c4a978c6e248254ac20f0ebd2a4e31b869e9523211c20d88608e0f206c20d8816814b1c1c05247ef8fde106c3f84a8f8cbe199442b4a8d950e20a2545c41b10b10d56272835480e30bd40384a89844605c2543c41b10592a165218a838ebe1eb2383c70711292a063ea82750fd91f3e3e7826f04ea1fa23e7c7cf04d61f4253fca5114fb197c32e881894f7197c5284a7994f2126c250884a94f3218c24b885694ef08541224a758346164a539c85f08ae214a538c3bf07920dd2537c1b113d929b621087da94d729ac3e882790f6d29ae138826f0f6529a63158403064a113a533c80d0b362022532c1f703f60482531c1690a7529860d88a1b0b21297e50d858e94bb00a41e285970f0606ca52dc5510a61296632c86551041295e1e4835e94ab195c32a885092f713844bd4a5194a22052529c2f31001294652188009497292c527c87b0b3621b2526c0f30171292e43d8a4510d929264378a478b36140a522c4db0a05290e179868a9483009425c4a3f89f2087431a4a3d8bfe181c2c74a3b8cb2194c4134a3987e213dc31a4a3781ee01ea482ca2f120928d627985309467216421687c2946320243cd87e8945f108421287c093cf276c247840493b7102c06c84049313087c1f986348f2b11c43ca497d8cae196440c478d8012087c3c6490590be108c3e447ab8fe210843fc47a389b21e760ac875f0a4a105e20b82488ef7044c3bd479b825a23ca3cac43f08ea1e0c00f478d80b21e2e11e823b03a605223c4c5550c9d1e1e096822e8f07163c0e585968ef7071c0a347618a8224123aec6a912f91d1632089e6802f1d1400b40238eba008a003c75d000d1ba63bd86e88da31dec36846cf8ef61b3a366c78d0d991c363c6870c8dff1e3437f46e18f1a1b82273c79d09cd1d363ce874c8e371e7438d46fd8f3a1bf238cc79b0e311bde3ca86f68ebf1e8c4ed47558f461d5239dc7a30e751bd63d586f48ea71eac3a947598ebe1d62313c78b0c4d1bde3c386268deb1e0c31346ed8f12189a273c76109cd008e37b80228dd31bd401140178dda005a373c6e7002d1b463748016800f1b4400346cf8d9e001a366c6cd000d0106020898893070fdc4c14a2d851e280a48cc63d1231279e11189e693fb0a3c4fe49eb8c8227aa4a8c54112a125c627a89709133197c44c48e38ca6238a2bbc6550aed28060e38a00939f0e844e74a2b81b6124c514c01d05dd289e1c5859491f315ac30e47858f461e1447c4a25879a0efc30d4a238c2a0f0430e4a2180260dd250fc38b079d284613488cc8eef)) (q (ReplayFast.packedGroup 6 0x4962eb85328113049416682f10afa2b2c529883510521b6c417829d0f76157409583490112114c23f89a9127a1e9428c8729024623ca044c3491116103c31586330122022412e429d859a1b6c417829d105104962be81250d8224ac5294125824a0b2620e8834853f0f7426a42738d7e19e2092c8350afa04944148275053e1b6c16484a104e50a7e163829e824b15f4092882904ea1b6c2be82c9106d0a76041829c85931afc23e8ad70cf10a7e1908836853b0054095c3dd11f5049613a82c705960b2414f829d024a1b5c32385430a8a20a41ca812b06f611f423f887310d624f4556437b92962012095c65f0b8e1a1c3d6839b02560df41bd8aa6873726f443985d710f10df61be812a872b24d44a5827286431afc40541258cbe1ebc3438757053e0b2416582c704ea20a409286470a8615141908a0b154e0f941ca4321926a1a02092c4250cbe1ebc3438757053e0b241658275041e1e44393839b0a920c8455386fd072a0fb41f58051024a1b222a4c3b507ca10ea1cdc8290f5e173416482f505ee0b2c3c887650cbe1ebc34382c7126a0e6c2a4868087371b4c3bf87910eca1a1c2ea89bd0a860e6c13945cd8cbe1a1c2e385d10b9a0b1c10788290f221c9c13a8935109a04b44bc82329417171c2e683b5156a21364de88048d0309cc35f8681159216e4426427390aa09cc4354979808e25e2402c873100a21aa4dec6bf157125e649a88db10aa252e35f867c926b11f42348854836f04240db819e8217042c098491f8f3e1d4c21948db87de11a4204489f8ed21bb2405c47d0cf9013e10782cb009d20161a4888b09d2152c45f8a7f0c560444299427388d209ca2bec57d0fd91f660ac8a768afb000c41c427387de222a0dec09f055104ae3788755087618842be4003800620b2087c10f0255000e3ea8003154a197c0de827315c220a2139c2cd041e20a4529845f13521e9439487d904e625e2401c935046106f60018aa5093606f225fc3ef14f106f6166865f041e108c40181bd0d161ebc3d687290f4220ac4d483ef08a612fc204826504ce011c40082350c7604b456a864e9007294c3ecc7bb0f7f18ec14389548f6f18e431d880a8f1318e43c447b3949a113a001c003154a1aec41b46e98dd211223d3c3f714851d6e111874b89f218d21cac435072a10ea39ec75508751ce607980448a9317342a446e981e6113a372c0cb006e018a36fc0cb0819173e2a181590c8e227c53b45b38b6a19fa24fc20f093d152609685450b9d127e1658a0c824b04941194355859e19b40dc82a486430bdc17a88948007000c3f64071842a2ada001c83900060a6c2d98a3b093e099403887db0fb206f417987d114da252c3f14071893e000c2d9826704ea09cc0388355053628ec0de832110a501c624f827304ea099c0388355900e217c54e87c080e3127c139826704ca000c107829b0b6628ec038832108ae26a43d28a9f0c9a19441f286390dee202c2b084d910110c864028a9d0f7d01c624f826704ea09cc2d9800309360bd417b820f053628ec4298a7313521e943cf87510ea6240434383e50dee10cc21a83b50642028c44a86f300e21b243a583550831147e22f8a0a893f1f5424f882c8a3b0d2445f449f80060a6c2d98a3b093e06f4415449f893e24243d389a909cf115c415449f817a2a84179820f059a08c441584990846011c3cd8a9f0a9228c4315883a893b035404e41bd88ae12644d489570d1502f620d88288007000c3f380bd04ce09d4139881310fe2a743e640bd950e000c42483ef0fce083c2d982cd017a1e9439482310f3621b4023883b109102f642487e707de02f443f82cd135206f4395876908a62124202833711161cfc43689bd10e9119e26c85410a0d06f62298466817b212410782cd0db621b40de82cd0db621b405e884888cf083c48f4003800620b20f1c4670da21d6a0dec7a50e5208c4023883a817b26a4229888a80072a1c217820f0b660b3414d8a3b0006139c3eb80bd04ca126c34587af0f5a1ca43d0873b13520a9c1528453013e066c21087e3037a1ecc1348acc837b0fbc3268409080a18a431686390c7629a428f40bd841e0b3405e81bd0d161ebc3d687290f421cec4e5823113520a9c15281b7021200bc23086e70dd61b44386871d0e1604c405388a90042067a0dec0bd041e0b3424f849d037a1e943cf87290e72240411882a7054a1a2401781e289cf083c166829b147620a4273826504ce09d4139849b0d161ebc3d687290e760a9c15287a10336027c1f7820f059a0a6c51d89a9142a19b42298461037214743268a9f08121014314862d0c7229a43db851f808e01544bb844f046a003c1e281230972048401281748a3b0fbc37386ff111621a40968235005e0142273c82907de2b7c25fc20f059a26a422981bd158e1a2a05ec20f059a02f20dec4bf135102f650a87a50f3e1ca439c80bc80071f54543829b0b6628ec0018265154616cc14d8a3b150e2b2c001417d91b608d2001c17d0006108c166820f0e5208c402382f3037a0fbc2058a9f069228c20deca9f1005000e217873d0f4a1ebc36f89a90e561c9425f86d908460bcc343842f0006250c54f873f101504ae2b9819e80070bd417b86e9112a1c2c4d48461059a19b450a82f505ee083c36586e5025606e42d381bd0552029c01980010006) (q (ReplayFast.packedGroup 6 0x8f43e74baf8bb625f62ee802a914b22942c7859503ee176c01548fd885e25f447e4bad80aa10225d5cbab0fba150c4324bab8a7e15143ef48a18a8605644508646975315442f08ba786b612325d2c4d90a7e140a5d1c47508e2007a5d0c63307e20fcc11e8135001d2e7e13f805f15bd2c4626d8b10973b075411f4b418c5e0ebc1d8840c8d93050c3648515075e2bea574c6290c56258a56fc897047a28760e980db05d91c5e0eb81d504810ee622f89c885af16d42c842458bf22b7a119c64104be14dc5a0853281c303e450e40c384ce05642a084d9025a141c3b1876b0eda227438b8909164a1494122824915d205fc1178233077203840dd80c30dde0b5a5cdc62d0c6214dc51a81fb02dd2e6623d847f003d2e5e238844e972b2e54440865710ad2e56329865d10a92e4e2ca858f03ee06ca5c6c58f171a164a5c8c6290d2a163a5c7c5d914be164c34e8b8d89f207d40d94a05940a21f24b1c3491116144428a89db0762258a54fc639153d1ce6318862f01ee1ce25c5c3c306560e3a5c4c6390aae14ca5b1c0ef16c52e1e09181d8970b152c2994b838b921fda524c56b14911c6638c86c6970312bc46b4b7f81ea0112593cb27031e00525bec2f3042a09325bdc073001d268632989a096f307141044b7783a60af20cec6c70e3206725bac4a70d16038420c477d92021d4c3458687086607a41da877c948f136c5234b738ace0dba5b8c7eb042a1fa25b7c3a307212db61f08b6b925619aa5b4c81d025a1f4a518ca310fa12d9e07a830c96cb00642494b63807a02e228fc51f107a11644254b6185d6114422480cf075a124a5afc0d705dd2d7614282c5022e05c25acc30916b12d6e2f6869a96b317bc34e4b4181ea239a524c013032d1e8e0fd802a8b3f15043d1408984560222001c22b000514e62b78a48825f167c09745358196007a246c5390a691226244801b091902260bc808886ab19641aa40038d06000a4c3c275130d29ee14d8a7a94bb0f3452e497f89c225fa581c65916812bce2f18af2825719740954a6389ea298a4f4c65f13d12bb627c8b028bd317a457645cd844217325abc6371071043e0dc810e95bb07cc56e4b5586e60ef41bb496992d200aa570c03d15c12d4e02a804496a318ec14389be969f08541244b4d844e18d25a5c63f04420c0c12d4b498012018a5a3c6a9138d200e32c82cd10052d1602f828904792d0e01c863496830b343364b3f8c7a18d259ec11902dd2cee08981489673017c11f4b3782ba096a59ac28900be1dda599c63712092cc619e8404965f0cdc1bb472d8c7a177c3964b2d8ba6238c0f28b24942308345084b2b8016018a594c9a30d112c9e1a986db06e92c9626c8522872b08641ca4b2382220522590c4650cdd2c7e143864e951309745448258963b045c1624b1b87ea18d2467c3f7119d2c6609e823e962f1ebc3434b15871a1122197c32f06bd0626131818904b92c4e05b82c29623166c2824b0f86520d32586c0b7089d23363af873111992c2e1f7863495cb0fc45724b09813a026c01a80808a7318a429c4b0780be1022312c3750db60dda20bc625082d2c163ff88270e8e2082581c1b10b292bee11e823901ae2bea580c21b04722bfe16c82db003d2bf610e84ef047a08e4289851501ae0ebc57dc1d7003d2be631682bf058a036c0e4801e8f630a2c14680148eb31d643d84abb8762036c00f43eb87d62aea57bc2e1090627844918af585be19ea052c43b0866037c06080a485c319f433c82e11245188e3b387290c46141a579c55302c614ca502c8370ef31a9c41c45a98c8214cc298835902d6003a00bc0170ef216a247dc3ef11f625da01fc03f146d0cb61bb832d06e51f16122824702b201ac3e2446181b6033c160431d8f421d7c3358a15063a118422f8a0495e30e841c74aef819a02e23c0c26b041a1e043234aed89e218f429d4aeb847608fc145814895d3055c0ee852294070a145014ae389e217ac5064ae181de01ea56fc5fb09a124c62a9893095af12943454ad58b9226ea566c65d09421a2a564c449079a163a563c6a30bfe1a7a560c6590cd91e1632a87849573116432b866e956f1b0439f4ab5835e0b12290c3b70a412a8e0fe8314952f06bc18282c48d6f1adc54b4aa1836a0b0a54fc5570c9d193632686490ad20a42536c6290c91200e401866c85f70ed421d40e385f6091c071868a8a13169428483990cd529a61f7840c948718ac34d4a0f896a112217cc2f9141e1a22506c1af0b21282e1ee8376930f151409689870c8d26f607c80f3058126ae29885370bc605ba4bcc4dd09be1b124afc28f0c9924d604e809901d20412495c6f50f3d23ee1e2844e91df03b4082412f825e26aa44fc28d112f017c11d484d803600642e243538ace0dda196c32d077a0d7a1a8c35106a6225a171c2e305ca007a405c67b0cf20b8c17288ee900b16e43bfc67b0cf2144c06d895e8e2b02bc22746fd87ba0dd236dc32306bd1b4e1f286f683bf0afc0e482c4821b077c086819c8d93050c28946238c4608ba340c0ed02051756140827f1209173618182bc8a93227c28143ed89e22b021cdc2d30b4e19b2108c4df04221d7a1cac28104b50df6365832086f713cc27a800e86430edc07288948597102420580db0e290b260098372853b1514323412b8946250a044c2c90111) (ReplayFast.packedGroup 6 0x3a213c847084e2182609c41d108d292e5258880970f24ec4378a811882191c3c8878f0eca24043448c35160220da3d4c41d107d1b7620e8842874f006c00e82ec84af095c1d38c550056304c3d48c3f0db91ea6277850f14c51b762b38c13074e3004157867f07de095c4e78449092a02bc62a802b05fe0c140f781f505e20cdc29e8a050aa224ec36e8b070a7a0cdc50283450ad6007c5c38c368dbb281444386dd0f52220236ec271184631443c786dd14951ea63d48c229827095c1d38c55182600aa62ac0f901e225da629c863085a1f32609cc13187f13e462d4c13804a0e9c1f78009187e30021d3c55d074d298e11381f911c306ac09047b3860e00aa1d3c7b304ae003419b834d05d600741d3836314c615442b380f900560bfc0f783050356249c11388e105ba304c090856b029d312e20f87c8984709c43234c138c5e19fc157844e91c315ac29e82f115da281449d888711c212541138c5702460484317844f055e20e434587af0dae30ec32382650471298e576822705e2304c2268449016a0ae4317862b0056249c0fe83050242298c0918567110e14f420848879846221a208ca0510de3154283876312021db441c868b18a61044421897f10811ece0068009189618bc285834d05d6006c3d98448989715746254c5f8afa30ec4114c5b83fa07d42c84c4f8956220a625c25706d20d8c0068337069a0bac626801b1896002401580b903fa11342c78c4f089e18ac53184b90ace09cc0f781fd02460bc429e8c5d18b61a9430c4c5d9476221e443888098b721bc49d8c55092a141c3b189010d16316620e8848927724ec43f4c5790de125429e86190d4a3154283876312021a2c41c4c55907e21b4629c41d127531463b1876912021e5c345864710fd313e00480b9089a00ac0f781fd0d221862625cc4b189b03e4078844c989700240158927017207d42278633024131261858309005530fe3558408987b000c41287d3103a30fc41046ab819602e21ddc6ab10fe30f444042578776095c013800911f602e406587209293083c4a44c478c6a048431f8174877715741dd40678132026c0688066988b210c270884098870f8440b4c3d8d5a218a60cc4cd11050eee2b383ba981f306441f43bb84ae009c1758009001a0d3400d80b9183e113212bc029044e303c47d83ef05720eec277850f0abe151c090863504ae05d21ddc56707752c06437885f8a0e14e43fb812d0fc10eee2b58c0f11f60abc1dd83c515da2c0425483ef10bd30ee3e7864697a321dc4348a4710f9221e329865b10f1217e19b853d0aa2221a355c6ab10be21f2355c6a70d5621821ddcc0f11f60abc33f8b01015e0ae41f782f1066e14f4224838107160eec00f85510ad630f426586a517a2048c09c8c3790de310449d8a81186e21ac43c8c3b10e530de43788f10f221e3c3b289010a0e30d461b4c4190fe1f9c43d888110da1ff461fc59b130d30f619b88878cfe0bc42048887140b1de45024887956221bc49d8c3d15021eac44386470f221d94283812d0fa930f602f8904927721dc434887110fa2b5449d85389877141c49d8ad4986b219c2e48864960323ec05783ef004e00342598c3507020eec1b6856b1602304635c84ca96030c0c00f81050812266c58486e502722c02607c5670aba307c00682eb069a0e9c60785ff182130e62108860986f308c3bc8688985b30b44404c3589661794607485f8d52217a619c20918631b0c30c4c2f8c6a048412b8642985b218c43f87e710da293c3fe86ad130d2f061458bc0818721ac43987e510221fec10680c29857220424d88609853126c42d4c2789ea2392612c65b131921be437886709c22192611c6530caa21ea610c88710d1307e2548882983b05740904c1b8936216260cc45f10b1305e329868a982b30543de84231079305620d841f0f81304e22682af0cfd10ae21587ba9823132c44149298c7a24a2607c44907de0d341d38363079d303600f838714bd302e07a80ef058930260fc8314980f03bc01e8080980b21cc22c884e91ff14fc59288ff0c8d2c561fa8b149807055c2e5852298030fbc47d8bff939e113a5fec6190c2607ac0e2855f04111de63bc883497f718c411e4bf9827e090254dc4e90a9a14ca050c0a115352ed62748bb497ef13a42a5896297eb03cc11082c501c207240da4bf38816276c031488f8ab20d644474ba7898610122f8c5f1174d2fc60f7861891c30f3407c88e097df17842f1802a97db186c30981d104112fae38686e697d3086413e89ea97cf086413e8bd28697007c1a5840497cb1e844fd4be38a6605b44b44be1973210225efc13d04792f76184825a97b70c0c35141198bba081430b4115823204540c941b38b26163c08f81b297b31aac0014bd793ae1a742f2802a97ab016c11d4bd382ca190412f4bd1803e2f3e307860703b122b6456844a979b0fbc4bb88ad889202bc4564bcb8c5e165c3c18adc97930a1c142801494330b7c50c4bc78ada0a143274bc584fa086457d42718f7609c4400468189aa1a0426548198cc6198440c4bc38ace244a28ac1370a2926362e4898d12f52f0609a8238977f19f433c85bf05c52ef609e851697770f7430c41ad835a00aa5dcc4cd0c1a133a5dbc3d709992ed62a5896897671ac41704af78d7e2bda3bac4db1152166c3ba4bb184ca)))) (q (q (ReplayFast.packedGroup 6 0xc94191836918da15ac19483f500160cdc29e8c7516c2114423782b9114e0adc1578635110e0bc4502893b0c8610445138123161d31d6112809d064a0c8c1b48c6d018603e460f8c75005531b61828307005612cc2f283ce813b15ac04e4c69862a0aae07c8c86813b31a41a480c3075a15441b4836d013a31a45d18473080611d423483ef044a1b0c0fe8c7d18da190c18a80f5016a03e464386010c6a0aac640c2270295180631884f90fb10aae0d486350b2218041554c6d860231b263ec4691746086c57f823b031a071c16180b50baa0c52638cc71106d02760618c6908d2089423a8307020a0c0c5d18403075a0db463e81d3038e15ac04e821b04760b0c14b8c07012931f60c68c7c943f12cc2f68a1e98fb0c0c04ec56b05260272638c8350d5a20b20c6c21b031931a6061855d12d9289e54086470f1e240420e8a2685570ad415581d89897190c61748a184de2282617c635147e2fc610f800e966711bc00f4a279086289c4244b0f847e08e413f8064944f2b54420469981b2036c11f45cf84fa31a2263c06b0f7108962ae8224887b11b4441431798962112189c27f18d108960618699044a03e421f8c7d0626320c44843138d32030c112843f18fa03e42638ba3080611a4220843d01f20c4c2b385cf062e003c0f3804500ea24122e7c0f90966312418644c7875a25b4587800d14ba00aa112c69901860db41b484c708060cf42e782248627069c01584f9144d08965d1847308d20fbc2b385510ad60894130409d813a2412112c3bb062603ac1128c71034e088c27c8c2f027215f440d87b9085a208a112c0f501e2003c11280448fff0b343f647d9808a003a2e7c0c30d320da41b683ad06c6114c19b85d911220d34234840308e62e8c50f85d911be31242e7830d16ce322a30fca811069173e2b585510bb20bc429e81f503de316c30c84d70c6213e4352800f18ae1e3413287d90f4a173c599861f0cb21ffc40f882311421f4a2e7c825102221cc43e85cf0fc92cce33782c7047e048c41785070ed21e5c32388348fb31ccc36b864710461f8c43887d9101d0c4e599831283fb07f45f846998ace1a625d6c8370d5220b234ccbad06da1a6406184691902100c18980f5191703ac644c095120932060618bad08d20da434c84730ace2cca618cb0912092cce0f781fd18611a6659983690d312cce5d683ef190e030c201847508d20db459985671901010602080b8990332041864c87804e03c44e7845099030c2c636c10518e22412599c0c3175a0db4201847508d20fbc0148025139e041422880b9007a025459985510081310601484b8975b030c4b6836905d62eb463680f918ea31040154c7f842a152263ac1ef03fa00a407c84b909861862636c0c3098f0bac4b6800b098e0fd42284c17908e107443e4bad8016131c1fa84510d3303e4348869909662fc401544c7819e03c405c42578c020762061c55d0185063657f823e818731d462a818d190e030c63c825718d9030e643849518ea31541f7818d0536131c12b82f1066e00a40fe830503ea0bfc62d8ae318fe320431880b7070e0b0c1b48bad15fe102402b801f09720b7c34085670d4a14f42b580c3106a308c3c78901182e10943e64c87831a131c12b8c85962a233c0074c75831a131c12b82eb189a2c3463a8c7f1902320e1e6802a9903163c2c9862f0572113a63fc1fd1122003a63ac449089a18bc15c8594831b15740c64b8d81e2003c1fb844a831b063412b84c7171a31541898257098e2e3462a818d07de226c0154c6187de3184225418d84ae131c5c68c5507de00a40fe81f503de316c63e88910c5218c41c3800f06d22eb420486ab00b2015c4bb8c7f097206342b6814b0d021af463a418d87de10241398261006a01640f781f503f2097c63a818d053131fe02c83ef175a07bc0fa8691095619e463a814b0ada24125c6c2eb189a31f401588c3089229741e68b0f003a2e3263ec1fd14ea2e3263dc8cf18d6112263cc02b078a2c361fb8b0c960b207c58287d2898f15742634c779502191a63ac05900ae0ba40ec801e98e7212420e887e98e30254127809c98bb00a418644c7898e317412b8c0118df02dc636c33d001d31ae192800e98d3086411e4b6996d21faa5c1cb830fe93196632840898cf300435588da98cb1aac6004c6390f217244394c618d56102262ec4c7180203c4355872098af183c2b5814b05d2076261fcc37089e270e05b800e918318ec4e144c784ae131c61f856705d631344608c51983e00aa460c2eb119e23042244c3f898e0bac12b82f103fa0c140fa81ef1186113c22480b7055e02bc007867f187d22264448834987f0da419b833b003e076409188870ace154462b4bd1910e3144525868b0f5e1b5c3238bd0898f095c26382eb189a30fc1894c418ace307a61fc2eb005612cc4618448970f2bbc33f44c7804a0bac12b88c3098e11245c381ef03fa00a41b48c3e8cc7198c32f865b1041198e413866310f530fe30c86bf09712e1e3488678898f0bac12b88c3089e131c22446ab806e1aaa52ccc3b10d1277652c88250cc621e2263c02506da07bc0fe8369066e18642a8856b0ace14f417886910d4a24ec62e849504c22e1c41c86c318ae086434584c702461ebc36b864704ca30fc04d878b006e277261fc03d00f61aac04e4c3787ee) (q (ReplayFast.packedGroup 6 0xe2c01540638ad6018a0b9c6e9070e0094043897701ee12b4022880d1865021e05580b31275018e13980410aa20db429e808702e607642e386e905d6161c204899b00c612542568c4b1131018e22580cb006e2d8c073809b0c8630bc03141d982e601042a8836904e609641a281d908110966012834d05d6007422484ad186505ce0208baf008215441398087013a09641a28409125a0e2c50f84f90b1a1db40158173003e080c0ff4259940a20dc51d834d05d6006c224844f0b1e125404f89b709ae13e43c68c73017229443d787ad0c3e1bdc4f48c42810f09cc0208551013a14f447783450812021c0ec85c70bfe096424a84ad18fa2266502857d104620944138a811476240a12cca050a7a291c63e857d1046209440d8827150228ec24d890283b3281419b853d113212b44a3857d104620743e98b69103e2a04323808f91aa119a043c04104e615440f3809d11de1024496838b068a0da463084b912fa251c50f82e90c5213e42c682590296007c5e781d909aa1a041018087011e2a2250fc591035a27440d1802a93a31d8c00f494780c2016449dc80d003d24b62248525089d23be1a682eb00360074224844f01e629344db8b6300122ebc5c985930c522b741314273808209cc1b18369143e17644b68ba311de01041b18369143e02742ec896d17462b4452c8403158e1a84314862d147a164422181a30056003c0228073120923be25a843f14ea00aa3e7c7cf18761e443b2872711de20743e98b6908ce207a477c82f0faa1e6c3f642738ad60da402085d904e618a42c78591070e0bac20488990d1e18640f58b789133112c29a8037101b2b440074273813a01042ec869d04e618c451e859105d6047420480398072003a139c09d00822b1c25a856b04e60da4580836d0c6a13e43b688ef101a0a4c618480d98fa1e361a682eb003a0e9c22781490d5608fa3b6c01b069a10243b1c057001d09ce0f3809d008218fc56384b50bb21a742b5889b0c6a13e412c8273068a102400f86ab089e105c2c68c56882f0164007427385d600ac2c9844f03e62d8c131425980360d34204805d00c2015c14c8272817327445b84041813a0cdc29e804104b20f7c315863307de0fdc4b6834d06d20bac2a8856b017219e435f8882882318cc315826304b609fc01f40b990de006c33180b9092a1d8c208882310d221dc43e880f0b3631fa208ca05082e198c44c878d187609941d3883714a208e43d781230ece20342084763892a20e444184ad095209cc41a8265140a24ea139c25b001e059c01540b9889a02e40738c1884b30964632827304b231945188c6511063004561852581e61aaa12cc0410a7a24b412c85510ad6251a20bc86f0cc621b4413887f1102292c52788750fce204c10a876302b209bc2a4876d113a105c2924947940a251a522c4250f95251e19b8839092a198c522886910ee21f443885390b92251a522ca59095a319c19b8a59095a12a441c89cf069a113c00e801b092a2934355800902920e9c51bc93b04ca0904540493b8cc62d823c6cbd10c8e29143c887651019096649684950082198c04e83370a7a0eec1b683690aa215ac437825914d628dc533893b1132317c3238b0700be099456f878d1915299e1dd8b0508a62ec251bc337092a29ac43783bb0cc625b41a682eb1762006c227893b113229345b18647006e099404c425990de125419b8c29156228dc12c81e714ce2e7c5834a37906a0eec61642599562079c533878d001e28dc12c8111047a100c0308a4d180130b6331826516c3191c3c8878f0eca24043438c3516c220ca614c96d069a0bac227801d01e612e401483cd18652ec643f8c2d160e3162535c3bb14d6314c43f4a6b8cc624ec44c8a6b0c8d2d862e4853910e522663c8878f0eca240444c880d0d15291641282f31021203640682f314892c16436887b1102292c44989c894cf0eec5824a4786d2132a44cc82510e621e440885c911312916522881c901b20344044a45948e2082406c80d14ce2912582c7ab0afa30f4411492d925a2964518c44919020baa4f4c73b0e4e28c43ff89e8925b010450283370a7a2d842a8856b10de2c1441b8ab10c8620d461e892d0f562c1c02f8453176218c46464b058aa221bc5b0856b0082281455881e7106a30f43d58c83190124b63318c230f2e1e3c3b98901160a29445298c29125a2b5442e4c83973e241263ecb07120924ee411880f05e624ea020c09d008218ac1f78c4f158d31d609687fa808301044578c6588e625b2020c369160231d42b5809d00812c0625586b909962966234896c8083154429e8c87096a12cc52c8c7d0081296641b83370c5a220c6418c64808331c441b8337008231942298c6d0c6a1e943b386d7191a2c0452c4c8d9312322e10e800e990f20dc19b853d16c22b1c3168c811907114c2018bb198e221bc63687a50ece1b5c61085390a0e21dc3f0812317620a72640c44918c2009c4e74c75813a154431f8ac7096a12cc63a8c7d89f6047c015811b0bce1a7430781fe98eb18fc0f38634808325b41a682eb141e113c00d804098db20bc4e48832879f12a41e7409d8ace0272587c21b1901030e0fa81ef03b10276061833f01392a8617f82211541289e404826b0fe5030e061833d013908960d485948187089421e80c2844b030c2a88225013a) (ReplayFast.packedGroup 6 0xd32351c44117461a3e30788b503bd183e11381a505890e5631d83948bdf12a4256802a888b086c31a433b912621720b9cbad107105262b38148829f0d8c3434149829e0c941fa8449029e0c941fa800b0676052422786e9170d05260b98149095611140a74149829e0cec192832904ae0cfc1fa844f0016293400c86e915de24b424a800d066e14f42a8856b1072052451b88348a1f251c343433b829e0c941fa844f015e0cec29c8c4f0a1d14e633f83411171143e0a7832507ea0cec374850f0682307c57b84b88a1f053c19283f5089e02bc19d88b90cfd0cee0b9814f067612ac222c33d11050da657f82bc8677053c192832904ae0fd4374844f0a1e1544057853905660cfc1b4833b15fd0da629e8337058e183c2ff809d0d1e1254361844506d212a4015816103fd14e604e853904360af419d801f03420cf462845398ad60cfc006814b06760cf400f8bcf03423142287c5510a1d09be400826f0fa9143e0a7832507ea113c37480af013a14e410d833b003e2bfc15e81a1038a143c0154539829e0c941948257067e0cdc29e856b0bdd143e1df83cd0c310da629c868f110e22244a3890286c71724419425787ea1ba43518259005506b631b86b513ad053e2b3814e82e728142558c70829f15ac287809d008206b412b83630aba053c1b4817286c72bb4223831682e705cc61f82eb8c62111c4dc417386c60e8417588bb0e060d8c22388b5058a06a40d7858b003e035c007817318f1143e0d68041013a143c3efc22713e5143e12b81ad029e010404e850e8e070ac4007450f8a1e111c45a82be8a1f2c3437488a48a171c0c00f4363889e0acc2ca4317844e27da158c4b5045202dc54b8c7884af15ac18b81ad0082053c45681a9089602d4224838b013a0ac415e8945161e095a158c8cf0562074c00784f914de29940154317808206b40a788ad0352142c2c8850f04ae06b4020814f08920e2c22580b5115a06a428585910f46143c46782b1079e003a0d6c3170d4a19e418b81ad14090c5e2b583170082053c46389e5089e02bc2a881ad0aba016429e867f092a0cdc16382df003e0d1463987df0ff221dc3f1886906c621c23efc86f18ee1e443b287df0cb6219c3fb89970fc11f7e63b87910eca21bc561882f1706141c09687df0b921f8218bc56b062d14e6436887b0a72220218bc55d00b201040a788c713ca113c05786e90aa2292c113809d0a7a2a2415e89ff0ef6069408f88e1062e007a544c33714d70b1c417844510ee14e443e48c78aa2010452582270aba053c02c809d066e14f456f856b034a0af416f85ef906a111663b87910eca21bc417885f088a141a18bc345183d06b62b58041029e292c2a88059013a0da40d688af062e02bc11388c70bce06ac15e82ef040607fc30c811b14d506b60208227029e02740d68adf0c5206945bb85ee8d1f21dc43e853910d117be020814f044e18d42f78b0109661a3c1b48a889603089c2248adf139e06940148c4695bf112422583a1015e007a561ca811205292e0a7804118f6279461f4623816a0b1229dc3c9079a14ea1e7c1a50241053e2b383ef0082053c57b888286c704b456585c90cb6188c58b414f813a01042ae83ef069a007402c856b029e006c1b182eb06d230dc1e78882888b31d43f243cf85de292c319862f057e27fc22288e1099617fc1e749f783620b1202cc041013a086c5618059075a100c5d18aff13ee063256ec82f1593166c41940599586010404e83ef08120164030821b068a2bfc00f82bd034a003a561c56714cd224e22f88428a7314e444988a8951300ac4708a6503da1862535c68f0c69299e44c8834949702d4256844c91c323840154a418956304251ec5d9181928c60148a408083159c0204a1f87de24b460089cf141f009c3554065847e08e41468064941328ec33749e9947626da40bc41d102d26de337899b8ffe20523ebc7a50dae191c3eb826f10011f5e20e87d692fb01ac038494791de20ca49dc27f054d23be2e4883091331074414403d807a003a406c8251036117c40b47cf87c221223c6cbfd0b211db600f805d17c11a8e1c58ac88d27086413e82388c3f0e2c2548448862f112c22784b3139d0a9e18b841d1411078615482a703c2067a03cc65900f117be25a8027013a2b1c3158a0f08960e844e785d9010d01062ae804084e71a4c2244035806a003a12cc58f03ee1652128c5ef14e906ce2f781a30b2106b635180630891069e58187f080c70f1c4e740418082018c63281a70c5e0fbc54c82eb1479069e020806318ca22bc54c867f0bfe1afc0d3834515860b8c06b82e715a2003c02a8904834f31941a682eb003a11243748c410365018e02080630c5e0fbc4b6834d05d600742c78595147a2e4c2ed81ad110612b4523408f877615f203cc2cd055101ce27c81ad0b21018e1398041066e14f403183ad12da100c5d18a590ad60da42a88259004a187c2e381a70886161c2c5808f185e0944316800f008a1e2c03c8073052d094610e8250811f28142be8823103a1f4c5b48825103e209c540808f11e1094609c8121047a09440ba41a7834e003c0598451092a03dc44c821f0089069e27c81a70b29187e12c86c3140a021c5688619001e07140e681cf0b2218c4300823f00f215f441b87cf104509663618baf0c320714101859303b3))) (q (ReplayFast.packedGroup 6 0x1ce1f7844b0d56103202bc899034625d41c58011054622640d1808704a212d425981490ad600ac039814b04ae0fbc00780c300ae28f2061c2e90bb206cc061869c810f00440d185030bb222641f7869b0d4218a4316863f18b62e442c8830d16ce0e3434b808708d22e8c568800f16a628ba0d1c0110d620a8c1c582e9113205242b58743096612d4039814b04a2095c01582fd07de003c0d1801f00af015c20341a383462f3a128c4b509662e8c21f825100551d0e44c82fd07160fbc0a480110bb21d0c58a844b010e1aac534474380221ac4151838b0ad6114c29e8c770f221e8435c883708421d0a1c5c89907de00441c58ba3115a0ac412b889b096a1e0a281c01b003a28f2139c2730a05095e27b838d04ad140e23c88ae85af236434e42738032176431482d7039222c20d9c5d9003a18a431582730d4616440d9838d0d2e2934015438b802217640d485910b260e2c46c862905d62b1a151c2a307de140c50d871b88ea1c6a281c2a302921a3c2814a3d947a290c00f4a4d896a1a82525cc0f10d51a5e31586970c7e293422542a38546220a521c629070e2e3a151c01109561ae40aac2a302aa1ae42ec84ab0d3618fc3148a430d422e4462d8591071a2934525844a949b021c15c830c94971bbc0e28bba946f1b946004a0d8cbe2a524fac3871175271e210885a93730344069823a8023004441c42dd85ba181c17048ff82a223fa1e7c227079d0676084819c8e8f089c1614011802220d21fec20d0cb6136409682670e8e0ff43b7499383ea0afa4c6c1d515f5004600886a5113226344bac47312ea2a6433c8923139a03346008a68931b2814008497b9436177453a43fd8eca1c9c1fe875e92b3196c4fa48e385be06a411286310585237640d820f0fe123561118b3685470f6c15140118ad600420aac60902a91f862d382cf140d1f4e1cd86c680e713e435180728f07003c039c02b0bba01ca3a1c81b13521fc238fc4f7071a1e0a370c0af0dde256406984d08b3b0bc4162437f84521c7c5bf802a81cb13e41138a6e819308a438f4011802220d2011cba3179900462ae882f004622641f7801108e616b41bf401180462264064859d0b62181c3048a1b17461b8441887430a7a13640088c7711aa03923a6c7eb130e1f4a3a1cba307de1c6e03084088dc3135406888da8b3b20c444c836d0292032429e80118faa10b42818c7715022b0c3c887970ba61d943d086d9105a1fb441b812d142a14241cd80108a072234517442d8ca620da17ec5af070e0f641a28471076503260118899092a10741f784691216259c5dc861f162a181c2ff80c901ce05240818073080e079602a800e83bb2bfc10d82bf057a02bc17e41db83ba238c0ed81e502fd0a8e2d781490545107624d882c82af055c2e98b24882b0e7428142fd8352007a151c5af070e11ac1d942178f421d942d28ba50732271a0bdc2d51641055626585b10ddd008e011883281cb14f419b8993008102360e38b3a804720c4046855d0a7a10b43ea85c90cb621bc01182790f760394343898d0f5e05ec3b38507066e1074446882881cb107424d8829137220b2011c5c90cb6191c47f89030f221e5c3c78773120225fc56a85c90cb603941db86f102b2055c011874305fa10543af82170546055418f88dc885b1574417408d90660234418410d81ce0324081408d8b92196c046855d0a7a2b0c24a810d07de11cc188860706ff0524202410d98ee1e5c3b9897b0f1e240456a85c90cb62b0c4bf87910de21d94437842f0f521fb43ea812f03ca0edc32d8089130e04b4086418188d2259a008c6eb0dce1c8c3708201030210b4008431d8b361d943d0812f10be2c444e488a90732031c116831d03c50c860968b1086371f744c88808811b023441b410d8642141c2ce871b0e9a0c6c086837f11b902364198a670a7a15744438c770f2e1dcc3c888310b9225fc561834f092a0fbc0468c1b06e31bc43d089c90fc215da046c3ef12160f7423489671772181c07380c90292040c1b8808d080d1a4e5e283a70d2501d603a800e93ef220c482888d87de22324f9c2cd041e0a924dcc3ef08d22c1a4cbc1b1001d2566456844d0c661614161492d974625da46bc1590495231e63c88ce917312cc46b48a586020bfc015489384522c4a433c9590d111f86229837908911c7e05b88cf03be0afc2288ba30dde036c1d1849284b31dec12c81468e07177450646ef88d62cca351c38b0bb6163a347c4690c1f0fbc20245ef83be2e8a237c6ef0e3e08021b6c3ef029211a42024369803a2d92194c1d305dd09660e982c084070fd401580b508a105262a880418ace0104533409d94a620e2020c567008101660c6821b038e0da2020c33d00b202741018ac70c7e05241d68469080611d40208af906da02d460381051911016619e814908e60d2423483bb17460fbc101809d066e14f402080590ad6096419480b7001e089c0d28a6b05790ca6228860f03be08a46354259974606a412c863109f2270c0ef425997461654221868e8407159c0a4820308da1f82101c703110612ac0a483ad08de007c26084c30bde1c0c12c8453066e14f410186190b8e0ca450284ab110e125460b8b050d0e1eb43d08c6c86530cfc35142598d460ca40a4843f04b217bc3f0c8830e070cf4351c149013a01041d686a30aba) (q (ReplayFast.packedGroup 6 0x1ea632087a88efb19743be437f816e0dfa3c6c4eb0f1902263418088902300945fa480d8a7e2cb20abc54102ad016600e8058900b100c50f480381f22e32300c62f0c011ffe11388e08eeb19543ba47eb801a2e6a3eec20f10051f6e00c897a80f3083c03c47d78cb225223d5c21d17811ea627a89848f3b13a45c2478387de2e5a3b4c3dd16e51d3627c8a608e8708745ef46ed8c762f1a370c32515e11b760eb8aba8dab083c22f8659125626a218dc5ab06351ac601781e08d5716b435d867b153211e40e488a7039e288c1af86150bba074c632841b145a05d4324865106e618a4315862d011602442ca812108861f6220dc447105109ce5168829083609cc42d407394da01ca351c7f10d2f108c3da46918f5e0f8437b407380e62012307c3a50a21183609e8afc8c1317243c287ad137510f657e8199032a08140bb424d851a1942020ca8d049a010421e85ee8c0f16f428845ef8d820f74324865109a6132c314857702021bbc474893d039a18722e7c8410836216a2e5c28f137d170e36086510b8615da2bdc63b0502192a126ca8d049a01042bd85c38d820f7448884cb01260d4c1ba832314b115ee02089130aef1b041ee84d3099603543778103004e009459385718c3a186c2d885f4849b2a34360824c8a031b04328447784d21eea223c41f0f7510f6020891287fb20fc2bb884286a30a3c327431d8a822c42139c859107a218c3f887db10ba201c2a083fc849b010432841b39086106c42e419d806a1e2a0aac1cd039e08fa020c5670081049e5c187fc80df03ac2694041802201bc0d98011008201bc352815518e101ce2e184770cf101be13980410d4a01cc44c89dd00821a9443b806f00e701cc638406f8ad61f8c00880410d4a21c4270887d104614f442283e10aba21a403785c70bca0c7440782150da901be2cd84e1033a1a8440782f1042a05643c286ed0e621dbc3b4824d180624cc476806f00da049c1a8442188be2db220ac1430b9d101e0138c5c87330e6420a43b3820213321c5c9a5164901ce234890b148e133c073807286e318fc203869e80831574020419d8c7e067434e431d8c7e0c741c58ac6863b18fc1848ac681930fdc064431b89d61a8a188c3a308a10bf632c89f285bb11e42e08af484e700443588975087a0c420d9c6b10bb216b4139869a80e711a40394041808220d20d0c6b90365067631f830b0612030e45c802a80af09d43cd404180821ea402b801101860c6c25582fd0342067416e80410a7a15ac280845318261f5c4e440578082015c36e431b8082220a16ec94d08f20b72020c1a1002201040d9c4ab0301068e181863f17ad0106061819d07de28bc4fb8b0700be01041d78ba303aa06320cec011033a313c0ce80110186015c437853d0ad6068c0d9850108a61b7430482fd86060bf20d9c19d1105068e0088bb308f2170416f88b0833b00440ce84ab0022067425a84b30a7a15ac63b878f113a1e5c3b98791034225d41fc80c300ae10bc0d1886b00560ecc31f89d6834714f402b856b07f206cc217882f18ee0c743c8419d8a7a15ac63b87970ee600440d0897507de030c14d805710de15ec2e385e511b22b1c31f8833033a0c6c43241a18186004435c81a30342220c10d80110d22181c0a483ef080a0ac622085ee8343004435c88830022068c34886b10c0e052430686b90186015c437853d085e0fe415887910f2e1e3c3d08773113a15ac54081b303420dc41d9c86f03662a042b8831d90de195418e87aa8343308461c8221096a12cc45489c9058e114c15f85cd088e02bc1d9801f034200aa0d9c42110b9068e00881a30ad6004406185ff05461ac435c805710de14f4419857b0c12292c008805701861ac42ff856b0a7a15ec4198c770f221e8435c81b3106d15ee151883318ee1e3c44e87970ee61e44540829b10de0fbc0ce837190ca1f7443587f310121954106879c833b21bc3048c770f1e22743cb87730f222a042b8845308920de463b87910de21e843b2886f10be20c432a88a90b362c441b88399018e15ec0df85cb0339182663b878f113a1e5c3b98791150220bc3d089c90ae321cc3fd88110fca08344c889870ae2167a19dc33b10f10a8e31f8bda8187004406182a30c1212ac23683108c13030c15189751105140e01380290bca0c3435043118a0618ac18845038d3617dc45742a385462262280c3dd14810a8e00882a30956030c0c042a38546220a213c3090d390a8e1518c38880f179c1c5c30b00550a8e02b853d0ad60a8c32382b1071631da151c3ef07f2015c21787910f4231b41518453160e28ba1c5ca2f04ca01041d7805f0e2e171217ec63f158d0ac629e8a2f0ad6223463b42a393ba21bc29e856b18ee2a043c88c210e4e1d9442f82a3010e1ffc2cd850113961fda151c7eb063a2082128cc6d181e0cec0d9c829077220b2061c0110186068e30381490d7227da061c0110d62181c0a486b900ae030c3c887a10346183c2138c6d101a303c564808683471e842298c6d106d030e29e856b18ed015e02b85b11436182430380110186068c25586e08347220c02b8a1b018602bc00885d90b620fbc23a80231136113c25a82b1071a00ac18280e5001d030e02b85ad0b320a8c29e856b18ee1e443d080c3010e20da0a5c63f16b1030e40e881f09b21d32043c7ff1581) (ReplayFast.packedGroup 6 0x204416e86390a9e230c2e18045095a05cc19884950a6214dc2f785c702de113c1bc89e5030611ac21687ad0f421bc441b83fd077220b2101c6390a9e0cc401584b90bc60abc36082030c350cc61e483cd0a61011607b80f900890c6e42c82c4862317ac0d78597127e0e3400742af83e207b42994203898a1922032c18f0c7223dc03241078ffa204c50887cc80fb06a42d8859080cb063c16e80650c5e13d4278837b016e233c033845106d200a41c0839480cf02dc18888ce80cb063c2a7863900ce25c40328027020d0196101818f0c72153c033897105ba01f417880c9016a107431189070636019457f82d9055e0f6410483310a5e185a198c2c70c7214cc2e3860e80cb089c00482c30226019400d869906610c6e1a3831b027a124c06c818c8c47089c2a786390a6214dc2e38111022e0b0c16382db11d2183e3f78173110e1a243d687a106762a4220ec06700fa229416e8227031e18e42a780c902e602d4101888705e210741618113022e14cc2e3860f08d620b434487ad0f422a441dc88288c1f153c55f85f915791076515833106bb006c514420380ce089c16e818f00fa0bc42eb81b10e9a1644057859905860b1c3f78173152210744b24067831e153c31c88c300ce1784220853108a20d744e1406785ba01f40c786390a9e032407a8301016a170c10184510452003c19587eb00ce3052235c7fd10f621b426d87068307153c31c88bf0a22060c2fc864a872b124c0da80db11250dfe1e383c30f510c4618889828407063c2e1837e8193111c49388e70a6501f616e80c9031e153c31c837b00fa009c01481078bc225a203ec2dd0192063c2a786390406089c4b881690056175c05a81df057e0b1408b807d0036036c198407d85de0e544aa828d00fa041a101c2dd0192063c2a7863908d6003c1fa860f0bde0cac10184510bc602bc299849303da0ec41d486168c1f112422580b5088e0cac007446b819211ac50d800f015e230c48645ef85ba0da40c7854f0c7214dc298800f0bc61e8c1fa81b5016a170c51582c087130d741c445c3843623922bbc227184d12ce3f9820d101111ae4708ae3005505a62998169022e188c01544478a6e1e8c2984441878e0f0c298431b889a0cc41d0860e831f010435b8a8c80df1b04516406780260a3c0334041951a19140378041088d01be54686c10ace0f7432886490c7601bc0c786d5049a12a42bb406f896612b4037418f86362a342b386c10c9218b43288af707ba11ac2e184a9095a18942208567031e00ac30d861d03ee21342e7c5bb057911ae2b386c10bde12a425685cf0b7a24f437780af053e034c15f431b951a159c36086490c760f74235831b0b8612b4259caa311da0c5218dc5670bde12b418d446b951a159c36086490ca22bdc1ee897b0636170c2548625131e11062598093053e11ac2208af8931f159c0c7802b0bba186a18dc31b0b56173a4c2c8b11126089c007497b895a238249fc229127d0abe57f82af0dba0e9422649658ca61a2c4ab8a0692bb18b431481af13d925361318ae1058925263298b28925708240e281cf057924960ea814c922301ac3dd490b85161942476c1ef0c35238e329886691c320fc05a80c9062e003a41fc025004e20fa0b0c20502c2065a465c98f14a122e62778b4c9163264c16148af8c3a184c0f88208867719bc503833b0b36303a1dcc833077220ba3a5c2270e9522b60388814913711445b7844a910320c43ea883302b23092431c301005516ee0eb82ee885b05cc2168686868f16ec1a3485f8ac60a2c364485d8a2e0524289485983be06d225ac4b510930c1c34f48438ada0d4241fc38d040520f61c6859685bb1aec16e82e0808b08a407081df16be0112411c63b044209745ae82628f9f1a2c34382f10b8e03923c6c4f716351c1e443884910c61f3c4408813149e117c1068b6a86ff009405a844b08a20e8c515836909260b0c06c837f0e0e0e4400681b48e0f0e344cb46f58ace1b5636083dd0ca21ec431244478fda20a43608567049a111a35ec65f042a2a1221ec14308791a4631d827385022552039c63706121a42020c04100e609cc41884a9095a138423685cf0b5620ca2e7c0ed005511b626c882e84e720c440a807308da09ca259c6490ca218ec148446d8d7a11b433e822b0cf2075c17380d3053d09ce0208073095a12a4255882904e612cc2e788368d570f743c645cf8d4a0f8410786590c4e1cd4223882f0ab628b45a886510faa02744658800896712cc41b86a5041e0b34015856701da28b432885990faa09943b044b3906e1a941f0820f059a196437a87250f7601344ae823084e70f84107822b106e196437a879f010e00ac2cc80ed8d82159c1ee896480e7010413985cf0e0e12cc26c80ed00e620ba076c22b02e615f40768c14896712cc35a863709b2249454544b3896a12cc26c84d7188a20fc01586370daa1a4635a85e70d3903b6009856d14e212e407b80ed13f909ce383822b0d221a945e18173182a01cc2b38a9d0d5609ca36ac5ab18b51a4602088290daa12545e1820f045620dc039857d0d76280c2b486ab0cc620e43488a5080e71aec2ad80728dab1c1c3338bc302e620a41f086d51059207e1ee8a208083010441a478d8b561e3210bc6a7042d207625e8bd8902303e440845b78b6e238a300c4f70c01))))) (q (q (q (ReplayFast.packedGroup 6 0x98a22ac02713890ba6436887510261f9c13382e880c316b4030883685d308344a8872f1191091610d82c280c301842ec883880c317642eb85ad143616ac2bf85dd0bb600ac174806101d603e407885fd0bf217dc2c085c70b320bc4329883104c21d1c16181770c6618b410d8451124a139c3258a050d12219c3d784530dae0374122845514e620bc02e853f1845139e31686490ca62814149829510ce064c229809101b9018603083011029018641b8839060228ec2fc80eb01f217ec2e3859905e2018427384d302e5139e3448957010d01861808a3b01d603e407885f90bee171c2cc82f10af62814433845301ba313412280610a3d0ba607580f90bf217dc2e3859905e20b1c36e8c4d048a2e54273830102e60ba42bd86730cda2aaa339c79f12021a2455844e7858e19cc27341078f4a1e7c39989010d1a041a339c2db04c1139e0b982f1105a20dc27389490ce621b43fe887510261e9426c820d0da529363178591078e1652525c5910b2e0e941c74a49875a102a523c2ff1569290e16182bd01e20c52520c28f153d12260328489147b1aec516ca2d182928be3548499134128ae23a818e8e8f06c43a345d38ba60bd4344491f88ae247c4fd4a2989c62a3a28ac6b90c562e021f9c3f307e2003c31783490a2928861ac833d06dd28462a58a1086972e641a54a1f81d21332508c2a7027a2fda503c0610a3b11fc204413d87e60fc4007813d0a3928063168238815702ac22749fd9402064a4fcc64102ca154c09249f7908a116442949f386b6296a092c4f1024926fe00989be8be32e8c583450d960e102c1d680db091d10f64d1883886130c2418585f10055087e14480130aca050c286860d087a22fc10f833f001d07a634381e90d1527be01584af16b527b633c8511075a1dfa4eec67d09062b124ecc5931166186419983d7071d272623686f6938f101c34e83cd0d3d271601483148a4f101420483af0a6910e600c80d915d50c862a28320876f250c2e883b70a4d0e5e21c83970cd526fe1ee856b06e921862b388430c7206623f9c8e5137d1e262b386fc8c230174080809488470a2c3c442dd884621820ccc013108628b4147862b05ba009c01286250c2229243f981989377036c24846c984321b224dbc01506ed26a63d7868c820718940138a710996134c06a8102922f245c32349a587e20d0c20686dd0a2d268e0d0882a932f12d4347490d8f12243414683fc9327006424749899472262400747cb975200aa211c4230f95263e21187b8930713cc4c1490d8a9e24324c1c323135525ee16182bd01e22a8a263c2f1057a027604e8814849729dc263824a92d30f844f7494d93b6007a49fc83708b220a2157c2af12d5243631c86490d8220b23eec7dd1029215e0ef8b5f057d211e45883148cb7196c32e88508da7215c5ca86d28b53102c1bb862f07e6180c2d4832c88ab147c42a886108aa211a25cc345081d12de07b8398866b18c43198334873312dc0d084b88023068400842d5826a05740ca422d80160202097c765162204a409787a109b627244548399045a0b543af86e707d6078a1e0c3c1079a134a47bc3f107e6003a472c56115d1182e54f818e895729444ab89e88343068430584ab11ca0d1c0c748ed8d721a6a473c63d13890f4e1e989f891cb20d40d08898919f18fc181869e84f31f5413c87ba8be718f42f9869a918f179c213487b816a226a42cc4e90a8e14c240dc0a702120aa23fcc1a90b251fce08881768fdf029c15447eb89ea1e2a3e6c1c7036917ae10c80770bd5182e0d0860b13b2063a22fc45f136d109e31f8426872b15641ca460b910606860d08bc3154907ae30581eb0b211ea65d586468be305942f8405580aa13b400743c3878611423d1c53f138d1c1e0b180130325059e31f830902ce088c13146ef8026189236ac6dd173914562b285148d33152c274860687870f0c195889a8c470d6419a460f80fa008a2f7c4eb0c0d17ae13f825c8b87081c09f8198827713bc09d85128b63081c0cc81d50c2d143614486c8898b02cc44d44b58a1a05220d3c1a710350e2627983890055124e2748343117222d431a446b90ee21a42cd887c888f058c54d4441825a1fe220ec82d07fb108c3dd43d986b20dba1dccc0108090e560b1848c8703086c0c682d9038e0b0a1b4c6370d6a2a0a1a3c5df11bd0b7616e8b088623047c08d894c85bb041406880d50811015602a840a818711041958446816f17ac2cb4065831e18e402280650d6a12d2032c045031e18e435a81ad018501160c78065008a13cc27a84f1016e02d407c8202816f0cec18882dd031e153c02284f109ea13cc3188065097228c400783c9077e0f3405b88c7091a0c6c1b4816504122a8436e861686230cec0c7804509e213d4318806506f602dc188433b956e063a188ca31044f0c5418d4203804a003c114831a830725c401541698ca6268c343404580ca12540c786390a9e0b741988045044e25c401584ad016a03e407082c5062e05a416381130b8e1fbc4438173085a1eb43d08a91067619b42cc8aa8808b063c31c80650a9e0cc416e88c30b86060c2eb83ed00fa30340578203008a0d64007420381920c440154183831e230c2e182dd00ca080c01284ad016a0114007818306561ba41b48a2b036a26f20c1c18f00ca080c01280b501f2) (ReplayFast.packedGroup 6 0xf4077800a86c313041b084048917081c47c44899286174429044878466096a242c5590021120e2a6801081c709ac10680e285d313c4174448181ea01ea23cca3f082d11de1928404828f04440a3446f8ab623d220ac6c9082a1834276841688bf15ac4ea444d8d6601a60d085ad0bb22a6424189e1090201a44ee4439842e2034371442d8a3e1a7a01ac4f309ea00d2214c8f70c691086341842c882701bc43043f78c8a02221fac00d130506762ed819c83e3197c2e941eb83e207aa101c0b104050f8655b86f487b3230c63d43b787de17c21c4c3f5071102ee1108a46815b223c0f3400f815a003a058c0b1001d014e029800e8087010c007403b8076003a01bc037001d00b6016800e8017002c05d4009801202ea03dc00900f502060048080875324fc415437b87e6222a1b5c05d08fe25821b1c8b70f310cfe424802a8617052c18589ee84db1eec3ea826d10010c4e602884085d319043d3875b001d0b7e0d088b10e8e31a2147c33f07b10a1602f831284c3115c5174251841a136413385411331055e2a081590e261cc43b787ad02fe038c0ab83b708dd092e20989328367121c16f88bd13c619e20d3c20d025a2b620c5c939045d045607c80c8820f0fbc5d18405081230041a285348167017c49a40458ad21b043288045051e0a2c128408780c623ba033c18b1001018e022806700c6178c2f081b280c7019c2ab86390c922a7c3018063030e14bc1ba40638aae011403386390c92018c3018a210c0a2fbc52084230a6e021c1f7863506c6003c5f983650229021e2ab804500ce18e4324804103422a7c3018a2117de0a1452082dd0b8e1a9421183ef0392125407c80f3010e114c0598577040502ce04e810713d1021e1f783b880c7019c022842314820fbc46d868f08d21b94031844e80cf011454f828504ca108c2ab863914820fbc0338261005606cc299853102a2057c0c28359001e02cc0438469095a1132043c00f03421924352804105ba0ba41b086170b3221342dd8a171126092c0d38087131d092e04e87a50e66092a174c00f07de2d0c205426186b612340c381ff87aa0dd20d9c423148200ac1b581b280cf01142ab86390c921a9454f828504ca108c52083ef008206840148163072a2e24318837b06d60b74518820500ce098417481ff06ca27f21b5c3ef11b61a3c23486e517fd0ba620580470dca215c41788330fda166c3ee41b386f613d431880410342155c31c8649153e0a1452082dd0d4a108c1f781c901660d8c24a80f903660c6c402840508a612ac41c425191b61a3c2348a36808b0114147860a808b063c02286a50e7d011602082e9031e068402281c9156e20bc41b82510f4a20cc26d859b06d620a41f086f7085223721b5c7bd0f721f043da820f08410d8e1fb800b004e1312174c423031d07260e481a10082221a0e4c04103910b8e54989290be61eca0e4ca55039221e2170c1f902e907263308854815302a4162418b88ee1fb2082c837147620a4416817308bd036642783e3108101062b38040817321bc082875e80d307240e789d880831aec324806912461aec06c867d01a627345df82e10b5a062c31584090c7602e431c886f0c6e0274331804112d21bdc3d78839053e0b8a173c62b081106ce39c837a81b31aec06c8648820b2064410866510a10366034892301b217044f1818b0dba16fc3168105036610e42bf8177001a00541a68352836701a42e089e308f2062c2d6896f1246033c36e8599147a06ca082c0690b82278c23c818b0b5a248c2df86bb020a01a42e089e308f2062c2d6896f0c7218b449180cf0dba166435d83d5145a06cc21c857f001a00541af8372836725a431b8a790c7618e431681b3057e0b0c178819b05ce0ba43fe42e78cb618e4437863b0c6e0b8c3d787ad0ece1bdc37884b305ce0d8c10689510fa10d8e3fb81270af10b9e31c87f5041a1eda171c63714f218e44a3868c836721bc33180b90dee1ebc04e883110720d8c3464177851608ea082c96912de18dc53c86390c7618b406c80d5019e1b744b6836b00160034328843916ae28b41488095010203d457c809d0cc607b43d7868d11de06ca034c18b0d7619e433d82c701b617dc4e086370c7218ec171880b075a007c45d81c903a6073c05c809d0c3a185451185c705ce25d423e840314f21b840bb86510b2a09945ab836b0cc617d43468193004a1ebc14881050e521ccc04a864b00d222b2173c3ad00820f7424542e38d7619e433d82e3003a120424283a905ce242c45742e78d76036c457848905cd0b8e4e086bb0cf219ec06d82c7003e0b8c45d81cf0c3a0f742ee41ed81722724418417783da05dc2fa800d135d177635d86150b8e18ec05c8637013a18ac2ee848b14f21944205826516ae011c53e868d0f5e1ca411887ec8c971fa440487870fa1177635d89751519092e125880083171aec2ad85b90bba19cc314864b0cf219ec06d81cf003e0eb41d489d3031622ba339c5b90ab61aec4f645f78d7629b22eec6bb0ab629b42dc86bb0ab618744b9877e83db07ec0f68614893b171c4a4405b80b612722edc21d17e1147e257851e879b0f341cc457f851a2f522bdc4eb0b562afa28fc4b1005504764c288b1023a22d2226c405139e1132273c3c901ee00aa114c4eb0e961e6453f82290686003a074c0eb01d2)) (q (ReplayFast.packedGroup 6 0x18ac24a84af08661b8422984050751048e0918870837b1e14438419f88620fac08480788253068401687a10cb20b34333812910a6212c35682eb0cdd04a6016866718e204a20bec5930b1e066c314899d054904a63d082cd053623f4416412387ca1e12016cbc30059042e0e08beb021500b60168838820b0cc408a40d989ae1d7a027c19b022e26cc152402d809e00b439382cd041e1b04082882f0ab6194413288f30462048c02380d8820b00b40278ab710621b043938659059a083c26c875f020a1f54569879a820b1b04115806f1406019c11883e5008e236c41540d98ab611bc314862b0a3a23a2016c82d009e1cec3d08659059a199c10786a9142a2c0c3378599073a114c01684fd01b2048c0e089d30af61bac387800302f204c41758109037a300206cc7a10cb20b34354866f08a60a6c47e804f0e4e083c11a80470e4220aa016c82f0f421aa4166829b11fa20ac3d086a916062b7432c82cd0cde114c0278727041e0fbc0be87a10d522c0c2cc8659059a19bc2298257009e0fbc1cd856f073a285414d88fd0e76083c09484ff0dd61b4438e870b03c2027c225849501b2200431d875b005a029c01082f7033e0bf206cc2f30d7a0bf401981b701430084053404f809e1a0c3d0866704560a6c19d8104809f1e8432c82cd0cce02844b483a9105620a4338804f01b213a441740a19056028441483e3141a135c06cc2cd0f422ae43528459105e1e8416686590ce21664393855b0a26048c4ad89ca81431e8432c82cd0cce1774420884f06260364338804f8b3616942d3873b0e4e1964166820f141a084426e84ff0142078402787188bbb196410784d912d21d7a165c4f1059516a602382350246217428c84eb1009042e27f810a8b43117448b4571922a19aa29cc33d1656102a1ecc8c307b2279422744c78a8e004224dc6e907321122055c8c301b6035c055838d0fb1125e23480b5095a25da0e2c00d09f207121bec5a106f9119e46189c3089e27d412043f18d0e128441543db86a615f21e3c2210b520ddc37283d510ae02ec43143c1916e18d2146c28d12a90ede146818f076e017c4a78896875f0fc4204840500ba16d429c4353808205ca0a2c05f02890d360ac8267025a094456d41f987b607e2126c1e50811040e31d88c1044228e447b81b1038a293408141f988f61a020f6c21b131206c44598746838b16442ca83c7071d040e1ae80e081db0af44bd8a4303f214ca070c8a50579024e2b386c107ba0d4c049801d075e22ba049c353038a040c2b386c10ca20f74070829f0996024c07f810114e21e24015832301da24f41a640e186a607142b386c10ca2040c143824d07ba010435b8ab71242063c314862d1376124400c8101115e134c07085ab09362fb41e085f481c300644578b95069a2134070800d14ba00a451284551255038624a8969097600940708bed1072171c0f643538ed21b041ee85670ca2040c1a9809309a60f2424a84d5038a0a1c12680410d6e2adc490818f14ae0cbc3168b57172a25a425d800d004a03e40798a7f17da171c2fa81ed08ce16bc57c41ed813a07b44d441c58206159c360865107ba248431581c5081602441a941c58d82248431586290ace2adc081865107ba1adc19e8345092e1e24048809311b62f8426981c5093700a401284ba838b2fb41e0838f0ae217d42fe81c50b29125e36d802907962fb2081c3dd0d82159c00a8ab70205119e1ee86c101da24ac30e43e18c720f843ce443d86122fa21f0cbf7069223dc08888be84d3201c42587f10f820f94134820d11990bae4158457106d0b7e31d82210f1a0fbc31d88c10eb632144e180bb089e23ec015880305d50b2e2eb859084830904458844b089e0f140154241816a234211fc6e510ad08f621287ba828b07740a282cb081608ec1a185da83bb08f42ee82408303125c24d843c82ef014400086b080cb019431c8b0a8293052434888008293090c0bb81490f5d05de02081a11072063c41b865303ba1a945d6818109520f820a4c18f02921a3c416888d07f905263b382431062068441c818f066e0524229840308d211cc416883702e6126c3298349067a20bc2ed81dd0f5a1e8433782c702ee08fc3ea812308cd0526418818f07de2c1c263873304860fbc0d088390f7601ac1a2833d003e10242ed841705be04e440a85e312fa2df411c8afb04da05440e781490321131e1f7871a85bf086c12183ef03420d1457f84c7015e0b7c15f44c78436090c57f801f113e1eac0d287bb0faa09b4263806b11ad07761f7850f14a21a2c3e782f103ba0e1c2d78471089e095c4e145e384ca0a344be87ba8bbb18c44d285da867f147c19f45d383960b022e8c45d0dcd16b60218980884f1a6c213851e86ff13c411088c115c623dc57681b106fe22940158c0b0e8915d622b83e5123e15d45b540b3851202ca16ac01305aa0f7440f83770646014c03a80988aff09fc44b4579841a04b40ab875f07be09422a6c1e501310df62d1895915aa0df44bf45379732259a29ac45d142514be2a0820d025a08bc39587250ee622744c8868511910b8e35a863905c60efc16b45218d72275c28f869a898b25b426544c180ca0fbc44d436782ca2ea4056855113d62f4c07a802b17de07bc0b0839506ce185a259c57d102912ae28f86a0807b00f40778008807b) (q (ReplayFast.packedGroup 6 0x5d449581df02fa0dbc19e89c3034a2ddc1e7417d87aa0d5c1e589c30c2e07541e741318c72063c472817715ba072431b8839026205ee3cf89010a1e05e60c0882c826318b4315866b0cda114c163899b026210220bbc5670082072431c818f11ca04a431b88390c7618b43158873185621ac63186870f5a05dc3fd82510fca066416e4177876e0b720a5c9cf093504de31c818f0c5a18ac314860f00fa1e5460680af0482035c17341318dca0902054c62d0c5216542cb8a1b00c202a45d741298c762002091c6370c7618b43148a4314c627c208ac06f0125043e234818e82171f8c4348871063a21da084caed0746071206ac0d509a503f630c81fd0411036612f848104b5034631f85d902960c2c25540c997860d4a062cc4904b503062cb83c5149502e6322829d1841029e56e89fa81432fbc5f140998d82063c23488db07ba0a7c06886808113017c59a804900260a2407f85db043208b404c405589de0152042c55112d607bc48c4083843205945f4827d17ce08cc01a823a80f3009401380e11485014631e804f8d7214844eb85e5067d0126024804d968a04d447b404980be2d1409f8be08067152c39f83e10bf22ab2018c4170811008600f8b990f25001e1c688b6800302e441c80b9005a1e8432c8779004205e4003817b0001008601987a10cb20b3401680b90ef219bc393822b103a2a040018049009d001e3d08659059a00b405c87790cde2c0c2cc80310e761c9c107829b02f2000423180c108ba01e44158109105220b4242800700a220ba000c7a1005a02e43bc8b030cb20b34337839d0062070439d820f0da2042c385875f01060bdc02680210002206a041c7a10cb20b3433780310e760bf43eb810908620082019c02d1069008601887a11606070432c82cd0cde0e74375871d0dce1c34368870b0e76083c09888a903c200cc053802101be0362028c5a911b5001e0e0873b0f42196445484ff03c21d7c38e83e907ce001a027c49f0cb2083c01887a1059a19bc581839d02161d7c0e084bd0e4e08c41fd804d03c5012601887a10d4e2c0c0e08659059a19bc1ce873b0e4e083c02b83f704ea1f5c118849f002e02141fd8048809b00c43d08b0303821964166866f073a03242e84031817200b43bc8030809310c40f140318e4e083c166823513961cec3d08659160619bc1ce80c5009213f4018804f0da2005c3858701009a09dc3af8573054a0aa406f802f0142029a026c7a10cb20b343378b03073a1c9c1078235009213f4062804f002e00c405c802d0e7621fc026880f0ebe0bcc028404d841e00b401887a10cb20b343378b03073a1c9c11a804909fa03140278017037a166404187c9009a2ab442240838106090c05c802d10fe1e8432c82cd0cde2c0c1ce8727041e08d4062804f0d961cdc02484fd002e00c44e5827b010b1e84581802d0e761964107875f011201462b982fc809f1c9c10782cd046a1e8432c866f07fe1c9c10782cd046a196439d87a1160606e4154809f006201242cc804713960994115805104d609dc3af8a8109ae2004414855f009e144c28881370686079c3ec80750f75014601688450f422c0c2cc8049005a168c43b804b89d626b2018c727041e0b3411a87a10cb219bc06284531606011c4e5802d0e760fec018804b03720d5415480df0862029c38486ff00a209dc3ae8852809700c41fd83df018a114c1ce80470da21c04028827708122112024c727041e0b3411a87a10cb219bc06289cb00920fec018804b010a0142025c7a10cb20b343378b03073a02e439d820f0df61c0438286d1073606e41aa886d05520bdc21880a680931c9c10782cd046a1e8432c866f018a2c0c1ce89cb005a1d7c0258277009221a44bc87d280971964107875f0f422c0c56e856f0e4e0b3411a866f018a0e744e580b9005a1cec115804b10d221b400b8a2703720d5454089f90552219401784e509c61b3c003870b0e021c7407e80a195720142025c7a10cb20b3433780c516060e7439d820f0736084436886eb0e161c0438e817703c21164025404f8c5e18ac31988f7026e013c60e404b8f4219640bd82cd0cde2c0c39d820f07f6012c3af80a701be028207ec2f505ee043c3f740a185fa1f5c050810e81931e8432c82cd0cde1174581839d0e76083c0cf80c881b306dc17e40c982161d7a05cc1a106621964107817d0ebe02e441884e109b220cc2d5882e81731964107817d01921d7c26b81290e4e02e4257851f01b204a435c891881b318f457981150a8e1f5402b882e817304a414d820f02fa1e8416686590b3219c405c863d11d9032614d820f005a04a43d082cd0cb2166433880b90d7206844fb80d901fa18f406484b10d3503f6438812310ee1d7c2d584d910d1032609486b9019212bc49440c98c7a04a435c802d00562bcc3f180fd055e060c064853111ee0d8435040fd805a1c9c2a3886915961e6a05cc4530d7206842ec85df0bca179c2fd851f0056134407e893d017105f619d83130bbe05f4107878510610cee0d0833187ca20aa091c12310a50c4e0be81290d721964107829b0626068441583e50f0a1d7c41884db0c7a2464417869b138e03e4493879c82fb04a4166820f02fa20ca189c63f084d05f635c85d90cb21cec0be837903421d54333882b07ca1d7c26b859103360a94178869d0d42) (ReplayFast.packedGroup 6 0x2bc38a800700dd069619e89da80ab0d244d6862f00a9068e3178408825323dc20440b38496092202dc013051204a402d80b2833f0d6c0ff419580260a0c0cf801f16aa0cf40ca815d00ea15320cac195039a065a0cfc34507a20dda0ccc2830eed063e2b582d4831715442ef808517d9061e4ae84aa82af1364096820d04ce08bc3b0852f0e4e169c0ab417d8ad2011c1a8417b9792052a0bbc561029501ce1818073034603dc079882282eb0cd445b416f805200941cc409581fe2dec04a40d9844603620a5c34906e60ddc1de832f065a258a048c3490fe6222c2b0832d081e0fcc0484149803a264a0a2c2190afd04ee1448bf8826f017c0a2874311ed04c60148635167a0c3a094c05f05122e84583404d8c660132090c05f0512050c0ee40918122005206ec55f04fa1052065c62f177a23da063c55d15cd02e602e80dc813313b42778052810f10943e14045818e078a008c3ef0342009405a8497013200440068131008a086c18d80f9055625dc49684510786114c239847105b20ccc0b988870702091431a805f038e011c500826505ba02e441a40458262004400680b507de011423986e912ee0f641c180cb1176170433f4045826200440068099092e02d401283ef034204a409b849501f2204418d8631008a1eb43d08121110e05cc22980bd106d01160d08839008a221c0b988330a1e1084043816f0a9e243a09bc0b5026204a424b8099002200341f7897708a20f0c2298333118220dc0d08173110e02f43cf890102f2068441c80450a1e018c2a789aa825304a4098c01107de20fc1c684f70dd22e8c0d4822503ae26f2094c011001a02d4012812904420c0418d41298342221c24b81730132004400680b5004a0fbc444883502520c6c07c82ab12ee0f0c2298c3901732b7405e85710f4a14f436b80b9120a0b243ea41298342125c04c801107de05e441a8c39110e05cc0948ab1110e05cc210850f0b8e18b4318835914b504a63d687a1017a114c598412187b2101205ecadd0cd502ae04b8095030e0a4a008c0bd016a02ac49681a912ee068445b81df00f21b740088301024206841658642802302d4055897708e6125c45b892d0342048436180bd035201e40e786dd07de114431a84f10b0e004430a4121816a02ac4bb8473125a068445b81df017a06a403c82c7092e05cc07a82f108a60fbc02288390e961f640f282dd0ca6043e337879f1202035e0bc868a815702f445b83ef01f203dc15880ab0dd102f61f788b7004e21ec07c82b1016a0ee2054c87d115221a204cc0b5004e0fbc04c80a9017a22dc08781df058a18a45d1892d0dd203dc055839104060e94089885c815702d415f81df070e0c5c055801e817b02f42d588a704ae06a45d140bd868613b40068099015202d4012831b043602f4065892c817b181c24180bc8197003401283ef174606d4374840d137a0e0c45d8b5e813302d401283ef008a22e404c8ba3125a1ba407c80cb081a043c1c1838d003e06d406b89bc821f22e41b1820281970fbc1a183631801026602280b507de02641a188b706c60aac0ef409987de011445c80b50132077c318821b0c0e158c05ec2590a2e075c2e9409987de03e42ad809881530fbc054840b016a03e449680f507de12d415583430b5622dc09d87d8815302d407c8977125a0fbc20184c70133009c30385ef09da21ea037c3ef0481011e0208837008e20b405e804500820bac31c88310132011c31b8173172a04a441c863b0c5601bc3f6820d11ca104c41787d5025a099c2a0834d04a2055c0dd818a80df02640208047008a18b4315806e8133011c20e406f913e017c2864047808e20a420f81150f75011e4728047012601ae2b4828b0a01011e08a8639106211b431d8067008e2e6422980410c6e01145ca8129107218b403787ed0f7612841f2820d119a1bdc178809d0eae267c0ef4047822a18e431d8637025201140208b950c561024023806f07ca1b9441887ed105e019c3dd820d09b201ac3138129041a18dc41c862d12121cd4118824700e20b1c17882bf102901be4158045813201bc022863706a5026602286390c6e02640878352813301040228637013204dc0b94099808a18dc1a98639031e236c3478997180204c4065893c808b18e40c786370c7618b431586290152043c46d868f0132300440280b50292149c0eb81d503960af40228ae5006e302409040458d1e011417083cf18dd052631c818f01521a3c08780991802236c1b68131026f01140494131819618ac572834b027600da04cc0a900df18e4098806f013104c608a8639031e1a3c087862b0c3e1b6c00a8788815318e4054812382f20522054c6390c76063c054856d03321072054c639031e04c45d181230c6e11cc2be8815035228ac22988390c7618b43158629143601f40548703114e171c5d7897b087e110c0ba8c0b058e0ca447083cf05e21f640f2894905b904c63158639031e102409186370c5a01042be8815026e2ebc05a8c5510ad048e31c8131031e23940bb81c90c6e20e4091845302f5048e31c818f020e007431584050812300419e8805006e2bfc0d28139024504c631c818f11ca05dc2b38107039218dc41c863b0c5604c40cc83db102a05f40bd8453029610120bdcadd02f619aa0bec5670c72063c31b863b0c5a18a401483d508aa)))) (q (q (ReplayFast.packedGroup 6 0x1c05d807f03621d1c00681c500820d72006c07f0e8e22f42cc82c7036213e4006800705e2018406f88d90bda03044a940df906e05e441c817312c9018603f8007036213e4006802d0d6e11540308a4a81af06c436e810880ff0104023807f14720ad427b80d70b2e01842ca40d780fe23dc0038385064a06f44f3407f91ee02ec0038047116e0f0403f858d05860104087835d071e0f144a9407f822a1ad408a8307060a00ac06b804711ee0f0445b80bb005a1a6c1df80df058606a42c181270fb201fc4af80fc824f011c0f2864c81bf045408e830701ae22dc47b80bb005a0ab42c985bb0dba1d8c06f807f0fb1047635781b2822b035c02388f7078222dc0168455021e16dc4f18115005603d430087630b6a16cc1568592822b07d445888bd0b25043e016804711ee0f0427884d70176001c1788837020e043c41588390cba09a40018696821f22dc47b802d03ca037c3ec814901ea049c4234107822a073a06bc04711ee0f0426b88b70176001c178802d0b8e162405e82c3060e03d430082c7107207940208837039e20ac32e817304d2115c4a440bb808e086c51c802d017618bc47b874715fe0b6c0f680bd004e286c57683a1073e24341af8b728177011c10d8a39005a1d2c22289b108f21f6407a80bb017a035c0d482ad15d5035e122859316822bfa05ec8ab154502ee2c6824515fe0e8c1d0840c800f00b40d08011062a001c0fa824515fe0e1c3c14007808e0fbc3a5801103420bc40168455062a2a8c0038977089e0e3406f81cf00220e62003c1a11072011c1f7874b000e20dc329845308d22e8c0b9871f023a0b1c087402d808e088410e802d07de02f451c82e9017502f60e38bc9005a088410e804707de18d405e84e902ed02f605e802d038e0874143817b0442011c1f783110c6902f60168041106e06840e3821d05020a1c083801902f62d2446d81730392088402383ef0c6a068c22980bd0f3e240441c82f101ad05ee0e38281050e087401683ef020e006429c8bc90442011c31a801109f6270c2aa81df05fe093c01587d911f6100c5aa412781b60bba081c5bb03c101ce08b806f13fd00b6039802c81bf23dc126402d838205ec0de80df005a2b743338839175a20ac08187ad0f4208a2081c1790cce20e45d6804704e620ac41c865d0d0e000c093402d843a00b41a286910cce087402389550ace0a1c5e483c70c9100b610e86910cce087c081862f008e08840de856712aa1bb458f8bc9005a0c0417f8baf00560f541ba861717161fe4104421f8cce06f441c8bad105619742cc8a1b04521e7c480821d008e088451c866710722eb40bc87cf0d1610a400782f10b060b120bdc0df043a156c0bd87f281bf088c4158839037a087c3338bad04521e7c121829b02f220b432e845707ca037a114c9fb1059088e019821c843f08742cc837f15b908763df81bd1829071e023895480e70c0c0e38072809716ac02541ff8fbe0c5c07981fd819a00220dcc0f30371078e13f8136831723dc59881e283030f7435c818a806323dc598803081c30884070806f80de0b120afc20d05f1051e02f84b8828723dc48d8030827b13642448438813315940a180990d92087a067c51f155d02ae03782bc811f0c0c31f82210bca0f3425b80f3030100ee27286cc8073177c274854b0c7a00cc54d8531088e2ed40af835901ea03ac01c86330076033c04785cb0155033e27480ce807318f42a584e90a620d6401c85db019f087c42f8a10807318f42238bb501d603d42a584e90a622a6c019808f0c7a172c1ac815f09d218d401c80aa811f305435b82a68067152c274896303fa18ac1f983490d32152c45f813d028e1e742e3877b09d224dc2dc893d00661cb420786330b32114c5cc86dd019e12fc04783bb0586209c4d0882483fb18ac1f983490d32152c45f813d028e1e742748937069224f42fd805d136d07be12a823283d303dc50f41e391ee1014204834513a100c647b80308327004c0c9870702be00ac0f28094800f06cc2398007116e119a0abc45b02ad001e23980070cea095a0c0c811163a098a0abc6570eae1e941cb409981322fea0a0c55d06920f740a78377028200520a7c55d06920f745cc837b136d00b611f8409005a102a048c7cf0a1d00b61d6848f019e234a001c1bd008e25544168003050e0ff2001c1bd039a20a45e18831107220b40c0802d102a199c023895504ca194c0b985670456200410681570faa0a44048814f0f9e23dc11480030a8220ba048c1cd10522f0c41c865310621ebc3d6873313161e842cf882f012201542298599168d055e023884307f900b641c86530cce05cc1158047053615f40168bc70f5a294205dc22100220fbc023874b175e0b7c51c8a2b01762e8a001c1bd0cce05cc41888390006205432987d5039a20a411581e903de20bc0ab82d303c507be023855b045107a641c81bd0cce05cc0bc888083c7099c26c857883c306c43ef835d0389077627a84f300a61faa0ecc1af0b39026e07f80770135073e02386c10c99073654381bd808e06f20e5c37915d9071e35a891880e71ad403988ce81bf24043a9868b0d0e07a4219843501be0ed43a041c1808220da0dec6c1124102ee50d81a91386164c05d81d8837724f402a41b9804a0c1c18d41b7843a2c62037c0cd0079001e1f784730b66) (q (ReplayFast.packedGroup 6 0x148c43980a710b50066001863f04420c0c12e8745063623dc0218019036a0af4066893b05dd006618187450442068400c800b0372177c151400d8606088431f806104c6019c4ff85cd125e07cc50b800d00da05c42748b3f0a2e0c9c021406d80c20884181863f04c6019c4ff85cd03e6285c006825d03120a0c28c8349083501ae1df861680cf0884181863f00c2098c033811703e60acc18d406784420c0c16280cd00c224f4033863f009e0884181826300da01ac0fd816f054501b631f822106060b1413181a109de044402380f3158e144a035c63f02e2177c42c82a3079220440154067800618fc027822106060974141890480c30c0c11081a100c201bc15e406180c20c0c110863f034200f4032c1f7054614840b7403d863606d400c803c80c30c0c11081a100c606ac03040639816011a030c63f009e088418181a100e62d2c03082a3119e000c4828883011600cc2ff814a80c308840d0830300e62d2c07b802b00f6022c2ae8a70808f0af40fe82c48083000c2e3887d0c7e0dc412e82630d4a099447f40378c7e269a016c6b9030e013a013c0271056195c41b4027834220dc32988388047000c60b400f8006291443e4009800608f441a400782ca190405684e9090d000e0208837037a2f0c41c8353004605f43768007001206f4001881502f21a5c0078a7a804706f45e18353000e000c2594007808e0a3448680470082241c4aa8281106e2f0c0de81790006205432c83531072000c04e826d1196001a008c63103b9003e00087ac801306f441640078006205440082150f8a2b3c0384003800e002400181c0800f003c003806b0fd9003e0498007819200243f681230fda20ac0208837039a20a441680091062001c41981c9008e2f0c2b3883912aa172401387b102962b72006c1130f9900260078009000e2b740e04009956e00241a98037105600b40068023156e00441f7854f008e018427983f50186188a030c02d004600340088047000e153c00483ef0aee018401589c314621302030c029026218c427989c3044d00de00381c9121a010441b854f156e00b44008913107220cc41687ed093209841068574804f12645f28ab28047108c2ab80470c922adc0068007008e008c1f7801100c6124c2748af300ca0e2445b402394821a9400786a3005a20045208041106e001c0e4882b15ba08a401181510f3e24043d281790aae011c10683e50dee135c29985c70842002441c4023800e20dc4158add04521e94399802d00ce200405e820d0fd9003e019800d839a20a2004c0470a9e177c1a386b5035a0b5c1718bed06d2186c1e481850919001e0e68829000e00342e3800f07be0fbc41588f70fbe0c5c066809f006e00240d9811d0b6a1a9441c84bf15da19741f883790e7a1eb2004c007001e23dc1f78023006e20dc0bc800f07de20ac32b800711ee0c5c3ef80cd013e07fc1ef800d0b8e011c004869f107210843d687551436072c21d4009800e003c47b87df062e033450d8007001e23dc18b83ef15da1f7c0668009004e1b8406b800d008e103c11b807e806f001c00788f7062e0fbc3ef80cd0012039c06b81ff008213340118aff07560e7c5764023862e1f7c0668102801f0034023874b006e003c0588bae801f00dc0038047147213dc15d800f0b2a0c9401184610dbd008e01b804714720aec27b800f0b2a0c941c283790e96008c04f81bd080a20ac00685c708a6123c0d9811d0d4a20e453c865d086e1d64343400f808e28e450d80370576001c0074037808e00340038061006e160416081d70dba10141a0850a806f011c003800d00c228e405d806d08160d0401b801e80db011c3a58007001a0184011882b017628e410d820b09ee0c640168b2b037a03040bc80db0352162c00f8393068205d420288c508a617641a785c7107220041f288370cae10841a987af0f5a26840b487510dee1d540e1882f083210d426f806d017e228a06dc4f70582165447584768047008c45340c183660ebc33b89e303520b0205ec911049102ee0238007001a0694030407f8bfe193a030c8b7132a0f0201bc631116e0c94112400f80321184293400d801a003c45b8631000e03940d488f7006e163c4488385129900de020800f116e0184191800701ca23dc202800f116e0184191800d0c62011c00380e5004606a447b8b99006d01860068585001e22dc19e8334806f10144f383b10746163a007c00701ca00340d4818b000e003c15f80e511ee00340d480db003e0eb4205800d008e001c07281a913c6003c47b8a3908f2215a007c00d008e001c07288f7147206a40078037003e2924023800701ca10a451c80370345008e0d781a90022008c5d1802b078a23ec61f82bb0f19003600380e5008e00340308631107a22da030ca3913860b12006c00701ca011c0068061147200dc162406180c2001c07288f70c6222dc23b859680c30034003846100fe286c07289450b222bfc45d863109ee00dc42b400d80c2003403fc3b10746164a006c00700c211840064061800e0394094400d803e01f4003801f00b200b43188a190346041c2474007805a001c15c8047056e28e400688f7138600dc00780f1017a286c2c98061071e1b841d1840c80c311541e288de801b001c15c80470e960fbc15b8a3909f203c401680bd149603044a98454800f) (ReplayFast.packedGroup 6 0x1d2437587230e221b1c365878f113a24043cb86d90eaa1c9c0968987000a076c310897901c6250444a802f09460bec481408f8fda01ac1fc80e5011e03862a287d4811f146c01385a70b4a191c3c887a10a6a1b9c3a486eb0e461c443c7889d12021e5c36c87650faa001404780e081cb034c41b40e1804e169c32387910f4214d42d286eb0e46080437387490e221b2c2cd878f113a24043cb86d90eca04b4002817f0f02038c0a98669112a0fac251877c800b04b40ed820102fe056c00284df0672141a06fc5511415019e1ee809b0aa6004c0338377068a1db206dc3dd0aa2184a01dc02707c600ea063c027027902960138211101a1a9c3d0839b042e00043aa84a10a6a2b343638439014a1b1418f8b74815f02bc50d80c68047034c01140d98d72177c007855107ba021430d86130a3e07444b784ca80c70a0c031402781a6009a01dca2900761d7a069c0d300d5035e08680ba815b02b405580ba81a7010c0698aae818f031c0568bae81ab035420240d388fa034c35f83dd09aa0404491867881a711f435f83dd0d021354069894a81ab02fc4f280ba81a318ac47b804d02ba0362067c143003d033632e8499120503262b58190818f02bc063874d016d031e04f84f70b1d02f627a89b48143029c04d888a812b03a4266408b8c561ae428a88c7189210b2041c6410141020604180810809020e05e8525017d02064f289cf141e02ea03ac6b90955004627a84f3043209fc03a8bd3002100d601a836b037500d60a0814f0b7a031a008c4e90021001e2a8821900de190412f825b1752022c07a84e909e600d4015819d04760bfc1b380070b7e0e9a037c64109ea05ac243400784fa27e400383670e2e007c2e282e501050176021806b155e109401983dd0f7626fc00980c506ee0d140338b99003e0404308805d0332133407b84e7010208140a6806e80cf26fc1ad801307ba2884103819303aa04cc30b81e5012a2fba001caaf00062a0403387ed04ee1eec132856b002626fc1ee862507960d5c52b85b100d606545cc83b28117093c04540c58112016a061c42f0975002e217800a818310bc1c740bf889e20aa05ec449105502ee225882a816f270c41540b588e220aa059c475105502be057882a815b02d441540ab895a20aa054c4a91055029e234882a813f0e34415409b87de20aa04cc667004e19ba049c655025d023e135815e8037006c0fc408b84a607ba043c63f018901fe13f818e80df1564383401d803a0e0201cc06f007101f62a8819e80f7156421e40738a960a3a038c5e113e501be2ac830880db0a2404c4019810e0062016cc39005901ae44c804280d318fc5ee406784ca000c5408aaf0fda09dc3dd80638026026c0b2801300c50196007800c80c715640b087ca80ab197c345400380062222028c0031409011e0018296806f000c14a402d800621f200cc00310d1003e0018835155e000c00c85d9034220ac00786b9089a009c01b802d095624644188835102a20bc400821509b214fc1f2875f0e621dbc1ee845f04de1f540ac80b2806f00dc02380511061011e01b86b9001e17642038831034213c447380f90a3e249c0fa85e9016e0cac5254037800600dc41a40418a7e20ba01bc03711b2205400c800f0d720bc401b8069034220ac1f283dd004e146c4008215105e13643af8731001200fc13788c90fa900fe2b586ee807b000c1388834806f1ae425783d70996176400786b9095e140c34d862900fa2bdc1eb8b9901aa17640d084910746297a00cc0190d72176435540198006241400188830b560152007c6b901a100360068303044218fc0d0800f004a0064131816703e605b415e82c50b5a033400540198c7e003c0d0802906060194070400f8032003c01b88cf01ee147c1e6400f800608841818067057e0b1c00c81a1007a18fc031811f0c6a01040cd8073001a009c352800f10fa21a423587e3008e19b42e387a505461d9c28f84b70a76042c2088440801f08840d08303003200f40398b4b00ce0afc35282c70c7e018c08f863503360034035827f007e0a8c2e3800e80d7000c11081a10606006401e8073169618fc031811f0c6a0104089829900ee1ffc2f280cf0545019e11081a10606006401e807300c6047c08980ef0ffe1794151851f00c32abc021404180c201044974061860618fc46a8283007e233c35282a30b8e08840d08063033600341638047001f003c04384250eea1f1a023c00310fa21dc3ba886880830c0c31f88d5050600fc1518221034201cc031811f022603bc2f287fe807b0c6c01e80aa803300641108303001a18fc12e827d04c6057402381850312013c0208811011e01ac1cc4047909a285c2e74041800618fc0278c7104420c0c12e828304c60594132800d034220ac15185e500822b7411487a50dae010c32387a314650106435804110e5010e001883480330884181863f04c6068400c8043022e011c16280f3054617e446740438c7e003400c804f109a0884181825d142e0af42ea85ba803318fc110830304c6006431a811b02e214a4279852d04060a8c01583bf1256185a00cc0030c7e0884181825d04ca098c0a8800d034220ac00c817110de045c4ff8047058a0b1c079804f0546233c2e386a5008621dc43488710fc602a42a087710f49010e43787a917561e443cb87a10ee6))) (q (ReplayFast.packedGroup 6 0x26e4557851f176d00360008007001a016c442400f84ca04da003c003000e003c016809d10720044137803d01ca154c03580010092017c0268b070c5a176c5f0840b08a604ec19182c7093a28d2008c015000f000c132800f000e0044557400f8006003c0358001007a03141374015910a0004001803d00b609ba007c00304ca2abc007801184f201ac000821900be051414281e30f1600fc0e9806702222f8400f862b013604041ee825b099a00444ef400f81ca003c20d800100fe2aba007c00101ba20c40208aaf10620004001826501ba034410c8049005a0064002800f011e15ac1ee802108a608e40288207058e032430b8a0902a2171c1c5400f8002034400280310042023c0ae82070191000e00180e4800b00045038aae800700040018551155e0f74002800f0bbe1ae40c08039010a036c30d807b0a3e01d40e8830d01d625bc2674005800a01aa008c029004a030a002c00100222abc1ee80030aa200cc51085db002e00bc01b802b008a005402380df068a26340024045800200ec0ea81d7167100ee0008b99028e007a01bc003155e004400b802f00662b7404e823d004700041ee85511442176c01680350c2e171c5f780ff007600dc2298022806f0004016809f099a04e424a8037167100ee00080ff005a2e640a384cd003e125407980b9006f0b1c4b28838806b000402f83dd0aa228842ed815517322f84104809f0c5625c2017c02f00ba00042eb84f107ba154451085af1436281c315812500e203045e5402f8002026c5038a1b00b9005e017800280232abc00180170836000400182190c8200b455783dd0aa2004413f808300de009407f85eb00ee0bc44ef8097099a014c229835900e60fb451a8add0b8e008e4718838802f000400382190c820f742a88017002a037c37e807d00462e64200840302aa1b5431a852b0c2d008e00082190c820f742a8809f09ea05ac0c180e903d213340828744800f00040b2827d000d005e000803304321544031805f04fe01bc3c5401380020d2402f883b081e23dc06586dd036d003600082890d720f742b589bf0026117c1bb83230b86147c29b84c48007000c0498aae8007000c417853f1061000e4188899047a005c001800f00c221bc4d18023102a20bc3ea880102b208541f2800d0e621dbc1258b4e8047000402f808b050a05140e98be0802f018411e80890001000e00180370045000e41c8831002e0274022802d000600d40008815100220a410a83e3114218243ea86f9106500d60008017013a00b400188151002085445087d5024208f200bc831008a000c00b803500022054419882900ae02442a187d500da10aa01ac0010006037400b8045005a20cc3ea85c90a86033401a882c802f0004022802d000613f42b786f90096205441487d500ae0f8c2a18065010223c416782d10f221e3c36b80171202055c095805503e2028c150803b0de5012e0258002808b226400180a1155d00de04a800381ca20e44178831005a136429f88f10f221e5c3c787650f421dcc4808045006e205c00180c7013220a201bc001005a14fc478878f120213643cb87730f221d943d08045102a00dc04d8003018e0b440328453160e08f204fc0310001026623282d10131023e000813f026a2e64067405585ee023a001c4a705ee0152000c0430006000201cc5df0d7206041ee8039010a12aa04ac035155d024e01a806a81231a9c478808100ca1e5c3c782d10ee624040f8837c800301ac03080350001023e2528054800300040214027804e0242040c0270ae1019e0698a1c80cb009c48b405781a624fa028c0d30d2500fe06983a6805b034c028402b81a62132006c0270ebd002606982ec800b034c2e24001905e2abc00280010fda20c426c853f001e039456e802b01a6009c00784d90a7e1fb44d1802d001a20041f2800907ba15ac106854900262cba016c02709b214fc40a83e5084a0f742b5820f0a921eec01f833707a500ae0698027001e2b744d188330faa0c843b5890900ae2054032880107ca069a000c0d301ca01ac02880671072009c29f86470f1e24043c884bd07f200b404d80a70fda00040498815106602b405780bb017e1254054809f0d1600ac45b81d8805b009c29f86470f1e24043cb877309b212243c8874f005a1fb2033c0051061011601385a70cda06fc2824037804e14fc478878f12021e5c3b987910d4e00dc16885a0806f009c3d086a70fc214fc26c8489042e10e45538ad6805b009c26c83e50ebe084c0524005955e03640698051155e036441c8045000a00b4557808100d6026c05380ad17de154c03383dd012a02a40158163040a0e544b5808f006e065c1b28ba6810301ac4cd855300ce0f74040809d012a125405580a912ca00ac2cc811915b90256053809b01ae1332040c55307ba2884053809b0c8205944fc81e7012a2fbc4988081034502560558094805b02f4069802c817b0014022806b01a6019c522408f93f2154c1ee8a210136029c0568bef0c8202f405b80d4808b20bc0028aaf097a1fb403583f901ca023c07080270c8e15c43c887650f420e6c33687d50a120112047c59915ba017627885d70b2215441ee80db0c2e07ac5bc4005800a00be2a9805c800b20bc41c87ed00d6023c07280e10a360fe43ea80270ae2117432387910eca116c3d0839b0dce) (q (ReplayFast.packedGroup 3 0x2fbc26484c3004602c45bd82f101f50036000805f0436051c58381a315fe0634315808d01d9002e000826f005a000c10d87a90f221e3c3d08901001a114c5cc847f08f631b416c81a9057a290c03c82c308aa1f6c00580c0801b000c04f84a1004d0026557800300d60004142814503a60b6c01d4007800601ac000805f01362c1c20580b3016a0cf400f818d027202dc00e4005955e0004001821b009201aa001c009083600040018009007a09e413280d1000e2abc00286b907ba006c0478021178a122a004c06b0002000c007806b00020034001826f0432001c132805f050a05143c581391646019c0048069010e) (ReplayFast.packedGroup 2 0x10c11e800500062abc44c8001009e18ac35c821b00be2c1c5f086d500b2055446c869512390016002801300d50016072806b000a00240038aaf001a002c41c400d8002017c0028009155e0f74001821b0aa200d4510800d173211ec36a818d00ba185c30e813915ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444153 : (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) p2444153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h96 h100 h107 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4064 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z2148,(R u120 Z2892 120)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4167,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1405,Z2369,(R Z3210 u122 122)⟩,⟨Z778,Z1572,Z2560,Z3417⟩,⟨Z977,Z1880,Z2730,Z3830⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4085,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1255 121),(R u44 (R u43 Z2229 43) 44),(R u57 Z2926 57)⟩,⟨Z590,Z1434,(R u43 Z2394 43),(R Z3261 u125 125)⟩,⟨Z840,(R u1 Z1659 1),(R Z2615 u59 59),Z3546⟩,⟨Z1032,(R u70 Z1938 70),Z2761,Z3874⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4117,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1321 u122 122),Z2306,(R u121 Z3040 121)⟩,⟨(R u6 Z642 6),(R Z1478 u125 125),Z2463,(R u120 Z3307 120)⟩,⟨Z884,Z1724,Z2651,Z3610⟩,⟨(R u6 Z1076 6),(R u71 Z1994 71),(R u120 Z2794 120),Z4024⟩⟩,⟨⟨⟨Z466,Z4145,Z466,Z466⟩,Z1373,Z2343,(R u57 Z3122 57)⟩,⟨(R u7 Z703 7),Z1517,(R u57 Z2499 57),Z3353⟩,⟨Z929,(R u100 Z1826 100),(R u100 Z2687 100),Z3767⟩,⟨(R u7 Z1124 7),(R u57 (R u43 Z2067 43) 57),(R u120 Z2838 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2166 u108 108) u122 122),(R u120 Z2897 120)⟩,⟨Z555,Z1415,Z2376,(R Z3233 u59 59)⟩,⟨(R u1 Z798 1),Z1578,(R Z2567 u58 58),Z3445⟩,⟨Z986,Z1889,Z2739,Z3839⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4091 u32 32) u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),(R u44 Z2236 44),(R u121 Z2936 121)⟩,⟨Z609,Z1453,Z2410,Z3267⟩,⟨Z854,(R u65 Z1676 65),Z2624,Z3566⟩,⟨Z1039,(R u70 Z1946 70),(R Z2776 u56 56),Z3880⟩⟩,⟨⟨⟨Z424,Z4122,Z424,Z424⟩,(R Z1346 u59 59),(R Z2323 u125 125),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u70 Z661 70),Z1486,Z2477,Z3319⟩,⟨(R Z894 u66 66),(R u100 Z1733 100),Z2675,Z3635⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),Z2817,Z4029⟩⟩,⟨⟨⟨Z474,Z4150,Z474,Z474⟩,Z1378,Z2356,Z3178⟩,⟨(R u71 Z717 71),(R Z1529 u96 96),(R u121 Z2516 121),Z3376⟩,⟨Z937,(R u100 Z1837 100),(R u120 Z2691 120),Z3780⟩,⟨(R u7 Z1130 7),(R u57 (R u43 Z2080 43) 57),Z2843,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4075,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u57 Z1225 57),(R u44 (R u43 Z2175 43) 44),(R u120 Z2905 120)⟩,⟨Z567,(R Z1422 u96 96),Z2380,Z3247⟩,⟨(R u65 Z821 65),(R Z1583 u96 96),(R Z2588 u122 122),Z3505⟩,⟨Z999,(R Z1901 u69 69),(R Z2748 u125 125),Z3859⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4096 u32 32) u96 96),(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1292 u58 58),Z2283,(R u121 Z2943 121)⟩,⟨Z618,Z1460,Z2418,(R u120 Z3292 120)⟩,⟨(R Z868 u2 2),(R u65 Z1684 65),Z2641,Z3574⟩,⟨Z1048,(R u70 Z1951 70),(R u120 Z2783 120),Z3885⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4135,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1357,(R Z2328 u125 125),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u70 Z670 70),Z1491,Z2485,Z3325⟩,⟨Z898,(R u43 Z1760 43),(R u120 (R u100 Z2679 100) 120),Z3719⟩,⟨(R u70 Z1099 70),(R u100 Z2038 100),Z2823,Z4033⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4155,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1385,Z2360,(R Z3183 u58 58)⟩,⟨(R u71 Z726 71),Z1534,(R u121 Z2525 121),Z3384⟩,⟨(R Z947 u67 67),(R (R u100 Z1847 100) u108 108),Z2702,Z3787⟩,⟨(R u71 Z1146 71),(R u121 Z2098 121),Z2849,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4081,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1246 121),(R (R u43 Z2196 43) u59 59),(R u120 Z2909 120)⟩,⟨(R Z577 u108 108),(R Z1427 u96 96),Z2385,Z3257⟩,⟨(R u65 Z832 65),Z1640,(R Z2593 u122 122),Z3517⟩,⟨Z1003,(R u6 Z1923 6),Z2753,Z3864⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4101 u32 32) u96 96),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1317 u122 122),Z2301,(R u121 Z3027 121)⟩,⟨(R Z627 u69 69),Z1468,(R Z2433 u107 107),(R u120 Z3298 120)⟩,⟨Z876,(R (R Z1715 u2 2) u36 36),Z2645,Z3589⟩,⟨(R u6 Z1067 6),(R u7 Z1977 7),(R u120 Z2790 120),Z4018⟩⟩,⟨⟨⟨Z457,Z4140,Z457,Z457⟩,Z1369,Z2335,(R u57 Z3112 57)⟩,⟨(R u70 Z677 70),Z1512,(R u57 Z2490 57),Z3335⟩,⟨Z907,(R u100 Z1775 100),(R u100 Z2683 100),Z3739⟩,⟨Z1105,(R u120 (R u100 Z2049 100) 120),(R u120 Z2834 120),Z4039⟩⟩,⟨⟨⟨Z512,Z4160,Z512,Z512⟩,Z1395,Z2365,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z732 71),Z1552,(R u121 Z2532 121),Z3390⟩,⟨Z951,Z1852,Z2722,Z3817⟩,⟨(R u71 Z1153 71),Z2117,(R u120 Z2887 120),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4066,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1193 120),Z2161,(R u120 Z2893 120)⟩,⟨Z527,Z1409,Z2371,Z3211⟩,⟨(R (R Z786 u72 72) u96 96),Z1573,(R Z2562 u58 58),Z3427⟩,⟨Z979,Z1883,Z2733,Z3833⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4087,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1257 121),(R u44 (R u43 Z2230 43) 44),(R u57 Z2927 57)⟩,⟨Z599,Z1439,Z2396,(R Z3263 u125 125)⟩,⟨Z845,(R u65 Z1670 65),(R Z2616 u59 59),Z3550⟩,⟨Z1034,(R u70 Z1940 70),Z2762,Z3875⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4118,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1322,Z2311,(R Z3050 u107 107)⟩,⟨(R u6 Z650 6),(R Z1479 u125 125),Z2464,(R Z3313 u96 96)⟩,⟨Z886,Z1727,Z2656,Z3611⟩,⟨(R u6 Z1077 6),(R u71 Z1997 71),Z2796,Z4025⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4146,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1374,Z2345,(R u57 Z3123 57)⟩,⟨(R u7 Z704 7),Z1525,(R u57 Z2502 57),Z3372⟩,⟨Z931,(R u100 Z1828 100),Z2688,Z3775⟩,⟨(R u7 Z1126 7),(R u57 Z2070 57),(R u120 Z2839 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1216,(R (R Z2167 u108 108) u122 122),(R u120 Z2900 120)⟩,⟨Z561,Z1416,Z2377,(R Z3234 u59 59)⟩,⟨(R u1 Z802 1),Z1579,Z2570,Z3446⟩,⟨Z988,Z1892,Z2742,Z3841⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4093 u32 32) u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1269,(R u44 Z2239 44),(R u121 Z2937 121)⟩,⟨Z610,Z1455,Z2411,Z3270⟩,⟨Z856,(R u65 Z1679 65),Z2632,Z3568⟩,⟨Z1041,(R u70 Z1947 70),(R u120 Z2780 120),Z3881⟩⟩,⟨⟨⟨Z431,Z4132,Z431,Z431⟩,(R Z1347 u59 59),(R Z2325 u125 125),(R Z3100 u122 122)⟩,⟨(R u70 Z664 70),Z1487,(R Z2482 u108 108),Z3320⟩,⟨(R Z895 u66 66),Z1736,(R u100 Z2676 100),Z3645⟩,⟨(R u70 Z1093 70),(R u71 Z2003 71),Z2819,Z4030⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4151,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1379,Z2357,(R Z3179 u58 58)⟩,⟨(R u71 Z720 71),(R Z1530 u96 96),(R u121 Z2519 121),Z3378⟩,⟨Z939,(R u100 Z1838 100),(R u120 (R u100 Z2692 100) 120),Z3783⟩,⟨(R u71 Z1139 71),(R u57 Z2081 57),Z2845,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4076,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1226 57),(R u44 (R u43 Z2179 43) 44),(R u120 Z2906 120)⟩,⟨Z570,(R Z1423 u96 96),Z2381,Z3254⟩,⟨(R u65 Z824 65),(R Z1584 u96 96),(R Z2589 u122 122),Z3509⟩,⟨Z1000,Z1905,(R Z2750 u125 125),Z3860⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z4097 u32 32) u96 96),(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1293 u58 58),Z2297,(R u121 Z2944 121)⟩,⟨Z619,Z1462,Z2422,Z3293⟩,⟨Z872,(R u65 Z1685 65),Z2642,Z3575⟩,⟨(R Z1051 u69 69),Z1952,Z2784,Z4015⟩⟩,⟨⟨⟨Z450,Z4137,Z450,Z450⟩,Z1360,Z2329,(R u57 Z3106 57)⟩,⟨(R u70 Z673 70),Z1499,(R Z2486 u108 108),Z3328⟩,⟨Z900,(R u43 Z1763 43),(R u120 Z2680 120),Z3733⟩,⟨(R u70 Z1100 70),(R u100 Z2042 100),Z2824,Z4034⟩⟩,⟨⟨⟨Z501,Z4156,Z501,Z501⟩,Z1389,Z2361,(R Z3184 u58 58)⟩,⟨(R u71 Z727 71),Z1547,(R u121 Z2528 121),Z3385⟩,⟨(R Z948 u67 67),(R (R u100 Z1849 100) u108 108),Z2707,Z3789⟩,⟨(R u71 Z1148 71),(R u121 Z2100 121),Z2850,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4082,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1249 121),(R u44 (R u43 Z2224 43) 44),(R u120 Z2910 120)⟩,⟨(R Z578 u108 108),Z1428,(R u43 Z2388 43),(R Z3258 u125 125)⟩,⟨(R u65 Z834 65),(R u1 Z1644 1),Z2594,Z3519⟩,⟨Z1004,(R u6 Z1924 6),Z2758,Z3866⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4114,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1318 u122 122),Z2302,(R u121 Z3029 121)⟩,⟨(R Z628 u69 69),Z1471,(R Z2434 u107 107),(R u120 Z3301 120)⟩,⟨Z878,(R u100 Z1720 100),Z2646,Z3591⟩,⟨(R u6 Z1071 6),(R u71 Z1988 71),(R u120 Z2791 120),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨Z459,Z4141,Z459,Z459⟩,Z1370,Z2337,(R u57 Z3116 57)⟩,⟨(R u70 Z679 70),Z1513,(R u57 Z2493 57),Z3339⟩,⟨(R Z924 u3 3),(R u100 Z1778 100),(R u120 Z2684 120),Z3746⟩,⟨(R u7 Z1118 7),(R u120 Z2051 120),(R u120 Z2835 120),Z4040⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4161,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1400 u32 32),Z2366,(R (R Z3206 u122 122) u125 125)⟩,⟨Z735,Z1553,Z2537,Z3412⟩,⟨Z953,Z1860,Z2725,Z3823⟩,⟨(R u71 Z1155 71),Z2124,(R u120 Z2888 120),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u120 Z1196 120),(R (R Z2164 u108 108) u122 122),(R u120 Z2894 120)⟩,⟨(R u44 Z543 44),Z1410,Z2372,Z3220⟩,⟨(R (R Z789 u72 72) u96 96),Z1575,(R Z2563 u58 58),Z3441⟩,⟨Z982,Z1884,Z2736,Z3835⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4088,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1258 121),(R u44 (R u43 Z2233 43) 44),(R u57 Z2928 57)⟩,⟨(R Z601 u5 5),Z1450,Z2398,Z3264⟩,⟨Z847,(R u65 Z1673 65),(R Z2618 u59 59),Z3563⟩,⟨Z1035,(R u70 Z1941 70),Z2770,Z3876⟩⟩,⟨⟨⟨Z417,Z4120,Z417,Z417⟩,(R Z1344 u59 59),Z2315,Z3052⟩,⟨(R u6 Z651 6),(R Z1480 u125 125),Z2469,Z3317⟩,⟨Z889,(R u100 Z1730 100),Z2662,Z3613⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),Z2804,Z4026⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4147,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1375,Z2348,(R u57 Z3124 57)⟩,⟨(R u7 Z706 7),Z1526,(R u57 Z2503 57),Z3373⟩,⟨Z933,(R u100 Z1829 100),(R u100 Z2689 100),Z3776⟩,⟨(R u7 Z1127 7),(R u57 (R u43 Z2076 43) 57),(R u120 Z2840 120),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1220 57),(R Z2168 u122 122),(R u120 Z2902 120)⟩,⟨Z564,Z1417,Z2378,(R Z3237 u59 59)⟩,⟨(R u1 Z804 1),(R Z1581 u96 96),Z2579,Z3491⟩,⟨Z992,Z1895,Z2745,Z3854⟩⟩,⟨⟨⟨Z368,(R (R Z4094 u32 32) u96 96),Z368,Z368⟩,Z1274,(R u44 Z2242 44),(R u121 Z2938 121)⟩,⟨Z612,Z1456,Z2412,Z3276⟩,⟨Z860,(R u65 Z1681 65),Z2633,Z3570⟩,⟨Z1043,(R u70 Z1949 70),(R u120 Z2781 120),Z3882⟩⟩,⟨⟨⟨Z437,Z4133,Z437,Z437⟩,(R Z1348 u59 59),(R Z2326 u125 125),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u70 Z667 70),Z1488,(R Z2483 u108 108),Z3321⟩,⟨(R Z896 u66 66),(R Z1744 u66 66),Z2677,Z3663⟩,⟨(R u70 Z1095 70),(R u71 Z2004 71),Z2820,Z4031⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4152,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1383,Z2358,(R Z3180 u58 58)⟩,⟨(R u71 Z721 71),(R Z1531 u96 96),(R u121 Z2522 121),Z3380⟩,⟨Z942,(R u100 Z1841 100),(R u100 Z2693 100),Z3784⟩,⟨(R u71 Z1142 71),(R u57 Z2083 57),Z2846,(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4077 u32 32) u96 96),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 Z1229 57),(R u43 Z2181 43),(R u120 Z2907 120)⟩,⟨(R Z575 u108 108),(R Z1424 u96 96),Z2382,Z3255⟩,⟨(R u65 Z826 65),(R Z1585 u96 96),(R Z2591 u122 122),Z3512⟩,⟨Z1001,(R u6 Z1914 6),(R Z2751 u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4099 u32 32) u96 96),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1294 u58 58),Z2299,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z622,Z1465,Z2424,(R u120 Z3295 120)⟩,⟨Z873,Z1687,Z2643,Z3579⟩,⟨(R Z1053 u69 69),(R u7 Z1974 7),Z2787,Z4016⟩⟩,⟨⟨⟨Z451,Z4138,Z451,Z451⟩,Z1365,Z2330,(R u57 Z3110 57)⟩,⟨(R u70 Z674 70),Z1500,(R Z2487 u108 108),Z3331⟩,⟨Z902,(R (R Z1769 u3 3) u36 36),(R u100 Z2681 100),Z3735⟩,⟨(R u70 Z1102 70),(R u120 (R u100 Z2043 100) 120),(R Z2829 u56 56),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨⟨Z503,Z4157,Z503,Z503⟩,Z1390,Z2362,Z3199⟩,⟨(R u71 Z729 71),Z1549,(R u121 Z2529 121),Z3386⟩,⟨(R Z949 u67 67),(R (R u100 Z1850 100) u108 108),Z2712,Z3801⟩,⟨(R u71 Z1150 71),(R u121 Z2107 121),Z2858,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4083,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1251 121),(R u44 (R u43 Z2226 43) 44),(R u120 Z2911 120)⟩,⟨(R Z579 u108 108),Z1430,Z2390,(R Z3259 u125 125)⟩,⟨(R u65 Z835 65),(R u1 Z1649 1),Z2595,Z3524⟩,⟨(R Z1025 u5 5),(R u6 Z1925 6),Z2759,Z3868⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4115,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1319 u122 122),Z2303,(R u121 Z3036 121)⟩,⟨(R u6 Z638 6),(R Z1476 u125 125),Z2435,Z3302⟩,⟨Z880,(R u100 Z1721 100),Z2647,Z3593⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),(R u120 Z2792 120),Z4021⟩⟩,⟨⟨⟨Z460,Z4142,Z460,Z460⟩,Z1371,Z2339,(R u57 Z3117 57)⟩,⟨Z682,Z1514,(R u57 Z2496 57),Z3341⟩,⟨Z926,Z1784,(R u120 (R u100 Z2685 100) 120),Z3756⟩,⟨(R u7 Z1120 7),(R u120 (R u100 Z2054 100) 120),(R u120 Z2836 120),Z4041⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z4165,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1403,Z2367,(R (R Z3207 u122 122) u125 125)⟩,⟨Z769,(R Z1555 u32 32),Z2541,Z3413⟩,⟨Z972,Z1866,Z2726,Z3824⟩,⟨(R u71 Z1156 71),Z2126,(R u120 Z2889 120),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4069,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u120 Z1202 120),(R Z2165 u108 108),(R u120 Z2896 120)⟩,⟨Z554,Z1411,Z2374,(R Z3232 u59 59)⟩,⟨(R (R Z791 u72 72) u96 96),Z1576,(R Z2565 u58 58),Z3443⟩,⟨Z985,Z1886,Z2738,Z3837⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4089,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),(R u44 Z2235 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R Z602 u5 5),Z1451,(R u43 Z2401 43),Z3265⟩,⟨Z849,(R u65 Z1675 65),(R Z2619 u59 59),Z3564⟩,⟨Z1037,(R u70 Z1944 70),Z2771,Z3879⟩⟩,⟨⟨⟨Z421,Z4121,Z421,Z421⟩,(R Z1345 u59 59),Z2317,(R (R Z3074 u58 58) u59 59)⟩,⟨(R u6 Z653 6),Z1481,Z2471,Z3318⟩,⟨(R Z892 u66 66),(R u100 Z1731 100),(R u120 Z2674 120),Z3620⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),Z2806,Z4027⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4148,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1377,Z2351,Z3158⟩,⟨(R u71 Z714 71),(R Z1528 u96 96),Z2511,Z3375⟩,⟨Z935,(R u100 Z1832 100),(R u120 (R u100 Z2690 100) 120),Z3778⟩,⟨(R u7 Z1129 7),(R u57 (R u43 Z2078 43) 57),(R u120 Z2841 120),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4074,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1223 57),(R (R Z2169 u108 108) u122 122),(R u120 Z2903 120)⟩,⟨Z565,Z1421,Z2379,Z3243⟩,⟨(R u1 Z811 1),(R Z1582 u96 96),Z2583,Z3495⟩,⟨Z994,(R Z1900 u69 69),(R Z2747 u125 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4095 u32 32) u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1291 u58 58),Z2276,(R u121 Z2942 121)⟩,⟨Z616,Z1457,Z2416,Z3291⟩,⟨Z863,(R u65 Z1682 65),Z2639,Z3572⟩,⟨Z1045,(R u70 Z1950 70),(R u120 Z2782 120),Z3883⟩⟩,⟨⟨⟨Z440,Z4134,Z440,Z440⟩,Z1354,(R Z2327 u125 125),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u70 Z668 70),Z1490,(R Z2484 u108 108),Z3323⟩,⟨(R Z897 u66 66),Z1746,(R u120 Z2678 120),Z3716⟩,⟨(R u70 Z1097 70),Z2005,Z2821,Z4032⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4153,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1384,Z2359,(R Z3181 u58 58)⟩,⟨(R u71 Z723 71),(R Z1533 u96 96),(R u121 Z2523 121),Z3382⟩,⟨(R Z945 u67 67),(R (R u100 Z1846 100) u108 108),Z2700,Z3786⟩,⟨(R u71 Z1144 71),(R u121 Z2096 121),Z2847,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4079,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1235 57),(R u43 Z2185 43),(R u120 Z2908 120)⟩,⟨(R Z576 u108 108),(R Z1426 u96 96),(R u43 Z2383 43),Z3256⟩,⟨(R u65 Z830 65),Z1586,(R Z2592 u122 122),Z3515⟩,⟨Z1002,(R u6 Z1915 6),(R Z2752 u125 125),Z3862⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4100 u32 32) u96 96),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1307,Z2300,(R u121 Z3026 121)⟩,⟨Z625,Z1466,(R Z2430 u107 107),Z3296⟩,⟨Z875,Z1693,Z2644,Z3582⟩,⟨(R u6 Z1063 6),(R u7 Z1976 7),Z2788,Z4017⟩⟩,⟨⟨⟨Z454,Z4139,Z454,Z454⟩,Z1366,Z2332,(R u57 Z3111 57)⟩,⟨(R u70 Z676 70),(R Z1505 u32 32),Z2488,Z3333⟩,⟨Z905,(R u100 Z1773 100),Z2682,Z3737⟩,⟨(R u70 Z1103 70),(R u120 Z2045 120),(R u120 Z2833 120),Z4037⟩⟩,⟨⟨⟨Z506,Z4159,Z506,Z506⟩,Z1391,Z2363,Z3200⟩,⟨(R u71 Z730 71),Z1550,(R u121 Z2531 121),Z3388⟩,⟨(R Z950 u67 67),(R (R u100 Z1851 100) u108 108),Z2721,Z3803⟩,⟨(R u71 Z1152 71),(R u121 Z2109 121),(R u120 Z2886 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4084,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1252 121),(R u44 (R u43 Z2227 43) 44),(R u57 Z2925 57)⟩,⟨Z580,Z1431,Z2392,(R Z3260 u125 125)⟩,⟨(R u65 Z837 65),(R u1 Z1653 1),Z2607,Z3545⟩,⟨(R Z1027 u5 5),(R u70 Z1935 70),Z2760,Z3873⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4116,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1320 u122 122),Z2304,(R u121 Z3038 121)⟩,⟨(R u6 Z641 6),(R Z1477 u125 125),(R u44 Z2436 44),(R u120 Z3304 120)⟩,⟨Z882,(R u100 Z1722 100),Z2649,Z3598⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),(R u120 Z2793 120),Z4023⟩⟩,⟨⟨⟨Z463,Z4144,Z463,Z463⟩,Z1372,Z2341,(R u57 Z3118 57)⟩,⟨(R u7 Z700 7),Z1516,(R u57 Z2497 57),Z3352⟩,⟨Z928,(R (R Z1798 u67 67) u107 107),(R u120 Z2686 120),Z3763⟩,⟨(R u7 Z1122 7),Z2064,(R u120 Z2837 120),Z4042⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z4166,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1404,Z2368,(R (R Z3209 u122 122) u125 125)⟩,⟨Z772,Z1571,Z2548,Z3415⟩,⟨Z973,(R Z1874 u5 5),Z2729,Z3825⟩,⟨Z1158,(R u44 Z2130 44),(R u120 Z2890 120),Z4063⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444153 ok2444153)
