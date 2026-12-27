import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 958547) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 16643981329) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117051) (lf 14832730268)) (node (node (lf 139273) (lf 114248139091603012690067514) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 11953940561512599404548) (lf 4280113054993776934948)) (node (node (lf 3246879172297385738248) (lf 3162407) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (lf 13758980293) (lf 15638257833)) (node (node (lf 10805829783) (lf 1187847) (lf 10805829783) (lf 10805829783)) (lf 1116998273120665752) (lf 4353827965996922093590) (lf 69826438324327))) (node (node (node (lf 1122437) (lf 15168323762) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 126454038577176) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 2398355985748246003744) (lf 69825364418591)) (node (node (lf 10403111059) (lf 140203773386943) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 125357211287616) (lf 7449600047) (lf 7449600047)) (lf 15503909063) (lf 61029942616163)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571364) (lf 14027448523) (lf 4501501008774590709802)) (node (node (lf 53330676293661) (lf 14362001415) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221082) (lf 999917328870719638) (lf 132507192058063))) (node (node (node (lf 6198790635083801870468) (lf 8523800663) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 128654135607336) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728441) (lf 53332690018337)) (node (node (lf 99516339626131) (lf 3195139) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 17046683732) (lf 62126769446957) (lf 62126769446957)) (lf 14027366537) (lf 131407277777063)) (node (node (lf 120409073868947) (lf 10201636888) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 14027448525) (lf 68727060930667)) (node (node (lf 12013838499) (lf 1015815) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 136354006220952) (lf 9372022478413690945710))) (node (node (node (lf 918828892453732484) (lf 140754200363224) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 136351522422836) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 15504023779)) (node (node (lf 84023517438318590189256710) (lf 3211535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827363070096) (lf 14630748250) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129207314784459) (lf 62129454243881)) (node (node (lf 10805813397) (lf 786437) (lf 10805813397) (lf 10805813397)) (lf 66524816023577) (lf 14698569875) (lf 130307900350637)) (node (node (lf 55528894341157) (lf 688145) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 990912328639266970) (lf 141303419363537)))) (node (node (node (node (lf 1597573) (lf 974931) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 17046683665) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 69825498701915)) (node (node (lf 1187977) (lf 563017030879117372) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 12483035194) (lf 12685025453) (lf 12685025453)) (lf 15369609413) (lf 128108474425509)) (node (node (lf 84122774184073) (lf 3277117) (lf 84122774184073) (lf 84122774184073)) (node (lf 4279914871868140961812) (lf 131957099724906) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 14832771277) (lf 16712016101)) (node (node (lf 12819095707) (lf 11274616839) (lf 12819095707) (lf 12819095707)) (lf 105016045559987) (lf 119311441748167) (lf 69826438324271))) (node (node (node (lf 73735) (lf 8121131061) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 10201563160) (lf 57727649128487) (lf 57727649128487)) (lf 292768064398032928) (lf 122610245099679)) (node (node (lf 14161240211) (lf 1153061708313116862) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 61029808365639)) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 13893198023) (lf 130307900334251)) (node (node (lf 106113677910173) (lf 786439) (lf 106113677910173) (lf 106113677910173)) (lf 1548349) (lf 48934106603545) (lf 140203773485287))) (node (node (node (lf 368669) (lf 7986667575) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (lf 106115288670369) (lf 436900847076114464)) (node (node (lf 810731505810817156) (lf 3350935) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (lf 1044953874766020804) (lf 131407143297191)) (node (node (lf 981886983818403986) (lf 442373) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023607) (lf 1080978823360118928) (lf 68727060930661)) (node (node (lf 15235080355) (lf 10200743953) (lf 15235080355) (lf 15235080355)) (lf 106115557187741) (lf 122610379350219) (lf 508967238281003088))) (node (node (node (lf 9961593105864873607174) (lf 1153058409375531192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 12885426230) (lf 129205167038635) (lf 129205167038635)) (lf 14161584323) (lf 15772475619)) (node (node (lf 118208171532435) (lf 3326223) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 15704342624) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 14832345237) (lf 15435874309) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 51132995510293) (lf 1080994218402152620)) (node (node (lf 99517145063587) (lf 14630469649) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 68725987057755) (lf 141303419347121)))) (node (node (node (node (lf 1335443) (lf 1007667) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 10200989720) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 53332690001951)) (node (node (lf 1204243) (lf 572024230805094494) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 131953878499386) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 119307817394327) (lf 3227973) (lf 119307817394327) (lf 119307817394327)) (node (lf 101716973740197) (lf 136355548954736) (lf 101716973740197) (lf 101716973740197)) (lf 15906611405) (lf 136905372803241)) (node (node (lf 14966841503) (lf 442375) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 122609976631495) (lf 110621361578709332567638062))) (node (node (node (lf 1122439) (lf 7852564565) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 102265856147496) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744829) (lf 140202699579551)) (node (node (lf 46732801122323) (lf 141304358904001) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 14630469716) (lf 12819226791) (lf 12819226791)) (lf 15637995717) (lf 4353927054535982596166)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 4353710855362368127014) (lf 16040714439) (lf 129207851638955)) (node (node (lf 864779649745649808) (lf 15435874311) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570860085) (lf 66526963769429) (lf 140203773485231))) (node (node (node (lf 1417361) (lf 545000433883217976) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 12080283700) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 30238247673875) (lf 3326217) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607919) (lf 14362312790) (lf 132504104607919) (lf 132504104607919)) (lf 1044953874766020744) (lf 1044962122311188646)) (node (node (lf 4093911069) (lf 12885426181) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 5704933443) (lf 68727060930605)) (node (node (lf 1351717) (lf 12080021521) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 121510733373595) (lf 508967238012370992))) (node (node (node (lf 1302663) (lf 8389615707) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 786486) (lf 129205167022243) (lf 129205167022243)) (lf 15235342531) (lf 15772442787)) (node (node (lf 963857191810515078) (lf 3162395) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691405331) (lf 17046683744) (lf 3691405331) (lf 3691405331)) (lf 1053962173398212802) (lf 136904835916005)) (node (node (lf 2214846487) (lf 16107044869) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 4280040988602572242964) (lf 1957999)) (node (node (lf 125906229436579) (lf 15301640209) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 68725987057749) (lf 9445818464107210014896)))) (node (node (node (node (lf 73733) (lf 4501537042519412064306) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 117657945423896) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260921) (lf 69825364451415)) (node (node (lf 10134659219) (lf 4686022498755334094910) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 12885590080) (lf 7449485359) (lf 7449485359)) (lf 14430036163) (lf 1044961022799544484)) (node (node (lf 119307817394325) (lf 3195211) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916265447573) (lf 139654620758136) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 1925227)) (node (node (lf 53328528793625) (lf 12885426183) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 999917878962176198) (lf 140203907735787))) (node (node (node (lf 1122313) (lf 8121147495) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 119858042454056) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744817) (lf 1144036915530023070)) (node (node (lf 46732801187861) (lf 141304291786944) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 15704342612) (lf 1450033) (lf 1450033)) (lf 15638143175) (lf 4353927054535982366758)) (node (node (lf 120409073885339) (lf 1089543) (lf 120409073885339) (lf 120409073885339)) (lf 4353710854812276670486) (lf 62128917192783) (lf 1062978719843958954)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 16711885015) (lf 9372026984762366017710))) (node (node (node (lf 1679493) (lf 141303956185305) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 125356405981236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 6913024067)) (node (node (lf 47830836371475) (lf 3260685) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607913) (lf 126458467762266) (lf 132504104607913) (lf 132504104607913)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 10805813403) (lf 14362001413) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 14698602707) (lf 132507057873125)) (node (node (lf 55528894275619) (lf 12482723857) (lf 55528894275619) (lf 55528894275619)) (lf 851282596235411612) (lf 120410684874907) (lf 132507192107217))) (node (node (node (lf 1695903) (lf 8523833403) (lf 1695903) (lf 1695903)) (node (lf 1053944578930204834) (lf 16107044918) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1613893) (lf 59930162274341)) (node (node (lf 31338296188951) (lf 3178789) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148170899) (lf 136354743648356) (lf 12148170899) (lf 12148170899)) (lf 6241787981) (lf 16175145191)) (node (node (lf 4228112407) (lf 1015813) (lf 4228112407) (lf 4228112407)) (lf 864792845361676440) (lf 47834326425623) (lf 62129856897103)) (node (node (lf 125906229502117) (lf 15704342545) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 68725718556749) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 958515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 16644186232) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 1826911)) (node (node (lf 270353) (lf 563017031416119388) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 12482936890) (lf 12684992683) (lf 12684992683)) (lf 13758931139) (lf 4280131071041755185188)) (node (node (lf 3246879176145877778440) (lf 3178801) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 33538930286613) (lf 136354877866086) (lf 33538930286613) (lf 33538930286613)) (lf 14832738507) (lf 136905372803301)) (node (node (lf 12819112095) (lf 1187975) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 4353854988144777674774) (lf 61030076833871))) (node (node (node (lf 1220741) (lf 8389599349) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 128653061865496) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 292768064666533936) (lf 105784551419033653416149022)) (node (node (lf 12013723795) (lf 140754603065566) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 126456722931776) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 61029942616135)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571348) (lf 14027448519) (lf 131407546245323)) (node (node (lf 53330676293657) (lf 14362402902) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 1777753) (lf 132507192058031))) (node (node (node (lf 237585) (lf 8523800631) (lf 237585) (lf 237585)) (node (lf 101716168335497) (lf 131952670539816) (lf 101716168335497) (lf 101716168335497)) (lf 106115557105825) (lf 436900847076180048)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446953) (lf 119861129461846) (lf 62126769446953) (lf 62126769446953)) (lf 15638143173) (lf 131407143526599)) (node (node (lf 837756402579759250) (lf 11275378728) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 132505178595533) (lf 68726792478821)) (node (node (lf 15235063971) (lf 1106044) (lf 15235063971) (lf 15235063971)) (lf 95507501207548606221221916) (lf 1794139) (lf 1974385))) (node (node (node (lf 253969) (lf 140754200363192) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 12080611380) (lf 129204361732267) (lf 129204361732267)) (lf 6644359235) (lf 15772459235)) (node (node (lf 87421443301523) (lf 3244303) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466419) (lf 139652607492186) (lf 1466419) (lf 1466419)) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 12684894365) (lf 1089632) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 981902380672499858) (lf 132507057823949)) (node (node (lf 88255274378863047984037892) (lf 1187924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211759) (lf 999919527894007962) (lf 141303419363505)))) (node (node (node (node (lf 1204359) (lf 974899) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 17046839422) (lf 56628540153895) (lf 56628540153895)) (lf 864796144299262110) (lf 53332690034719)) (node (node (lf 1319057) (lf 4612235521360850026556) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 125356808634426) (lf 15906250925) (lf 15906250925)) (lf 1026932878448541828) (lf 130307497681093)) (node (node (lf 101715094462613) (lf 3277119) (lf 101715094462613) (lf 101715094462613)) (node (lf 4279896855820162596884) (lf 136355146301546) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 15906513101) (lf 136904835899561)) (node (node (lf 14966579355) (lf 11275395112) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 119311441748119) (lf 69826438291535))) (node (node (node (lf 188423) (lf 8389566565) (lf 188423) (lf 188423)) (node (lf 2066251531580122365960) (lf 139648178307096) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292766964886405152) (lf 140202699612367)) (node (node (lf 7748434236364146507923) (lf 140203706269886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 12885917760) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 61029808365607)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (lf 34638441930791) (lf 14966972619) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 1106016) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 66526963769431) (lf 131407411994831))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 101716168319113) (lf 12080037940) (lf 101716168319113) (lf 101716168319113)) (lf 141300197695665) (lf 436900846807679008)) (node (node (lf 810733704834072708) (lf 3178761) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849709) (lf 128657222615126) (lf 132503030849709) (lf 132503030849709)) (lf 972891882010476680) (lf 1071984270166999238)) (node (node (lf 981886983952621714) (lf 1089590) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772715033) (lf 1728595) (lf 62129722662989)) (node (node (lf 12013887651) (lf 10201735192) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 122610379350171) (lf 508967238281003056))) (node (node (node (lf 1302673) (lf 1153058409375531192) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 688182) (lf 102816082649251) (lf 102816082649251)) (lf 15235326147) (lf 15504007363)) (node (node (lf 711652314142883974) (lf 3227925) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 16107044960) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 66528037642281)) (node (node (lf 14832607389) (lf 15436128358) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 4280059004650550607940) (lf 1080994218401956012)) (node (node (lf 125905424130211) (lf 14630920282) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 53332555816989) (lf 141303419314385)))) (node (node (node (node (lf 1597587) (lf 811091) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019871287591070) (lf 69825498701903)) (node (node (lf 1543675923) (lf 572024230805094462) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027664488512300269574) (lf 130307497435301)) (node (node (lf 101715094462601) (lf 3342661) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996995749) (lf 16107143280) (lf 103915996995749) (lf 103915996995749)) (lf 8707854109071898132676) (lf 16175145129)) (node (node (lf 8191210140627843104918) (lf 1105974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 122609976631447) (lf 110621361578709332299202606))) (node (node (node (lf 1237127) (lf 7852564533) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325256) (lf 105564391079976) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691389105) (lf 1144036915530088654)) (node (node (lf 29139004497941) (lf 141303956250817) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 786516) (lf 16040452263) (lf 16040452263)) (lf 13356277897) (lf 4353927054535982596134)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 4353710855362368126998) (lf 16040845519) (lf 1071986469458690250)) (node (node (lf 864779649745617040) (lf 15436144742) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723570860077) (lf 53332287332377) (lf 140203773452495))) (node (node (node (lf 1679505) (lf 4464643554372395663416) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 117659824472116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 7181475939)) (node (node (lf 47830433718291) (lf 3178765) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751766697) (lf 139652339056726) (lf 106114751766697) (lf 106114751766697)) (lf 1044953874766004360) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 12885991488) (lf 4093878293) (lf 4093878293)) (lf 35737953542169) (lf 5704933395) (lf 68726792429645)) (node (node (lf 29139809902627) (lf 12080783412) (lf 29139809902627) (lf 29139809902627)) (lf 864795044787683500) (lf 122610245066955) (lf 508966138500743216))) (node (node (node (lf 1433735) (lf 8389615675) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 15301640246) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161633475) (lf 8634112179769926238370)) (node (node (lf 1253401) (lf 3178785) (lf 1253401) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 126459138850916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1679437) (lf 15638257893)) (node (node (lf 4228128799) (lf 16107217008) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 4280059003001081724948) (lf 62129856929895)) (node (node (lf 99517413531813) (lf 15302008932) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 53332555767837) (lf 8892402629997261095088)))) (node (node (node (node (lf 172037) (lf 1859795) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 119856968712216) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260897) (lf 52232909938719)) (node (node (lf 10403094675) (lf 141304358887647) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 117660629778496) (lf 7449468971) (lf 7449468971)) (lf 15503777987) (lf 1062975421309026468)) (node (node (lf 119307280490633) (lf 3178833) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973625493) (lf 17046683772) (lf 101716973625493) (lf 101716973625493)) (lf 7449747535) (lf 61030211084387)) (node (node (lf 53330676293663) (lf 12886007872) (lf 53330676293663) (lf 53330676293663)) (lf 102816351084699) (lf 999917878962176150) (lf 132507192090831))) (node (node (node (lf 9739988966106397196292) (lf 8121147479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92919941079177) (lf 11275075624) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744801) (lf 1144036915261587614)) (node (node (lf 83417800140907063963435012) (lf 141303889133760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 16107044948) (lf 35737416622121) (lf 35737416622121)) (lf 14564253833) (lf 4353927053985891008550)) (node (node (lf 102815008776339) (lf 1106053) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 62128917192781) (lf 1071985919098699946)) (node (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 14564384921) (lf 8855513644349823500462))) (node (node (node (lf 1417373) (lf 141303956185273) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 126455917625396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 6913024035)) (node (node (lf 47832446984211) (lf 3293453) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084346957107568115856) (lf 128657491050586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 10537361557) (lf 14362386518) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 14430134467) (lf 132507057873101)) (node (node (lf 29140078370853) (lf 12483436602) (lf 29140078370853) (lf 29140078370853)) (lf 864795044384964764) (lf 999920078253867210) (lf 132507192107185))) (node (node (node (lf 1695919) (lf 8255266907) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 16643981366) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 4280131071041755430980)) (node (node (lf 48930482233367) (lf 3195173) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824099) (lf 15301836900) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 132506789404841)) (node (node (lf 6375596055) (lf 1089660) (lf 6375596055) (lf 6375596055)) (lf 1116998273120764072) (lf 52232641372183) (lf 62129856897071)) (node (node (lf 6641602578041397330052) (lf 15704662122) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96111964126363120197550110) (lf 68725718556701) (lf 974965))))) (node (node (node (node (node (lf 1204357) (lf 1007735) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1015825) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 53332690034775)) (node (node (lf 401425) (lf 563017031416119356) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 15369543875) (lf 130307766132963)) (node (node (lf 3246879176145877762056) (lf 3211569) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 2213861519564692815892) (lf 15436054630) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 15906480331) (lf 16175145189)) (node (node (lf 14966595743) (lf 10200743943) (lf 14966595743) (lf 14966595743)) (lf 4501284810151336230954) (lf 4353854987594686316566) (lf 61030076833839))) (node (node (node (lf 1351813) (lf 8121131109) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 292768064666533920) (lf 122610245099727)) (node (node (lf 14161207443) (lf 140754603065534) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 128655746220096) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 61029942616103)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828761849185206420) (lf 14966989007) (lf 131407546245291)) (node (node (lf 87045020344130017658339344) (lf 14630469639) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 846779546229620890) (lf 53332287348821) (lf 140203907735759))) (node (node (node (lf 368657) (lf 7986798679) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 136350717116456) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 3579091739248066953248)) (node (node (lf 6641530511650192507012) (lf 3227907) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494582086001678942224) (lf 14362083414) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14564237449) (lf 131407143526567)) (node (node (lf 981871590655615122) (lf 12080021509) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 16174948559) (lf 68726792478797)) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 52233044189259) (lf 62129856946281))) (node (node (node (lf 385041) (lf 140754200232120) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 139650057355316) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 15369789635)) (node (node (lf 118207768879251) (lf 3260687) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 15301640288) (lf 3691421747) (lf 3691421747)) (lf 129206509461699) (lf 66528037642341)) (node (node (lf 14832378013) (lf 15301640197) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 48933972369429) (lf 132507057823917)) (node (node (lf 88255274414894044026257412) (lf 14362001425) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356211743) (lf 1810525) (lf 141303419347177)))) (node (node (node (node (lf 1335431) (lf 1007715) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 92369177608216) (lf 56628003266595) (lf 56628003266595)) (lf 1144019871287689390) (lf 53332690001999)) (node (node (lf 1450129) (lf 563013732344234044) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 126456320278586) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 130307766132933)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (node (lf 4279914870218672078868) (lf 15704490090) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 14832738501) (lf 15638241449)) (node (node (lf 12819095703) (lf 12080021511) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 122610110881991) (lf 69826438291503))) (node (node (node (lf 319495) (lf 8389566549) (lf 319495) (lf 319495)) (node (lf 3837174995301750325284) (lf 98967321215016) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421881) (lf 140202699612319)) (node (node (lf 1220629) (lf 141304358969585) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 139650862661696) (lf 12819226795) (lf 12819226795)) (lf 14027382981) (lf 56631493189671)) (node (node (lf 10404369013426501156891) (lf 3309935) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638441930775) (lf 16040714443) (lf 131407411962059)) (node (node (lf 106113677893785) (lf 15301640199) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 53332287348761) (lf 131407411994799))) (node (node (node (lf 9887797121271134814212) (lf 545000433883349080) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 102266661453876) (lf 128105521160357) (lf 128105521160357)) (lf 141300197695649) (lf 436899747296051232)) (node (node (lf 810733705035423876) (lf 3211529) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106114751783081) (lf 131955757547606) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476048404616) (lf 1071984270166999206)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 5839167571) (lf 62129722662957)) (node (node (lf 15235113123) (lf 11274616849) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 121510733439179) (lf 4169459615997977296944))) (node (node (node (lf 1433745) (lf 8523849851) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 14362001462) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 15504007331)) (node (node (lf 963853893275631750) (lf 3277077) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3959873587) (lf 16643981408) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 13282196226605860028456)) (node (node (lf 8117414157133615939732) (lf 15704342533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 3394597273064513765396) (lf 1067481769849749676)) (node (node (lf 99517413499043) (lf 786449) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 68725718605909) (lf 141303419314353)))) (node (node (node (node (lf 1597603) (lf 811059) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 105563317338136) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 69825498701855)) (node (node (lf 3422724115) (lf 572024230804963390) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 12483264570) (lf 1433647) (lf 1433647)) (lf 12027736546106338197510) (lf 1062977070778040516)) (node (node (lf 119309428007063) (lf 3211591) (lf 119309428007063) (lf 119309428007063)) (node (lf 99517816152213) (lf 139654083887216) (lf 99517816152213) (lf 99517816152213)) (lf 1695823) (lf 16712016041)) (node (node (lf 1318945) (lf 12482723847) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 118211661586583) (lf 110621361574202983892762670))) (node (node (node (lf 1368199) (lf 7852433461) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750308872) (lf 11274977320) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744825) (lf 1004422578034032798)) (node (node (lf 46731190542357) (lf 141304291852528) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 15301640276) (lf 16040583343) (lf 16040583343)) (lf 14564335815) (lf 4058752127208773959718)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 4353683833214512447510) (lf 8781650092566125297862) (lf 1071986469458690218)) (node (node (lf 864779649611399312) (lf 15704342535) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723570860061) (lf 66526426865689) (lf 140203773452463))) (node (node (node (lf 1286277) (lf 545000433077911608) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 119858847760436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 6778806307)) (node (node (lf 30238650343447) (lf 3195149) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833321) (lf 14630518874) (lf 132503030833321) (lf 132503030833321)) (lf 12175256455500821782594) (lf 1071983720075411622)) (node (node (lf 6241361941) (lf 688133) (lf 6241361941) (lf 6241361941)) (lf 66524816023605) (lf 6107619411) (lf 68726792429613)) (node (node (lf 55528088969251) (lf 442385) (lf 55528088969251) (lf 55528088969251)) (lf 864795044787683484) (lf 122610245066907) (lf 132507192107241))) (node (node (node (lf 1695879) (lf 8523833451) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 15435874358) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235375299) (lf 1876069)) (node (node (lf 18143619768341) (lf 3277089) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 128658162139236) (lf 12550840499) (lf 12550840499)) (lf 7315497035) (lf 128108608659625)) (node (node (lf 6375612447) (lf 16643981317) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 4280059004650550493204) (lf 69826572574827)) (node (node (lf 125905692598437) (lf 15435874321) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 68725987057741) (lf 9445818464107209818288)))) (node (node (node (node (lf 303109) (lf 1859763) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 10201333784) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356228129) (lf 69825364451407)) (node (node (lf 12013707411) (lf 141304358887615) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 119859653066816) (lf 4228243495) (lf 4228243495)) (lf 14430101703) (lf 1062977070777794724)) (node (node (lf 119309428007061) (lf 3211601) (lf 119309428007061) (lf 119309428007061)) (lf 103915996881045) (lf 6375989319) (lf 4501501009324950700106)) (node (node (lf 35736342732825) (lf 688135) (lf 35736342732825) (lf 35736342732825)) (lf 7010609527555859234970) (lf 972895731106496662) (lf 132507192090799))) (node (node (node (lf 9740061023700435124228) (lf 8121147447) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 125355600674856) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171377) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 3162371) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446959) (lf 16643981396) (lf 62126769446959) (lf 62126769446959)) (lf 14564335813) (lf 128108608643271)) (node (node (lf 120407194820755) (lf 1187845) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 12396644407632502292496) (lf 1941613)) (node (node (lf 11208532131) (lf 16643981319) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 136903762043033) (lf 9372026984762365821102))) (node (node (node (lf 1679517) (lf 141303956054201) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 128654940913716) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 7181459523)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 131956025983066) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 12684861595) (lf 14630469637) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 14430134419) (lf 132507057873069)) (node (node (lf 55528357437477) (lf 12885426193) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 999920078253867162) (lf 141303419363561))) (node (node (node (lf 927837191354318982) (lf 8255266875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 1015862) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 4280131071041755430948)) (node (node (lf 18143619751945) (lf 3227941) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (lf 7315497029) (lf 16712016103)) (node (node (lf 6375858207) (lf 17046683653) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764056) (lf 4353854988144777773126) (lf 69826572574799)) (node (node (lf 8412490009117514285188) (lf 16107044881) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 14832845004) (lf 1007733))))) (node (node (node (node (node (lf 1335429) (lf 974947) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 1187964) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 53332690034767)) (node (node (lf 663569) (lf 563017031415988284) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 119859250413626) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 128108474425541)) (node (node (lf 88520954929301) (lf 3162419) (lf 88520954929301) (lf 88520954929301)) (node (lf 4279914871868140961828) (lf 139653412798566) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 14027432133) (lf 132506789388457)) (node (node (lf 10671579287) (lf 10201653272) (lf 10671579287) (lf 10671579287)) (lf 4501284810151336230938) (lf 122610110882003) (lf 69826438324303))) (node (node (node (lf 1613957) (lf 8121131093) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 292768064666468384) (lf 140202699612375)) (node (node (lf 12013756563) (lf 140754602934462) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 131954281152576) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 57731273252903)) (node (node (lf 7969822190145161576584) (lf 3211625) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846776247694688404) (lf 16040730831) (lf 130307900334283)) (node (node (lf 87046200935750735069642768) (lf 14630838362) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855786745484361882) (lf 66526426882133) (lf 140203907735727))) (node (node (node (lf 630801) (lf 7986798647) (lf 630801) (lf 630801)) (node (lf 101716705222821) (lf 11275305000) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728417) (lf 436900847076180000)) (node (node (lf 702645114753925252) (lf 3326211) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 91882494649641645491191824) (lf 125358687682646) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15637979273) (lf 127008828350631)) (node (node (lf 981886983952629915) (lf 12080685108) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558553) (lf 16174948557) (lf 68726792478765)) (node (node (lf 12013854883) (lf 17046757502) (lf 12013854883) (lf 12013854883)) (lf 106115557187757) (lf 122610379350227) (lf 62129856946257))) (node (node (node (lf 647185) (lf 136904768684216) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 12482723894) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 15369789603)) (node (node (lf 118208171548823) (lf 3293455) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 15435874400) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 62129454227497)) (node (node (lf 12684861589) (lf 15301910628) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 46734814781461) (lf 1080994218402152652)) (node (node (lf 95119098552483) (lf 14362484822) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 53332555817045) (lf 141303419347153)))) (node (node (node (node (lf 1597575) (lf 1007699) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 1144019871287689374) (lf 69825498701911)) (node (node (lf 1712273) (lf 2089087) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 88520954929289) (lf 3178821) (lf 88520954929289) (lf 88520954929289)) (node (lf 4279914871868140847124) (lf 139653681234026) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 15906480325) (lf 16712081641)) (node (node (lf 14966579351) (lf 12080701492) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 122610110881943) (lf 110620845065368920025317422))) (node (node (node (lf 581639) (lf 8389566517) (lf 581639) (lf 581639)) (node (lf 3837138962656239321096) (lf 11274731560) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691421857) (lf 140202699579599)) (node (node (lf 46730922074131) (lf 141304358969537) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 14362001492) (lf 16040452267) (lf 16040452267)) (lf 14564253893) (lf 61029808136231)) (node (node (lf 87421711769747) (lf 3342703) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 14966972615) (lf 131407411765419)) (node (node (lf 725166411895472272) (lf 15301927012) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 66526426882073) (lf 140203773485263))) (node (node (node (lf 1286289) (lf 545000433883349048) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 105565196386356) (lf 128105521225897) (lf 128105521225897)) (lf 141300197630113) (lf 1859683)) (node (node (lf 1237015) (lf 3227913) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 136353804124246) (lf 132503030849705) (lf 132503030849705)) (lf 1044953874094915720) (lf 8781695141208057757862)) (node (node (lf 2214830101) (lf 12483338298) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 6107603027) (lf 68727060930637)) (node (node (lf 8338730055520019054755) (lf 11275477032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 121510733439131) (lf 508967238280806448))) (node (node (node (lf 1695889) (lf 8389615723) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 14630469686) (lf 129205167055019) (lf 129205167055019)) (lf 14161600707) (lf 15772442819)) (node (node (lf 963857191877664902) (lf 3277079) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3691405347) (lf 1015904) (lf 3691405347) (lf 3691405347)) (lf 1053962173398221003) (lf 132506789404901)) (node (node (lf 1302559) (lf 15704563818) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 4280059004650550607892) (lf 1080994217999302828)) (node (node (lf 125905692565667) (lf 1187936) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 53332555767885) (lf 9445818464107210014928)))) (node (node (node (node (lf 873787397950718084) (lf 679987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 10201235480) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 52232909938767)) (node (node (lf 3025491222364862709779) (lf 572022031244836926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (lf 13893165251) (lf 1062977070778040484)) (node (node (lf 88520954912905) (lf 3342663) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447589) (lf 16644014200) (lf 103916265447589) (lf 103916265447589)) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 35736342749209) (lf 12483354682) (lf 35736342749209) (lf 35736342749209)) (lf 105015911276699) (lf 122609976533143) (lf 132507192090855))) (node (node (node (lf 1630343) (lf 8523817079) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 117659019165736) (lf 97318121824421) (lf 97318121824421)) (lf 106115691323553) (lf 1144036915530088606)) (node (node (lf 46732801155093) (lf 141304291852480) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 15435874388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027382921) (lf 4353900032388126785574)) (node (node (lf 120407060603027) (lf 3342715) (lf 120407060603027) (lf 120407060603027)) (lf 4353710855362368028694) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 66526963769369) (lf 9372026984762366017742))) (node (node (node (lf 1417349) (lf 544999333566283832) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 12080382004) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 7181492323)) (node (node (lf 47832447000599) (lf 3244301) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607917) (lf 125358956118106) (lf 132504104607917) (lf 132504104607917)) (lf 113813212455107) (lf 1908841)) (node (node (lf 6241624093) (lf 1089620) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 5839151171) (lf 110016382146554406048989228)) (node (node (lf 55528357404707) (lf 1187894) (lf 55528357404707) (lf 55528357404707)) (lf 864795044787617948) (lf 122610245001371) (lf 141303419363565))) (node (node (node (lf 1433759) (lf 8523833435) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 15704342582) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8338874188302428700867) (lf 59930430971973)) (node (node (lf 13745439023113) (lf 3326241) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 131956697071716) (lf 12148170915) (lf 12148170915)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 6375596059) (lf 16644087928) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 1761367) (lf 69826572574823)) (node (node (lf 125906229469349) (lf 15436226662) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 68725987057693) (lf 9445818464106941382832)))) (node (node (node (node (lf 565253) (lf 1728691) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 125354526933016) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738222010401) (lf 69825364418639)) (node (node (lf 14161191059) (lf 141304358756543) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 12885688384) (lf 7449468967) (lf 7449468967)) (lf 15503843527) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 3244369) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 6936804533563976614036) (lf 7449862223) (lf 4501501009324950700074)) (node (node (lf 53328528777241) (lf 1106004) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221098) (lf 999917878962077846) (lf 140203907735783))) (node (node (node (lf 11342651529) (lf 8523800679) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222823) (lf 126455112319016) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171361) (lf 53332690018385)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 1015892) (lf 35737416605737) (lf 35737416605737)) (lf 15638077637) (lf 131407277777095)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 12396716465226540220432) (lf 62129722712165)) (node (node (lf 11476967587) (lf 16644104312) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 16711884953) (lf 9372026984762097385646))) (node (node (node (lf 1679533) (lf 136904835801273) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 4765294659) (lf 7181459491)) (node (node (lf 84022336846697872777953286) (lf 3162383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 136354072559706) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206375243971) (lf 66528037642343)) (node (node (lf 14832345243) (lf 14630821978) (lf 14832345243) (lf 14832345243)) (lf 66524816023593) (lf 14698569923) (lf 130307900350669)) (node (node (lf 55528894308389) (lf 12886089792) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244535) (lf 999920078253801626) (lf 132507192074417))) (node (node (node (lf 1187857) (lf 8255135803) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 17046683702) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 3984965149814424109092)) (node (node (lf 3246879176145877778452) (lf 3309861) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 837768498751226002) (lf 128658296356966) (lf 837768498751226002) (lf 837768498751226002)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 4353854988144777773078) (lf 69826572574767)) (node (node (lf 8412526037914533249156) (lf 16107315312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 14832844956) (lf 958563))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a64cc5bf10c9325e2de8866992b0f9c1984c938f322f22648c70910cd242e421890a991f0f9c6194c8d86de219a645c1f704ad32261b7886492170f9c44a43fb80d20fec472892b1215321e0fb87070d2d32161f088949907198c4104c8186b630d263fc1f70e0e198c3ac869698fb20dc4284c4f8a32313a615c3651855302e1b28c0a98f71b7c42a4c49803e006c6244c7985ea0f141904c7786ca0b642284c75869e249641e885091d32494464c069119223a2639c3b1070d2f9e4178be698e3207439a4c6f87ba2252633c83f18cd31b60a083a698d71d8c0304c698dc6213a633c78b112131963bb889098c70b0c2144c618eee194435846838ca21ada33fc67f0ffe1a0a62fc71510c53176307889498b718bc62cc7b31145315e25086ca98ab1e344494c53856201f2628c6f710c12f8641a8be0989f146c4484c4d86d22192625c603112131262f8856c988f1ddc4494c458e1e2182621c7810d753106176833091e324cc4784c3f8c06225261ec715180130ee41e8c2c987306442094575912a147c449456d8ada20042ba4c378c5e01f261ac82910a130ce3078c3190822252617c4e90bc130b6411885098570b6422c4c2990762142613c6191129309600f801b1841308e0fb870d0d2d30862a68570983f0eb44434c1d8c4a139c2f14c1b8dfe0dcc4314c198f3e229260bc36910c530562dc8860982710045b74c118c122252607c6030b35303631485a098170b6422d4c0989d2178a603c373180b0b6412c4c03803a006c1854c0186da219a5ffc36517fb07dc1294bfb8c4e16825fcc5e9110d0c3e41a830a860b0c14401830e97ef1bc44304bf5892215f428f86b097e712342be4bf186d22fbe459886297db12843684beb89421bf42dc86d1103616725f4c82910a52f9e17383b1060d2f96172833f06152f8e328867c97c321ec5efc54f10312f7634c86970a1e1d940304bcb8a622f2a5edc7b50a6201f25ecc2710e752f5e413884c97ab085c37f86d097a71e8403e4bd18f2e1cea5e7c83711252f363a18b6497970ad403e4bc9915a228a5e3c66d002d2d964178b6497132e24574886f15dd2f1613583a697871dcc5734bc18a0a17825dfc20b0d652ef640f83910bb92eee5a58ae697731024203807c976f19b44104bb58e7e19ea5d9cb4915d92ec606e80db17592ebe50e80b714ad2eb6107821116b72d6c0014ba1815a15ba5cec0a310412e2e204863111552e265778b89171609bc138826913de26ac4b1886d10e22bc456a84e909ce13845ce801700fa01845d0814105fa10240b583a097570e840c885dc97432e245c5826f04e227bc4d5896310da21c45788ad509d22e8400b8b91828217725c4cb8b04e226ac4b18b89173a2e425d4c0d706652e8e10583309727035c2bf4b8997262e8c5c5826f04d227bc4d5896315de21c456a813f028204e45d08b8916fa01842ed8ba78a221cca5d1cba30bc62e425d2c5a30b322c825d1cb8b04de2e444f789ab17262e86316862b00f92e7e334882096832d045764b79800607845bc4b9d8ac2157c00b4b8b97262e7c5c58b9d103a0e9c40d89ef13561024203807d15de21c456a862b0bc52e7e5c58b9d103a0e9c4f789ab171a2bc4204840700fa139c5c84b9d935627bc5c68af1173e2e2439d8b8b12c62e74577887115aa139c03e8407172a0e9a5cfcb8d15e22e2c4d5896308120e9c40f82fb05fa005c5ce8aef10e22b5431685e2973b13a45c84b9585f60bf400b4b8b93de26ac4b18b9502ba2e4409f814116fa2e2c5cdc7350e760a442828060972b2e540a08b90972f16ec2ce4b9592c626ac5be8b9505f6005c5c889ef135604fc274873b17172bbc4368b8a972b258c4d58b7d13de0e7c0c48b950e6a1cec2828b97002e2e4409c84e700c201f41478b998562073a5cbc9ef135613a42728ad500fa21dc2038af0972b06244f789ab056a01f43d78b93971a2bc25c8cad5171f21c45774b8d90da2bba5c5caf117131ec43d7807c970f2384461c04d118623525c2c7730d652e0e45f80b1117b22f40014b818cde13a439c4b7f8e762df63378671002d2dee0018b79809a22f449988d296ef1b9433e4b7586922d225b9c5a310992dc6273862b0bb52dbe17a83c507412db6414830696d71b7c4264b6990860fc44494b678e922d961dc888496c712842cc4b61908a1ac25afc49716bb138c23b4b5b80d2230449a88e096b323840344b578692213a5aac2ed10312d4e23584670e65215e41e884d10a21b7c1a48aa690ab215c3fd885496a3123435b4b4f8ab6157400b4b4d842e1b425a5c6df1072213a5a4c8250dca213a5a3c82710a12d160f4832496832d045a1cb2110a12d064138ab2967f1b7c3728ae70cc22b9259ecb3d15462a9c36f884d104e2a6259ecb3d14f20d2442a8851104e2cca59ecb3d069229d436f884d104e29aa59ec85510a21b7c4138ab6967707dc34c4b3994b61b7c52f4b2f965e2cb2598c35514d12cbe5978b3103ee2cde5348b3586be28ba599cab70dbe2aea598cb2f069a0d240fb8a32965f0cec1908b2d965629a41aa8a4a96570d0c1a48a4e96532c9c57c8b030db22c42593cb2715e61b7c57b4b278db61b945804b25958e16ac5724b2196422c8e5918aaf0b562aca591c5b10b4e2b12590cabd159e16945764b1f909a2c7641288271569) (ReplayFast.packedGroup 6 0x20bc4464e1b8f3222aa70cc8231c2f21bc6814e158b622142709c81f09d22e041cd85e29c230d0c5a54e0f90de221a706c74913e5382e2aa8b929c1321c44434e078e922232702c8711105380e38488609c032e4c4e54d1390e6344a6ffc3491875307e4398c1e9bfb1c3c3fb4dfb90e637e61d8888a9bef27ec3cc87f49beb208c2d78c289be7082c19a4df18e92220a6f7c7bf0e6537b617a83a09bd71cf44414de9811e022436b84d29bcf0ee46f2c82f110d378e3b986570d6137861ee83309bbf1c544e74ddd85ca0c1a20dc41b0c8d376e36d884e9bb336a44104dd79066077c5f14dd583be1a026e9c5bd191137462d88bd69aff21d46bf4dcf8e7a19ea6e6c08f0112372e25086fd0b7213426e4c5b910cd371e41385b116d537162d98da49b8702dc1854dc185ca20626dfc8311b7b077c1834dbb8586108a6dcc1df0cfd36de32888189b6b1ddc3ba89f713f636ce3348732917f209c2da88be9b63014c02786009b5f369c34c4dad80a224fc0e081fa9b571c244314da98022004c3394da788f215aa6d2c1a30c8d368e238846b09993686047808900de260c029893f0956122c2664bc7930624fc3358bc69b3f2e4c4eb4d9d83be0c2a5c9c8491725366e1058d99858608ca6cbc48d0995365641a85a51a19364e2d3854d107615fa6c8c5a91b19363e0568d6a9b1b20d46864d8b85861f2a6acc9fb0842194c6ac867c9b131dc43f94d878e8619f26c2c70f13fd360e2a6856a9b03070c4104d7f8eea22426bec5a313c627bc6b585f1140d35ee2b081429af312342664d778ca61cfc33e4d758ee2228a6b9c675163d35c62f888829adf0db44314d6d9056220a6b5c54d0add35a61a789d69acf1b9442a4d6585da358e2a688189ac3023c04486d709992dde4128b769abf179c2b74d5d89da178a6acc743140d355e04680890dae1ba412d89ce9aab0f846194d539062278a6a2c4ed0bc134e630788909a1320ac6a14be18a9a17c42b7442193f6194c0e88d45140635546a989df17c2355c4e781df13a6108417a8325015a16e44f385bf1a12272a210c65303a2355c4e781df13a610842df89ca8843277c4e789db084202b42dc89e71a130d746af80d713ad10860e8808b01120c9419482e30752275c1a283df06660cc40678227023e10846ae89ca97c3351450189fb1aaa354c4ef8be113a60dbc4e589d706da273c42f885d1ab2279c06b8d0908f234e26afc5a301fe35760d189ee9a1327ec68486530cea02345038ce5105627fc373867a9ab335142dc8a0297c3217c42e833b03a2194c046808903be273c1bb825513ae272c10282e5066a0cc406b83dd07ce279c50589e3114e189c5f089ea9aa735145018d5306e60da44e781df13a5354e6aa8d45140607444fd86531aae273c6a986d70dce35744314d5393f607443298d45140635546ab89cf03be274c63c89db10fa356443188af13de282c6a98d5d916627fa6a9c7751122183c6a94d5993f607443298d45140635546ab867500a60144503876d0dfa35145018859139e35544fd8653011e02344fb8d5913fe1fd43b886b31ab7082c4eb4d5993ee1d0c4e786530ee61acc11387ca9aaf0234044825104b6081436b87110dfe27fc5c289f69aab351450189d71092354e2dc89e69aa320946a7c8391a9d35162d18d449a9f1b6c4264d4d8692275a6a4c7810d6535160e88d49139e352c6a24d499a92352e41e89d69a9320940468089109a1b5c12d8d47867621426a2c8250dd221326a1c86f1a7d35061ef83329a7f1d0c4424d3d84161ada69dc2f705f2005a684c08f011a1cf439f8d089a73278c2a685a3011e022442f84cd13ae123442485809a6f260449e807f015e02d45bd4d3590fa2d52699c8250ca61cfc372867a918324d44604d31811e02243808d2f89421332696c1a308552e1e5c380689a57180c3234d29891a1602693c0d70b013496047808d00a601443cf87218eda1fca38fc0d7066913d6172833289ab1c8438f84f509a9348e0cd83e50851308605b8c209a430eac2124d1f9072214a68ec2050d65346e2a785e70ad5234e469804c9a330d0c4924d178686275a68ac3a9110d344e1d888869a230cec6144d0f8802115a686c54d1a1702dc2b748bf86c2214245ec8bf117934263fc89fe9a0f0ee44434d05816e0c22681c741110530762ac8c1c8f1f01a43c788e7124624b2680c65319ff1d0c33d43d588ce140424543d387aa016c1e94cfd8ca2194c5818797161533ee436888699f3028c0754cf78a16141c34a4cf584361b42679c7a319e3086c3664cef9146229c2028bca997712a465d4ced802a129c36586d10f460872675c5b9158933a6286848a99cf1e8c3fb4ce580a2014c047876d0ff1338e4b5896719c3198434c4cdf8b3612d42d04cdd8302063422b4cdb88061e9c4544cd98f4a335e2a287f699ab127c3654cd3875220741914cd186be2152667c35f109d2f4e3d18bd2999b1be43664ccb890a1a62664c82906aa30a2663c877121533160f48cc3842a095a660c1bd064132fe43c8894997b12742cf4cbb8f421b2a65cc829124932de414884e996b1b5c4274cb38ee22242658c5a310a932be41e884e995b18143234cab891a1b52654c2050661329e1f88c32994b168c4284ca38dd2213a650c3e71125327e375884e993b0dbc4314c9b8cd2)) (q (ReplayFast.packedGroup 6 0x6140d74f29955e30dc78d8abd13c6267c1958ab70e0229ac41e8f030942255c7a482cd1e513d0e3b887751e853d2e3348ab89e93114c22c8f37079206040d74c3792ae267c557832b156e12843808f2b14d630dc6e48abd1e0620f45b9cb730b393d0e64d8ab89e57206c5a68b4e986f30dc1668aaf06562adc38084a114d63d0c55e8f03107a3ca67948f2a9e8f081419a4f29933e278c4ab85bb007e039c26884cf00fa141c292848b0ab6166261bcaaf06562adc3808a6b133e278c4ab8c371582210c79b8a171b923ca27a2c70109421144792881d103e1b4465d85a10432061403e4f438e02372279bc701094216ec01f825b04b213440de8219169e16742cc80e70a4a01f261bcaaf06562adc535899f13c6255c4578abd1e0620f47958701094216ec01f825b04b206f410c8b4f186e226c2cc432b955e29ac4238f3706553d06423820f0cb61aca79fc3a907920f1c55f806110da151c442873d0ff13cf678c83a09e371c542dc886886570cac50b8a6b108e3c6c794cabd1e063ca261bcb8b186e22aa799c271073d3c961d08f1908a13c7e24c859c86572ad47928aaf12ae16ec01f8f1f157e3c3455e8f3314d6211c557899f13c60cac56088a70c5e2d245dc8343059a29441e284529e3f16ec01f812714d6211c34f899f089e111c79c8abd1e063c7c389825904b606f411182ab109e0d0c5288f3b85ea0e7a78fc5bb007e3ce455e8abb116a049c0d5812502c229ac4238b49068629445b780bf1e3e05142ac859a9e731c544334f2594d6211c5578f251e6f1c3477e8a511b923cda5b6c1d116d93cde55e8f031e413cd65ca8f2f890a1a52792ca6b108e3c6c55e8f031e563cbc55a8f2515823c6c55e8957007e2afc1958f3395760b64389845304b609641e283c7037a0802195ca6b10da0caa797ca6b1e362af478188471e5e3caa728c2fd1ca13cbe55a8f1b157a3c0c3288aaf133e255c2dd803f01ca3cbc55d82d90e26096c12c81d1037a005c24c84cf08f21a02195c777108e224c5a4832b1de53cbe55a8f251e363cba798c4990b3131862dd8c6096fb211c4cf895710ea21dc55c8ab116fa156441082f51e453cbe3e188b49e4b2abc5358f1b157a211c4cf89e31e4a2294453862f17720aa43d3845315760f145288f2d86862d22792cf1b1e4a2af2795ca171e530d3c4274f259e4a29aa78fc6271e3e06b40a24f278c4e22aa792c8b115762afc3a48f030ca2211c33e81d118f23c8e5288f218686213a78fc8b1157629ac4cf89e30c5e01f41668c6b16913c762ac88209e373c3c5574c618eee22443018599091a318278cc17f02b206ba78bcb2110993c5638888629e271c2c4314f118e922212787c7151b913c3638a88689e17139423b4f098aaa2ac2783c9e312ae11441d483c9078e2afc44280610e7a151c3f94f058ed21fe2781c82510523c0655a8eff94a23bf60fb8c789df704d41d04ef989121a5277bc3a7073e05745cd4c6b86760d0c52883c508a11da63b28c6a8ecf1d9c02f87689bb302a46ec4ef5868629aa779c651107e1ddc3594ef18dce362a777cb6911263bb61f08a689dd73bac421884915a53bae536884114fd3ba65338849150920ee41d883d14d93b9e583884115913b96330840f893e1b42206c40f00ee1032771c3f90c422252770c2af04e93b7e2d28d829c9b20e47264edd864a0c840b380c69db7211c76cc65710313b5e54783ad15493b5601386989da7206c34a8697004e07ac5a74ed18cae1aca767c2ed1d9b0f7c1984ecb8e2235ba764c1eb0d2d3b1e418856a9d8b0bb4761c84717453b0642386b09d7f22b475c4c53806a314a75ec7a7080e229275dc2cf0f4e1fda75cc5b918893ade381869c9d6b15642ee4eb385ce0b945334eb1906a20cc55a4bb980fa2ee431888a69d5f26fc03e4ead831a1682755c55510313aa62ee85df08e613b2753c6510ca62bfa69ac8491a693a960ef867c91bf24cc46f4ea388ce13b2750c6051d293a7e2d38bd69d3b22ac4518e9b880222ea74cc83b1ba1037e03480df11ca24ac4774e9785ce0c1a74ac8450af93a4e1728ba89d2322b44304e8f8ee23a32739c86f1ce53a364368d389d1721b44414e8985861f4a6cbc08f0112365a743c6d90cf534ee49f89831a75369e34a854d0b4a369a742c82d1be13a0e1cd88209d0316b46d24e7f875a222273ec82d110539ee307877510ea21044484e798346109273bc87916d12f960ef8be49ceb22bc4324e738e86220a738c8b3189939be39885e29cdb21b46f34e6b90ca219c38788b89cd335444fb4e6790723742732c0130142357272bc8231cad398e43a88929cc31cc41d24e5f8e620e9a72ec1f704a1396e05381429b8f20e46e34e598f52228a72bc5a31cab20e44264e53927e260c69d88209ca302841d04e4f85fe2082726c6db104a213a725c9f70f0227ea724c5551b6d391e37e88609c8b1b6441f8c609b6b1dc46da4e43811e023439e87430fe61e5c4fd4e41842e1b3271fc771112538f637886cc9c771ddc5e74e398aaa18142d5857c9c6f0bd44104e358de61a52719c2f9104138c630488909c5f19840fb86f50d3138b61f088928ac7004400a85629c570ccc5d8833091c7238c0344e298f022242713c3f111293896412867c9c470f741994e218aaa18142bf4e1f802605046ae4e1d8772) (q (ReplayFast.packedGroup 6 0x210c55987c506561b5c6e488d59d1a2aba3e2c32b0dae267c4f189570ee223543e282d905a62aec7b88abd16661b944528ab5158219843ba8ab91f220f2403084890ebe1a527c8c66118e23bdc13882d3059a3e1c1d08faf0d9e1d7c11f806111c3056422a47c5865623543b886d711c20f244f18957078e01847bc8abb0f8a0f145288abf105e0ea44528fa89ea72abc7898f6d1ea53d3636686cb040a12847b38aae91c3255c4cf832b0dae1dc446a845306e62af41b888a51582238463889e31e7931c640e8f4c91c31dc436b8ab716661e0436d87f115721d6455a48d586561b5c7d18abb05b222c44598ac1157a2afc411886d18e2110422387711e0d1e1e4368f930f0e01a4470893511aa3e443a38745009931c67d18abb15662afc4598abd11622b0416c877106561b5c535899f13c6255c6388ab90f022adc7d98fad0fe63eec7b482191f2e0e7c40e8faa9f77096401f8f25103a1b327d6c2d90a8a3eb27d9c82310863ee27d6c4511f5a20741d08f2502fe00fc03e821904b13eb67d582190d9e12dc12c4c719f462aec4588ac1157e22cc55e882314d6210c55982d90ee20cac36b899f13c6255c6388ab71f663e647d68fb986760dc47dbca171f6b16dc4284fad8cd211440ac8fad07453ece3348c371f5b09bc7d54c719f462aec4588ac111662af416c832b0dae1b6c6388ab49f471dc41958fa3059a11147ce8ac10eee1dd455b8ab90cd23eb27d8c48508ed3ebe3348c3704e23e1c36782370d2d3eb636b899f13c6255c7d5c6cd0d963da47c3c49f09363e1a7d1c32b0f8a1dc47d183a9078a111c5288abf105e31ac7d4cf6315813e9e244869c9f4b1d7c39985010d2931ae3e1832b0dae29ac4578abd16661b946358ab50cc21b2c2508aaf164230a27d1c7711f3a2b043bb8775156e2ae47d0c6691f3a1f0c45a832b0dae267c4f1895706e6114436686cb04323e7e24f849b00fa2e540bf83a09f3b1f0c19586d7133e278c4ab88af157a2ccc3728ab51156198436686cb0432127c24d807d172a3e6e0c583a09f331d6c3ae806091bf237c0344f97850a09d27cac1950c993e4e2fb83c1110d3e46442888307820efc2fa804c9f1f0a8414f83309f1b0fe47c5c615112902ce05983c106113e1e03e8b951f0d3e260df839e9f0f3e041d048db809a248c46d4f858c323e0e2aa857c9f0304ec00b4f7f90de3df63a088849ef717a45584f798fe2142c3fb4f01905620bc7804f77830a11627b3c2e51092035c7b34f759e4a114412c82fb1e32088c15583a29ee71c2c4334f718ee22294560877718362ada7b7c2cd05a608fc368881d1ea319a43368f509e7f278c4ab8f3e9ec721b4442432b94d60cac19d8373157a0dc450b83651ec62942460c8c100053cf679e84569ec720a441e8ab30b6e214a79ac5e91c2d31c63b8899f13c6255c3c08ab90cc61d6439a82690fe609bc2a3854500c201f40988f35074130de638839e922324c44884b7384de0e7a195ca6b0656212461b8a1716e62af478185af069e214a5b9cb7318bd3d4e5358a1708a60f1452883411d6211640ca83a901ae1c547a98f5b1ec530de5b98a6b065621242bb8c371edb1c547b5c5bf10d13ca638a8f549e2306fc1004e8f807e047a5b9cb7314d60cac42485771e223ca455a8e8f186d3da60e381c5073d3a3e16c8abb089e22bc7b28ac1157e2acc50b8f691d1d3d6640e86630cce3d4613a839e9d1f1c344248f4b156e198474786cc9e9721243bb8e8c9e533c445b98a6b065621242bb8f511e523d2c7ac4f4f8ee212343654f4b85b22aec2278849115e2b0455f8ab31e9e2adc7b28a171ed23a343b887751e961b327b4c0d71092081411b8c7914a20b947b3c34106693d9601f85bf024d3d7e4388f478bd2220a788ca6b065621242bb8f111dfa29447af83a9157e20bc7ac82e50e1a212443385bf142e035c1a08f47105e0b947b082529ec70b9412d8f6183a20c1a7afca6b1e223bf4528832b109215dc2288195186e0b94386884910ce168c2df8a1701ae0d0419a820504b23d6e01c81029e2329ac19588490aee2ad47a88f5b07522afc7888f589ebb035c50b4f11956a3d4445788b315822aec4368f109eb72ad47a88a6b065621242bb8f5908a22ad47948f5114d60cac4cf89e312ae22bc4598f5515822aec78c8f4f156e3d6c2288f191e4a0e8c40e881f172a219c24d84c50da21b2c23b82190a5a1cbc3de4f5b956a255c12d825903a206f46bb8ab907462dbc13482009eb33c5c55e4f21957221bc4424b7394d62dcc77e8a510e1a0cac4248abf105e3c844cf857714d6212445788b310ce2b0455d8ab30b7e183c07682fd014a320c6bf8ab896e72dcc222899f065615dc72880f1030e2dbc52880ed156a3d447948a6b10923d54790cf2115793d365ca849b0d952dce55a8f29065615dc7a68ac11eb20cac7a88a6b10922dca7accab51ea2267c4598abb157e21b43a48f5501de06042288f57875222127aac5bf10cd3d4e2d188669ea320ac55f4f4f8eee212455f8e8d15653d36535832b109215dc4578c369e5329ac19588490aee1c5461bcabd1e063c5a5b9cabd0aee3c5a195ca6b155e0cac55b870116e63bf46e48a51157a0d0c7818cae96e7255c4cf8aaf06562adc25087011e5629ac61b8f1b157a3c0c41e8f2916e53d2622984590792) (ReplayFast.packedGroup 6 0x21b45e748d5956e0cac53584011582210c1ee88b315762afc434c7770f8b21b444944c186e622cc789432b972a2ee421e82cd05b20f145288abf105e29ac17283c713c6255c1e48061075234fc5b684c106561b5c3e28ab51e26122455e8b43068621a429887bd0ebe3d8434e4869891219843688241046e33723e2cbb905b22aec5ca843d078a294455f882f075234fc5b684c10f8a0cac36b8a6b0dca1d2455e88691566235456087a91e412ee65ca83c514a22afc4178d3f06561b5c78d8abd16862b045dc8ab50dca3cfc55d4bb99a7e2db478d8b95078e278c4ab83c900c22afc1e28a5106561b5c5dc8371142e29ac55e8343107a20bc72884a11ee9394624486610da208e41218cdd8d3a142c2664bb99a7e11645b68f1b16862b045ca8a6b157a20f455f83c90f8a0cac36b899f13c6255c77f84a11e6e3cac0d78f49030216825a1cb95078a29445358abd068620f455f882f1a7e2db4260899f13c61ecc3da8bb916852e5669f8b6d09820cac36b899f13c6255c60d8abd1ca2337416c82cd047e091c55d86e5156a3b4c33086d11dca126c3de8b9507423c941cf4ed3859a1ecc03e88a71ede062c7c382fb074133762608b6d1a7e115c19586d7183629ac728833b06ca294466e8ed31575337655e8829133e278c4ab8bd319ba061478284a11e561682769cd3f13c60cac36b8b6d18362af4260899f12ae1b947698ab49ca313045b68d3f08a60b3419586d718362af416c8abb0dca2ad4169899f13c6255c77d4d3f96da130419586d713c6255c72883a9079211041e38abf1e0201847b88d3f156a19842448f3d0fae1a5279ecabb157e0ea445a87a91efe2ae269fcabd0dca2aec458879715822ae44368d3e9ca329ac7b88abd107a39444588ac1157e2acc4118fb9157a278c4cf8b6d09822f4c16c8a6b107a1f1422881ab03023d1477f4efb9e7a3bea792c7250f5609c434e807d090a3e0277dc6611df63c943b087250ebe1eac7d583a29e0b2af441e8b429ca33dc445a895713c6267c19586d709822db47b88abd15761b9455a8f051ca20b4c16687a91e7a3c963308efb1e4a338279ec66103d608dc7c386d09e0b2acc5358f71157a0cac55d86e5156a31ac41e837106ca285c52885b71869394622888b50cc21ecc3d487b500fa3e7c0bf86d10746085c7cb8efa9a8700fc09448d5908616e446a4b6d86561b5c4f18957156e2db472883a9078a0f241e38a51157e01846a18abd16661b6c16c85471e0a2ad26a1c82f0dae0dcc79e8abb05b2151c3fc87630eb62ad46a18ab89e7b1b647898ab49ca32db45358ab7108e0cac7288abd16661b6c16c8ab508a631ac1b88365142e29444148fa89da7114c1b88f3d103a114c1b884571e323cf41d182fb055e3bec3928f969ca30dcc22982d91f452db65358ab709820cac36b89e312ae3dc455e8b330db61f5c55a8c6b1ca20ea41e283c9078e294403082e509122db2728c7c506563dc455e8b33157e22c45608a6b156e211c36d8ab51dfe13043eb86d7133e278c4ab8ed31df6207433386630cca0e7c00b82af1ca21f0429985310b413bee34a86971df612240fa806098e31c9434b46cf8c322242260c4c10f8a0cac36b8a6b157e1b3c16c8abb18e22294560884318362af43728ab50cc2315c77f46cf8d9e2afc1e28a51105e0f1c4f18957079201841d484c106561b5c7bc8abb18e22294560886d1e362af43728ab50cc2122434a873d11093c6e1b98f1b1ea531c655d8abf09820cac5358ab716662af41b988a51e362b045578f4b15651b3e260832b0dae267c4f189571e9a0b6416682d315763e8c63883a1073e306c55e86e5156a19847c88275042e07ac3678ce1093e12247d5c07d026201827d1cabb06562adc59986d9157a2ad47cec3731e253d36260832b0dae29ac4cf89e312ae114c1b9837106ca2af4528883d10523d346388f3c9eeb2abc7a8c5af10a13d36229833b08ae1b5c55b8b330db61fc455a8f7515653c96244876a9e0f122467044c192ae267c19586d71e0e31c4260844505a60b344f18f511f553c1e53584c1088a0b6455d8f9d1582210c22587c506561b5c5998abd1b922afc77fc8d515653bee34a8697090a07ac5ca8efb002d31ae19d83431dfd13067b88abd06561b5c4f1895718d62b0426083c90882111c1e38abf1e0601844368f07157a3c945608abf10da0ea436b8abb0dca2ad47d186611f493c9636b89e312ae2adc59986db0a8e2ad43b487f289833dc455e84c11e4a2acc535883d06561b5c4cf89e312ae3d341b88365142e29447d6c5b719013d36638839f074211447dd8fad02b2086410b87f31f323e5a792c4c11ee22af419586d714d62aec3728ab50cc23c941b88365142e3d345284fab8d9a08647d54fa99f6a2aca792cf71157a0cac55d86e5156a3c942604fa183ea1a5a792c957133e0cac36b8c71073e278c7d08f251f7600fc10c821704b607d413a44c194d63dc455e883d157e2acc4118fb9104629ac1958ab70db62ad477e8a51068611445598b33107a1b5c4cf89e312ae3dd43f985471f5213040fa881d00c206b47924f7593c6255c3b481ad1f6d130622887f31f5207d403081ad1eea130434a4fa984b6130434e4c6b9ee22af44588abb157e3e74411844718d52db65b6869c9f473df455c4f71915e2b0455f837314d6)))) (q (q (ReplayFast.packedGroup 6 0x2b142d78a1c9f4719bc33880169f3f21c44398a869f270b741458f9184fe1cd27c6c5ab0b6e28627c3c93f0b56262a7c0c9010bd224fa7bac8731a26220c3a48a589ee32bb456785ad144d3dbe52b8a530b5629827b6c05d02853d96012802306513d8601b80350da915e62bc83349ea31ccc4dd876e935f06fc4d74f158cc61cd434b81cb135d3c460ef8be699db0c94191828d03f9310e37e8866938f0b9c1a88dbc93870f7c1a28422937f13a423b49bb8e660a1439d49b7908e26aa4d9c1a306ba10aa4d7c28103f526ae17683df068a2e8a4d3c5ad1725268e0ee8be2933f16947a849978cd633b24c9c83f1885263e4118f42802f25cc00b498b92b6265a4c3c9571325260e4a9898e92f7252c4c5495f92f6261a49fc963130524de4bb8936926b25fc49a493392de24ca498c947126124ae4a0892a924725ac491491992ce2462486c9431219241e4a789069203257c480407d927e01f247ec93f11f900c6010803093370094788493b85463c52020c021008100660408018807b020401e40198052006201ec029007901f649d807c801f003c03e400d801a01f2005c00b00f9005e4dd8016932f268c00b4993933e005a4c7c99b002d262e4c98016930f270c00b49839356005a49bc9bf002d24d64e38016926726dc00b4931931e005a495c987002d248e4d98016923326bc00b490d9316005a483c997002d24064d3801691fb260c00b407380e6005a038c071002d00de01b8016806b00d400b40318062005a03ac075002d00ce0198016809b24340264003921a000a47bc90d11ed234648688d080d3248c03448d992562362463c92b118d231649888c491f724c447e48eb926223aa467c931119d239e49a891891cb24d447d42f392660bca46ec9331201220649b888085e7241c179406991ce01a246cc8e500d1013646e804c91af235c02648c791b20132001c8c700052316462800297b319c45ec4e2b908e38aa791c34f1e453d4e3a48d6c9ea320b45f04ced801e33b25fac84517e92ec60158bb0975b00b45d64dd9814e3762732c5611cc9387e2b08e1e99df00dc6774b6790562d9a5e6c86f179902ce41780b29e9b210c7c64ee390863b8a7a5c82f1f253d263318fa49d1b21047464ce5811a33927a2c879194d310e32b8c429e8720dc4274f3f86ee3db2779c6d91de53cf61bb8f649a2720bc6894dd78dba375a67ac8b119b533ce3368cf2999319b467a4bdb8b5633225eac03717b5038601580e0858f02141634bd18cd22f42162c0850589069604181a4834f020c0d341e5803a07920f1c01d03c5084e0168212892700bc2494495805e1252240c01f090114f6043853c807719b45ea4019803200ea29fc0870a7d00f600c803c8177006c05d4f3790da2d92795c7091b913c461408f109e4b0da463c4f15811a3c5277ec3651df933a60138ce899f300cc67c44ab806e12aa2a4c08f0a91031601180c48193008c06440c78046031a065c02301950b7604682dc85b7023416d42e1811a0b820d9c08b036501060188040836b022c0da41af811606ba5e5c037179503ae01980ea81df00cc07740ed806603b2110c0350441087601a821c81e300cc07840cd8046033216fc08d05bd080e01282028363022c0d8421f806a087a111c0350445122e013848a8403009410041fd804a07f20ffc02503fd07ee01281fa9e33022c78c4ea38a023a8a1eac02707a93c8e41e8f509e430cdc1998205102e34a43694f1b83d207cc13a4f1584fe0b7a782c6630ebe1a5a781c1a306a61092780c16b0c023bfe02f83da9df700fc0934ee596962ada769c4e70bb53376372884c99af139c39c4bd38a82132a5bfc6250bb523561ee889286570cac4cf89e307fa0ffc03e88d519ba2dfc16c8bd30df6335a5bfcb7f1565304625486d496ff304455d8abf157a0cac2008ac107ba21b45e7832b08022b044368a6b1086267c4f183fd07fe01f43b8877516fd337666e8ab29ca30dcc78a4cdd99ba2afa69fc4e70e6533761958a6b08022b0442183dd10da224c55b832b14d610045608843133e278c1fe83ff00fa1dc43c08b7f95720f744cf895718662254557860916fd31ae29985250fed31864148b4a982323541b98c5e96fb0f743e248d5865610045608b7d157e21b455988d50df6278c4cf83ff086210e41fe807d07ba304465d8b4e98230cac2008ac110da1bec4f1899f07fe2f4c4ab881d0cd219b43358017065629ac2008ac11086267c4f183fd07fe01f41ee85450fe63e5c1d2814118222ac25becab315760cac46a8a6b08022b044cf89e307fa0ffc03e83dd16f92ee627386690f561cca5cacb93142d2df6421849f0e023d0c44b8e630c1e2ae455786690f56315a5a7cc33155d2356195843514d61004560899f13c60ff41ff807d07ba2adc46a8abd1e062d3c55a8c6b172a2afc4368ab3157a210c5be4b9590862ccc4274b4f8656235455b8a6b08022b04421899f13c60ff41ff807d07ba2d3c55f886d17292dfe55884e7183a0e640a08b7e972b2acc55e8b7d8a8a2f3c61988950ee21e0455786030c122ae424e8ab116db139c29a4b4f95762adc19584011582235455e86db086a3c0c53588431e462adc46a8abd0db60cac21a8f03086229ac2008ac11086267c4ab82f518f20c8c0f48b4b1aa20d3c5908a17169e02fc5be8c609687) (ReplayFast.packedGroup 6 0x447e8148894a237446c56a511da1ea1a5a88dcab30bda344a88cc1772232423a81cd05b219a191c46f814f207144668818ab1075f17a4689417782ee0ebc560511382fa18345ac43af82ee2acc0bb908f22260ebc51a5117801a24321d7c3831f860eba5a7c00d126d0ebe884829b06a20d5c54c8a1720922d3a14dc99d13c225547a588950c26185468985f5075e230c14d8b58a213255c4f183b1157a0d648548ab510a2263c2db8b210dae1b8c3758a170ab22adc8848abaa22b1c1434b511382ee4412888c74917c5411e461904716b1443e331869aa21b1e04581510587e229aa823c613219a313c2fa90470c9505de847817722062bc22bac1730c8d05de84783831f8644148818575112a0b9c1d88177070d15d62ba829b91260b9c1d8829b070915d651d89a912c227b42ba833f14e115d62ba88df1a2617e42fd83af11a5442e5768a3b13de258c4c7885116821b5c37186eb0b6a15645738aeb143a442633090d51976315c07380e5132e1e8c0068032a20f154c058856ea20b4414847461f8c3e319a882c3f114e2440e2f88d12a19b184c866447b91be11ec5ac51018b6230b2847d08f14c543fe52f877714b543f652e877514bd43ee3308696a1f30fc452550f78df2315a23dc8d308f62302847d08f15dd43d6330866315ce43ce3c08ae8a1df1c143f850e195d61dd4574508f957e291c58d90e1211e28a2876c3e11e05423e876908f162d43a684b8d0b0aa2154c460508f90f2423c86f90e903be2bec8778c14a1e311e434c50ef90f21c0c3788b13188e2c12876c5b3190143ae0e28272a1c3291c8708359162e439e19d8c98a1c321e45238e15162e438455583e1138e2bec87390e998662b42873c5bd10c229f437889b71609438670a90e1162d439653e8c0f866622540678c0ea1c721e461950e190f24124568860f112a437e1f88a7c9e070eac78150dd8b7e380a86dc54d15a5436655683df14fd435e30790b8a1ab16ec250859ca1a702040428234a1a30a6414f822c88f7154423d856aa19f16ec2cd50cd989e190a865c1950c8d43263348734a18f16e472350c58eee2a8a861caa50eea2a9a74bc37514210ebe1d781db1d2d43062df8e46a17f16e426950bd8e06218a85dc67104ce1cd285cc54d0afd42de0c28456a16b003c0058034a15f19843ac90aea167198c3b0869aa1631984857c6ef0d2d42b629d87c8a15735fc4ff50a983be3a5a853cd7f162142962958ea2a14716c48198850a09b295c52a8609209942863cb86caa13f1dd473b509d953e26dc538509b8de21c0c84ccae70eee2baa84bc5f30bde230a84ac3591c29159e40985670d01424e0de821ca1231ddc73b508f85ce0d5c6e1508d816e3672845c5e70a9e342a824c5bd2091342e2d98d0aa11340cc427508793ea26c45c350858346040a841c359109d420634c8695051e07ea83fc2c3136541f61058d48a0f729fc4db8aaca0f31fbc83bc5370c8541d64268b0aa0e715c4185847903a23382838c54d0af941be6428a9ea0db1c0c34b506b86ea21aa834c33f1745419e1f88332a0cb198437886caa0c7198434a506187ea0fcc5c3505f8dee218a82ecfd314f9416e04380830c9541663298818a0af2b94563860515ad21fe43f8ae093d727ac007800b001a2402001c4810006244a82ac6510ca62adc3d48ab8a0a72b044208aaea0a32104561504f95fa2104563504d9fa6292a825cfd314e541261ba8864a08f0694822c8c711e9410e2f7904188fe15aa81fca550c0a294a81ecab315621814557503b95961ea4564503991e6069281bc14f0add40d681a835f06aa28b281aca3306b2293a819d033069a0d645255033945a0d0c517503186b221424e3c3ab138d40be43c8877150d40b643c8fd8a05340a48158ad50c322b12815c6090c1e2b0a814caf115a618145714fd99dda3f62813c2630e6d409657685e915bd408e3178631001d4086292852f09a1407e7f784710b3940761ef83ad0845406e51986e7154d40661388ef6a02f14ec29c8b86a02b35445645013897a130c3f9501181ae160a807d00f145e0d8c508500f869e0d34506500d88ce1782805ca770e8629ca804c84d106e20f453f500783160512802cafd0dd22922801c2af0566073a800c21b0da93ffe1388f990e693ff67cc87329ff701ec2958ff98e7626ec1394ff78df21b2a7fac87310de2a3a7f9c83b10993fc6297852b08ed3fbe01b80330b393fb60c780ee9fd714bc2554fe990e221bc56d4d498cae20fc6a44fe795d217a456d4fe59fb23bb47e9883f14e93f8e1f083f114d13bb644a8fd31dd93f6e7ed8fe1961e1d0c57e4fdf9fa629e46bf8a769fbb062c0a14fdb961e3f5457e4cff9d4e33fa7ecca811216299a7ebc93312323f56329867a9f5f3ebc584874315ed3b560128ed49fa7210c7134fd195fa29245838a7f0ca2211c69e4fcf8a661efc7e6c0770c753f2e012802306493f26338863785ee2082319c63700f218ca7e3c07500e218ea7e2c7dd0fca1cca7e1c87310da2a5a7e0c66f10413e36407857e9ee33e347b84fbf831e03c27dec66b0d952f0e5e18ae89f771b9c3758af89f730bdc41081c306413ede191832905ee07f27d9cfb3145e0d1c5064fb386ba0d145084faf8e821d2457a4fab95ca16dc50f4fa995ca17a456b4fa59436035c5374f8d9f1a)) (q (ReplayFast.packedGroup 6 0x476e40e80270012001c0028025183e241c17a89311bce0ee4436888d12fe1cf4456869b002e1d244b3438992ae0014003800912be20b44b185f1103a009c0128389115e22cc4bf801710da220c8e9c73d0e921a6c4b3438992ae0014003800912be258c8e983a90712251c2f8882d05ea253c8ecc873110d0e264b18957000a001c004895f23a60ea44a5895b06020bfc1c8838923b625fc45391d90c060dd48eb892aa3b720b42f88cfaa3b3252c40f895712c6256c01180210012016400288a7114a180c7df853323ae250408f81ab00fa18d43d88d44a3a7252c4ad802300420024003800523b224c417f91d312fe100445388a50c063efc29991d712820dd408f845303560aa403e51d986d23d928e9c95b0c1e252c003800506020bfc8eb894106ea474c078818107fe11528ebc5a523ab15345c951d38c1e17c42d2802300420dd4865811ea3a3207c0d8817f237e17728e7c7ab1ff147365c9892aa397062420551c9868e0b8c0048007000a03fc19980b707be251c17a8906a38f0d1c8e2c8491751470e0c188a6a383047c8dfc185036146f61b78c98a05b183c81651bb90460d8c6144b618ee62d828dcc755077622328dbc7610ebe01828dac20b0cb20cd406d88c4a36721142c051b18e1e134a8d7c46f0a4612aa8d6c48f09222d6a6f9c0d71be546ae3ac87ee997f15342d48cbea353119425551a787420a0c1d34f979bda0e941568f96a34b07dc34b51a390560ee41a881df233946863738fd4a2e720cc8b9519f877a0674215519d8cfa466e40a8306a33307dc3b0875f06420c940b38060a32f21cc5c48a88a14327bc006800b127d195632a82e910312de60ec8b78922f19a485044938ca21b6441f87770d6221b43bb883f112214740178893232e05f436c86510e9220ac8b887c911be232448d89170cf6147422f84f70926183c29e5197853a3bca8cac83507620c228c9c36718f1464631787b31155463e4579048a31b061c0754f4b8cd619b449940b39e962044059518b8e1a462601f84ce970b195c5c24ff9903a3fe28c3c00d001e00ca30ec61d18cd42a61ac90a8a30b1e5c3665183819e42e28c0c2d70fe945fe3728a3ca2fb16d4640517b8e921f4a8bcc77722e145de1a98d04a2eb153451a48e987e2311a311c8e90c4545ce0ef8d76a09721e48255171810e02143e8516f805e00ac2c0516d91be232c00c516b846a08c414b82c69b730134490474b88fe1d2c6dc51698ca62ed2851c6612145452e1ac8351155143e61d58dba997f02dc2b8417782ee452c52b915521f232fc4598a4f183e17c452851658dee219a8b1c35d209932fe8aa914b14ca21e44e8898d128a295c52f8cbf0c2a184c8b2916322cf1dfc44951658c26185443c89d1131a25141f9916391be45868ae915f11a617d43a78882a2bf17dc1da8886997f452c65f8a64a2bb0ecc8adc751110903d685c80f51ad543e68aa914b14ca295c87c8cbf0c1e294c530915b145a1ba43718a5914b619848518771168532fe87c8cbea2b7298452b8dd114a145662d88a50a2af08cc118827b058d45568a58a62a2a71bc434b515186ba068c214514f84163102103c65b040e1aca89ad1350e69453681a884ea2970a6c8a58af122062b028a5c29b163545268728a2aa26f190c0ba864ca23b14ec27e87c8a12b153c2b5415583420554323429b82ee425414d8a3b15de44dc4598a9f10f20f8444983510762221439e89c717ce2b940e88703223944de14d909515de21e4575913711261dd4574877715ce19a43b883b110f2221439e874915ca1cd484d9134a26f0a6c1f88a70a1cb16fc648429ba1ca0a6c89b514586a6449214dd0e5228a440c43c8a6b067e0a6a8a3c7090d2d45161f88d13228717c453545578aae15f280bc087202d45063788866a1cb4394523513d824a049c0b081b0a1cb425443c82e702ee44f455583e106a23c0c514913f0c12183c5708ad10ab216f4872513f87c232fa89ecc430c1e2b444598b1310f2437c44987710eea1ddc5868b050cd2417637e8c56988721e482e44958b7e310a231c46309293bb643c8eeca27715645b1c5b916c544e63278818a253148c2a4511b9fba1782884d1290bb5425684a9109157a440c576510b8eb21a52884d0950762442451d835921522b9488d910b1565442684a910906b244de8818a34a213425488491011469442684a9101075e44245585135935e1a5a899c5f3017235aa898cb0b0ca62be2822c6470c8605c40d2853b208944be0678332a25b19c44104cab840a32aa895c18b015544a60c585e091eb069446c88f4818b056c04d80c4a12b425457750a38de6315a84ad095148a428c51a5095957e425458b508f810e020c3264f1587ea0fcc5ac417782ee423c1c18fc314ca3c5452851278eaa268a833c2ed20cd41361f091249e2b3c5482651218696292a78aca572242292c1f88a610be2224c44a888711060ecc1da8f14a24340cc8905125875a39e2890d0f922422252891c9d30016003c0068930a243295c8908a610be2221c1da83b3110643e44498f1594ae183c52985590c26185439e89d1131a25143b8912316b2230c3a9874f0e8a296452f8a5d0e06198c78a8820a2471dc43c687890efe296c52e8a5f0cd21bdc62b5121a202295a88cc5ab15a53dee2f88f7a82ef05dc84791192235) (q (ReplayFast.packedGroup 6 0xf141cf517d91063e2e0048007000a17942ed8f809dab0aa416e4ec187ba180c4554ca590f20fd47c54be9904e35aa27cc4f709f2360a0abc15702a635aa3ecc98b0c4e24021c4c009000e00141c4893712be2fa448382f51262252c41e83430fb12fa6439896317d200240038005071224dc4118c6311051f660048007000a1f6400b8389126e207401380251692259c34c86d712ae209c4274be98012001c00287d9002e2074013802523a51f664b18be9194a1f6490f8009000e00141c48937116e3b5490a884d06763b0276ac009000e00141c489370b62261a5f4c009000e00141c489370fb222c44a9894b0692257c4b18ca517d138b6137873498c7002400380050be2261a5f4d101130d1f660048007000a0e2449b8c630fb103ee0ca80cf004600842d180fb024225023ecc7d917d20cec90f8009000e00141c48937103a213c90a86d71daa259c4ab86db0b4e25ac87b898a8fb32fa419d8009000e00141c489370fb225fc41b917d2429376e43c8e2c8fb32fa419d921f0012001c0028389126e207401380250f3e248c41c87d90d36376c4b347d980120014003879f12460e2449b8839243e20743ea87d91daa259c36d8853004e00842d184d2a43f00240038005071224dc90ec82312bd45f68be8956a4371e5c87b52158012001c0028389126e20744288855104a1b5c76a896697d3001c0048005130e2fa4652c009000e00141c4893718c720f44bd4be9a42a329400380050012318c4988389126e485c7608009000e00141c48be9126d486630085da9b3b00840128d9c9d8300240038005071224dc40e8021004a1b5c76a89670dd23b0290bc34312f532960048007000a318c4988953194a0ee44af51f39052328a8e1c19103160e8a652c007000a0024631893112a60e2449b835510520b8c6528d051255329600380050012318c4988953194a25fc90a8389126e0d544148055004600848f992171316486408f91bf238606c290cc58f01ce484c45152178012001c0028389185224da8f9c055004600848f952158012001c0028389126e45f62d88962994b00240038005071224dc1aa8829106e45f44a0897b0012001c0028389126e20dc1f38ca5004600840948195084948464138f6586922492631c009000e001463189869d83250c6cec2d904b5318e0048007000a0e2449b8d9d12fe0bd44a788791eca257c1d4882318c5382e2f889629b3b36740048007000a0e2449b894b1eca0ea402a80230042382c760862f0c62258c03e87a7114a100c4a991bf069239e44a0811f0b1e482a760ce0b129600240038005071224dc40f881d114e228c3b8879f0f4e1e943cc892300fa25bc0c686570b36168424684b91daa259c36d8ec09c1736740048007000a0e2449b894b107a0b8c011802112b6382c45388a30f4e1e9403e8405030606344a9811f06922ea44954e0b92b636744a58f6500aa008c01080051f7e382c9088941023e46fc21788a524271e9c3d2807ca42300240038005071224dc41e82e301ae0d3c1994e0b8c06256c0048007000a0e2449b8023004218b40c28f871202047c7054d9d92960bd44a78009000e00141c4893707ba0fc44bf88a5114e257c3cf87a70f4a1e64411892300fa25bc318862d0cae256c48085551a690e266ce894707123d941d482f5129e255c0048007000a257c416887318c747944b14389871216e4631520f8d963b1636887a30439318e6ce894712960bd44a7836912a60f7c0048007000a0db4486833b241e318c4b986f71d8a248a631c009000a001c6ce894706de24ac4b1836912a6068c4a582f5129e0f7c1b6890d0676318a907c38910c236744a3894b05ea253c1b4895307be0024003800506da24341b7892b06760b8c40f920f115a257c4bf8fc3181f210c607520f92c600240038005002e483616191509b3b002400380051b3a257a905c05500460084094812501ce06c2904c25704b60a9416f430f83be0c3a903c20b108e1aca902c37710c9480e161822c9b3b255c41a8009000e00146ce86d70e121c5437e870f12ce2434491801703be4442900c86d1be147fe3bb87caa3f347e400b4d9d8712367419d8dc89b3b207476a89670712255c41a82e30012001c00285b910ce367405b91ff128136764ab883505c6002400380051b3a255c41a82e306e6254c1dc8308a3ff0dd41bb8953121a47f61dc8dbc9b3b367448649c38586270a8fdc6fd12d547e6249892296c3195c5b051f78a9a47d62d48b92a33b077c373919ca3e704a40928181036147c60048007000a1b5c37886f70dfe259c00b9173121947be013802100b2133c89484d2a3db16fc0904e0b9c1624aa8f5c6fd0d990e261c4805500b218028f4c8af1305479e20088af114d47962f88886a3bf1d2400b51db8be2002400380050e223a1400b51c9905a36fe2f88c1e8713255c00280070012257c416896312b62074013802512960e244a991db239225048f38931067a0ee48ef89731b7e259c38186989b7f0b8c0048007000a36fc43183771b7a24326dfc009000e00143888dbf1219477e4ab85f123be259c3a491e4a3cf015c02a82f506de0f5c7b251e5905a478e1dc888ca3c311fc23e8b7aa39321242d280d7034647228edc963000a001c004895f0712254c4ab882d0be2476a8efc81d004e00948eec7090d31) (ReplayFast.packedGroup 6 0x161c410862f00fa001400480070c4e401c4a5830112a6008c010920b0242033c2cb8957106a164c41e884712ee25ac1bb8661121a259c4b789c7129d25be1c4805700aa101c3ecc3db0741164e0028009000e489c31389630fb220d4317807d00aa401c4a5805912a60e242c98d41120e101c91983a712de19cc15782ab0da61b5c8f88dd1126d3506172833d1a81164e0028009000e489c313890112960b9491d4587804600842c38593024148ee0048007000a193c3308663124625bc423887b1031489e02c805503623cb44a0894b12a60c0402b8009000e00144af83db244e48ec2d185bd1bfe24da91dcf2d1282008c0108121019e01644a9896312960b9419e89570be2379c4028332a47317c46f3522780b2254c4a5838900ae0024003800507ba0f7c483839f244e22aa91bc26f0e7548d615a8412a46709bc20383a6a46317b4736494390920b9419e83e501ba0cca114c2b9040a008401286d7045209544a14d21867a0f7c6905227855e01f43d78274a4471dd47315215929621242bb82e500b2254c19e83890012001c00280cf01e2061c199818d07be0e8448351fb8dfe219a8fcc47d118947be4388de69e5b252c172805912a60cf40048007000a257c4c38d9d877220bc682431f855e0e9a02cc005000e002402c895e861f02dc1874059800e001400489871e5a25dc02c897f063e002400280070b4636744b391fb125616cc4b150398dfa47e26cec027004200943849038863f258c0038005001200947968977063e24ac4a58d9d12ce01644bf8027004224e44c587090b7240e634e84d310c21f9c8f749398c1e475a18fcd9d12ce001c0028009004a0c7c79689771e4a24c4417805912fe21b44a58843082e24e407989630be248542de895b0a9a183c7a68c3307ee40e42b752159e5a25dc1ba800500460084092812903563cac0784d9d9e5a25dc02c897f1b3a25048fdc3750012001c00285bf1c16005c8f7849323f5382e459870f10d536764a58007000a0024012831f1e5a25dc792893100b225fc911896b1b3a48544864d9d905e21b40048007000a0dcc37f8d9d002e1d247058882a44b20bc4425223892625cc90a894306e61c446ce5215816e20bc5f24f2d863e0e2401180251e5a251c1e28326a2b708743664fb5843a1b52796c94b00b225fc7968009000e0014486915b12ce009c0128fb50dae1b8c912515b8dd23ed61a188291086213a0bdc84307f20ccc0bd88949e5b3cb46318fb4a2730efc8ad4c6398c6258a7dacf2d00b225fc4a58963227248542db89410e263ed290ac343108630b289cc86d068620a44218009000e001400b8b4912ce009c012870d1bd61a727dac3711b393cb60048007000a257a671c83521150c7e002800700120c7c4af49098bf2220a18fc94f0012001c0028963063e24c46318d12863f01644bf894b10860e240118009000e00140128f2d064a24dc19d836710463ed4495405992960e240118009000e00140128059063e257c48483dd113e1004201840500fa338c4a38f8b864a10b41934ce3800a0024003862b120218bc4ad8555109214bc4a7887305da20bc6718f8b126644e47fd4f8b85da2064198864f0cae081436a896a9f0f0d0c8804909800a001c004895f00b2252c7c38937107a489c4118f8b1162242400b51db9a2a0e827c5c05911493e1e45788a499c7338c4b1431f80b20c7c4a54ce386760d0c19f89771286218c7ce895723b6259a18fc8a3000e0014004831f126222bc458895f126e005c417883d244e2426671884e8aeb18442ba431f8712008c0128325064e488c21688a880b3252c7c5831f00b200240038005242a24dc4848f87107a00240038005244e48be616895e9213251c20286312446229a1e1c8c712120f0a911c389004600941928d2f88820c9a02cc94b0012001c0028f8b063e485449b883d080a01e402c83431052488c4c58631114e22c400b8549109e009c01086d70dbe34bc4b552238012001c002894b1f160c7c90a893700ee008401292230dae338c4b9879f1246088c371894305b20952671c6d7004e009437286df19c54896670896aa447001c0048005242a24dc2bb8f8710520d0c41e8852a43f18b42ed5215880a00240038005115e229c3018631031e06144b1895b242a269c49551738dce45ca90ac02300420dd408f517d816e4652796c38900460094912431f92963e2c796854b1002203c202807700f20e240048007000a229c458895f002e45f449182230f760c7c6418966a2fb002402c87a912de13b43a0917c9e5b002400380050c5a18c490f431f901220040048007000a22bc49b922912860c7c7968930863f0e240118021004a0d9418f844504a13e2e4a5922300f61e9c15787b10f6a4854004805909da3e2c0048007000a1f644c3522d81ae24aa915c54b10411f660048007000a153c2a687d8a453211c1a68c9ea447252c02b800700fa1e94299852d0f661ebc13a8f8b242b00240038005124625bc90a9222a44f0e2419d83431f96251a911c009000e00144af88470cae0e24011802510de488c4bb8ed9105e251c912c3690649488e4238823103148560048007000a0bb490a8401120d3e2e4b78009000e001400b88010a96257c7c58e16a4431004453521f920215544ad521587120024003800505da0b94483894723a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1cca940c75f090e1ccc2988476a4ff0b643f845799092205c2bc527d907e398a93dc013018d49e61388738a4e30c94190816724e149de17a832124eb0f2c1e68060a4e70bdc333832506421a5c34c81670a1e49c61488060a1a31b5c4fb86630d2e1a643ac919916020bdc17c848521a149be464892ea4db1b948044b998ce21c8c1478b991ded49ae20387b1115549a637f8c00a4cf0db41b78040a4cb0104266526386d23a5c6c88a4aa4c3199c34d525f8ac2157c4bd525d8a2205ac030519ba3361a0292dc6fb24b3086436651279056449a92bc8b324ae11540d48060a4af22cc16b8452a4ab126c36852538c62494620288a6a49f1ed420188a4a49b22bc60d524b93ae0034005800f12f54926332866712f5491e41188870c7b18f42124ecd95562a547668a7c92530be433482f71ec20bd47fc850508ce11b436586d5043a38bc37d876e8eaf01344948756a48b272c006800f001624aa921c2e5109220cc6db524185ca0cf4198523f834217cc32351af89a646bc26740c9813e03228cdc7ff233548f63b98a5ca47728b452d8a4b149e26dc5265187864a027c76e455785822e1a22fc45f0aad00160029186a36f00148db5199800a466285ac00521693ffe0028ffea033001480c4073800a01ca7e3c0051f8d3ff60028ffc80e300140384033800a00ca03ac00500e900d600280349fdf00147f74037800a00da7b0c0051ec1407e002901e8ed300143b44ef7800a3bda7ccc0051f313b760028edc97bb00145ee4061800a01825cdc005173543a64c0807f127a0ede05b81a303b20edc08290e9119a00f2917c81f1b621782913c16b02be0e8a367c8770d9d485628084eaa4270a2416f50d1800a207401a80370dae1b7c868520b82ba050a8f6c6eb0dca24340fb8918a1af0a0413950d18da2248a803c83d069a21427e5c343195d39761b28e5c9e5b19a43d486d49e430cec42a4ea186460c9c1b681fc9cf3183c3214b7988fe11f45bc4b7b8b0214742bf49a397c6268c5bd4e09841243443594b7b83aa2dea185c2e512f507660ec82e9061503fe06b80fe9a5b1c444354ca98cd21eb47164c638f52229229ec2c31de23a244d9851b0a7930a630c8d7e876f0edc0f08304857f17946f340fd81fa10a20eec2bf03ba08b24e3c833138d309e41c885092ff124c00b497788aa11443f688b492d715544b549738be23a124b5c6190afd259e0d180fe92c717c476f49578be2255a4adc6fd0999255e6ce88171a150fae1f58b8692a721dc613494b8aaa3a824a3c8af10c525062f88d82924b210486b47d98be239b21c4c54d0b010a762ed82978a661cca0bac7af0c5622aa0b9c17302ea22520ddc2a705bd06e61d8888481f722ac3ee88a680b3169c6144057907e05da013c2c30dc21f2a012c873110900861aa8b4b002d001e14e8006801306ec0dc8306800f0a5c21140058012001c002894b0fb2009c2d18021126e20f491740238c9a146429f40218fb200844a3805912a60e240118009000e00140128325064e0db41b783a9121a24ac02b8017058634b44b1405780ae25fc02c895312960f9c0048005000e00844a3838900460094192836f12560c9c1d487d901f5015e0138389004600940108947064a217402c89531296015c0048007000a24941ee83df120e229475e88a724261e6413a818b074d24960048005000e00844a3838900460094192836f12560c9c1d487d900b2254c07dce7912c501f64248f20804f252c013883d108e210c4bb896b12fe01f44b988ad18a101f6013894b107a25dc0028009000e00844a3838900460094192836d121a0dbc4958963064e0ea402c907f12a5009e0028007001200844a3802712be200c4088389004600941938c631a29009e010894700b2254c4a58389004e008c0048007000a009407d83dd07be0f9c483897f064e0ea44af8c6312ae20b4443888d00fa21bc39e8967221e24ca03ec3a9071200240038005110e22347038d0910e21cf44b9893312021e64455862d0c5601f4919826f0bae1cda07dc0fb0fb300844a3838906763f2a114c82d0bda382207dc021128e01644a98389004600240038005004a03ec4bb8325064e258c1b783a91cf224aa07dc94b06660cc4010894700b2254c1c48023004a0c9c1d48425084603ec11488548b0f153c2f6856e80ab0b9419e8ca88043016418080050012001c8038907124a1f647968941004600848f6858712b60c0402c805700aa0f6c90a47d98712015c02a81b1030605fc3ec51f1876e076c183427b876e0c1c13d8422924b252c2c3895b1092258c0048007000a24dc2d5805912a620a449250078012001c002898712c6002400380052206257a690c8731bcd249619e88508b0f3cb44a0805912a6252c19e8009000e00144ab88350b0e168c2de8925126d25be3cc88ba8b0f016479689410b0e039c4a9894b0602008c0108009000e00140908195030605fc69089070712015c02a87d8929f21dc304890a8b0f002400380050b0e261a2c9c6fb0d99161e02c89531296161c4bf8f2d067a164c02c89531296161c4bf83e7108601540d88f2d12820b9419e8023004244bc0904593906a210c4a08009000e00142d185bd10a224da2c3cf2d128201640028009000e252c4a9833d0b0e168c2de8cb9126d161e1c48f2d1282016402a81b1244e) (ReplayFast.packedGroup 6 0x95412c81d106ee370c4e54b7593ae210c7008b751405380670090e913960ddc2de8c3d1cad43a670089e313ae0d1c4f785b31062089487487150b7230044e94e0193c6275c4f789e70c1e15342d28e0106ee16fc944529d8dfe088c1284ba990862ea294dc82310994a661dc82e506114a5e0be8baca52709cc8ecc7bf0e6942ae44a8e6982f215fa733c82d077a39862fd88869cbb21b444a4e57811602240278129024e02640654557857a155a725c75105821f2a723c82d1b05391637888629c1b104c0e283a69bd3157c4104db9868e0b946984b918ac22e426d0c5610abe031c47e8d9f83e20c9a6b0c873075a22126acc81f0aba147e06383268a33146428f87c89a630f9c5d44d1189d2176a613c46910412f1e41288508e43066432346c59aa2280a238c471095501fe5038db100fd10860a083a480ff01fc50189ef084214f62d889e28843278c36280ad0a7a01fc5018823103601b4035806f00a61084331866509da176c2c389ea884310844f785f10d8a02b403f8a031046014c94a8de90ade202458f46c593de01fc5018823103a278c2f886c513961c8419d835b06c2274c4ef8323078a0ea48ec89da8e4301fc50189ef13c616c461d89d68d8b022c21089ef13c601fc50185b110460224094812106761b145e38c2713ed1b1621089ef00fe280c0728d1113cd10862d184210cce01fc501866113ee20e44118851011a022403689d704460d341a48343139e277c72e89d28d8707dc386825a8843168c03f8a0313e610843348e68819b0474066468b8e9227fa210c68b13e601fc50188230c9e27ec2108d868d1727cc03f8a03011e023404480510dae1b9436d86e913fe27dc4e786690cda35646cf8ce50fe61b1412c825504020d9445b453d80fe280c411864f00d601bc0298721141621b429e868b13e61b0c33489fb08421d0c33e86e9139e18ec94a8d308d8701fc5018721141621b429e85a30d1639a44f9468b80fe280c50588370c06224433086631c9514f603f8a030e42282c41b86031ac227ec8558d610e42023c046806d00de1b0c4f986610e0a1a2c29e46c393de358403f8a030e42282c41b805100a619d43b687c100fe280c047808d01121b5c36d87f309a21b0c4fb4d618e42282c4f7866913ee198c4f9807f14061b6c41b87c19ba2278a390c05100a61c8439e8d9f1b421a2c3b6866f1b7238346b087c09c1b023c044806f00a612ac94a84ca9b731c846cf8da113ee1a2c03f8a0313e61b6c72b468b811e022433287050d161334269858d1fd5368602880530ed6198c3b74d9f80a2014c33486610ed9356633486611a491c866ac89ff0e421be44fb86d713de278c03f8e67140536166dc853e9afb247429f4d5993c635642f889ee9ac301b4035806f0c4e27ac2f489ee9ab301fc50188231c2e27ec3318e0d0f8133764118cdc8f8319bc33888fd00fe280c411881d103601b4035806f110622344388873075227ac4ed81411cc21782390c08f011a1fcc44d87f880ff206c047808900d601bc0298db100fe1c844f986610cc6199433389fb09da23f42dc870913c612ac4f784cd0d161f044ff8d590c6a17840a089db10fa281c2f88cfe9ab31c844f986610cc627ec384808f01121994037807f0b7212ac266868b0f8227fc6d8881b13c627bc02984ed00da01ac2ed89eb10f6179c5038cff8e8239f24d1c5ed110526064168d70927b1e0474647c1811e0234036806f0fe61fe445687c08e431c8449e89ff0cea01fc047808900a64a542dc870f19fd1c864c086d70cea01fc047808900a64a5439085b919fd1c8636b893d13fe19d433487210d863582390c08f011a01440298720927b19d403f808f011a0224029893d0dae1b6437389f7139e37342df89e71396278c94a8831099a35f436380b704b20db44e9493d8f8624f44c089f7140e124c50589e70cea023c0448053252a268c67fcda108e213324d1c07f13c627bc2a685bf1396168c6d8881b00da01ac03788591b3e180c30288a313d61eec39685da930301fc33489e31062356249ec5b900fd247e42e885904b501fe03f89e28d7b1d2433d46b5905633fa29ec7c10fe501fe047808900a6391c94a807f236227fa03fd29300a6391c94a89f31b0a023c04484d309961b5c42d87150d7a123423889cf13ee391450588af13be281c4f786b51d121dcc29d89fb0ce223f404889cf13e620c440e864f130201fc49e867d0cf6375c0ea847d13a623144d18ced123e0ef405f853d13954a56235848a9c8b023c04484d309961af42468e4513ed4a4e72389f30e92281a948c3e7112d391e723882d140d391e33186611b0a023c046806d00de391c4ff88ad0e06281c50587c10fe627bc39e928f8be23a2a723ce4713dd3a960a085e09c8f198c4fd8a071ab717c470b46b58c9e1b846ad86b49b0b21843848a071b0a282c62289ff13e6124c72389f69b0b21847528d849bef023c046873d0e8637da752c8610e12281c4f7886513e61d2475289d306d20db41b789df139e272c161928f0ee222941ee91509d4b27cc50388610dae377c3a4882b0c9e3a92687c08d0116343a947c9f306d20db44ef8ef1139d4a3622c840107b14a2e7b4821c973b02945ce4d11904616ac2bb8d112513022c044806b250f04a4093809901e14a1626891a909a54a0e255847108da)) (q (ReplayFast.packedGroup 6 0x3496138873499cb20446f049d393a6280c3b68a0b0cea1b5c36d86e513ee27fc69288b10f32275c4ef883d2541274e5018ce50dae1b944e94ce59406354c36289cb0eda282c046808b140e343c6bb8d4d19ca0d9c6fe4d4d9a9a277a5fdc55917f535366a6853d10a935de037806d00d6448c68b8d531aed365e046808b00a2013c946845a9aef32bc4eb4d378022032a4e9c9d313fd343e3b68a0b0e9237dc4ff4ce5878a343a613c79916a322c448fc40111491b1648f89ff0eda282c36288ad0e1e274e3b68a0b0cea023c04687f70f323392362c9e313de16cc61386c513ed247e61389f70ca2281c3a486d9105619ec23c911103a21f0c03f808f01122d4469b89df117635dc41089d3139e247c38a84d2923f0234044891e93a7077c4e982f513ae26dc4ed4d77984e27dc36c8a070e9220ac88886510cf62d443e18d37117635dc0378d971b9b11bc2554d97984e27dc36c8a070e9220ac88886510cf62d443e18d37117635dc4f389df08f20744047808900da01ac0378e552246375c4e78dcd040a133442284790ca221646cb4e55908a02340448e55139e0db412d825110b208146cbcd970d6d39564f781a3011e0224161835d1caa216c2664e55903e0c84721c3a9085535de23c81d101e601fc04780890b72132c269849910b61c544e781df13a634ec410855d1db934de5a88c2713ee281c36c882b13de1db450588af1a6d2d4661389f7140e1b6441589ef16a234de50185b71ca92d4661389f70ca2281c3a486d9105619ec88881d100da01ac0378b512246375c6bb89ce96a3309c4fb8651140e1d2436c882b0cf611e4888808f0112317c4e7912703aa34dc4eb88470416390c5a884ca9c8711e461389f7011e02242d185b910be279c26689e301ae12342a691b29a6f20ac4f788650b4616e44f389e308fe11f42f88d371ad5317e1b68c5e9bfb116c4ed83a9004935de62f8d771b9b0234044871504a935de23c8c27011e0224036806f0446091400a88610b7212ac2664d69802235a26abc5b71aa1309e4f78c271406355c38086f9139e27fc1b18d469ad306f476e4d678aba156c47e4d57984e280c3b68a0b01e619d44f78d691f5a1e7c6b34c278eda282c6138d571bfa275a613c2e30dfa19d403f808f0112014c72184cd184e122a6abcdcd13ce355c4eb8d770e3d423600a848a9c87278c6e689e70a9a27bc2d989d71aee035c7214fad80fe023c04480530d96315c24d85c10916134a75ac2e506691e5693787949acf351c4ff4d5793ae355c3b68a0b1bfa01fc1028bc713fe27bc06b89e713c637342d98d671405355e3b68a0b1bfa355a721c48d094216044f34dfd868e0d2c1a789df139e49345014d579aee08144f789e30b6637f46ab8a029bfb278c03f8dcd0dfa279c368854d1a5135de424883d1d6a279a6abc07f0eda282c5e389ff13de351e2db8d66999b1b944128d76978f1e7c666476d80de01b40358bc7224637f4501883713de3eb44e587c1178e37f4501876d13be19d402886d70dd2273c1b890e91aad2f1e4f18dfd140627bc2d88825106e281c2f88053009e18043b689df011a022c5e383c51a8e37f450189ef106e21b4036806b00de0f745a18c33112a1dc44f386030c1227ac2ac85dd073237f4501882500fe3a2c739873d0e6a27ea5e3ca0713de37f4501882510da17c43b689df111e0234045806d00d610545e3833b1a2a11425e3c9ef1bfa280c2d88837178d351e6a384509bfb278c4f788311bfa27dc5038e43251d37f65038dfd107e20c43b689df00da01ac037849313fe22cc951833b06d20dcc1ba912313ae273c4e582e521194a8e436808d0116235422c4dfd8eda277c047808d0ee21ddc4ff88b31bf94a7e4368972a513210430790708a7b14f44f748cd919a0062874d2a704013ad66e68a029ca71944359495786a6255a721c74913fe1bdc72149258b4a2492700c35f16e936c641981769947210c32886dd177d2dd64128ca28edb275c1f38417111e023c0468a0710da1db45ba87491c0227fa5bac76d140e21b45ba89cf13ae210c1f384171b6227ec6da89ff1126223c047808d0ee21e043f987f513ee1bdc45b4db58eea3bc26d8c06b00da01bc4f789d7140e253c4f5876d10da2dd44e7807f1ca627fc6d88ef10ee236d439a84e9253e323c48589e70c063ad2729c9d7140e1db443683e7082e223c047808d1c03394c3f987f50e1e22da3b6ca0710da275c5ba89cf068a210c1f3867500a2014c3b7876d1ca638049448a029c03275c39e8f3713a60f9c4368e5300d601b4415888f082e104c047808d1bfa01ac036806f13de1cf44a789eb10da380417b888507520eb479989da9ca7210c71f4e01a5521f5c7008db100fe013c00984e90bb61cec2f08e831fb9380603f8e5296eb275c33a89ef00fe023c046808900da01ac028806f00a62dd44ff90e90ee24a8c50187110fe61db470089d306da096495382231252253c4f592ab90424aa62b0855f11f9380642183e71c014a9e046808904b606f412c52a584b609640de8200a54743a43b88b7513fe275c42192a186924a2294fc06b009e4a7c008827102854a7e036805111fa05041395289904a27bc03f884f10a21b6c2d589f721ee279a68ecd1d039d43a64eb884307ce224c4368a069c0320cc4f1808d01120cf41729241040a) (q (ReplayFast.packedGroup 6 0x21247c6501192d2421a777c8791ddd32564218c949d2721247494f87907a3e1a6cec3531b39400641791389f9720a47e54ffb905644427e9c35123e1195641986549e9721cc8af4dc3905646e23a5c6e70e9534ee439915c8b5f16bc8dd45679062159a685c8351a15345e2998ffa99ab21248084cb99036407a629c6dd224d2fa64158e72940f1e0493e4a038f46496a4ffc5a717d1254e42089528b0f20b42c3496b908225aa02cc82700b1076641981d88c3b21dc30e49f7906a441a4f9c66d200127be43c8fd293cf19c493c49e3855643aa4efc1bf21ad275e050918c939f19a47a54523899e148c26949cb809e0034005800f12451b0e3a48d608a7b0d44788408f809e0034005800f1305022666a806e80ff013c3d98bd500da1b42037c04f0016003c0068f6080db013c629406b801a42d2028cabf16362494568404f811e105c037806d00d60224891805113e6013c384870d0e0a1bcc501903513fe31844fb404f940e023c037806d00d60224891805113e601fc027882f07721cf434b81d11bba275a047c06f00da01ac04491230a7a023c4e5834113ad023e29e833b00a227cc04790e5140514f6037806d00d60224891805113e6023c50189e3106a1c244ef807f0a7a0dd44eb89cb05ca281c027873d0d2e07446e1453d811e279c501408f93c601bc036806b0112448c68b89d713de16c4037806d00d6022465c9122811b16c442a4089811e280c29e80891a76273a044c53d067601444f9808d01121b0a69dc34d13ad279e02889f30e12281c7958d3b13cd41ae17683349b4f0fc46204d67834603fa29ec9e313ae023c501883d0a7a2d1a69dcda713c5023e02889f30e12278c04789e71b4e281a047c05113e61c2404780890b72134c2428d3b00fe281c027873d0d2e07c46b388208a7b01444f989ef0a7a280c4f185a50b66279c4e5836f1e55369e02889f313de01fc027882d0be21cf46d35031802207c476e4fad905e0ee46eec33d1bb939561f38dfb841649026fbc2fb104136b630485e90c8536863a28b869b2f11cc2754d77905240c22c1c60f0b05343641a8dc29417004c0a1439b905a4a3a045c70317e1014e4368c8e809f282c4f7808b00a6278c41685f1009e01444f9807f00da01ac03788831ebe223440289eb07520e6c6868a0306de36844104d0da20227ba1cdc05113e601fc1cd4a0b93de022c02989e3105a17c402889f300fe01b4035806f06763d7c44689eb07520e6e19081f12555022e4f1882d13de17c4036806b00de448c0458df707360cec4f1882d13de17c47458a0b115e365a1cdc06f00da01ac8918d171405022e045880513c620b46b889ee8117278c4f7808b0b6616946d689e6811735dc501806f00da01ac891805313c620b44f785f100fe37ec4f38d0d1ad63b7c4e580ad08f23954410806f00da01ac89189e3105a15841cd805113e601fc045808900d60dd44ef89d701e20ee41728121060e217c72bc1d10d3139564f3805113e627bc03f808b011201b4035806f13d63884067811f02420ddc42f90811bfb158c4104dfb80de01b4035912300a6278c41689ef0be201fc6d6922b1a1536b66bb8a0300de01b4035912313c620b44f785f1139616f46fe8e569aef278c4f7882d0be2220c4f789e3100a4402029c9e313de01b4035806f00a6280c2d88d77224636f44eb4d7793c627bc41685f11aed276e43981b880a7278c41689ef0be201b4035806f00a60bf417c89db1bf6448a029c9e3105a27bc2f880531aef0bd44ed89fb90e6220a47ec3ad1385014e02989e300da01ac03791231b5a23f44e580b713de16cc2f8805113e601fc2b6847923b923f6037806d00d6448c4f1882d13de17c46fb83750737013c065808b011201ac4fd405393c620b44f785f100a6013c300805113e61c2c72a88fd0736220a4fdce571aee047a1cdc06f00da01ac40f89ef00a227cc03f886d10de21c44398a0b13f627ac4ed84e9245e176c4eb839b0c06189c39d89e71136475c78983771395395602889f3011a02240f581c704a9377e3098c669b7b0d0c61d41b9905e06e26a9c37710cd352e41188829a1f0f9c92047c1838e08723b6c1c7104115e62bc8b928d8b1ddc746468b916641aa028c7c11b7a1b144e58e5506de219c6ef8e550f821db45058d0f115e277c45689ff1b7a1b144e5836f10ce1b5c0458089024e19d402880530ede1a2c6a58d5300fe023c0378ef10ee21bf44fb86510ee619ec4fd8479099620842ca92829cab1db450587c11a1e281c4f789e30be222bc4ef868b1aa601b4035806f23c6448a687ca070f8236f4037806d00d6343c891868b1aa61b144e589ef13c6395c2f88dfd86ea37de8f189de9a1f1f0436291bd13951a2e3458d0f140d1a2e3e0876d141622b43458a069a971f043b68a0b1a96281c3a48d0f115a27fa6a5cd4b05ea276c3b68a0b0f82354c36289cb1b7a32244578a071ac2277a6dec6c5139616fc3e04d778b7a03c26a5c7c10eda282c5038d77115a22bc4ff89df0e92352a6bbca070f821b144e5876d1416343c6a589df06ea365a6a5c06f00da01ac89189d705c6354c33a8051067a0ee46a589db05f608046bb8dbd139d35de3e086c513960234044806d06ee4a7412d4d4b9aa635823e0ca031a961f026a6c5ab1c41274e0df81fc8f83274c50187c113dd) (ReplayFast.packedGroup 6 0x127c36a53bf83e20c929dec7b30f6a00129ddc1f924e21a6a811d0230ab616829dcc5b11abd4ede17c82f712694ed62a6884110314ece15282dca763101445248dd81860c8a3f6c82710da17c44438059083230ca13dc7ed0fca0a4a113c3d1079e0182109c5dd0bb604e42708060800f0ee40038423105e0c1c13d8227042623740f146ab90da0f9c42186ab112538ae40c86591c554ebe40d873b275b26ec4f153ab8abe158449153a991663ae29d3c555134d20e641c883d14e94e969d28a15069228429d2c361069e29a29d1cacf144e2b7c53d8aed274318144d3539f83d61a629cec82b11094e6e3af86f120ca1b3498d81c50e754e660f48320a72f39dc54253958082132a136c26d00194e4e31a88aaa7231ed4452538f873e0e942048144a71b0f241e38060a7171bcc044538990362f6439a82910a0a1dba9c3c81b0f6622ac29786d4a70b0ee47be538384ca0e7a9c0c33b109d4dfe415882f14b14df645288a7055e14cc005537b87324c8a9bcc33b064a40ca9bbc79b0f3a002a9bad3750cde19c448653758e661ce4157879b222d2fe62e18f9f17f14dce9b98a3d0dc62bca9b9c6db0dd228fa9b8cafb0dd2291a92bcaed0bce2b7a027c04f24ad4976027925ca4cf013c9335271809e49c293bc04f24ed49960279264a4e7013c93951b7809e46da8ccc04f23313ffe0278ffea033013c80c4ffd809e3ff2006c04f0019002e027800a801f013c0075023809e408a3b4c04f0ed13bde0278ef69f33013c7cc4cef809e33ba5eac04f17a92f760278bdc8083013c0204bcb809e2f2a030c04f00c12e6e0278b9aa6df09f41e14c69907231a29b6c6f90f424dae24f86d2a6d3013c035800b001e003401b86d2a6cf194436d867aa6cb0c940f480329b0f194c6c35363851a08029b0c6650cce24da5a7c04f001e2d3a757c04f0c5618b475742e99182230c1748fd2a6bf013c0fb91a50d32143c938535d962a0f9c553535b8b2e3fb29acca7104162b9a9abc6670cc2087a9aac7fb0ffa311a9a9c82f053532be1a48823195d4d462ae80eaa4eb013c93a534f82d60f5a7dbc291051e0ca26c2c0c306ce3eda0aac64302aa36129a6c04f0dfa133426485bf00814d2e2cc85a10b7603aa88bc04f001e445a9a4c5f114754d1e0fb8324a68b14b49a1c5590bc62fec2ed934182be4b0a5b5c83916d54cfe53a8a7114f6371c53c533d813203aa99dc407073e0abc4554f9b83223e6a6eac6dd0ca220cc6ea5339903a1b447de93378566087299ac83f112d4cce99785610abe257c4368934a663203c3078b92a65f4cbc58d887115c54cbe436887715c14cb6589886d16294cae39c8733055e09ca994c0ed03254c9e027800d0016003c48353258e661cdc3389323855a09ca990c3df24194c7e7468a62a63b183c6324d2d86e622cc696512b903a206c0c7912aa63714a423684eaa63300542728274a62f1bfc3664bed8e022fb298ac1eb20054c4e17e82fb12614c463da88aaa587061c961530f8e822972986c6ef0d994c2e37986cca61304e41d253078f022972982c713233923e61a78a4a91bb237447c4b57907a2d5a160c3bb0582108a61dcb2b18754c0e3d288a2a60300fc26552ff880a100c89152fd81d201c297dc18d01554be639e8e8aa0ef41dc3fb52f78bca3a2a97ac3771a854bce39785e2a5e3038c03852ef8926297a976c62d224503d607a8646a5d715342d2857ca5d3085c12b52e78b4a4a22972c5f117d12e6602784e909c204e40a08061173201ca971c86d18dd4b863c08ca2a5bf17b474552dd90da224296dce1714b94b6652682ed14954b5e28184eca5ab3d7c52a52d3953e2a9c5508a9925a317c46f852cf9516077c51852cd867a0d4451752cb831a102a964c5e30bb6057c0a152c780b61802962ca910e922a2a961c0a10285478e02788a723c6228a960ca4f1496283c52692bf868e4af61ef9124800b013c0058004a573194495c52bb8ca23a1a91eca5f247a296a95cc6b10dba1b645214f7b9ef62acc2f68ad4a56f03940658128a56b12cc25b8512a56709ac1cf52b1a55a178c2ed815f255f142430052ad8a4213fc2a452ab87aa178c2ed92a982be14343004967816e0d4c4b352a7836206cc0b0803f02494a8e0b383daa5431534921529d972628a2946c62f0f5e228a940c7b1114949f615a87ba9d270cf47495279948e3cfc514525b938e291a917c04f001a003c005895ea45712ac8f9c4cf09a2141c24551f1956a2aec5288b671531478e0c68bcaa37707443dc51b98bce342a8d6c03f04b546862f887491c39467601f8258a32b0acc035518d94d23674508406b809e01aa8becf7b110545865108d9d1545457e3a48dd6a2bb21cc8b0511190664442883c225220d0c3e1ab830ea2731cfc8d0502d882e40b214dc301053538a641f8e2889af19bc26b4d31868e34c2893c83512ad1ad638c86b49ff70d0474947b98db23fea3dbc04f02b601822ffc7b700f61ee22fec5fd00ba17fa823c86d208d411682d9044a2230d448ce5107911e05da875c7490f9543a64378cfe96f320ac35e401d803a2de286bc02f235942d61739194a05b210481640f58b5203d214dc88f053538a643a8e289fbf21e47ef44d789ae4a02698c8411a6142a6173917ca10f20948544cbf906a32fa80fc35923e523d604188f49f1b)))) (q (q (ReplayFast.packedGroup 6 0x2b947788a9ea8c72bdc55d8aeb0be23b1aa30cac5155e2b34565945f8be243a274dce9b1092211c5644e9b94da211453a4245848a1a44333862b05f601ec74d8c590e1a08840e7839928be177aa2ac5f11c3109163158245071a0f542ef42458c56100403c83dd0dae3a6c62c8717098e130c1229454a8bf14b44515455802a004424592ab00ba15640d880cb01e20484758cb2128aa3ac47f98a7b144e3fec567545d96ca220c54c945b8be22a7aa2cc58b14f621245675455a8aa2982122c1e905f60f5495585df10360e641908245039d515e2458507096214d2a2ac58b1496297c52c8b2b1691514e3b990eaa8a30d0c925544f975a0cc24bfc97f1231513603084e11ff9512e17a87350eb63e64a24d2752611511e1588412a88b061c05080f0a8872c142f68ad8a883017402f83d8a87f20bc0bb543d8b161b6c7294e158b163852a1dc5b115e134462af8d1087df0fb41f78b58a87307dc1b28328a86f08243c286b2a203162c88053f3801a4fcaa19c7491c49507e16c86fb04b1347e418867a907b209468f458b907a162aa0ec7f50fde0a8c13f870705b54f0e6c1856b0a9e2b0a668c483099a13fc23b483b80c2089c46e483983d24ba241bc70726bd1b1e3d488aa8b1720ec41b8a7f27861b1c2c58a6a8d8f18bc318924a8b1720dc53f883b10724f0c2c584a924961b1c2028cd0a7bb208417b82f9006d1b1e41c86c714f220dc53f87fb14fa50cc4554d479ab629da2c5c83714fe20ec41c858b0b32167c2ac8a6f1a8e039c9de8a712146507a6a3c83b106e29fc41c8cd114fa162c2cc855914de17b42ae859f0d8e29e43fd8d4701d5162e3638a79107620dc53f8a7d0ff620149ee8a730e9216ec2c58bfb134629ba2c5c83b0b161b1c53c8a7d27ba29cc3a487fb100a275ca0e8882a86b2074192541d8bca17b42ee8a6ea7bb168c3638a7910725074a1a93dd2803198410b9400a86b4f0c41c883714fe29f43638a790ff650c4a19c7a914ee356c53853dd945e403c9ee54318cc21b2c36a86f5043950762dd883aa83340cc42a4d47880a22ac3d4942299a329c441e86c714f24f0c41b8a7f107620e42508cd10e0250c436990a318ae5064539881b283a16840728a11274a351aa18c839107620f425093c3106e29fc3d9924b0c6250bca0e883b107220f425093c3106e29fc3d9924b0c6250bc6688a690d8e29e45f6821712f6408c0738a11274a50c46a38a72a86320dc41e8a7f278620e441d84a12046033c53585b1090a38bc4b38a4aa85f157407485a0a85b19a43d48c5699a320f453585b10d8e29e45348a2f0dd63342a15c1f3065150a60738004a78720dc41e8a7f10721ed43638a79107629f49e1874928514f0e41e883714fe20ec41c87b527863c9c5378a7114fa1fec7af5429a14629caa12c5b114d5508e70b8a76829f053c47a541f907a29f43638a790ff629cc9e7c7491ebd4f0e41b883d14fe20e43da86c714f220ec1ee82b1080629a49e18a2f09421b5440d941d279e29c29e1c2b1106e20f453f88390f6a4f0c41d54178cc21bd436653c389424f0a9e7d20d1422039486a46c7906e20f453f883b10721e7c3638a691162316c45293b10806492a658cbe914e51b1e41b883d14fe20e43cf883b0ff6505c9e786c70c4e50645388a6f055629f4a0f8cb11ebd507e2f4883d14e620e4334941e8d8f4f3c41b883d14fe20e43cf86c7284619b4a12542785620872a12c21d056222aaa11c83d107620dc53f883927f71e7c87b4cb18e7a1cd480546c7907a20e441b8a7f28464f3c363883b0f3e1bec10b93fb19625074a0286caa7f74f3c41c821704321beca1186c7107601ac9f18cbb10364feaa11c83d282e29cc41c883b0dae128448b8a7114ee29ac9728a7ca8430f5426654198c625062a0fcbe914ed5076336866b12f54f3e41e8839106e29fc3cf93cf28371be436953cf9076128441c46c7882e20dc41e8a7f10721e7c41d833b06aa0d7c9d28a4b145e1bec36386cd0da6206c40e866d280a02fc07280ab064a0c8c0f9815d279e22ac1c683d6a79f18c42c681b102451b1e41e835f145e0d545258417274a20dc53f883b1072086410b93cf1036207433586c712f602fc07280ab0b42062ca0cc62f00d54f3e41e835f145e20e410b82190df60d545258417274a20ec41b8a7f0f3e1b2c9f194051716039c2ae80bf05f2299c0558a7d075a04f49e74cb18aba03a4658859aa82f20ec41c8837107a29fca0ac79f2145504e2f48de6a71719849c5541194761bac575540f9162229aa06cde71545502e2428665210150261668250a80f1d04912536b8f664daa2c9c79f0b2542d605b8a81216a2aaaa02c4a7006d4fd69f893f4a807465436854018dea1b429ffc48521014ff633686d50f421e8c00653fb996216629fcc4a70da94fde15387f4a7eb064429982b527e7002c0078934a7e314cc0c882b500194fbe9e686d4a7db15742ad8934a7d71e843d18004a7d31fdc3f7828b05b54f9e3cf88b111514f96274932aa7c7129c254800b006d4f86007800b001a262a9efc3d1035d4f763758854a7b71bac51f53d9919600f29ebc169018d4f562f68e16a7a7096412b828705bd4f463d788aaa79f1fec4028f7b110d4f36336866b00654f2e02d81fca793307c54253c78be22aba9e2c28705b94f0e38086d2a783) (ReplayFast.packedGroup 6 0xd64a7e54ffa9f222d422d94cf067653fca80c823105a2af2a7fd4fd29e63972a7eca49160e31a458c54cd8c4e5332a7dc5df0266003403682ad039e207c2ed4eb1848a12fc25884c70986005423c848b07aa53c402e94ef00be00440068143056a177c3998eb10bc2156431d545394922c6c57e8b07161e2ab458a82c328a553e67e194f7a9822c6aa79d4f329eb20fc4218a74a9e7202c4048b07161e3b6c53f546ba8762b02a31d4bf16313ac600881430bbe003415382b507ba1b5c201889f0c4e17847df87f513e606c42a594630196080c09087151d61518ea3286d703d21c5c8de9462a8cb51ac57d8831157d518e7539463176b2bec5898bb51619518ea338ea71f5e518c33d8af5156a2bcc3b99464a9df53bca78c1910312177aa77c011001a01b40a182ad0bc2207c0e74db1a9da2a5457d8db114c553b69bf8177152e53ae5458a8d09262a42a74c1ed00c1539e0ad8142a9cb016c13b54e38b162132a64c89529791db63b686d4848b1b5ca6486670d22091429484e70a56451c26186f30e1a1c14a70c4112999537e161877329bb1d043e554db824a049c0b080caa997162ca658acea9b32a445538a5f15d63c0c51254cda99a533aa6bcabb0a9a2b32a67cb1716262afc5238a7d160a209c91454cd964252347f9c8231fe53a669ac8a3a882315642cc4245a9921a443339147048a532403c807b299a1bcc208866707ba1b5ca678e990c4a14cc399948aa9ab2a142a68a829d331bcc03d807900221b5ca6985df0286016c0ae8159096212fc386853505ba1dc45908ee7116a52d422d8e990676535458b8c7b162553567738fc31125534e2ac94d1898612c42cc54cf8e0a5322a66d4c90d22199c122807b00f2004431594c70bb6050c40f805b096212fc379870d0a6a1ebc13b9486a997162c4228b02a993091403d8079002a004424583d500ba050ca638414a8f351e455a54c78c56177aa62cb0f16361ad457e54c39d4e4dfca47c6810d6a29740ef8a409dcf523c7738ad2a98321b443a8b0c886710d421987f49b0f20ac6c3501f9632292457e901f14c952fe5858a07160552f658c8b1b186252ee2c5929aa21b44345854d7395ea1e045794245848a1c3c12287051ae552d658c8bd7158152c681a8058a8af2c0c5eb8ab69ae7091417d807b002a11e436b848b07aa017402f850713ce1be438994b510361564a5d8d730a661754a2b8203037e0e941e294b2a8af180c17d801107ba515ca5794b0a8af2c8417d838b039e0814a5c8ee7163e2c2c6a48b029ae7005412283d529761b5c23c848b00ba1be438994b50ab2279c1ee94570ee22c84a5c8ee71ae6526444954bb8c561e94a2b54b593ce17842ed838d0c06189431594b49ae72c5c6b98afaa9732c6457e94b78b1635caa5ac2fb00220f74a588d81295d52c677594a929322254a5854b385b622dc3fa4e9995ce2c0c55b8e99159152c658c8a4915fa51dc53254af80f601e419380c72326104aa56c36d273152ae1b68320a9532bec5828a471baa298aa53cb1b15a2183c577547fa8fe2b1aa52cae70c1e2b22a51ca4915fa2c1ca50d15f14c92ece58a8acd0c1e2baa122cbb30e120912a4fcb0715ce2b24a4ece7b15fd521e11081ce848b2ecc122801508f21b5c24583d50a0e279c25886fd2912189475394871a3d3b9e41f8ee6a90f180ca434ea79d4e2bd432b8af29a3f2c4c5868afb157e1cfc68f549b95e22b042d28ad2a90f5264a3583dd290e2254a49d49315a55266436886f161d521ea47946097672ecc12286d7290e189429589e7292f1bcca45549594fa52468fb8a28a91b524458854879766091436b9487096212fc379948909ce522e590948d16362c5c55f948b160952365909461291a523c94d9490a9272bc44b18ac0a9232c2c55e945f15d9523e4228ee6a91b2c545808abb1622522e41f8bd6a913279c2ff8534a90f199ca42c2fb1e3951ee57d8a63148e51de2c5901ea8db2b3c3078aeca2332c9457c4c3195e2446458c4bb3848a11e41ea89e7096251ec40d854b0ab251dc30185d50a6651cc590947100f20f7436b946b176651b461854839b3a287aa36ceeb28da17c47ed8ae5288f124c5734bb385f61c0436a81c5074a511c77583c50ad617c451d8aeb14ae29c419f8bb2a8ef11e412283d5002a122c02f947b0ab2206c4f382fb0dae177ca2b8399071a17fc38086c1039e0744101947729032c4c58b8ccd961a333457d5477a8c251ac7ed884128ed51fe3078ae4a8f7279c2ed85e10c4a0e64a3982fb0dae3604a38946b16420beca3d947d83922082a3dcfaf05f6073c32790550cf6360ca3cc5f115c930c658a932d18622b32a3bcb2128ee51c47d7946b28f2204c2a68acf1c4a2b1aa3cc5710ad602b42f8832306762ecaa3bcaf71ae62c42a3ac66d1bed51ce5898b17161a34cc57d5471956a2ae455d8d33157951be2f8946c97672ecc572546d97ae43a45855055959e2b1c5668d33159509161228709002a18ac122840105f601ec23c86d709160f5402f89e70bb6177ca2b86fd0e2a206c2a585590732227411081cf040646f482a8b13160a2c3457d8abf0e7e195c68f5055a8ce4154a35c82b105a2ad2a33d46728d2285c2d68ab2a8d316942d48a1ca8cf2b1455785b3143141567d7877128c6519455a90550cf551962b585f12692)) (q (ReplayFast.packedGroup 6 0x560c20395730c5656b63138eaf001e002cad5cb2128b256a65eb8986aae7101cac18b912ae655bca2c954f001e2d3c004d3e11d3e261a003c009000d3c8621987091e41569e5868a7d160a41f452355a5910e17c455c8f7d15755656aca8abf106a298aacac82f105a2942a98ca53149a292c52e8a512a62296aab8c5a10b3216f44eb54fbab42541a790d595086609141ee95710c063c84a7d95a12a662254a2ad455163553ee30195330e0e1bbca7e94fa9e4309142198f212b2a55c4ac1841500f654ac31d8691098612c42428fef0b3a0be404c8f8aab470ca4a7385e0a8ab2c3c5608b19162a51545785571ab061054a9586872ae156862c58eb11631567e3de806ea20f2a4c58c91071489567621d929b2b2f2f5c55f5155a2aa2a5287ed0fd14c956567908433048a100cac186872b2e5652acdcaeb15ce2ba45389553147556661138326ab2f54cc2a5855f0ab21584aa6925f27c2257c4998907130e2124176882d2b2e1bc476d89caab2f4f8436b8e9f169d5656ac184792ae218ac313800f001648bc85093e1130e391e2d285f11c8d3c86790840cab270a4c030559194c6563e7818a28ab1b549458b558b8b16213aac4c82710462afaabbcb0f0e822c52790c4330e1255dc21986871142560c315806d0c4e12c436a84bf1d46227c12286d729962c84ac388210bc2029ca738fdd02ba0bfc59086910dae102c15387f506523c8421d55878abe1584ac2c98717ae24daac1c0791d4653c2ac0c58b087555fe55f805915a153fe77394feaafb20d40bb557b963620fc5825579954a281c5515577848a55dc2af85612a5601c420555778bba176c0c48ea32aeb01ec20555738ab255c641085dd0bb6029cab7cea308ce01d2ab6c1772ac34dfcab0556ba59e2932ab4d4fd02ed4c1e9838a5aaacf29fc1a18a64aacb4714568556195f620cc53155598b1630b2aabca9113b6297aaa1cb0d0f022c12a9ac82b0cf5496e57d8aab24b6298a81ccfef1f8d10cea9a8433048a0f74aab95592ac2550c81c4fb58dfe3ed2aa1c60328ca11e436b9542aac7002c00b503987aa2e442ed855f12be24d481c8918aac3091421995350e1e5562aafc39710415576aae8936aab3555c1ea94f107ba5562aaec933123234cc00b5559a236519423c86d72ab2180ca64800b169e162ca86555b86be445aaacc3d50dae2e442ed855f0ab255344c3893727c254dc74f5557a8ca0f54a7884790dae553c007800b245e555649989190e863f5aaa9c20b170954d621983d5048a54ac2f08141072e54d40394b31966229ec19e8aa896632cac598553b95822bc46e88b18a7df446ca32860328e24fbc775911b2a75554654c954b869229aa219c24508660f54a7884b10dae10541ea954f08f23db4aa5554f8c56176caa6c55f0ac201d2aa5d4c70bc2177c007800b00da48bc40d88a11266246436a86b4aa930e6c5444f6d801e002c7b6848aaa8f2bec58686531a3d532630186252a6e5322aa2c831104e2be2a9dc89515fa2c3c58a8d33163154de2c59537163154b62c58b03107e2c62219c3d5048a54ac2f085db0c060f7423c86d728ca10cca96953b2a871bf4a79554195f62c34a9fcb13148e54f68b98a62aa7754cca328077098654ac15882b500f612c41ee847928e24fbc31d553983a20942a73c09b29cd4fbe30193ef28c6545c44a8afd162a50ec93653ef8b3a02849f7553790822b3aa9ac46b104154b6a99952b0dae189ca8486fd2a5954ce7fa8a9510fa2c32a96d4652a5a2a545868abf160a29f4568953185da54be2a68edaaa5b3a9c23c8faf1bb254b42358072aa5b3a6c41082e30cf62b1c6b18ab4aa131b5ca46cb2128b22c7c21dd48d162d10ce03b84c7098654ac15382b500f612fc25887f5113e1be4389870f2a1210cc21d863b0b3a0284a9689d6aa130f7444f94630b1653e4a84552da9ce04a2a95c55f0ac201caa94cfaf11094e069c08250aa4f124c58855258b162afc6e88aeeaa473e1c5785521957e3a7c568551f8a0e1fd2a8ec05d00be0f5aa8dcaa107722962a8ccafd14ca29245838fe11bad545ea7a8a7f108e2c1a7dcc85b1f7153f6a8b8823105e2982a7dd4fb29f9545e58b882914c5542e1618aa08cff1a0433f882b2a1554567d7950b15f553ee44a8eb18b16210c53d4245848a3ac4a7d86670d22543ca89800d027e06442ef8ea304e21cd437987050f7d544e17d82b12a2309ac0e7550f880e102400654fb9d6209141ee84790dae0f544f384b129f606449f8800d080e27cc301946529e7543488d94f2aa1b446c44a8fdaaa172c3439f8b12aa13180c44a858b1c022bf2a82cb1115f2291489c8b0aa9f7279c17d83dd0dae177c2ed9465027e0e6440d800d00da0ad420381cf13e607447ed94f79d4e1a04a66caf3140e2bd27edcfdb1635446ea4c94f69c0329247008aac9d6300540088eb110361a1c24583d500ba446c2ed4eb1848a12c426186d71d621a44379870d0e121c14a668ea329de00340c894ef001a06240c683dd0b3e1774a658b2129f65412a83c17721122a4aa82d4b529fe540e7e18879152953fe44a889317661ddca5254fb903e53bc00684050442073c39788bb114553be15a82ad0e6953361ee94ef29f6180c0c893f1001a01b439982ad054e073c40f85e102ba0564a6694ff081953f65248b1914ca) (q (ReplayFast.packedGroup 6 0x1efa219d61b29de588c21984e70e720e642f14433a9de10cab0ec18d0009586ea9695532bfe4222aa9d52d161629145818b112aa629eaafaca770e8229e2ac3c50d05ea587259ec24519d21c1438686f3098e1a4434384c31da6143436b95fd167a1004b0f8e9b2c362c841bd95f50b9a279cac355f596421024200840707ba180409c81650bc64a1c273800b2bea2d3aa6fcb0b148a2c0c58894df155157863b98d8a967b1004b1285610b9e578440f8b211d36143493a960b074a01841328b3d126d589671b95e0abfb189ca6955e1ab2a2c8474d94e1909a10ea769c2451da61a1ca7094ef2bfa1c24af055fd802a30fc68b8191001d5786af094e11da61a1ca7782452bfa173439986f30e0a57243df55fd848a5784a708ed30d0e53bc37987052bfa588e2e487330a661efaafec6870dae130c25886f30e1a54b420a818d0b3e5674afe55e1a9c23b4c34382452c3e1c24af05621915e3132b0fc5c911421ccaafcca931a262982afbd3e11ff64912af0c24529c2578461fc55f187d5786a698b2129c23b4c34394ef0d22091428685e508f21b5c26184c70de61c34382961b2bf215842e687330f5e5784202800d2bed57e6a77850d2bc21014300815f0bc6139c006800b22462d3c92590a1245e3e1c4c355e1a9962c841ee837b08164b2c0c181272bc257d4afc8abcabef4f845a795f7130d586eb0d881f2c3b582c300561b90423f2417c8987124624dc486897b104e58661a68c68ab3b20847e482f900e130fe00984e9187d5386769848529c155f654b8ac12afa2992ab9caf1158229946858a2aa9c353841228ed30d221a1c36b91470de61c34382959d0dae55ccaca94faaae7171c41082f705f255cab0bcabf0a9a2b42b0ac5c70c02582cb09c2f705f23fbaacec6271642532cace55ad80e656b2b08ca8315820a6c528560f9a264b6e96d8a5e9f173e2c11380c706ce0c82b06cabd144e298405b856cac1705a40b58326ac132a5c6898a64ab9301e4ae456079c2e2a3ab02ca8501ae284ab01c2272871580615a88a2a9c33b4c34886870dae130c25886f30e1a1c14a7055fd964257f455e95f9220d57f6afe81772bff20a44138a50abfb2f5c54155fb839e01caafcc83514c157de4138d82abeb2f5c55d8ab3146a285c9068a98a9c3451ca7055f385da3b6aae3c533001d3b4e76982452b8e1724ac981910a1a33a494a80151a2e003aa76c17729da2a52af8caf916061944ae54cd784ce00343388cd6abdf0ec41d68a4eabdb19445bc55e1abc257ae81a8fb315515786a6595e0abd331a451855e7960a2c5c6348a46abcb2a2caf1cc1f154157864278a93148a2c0c8a78a7aabbf089c19155ddaa2a220ca3953f7856a4fdaaedca9514fa2aac58289b7148d5766a8a953311055556917800f001a002caaa55d79bb2050a592d5152ba6572c426867b1649575657785ab15a1574e58e8af910562c5aae8caf92b9f2c2c35a8b16ab9b01e40c48ea30bc5572e57c8b1716f22c42ae4c07b08293db655a8bd715f13b4e122850d252a33a425f84b107aa17941ee84790dae5194a998f6d2b8e0644ae4800f1da65322ae4d4650bca1b5ca86870f0dfa3a9c5da95152a665194441550d85620ad4301946507ba1b5c36a952d2a19571e12283d52b8e33a2769c70f0dfa3a9c76955c78abe004c61fcc3f0bc5570655f8ad11d3e2c5aadbd51511053db6a999465002630fc2af85e50dae178c0c8889f114218ac036800f0daa0a9c75387f51da75454441867b15f530fe0af8189028510ce3df95c90e6909162198f6d0d0e53bc769824507ba5704adb81912b5e1bcc38484852a5a30fc49a55b7ab8210cc7b6868729de1a4476982450dae34445c895b5130e01d40198037228e130c3798b4f0b3e54b4adb55c19eda1a1c76984332b8e2284ae087350ba657261ca8c82ab8f3b4c204840108663db434394ef0d2209146888b91130e01d401a803712be260c4bd8f2d105a451c38689cb169e2434ae2c34918d156f693a8326987f257c4368c3ea947528c58a4f6d9da610cc12283dd07aa53c47528f6d2b7a570445093f50a66003c3b8807512be570c5a18b4eab871c3c37e87beab831ccc39b881b07321782adec2b516a601ca7b6c5db0bbe206c1cc87389e43002c5a7858b1e413b4e2198f6d0d0e53bc12286d71da6064468b8709245e06440058b4f0b16003c993860307ba21ccad695be9da710cc7b6868729de091436b8d11098612c438495b51da600ccad5c9370b3e56aa769c5611da6002aadac18900e215842ee4f6d886609147b6552795f22c6458b9527160556c6539834f143d3db61ea94f12b263db4aa685db1a2e14cc94a805f26493db61ea8f6d001e1784245881b00be4caaac9c2b5204e4c92ac1c48900c13c8661f8934886710cc3848f20aae7545c4bd8933002e2434aa98922a95f211caa94f21848a10cc3488f212b26560c34383dd0dae55cc88d95b12b4256d4ade86032b5e55bcadf855f001e121c2f08399071a04e41cb8b21295e018414982d705a6506421d55bf912a24d2aded5a12b6a2e44ad9855f2b7724dcadcc9872b6f3a7c4c555b5a2361564ad986030c4a22549f955b3972255bc2ed55b18dae1a1cab995830825564e03d82ad054e54ac7518ea50bc201cc1c68139090e564aad7c00b0a563a962b08ea4aae7) (ReplayFast.packedGroup 6 0x1c14b54c43b2b022132b4ed69d15055a9e40f90032a555a96a808cfd08f21b5cb4b86f32b1a532c590884d15da2b3c4a08abcab330304acc5597ab2e2c5ab06cb2128325832b51c1ad02415a8682d89ecaa035404ac48b16ad3f29ac6ff8a98a78f4f1c56255ad8c5656b2b4ec3b114a15a6e229845706e23c62b4cca93148a2c0c55489b714f53fce5908ff2ad2f189ca685695954e0f7c53c4f6d9eda29aaa85d50b14795a4e1768a7a93e701bc4f98f60abe3084406d90d6a6f302640194f6d87be2a62713c38119d934ce5398a7714f634cc53c4cfd99fa11e47b6937910360f5439985590dae2c8471394cb2be15a462f88ae69c4f156436b87a92a6e2c84a5a9503163e2a4ca368e2714f55a3e0a1826d0a66177ab15cab52c562afab46c733055e1ce2b40c34306b628429bccf6d19fa4de438084c309624aacb408272ad1727bc53c5689ad0a1ddc53c968793de2a42b42ca8d13de29d24bfc00b245e272c006897f27e55a0e131968300e54a4e006929284e733a424583d500ba017c2f0910925863f74008859d1f9e18ec39b807b04e55a069bc870119fa130c25895bd0dae5a0235ec6510d795a0e10a81cea6cf002c91789cb001a246400b874926cd5a06a658479164257c658f95f0acff2b4455f8a63184228a2b3eca710b5629b298eca9516262b445828aef163621e498e567b83ce073ab3cc0770f7e57aab3bc88d110e21cc96256759522344c52f56738f62098c39a5671827a01c2b37c74913b54de67b68cfd26f21c5aae5c6c70cd22ee4631862d11363cb439a82ab00dd4de63348bb919d2122c1ea805f0e724424136932a9edb33f423c93790ab21b5c7b65509915659542ed537999fa54ccae984790dae4de4a8484c31fb6572c258858b0e023a9c7698b251122180c2084fd595f23f545855463aca2518ab31ca73092629e2126c323049a0c9a6eccdd91fb9592e7698890ac572aec2498ab6a88f51c4a39952d2c9658ac6e88ae5288e2baaa84c4790dae12c426187012b7a3a9ca658b24a6f354249bc56558a5a3a8a9bcc4b1098611e436b8ce909160f5402e805f0bb61784b2f91090c063f749618e5b002216740fe95372c9659549bc9650aa1333f490fc4c3096256f4a844fc595020f9c5334cfda43e1b5c7e2881b0ab20f5437c87130e661e64a6595d3164252d4a81877119fa2a4c5458a31151a598c5334cfd9642532c58f8af914f62b3c55e8cfd1ac93f166748fc507aa4422b36d52d2ba6541ab32c359131d3f163898fc52ba6487c36b86f92a5a59943ce93770f3600344868937109e59ae1a6924aaccb487c25884c31f8a5992b34c59d01323fbab33c67104da1cd2b32c48b07aa017402f85db0bc21ccc39b8fdd014219c4139859d00f618eaaf5c133027a57ac0305663841650f2b30c177229a2a4ab2fc5db2cb617827e2cce91f89597612280fa9f8b487c3cc82451f8a592645888a4abd742ec0384fc5848a487c3cc88a52bd620741ea8fc4abd7091490f80fb0c5a1c4c37c95d30986579c25895bd2996131c41086712c9246fcb2e837b250e3dc423c95eb2c1b2bb455e85f12c1957aeaf58f711859597624583d500be54742f081fd29ce0c9ab24c05d09154b6675992d8a43f11e436b921f2c92156437c964b2a6e2c8458f962aac9333a4b24848b07aa178402e8fdd0df236a40538820acb7062ca73565996422c7ab2bd5a115fa380458c56559526594e4f78a7aaca3574c427564f95da289c2d98abc96572cac5988a4aa1bf437c54a564d952a2c145868a7d0f0239da680caf91616340458b564baba63f6ab24c3d50bb5591e54a83e11555518e5498aa907c2518ab22ca8f07c22a92b15ca9314f60fc4a31521f848a11e436b921f103e15642b080fb091618b402e84c3098e1be438995d32aaa1e9c45288b12a3a06c4af3962b06764a1caf580c70645590e0ef8a62ac7f0b443fa55558c5618b4ae99554ac77002c0a1521f8df2487aaf3cb17148e29f41a695e6abaf1ad458f8b0aa43f33a424583d5243e178402e95d6ac57532cb1586b52c7958ae585808d95720234574550dabca221c5f48ed6a5834b0452b4245ac56121412254f391263b4e76987770eea2bfa769cb010f022c22219c36906450916769962b20aa157cae6846b08ce10cc122850d08f21bf436b855f2a1a4b1c1ee806128ca04e42f1860329e558ae219962b0d0e1a448a3562b99d209128b4c2f52c5510ce219848522d1571e15682a7052554362af963b2a1953262f1815f0c0145a676984332992415623584670abe1ce4a778b530732178c0c895c69edb516459094712a8a41547b68e9f161645a458854c99da610cc2af95cd08d611942338479299258fab20cb051626311c58d563f8abe5432ae5caf91616194cae5563d956a2b1c74f8af8a9935324b1dc4070c56003ab1cca7306862962b1bc2690e71557e2d88a3aaa1b557c2f154c983220f7436b911b2992543400755cd83225732b1ac8212c670bf417d8feeac631a1c410562f940e5292b16c9d70b3d58ae17d81feac531b5c84456278c561ebc5b656258f321cd2b0fc86f1bcd56f63138410967b0bd4ade4433848a3b4c36b8ce90d0e1a44379870d0e0a2cf42195587a9de09a439a873909ce1efaa6fd4df162d10ce6749587086615642b085cd291653bc4f3873300ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x322440d85db0bc209cc6ec4c8988f2017c02e83d528a60da4a7b8cfd19120c840fe81bf0e72551ca758ea72a2a519433d95d994e60fc4a664c89aa0651941d48c892a2a2214ad34c8986d237bcb4687390ab215844ef8c891db953de57e8b1b160e57b458a545380be0174a8e94652cbe07440fe81bf0e72514cad394f72bb23f8cb3c56e38eee1ae2b70ca2d177e292aa83d5a716352ea61a58ba89bdf5a3414e8deea0f72a5c583907b149132261b48c89088e4a1ca838126acbf33f4b6383270ac2597a33fc17f0dfa19fab6fc72d10415b76545956b151a1ee454856db94862a9c4e38a5eadaf26ac53e56c98e9220ac6b0544194862a9c4d58a78a1d728f455089b714e53b1e51b8a9b136e29b233fc24502fe11e436b96d519d2122c1ea84b100ba017c261870f0e2a56f433f88af189a229c45294410c5a3b54229845706ea06ba33fc67f21d65b245458a8915063b1c54256c9a8ca5b2455a8abf156e57b455d56c9adae496c57d8ad11d8f1534763525b90e65b0a875c67f2a3a017467e805f21d6017ca3288210a961584b6481fd037e1ce474d959b2bb22bec5688abf1d8f1694763467facf219fc92d8ab5157e2adcb6ccabb146a457c528525badae17c492d56d795de2b9451d8a570a7a2a7a33fd51d00ba33f402f867f21d7206cb2f832703863a8233fc05f28ca20842b096c903a207f40df87391d4e43ac33f8ab4a1d73a9cb6590eb0be22ed2875caef15ca28ec54f8bc3058643aab6ac70902fd5b4eb488ab6ada34f1c56856cf946a2a644db8a6aad9b17c484ed09d14755b2e58985f115d55a46b488b04ad93017c02e96c72a3a22bc1b48c4d114a0c9476e81191daa1162b63c32706420dbc0634cfd903e17848848e5a82ff33f4379817e8d7f56f435f8f26acc33864499417f99fa1c140bf5615935629eaafeca9516362b445558aef190b21e43078c8482ff57f40bf8b0316322c443bb8b7ea013207cb09417fabfa05fc67e86910dae1c34a8090092c2a54b4b3056c59f86221caf78a97149a39b454056158ab2130c286961529a14026a808b21201157f6afe817ead87221caf796c1949a5afe6f38a80ad5b57bcb568a4cabfb179423c86d72a0257f459094cb109a2af45768edf159d5af617c8936ad6f307c55456b5910e220c76b87411522307c55356a594622a34548922914cd59860bb9496aaa337445604855aaa22152b22c7771bb505fe67e870502fd568e5228b0329cf41f453d54979462420c526548b958250ec5eb437f912a59143c0966082ff522c1bf817f292e33f2a69c33b06513f7e7ef94e7151d4d564118b13160a437c9aa5497ab421a4436b86f30e1a5404aa994972d4a5ad4a6985590c4a213c751833b2b4640cab52d4970de61c34a8096b32b4254ccb5294d2ad672c5458c8b07149248a453f56a58c063f62b51ca910536297ab47c0a100654c3e9878a5ea92f1b5ca4b548b99fa1c14a4550d9a1b22a5a606c559181959e654a8a890be22a0ab30ca8d07c22a8aa45c37f02fe522c67e5507831e541aa36d46d1631541e0c385dea1b7436c56054fbad122242a73cd7f1521522e36b84c309621bcca45862908215076a0e8734995f2c644118b1a86ff33f43828cfd0de60dfa5bfcb7f1525093e4bb824f08ad2dfe73b8a7a86ff53ec0bf8cfd0d221a1c122870d09122dfc45a9661195e0dfc14ec4e705390dfe1228cfd0d0e1a440bf94fb0e1a2dfc45a84892cc232bca8084b10986568436b837f0c7620842ce8cf901ca00cc17b9506a5270b241494cd7924624dc486961912f50dfe67e870d098e130c0bf8687048a1774a69944529ce20840538e5b00b62384b51929306fe3f240394caf903e158465796bb00f6139c14b8cd70e661ce4b4785df05ba5a92b30c07900ee59e43df8f9308ae06a40c280610bba42ec657c5610ab2261c4918937002e24344c5925f0b4e0d3463d4b7f99fa1c340bf95a10dae5a64b5c8559195e139c5bf4caf82fe33f424486d72b421c34a8096992d725adc2ac94fb0d221a1cb3096b306420c9c1c080c3017e018465782632bf55aee13695faad73540478b429789ce0a5aae2ca6506aa2ab2862d0c5154d53eeae2817f19fa1b5c38684892a02089ca7d55c599fa1bccae256b385ee0be4ace8073195d57161e9817f19fa1a1c36b870d2d663c7417b95c4ad6f156403c96790c521772ae2c2f92b895ad636b870d091254041139506abf71cd48ca95fb0f7d5acea80952d164221345498b1715da2af443985f11a295ac654c8aab153e250454d56af8bba17843158ea2ad2f2b2cb2ecb93144556a645596550bbd099e50b8a3520fe2a620bfccfd048a56a4316965d2d5e1b1c0bf881f0ac222ac038807719fa1a44343870d0912521c39782670bbe04cc030560d950a565e9e38d1282ff56a431685dd027a04cc1228cfd2cba5abc0c3817f0d8e1a1cace84790dae5a5c06584c3098e1c34a6581211ee25834acb56af8c5a01dc03c88ab0de61eeab2ec62d2cb959ce00581372ce60182b56c3b915015aae3cc88a8995f2d3c917808f195e492a174c2e916b157164af8937121a248c4c1897b10465712470c15d11c130d62c58c34ad4b056422b55a999fa091436b96a50ab2158459096ab02ea12c4ae594cb2b521ec4b33952aab532d3c00695a8ad57156459095010dae) (ReplayFast.packedGroup 6 0x4e0675394c2898f079c592921f2a5a05fcb7f82fb2e0e258c35f82450dae5c143898265073e0f1cab0914d098d2f36ab0914c898f29845858b1715522f3457c41e782fe258c12286bf164a5c1cb7f921f03ce429436b910905f611e4ab0911b28e654a41d4839f04d656ec00641e785f65c14132839f0512549c38b81e7098e54b436b9561104207249c0521fa43e05fc4b196ff2e0e1afc12286d7097e5c2cb57813905f611e4aaa87a704d60e7cb1f83db059651f415b563f8f4e22c4b1f570b92c60914a84521fae0e487ab84d217109d5c1e4b1817f0d0e37dcb7f57058bb61774280813900c15c0e53b83e71549537e8a694deadff05fc4b195b3214a3a9449b858b0d7e24c490b882919695bb6a7e96ec964b05fc1228b25177232a4b7f82fb04e20034b80c13f074d5bfe59295cb0cd2258c0bf86bf0dae1c04b7e8937126224d4486882906b23d0ab76d6ed2dfb0bf441056ed926e24c448696a98b16420aae5c2450962572a592c6f91649557629785330da92c96379896302fe1afc23c86d709160f54258805f0e023a9488485db04062c94aae95bb2c870beca2855bb8c4a5bf2a28c66d2a22086c0064b258dae18aca28881d16495146a28866d2a221b044f95451926e24c40398919002e162ca28554784ca073aa70c8211bab0beca374b2590420becad6496382fe1afc23c8561164a1bf4add83d50e2a258c4f38dd4a91329e48b98a2e9bab24c448c93ab1baa24324b1c6d708f22c94add870f12c6551c88d85610dfa514ca8a86bf2ac2122c02f8715040612c41ea84bf103e05fc1229489027e3d5c1d054899eae52224b1cb252b761c54387848b00be1bf435f824508f23a9c10185610ab2207c40d86d72ac254544b194e1115e333aaddc7091649527ea4f8b00ab1b0b9476d5489903e206c1d08f690baa5224a8854e1914e229431594bfa0061eeaa28d45116912c962ac8b25299653841ea8561103605fc35f86d72ac252fc4f3968d126e24c403a807128a2213aa5fd4e1164a52fc35f87130ab211e436b8ea72996530eb1e868129865606b218a46a97f2c94a7084b107aa12fc2b0855910361afc0bf86d7297e5bacb7e54bfaac20f542b0881b08f256044f3968d2c4e52fc49b558188f21564ac64b25a9c21be41ea85610ab205fc36b8b252a6e56044f395baab031b5c2ac96fca8df01cc03a80712b3d2c96a7086bf0916017c38082030df212c41ea85610ab205fc12286d72b962c94590893f130e257c00b958128dd4d769ae8a78ab0b2a8c1f38a74a9c31bcca7054c796425aa2a30d46115a14e1eb658aba964b207c40d8b25298e3da49c39510a98f207c40d94c7074e073c2ea86c1115553ae40f881b29d5538634386bf02fe091436b87050ab2532c2b08b212b0a156459094cb29fa5bb44f394e0addb156459094cb103e5bb480c94e0addb207cb2a85d92dcb09c41d354cd94e62a841f394ccab572a843a18aa48d7f05fc17a82450dae1afc28684c319d249d434884b10e120e7c6f683270642582c0a085cb0f6e031c08582652b551afe26186bea9d7003410a95108d7f05fc12294eb1d4a11e436b96e5091612c402e86bf0e1e1c5437e96ed28a656f44b156ed93ce5bb41e296f99d4e5454a328ccf8cf6333ab76c2f5073e06fcb6355a98be22ae2667d51515e62bdc51e8aa12bc22bd2592c13f0c5a56a24b1d465130e257c49f896313151afeb7284b102fe0914a758ea505ea2c9437c86bf2dda279cb7c86d72dfa15642cc8625199d5bf6590843b2a6e2c7ab7cc66d00f201dc09f87bd074e071436a56ed926e261c48c801712be24fcaebc58b297b16c466e46bfadca2c9437c84b1048a1b5c35f95cb2919333e17a866d2dd92c96b72817f28ca0914a758ea505ea11e436b8b250e265be44f395d72a5a52f42ac85db22121894006826b073e0f14b7d808d0d6a2c5c5238ccf155502365858aa514820d7c04656fb95f228f46678aa0a97b3a94b7c89e72a5a5194a5e8b21109a515c58b8acf161624f457655d7adca09140bf94eb0dae11e475296f913ce12c4ade958c8d0358f4a328680ab1b532cb1e8b212bae5632b7cc937130e24fc699c58b1ba12c96b72817f28ca12c412294eb1d4a11e436b87172dde279ca8a8ea72df254b42ff8b250ab2176c2f091090c4a25fc1358215056e0ae41668d332a755be6ade948cadef17541d356ef926e01cc03a94bf80e24d9a9f7caa9297e0f9c53d4d33a7de3b4c69987cb26b95b9638496e4a98f0e4c13595a9298e5bbab7acb01156e2bfcb4890e8ade729ac4168a7cade32c6c4168ac0adcb1bccb725511aa220032b77c62d00195b9638296e4addb003413583a70baa208228fc2f5078a464c28f56e582fe0914a758ea52dc95bae4f380752dcd5ba6769911b11215b9e399968d0f7d5b96a80869105ea1c342449275167a0e7c6f687b704ca597e49b94f7921a248c00b922912f553ae17a850107aa49d4348839f1bda2cf40a087b704d20994ab754a1a13a2a227e6c07b1f992ea61768ba8a8a701cc03a807112fd37665828afb1626291c53e8c898eee328a5bcc493151519fe7758fd884e75284524417fadaa19fc0bf84790dae519438787150dfa09cca7b94ed100e55ec41f8b0116f22bca139c17f2daa1bf438a870f098e130c245805d09620f54674867f0dae)) (q (ReplayFast.packedGroup 6 0xbd41cf8485090654b436b806104c2003c312965884f71c4c2428ea72a5a005423c86d703fe120c030827b04c24e04007438f8042119c23581e70abe178409c910908ca091426386fb12c60bd41c7927507960f142838d1f0d0d2cde59b86bd86920d345194687801e0b6c35e438f88d60e7c34382a3071d1a1e00a868704e9258e26380210abe119c88485e1027211ac24286fb048a258c1c8c3911041258e00a81ff08d611944b180610a0e2f3468fc7a318c31fd415286d4979b00540078bbd843a55724b1c46b0d0e0b2c1c782928d0f003c35e827f073e1f04aae44c78042119c2af85e1221204e412284c705ea120c0309275073e098413f86bd001d131ea96802108ce157c2f0910908d6079c242813908f21b5c25f84830e2601842638687002a07fc4b1800f04c20b2c14949638a6646045e693ee8d7b149429987f48d0f4e345e695d087272a944858a76871f0984157951f00c1079e2af9109053a5a3400741cd95d62b3455d8a7923ae2892010c02112c605fc35f824508f20e3c0e683a903ce176c2ee95b32e0a2ef47518393176e0a34387807b0d0e558438a94a92a12446ca9446878d0e1c2ca4341e782fe07344b1838f214a17841c891090752008435f82450d7a2edc0f3862b001a2cacb188c6108f21c54a54886f14ba2bfc57a8a4122be2c22630cb2b2ac20ea423c87152a5252a2595c8ad1d79079e0bf8963004207341c790a50bc20e4412286bf07521af45db860308f21b5c0f39631164b446ca628ed3112255ec41f8aff0d6a2bca3efca77159647dc51146bda14a3a94499893100ea257c437882f0d7a1c3c59295288d7b42943ef86bc839b0e3c010896302fe1afc12281cd2b665c1417d9382839b11e48528ea5221207343158b2b05f64acc0064b2b8dae24cc498895f105e1c3c00b87411fae2c9649980170e8201cc36b86f10e16248c3dd890d0ee622946c591e8839b429488484790dae446c38786bd05f63da41cf826b039a003429785330daa1c24ab095151d4e1c5468f8883291e51e235ed0a51d4a11e436b89331262257c00b882f0e823f5c75289350dae1bc438586bc8fbf1bdc3888ea50dae24cc49a86bd9246243483e897a871f00844b1817f048a2c941c78b910bb617741098bbd027e0e4c14686bd2dbe22aa35ec70f09ce05fc35e867128a25aea35ec70f09ce01ccae187350d0e31821c7c24502fe51cc0f38b2500421afc23c86d7071e572c3ef8923002e24c44af8709105e1af448c438f848a05fca39896316560e3c752921f18c319a4a29438f848a05fca39802112c614ac72f86fd071e2082595c24502fe51cc01089630d0e1bc414e838f19052c96010896302fe1afc1228f33164a2e442ee8213126200cc0398071006201d401b895f027209a41cf8c3705c61684ae191e7114e260c8e8885910b64a1c4958d9d130d2c960f3824502fe3ccc01086bf164a572c3ef8923002e24c44af870912321c548af890c964b079c122817f1e6600844b18b2516563a942f094530cd23a0c39c4b2b8bae0e8437e82fd28a52c96384802083cf1c3c010c1e7164a258c0bf86bf048a1b5c0108b2b28e6407c841947d1cbe3a9449b89311246005c90b8c60a8fb11e490f850128e653f470d87df2ddd420e5928b2b203e09140bf81e7004251cc35f847921063a9449b893110525bba841c1e7164a2cac80f824502fe0084a3986bf08f2175c1d094fd05fa5bba80fd01f048a05fc0f3802128e62cac4b186bf0dae420aa39c9e70bae4532841d0831cbe3a9449b89311f9625ea72fc81d0bae397a841c3d5243d407e0f3817f048a3ccc389901e9e670bec799501f964a2cac01081e712c605fc35f82450dae53f484187990c4e1f7ca659649203d420ea9683d521052cae3868b2a9c37487c2eb914d053a0e3c1d3826904de01840b393751c3656ba9bad52d29fa24dcb848930871f0bf41c7807323b14d9ea7e952d2dce175c1d082fd26265c2449b4b2b8e0a2caa841d4fd1d4a44249ba8937210624c2935c1670155487e2f083930e712cae34886870042079c59289630d7e05fc12286d7053a2cacb7385d72dda453617d96e49c37063c0554b2b8c5a1f7cad682fb16551f7e31682fd028248ccad7402183ce2c944b1817f0d7e091423c8b910bb6177410984e7027e09a4a7e80210fbe1c4c70d839f05f624dc03993669c3709a409f8b91177a0a3470d95fb0ce2514a70dd4fd027e49ac9b38b4e8fbf008435f81e729fa05fc4b1821304d2177409f85db09ce2c9412286d70e2e386ca96914d073e30dc8b487df052545365c88bbd078e0a3480f867116574064801800c80431afc0f394fd02fe258c109826917222c9412286870d2245343838021073e0a4c17d82d3126e248c00b8b2b169500862ed84e70bba04fc10982690e6a46545c88bbd078e5a0cb3d8983169e272c0109122a29b05fc0f38963042609a434387350d221afca7e8b91164a09148a6839f05260bec3ef965ea29b079c0bf8963177a320a80fd14d126d131e58c946b2971079e0f38713243e5c1c35f817f12c6131c852910903ce2c94a9696ff05f63a9c12284790dae407c1cf8f69135e0734a8893818c4a530a80fd52d2ac211e480f96fb179a573a80fd0a50bc20e4ca96901f2236442417d84790c0620840e493810c4a00341688cb3056d) (q (ReplayFast.packedGroup 6 0x53bc5b954b989ce1e6c39942c791be240c16354b589c6003a963c05f258d523e332866700e63d62a46c7811941522e5548de714c1521e2f1850324ea51f66f683a5055a09d2a39d36110421a6c2af81f1126d51c65828a47162e2aaca31c35f18d1515614683daa8a30a341d154478cca199c01953ef86d233b2046c55f001e04fc2f1402180421bcc004c00900430084286848b0abe023495553b595520ee453053b38c1e2aba004c009090a5b529c1cfe321b14bce51b8ac9159629b41058ed087235adc54940098e120022122c58b1606211c53d400980121c1404680210a1a091436b84c3096256f41c88601027205ac91383a11156207c97940098e1200229c0cab315d254bc5385375a4ea0bd4b634009aa5a0234010850d048a1b5c9ba8061027205ac91383a1103e0bec17e85e32ade13a4273826f09863fbc0388b4f001a00229bac0210a1a4b1a94aca35041629aa949cb0f14ba39b45525181967a0bd41409180a4171e645a950758e862a82667c0370066167a616cac514ae32fc50e4b2585061ce2046c08d00421724301850d08f21b5c6168ccf0c4e189438486fd252a5b9c592501f9576297c41a96a29fbb2c4c4158af69f6b4e341d14d1f946a2ae455a917314a1333e7da862d0c5609140468c2d0042172428684790dae180402d816502d6347c94a946509161c5437e800f27025a346674fb5985a023401086030a1a347c7e6848b252a1bf47e796231f69347e384808c985b1c3c046497795de1f765448c1f153d1afe1578d1e8d2318ac3169391001d056636b948a811b1a440ac80210bca11e436b9501011a0e44313911b090a57721c8d501298d0236010850d0c0205ac0b2816900b654043488159002a172c12284790dae023431383911fb61be4389952d03fa1afc4bb966d29a6518a35fc5e51bda52a484486be87230234348862702b247a4010850d0c0205ac0b2805b002a172c30182450dae1c1c377952d185a09e41c887dd2a7530b63138ded185a2c2cad18b18985b54b480f408d8d22056423c86d7185a18ac31684bf011a003a616cb212a0211e436b95372b821214b1e86f90d6a41d235fcb0b17d22be2348c15908d600842e486d716a60a5cb46877123d2003c590862d2a6e180ca5a92dd2b81171e54b817f983e2ab20acc02102fe1afc28685c70dae122cb1886f305fa0bec9ba80712b590086010855f08ce05642ed424f952a2b4453e8abf05da4ed20accc2d0042119c23581e7049e157c009824508f21b5c34892932d5e18b47ee920b00b6056424287150dfa4e04b7c4ccf9d4e54546675381915e115c76a88a49efb54ccad28ae92a665ad47be9386a52730b4301802108ce11ac0f3824f08f21b5c24286fd164947a63128629001d3f5654a8b1b15a221040bb4d018a661ef2348c6910042119c616846b03ce093c242871508f21b5c37e96f88d230084233855f0bc204e4884824f048a3f5431588af001e474438a8691002a07fc6804fd58042119c2af85e102724424616860308d6079c12784790dae47a43488fd50d2211ac41091691a03120c6805143a28629c290fd5a915d147a6301800f0a6618947dac46b08ca005423c86d71f6a47a4b7887091fb547a688d906ea3a30bd41e283691b0d429ea9e8afaa1073bac741506f9dce592a7eac6ff1649361e1cf82a308a51a4634884871a034e346c3806098c32a54abd8176985b1c3c127471f8c562cac007424f8042119c2af824f0bb51a1e3a18d6084f7374451d424f804211ac23386d703ce093c313827b090a52321bfcb9314390b2e535871f142d09ee127862b097e00842af84672212003c313846b03ce11e436b808dac7e121437c8713299658f4ae086b50119093e01084670abe178413d846b03ce4424301824508f21b5c242837f049e51c41658701288d0b2eae995332cae0b2c2c5950485970b2c34385b120de2a22343c84d0595093e0098fdd02b2016c905846b08ca093c6168716849f22d4127437f88f20914010827b0abe119c884846b03ce1784009920b1fba0564242897700b611941bf86fb116e1a1c3d184bf18c10dfea99860308f21b5ca96837f298925de4bb95d30dae340419d858b2ca130b645a84571daa4ecc36a47ddaa660dfa340ca93162e2af45548dbf15d90dfe1bf889087231c1c37782d108ae1f7410f82b6871f29440ef8a3485972c2c57c8b110e7e3f5213dc02108ce11ac0f386d704f6189c242948d0042157c23385e1027211ac0f3827b0c4e4424315800f0df2121423584790dae532c753868103a2120c030826105960e44149427b8042119c23581e70abe178409c910904f60e3c85384830dae30b4add800f048a018413087012cae420c17a9181a4ea0e7a853c46b0abe0e4436b8139185a56ec0078245214e120c03050a7a14e09846c39169073d429e16988b52d3530b688d860300261b5c34886f52b4230b428f8e8328a930b6ad0908316322c6ca3595671859420ead086032106429c5855083ab42407ea8090889faf0f1c6c34e83912a0e4c6bf935c9b0f0984949438f84f60084233846b03ce180c23c86d7164a1214010427b8042119c23581e70abe44242f0838f0df209ea68fc2ab0da92f3653d83e71551258e550890b14e5131e0ef8d8684f704e413d88b709064e3213dc24504f6121423c86d72ba2) (ReplayFast.packedGroup 6 0xbd41e2963f25c6573c5b7839f09c258a409f826f0cde52e400752e3a5c62c5ab1fc60328da1564aee95fb2c7a573c5b784e12c5158f61fe83ff169d57ee3cd8545093a2db23faca45155257ec3fa913f15251fd658b886d25c6573c02f84e10a8e32cc45b87f4ac632d6429f819b0c9157ee58b80210c0657ec27085470a261794a3685592bba178cb0d962993ce050449b55fb8c062c5c6298abd0042194436b8aed28da17c430986150ab2577423f95fb2c37307c54955fb962e21b4ae788d5140226f44ba87710f1a2d64461814d00c2180485d8b91126d577633784e92bb9573e17a92752b7157060418085085156fe0068918996b002c88b427baa5a1b5c13d83f52ba654b4adf8cb5069a29aa830cf4b20c156fea9686d72b7e0d346e88a709237246c29f54b393c216c44f647f5a9661fd41518736ab7f0fd4ae9952d196956e61d0839f02724eea4dfc66f137d525e43686130c2a2d6446185f7077a221a104c2090f1a394a9ddc26900c11ade017802d0d6d4d5627085129cc30f0473049d38502274a1f5ce6707d5055e2fd8157110d11fe23f87530cf532be3078a3a979f2af49478aec96ff126401b483b80be4eea13dc27b14691a3e86b86b08d0b0cecae0900e87eb1c341fa8705195e5aca28cc5e302be46da1fac3f516061c1458887770d0a2dfa1fac7050d0a4d54a4b86852a061c14a9686d70e1a14641fa96a48c471a3c3af927087eb1b5c427900f067621341fa95bf069a56e43bb8a3e87eb00242d186d70b8639dc5e788911dde26444ea8a6b07e60fd474f862314da145441d868f0ebe46dc11395c181860ca241dc5590cc654f434d96e72c2607e4270883aab7f29e43bb8a74ab73290cb0c8b00ab4f196435845198b86569cb52851910995556afa834d14861d0452045199da6592caaa8e7707e60fd44c889d514f257d453585190c4737442d38622a92f1a14a9694fd0e1a05dc36b870d292d56be2d084b90b3556b60af85e2aa5f295c1a18a709deb3bd45284f3786960cd267dc5611c65335e9d58e3312451a3692f8e3312f506760ce8b8680131a340044689876233ea342d52d0d121a3c342875f236e1d8466b813905ea49d4b0583a52aa61cac30195ac99af1a2434291b702721d843af873d29fa1c34a978b19162e298479b92f729fa54b49c695530c0656b439584e9074a108417d8cd69e6f2c6479b8aa8ab5b3a942f0881f0abe0e941d0827107ba4cccadf55538426177c40f872b0749537e531834314f93e2e7c5932d10da2c1453e8aab1fe71ddc9484f8b912a22449ae87772b091a16a6f87050d121a3c34686850dae1c347c58ff32aa53e2e7c5876b00ba14142888ea50a3d3e2e1e282f500be016c14295ad08423e2a7f9d11b2a5a56bc3b585050a225404b598ff30c063a0a7f9d4cf0bb615647f955af85ea54b402f93bb0676540442755559da62f3aa6fc7050d121a3434286d729be1c34aaa55ad878e0a141cf5555a9fa17fc88d952d2d665554ad7876b0a0a1444adc95ad0bb556e6a7e854b21122c0c5858a612b1a29eaad7d4fd00be0f1c145828508420e7c7da881f05f604fc5af821f21120adc5a754df8e0a1c34a7e952d0dae537a5e6cbcd1631556e2768ea4aa0b56bc5c853678c564c0a887c39709c6178a790c5611041386e17d83a7056e04fc006442185fa1082344c0210dae1c14344866326ce443c790953d126a0bf42b081412a0a0a5cb7384e11c3653bc0c893f2aa7b157ca9d510fa21e0a5cb7384e10bae13a449b82fd2a7a386e70d9275074154f6a778191169d4d9e33182fb13ce09c4a7b84e109ce1cd40f780610f7e04e4a77914ca21f443c2af8561126d443ea9d9505126d3c8634486632a5a008436b8f2105ea1a6c0f895b919053c8634486630e0a1b5c88782972dce13a470d83dd29de0644006922f10da3c8270dc2972dce13a42eb85d30b9213848a68e1b26cd443ea7e86890cc61c14a9686d7109e443c2af85612dd6139c2ec953d2ab5443ea7e87052a5a1b5c42786890cc60084a9d9505221e556c0f59088aab724c41ac870d121954f6138914d0e6a53bc3df550585fa0504ad48b910bc6561ca7784e109ce0184a82800aaa7713a423b87330a625b9aa7bc9e704e2073c273873505661efa344d52d0dae54ec88d87052a5a54f4a7b95ad10360bd476995cf0d12199c332881b2b1232d419d8c7924ee017ca43807500e201cc4c1870d2ab553de382911b2a5a56b4a9e80210d3607c40fc82f522361c14a7b8b11162e2c2c3a095c10ac251caae0cb17290e24dcae095010bca220aa7bced3223654b446a94f6ab73157c2ac85612b71521e17a8141290e2e42a7bc1f103ee53dc2af85612756243400b95012452497aa7bd58903ee07c417a95a903f257ec2ee85db0272018426e94f6abf70bd4ad4952d0dae521c2e8884d0b462c8466795dd893211daa9ec70d2a79573e9b088d52b51572e2af95c18bba176c09c84dd00c156ee5868de3162556b6301964aab47568c9b055a982822e441d085e302d6140c30055a38cce199400b8923121a48a492455559da6446ca9688d4aa7b1b5c382961aaa5f54b4a7e962896bf2d7c03a5451935e51440fd551f86ce20eaa82c18d2a092d3e0058b4eaa23157c2b08070aa0b05a405554d3903e0e9aa63d2270c0153163ce8e2ca987)))) (q (q (ReplayFast.packedGroup 6 0x583a04cc15901f658ec41193010e1a59cc36b960f00f2208c2ac88a31e4e56bc24e8431086a56f49a585bb0146028404c900f0bba0c8c2f295e8ace7208c07d858b0dae3c5c5b6c5591ba212749588b6cac7701ec03c88bb2c755966b33967300e537460ac85591146374445d560f8b163c5a6e8cf271ba256bab03d60f2c0e59d24ddc4e7137557a6b0795e9151957962738f50a6034c042c581590dae5ccc58f428397360a0c1eb54bd830606340935433abca50a64418887258a1d241d68aa6a6031b5ca9280fb28521d9c0108ea72d061c5c2c586d728664c0458094bd15e54c063b893010ab25962980d2b10b161ac458f9717091a168c9805429ad060564ba687b10b161b5c58f971716421564a1495aea3bf002c00691df12315d3e1b281e906515d3636b974d2a49577e1b295deae9b03ecb41943293f72c045798a8d2da61d244fd4ba789c22e9aa19c71702b21b5ca1956598b165962a19d43311555d2e2018405245d54e61698450a86722ec2018405087210d4007800b139601ac00689190062005c3289539286537462018dd1000954862c59520ad07162c36b96590b161b5c2ac849d2d0616626bdc05d0a2235ea07dc70501f5585658182452c295d2620480710acf15842b357458cc652e2b9acab72d2258f2b96c5030bc558a65419295188229aa94dcab7252a0b2a5e7c58b0dae4a6a427c66329de1cd44ef869a81f7213c0ac973501f63abc5e78b0b162e2be4b148aec979f2f3c3f28ebc979f09bc3d38407298a5cb439b40fb82b22f3c07d5629a5ca2af25e7c84f02b25cd42038409169e2f3c9b355ad89ce5d04ad68b70979f05644279735080e10245a78b1715f21f945768abd179e4b945854bcfa972206c2738bcf2c515cd642781592e6a22c4ba280fb1d5e5d1e3d388a4ae8b213cb9a8159080a100c5a788b126cd5d0e3088bacae833e64a5c573f96aa29eab9ac84f15da2a4c58b8aa9075a21ccae991e51579213e2c595d30dae056442788b12e695cf65578ac525ca2b42b9dc0dd21ad5ce6006800f12315cde5c892c7290d487e90f8b0c9acf2aac5778a7d15a2359c5145735ae662132b1dc40b11513576b1d800f1ab95cce2d18b212b7a156431391e30b353746313818d2b5d213eae9858b0dae3744427550daa665434b3c9479243e1d0c6b08a9925ca2a7a6e8c7131ba21af4535573186e21162b97c407203201ca012d5ef0049079e33784e903cd39be40d81411cde1082b96ce5f01f55cae446888510e659e2b94c6470fb95c9e31388a2ae4b101431688a8937f157c4df572395a25b449e4d3c915355c5e2c59717163d5c8631695b4ae3f1024a87800f0016261ab8ecac515a22a148928a9aae3703940194dd1aba6162c4278dd10d7a29c29bdc89f26f6178a822d045217144de3bd87c7226e2d6200ec0b100395c663288be3003a19ea468c8d112255c5eb8a8a171ba22872b8ac5b70b6a2acab89ca570b6e283ab82c2ab038a088aaa8c87911210fd60a0807482b35c1457883f502b2549ca9686d72aa15c4657385ab15915c3e57785b714515c362498aeaa8130854a04570b93360942b84c34309e95c1e13881ceae0b05641fa95272a5a5c145808af3160a52f655b94bd15cd5c16b828af715ca371c55a57058dae5beca9284931ba22baab22cb131556591454a561382c2058c1914f319e62584ab7fca13142a307c51456fb9576124c55f56ef959a124c56856ed8eb656a20bcc1fd038606fc8cd4159aa5a05e40ac8b18aa8f0becaa356e585f60e9285bc191216d5b7e15683a09117179444556d58e7a375a6bdc5db1af6177ab5dc261073d5ace00790a0ad4b0044063569b86ca07cc1284da99b525bf2b41c5a3163d59ee54482e714ad59b69c695b8a0c30ecc83041798e2605e2b2fc5f50ea63a2ab2bc7711bb509ee3ae827aac5358a42f143b38eaa0ecc7b156519106276cb3c564b8ce252e4b25800ca7cb005433793e4ac971e74b3356498cde13a44dd563d951a58c660f8aa2ab5313844f354e789c251260b48060a5f7261c2f8893ea5c70bf4ad492fb0015466e32a84e10e712f3e33784e92972531404647f58272178a32ac2f52892018213dc3cb05aa09a40f9829282f309ec0bc83f52ba62c5c39e8bce85d348fc32188c30a2e2474b18417984f605e452286d71606539c585417984f61fd45308b1710da0fd4ae9802115f22c0c5228a0112ea54b436b8abd05d2466c57681770be22a4c9718209229658f45678b210a9a24942be89f70caa22540bc90d6ac7b1564aee89372bf715640a082fd2b5230741d3862904de002a80cc67105f640628cdc3f504f6291457c8a6103be2c5cae993b52c910ba655e8b172ba6008457c8651148a1b5c3018aed02ee51b423f86130c2a2a4c2ac95dd2bf60ba4b1e8567126e452e4f38f3309c24e322b3c2fd2b510ba653081df140226f44ba8aa9276a452c174856706090ba60ef886d0ca2466c40c8305041211f417580b905d10fae1f483eaac932aa46ee8a7aac7f1e2c24886b08feb09ec58b83f52ba6008457c8b03148a54b436b8abd0fea58fc549964910da319c629865115da11fc4368a01137a25d48308894ac9309ec58183f515f22914ae98b17157a54b432887f515da314c010963f15261b5c23f8a01137a25d4309861504122d647a588c2ac7f) (ReplayFast.packedGroup 6 0x1c54ad785b90b32478c45795db2ac65584b6e977d0a792efe17092d92bb25584bb180991d361c545df8b1315f6291c53e8a63067e082cb6d97711d995b6e8b98b0c977f026438a92d92dba21cc5df8ab514e62b1c2a68edb15ea5da4ab14bbf81321c54b6e8e9b25b21b5c5df87491aea1d2432887151d3621cc6b18a531bae28da6baca511bae28d25dfc6512db62efc4578d74adb75b6c548578180162462bbfd5612bc61c54ab086d70a7a1d24bbe8a311502468c526453d9522290c52f853d154d5df63a48024ab7f56fc54155d981321c54aec576d867e3c42139c273107e5db4abd4273aac2407c8aa8b792efa09ca80fd01f16295df62499353a6a62962bbdc2b104455de6589877716355dde57b877715f95dd654a8b1b15de28a45558a632c8e3c0abb9c5110edd5db658a827384e62bf2b6bca6515822b4caf9cd9114555766bb182e12ac253b6a8b94ec8c6f199c31b527d914e228caba927caac743ac54554d19da61dcc58742e181321c2417053ef82be396a9a2c9b714f93ee6b678a829e2f0034ab14ce585ee40c2170c0990e2a0b8457d97631626339478b8b1b0eee55ec2ac80990b72166424692b885c3339478b80992ec62de49a287152ec63c5c57e82e12bb13c5e04c87150ab202642dc95af0b323cc49a0849d0932478c41088af10b64fbc3388f171f714fbe9bc8ceca68b026438a976319ca0b842ac80990b72166424686d7268a124c7e8534596122c54521907d14f10b862ac80990b72166424c849d1e6256bca688fc910424d049a2821f26f21cb439893ef081a0adc170828705120c9a5bccb79152d3396a32809919ca2a5455f8ad10a9a1c54b6b9533161a57cc53e56d799ca2b444229763152a0264523976d2dae5dc645788a711461ebcba5576d95a22114825cb131636529ca818c6499cb33948258a8f15062a2c9728a88a097026438a97630132412ca208ce52a66519436b976d2a195dbe5668abb133e2baabb6d5151d4e519445788a30ee25db25dfca43177e29e2bb6ce9b2eda35c4acd576d946a2efc5354ce581321c546725769915e229c4518403080a1ebcb9cc00b2e7156fe55d86c315315106a32976915f9339682594652ec6026436b9441150a28c454b8a8b258a59e4422865114ce082cadf8a81068a2efc3b8888319ca22aaadfc8af114e228c20184050f5e4c9aa20d04b0132510457e8a3d14e656fc4db8aa0ab7f22bc1b48cef1cea229c45184c3080610143d789bf001656faa20d7632096519404c86512ed23a6cbb694410e92358443992d2aedb1b5c45788a71146100c20287710f5e002c9258bbf222d5dae2f89428aed321cc58a92d195824b44578504baec6412c5bccb7915215d9e57b8af515ca39ec563504baeca51fc8255765911e124cb45cbb32d155d8e3878098a2c72b1451b8a9b22c62862bb0c3f117515d7e0de8034abc72a2ca3c95e2a2eb45d451b575dacf25b12badd4652a19596654c9659150544168828a82aeb32b4c3c08aca9ae735cc57e575395721e0456056d7adae2aaaba8ca992cb329ac4d58a34a993169c55d41159146045445354738b1620629cacdd12e492db619f8a60822b213493e409981f6026408a8b6ca683176c9a085e296db2c445858b170e822a4c43e95012ea107be06b8f36822b5d4c33180090132056458b8115103e157c2b08abd126e5d740f787b115da17c4afc822128e607c4427c725039d07be04c975d022a2af440f8b172ea600240ac975b114622ac21a884f15da188c5b6411581325d4c0048159022a34445b885dd0bb613849ca87b1169e04f409981eea72b056408a85db09c217745b88d112eb20264ba986632cb246dc099975f169d2db62f895f8822b0264ba98159022a2c5c3d787b1169e179433196732b3a57e208ad7592ea6198c004809901f605645d3975d16da5324baf8b4f1f26101495886012ce605ac0b2815f095611440c9939502260454265575f880622aaa64c4e729915d763869752aeb35d4c004809902b25d743d787b1169e5d6468885dd0bb604f409984e103df24dc03081ef21655d7604c8aa9162e5d4c3318a9302b25404bac8d1116e217742ed84e11ac21cf4b2c5759aa020264bac8b16aeb70264b4c57598bca0e4200ec0b900395d5eaba8f26acb357acb2c8b4e9ea32e9c7a85755880610145a7575381322be407d8b11162e1d2454988732ba65d4655e8d7115d95d3629684ecae675104580571795d2068c51156b9817e01c2a0cc6d72831393e00a86651c9d5a0e54194d50add58ee02c8a9aaaeb01e4aba55a386c2283a0aec28d02ba01829a2d5af268a03a40024b1f8b162c7a9a2d5dd006656ba980ca7114d6292c6858a10a113023c1ef924a9e2f54742764dd180f201dc3dd4d3f8f5e34fa426c531268902662c586d72a023c5ca8080fb2c7602646e893010dae1564ad78e652b4620842ac858b109a168c79890889ccb028473285e30a06177204cc0990b16056436b85310a5a4d0cb5c53958b824e52b1dd501260202640ac87b10f5e00242c586d72c763c5ab39cd11258e1462b1dc6630ab25774ad78821000a061c07480330bc60704391869aabd31cf48db8723110604cc2f285de8a3313a4688851927c9026604c86d72a49444e32c865b1182435c889857c9ba31c34980409981f61b5c41180991ba2)) (q (ReplayFast.packedGroup 6 0xdb41b78a7d148e4c845144d0595562a546828a2906ee576a682c3ab05ce0cec68249fb8d862aac54a809910ce16fc51491b114fa26ae1a383df05da5592361c27313561b0c1b697852ac626ac361836d294209cc4d586c306da0dbc9339465013227ec2ac92ab256242fa4fdc9fb0be2519c74d91f1258a284a4fdcfb9156d1b0ea3295e304e651944fd8a8915d61b0c54f49fb8132219c2df827328ca27ec7aa85f104e6519493c8805285149e67aa809910ce168c139946524f2284c6e492c594ce4a5e5408a910db24b142f883472ed6204454280d729aa27644a686510cf65a0c19a833317262dec23e80af252d49e67aa85f104e651948f8c87328513d5613994652b7d26ae13989ab15ca465c5758a9f16ce295a4d5c273135621cc96296791502321670e8a4c935709cca3297a523e109ce0bf8099115a2f2445393670f4e218c19d827306d20dccba5840525fe002c0079327001a445c788891884e705fc45688a701323a442dc886306760f741398a95160a2aac5688e9b14fa0bb48e289ab24f109ce0bf8c932eb505fea32817f190a53b4bd0946529da59d47aa8a9516362aacb2394d904e640b453154d986da37627aad46529da59d45bc8f5504e60ddc96c94d92f22124cbd64f55867651941b695171eaa58a2642c17f190a59d65778ae515ce5c3457854ed86d20dcca764c8582fe519464289fb1609321664291b11dcd57f6515914f8be2342a825cb1b294e55427bacf752ce932160bf91b1209605fc5bc94412eca5ddc7468ac697df5bec55a417fa8ca2fbc64297a102fe2bbc5598a8915e22a7c41f83ad229e295cb3d956d22ee0ddc50e514f95e220fc54f836d18e729c44d58a3a82ff545c6428bef28ca05fc54a8b1b1556591c6398a6318c240b67818377145131ce54a836d14fa26ac523417f82fe15646428bef205a51947e1914f2f4a31cc560514f8ab20dbc2ee85b913ae166a7aacf55155a29fc4d58a489eab17c460f8fe314d2453c5194d31ac522a0a0bfcc8517de519477397a102fe2bbc5728ab315122bc48cb8a9f158a19442a68f5506de34c20bfd5fd2f665e8c2f8817f2ada5eba0bfc37702fd5ece19d836d06de05fcb3c85f12c5132168d88c849eab59ec40c4c85990a2bc45f780991eaa2b1454f8a891a63287453882ed1a615eb656097a7955a5ef45324c739f862a0c54c8a5105ce0f842ee812b18e55e962f896c2af475e8c7e18a83155e355454c57a39f862b04556923914c95e86b9a8b04990b46c4642415da2c60c8c192951d02b946c604c8dc8990b2fbc77395fd17de46c4b3c85f11dce2b0454c8c852da146c65f7809910ce16fc0bf4befa8ca026445997a117de0cec1b983752a2e5e3c8d88aef15ca2a2452b8f11147546c660a97a328ca5e942f897a697df02645f751638136056c063502daa2e458c45985e528ca46c48168976a3631794b18502da05a15648b188b30bca0264bd9859910ce12348d88a8b2f5a5eec52657ad86da28c453386dd04161a0a8d8c0992f66219c8b188b30bca51948d8956d2f760ddcbd68a64a36340b404c97b310ce15642cc92c722c622cc9a792671e62126467491b10a1218040b4960b1b023a82bd9c5b920595ebea3297b8a05b458c45985e52f6e05febd7946728ca5ecc816817eaf6f458c45997b72f822a1454b860f2a063f92be0d7c106de0ddcab657c18132219abdbd7b7150a2a5c30795031fb15ede2f297b6af7f0b9c6ce57bd9b3a28aabddd4652f725194ab683772f5a2c6c5568fc31bcd5ecebd98a82af732a5c54a95032d85563e58d8aab2c8e563abdacad12f533654514516381325ea42f288631d72458abd6cfe32d8a28a45558f0314c558a67b69628a2c75eb4a328ee72c625ed48b18976af6b0ddca3397b4a2c755b41b79162af6f5194bd9817f0b4616fc81657ad950a2a5c54a8a672f5a2a22bdad46512ee51940bf97b31e7e40b20bfd46502fe2c6a816d02d14fa2b44a5391d5145140b68168c1f1e8a2a6a816ca6d205a29a2bd9cabf2f63307c54c5631951a58c458257af950a2a5c54a8a672f5b014c5405163a8ca5eb48b18afb163629f456886512a0635928b1c17f1f863f8c6199162af5b2b045578c8515315ea62f294652a2e5ea4bd5836906e60dd4bc792e11d725e9a970cae515e228ec57492e114e15eae04c8862af530264bd482d906e65eac0b5816508b55eae7cc86010a121fe2bd4ceb90132545cbd085e52f560dd4bd457a5af4a2b42bd5c86b0b7e5ea6bd3979d95665e7452b57a7af4655b4a6a8a4d1a16284abd2d2d915f62c6c32895031ac55e8eab68a82af4302645f8579f950a2b1454d8f0314315e765628d9114395cceb998a9090bf217c265579b954245cc5195799951628c45269173151d5e5e52c873f14b906be2df81aeaf2b004c2b0974d0bc553669ae94d8af273d14539579195422a2c52c8afd15ca43b450f578f82ee2a32bc6ca4922e62c3abc5ca8d160e2b9c53a8f4515915e2643c8c649b6b1cfc6da5787960a2a34b698d12aec70e6c57342e183d23b7204cc0990e120b84bb18b052f0b2adc41689fa85c3026438482e0a5e73a6c9795783867e0d5c508501f962a20fc80f4057949a015c532577d9d365b82bb4cffb14395b6e1ee8ffaabb31794b614bbf93b62992170c2e12ec60264aec8bbf0ab2) (q (ReplayFast.packedGroup 6 0x33be53290ff1d19336e21c825891d3082c75a424fa5b23a6caca80c911d22a545828abf15a229f42a6824f19b65de48254cdbaee254cc76d8b0c849f23a45688abf15de1694aca80c902fe026466d8b1b2a06093c33187590d2a1a2c23c967e849f2c14aca8b0d0cae093a66dc8b3114e4d9cba548e999b633bc4748a89150a57a454b48e999de5654adf8cdb19de23a457395e9160d23a666d8cef1f863a6cab795e914e223a457555e98c1e5a24746556f95e254c6560910314c94bd62df92f4a69f3a3473b8a70a5e72bc4abb8d709d2f57a45604cef99b603240bf8099115e229c45188631f3a33bc201840506ea3a5c3d7934e9d2f0dd4020877125b23a6caca95330f7654c429384cd08f23a5c5648acd146e1b849794e9786ea0cec94d854d197e3a5c5118edb1441336e74d80c902fe026466d96292ade5e2ab14c6630eb21a5434596272c52284c541970d951259e4a6a967b9a162932b14d59502ed589e4598d2d05b212f43fc55e995663d14535468b8b7e1a2aab7c0990192336cab78a89150a2a5c49e8a8eabc7183c71455bfada2294c3448ad2aadf02640bf80c919b63a6caca84c102ed336e45988a719b6218c9b3840506ea4d3e00792ff27c20034005924525f636444c34c2183ee0db4939825b04ae0b3c1114305816e16a46108e5b060946a64fd8347141d0326064817f23522aac5688a9514fa09cc93ec387145146a60648aab152a298caca8abf0132341443391a9238f0eac8e351a98b7e28a2064c0c9222f2adcb69882d2c7943c605f8322a1db153440c8d6b0b02196432d80931762230435c877b16b140c6a998de69c9f21cc7274d55ad1a277c39c40c981923f0c7738d5515122a5c542860f1fb1355604c90311aaa42862df8c8c9aab03246aa882d109e42845628a9f04e629c2850c82d0be2307c54d8a691e8a2ab26aacfc315062acc5578a991aaa2b02818c0c920624226aca975ca06356540648ee7013205dc0958f7d8b7e354a095d5950256213c4458dafacf657bc54f917714ad222e2f896c4909f28746df8a1482572acc54c8ac114a243b450b40c982fe222c0648a83105a213c095838786de4392095c09902fe2a145448a830b4a5354b3c812b103615842af890703e236ba095c17f0c6e04ac331967310420be4483412b813205fc4a0927d025621749338386909f03245408a4d1506222c548817f0132299c4a092d9067a367450990e50b7e0ddc1c38a3100721b846cd425d953256541d68f7c819321cc445817f0132213cab2825d192225041c3926701920ddcb668e4e9cb707448784e4f905a5b0a064d46701912506958881b19ee15242938384870f134426991a90a620e16aba88aa84bb05fc4459565109e02642d185bf10ba03241c2881b103e15842af903126be01d4039898300e209743464385813218dc958812b0cc659cca6c882127ba1a3417c9627006200d4039898327a609764db9116825718dc04c812b070a057440e82f91cb6017402d815f0ed609742ed43858bba178c96385030c024d3c3b581690646207417c825daade1a52095c0791ba222ac0c495cd0bba178c96385030ed613b4332869481930264af78e4f1036152c2b0855f01da578c06483dd2bb222ac0ba87b1211201c40958697236e1c8c09985df02ca064a095c1eb2476453c84e40c990e657bc72795e30192157c2b0881b25b20f4c1c2838704ba04acadf88ab02ea1ec44a0924522464284781808e92834b6443995ef070e04ac076882d0132064c03881b502ca177c39186970d2a07ac23c923b213a2504bcf55bf9036227439d87350b9a46dc0b692c5830606ca727d5ef258a0f744558e4f2b7e578c0ba87b12111578e4168f7cabb328541ef8a10ab7f02646e88133027a198cb3991b700e220840e086969c9f0f7445585dd0bc6140c300852d02ca393c33187b1104242240c980a301d94b1696c95ef10e60e1c09592c4ab3b09cc50e52c5905a4b12ab2d6cf294253961bb90e4a9433db45358a99142e0d1c93c484f911605fc04c8863114e228c86e927d06760f7415a866324f2102c0c494a106da0884a6c881f0ac2157c03881f1109e1a5aa6cc6632ce65672a50c82d0cc621cc1bc92c50ac2157c03881eb2bd21a5a962c8732bb21772445c17f01322f2474888ad0f4e1e942df88a707ba222c5428a81264e284c9628a671d262932445c8ad114e0f740bf809910c60cec5e487a50f4e324c2058183031249e4962882d11154b1645688a70132218c5e487a50f4e324c7658221258a206c40f85610abe01c40f88bdd29ca073a962c1892b9a17742f1850309da199441083110d31222ea9983d32bde0de4727881b0ac2157c064807103d62f7434b816d0e7a222a727c5dd0bc6140c27697951c9d49e65598a99224a285a8f8c8731031471e17391769f73123429b84c884e70f7c1394f75983e29a24fdc33d06822852361ca99142e3db45358aaf04e70bb48e3417f813205fc13986c3115e228c3b889fb152a2c1455f8afb2ee22c4c53e86510db2218c43085bf022a0bb419d836906e628a4bbe95811a1927ee361827313f60cec1b483732dba51947aa8f75270e5b4ca3c85f10e92295c6eb8a3a9eeb3dd4b6e4f55956a29447888a3493f705fc36188af2f551b0e13994650d862a5455f8aef15562c4c4fd8d0514c6) (ReplayFast.packedGroup 6 0x54d4bbf85bf1e7e00fc23c889b099e134c941978b8a16152212ec30104b934861808d21150a2a0cb3c90892dab2a246ca8a130c5618b445693270f4e229415396d521ba2a2ab6ac70f1e7e1fc4b6a8a309a4320bc17388731a425ddc6b1977dada2307c54d57778c062a646bad13f15813486690862b0c5a0c046ba88ad0f322294b2c90dd10e6440c54f96b315ca51744e382a70e7a28ec38887f0acb30c04af782e722065dda6bac8ad0f322294a50840b054e437455a8d750e2259626bac7f10e7a3cfc6ba4d21905e3484b919785105e21cc18096c3243e180c7148ac09a4322b4690977d2c1a5e1643982e7105e358abbec70310c652841bb9750aeef28748bb8a9e9a4320bca8648fb85a607d48d6430d8cb6196432888351a760eac1738d210bf220d446988d7117a23ec0588309061a0d440f1577180ae425e55e909715254d3e41a80b90be615ba8e3c1ab08b1425e9a78aec8e9b20d482181e11186425c05c856e83c31d340f08be2876f20d41db42e9805e0ba2889c8132225055600d8154a0c320d48e34789905641823c3c7890f0d46d632d91b4a9ff223ca7f541d8eb250726eac2fd1ba936161e88d84841320fc104559985f25662a57c6e1295d53463e194d0ae4f1ea4b93866918c6316c451863100da1b5403782ad0e7653bc282931aa89f211419980dd01b6513a1dbc353076d0ba682d82e8a08b1694822576b9092358a889c807222538ae4248e2a82ab416c0aa43eb90da0faa8dac84923690c1641a8304ae3320ccb8c4e83911e3a0a971c14125c54e6e336939aaebb210463256b5906a35aab22c83f2c8941be447906e9feb3fd4b5a541d8cc65072a2ec82f28b943460fb90d0a267169489942c7810a0b1a6eac81d1ba94e1643793849b0f0ff46c3547d85ea51f2700c58b1c0132de2c58cb692ff003c4bf476d8cda1db29c4c27127112e663958b989b0b016c6c2526d904a49b26dcc8491b713e5e17a8f96968f162c5a343e9907e0fa28bbc83522ed477e00791deab5b18acad643b390560ecab1fc8412c7d47461fe91d096bf55345af42098dba082223fc82b08fd39864178e60a08720c482146858d0a40ca8c0c05f2301566602e9598ab6b0644ada54378cae50da4b3c5b312cd5d1641692dea673005499c53438c4e4d0ab9ac84325214cc62d6933099bb162c66e4c9f8b16327a798c81f1e615c262c59708ae5f1ec4b97569b85a65a6aa68c69f29a157762af95dc987f30fc68854ad85ee52b271cc58b1c715a9e4138e14a6171984985483d8db620f298ac66726293a7e2c58e9ea0cf210c8334b758b162dd26bbc58b1aed3ffe3388ffe917f162c45f4c818b163202429c58b10a521462c5885097af162c5eb4b498b162d229c1c383270546a620b91a896630c04598550390365a9a9dfc2f7277d4c6603d9318a7eb223ca8148a191424fd2989c2f5262548562339214a4bb0a4492e420d9186234c5ac820d117946b61b891acad7f44742405673817217cc4ff564d810602142155133906a44cab23c6110337066c323420d8ef6083435948978ef22d621f4c3e90f1a225a768c78504223b42b1dc4791b0556fe3ac9744aaf317c492d534fa2062c5a98eca9917b629428d8d63b1551445e3079290a05b295c5078939149535066a08aeaa03f16e42cd4fe3906235aa7aec5b918013c0e3708d489a832aec5668a2514f22ecc8eb4d318b7e2182682ca57141e292c49c8a6498435e7c529488b95662a645288f03142d05fe2af85e281933d7455740578192156404c91b100ae0da41b9959502fe545cbc7888b10c21664459848d203e55f40bb877714ce28c410589418dc21ae2445c5b9019105fe04c88af1829015e8d880c90ab205fc04c805724ce341442e859b0b32222c45c8941268242fc798849d19063a8a445d1b11a0a2174064817f013222b44458c212c9a2c6a610c09902fe03248d88d0510ba222c456805724ce0db41b7833b1842445a445c5592ce6222a610d5171a6230845408a97263a2a3a610d51718c235048e48c209a833f8cabc4d058192026460a4c61955a2bc451590d9224906eeaca8abf1a0a298a02bc0c90ab205fc04c85b910c2166c2cc849d0932015c45c934118c2198c41080a3199e07040e386990d2e12cc39e87610e4622ac1ee81bb04aa576c91d95952e6a00945408a671462211c6fd4c619cca3a8c2769447049d015e06485b901322184aca91b1115a015c54a8aef1556298c58d8c612c8e40b2445c5590b36198c3ac88210d2e028c0e08cce80af46c406495952f4215642cd80cf1f865654a8b888b06ee015c0bb96792d7d222ea8b888b15062a645288d4114d546c68d880c898e749cc0fb825b04ae0b341114c2195ce3084639531d94ce36be1f38a06911756544458a891b5e287279bcaa71b3a2892127c5050d29032604c824f01920da44a38ee72b7e4c7404c80c9049e0da44a395bf1e6e2b245668ad3269e29b29cbce1715954d3e3bb93969e6f3cdcadf934f2bd22a229a7cf372b7e4d3caf48ae6a69f56fc9a78f36ad132abcb3fd467172949ce0f89272a69f45243bb934ea29357a45754f37813205fc064824f06d2251c7e195bf1dce2c1c54b96f1158229fc979866322920bb406b93b71492082c79b53b783ee4d7c34c8485276d56fe04c80c917e2093a825c50d0d29))))) (q (q (q (ReplayFast.packedGroup 6 0x294c42281d514be295c315862d115e4bfc89188a50f62297452895951ab6298a0ead5951eee18ac31697912245024e04981d5156e1ffcb48963083ab024c409812b0ca23b1c5428a4d1516015c30181d514cd3b1e049812b213a015c3ff86032e46204c91d929724fa2a7c53485a5070e3b1a93ed27d14e24b4cace527d902616947f98a7d172649f294bd4a1157d48ee3288ab515f62a847f98ae4a13b294452b8a4f14c63fce3ff880d075a4792427d65d14ed024e0498ab715ce2a8c54691c91609024e095884f149a2a144228a8100ae180c533909d1522024c7f98a96812742745488a6729aa2a1402b86030c5618b49938295247628c40498a8b03ab2a2454185a5252d024e5418831150a2a242d2884513b22534a6a8a952cf21ee4b4190b90afa0754049973aa4772a245428a830b4a535491d929797260e1c509523b950a2a0c2d28845151620c461e85bf152a4a5c509509d94ce2a145418a890b4a535402b8603152a2e4c5098d21152e3f0c7f24f75a27e2a7a6baca33295e29a2427c12b109e35d2763cb931429358e50f8b9314e522864db8a0c909f015c4508603109e2aac5318a7d136e291c61e85bf135726ac514484f9ac648ecb668ec7213a21cc416884f06de4394a149562909f1694416884f1ee9358e4169723105a21cc6b18c3d0b4616fc9a2884f8a9a20b45c9884e9ac720b4bd28a56914322847738d62a1c701445774d63a706358c5688aef21c62c6a6b1c873105a5df46b182ed268b29a48a18c1e9143520c02b88ad1d961c3c4508aab268a291a450c62b0c5a22b44478873105a2284601924b2aca4f82450c82d1142102c153945b0e7a1fc2a2dc8731ac2516c441556585da5daaa41ca5714c65654abc4d7580ae180c0958a99155e29444228d75157e520cab79565156955be55d8a99075a20ac3a4972aa9435284b6785bf1879520e5578845115a3b2cba850ef8f6222c4168875921dd425e5769483162d04ae0959096a26b083c86b50898ca22034563975d15ed3c361b98f0c8d571aac64a425d8e2a21820ddc9ef14d904aebb8825d2f0e201c40686030602194432b81bb0256422454b8a8b151e22443bb8a910e0658a2844d60d101a201c0dd812b0ffe422418091350c06565cab791032eba2baaacbc80d16365d74589525b96365de444851358c062b046328abaa1130c047bbc70f02ee393e459837305b231ac31d81911eed04ae0dd83010256422454a430d93be1cd2095c1bb100e1ffc180817720620c0409591348377195c315862d037622bc1868d95951e5eec99347df95965eec9f0430d915e195c1868403114a1ec4586921f1a250c36005800f001a48bc97d8d1283771f7cacb865703762a145478d95152906ee92d8651061a06ec57d430d8602520c4d48aeb12c227b454f830d0bf6393aa41c7ff101a0c04bd2525baefe440c4d48aeb12c227b454f830d0bf6344a3efd5970c5a18ac30187df2cf25b5454247df915a195c32888150c9e1f7c86e8afb15ca17c418087ff24b51f7ebc287df23e3525456847df8fbe47c4a418aa0af0b023c9228d9d245d565e3288a83156a559455f5283a9422afa8f8d28318050976bc397710c0609748f895971dce5e145428ad32f122b32bc2d59723e25e14bd6ca9115122a5c3bb8e8d15295e16bd695971dce20d4bc257adab2e3b9c8f8860315062aecbc48ac0ab2f18b431591f12f5a565c54297af2f795f065479533152a59e468157bd942659e46c85597a3e218ac31697ad2f5e565abddc4032501565e316862b0c06565abcad7952489565ea3397bb2b2e2b42bddc835115e1534bdd922f2e9622943d88b0d1a6a29f2bddc54d22065ee650e97b7972629c2bd6c8af15065b6420188a50f625eb2bd7c3750b7e39d2bd6cab915760c04aca8abf07623dfa8f8c8b323e23b9c42293670c5a5e449f051f1a3e253545418a892cf2342c7058a12af3f18ac3169791264d47c6180959505ce5e7cbd791f12c1a5e1617397852f59382e1ba85bf1c1547c6bd795950c5618b4bc893e1245e15348f857af86ea565445997a302ee0b643888c6b0c7606448e357a38c5618b4bc896d8af3f180cbcf97a306025654bd7960dac1a2b42bd7d7af2f6728748fb8a70af5f0b9c88197ad963629f443c976aaf5728ac5c98a7eaf473a5c557579f8c0618ac316979127c24914b6c9795a3ee492abc8c40318055b66005800f2db1097612e87fb108a5c8a601c8ad2e8d0976bb8825d18062a52bc7c7772e6a299a818c5bf007e1c54810863b031e061479e4c03aee209748188c0283770c040dd90e4a0630c040dd8f292bb5300ebb890310c060c046018a9b18420f7c5364c039806576650a91f714d1300ea338c03067a0d4c5084c03906a0b9c60190610a9a2724aec8a111d2a0b9c248848f289d5dfe555906114515dde1bb8f12adb300344c356598ee62ae2ac7c3ab22ed54d633192838eb253ba89ad58f15dd40c612e8abe9a431c3c2df8e9084bb0c04690825d150a2a04b3c903121123656541967915122a041dc92830cc636545098709105e0c0486e90e511360ddcb95873d22694a0e417967684bb20bc12e977d2f0a5dda12ecd2104ba5964941910325a743941bb909ca50721cc41792d310e6440c5758b6715c909763158d2106020974a50956515762ad4b6c87490db2) (ReplayFast.packedGroup 6 0x2114425809327023df445585670ee21ec435896d9091a04fc4df914d130d3df6301871514d63df4b445381880e5c7a1fdd675270258ac2f883fb1cda2a821fdc5f107f639b455143fb87f65bba9c0d67515822ab457e8b150be2381e1dc8e06a54729e44fe801d1bb9457691c8b6715d544d6963977297df18b484e430b861655445f7807b00f20c2c77395611096024c9c08b1b160a2afc57d93df2982139c3cd8bd9266644d42f295050bc201d409c866f2e8144d6a538a0512f22aac5778b1b15a244d453e457589ce1e6c6f48bd900e90fee2d285f110da0fec2ba8c3297df0c2caa8884b01260c2ca6c863b0316063c0c8816f0c063b9cab08bef15a22c6c5778b05157e2aac4bc8a0515f619448ae8a7d298244d48a685e5266644242748fc722930bf47cd91a7254602aa5f7cbef10da45244368ee72ac23ddca49886d290615341c1865128b60fee43687d90c3e26644ee8c331d1a0a8495083faa9b30c2ca6c955194a6295c5278a6314ca014c52554d986163b9cab0884b01264e045688b1b15de2c1455f8aab15f6529c9ef8811298229f42d2854d140a25e41f391350bca2e44688895f036e528619e894324820cccaf8857ca26b0f9c2d2854d13ee250c920857d042244d29efcb050ca245729c0c30b17de21b48a4938106162fbc436956127be524e55094791bcd4f7e4368ee727be520e55196d31bcd4f7e2a6865127be516ea148a70a883225444883dd0ee24062a14c86d1b814f7e43687d9254229a29c0c30b1eed37a63378de897df55845568afd17de29fc40883b9067a4d16560949b15e217c456996b514122714a49801d060d2fbe560923915e11c7e2df870f10cd0c2e4258093165622b49b38bef0c5a1c7c891800b2db200341858d212f092fbe4568b2b2ac2229c2048bef245d4c9e54d92d39cda2b423fac4e70fea5d0294bd11b1bcd4a0688d8ac115e22c6c7f08d70a4fb550ca538890a477446c443515d95a22afc53e82e52ed54526b6891379bce2a6a876d22f011e5acc9f080532495427603b813f0bba178c2818f01258e18041d2816925c64224276801504e94226274827100e13dde5578e7395662a6455f8a6b00a62b025f7c8ad1656229c649950f0812002c007891912664bec739465badde2b1a1f6d66314f90ce65f78ac0825721cc43c8b1a8127024c09581d596322a4ca369652825707540498b2102562984a658acf14f62a4c7bb8b032112195c585909d1622196c40a864f162e540455e854d15da26f45008975226e180c308809922922914370820b03de289c87683390b020fb41b3927287db2a4c500897507ba0fb49e888ab21ae1ec40488b4f126e157ca6c50ed8c2218342f888730af643b20f7c20b03dd45261b2910aa26f26f450089750cb619642a6857f01b622f48ae510b83ee1c3434c927326be1214b5e509d91621e64adf972521de2d3a844ca7b157a2bb45498f77162e17c443995010a9a2c0c4de8a0112ea15ac23c856f015a3e4c5888e171302221c69d8f4b16161cf43a783a90cc61a5446194390dae29145fa9137240d3dde53d8b0315f21944ae98abd1eee2c5a7c9c8b11f264d9c75797552e8d3e4e45888a726ce5d52763c1f724e6359274bd1af1041359612d8257054a088a0eac09303aa2c5a677d6151489329eb9f8a92900f359453d41d581262af45498aa923922bb20ddc6632215024e09580570c06024c0dd81d5156e5a4474b8b050ffe2034315862d115e272cbc88403160222943d88d0315fd0756049812b03aa06ec32780570c06194432b8807194e2b4457d8b0d2b2e0da46774ca78256024c0dd81d5194e201c32b86510c9e3b1c5428a891f262a2a763c80700ae3f3c7e686570ffe193c8448ec715a65b445658e8b0e7a1cd44ef91469d8f015c3018ec71f27015c7e78fcd06d21c2493995e9161e4edc7c98d171e9218ec1138191030a1142844c0570c064224a204ca78256024c0dd81d50ca2329c0458a8a994f04ac04981bb03aa201c328880d0116329a763caf113de29c2653cac714e62bf46538ae499df1d64adf87030d2a18ec2448191044e013a403c6570ca2204cb1080570c5618b41b48947115e1f7c3018709100d2d569c097bb2d65201e2d192d283ab06ec403805714b629345298a5703aa298c32b8a5d19de18ac31688af25fe4a0489141bb80ae180c0dd8ae7156e2a345828b551d2f5a145834b5590e618ac31688af13965e442018b01114a1ec44c0874115fd06ee7638b5519fe06ecbd68a8483772d5467f8ee700ae180c0dd8b1b2ef255420ddcb5500ae180c0dd8b5500ae33fc301909d1d2e21cc773923b18ca452291dc54d29360e1cbd5509dacea5104bb297929b2b12f434a41bb83762b4a67fc70f17e12d5602b86030c5618b4457909d24762d546ca8a91152a1c6441697c096ab0da44a388af2c4248ec5aa87df159a2b44b68887d19fd2d5674d87090a9a519494b887324fa2d5453852978a9a168c94b527d8a9a168c93e929794fa16fc94e527d8a9a168c93e929725a729cc5c985bf143d4a5e4398972a4fb15342d18a79172616fc512523b915e58841b496d908062294154845908a616fc9ef509d80ae18b431597a32f3e5e44045922f1d364f8492594651eef21cc6b24ec780ae180c5268a53108a075452f8ec72f122992763c057149a)) (q (ReplayFast.packedGroup 6 0x232c1f188de8857298c52b8e4708f216942f88d6b128a26344228675061610ac51682c3040e2fbc5078a2d0e12439452596e10676082c3278e5704592fbe0578bad917a243cb5f442b94c6295c723830b0b4a17c46b594e5044a16944a2898d141e068c0578a4b23523d0406b88bd27b2040a0e9c01d02de02cc0e98aef0b4a2eb4370842b148d2eb65028979108a2eb4523835114fa0c1410580db1d692eb657785a50857539421541d382de212c049801d0166074c5c48b6512ab1cf43a08ae90cc6468469f8bb52d65074e1dc9595108a153489385f11c8e11e40e986d70dc2255451782e51bba074434c864f0cc620644378a4092ab5394aca854d26020ee41728ddd03a21a643278663103221bc51141d38b4a17c44fb854d108a45bc723912718920ee40e9945b06161ac633a8003040e3d045174461840e000a185c845091e118435841d388f216944fb854d29ca1c2caca89c9260221144a18ddd03a21a6432786b10d662fd42478bac82df05bc760816f016600740e98aef106a15342d28c2517dd074e41a88450a9a074c6c58af083a7391c23c81d30d1e25520e9c5f1077220d491d416f82de02cc00e884b01265654357830b19aa074c5758b2b115a4d9c2fb96b299ab1b5c58988ad10c634841bc41d38b4a309435786d7108a0ee489385f11c8e27dc23c88c51a4227f45218a791286377410581d103a6490434c83e30c9e435c35d48c5944a2cac45693670bee49120b7c16f1d8205bc42280b30a9a20d472580b3106a05bc2a6801d0b4a30944628bef908a359a462c835077217c47238479252e1a3c99688868d1f1c0c0dd416f9096024c35788c5016605bc5f7868f1a422baa347c5a518921a3a5f7cd2116251a3e2d285f113ee34844fe8a4314f20c1642282070416250c35c924107c6435a0b7c84b01260074aca88c50166519c612816f15d628745778703165622b41a983b926ce45dc18296b305c6206c5f7416f885621142f891271c8e27dc51289c9141a11e43818b2b115a081c0dd93671446491432b943702de1a3a462c8c519aa3b0652b931f14c93356462801d108a02cc2a6883519aa392e5788aef1b1729c4355c2e5067a1aaca144cd5906a169461288450a9a33546b3ca051636529c2be8491091e0fec53e4cd58e1617c47238479252e06ec4aace8d162923fe50e8db914e12316059801d1096024c18586af94be2cac4569367224617de31685f58812229a185d4e52b2a519c21583b9061628745b09176885728a405b83531acd0c2e38588450a9a17c48938e47144a11e40dd8a232602195c4378dc08167212c049801d156e23145288a9901661ddc560842b0dc228d4a7288ff061510ae55b8abf0ef21dec2158a99146a0b0c5598ab70bea03cc51a8351133a27845359295128645b411945f595320ee4133442b91fe2adc3bb8ac115325394185c771142e0d4c535830b05ca3b048e2430b942e211453582e519aa1abc16540b39096024c00e8ab715322acc0598ac10c1e0c2a0f1c74d156502ce54c8ab3118a29444ce89e112aa565455f8e4b03c6183430880b30dc228d4a728a1706a6068c2158e1d0bee17d42ab442b877210aa059cab30c2218344ce89e112aa02cc50b94e51b1502ce85683530f9602cc2ab41e39c962a6455f81e30dc228d447f94e5142e0d4c1dc8885102229ac4228a1705961a9c66a53818a7617d432141e39c962a640f18d8b9b1628d2725cabf0e7a1d049c041e395662afc47f8e4b03c653660d085f70c8d4e0655c8663234234fc9c08f7d2db1078e1dc81e328b71d3c85648ff8b46519c46dc3771921078e11289e112aa19d446d88ff14d637747a081e2918b294454c959515761d2c55f83b90e062314ba986630eb21a5c0e88ddd14d523165598abb0e962b043a6ce8d157d1d2e59588ad26ce4e04b6c81e18c5a229a06cc6d90b4a183c2a68e95091e12440f0874b0e9a4d3c4928209040e235c5ac80d91189067e0cf8646a89f20645b0c2e514e10fee17283e7067a513a185d73514d503fe0d180d70b4a1534422867b01fe47d45bd8e5308fa02bcba14051805e00ac8d9401d861655844258093003a296c5288a5714b2298c52f849314ca01448d093df176a448a028c5f125b5007618595611096024c1c1801d2cea0fec5688b05157e25e45028afb16262c6ca53854d0b4a3a54248848f00a23bcc5d883ec803b0c2cab0884b012600745688abf15562d848c4d3df234248bc5dac4091ef92d8657d8b0516261b643288aef0b4a28144e08979161a2ed48b98b6108f2291c1db848d0e2a28a42df9188803b0c2c4258093003a2a84a3c92a31f5e3872951d3df1c0e3df4b9c91a1a8b60bf40a092329efb04fc8a6915c9c0f101ca878409001e5e0200ed56106163df44258093003a2a8cb698e071601007600e92a2a2bb01dc31694832e913a1e2038409011d00763a486510f723a1c8ae8a9b153e26644ee85a50be200746b5515da3422e248ae54938b7e354e38a8d52a5472b345758aa729ae5b2c951548389d20232951c3b90b4a26e472392a30add3df6425809315322ad455d8b6710de2ae49ef8f7ca8b71ec4137972f0cde13a439d4f7d956e2d9c4378ab9101e1b643a4865123463a1c51a84791ef94f7e315817509ce1ebc5ec954d2a9e178c963977307321cda7becaaf156e) (q (ReplayFast.packedGroup 6 0x304971420789c2121c2868ea512be260c49f820712f502c6001884b01260bd4058820e88572e24a7f8af087f70dbc160430b8cc61d7c270968d2dce37bcb1184d70bc60504b7543058e160db49af42c185ea49d493b832303f2030c030429f8e123daa107cc831bd2158492f8983127e257c103c053126902c633182f503e209c4a7b876100431d7c32a401d8d36008434b40039096024c00e8003155e2a6c529883501625b4456883b9040e02ce33191a1016610249f0862b1a7e139c3d788a30ec20c12103ce0f159502ce8d081751efa4f82058c00314a62a6c56996d125a5000e00e884b012602cc0018aa314b620d40588b052da60ee40db8e0f15fd06de33191a1020a10244e5862b0f5e26ec27388a30e762f649d5937a820b46840ba8f7d139502c65518b07160a5b4c7364003803a212c04980030ee202c452b80df15e204145758b2b115a2f249b3862d2d6504165778b8912aa517206fc7710eee426c3c090f515d62ba43ac95bf0d2e531439987352d660a0409f9089289a158417e909d1f36063c93540b19096024c00e8003016602c455580df03c20af455387731549037e5568781218a2a94082868e8163212c049801d000656543b888450166081c447830b0be202c435783b9036e083c06f86030c1a18445e489fd137223244978e0f0f21083e150829f2481037e17285f10b4a223c422854d128645bc2be86a9103221bc06f41b7877217c40db862b0c5a492c59591a11c1e2c220dbcbc914f1037e82d86430a3649bc3c840b19096024caca87710cea1dcc06f80b114ba198c8d081b70c564bb20dbd1a11156228c20491231376139c18240b18ef21dec3b883b9067a59342a688450b4a45bc4a18e470be20cf4b5a80b1003644cc4718911036e180c45583dd2482083c160847a836f1694422845f2702120206fd59514961dcc2f885a50a9a3094723912713ee11e44ea80df0cc629da06fc84522de1de43bd80df0afe160430890d7260206dc38494e52101037eb2380de86171dc41858b13165622b45e493670c5a48ba185c9c1140a25e4531888f0b4a5654422854d0706170c3b9877b0ef229f4172833d128623244408e2b10321aa488980db0b01081e05985a51096024c00e80032b2a0c2c1fd842b14ca2c5438183b90be23874443873d040e5262215c7710fb24c1c87f86630eb256fc34794c50e661cd48918b5321124c4c2b08c8287f7212c049801d00061dc4059854d2ef22c6ca5387032a86198c3ac95bf298a1a5c3998735245e26bc844856105fa427453e903125390c2e3e1877729a25de453286630772391c23c8a7f1bba07448ee41e1965622b49b38e8703c2023a15ec663057a3a1c31587af1376139c451830597b20bae39d954d26f50af68d081751efa023a11ad1a704e9081e331812c83b720d458d89571455074e1dc907e82df0f8c15e8428825b1a54082c4791c8d00f658d94a72521000e42280b30a9a00740018a4f153e20d42d2803d020a28cc3708aa715565ac423c868f154a195c4378dc114d1041652794e5153e28546c880978be22aaa01eca9f0b4a27744a88a4f108a153401e8aad0c1e24942be848d012e28cc1038a6905ca0cfc06e820b01b60cc41fb90d6812f2a7c2d28835012e28542df918b08f25ac204bc0d714d100f611a8a9f0b4a293c41a899912a2211455596b10be236444fb8a1529ca28cc6908207154e22f448782350cea5afa001c8450166153400e816f0f86074c0018a5714ca169430789250afa033c2468709012e1b8401e8a2c812f1f0c4228097145a292cb7083450416205464a40978a9a295c30787090b4a21142be848d124a033c01ec1052059000e0e98845016615344258093106a000c5c480970cb2513a001c16f00061b84059883503a621142a685a5184a00f452489cd0c1e15f4248848f07f628ba01ec01d29ca00f2082c377007e16fc79e918b09a24a9c24480790a91034e67b8548807b02cc2d2816f00061b840e98845003a19d40698a11016e0d4c0d18d91197e04142f7803d08be183c53f40d38a9a21142d2916f05ca0cf40698a0916f628aa069c8450c1e3254353857c8007074c0018235012f2bc44f689611096024c5c48a710c3e0fea001c0b302de074c00e884b01260e0c2e1812d0cea034c2a688450b4a45bc41a8c25269e08d40018a2f012e27541a882c3040e17bc17581db170615c211ac845091e569a0edc8cb11a600640ed823485d7211433a830b09021ac448982eb1fa6013204bc845145e081c2a688d08007153442285a522de20d4612934f0cea0b9419e89431e8210ac2f780030ae202c404b830504163254504409785ca211452489cd012d10ae2a688450b4a45bc41a8c250ad627dc185911d0d61034e2a688450b4a45bc41a8c25016e0d4c0d18d9112ce32fc08285ef01a60c2c230803c825b007405981d3292610aa04bc60f07ce5282001cf410a9a0c2c2b484810006243c06d809711e204b2468c5a522de20d461286750ad627dc1858bac885708942d28675085602dc1a981a31b2232fc08285ef061600f601e88d1090110ae41a85a5184a21142a68a2b1392183c2be8491091e0fec50841d382de02cc00e959503a627444c68a5708561b8451694e5141e292c5bdc1a30b4a21142a691a901ae47d42c08b7b02061844353803d066e) (ReplayFast.packedGroup 6 0x324c2a693670c0618b492596b30b4a2e4c69088c48cab0bd4338827112aa512c3cd800d027e0e94b7692748073000c0bc884b01260bd44b386a902023f340bc884b0126000c17a80b112ce00e435494650caa4ddc08081410826002ca8291a70742149492e82db0e1e1fca32ac1010282206c17a89f7032244aca338e5f015a2eb475241018282206c73788f10bc500e64b3881b000605e4425809305ea09ec354814100723f3413785e309c2195201cc84b0126000c17a80b102f2259c354814106da1c4443385a31dce519401c84132a0a159c1d085e50c0639cc4a1881b110100f6448886d007900e6425809300060bd4058817912ce1aa40a0836d0e22219c2d1827b1036519403c89f7057a2dec6b29277015a151c26280390eb64d542f28d6b153229ac0648a17068e04024b3c0031096024c17a8f2112cd2f065828afb1636291c6518a7c975b17946b58e7297070504209800b2a0a0e8492e94b8857b05042b082f500f227dc5bd831d08423e6c15e4b7b828215840558fed25c527de05f80e30155259e4258093000605e417a86a892ab1e74137944a807b2aac01e8a7c8d5337a42ba893500e601c487641798162212c049800305ea05e48d08de928ca462495193df12ae4574354924b001601acb5991df011e5b644e5864f10923e8c01892fb0b4a1b644aa890d068a082c33e8d6b03a202b4441832510220dbc916833492af4684006950f1ef91aa60bc80031096024c17a88210ac2152c05893df25464624a328de92342457466b925f002e00c401a8987130624fc97d91df1d36194436c85a512aa24341a2820b0d0619f46b581d1015a220c192881106de0cd42bd86a892ab0db438a93d282f302c4425809300060bd40bc881b0cde19c4a3296751172514c19c81410b4a317c8de892f03c217c44a189551cde37b47e68f9b082525560a082f524ea0c6427080ab1fda178a4a1cd8f286907864e981fd051a10820bcc0b11096024c00182f503c2004413888b902f2073c4a1822105620acc77b49439096024c17a836d237a3b7219cc339156d05e64258093000602c40f0967528ca09c40f481ed02f2195439e97730a0a2f647e785df027e48d479983a9125e3d8c44685f1158124be6ec8b1a83c3212c049800305ea24bc4a18321064e0dbc8b183a51bda09a4137841303c201e403895b50f7e03045d38060928749d41e584e103c2514c2b08141117a178c14b96e6925f212c04982f5125e07f44e9828f051a561c1cf492f9096024c17a836d03e60784a298561028222f48cd82bd052e18ecb738f9b11e3138493a48bd8ede5dcc5e042bd8282158417a82130ace178c1c584e128920c8a0f0c4e90abe06dc3b797730a1e34448848ff10c7506de2af84e91bde54ecb469623255502c64258093000602c40db87c30e061d2c7488b2b115a07842d19367193a3b2c7d98e9b118a0af445e86650cce243c00588f0921f18b4ba448f18cce199445692491246243406b91d50416180c45383dd066d22f617a88210d62157c3c086a700c213b40f8800d2c1604e431685de8f031d8c77c42bd915a1c0c748868f0f3212f4a0e41b78162212c0498003036e0af445e87090f0122f64258093000602c40db81f7117a234655b8abb157229aca578a348f03199c332881b1096024c00188d111e2243c1b7878100be4b1c7528b910a5613b2487c6670cca206c425809305ea50d41909277017e0f2ca4384891fd61a74285926491e3050417a94ab06da3c4c1e594870c5618b444f800b074e0a8c155825291a3199c3328031006a23441b68256917b0af4333881b1096024c00180b1036e07dc46888bd15ce2a7c5758bc315de28ec4aa802691a3199c3329249002e24cc48694af124522f62d281f91d36212c04982f50282521ca3e860311030c748c180aa857b212c0498003016206dc17a83051042158415e81f10e1215c228dc05d0a351e462f8888c8ecb267c53e45718d2e1a6428793750a37016c3b542bd8ac2157c00b893324be2434a578cd6840f267c58241b785ea198c8d082bd036e0c14110847b0e12081a23dc66305ea07c4b83420785ea320c2b0854b0cc60c146f4801724be24fc48689870b4a1b84161834504160e1c3548603045a074434b8f050ec246dc93a960b0272554a058c84b0126000c17a80b1040e1c0c2b8946708f6146c40d86650cce1e440a08781234e1d940fc92c7079656d4ae395048f23199c3329249126a24ac49f860f23aa261a3c0c2f5290e05047f6947d063202aa28dc2f50d62146c00a81f117ba0174b0583cd027219546f6826b082601e427694f08a371ac488d851b0d4d1ac602d81f917b91a9e93a8061027251f223dc571000602c410387031096024c88d92730d62017c28d881b0cca11ec244854703ee49947f59487006d146e3b186950a361a9a358c2f524ea49dc19181f922c651f228dc7630a351aa62af8561239a497a353c501090e143432ccea5126915c61c380028a371a5428084870a1a3a944bd893f191e260a23dd27708c31d8c2448eb6840f02c44258093000622e4107949f040e10ae58a8b0f14fe52bc5244207840e2a7c53883e70855083e1b68daa840f446c773860f1d0502c6425809300060bd433180b10e0656fc3478759298a1a5c0f881f9040e573c93a806120aa104c7cd80710ac2)))) (q (q (ReplayFast.packedGroup 6 0xa7c457884b0126100445386030b4a27dc2a68e9b17de195c4378c491ab637043574c498be243a453c4bef9782288c8eb8a7693ef15345318b0d178228a453e80d705ca3e3476d429f8072000c425809308560a7c195895595762ae451a8ac10dc24a546a4442b95ce2c04a4e8b06853f00e488d8ee72b2a0a7c52b8ae914e2195c2a68dc0853f446caca842b25e62c6a01cc0031096024c01c88af080246842fb8175114e255cb6c800f2496002cb59860323ae2f04495403980722adc5598abb157e1b145604039800600e45738b0714ea52948eb8bc1144100e6001884b01260c2c9c686630072255414f95b91e660bf44fb8af1126a02cc5bdc73d130127de425809300060c2c9c6829f2b720bf440f8f330072198caca89f7127e13a4059873d236e04e497b85e0853f0a7c77383dd16f6299453f8a4905ca41a25bdc3dd12aa53fa185cb7b061527de4aa80031096024ca7f83dd13ee452c4ac914c93ef000c331803912aa53fc1ee829f1096024c185938d2b720bf44c0873d016627dc03a8073135e47624fbc663228d0a7e2a680031096024c3318373053e207c17d82fd1ee6168c4fb893509d202cc8db81390bc2178c0b286031f7e3cf4bd549f79096024c14f82fd05f6207c4aa80390cc627dc5f7893f0c0613a405985e312b304e48db429f9096024c001895906164e34adc83ff07fa088c65f8af114fe0a7c9f98603189132fe4258093000625644aa803913ee32fa4acc66304e207ac5bd895929ed32fe001884b01262fbc301830b271a56e41ff83fd2d663126273954d0d650c2e331875f09c20c2caa696e697df2bac3bb8ee7112127de2a68ee70b4a17c4307857f1d1a191c0678777032a3cf40e649558072153442580930006198c8cb886d0b4a29fc4aa8a49041627dc40f82fb05fa24d427480b3236e04e42f186032f562f061ba90e493ef198c4fb827116f64e34adc83a5027246dcac3806096f71d7cad449f790da299453f8a49067e2044773933306164e346f095b892ab212c049886d14fe465c3318955103e0bec17e893509d202cc8db81390bc2178c0b286031f7e475c79e8a2a92ab1c2c33180031096024c4aa827103d653dc7828959a36e4e3498449559096024c001886d14fe465c999830b271a56e41ff83fd27e6088c273829f0c061ace2ed85e30272180214fc3730e16475c515829f007e336a01ccee71636529cbbc889115de29f4bbc8b13294e3b9c01c8a4723ae539451440b389d2384c7e787328073203410586e10d65000e42580930072000c15e80b3158e2554b9e8aca92ab0af48d093df12ae45749f042bd965622b49b385f727c102ce01c884b0126000c059946080a307dca55400380722b240018acb15a62a6c6d78a6c800700e45698ee715362b44001805081ff21b4a4b890a80a329b45648ac7155e2b144d089e512b201441cd40b1903215ac17882ef23f1014641687530eaa0f9c436889312161e34a4b400380722b4c425809300062b444368a9b05ea198c53683e729fe1c0cadf868f0eb219544aa86b10d2e4f8409f80511316158415e89f706362dea028c48720aa573a01cc84b012600e402880b1156e2acc55c874b2bc62b02058c051016200e4425809301fe2cac45693670bee002c006922f001e5ce4b5992e51265259e58d954317811d362d28afd14e651fc8ea8a1e8d532adc5598ac12ea61d322b4c8ad1d9503fe0589465007203fc1f4caf3160e2bfc58296d305d31d0c74540ff80a200e488d8e9b01621f0c07f8a9f15e22ba4a468a7081ff446c07f898122362aac58d8c8f14f903fe2d280ff05d22ba43a18aee85d33b9c07f854d040e3f843a187530eaa17c43078aa512da0fa4174857c840f446c773927d163503fe5728afd15f635cc7464051816200e4a8a86a900a22adc54c8ab515762ae42b48a3480a31aa401c80b11096024c00188f1197e54541038bef28ca32fc10395151d4e0bd42d2896706de014407f4967840e259c6248cd5075246ec1904cd5a8ca081c4468c48997f2bdc589938717d22c22028cc49184a259c70b854d0db201445528a2313f2290453b83bb077a2e4c778860d0c221dec5ac847f118531265558b0d148e15a63b98ef0840f29cc51e94af15e903fea3280ff15fe2c14b698e1681ff5194a8a8bf5040e3a9c36c96f90ad203fc5f74bf595e62a8451e8af5175b1b84af04207a8ca1e441038bad17df2a7c5e18ef114752eb62a685a50ade259e90f85f10ee62aac7788a46840f081c5734881aede2c4a3c8cae5133e2bea354c00311021e4435494ac9103000c1b680390162545455b8ab315322ad455d8ab9108a1b643b98715187a168c2df8a17170a1f2c0d1820514d60ae412c80c9068e3d6a3c8c00306da00e4425809305ea1aa4a55832303e61a9ca3e805d027e51148b181b11e791aa601c80b11096024c001951528ca3a9c1d486a90f2222044a1cb8911062bba440c84b0126000c01c80b11d4e5194a8a83a90d521e44440888d1625220644088f1adea2c12440cc3d0b7e03fe07f8773111a2c3207fc88d0b4a1b6461280fe8f235a44b65921f0ee630f42d185bf184a1e445c4888515dd1e4636c85f101ff2aac5028a7d14520d1c07f46a9aa2a2b943c88afa88573b4c69c417988562c1a01cc84b0126000c0bc87c30caa00e48d0874b115a) (ReplayFast.packedGroup 6 0x2406c83e9057a19bc338945329461d2c7378f0117210af600480030b720af422b948528a50af617e82bc8e97180c18544c1851e080a22bc3e900120364b3a81b70e7a0e6ca5143e99172000c1bfc5b904b90af62ac95fb028230741bf8629057a002a1bfc141183a15642cd8b91213a3c0489a94c30009076e0ed8aac8617545c7c542bd84de53bc21081e1852222f206cc00901b224ba06fc28d298503660048003044a00e4b3a80b395f62aac5318979140a270451485b3076d00e61bb85bd1e710026a8b8009156e2a6455d8abf158229ac3bb83e70f890026a8b800915ce2e2454f8af114e2037c65040098166565445c80030ab2320c17e82fb05c6198c01c90dd06f2218c00497a70be2545c0f08a5b14be036452541e18be2545c79b918d22c20366436877711260f9c4c18deb2a7900e605988b90006156464182fd05f60b8cbbb97a700722a8c52d8d9d144100e6a8b886d0072293c87f8ca1149500e643685f12b2a198ca8b830b0ab23cdc8c6886907ce260c27480391106180439e8139183a5b9a059c0032a2e156464182fd05f60c2c4af8b1b09d200e430081390bc6180c7c540398cc637bc4ac85e08007212c049800300722abc05988af08020af445385f7159a18acb688ad121d21f7a059c0390006212c04980b306fe22cc1f48a5305ea3c941e2836923a20c8c06c8f250caa09240f0898b13a607f43ae8b8087d300e45628ad300060dfc568886d0f862b240598ac71dce268420b8a6d049228dc0ef86dd18a60cfc105822d1ca608247a6878b058d0dfe01c80b3053f2b1c56996ef159102ce00180b3011600e4425809301662b44557882d2da22b349cb8ad315a221b4185837f2b9d02ce01c8ad300062b444368aaf105a5b447738ac91096024c059870311660a7cbac84c11c16221c1d4889307ba0fa440e82fb05fa4204242898a87d30e7c1d089af0272050478c8bdd08ae0b5ca47429f8e06198cadf868f0eb20a7ca62869727c226bc3c083ff027e3ed2059cad1105a2b349cb8ad315a221b4416830b07d2198c56982fb05fa262c97c80b287d359b41bfc3dd29fd06be4e9839e81b306bc1d28e0b22c500e601c800319fe03620d7cf1b13a500e600180d911661f0c4258093007210043a5979126ce229c2fb860324965acc8eb8e0b118900e601c946506fe06bc1f446af945610ae05b899e86ff3b9c06c87c30e3206bc4d889f5156e2b9c52d8b07160a5b4c53a85a510da0b9449290cd1d1a3d34619832d1f1e1e3a0d7c0d91dce000c4258093035e0cac5288a3514d60cfc1728e0b253506be06c8ee70072000c3e18417035e295c4d48ae515e22bbc538865105ca092451d8e9903be1b7419f820918a608b4198963f07f20b1a124c8b31ca106be2a680d91dce00e400181af0be209241bf860f14ca342c7058a2a86ff19442d2854d28ca22cc705870f1a0a5eac43688631b8210aa124ca7315fa183c8eb8e0b143d06bea538e0b29290366001884b0126036479283c506d206bc4578401128e47442298249278906be06c800306d2212c04982f5078a0c8c0568039035e081e19c96750b4a5194b698d6a835f00e400180d9067259d42d283691096024c17a83c5064602b4a328be10006036401c833906d2212c04982f5078a3c9458d94a714fa5de4a488f2913a60e7c1ee933481b300e4001884b0126081c06c88af0802229c9ca88a50c0618ac3dd82a90d5e15340d78ae714ae2b945758aef14e2457c51d8f3f28ce0dfa357cab70656294455a8abb157e457c51a41af915e10044538603035d1aa636e9206835f55840d78375039a0dd4a4a842b1ab6475c511442b8be2498a0d7c8af080239d42298459079206ba103c0390006212c04980d9115e100445393df234217dc3018957001e5accb6c80052496002c8eb8031248a0dd42df94da81b300e40019675067203642f8820714ca528c1b98f292be5081e1038af3253e2c02103c86d2cc61b1457b92a114bd036601c83392cea3b9cab08003160a298c57d89791636529c50289c116265de41f691f714520dd406c8f29148d00e600180390116000c01c8369040e22bc6d54207800600e41b4884b01260bd41e283231e4a07e40f88efd0d52081c4aa8ab6840f000c425809300723bf479281f103f20da417a83c506461aa410380ad0856267c5758af115d228ec9ac8f028d533b9c1e282f5061656e403087b707ba0ffc1fe81690d1648bc9f996b310da3172345c4e72a9a178201cc0031096024c01c870311661a2c200874b2f22251c9b388a70bee0dd430197948d17000c01c884b01261abc26086a91d361c0c3c38a5714763a64538833f1d6a035c3458a1c8f0f446caca88d1127a25a44d889f514b62c1c57f8a751d1a3b8c3c3493dab2a234449e8e9b1c1627dc53295e314b927de17285a50a9a27dc3078a4914560cfc6f949f7ad2e578cbd544c18982000a49eca77127a29fa468c54d22363a6c5828a63161a29f41728ed88d5f1c0c33195bf0d1e1d6423c94c50d2e0a7c4d78781090a4e3421088d113ee391cb6c86af130d27deb5986af127d2346917895f0d5f0ffc8a5429f8e06589a01cc00300720a7c4578f9d11a200e43578ae716022bfca2f8b048d5f212c0498003053e00e445793950802229c31595950d5e295c5c48b6116a91abe00195950072)) (q (ReplayFast.packedGroup 6 0x2b4c53f91f7145537663ac8663298936e65c8826b04c2572c0394db1811e4f849f9924b248a36e489143cf8cc6089c1e784e10ebe4caa6d7c66304d246dc39c4d8b9ff628aa6b9cee71f15359e5fa86950a0a018232dc65b159134fe5108a250926287a68fd25d07492fd634c828f0d2924f67698ca087db29fc1f68a7480af00e409f8567229a01c201cc07700f2520a001c0030ab206dc313805723ce16e4ade859b091a127424c91e3115a24f4002840723423c9c2b3877112620bec5f2933b28ca54541d480eb00722fd468f8aa316023bc451f4d1f99ae211c95c4cd794fa450c4464bf5aa2a2fd457b493d80f22e2c2048f7d1ba117fe03c909c836f000c2ff8009036e16e49d4893d067259d4a8a946529da3c3c43386d71a3d24f60048003275217fc02b860319ad06de00185ff00ae180c00485590b724ea466b946529da3c3c43395170dae36c449e8fc91f8606dc6f48ced2cd21234a7d8fd099af3cac1b4837319ad06de40e82f9036e514a49ed517127a2c6a69cca5b14ca298c9778a5899af545cabe893da7ea53ea0dbc4e9036e44d467e892b80ba016c3b745ff800617fc31486250b7224ac66b80090ab24ea449e9465067259d4a8a8da912fe0ff468f86d710c2219c2208375055a0bec9594d1fa23635c4a83493d8b7215647958be517821c24156886105fa05040058865888227da2ffc0030b7224ac0048559127a16642cd83751c16039c5e0849d0932399400285ff28a60ff413582fb073e15644328821088a072470d49f9aea62ada066c2fd0282002c05589f702ce03324b6c96d136a27e45c34d0592ca26b44f88b8699b714443b54931806e00cc2d0492b8012000c9d480030012335c498892b0c5216e42ac8c4920720ab48f48de90cde13a4aee8bc12d1a0bd423c9465067259d439e94a9251e528a498c5b90ab216642cd849d093231242ac8ccf26f257ec1fe92e2861f40e42de830e925718a431295fb07fa002a187c987121a24644bd892b061e24c266bc00300120dcc7874c61868234325f7c3fd04de0e8a5c1c22304b127d6288869492cf01e403b813f00e2023413a85031f692346a8697748d6b318454b44618be21184b7f46b3936e28ea230c1a32e510026a8b800900ae180c23093f51fb1118654b8ac1155a2bc48e48b1a82031c444ac40b3a7ea3f92004c0090e1e000c2dc80b30ab2219c35982f524ce0dbc41084610fbe127424c8101223624f46d489670ce618a400681c311a20ea493a8547217e11e465f8b0714922c3c57e86dd0d69234617a96c7027227da080c55905ea2084624803702820404314935b001602ac18c89f688c30dbc17a85b90ab2198c31b8665127a40e431286290282002c4fb9275062e1182359d5170012000c2dc870f10ce02cc1bc88d122362e0c4b3951913ea1aca5aac5f116a91ace2dc870f10ce1564955859b0b32044c24e8499217e151c27686b297071c3c2dc855912f218943148b8317ca502c7f74be58cce37da5c1c55905fa0504072800b015602f43b489f71e0251547528ea31d6d27deb6f83a493072c145318aab148e395453e49798b3616640728499288e37dc7f748d1800616e4004870f10ce02cc1bc95952a2e0cec2ac8983189225e43018b831fde0bf40a080e5015602b44688a4914ca29fc5f28afc91a327dc4684b838cde13a48f4879d246d27de4368b8292f31564955859b2bba5c6a468cb0514c62aac5238a7d05ca082c64a43938ff21fbc15482da861f0b9418740d9921629c2059c009000602cc56087110b7230044ac88d1163502ce05989f70006002438885b9180255842ac8959127a446c4bc860301b22fbc1c98ab697df17c45f78aa117d22a925f7c5f117de03a46078e8b19ab1d0c52e40d987262c12059c9f70006002438885b9180208942ac89591892545c4bc80b310da03643018629055a2e0e63795fa855b3fbc0758f1e81d317c47368a4a81b303646678b911e0203a2059c0b3157d03a62ac859b01b2333c07495fb05fa39bc5c182ad084123464688a7e997f51944438f63243e1d0ca3c4c978ab255c42f14c5d859e0962607c2e507ce0cf46074b55a5264b945aa8aa098930bec8964bef94e6287c4aa8a5896c32b9c5798b0525ca2bfa5aace8b1cda4a4c3a18a5893ef0024388800312b227dc5608b1b14fe3d74468c8d114c927de00180090e222564a8b85590b72260c88d893d13eb180c4c5c3932b0a225249ec5590b32166c06c849d1279260e2dc868f19061214b19497995662a7c5778a71143a295c4aac2e51b390e4e714839287d3134426785070a9100261f4800912aa41ea4b4c36f192d2556a8b800900ae180c4aa495986ee325a4abca99142e0d1c535495592aa3bb45404955ad0a2554776978e92ab3bb45484009800616e400448c5953e2bac5778ae9270a295a12ec2750745002600488c52a2a59d419c825d12ce0e6c0bc493d93ae24be2f192d70bb9097645c825c91a30b94bd348c59172380a3c3c78715f921a668f8aba8fbf133c23591f28f1f0cf41a28a2c8f0f2994bc68b148e97292ca448a7689eb5e5c52f4457867a13d215eca7314ee1cfc53c40d98ab216642cd846d13ae178a004c0030ab2002417a8fc9190620846f494532bf605040808c1d0c52002c91a826f084249d41e584e1117a1cda004c0090672) (q (ReplayFast.packedGroup 6 0x11b404685e30f4604e43668601054a144428487f289eb00d401b86d0863f176c2ee813f13ea11b401b42bd8ace015c81687971f3201bc7b081392a5630220f1d2c700061bdc36886cb006a1e8c8ca855f04ea04fc71b8f01074503ae001856703c6156415e8079095216642d085bd01d50af600181e30ab251d400182bd03c6159c2e7831f12b615649558caf09ea17724adc5590ace000c5af91350bb63444391901912610c7e2ac85670de22f9427a94050bba0c7c7fd41e380060af42b385cf03c6256c6da90551bee3b8c37e840e9dc700546748f69042e4e34284849f269937de2e780032a9a51bc9558b5d894a2d726dac07b258e1bc42078db519b61a5c34a81bd0a1a09d4a634db58f56406483284a51ec1173e001881b0cd619b433085ce92b7078c00182bd0ace256c6fb86fd05f6000c9638cdb1b6a5454a32911b0bca3fec79b86c90f7a0aa480182af073e0f14101832b1dce220c3a64df792b6000c2b3946f0dfa37ce24d8ffa9b6b1bc434b86951ff611942868dd5006e4e347c4495b83c6000c15e831f226a1bf4816431f8de240b43af91b72cda04e4913881f0e56178a0f1c2bd00062e4410981e312b640e488d946f063e1bf424f840f00765d7c7b48f25075219eca8a9465078e32fc357d53f15f50f1e586921f1d150c7e81c8b9100061bc4207975f1ed21a64244938c8427000c40d866b0cda19a47b586ff1e41078e15e8b910006084c40f855f063e51bc0f187670dfa3fec79b86c90f7a0aa4a8182af1be60e7c2ec83c5271a0f1c95a820306e609620f1c0030426157c5c8831f28de0af440f86f11e363fec79b8bc1091a1dc43de82af073e0ea46a081e30ae32b045698af114ca1abc58d41e3a8ce15c46da81e3155d36d6aca8f7f0e99335e8a193008e9b529c8f845718ae22ae218fc2131722000c02b8fa30abe000ca9580371ec2570c7be4213857a2e4400185db0bba04fc109959f063e53822b8cae925122b2a18fcdb92b9611b41e38ffb1fa60e7c37891690ece3f5a109c2bd1722000c6888213078e3ccc01a80371ec201ccae186d0857b000c2b882bd0ab21d342b3913525561d2c18f8bb91bee32be963946f280a11dc2818601244e1afc13a4b5f8ace156402b8ca90f0f003c00689308e9b15645c885dd09ea1d2e335866d126113d641082fb280a55c215ec003063e0af4335866d0ace01d215ec31f00f601e42b880030dfa127c0448527057a159c27a8015007633a49a644f5aa9a4aac5af42bd863e000c03d80790dfa022429387ab0ee2103c102849f0ae22e4481c80751ed200ec1d4934d08f20af445c8c9d09ea19ee5608af1162a2c3ca2f8b1a89eb5194a8a946119ae3bac33d84f515322a7c555945f154d13d627a8eeb07ce39cc72e8d411b6a32ba33dcb0d2e061f1227acab50e9a2b9215eceeb2ac20af43c384f50e963b8c329867b05ca297c89c8a2c8cf719ec80d878f19293b8e8348a5c89eb416c53942bd9dd613d477184f5057a416c834873f159a2bac88b8aa6a0d32a94b819240a0b72a84a3f8af510ea242a82ad135177140e603d80790abe52d42ed4fd194b20b94539495b97221eac688901900e90c7e2b880030ace0c7c40d866b0cda173e95592b1006e00c44ad431f8ace15c40018fd1226a1bf48168ffb09363754a3788211e6e173c18f87bca05b159c02b8ca9001e003401b8f7c9fa3159c45c80031fa21bf44318ffb09363754a3788211e6e1ef4a818df31b7204e41cf831728a93fee36886cb05661ef27e9c6ff04321b427e8c5670006015c68886fd1efa00dc7d1d0190f5a00327bed40313e53dae00186690cda19ac40d8b910bb656cc01b92ad26993d7624d93389e53295c7948ae89eb71dd455c4f39a1c22bc279bc6cd04360714b8093689e5328ec8b98ae49e432e442ed95b3006e00c495684cc9e3f5b5c88b8a531a162862725ceeb1c95395654c8a9b153e2ab453489391429392e5578ab31582445c53548ff95e22b1447f8a569b63219c25d8258992f2ad45638afd28fe41c24fac6d1232a1b2a2b8c0030cc21bc42b8855917ca208417e8931280a1b443658c972672086429684e90f7915c600186f10cc222e42b3886313ea01e403d840f093e43747258089007606f43d5857106f127d600186f11172218c2b3866121ba36c41bc82f51042157c78d95cf1caa12244fa4f1b8de219842b881f128dd3956ae784890ebe33dc9aa4db19172000c2b390dd0de2198462f8e55258e3c046d88cdb0d2e1a540f5848528dd36c62b380571e6636c40398f19893612144df4e558ace000c37886611caa093c09f8db11cca08645f285db0da211b40394e558ace015c6888db11caa01ca789c52d0a521b2a127c5df1d52140412743978bc605041cb8e5110413c0e204840707ba448cafb924a9dcf1c541bb919c9dc72c54bc68afc9db3458c1d24ec19a7e28a275bc285084124f688d8b1b155624f453e4e7396362bec5898aab148e36d4586498393062c6a737c9f708420bec0394e6580ee01eca9581eb29d5397e332866700e5395eaec8a9a9cab0bec98a90189ca3199433380749c972d7c242807498db0bf4636438da4ea0e3492e85050bbd38ae805970307ce41d2144c2890749386e16d827f05120e7a709c28f040137ce6dc94d30bb9362e5698a7f1b1629926f7cac11bc3) (ReplayFast.packedGroup 6 0x786074800307ea07842af85610ab23f1c2e7863a83c30fd407480030bae1bc40f0874d0b9e00323a6c00301d20fd42eb86f103c238dcaca874d2d665b649f9922f0be2477c745474d8de2078437f8bbc8baf3b744fa85d70c750fd600186fd01d2000c76e959f179617fc1fa881f2ded0fd60019475000603a476e8bcb2b3e17fc6368d2683c703a4301800307ea1bdc76e81e3002a0bec679800d0c5204fc0c88f9b074e453479b81c50ee21b44246874d0a963bac6a28ad3293615f26a2ceeb00791d3671b8f01098235120f1c00301d20fd437b8edd1dc638dc0f18797122e084ca2681390e9a37dc24d84f49c3f2aac1f38a7c8e9b2f2c3a6936883c7000c1fa86f71dc638dc0748eff00ee04fc6fb84f503c611b488492c71e0209d48e141e3800603a41fa8eff00ee04fc0c886291dd61bdc7718e371bee3b7430186cb0da2078c3b8821d0bc2429470f803d1c953bfe37b8edd17963bfc27a800b0bfe31b277fc6f71dba004c6934edd8a5e14cc3654e0d8dfa3cda5afcacd29ae15f21fac3f501d2000c5af881f0baa383476e807703220e9c8a681c50f7a47aa76ec00d04d60e9c754c6fd179538365af85590ac2157c7e380e896bf000ca3a80030dfa2d7a2ebc58d094e58d20f0cca90f5a09bc39d85d709d207847374b5f87ea000c5af882105fa13d424d8485137e3fea693c63b280a27d25afc3f501d2000c5af8d270c7627d45e595fb2809349e5af80031c6e03a409f81911bee13d427491091e020e84001849b0006349c99c4df7831e06448a44d278c52180c27491090bca3ddc81881cd1a4e2bbcbda8a629a4f5654693880f10da55ca693c883110e1d24a8d4b5f87ea03a40018ffb16be01dc7e685ff179631b4a024b5fa236000c71b83f501d2180cacf86292106392a11ac235074d1d363d6826f0e7631b42748036854b0aa415286cc8bff0aac15786cc87eb03a4001807b2aba14bc29986cb0dfe0fd43e0882087eb01ec03c881f2a9a1754706438d84ea1082165cf5b157509961658aae842709a43ae873481d3000c074881b0cda19a421f8141172203ac2f192c700f613643a640eb828217fc5c840e9800603a437b821319e603ac03c8df681d70fd400180e90dee084c67982fb01d60f745e583ff027e3d842a5855904ca3b742468b5f1d520e2c93a83cb071a151c16d8d271cab1b243f94d279dd61b343b881cf062e395424a8ad3293629fc6938a2a9d530bec00883a5037e5b1c02e960b1d512d7e008836d03d22d7a76ed11b05f61bdc36586d10ee206f40e283a507520f345ee94651caa2c6c7f088849cab3bac88d889284cb084c07580e905f6000c37b8bcb07fe3d842ac8eeb027e0fd488d8cf307ba36d41d28265037e071436687711dba0b6c77f8e549e3f39cc55f4eff8dee451c3eb8f689dbb1bdc36687711dd6446c72a86f70d9a1b44670914709661f6c12a4db59e023aa4260c05d1dfd0fd610982fb01d2000c37b80eb0caa1e5c48b82711ffe173caca86cd091a1cd409c8bcb042e1cf43ac83a507fe13041d4854b0ab20fd45568a6514fe2c6c57e878f05ca4d121fad59507ea3ddc6da8e8b1ce72bbc2d28ad09b6b3a2c6da43f5ab2a5b447b18aef157e169477594a70af9084e00180e90dee3b8c10987a11e261b2c2f184a507e9084e07480eb00061bdc5e583ff031a04fc109911b07ba38dc7b095cd0bc60bf4038846d0d964ce43688c0d0ee23bac70f8e559126392eaca92809c3f1bdc670869504721f5c431421380061bdc109954d0fe9084e0018bcb07fe3b72074c00301d201ec109881b0cd619b4334807502822e442f1850311ff4b1c3a6c60104ea05ac210421381d203ac1ee800304261d3437e80030b9e446c2ac8eeb00f601e447f80889b170dd424a48ff8ee2224c33d45cf89ce173a3a6c21305f62edc00145cf8f562f6215ec07b00f2104a109c0eb01d2553415e8821221e01d2074c00301d2206c33485cf042605042ffd72d1c3d03a600186fd01d1130617d80031c6e3d840069643098232a2074c0eb0bfe0bec0018bcb07fe04fc45c8f6110c203a488d831f1ff61b342578217037a071467083a528ca54547ab8e7281d3000c5e5813f07fe01dc17d83dd04e20e9490980e929e2497439c40e99172000c43085591dd6152c27092751ed24e243b885bf1caa392c3a688ff1b1617c478f80e89ed3218c43090dd06f200ec10b81eb097609527b0ce37213917fe07580030bfe0ffc78d8bca8bff17fc78dc6fd000517fe075800317963b747fd85ff1dc7157c2b084f48bff04fc0018e370bfe178c2368dd49dbb04fc01c80710ac23b725e5c9f500da2f2c3664edd800638dc2ee85e31e02140c274860109ea05a417e895b93ee4b8a18fc2b50f790af62b096fc81d7000c07586f70ace0c7c2ac874b197651d415e895a863f03ac2b380030dee10fc18f807900f637de3d080889b6b3baca53857d15a11e463c88ac6887f19ac3368661139e24fc4c3895f25ca246218fc56700061bdc6da88b3057a0bec679800d027e0e844318375087e4ca215ec56700061bdc15e84f50abe0c7c9638967093627d26dac56700061bdc4ad82fb19e63cdc0068797027e469c1d083a7037e36d402e816b1d5136d61ed8b5f06de32be07681b503252d7e38f8edc92b7159c00186f7057a13d42af831f03c6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7a77dc3711df5050e02e84dd00e2050a8f1c1f124c1477620396baa3b3337400b51d1a14a538a38ec86f0e394736b5985ab27c1470e3308820a23b49d488e4cf1a2da33c227dd03310a113de27d84f70c8546ee38082190b1a19b436651a7893611da8cec64f1041462e8c4968110a1462652f86e514b1460e37294e2a2ef52dc57d516d8cd619b403951698882111c9435161917622928aec70104a5456e5da8b4ea29734442ed85dd09c204cc7cc95eaa16707e485951499e4e228c20288baa28f2c1489ccb6b1625443e8878a74a2671b7c7e541159176045216ac2d503e6096a6c4c5371b1144b65948b1ea257272c6a89738a24f0b5412d828f0fe5447617d800d04d6543c1cf5117960a354457d511386d64d7a887caa31bfe2c1287fc35510a104f609e892ea1f30cec42850ed880a01ba6b3c6611e263a8c34a851b1acd43869d28850a15b40d442850a596261b9457d429385a6114411c8292a13b19ac3368070999b3334589509b8f6a4c4483ac8a3080622ea834c8b1249d3b3e5388ecf153d2d763358b5d001d3ade03a81410bc6148429486d3043a0b543f982911d6d078633581e0a0b72c2c57c8743162d41565968850a0730864a0b503196222bdc52f9477148537ce6f98aaaa05b00c401b83e8a037126c2644fd794fa1e3c7b44fd394665db45274fc7a68213b4497805d25850bfe04e82fe9f4708643694f8985ea2cf41e5828107493dfe4558189125e178c7bec46d1f790e163d983849eef22b482f4db5962636d45534f6b8f3e2f2279bcf37154d3da65558a47152a3d8687c8a629eb718ac316800e9e6f2c2452f886f1a0d3c8641793849dff002c00780309caf55d40ba49ab93562a52727cac51c1b29c4ace8a889bef20ac5634df3952a378653e83df1a1136d65128a7915d64afc5484db19aea2a92684ca951556564457749ab935629f2642cc851502276c5274c85804a3212674ca1f14e62a2c1398ac6995f18ac62c431f8dee0c7a60dc8af0c5a49424e7c7ad24b124d6789846d13e9243e5428a8329aa299c8fa8a1290cb395c54c47918e7a1a54a8a46918f5a1cea187c037006a01cc27a86d30cd21ef212ec003019a0c3c03c862d081204fc8f386c70ace08d417d8bb7074215646da83cd11fe32ba11ac13f081218b403b8079121e08d42af82f50bba36d4963825c861f0334001830f0dee22b45959367063f1e7c9b4430f861e033400188af0802479c9c8869118c618acb5996d9001a002c00b893328be48ba187c0030dfa0334187862b0c4e000c2c7831f00260bf40a0800b13ee1ed420391a1075231b415182ab0bfe0fd4369866110ca23fc3c8826691ff0dbc24a4791a8ca050417e856128ce03bc05580ad11021e4445e8d091556291c577907f145122f6565921f1ad521961b68db08b1f19b417d800d2a1e1ed479b431f819a0c3c3158003063e198427a8ee313ea38dc0078bd508ca1b3410c9080863f0334187862b0c4e180c001831f0b1b1ed4039849b1f790c7e9f0800f24965accb6c85a523aa13d401b8031248a16fc3ef430f819a000c18c831f0dfa0c3a0d8d61303610c7e00180cd063200442b081411722002c2f184e709b223fa18cc40726210c3e001830f0cda033400687b30111099e559826715750c3e066800305d2206c33586690cc200dc01880751e4233a426685090a910ba627a81e117964c4400741e18f66129436540cd800603a40f0866b0cda19a4066813f0322349a066c003063e1bdc0f0866d103603a417488b304922fc44318861061e0c64312858f01990c6631d8fcd043a4db2187c6610cda19ac40d830f1f8d0ba618f80030dee0784334866d0cd6207440d80e905d205042eb807b0f463f344fb83f506321b4c03688bc8633165c2c680ab0632219a1fac4c11e02556a1c6c661103612842dc87df0b3a219c089804085d31984a32866d0cd6273c49f8935130e24644af85f105d10c7e00186fd07ea000c0f086690cda19ac40e80e9071a189418f80370b1a4f8c0a0886110ca219a1c6c3f500060784334866d0cd62074074863b1f9a3f1c2978533028254143698235043a306c21892c707190fd600186fd000603a46f0852f07e937be39f91109bc3000c0f086690cda19ac40e80e9063e01ec03a81410baf104c11a431f8bae01b418f86d28baf175c9b486d300e622f61558c6c8baf34041578c6d00e5078607485d70006078437b81e30c52393c0c8813f00ee22f43cb914d22b522f600181e303c2175c03b80e90c5204fc0c886f71c9e22f47758edd0c06446c69382fb1e6e1dc470588911bdd3756bd98ac49a4f01dc03882fd046922f637b8015043a49523a6ccf30019175e00181e10dee03a476e89f507eb128431d41e181d2078409f819107ea4534a8880030dfa03a40f08191027e0fd48a686290006175c64182fd1e323f1a2ebc0e903c218a40f18eeb032204fc1fa914d16de56540c786030bae01c417e80ab2cda469c05684e1117a442439985e50ee21d3496e8ac115a6526c6b5474d957e2b4478f8d6a8baf0fd427480e903c2000c0f1819122124b1cbb987330ee218a403b860309361b4423b850d271a4a2c7758d8b06563784448886d23e10fd607481e10322000c1fa807700f21ef417d8e0c87eb000c37e80e903c2000c03b8191027e08d46ea80791be5) (ReplayFast.packedGroup 6 0x280ca8088350b1a0b9ca9992d906fa42b45678a61212e0fd21bed0ad1579032631380a70c0603249378cf30b1a0eac590837d2ba621f4a868b1690fb1e9c43e950d138f4dc4a92487d978a123443e899b9536243e5368dff15a121f62c59070900f2aac247c34914f90df655e8a992a960df21d5c7a7080e05046368ded054649d42a387f324ba1414752437d957a556455f415d95da4b9458b40c9814e18ac313926f19e61634173837d02ba574c59092d90756032457c8ae5206a440457d40c981922aa4a588a9a8193123c4038b0b14ba0324520480790fa194c1fa448f959e294c0648a3687eb153494f90ad14f50eae5498a4d151651dc518437d99e60b3c10c83ab24fa0df48ae43ab8f4e266c10082b7051e227c3f842e78026050417e83f513ed057655e8a9915062ad45288a3501930eac84340a78c4e0b9c12e80a7100e189c1738003014e032412e8603091e23fca33884f02ba243c56386e7146d243e2a687650dce358a3b2ca0d172628ba0aec2e704ba029c06486270006123c47f9467109e243c7f687b506da46ec2b082f928ca05748ce80ab015a22f43b28a9b254629a23b2d46719d2519445e95331c9e5cf42a692a10ec9243e54588312f81213e9418a82891f123c4278cab15e9213e247884f2ac21b5c43e918d0f6a271a427ca8b252e1b9c518448f9572123c54140c985ce029c12e86270192201e55d94d7159a2c2457b8a911062194c69a8a788967212453c40a780061ed4378866120ca201c366821904364204a9584b3095e20842c684892282028c053809d06f25abc09081650c01032606482e704ba000c3138603121e2ba45658af50a9a169465588ff109d32ae5478aa514ba32ac52090612926288a655c3511e222c32487c0c905ce097400186271d9e3a5417380030c4e09740648ecf0c0623fc953890f19562b1454d8a3714da4c8450c4cab8a9a32ac5508a691062194c69a4cab8a9a358c7d987b5106232aca868a7ca5670f749064cab906221f465552a78c4e0b9c00188ff0dfa1ed412e8c3d06da46ec10c8bc50976095c2b082f903a25454a32919d0cfa33a2655c3df05da21242a68819066241c43278caaa547153469a52a185da4a7a94dca890b4a2a12767d5610f6a1bf494d887d231a271a6f7ca53158e28dc7888ad0938f4b6476789c72542294c5638a37075637ba950c3df10fa1534424929f0c9e194c366805514b1271e5398a4b138e28ba8c6c7b504324c5c32792d9231a2a6cbb58a68a31b1ed410c931729264b64327918d07be5dac610529f909220628c6d4931496463453e529b949a2a2c329873f252e4b3c33e5297950a180c53391f72926284a767d79b149d0326173825d0006189c55c8a83091e032474ac8ff28cd201e403800281932abc3da8a6b1eda1bf447f80c912ae01f2247ca99155e1ed4528848f0de21984366820514d63db42eac8492481123e55a873f076f2a6452883ab1eda4444445949314690b9e316862705ce123c74a8093080e17541db8ecf16510ede24786271d2a2af45818acf16222c2ca658b210c060eda767c2f510423b3c9b04e958c4e123c74a8ac9155e2b14949cdc715993e8eb688e1715a13a56313848f16423a5459988271f462c04413905990ae29e27d1c6df15463d9453a4e959d3e3a52767cc6d11764df274ac62716422152247c2e7100e123a59fd4592e7d201e3da862d0c5620d2247cb3f0c4e123c549945916162be43298abd2a8a2b3c43e8806967f0b9c24787b50c4e2c84316862b167e2ec456686e5106a2b1a5d8cb85104e1ed4316862b0c0615345d88e95106a2bda74ac58b0f6a1ba45218bc517b712348384bb18dae162c3da862d0c561bac37288350f6a2bd451e8a8b043221f4366864f10320bb45394b858f6a18b43158abb0dca20d455a4b3f85ce189c59094e30f6a18b431588352ba524ee7678a88906b198498586f3043627d4a95849b27b9123e3da840722c10b9e1738b0b162229845548abd106a4e1458b43b78a9a3a542478491140225d485c8b85176229ea173c62705ce2bac5668aa717b6297a173c62705ce3e8c59c86df15922b9c5ed8aa285cf189c3da83b712762c2c5308a9315522af443e82e7167e2be4985820528b229ec1ef9240967f2b3c2a6883528b2416249dc7b50c4e2c84aff893b26160864856493b9276462459f8aeb159a2f6c5534b3f8dca4a4c572493babfe583a1dbc62716424a5c59f8b0b16222bb45308af922e62be455e8aa914c228044de8975080e1ed45228701237631b449d899b24fa0edc5135297880e1754316862b0de6163c2c682fd23852cfe2c584070f6a189c590862d0c56180c7d186d72312163c2c68c6d0bfe0aac369848d16be1b9459f9293958e2f6c5504fa3abfe189cb074bc58e023e8a2eac81f0baa2f14a955291956635ac56252878cd20222940c07700f61b1c3348bca9abb0a1c3f9413d827a35728f5d1eb0bc54466ac5885122321b6cb88527d8432095601f8254a4df1be407d526ba6e6562a932c79f2835498e129899b056d49863748a42a4b31d2452f523b80f2139c96452378f6241d683a88aaa45b0df41294b3196622cb453052278e1a4e7a61acc3514b523e6b4088f9141d484e5308a9313b62c5a8fcc23b043947c617c832299d333a455051eb8a5211b4497518ba316)) (q (ReplayFast.packedGroup 6 0x270c47886df0dc6290c1578aa71dfa35de52f8851068629e2157c02517b64684203856719e224cc4e18e5f11e21b7c3718a431cca2c24589886f2d961b5c20b8de71176297c45482f5234a07dc1579315073e4974ad986989ac72b9c36f8aea9387270c6784d3595ce2c045828d5b15fd33c6012857717b654045908ce9957e0fd467a969e98db2f740fa806087eb0fd455b4bdbaa0215dc59080252622426c18c87b508060ac4153930b18da54cc5ed8aed157a2c5c82d8d7097b754045ed4c6da6220ac4601c669178d2f6e42890e106764c1459b4b3586922cd2499c57712652ec682c8b00938715dc340493396422ca45eb462da55a5082315cb2110690c7e009866b063e1b5228bc3492d4d0c7e2af846d25910096315862d004a5b647ad806b0016003401b851700060c7c79680171266189cb9c8831245e4bec70b46278de219844fa45178c5a18ac0128f5b2d66189c9f08eaf0a2e48bc92589cb2db2209c2d2800d001601ac173808f1b8e005c07d89c32e722f5c42886e3068632d489182d917fd2e163cc91aa938716946a84517804a3abc315862d001a3d6c005803700d63cb491792fb079e499400b43cf80160034b3042e78b4a37fa064c34900b1029e1a18058804b189c05391a10f6203240018669079e318c457851713864a6c78f86fd05ce20b42ff85610e6a38cc39e802494072a7c5c28aea9387145c05380c900060f3c63188af2342189c4e1882d2e46270c30186270c5618b405391a10f6203240018669079e300c63188af0a2e280c4398bb1153e2a9c53485f110922f6c8328e8515412ec64168bb12d96307a5d8c82d00060f646df8b8594e223f451d4a03950a3ba45ed86fd13e9270e28b80a70192189c3018ad114fa21245ed80030cd218b43158f1b13e9145e0648003014e0f3c63188af1532300c55d83d9146a46845418abf075a270c53543d98cd21bfc4e743cf800619a4316862b1d510df65738b6b15d503261ec80a72342189c064809306fa2c841e78ac9158a371c56690ef10f90f3e1ec80a72342189c064809306fa54042018b210f62180c50183cf11620b4407d90ef1ef21fc40b1833b22310f3e2a694cb082e0a545c285f117ae214499f86d716520cec1a1834f167249cc7a483cf20e2364c8b786430c8e037428b819511ea11440a682c900c12e165898dc71609280e05391a10c4e0324049837d2a022c845738b6b1aa22bac8778ae487b3029c8d086270192024ca808b21156e0f641facb6b15750f6605391a106fa032455b862701262c8487783f481930df4a8084170c4e2c8483480c915da2c4458b8abd0be2189c567854d137a0a54301945914f642e45c986430c8e037429c903711e9032606480a70cd254043138b210f6218b43158bd710a21b5c4fa89cf0bfe40cc39d85d309d24f72064c0a706fa41a4a80862716422aec06494e286fb189c590837d2a02029c8d0809307b203ec31380a72342024c464c3ab2e4634d454f8a6915562a8c7c38a4f17ae354442886e310ab0cec6b143d9aa022c8488783d917ae1b7c5758acd154e2a4453c8b131fe60bb4439976a8d032c845eb43d9966621521bec6271642029c8d0837d2a020f64340458d9b7e2c5a1ecc0a70cd2280c59b885086fb029c3348627164218b431586031176318ca2c82b117963cb436b848d0de62c7c56790711579032633486d70dd6273c51a40a7814e032400188af249d032605380c901f33e4c21d40c98192189c59080a7080603e4557882707b21e9c45882d101f60df21ecc62701f22abc56280c925262b2207cc62701922c84053840301f21e9c45882d101f654041becf790fe243e40b1c45308b24e34113829102c60f6207cc6270192532c59080a7082e0a54301837d0b1a27f44dc8aeb270e2c046c990710c8e190c02c849102e203e446488f51242012c29f458d8b1a2ba42c7cdc715fd16364138e9f0dbe2b9c6ad8b0486fb2aec55b950116d5032631380a720d254040648acb1f462b32064c0a720d2032421d42e78f6a33c42c640c985ce032405387b520d2189c590840300b23a7c19d8bb106fa4c2c10c903286fb1b5c8c48d7706fa45fc818437d859a086493142e7814e5404834862716422af442894e3170a3bd2064c0a720d210ec06480a708061ed4316862b00b23a7c19d86d70b1e1634636814105560a8c5b7930b24c640ca064c0a72a0241a43138b21157a2aec1958a350dd6538a053c0a70f4e03240018c03115a1bdc15882a718a21b4c25a8ce68193189c064837d01260b9c55788272e450b9e064862706fa024c05380fb1642540417383ab00b23a7c19d8ce91aa21b8c69a8d63954228cc16781f704b600fc8704d3580b20d245388a7d2392299a674caa3069229d21d5ca99157e37fc53542e78192189c1be82e701250df606480a701f60eac5858aed15522af458b886f247229841be8caba5ca2be21d5c0a7019203ec3138b2107562b245658a9b2da22b444378de714a60df443ecd51158d0eae0539501080e189c06480fb164218b417382f507560df441a80591d3e0cec9b982cf21c203c401f930505aa096c15582150d4e0e7c02e831d238120d655b83f59aa22ad21bec3ab0c5a18ac72f87810d62447435342e785ce2cb402c42e7a63a2aca064c6271642029c3d3862d0c560324377866119e6) (q (ReplayFast.packedGroup 6 0xf3e00783ce892329c468c8a5685d32c84a80802501f608441748a7d23a2198408a84910f665d2c428833b069a291c37a8e2f26be469440f851b0a1e1804a844491915610149c542e994fa540468c8a62849f03ec5908abf004a084455d9501022a0b9c12780790f6633749c58ab4849f2afc55c802504222aec08a96d9080a229c8c18ab50cc2385c2f286f31ace093c884881f1dc649cc0f8836722c634ba173cef510a108463cf88b1114503ee07d8a7b16420ba4a6580fb157a2bb45678aa9160612445858b17140226f44ba95010c5619d432b886f0be2221c4418e671ab60b9c1dd874507c63b44108878511861aec48e89270a7e1bb432183450af60cda174c0fb15da2aa458b8abd0be25404b0d8025081e03ec5768abd022a0ba4204862b0f3e4e2a207c8ab114e1e7c45d43b795ce354457241e18cda33b207dd50116420edc0f08bb101f6103c42a8b212a020eac2a68cf10aae54cc2fb8a9f14d217c472f873d236215acb6186bd0d0311e40fb869c8bef37fc8a18c1f14cd155e5fe8abe881f2c84207899a89b304fc20483a0881f07845909501076e2ec407d80250756103c26c8a7d14d229dc8a1886f1bce292c17a855710a243848898b348aaf206c92486672e6d13665909501076e07845d880fb0756103c08a802500b20cec59693a50d7a49cc76382f5222608d477f82c1103613642ab440f881e032453e8a7114ee4b94539440f953e2aac2078aa485cf21bc70788832c8e0eec6d041e1876e54045908115004a07841c2885505ce1e7c455840b10a2538c36b8f7f10363b8c3668217166d0b9e55d8aeb154e29e41738b1283c32c844cd802505d21e7c45584092a022c8408a83ab0bee4e2c08a879f004a22ac20486d726d21a0461281e1153e103e9728aa083c321bc08a879f004a22ac20486d726d207846ff914314e6379c3748a4b145e103c92f80751d6e521a340c6d7004a29f49b88f23081e28a4aa6803f093e151495584cc8bef2c84a8094e2876f540459083b729c61f0c36f8d3516650ede3e188bb2a022c8401288a705d20eac1db86810dae17dc5868c25954a37fc53b45f78bee0eac612945f1555309608a840b10a20cec5968349166a49cc717925f2b9917de6c98aee876f1f0ca7190a50dca29cc6ff8aa085d322ec01288a318b204542fb82e9076d155e41085570bc51f2e14082748aaf0504728449189223a5227cd171184a1f2c3e484f90aad394e1088e529dcf57fc4284389805e00ac1c489a085d31984005800d0de60ba274ac60d20e123265908850876f002c1db440f8cda085c20746878d0e2c449308af68d0f3eec8bf8a44876f1ecc5a7808f001e0034925973906922d2400b4115822a00941db855916c6000a1dbc025022a000c1db86fd25010ede08a80030f6a009498882b104ba4c2c5e495152a665194153840307ba0c7c34383b71cbe23246b08b129cbf260455548c9a8ca2324478d50d13552326773849511fe0cec6b08f68876f213c55d8ab511fe0eda343d53328ca2a54b3c8882863f1a1c5444115804a04545768abd2a022c5c18f84031f2622ac58887b11ab62c2a18fc1151552540455e8aed162e17c4012831f080e586a18fc8a711561e9c45d42af8026232208ac2af004a23c4a8081150f620c7c67a88551e4e228c72f95351d2a3ba42d88ae714e22a7c7678ae49dd32adc54c8a6b156a3b3e36d8b569d5f2a0c2d88a889d2b045418f87b1055e23c40128cf510aa3c9ca9a88a31cbe54044e14e5f8cd24a043f294ee90ab5404b91431f804a48dc08ad50111e20abc03d80251cbe243c08a8cf5063e0264bd083ab10aa3a52752c80710a13a56012807b121e270e4e197a0863f009415788f11cbe04543d38f27056201ec2ac8077063d1a1e5778ae9153e1a1c57242a98cc24c3208ac8f12a02009484d82af1cbe41d4154807b00ee465408a8099121e3a5455d8aeb16262c0453c912d1f0e297c5ff8a430dc6538a74ac8f12a02009484d82af1cbe01ec4878e9516d634d274acb6b156d397ea808e5f19ea5c8a72fd09b19d22b226f1ca9916ae29aa655ca8914e20f7c54f490f8ab2168cade859b09323f1a18fc31f1f8e12845fd48f1855e009420388f10f4e33d47938a9b1642243a478c407055e32ac6748559004a159c18c88f11bc62aec5898a790b6244b472f8e371f0e297a6f1c8f1004a101c65588a7117654046e38a6b065648a451a4ce9aa022c845b58acc91e332ac20380250ace0c648d082af00ee2b145758d6315d215642c588f11bc532ae20380252a020c648d082af156e2b2479387a71a692f6e1a18b3891e312349a548c989324d2a157c0250aee2f6c15780932342101c478843a8c572c5c6558b0a855f15dc5ed95011642009415780990c5633a44648cf52f42215633a8bd710a24384371833b165a215459a8e65807e3b1a42ac85510a1364e5388dff153d2ff653e80c9155523260128bdb055e026431585771642540467488c900ee01ec83a9195055244e46c98aeb15222f5c42891030dc60cec52f8bfd1485364ea80857716422daa464d2372a0234d2315cbdb004a0abc04c85772a022c843158cf5119133c65b089c39aa22144539893386922a82315c62b17b624ca315cbdb0aee18aa157c025080e0abc478c7a711550abe67891a10aee2f6ca808b211266) (ReplayFast.packedGroup 6 0xfd42c6942f2686303427480330c6e18aa2c6c06f004a04542ac80f901d654041d58491081e101417583f50cc612649ee862a8923009408a806f0ab203e42ba84910af75c5450b85b11439124603780eb0ab2009408a80f90756103c20284908aeb156418644fba58e5dcc9f2440f81d6009408a806f0ab203e4a8082e7031a166c2d1830d21c10eae0758025022a01bc2ac80f90f5219a487b91488667085c2c9430d81ce433a075c06f004a04542ac80f906663c9c45383ab0f7622c40759501121e0c34012806f022a156407c83332a02229c79383ab0f7622c4075890f09323f1c2cd85bb21c10eae0378559004a045407c8333081e4f9c9588f2701d60eac33084fb26863034b2a81871f8e177400a86f3258e336c36884cd23f21a7227dc4a100dd0eae075802500de243c08a855901f20ccca80840f27ce1284a179343181a1d2c0c080e7030e3f1c2ee84dd0c0205ac0b4885123160cec807832908a208dc5f6437d95222a2c66e8a94866715640c6818923d62fea186cc0d01ce438211aca7119560cca07cc00b0f0d03ae0378559022a009407580f91e4e229c04987bb11621e1c07dc13f046a0054497409380de009408a855901d603e4793840f012604fc49785dd002a4b1c4b340f98812543c0078930812700145ea8bfa80df03e407d806f01261ea4334830d09ce26ec39d89e327810c3607c80fb004a01bc049866915262af4576811507562aa4a80858c80df009407c80fb00de395c3d78115114605d421c8435061a0264273950116420df433189bb0e76277c4f1932304a649cc27d437d964203e407d806f004a395c18687af114622c4896430d804a03e407d806f1cae139c3d780792a022c8408a86c70cd22ee4657821113761cec6bd843113be278caf28061282e1a14428406f804a045459080f901f65404186806f0cc60eac2ba80990af6163c1be8405001a5acc9258eff1f0e586497f8cb506ca3b1a1becb2101f203eca80806f061a163c01281150cc60eac04c85750af60bac1be933f05d6198c7c394e30dbe1b8c59c8a43234a07dc1b291b70d3249ccacc8485002d163e01281150cc60eac2ba974b05d644e42bdcae7160a29d47c38a5b10a2538c19d834d21a228fa2bad6d9080a0bac1fa43ab8d8e1ea4876430d81f201bc331950101f62c8401283ab061a0264bd082e7187e3a946c9857514d23e1cb0c8a4f146646943ac88568aeb214419d8b2d069249cc34645579eca29f2186c0f901f601bc3318115004a1ea445188bb0dde1d64186869685cf22ac4b788a680df03ec590811500de0b9c2ab84052255155e07c80fb00de0b9c590802509230bac89643cf8ef6394a175c8b12d550b9ea808b21138501bea80858b01f603e45908115004a1b1c3d4866900de228c1ee8405187e4b2c0c188bb10aa1be4366820520aa0bac5348a8105da3c8c50a833106760b9c35e42eba0aa2144870833b166a0b9e10b96b91d1d093e0e2821c81f703e408a802501f6456c3d784e717b25534aa785e3258e04e40a08061126e19bc5d340fb81f2009407d87af09ce3a745ec954d2b5a178c40e81410ae903ee07d840908020454590922f249637fc7434105974e180207dc0250ace03e402b811501f604140ba88ab2db2003c00696b30f32371c00b40fb8d8e1ea43348409114601bc27385cf13760baa07cc24f01f203ea127c24f01f654045908115004a124404c82e7155e2b145688a6d159233a47c38a53079e155cb0c8a36879f15ec56442e7849e009424880992a6603eca808b21022a147c17383cf0b1e17dc5748a771f0e29742ab9007148117de42894e30bee1b8c3768a71145e299c2ab910314951bb619d854d0dda155c51d85f1130215ac39e847913fe383c34a80ad19a51bb61a78343067640cc50782d9260a1a068d681bd044517de5738a751f0e0d3452d8557147d163e5b0857b91622144a71833b26e60b6436d8a7319b20d3cb9c8a1f080a471a1e7cb0514fa01641a683431aa2291c531855715f50b9e0128099022a2adc5358d51156a0b9c1e7855785b20d945ff92730445147ea99950116420fd42a691470a3e44b4b658d7710a2220c2b5873d0d02555228fcb212a02451c2bd858f2a02356a248c0251642540407d824f092210042b381150aae17dc376940f0be21004a808b0910de35dc1e282f516de0e7c09c851f2b6d1bb62008025281e2baa2fbcb212a0203ec1278025092210042b381150bee1bb41e282f516de0e7c09c851f8a3e07c40fc82748ddb1f0c315c85129c62f6c99f45f78f8644b22bdcb6b15cd155e2008025160a2daca078b12892329ac19583cfa00e28d2174ccdd15c9093e174824f004a03ec108950116420f3ca9984910af629e457585f70cc221441a6834f1486155c512457b9642540401280fb0422093c17483cf092215ec31588c91a8e1984012834d069e356c5208a230aaf1bd47178557222518aea998025042217dea8a89808af70094538918315ca1984428833b069a28ec37a8e2f26be155e8d28d67103e146c28792188923009410884910be2581a26cca6d0686294a248ca711b7a295a1e7c2e9049e009407d82112a022c8408a84011d3a159c3d98491078a0bd426c96b3001e00342f883cf002d124601282110922155c53b8d1914b9155e2f8885121d214fe53c834314bd)))) (q (q (ReplayFast.packedGroup 6 0x228c4578115020a08740de8ce108f205d454c8a9b153e391c555417580de03ec00186f1012e1ea412e80250cd21b3408a8105043a06f467084790f822e7c2a588a3115e3dac0ba8387109e26ac14296790be2280a142c84f105a519c2b5417580de03ec00186f1012e1ea412e80250d8e19a43668115020a08740de8ce108f2071439a91b70e7a1f045cf93af0b9a152c45188af0816060c8e582051ed656541e9816d015a05d414296d12cf2280c4ed899f14a10a162b9840e82eb0f745688a7d0baa298a082c06f0006025c3d480fb04ba00943638c3f022a228c457840b0cd21bc4366820507ba524c10b80712b6a3b8c71985e5184234240828a811a26293a082c84f0a9a342496c8cd7109246a419840fb80de009400180970f52228c45786690d8e3dac12e811523964b2c08285590bba166c07d88590d990416037825d022a009400180970d8e1ea445188af1ed6102c8e58c3f07ba19a437e86cd040a03eca7885dd2e42138440f8561042e07140de87350e7a1dbc02d82912d8e0974a32800307ea0a147eb81752cf204148a1428595562a045348fd3154105d66428fd682bb3d5454140fba58e44d44f18734812f009403780031ed6097407d86f10cc2359c04b85591042176c2f1838527dd025e037800301f61984378825d004a3dac08a815d072e306c1c2881f1dc60a140ba921f08422a6404b8a9e88434e1cb3c84210e823584aca882d070e213a0bac06f000600947b580fb0de204540ae8397070a207c3308ee3050a306c12e81750e7a1a5c0f8849115322aac55290e9154d1246aca95332d8610820bac02500de000c08a80fb02ba0e5c60d825d2a6612440ba8a98892301bc00180251ed603ec378811502ba0e5c1c2881f0cc23b8c142825d2a66103c73e8421952a2c4c53e89ab148e0f7c47f83451ec1103e55f8a8314d62aec47e8a34850b198410b81eb244e1a5c0e7850f050a1daa1cbc6610de202245ea8626870b01bc00180fb0de2359c33080250bb6178c9638cdb0266412c030415d84ba000c65788af070903ee0378003004a44ec03780fb18360974001802502ba228c3cf9515072e4304a3288f0863f1bfc6b7415d80de22b4a8a80fb18360974001839702ba0c7c47f884f1c9e17c44d5431fa70e59e4a8a839728ca0c7ca49840f2a822b9452b8a3b2bde444218fd679109e23142f88de082bb01bc12e80fb183622b4a8a8397000651940ae806f04ba22b4a8a80fb18360e5c18f8002881f524c47f88690be255021cbc39715310c7ea8a9465063e524c1fa95411ac25e6218fd465063e54cc427840f1ac23782207c98115290fd65898db515ee23fc29e4397aa6605d672f8a9e82bb23fc7fa89aa820b1e3c6f78849188103ee0ae80fb00de09740018115004a3164007800d020a206c754415d81f601bc12e8115115e102a0a1c883157d0416005892f2592002c0a184ec81f701bc12e8003022a009445388ab115a1ecc5ea800b001e003477f86fd09ea18b440d92c881d72b14538959d153d024e3618a8280df0454012806f0ab203ac5768abd01262a4c58b88730be204140ba8b4f01f64d0ca1784e9126e057431b83f482bb01bc0128105022a03ac0498175169e03ec5fd818d1e4e1e645888a9315da2af458b85f110e654040ae41758ab201e40ba87af09ce30745b8923b026e4b1c3008d7b264903ee0758aed157a2c5c2f8950101262a4c20780fb01d62bb455e8b170be2024c54988732a020e5a207c0eb01262a4c0828aed157a2c5c2f8887300de1564331849927ba0fd653083ab876237921cbcb1102bb37c457c410581d62bb455e8b170be2024c54995011616356c58880fb9f265ada049c0eb022a00940ae809309c6456a049c15d01d601bc0498f9301f61e941cb8f26812701bc2ac80251d3a024c03c852d0a620412049c0251d3a045404987ba82bb03ac037811502ba456c3d784e7183a05d49ef8bd9027205041cc8491126d05760758af902ba2c2a07dc0eb00de156408a802501f62d3a0aec0eb02ba2af2082c5e302824d2a075c02501d601bc1d5884d0ab2164c1fa8c1d16e2198c91d813702090fd6012806f01d60eac42688a307ea22c47938431086a540403c8559081e2fec2cc85a30bee16ec4eb933d19f217742f28421064618aa2fbc06f004a156420785990b460eac2c980eb109a045433094310d9618dca0094188b2703ac03783ab004a213445183f51162103c2ac85990b462fec7938431086a540403c85bb267a33e4191918a8b1f2afc55d8cdd1569108655f8ab91c2e2aea1d5c0eb004a0eac21084e38f5e56fc74e442187565404075806f0ab2009420785990b4610842008f270ace46443d2852d1ca2176c71b85e50c562afc55c8e19157510860378025075603ac1cb8f27114e1e9445d43978ab200941cb8be509c610822c6c6610dde1b2a1d5c0eb00de0eac3d784e7183a05d49ef8bd9027205041cc807509233e645c043ab80de00942ac840f092203ac03c83aa8aeb29ac55b8a99156a0d24726449180de156401292ab01d601e408a919109521ecc5ae84010eda108608a802500ea2e449638275290e3c04210440f80de127407543f5909a5d5a1d5cda9269503e62dd859881d7009408a806f0ab203e42ba857b004a01bc07581150ab203e45da83ab0922103c20282eb2a02) (ReplayFast.packedGroup 6 0x12fc23b84ff0a4213ba11ec4710ab6126407380e301e21c540ac80a1007e11ac15784cb0a4a00142018638821b03c438a80e308e21c34ae980e701ca056438986d701420dc401f85f7124e005424c855b099614dc086805d00be150427f8145000a11dc166866f055e2dbca8a82790c0608f422883a914062c5c55f8aef0b6245da11ec6d7032a041ca1a823d056e1dc43e493870c922baa086c0a106e204346a181ad125d04361b880c3020e0432493d009006607a4a048005093a132c2a08227064117de23880e701ca038c0508371007e17dc08381ad124e00144978483006607a4a04492780f6249c00a848304465a6c0304927a0124d922fbc47101e21c3423c871501c6039c0ac87130dae02841b8803f1a86030c086848320124de40f49409000a17dc088490f9a6659d22fbd5d30c5e4f448c9832107525744501952488e3038c078871529960564389870d0dae033c2384159804a0562238cb2105d22c7c2384595886e26ec2b7447195be388456744378a9e153456142e995da2bac1748aee82230ce4b3a8d332a4d03c607180a106e200fc078807901ce31cc08880152455044607880a106e206ac6a1803f01c6030c08884cf00f2039c6b28471062a3a5a078c0e301420dc401f85f71a86259c3398c3d0b2a001424e90210a6203c4008822304b20b6422784371152249a2cac0a112ce038c1b8803f059a46b412c81e9121e039424c85950b2e24c22fbc0e301420dc401f80bf0186041c2fb93790222133c24c80f08bef00540f4927319860034078849d23e504469bc8483044e0184169899a81c702841b8803f0e0220e45d880e3000a127c4b384d1099e02fc9bc8527090a1f7c62b80f081c71c041b8803f10720284071818d035601c46a1849b018613442678507021b089ca9c806081430dc401f85a30b7e04342fb870110722d940888079173e0ea41e2822701422d72088c03f06e217dc3808bb11386043408885bb0b7e001424f8bb5044e2f5419482370da22074aef4bd5844e1c045d88005093e2d9407880130916116c266854511692ed62fb8701007e028422c4bb184320b3412c4b5d81c601c49e6849b19a213342af854716b92e7e08685f70e020dc401f883902220ca44b7800501c6063403893cd08a2126c11b86d088b3127c052c5410999028608685f716ca270c3808371007e20e408885bf0906143c286803305f223f405280a106460f5438085a307520f145cf82590432105422c88b527d6404a5cfc2d90bc22d725b2cb652c05270e2fb8701021a16fc2d18371004a270c19491ad07520f1411382d916ba2d962448e2e96bb2d9459ccafb16262c5c3728b1e938716fc2fb870106e200fc41c81d103ee2ce41d483c5044e2d74166823713852d76012870104b208645ae8405031e4f9c363948116cb574c5014b5daba6009400293bd093e150494384cd0a1e1fcc21d8a0319992ce62fb8701021a0dc401f8839022216ec4b789c3046e2d9422849c3a6d600140718071279a49522fbc5f706e2168c2df810d022200fc33989c316722ca419481d12ba62dc4a718b1116ba2c0a5b8cb0515f6354458b4b65880a47c40784b399162302a4e1c5f7007e0dc433981110b7616fc2d189c303a22ce45b282d9116233649828c2b080a01b25b2d4cb16522c7ca2b8b11162e2d763dc8af89673009436b871316672c7c5888abd15be2c5c57c8aed0e922cca4e1c5f7007e0dc408685bb13860be41924a039ef659da4e1c0f11f7e270c5014b3390e22602501c40500ee088c1288445114d270e17b83248bef00fc1b886730b7616fc2fb89268ce71c3463945f7822204341b8803f05b21c4c98291ad037a07dc4cd822707a217dc2a38da3006619cc47e8f9926ee1fca2fbc1f70b7604342df8371007e249c38985470bee07a40fb84cd0a1e249c16c87f304b20acc11149bb9ef6179c570499b970625be03d8077059a0964036845092cf0dc401f8d4309a2133c0d68507125f089ca1580608bef0dc401f85f701ca127424c80e70066331400245f786e200fc2fb8259235a06f4487c22300f601dc48745f786e20b641668967088a113ca1c974f25ea350c594892f0b46207c17c82f51f7e00dc236849726821efc8148ff90bee44b458c8e291605259e1b8803f1ade24bc17c82f71aca03c4189818d03561152497c2d92226249e5949527053e3a7c19c490f8956004c0784909891a1a0a47ec0e311e306ac74748c596ca2ab2437c6611c6921a62a78ae290b321648fd800290b30dcc42c80cd155a0db45328a7f05ca2b041bb8a2b2b1e2a5a42cc36d06ee2b8c5788a651456338c56048578e2a0db49db484d8aee213242ac57704ba436c426d02917251eee1dc8dba8f0f0ee420b882f06022fe4b628025150d1db62f68d908e97299c4ed8a4a8ddb009439d81cb1ff24c8c03d807727251b0e5788d3315811af6560868dad4e2bc2342c6610dea27d2315ca9b0b4e2a622fbcab915d234cc58545d5868e289a2e6c75d1f221fc22c9c1f90d2d14f60078f1689c71bd48d244b38e8a1d1c46b44918e9e2422210c33b2ab10fd62d38dfe87a707c400e439783e21a5a1c2c7b5114505d633093dc822b1b8c429410583565cc207dc4032e8d025e2598acc80df342c50a4025804a01bc001913b00de000c04b86690f5203ec37886cd004a)) (q (ReplayFast.packedGroup 6 0x5d7a08cc54708b21e8428787f2814b038c2df950104f204440308033006a00fc1b887011762029417c80bf11fa002c5b28e8f04a2127c22c862d03a2143c08c8259046e0ea41e289e3059a1cdca998276859b08dc1d4803f006a1c041b88bb1014a02fc47e800b04a207445b280e30b7e54043d987ab223609de21d9529199908de1b880a5017e47c208cc4430645029613c811100c200d41b8803f0e0220e407185bf0b46046471780a509360b3208cc48909060b32052c2790222018401a8371007e1c0441c8bb101c616fc2d180331c5e0b3405288f101c6046405682790222018401f80350e02133428585371c5e18b41b88bb10b7e19ac0528fbd0da21dc413b831d046e114422d8405116909de0718111006a0dc401f8701107216ec8d68c7905724caca8a87cf1101044601a870105d103c640e881f08ed00d607185bf0b460dc401f80f1015a19cc01a82f9082a044416c930504ee0c8a088c03f06e219cc07185bf1652044401f83710ce6038c2df8b290b462cca01ac371007e19cc07185bf0b4600d420ac6d70e26056459942d3957e2b4457085e719590b364af893723b2246201ac03306e203c40568e8f035609e4497803f0ce6038c2df825103a207a401a825905b20b3459480a512be24dc491891900ea477c3288e24814b120c052800e806b00cc1b880f1015a3a3c0d58279125e00fc01a848305a601b4052c49701490b4e01a80e30b7e00cc1b880f1015a3a3c0d58251046e09dc1698279125e00fc33995010b76168c229823d116a0acc7e681250a8e1fcc237846d0e7a1d6c28885db22362dc41eacf7b11050b4e07185bb047a01ec15982b1014222aa13bc0f1015a094411b803306e23a3c0d58279125e00fc33980e30b7e16ec2d1842f088e08f403d82b301423de4454843084a300cc1b88e8f0652110c8d6410d957a2b3c92b8d6a81e3038c2dd85bf0b460dc401f810d091a12e425a867301e20b6412888b11d7608f2128c251159e21f45644251aa02532c1288abd162e2f845764251906a0edc64b90711aa2183c583410d84f209dc086807b01c616ec2df85a306e200fc339825084f300cc1b880c3035a3a3a13bc371007e19cc03b80e30b7616fc2d1825184a208f416c80f181e22ca4088c025022108f61b8803f0d020962086c0e30b7616fc2d18371007e043405f800b0ce624bc166823d04a31c4c0ac80f0847b002c050825900da4654155823d0a8e1fcc28784cc847b03c431680250ace549c14f851f1af61cda086c03f06e2043407185bf047a09440128159024a09dc0358c8b12fd09de019803f06e2047c166896f063a46b2128c0e30b7616fc2d182510e1a1c4c0784251807e0dc408680e30b7616fc2d1812518e603c2092c371007e0b540928060847b00fc1b8810d01c616ec2df85a3023219cc497823d01e21c4c092423d8b7602842df803f004a0564092897f0c5a514ca9584830bb61424266412586e200fc16c8547260a1334241803481c700cc1b8803f024a11ac77d80ad017e06ac0718277021a09e411e83d504a200940db815905a50f5611e827700663bec0d5803f06e21c043428bb1001e47ca128c25105a74a1426783e90a0e0b5403042518e1a1c4c38a8250847b00cc01f8371024a02fc0718efb035609dc0868279015a11ac01b849b08de11b416983d50e2a08f21eac0331df600fc1b88125017e11ac07182770356043413c8037093611bc23682d3032a02b49428d6518e614dc0f980610a8e09444a39029053e59d419c85a50c950b4e01281b702b2176c957928484f3167c24c8cce84ef038c0198cbd07aa00fc1b88033024a02fc2358279004a06dc0ac8b2104ee105416980610a82134c2448431aa4e2ca45eb8338882b0f54019803f06e2049401281b702b202fc2358259235a06f401a81f703e6553424b87df19a201821eac46b007e1c0424f84d10a820184174c1f305a646b213cc07b00663bec0d58371007e09e438a8f3f22d2113ca568b8284f300cc01f8371024a02fc056823d04ee31cc128427786e200fc16c854504b246b426881bd092e00d2128cb2101e30ba459480f0847b2c8436b870d0e260ba4078cb1f164254042ca8abc81c700fc07190210a5e149436b870d0e261c0438a84cb2ba611e4088862f048a2c84a71945716222c5caf68af881c700cc77d81ab007e0dc409280bf014204345bf803f06e200cc77d81ab021a028407180f0821b07a4a04800c81e300fc1b88033024a02fc4c3893f197200d44af8bed01e21c3438987151232005caeb893681e331cc8f940e38142156c2ce40a18c6a009431d4033821a09dc23880e701ca038c078871502b20284235814506e200fc13c83d5082a0b3415882512d3607a403080330906137c24c823d08ed10560028415093a0f1417a83a504d209c4030803309062f4a1eac0e701ca0dc42ad803303d250248c9841484f3100c002849d0c5e13bc9468f310ab610c49cc803284ef043405080f10e2a038c23882450e1a039c07287130dae0dc401f8ea70ece09e48048033124e07a425f84b107aa122ca04805f000a0444200862f09de09dc29a87710bee206c68e45f796c22ada277c62f0b3109e6050846b08e2038c078871502b200fc00a84990ab608f413c84cb0906089c03081f32d36571c111446b86e2030c0d68d4284f3) (q (ReplayFast.packedGroup 6 0x17de029836d111e03622e3c6cb0b131dc496e40538bee3ddc02994a70dee2fc409782350b122154a32887d0c1e171a43ecf7700a6529c37b8bf1025e08d42c4946527912156a3289768b13014c7bb9165046a04bc12e90290b1221f442a8aee90fb4cbca32887d1106220658d860915c121f625c8609088521560978ae522ca08d42c48be915d118d612e8ae28b131bdc48b86690b1238da029c6f717e208d48b280530b4617dc47f843a8bef16e48b2405391fe1bdc8b285a31eee2fc40298a710dee2fc409782351eee45942d194650bee28545568a9901eb210407a45f78dee2fc411a8f7722ca168c02985770c6a2842029c57700a628a457785f71555014e2bb885510ca014c51591d51581215654f8af1232e242a41ac835145121367068a9e906b2aac2fb8a7c8fc3142c5568a7f15a628ac7d991c48fbb19b484e916d00ea4da2139cac515a217a45614235846a1bdc60085b911fe09cc3e4d14314f909ce139825d04a117de58d94a72662242a139c6f717e208d42b482730a161bdc2b48bf10f921f7458d85f714551f769fa87dd191e28623eec34727ea323cb8e47c9955a2a6c7a28a8084e730042d18a9f14e2287456280d715e225ac56a827304ba2a223b3ca290d0b2bbc53e8ae10cff0aec568431d8fc21342152c66b08ca483a11ac0d9004a094206cc6f701b204bc5f89465046a0a94128932f0c4e0c745568c1f11062a5c39e84b90cd21e5c71b873504e24fb218ec12f0dee2fc418e8aa11532128448b92e515490c7637b8969063a28444a78a1a863b1bdc4b48251034619fc535831d0d0316cc323467f808219fc4a78ab08cff068c2d9864d0ce714dc6e54627955629f458d894f15c10a9637b8bf1025e03644b489970ab20974313975b14522aac53e8b1b152a0d1c42190670ce60a92313c6f7122e19a47e48e33006d08d637b8bf101b225a4578862704ba29c454482ed1086287454f8347127608d4339c205019e2faa313c6f717e22bbc5c6812f15ca519412885eb8fba220c5f4873d15d219a43cb8ca90d9a093c39a40d98dee2fc42f5825d20524cbc3138a9f01b22bc2313c6270bd6097499786f717e240a4339867f15a6242c536467f8dee2fc42f5825d0c4e19cc997867f191e23fc508467f91fe28aa339c8ff1429189e2f5825d04a21bdc5f8902901e6189c432863581e6519c6d2462781e6519c2f5825d086e40a4bdb8ac48bd71bdc5f8812f11fe519442786270bd6284c50a8dbf1451189e37b8bf111fe03ae0758a888bd7519428597230bd62c6c5568a7f0bef4afc54b45eba7ea30ca2b3cac50a9a2aca2a0c61920e1147e86d8025086d13b61ee839f0a1510de2768437155d142e86c93831f89141e8058a7c897f3104b02833689733f8458d444395ae2b843a18ada88633e945614285955e285c2768b9283c729bc1f38a9c825f078c2c6879f0dee04bc9398661002a07c485887d71d721d6488d87710ec608045ee836f05ee582c34c8bf108863bac142843122c6351430185df205510c659e82e883c712340f186610dee04bc0f88699073b12bc43041e3825e07c485887590dee49cc1b7833b0cc22f7417b8cf317e222b43eb911b055208140e290a30cc21a649c5828503c610c453841e39dd612e40f18131205231bc1ce44b9a8ce3bac25c9383188229a453e904d14210a16a33847916362bc453f8ac115a6436c51588550be20a12097c12f0dee12fa276c4371e1112fe242849b1c5e13b2238d029112110ee50c8ac51b4a2a6a152d383188104be37b866109ea0be4182843b09da218c43085a3193a11c43588bf10f020184257849f096a1a3c6708317054a002c10e812f178e38cc88d854b0ac251f481484be854b0a9467344ed8cc213b221dc6610dee1ac421d87691df2018221dc6f70cc213d417c8305087613b6762858c88771bdc33084f505f220842b085fd08e222b499980a9013e152c5f8843b11fe06cc0b683cd2052519c25fc67f14fe2b4c4268a2a88771bdc33084f505f220842b084710152027c1828077043a10ea25cca8525122a0a21dc38728ce09442fe88ad2052198437b86cd0fae42c434a84af0876459418b90cb02d9125e2c687a10c4d11c637b866109ea1574719446b90860f9c19b439d879a0e72227c8431125110e5628a710b1a1e7c5788841171a1bdc5f88a9f0ee2328221dcaef232e29c44338e9115e20da454f83e71dd638fa218ca1d158a035c5788a9f07ce519c03e442f8e22300220ad32f24b50c76538860914dd0ba67778fc511250b361f384568577035c42482938b5a388213cc8b31889067e2f5819e84ef495c55e42519ef62b8457785e7157d08de1d4822884033c4c276419d8846109415d819c83eb063c050413d91f6560a092cb190223559c42840bd8936121426640a5807e0dc45d8803305b2507c8d6821700d606ac05280bd00b60a3c140828d03ea0a4ca5e818d07fe10142dd811f0196027c08886c9096a449a088c0131dd606441ee89171c9604f4a99911e817b00fc01982d906e2507c8d68217014a06ac0308201017a5d7c24d8485099a0444082845b031a059c08f41118fce21ba05ec371017a23f2052c05d00be151c10084890ed23954266403386e200fc0198279006a1c045d888390222018405282d9283e46b408c806b0356047c05f81250936) (ReplayFast.packedGroup 6 0x29487b8a2b15a60d3c6fa4c678f2e01743ad87f309fe319a65ac5ed1bcd32be1ba85bd10d532b63d187a1001532ae30c8ae0992f19a43d088b11cb2309c295955d275a2f42645c49f1fed3216334918498e700945614c6f8df60872633c6691ff9311658b92dd163130fe5688ac304e647bc5294c2b95ae1b9c51c4c2595ba297c5758b13183717a48f74c0d948e3d7c51c4c078c5e18c42508c05978a002a5ffcab50dca2aea5fec25524592fee7af8a9e97d7208cac54be195461b8c5194bdd8b4621425edc5b710a12f5654c85b1153d2f4e556802515392ed6ba28a9889eb0dac01f870d03ee444c9398ec719c20be424284f496ff00945bf87350e664c8c02f931a96ff00943af876126364c8c39d4b4f8c6218bc00549eb805600b475a899085432244150889493971c2c4a34987acb22aea4bdd575114a14cc453495f836605b249bca2315b64e9c53b49198642243619189d31db1241e5108b0715922adc53a893915cd240617a814513ee104c6f645eb8e121a5228ecab115ae2b0c2d28fe2892f40841f4431d915e5eec94682dfa4a6001212bc82b279d023e27b856a80d7319c3c5851d0d7100de37a8036801b0a2c16f400b801e00340058987001e0034005897b000a2d3c035808f063a4842035c005169e01ac18e8257000a2d3c035831d10a10c3e2a78d0a80d700145a7800f001a002c90e40378cc21b42018c005169e0c744864005800a5aca00bc8770bd50016035800d001e002c01b8031092e0fa400b802513d60034007800b130e16fc922800527c2181418e830e892f003c006800b0e12005c012806b12be003c006800b123227ac7c0887123be35b2187d1d512f5005e006800b001e01ac00b93f3061e272c3bb800b001a003c035830f092e272a187c6fd061d125e00293e127e62104307869f1122003c006800b10ee000c48040058b720012093c60313dd0016483800d001e002c01b80050b3e5acc24b808f1fde15644f589870bce180c18e80310c8e06540d181272489241e006800f001600dc0358031126e0034007800b12be125c047800d0016003c7f78037000a167cb59855913d6261c2f38603063a21c46f391231ba636949224497801e002c0068fef0ab227ac4c384972d6622bc8248c4d248a338c8914497801e002c0068fef0ab200dc00286390b3d01ae035924b27c20034007800b2d66261c24b85bf16fe491224bc00d001e002c01b80312d661c3c483808f249647cc24b80031d2227ac4a793f280d71c3c006800f001600dc002806b17d616e4001859f1d2218e25bfc93927e600945bf89ea973f18145c94b838ee2481a483c90717063afc9f04b83920e00944f5924b001a003c0058e0b2d66261c9228b7f8c0a475a483c70f00d6003c006800b00622dfc4838bf122452dfe3888c06920f241c06689eb001a003c00589871c165acc31c92450bce36449f085b9199d241e006800f0016261c483924b196a0cfc17288b3006e2dfc24b86f71232218c0ef83751a1a49125bfd24b27e60fc465a833f05ca210c5d189ca96e320bc19e9298926f216c1f4431d801a003c0058987063a4f842d296b28a7b1864663431d863a14f400785a30016003449b8fef0ab2333c75f8638863b2dc400785a30016003449b831d006e00c4002806b0f862dfcb5985b3248a0fa45f594930e120dd41b789cb196a2464047924b2246082c16181df04592dfe00785a30016003449b8fef0ab2333c01880052d6618e42d98e75227a49125b8c00f0b46002c00689371fde1564667833b249618e473a808f1e1e0d1465a4937969e0034007800b16e10c76006800f00160c745b88b4e863b1b5c2d1800d001e002c01b803107d2168c006800f001600dc36b96b3063a00147488003130e18e42d2859f27c10c7636b85a3001a003c0058037006201ac3698b7f126e218418e86d7001e002c006902c96ff002c035800d000a003c01b85a30dae473465c86d096e3261c2d896b2921b208caac825716e2023a12bd4e30dae0cec007800d001600c4035825713962dac371853d180a243212bc6d70676003c006800b006201acb35890d283e095c00b91ed242e448a5b8c00f001a002c6ff897a96c30db40294a038c4e000c066977524d2189c066977500062bbc50180d916bb22e486346278c4e2bba599c377240a219c38888b8964b2bbc501c83515a1270e56085f1163526ee7668a9505da29f24cdc597031e27d24bfcedd13ea063c2ce49778942372c82e85271ff5259e5038ada927f1984832893ba66e1b42498c1f70d2601042694927a1aa43dc07393ea92473cac93390be91fb02b42b78ac091e349740b5866f0a1a119c59280608cb3079c32c48a993d2009450447e190e21f8243ec60f0c0a1f8653f85f7804a29ba2f5c6192eb908d6029836d046a04bc37b8bf10bee2b948cb85ea8bef014c1b685f70c063dac06c467394fe2a5c17687e08bef17dc0299267046a1bdc5f8887d115223c45568ad3034619cc32448f190fa08d40978025115a23c45618ad72e4e2fa456d48f18dee08d474885a30f3e22b47af873d20f121f643e88a980a60dbc2fb8a2b004a286c3cf86f71d2222b40978a1f046a2fa47af8a230e7a245c25a87ee90fb17dc37b8bf10b5a21f45568a69004a212406b8e21153921f62d682351b49215625c80250885))))) (q (q (q (ReplayFast.packedGroup 6 0x5654a3286630622089c93a8a831df21c2454c83a90ff60e1c7668f2b10c6099c09788ad00062b04814913e9d9b17acaca831124ea2a0ca3283171aee3b3277cc4f52505103e1b68f72862356542f59465081e07e4030866303e20c443ac868f1da236ac0978ab703ee121403880c106460cec94a8ef91dd33a9c6414311881e5194aca8f0906220be438483871dd13c26a3287092b2a17aca32840f03f201846d58f0915063b3419180c11dd35194aca81f100e207dc0208a17146a17ac7748f2b156e3c4694a8a6b06963be2784d4652b2a103c0fb85eb03f201846d58041142e28d40f8866304ba17f477180711dd22adc94a8a6b06963be477fcea71c6d3be640187fb04c93ba605e849b0a92149c8324ee39b56030409a83231bda05b41b492c49da30bd417c932b08ce01c26d5c36f11b9103ea32840f1aef198c3ac906c881f565455d8ed115063b346d58d77156e2aeca3286632b2a1fec3fe8ed9081e2a644578ac10eee44144494ed98e163b1c7b984c50d3135deaca946515763b445418ecd06420bdc194809d00e2198c2f586f10d2e33848db8465018635dc49f4ed195665194aca85eb1e4a0fec93b82f5167a2a6450b916306da0e849598a349b575194aca8dab1d9b0da454c838306da103a75bcb9f14d539be37f89588bd751943af8663091217aa0e5ce6f13ee072c17ec2fd00e1384e297818f00152ff633186950d2e35544d78ba3a42a14b439a48d584e2198c34a8c11242a279a360c01500225d7c3608696918b1e6c3ce800a91333a9c8e147db94aa299496f8a508d5316e4753859a84a71c4c5fe40d18eb23e6439e83dd0ee21e74392879b0f2e1f5c3ed87230f32002c0c4819103063adca8b825315f62c1435480d1081a0e9440f85e3113103465318b0515f6060c22d8dd7148e03441b98b1681a30f7457d8b0514fa298c6eb8a4706e228a4b8480d10db62704502814d2e322afa354c65114fa1f542068c0b0d52291a3eac2f50749094e3cc87971f321d64391879d0f36002c75b9517030606243ed87d70faa1c9439e83dd11aa2c1c53f8253067623142068a9705da2efc6058ba314912efe5df8a96918b1d643ce87250f2e1e643cd800b03123e643918eb703221cf41ff83a5103e0bd42f1932f118a2992129cafd08b610346f083a504460bd44318e1314ca2c641299477149123563cc879711a93aee2fe816c91ab1dc4436951711a93ade3b8873d24ba53c41ee8eb71d765584762d32f07a93aee1e683d108193adea8b8899a65e2c6c5708aef0c122262624c6db2b15304640d87350a5a1ce248cc7ab1821243648682f500f609bc1cf82b512320c9c7568c49104207f46bd866f00be409c12e84ea9d5b206c2ad85591d531cd439d850509d5246617a916313ed243617a8919121a0bd475489d304e20c9c75388210cde01c49bc809b07423ab40058191203d3ab603c84130c5e4a3442e859a9d530e7c1d28e4b0312275c005862f0f5e4a3442e859b0b3e206c294873a921b0bd479283c506d22432753c55d0ab601c2752c8a3114a3af40c8800a9d3b3ae4a3345818afa16043028fa4818b207c21a836908820dd406283a09d2f0b0c373822c9d2b068c2d98e5fa052191a72bc5e715c50f3e42383ce9cab095c5314e5386da3c3a728cd0b1449393e5538add129e2c52725c3a5073e06242094e35953629a48eb8a149c67338c5714bb78ac62eda712c409080e002a62dcc5b114e4e44318800a9c1f4e341d04c6185ca31825c8cd11172201c2706c3b90451105620a8b049beb198467086970a1e49c26f7c55d2e5e01c411097069813157c6044de184e25b926dec6632b7e1d646ec82130e661cd4005944d211215845c8816925c536ee53889ef151136a6202840300150e461c88b16933716744cd85989b4328ac3ba8a228af715ecb274bbd977a002a6c9c6610de6336a6bdc28f03f9336e76e89f4998b1bd46624ccd903e461a494ccdb15ad0b8601986ff05c252b46668929197319a4282931b197124a601982e1295a19a4494850f1af6207c17c91a700e135ee3af805f00ba52b43348ea1018e027c719492980660b84a5683d906ca24a46bb832123320a3c3b74d7785f201c4063805b0ede12147174d5b963633f6b788882999b1bfc60b88af07b219a40668ee31c6620840388ccd09d2442428893d712510b8637f80330cd20d9439e83d1044e49741e291b70a0a356c67e88210ac20b847714d5ba8ca1bfc60b83c507520d9443388af0b72356a6b6c6091565359e57e8ae50c122b5a6adc4372052351c5148abf15a247d453e4d479f3e22126a2c0f1064134d61ff839e9a5f1eac3d6c7ad001534761ff800a9a1328ac1a78a7e99f315842af807099e329e41a78a24999f3eac6674ce98942168266dc6e515b9335e0c88eac99a749b4667d5b110a13336334800b126a473a662c66126bd330e5158a7f15a62b041a78058997b207417b82f928dd01d63ba8b1080e71bec16c825280e301c403a8073001532e639186ca92530d947db96032bbe1dbc3cb8928986332e43ac95d314fe1e5c3348b19198632f46184cc399721d64ae98a7f0f2e19a458c8aad069230c658c885121ee30c265cc7970df632e458d8a7f163249fc556866921ee30c46ff4cbd869e559c0198a2a99732c6c45b86fb0f2e19a453f8b191916) (ReplayFast.packedGroup 6 0x504c5754f7f8dfa435421f80e581ca4f32737ce6f092a0dbc1ba881b1efb1bf47bf8c569d8f1bf471f8c569bef0d748424bcb83222f2a6a0cd41197a2c526a0cdf7012e162c58886fd0b7235047be942d10ce297c9338ec72a293df62c58b11100a3df44578b13270e379c5534f7d8b162c448638df79602211c53c4d41900a0b4c5899387110532f64218a7899632b9c8798af093f737dc568492f95fa20ac58d48d186e622e21a9c9fb1422292c1a98a6890fb293c1f38a648fbb29c443e8a6c818f000c06384dd86ee125221fcf8118ad07ce1698882818f07cc12480c684031b3411f87f683e707cc063c0c7004a033416988d083e70dcc0638025019a3164787946703e628a47be8a7c83e724bca8a969d02fe0ec44c08a5682ff5c3450940c780061bfc0128b6124d20db40f9843f018e3b747fd84bb093620e403840c783e6031c01280031962177c9eb817f0fb9031e0018b610dfe009410084dd00ba031c3ee4cb183e6000c5b086ff004a458c3ee84dd004a000c0f991630fba157c21f92ab234d1f765b08cbd0fba01c226ec02509ba08020f9c00316c254540128c5903e622f65608af113022c6a0f9c025019a22f40f98a8f15162a54b3c8be8917b29f43e48cb114ed07ce00181f300220be47ef8ea1015a49a42d18b6106da009478788bd1a813df6a538f7c917b0fc442182d31cee488c45e82ca9fbf00940018b6106da033462c83a91e1e24bea8a82d3125e2bc458d89c3110524be7759515125e3f7a7bed61717262b42497c2d3110a529a0f9c36d00061bfc6b78b61004a017c0f9892f05f252ac11388b8925f016c02f8025018e24bc45c4b45903a0bdc7f949358b3646fc09044bf840a12fa3eec36d1689080649a8f7d0fba08027dec4a71f7924d629687bd2e9a01dc8b6893498b33fa4012825d29f10e164538c59070a40fe204800a9fd33fa481f8b0ca0ab293c1729054a0d30ac4110506784ae2ad2830c00b01ce167a82cc7031d21415676d8aa4a09b3dec6f34ec19d8228aa825c2d315822adc41f9610a09318bc9815031a06228a281fc87b15c101be54c806f153d40de54c8a15216a293a81ac7411e8d40c65778d0b157d40b6538958d15d140ae753826d1d5927ce3d787b1001515762ae855b10361644318889b13e5409e1698f9f2d85395e72b8ac0855b156c00a80130b7212642cc859d031e0ab24fdd1a913f6293a80fca2115b22b9c8dc8a5aa01704c47cd83a1031a167a803c21717d900ee33084a120ca00ec7538f809f233e445434ff385f250144004fef955a210454d4fed98c639640c8897b01413f8e56b854f15693f8651c854f14693f5e54d8fd394da28dc56489b715093f1e569855515c53f168828ac09f7f43ac5794fbb9dd605da7d5c2d32c213e964a78a889f4729542a78a509f2718244f74f91949a2a0c6718a12815702ac0384bc994a6295c81f8b93141d072636986cb039208723d3c00b01421e9c5e4486990d22b027c3c48b09913e062dc86fd09422d8c299899a9eff16e486386fd094222e444d88670b3e4ef407383789ed322bc48f47818e0a1e02768cd51147d2e7e3f984450fdd24ee5208743147920d63b887c485a70b4ca80480192761b2a3ffc2f71da119fe37092068aff01047ad42d3a8ca0b4caca431194a640fc307802514c9071e0e38bb685a70e1c384857f0b725bcc188882d05a60104523867f0f861ffc3fd8dcb1eb62c1424686e11a7915fe2bf8311105a2bbc5148ad10b522004b798835004a2e7c570457f862220b4514870906d2251c188882d15a2529cb7983110b5220045c942d38e120c4441688010ff60db4a498f731e5628a42d18ad105a6251ca53857f01ae5bca169c311105a2bbc2d194931452317c33f87c3155622e40d1802505a53d86330836d03ee138c12d828b1ec13d960f88efe9ec307dc9044f5b892e0fa42cc859f00f24d426e5c5b90e12372c25090a30a4e0fa27aac5630c6d1d9651c86050ec919fe188882d0cfe2c4a793c6f11d8d19fea328311105a56544138b17025e000c5708aef2de63c9c9d48e0b0cfd3cfe15d8a289e4f5bcc188882d15de56544138b17025e000c5708f27115a348475c867f8cfe28a2793c311105a56544138b17025e3c8e00186269e3708e401b4f178e0a06ea788c2db0fe53c2617b8eb785f201c2188d589062117ae060807086232af42f5831115765654097946486230c44aca4be58ac62f92188c5eb157a23fc55e83111506519417a85eb0cc20c147848ac11e221f0c0208eb71d8f16e485184a10f660fa275bca17004a2acc5588801155e519c75b43119e122b040128ec715322af41888ab90ffa2afc12887411cfd3c462f586fd15793c267638a99157a0c4455c87750ff6376c6bf8a8304ba35b66b68ab09d8f3c245578abd06222ae47638ac11cf62aca784d465157a56541b48f2a9d8f2af445785eb0dfa305caca45eb957a3b1c55d85eb146a2adc1888ab9295e29aa701c5b91c05374645388a51ba23be629980a09d8f000c5588ab706222ae477c8ab706221fec3fe8f0914d65654a32870310d63a441b48ec69e1317ac55b85bf0b72285c7888a348bd717aca324ef9915a2b045598ecd8c1238a22f5c5eb2b293b1e54c8ac12ea632822f5c36d0e163b1c53580031e1e2abc01f8a1715620aec55943118bd6)) (q (ReplayFast.packedGroup 6 0x1cf41b483230f6e0e841ee825119ca4cbc71b8ea701d2356a28cc73d04630b4c76240f784160d2c11880f70669116e16980c1265e1d6439e82511106545c58d8b0521be5de444942f996262c6c5688b05002e2b820ead443156d06de53e929d15a105ee814932f29f504de22d817b08a903a699794fe8183009406081b70182032433186f119f603a41b49273026d03a63b08021019203043318cfb0de203a40128759024a22e410790dd10c23bac28586731e3201c40f88ce1095e38fc83240c18192030459085a30cc63c740ea9008818303042ac80c90cc633ec31b807103ab1214aee41b993862bc2060c0c102b206e4064875903aa0be4210927285f3198c0648cfb004200943b0875900e213a417c8de91f9e3f347fc41d5804a2c0c58886c5163103060dc8025019200843b080e916420754aac833b10460324a7186d724e6030217cc55f0a3103060648025004204948db873d110a220c1d485e5018204de78c8070818304dc17c80c12c2605b20dcc02501921d64010876116362bbc58b8a9514fa0b4c55f85b122722c144f794a701d3156433180e909d2146425391e90d7e1a42074c6631e3a18dc75b40c9804a0084092873d01d2032458b8a9303722982064c02500421cf461a80c903e70b4c0f98bbf0e960b4c421839b2c210ae62b68e5b18c107ce58d9155108629f2064c759004a0ae444680210e7a30d42dc80c903e522368fd88d117ed07ce77581251636529c44640c9819254c454b40c99dd604940f985f12da2183c0644c359512295c4ed8aee939f00944e78c2fa182362c45c49cf804a5684883488da1be225231dc9cf011103a6012873d01d229945318a5707362942074c2d30c762bbc0748abe8c7700941698021024a1cf4b2842b9804a1d64010875f0e7a18ec446884b29fa0ae42bd8b6b1442296c1ad8c3485731cf415c8ab7160a5d8c58342b98dbe1b0c59686df109653f445a858b024a1cf46178e3b07ba0ae41b895692a92412a617d6ad11090ae639e8163057247fa596c6df2a492236aab8b128d8b2bb43628ace8c77008439e8003242505965608e9f15a504ae09b8070824b04ac7e18a9481932b047e28e5c80430974012873d024a00845768b1907362af2010c125004a0084a7e80c9236e1cf43318165111a162ca7e80250c0618ec72e95668c7704e41d48de1004a2cb40c88c3b0d1618ec0188559185e072a61dc191075230ec4fb800b183a232261dc5c905fa0e54464873b056a47a2596c3a907460e8413782fd23d223220b2c759236e0084064802529fa22d409c83dd18760ea41d183a10e56207c17e85e102ca232413791e882cb0cec0b28b2c9877008401294fd024a1cf4446c8851ec622344e18b8892b745349f88bd8824b0084a7e8aef162e049455f456185fa320a092ca6301d329f42d88d18819300848db8139004a1d7c0748561229a37841ee938d02d617742ac812514fa2aac55f8ad101922c5a092cb2105a60494a9b8e5d28da30ec3ee4561a36e04e460482fd0ec22e446c2807124ba05a42b0895a804346dc09c87610ebe49d40108de10e56393c2f18c090ac201c2727d1b702721d7c93a8de105ea27dc7cd8e4f0015008633180212335393e17a954d190536165c8954d09ce178c0af814100c2135c03842fd85f60bf2480c4852035022600587ab01110a2e1b1885082cb144422a845302ca0a2c03040e38aee18140718bb2858f5004a1841af890a01c20bdc2a72789053e5898871265a038e0128adc819b17a47454097812e393c06683750b7e03cc04b8b0114f2038c73a8b1510ee170c20b8d4113722c4c575882f0c1217a40bd8af71e562aec0d7814f159905ee0668b1301c620bc1ba85bf012e2c0453c8e75162a21dc17284171a8226e44808a43067e077c18383bf00d71b74105822d02f6082403582c69203025c5808651019a2c4c1ba85bf14f2038c73a8b15105e21dc1728d411e1e3aac566414f8b4a037430f85950c8e0a840a740e3819a0dd42df8e75162a297c0718a79012e2c046488b1315d618244f78b7905ea0f146c285c31202274c87883c50faa34d40a24901a3265a1a0d7caeb159a249455d40cda9262c4c480802515ba03347c08b131fba2a9c7f983dd1202009456e88711e7a341c52f836f05ea2aec11483a9035e0c827c0caa7162624040128add10e20e1c7c08a5e9fe7290c04b8b0114f2082c5538d411fe6490452f4ff3962624040128add10e23cf41b7838705ea3f7457585e920da49d493b83231b563fca836c2f5004a017444383a906460c847f9c0bf13a64e3a480ca43012e2c0453c820b154e35049ae890124820e1c52f490196264cb458a8a43012e2c0453c8aa71e7a2bdc7ee8fdf14be0bd41b7800315ba5bec7f983a906460c846d580bf13a6240403b8e4a9fe717b44434fdf868a0b948fe4f3d9a82025cb994e4f80062b72066c5ed1575025e04b88ff14bd025e6c58301012e393c57b80cd162a2b745538aeb129e29e2066c2d3012e2c546a080cd29ca5a8a727c8330602025c58a8d4129262bacb518a79019a393a5afc37516bd39be200845496bf16fc37e886a812f00942df8097162620bc7ee8a5f06de450204bce6f012e2b745898aeb0bd22b343028abb0b4a38845af86470c86033c24681950a6e360c23c8f3d269939be7378f7e9f03) (q (ReplayFast.packedGroup 6 0x24604880708027004c0654145802605120a4c013029503b600980ec802300440a449438022051247bc35d240521f624e85bb0b3d213e16988508f1f5a9c52b47658b3e1674318862f205514665a5958b0dc6290a25ec1f11d4d066e2f3819a895703a458b8759086b2c4c5968b0485f32b8c5608cb51559050e561974515a503a639e8759018203a4002823104a20b4c17c8143088210d45708ad512f62a7221acb8f10e210d45314441957e21c4558414384a20b4c2208142889b2b84577860515a1110612882d31106298c577843595a25394bd442f984a20b4c1b989cb265e220c17c41a5834a23dc4894231800a1c2c07480c112b208c45318ae1157e2bbc6718a28882b55ec44084148463030412880e90e7a08c418e84bc83e72a746ce8a1a83df025c512417b815a161a002c0c1000a4cbc3ac873d02f6113416984ab0e7a1d6406080e9000a4cbca8b81ef02f61c2416994ff02ee16e47958861086a07cc2208f331d4e1462255cae313462b02226d5172c8105ee07481ef07ba1c2422684ab000a03043ac87650b7205ea255c75f0cc64e342554765889a0f740f780052a2e03a428c417baa2e05ecabe45198e120b4c39e866319222184220817703e612ae79984ab1905113638482d307ba07bc002951701d203043af87590e7a198c22685b91e563a9c0bb886108823ccc0f9c1f3151111365e0881f0e12158c840848500e202a412896d71c1e05eea8b817a84cf1c246488861089a110475d41ef8eb2001407480c10e7a07bc13385190c47387c58d4519a65e146431195848e4b21f4525462383c62ed43bb83e7004f009c517451985a629945718aad158217b468342678eb203a4002951703de0b4c060932f0e7a260c28c87db149229fc556878f0f7507be589809714be289453c8aa712aa2aea002c0e901821cf412881ef000a1c2443088af04cd17d670e8a9e897b0b4c42782d30eca3d7c54e40058e1207bc16980e901821cf43318861115e12f4410854b000a1a6423c84850c461c9454e85f5153d1c9612882d312861c9455f494385a6250c4bdce1d25a9250e56a8b8f1bce295a444cac90dc228da392cf1f0ad5188e6f78820800b03043b091b70eb21a4c0fd8be5000a1ebc24e8bd9255a1322002c011002a5cbc002950f0e4917d67af8aaa897b03a433182fb09574ffc17e442d84de0ada16ecb4f0bea0012133c6232bb507be2d1888f01d203043b0875f0eb21cf433187090b7e16e4020851f03de22bcbdd894705ba099c36284bd075210b445287af2f16222423c9081099a0054255488984a20b4c3768d47157d1bb6169856a8d8b22bcbdd88a3114e1ebc2028004897b5eec85b800b1df2345c29585630dda2082133c8af23ce3da49c690b71df107be2dc85bf0e12168c060825105a603a48db87590e7a198c1bc81ef10c61b145f2908108f212f4257848500e20bf409a888904ce0e82444c2d3113a227c78185350e560e94133c3a91b06099a427cad5171e220a3b2c7651c3a29523b2c2d31ebd1d2e5778aab034628a2392c13122991ace6128aa68c473e7cb56888888df2e7407641ef987e2a6a0d7c82f1ebd03a633180e906da07dc76c40e9870e03040d782f505c603a43ac873d03de0c74362445b9f662854519834b14d109b65898aeb152228945539695224907be447851f03de22bc3848c1683df519c4278db51fae09b422d876503de299c53e91c914d107be0f791d5142507be74d846f154607bc50a446f93563ecc161901c88b729c450e8b93158909b674d87dd08b609b45448ae70d662a7a22dcac9150a28dc4db8a9a84db18143b28ad903de286a0d7c0e9018246dc3af87590e7a198c1828821070e010413692750c463da438487251d4e06bca3385fd04a2228c771807108d211bc8d784cd10ba14dc19180ad110a24c422d874a92630b4c5688f5f15852216169929088b7038c3028a3915b2116c54e474b85a6519c32189428e4b198c0f8847b2032544c11041af8ebe49d47cd87090cc6208406091b71d4e02842fe852f0a4a3b8c0d784cc8c471ec43d78725000a10241cf426d870e198c18280e90e96188c42d83690ebe0304331882112f6365c39e8931110a2294451873b032209b2442c885104124c6331882101821cf43d8872504421edc442cea705a6094435f87668f6f07c40e7474b8e960da419d8663060a0e1c02080e91042152c060875f0eb21edc44283dd2aea24c42d185b905a6213c1288b250d263734266493180821cf449884d308f20b4c12888d10ae602b419383a91a8e576a468cabf24f22a0a442c7590ebe03a43a583690f6e198c18283870082208406091b7110a2efc42e902111a12efe1b48861114a168c2dc82d3109e17f41288ef9031606145928317063605b2592c699138711e49e148d190ba226c9428631205522163318305070e01040748821114e4f44455885d0f621c9494289310442073c753474b8cc60c141c3804101d220843af875924e2251c93986931d4e1edc266846f09563fac3a547b78a9214943a5d57527a11b1616982512bb61afe7cf88828c6f186453683e71535146662382d3160a2adca218e8a88b71b8474440e98cc6116c3af927501d218dc77f83fb01821464592463785ea198c13881f11e66544c72540e98cc6116c17a875f07f649d406087610eb2) (ReplayFast.packedGroup 6 0x1b4c1028b9f138e31025cfccad05b22f143f9854500611d3625c8d851e8a141a21cc73d1f5e2a3c656874d07fa00c42a28439152d1d3639e8faf151e32b46d98cd51b7234647de874d05fa0e849c68547173d36e628383431c9d36ce39e8faf151e32b417a83c516de0e7c09c874d1b7201ec9b685451b664a2a6dcc00b01420b441308db90fe61424030474d995a3ef4065866d19761d32547cfaf0df6271c36b8bea8e872a3c3a18a8a9cff21047c24e5b8bd239b2727cd850b56556221cc4390fe538fe7d782d90e7a1c4c3f94e3b8c5218940054e2b87620e0ca998d270be2379270fcaf30e862bfa70ec8412ad937be70e8c6106ea37ba70ecd851a4e3ebc37b8bf11c3a51e46858cd49c3b3ebc4048de91fc5383eb0f8af49933212c64c83771bdd326649d905b1c1e2bcc7d785071932082c1ba836f19aa387469084b89c3b2a842838e2b2481383e579884714e5326682d8faf1c1e12e44568c989c1f416c7d78e0b299937be38f8fae9bd3009400180d904ba031cab681549b9b32b401882d10fe101ce0f4807281cb2d342ce859901ce039466d4b4d90362d347534db5995a1fca6d9c2d90fe536166c28ae49b3b1d1c3a18d049a2f15dc3078d9c938f271c49d8d1720b60d342834d9da8fe36163a18ae89a8f32c43e246218c4242aa68ccacb0e862b1a68bcd191a2e382ca8a4d2795721d0c55a49c79a32345ca8a8e0b138e416a68ccd17067654546938a471a322aaa693cd170676545449d8d271a322a82693c93b1a2e0ceca8a8743154a34661af871f20b5335666a8a589a2f141c68b8a47069628a268bc93b069631865118743143d305e16b806096f322c43cf87ef0a4a084254bc6f90a8a1fba48fc8b10f3e247a543cac1150b44045784187950a061c4a14a85ad1e061c0a24a1395725d1456d49259052538a435cc850b9a278a0aac15514cd0f96b608a9482ab055437e886b07ca249460b43e595060f945098a872e1924961f28a872c0a2a144358a83115e2a5c4928a88950f21ac1f2878702aa2a062dc84a11eb601041b991fa929b3cac6e58373008121ae0aa8a951a0e21ac4a68a970a16210c540883521452a063c38a91150659e47428a8a929b21ac54a8155285a1e1c16996791fe921ae54083e514262de454243e582aa0f9447f8a4c87cb2a540aa8d8b07c91e1e3c3894d02aa1bdc5418bf1116634b4526886b17ee55ac1ba8a1318c2299a4a6c1550dee2a0cb3c85bf0b722a2450994d5129a2a045f8967a8f0f341c54a82d32cf21e1c0aa494d9a0e2a54169967902aa105c3c3c2352d850f9654096790f0e2a220cbc3e5032e10a20bfc6fd0ab210fa0aaca8300062a1c68c8003150e2a240aa8a81129a284c0d18a830b66191c3028a850c9a14dc0bf87090a9e0b4c7c8856b08f2248a5fec6e1102b3b0c40a920682ab25340018a8902aa0da47c8415582aa05fc3848003150e2a344a38f2b152e005c542494d82fe524c4a68387149925360bf8a670e122a0c0018a870a9e0b4c54683011d66341c76d8a8f000a2ff20aac003150e2a4468b8d0702aa34844a6415580062a1c5418a950bda345c2a78a13151216cc685815514992de6544861d152e009415d8a86929b382c7f28a968c3b4cc4647417f94ce2de4509800302fe2a5c8178a83150e2a2c54485e70c1216cc546883f0a9e19444a689d9132a3d3430e82a10162238a5bcc00302fe2a5c5438a8d16f22a047d28a6682ff000c5438a8b152a349c6a385bf0b722a2454a8a8304ae2a443878bf102fd351e4578c4d1e1a09e4b6e4d2780062a1c5418a950bda341c1698d271a8e22b4a194d4790c61c3ca194d279512000c5438a8305a62a346a3836d1a4e28c26a3ca9500062a1c54185ed204d349e54586dd15022a542f68d070a9e19444a689d9132a0dbc5098a67108e082c0eec5b306ba02c4821856f03ba02d446b4d198bce2a225bcce0b16f22a52356c847102a1ab419a4d07952a04940128f9e88c316e461e80410dfa12847ad415585a62a5411a800302aa2a1a0a9c153083e0c0c9b74155952a20b411a8a8d02aa2a2c54a882d0a9e2a242f4856b0b0e21c4180894d13b2221c441815309fa4dbc20b838708c1055654a882d0a9e2a242f485870f86341c8218a811b8611840aa8d210c3a2a5a68bca890c12181454b8ebf1509341e54182d3046a000c5438f9f082e17b42a78301129a276444388830ea64dbc0a9856e99f71ba4a7147218c2a1c8265fca730dca29e265ac1f90912547a106c6b7041906761ae819c816320c40584c479f863f62355c8470d5530fe4218ec696ab223c5aa4c3b911e0c2a1e3c2d3078d1f6e16987da986b530465f403d911e00f2614d4fd28e1309640a91b481ef211c07b4bbf9066341a183c82f060d2ed62d6864a973b223cb74410d9642043232cc0250cb10df6757837c965b53d4a7d498ba9ea262a592c2d32b491eee1a887ba854b005415249ab85a645f2170cb6105c1260e4208c2890b3009442c497b90e639fa2a0c8410a8125563d49286892320b424842af8ab60aba3dbc13b1a4d1b3e17b87b6879f210436740d996c203620a5c6d9079d0026012800882830094a3541358f5236ca038c13500e104ee09d8070817f02fc03840cb828201c204ec09d00e102a605480708147028c038409f813e01c204dc09b00e1)))) (q (q (ReplayFast.packedGroup 6 0x17a40f78a7906823cdc0f78f6902aa42a455d40519b260b2c58a87711626009456e8aeb0bd201441ee88ab0c0607bc57584a9154e068c340405183de0b2c58a802515ba2bac62c8d9316122c4c2f484a9154e29e415d8acd0eea2a4417a8347012e27f44b889b900d2200c4058f470e8a1d1ca8a888707520ef402888d30082290c7938b010f061e1410588df01aa0cda034cd9305962c542548aa703de2bac0d18b1314f20d1c2148299084a0eec0128add13fa26e450986070c16237c0348903125a0b147618792942707bc6c982cb162a12a45538b1315d6068c0128add0bd21a063408aba8eeb29e495f8aa689530da44a3426d94f22a9c1a3826c85971dd458982cb0eea07bc4478a1321fa025c7698d93191a29e4254825d1c1e17b46c88a81159912a60f784a902a93236165877503de223c50990fd21865efc1dc8a9104ba08a47074a138eea07bc53c8a13159a035c16585a9191a09744b58e0e991b223cb45815494271dd404b84611da51dd66c98e1d10ce1dd45868a131b4238746468a4106ea430cb8187ba991b223c6c98c8d21f9284e6d08775161a387446d9515018e284a70ec5bf1b431dd45748775161a223c70e90fd1b421df43bf8c590596487c2d987211bca387c1e083bf0e9e25b270fd74513b619e456d4e1d911e36846c98e1d21860da443385a30eea16e456582d30596487c07ac60f01e938763ba84171c3a2904b81920c9c3b223c20b88b90eea2c34769831f21fa1f641654e0f95ba1dd456d4def954e2a943b98aa2930f261c55b4dcd8bda48026dccf5f15c93036ab08c0d1b72429c2f48ad722e629526dcd5611c2e429a6d9d4d1160d36b6689923c9b4b2bd412b8ada9b27364c37e8ed3162a2bac6c2802515ba17a43848fdd2a2a31644414d938e121bf46c28ed31b4a2c3c57a80251b262b6a6d2c7090dfa36147698773160e2bcc0128ad91b27095c5e14d85960a2c4c3b98b0c964f2c9c58ecb1d2b1535d64158aa31fbe29d26a0c6f120c507060e088209a4f1bfc2ac866907b21e5c65d8e3b2296002a68cc7970e69345e2f580aa9a1b19d442590050db630c45834cd5963637fc53f4bab975627dc2ee85e10a56002a5d5c13f17552f4e302860f17a51eb68a690190b9e04fc3d64ccd8dfa315c40d8f7e995f20a4650c84b0af6438264cd0d50b76039c6c985989913228c4528407169d31066308c4114c131861bc8a0f1496318437e886714a2168c2dc8a5314ae0c448ea4c6186f2283c525800314aa3e8c6308f2b1912294a630ca5b06f2292c5168c9914a616e46304c9980063e8c52a8a4b141e32269d08a5698c32964433870f14be3224532802514aa395452b4c41941e293c45f8a5082f3545c0bc8bad988229a45178a7514ee57d45d64c41a9e656141f38d752e052f163a482d31d152ede7538fc1017d225e3bd8896973f2b747788a9c96f30ad4b0e4aff904233b4666809f279649ea54bc2f7176d2a3e2f68c1e92770b4c57f81d51c2d23a6bc19121141d2156ab0874302aa223c7ea88552cde38745294855911e413c9a947439a825a8a283c88f149e3fbc14d44b98f4a110e81f88a6806b17a45f440318a0e1e1c82d80310886318464c882b006a56ac25c8cd51fbe524c49d44b98f0e416c2218c610b7e3ebc3878c8c8887110c69385b31b09110e693878720b600d4ad58743097200c400184430bda36143048da48e871e1c82d8faf115a00c400184430a9e3ae42838d191b0a1d0c4d345658aca2dc23c3cd270f0e16c46c24787806a56ac6ff85068e9b22b4595904905b91d0e307860510a910e606b88e8806b00d482d8d270062000c221854f08723ebc4598e0b1d72318474e8d191726141a21ccd85006a416c21c84b91f5e22cc3078eb91a3110e66c2802508863ebc01a905b1166181416f8d18806b00c421c87430db64dcc6c28823006a440469347438e86361201acccf006a58e23a1cd331a4d15ce0ac87ee887300c470f42dfaf22412416f40318ae6141c7d784390f3e12e43b8803120b639dc33cc25d02a915ce22187432b561d34630803120b63ebc37b8bf119aa141c1a082e526fe349c6f780b70bda153c68686790ae51d36018905b1f5e1bdc22187432b5622cc21c879f09721dc465783cf1a311d0e2838faf08721e7c25c88430ee200c482d8c59194110e6018905b1f5e1d0c6c288b3087212e41698d2701b22d523a1c507087212e44218faf0062416c3a18de904a23ebc018905b0dee327466a8c5920be0dd4ad58bbf1c1d1d0e25c8c611b0a141c018905b218e34646938d1723ad12a61a090a888733ebc018905b0dee1cf445687ef1b0a112c3c38e2b19aa3ddc64e843918c1112e45683850a4a3a9221cc33b1f5e00c482d86f70a0e38ac66a8bf1257a56aa018cd85006256ac2838b9f1bfd00c66c28b9f1f5e00c403c8a8f0a0e55644e3834f014a3182018ca8f1f5e1cf46568b7909721d343a18c41006210e468c8db919aa151454b936d0fe638fc225909318f110e662080311f5e32b439e8a8f1b0a2e7c5bc84b90872110c2548cbb0da619b410e8bc51c7d31067d78cad0e7a2a3c6c28b9f16f212e421c844305a21fcc5e2c5371b592e7e2d88d2696f322c45bc8dcc8e9b141c6c284391f26110a21cc73d1f5e2a3c01284390e861d3468c850709720fc4656858b0942) (ReplayFast.packedGroup 6 0x18424282bd0fb649d40388dec8fb7000c99782d300fa0554aed850b0fb63dec60f483380064854b7347db94d243142274681870e1a0235ac9df00f64852340cc2f0226198c384800500060be617c86968af32aec55c90531afd0be64d7869517461ce20cacedf0b4a11e43218fb920e101f603e8709032a19ec33185790d2e074434a84850912292458d86b514ca26bc17c8a2b06ae2f9c0aa825d0a590be658d81790d022f0417c46b580fa065433d86630e1215e434a848509121a5c78481f903e21e1435a88ff07f6547c83d478599f2208235ac07d032a19ec5608af1145616cc33187090af21a540dc847905a61f6a2bcc07d032a19ec578873d01822c6c99789aa8ae3068c72f419580fa15c4532812f000621a40dc82d30e122bc4a8b85790b7e0dbc4b4949b205206522bcc07d0ae229940458aad149229fc1a2812f000621a458d81b915820b4c3848af1008228ac2bc86b50b6616e42b7856b015a11e40dd8923099e151c24c9275167a07e40f8806100e251f22b8c785155a09e470593a90b4628ac5698ac10372363203ec57115fa01f45328b1b15e2000c5718257162a2b0457880031cae05e46f38aad10d2382cafe457180fa29942b88aad0f0b2c6c0dc81791bcd15fe17e88208ae31bf42b890c7094216e44598c2f0afd15c657e807d14ca20cc2b88e0b162a23f458d457180fa15c2339caf114562c6c560851f229d01f657e807d0dfa1e143398bf1163624bc58a88fd82f24b423c2c8ff08c21e1458d46738ce601f23c2c92f046919ce47f857904ba19ca0eecf5d1e1101f657e8b070ca201f4a8b8a7f1492082c556878511fa28ac36e8af1141225f44e282d31582000c4348e57265e077247ec5b906de39aa3c2c07d0f0a0dbc2df8e6a832b2b0456990b90c8e033c0ca88fd02451e16001857995a62bc48148fc70f0901f62bc8b1b27522c5457e8af1000601f249bc937163515e657e8af10af2382c58a8b1b125e1d247af800315c515e65248b07145629fc1a5820b0af124de03e8af08af32b4c06b8af10b5a2c1c28f8003236640a42bc417982f23f0a45ec75f236e089c446c5eb08650eae0aa812507551f6e434856a831306244a147bf97363782296c7350e7214b42754793a0061efa283c05f0a220e4a0bcc25d265d044e33d888d0f2624dc44687930cf601442df8709178205e45378a69000609743309141022605547758dda82f319ec4218097111a0b4c3c980510b7e1c2462c94e502f223fc3309141022622f43ed825d02aa376c28347db8e822a7479087da82f331640bc493785a616fc53e8ae11086000c12e88ff1aa64552446c88d156522f653b9703089d223633d80970d020b4c55f8ab115721f1e3a080cc8f2719ec3c98609185e53d45ce479385a6025c57493d515dd1abe531930f01991a0616985bf1096000c12e88ff111a273a31acc33158510c67758890822712844bb8ffb02263b7443e439da05a2b9a03ec25715c50146034807d15a201a403e82cb00a22b14569802515961d04340407d80fa0b2c357957718b222f203ec07d004a0e74357806900a20b2c169851f1ef6524ca1187930c0a10c450d439d8d5e014479c802515d20a6616981af9ef6385a03ec6af0532364c3b8807d073a06bc79c8a9f14763da445784a902aa430452b88e9156642a450e439d853201441658d930ee21cf4abb87412a2a2a94832886f115e0e720d7c2cb18b206bc01288bc835f1a04357407d8d5e0a6402882cb00fa29045248a3b004a28e451787410576283447f81af145901f6357805100d20a643b88c59058618d4012807d11fe1f1c52b8a71259a2d9c80e8ae502aa4c2c18c892d97ca08723e3c2990d5e01446c987c70e7a1d04a8a8ab90cc204b23e3c6af18b218d401289aa8eeb2b5c50f82bb14e510c601282bb1c2e2b6a03ec41708b618d401286af00a201a414c82cb1b260b4c7bd8775004a3deca33851f05a61dc4a1187930c061814455843107ba01f23c9c937134e1d047af8a1a863301ec03b80a1063118d6357841700d20b2c6c98f392aee22e443082d30b7e3d7c31a86728d5f0b2c357802516351abe03482cb0a3e1aba3c2ca2b0b5a5eaa357c771053201a453e844d10921abc832848d1e3e15f2357cb0d00d2113414c8ae114fa2bbc55f86af14c623fc79f46af94fa0c048eb86af292628a23c1cac514e25da452b47759c2e2ba2212c699037a4202034c2991b2601a421283751501109614c8d930ee20b1662b8f0f071901a66c98dc905321dc4034881b20b901a614c87712146109414c877100d2301c5b14069884a0094162951500d201446068f28858b0b142308298884b01a402882cb16360b4c0dc8e16858b0a643b88ccc80d30b2c5878c59058a2c340128fe700d10b1602882cb161e2ba4012829924ce3c9c6d28b0c85333614212877500a20b2c6d9802505321dc462c8f691bde0b1402887731b261e0c8508a228f071dc416580511b663da46f7802517860a6462c81a3004a261c2d9864d0f8e26aa3bac0510ee62f0c3ba8c591dae2c923bac2cb00a236cc01282991b261dc47b484a91b5a0552212c42500a11a0662c89aa884b0b2c6d9802512750b166f3923c85332f0c7f385e90ee62b6206acde71e423f9a034ca5d1bce2a92028c2cb162a01443b88b1314be20bc0128add15d6)) (q (ReplayFast.packedGroup 6 0x103232cc3ff2e0110be39184e71a3a40620dccac100fa2c6457881b908190c7e0a08b1e83b72b0499794991f8601f458c8af1081a076c0dcc1b915fa343469941b9803a56fc6ec81e703724fcc17e84e107fe59b20edc07d163216c40608afd1a1a2f5a0dcc9e70cb101f60ed8b15037201f418f88db15fa216449b431f94560c7c56081b915e201f442c8e32863f06e403e8c3d14c9076e0dc8af100fa34b4560831f03b610bc532431f80fa06e46968b3283732bc403e8ac10b7216fc51581b90ce62ab40ed8a65063e000c74a431f81b222e418f46738ce62bf435781b90d022c6c1698df1162919ce03e867314ca022c33d866310ad19ce2dc85bf0ce51e46b4785a08edf26f44ba8b5a8e87198cb1247218e0e49fa361c52b242a1a6a346cedd17950eae1b98f7285c30c044748a2f06822832165c3b10706276c61a873d0f2e21ac39a40538cd2346200ec02500a6007456080030d1a2c62029c025003a0b2c02986bd1631014e0128b1b05c2179402942e1804a01f418f812f11710b2e330802505960b8442b807c859700941d582cb0d5f092403e43ab804a29942f280251636103412e83aa8c4f32a400542e1804a0b2e58d8b1915822a1400ec025003a299453f956706820cf458c8a2b155a362c0014053804a0974b04401d86760094029801d03ee01f45248b19069a29fa00ed4350652497400e4053867600941658b1900fa1c2c431800300a61984271867b05c222e2165c169004a212c35781f103f207dc0308a490a22143420683630c4e28ac16586948d5f05a419d85e5004a1abc190881d003a03043b48b0f1636386458a46af9096009492e801d0cc219943338159017e1a74515850d06c2089c55646278dde05622e9c6fb02b114e629c86070c8511c640f8d9f1d4d10c62dd84cb09a612840ac440d962a103458c86e50d85103657e8b1b162a0c2c58c8ac103722bc4206843088df4efcb8d44319a6644046e386eb160e29247179566881b11e45788ac10b6215b469991011b8e02b43758b0714922d94ab3430b86162ab466a8b18861751ac58c42cb8cca02fa0cdc60b033500f60cf811300fa22e4165803d218e11c4185403d859640a40cf807d007a1bf461d403d859640a40cf807d1ae60b2c128819f0d02044c169807d0c4e50cc01e83c7aa2a5d9c5f483c6807b3bac814807d0cd238dc54b840d0ee200f2206c66903ba1b2c366849b015208744fb826f079a2e6a165c19f1172044c03e800304ba1bf447f81dd218e10342188771059619a43c286cd104211bc0e2821b275e1cd404484e10bb2174c3b7819300b606d2218c07d1dd61a0412e82e8833f044c03e84310dae1bf40018681067259d41288471082a1abc4dc897113fa290c57b81ef15ba2c0462985b30ca211fc390819f0412377c5c346af978a2bcc41f85798eee4b72238d6751ace1ffc304888109262b62103c29f20523194103443182260da46e488670b4616fc21880031d8210dc814829f17260fb2218c3691b9211c408981dd0cd20da443385bf0d02372421887710d9a35a457f44318af210c2340d32f04ba04922bcc07d20520974340815488e301f4165857904ba055423886819cee1f72238c07d05963164218c43100f9044e31b847106d23cac08980c50af301f41658c59205210c2089c70908e218dc1b492731e560314089807d0596000c12e86612282055449f848d095e1e441e3857916262b4473d8aee8af33bac2bc868125ce28d450b9105175229aa340ca7114765d8450e457994da0fc43e24471818a044c0208c5905a601f4238800304ba21a40aa81771faa1d0c4208a5315960ec4a034471818a044c020807d0d5e21a4814857908e24144062811300821abc434807d0d020b2c23883cf197a2b2c3a0814288e30b2c62c84708d5f031462c82d30d5e2afc5708b050a9e099a357c251018a01f416995170f8e223452a86af14ad1f1e1698abb15722ac43e38ab2911b0b2c62c82d311221ffc4468ad50a9e0e72446c6091a062b6a3ffcadd0c122baa3b6c1ef15762b743b68acc84cf298c586958d14f9031606287ff0c6e099c33182d3000609740bf8fd48fff18dc133866305a601f4062800304ba03246c5817f02aa21bc23c8177101221048298a531432453c61640c58c6e0314133c6630e120da49398267000a1a5c34a81f9091212143ff8227111a0182133c70906d249cc0ee9141127e126c25788bd10dd031641986371b16198c38482d315023bac0bb815505f22f948db9081127e1214257856100e221848a080c504cd18de31b88b91c0520ce38487db800a0be2340cae116262b444c18b0c8c6f18dc340870905a601f463083791dd60a6c0aa825d0fb60be407488b91c890be633182f88fb720cc03e46378d02010403e87db059618dc001825d10d205547758eee8c6f01f43ed82cb18b21a04020863710d2545c49e8bad26ba224a434c7090cc225da31bceeb00fa1f6c1658c5910d2224c31b81e290d31f6c03e8c59210520ce62c88b91c063bac8148e828fb71c24340804100fa198c3ed81dd1172372c430886307a617f441981551c6e2f9449f849b095e0c6c05486950d3246dc18b89f7074205b40c1808887a7198c06083d30f0920ce77590291dd90c6e331831b0bd646dc34b47db8cc6001438486970d2a07e40f888330912) (q (ReplayFast.packedGroup 6 0x1140338043008e0314808820313fa1b840428081067608cc10589d48407080c4ee822f13a2018c032804500ce010c02380c52022382c9d489c92f06279474d843913a908be10189dd0106021c3878e0b275212a44f689c913ca28243078bb48407080c19d835d0e3e2722101c35113a25934ae083a9075a0f744ec82f513aa0f9c504874d115a229c4528f9b1df1031610189d1018a27741318359140903160628a0104061aba062c04500ce011c032804300c603144b68357085627f40288085010e08ba1abc3570857080c4e88a0513da22cc6c589c91d72279421589e086af08946c589fd0dce27c44a685ae845f0d5c3e64203940a0114033804700ca010c03180c512da0214043822f040627f402884218e821f3a117ca01104608bc131958a845f08bc11286d703b90d5e3a08a0484c72754131834b1391098e3398a0106761252117c22f04c62804022804700c60194033804306ad08ae11589e484c70114023806300ca019c021822f1a0a098c0e8842121a61b9c4fe89ed140a191475c86588c8b2814459820313ba0d444e84421867612544e4834b13a90d661dc964c845f0d641128263045e198437986d11fee1e8c849422f8de619840e88225045e280483286d10566424a117c9fd0de61984375808501021b44102822e86b30894250835913fa16bc2108a008b5f27844f28083010e044c44788a913da179c30285a50c89108613181d10dd619cc86943598942279437982630cc208941ac8a01025e27b450284210d9a10940de8693095a35740fd44218ee21e7c2d7435993c2281433082630f02126c1ac89d103f207c403085eb0cf60cec1af832307a227721acc3590cf5098e2108a0104c61abe4e88359140a278433dd10113d9108650280c504c627440228067008e0194021806312da10841a889dd0cf61abc45990c68d5f031404280870d5d196632c89e48d5f27f402887ce8cf727944f68659845627822d7ce8d141108ae2d2822a86a30ee41a8964c8843019c0328063008e010c39e8d9d0cc2454a131c2631402031421089fd04062812210c04500ce011c032804300c625b43e18051010a021c3e791710e7a1cfc36b90fb13e1098e022804700c60194033804304c60d5e6828a05104652cc67d4263940a52cc5e784211be9076e0188882818b28140ed80c504c60d5c2d78a01104627b432c94e28b5f0da425488670b4627b450496a10c1e16e44f243578b5e0d5c50045af84c6076c0628a050cd2089437586e913fa27c43ac81dd0f0210bc2c9951f13ca16bc4e44263940a27741318a0110460d7c64f89fd085e279402c89e084c70314502808500ce019403180470086021c022820313fa0d5c131917b1a09098e50280c5044a080c13189ec86af2814062820313fa27b411286e713e2098e47f89c90082372c4f285ad13c208ae2f8908e8407019c0328063008e010c0228235025e20ac68240c5940a0214033806500c6011c0218087008a080c4fe80c51a0a1d2437387d2818b08ac10189fd018a076c3348085010e098c34b87710e7a1f3a131c0c503b619a434b80c119721cea115c1db0cd2098c11586cc84c703140ed866918e108ae33481db0bfe08941274203818a2744033806500c6011c0218045215e34140ed8203040a3212101c1df010a0204115835106b20d5c4ee8a011c1627220ffc6e92cc90316334822500ce01940318047008601144d780c51a0a07fc10181bd051e098c68c89fc84c728140ed8669010a021c3a486e704c61b3218fc75900a5031611289af13a2076c062831f037627f218fc9d1044a26bc0628a0503b619a40428087063e28046a084250e7a1b343b887ce818b1a4c502805313fa0c7c50082250cf60094062467b8cd21cd439c87ab24290c7e4178359193d076e18f81db0ce70d344ea46598b6227820edc1db063f1bf450042638ee21f320edc045008e018c032806700861bcc5ba8d0482232b8473f8ad081a301f458c81110cc619a457e8b0701a228ac6ab8af081a301f458c80d1158229fc019952314c904ce68686e516290446099807d1632208c18f8110826703440ed807d163206e46188c87160e2bf436d867a81a301f42068a4903b601f458c86af0cd21e5c39a80d114ca26bc33986d70d2e4012068c6af0cd2076c3cb8735177219640f3807d16323c2406890bb04c633e400596712296063c71d80ab017e330a068c6af0cd2076c3cb87350cb2079c068807d163251344f181330cf617ac36b9005037e1a5a099c7970cd2513439984e1044e079c78481332c9633e409583230bba02ac1b3935b0da904ce0308227026606a40b6467b80fa19ec58c46af80fa2c645248b070dc619ee411831f29c5164e33185928ce7208cb544659803a2bf403e8b190372343418f8b1e885f19a490d40238046191a18fcac100fa50ec58c41db8372030457e807d1632343418f41658ab205920dcc07d081903460ed807d163206e439e80c115fa034440f82f505fa559c2748cfd0bca178409c8f9916922c52068c1b901a2206c33786710e4e1ca40658d1f0bc103460dc873d03b601f458c882301a209bc1fe8f57073d03460dc807d01a259b43ad840c81a310bc67c81b90e7a076c1ff93f309ce034439d838b07322eac2f28d5a81a306e403e80d1081910be0dc807d04e210bc5ec8659118a) (ReplayFast.packedGroup 6 0x2664235c6fd088b362c5404439884226b44e087490f8620ac4d48417117200947af89a4884327044c88439067611ac4c68421138a210c4f54421859a26c4a0a89a9132211144d2846b131a20bc4dc8421063a3cd44da44218b0a264422289a510e21084235c439059a26c4097926708d63c9c4e2446b88720da44cc833b005a00ac2354445859a26c4330817e88730b344d885b9228110862228998859b0b344238990859b10e41668421134217e433d89ad0dba0dfc4c4467b8842268421c82cd1c0517e621089a108720b3435b86511c0626b22c1c8a5114653bc5a7443985a626f42c582cd0842268421c89c50b061abc4c2867b0bf226d432b86830dce26241b88991059a10844d0802d005627ac19a898d05da13744ca46e78b161b8c35b46838d061a4c4c4468393220d0c341467b937a266433d89bd13525a9c4ce46af8d5e26f235dc6570d751abe3428bdb135117e63cc85f88d0b0d3c4c8458393721a144c2858316d51a1634289890a321a4e1a689908d0b26e436f89912b162d5c1a189990d0700cc4c645f9a51a36a445244dd878a0bd49108d87169d10e621c89910bf226141a784dc8bf3264426e834306920d344c689990066262226ec4dd005a39344d689910b1600ac19b8eb507ce263429389988b0716dc4d442cd93520b342c1452786ca10ac38381f70d050b3629385f9131a0b344de86d70dbe1b8c36d89b9131226b40fb836508561a0e11387631f4d10e621c89b88a4f266416689bd0a4e19ee1a489908ce75a9c4d445f9859a26f429383431321160e16689bd1a66267221cc58b0871149e4d489c1059a26f4880899c89bb31a44c442cd805a13744d68527138a0b3477989b8859b160c29388b31332271441f802b059a26422c1c527138a20fc26e89ad08422684016802f131a1a0c36e8e531311149e26e89ad004a22b44d289c11352095c4dc4283973609c414144dd8a4e263426e89c5004a22bc4d289c11352306c4cc44dd8a4e13744e0898d105e20fc44789890842268434f802d005e160c4dc870302ee05544c989b5046206ec6bb89af0cc61cd439c879b08ce48542ac85608b0720fc016802f0b05161601289a50bd226a2293c5271351160e3bb89408a4f267438484dd131210844d08029005625a44c285b30a4e0da46fb89988a4f108479589a089bb10844d084dd1ca6263226ec4211342270426e89c50d3e267400189a50bda149c4cc83731e55149e73689c089bb10844d089c1004a22bc4d289a9133221c42f48e53088b379c4c64421884226942aa8845005600bc2c2860513511086422802b005e00944e28421137a26a42d585828713169c1c44439805a00bc36f96e288431a7c001439d8de619842508c570da2132467081bd0a4e3a9c4cd43598df2339c1538c18858b0e7452b4259880622c4ba34233aafe2c5a095ccf9025602aa0eac2d3160a0754b1e422f9f3e21fa115c31114ad080e36b86951651021e1388269027604c426f8060810b1c4c93f408399562b42040ce770fba2242033c44504b2096c10b936280cb1374031802500ce1a1403386ff0f52493433486cb091a1b341028063004a01940408a9d15aa2b0c53792bf02aa3d9c52a8b6105ea2b7418289ab0e922b5a040c067249a018c04087dd14d229c453685e91d010206033924d00c6020454f82bb1535020603386ff0f5219a4366820500c60d1c0408ac501ae155442480830b4649a475a8a5681071bfc3d4866900c62b14424806701ae34a4365408180ce0d1c37f87a9249a19a4365848d07b2018c01280650bd20aec040843b0c061b1c1ee8089081244940aa40818b4649a46f38a5280cf1bfc3d4924d0cd21b2c2468063004a019450a8a19143a286c51485e900ce379c50740679422212450d8555091a49a42d1858080cb019450d8871145101960328ad115de113453e80d70b5a3e32032c80f100a21c48cb8ac3143616b42c040638cd21ea482e40478e922b92022c82b0bf24102021c043139208bc500808129262732021c04313ca020c043804513d9010e021822f140202044e6804706da0ddc4e889c9000627a410189ec808702044e6822f1402010c8fd85a313da020c043804713ca08cc3254047810227341178f0f1401010e0218081139a08bc500808501060cec1b989dd08722752021c043140901161198bb4808719cc4ee8a09045e28040228f77008501161178a010102273419d836d06b22742021c9fd045e280450489ed0102273437f804313c20b141154043810a019c0328063008e010c04380450ee21ea4210896c8ce728241178a01010249344e6465985a62d2a322cea70b5f128464c449590363a9c0de869688730f9c214435185b20d42215c70d03ee0c8440e835799963c221a8c3712609098e0388060845f27b411796a713c108ce302860f115108be11789dd06922752117c22f13a20d0c4ea422f845e27241a789d4845f020401989cc818b0b4cac540818102280433989e113da020450085b105a6018c032804500ce010c02380c5022a4042101c2d321162782040ca05018a02044f289ed0406000c4f442038106021c2f486050c91020610189fd00c6019402280670086011c06290110dc202048bc8a08810327b444788a90bd221c4040820313fa018c032804500ce010c0238f2b1ea63412040c06300ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47cc083862f169e096420187170aba4e42083c6392aba1a1202dc58506ce016c40f8ea7064207b4a8f405b82b216142dd8261028e041c164805b035618e4357902080b7041c2c285bb0b3a0b24083858502b209840a385fd0b7600cc1b380e70c724084292810909920ca402d806106fa05b493984852d1d016e1b3832902b20394019805b050e3edc140818708a207741d295c88593041c07c8584820f16140ac8261028e0b4c2dd80e500660d9c42584a10932127416482cd035a01842cd81072e3607b419442cd86ce1a0a164c3670c72165c0d581910246115422880c3182e22d20a3c5bb06ce0b343178b4f0c62100c1c481ad00c20b2422988b10a92104424c85971e1247740a38421022e02fc269927309151086784832903da02aa208c5bb0b3a043c24b4389969e100c31785bb00660d9c22a845111620b242a480610186048c194859709920df4939848508dd0df684681fc859b16ec01983670b320c34157859b093a5c6c005927319ea100c245854909a6043c22882c91daa22aa130c6d705a60394ac541598b0a16ec425855904c20564166926f06fa1662166c5850b760984218822702b21a9c2ac82cd01ca0d9c2c586b700160e241718f310b3a0df406782d11c4611421c4c36704c210c411385850b760564353842108de1adc00583890ab20394019841106fa111c1688451056a11d446e806088eb0b4c02d92c72c92282c2f08ea308ea20ec93546b78ab216ec312859888431614218822701ca00cc1b382f724e6108434246a781ce18a42cf468585a649aa0acc58505a616ec072803306ce212c0ac46838d0611ba218c2611096161416985bb01ca00cc1b3843106fa10440acc4a1093249ac237815924e511be05f971b024510c601985850ab2212c9378431088f16ec49384a1132e1674336971a8863151c425926f0b0a0b4c2dd80e500660d9c2188123088e132424c846f24d5111e16980e5006612249354431909649bc935805f00ba1da43c0848903861a72130c84b0b0a0b4c072803306ce10c49378261094212643428585094206b416980e500660d9c223822700c20ca40fc926a888f06ac2c2849d00160b4424c8f090942212c93781ad01ca00cc1b3854706460b4c22387f90ed249aa130d26f04c215642dd86a70a8e1344357c10f0b391a9e0d685590b760d9c113860100c21a9c19481ed0b3a043c961971b201a133a353c5590b76041c2ce46938b763cc42cf8107064509860d585590d5e098471d869284c30bd41e2836707fa27dc79d826104de09ac35383230196151c08b8da319a11abe17a83c50932127400583fd13ee3cec13580ca886316141be84310d27156407c443186ce03942c2843106fa16ec2ac84a109322c9c9df971b0b350df62c28e3b0c06009442588b5059a0d9c349837d078a0bd46c3437d909600942068559024a2cb464c89ef06f91a4e42588b5081a16141b384a109323c24349812516591a4e1e28d868863212c2ac82d30b7600cc1b38117020e43540ac8431092e1264342c0bf0d0749cc93544318ab243540ac85bb0b3e4ac424c8431017e49cc95541c3838602fc33281fc8407080cac541dd85a60774ac5458581ca161233dc84b119117e6458802506ce0f1417a8c13080217e447081ab028a250c33bc0bf064519ce5588605156517e61e28e6e8b5b5324566458590962c84427443985a610e451b8c9f159910e616980592b1628d43758aba87130ff479d82a308a10cd643687e0859b039453596a714e10396072834d14e229ac2d882d3006634cc67d86d70dc61bac5398a75005a29e2072c03301ca28ec1698a35148e0bd451888730be234cc6f581dd9e12207436b81dd1e5e4dca0bdc73d1ebd03960198a352abe00cc523833500660b3451e8225145e0e2458f86d70dca290c072817b147103960198a35269203920bdc03306ce108451b866d02f606f45e38a49065b25ac196895282f700cc51a836702f60ca2210c66d0942330436840e580660b4c0128a491d1628f451a82d30f0e19dc07291750ad50e260198ed114790cd61128367064602fc0568033059a089451a83670642274c6bd8335004a2e045248a4110ea28ec52389c713010cd651d8a3505a628e47f08d5e859b00cc112836706420c8c0f881f9017e0b34a8f411b890a1994379849b19ee132408d84cc859b19943c08a43146a0b4c5eb8b6b0dae28fc67b80bd02362402112c033148e0f145188873075228d41699349110d039651e86e526e610bc521402f99ea002a014c99d005226f401789850b6a0b4c3428850805f00bc4c4899d059a26c401580e4805f267401489bd005e19ca081c6c10da1039601489bd0b160e244d0402d8cc20774016402f80521a4c4de402d8f021ac4a8f402b8e0212842dd80e4805300a44cc82cd13621bf44d4802b004a12a445789a5131a26746718b5f130900ae11289a1135227143078841005e4bac4ce4029844a268416689b1005a00ac4c88849135200a44c288ff131a0b9419e8334805300a401581a3068e16b40814225859a26c48638421135a270441582cd136210e44dc88ad116608d44e28999131a21b42c289a5044a262406382bf1a4d089645689c51166266421089ad10560b344d88235131a16144d285590dee08946e48f7f06f1161672d89a888731f0c16689b10872) (ReplayFast.packedGroup 6 0x21040cf870900b607dc11392dd1e0a0142096c15504a22b846898a54822f21640f1807d115a2b740f98a39025a29541c380410e1215c442e8a6f022e11e4267864f0cc2198c56c80510cfd045e42c81e300fa2b544568add025a29541c38a1b03e628e41288ab10b6615c4537885d00820b4c38493c30ad6372c7ad880915b212343708116899f2fd434a84d3099e33dc3b544cf8d2a134c267875f225115c63848dc91586078c03e8ad5025a29541c38a1b156216cc42c825103e628e41ae88ad15ba0b0c0d18ae112ba41fc8cf864d2c8e0eec241816f14dd07ce0968a55070e1c240f1807d15aa216457088ad082e30f41b681f70b7233945588ac3111a131434c9435015a267a096c1e300fa2b5457084170ae2204462c8663156207cc31a870b00ca2564074812c8c6b21640f1807d082e15c462c866303ba0c04456870905f200147be87a9063224b471e4571a09a2b820f1c417111e4cbc4548add03c615c40978a5514de210c44d8893040a1dc4154457191522b7438188690ae228e456c863512d2225c52a4635882e223c9978ad503c618d2454c88f082e21643e188b89137210c9204897907e105c53781e31bf521a620b8859111e22e450d8ad515c20b4c55882510fb2295406c8ad9112e07c457087d914aa307c0aa82f5082e29bc0f189391586281c7538868912f105c6bb81e312cd22360fb870b06da3d846b245718ae229545708ab10fb22b522b8d49314361c2c447836d081e37242d18ad504a215c2434cc8315b5216686e8a1b14de21a442c8a9d11362b8444684b915aa225c50d92bf14dd12e60aa8b2b0972228a44bc859153a226c5708703112e316464e904d14a9226e7018ad510b22a7486e8a1b111a229c1ee8add158629bc9068a39041e3a4c52a488d8c06380c4468a6e912f21fc5378e03112d21fe33186f110fe396244bcad510b22a745708ad9112e228c45387af0f9a10240aa92bf136e286cbbb8a38912f180c446cac321ba2ac450d946723a921fe3468c6290b3216486e8e030e12286c56184a914aa2ac41288d9090b32164537486b89465b9a42ccad521ba380c5588859143521a656a8e0315622166561902923ad04b60968ac281e303c417e485785ea474a41dc07b00ee0282417c5631f9120561a58ec290270dcc4e547ff9436181450e47f98cc603a42b08d550d2d1f8e52e923d29b91f8603d87a51e211f4e3d5873a8f9f4bc405540e381c62b32166ca4f14960b3452947cd8142002cb0088a68f8f2f2452543cf8ee20f3a3cdce9114051e564858a7c8f1319c439c47878ee2432403ac05100e91dbe3328667017d1d8e6a88cce8eaf29f457d837b9d9e2c12121cb0b14ba0d0c53b412382460484121837a8e7f2c6457e943d160d1c9e9d2955880eb01d4585410d85a6043238bccf901961782374c7470e8a0e22373caed159e51b4302802515bd1ade8198a4516da29ea357c1f123251aae6478aaa8d4f20bc355429381ae0a4a351c1df0d270c1c1df806a8d0b2acc15d8a168d0737345794677868a205231dcfa904c1096612c8af2866f035c1a583368087010c3b7463980861d5a014c0290086225a0a9c04302a501ae014806a8c3f010c01487948c3b00a402191e0833b00a4021819c89f300a427c44b3808612ca106c043041903fe014804301fd02c601480b08b3b010c01487888787010c1e14597808600a4a4b43ef808600a41f7459180864dba2c2c0291849157602190d68a4b00a40218f14899300a40219046892f00a447a44838052405a23ac029118110c6014804316b11086014804311c51046021802911bd100e014804311b10fae02188c6809b010c02643d18086235a1cec04311850e2602188d286fb23147fe42cd8c3a283a164ca9f17a62a6a143c86d0c3e18641e7889520e2010c01486510bda21b4351847f11061d541f54281a64e294a130ca59154239b457d425994b628fc6ba8b04845f0f1469a4225966a2faa101c8a5074e062e0c58ef883db5a4c54941598e26132209bc73b0a563aa2062c7010cd218ea02dc3650855004607280c50022089c01980e50b0a05641e283d100b612242fe85bb0dae04dc2a3876903761e0426485130cca127427841dd845e341a09bc5850b7600cc07281590022089c1e2805b09120e7411286eb02131b8c580405b87520b4c02d958b05a650444948bf926e1016e16985bb0b16151c34284a10df210bc22384c91fd2206c23c93fb21ee1dc465680e70b3e180c44890051fb500462c28367026e004424c81ec80230d9c09b83290022016c2c285bb0b3a04240ee81ed9e120c820eec483099613fc6a241378022016c02f858505a603940198367109604dc0fe86450912051c24c866508ee1e042828202828f3c2433b413780220bdc6c04117902634f47f041078356039c091401180b605642c282d301ca00cc1b3881b103e3a9c190832303e2041c00881170d2500460de81bf00ba04dc0a3840501ce34d40088192828f0b4c2dd814724d500be4589049005d051e25086d5277a167a09bc1bd05a6212c0a3868509424ff445a8136828f16ec073859f022f128493541079d4e06f440d884b022e051c083819108aa114445a87e321ee1a120a3c25105a6212c3178b4f0c62096409b889b0aba40ac7f495b7299d045e2c8855b103616ec42581ab022e)) (q (ReplayFast.packedGroup 6 0x21c404c9029115a0b2414c86b316ce08aa14cc3df03a2035426e8081015e026481488ad053218143dc8aea87bf0db404080af10e2026481488ad05920a643028aeb07be0ea41d6832105ea05521efc74927390a660408ac5013240a445680d50cea07ca06ac099010240a445680d504020a6482b420183ee080214cc081015e0a642e2902900ca2fa425c433d8a6e144a14cc0d5013202048148065097222b4028833d03ee0a6219ec0d5013202048148065097222b402882010533415ca8a86530e39080637f8c011ec2131467040d5813202048148065115a02bc43882c90d660354115408181320b2401288b900fa21b412e81550fba3bac100871100060ddc1158d0f010208143b88c85282e031a100c25d02aa1f740128eeb059201f404c88b9070a08041bb83de840350fc11540eb9bce08aa04cc603053203ac25c8c93205219e416482990c0603ac25c8c9300fa40a404c87dd1dd617dc1c28ecb04560cf410080028bef0a6430180eb0972324c77587dd059201f404c834504020f7e4db94a4840332141028da681d7180c14c8201205214740aa87dd059203ac1c28f6b136e1372100c7dd05320b24012807d07ce0804115962f06ef0b4c11a420181d60c04169802504ba01f40aa81771082414c562910314a503ae16480eb004a01f41bb815507c20a6438c80991dd6000c6f4866117ee391473187710b1a12d4100437784ba03ae14c8603205203ac28e815481d71f7404c82c907060f7c431833b06ee03ac26391251431137657384c715910e1651d84c7146d0a6614c8385059205541698d6085330e1412e86032052229c45184090f9a1ebc25c84dd05322baa26ec4c7126112e657484c715950e1604c86030e7a12e457587410e922ba4572866310c6218434b8695070a198c26e8025000618dc2578f1a89bb180c2fb44b98592038c3a084c7097213722fbd029114635543d7921489bb055416993c7183d131e307860500fa009405744b98c062b2c1c2c25d2052229c45184090f5e1f3204cc3852052180c26e86fd01310e1625c8603004a02bc43886050bd20e143818c9313f6076a1c2c2c909720e140aa8025015e17a430280e312f61d043a48acb20ae21fc3858fd2870b009405786050c060e1456488a7114610243b88a6d0f9a1e943d780e315961d0432b86d7240e3d7c51b870b13f512e625c870f098d147645388a308121e943e644c7898e137612e9028898f2b1437e8ae7108a1b5c30188a7114610243e687af0e2a566a25cc2c90c06055425c902901321bdc3788bb32d922b9225cc15505a60b245628025015e2a3c33944a3914e228c3d28da8820b1014082447d954e0d2453c435989463c2a14fcc4915cd0836389854709a5082611197050f3a1cd20f9cad1158e2b3414f825718e5074e24f854509a1045e37c879f06b24fa2057cae104122b7407f811715ae20ac3a481d304a202bc52a818b0d7d02be1288ab104122b7408b8ad7015e077474240af88fa03fc0e9820915ba02bc51c811715ae3da43d4915f15b1074e1048add15aa02bc51c8117153a0b0c10681dd03e6286c0e989b322a229541d483dd05ea0e841cf89d322c60c9a0f9c20915ba02bc51c811715ae1d240f98771173d07ce128820d03ba203454e847d04122b7408b8ad70e9220ac0f98ad5015e28e48d1867d14aa074417a836f24ee0c94190805d015a12e2106c209041912e628e8bb7050719c4141449384d23a8223ec20918b2083656e811715ae1d244d58ad483170da44578c13244213740c58f68841302bc51c820914aa083454e811715ae077c5708fad14dd08361048a5501fe22b47058a1b041a2b0c23e8adb0bee1e64b6d88a488fb082452a80af1472045c56b8ae103e6131a106c0ff115a0b7a104c0ff04121c3c2544209953a1c3c57080ff115a2b5464e8861143629bc2d192bf02aa12e43a686031586475455841f3815e28e408b8ad718561b7456e8ad915c20b4c0f9823514a907ce08b80af18562b7407f8a3915ae22b436e8ad91a42286c863843704a22ac46858ad481ff2b5407f8ab083af0dbc38f41799056597a0a5c77d086103fe03e811715ae20c457082510c6a03fc561902915c2094403e8a6f0296295473691d7153a382c50d414b81fe40a403e8ae102f229bc4858cff153903fe03e8ae104a229bc08b8ad7106202bc51c895d03ae2a747368a550296036456c86510dba314c104847f01fd052e570817904a2045c0a58ad683af2b840bc8251022e2b5c9d4814b9d0a2b72096cd15121902be1288ab1015e524c50d40af95c204b452a81f306da045c56b8715187a16e456a8ac3086e124c4a38569153a2b7433f8ad91b8a183430888450db219443a480f31062257495d8be308fe35ac23e80af016a0834537858103ae052c2ae467f8926045c56b883100ca193e62c81da892704b452a811715ae20c403e849315b22d8431ad20115b9124e0968a55187a16e403e902915aa045c56b849315ba09246e28a9c83e7168c61e412d825a16cc56a412d95c202dc08b8ad7106236442b78ac3101e3c3c1b98de507722a7208bc117153a2ac4128812d03e60dcc77e8a5517823c3c50d8d91158515c61fb916683e7216408b8a9d116622bc08941e388da21aa096c117153a04b41b48f2b10b2045c54e8ae1115e01f44598ac32052) (q (ReplayFast.packedGroup 6 0x2c1462c826683d306bc70188af115a291c53e81c1160a082c55f802504a2073c6e4833b0b72211c5778a290e9601041bc85b313763d6c246849d1a5606bc17a81c1160a380c4568b130dc229f442381cf03ca3a9c64195ba83cb0bd433381f12a1e0f7ca5f88aa835f00940d788ad1a423ae43b341af804a29f40f48a29035e16e422681e515a106be0f48a29039e08b460081ae845b07040e781e9160a29f44238afb16261b640128a4700821d9c10589091eb507a60e081cf0b7e524c4308867115e0dbc0f441e583ca2afa0e0c29911fe08b445681cf29260aacaa082d303810aae01286690f521b34365849f09363aa4127c2ab049d0a6611688ad04e61184012876684e728a40d7c1af14c508d61c68f7c845b00948638abf089a2b448609494845729f40f2d1d715dd073e37e87150e1e2c145238b1314fa073ca578b0c839f00940e787670dfa2c143878b1315de1b5c3848afb0e2a291c53e81e5155608b43bd877901e60d14161820b1a46104446580191b31073e1158715148e1c3c0f28a7d0dfa2c143848afb0ca21b5c2dc823503d2073c5c181b0839f29f455583450416211c4dd41b1804a2e2c17a81b104e60054338827120322f64754873520d2136c49594e9039d09ce753846f0cde38da0f4ca4714fa2aac1a28b13160a082c0f48afa846b1c545238a7d03ca2aac1a2870f16260b0c37e8b050416211c3848afb0dae28a43a589bb046a560447b42359c862432116c651240d08ae38a81e50dfa1c2457d86d710b608ac5238a7d160a1944aed92070ee23222115c715148e29f40f28aab068a1c3c37e8b0504161c2457d8b13004a1d9c1b781e9ab023a5a0f2ca7d15de0094057831d089a2b440f28e7506ea3cfa0f2ca7d0b7e524455f41c1804a2afc128866117823df478f89c30cc200948408ce10ac607020d7caef004a02bc128830f157d069e00a84a52861067e59b8438833b20ec45540eb8cca156c71b40e38a1a14042ed40c98cca119c34a408185ee367a014c081205209740aa8049005201f407184b9213e1f72040c02901c60b4c02484b9004a06ba014c2d3009200a4040888f2052000c12e823502aa08ac1d88c35013322cc7ce8fba810300a4459860300fa009428e8f7b02aa02040458d130455020603e802500923dec169864e8093180c01486c5205201f4001825d0cd2055402488b301b21bdc3cb8c85045617344f1831f0595012630180290d8a40a412e8155000619a403e884b0092020406486f10d2e044c1ec87dd13be1e1c73b40818052180c362807d205209740aa80490456038cb37947e8093038c30180290d8a40a4169807d10da012478483d328fe1d247ab80808093000c334825d0092302468880c10de24aa434a408d8cd215fc27487d30d220232040c0290c0602040128029018e067a040c003004a036412e83690cd2012478483210f0a07a40cf404989f63442014c099010240a445680e301aa0e1405782c90c060a6426281e50c0a186c4b0822d09ba211407580290ee222ac1ee87bb045601241d683bb077a05541ce87dd26b213cc19b83fb0ffd012604c8081205222b407182c901aa0e1405782990c0603ac3b888ab07ba1eec11584c5045a079430b861b09ba1dec20888f30c0a258402481a70096067413941a78586069a024c2c30092069e211842706ba069a075c0811ef603aa116c6630de21ea494090651c7a3d2498d873327360872075c081053213143319029013222b407180d5070a180c075822d0dae1b8426e87a9250238f47aa821c845b03ac0f284c501020b2406a8385045a0d74139c3870ffd08b6075808103ca0a642629029059203541c28099115a038c1618603045a108c1d483ad02aa1f7417a933b17fa13743d486c708124e2a116c0af0c0a258430b861b20520e1430183dd0d8e137411687dc81d7020405782c910e203aa116d20707c6161421041e585920204057887104e603ac2ca8099010240a445680e301aa0a6421487a911121c6481d8771015e2b14303860b098a19d4164838505860c042e283bb08321f741058f4107c608b40f288e50861171616189b3070e28622cac299010240a42148099115a038c06a87a911121c6481d8771070a0b2433b87dc8853020414c84c50cc640a404c88ad01c603541c282c90c0622ac1ee87bb045616541d483ad085205543ee82f5267610241a28bfd001613743788e3d1e262f64a1345958132020481488ad01c60b2406a83850c0622ac1ee82c308460d143ee44298132020481488ad01c60b2406a8385015e0a6430188ab07ba1eec1158ac50c0e182c38c82c3111e0ea41d681550fba0bd41a285c5085219040d18a1906de0c8c55780ad0b2917163fd88031f1e3b0c30f44c5810240a404c88ad01c602bc438905710561d2444180811ef50a6604c8081205222b414c80e381c62baa14cc0811ef60b4c70b84b881ab0204057887101aa137414c90570e160b4c26286050aaa21142e2822b06da07dc20783df0b4612e432b881905c60c940568f7b1109171616483b901aa13742628845010202bc2aa829920ae0b4c38588710fba0b946ee881903a2195c1ef84b8898b0354040829920ae1c2c0578871059209cc262866301d2469407544c5810202bc5628099205222b456682d31e6a12e21efc66301d21a5a14cc081015e) (ReplayFast.packedGroup 6 0x2bc30480c70e2a04047c583731b91040603e85b91a5a0404115c54f0be208aa0e6c0c706020024088807d105a020c217824916a903d60aa81112206031e004807d0222524c07a800304ba031c334815502fe00a40e6824901b20b320e6c5f1105a27bc53c920114e503d6a4980090e2a044403e8681015e182407a824906e63724775889507ba0a6414981cd0557095c52c429980fa18240aa89ef14f2095c539429396de0f1417a9163086503d605794930e2a044403e85f1050e35bc07a88b8850f18245078dc5149d03d6088807d015e524c004871501b23004a8b85a30b7203d450a8a6905262a6a07ad517120e253c416894914e60a1c5364009822201f42f894e501ea09241338299001202bc304894f1b8a2842004c009000604bc16642998492044450a8a69149e16cc06c80031ca610dc0148b931535099e088807d0be2081c00480af0a9e08ae3ec806e840f1a0408885f1005206da07ad4e50d0201f408885f101ea22e47018c5f00520b340dbcde71c6903d6a728715022201f4340841703820dcc2d185b900523bac0db80f502c23bf459640f580063bac03e86810eda03d43318b9c836f105c33081af039a03d40b041af885638bc244822682c3283c08bca5323ee292a07ac5f1105a045c50880f514d9045e2f88117016e02e450c8e8d1e9a0a843be84970c8d045e2f8882d022e35ac50c41178be20ae2088c82d022e2bac0d78709036e295c0b0811329ca28745d78a7105ca0d045b88a9f038204444a685a30ace41ca0b0c1b714ae06bc8cb802502c2204c1034161804a02bc2a781b7035e465c4168161058a083e012883282c306bc38481cf02c22ba2103d04d153d058608b8aeb0e8206bc0128f7b036e295c0b08bc10be905860128f7b036e295c0d781610be906de0d78117070e29c41078041036e372c1038ac4836f083c51d8117035e1c240db84a9153e0e1c50e8aeb15ce3a64370822b07be074447b422b94e22b9c4238aeb14761b84acd420f835e29c41c3840f0b72081c67541b7835e0e1c384811715d600f410781f706da10ac45c82271e0e04420d7cae5035e000c0db4207943a00a48fb41af95ca06bc0dbcf7b036d073e03282aa836f045c5758749232e39f20d7c117004a020c012807d04ba00a46dd41178e1e045c6e485b91d2201f49d48a9f232e29c442183e7035e295c06c926706da2b9c51d8e99036e073c57290f51125073e42186750dba24243ef41b794e206dc17681550e1e045c6e481af14ae0db451d85b91d220364573896900fa073c57292e1121a328c71b83cd0ee23ffc75341cf94e206dc17681550e1e045c2dc8e91035e295c06c8dc906da01f49d48a9f07ce210c0e780051a8d073e7b28696836f1c3c08b85b91d2206bc52b80d91b920db451d8ae712d2287403e93a9153e29c41f38814835f1c3c08b85b91d2201f49d48a9f14e20f9c8cb830116e2226c5d794931d320e3461f4117822e2bc40148d211ba9045e08b80031ef606bc705871f153e0dbc7368a56835f2b142b38029143a519cbdb4117958a1c3c0db80af022e168ca3488ff1c16295c54f8e91246201f208bc1b71ef6073c0d78af1115a31448608207096a045c2b4979c840f22b43cf90c124ca3fdc452866d07ba0ac43c18c5f043906be0e78a9f036e223c06c81af14ad073e0db80af0e1e382c5f88baf0b0d06de2b38029158a009412e807d02aa21047ba8e0b28ce382cbdc41b5916642f20d7d1972099044600180af0bda04445788161915e1c2470184a92f39044657387c3111e426441f8113022200a496e41118aee33ac1d540ff929e01f206bc1610369005e00b8aef01ae06bc30188812276529a00bc299035e005c06b8abf1c1622cc51490c715a2529c11540d7835e005c387868116362bbc06b8ad101fe298c5f88623186503fe55f8003035e2bbc440825101fe153c00b8b1b2062382c5558cc714f9035e00181af157e03fc2a780d715f62c14328957b0d020b4c40c81110b72005c5318e71036d04461728a7c802f06bc00b8aef0106000c20a408388d62d7200bc01704ba05540d78b1b294e310a00bc1af16362b444208b130d022afc07f8083039e1c547398017160a044424682671121073e0d78b1b15a221045898681157e035c01e8a63059628a405b8207035e2afc1658a2915a2585c2d48b1b010621042be848d0dfa099c56881af1636020c42081ce85970bdc16581af1626035c58d8afb1b160be67798b0485ef06bc07f8b1b15a21a0455f8aef1ce629f4619832f12d50b2e0d78b1b01060a6655581af16361a043ca427382760e82133c77119360142118c2510ad508b66278411123507a60268920836f06bc79140d7835e035c70185b9038206dc45c40098e1215640048661087d06de06b8709035e16e40e08a7d0f360e1ca4981af1636210c57780d70b72070455582d30d0205dc54a825d1102242a06bc0d72c2e06bca538f1f03d2382c0db41e9835e2bbc53e868116361aac56840d7835e29f4568811329ca035a0e7c6811121035e51480d721c5070613c83ab022506be01280af15de06bc53e81e9089a2b442aa81c129ca269c51441c1804a07040d781e9039e1d9c1c3822d09560be20f4c5b903d2354c729827283d306bc0e081cf004a07a41c3822d04620be2116c025015e2afc2a782d30382)))) (q (q (ReplayFast.packedGroup 6 0x3af48248b4f088501960228009004a02bc0888a5904ae3afc52f40458076002401280af022200a474d804501e6019403387c303e60aac43885f11bce095c4b280b080cf011404b8d21001101960328a53008a002401280af10e204442f88bc1226d0196032804500763a6c014800900ce348404b406781e6002401280af0222019c0588bc112a102c62d2854f0be220b42b785f1017241141df822880cf21c48264065808a00ec0048bc1149e348404b9493009f296c516820f0dc20b0c3f140458052011408b8045001200940578ce30221011601d8e9b0012009405788710a9e20b45088a21141e0b940228db7143d01160228a0f0052002401280af10e204442f88813036d01165078a19007628845088e9b0012009405788710a9e20b49218a1f008a195c1078a22808b0094057854f14223704507403b8dfa0114027803b001200940578871022217c441681db004a1ea4334813101621b32022c03b0012011401280af022221c4a33854f0be220b42b5847916f621ba027c045007600a40048025015e21c408885f1009e204c0328e351bce0582032c12f0401013e004806500cd00ee05981110012019401d8025009e02ba01dc03b0167011400480410dfa431c2dc84a1115a3d6a022c00911fe1bf42df8e91016601140158234808b00240599493008902ce4578b5e808b044400486fd039e009405788710be220b4022811100121bf40e788ff0166009405788710be220b409887b30f6a002c0a1880109361edcb6141438012044447f8025015e21c42f8882d0ac651d4b614131804a0674366821d0f8237f2027c871009d02ce0048025015e21c408885f1105a430444e86fd199a524c0e780b12616076a058c1c7284d02a643889aa814707bc6e28aa681332a9c12b8aa0810721c47af88871bce4964a8d406b8012019e01280af10e20444027c5f1105a076a022c66103b50026088807d00ce000ca8b80af0c12013c7768155009e0264088800900ce020c03e8003015e18243408229008a1f0ca8b807d112a258cac2806b03ae1c92022c067000602bc088807d04520ea434080990be220b40ed804f008a1824a8b8207059a2254a2082f507ba13b41d0826922c63a82027c09900ce000c022863302220024041870f00fa02bc30495170d0217c44168bf11166382c0bb946702aa224444a877107ba41dc16b82d11d1608a439e83a90fde028c2a385450892013c00540a39d16076c39e8f330fde151c2a28061001604c40c983a101da028a04cc0450222002403380830e1e01f400180af2a2e1a0441680a903822fc44598099036a05542d186090be220b444888950ee20f7483b82d705a210f47ac817b1b2a1fba054c0450222002403380830e1e01f400180af0c12545c34080b104ce0b3405480b3112222544c582f50ee20f7434780050cc6164c77b901304de0b6a054c07d000602bc3049517192202cc44a898b28820bd41ee868f1aee320c242831701520e82058c0830e1e01f400180af0c121a041c38142808b0444004806701061c3c03e8003015e182434085b9008a0704058896902871f6c4c540f59496379c53440b18b7201140e08f2b00120de4088806700fa000c05786092a2e1a047ec860905ea262ca208ee8808b16e4088800900ce020c00180af0a9e01f42f880f5008a29cc50f80b11a162962058ce71129e2a82022c1110012019c2dc808300fa000c057804514ea09e44a78aa2808b0444004806701ea16e4041807d000602bc2a795170d0217c44168651028639c40bf894f12a2285451985b318a601142b780b1016a0f420bfc1110012019c07a80830b7239c403e8003015e18242f88a111b8a29a20a1c1110012019c041807d000602bc9d485f104560a1a07ac0830e1e1f0c03e8003015e545c3408e0b12d2096431d8609112a1c94114806b87720efc5348a3305ca0cfc0ef806a818f182496e408380fa000c05786092a2e044c01e8d390106025c2bc882d0d05020e2a785f11a163b02033c0c700ce4ea4041406781ea1bf4004807d0d0200a47758067049200f4334885504ba040424f849b112251043b886cd1d5209bc10e41018cd2171a033ceeb01ea1bf4004811100fa1a042f8882d01b205dc0aa825d00ce123424f849b02021cf40188ca9190a1e5c10e8669038a3aa2080d2e7028503d606386fd001201f434081130cc2070406c93a900523bac44887710d961b342578424818f1bf4004811100fa1a042f880c70226198406c80f500523bac1408c470b4a097405788911e9e150207ac6610dfa380c25090a3127e1b443eb86c0818f1bf4004811100fa20b4063838d0942020c0bf8917015e00c406640c78dfa0024088807d0d0217c44168029018e50cc01e825d04c21acc12b80ae818f3bac03e86810be220b406c8281188e169412e80af0a821234033c91703b500260638101039a06540808eeb022201f407a825d015e1824063830100121c5434083730526092433480c510c6219c1ff889128821dc4365849b09760bf409d80670741092608885f1078d06560808eeb022201f407a825d015e182406380090e2a17c441682490526196c6c88d3f0b7e0652149c1011dd6044403e80f504ba02bc30487150d0217c469682d91166168c65990768493040406381cda926081a080c1cd2a2e044403e80f504ba) (ReplayFast.packedGroup 6 0x11443f48454809f002454c404587ce226a020c66d0cd602fc0f0401380265c6a01dc8e905c228b2013c21f044241a41599018801320b408885f10012009405788710076009c027804500ca025c51285b9187a58841368041025a076a020c0970b7229e45808c3d1486082c02088470e1201a47ad80511612123435d40699ca603a43318eff04e211ec39a82b30441019603286030222011402780270076002401280af0b7230f4798962100d22a8c5348a3304ae211c370820b15420e1c38480411eb601ac24680510d7101a60048111004a02bc43885f1105a01a4443406b8cc60f7c25e882080d304440048025015e095c004803b004e013c02280650c060eb40aa85b91e620ea499d8083022201a44b2806a80d3180c2dc8f312676020c5798c3d147a1b84b10950b0b6618fc50f80690fa1020e2dc8c3d070e03ac38480411eb6127400581e525fa1aa2035c02700ca180c02285b91e620ea400483ad02aa4cec0278025015e153c08885f1105a01ac2b7856b015a11e4193832306de499c50f8709010207e426785230d5258747ac406b808a16e40138c3d00125884079845b008204440d183bb077a009405780650c16153c2f8882d0ad611e43268537090642fc0b7870914e5019608885f100d6371403580f3008a16e40138c3d0082044400480650316013c01d8025015e2a8c12b8aa101d61c247ad849d1d0e08dc17a83a122c611c42b08db080df458c6f0406b80d601140138111001200940578257143e019417a870901521cf43a08a2319062354753406b8222002401280af04ae01aa034c36f0b7a062c3b881b100d101ae0358027008a0dbc6e985bd00ca0bd40048025015e354c11483a91b560c844e9839f0faa227c703818710f901ae1c3802680cb044402780270076002401280af10e217c4416815500ca168c2d9962100de168c5088a21142a30f4450406582aa04440048025015e21c403289ab004e0dbc0048045231e16f401d874921ca354c7df4065808a009c00480650b725882032c1110012009405785f10c8614e4088853b02aa0114013803b00120094057882d151e07547a58d3b14d225441ce8e5305da0fbc22d8ec314650116041806b022200a40228064810701ac4168111001200940578871004e013c02285f100df0dbc872943280d7002401396210b7e009c00484a902220094057804f005201ac384809910e225cc3ba406b804a02bc2a78acd14f2025c51285a517250116013800903160bd4014803b004a02bc2a781110be220b4022806b070e1c24a33856f0ad602b423c806f1d3617c4041406f8082499c9a3404580de013c013800905ea0094057854f022217c4416882f01460114a3380b10ade15ac056847906463a84193926700be09a41478737255a4c6c42f862c814700240128027105e01bc0c582f5007617f40578111070e1c24074866319063d2405885930e6601840648d97013e01c403c895e80df009c00482f500760094057811100de20bc3d887af00161024051870901d2198c64180b10d2a37b4234813a8147002403787b10f5e002c2048025004e20bc0c582f5015e044402280b11f360e7c0518492816321c42f8882d1a29028e06b9163032603b49bc404580120094013882f05ea013c05781110b7e025c1b78d5319da02b402285a50133095c563404580120094057854f008a0442037c027001200940578871022217c4416806f070e076a037c04f004e00240c582f500520094057854f022217c441694670ade02b4037836d064a07dc323809903465c5c9728a1e80df002401280af0a9e519c41681110be2009c0c5856b08f21dc401d8e9b005201040378083a8ce190c21d85371af241c2037d467009e00a40048025015e04442f8882d0dae1c2401888650146066c29c923f09f210ea027c0270076002445685691a421c3c75c8041095201bc17a851d1d7a013c7cd819124ea0f2c45282030a8e0e4c3cc82750a1e00547f584cc80df009c00488ad1d7200a438784a91a420444032c15523922192027c8ad1d7a147438787a71df215149f440458be220b42b74027801201140328027009e22b482c874d0b7a0b7c960404f8076009c03280450012297c03785bd231e236c0278a4e80df0444013803b00ca011400485f1105a380c79588af06f24b6c1568f2b0e1216e401280e90cc60f7c34a81eb049612247538f5b26361fe2013c065008a002405880b9016601940228009004e416438185bd00de020a013c0b90166019401d8009004a02bc438854f022217c44168709004e03d4037c2e50076002401280af10e2153c08885f1105a2064671806f1f5a195c0e883df1445009e01280af10e2025ca72820f00a2045c53495f5004d045e6f39054817300ec0048025015e21c408885f1017102ce01d8009004a02bc43881110be202cc05cd40d008a00ec0048025015e153c8c7901e816701940228009108e020c058c8af1c05020e0048025015e21c408885f101e901960888009004a02bc03280b1016622bc05c85f1105a020c55040b381660dfc02240b38166011403280b10012009405788710a9e20b405c8a731fa228f476d8af5063a4a3455089b702aa32243d882dc8173002401280af0a9e04442f88257012e3942059c0b10076002401280af02222bcc12b8b008163011475f800880cf)) (q (ReplayFast.packedGroup 6 0x5c0048ab2800b005c0048089146a005c004803d156e0364074833f000a005c004804f05ca00f40318e9b0416382c1324089819a018c04482c903c1036600280170012013c67f8a50809f005c00480cd153100160668005009e005a002c017000a3164031803d005203640e640ff837e1f2a06cc063007a001445784011ba103360988005019a005c55c825d04a22fa2066c13101b2212c06681b715760094559800515720b4c0578c59206a005a06cc84b019a06dc0318025015e03a400b8009156a2abc5599059057616fc50b40cd802e105c01e8063000a3164014898a811304c4195406384ba02bc169803d000a3164074801700122ae455b8ab3108e40d455d874d00fa27e4718403d8262005c01e80051572097405782d318b2018c55981c70dee1e7c7b588ad16563a9422593e91eee1fdc297823f0da5018e07f803d807a018c00b825d04a201f46b680e91086001455c8c5917d22ad465990a280c710044578c5a8093431c37e88b3088900f612e80e9086e2abc01e8e0b207a59fa01ec0e9065600f45288aaf04ba28d40028ab9015e2aec8b98ab517821a1201ec18b01b200f2002c25d015e03a400b800910e2012420b832b146a02244238005156a018c528838f05ca0cfc8af8abb184e1a4c03e400581121a7c00b800900920cac3318005020201f406687710eee1cd40cd8abb04d2022c0fd8d768203022434f801700120124195818b041d033600b8009011203a4423825d015e21c46b688908113005c0048049065609740748ab7019a01f44218d6d01121bc408085890de219a471e8f49049e4c6c39d408984ba005c0048049156e033403e8d6d01d2210c05788712882005c0048ab700920224066c7a91ed1022600b8009156e2ad4024832b011201dc10e80cd155e097433480af00fa1bf41e786cc819b19a4024801700122acc12e80af05a60c74753807d0afe4fe43cb80cd0e922aea044c66904ba1bf404480698cd209bc6548cb90d21018e00b800900920cac12e82f5078a3c9421989d30faa0e7c117916302b605140c480be8093005c00481e5009201a40318ab680d307bc00b800903ca01243a68abb15660974057869f00d2419a0f7c01700122a6412e80af10e209440f74049802e002454c825d015e21c4128804903df379c5284049802e097412880af10e20b4c68a80170012097421b8ab3009203a455789a7142e0dbc41782f5064602fc3378e3708e6079400b80091566097405782d31ebe1cf439987991576095c8728ab483cb005c00480ff95322acc12e80af01fe03a20f0ca99153e524c71a41d7849e509c1d141c5903a07120eac9f32469073e0b583da839b41bc03e40378ce200da0e3d03515750716337872900e20e920e0c155152506de03e8b18836b20944288b230b6e00ac51541b1a986392a0d7c39d1af906763ac8c86833719c469241958b6e0d84427419387c2162c31e913e830f19b4199418388021b1a0bfc66904de32a42bf8691125605142828fb482eb0abcb8d40fb8ce219bc398852b0a521e443ea40af815e2b82017c8b1005e03ec5a7402f91624944017416f85a6538a0b0cea704e230420a1c78124e9001e1dc889b05ca001a09dd3bb0a5904be15a81910a66002a043c26f04d2021c00584db2632098a096c3fd1a39045e038811682470d940d740af815e2b7c0918823156221440578adf0b622b52091c0af15be048c51c834d14dd048e0918a6f015e2b7c1a4834f153a00cc50d412394aa02bc56f834314dd04860fb80a309e9047e5919558823b2c8c429411b81b6157204fc36b0e1a3992049cad7004a2bf203fc2fd271a23ec13183a4806f0becb83400d8de61984012868d025a024c3cf807f031a1014204809d001a2cec0fb91a51eaa12147848821013e0c9c148851b07ad003633086f30d1a024c03f818d013a102420283dd001a0d4c447851f004a046c0748c211092047424684bf006d047642494670b02213208dc025111e147c09d409da00e128475385a0801b1bcc330809300fe10242028183031a1ecc3cf83dd29ca00aca2c8b310236003408f803f0812198408e80f505fe2082006d4e50f3e1bcc330807f080a00fc0158b210f660ad4a5e83e9013a1b2412a800d0d2d046e01f802b004a1bcc2b1811f013e02f408d8548823f00aca728b3128b200fc96c82d30de6047c09085a3013a33842578037040a2144a2c833114f502761698239006e12344288acf157a1b9c8384093825a19843798025111e315ca0b86cb20724e2c28f8217093606340c18405081254cc04e881f013e024c09794e5007e048a049c2d30de6198459d84f5060a11e42bd82310125027637986610d96126c0ba94170de619843659039271606340c1840518ae04b42049533025e00fca72849b042e1bcc3308821013a048e08f8123047212bc670413b9ee21f1c65793a2825f1014204888f0a3e009409741318012005a097c35328ce40dc1288df31bce1f1a096c6f30cc21ea406294170d96102410b8b7e822f0e8c088c5ff04e902a61b280a881eb07ac37a92e881db123471c40e994d6002453e40d794ea2dac3b1852714f102e658b8a7d18ea28a2059c883110e399c13e84fd0c7102c6635800a815307dc1ab935e81471dbca1a40998f622d3a041c5b72ab101ae32a8b9080cb209c2da828a80a3) (q (ReplayFast.packedGroup 6 0x2f5c56040498006009409282fd011601240e583a1074a37841348cf9175603440058c1d1642030403140d199f206440c685e329ce02aa060c025024a0bf40248de119f22eac5c4886d036e00745608afd0b6204cc58f40498006022c0128125009221b406880c124ea0f3427082830e2e49742848ba7116e1034334857281830094092808b009221b40db8a6501b2066c060833515fa04cc7e540d9804a0494045804910da034426080d901de1a2c5c88cf9004a21b45328aad05fa201419a80e900c2059c05580cf031e002c13783a707ba115a074c02510da29940db826905221cd433180e881df012443680d901dd034601280d081b30094024886d036e036406895c481b30094024886d036e04941e280cd955a0d2453f404980062c5c0248aab091e000c58b808d957e03345a3404981160094092938d09c22f6406680488117000c012812505fa20443fe877101161384273872d0e5e0e9c1d2812d16f204bc1d49275166203642ee816b039e515404680ab015a03bc436830914c503be01281b7003a2994074cafd026632da046c00301b200940929547040a03a4436801d011a1cfa074c003040a2cc44088b1b1556325453e40d980062cc40128559046621b419a81b715822b4c1fa8aac81170094092808b0bc6177c67c82710f1249746f0408b8006009409282fd0ee22014301853312b633e438b85e5025e0e9c1d0826f1c76311459181f50156022c43680d115823c045568b47017e0d84515403b89d2157c2f0803b019b000c58b8aef0b622afa053c025024a04e42e880a7019619bc06a80cd1ffa3d42066c003004a049405380cb01aa19bc2e8813f16361ff458b88c5214a033400782b52d1a1444ae794df1e8503360018025024a029c06580d5162e04fc46290a515f619bc2e88139101a1ff429889bf08f214340308dcf2c6d029e2e88025024a04fc09c8b1b05f609c43388bd90f122314288925d01822c4c03095b915f60a3caa3820500da173c17c4063807600940928063019617445ec4063804a049401d82fd014e01740b5816913ee56e46f0812b00c60af400540a7804a049405382710ce21efa053c00300922aac3fe8557162d00ee01281250cde13a401d8139027e0df40018025024a00ec06a8b388077000c0668ad10abe13a43378025024a203c58b858b1812180c01d8191157e029c1d088f117e611da01dcc09002a00ec05040cd89d219bc00a8025024a03340248c090c5238ec137968d0e7649740ea83a2819b13a43378025024a04e409f80d506fa033206ac13f0272157c274866f004236bcb46806109ae002a066c0031671025e0018025024a032c09c8b1703ce3e6406090a5163e01f655f8003004a2c6c58b85b11719012601281250092018c67c868b0bc204b427084e905fa59b2031c003157e00940928b1700c601f409683ff183a29f40778ad100b20d0c0088a6280fb000c012812505fa33e458b8b6f074e59b4531826f0a06178c71d809715a1018e01281250cde13a4604803b031e04b4066800e809301f402480ad0bca203c3fe856f157d012667c8025024a018c03e8abf004a049433784e9181200ec0968049019a38ec0538ad0819b09bcb4685111f690126012812500fa00ec0968c0900920e9c1378e3a814f000c58b82f514c6025e0538a7c8093000c03e8cf915a20094092880f162e162c0558c09007604b41d088f1009100ee604866f004a00ec14b80c12269022e0018abf162e2b4405689fe80fb000c67c8025024a1ff458b85e109c213a417e8bab271a49d455590ff14c5018e17e80aa809333e430185c90afa12344df80f1015500ee001932f024a2c6ca608b1700f656fc00b803b26e200f65918b1e8077000c58d94c1265e174c58b812500f6005c67c84e70bc62c8c29795bf15f6000c58b891700533544582401799f238ec60e87f50cde032a004c00303ba0f94a7e800910a2005cad18a4e802f0d546408a148013000c5768aa9144e29848a28b16800b2bc40db958b1c021b6c0da8b06800703a401e8049115e018c37e808b000a58848de80170b4600240148002800b012403e80630e2a00f4457800521ce00ea045c03d009216e473a804900fa018c01e88af0b72313438a833b000b0014045801680c700f44578d31182a018a045c00902b9018e447851f00c501f601e8049115e223c5e08e030a3e03a4031c01728ce0024014806280930b4c01e800502aa01f402480e91086025c089808b02ed025e0028155007a0dcc7958017005227ba024c04901d2005c0048aaf00fa00140aa8f451565000e001828480c72e54557404980fa0b4c01e800502aa16e402494f500c634b4738817680c700f4024801700120ce201ec0cd002e00240028063007a3eac04b807c807b01f401e8097908603a201ec07d002e0024002815510e6018c01e8a5115320f841d7888b227e02bc06a855914d616f46074089804a02ba031c063002e0224004895680c7018c01280af06de00f438f90e5012e005c0049066819b0b4c0028155004a0332031c00502aa01f443c8063007a000c05786091fc9022600b8009000a05547b688d080c723fc044806308c1022600b8009155e00140aa82d30112033600b825100125ec2020c81d00810226012807d108200f426380051dda0552031c377002d013eb938fec807b) (ReplayFast.packedGroup 6 0x1b6ca5d40b385da392204bc003274a29ec2ea8aa8810f035404380970166032459180df07160e54597884e81bf3c5c3cc87590cc61ccc01292150a564f42043c0970f321d640cd86630e66021c012840111621c8460982eb28a21b0a06cc16d0275035633187990eb21ccc04b80250e0a1a5c35a81ba8193198c3cc87590e66025c06a80c881832e2c0cd826f00163a9c5a780c081931d643cc8663005e1ccc04b8025019222aca9a80d90812066c1cc838b001606cc75384e50a52136c2d085fd02764cf40b640d98f32032445595350eb2198c04b89df222903263ac87990cc61ccc012862f242a3c5a059c0030cc61e643ac8733004a02cc2c18b17204a032406c87050fe503660018663162e003c0178097054609fc16d819d2915032601284ff0a421fac06c40b38cc61e643ac8733004a02cc27f852109d61c1406440b38006037c7b889750cea009438c87c3001e2c5c8128705170a0b4c0598abc81bf000c4ba86630f321d6439980970cea009438c87c30e0a0b4c13b8abd01aa2c8406f8b85001e2c5c059c8b1155202cc9e140df8f321d6433187330e0a009406f40d58e0a009401780d501bf13fc29080d9819213aa06ac5bb0fe60a8c13f82db007e1344269849d2429030627285292e361682053c00f110d025e3ac874281274ed4443408ba14a2c7203ec91f1c361fca01ec0030af6556201dc003164100a600188ba801f003c7f480252235007617e8272801f000c007932f003a1ea405788710f32053c5828b170882371c5c7401d801e077401d801d0cde1cd41378028803b003c99781dd003a0bf49198029800600a4007932f015e21c458b8b4f1646077401e87fd29c601f48528c27100d0076001800f015e21c401e8afb0076007458b81dd009219a458286db2a49012639a80870e6500a6001800f015e21c401e8afb162e07749978a7d009219a44558b0508021b6c0144049801e0124455932e8093000c007803b0e66077439a826f265e102400580af10e229f458b840115560d2429483dd003a012403ec003015e21c458b87fd00c75754428404990222014753912f0b4100f6001803b003a003c0578871162e077499787fd0cc61cd4399826f007a2aac53e834900923a9c5c5800b0a522f7427740498006003c01e80af10e22b445558b1714fa0d2402c8440807b003c0ee803b0cc61cd4137932f00922d3c01e40498006003c0578871265e077401d86630e661cd400e808714fa304c5318401162e060c1758b052266053a01ec003001e02bc4388b1703ba4cbc01d86630e6a007439980871826298c53e83430ffa19ea01dc00f265e02bc438803b0956077401e81831712007402490a3063101260018b17169e50c40768ad0807b003c99780af10e200ec2558759029e00f40018b170dd6291c0068062807b000c00780af10e22c5c555848f0ffa562a01dc003001e02bc4388b170076429453e803d009201f40458343069e298c0728a288117000c00780af10e22c5c3fe811c8093000c024814f001e02bc438801d162e077499787fd19123a9c5c5800b04de22ec42b817f14c63844582403d8076003c057887114fa0124997807b007a2d3c455403d8076000c00780af10e22c5c852803c80fb000c00780af10e200ec53e8b17214a00a63fe802880c7000c8b04055800622ec63140498006003c0578871162e42940ee932f0ffa1004014403b8006003c0578871162e077499787fd14fa00ec48f866915560d2442890f72ba900ee00780af10e22bec001800f015e21c458b8b050db629f40ee932f0ffa2d44014cb5715550076001800f015e21c458b81dd265e1ff4138867117b2066c80c8a7d0a0a1004555801d1bc22e6c93a802915f624aca3d818706f500a6007801503ba09c43388ea917b24cbc80c8401003a378405788710336141493a8a63155614a41ee8a7d100a12ac02a8f2c803b000c00780af10e207749978a7d162e40642008aab06922f6400a82710ce23aa42948407026e066c3fe801d0eb212ac0a782c70043327c523401d8006003c99781dd080206240578871162e2aac3fe8afb125600743f28cb906f50076001800f015e21c458b932f209239645918028801f0094092801d027e003c17e80cb04e219c4010873b1dee066c5cc84e7025a104a010c003004a049400e813f118a00ec00e8025024a003c06582fd027e04e405380490042279c2ec808a809300740538025024a04fc462814f00fa003c065867105fa04e42e1880d0092018c045873d0e46176c9f885330f5a1e4c0e88b76811719c4ad4829d00c2002c06f900280c70094031807d800606dc4368b1680c715642e18049004a049400e813f118a053c372806310da5482031c5c300920094092801d027e23140a786e502c9003e0128125003a170c06a804900c606dc099807d001e2c7a03ec003004a018c092801d0272172c0f38f990819018e436801d014e005404b404995f621b4049400f80060094092801d027e003cb2488c509d2157c2ed80a7007721b4206400f8006157c274866f004a049400e813f0272018400785db01c614445d38b2108ee231425381e2801f000c0128125003a04e403080d50abe13a4337813f0b96079c7cc850f1fe2003c13786912a4e0504436807c803b0094024803b10da06dc2af84e90bc2007457e81330282))))) (q (q (q (ReplayFast.packedGroup 6 0x242049c0031642009412895d3001e02bc88b800316420edc04990570c0a4052049c64710a2107c443409180062c840128251015e2bb45818acf0dce2af438980030c86371429b8a27007e1334246894a80ef000c590802504a2574c00780af00ee25d45768b1715f21b9c06a8abd0126026c6f38dc307a2472447581c1033602440018abd0dce2bb40868dc5017501de0018b2100ed03a636d8b1e81ab000c337873309ca0054a6595d3001e00940578b1715f22c0c56780d5204a19442aa80491c4a206417191da8137068432340938ea63d7a03bd373163d00260748799009e026c0cd8ea700ce024c03480a1010e01dc004866f24160d6203bc003004a094417a95d3001e389445580770ead00262a28799009e026c0cd8ea70012127427740098c5e00942fe8009013603a413d8799009e066c07780610bd649d417a8b3d0646093412387f281df136c28984af0a6903a6001809300d2028420b80872ba62cc4074885081670a7c572409b8006021c05080690126574c01280b3013503665738b050bd258f2059c0b315ce29d428b8ab6816703a46a8409b8006574c57d8a8b1f52307a049c00301422c5c04d80872ba60094812800f0006105c049409b8006009458b9025010e0284ae9961b0012013c05084170f3200940cd8b8b04f63a9c04d86031156389424e8545055e01f42d085fd0a6a06cc9bc968f09b6018493a816c8137000c3cc800f010e574c050804f162e0094812806705ea01dc0cd88ab1c4a3a9c57c87c3110e220c6e183bd0ea6000c4ba851515da06bc24e8ba50c8501f624e80f880ef34540594009800601a402780a1082e021cae9800f0f32009403e807b00ee599c00480d904de30dc39a87370752207433784eb2466017c260809b03fa50d4128833b24d6221c58b40d980d2028404380032ba6105c06c80ed966e49aa06cc00319de2a4a004c00300fa01ec027879900ee599c81580a1082e00941ee840729de0a9cac9881d0cde13aca8e84ff27ee1fcc44f95af2e364de412883810af60c8c004407d800601a40508417010e574c3cc8b4f115601f424e8e252bce036436b822501cb000cb4c40d98f322d3c455807d093a002c0c6804f0142105c01280d92636017c27f8f1081b31e644558e25009e1ccc39b9325103609fc66f87f280fb000c3cc8b4f115601a402780a1082e003c043807d01b2066c5c58e251d4e1684072881d0cde5a3c9bc971b0366389c6208c2901da1cdc29a838b04d2150c03082bf02d903b6072881d009e028420b87990a421cc43f982890fc1039602780a1082e1e64399821301c903663cc8b4f1156013c0508417010e102c965957519ae408c756881b13a6036439940e58a421f8203ec799169e228c034804f0142105c04387eb00fa0054338819b0e6a1ccc4ef80d9969e22ac1ee802508164b2caba8cd70eca13ac2d185bb04a20174a8e8d59001101f600186d7169e22ac20b95d3004a3a9cad7859919ae168c2dd81b3001609442fe853509ca5a3c9bc840b00fa52ec5829463148d01f600184e509b6574c0078b1715f22efc4438a61075203ec06c4069809e1e6401280e5033632a403e8b8b27c601a46378f2c80fb000c02780e519521e640cd81350cd2028420b802519162f1c37c8ff712aa126c712921526360bf400e88ab18ce130427f807d1c260614120823f041a170405f8e8e81cb013c09a87990cd21cd40128c0313c6017c98d8ff681ab000c0128b171526409460f404f8142105c012875d01aa039402787e5197232144f18bd081d3105c2ba85b115ca29c47678ae681cb000c05080872ba603943ab8b1681cb000c06a873d0142021cae98025015e037e6b08f5f151103563ad8f990142021c3cc802501aa037c5c580670fca1fa43f380e900d203940778e25001603b480c826f103a19bc03883a681df2e2c31785a3093a0abc7c340ed8b461e645c580251c4a002c455826f056e04dc39d802708da119c0ac40698cd201a2074c00301be019c3f287991716035405080872ba6009457d8a7d01d23b3c0348b0481d3000c06f80670fd23e6406a875b0142105c043881d0ce219bc3348729038a01c41d3927526c65dec129947a81bf000c06a875b1f32028420b80872ba62c8c06f8671038a49d4598885081cb37fc5398d5114e9037e00180df0e7a021cae9802501ca03545918087222d039600783d481bf000c3cc80250632037c365848d01aa1cf404395d3001e02bc1ea8aef1c722b4206fc7990df61f944518ea5114a06442958bd917790356001873d010e574c01280af15da3d7c58b406980d232ec00540b3969e227c5b940a18142000c0598c2715510286001808701662be455480a11606194401280af005e2b3c2aa94592ba6003c65340b38006035405980871542574c54c85b11a9e037a071cb23297502ce61380b281ab02cc6138a9e8167000c04395d3001e162c01280af01aa00bc05080e315ce29c45628ae501662a22071c0d5000602840178b23010e574c01280af222e038c82b86051a9e2b22071c0a1005e2c8c3cc88b1010e009405785e9163e1b5c9b982d920ed028601788b10f32084464b93b10141035604380d501bf2a8c06f808701aa2a8c3348025153e1e6405786d70d9612342178e391535037e0438b1f085e2c8a06acaa1153e2a6436d8d328193) (ReplayFast.packedGroup 6 0xc405881104f6312c0bacea70b360c340ba427b828a00e433381b70e7a02ec01d80fb0206013c17180d510423b3411c41038cc21bcc32290a30942040a139c187013e098205dc0bb012108ce11c91c2817708cc05d81c301e2051407d873d01a617c411a81b7101600e4034827304f3000c13bc1370f8909ce85881f10c8908ce0b2814501f6024413180690112095406985e70176205c171880300721cf42c3856b015a11e48f180eb2e363a9c055807100ce09cc44f823284e7478c75380eb0112460403082330c0618bc3218251067909a69ab8e370e0a125205dc0bb0121098e17280d0817705ac04381c301e2200c40880fb01aa03e43a3874529b20fac47680bb0772479205dc5f11006536407980d105e202ec6b541c382ca03441728069028a00e4134919303f20d9c1e282e306463bf40e1873d0d5e051c16084870d2a040406a809101a617e40db86d70dde098a134c06b01a20b94034816504ee0244069814500720f1402b827904e609b417180fb005e470c0db800304d109ce07d82e500d203540a282f105de0b8c01c8089036e470c0278e290c0618543098a0704960fdc139427980d60b9403483c500ae09e4238826c84f301ac07d80910be2056440b8803174109de02b80d104ee01ac12a823904d909de068816505ca01a41e2814505ca01a417882ef05c600e407d80d504aa02240db91c3009e38a430a8613140e0f741fb8ded04e7010c8b1845d0102032a136c08702d647da134c80b102238c20a2c6750289099e3ea89f701fd098e83e804e843b05640eac6f9045d06fe12482450015069e43a8bde82c30354503804e82230934b2d80ae81eb20ec12540db82b205ba069c0d50e82028205ec58b1a990036034800d14ae061cb538a5081633a9c0b08e251e6501fe386869c801b01a452b915900d2295c16980b114be02241318b6b29c60cec47c818514b61b5c0ea803f01ea00ac5298a510bce02f403f8a5d10f6003203fc0c503564bc46c78e8e801b02c40348a5705a6297c5b58a5b29c61b5c0ea826311f2061401f80bd111e00ac28f8a5114a60cec5d88661001a03d40fd8a4b0112297408880db00fe293205ec661034e034c05e407f807e01fc3db8489021b116400540db80d2162c086865d0cbe06fc06d8e20837f179c034894508ea245471c853908c50436176947281630b4c03480b114b20874428958b16ea06fc08686db145a00ac52d421d816222c4034833b11f2061416c803f0e2633648d692a525fe0a3422940b185a601a4382802f16460874058885084cb295c8ac806884c7213c03440b180d2061c41d88b111f2061416c81050161098659a80d1068a040212ec6f91d4e08ba020c661008109666a88aa2805b1bcc0164049833601220d3c7b3034d05262e1814884ab170c2fe42538b8613aa128c5c309e102be2f080ae849b176c057424b8bba02ba065c0cb015d04e609c80ae827f04fc05742498c5202ba123c4e7015d091631280ae848713a4057424189c202ba11fccf9015d08e62ac80ae846b003c6f340158cd600542538800846716ec4bc4157905a055a118c8410c41046e0bc859c81bb037408d422f8056111a016c121005908ae09982e8844b163c035422182663f6210fc70718d9069e03d81a6843b22c425141978a12141a0a9c347032d006e00d815282331be408c413d8e1a04f2052c7010149007e00f861c80bf017c7c44211aa4a0242107ce01036d01f6317807c83a71be40e942078cd64fe2101c8431b4d08063d08c8a83fb19a448c41fb8e1a23ea05ec6f3017907d6b87809082430dac09041f388fa02820f7d67d01a107b63b0859283cf199c36741e58cda401a0f1ccbf01a1056e004815a83c32ffc03541dd8cc2138a0ead18900d1073e6b180fa839b136404341cb8c5603c20e3ceaf038107168528090837f5c4c03441b5ac7200e20d9cef500d506beab381b68343504407d419d8bc602ba0c8c7f30fde0b44049418fae362e5a0c5c00f14fa450c44140d7a1c21d8c42880d7069e2882001c003221902e600180b88313000c121418780062cc20c2c0030d6d05fe001868682d7000c373416980060c2a0b2c00303d9010e001804282bb000c898415b800630c20acc0030af505560018b3e829f000c17341458006416a0a0c003221504ee0018244826f000c5e6413580064ed2099c0031d6104c600195a0825f000ca93412b8006579a092c0032bf1047600191068227000ca2c410d80063dba080c003148903ee0018aec81f3000c4ba40f180062aa2077c0030b8103560018b0a81a3000c53d40a180062c4204dc0031169024e00188b68123000c58b408780062b3a03bc003168101ae0018abc80d3000c53040578006289a027c003160500e60018af8804b000c5944017800600945768b17157a17c400481b7082e003c169804f0c0618240578069002e1dc4462839116fa015a00bc00f009e000c5768009036e18240578603004a2c5c55e85f112ea003c1698de7183e221c53081c107760bd403586551b7a4b1c57c81790b2e0a5400b800b00ae04fc01c80d080d3000c004842f2a59013e0018009036e242c53d402580062bb458b8abd0012003c169953716421b9c2f88009036e225420d88868013000c0128799010e574c050804f00d200241288b2100ee024c5678abd2c76)) (q (ReplayFast.packedGroup 6 0x52c44841458ae23d34448877d092d04a633487ab0289045e036834314ae06cc036834300ba0614094802b14a616ac1888187029a029429f870114c656542c585f119ba06d408b8d82814b029403c80bc825301b41a18a5b031e04a429f418f80da0d0c52d818f0752053402e8185030e0cec16c81a50dae1b6c0da803f021a07ec11e896f0fe606b42a38060834b01b41a182650349069e3998213048201820d2d59529c5068e0868084831f06cc169806d0686295c00791e514c5062e4488d890c8505d61fb83f90991059e01f8713254a0a3c12d405d80da23e402e806882c33d140434143964649b2028c769035a0f2402841298286295a009c5bb007e05840b981290016004c0b3896e82e7039c0b0c5bb1df5053639e814d02c1058e6fc81c0829b01b4006834301220b4c0a6808882c306bc0b0816303661cf41cd809082e33194027416380da0d0c0b081af0e7a06cc1cd8a6282c354bc07d414d9ebe03ea0a2c2470e6503a63308cba80db034447c8185028a29d401587dd039a2c8c074853f14e201b40d78a4b06b6162c0c384170366003c53e87c925ba191cb39877f0efa05cc24b414581a203a429f8a710287371c0d94105a56e3bea009cd37002503a606888f9030a03a452588290676061c082873d031504160fd810d0e260d4401f82d904b606f43f985450a8e29f43e480a500c25dec0d684510792344c53340e9830e061406888f9021a0cec389803f05b204140da80e9254904361a8871305b20acc11e87a1014903a601f8713224e151405280e914e90416538942501a103a607480d0817b1c4c16c807b0a8a36d411e406d81a223e40c28187067602f416c871306a222c40828cd9232a3de4036816324fd02f60688a71284a034447c8a7d030e02f40d681ab0a7e061401f8a4b067633740da81fb0e1a04f403089250dbe29d45d8810c817b03445388089149620a405e80ad0366153c9dc40bd94e203440c2833b1a863a3c2dd80cf017a073208bc03f01e6105c23c867508be42e4838848d099a14dc27b86430c9612042f98171034903fe37086df020102d606380fa812b04b41d0405d8682015a021cce300d1005675580868003035400a81b70112010c000806b0a9e0b4c027865710f604ec40c4043828a00e400a81b701121cf443780fb08f20b4c03580bb1a3500560a280390e7a010c330801500d2017407f81f10de61a5a02ec14501aa010c00a806900ba070401c80950e7a3c2408b80b50141045e33086ef054a1a5207fc14500d6010c07f873d007202ec16988990e7a045c23c886e822f360c04340ff828603ea02ec145002a01a4021806b007203ec39e82f500ba42c40f8811701fe050e2f88090822f153444c808681ff051401c80430cc21cf402e86ef0d2a11e405d86ed00d502ee0ac81030075005602e888f0262010c0a280390dde198406a8001012a02ec0e0811701fe152c00a857e81ff00e43778661022e03ec07f8609132e08e42bf40ff85a621d407f4117911e01ac1698875010e05ac775854d01ff224438d881881770254169888f02620a6a04ac05d028a00e44478043017604c439e80d501fe0f7437a866101a20fc40e086950f0212149c6809481ff21d407f810b82d6225207fc0391cc61dc485140bb8086051401c873d03ba01a437a866101aa03c407f80d101761b3207fc88f0ee203ae09881371cc502ee102804480cf1bd433087a304320b3c36987f3095a1a52021c043111e545c00182770121010e0a2803900ce0354035804f00863bf403480fb0122034443a80f9140e377c7a683f70822398437440438382000407580d5000601ac027888f2a2e03ec05d85530aa238a450386130c2a195c43a83f30a4a010c473825f09a902ee32b82d3017503ae06a804f0cae223ca8b806b05a6069a033c00301aa21d4033888f026e03aa05dc8751031019e08080d5009e03441058d490176013c08086e101421b5c068816107ee0fe41ee806b01aa21d407d80f900ce01a404885f101fe0f046f240ff90ea1ba46ef841080cf105c0e080d5111e01ac0a2803901f21cf418083c505ea019c0858081064e07e442b8ded01fe3b8404881910e8a151c030814d02721644114410b86ce458c5b7406783820bd41e28145007231e4191806705821dbc3c040bb81aa000c43a80ba81d7113c06840bb96d2034204ac6ef0cc2025410f81170cce3b2205ad09f01a1025633086f51f4101c611a80f08003070c038806b000201a40db80fb01e21f6404840018002017606980908003051401c805d02b201ac07d881710061cf400086610dde1a5423c80bb0121000603881b701aa013c5038071036e0514180805d02b201ac0e180f101f6015c06a80f901220f9c1f0881710061d142f880bb0ade02d404a86e909660bcc4888001090102ee2f8856a80e3070c02e808901e2035404880fb0bd21d143a3874100ae068c07c806b02b2161c05a81e90045019e8b1826680bb01ac0e182e3028a00e439e80bb0b4600ec13d808901a205941728069024203ac048825501a61c14134806700ba01c4085971b0102199c0a1407180e2166c0ba881b072d01c60758089113e2d3c317825100e209ac0f340719d4e063c05f9181015601c403092b51269017693982c108de05d402e91be84f706dc39e8145007202ec2d1803b0206) (q (ReplayFast.packedGroup 6 0xcac0fe820319622bbc00f959516860f7442882d90e0e05641b8823d021a014403d81910a8e004a101c01f0e0e565433187590406214205bc0bd229a1cd439981a7013609bc12383c9016d080e16c8159047a043471641fdab2a385204ac0bd033a090c12382fd0129012e0fe959515ce2a24ac5804b14e107f6aca81fd0406385455f4203a2022adcac5804b14d507f654191011529075e39e81a2829f4a346448e250132053a0d7c00903b5046e08d81ae809739dc3528202803b19a40eb86d503fa081c9f1812d0039003e007804a8547003c4b14085801e0212150c00f0ae10a7600789a2828b003c0a2414b801e052a00ac00f0029062e007818a8217003c085422d801e08b20edc00f03b50a6e0078d4a82af003c0ab4299801e377a118c00f04610a5e0078972852b003c150422b801e08aa149c00f0921055600781548523003c6f2428f801e113a146c00f1ccd0a2e0079246850f003c912427f801e4002110c00f044109de0078f4c845f003c6194215801e242a0ffc00f191d07a6007889083bf003c44941af801e22520d1c00f1105066605e83a113ee04b40df8247033905d60df819c80ab0314204805482cf2dd452341298252189a003c3e7000d058e39a85cd0fe20a8c16d40c18e7a0a1c01840b7803a002a01acafb28ca36e200fc00f006a00e4048801f01421d2403594651ae203ea052c025121d00d602e8035156a007c5a48aba806b00d402e8276806b017401a801f169244045754035803e0714108402382fe562a00fc05d006a024403580fb0be201a4038803500d6007c01d802f001e00d4034806b003e056401d8263082e024407d85f100721f0ca3281b70046013ca8b80d1014a040438982d9021a059c01f835106e208f48d687f303d20854bbd93630182076a052c00f0d45008e007809101f617c4a32842f0002220a00fc09101f617c40348039014a013c00f8089001222c42a780011a16015c6eb810102ce068a00fc0a5009e105c04880fb0be201a401c80f90f86545c0db802302021c4c16c80d1003e015c0868167007e0d441b8823d235a1fcc95282152ef64d8c29b8f952a71007e00780390ca2519405b8dc1001e024407d85f11bca0efc142801f0071008e00786510be2314c0ef86dd08fe0a141e8839d119e241448e8e09219a45ac011843103320062052c00f012203ec2f8806928ca0294004891f02c50296007809101f617c4034946502ea040406880a500ae06bc13640a582ce02920bac00f082e024407d85f1007251940ef813101a20b941428307077e05d40d7c42f03b505d600781b7012203ec07c816b010e153449c904302ea225201ac05d28ca07fc55a827f035e00ec0ac8abf15661be4117842f047200d455c41ff84ee51940ff827f051316c414f41ff8f1e09fc0ac803b0b6207540158aef15e207fc51d42878f2e063a0ecc00f1031059e16c837102cd007e0ec8553003e15b2142c00f1cc10a0e36d898e817b04e47cc80bc8503159435341638002058a13fd46510a109f610181c084f700440ac4277ad4e2b92139d091038109ae02b8ce3013b19a404e87010942092466d404ba19a190c323822d0096125a134c05d029909960ac8850827f08e40df813e84c3056412fc2d304be29e463a8a2484bf05641698cd2829b0564427409d84720794334809d018a275c97e8243033904fe0a6824b027e002a12dcbbb15d507560ea881b27f509663b280990b3d093e33187a903ba1cd4127930a84a709341a48bd480cf0c7c03389de84a31e5c154424d94d616c4538423584b22a82047c5ef011d087e51a8c69156d06ce2c58609036508763718a3a83f71b8c51a41ebad4e09cc87040eb81d606da0dac03b047208720d9c5e710ee225420e8646835f312455b41ab82e6562a0c4d6a522c63e5a057c241015e02f605e813f1189061e012958a830b094c39d417d82d60b241a487dc82e7098459b80f082e305f4734414d848e093209ec6610de6128440040438086015a099c97f0b31049e1208738822f0f140948ca9025a002c09f8dec817b04e404d8fff0195017602e81ea8137090c3378732810b0fdc62a406d8cda390202ec185030e026c16c811700d2053402e806d06760294389810d06a2021409980fb047a46b43f99705042a5dec45880bd0a8e06bcaca809100264d8c0608001251e06ca060cea70e6e30dc0e083af04865c6c0938cde80271c4c0fd8061035a004a04dc11700d2053402e8185030e028400795950122026c0db8089036617b407d81eb04ae00e4099910311060704000866313e61cd40608732826706ac0b94105810e3a3407d409b822e026c0c48091014206cca2f80fa8137045c048809b036617c407d409b822e02440509595013648040da409b82e204cc08b814d00ba06140c3809b005605aa04dc6630e1a07ec04880a1111e5654007803f00d20cec02787770d12070444983dd01f6026c0b586090b7604140d6813d00c2148c109c2412dcd041622a83c9020905c608b80a10266003c02e818503d600ac0b841eb822e03ec04380912b2a003c03481b3007615342f8856f0606221a0f4d7052e1504162dd803f0209079e7a281c0839b091c09641c39cee07020d2c26f0f621cd201bc1eb042e00da0c7cca90cd2066c399824704860904096800b271a00720a5c5711e9a) (ReplayFast.packedGroup 6 0x6600a8009003200c40448ae70bd20a6a00cc015001200c40448beb0db600d200ac071002a2c1458d964505a6001c00a8b1b00e200640958c7f2a8608aa03bc0070eb2198c04d8f09104208fc0f89114802b2a1c0388823002a263c371807f146a28cc03b8a3080ff001c00c809f007901de6df8a3a802b208c5468015154501c600f8b0500e2196458940718032007c0038b050a4e291c371821080db180c0f44069800e07dc03f405d8212290a00fc0071046007a026c0070472018430081ed2166092c25884c32c5900862fd83b5014d006600980210a16006457e8aa115160eb45728aa105160a8a00cd465003251940268ab71c2a2b9a026c283002500860108ab5000e519442885b50022287a010d465003251941418851000e2adc2da80111441007e13d8850803331245834013a8ca004a00ac3ad15ce064c60f4013960a312457d400d8602001e02e801901f6006400381b70112004c078806918360242003c019002603c40348091001a1a7caca80d1003e19d4003400d8042003400a8091002603c40448c1b01f5004e02e8012805f095c01c401380da022400980190122565407d804d005e007c03687a900e2428c089407180da00bc3d4801f0cc2022400c80770306180c37990a30d9602bc043404d81a63d7a017c13b005d010e7a08070805f007c33a801900da022400980a100d20244aca80fb0bd2010c017803b02d6021c035854f012203ec2f480f91c8e4d3c702874f0ea20134489845f0901010e04880132b2a02e2017c06d0112006403580fb00860064048806b00ee01b404480fb003e56540bd8237005d02e606981a280ef01b40448019012201dc07d4075819e41aa038c0dd0d7101b60988013003203ec0db80a100d203e4048806b00da05ac0688071029501b6aca8013003201b408e80fb012201ac010801f036e02e41d48075214604f469783ff1e6500765f7801c817317c4053406d803203ec048806b0be2004c0db80a100d2105c036816b007603441368285028a191a036c021003e00640db80d100da00ac0488069002606dc37a806b0cc203ec85184a103ca2fb45a6821904d61ef468080c700f23c4c67482af2d1e067203ac0d3073501b637a80130ee201b475386f50ee201d47de94170ac2081413e40b79d1a021a010c019012203e40348013014206dc07d804f2a2e01ac068807104ee0a8414c843080330174aca867b0032565401080b183ea02e2010c01500ba00640098b132b2a00ac0104019803209a2046cf5f034617b4559401980320054aca805d003e19ec033c6f30c8a428c25085bb19921ecc5a790608033017405b805d2b2a099400a801f0b160064009959510a2562c0d085af00ce08e200cc05d00320052038c27f05260a141ce402f8cc6069420080b1169e22ac18689f2802b0174009959504b60174aca8851002656542d88ee51575004e02e8015022600bc00f9415002500be09d8015802600240178091002a04d400082870019012e1148070805f023400a8013001a022401783b90452306c559402f97aa3b9a00ac013001a007caca802f0096021c044816b002a1e7c2c680af891a00ec7c140158112002406a8263009e195c00a407b815e01ec10e40af956e4404573407ba20201c60fd8bea805f00bc009405189323ec2025d595002600bc33d404584323172009c13100a2024403480fb008a17a4038804500a201ac009801f2b2a02bc025807a815f0144035804501f606dc048801f00261bbcaca82d900f61d6405d80ae80f70244000829c80ef17a4092404580a203ec034809100d617c40388051012203ec03581b7003e004c022804b0259011604880fb00d6007c022812c80a301dc03d8a5715de2a7c0288e0d156502deaca867a80ef004c00f959500f600640bb8a8900ee198442885a302b2428c2508781124e040c656938d103e402c3b44019803e565400c407b80f60256b538abe80f7004c00f80511dce00ec033d46b21461dc40634051802656540da885080970c7c4d790ae8033006442840458f2e1d640c78067215d006601d815903ca1912009c01f2b2a004c0bb8045012201a40db80fb00d617c4038806b01f602440e08019025a07043ac8663082e03ec04885f1009e0a640688277050a01440258087021602dc74640518c120a543238ce3092d012e11c80bd00960f249c681a704821e740ba404b8472012c028401980d603ec01d85b30b4a098c068870501220404027812d04ee0a6410584170be21f0c7618eb507ee104420188cb120623bc00c80e122ae154c14883a900f618240f486a103b101ee11c807b0097025416881be808b5654009804515ce31a451d40458026565470a9595043d004e022809100d206dc07d806b00261f64078401380d603ec0488069003e004c025810d025b00041cd410d85b203ec04887070cc61d6406882e5015e01ec0b5810b03d202de1ee8771016d02be30485f1031501ee3ac8663047201441d4938d060e02bc0e8850d0d39014611c80bd012a378412281bf041204b43ce842c809703ec04885f10249004e16c87070b4600ec0ac837106a246b401f81bd044601ec00984890419011635e9595009601145738a5710a22a7c5778ab3050229c2022c04b2b2a21442d88bd514a22afc55b8a6b07ce01145a186a517d5012eaca867b0096)))) (q (q (ReplayFast.packedGroup 6 0xbd433180bd298a03740d881bf0e5e0672023c00706d607dc051807e808b28d43718ab6807f001c0028121006a2cdc5438007006a00140908b37023e001c01f8005024200d459b8045153228d453586e307ce011c55b4045800e00fc01a800502422cdc41180452ab20e6c5ea824d14760f9c371804715cd011600381210e7a38540818a3b0dc62b9a01fc007000a00d40908b3717d5007e003809302420bd400f87590cc600fc05e805901ba08fc05f87cf1189007e00380930e0a048417a801f10361994333876f0196017c055947d25e25c6c93a85d7032e03d200fc0070e0a1e04358927500c204e4061808128f9001601a8005003e2bec0708166803f001401a801f041e2bf200fc035000a2cdc00f95590df200d42c58bd51646093412e84a107ce33cc41a81c8803f00d4a3280ec8027037c51b40058026519401a8005006a016c00f8069008a00ac0368a9f158a14f4538406d9646213c0d98a9b065a29a2034cae50c120a8a022d4650db60114887405b806a51940348bd71646094c2d88ae500560a7a022c2530511004e0098aef006a2afc40396a6807f001c05e808a8027519401a8013000b2bf406680048027001c389836b007e0b5401a809300160bd4041801f0026016c022883904ea0454725405ba8ca016c0ed4013800e002c05e808b000e002c05e82f5047e004c3ea89f71bda30e4209819d031a1cbc39882430e5601b40d3401f806a2a64559801f14d600ac9d98214810700d4034808302dd022e1388de10ce249d43ad8126810751942d881b504a602ca034c03528ca378a02dd4790db65a42009c007001649d42a3800b0b1602f43ad82410fde06743b8860325b900460038239078a0bd40cc400b8026004404b801100262cdc003812100260044005807300260044129816e8017004c008880728ca002c04480090105007e55b86db15690046009801f0016004c019810d019e00440038089046e016a008c013006656c40058089021a033c2f682d302b233740d78cf08017004c0088b370026004404b80070242004c0088807001601a407494bb00e707cc0f186e5126501a601580070242002c029c0a5067100b636f93da8023004c008801f806a403a008c007003e048c003800b002209ec12f401f801606e4009833b0b1600cc0868065003e001c0fb870d00b602a4113881b0cc650d42448ed300d2141428880c70221007e1f6834f1d81002e009800b019a007c0098b37012e00ac064400b800e022c003801f00e200b4009833b002203bc02987970015014e0098065021a033c2f8807880171bec00580530936245a029c00705b21bec63382270cd201cc7fb8c85096e08ec3f983290bd63e62005c00705b21bec63382270cd201c4a0f804505aa074c4f1800b00c206a4605805309361cd424587e709a5014e26887e700a501b668b8006805b001c009806d005901e6a3281da80db001c0098033021a007c0388d09067601cc75386fb0b1612842178079103a315c65d89f50ee2335c036811919d101e60038013019e10bc250810d00e20cec039810900f2042c0c68119830231dc08ac3a9186901e600382d900f208049b6933d286a577c11d811882133a9c0848ce8821b29f41a78a28821310bc25080310212042cba28248821732b46024109885e00c4ba2824480e7001c10b8072813f291c1b18a28803f007c04f40e983de0d240e540c982fa088204fc013100e03240038013012e027c59b40c98026094c11a834914ea032453940e195560d7c52340df946628ec3f68a3481bb1c140b1401f800e007c5828013006a28a41b18a470a4e2bec36d82d303ea538a067ca6b069e285a045c02d002500ce0198006803f001c009802d000e007c2938035000e208c06b406594e20d3c50e40598e0a3cba016c011201d007e13d80068027007cabf8013019e00b4033814c805b007c58d8013005a29f486f957f21461dc4147402d803e022c00980cf003e2c6c54a858b157e00b4555805915a2595c851402d800e007c0678013157e01c40168a4700ca28a2067c01f157e519470a8aee8177093c0034071800e1bbc33080a8803f01c406780130176007c033803c81b3001c04486f30cc21ea40f68f4926161b2c4f1849f0936061200fc071019e004c05d8071003e162c85187712ab206e45ea8ddb038d033e21c80070176048401e409d800e1bcc119809d168902ee038801317d605fc05c802b007902e641195592b1616b40f08b490b4e2b1a04ec02b0139029e00386f310de32d434b409b800e19843584071802601c408f81d50079020e01880df17f501c608f801f0a16004c217975b007a011e33086f9094203a44fa858b0b76039c2cf86032ab23974a354015873a2332009c013002a011c5828b1303ea31ea025cc23000d011e01e8015802610d40098035002a208c28c80828033011c5754015800e208c0098121030d004e009801505a604aa009c01515de00640098a29032a2aaa009c007024200540094019802a001c582803503ea00642938a4705a6045200ccb05006a07d441e8afa802b00f45f580710032001c00a80890106048402540839046005406c808880971b8c5188a33075a012a03fc837000d01c6038803500fe1b8c510808315cd01fe00380190a4e00d451d8083141901c601a882302b2214a01ac011000d) (ReplayFast.packedGroup 6 0x1cf4000831f0f2e094400c89e2801f000c00480710dde04341194009800e001400d8005005a01ac00f854f05a6000c0078009123e05740aa81c0801f0014003802d007605ac07d8113010e105c068806b003e17b42a787c3036e254c0b883f723ee003a00fc007000a006c002806b01a2007c02b826d005b001c002800300d603ec2f882d3085e076a00fc005000e000c37c806b01f617c40448131036e0b4c02f80330082007c043816b007615346b5857d015a1234016808b01461b440de8800805b00140f380d0803f16ec11c84a10265000e003800500060224004800105a60232008c2d300d6153c0ec400d8002068a001c005001a03c400881b72a2e03ec00b8609000607a2006c005000e00440db9517001a000c05a400d801a004400280070eb2198c03585ed05a61c143c08031023206ec08580cf08f2056484a401d819a030c09c916301c20182008c005002200b40db4011800a00743b88011036e001c0028104803b01dc0064011800e001400681b72a2e08e4008801d003e09e2008c005036e0074008802c803b00140db801d005b0004014c0fb004b00140038021873601aa00ec005038206dc0688e77001a1dc403b400d800a001c006801b81e203eca32806b002e17c40ed400d800e002c002801b082e00e40db9517009e1f0c07d85e90c1200741c1806b073605e41148755001a054432480d1010a09dc116401d803600140db80fb009e545c00380c7000a0704304878b000a00e4003800b0235006e0028007036e03ec00d806b0be2001401080bd0022047400e8086804301e4003401b800a013c0db95170382034400280fb00d60fc4652829903be1e342088005000e00e40bc8005000e002c01c946500420ecc1c4400b800a03e2003c091000b002c0028029000e006c58981c50dd6056452380c9274a213a00dc005000e28a401a8007004a0014005891f1636006c0ac80c9013e0b4c63e401b800e0014a3280b0800f0014003900f0079001e01280050016024c00d802d00da042405f91c30a1e11a406680df006e146c003402d805a006c0028159008e0114034803e808f0094005809300aa03140458f9b030500b64118005001600b40ac80c921c100de005806d004a042405f850f01be024c09a80290dae00dc08a4045aab201cc014402d80360014130401b9046002c00d80c9000a328200dc01b000a0564393401b80160cac0028159104600b42f681db0bda153c4118025000a002c1c1815b2ab201943048647011e161c114801b1d1500b600580251046030401681a2807f002c0458005012602cc04b9163028900b6002800b0656056441185f100ca2142012c02d00520014005802514522c143718a47019200d655588bf157d009600281590e4e00b40128005007900c63328058805b00a49b99465000a056406b402b9d4e0442014c00501b50096002800b0192403a011c66304821d7c10989e7033a135c065401f8eb2198ca62813d017a016c09f81bf033a140c066401d87ba08ba00cc669011601240cd801c80270ff4137812a800b002c049800500262c4c00f81c500321bac0148a46803f004c1084019800a00640124015851a005200cc121005a017200ac0151b35004e4118013011a008c00c8031003d008e0098823011a007c00c873d020500660098823011a00140118035003200ac03980b8805700140118b231a660892011c01f006a0014411802b166e008a009c823002600fc0d1402980c604d2009c00b003e024c01482330cc2001401a808902d24e1c02286d70dd603d400940458016007c04980290466038a01fc00b003e024c01482330063001401a873d0212067a014c8230052068c002808928f24e1c0a19479000a4e1c3728035011205a44118031166e3d0a018c02b003d00a6002800b003e00a4018823901ce4352018c035000a2c8c05c8073163d00a639e81292a29007e01a8005003e067c090801f1646001401294ba803f00a44118035166e562c00f8005006a00a441181cf008a2f842d881ea8053048400fc035000a00a40058031007e053c00f403f800a014a018c005004a02244878338800b001457780350016024c0188047166e0252002c00b006a024c0188047166e047c002803100ce002c0188093006a011c59b807b007d001e0c48006828b099c0034141a3c6001a08bc117000d0106020800681af035c003413d98fe001a090c121000d04d66628006825b1abc003412b90ae001a093c2c1000d04960a38006824711c4003411d96de001a08cc1ed000d045618d8006822338dc003410d968a001a085cf09000d04260ee800681eb444c00340ef8282001a076c47b000d03a67988006801b00341e140e1a302001a06fcb3d000d03761138006819f547c00340cda4ea001a064cefd000d030e6f68006817f38bc00340b398f2001a055c0c3000d02a618a8006814b0c8400340a38652001a04bc323000d024e17a800681170f1400340838626001a040c1f9000d01fe0f8800680db07dc003406986ca001a031c36b000d017e1b38006807f001c005803105ea00d44118047035500c6a3280350062201c0318031000a00d44038afb28ca31240ea8b04806351940028009011200c4046401f806251940464005807e00d40028aef16362aac4a78a7c800b002c0028035003d016e00382390126)) (q (ReplayFast.packedGroup 5 0x8407d400f801200340458093001622648e18123025a01ba006c009001a0364005400d800a03440db81c101f63e4c00280fb01a206dc0e08009000a002c04e8160801700140018007007201ac14b80fa80130004002800700d60b4c00580d30022000c002804f01aa1dcc00480ea80170014003806b05a6004c00780890bda068c002800b000e000c00686630012039401380ed001e00ac043808901e204041618173009e03fc03580d10ea21d3c00a85a900320e2400d80170b0e03f46cd401b800a000c068800901e2013c3bc877b02a6104200cc005000e0024078828d00d5005600280070006002c080804f01fe00240b9874f0ea201ac068801501e1005e002800b009e0344105800901e204ec1f192070d72010c3564013800e0014006866300d60b4c025873d001e004614e8088801f001400180090276013c0db81370eee077a006c001000e00140018013025d0026002804f0012003400b813b0006001406880d50ee6195c044800f000a03240b28010801f040407f9206801b002409d800d000a0224068808701f605ac01d800f0576015a007c089082e03cc002800701f60b4c04680050016000c003806b0bda1d440ab9044801b00140018017009e003407f810102760024002801b01120954007805702b2006200dc66301161004799802a8033001c00280d1011201ac16981c102ca0234003834b0112198c105873d00323a9c641810b090a1a6c0e880f70b0d0066331807f02821a5c26184b100ea0962007c08900be16ec00780190ebe46dc3b080dd035a02ac067816d020e052408540198002003c2dd805f0cc6022400d881f021603a403e8019090a014424c84df0c62152404080a9010609640a484cb00c2043c0b6401b90423a9c03f8141014a122406e400d802e198c00640199906042c331869b16a6119404c8598802f000c00280070012004e044802f01f5003e045866300be04b409381251d4e137c028400d800a01a407740098006001c002804f036e1ddca8b80fb018e0014003800301f6013c0db8777001a002405b400d8002001c00280d3004900260018005000204bc11c804f036e1ddc004800d002606fc09f8023009a057c00e81cd0339003600281c301a100260028001047204bc0db804f00be00240098127037e008a004c005000609cc0684003800200140504001800e001400080f100d60b4c07d80170be20032000c00500060024330800101121e7c9fd858d0226021c0b580ae80030014003806b01f617c416987c3036e00040438eeb02d600ec2a68295046239e4047822c8003001400381b700d6003cba280050006002403886ef0136) (q (ReplayFast.packedGroup 2 0x24002800b001a0224169806b0bda075c05d400d800a034400681b7001e03c4002808703fe03ea006c009000a001c0db800f001a024c0058233113203b4138806b043608dc725400f801200140068093001619a4007808701a2004430c806b23ee015c02f81270ebe029a008c009000a001c00681170e7a) (ReplayFast.packedGroup 1 0x9000e000c002800105a64f540354001811200040028029036d0026004800501a900060048007000200140694009800e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  intro h64 h91 h100 h106 h112 h122 h123 h125 h126 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2917 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z4009,Z896,Z896⟩,Z1564,(R (R (R Z2381 u106 106) u112 112) u126 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3129,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1716 u36 36),(R Z2565 u178 178)⟩,⟨⟨(R Z551 u140 140),Z3498,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1269,Z4154,Z1269,Z1269⟩,(R u70 Z1938 70),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z717 71),Z3940,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1426 u91 91),(R Z2194 u171 171),Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z949 u91 91),Z4026,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1608 u160 160),Z2401⟩,⟨⟨(R u65 Z405 65),Z3257,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4095,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1780 100),Z2595⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,(R Z1317 u122 122),(R u71 Z1988 71),(R Z2726 u181 181)⟩,⟨⟨Z755,Z3959,Z755,Z755⟩,(R Z1477 u125 125),(R Z2222 u123 123),Z2838⟩⟩,⟨⟨⟨Z188,(R u57 Z3011 57),Z188,Z188⟩,⟨Z983,Z4043,Z983,Z983⟩,Z1626,Z2442⟩,⟨⟨Z453,Z3319,Z453,Z453⟩,⟨Z1178,(R Z4122 u106 106),Z1178,Z1178⟩,(R u100 Z1838 100),Z2627⟩,⟨⟨Z625,Z3904,Z625,Z625⟩,Z1378,(R u100 Z2038 100),Z2755⟩,⟨⟨(R u65 Z826 65),(R Z3975 u126 126),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R (R Z2272 u106 106) u112 112),Z2858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z4060,Z1032,Z1032⟩,(R u1 Z1650 1),(R u121 Z2516 121)⟩,⟨⟨Z496,Z3384,Z496,Z496⟩,⟨Z1215,(R Z4138 u126 126),Z1215,Z1215⟩,Z1886,Z2654⟩,⟨⟨(R u70 Z670 70),(R Z3923 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1394,(R u121 Z2109 121),Z2786⟩,⟨⟨Z863,(R Z3993 u106 106),Z863,Z863⟩,Z1538,(R Z2327 u125 125),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2921 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z4013,Z905,Z905⟩,Z1576,Z2385⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3182 u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),(R Z4082 u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1731 100),Z2571⟩,⟨⟨Z555,Z3602,Z555,Z555⟩,⟨(R Z1292 u154 154),Z4158,(R Z1292 u154 154),(R Z1292 u154 154)⟩,(R u70 Z1946 70),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z726 71),Z3945,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1455,Z2198,Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2950 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z4030 u126 126),Z958,Z958⟩,(R (R Z1612 u64 64) u160 160),Z2421⟩,⟨⟨(R u65 Z412 65),(R Z3262 u123 123),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),Z4099,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,Z2606⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,(R Z1321 u122 122),(R u71 Z1997 71),Z2733⟩,⟨⟨Z768,(R Z3963 u112 112),Z768,Z768⟩,Z1481,Z2227,Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3015 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4047,Z990,Z990⟩,Z1630,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z471 u106 106),Z3328,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1191,Z4126,Z1191,Z1191⟩,(R u100 Z1846 100),Z2639⟩,⟨⟨(R Z631 u69 69),(R Z3909 u91 91),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1382,(R Z2061 u112 112),Z2764⟩,⟨⟨(R u65 Z834 65),Z3979,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1510,Z2304,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3103 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,(R Z4064 u91 91),Z1039,Z1039⟩,(R u65 Z1675 65),(R u121 Z2525 121)⟩,⟨⟨Z513,Z3390,Z513,Z513⟩,⟨(R u57 Z1225 57),(R Z4142 u112 112),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,Z2662⟩,⟨⟨(R u70 Z677 70),Z3927,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,Z2135,(R Z2801 u126 126)⟩,⟨⟨Z873,Z3997,Z873,Z873⟩,Z1543,Z2332,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2925 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,(R Z4017 u91 91),Z916,Z916⟩,Z1584,Z2389⟩,⟨⟨Z368,(R (R Z3232 u64 64) u191 191),Z368,Z368⟩,⟨(R u70 Z1103 70),Z4086,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,Z2583⟩,⟨⟨Z560,Z3635,Z560,Z560⟩,⟨Z1297,Z4162,Z1297,Z1297⟩,(R u70 Z1951 70),Z2691⟩,⟨⟨(R u71 Z732 71),(R Z3949 u91 91),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,Z2207,Z2830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2954 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),Z4034,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1617,Z2427⟩,⟨⟨Z431,Z3299,Z431,Z431⟩,⟨(R u71 Z1153 71),(R Z4114 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1828 100),(R Z2615 u179 179)⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,(R Z1344 u155 155),(R u71 Z2003 71),Z2745⟩,⟨⟨(R Z789 u112 112),Z3967,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1488,Z2235,Z2847⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3075 u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,(R Z4052 u106 106),Z998,Z998⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨Z477,Z3359,Z477,Z477⟩,⟨Z1198,(R Z4130 u126 126),Z1198,Z1198⟩,(R u100 Z1850 100),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3913,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,(R u57 Z2072 57),Z2768⟩,⟨⟨Z845,Z3983,Z845,Z845⟩,Z1519,Z2311,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3111 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,(R (R Z4069 u91 91) u112 112),Z1048,Z1048⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨(R Z526 u91 91),Z3441,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1232 57),(R Z4146 u112 112),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1904 u69 69),Z2675⟩,⟨⟨(R u7 Z691 7),Z3931,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R Z2141 u170 170),Z2806⟩,⟨⟨Z880,Z4001,Z880,Z880⟩,Z1547,Z2341,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u57 Z2929 57) u185 185),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4022,Z931,Z931⟩,Z1588,Z2394⟩,⟨⟨(R u65 Z396 65),(R Z3237 u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),(R Z4091 u106 106),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1774 100),(R Z2591 u122 122)⟩,⟨⟨Z566,Z3663,Z566,Z566⟩,⟨Z1307,Z4166,Z1307,Z1307⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨Z746,Z3953,Z746,Z746⟩,Z1468,(R Z2217 u123 123),Z2834⟩⟩,⟨⟨⟨Z141,(R u57 Z3001 57),Z141,Z141⟩,⟨Z979,Z4039,Z979,Z979⟩,Z1622,(R Z2432 u112 112)⟩,⟨⟨Z440,(R (R Z3314 u112 112) u126 126),Z440,Z440⟩,⟨Z1163,(R Z4118 u106 106),Z1163,Z1163⟩,(R u100 Z1833 100),(R Z2619 u179 179)⟩,⟨⟨Z616,Z3897,Z616,Z616⟩,(R Z1348 u155 155),Z2019,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,(R u100 Z2257 100),Z2854⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3095,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z4056,Z1002,Z1002⟩,Z1638,(R u57 Z2502 57)⟩,⟨⟨Z487,Z3376,Z487,Z487⟩,⟨Z1207,Z4134,Z1207,Z1207⟩,Z1880,Z2648⟩,⟨⟨(R u70 Z661 70),Z3919,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R u121 Z2102 121),Z2780⟩,⟨⟨Z854,Z3987,Z854,Z854⟩,(R Z1532 u126 126),Z2320,Z2888⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3118 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1055 u69 69),(R Z4073 u91 91),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1693,Z2560⟩,⟨⟨Z533,Z3488,Z533,Z533⟩,⟨(R u121 Z1252 121),Z4150,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1920 6),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z703 7),(R Z3935 u126 126),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u91 91),Z2185,Z2812⟩,⟨⟨Z889,Z4005,Z889,Z889⟩,Z1553,Z2346,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2918 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z4010,Z897,Z897⟩,Z1569,Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3179 u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),(R Z4079 u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1720 100),(R Z2567 u178 178)⟩,⟨⟨(R Z552 u140 140),Z3545,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1281,Z4155,Z1281,Z1281⟩,(R u70 Z1940 70),Z2684⟩,⟨⟨(R u71 Z720 71),Z3942,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R Z2195 u171 171),Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2947 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z950 u91 91),Z4027,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1609 u64 64) u160 160),Z2404⟩,⟨⟨(R u65 Z408 65),(R (R Z3258 u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z4096,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2600⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,(R Z1318 u122 122),(R u71 Z1991 71),Z2729⟩,⟨⟨Z758,Z3960,Z758,Z758⟩,(R Z1478 u125 125),Z2223,Z2839⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3012 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z985,Z4044,Z985,Z985⟩,Z1627,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z459,Z3320,Z459,Z459⟩,⟨Z1181,Z4123,Z1181,Z1181⟩,(R u100 Z1839 100),Z2632⟩,⟨⟨(R Z627 u69 69),Z3906,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,Z2040,Z2758⟩,⟨⟨(R u65 Z828 65),(R Z3976 u126 126),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1502,Z2276,Z2859⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3100 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,(R Z4061 u126 126),Z1034,Z1034⟩,(R u1 Z1656 1),(R u121 Z2519 121)⟩,⟨⟨Z501,Z3385,Z501,Z501⟩,⟨Z1216,Z4139,Z1216,Z1216⟩,Z1889,Z2656⟩,⟨⟨(R u70 Z673 70),(R Z3924 u112 112),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R Z2112 u106 106),Z2791⟩,⟨⟨Z868,(R Z3994 u106 106),Z868,Z868⟩,Z1539,(R Z2328 u125 125),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2922 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4014,Z907,Z907⟩,(R Z1581 u91 91),Z2386⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3183 u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4083,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1744 u106 106),Z2573⟩,⟨⟨Z556,Z3610,Z556,Z556⟩,⟨(R Z1293 u154 154),Z4159,(R Z1293 u154 154),(R Z1293 u154 154)⟩,(R u70 Z1947 70),Z2688⟩,⟨⟨(R u71 Z727 71),Z3946,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2200,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2951 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u148 148),Z4031,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2422⟩,⟨⟨Z417,(R (R Z3263 u123 123) u125 125),Z417,Z417⟩,⟨(R u71 Z1148 71),(R Z4100 u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,Z2607⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,Z1327,(R u71 Z1999 71),Z2736⟩,⟨⟨Z771,(R Z3964 u112 112),Z771,Z771⟩,Z1482,Z2229,Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z991,(R Z4048 u91 91),Z991,Z991⟩,Z1631,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z472 u106 106),Z3351,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1193,Z4127,Z1193,Z1193⟩,(R u100 Z1847 100),(R Z2641 u123 123)⟩,⟨⟨(R Z632 u69 69),(R Z3910 u91 91),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1383,Z2064,Z2765⟩,⟨⟨(R u65 Z835 65),Z3980,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,Z2306,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3104 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,(R (R Z4066 u91 91) u106 106),Z1041,Z1041⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨(R Z521 u91 91),Z3415,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1226 57),(R Z4143 u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),Z2665⟩,⟨⟨(R u70 Z679 70),Z3928,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R Z2138 u170 170),(R Z2803 u126 126)⟩,⟨⟨Z875,Z3998,Z875,Z875⟩,Z1544,Z2333,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2926 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4018,Z921,Z921⟩,(R Z1585 u91 91),Z2390⟩,⟨⟨(R u1 Z370 1),(R (R Z3233 u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,(R Z1768 u36 36),Z2586⟩,⟨⟨Z561,Z3641,Z561,Z561⟩,⟨Z1300,(R Z4163 u126 126),Z1300,Z1300⟩,Z1952,(R u100 Z2692 100)⟩,⟨⟨Z735,(R Z3950 u91 91),Z735,Z735⟩,Z1462,Z2209,Z2831⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2955 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u148 148),Z4035,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1618,(R Z2429 u112 112)⟩,⟨⟨Z433,Z3308,Z433,Z433⟩,⟨(R u71 Z1155 71),(R (R Z4115 u106 106) u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1829 100),(R Z2616 u179 179)⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,(R Z1345 u155 155),(R u71 Z2004 71),(R Z2747 u125 125)⟩,⟨⟨(R Z790 u112 112),Z3968,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1490,Z2236,Z2849⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3076 u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z4053,Z999,Z999⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨Z478,Z3372,Z478,Z478⟩,⟨Z1200,Z4131,Z1200,Z1200⟩,(R u100 Z1851 100),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3914,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1387,(R u57 Z2074 57),Z2770⟩,⟨⟨Z847,Z3984,Z847,Z847⟩,(R Z1529 u126 126),Z2313,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3112 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),(R Z4070 u91 91),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1684 65),Z2537⟩,⟨⟨Z527,Z3469,Z527,Z527⟩,⟨Z1237,Z4147,Z1237,Z1237⟩,Z1905,(R u100 Z2676 100)⟩,⟨⟨(R u7 Z694 7),Z3932,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,(R Z2142 u170 170),Z2807⟩,⟨⟨Z882,Z4002,Z882,Z882⟩,Z1549,Z2342,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4023,Z937,Z937⟩,Z1590,Z2395⟩,⟨⟨(R u65 Z399 65),Z3245,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4092,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1775 100),(R Z2592 u122 122)⟩,⟨⟨Z568,Z3689,Z568,Z568⟩,⟨Z1309,(R Z4167 u126 126),Z1309,Z1309⟩,(R u7 Z1968 7),Z2701⟩,⟨⟨Z749,Z3954,Z749,Z749⟩,Z1471,(R Z2219 u123 123),Z2835⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z3002 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z980,(R Z4040 u112 112),Z980,Z980⟩,Z1623,(R Z2433 u112 112)⟩,⟨⟨Z442,(R (R Z3316 u112 112) u126 126),Z442,Z442⟩,⟨Z1168,(R Z4119 u106 106),Z1168,Z1168⟩,(R u100 Z1834 100),(R Z2620 u179 179)⟩,⟨⟨Z618,Z3898,Z618,Z618⟩,Z1375,Z2025,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3972,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u100 Z2258 100),Z2855⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3096,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z4057,Z1003,Z1003⟩,Z1639,(R u57 Z2503 57)⟩,⟨⟨Z490,Z3378,Z490,Z490⟩,⟨Z1210,Z4135,Z1210,Z1210⟩,Z1881,Z2649⟩,⟨⟨(R u70 Z664 70),Z3920,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R u121 Z2104 121),Z2782⟩,⟨⟨Z856,Z3988,Z856,Z856⟩,(R Z1533 u126 126),(R Z2323 u125 125),Z2889⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3122 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),(R Z4074 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,(R Z2562 u178 178)⟩,⟨⟨Z534,Z3489,Z534,Z534⟩,⟨(R u121 Z1260 121),(R Z4151 u126 126),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),Z2680⟩,⟨⟨(R u7 Z704 7),(R Z3936 u126 126),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u91 91),Z2188,Z2813⟩,⟨⟨Z892,Z4006,Z892,Z892⟩,Z1555,Z2348,(R u57 Z2914 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2919 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,(R Z4011 u126 126),Z898,Z898⟩,Z1570,Z2383⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3180 u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1722 100),Z2568⟩,⟨⟨(R Z553 u140 140),Z3546,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R Z1290 u154 154),(R Z4156 u126 126),(R Z1290 u154 154),(R Z1290 u154 154)⟩,(R u70 Z1941 70),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z721 71),Z3943,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1450 u157 157),(R Z2196 u171 171),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2948 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z4028,Z951,Z951⟩,(R (R Z1610 u64 64) u160 160),Z2419⟩,⟨⟨(R u65 Z409 65),(R (R Z3259 u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1142 71),Z4097,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2601⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,(R Z1319 u122 122),(R u71 Z1993 71),Z2730⟩,⟨⟨Z760,Z3961,Z760,Z760⟩,(R Z1479 u125 125),Z2224,Z2840⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3013 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z4045,Z986,Z986⟩,Z1628,(R Z2457 u176 176)⟩,⟨⟨Z468,Z3321,Z468,Z468⟩,⟨Z1186,(R Z4124 u112 112),Z1186,Z1186⟩,(R u100 Z1840 100),Z2633⟩,⟨⟨(R Z628 u69 69),Z3907,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,(R u100 Z2043 100),Z2761⟩,⟨⟨(R u65 Z830 65),Z3977,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,Z2278,Z2860⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3101 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4062,Z1035,Z1035⟩,(R u65 Z1670 65),(R u121 Z2522 121)⟩,⟨⟨Z504,Z3386,Z504,Z504⟩,⟨(R u57 Z1220 57),(R Z4140 u112 112),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1890,Z2658⟩,⟨⟨(R u70 Z674 70),Z3925,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,Z2121,Z2792⟩,⟨⟨Z870,Z3995,Z870,Z870⟩,Z1540,Z2329,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2923 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4015,Z911,Z911⟩,(R Z1582 u91 91),Z2387⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3184 u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4084,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2579⟩,⟨⟨Z557,Z3613,Z557,Z557⟩,⟨(R Z1294 u154 154),(R Z4160 u126 126),(R Z1294 u154 154),(R Z1294 u154 154)⟩,(R u70 Z1949 70),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z729 71),Z3947,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,Z2201,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2952 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u148 148),Z4032,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1614,Z2424⟩,⟨⟨Z421,Z3295,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4101,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1826 100),Z2610⟩,⟨⟨(R Z604 u5 5),Z3824,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1328,(R u71 Z2000 71),Z2738⟩,⟨⟨Z777,Z3965,Z777,Z777⟩,Z1485,Z2230,Z2845⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3073 u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z4049,Z992,Z992⟩,Z1632,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z473 u106 106),Z3352,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1194,Z4128,Z1194,Z1194⟩,(R u100 Z1848 100),(R Z2642 u123 123)⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,Z1384,(R u57 Z2067 57),Z2766⟩,⟨⟨(R u65 Z837 65),Z3981,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,Z2307,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z3106 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,(R Z4067 u91 91),Z1043,Z1043⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨(R Z524 u91 91),Z3417,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1229 57),(R Z4144 u112 112),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),(R Z2673 u36 36)⟩,⟨⟨Z682,Z3929,Z682,Z682⟩,Z1416,(R Z2139 u170 170),(R Z2804 u126 126)⟩,⟨⟨Z876,(R Z3999 u112 112),Z876,Z876⟩,Z1545,Z2335,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2927 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4019,Z925,Z925⟩,(R Z1586 u91 91),Z2392⟩,⟨⟨(R u1 Z376 1),(R (R Z3234 u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,(R Z4088 u126 126),Z1110,Z1110⟩,(R Z1769 u36 36),(R Z2588 u122 122)⟩,⟨⟨Z563,Z3644,Z563,Z563⟩,⟨Z1303,Z4164,Z1303,Z1303⟩,Z1958,(R u100 Z2693 100)⟩,⟨⟨Z739,Z3951,Z739,Z739⟩,Z1465,Z2211,Z2832⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2956 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u148 148),(R Z4037 u106 106),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1620,(R Z2430 u112 112)⟩,⟨⟨Z434,(R (R Z3311 u112 112) u126 126),Z434,Z434⟩,⟨(R u71 Z1156 71),(R Z4116 u106 106),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1830 100),(R Z2617 u179 179)⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,(R Z1346 u155 155),Z2005,(R Z2748 u125 125)⟩,⟨⟨(R Z791 u112 112),Z3969,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1491,Z2239,Z2850⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3077 u64 64) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4054,Z1000,Z1000⟩,Z1636,(R u57 Z2497 57)⟩,⟨⟨Z480,Z3373,Z480,Z480⟩,⟨Z1202,(R Z4132 u112 112),Z1202,Z1202⟩,(R Z1874 u5 5),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z651 6),(R Z3917 u106 106),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1388,(R u57 Z2076 57),Z2771⟩,⟨⟨Z849,(R Z3985 u91 91),Z849,Z849⟩,(R Z1530 u126 126),Z2315,Z2886⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3116 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),(R Z4071 u91 91),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1685 65),Z2541⟩,⟨⟨Z528,Z3472,Z528,Z528⟩,⟨(R u121 Z1249 121),Z4148,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1915 6),Z2677⟩,⟨⟨(R u7 Z695 7),Z3933,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,(R Z2143 u170 170),Z2808⟩,⟨⟨Z884,Z4003,Z884,Z884⟩,Z1550,Z2343,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z945 u91 91),(R Z4024 u112 112),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1593,Z2396⟩,⟨⟨(R u65 Z402 65),Z3246,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z4093,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1777 100),(R Z2593 u122 122)⟩,⟨⟨Z569,Z3690,Z569,Z569⟩,Z1312,(R u7 Z1976 7),(R Z2721 u181 181)⟩,⟨⟨Z751,(R Z3957 u106 106),Z751,Z751⟩,Z1475,(R Z2220 u123 123),Z2836⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z3003 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z981,Z4041,Z981,Z981⟩,Z1624,Z2439⟩,⟨⟨Z448,Z3317,Z448,Z448⟩,⟨Z1172,(R Z4120 u106 106),Z1172,Z1172⟩,(R u100 Z1836 100),Z2623⟩,⟨⟨Z619,Z3900,Z619,Z619⟩,Z1376,(R Z2033 u36 36),Z2753⟩,⟨⟨(R u65 Z821 65),Z3973,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2259,Z2856⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3097,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4058,Z1004,Z1004⟩,Z1640,(R u57 Z2505 57)⟩,⟨⟨Z493,Z3380,Z493,Z493⟩,⟨Z1212,Z4136,Z1212,Z1212⟩,Z1883,Z2651⟩,⟨⟨(R u70 Z667 70),Z3921,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,(R u121 Z2106 121),Z2783⟩,⟨⟨Z858,Z3989,Z858,Z858⟩,Z1534,(R Z2325 u125 125),Z2890⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3123 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),(R (R Z4075 u91 91) u126 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,(R Z2563 u178 178)⟩,⟨⟨Z538,Z3491,Z538,Z538⟩,⟨(R u121 Z1261 121),Z4152,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1924 6),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z706 7),Z3937,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1424 u91 91),(R Z2191 u171 171),Z2814⟩,⟨⟨Z894,Z4007,Z894,Z894⟩,Z1562,(R (R (R Z2376 u106 106) u112 112) u126 126),(R u57 Z2915 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2920 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,(R Z4012 u126 126),Z902,Z902⟩,Z1575,Z2384⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3181 u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4081,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2570⟩,⟨⟨Z554,Z3553,Z554,Z554⟩,⟨(R Z1291 u154 154),Z4157,(R Z1291 u154 154),(R Z1291 u154 154)⟩,(R u70 Z1944 70),Z2686⟩,⟨⟨(R u71 Z723 71),Z3944,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u157 157),Z2197,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2949 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z4029,Z952,Z952⟩,(R (R Z1611 u64 64) u160 160),Z2420⟩,⟨⟨(R u65 Z411 65),(R (R Z3260 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z4098,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,Z2604⟩,⟨⟨Z578,Z3794,Z578,Z578⟩,(R Z1320 u122 122),(R u71 Z1994 71),Z2732⟩,⟨⟨Z761,Z3962,Z761,Z761⟩,(R Z1480 u125 125),Z2226,Z2841⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3014 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z988,(R Z4046 u126 126),Z988,Z988⟩,Z1629,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z469 u106 106),Z3327,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1187,Z4125,Z1187,Z1187⟩,(R u100 Z1841 100),Z2636⟩,⟨⟨(R Z630 u69 69),Z3908,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1381,(R u100 Z2049 100),Z2762⟩,⟨⟨(R u65 Z832 65),Z3978,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1509,Z2303,Z2862⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3102 u122 122) u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,(R Z4063 u91 91),Z1037,Z1037⟩,(R u65 Z1673 65),(R u121 Z2523 121)⟩,⟨⟨Z507,Z3388,Z507,Z507⟩,⟨(R u57 Z1223 57),(R Z4141 u112 112),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,Z2660⟩,⟨⟨(R u70 Z676 70),Z3926,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,Z2126,(R Z2800 u126 126)⟩,⟨⟨Z872,Z3996,Z872,Z872⟩,Z1541,Z2330,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2924 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4016,Z913,Z913⟩,(R Z1583 u91 91),Z2388⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3211,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,Z2580⟩,⟨⟨Z558,Z3632,Z558,Z558⟩,⟨(R Z1295 u154 154),Z4161,(R Z1295 u154 154),(R Z1295 u154 154)⟩,(R u70 Z1950 70),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z730 71),Z3948,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,Z2203,Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2953 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u148 148),(R Z4033 u91 91),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1616,Z2425⟩,⟨⟨Z425,Z3297,Z425,Z425⟩,⟨(R u71 Z1152 71),(R Z4113 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1827 100),Z2613⟩,⟨⟨Z607,Z3825,Z607,Z607⟩,Z1339,(R u71 Z2002 71),Z2742⟩,⟨⟨(R Z787 u112 112),Z3966,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1486,Z2233,Z2846⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3074 u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z4050,Z995,Z995⟩,Z1633,Z2488⟩,⟨⟨Z474,Z3353,Z474,Z474⟩,⟨Z1196,Z4129,Z1196,Z1196⟩,(R u100 Z1849 100),Z2643⟩,⟨⟨(R u6 Z644 6),Z3912,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,(R u57 Z2070 57),Z2767⟩,⟨⟨Z840,Z3982,Z840,Z840⟩,Z1518,Z2309,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z3110 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,(R Z4068 u91 91),Z1045,Z1045⟩,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨(R Z525 u91 91),Z3427,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1231 57),(R (R Z4145 u112 112) u126 126),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1902 u69 69),Z2674⟩,⟨⟨Z686,Z3930,Z686,Z686⟩,Z1417,(R Z2140 u170 170),(R Z2805 u126 126)⟩,⟨⟨Z878,(R Z4000 u112 112),Z878,Z878⟩,Z1546,Z2340,Z2906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2928 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,(R Z4021 u106 106),Z928,Z928⟩,Z1587,Z2393⟩,⟨⟨(R Z391 u137 137),(R (R Z3236 u64 64) u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1116 7),Z4089,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1773 100),(R Z2589 u122 122)⟩,⟨⟨Z564,Z3651,Z564,Z564⟩,⟨Z1306,(R Z4165 u126 126),Z1306,Z1306⟩,(R u7 Z1965 7),Z2695⟩,⟨⟨Z745,Z3952,Z745,Z745⟩,Z1466,Z2214,Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3000 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4038,Z978,Z978⟩,Z1621,(R Z2431 u112 112)⟩,⟨⟨Z437,(R (R Z3313 u112 112) u126 126),Z437,Z437⟩,⟨Z1158,(R Z4117 u106 106),Z1158,Z1158⟩,(R u100 Z1832 100),(R Z2618 u179 179)⟩,⟨⟨Z613,Z3872,Z613,Z613⟩,(R Z1347 u155 155),Z2011,(R Z2750 u125 125)⟩,⟨⟨Z792,Z3970,Z792,Z792⟩,Z1492,Z2242,Z2853⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3078 u64 64) u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,(R Z4055 u112 112),Z1001,Z1001⟩,Z1637,(R u57 Z2499 57)⟩,⟨⟨Z484,Z3375,Z484,Z484⟩,⟨Z1204,Z4133,Z1204,Z1204⟩,Z1879,Z2647⟩,⟨⟨(R u6 Z653 6),(R Z3918 u106 106),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,(R u57 Z2078 57),Z2776⟩,⟨⟨Z852,(R Z3986 u91 91),Z852,Z852⟩,(R Z1531 u126 126),Z2317,Z2887⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3117 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),(R Z4072 u91 91),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1687,Z2553⟩,⟨⟨Z529,Z3475,Z529,Z529⟩,⟨(R u121 Z1251 121),Z4149,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u7 Z701 7),Z3934,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,Z2170,Z2811⟩,⟨⟨Z886,Z4004,Z886,Z886⟩,Z1552,Z2345,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z948 u91 91),Z4025,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1599,Z2399⟩,⟨⟨(R u65 Z403 65),Z3247,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1129 7),(R Z4094 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1778 100),Z2594⟩,⟨⟨Z574,Z3691,Z574,Z574⟩,Z1316,(R u7 Z1978 7),(R Z2722 u181 181)⟩,⟨⟨Z752,(R Z3958 u106 106),Z752,Z752⟩,(R Z1476 u125 125),(R Z2221 u123 123),Z2837⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z3010 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z982,Z4042,Z982,Z982⟩,Z1625,Z2440⟩,⟨⟨Z450,Z3318,Z450,Z450⟩,⟨Z1174,(R (R Z4121 u106 106) u126 126),Z1174,Z1174⟩,(R u100 Z1837 100),Z2626⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,Z1377,(R Z2034 u36 36),Z2754⟩,⟨⟨(R u65 Z824 65),Z3974,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R u100 Z2269 100),Z2857⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3098,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4059,Z1022,Z1022⟩,(R u1 Z1644 1),(R u57 Z2506 57)⟩,⟨⟨Z495,Z3382,Z495,Z495⟩,⟨Z1213,Z4137,Z1213,Z1213⟩,Z1884,Z2652⟩,⟨⟨(R u70 Z668 70),Z3922,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1393,(R u121 Z2107 121),Z2785⟩,⟨⟨Z860,Z3990,Z860,Z860⟩,Z1535,(R Z2326 u125 125),Z2892⟩⟩,⟨⟨⟨Z315,(R u57 Z3124 57),Z315,Z315⟩,⟨(R u70 Z1086 70),(R Z4076 u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,(R Z2564 u178 178)⟩,⟨⟨(R Z550 u140 140),Z3495,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R Z1263 u91 91),Z4153,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1425 u91 91),(R Z2193 u171 171),Z2815⟩,⟨⟨Z895,Z4008,Z895,Z895⟩,Z1563,(R (R (R Z2378 u106 106) u112 112) u126 126),(R u57 Z2916 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
