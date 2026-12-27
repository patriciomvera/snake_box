import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138554169589866) (lf 286739) (lf 286739)) (lf 33539064487963) (lf 136904298930389) (lf 17249018097)) (node (lf 10330573028833030750216) (lf 1153025970829394080) (lf 123710025195679) (lf 3440955)) (node (lf 29139809902627) (lf 12175328513094859710530) (lf 1925227) (lf 3539321)) (node (lf 16040452263) (lf 1080978823360118984) (lf 1153054011731837136) (lf 1523770))) (node (node (lf 385055) (lf 11658617006051033448476) (lf 68725987057755) (lf 3227913)) (node (lf 6241361941) (lf 55531042021443) (lf 12986944728738600517664) (lf 3211601)) (node (lf 96218610196643) (lf 5436448837) (lf 68726792478765) (lf 3539327)) (node (lf 3691405347) (lf 12544200349672429617172) (lf 140754200232120) (lf 139651399532616))) (node (node (lf 3556941843) (lf 69823216705583) (lf 123709890977997) (lf 3408153)) (node (lf 2080595991) (lf 1026937276964839618) (lf 9445746397715736690848) (lf 3277149)) (node (lf 828759099802157192) (lf 6376005711) (lf 132507057823917) (lf 100067638165556)) (node (lf 11437260579666835947558) (lf 122060287959190) (lf 208915598770268) (lf 131955757547606))) (node (node (lf 3691241495) (lf 140200551833759) (lf 1826911) (lf 3244331)) (node (lf 6509830175) (lf 5436416069) (lf 15839568068) (lf 3342701)) (node (lf 12685025453) (lf 8781650092566125297862) (lf 140203907735759) (lf 116560447045686)) (node (lf 66524279119913) (lf 66526963769429) (lf 17249067199) (lf 136354475212896)))) (node (node (node (node (lf 1597587) (lf 139654083887216) (lf 1597587) (lf 1597587)) (lf 11584834534455804051482) (lf 1117015867454570696) (lf 3162371)) (node (lf 50031738707987) (lf 4765294659) (lf 140202833862863) (lf 3277119)) (node (lf 55528894341157) (lf 129206375243971) (lf 61030076801099) (lf 3391869)) (node (lf 11879702697) (lf 5704933443) (lf 1153054011731607728) (lf 138550948364346))) (node (node (lf 1695903) (lf 12685107357) (lf 68725718605901) (lf 3260685)) (node (lf 14832345243) (lf 11953940565911115702338) (lf 141302345490653) (lf 3490133)) (node (lf 95668787273890) (lf 7315628109) (lf 68726792429645) (lf 109962437656616)) (node (lf 11363464596172608782356) (lf 120960776315028) (lf 2089213) (lf 125358553464916))) (node (node (lf 5704491029) (lf 11732412989545260630046) (lf 121510733455517) (lf 3162395)) (node (lf 6375596055) (lf 47834058006599) (lf 6778806307) (lf 3375457)) (node (lf 837765199746654370) (lf 6375989319) (lf 139104127590573) (lf 117659824472116)) (node (lf 104465954168998) (lf 1777753) (lf 17249050861) (lf 123159932829786))) (node (node (lf 118208171532435) (lf 12819308721) (lf 69825498701903) (lf 3391797)) (node (lf 15100813471) (lf 119311039013061) (lf 129757741613220) (lf 3482023)) (node (lf 1433647) (lf 53331750395977) (lf 1080995317913600174) (lf 125356540198966)) (node (lf 101717107974313) (lf 8120901717) (lf 141304358969569) (lf 128658162139236)))) (node (node (node (lf 145140367032329) (lf 1548349) (lf 51133398278171) (lf 3227907)) (node (lf 837756402579759250) (lf 5570617411) (lf 140202699579599) (lf 3227973)) (node (lf 125906229436579) (lf 129207314800843) (lf 13355938164155175485482) (lf 3506557)) (node (lf 16174686381) (lf 5839151123) (lf 679987) (lf 119860189937736))) (node (node (lf 1812127763) (lf 12685058205) (lf 53332555767837) (lf 3211535)) (node (lf 12684861589) (lf 125907840311491) (lf 123710025113761) (lf 3424599)) (node (lf 2751782949) (lf 15906513101) (lf 139104396091627) (lf 123156577386536)) (node (lf 101716973625493) (lf 1761367) (lf 2089195) (lf 136353669906516))) (node (node (lf 117108525670547) (lf 17114325179) (lf 139103322218701) (lf 3178785)) (node (lf 12819112095) (lf 118211393167559) (lf 1876069) (lf 3514795)) (node (lf 3020251173) (lf 14027448519) (lf 69826572574827) (lf 1474612)) (node (lf 104465886920854) (lf 5973401685) (lf 2089087) (lf 131956025983066))) (node (node (lf 117658348609682) (lf 12685090993) (lf 69825364451407) (lf 3522869)) (node (lf 6644080675) (lf 972888033719779464) (lf 8121000009) (lf 3506547)) (node (lf 7449468967) (lf 123709085573321) (lf 62129856946257) (lf 136351656640566)) (node (lf 136901614297257) (lf 8120901705) (lf 17249067233) (lf 139653278580836)))) (node (node (node (lf 1417373) (lf 68723570860077) (lf 999920078253801626) (lf 3449251)) (node (lf 6241361947) (lf 13624729795) (lf 53332690051153) (lf 3162443)) (node (lf 125906229502117) (lf 5436448843) (lf 62129722712165) (lf 3408255)) (node (lf 3959857203) (lf 51132995624981) (lf 206716306915384) (lf 128656283091016))) (node (node (lf 10403094675) (lf 139100905971885) (lf 68725718556701) (lf 3326223)) (node (lf 2214846491) (lf 125908377215173) (lf 123709890896033) (lf 3391835)) (node (lf 101716705222821) (lf 8707854109071898132676) (lf 130307900350669) (lf 131952670539816)) (node (lf 101167217803412) (lf 12617996333166656798742) (lf 1925307) (lf 123159664394326))) (node (node (lf 116558702747794) (lf 17114325167) (lf 9298167940976811344076) (lf 3227941)) (node (lf 12819095703) (lf 1646665) (lf 7315693637) (lf 3359083)) (node (lf 7315365933) (lf 16040714443) (lf 69826438324271) (lf 138550545711156)) (node (lf 3825655849) (lf 66526426882121) (lf 210015244501054) (lf 125359358771296))) (node (node (lf 5973155861) (lf 12416589985) (lf 105784551419033653416149022) (lf 3506487)) (node (lf 11208532131) (lf 58829979623499) (lf 8121098281) (lf 3408249)) (node (lf 12819243183) (lf 132505178579145) (lf 132507192107185) (lf 116560715481146)) (node (lf 16711622825) (lf 123709622509769) (lf 141304224686305) (lf 2064508))))) (node (node (node (node (node (lf 548883) (lf 139653681234026) (lf 548883) (lf 548883)) (lf 34638576115755) (lf 136903762026697) (lf 17249018081)) (node (lf 10330573028833030733832) (lf 1153025970560958624) (lf 123710025162959) (lf 3506491)) (node (lf 55528894275619) (lf 113813212455107) (lf 59930565173323) (lf 3187075)) (node (lf 16040583343) (lf 1080987069898670284) (lf 1153054011731837104) (lf 128655343566906))) (node (node (lf 647199) (lf 11658900734477227884572) (lf 53332555816989) (lf 3178765)) (node (lf 6241624093) (lf 55531042054213) (lf 12986944728738332016672) (lf 3375445)) (node (lf 100616656707747) (lf 7315529805) (lf 68727060930661) (lf 98967321215016)) (node (lf 3959840803) (lf 121510599237829) (lf 16711876792) (lf 117661971955796))) (node (node (lf 5704425491) (lf 69823216705567) (lf 123709890977949) (lf 3424537)) (node (lf 4228112411) (lf 1630279) (lf 9445746396616225063072) (lf 3342685)) (node (lf 58827831861283) (lf 7449747535) (lf 139104396091597) (lf 102266661453876)) (node (lf 11437260579666835947542) (lf 118761685827734) (lf 208915598770236) (lf 136353804124246))) (node (node (lf 5838725143) (lf 9371806279240076607646) (lf 53332690034775) (lf 3260715)) (node (lf 6509830173) (lf 44535120437257) (lf 15839568036) (lf 3285391)) (node (lf 15906250925) (lf 1712209) (lf 140203907735727) (lf 117659958689846)) (node (lf 8120639541) (lf 6510288981) (lf 17114718431) (lf 138553498501216)))) (node (node (node (node (lf 1597603) (lf 138555109113976) (lf 1597603) (lf 1597603)) (lf 11584825526706189451290) (lf 1117015867454554312) (lf 3187075)) (node (lf 10404224882845128286226) (lf 5033730115) (lf 140202833862815) (lf 3350935)) (node (lf 10773348923201055662114) (lf 129207314784459) (lf 13355938164705535475786) (lf 3416479)) (node (lf 132503030849705) (lf 5704933395) (lf 1153054011597390000) (lf 139650460008506))) (node (node (lf 1695919) (lf 103916399665325) (lf 68725718605853) (lf 3293453)) (node (lf 10805813397) (lf 117111478853827) (lf 123710025212065) (lf 3539285)) (node (lf 100066833784994) (lf 15906480331) (lf 68726792429613) (lf 116559507521576)) (node (lf 11363446580124630417428) (lf 118761551593620) (lf 2072811) (lf 1736788))) (node (node (lf 5704687637) (lf 12819325111) (lf 123709890928845) (lf 3195163)) (node (lf 6375858207) (lf 1468216364308684866) (lf 7181459523) (lf 3408225)) (node (lf 1053937981860438178) (lf 7449731143) (lf 9298240007368015970476) (lf 119858847760436)) (node (lf 104465954168982) (lf 53332287348821) (lf 16980484285) (lf 125358956118106))) (node (node (lf 118209782145171) (lf 12819308705) (lf 69825498701855) (lf 3424565)) (node (lf 15100813469) (lf 972891882211819716) (lf 8121098341) (lf 3359091)) (node (lf 4228243499) (lf 62128917192781) (lf 1144045712696787118) (lf 1490998)) (node (lf 136901614297269) (lf 66526963769417) (lf 17249067257) (lf 131956697071716)))) (node (node (node (lf 1376393) (lf 33539064504365) (lf 12765570287955625001034) (lf 3326211)) (node (lf 981871590655615122) (lf 6644359235) (lf 140202699579551) (lf 3342661)) (node (lf 99517413531813) (lf 1053962173398221003) (lf 15906726091) (lf 3539325)) (node (lf 16174686377) (lf 6107586627) (lf 203416228479026) (lf 123158724870216))) (node (node (lf 3422740499) (lf 16980091061) (lf 68725987057741) (lf 3244303)) (node (lf 14832345237) (lf 125908377182403) (lf 141302345490593) (lf 3490135)) (node (lf 2751782921) (lf 14832738501) (lf 132507057873101) (lf 125355600674856)) (node (lf 103915996881045) (lf 12617996333166656897094) (lf 2089179) (lf 138552693194836))) (node (node (lf 117110136283283) (lf 12819292335) (lf 139103322218653) (lf 3277089)) (node (lf 14966595743) (lf 118211393151171) (lf 7315693667) (lf 3228003)) (node (lf 7315234859) (lf 14966989007) (lf 69826572574799) (lf 128654940913716)) (node (lf 1515577) (lf 53332287348809) (lf 69826438225983) (lf 136354072559706))) (node (node (lf 2214780949) (lf 12685090977) (lf 69825364451359) (lf 3359031)) (node (lf 2886000675) (lf 972891882211819656) (lf 8120999977) (lf 3539315)) (node (lf 7449600047) (lf 132505178595529) (lf 7584211025) (lf 138550679928886)) (node (lf 12416622761) (lf 123709622509781) (lf 141304224751857) (lf 1917034)))) (node (node (node (lf 1679517) (lf 68723570860061) (lf 1810525) (lf 3514795)) (node (lf 2214830101) (lf 111063963566275) (lf 53332690051105) (lf 3195211)) (node (lf 810742502202319010) (lf 5167996997) (lf 68727060930667) (lf 3441023)) (node (lf 3557187619) (lf 12544200349672429731908) (lf 141303956054201) (lf 131954818023496))) (node (node (lf 10403111059) (lf 9298010295745849426076) (lf 105180088500219139439820828) (lf 3227927)) (node (lf 2214846487) (lf 125908377247941) (lf 9445746397716005191888) (lf 3440987)) (node (lf 6789194545579406164104) (lf 1695823) (lf 130307900350637) (lf 136350717116456)) (node (lf 103366241058964) (lf 122610110881943) (lf 1794235) (lf 125358687682646))) (node (node (lf 1237015) (lf 17114325151) (lf 9298167940976811344028) (lf 3309861)) (node (lf 14966579351) (lf 44535120453701) (lf 7315693605) (lf 3391851)) (node (lf 11611234469) (lf 14966972615) (lf 13503521126143666798638) (lf 139650057355316)) (node (lf 66524279136297) (lf 5973401673) (lf 1720444884026638398) (lf 1835104))) (node (node (lf 10330573015638220111880) (lf 855787295642878112) (lf 123710025195735) (lf 3522871)) (node (lf 11476967587) (lf 58829979639883) (lf 7583899689) (lf 3424633)) (node (lf 16040468655) (lf 132506252353741) (lf 132507191877809) (lf 117660227125306)) (node (lf 1531963) (lf 136904298930391) (lf 17249050865) (lf 2080894))))) (node (node (node (node (node (lf 141841429446674) (lf 136355548954736) (lf 141841429446674) (lf 141841429446674)) (lf 34638576115739) (lf 136904298930377) (lf 17248952545)) (node (lf 1269787) (lf 1153024871049330848) (lf 140202833862871) (lf 3522875)) (node (lf 29140078370853) (lf 120410416455883) (lf 59930565173291) (lf 3219847)) (node (lf 8781505959783715651750) (lf 5839167571) (lf 1085498367919390896) (lf 131953878499386))) (node (node (lf 148439304618014) (lf 12685107381) (lf 68725718605909) (lf 3195149)) (node (lf 10805813403) (lf 55531042086981) (lf 12986944727638820388896) (lf 3391829)) (node (lf 100617059377319) (lf 6241755205) (lf 68727060930637) (lf 100066832859176)) (node (lf 1482805) (lf 121510330671253) (lf 140754200232120) (lf 119860995244116))) (node (node (lf 46732801122323) (lf 69823216672815) (lf 121510733455565) (lf 3490073)) (node (lf 6375596059) (lf 43435608825923) (lf 7181475939) (lf 3318163)) (node (lf 10994520702001000833058) (lf 6375989323) (lf 139104396091565) (lf 109963242962996)) (node (lf 11437233557518980268054) (lf 999917878962077846) (lf 208915598639164) (lf 138552827412566))) (node (node (lf 5838921751) (lf 12819341489) (lf 69825498701915) (lf 3309867)) (node (lf 1297089471455674396) (lf 99135164195684672269221896) (lf 15369535652) (lf 3309935)) (node (lf 15906218149) (lf 53331750412361) (lf 1144046262788374734) (lf 119858981978166)) (node (lf 8120639529) (lf 66526426865737) (lf 1153061708313116862) (lf 139653010145376)))) (node (node (node (node (lf 13020446866) (lf 139654620758136) (lf 13020446866) (lf 13020446866)) (lf 11584834533905444192282) (lf 1794139) (lf 3195139)) (node (lf 10404368998033204142098) (lf 5570601027) (lf 122610245099727) (lf 3547567)) (node (lf 99517145063587) (lf 120410416439491) (lf 13355938164705535475754) (lf 3441021)) (node (lf 16174686383) (lf 6107619411) (lf 811091) (lf 116561655005256))) (node (node (lf 13825851550) (lf 103916399665309) (lf 53332555767885) (lf 3326221)) (node (lf 12684894365) (lf 125907571876035) (lf 123710025179297) (lf 3359063)) (node (lf 100067236438178) (lf 14027432133) (lf 110016382146554406048989228) (lf 117659019165736)) (node (lf 11363464594523139899412) (lf 120960574849172) (lf 2072795) (lf 128657088397396))) (node (node (lf 46732801187861) (lf 12819325103) (lf 139103322218709) (lf 3244315)) (node (lf 10805829787) (lf 113812943986883) (lf 7181459491) (lf 3440993)) (node (lf 1053944578930204834) (lf 7449862223) (lf 9298226494919463764140) (lf 123157382692916)) (node (lf 101167352037526) (lf 48934106603593) (lf 16980353213) (lf 1785946))) (node (node (lf 118209782210711) (lf 17248542905) (lf 69825364451415) (lf 3473717)) (node (lf 123156108132508) (lf 7969930299079227113608) (lf 7584129097) (lf 3391859)) (node (lf 7449468971) (lf 62128917192777) (lf 1974385) (lf 128655075131446)) (node (lf 12416639145) (lf 6510288969) (lf 141304358904033) (lf 136354743648356)))) (node (node (node (lf 1638537) (lf 33539064504349) (lf 12765570287955625000986) (lf 3350935)) (node (lf 1946378261) (lf 6644392003) (lf 9371954918371161129118) (lf 3162439)) (node (lf 125905692598437) (lf 1053962173263995074) (lf 1071986469458493610) (lf 3359103)) (node (lf 1080961229026328744) (lf 6107586579) (lf 2039929) (lf 125357748158536))) (node (node (lf 5570256915) (lf 16980091053) (lf 68725987057693) (lf 3260687)) (node (lf 14832607389) (lf 117111747322053) (lf 123709890961617) (lf 3539287)) (node (lf 2751766537) (lf 15906480325) (lf 132507057873069) (lf 1376296)) (node (lf 103366442524836) (lf 12617996333166656897046) (lf 2089147) (lf 139652204838996))) (node (node (lf 117110136348821) (lf 12819292319) (lf 139103053717709) (lf 3522851)) (node (lf 10671579287) (lf 113263121064130) (lf 59930162520133) (lf 3260771)) (node (lf 4094009381) (lf 16040730831) (lf 69826572574767) (lf 131953475846196)) (node (lf 31339772813353) (lf 66526963769431) (lf 210015244632158) (lf 138553095848026))) (node (node (lf 3825393685) (lf 12685025441) (lf 69825364418639) (lf 3408183)) (node (lf 6644129827) (lf 972891882211803272) (lf 6778593321) (lf 3252619)) (node (lf 11879702699) (lf 132506252353743) (lf 13577312605488510795824) (lf 139650191573046)) (node (lf 16711622837) (lf 119311441764553) (lf 141304224751841) (lf 1966192)))) (node (node (node (lf 1679533) (lf 68723570810925) (lf 53332555817045) (lf 3547567)) (node (lf 4093911069) (lf 1613893) (lf 53332555735073) (lf 3342667)) (node (lf 1026915284316102818) (lf 6241755211) (lf 68726792478821) (lf 3473791)) (node (lf 3557187603) (lf 12544200349672429731860) (lf 17181909208) (lf 136352864600136))) (node (node (lf 84672462880915) (lf 1564735) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 4228128799) (lf 954875284611965122) (lf 9445746397716005191840) (lf 3490139)) (node (lf 828759099802173604) (lf 5436465227) (lf 139104396091621) (lf 138549740404776)) (node (lf 846777897163456660) (lf 119311441649815) (lf 1144052859522465978) (lf 1753174))) (node (node (lf 3691175955) (lf 105015911309487) (lf 9298167940976811278492) (lf 3162411)) (node (lf 14966841503) (lf 40136939708425) (lf 6778560549) (lf 3457387)) (node (lf 15906218155) (lf 16040714439) (lf 132507192090831) (lf 102266795671606)) (node (lf 8120639543) (lf 8120901719) (lf 1720444884026638398) (lf 128657893703776))) (node (node (lf 10330573028833030750228) (lf 1153025970829459632) (lf 123710025195727) (lf 3359035)) (node (lf 11476983971) (lf 58829979607107) (lf 8120770601) (lf 3449251)) (node (lf 11745452199) (lf 132506252353737) (lf 141303419347121) (lf 123157785346106)) (node (lf 34638710399019) (lf 136903762043081) (lf 17249050849) (lf 131957099724906))))) (node (node (node (node (node (lf 1335443) (lf 138554572243056) (lf 1335443) (lf 1335443)) (lf 11584834534455804051498) (lf 1117015867454570708) (lf 9482770506747171700960)) (node (lf 50031738724379) (lf 1597507) (lf 123710025162911) (lf 3277117)) (node (lf 55528894308389) (lf 120410282221763) (lf 59930564976683) (lf 3375485)) (node (lf 62125695672361) (lf 6107603027) (lf 9445818464107209818288) (lf 136351925076026))) (node (node (lf 1433759) (lf 12685107373) (lf 51133398294557) (lf 3244301)) (node (lf 10537361557) (lf 11953940561512800755778) (lf 123710025212113) (lf 3424597)) (node (lf 100617059360931) (lf 7315497029) (lf 68727060930605) (lf 102265856147496)) (node (lf 11363464596172608782372) (lf 120960776315076) (lf 140754200232120) (lf 123159530176596))) (node (node (lf 3557007381) (lf 69823216672799) (lf 139103053766869) (lf 3522841)) (node (lf 4228112407) (lf 47833655337027) (lf 6778806339) (lf 3342687)) (node (lf 10994736874783114616866) (lf 7449731147) (lf 139104127590605) (lf 116560312827956)) (node (lf 11437260579116744491030) (lf 122060220711062) (lf 1711436585126035516) (lf 139652339056726))) (node (node (lf 10256777044239291965458) (lf 12819341473) (lf 69825498701911) (lf 3375413)) (node (lf 10805829789) (lf 119310502125705) (lf 129757741613220) (lf 3457393)) (node (lf 15906349229) (lf 62128917192783) (lf 1144046262788374702) (lf 123157516910646)) (node (lf 12416639157) (lf 5973385289) (lf 141304358969585) (lf 1867876)))) (node (node (node (node (lf 4899282953) (lf 139654889193596) (lf 4899282953) (lf 4899282953)) (lf 855787295844155546) (lf 51133398278219) (lf 3219847)) (node (lf 87421711769747) (lf 6644342851) (lf 122610245099679) (lf 3178821)) (node (lf 99517413499043) (lf 129206509461699) (lf 13355929156955920744490) (lf 3473789)) (node (lf 11879686313) (lf 5839151171) (lf 811059) (lf 117661166649416))) (node (node (lf 1812111379) (lf 12685058221) (lf 68725987057749) (lf 3162383)) (node (lf 14832378013) (lf 117111747289283) (lf 141302345490641) (lf 3408215)) (node (lf 1384489) (lf 14832771277) (lf 132507057873125) (lf 119858042454056)) (node (lf 103916265447573) (lf 990910679573102740) (lf 2072763) (lf 131955623329876))) (node (node (lf 99516339626131) (lf 12819325087) (lf 123709890928797) (lf 3277083)) (node (lf 10805829783) (lf 118210990497987) (lf 13060772240729089523746) (lf 3490145)) (node (lf 1417261) (lf 100949364644900102929465414) (lf 1957999) (lf 125356405981236)) (node (lf 855785096552431766) (lf 66526426882133) (lf 1153060608667254972) (lf 128657491050586))) (node (node (lf 100066162565266) (lf 12819243169) (lf 52232909938719) (lf 3506485)) (node (lf 2885984291) (lf 936859236700815496) (lf 7584129065) (lf 3424627)) (node (lf 4228243495) (lf 12396716465226540220488) (lf 7584211053) (lf 131953610063926)) (node (lf 16711622839) (lf 8120967257) (lf 17249067249) (lf 138553766936676)))) (node (node (node (lf 147339658756124) (lf 68723570860085) (lf 12765570287405265141786) (lf 3416479)) (node (lf 4093878299) (lf 13356277955) (lf 1843297) (lf 3424585)) (node (lf 125906229469349) (lf 1679437) (lf 1941613) (lf 3383707)) (node (lf 3691421747) (lf 1744981) (lf 8120901689) (lf 1638472))) (node (node (lf 10134659219) (lf 16980091037) (lf 68725718556749) (lf 3293455)) (node (lf 8117414157133615939732) (lf 125907840344261) (lf 123709890961569) (lf 3359067)) (node (lf 97318121824421) (lf 15906611405) (lf 139104127639781) (lf 128654135607336)) (node (lf 103366442524820) (lf 12617969311018801217558) (lf 1925339) (lf 119861129461846))) (node (node (lf 98966516703378) (lf 17114325175) (lf 139103053717661) (lf 3178789)) (node (lf 14966579355) (lf 117661570228418) (lf 59930162520101) (lf 3309929)) (node (lf 7315234853) (lf 13893198023) (lf 69826438324303) (lf 136351522422836)) (node (lf 3825655861) (lf 6510288983) (lf 210015244632126) (lf 139652607492186))) (node (node (lf 3825475607) (lf 17248526513) (lf 69825364418591) (lf 3424567)) (node (lf 87650737709102135901454371) (lf 58829040083011) (lf 8121098313) (lf 3375481)) (node (lf 11879702695) (lf 123709085556937) (lf 132507192107217) (lf 109963645616186)) (node (lf 136901614280873) (lf 136903762043093) (lf 17249050873) (lf 2031736)))) (node (node (node (lf 13691617436) (lf 68723570810909) (lf 53332555817037) (lf 3383707)) (node (lf 4093878293) (lf 46734412128323) (lf 12986944728738600517712) (lf 3457359)) (node (lf 30239321546787) (lf 7315497035) (lf 68726792478797) (lf 3506559)) (node (lf 3959873587) (lf 12544182333624451366932) (lf 17181909176) (lf 138551887888456))) (node (node (lf 1220629) (lf 69823216705591) (lf 123709890978005) (lf 3375385)) (node (lf 6375612447) (lf 1026932878649893058) (lf 9445746397716005126304) (lf 3178845)) (node (lf 828755251310133384) (lf 5436465223) (lf 132507057823949) (lf 139649252048936)) (node (lf 1499191) (lf 122060287959238) (lf 2072701) (lf 128657222615126))) (node (node (lf 5838659603) (lf 105015911309471) (lf 9298154428528259072156) (lf 3195179)) (node (lf 1318945) (lf 4899528713) (lf 130307497435301) (lf 3309933)) (node (lf 11879686309) (lf 16040845519) (lf 132507192090799) (lf 109963377180726)) (node (lf 3825639465) (lf 53332287332425) (lf 17249067231) (lf 131956428636256))) (node (node (lf 10330573028832359645192) (lf 1153025970829459616) (lf 140202833862875) (lf 3391803)) (node (lf 1351717) (lf 12175256455500821782594) (lf 1621361844068057160) (lf 3506553)) (node (lf 12819226791) (lf 1008921229322191048) (lf 132507057660081) (lf 125356808634426)) (node (lf 34638710399003) (lf 123709622493385) (lf 141303956250849) (lf 136355146301546))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd542c5499783ae20d24cac1f910a51b7637486dc8e131c242cc49898c32166236dc879123119ae37e866a8c631c2c36d4625931a155c01286310e0a18944c485210a3e005a4c9c2ad05351c2638486f893230e343d1407d808201f24c7c5330a6a007a317c62f004905760ae814a931b10d44c5c21f0b8926262e185c1043e08742198016838305cc0b881c0930f091c4c2c46b0bb1011e023821f0351028605081a88c57005c362862a930711b41c683b29303146c2e1497f88421e924bec91d11ca25324bdc0eb0501183630680048d231bd4348497988421702384c70b0e12170a4bbc32b0a9525d615684e0819b0b3c1df40a5819a02940764973883625322d2c6030b4925c61ee87a2861f0c3c14d496f871a1e924b6c60506fa16224b5c22510cd25a615b84e091b7150446d46958e061a524b3c19f047e08224b2c70d0d9a10d42e2809d0941258e22b8455003d25862288453003d257e1e5892092bb06e40da80b100b11bb6376859292b7167c0fb88f70fcd062e0c585630b1124961ef8387124925660cc81970eb9255e1fb83a8924f13143f94915922a249c356462f8e0618ba4aac593124e0eca4a9c199034d2546039891a929f1704463839a8d4f1bf435346438dfa190a498c5eb0b411a5e37e86968cf71a3433d48e987a624c2373c6e90dcd21c6474839a8d531aa443881a890b7216c2ea46338c660092364c6c909411b3e36886ce929b146c2e0494b81fe13924a4c2b309c1251e1c686ac928b145c2714943842e171230bc6170e1217024a0c8e50b8924fe2e0893d91ca175249dc8970d950216042841492730fdc2ce493787fa168a49ac04b035524ce1ef893186da127a497c71b0cef1bf433b492d87d224ae025887f90fe0e72494c6b30da219e2493c6af0e161bb2356c0650769187e35180650c3e1ab41da491f923e06a2492c2a30735248e2a7858492430e141cd491f8d12199a48ec5510ba9246e1c2839c9233119c2ea4673871e182231fc6730e2e18fa48bc51d0b8524560cf859285bb0edc16e807e8c1b1c14306482f905e0092489c5110a1a0c7c17f4911808e06a2452c04b1149188e3118016903b22642cc46fb903a1bea487c385121b012c1ce460b83c61662304c60b0c11242e11e82110501242628e85c08dcb095c141455b804a156c31b86c50dc9241e17e82f910591a66381869891970dec465487b846e21ea482c331065a1382481c1ed039124060758453097923fe19b801f08a6153215ec333057923f647e879307f61e3a47ec3fd080a1ee2160c333058123e647c88fd0e5213bc3ca48fd89f613b439948fb8e6a1e5c27d87f491f323e43f5408383be003c04148f98f3613d439c48f78f2e13d439a48f588ca1f4a479c233036d23c624184ba91df064c13e417b8b1605ec2c048ed8a2e1382475c23f118123a643786f891cf1704472c8690e0d216e42b83b28d631bf435846898e2e1ab2124c025049218d4371868886870df442d434186820d0a455c1f3115519c60f9867091c708940da46c783e6064c13d46398d8e185601286150c71238610b820891bf08f40e546a58d4a1c2c36548dd852e0b5246dc53f003d23660f785a291af07c42d148d58792168a469c53d11a30ae427048cf8a861514055801e919b150c2c548cb8a7e162a45dc5431175232612b88829037206c33548c790361a9a462c1d30b3d230e12581ca9183119c2ec46c990d21b2245fc17f00590d0e1a185d4917b07d42d046698e1619a245dc545003d22e60fc85a28c8b1b4432248b78572139245ac2b5074d186630c86fa8c931c0c32448b3879216721a6c5d9069a175a458c025011a18c4325c7050c9522be20185a2915b0ecc1a585d48e2b1bdc236861f0e2a1762455c193050522a60f5859e914f045c27148a5870a0e7a451c1eb039522862c986670e2e1baa157c2af074d227e2a4801e913b199c30f87150ba903ee07d814a913707e42cf48998df2225e3858708912b0fec449c6030b3922461fb85a2911f07ac2d1488d8bd6167a445c1f50b3d22261fe859c910f17a42ce488588ca1762441c1e7039519c60c982848c3b1874338487f90fe1a92440c66910ff185c43ec6f90b3121ee11a801e90f321ac2cc461b8c361aa243bc5f70b4121d60d588738d5221c6368866e90df1c2c352486d83ee168a435c6f710d31c5c38a4867822e06d2432c4210b89218e200859c90c317dc42fc1ef0b3d2176103867d8c3e19f242dc2b905e92166201859c90af1ac437e871a90ab07d4429c6010b3d21461fa83c2909f17c41fc8485098120ee41d8668909b07ac0e6484b8bfe1672331c6e30cc521260cc8217034d211e02983a8908b0fdc1e048438d321c0c347484189ca138c19a8541003d20fe27284e3066a0af241ec4c50a3a142a36cc7170db120ee38586f89073012c3a64837809606a241ac065038520c641886ac9067185c33481a89063187c351482b800a0424415482f8c62183e00b860f0c4918263048004905b0014415c0170c121c0c31148298dee209e38b8672904b08fc2eb4823861a0a6a410c005004a18343828630903f18c4012481d8b82206e30c870c90330ae440bc11709c920561ea83d90f2513ae3fb87e709d61fd2409c7bb07aa1f62408c81110261e8c1ea87a690270f841e787b890231ec43e183cb0fc1) (ReplayFast.packedGroup 6 0x105e39a841705b6276c49c87f693b713cc3f349d989e613f43ca44178fb6105c3fd89d388ca1f3239ec4cb07261ae220bc7fb0fb61cf43fc84170ea127361b4849e8a9303fc2714417939a0f240cc87f70e6a105c1f581e10e361e5c33582b9074e0eac4b1803f0a9206ac07f84e8939b105c38d86190fee275c39a49bf920a0dfa20bc5d50a9e105c29e85810b0606444b18905137b21ec2e7492b842604140d3473d92720b6a347c1ef0ebd105e4e6891d0fe90b6e4d3868f09a2105c16d87b30faa1f8c3ac87c50e7a203c1c2841d0796066440986f50ee6217c495880a90270f2c1c2871b0e3e1a9c35889bd0c6d204642f877285b713444d3881310220b6c40687e50e7e1f1c3da87d7137e1d6a16dc81310220b6c3d187c30e5a1edc3a487b9070e1074495c1e112550b6e3a889a7102620442d587cd0fb6066426889d3071a1c6c38f86a70d62186431b86cf076627642cc81e105b61caa4ecc2db0f61275e0f0859893a717542a787f3123a1fdc3d587350fea078420e853d0b0216641b186ff13571b3c24f42db883a0b6a409c7fb0f7a269c40987470e9a1d2c1c283cb083a274c38d871f0d4e1ac436789aa93ab01cc25049d38dea217c3a048139026272e3d583cb0fb5204e3e688130fb5272642f87669027269c409869f0e3e271a409c38d09a20ecc0cc87ab083a204c4e3c6f510be1daa4e2c8570ba922ce20e839c90271c6c38f86a70c6e1b3c16d44178d1e105c3fc88130ff5107e07f841e902722cc4d387bd10261f324e0c23f0385234e0f785a690271cd440989cc902b1ab43b7481390261fd429e84e10576167443d83a30b9d204e1c6891d0e361ac41d982c309f61e5c20182b900260bc220fc53d09c5105e34784d1134e105c3ea87e30eb2202c3e2873d101e0e340cc81e107aa166437c86f70cd21adc35c8869083d105e20b87230eae204c27c8754902714f427082b909fa1d1220bc4170ff51ace15c87a0882f1ef439a89a71382105c38d86190d661f840f0859909f2205446987de8d671c6c30c87f703c20f542cc462d85660a6a20bc8130d6e19a426887f70f9a176412082430baa163420f85ab0fba132c26685090aae105c31980890c21107e0f085d90482090c2ea858d07aa166437b868907660ed4149834b083e18cc08086b30c59270639a819910261ae44dac38d0f99204e37c87f703c216641ea87da8d1f1a3c3f346b38c2214244e2468f934e1acc34787d50fc61d6440587c50e7a203c1c683d51026041c4e5468f8d1e26d43e1468f8d1e271c4e489c093a3090c120882e93931cd40cc838d0c6a1bdc3fb881383c2204a4e3c9c7134e13144e889c9139f16ac3e749c9898a27242d5873693971be437b86690d6e1a2443483b3076a107c2ec49c9898a272c0f083d5102621ac4e449cb8b561ffa4e4c107098a16342d585d90ffe078440986f90dee19a435b86890766107c1da49c783321cc43e487e1071a078440985ab0df21f7426286b88d67269c3de87cd138e1aca4dcc19f1371271e1eb87da8d671f6c359875092ab022441646b38e6a1acc0cc838d12aa195435c869f0e3217644e349558ff213144e8838d11821c6c35884c510be1ab44e546b3820e06641c689cf0c6a195435c89550cce1a7c3598719076a107c4e3c38d10be108e3568774883f031c12085d5069618bc20f89c90829107e211841f0c46084c4e349cf939e1fe24e8c5ab1005273e26289cd8b561fca4e5c5ab0ed927260ff89c783be254a4e2c031082d270e0e985a093831cbc27987d2937f07840cc8385083a166437c86f70dfe21bc35c8689137b1b3c1d982db85b6127a347c72309e61d5a19fc4f30e69001615380050d250b6e149833f07360b6c19082a70d1e1a5416549bb90be1da24dcc6b90e3126de42f8764936b13cc39649b38e96118c3a449b189e61dfa4d7c64b103d26b611b88ba93570e742508073076926a61c683b4934f269c4d487c908da1ee24d4c46508ce1eda4d3c7e50f8e118c3eb49a58fc210843e949a38922124c01648138b32204c279873107aa1cb21b3c36b06ce20ba3f5c055046206da38bc06507711c2e0ee81e50e491c1639883eb0e511c0e3f284210fad1bf637a876f123a1db2378c6f10ffa14743f546f5847e1762379c6f307e20fbc3c946f38fc20fb43ce46c58dc61b12378c51b0a461fa2377c3ef0fb11bb63ec84210f951bae03287648dd31edc21087b88dc70fbc1ee87b88dab0eac05983a68da701ac0e546d192861704291874e8d8b1f841eb87c28d7b085c291868b1036170a345c1071091005e3458016800b1a2c00240258d8a0092267c6e3099d18a637186288c271b8c309462d8dea18b2308c6f50c21196637a86588c771bd431d46218dea188234dc7050d35197e382865e8cbb1c0c32e46378dfa18da35cc70b0dd91ade38586b88cff1c2c33f46358e2e18d2346c7170d6d03de34680f68d0b1a3434246478d1a191a359c6d10d791a7e36886b2869f1ba41a745938de6164a32ac6f10b2518de37785928c6b1bac2c944cf8daa133a316c6d3099d0d3e34f834e81ef195407b40258c6e0092314c6350049005e31680168c4f189c00b46138c52005a002c613000918463088004934313e43fb49018bfa24024cfc1f511c525ae0f9896a933b07743b0499b86be0d4c2c449998b06)) (q (ReplayFast.packedGroup 6 0xda621989cc869f10340f1807d8482090c0cc821707de166437c86f70dfe225c334867f10d219144a1898d0b86254c0d4843302ae010403e860f0c26188c31585d5103e193c32e86df0c4a154c046852d0416040c0a34067811201340ef82c5069e019a17bc3d707da0bda1a7c3c907ae0fb411f82f78f7a1684444868e80cf103424d8025842e066433581a90082011c4a981010d1624ac2ca82410486019c38787070e221b7433e88690d9e0a442ea802510ba188c105865d13b618ba012c241048610cc1a0849f004a0d9c1b486d709fd0a4612082430332085c23485d30c66207c308860f0cbe0bdc28f84cb0a15019e10b81990cd606a402080470d1624ac4a98241047e090c4a185c308662174311862b115a18bc36f846900ce082c34287210baa18942a9852c80cf19ac02384330c4618bc234865d0c2618f408086430d2e051c31b86250a0e0e3c14885d500ce1c741a7849d026a020234bc505028d126e20686810e1a1c6c172866f0c8a250c21982170b86263420689c700fb090411f8243033211a4233849b0c52207c327863d0c1e054c105808d13ee01f2172c70d13910b1610b819905ca1c3433581a9007e1a2c38886cf0e0e21a433e870f0dba186434b82c5140b0fbc5024a07857213a2502c3c90f621fb44f7c3ab05721bca4edc557028d0b160cc80470b32085c4a981010d1606640d4892b081a276c20d84330589276e12082430332085c1a080250c66207c36b860f0cbe147c4ed849f123a0da427f49db8ba6010430884cb05ee142a172c199042e250c4c6841b0866276c33586970c3206a401f82c507920fbc1d487b0858b06644958217035200fc307868b0482090c2cc87b10fda207c1d6829d05721e741b28041001e22b416282e493b7276c1f787f693b710344e4861d0e021c6c10b85c3128610cc4c68241048616644f785d50c4a276a4f7c241048611a440f860f0a42276e2db87fe93931c6c34089430866263412082430332085c4a9892b10ba0404307862b0416207c3328469028e18942ea49c385720e9a456c95312560404416488185660e9a42ec199125606a4309802f0c9e023203dc88113dd0136044804d0fca280439f404d811201ec02687da8c97066410b86290c5e193c32589430b8610dc21c8623107f24ac0a9885d0ccd192e0cc870d0e0e19ac33e864b041101362068199042e10bc4a1870d0e0e19ac33e88690412081c2eb85d902da11ac234863b009a0f24314864f1386192a026c42f12861c1c43485d908d211ac2eb8217033219f4103816d04121c3433586a7081a0e2c314881f0c9e023402681ad073a03bc1c4463b88d211ac21789430e1a186431d873b03c6273a31dc40d07c618ea325c199107e06a4022808c8c7710bc4a1870d0cd61a9c0cc8217103e192c1c5808d009a06b41ce810107110e2e1c5804507390a7e21789430e1a1a9c38886cf0e0e21a43358199042e254c41f892b03520404022829e80f7022411f89db00f62722171c475115901ee120823f0486103410b842f12861c3438387110d4e190c335867d10d21b3c50083e30e4a07bc0cc8341103e18cc325863b009624340d683a112360e2c1c4872d00ce03bc105808d126e038c39484a505c601ea4edca050e621cec21783e11286276c3864a0594021f6a501c1e10332085c37c86f7112e19a433f89430b8627bc4a9883f03520ca408080450732188c31386110c6a192432e84cb011a051c1054a0183be27fe21789430e1a19ac0cc8217106d0a7e14f834188d20d0214fc62f053e207a4fec4c50ea50a7e311829f0c19131e26484c70c1927ee23388b093f31f7c2a887dc93e327c4486838987120e2c30649f78062019a0a4c0fd029127d61c287c6914306ac26288a093e713f43d049ed85460e7a4f5c16d105d278e1f085990df221bc4f1428f851e1ae24f1c62f0c66207c31189f1053e18441c5804510fd0a7e1c4829f07350d061a0849e939f0f842cc494b898a1efa458c385076920fe0cc8215009a06a2069c0d305011aae0d4809504111436286831f0a21197e325865f028e082c017808c882f19ac30c81a90b3200fc1e483a8811302242d687f885b705b445840898ea202243ed41ff8aa22092044c41705b607fc39f87b50fae0e1c20e8089101a07841f085990df221bc4864105853a252a044c7b5083a0e1c39f8199139e1fc41f181df009621d4486808901fe1aac23086470b3a0ff43d0800f00fe016c272883f052e0f1a044c41d070e06641f18875121a040408286a310de1a3431a86cb082a104c24f808701120a5418c882c939f066408389ea83ff105c39a89e303c207fc232846b08d21e943ea83e10b321be437b886f0cd221a44e7881f0c6627b44f7890d13e310c4216860e93df0784495c199125527b63d281e103320e241c58611020224d20ffc73503c21eac1f085990dee21a40ff87cc93d313cc3d441ff83fe17624f1c9e313a627a24e7c2410bae15644e749e98f9a17644f481ff0f6127a62ec81ff13d11426284841283ff10741c3819903be012c48686a30d561a3430e841503fe06a24f5c1df10eb012c43a890c93d31bd44f3c85f0ec1278e4f187cc8c130e241c5860893cb13d43c849e38e361a9c3d589e1870e277e20e890c93bb0db41f6849e93b71864305490d87c624321cac3950c21) (q (ReplayFast.packedGroup 6 0x18ec335892b06ce18f421089431276127a2cdc2170332166c0f7865f0e361c6433588970352250c01f841b0751197e37a87650ed210844a1870d0e2219ac367884913ba03fc45b868e863306640ef849d042e1f4421086ab1286090c11f82410e1a1c1c388876f0cd61a3443486cf03de06a4424892b115e0104080879b07da0c62325c20b0202051a1a7c40d00fa009430082e5042e06640ef849d0c961c6c38c866b112e19fc42481a91256250c1a785c3020200fc020841b0866090c120895710ba188c105865d0d2e051c35c851b0f820e3c456464b80fa0b940128601081a197c37a876b0baa1a842a9891d0bb207bc46a864a8d431bd43b787c10d0707bc448465f8bb217541eb87f5123a154c325c63b0cd618f60ef8849020224ac10b819903520904121849d01120d9c251865f086626ac341463b8482090c0cc81df093a085c38689430b8618bc21985270c4513fe1c283b285cb0b943fc44a383be0bdc495860e85cb00942fb807c852b0d441c1407d80fa1cec39081df05290b1629784e0852b1f8439d821703320b9414a87b10d4210bc4a187070cfa21a410482070bae0b142ec42e58fc21cec10b819909461f4c4d286ab1286090c120870d0e0e1c44335868d10d21b3c42481a912561a2c08087ed007e1b5a03ec7db03c601f2162c16d0c7501f63908217058a01f438d87190cd6186444b88490b32170c07f84db0a2e0b943958705140e1cca172c721058a1eac390807d0e32225c4a184210d7d01f6390864b00fa1cbc21089430e1a1864172407d881a01f42ec834d08d6142c27f82170df2225c4a185c3086618f2325c721058a192c3d542c5885e273c44c8942852b0a544ff82c48c971c8432584650d7f1f34251c397058a13fc1cb82c50945192e1cb821709e606642ec82c50c9610844a1870d0cd618640d4803f0d7d20fe30c850a8e431fdc3fc8735004a13e42fd87f48c1b016c03f405f80be18341c786b905270a4c1d9471d824e072236fc0a70072015a359c4f90f8102860cc821501411a1627c87ae899f04040d542f783320854488407b83c201ea14fc2190b86054c10340898486090440f4077833e2702012c0250ea101362ec8241048617142e0849f06820864191882e804b022402680250e7e077c39f80770f6a1c0c4a1870d0d621f5c3f284cf101a0a7c42f877505ee0f5c34242f79272251c3e3407794021f92012c04d011200940e982f70e621cbc210846512861c3438886a70d621b3c359872b03c61cec2d083c907ee1284396807713511ace1c3890c86df225c4a142f783be0092060c42f12fd009602681990112085c01287310e5e108423286ab1286090c11f82410e1a1c1c38887250cd61ac430c868d10d21b3c4a981a90baa0b9439d81ef01821cac2d083c907ee12843968073135103061c380450c6e104c07880c085cb1acc3984025804a1f6a14fc939134d00960268089004a1aac27f836f053d009611f86df004a18743898943084226da012c6df048208fc1218199042e254c49581a90202009421089430e0e1c4434688690d9e1274020831907920bda012c23f0eca0b940f785a10792009236fc24104860a7c0cc82170c9610844a1870d0e0e1c4433586190d1a21a43678953125606a43458101007e1afc3f686d7893a010418c83c913dd1b0615c83aa863311941a0849f103e183c30683190726104a35fc599079227bc3f3464b8fa6192c38686190d65192e325861d0e021ace1f785988c97250c20d8199042e105c4e4429f8332085c14f86ab0f4a10bc4a187070cfa21a410385d70bb20d340b6846b0c951aae2108465128623942ec46a1885e250c38687070c3221a44e788f50bb10a7e11f829513fe279a14ac7ab0482090c0cc8217085e0a7c4a183e10e1a1c1c3e9866b0d1a21a4232838712a606a42ea84130c6e040402280c1868e0a544104031818200c4046404d809a1fea342c9390f8d141e061885c899f1ed40cc821709e61fc4267870d0cd618640d48599007e0f241f586b30755133e27987f10f6a250c20d84cf0c3a1c042cc83c907d6270c3d044cf842e1ed427987f1033206a401f83ad057227ca026c04d0fb510ee21d86130d81019e1948199042e10ec35f86c30d82192400b892b02a61484333820b011a00040018035099e18d2026c04d0112019c28387348d0300840a3463d83321be437b86690cfe21a44a982070bae055c4f5450783be1eac20684ff06df141c1a7c4ff0332085c4a185c3083610cc1a7849b0bb21c6c38c871f0c8619ac33f86cf12a606a41048207020200fc1d483c90c1e18ac42e86a10cca008401180c10172051c28d836e8937126c27fc199042e13fa285c3ef0c15128e20684a30a0f1c1c43482db0bb1128e2068199042e250c2e18433069e126c2ec871b0e321c7c321866b0cfe1b3c4a981a90d160824103860f0c46040401f885d0d4219740108023018202e40a3851b140a0dbe2518081001e0dba27fc98d0e1a1c1c335867d0d5512764c6881b008d0b6e234846b0332085c24d870d0e0e19ac33e88690352082410385d700820b6a24dc46908d6066410b89430b8610cc1a7860f0c56207c36f849b0bae1c6c38c866b0cfe2174104449b8332085c2ac816d0aaa081c29686810cd61a2a1a7c199107d019e044823f00ce1c941a7885f0e75) (ReplayFast.packedGroup 6 0x40c415460d843a14ac2e144b78992066c35c434383d60722163c217084a06a4439839c82df070c0b781c484e70e3c16383b6810701040ce81a880f7180442f4067856a03d202fc05f0c760b6c04186050fee085c1e489d70df2225c2e185170dee21a403d84970bf20df42c0854f00ce1752041c08300be183425b40838c760b6c02f8605042e09041218199092e077c00983430e66012c18c86670cde187434486450e26250c139841b084a10e43ce87d307ce020c06f80e5097a1944230847b0c5e1f0c16484fe86871fdc2fc863b05b6004c1a187aa84e7085c31d82db1286170c20d851704e5183610b819903be1ccc3fb45f989fa1e5a25bc2db0c76017c30684b713b220ec3ce44b7896e17e420d870d128518364f487b08bf3077c335868b0fcd12de1be8605042e12ec23084b70cce187443487130baa170c2a785170b0112de0ef8217033206a401f83a8883f0dd4478441787860d6c46e42738c0a0df417984c30b1616041ae81a781d204060c6802c80bf08fc31d82db00be17fc080881082c310044694101847e06640b08101109608f420283fb0422125c43d85ab034e0c64333866f0c3619141e4839703be012c13984170c6a131431c87be882f0e1427a88fc84e71da43ca81ef001e18340e541a78bfe167c13888ca82c308fc425823d080a17fc0b084b70b9d05862ff8273117603ac13f81ef0d1e13d43b44101909610043d5405f8c76066416d8161082e084402f880b03c217e439987b280bf1fdc10883c9033207844eb86f90cd206a4025821103c206641e489d70df219a40d381010dee21a434484f3083e1ea41f985ad0f761f2c40d805f0ba9107e10881e103320f244eb86f90cd2107c0d3447188e2175220bc4170ff117e61ff879e882f08f40cc84170bf2192c3d845f98bf20ffc226879d0b9e14f441dc4f50fd912de25b8281106f06444b0481b8f521f2c1f985cb88da1eea0b0c23d0c76066416d81610b96202c2fc864b042221ec228837b0a8612ec261846104ea161c2a7889d0631192e02581df0b5a16ac3e987ff070e09cc3f681071141172e0cc81e10b96084439945cd86f6130a2e5c7f9082f13cc3f3823d04e714f441b4235870e10520b0c23f047a18ec16d816110161ec43b885f9089a0ea411a887b046e0dec26182730dae072a11ac5f90b9e206c45d41618c760b6c0b08461046a1ecc2fc89011176172c2e684168b9717e411e85ca846b118411a87f90bf2113420bc4bb06f621ea11ac4f308c2105c2fc844d0c9612f446785ce82c308fc11e863b05b620ec27981610f661d843d485f90a7a16ac41b823510f625841bd84c3097609cc13a81c90b0e06041af856a906f17e42e5c5cf12c2064414084b90b1505860f0863b03320b6c41b816109e6105e42d87ee82c317e422685cb082e0ea438d80b10baa153c2c1858102c20dec00f483789e620da42dc01306861e7e27e879e869706442c3405f87ba0e341da83b300be0d2c044483b842213cc3d588378ff217e422685cf0a7a1f9a40dc0ab050215fc261473387d2012c305883b03511c861e788b082a303bc0a881468e0b154c164885a8dd303c408546e781fe251236bc03700ad16960f785a480cf1be444b8943042e170c194866903c2028433f84f3048609044e884711406019a35fc4290856274231dc63b0e691af630d86548d430a5c15f46398f5a1e641c2804b13d911e631c8478870312f4261835307011a5e2fa859c8c7718ec16d87f50cfa13ec3cb4681923a1fca33ec6030cdb10142ce463b8c761cd2331c2410aaa175a32fc547113d192e22683a88c7b13f43cd463b93421fd231bc59b086a188c310c4330a4a170221ac4350ba7086c2e242a985521a44313459b8432149e29385c28aeb1ac435389511161141e38d871f09971a9c35886cf1236275445842db85b61d42251c4fb10111276310862689330e1c1cd42e58996184216dc0250ff50a461638292830f0ae407ac3f5074d009601287da80fb03d434b40258e6a0b9403e80250522061c30086ab09320b6c2ec449b9036250a16dc1df0332127435582da8933077c0cc849d042e1c6c38c866b112e19fc18c88491256250c2e18209040e1ebc08084330a3618ac42e86650d010c660ef8836830f18040c38318869f206c0d441878332077c24e8465042e061c4a1870d0e1e1c1c33586dd0cfa21240d4892b069d061e0cc81df093a174c2348433085e12640c387ae8633085c0cc81df06321c3433581a900961eaa18cc19903be127412082171286170c219842f08421ebc28d852713a218ac2a986650baa1c6c38c866b0cfe2124283864a85270e3c1d9429180fa0b94012829308d6119430082170332077c24e83190522126c38687070cd619f40d4884912560824103804102020234327866310d2175c2aa8551028d0a460ef8199093a085c25189430e1a1c3c383866b0dba19f40d488491256010408084650521128e2e9819903be127423484330932061e04489d10946061c293866d0dce15d21a7c04102020a4218cc19903be127423384650f820b6c1fb823f11b21dba149c2e500fa00941a78601042e06640ef849d06321af42cd863b0e361c6433586b1112e06a44a1803f0082106c21989570dd222b41eb838f052618da31dc5d90baa24742a988d50482090c0cc81df093a)))) (q (q (ReplayFast.packedGroup 6 0x1d442b38780956b0b6c3c543c187820efc016806b05a60032559c5fb0b0d1bc637885c28fdf146c51845198de21fbc4008519100d2ac654f85d8955f18142c34aad85b61e02555c2db0f1123860cc88e095531ebc1c287c0954f29d4552c1e703692a8e3bd83850ef12a6e54d87a89543203c3e284670fc52a7e3ed84670f792a7640487c108ce1f7a493c9270fcd2a6e21787d89397272c3dc83e30f452a663fc84250f9908ee00d801d0475173630285cc952f094c1414a9581da0a024aac92107360e1c3db4569804e00a42b441bd822606f2043c08712a92a4e324808a95230fd452f4a8f84c200b202bc3ab0daa015a0e8c26103a12a360bc858695170954129802c951319643134a878ac22922542c30306c20cb414d4a83846203b2540c4f90e690336016806b024e03340064a7f912e25e253ec15f032929ee16883c494f305dc0ca41c38ab2070a53bc3e90c1529d6118822f003d29ce300888894370fdc1df46bf889e263a2a9c10d036911c637c86f7112e21a43318a1b0d7e154c23846bf8486166c35f862f13d5286e37b88690cc61be444b859b0bb20d34239862f103e286c4f54a7180260bb2113c229044e007a17cc2f9105d0cfe19f87e694df05641104a6d8b5216b43eb48a7822e229c272833513d929ae01b806e94d3112c227801e94cf0ae44e184e109ca1b5419b8165003d23d60fc88f494cb0024038409181aa0242531c51b0ea5298621285c094bf0b441df4a5d832625b252dc1dd0e8101a6034800c8c2f16242c183630a2e185c24f41c7847e067c0e34a5985b61d0a52bc4b101d6263c2c34903824a240a52ac3fb077d0b061be840511ea12ec0fc801305ea0bcc14b82c094a71d0c0cf8740907720ec2e0409180760242060c0c10f4e10943e44a5194961f9a527c4ed0f2d293609281c88c97192c41a4a4b8f2e13b43fa4a49830200b2523c06d078126ae277873480bf069402f485b825e18ea2b3c5d1135500960d280248acb065c42d445b8aca00ac2b3445988b2006c22d405f825e017a31dc5d10c7515d61e885749357069431d40258ba20092163c199058d216e0eb885a91430f444d5415383da228203ec15300f905260be8148948b0bc41a882f4946f10bc51b4a4385720eb2520c1e704ae072251fc42f12bd2576003811112b928f62328421093d2306233891c87730ee442b88c09477001c02b4a3992ba2834003817e93130f844c44a3794222462265c70d09961c4237dc3e1085e1bea123c217048d28d602581d7035128ce1088708907f20fc3864a31842e170a517c11703e606d2516c5eb0b3928ae1ea89449453048c0e44a27800e03e44ae4a25832e0712511c2571205265e0cb89969443002402b4a1f885e1702252c329064612924fdc3cb13f528762108908943710ac214860e94331764063c0c70769285e21c85c4942b016c45145558aaa09142eb42e38d1221a41714a13822206ea508c71b0e321a9c44b839b141f1704476c29d11d9231e46386a88df71bec2cc4a0d837200dc4ae48b3870e22ca505c0e10941253e28d894e941310bc4a64a058d721e7e33a8834899f066c267417585e61e7c17a40fb8496079c00c8a03014e02ac107827b0b7205d407d81b49407079c0db4a018326160a4ffc1f10b3d05fe0bf81cc93ef002402c49ed837206d405889ec93e708ac116801e93df06e40da84e309ca02c419a89ed82ce007a4f5c5c10b8a149410d86228c670fdc1d34395866e02d400f439387260e52263c6b7082608d42ec8347018600bc04a81730c5218cc40f864f0c22131c04581a30d7127a62e783ad09be06ea1b4c37d07fe12ea1b2c369093e12841b2809d105d279e2fd81930b15276e1be860509850dae00b86e10a590a4e1b5842d0c710a261448292938f11b42ea426b846609ac4e349d981560a024ebc0af01d927361f789c990f21bd24e3c0ab036d18e6233849e854b0a94150863886930edc1a483b482ff05fc0e541618c06058224dc49b10912706236891c936f17d433649ab80c611bc45841d180da07424d4c0e9050526860bb8282930b0e3423683b492ff10142d348df80b6237a4a8c46d0bb125161c68463076902fe20282f0817b02f405f85d89277012c354417f82fe04a2495c1810251247e1e886ac922310942e246a9870e10941ce466f885e250a23ac65902150ece23a82c90765199e2a885d685bb0e141e8804b0d5206a4333866f0d12191416e490f87f61a5a30fc38707a2243c236861e91271004449463f80fe18fc0e248f58c02169a123c34f0b85070e2ab862e8193091c0e180c90bb1149e10e852680c3091c03081c289bb19542c9861b0c3a0e7c26e81aa91df17ec47748f1879e166246cc4370b810bfe14582fe858f0e1c16342218c261a1c11042c780960b1a46ac24313091cce0f1873291a70f3c48d48cf8146027c48d48bd8aa611a42ea470588ea1c1245bc46311d122b610b87089143049412981ce913f09140e085d689ab225c2e0886f0d7213541cd489d8c0622f242ec60310bd216e1c283d10096247c356429585e20a5417a46178c2e1b2a416c2a5054220b241dc6350e0d20ce1e583850d5a20c4486482b82ca06d240dc3f3075114ee29d8539003d204600d80190a991aa61c283d100961aa41cf479f852e0b5a389c3d1121d192e41986748c73) (ReplayFast.packedGroup 6 0x247c3ae43cd879a1fda2c6c42f10de225c5078a3e89ab045c4f7812d828204fc0bb812c879b0f341608461146e16342c785ad0ea207d43ed87ab0f7a2ba43fc83cb111a1fec50a886f112e135451f8a1f11da1f9a50ac6af0e3227ec5738a150bb128de16084610f561ef43a883850b5a1fe42d987fb137201ec51b8b4893731e043b589b915cd22c617484e08f1307d444645658252045c50643cd8fee05d653887890f0211fc23e848108c216b43d587bd005a1fec3fc821702ea1e5c1e685650fea159c458898115ef16dc3f948b18e1a1c1c358886911622b9c02d81528acb1ef43d584610aca01ec3b541758ff6180c20281750b4f159c0fc85a682eb10141be88f5002605d20bdc37d02f51e262d687bd0f561e043c487f895bf27fc16d438395ee1eea198c331070529c616087f6919b0de446644c7870e131a312c5590c4927ae2e88aac845b166c4f540cd80da033207dc22d01f509de0f38276914b272c452405f8ba2017a52bc4b114e10a4e1e5829290b7069442d44b38966295a123c199048d04ee0c7813a956715145594aa983322b7a267c1e1099d240e2f78b368637094c48142ff86360bfa479c1e711e50e560b38394817302e404642c18b5a0b02276c4ed0fcd20564e58aa90f822a7440a4aeb95d61daa5a1cb4d0fe12c262c5899906fd1d7e3b4872509ea1d7a57ecb090fd1192e03287a28583192c44a82c103ea07e42d98aac95df24bc03b42c185821fe24bbc4e112ee0a6a160c64b0582167c30085b70b6624dc3fd8ad1168600543c08afd0fea1fcc3cb894d0e0e21a427d88250e6a1dac13bc11715de09dc0a04b438ff20b042cf86010b6e168c1e487ab0fb62aee3c0842f0ea22aec10b81990e1a1a9c335804b035a04141d0464b8c962d0c5a9c60311152d0e3fc87bd0582192c5a18b53146f07d43d585b715a21f6c2d183c9070a28da5a9c64b169707d444687fa968f045c5774673872219ca4f7c11113dd2d0e42a864a95ab0ccc270464b8ff21ef43a887810c96217c30187ab0f132bf45a3464b881a294c5a1849716961e243d987c50eb21dcc1e881d700ca16cc4078ad500ee192c33a8213042a21bc3898ae5087b0c9421e4b51913618ea5a7c1f912fd2d2e3de87810b661fec52987ab0ea21dac10b823f0c97012c0eb864a968f250c38686a70e252d0e52982c109a216cc3c087ab15fa1f6c3de87fb0ed6119c40988ea949f265416d4a4b822e07dc4f749f183e223ea160c7f90fce27c41608a4b0c0610142d985a70ff607d40fc8ab685bb0b0c1b182ea858327c42ff8a4f03a61eac0f782c103ea07e444a8a5311ee1dfc3b487bb0e9e1e54032821705b92cee39384f50eed2bde5a1878e949f27c42ff859e93e316cc52789f10fb5293e0fa8b4a93e32d3c3fc87ab0fce2bf43fa8b3b0e1a1a9c358870710d21c443678a4f0ea21e040cc82170cd61fec46a866307c6012c1a081ad103e042408189f0949f1fd457b85a307fa293a57bc7fb168e2bda5a7c85510a62d2e0fc8aac80b300e4053805885470a8c5a54b4d8f4213d439f4b4b8d7a0e6a5a4c7f90f562cec38687070d6221a45a3c7db0ff61ef455889fb142b08f450a4b4583ea24c25a1c4f50e592b6656c87789683044c5774b3f89f21cda59ec35d06b20a6c0064b3b8fea1f9c57e85230b812ce63d987c50e261d6259bc56304b21792345c1e10d152cd607584be830b09640c24b3387de0fa43d34b3187de1d32361c1e30e8510f600b86c308792cbe21985c0965b02ac05681b681a703740694b2b833218d252bc18d0abe295a538c4ad14e12ca60038058827707cc089813a964f07b4592ca290da60032591c77d03321d3250bc52b142d2c860c981f30c0a29d413e4529886614a42e0422b84562b82295c52b0432170a58fc77d12861d3250bc43513a10d1653a827e824f079c16882cf15161b4c093421f843e285a17fc34505fd2c761be83f909750fc61f483f10f192c6e54581ca963310e421b8622840f085c0cc8206962f2b442eb41858ac606340c24b158ac2161a589c5610bc92c4647385d6824304840164b0f88120e9a586c7a706da1e32585c4b905012c263cc84f50e6d2c1e1e883e70f1d2c160c981ed04f52c0e1a9835f0b0d2c0656885d495a7158c2f78ad295ff1e5c1ec87bc95fb1eac574cae90ff12bee032807695f30d6c16a4af38dfa2bcc3c1403b80760032531ca630ea92bde54f8ae695eb1e243be842f0ef127d64fa87b495e724743c24af18efa119c3bd4aef83d206d2576c20701860232575c6ad0f79276635687be914b1e9c3dc88a50e9925c64b887c307a21ec24b8c3e912e1051e105820902d6051a058c0b113b12ba621787da95cf1e0437a876a95cb1f143d988a50eb12b8e3c289430ea92b8608981b495bf085c1054add87862b6e01b800c94a72564529412783920034093802c95b308fc3b04ad78fc20f8c3d84ad58f1208fc3b94ad3831a161a568c7f50aa21fca567c1f5036d252e4a587ba95772b3455d85c0959b250c3aa894d0ea52b2e13384c0958f00a45634ac98ef21ed42b38746951b060c5464ac78056098a559c19115651fbe3c387ff101620143f78756958b1e1c406885b0e752b0e1ec83cf0f192b0653a81ba957f1e1c3ab819904112af63c4880f0ace1d6255dc7830a361e1255ccab5156f)) (q (ReplayFast.packedGroup 6 0x294c25a86550c361a7c2c7857b0e921e8c3db89e10f7115ee52986550d3e186c1da86eb122a1d043b389e10ec112d64b7894b074612d426287d90f521da45b58832896b1db43c188310e6d12c601480270ad512b60838b828957046c2d48b42807b00f400643a393fa1d3a174c25b05010af63c581990eb5057e5b087b48273172c3e5411b8be6167425582e90a7a138c0af80ff09c217cc2d685a90b5e21542cf81d30272046c00581ef04e2294c2e7841b07460af41fe89a712de1eac3a888750d8512ae174853d09c6057c2f989610b9e09c42cf42e98a7a17cc2c589050b3a0ba425a89bc87e3009c3b940ad84ae072405684890bca1584524812901d203e41418aa7147215ec22584be815b095c464818d120625dc38e827d090a12c425680ad09562b4c42388db07e228324d9c1e30e4525de0c68a9681c31284070849e925308cc48fc5fd0b9d22a63a489b308ce16cc3ad483180ca0764356892900ed122e027800c89131224245419584fe0a140bc81948917122c01648238806299a2afc55d0abe00b23c3c1ed11851a963fa87970d4a1f9a361c7670e9a1ee43898831123d179e2fb889a8bc31b3c4ee454d88ca24fa028c05100190c4e0ba87ab0f9a187c2d78a988533065c5a641658f6a1e9c3d28b0d147902ae19585c901560c4c18a802b001604a40e485e1049616f2055c5c90a2e16cc2dd81750c0e15f42f3832b13da29d40b281b70a9a137c00f804f015627bc13d800d15160a6441145e785b62aac3c3877d0ef21b0c37d451389c2145c0f589ef022e0d0c0bf8119111e0f244548071001a0fdc1de817505361724289832b12ee179c2de89f3036e00fc0ba87cd0ff21eac463c8c714c10d0e0f5817f004e03640948342976b29e41414bb3965a03b259ac60516692ec615582ea95ff2bfc3e183db0f392ebe27184e102320aec00f4bad80aa113c1d44b3387d21eba56bcb3315ad0fc60b2811c87cf0fc43d883e70f392eae3c984650f412ea63f887d908ca1f2a127c24f00592e9e0ee8774974b17dc44546518ca20392570c1f30fd629d45704227844e093c1404ba38f6210943e94ba187e60efa5cfc5fd10f609fa5cec5eb10bd251e1ee894697370ffc4e14365972a0d925ccc5ed090a179202bc2d511ba002402b4b97870e20ea42bc95110ae2612281c50308252e562ea81730bb12e4e1ea84a097231dd44e38762971f0f742cc4b8d83ea21da19ac335074d2e2e0f581b68d4b24cc35289249713148c4bc4b878a4208742e14b858a3e17025c1c41d070e21d24e2c98508da27125c0c40316d9218e2ff886296ff0ffc22689c2908f036c423807086670cb419984be898f131c2ea4b7d873a1ed25a7c603169d08ae0f9822a96f7119c23187750b661d925bcc95707560aec22e47038e06203a5b3c7b90f8a10843db49e58f96279439749f593ea16cc4b7c96f16ce1e8a4b7cb6712dd288e0928a2296ef17dc49c4ae195c2007a20bc3f7082e21125bac8dd14352dce1d58057006e002457cc84515f20f0a5b8c06507ae251234bc4010d2d2dbe08c801e96db18042ce4b6b8f521f2c20e87d88fc703043ea87e3083a1eca53dc3ed07ce1e4a296c48314f5066e25b819b0a5a2da626686b892d3007c32f8968827704ec00f4b67870e0e143db41bd94ea06f400f435586aa0d7c2604b6585721b525b1c1f50fd50ba627089990b160ba44df4b61870e1f5a287c39702e905160a2850e96bf147c290862696bb23c43de48d98a4a236258cc7f912861d422cdc08d01de082a116c59b163208b25adc08d0415275608b84e882b7056c0a5491b89ee13e43944721885e1be437b86ff10de1a24367891b13aa1c82586cb0d0f5d2d660c8858296af275c1404abb86e6161252dc1e314b50d9e08884e6864b2aec3c040e181c20d9a190c3250642127a491c01305dd0d8e1b1892296ab2ae43fa4b378fce13c43cb4abb8ea2085c3fc4ab989ee1e5a551c7ff0fda14744054a7389ee1e624f8c9f10b4528d60fc888c8b1f1dec3bc8aa30b1d146628b84e10a3125064a085d493f31ed438987c691831e3c3c9879b11821e624bfc90d0e9121363a781970ed10b064fc87e482eb04840ba847b0b760b023acc60303ea25fa368c385123d11fe42a875082eb04842ca85bb02ea11fc3a843cd8c06226a1ddc0150281054e0cb8a34827f13940b284e0824316cc090412d8da22b8a090c3cd024229cc2dd8b36824304844ca85bb10aa2ab2090ca510b7616dc1e682c1091e123423085ad0ff6054c47d8af303f2168c38d83c90cd600540fb87ab077603fc09f812102590eee52987590ea21dac55d877d042e28d20a9c3cd0b760b04247848d03de054c4268ab882a707bc2d183bb02a600b259bc93703ea07e455c4773831a094c59b47598eb21dcc0cb87590ee62d360eb8934909b21341dd85a2949b01b401643ed87da0f8c3c641f783ee1352426c84d117e228a12ec25d14992d2632f811509c50f362ca85bb07992cde141827d015a03b21a7c34f0b8929c635e890c91ef23dc3d44a3f8fea26ae4d587e6946f0de42c54a158a7e25a2507c01902322102002c19b000923b6170849e81c710c407184a088ff0b04240847d11da11fc23087ab0f7a1fec3b5838515ce1c6c358891e9343249c4dc48ed83ea180c2d28a8b039212b44d0802c8b1f) (q (ReplayFast.packedGroup 6 0x28ec56d84168f6f206c1fd8a550786121c4f88a6a8eff288451d8adc8ee70fec43688f88ebf10ac313432d803e29a425d832d074d1b961c68a048bd303a401645df910e16d420083c90bd217fc2ef87810b66231436dc7510da71f34336c2c70f5518ee0ef81d90e8117fe2d487f88bbf17a4445446f92ba04a21eac70d0e36261c3124063871a11bc03183b486bb0b3c5d84201890e291a05dc35d0ad502762da87808067118c21086f90dee1bfc44b86890d9e17140ac86b707aa0e341da809d17261ae420a80bb0066188c1008a928b4b18140c985948b3f29a41b4459586fa162a2b9c42b131515961a58a688a8b0dd4298453b83e6064c12b831b05d2056c0e480e9150d14de1ea86da8a6317bc58a451d8b0626642b544cb8fce14743f944b5925e23aa21bc19114d106860d08b6888470cbc1bf435188ee28620bec60514ea09fc13e80eb0322007a0adc4890bc903f623289c881ab089407d81e70496230c0e48009041e05f407e815b11c5002600480d5000d002601d80d500110ba62f886e481b303a4174407181b201c2198c5ff0cd90bc617a82f106a20cc446843e3882e0eaa1dcc463084a132c5c443a3832617bc12b88c9074622ac0678a828747095c0f6827c81a7064c1be8a5d0b1614c429e8545117623fc59a80eb06be034c1408183005908be47886f9112e10dc11783270b8102f623580bd094109862358a0a818b03140658abe82ef0fd4533403d811e00f2092c3b115d5038e23383b88127165402f405387c6038a006c0530019023e047800c80d701ac006403980720032004c0090125001e003809280df001c0374071800e01c2055c0ab090a124c24889a3176622fc0bb85df050502ae1d1812504c2072c0368a490bca02ac2f788fa819b17e439a40ab874609840e5806d1492179436985b112ba003409282cf019a0ab41fc829b01561382130c261117d049608b8125141a2a3c0e543a3805625742b288c882cb2a043fa404f8b6e14dc28b804f02be0e8c0b28423096a1fe2289c46d127d12d65a787ab160e1d4402588c70f99108e0fc888d0b460f243f1896f0ff217043ed87ab134e1c343af86a70aea25fa0b2c5370ff214dc2db83a3112a057c027852f0a2e16c43f185c10e1a1c4435386cf03f224dc28981650a261f34354804b0ea10e8e0af86c3104614ec29c852f0b3e057c41185b70a6e14bc28b83a311ae0f245ce87f90fea269c3ed87cd084225e438886cf093e0db43cb43a38fb614dc2db815f03f222343fc89a7096a0f2428b87cd084225e438687070e221ac443486cf093e15cc3e383a3084515ce29785d50ae61fd225ac8b902bf057c29b87f9009e1d4431d804f0b6e145c3d584b50f9a2984025870d118e1a9c1e485a509891d8601f86a88ebf1c4436784a10fb51d6e26287aa8c7714bc47d804f0b72057c2d885b70a6e145c31d840507fa1d6a31dc15f0b62013c31d461f884a187a3adc9cb0eb62ad231dc5370a5e145c2ce860305b616e431d877c8eb71d6c3fc415f9046057a2cfc603089e10041c0c0eb0701144e1f68a7b0f4d013e2d8804e82bf14bc47d404f8b7214ec5b185370b6e14ec29c852f0a2e292c0fa85a313da167c1e484df14ea180c0db87e3007e013c28987f90b821c34353875f02be2df23afc75b126e23ea3adc7e3134e25bc3ad8ae714220e0a0bcc28502f209fa3adcab10fc6239a3a1c42f121918ee55e863b05b61d7231dc2db15922bd43a18a1f07c6012c38681058d4e19ac1d08105053115a628587da8a5b27bc24581b6866718ec27c872684eb0e141e782e2845f0f3c1c2887111e106e61fc852c826f119458040378eb629d411781c9119209d40bb8a79091228a409b85e5066616c42b48a49167a00dc0dc475b839209f40bb81b5026e29f20b1c019169102be19b827f04fa02bc0b1801e8e9f0ec424b84630e9e2a720e0c2450382176a0bcc17914f91c861ea8720813b02740518b928e9f16cc3e8454d88421532095c0f902551c8e118827a8e3b21cc38946eb83f205d42d1840314a11b0e1fb88b88d7b1d9c5bd87628d570a1413e80d113ad1a3e2b688fa8be713ec39145cb89f61cc22c7c23f0d5513d627a87dc8af728d447d44f589ea1eb2284c9e1070e1af227ac7cf13c21d4a262c7cd0fb6277c3a842f985f60be225ac7cd070e1eaa256c791070e1e32255c72f070e1caa1d1c7c7071a1f5a1c1cad90f690af649386b8823717cc44d85f30b3e07d42f9859d023610042d782a38b522ab208dc5f302360af44ad85f30b3a0e0c1fd82bd0792167c2d585af0b5a16a408d889b09560a8c4f2838711ed0a8e0e981ef14a61d7c3d589e5096a08fc15187d90e9e1fa45b58ba913c229c435188690d1a14242ee42a3898a12b43a683a305461d12262c7370e621ca426282a3883a0a8a256c4f5020e2e0c3c94383857a17cc2d4811b0706226c5a143838be6226c08d82bd0b5a25bc25683830be6167c0e985ab15fa16741e485af096a07bc529857b0b1e172c3b4458f8b1e019433a86790d721a7c26289850f95172e27a87248b1f08fc41a457b8f2a1e3c3c8868f098a11b448a44b596761dfa256c2bd0be6046c4ad42bd8be6167c0fa85f30cda16741fe83c90b3e074c2d585af0b5a16a408d889b096a29b43ad87f10fca0af439f84ad0f6912d64d3896f03de) (ReplayFast.packedGroup 6 0xaa40cd4151842e06641048aa902d605420cdc29f0d71021e05c80870fed04e620d881b1745021e33482170332225c09c80870336078c0d4803f109216cc33f85b10ffa1f3c3788a310b8a149c19480a10716189c14782a90f321ae427e829e8337078c2d98087042e225c4c087d10cd2212444b821714621714215832e810f04e42d98669112e085c0cc856d1462171428b8329057a148418c8393109206a40508b5f002e1b841b7819b0332021c3d28399008a0b9435c419b8a420ca40cd808707321e921b7c139112e28c428b82bd06320dbc1c9c5ed034a074c0f089b3032615142c18563005a096c4d4436f912e28c41cb8521042e171419484970cd22124050843b065f2d7c043c3290cfe085c0cc808705521ae218cc0b90fed021e2668521010d0af62d980b90cfe19a444b821703320cbc2d884cb0f9e1fa418c85c7109210a421581090c4e0aa415e432f817219a410b84e301fe254c2d8831983c61ffa17bc5610b0104e62d980b9112e085c2e289a502721bb40f188971462145c26440878cfe1cf42828086855310441c980ef155104e626882a8810f021c10540b9817204e4154c897146216c4265429f82ae2a2425142738b6602e605c87fa827302e4197813883bf0aec58441398f9a085c05c81df0272177c1b784210fb504e644b886f0b7e1f5c09c840107f61ed421289f883bf19a444b85a303a628c43738848817302e430181df034a2d420efc0b910c60aa2083c1a50c76075c39240b98632041c30082a90cfe19a410b807b10b224e43b387930f72259c11f806503ae0f6c103899710920bdc04180ef0cf203fc322869f0776261413987310c22003c32680b90101041e44b8a310a2e041c2a48319020e225c10b85c5083628c428b82a90cd206644a981ad007e074c45783ad0576180458481930049041e44b82170b8a28c4194898d063215b433f819909961404083860106d60a7c11f89ba820f225c10b886506320aa4289860103be03fc08383bb0e5d077e334821712a6075c0ef854a8a27225c51885b70995135e0eb8aef0de90086010808c86331f6c3fa8217112e21944c08af70f990aa60ba8669112e085c0cc84d70f4a144c30182a90632152e3b289ff0e5d144e2df87e31285135e3d58897042e24421ddc8f503f2064c20183ba899319a42a488488947135c374428f85720ffc1d5428d851a0a3a1a1c2ab14420eaa197c5b30ff50c4e1fa80f507561b54009800d003e0b3c197413f89c204fc2a541a38b9e27a402a865e82bf13240d1863482731c0c2e2880e81ab04e43b486d10f7503063fa89ab017f1fec2b8815f017e07d449b89ef02ea25bc3ac87e31396269c580871b0e321ac444b8313068603540bf8a6500b62b6c1da80c10f890c4e4d387e312de1fe44e58b010e361c643588897102a25344ec876c817f05d42b887f90ae202fc30187e302be1fec56883130f5e1eb43d284a30f4d0c4e56883130baa274c3ed43138e361c64353889709ea253415f87de817f15c40af80130ff62b4442f8889017e0c4c3a3874b14c61d2427fc4250a250c4e2b387810ed60c4c3de44ab8f5e1f443b7861f0f81057e27f81f513de057c27184e102320adc1568a750956007a27fc7fb0b722ada161c8e514c102fe3ea88070f661f1440089c107a21c6c35386b116722b944c187e3053a0b0c05f438b8f9e10943d642dd86ee0a4e15b82f48513257c1e5829d093e0b7427f40058e3e1b3c38d86b10d4e257c1e5829305120e2c00288128ae316bc5d2878109df26dc16d403d80d200f2256c5b90f010cbe19782ec8957122c56744a98c060b6a251c51b0a990e9645781f900260bc21b6c51b12f10d9656887fb0bfe2b443fd85df0fb616cc2df83650f9a16d42f58789173a1e043a883250ed62c64386866b0d62054c5b887ab12721ef21b2c7db08421f3219ec4670c7212842b885750e1a287a190c4210b8211942f087108603100444e42a9842e054a130c7670fca0b0441240c18f0217141088acf1599000e2e583c907ee0ff41fd80c10952000c251826110121ebc23282a90d4e1aa415f803f1716084448887110d9e23b2154c6cd0e1a1c6c2e285c102b20d92130c3c907ee0ff41fd80c10952000c251826109f61cfa130c36d08ca28f436686cb0d4e225c35b85c50b822e240ac852504c213ec255426184221054209809705160aa44f086a9007e2e2c2f940038f362eac3d08729095a1e3400182610d9a1b2c353889713c21aa42e28745007e0e92001c78d095a1e6c4a7800284c3098435389e10d521d1401f8b8b0422244438388690d1a2474277832084c31aec386894d17120c82001c4a30f362eac3d084ad0f1a0e6c351886f0d4e21a434686cb0e1a259411a8413093e09842e285c111b20cf42b881590c46176c324869913a20c04001808a8947128c3d7863389f61caa251c38707361a8c43786a710d21b2c38685c50b8205641b284a30e7d0d96130846506c9172e1fe872f0fa213ec3c8432188ca104c51e89dd06420a2c19e82a710860c02254c3fb0fbe0ec42e588fc81830fdc1fd812101810e961088b8a85e30ae420182f08473258c11c8963023206ec4b1811908ae197c1d284e6857f1f444f08754852f0fec3b98939052e12a4225844f108a286c36b86a107550a5e3b9863310361edc14b82bf0036))))) (q (q (q (ReplayFast.packedGroup 6 0x9e41388a15003e0ee428b8979118e1c1c01f868d010a02da1dcc8b10b010cf600283fd16da041210ec5b9041104161cb80c081ab1a9c4f04005872e05d400287db0ff60e5c3e68465132a07e449b89cb01aa175456885b90ff611943c086f50ede1da41dc876281ab0e5c38d87190d62225c06a8814800b265416c87db0ff60e5c21781af07920ff41dd817512de0014508810512d62b9a002c39702ea1fec00284aa820b1d243a0858d0d5e1b42002c4d1085e04143b180050b1a0cf448c41058096065c21781d7020a0d3c366871b12ca08745ca80e0824304843e6447582ea1f3210dc21b13a1115e2d787f887a31fe42d787f9121e1fe42d687cd07a20e343de43d18ff21e0422b85df0b5a1f3408d85ab06ca1fec3de846d0ed608fc2ee871b0bbe1fec2d687cd08da1ac409283d10d2e1eaa22bc7f90bea217a150c6af0d6221bc38d8921073a0a8426341e18e36078438f44278e321adc38d86a7084e0e7404a841488770fdc5b6442b896a01da0d7c67d16da22e40d740f981f204a2208c53f15a90f9600f8a75016606da1eec89b05b50a7e14f87de87771f6c3de839988ce118c3fd83938b661f32187c2d3061d0e2e22b88ba83c31a9c35881e0867b1b2c19e402583ea24dc00a8024829305244958514813701fc040862f013619421b7c87b123d0d76067827a865f118420c89a6865301ac0bf431987ae0492172c49516e9054622b8150857b061c08181518cbe0542155c3f506b90aa600683a8853f1d3c3e042779176173c4b181910d5507de0fc88af002a226c13b81f6851f2dbc553421f822e281a022c10d0089082e1ee87bc8147028c21d420989961702103c5ef04ae17920f4c5210a3e188a0f0c6cf051106be1d280be828306cc0d7814083b31e5c3de87cd00ca0f6c4e241ad83b21cd2038c1cd00e207220d4cae70ff5066e0cd86b30e59066e47886850e55063e1c3841d07c221fa010c4830041023e028808f016d062e2488b1282d707cc43381f3022e064c0a08a750a7e13a415b801482af0fd43604151940e04544b1414795861e3c1f287a281ab2e2406a4011893a004209cc6f90dee225c43485c31216175a081c3f516c903661ba899b0975034e22585cc818b0df40c5848914ba16940c98561005a03a406c8395097d02e653489c2815b16944d680d2814307a44534099822e020a049c5471251021e2f882571446056a041c233154901f60f380ac80f30aac1d3405f81d212e42af8aae808b07cc4714035831e007a018c01f14d222d2012c27709a9000604380010ff50086243802c8003011400080b90cfe19a444b821703320084402885b1462171403e81e30e66011c04181570652184c313843b0062193c32c850b122e042c37b80ef10d2082c46a808c8043017c0108025025e01e403e8897042e16fc2e287e3072e00940978a31065201140ab867f0cd206643e481e3008e020c28586130c4e00c437b864f0cb2245c01a4079912e28c428b804501fe138c289403590d2042c46a859a8063225c51882170b8a0ca40228157000219fc334819903c6011c309862b08760dac32786650a16040c0a386f7011a21a446a4021912e02e42df805f1462085c2e28329008a055c28b80ff010e19fc0cc89a50fc21034337898d0f6218ac33280790e760a7c0c986b900621dc40f68141002a281c3f68aa30206245c01081468063011444b8a31042e171419481570c26193c05c867f034a07ec4b38035011a00c406284d680f3069409782da80bf02e43fb84970cd2225c10b85c500be078c0508199008a225c10b85c514620ca414f86b902ae125c33481a9073201f421d405f808a225c5188157042e171419480010cfe19a40cc868b0126078447081a901420dac02f839900f101f602288971462055c10b85c5065205ac3af4079882210ea02fc897146202e433f81990d72017c2828206808b19a410b89530172078c3fb4021882216dc3e94001810e02e43348897042e066451885c50a4e145c194852300020084206842b008a254c0d6803f0c1e078c03c8075101a1fb44d288d102721e743e1838d0e0a022442b4045804219fc44b82170172021c2b689810a4e17145188329085618ac33281510822196c0cc81a503f61ae4251812f09f22b12010c001072e225c10b80870b8a28c419485270cd206940108045025e078416d80a1092e10ea022c0210336225c5188523042e171429389810cfe0262010c1fb034a16fc44b80b90ada1f4c2db87ee8003225c05c8001010e15b43d8822d0cba192410f880d051e085c2e28a310cfe19a40cc885b055206b41cc804500421ae403e820880030a3c44b80870ada28c42918527042e26042e2867f033600043da885b01330aa404c8aa902a203bc23a86608553225c5188523042e17141948527130219fc0cc86130c560a7c327865b0cca1ae40858151006a0aa2000c19b112e28c429182170b8a0ca429389810cfe19a40cc821f045a18ac324865d0cb6054401081a903c2042c00082a981de2bb2010c897043e085c2e28a310cfe06641cc80450d72023406180208337085c334819a80fb0904121807d16b5008610388e1004201f2147c897042e02e4043856d0b8a28c419485270cd21034488842b17461ed4313885b02d6066e0f1895282d7225c10b85c5085628c4194867f0332) (ReplayFast.packedGroup 6 0x46c13d40298876001e0148007147d01a62f58938807316e41b287f9099600e201dc5bb0f9900a64ca828b16ee1fe400380290b72132c1fb83650dd61f340fc893100730abc3fd402987ee212c5a78296800f0b8400387aa80131ebc1b687a6800f001c1598823035d001e054800710460024037802901b60b5450d400987ee2be2003c00707ee16e40048adb00d2055c1d583a90072006422480b5089e16d4172802b0296083c49c826d112100e60048adb0b760fdc5bb889316f100261fb884507860d6c41182d4800f0fdc00380390076055c1f14007814e16ec004800701ae211216fc5b90ff20eec1b285d50e32225c3e682df0f7e1f045b3894c85bf0f2405482df0ed50b86001845685bf01944e242bf866e0cd2157c54d0fb502a62dd85b501510aa62dc8b0085431fe408d8a3e81530a2c0f788c300b6214c2dc83650541029e05380a912ad0a863e687fb0b460f241fb89c50f790a2e2d7827b8ff209e600187aa84e3100c47c405192c601420e6c1cd144e05fa137c4a5165d09a637c86f7112e21a431285d483772e540d8411d844a06ec0db81f30239099629082190e1107261f889a280f3079c0e4405180f2014212dc541140d03762bb85790c0a150c45d887b08a603ac14084bf030603741af802c84b3064c465425186fa1602127c4cf0c1100d62fe887b173e09f40758034849b093412741cf832607cc13e4093803e2584049402783ce2a2c13d8bb3019e009c07c81ce84432b8422580950c0a173425d822104ce28a4124c2af055108b60d983a884432b840c9827d15160cd4581421d8cc618bc116409f813e08820f8c5990dee0b8c117882e83d716ec4d34051874e0ea415a8051003d06c637f86cf012e0d0412440338df21adc44b842112f2140c01941af91220fdc5b983ab036213920adc5bf07a2046c178404d8d9a1c3438d8965093e17042e2804d064629ba09dc2d3150904561ba837b0c0a2c8453a867101a203ac45f813a820f263c2af8580820b13ec39a40d58bda06342bc815a80fb14ec03e40858bda096412d8085005a09bc2b083750b110216128878104ae1dac0cf825904b600b41ba85610b661f34244823d0bda177c3fb84bf098203540428a69089e0fcc1a588db131e1ef449381dd0dc9035612c825b005a09941ca8530810b096412d802d0ac20dd42f68489097e02143fc84c1079209443c085df0fee16cc06a87350ce21d440f186da81ab16cc12c825b005a0dd42f68489097e158404284c104ae1dac12885df0fee041419b81db0f021fe422f80d501661d440db82690b11041612c825b005a0dd42f682f681ab0f24369409b85be026a060c19702dd02f615c83ff06fa02e417a8115002502e61ff80b8813b1fe43ed883f12f1025e37f86cf0dee21a405e409583ce0dec1ba8a8b02f90216559896080f709ec2be827e809f155c3f94025822a281a00bc4331709001616189508007000c1e68003000a005c1fd884b11f5005e00b850f0f9a10941c380030bbe1fec012884b07921ef423681250d5e1ac444b86b70e36244408285c0804b001447d83cd0005005e42e8002800b000c20285df035e000c1988003169e28fa001c0050f12000a002c751002e001400185b30f9a1f6c1cb85eb146a22241f68024802f1d441cb89cb000a000c2d987cd002e009608382c70139005e51a80028017002c16a4005973a000e001807b0009000e3ed839700060eec0128175012a005c38d8719009e1a9c44b82bf141216e427a40178fb6000c1dd8025072e05d44b787fb16021d44042839702ea005c3864095872e05d43e687fb085e1d4405b808501aa1c32042c66f0959013e1cb800302ea25bc01287db085e1e0416d88b907922842012c397004a030447d4025800a07ac453800307761f6c21787bd0796141c3ed87bd07960e5c0ba896f0f9a0eec00287fb085e2ac411e88a300b627ec15087e6800700143ed87fb072e10bc02781eb02ea1f342328003126e1a9401289fe800705d4001888e809f013c38686a7072e05d43e683870989013e04287db0ff610bc1cb804f017e08242dc89ea809f1a3c027879a810b00140f889370f2e013e3ed87fb072e05d43e68465070e10bc3fa89330d9a005e35384c4800b0e5c23a87db085e1fec0278719112e170423283870d6e104c18f85c502b2105404b871f0d9e021426880050516005c34982a707be0b8451e4005809e1c6c35387db070e00141cb842f07da0e6a027c7db0ff611941c3840d010a00141cb842f043a02541cd829d009e21543ad404f8ff62c0402784e0812b0e5c1f6408b805e0254045421d8ff611941c3842f0d461a9c346870d0b821714082c159082a025c209831f0bb217545ca80c3068e20ba042c0050a1e1f343b587db0ff611941c3842f020a1c6c38c871f0d4e225c35b86cf0b8208242e28413082a0c7c280809702b202144928796820b1f6c3fd8465085e1bd43c081050d4e1c3410e41058fb610bc3cb89250fcd02de1b2893d041102163ca893306d50016042839702ea1f6c00281050f9a10bc42a82db0f0208741cb83870e1a1a9c3ad4085867a1f6c00281050ff60e5c0ba87cd08ca0e1c2df8459085e06bc42a8601149e214c1e480850e361c6421386a7112e25541ce85c112220c9c0258a6e810b0f242328387085e17542a786170322)) (q (ReplayFast.packedGroup 6 0xc7e07c84e6863309c4139801e862718141be8a150b1620dc1b742598c0a0962183c18d0302161a180c37504f612fa11dc2450c5d07464cc89be825317bc0c5800b1346124c2f18ad3031a07241bf801b04760c1a005c903060200b40e8806d0252002c1e341df91a2064c0ef84e085e30e1c01d42b185620ca211cc03b0f0103d61fa82b901ea0d9c36a82390626007417842078332081a18ac46500990a4e1bc829286230f2404589c302490c3620883e48563285415889f7052e22040ad829b077a05fa185c1c30bad030606083be85230a4410d802c860f2a2c54a42078b5e1e020e4c20703ce17bc03e81c8817b02f43e0425b923618f439c40bd8f7e146c3e240b9817a096c05c430583da064c18d85e9050500ce1c686f90066147c53f43018ac2081a17dc3f90042297c016403783ce00da17bc4670e410bc6206845c85cb10342de42e1881a125216fc40d08bd0b2e206831485930c343e642af888a1f32150c4470f990a5e18387cc8523123c3e6428b89021f3213dc47d0f9909e623d87cc84e7110c3e6427188821f32136c43f0f99088618887cc843712343e6420d860a1f32105c30b0f9907e62948a1683ef086410d41f583e608820f7c01b0701059e0b3882a83bb01bc575403187fe00c20ecc5690151075603e83a2818b17bc062407d8bda01f20e3c1e7163502be1ca80ae815b17f405641bd83e606f2079cb3301e5029e37780a6824326cc09041af88321f320d6c5990ad22cc20d1c59902eb07743b5400380062bfa0b0c00307cd056e0018b0e82af000c3f7412d800625c2092c0030de50486001873a823f000c3f0411b8006101a082c0030ee103ce001880481c7000c30340db8006202a06bc00308110306001840a817f000c3d840b580061d5a054c0030fed029e00187ec811b000c275408b80062b5a037c00304161fda034c37705dd010600186c480732e640c585630059008e1f4839b073a0124416400380821fd40018039004601a40fb810480d3010401184ed0fe9018611982390345010642a80028073000c020800310aa000c5a580030072029c01187af0f4e000c0ba87cd0642148c3d48a4b0c65001e35585ce80070184300859d000605d403089950b66001c3c0840105b5018600185b7000601843ed889302e9018600185ad0ff216cc3fd80070f020184580875104e61c62030c0030b661fec24b8175000e0eec3618ab68007000c3d5806f0ff616a403787fb173a01a43de80690f9a01843fc8421092e0eec0038781071a0c643578897163101be03087cd000e1e04037876b01161fe42c78750811701bc3b5806900460b6408d85ab06ca0762037c86100d217440308497000e1e043fc806f0c022b7a037c7cd00c2108401180070f021d443de87f500021b2c45b40698d06001c030849700d21fec3b587cd08ca0fdc01182d90f022dcc20b805b117201bc3fc858f14b101be0038781047e046c2d5887706ca074c57785dc80c3018444a87da80c3000c3ed806f0bbe1fec1e880030f9a008c003878100021abc3de838d08da1eac0b083db0249000e01180030ff2018408d82d90af5018600187f90bee0f4400383dd0f0101060018039974a1fe2011c797008217ac2ef85d1004622245ce878913ea1dac2ff89cb000e1e0400183bb0f461d1c01c86ac8083008c00387810ff6010433e80610ed6022c05f885505b5022e0038781047e19f40fc85e70b4624dc3fc83c900061e8c325885702410106011804100c3218413d40418046010413d89b700c216ac493406182ea269c4b787fb000e26e2020c3fd000e1e0413d80d7171a13ba011c0230f2e01843de804101522e0420187510ff6023404540a983f222ba046c00709521e02045c0070b4e1e02030c403145901060fa88908047001c3c0802300821e4c2ef83d102c2180c18084010ff61dac2d08a530e8a08fc0e980010f3d010620185a303f207d42ce80070f02180c2f582da8047008c0f788af0f2d008e3b5802300261e5c02085bf02b60a82020c40317021dac00387810ff2208c02085b30f9a2d14210812d0e1a1ac45b84041800e1e043fd8065035a10aa011c0070f02067c1cc899503f222bc1eb879b00ca01043e685b30b5a1fec3fc823f0bb2038c38d87190cee1ac444b867f038e0ed41c8838f0c6e10d432486950ce603cc165820d00460232020c0070f022514358871b146a23ac3fd403980021aba007c5b70f9900262d687cc800f001c3de80db0e6a055c0048007016a16bc3fc83bb000600e405485b90ed607ec0ea87f30f562e043cb83d3001e019404585b30ff6030c32186b100fe1c5c1488041059219dc0ea8197144a0184060811f1041030e38d83d51231022e03287cd136a10845b886af0d6a1adc323867b082a104c03f89970182030c04582fb135d055e05a87da8013001c05a87f50f7a1f6c2d787f9001202de210803a801302d42d787f90b72001c2da87fb07762c0438c889700121c7c36780b711d225f41d2879881b702d400388b90b5e26542da87fb0b760b7a06bc1f910ed02d644980a784f20f4201cc03907a2000c5a9806f91261d1a01cc47f0b5e16d43a8899f00de045c01c86eb0f9901be0fa806f0b45002600185b902ea1eb400487a480df1fe4001806f04e21eaa037c5b511f6100c05f40298b521fea003c029000e) (q (ReplayFast.packedGroup 6 0x782028c0a900a60144056c0ad166d014602985ab124e00240f685af002201443a887bd0f020e3459586f703b101460c985fb04662b842a180068023014c0c985a900a2004429e85ab13ce026407780dd8bf614f40e840998bf616ac29e8099140101462fd823303e6073c338826b01a222ec2e781b5022625845d940118b521fec0548053002217ec0c980dd00a22cda06ec0a900a6004400485fb0b5603742d48193020a2cdc1fa80ef071622ec1d480b1047a1f6c442871b0c3206b2028c0511516266c54840118b521fec008800881df064c2fd88cd10f6280428e85cf0962060c5ab401180a60db42d581930bf6233443d82d901ba022c07787ab124e037402981930bf60e1c00881ed0b5e0a1447780df047a03c4232841d0d922212078c7d90e9a2c8c41c81e309b900461c38927025e04143a880110fb2213428440118fb600443b540ef8b56249c06e80b5017e047c103850881bb014c05bc0ad06d902660c985fb01ba14744f3818306f621ec585836e80bb03a412a82828023012c0cb86550b2629c430d86450c3a10b4218839f05320424152801100ba01fa049c24d0501014e05480358b521fec00480b7011a014c04980990e720794479803f03ce00d43ef818f01de1eba049c009006a02dc04987de816f002402980b701e223cc046803f013200d404585ab0fb6119407985d509f21c6c39586a7116503ce2a88b3e81e316ac01a80b715a216bc3ed87510f0206643d581e314ee1ccc1d186f90dee084c10a81fd04860904334863110d224d445e89e313a203c428687f2816f014c04680b703ce03be03087eb0b922eba05bc0090b56023401a80b7002603bc15c80f302a103be05b8121027611942d58035024a166437b8869123a29ca05bc13b08ca16ac0468035016e2b4409285d50e36186419e405380a61fd2049c7550a161bdc43485ab026d014e01a80530e16024c04585990dee21a42d580ef0011024e029870b006a042c371859910d6024a0a8c1510ea1024e08585ab0b5e024a085c053011a042c150818704b5042e2d5805300261c2c046803501de1c6c30c837f057203ce1fa829481df04dc3ed4053811a0eec097808d09a200d42df810502c61b8c2d580f30b321be437b886f0cd218c4434817900a61194233846b08d21af445487bf0f460a7c12281ff0aa2012c0a982990c5e18540aa86570d3a088c08583a1099a03bc17f851082f31b8c08285990df219a4437876705821d343dc88a50f4e0e0402581530532234c4678155087903ce2d5803502c61b8c082808d016e166437b886901e5058e08280350b5604ec0b1808b0b321bdc43481370011014e08285990dfe1b3c37b882710d21be4334805282c7023415e8b5480a71bf402987aa827700d43ed405183da0fd45928a2900a20d0a070c767128e1ee2029c1050b7e24743b68753032e0704399893500a6055411180e081e713dc4604093806a2bcc04986bd15e208fc19a409384c21df201ac7fb02760f2404685af02f2058c0498035066603ca01ac16302760f240468179079204b401a816082c7058c09d83c9011a05e42d785ab0e160e8c1f4838282c702341dd810502760f240bc85ab0bfa04b40b08163074625a411b823d01d624041408189004105e62fe844d16fe0e9c0f782bb076900d61b881ed0bfa05e425d8451006a297c5454371863600820bcc1ed06e20ddc0bc412183ca04820bcca8b006904ee3fd808d0b56116c2d7817901262adc04985ab15a200240f6831b0fea0cf437b88690d022c5c230823d039600d41e18b2500da04ec01643c38dee21a434487bd08da261446f85dc81270eec0494179811a16ac56885af02f20eec08287810b321bdc43488250ed50eee1198a2e82f31e040bc870b0b3105e63fa86f710d213e439b81ff0e49024e2fe82330106079c08c817901d6024a1dcc38713210ed632f836e8757153c1288796874b1eac399875087472b442eb871b0c320e762cc839987d21eaa105c377056e082a1cac12d0b310e4613c83be8417082c19c438f8e2a23c21c0c6e310f20d8a1bfc1250b310a561d3845505290db659b80a886cb25443de4051803201421b1c9c70baa11943dc435f88c611943e3435b94a2028412d434b910a25443dc43478492007a038c12300e1032e14b800c818f032c06342058b22081420a4335910a002214fc29f0cce1efa198c271063229d40c8853500be0a12197c55300190c8e2128b9684c717ec1338ac704c6173c2118a8c844710c421682230c261a1a188c5d506c6127a0ebca7f0e3104160828a5b03ae02d211bc23712d1041652d8104835709b45cd4151815205440abc3ff14cd054602081e30b321bdc43487fb027f1fd454f8680816f02a409f80b702a2290c15c84e501fe205c01f817716fe1d4402085990df21bdc3348869035606642d487fb160207ac578413f8572205c19140b782ee206419a8a430dbe0cc45cd87fb06220ae44688519027e0cac1978b010ff21c6c38c8619112e170419e811f016e055a19ac33514cd0cf63058750866b106c40c833102ee0ffc19e87fb0df21bdc19a889710d202f45808aa108ce07ac58f433d83b21d4219ac7fb0df21bdc44b88690b822a84580433187261d443fc8323015205dc3f9806f0fea166428d86f9013a225c4b98b9a864702a4190c1e30ea1) (ReplayFast.packedGroup 6 0x3bc05c8779023e29da01fc10b007e1d440948034807f1d443fd8035004a042c09d860507e6206c1d3841f007e2374016818d0f02000412387190a2e160c2a781830baa02c423086d70789042e0a9802501de02e40854153804a03bc0a2c3f906fa18144ed84bb01d6008446d817a80a700ec054814500a6042e0858034829f18141be852f015a1654074828b0322053a085c15102161d420a8c6f90729053e18c84be828b1d4401a80ef004a04dc029813b823e05842cc41378c0a09e458e813704e6236a09cc00110f904de3028279163a16540c8831880a702a40298034825f000c2cc41298006048608f859880a7009402980ef0242166401d811f0ea1048605c8002823f1be4085c0010f010426302830115160a0a056c52f015903f607e86f8820307a431184290b81038e21086ff0d9e1bdc434861908ca17545ca80970682156c134804c804b02a43ed8035004a038c3d583e10b3203bc37d8aad0ea21be444b842f0b8a05641f0886f0cd213444c681010fe61cd40f4804b049e1d0a071c0a901c61fea080c56d0a020dac19382f1073503f643784250e25038e07180250f561f6c1f08599006a0f840c980fc81c700943a88781006a000437c805181161662012c0250151005e37c86f7112e21a44c68016804b1fec01a8025019a1f6c3a880ef05720b1401282db00a21b8c2cc87810dee21a437c889701c606fc07940518ea21fec01282db006a1f6c077817700a203bc3c08177020216e437c86f7112e21a4071c98d0fe61dac00bcb87002e038c3114101837e04942cc80f38076030e37b886908ca10840dd888480a3030c2cc40258ea200d402880ef01e61fec0928599004a064c08040518ff603bc079802502ee064c01d86e30b3201443ed402583260094081c78101e3000437c837e81870fac3cb402592b20ae416280250dc6166437c861900021df43c5875d0f06030c3bd402587ea061c08180f111b6085c012877d0f16007c1f7850b00a20aba079c19301de03cc08485b90dc616640f581010fca200c3e380330075042612581ed164a097451485b91292057446d8229160a029410741018fb603f6028803a81e71e040cc821700021be42cc83c9024a03c636089c3007e106c1a740ef805e02a2043c5ed04ae0c142b0808681cf11cc2ec40e3930e18942ea85d708d208ea06ec78706362932003c0070251036e00382e481b3001c16f40bd800e02f204ec0070139031e0038324816f001c57a40a3800e2ba2049c0071021020e00380e280bf001c06d405384da18141f980b704f212f425d836901d60dd446e82d514420eba028c465010500be3f38007005e01441c987510ff216c4265809c80a3023401a802f0ff6014401787510fb60cfc0c98053000208e2029c4650a160fbc04140518df206b2017c02f011a0cfc0628b36805f00bc04640478f0216e43f9402f808e0cfc028802f0df1014602980d100a22cda017c0350ff61d440238605067e014c0008781166e017c01780d0808f028c3028053008e09b413c8369166d011e3f987fb0ea2014c05183f3067e064c3028035012619d438c8b3712da16942a785d50bae1184239823d06d2167c20d80af029e24240f6870d0e1e1dac33586dd032e227c41e804705f1024e4938605112e18c41048b37083625b406c854f0ad620f40b4840f0125028e19f8193006a014c1cb87510ff61fcc3de80d10df21bdc051886908da2e5406340d180de1662051c4cb092e225c318860d0412170c59b80a312da0c742a7883c818f249c1c680930e32271c59b854f12d9024e26588970c62000425b86b90c1a08242b9819d0852024a05bc3f30721014630280510d7e1692056c6050abe16042c18375020102665ac801e8127188c483865d0289017e0288a69089614d40c8809300be089c2af409386fa159402840838dfe1b3c37b88690df2225c4bc84210a2e0c42030c68910d20f641c68061018e2542004c0eb0011018643480610386271a030c68910d20f641c68951138e0d441d981730ab5014e05487ab0ea200d41f4804b14ee1be443780010d5208e2028c3f906fa2c7426184b3004100d600387f8805f18142d2819314ba145c4c7854f0abe039c09c40298b321bdc344886906a207c2004c2290125001e02980a9000e1cd400480290a7a0c4c2fc40118e3a24d2004c051005e002403085fb00a5002600480a9005e01440088007006a16a42d7809903a61fec3ed808308ca02b44e68726815b11944d889c909e6029a017c0a90b5200ba041c72509e61da2017c0070e6a1fec008808b0b5e16ac004876b03b61f6c23289c9015a1de423285990dee21a42ea8557172a221437c86b7083a0e1c0c781b1046a104c04b81a1005e0bf441040118152014c02881e7010608cc2fd80110a7a046418685ce813308cc2fd87eb04ed01462d78007054500a60548011867e001e0298007002216a404c401180a6001c29e89e70b56064c06e85a901dd001e0148053016e16bc004805100a6174400381050152004437180d10f721d8c07e877a81a3014400485ab071a11b44d040ad8eda27243c140078bf608cc0f98671039e09ac2d780d11176098c0c985fb119a21ec00340518152014c056805300a207b405481930bf6004400487e70fb61eac3de8a9f083a13c43cb88cd10f623bc11e88850236)))) (q (q (ReplayFast.packedGroup 6 0x23419f8b3703262b841bc801d062e01bc0188b8f0fb62a7c37c86f70c3214dc4b2889710d2153c2958017172a16144178533009d029e21c85d2813300040f98279163a16940b38318804700d401187e680af08fc0cf8869104e030437a40238ff6029c24b809900ae0ec43c087ab0732166437c86f710de225c061852b0045030e3c0876b047e067c43488270352030644f834d0181027e0258911013e1aa2053c05701161f9c3fd8057014d0306064847881330264021c08d067e2cdc18d80b105f5008e1f48387084a1aa40af8043004502de00080950c0a079c02e80b58a2e132c2af8586813b00041fc8201024e0e4204cc035067e015c18d808d166e064c045800b0ff6166437c88970c322cdc0468057014e1f643d48a9b01321bec10482910a2e0f1c036809c814f166437f86cf0dee21a437c889710de1c043c087db0f5614ac37d842f086a23541a085290c1e188c26c84db09a6207c0fc839b0bae1644304816d02e203da04ec55f157600b204dc22106c1015e02b833e8043181400083f3175a08040108a8b04a6120c20f83c1065a112c0878aa68043000404a81e707e62eb403c817d003a0afc19683070041019e0008113021a29a41a3405f8002064c0f983f31642073c455837b08960afc11680e9083e2abc524813c80af000402b83f3175a2cdc018801d15c1015e01a833f00ae1e0403387fb0fb6017c1f781a280cf000459b8ae1055e019a02bc057067d026602587f10fb2029c031c4210629017e23887db07de038a02bcb3700020fd4570800b00220ad442883bf00da0b841a982ea809706940004047847a2c42020c2710a72082a000c001015100be12180e6800f25e42e084250f4d000601a83210ea2001c017800100be2ae40ab80410f55000601d800080830e1c05a40018ea200bc02f8781018e066400086f90b320f2455c8a67074900e61368b9b16a9005e23b82430bb1001e01a87db002e0e4c3a8804114b600bc00380390b32027437c851710de27843d588d116a900e60208a5b0095005e3a887db0ff6010452d80390096166437c86f7112e21a44c680170a4e22f43b58555130e18844174017800e010452d804b0b321dbc00b85b90ff901063a881e300ae01043a8839303b2027437c851b0002011a02bc02f00820e4c00387df00ae10842cc86f9112e16d457140418ea21f6c02082db000e1fec0df8ab703b20fbc079404183c61fec0318041000e166437b886902722a7c154878080c71fec3ed802f037e07641f7813901861e0412580dd164e086c16482d3017e18b4060405f800e1fd202bc6e307c20fac3cd81770f5d012e017800707920f843d58a6716a900e63a880350fb604140908105005e0f241f083eb0f56299c0788776800f001c054401180160fd41df831b0521002e16782d115162c9a003c75103c6001a004c4210f4d001e05480350016001c00487510726017c01c812d0f7a1eac3b58735084a065c0258065002204c409a863e8073017c02b800b00121d441c980c50b6a051c01c405f80ae03bc05c84970016001c00487510726000c2da8a530f021ef43b5879700020e3403286410cea1abc1db816f0692018c04d4057806a00241c985b10ea2002c04c85b50011002e05480350012002c02b80ef010e017c066408787260df40a28a15109e03ac06c405f8012015c00587510b6a0e4c06281610071015e01a80090ea216d400580b70725002e0548057001600d202bc0ef001205dc2f7848507e60efc02b80850315002e077800902ee1d442da8102800f0024003800b0ea200d41c985b5025a00e633687808017001c00485b50ea20e4c005808b00be02dc01a400b8bde095c0438485007202c400540b7811604e405b8779070e24b205fc2cf1325001e054803501de0024003808701720332003c0ef00121d4400385b10b6a0e4c04cc6e30b321be4000877d0f061dec019c4630065001e05485ef04ae02640038034813300e41f98200800f17bc12b8177013216d41c980070a2e166445686f914fe1df2003c1770bde095c2da81df000d02661e48125040200e202fc09900bd02d6212892c81331e0405a82c7017d018646d809880a72e444e388250ef500fe16185d480130024054402580da097c0e540098ff61d4402980fd001200d401f80030ada166437c86f7112e15cc2dc87bd0f2e1fcc0308b870201002607e803f00a60094004811f01fe00d208fc48701d218141f980d3097a10dc1134009806a03f401f8053001203fe0b085990df221bc49d87aa8013009430280ef01fe0fcc302841f11020ea401682d5031a00243bf40fd81fa00d2085c0b1021503f601280ef017200fc029811f016203f208fc0b9021603f63d580fd0f79042e0858013028a0fe405c837d0c0a0bcc16e82d101b200b40c68008821705141fc80b90c0a09640c98a5d01b203ac1aa8008807f02a401f8750816303a4302837d021500fe01f802501de1e04058803502720584074860506fa042c09640b1806a02e409c83c9000603a43028487097a106c058849a81fb03f4478410b890e0fe4260403f815200fc01a40ff94d2064422788db1292162c4cc84a705aa2e8201fc03f0ea102c607f810a807f02c401f8025083603bc3c08139093603fc0b0810b889e2102058c035004a1d440588217033203bc05c83a48163) (q (ReplayFast.packedGroup 6 0x1bdc34487bd071a118c0ee403380020e4c0f388c901421fac02d828f01921b8c2cc86f90dee225c3448979145616c405e402f80060232011c7850ef2236404f401b800221944a282110f461d845014003800600d200ac057004d000e0008003002e0e4c0b58781019a005424b807d0172021c1dc812d0e6a02143b587ab0f7a067c21280650036190433a86af02de071445083490c5204cc329807f01020124072401b80020e4c05c8087077217bc437839b053a285450784e114ea007c06a897a802b0004001816b019a005c2d883930fe61f6c1f785990df200cc44b87bd12f2005428b8001141e285400f816b0b620e4c27084e3055a044409582cb0916053401e8185005a268c2b082d106e60d82001c001002e16c449384cb0726000c19f81d50f021eac3b5819f0645000e00b85b107261f9c3f9833f166e000c06287db103a287200ac0010bde095c52088c9039201b40c58a48800700040f985ef0792006c0628bad00060054033805f090a045456581b4803700041e481930bde2b8409282bf146d005e01a80170ff50066037802300d5005e3c080510036006400b80d10dee03fc434823f06c9005e00c802f003601443c0801700720e5423887f4807300040f387eb051e0074018835a8033003c00b8781003600bc00c8039074608fc3b54019800200bc00d8051002e013c02080eb04622d1c0cd86f710d2003c000801903ce2c5c11e872314f201e2020c001002e014400d802f051e2d54138804f00822b4402985170656015423085d50e361eac30c8b5c80ab00040d78059025a28cc501405386ee0adc1388339041a0a5c16b892313aa0002027c00103560d6a017c0510dc6166430c80c700a21b8c2cc86f710d2006c007813e803701443c0801709a215b4027806900aa0ee400d8061025e051c37c86f710de225c434802f00a61eac21280a714c224441cd8219064e0dac2ab810080c3005c028804f00d2015400d8605025a166437c86f7112e21a402987ab0a9e298428b825080370004034816b019a004e000809503ce05ac0098061003608c4296817d055a2a2c16682ee80c300040b58013012a181446d828f04a2165415b818d05de0b1405d40558002005c05c812f0dee21a403b80530a9e0184075823100aa113c50983ad0566023c07840618c0a020c15d80608107000446d836709ce0464534801f075a0dec00683390612036a03bc0010c0a079c04a87eb11b60a3c15d844b06ce0eb419c800d0606139c54581b304fe069c13e40698dc6166430c80c680af00040f387eb11b62342027c001002e05ac0288781019a0b6402784970c0a02e40a7837d02a2225c034812d0b321bdc43480570f5608bc053827500ee0eac46d8273166a11840d4406980e601a2027c001002e05ac06686e30b321bdc4348083004e013a041c06b009d01de2eb882513a209943b64073800218140f3801b01d609cc0be8301151501a6000816b0026003c04a860511b60a3c2ca825104e20adc0c6806906720d5c2b5406f800202540f387eb04da236c14782bb06ce0ce406583ac804f046c00982930002004c0f38a75051e2a9c29682ad05ea291401384e080d700040f387eb11b60a3c15d82af11a2056a028c781002e01ac0288b5502ee1eac212806f00e60e7437c86f701fe225c43488250b8215bc3fa40738002079c4f780bf01b501be028801716aa05dc3d5806b0f0203f43ed89890e350146000806b002e05ac0668177002601441fc814506fa02b416e82f501ee036426f80b315810146077805080d70ec43c0801700de2d540bb806b00e6125c06186f7073901ce3d587db0116273c21786f90dee1bfc04b889710d21b3c1a0821d0fe901ae000801702ee079c04e808b13de020c2cc80e30dee21a4035406f80021e0400b84d10ada05ac066813700de05dc04585990df21bdc37f886f112e21a441386cf0f56029c03b87db11aa1bec21785c506820404193826f00e60e82080c2190c460dac0fb830a80ef01dc3b5406f800204dc0b5806f01b903fe238876e817f00040f383f9014208040098329024e0ab405f83bf05da0c3c1848a57095e2a2c1a240fd810603f411e80ff047e2b9c232876681ff00040f380e3051e007403c888300da28345d98117176903f644287da81ef18141fc837d0b2a0944179818d017502b605880ac81e700040b581e7039a01b4078c0ad01b503be30c808b018d039e000816b04f2079c04a81cd14722574194811906322cd41478091052e06ba071c00103ce00641188b2d168e0652035c00103ce0a3c0078b17047a072c0358297017d037600081e702d627bc0098a3906520ab416780bf142a138417782c914ea009e2bf8026819300040c3833701e9031e3ed80638096018a060c00102d6079c3f5828f11b6007415d83670652036c184830f02922a2c03c406f8002079c3f589ef051e0ca40bf82af11020a5c1de862c804700040b581e70fd6236c14782bb055e0eb41b382b0802f00d43fd801700461e043b587bd171e20a457d405780ae1d8a027ca9f0351005e00b87e680532cdc1ff81f4802f00040f380230f021fec3de804f0f5623c411782f7079e0e1437c86f70fb6225c43482e30a56029c00b89d1005208741c785d90bae15643fa84610fe6181404a8331097e2cd40748106809f00040f387eb0f7a) (ReplayFast.packedGroup 5 0x5e01080e7067d004600080070006074c0b58011002e2e9c00c899d166e10940c9860506fa297405885a5016a153c01f8b1108c208f40578b1c803300040c9860507e62eb4033805f027a2b1c45f80e901a62b8200bc007002e00040b58b36802f181404c4011800205ac0218006801f000403981930212003c10681af00b2024450182671105003e0008a751682007a003c009000e003c19f80150199003e3fd804b000e003c37180030fb60d7c2108011009a1ef435386b1130a01d435487aa80230004570800303a61fac003800f02d60d7c21087bd166e0e341bc8011124e132c104883b14fe1c1c3c087190d1a08141a54011800210840c9898f00562a2c2c2854f06c6250438f82110d9e1b1c06f8b92801f003c003801100d6009c0664011867e003e3ed87fb000205ac59b8001000e05ac00181d30022046c3de800f08ce005c38687110d4e1ac436787ab085e0a2200bc4cb143e1eaa008c00115c20abc00580d700e20922005c00115c20abc0c982b5075a0e9c00581b3028204f41738123001a0a5c14d400b80022b8415782b5075a0cbc14b831b05360b340e38a8b06ba00b2003c007001305d400140078002000c0e9800700120cfc060895d0652036c297897501990026003833f0032037406640078002005c3c0800302d62cdc000831b005e05ac0c981d30016004400480070fb6008c49384cb04121c1c434868d0ff62214232820506461eaa011c02b0a2e075c011402f800229340e3402b86e615742c240238002145c4c7897904621c4436787fb110a119411e84a101be01ea004c00107ea0022008c001001605ac18d81d300220a441e3806d005a0cec1b98023099600ac2a78359005e1c1c10485c3083608440d78059036d00be49387fb0db221a42eb823d01122c9434d82870fe61eac489820302860e2431a402b8002008c0c9858506c2024c19582c9037a2ca456d40238aba026a00bc597000500265708379056a0baa003c4250011000e01a80170b6200040018007005e1eac27c87f30e6a0fa428d8a33145d000e00187f4803b00042f881e704ae290446480e3006e02ac506828f05d2017408b80f9056e2994015818105ae295c2f2400780062d540178157000d006e00085f101c60a3c00e8030800f00d40018b55005e000c00b83930066022c2cc86f90dee225c34480070fb6225c43782d909a20e4c210886502b2008c21a801b0fea1494313869110de1dac3d5819f070e0e6c14682a6803700041c981e714822324055805b003500ce3ed8003005e00f437c8017006600e201ec59902ee1b8a01cc001002e0e4c44b89790a2e087c07a86e30b32))) (q (ReplayFast.packedGroup 4 0x9c00682ab0dc600b400e81a30dee1a2437c8897099600ec4bc802a803b000c011801f0016092c008831b014a052c107400183a60074001800b0026003c385801913ee2b6c000401b864e006a017c6f70d121864031835f0f8e251c3ba402d8b72000a015c0e10f7211b43f24001839a0002014c1cf0001009e08e800080470114000400d801a0002010cae10001007e1158000803b2574000401b809629ba00cc0fb0001005e3f58000802725ac00040118d8e0002007c1b70001002e1128000801307cc00040078076000e000800700060024385800b001e01f412d801b0039003e001800903a6001c385800b001e000452085ef07e211bc0008a410fd60a3c46d82bb063d002e19f8009801200040508001000e075404640078006001c005800f9502079439c400b800605d400080a1011a001e01a800b00061c2c00580cd0016001c009833e8017000c0ba8011000e002c3fd800102d6064c05b800f166e25b42a787ab09fe1ef2007c00102d600a2005c0070ff6000400181d302d6064c05b800b166e181452e85a50a9e003c20d8047015d003e0008a5d0a9e181400b81cf151609ec007401783260424302821104ce170c38388690baa118400783048017000400181d302d6002c59b4011800600443858011000e008400b80f3067d) (q (ReplayFast.packedGroup 3 0x21bc44b84990b8a006c2e0400b800a002400187ab000207ec3ed808b0b3210bc37c886f112e17142e08159000e1264193809e80130014001801302ca033405c81770fb61b8c00a803b0e1600bc01e4005800616d419f808d0006002c01a800d0f5600b426580090f7a003c00e8605005208f43fd8003000a00ea007c0030016006412580290022181407680cf0f0d0026016833f0012000c0058b37011a005c00e8605016200a412681b914d6003a00ec035001a1eac051808b041222640d14017867e0024001800b011a00641258025008603b4008400d806a000c19f808d166e002400b801f004600c42da802106f2) (ReplayFast.packedGroup 1 0x5480030b6a00d400480050006004c06681650016001c085812d0f5610941c3800103f6166443f86f90092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440934 : (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) p2440934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  intro h32 h51 h52 h58 h59 h64 h76 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u12 := (R (R (R Z4026 u51 51) u76 76) u115 115)
  have u96 := (R (R (R Z4096 u32 32) u51 51) u115 115)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4160,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1434,Z2261,(R u96 Z3308 96)⟩,⟨(R u12 Z552 12),(R u96 Z1637 96),Z2412,Z3593⟩,⟨Z847,(R Z1875 u5 5),Z2700,Z3864⟩,⟨(R u71 Z1155 71),(R Z2060 u72 72),(R Z2906 u116 116),(R (R Z4084 u51 51) u115 115)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1502 u32 32),Z2332,Z3353⟩,⟨(R u6 Z651 6),Z1701,(R Z2458 u64 64),Z3690⟩,⟨Z925,(R u6 Z1918 6),Z2762,Z3886⟩,⟨(R u57 Z1231 57),(R Z2143 u58 58),(R (R Z3101 u122 122) u123 123),Z4112⟩⟩,⟨⟨(R u12 Z424 12),Z1549,Z2357,Z3433⟩,⟨(R u7 Z697 7),(R Z1744 u66 66),Z2486,Z3746⟩,⟨(R Z1003 u116 116),(R u7 Z1967 7),Z2792,Z4048⟩,⟨(R Z1344 u59 59),(R (R Z2219 u105 105) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4128⟩⟩,⟨⟨(R u12 Z480 12),Z1579,Z2382,Z3521⟩,⟨(R u12 Z746 12),(R u52 Z1811 52),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3817⟩,⟨(R u70 Z1097 70),Z2005,Z2840,Z4066⟩,⟨Z1390,Z2235,(R u125 Z3241 125),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1451 u61 61),(R Z2274 u76 76),Z3317⟩,⟨Z599,(R u1 Z1644 1),Z2416,Z3610⟩,⟨Z863,Z1884,Z2712,Z3874⟩,⟨(R u96 Z1194 96),(R u57 Z2072 57),(R Z2910 u116 116),Z4088⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1510 96),Z2337,Z3376⟩,⟨(R u70 Z668 70),(R Z1718 u2 2),Z2464,Z3713⟩,⟨(R (R Z947 u67 67) u115 115),(R u6 Z1925 6),Z2770,Z4036⟩,⟨(R Z1292 u58 58),(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3132 121) 125),Z4116⟩⟩,⟨⟨(R u12 Z434 12),(R Z1555 u32 32),Z2362,Z3441⟩,⟨(R u7 Z704 7),Z1751,(R u57 Z2497 57),Z3758⟩,⟨(R Z1051 u69 69),(R u7 Z1976 7),Z2797,Z4053⟩,⟨(R (R Z1370 u89 89) u123 123),Z2223,(R u125 Z3186 125),Z4132⟩⟩,⟨⟨Z513,(R u96 Z1618 96),Z2390,Z3564⟩,⟨(R u96 Z775 96),Z1836,(R (R Z2593 u116 116) u122 122),Z3830⟩,⟨Z1110,Z2022,(R Z2855 u115 115),Z4070⟩,⟨Z1403,(R u12 Z2239 12),Z3296,Z4148⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1481,Z2283,Z3321⟩,⟨(R Z627 u69 69),(R u1 Z1655 1),Z2425,Z3635⟩,⟨Z880,Z1892,(R Z2726 u61 61),Z3878⟩,⟨(R u96 Z1204 96),(R u57 Z2080 57),(R u57 Z2928 57),Z4104⟩⟩,⟨⟨(R u1 Z379 1),(R u96 Z1519 96),Z2342,Z3384⟩,⟨(R u70 Z676 70),Z1725,Z2470,Z3719⟩,⟨(R u52 Z955 52),(R u70 Z1947 70),Z2781,Z4040⟩,⟨Z1309,Z2170,(R u125 (R u121 Z3142 121) 125),Z4120⟩⟩,⟨⟨Z454,(R u96 Z1564 96),Z2369,Z3469⟩,⟨(R u71 Z720 71),Z1777,Z2541,Z3763⟩,⟨(R u6 Z1063 6),(R u71 Z1991 71),Z2808,(R (R Z4057 u51 51) u115 115)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u12 Z2227 12),Z3211,Z4136⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u96 Z1624 96),Z2396,Z3570⟩,⟨(R u1 Z802 1),(R Z1849 u116 116),(R u52 Z2661 52),Z3840⟩,⟨(R u7 Z1129 7),Z2042,Z2862,Z4074⟩,⟨Z1410,(R u12 Z2243 12),(R u96 Z3300 96),Z4152⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1490,(R Z2324 u105 105),Z3333⟩,⟨(R u6 Z642 6),(R u65 Z1679 65),Z2437,Z3661⟩,⟨Z889,(R u6 Z1909 6),Z2754,Z3882⟩,⟨(R u57 Z1223 57),Z2124,(R (R (R Z3075 u58 58) u59 59) u64 64),Z4108⟩⟩,⟨⟨(R u65 Z399 65),Z1525,Z2348,Z3390⟩,⟨(R u7 Z688 7),Z1733,Z2476,Z3735⟩,⟨Z988,Z1952,Z2785,Z4044⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z2195 u59 59),(R u125 (R u121 Z3149 121) 125),Z4124⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u96 Z1569 96),Z2376,Z3491⟩,⟨(R u71 Z729 71),Z1799,(R u52 Z2553 52),Z3801⟩,⟨(R u6 Z1077 6),(R u71 Z2000 71),Z2821,Z4061⟩,⟨(R u12 Z1383 12),Z2231,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4140⟩⟩,⟨⟨(R u12 Z543 12),(R u96 Z1630 96),Z2404,Z3578⟩,⟨(R u65 Z821 65),Z1860,(R u52 Z2665 52),Z3859⟩,⟨(R u71 Z1144 71),Z2049,Z2889,Z4079⟩,⟨(R u96 Z1419 96),Z2254,Z3304,(R (R Z4156 u51 51) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4161,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1439,Z2263,(R u96 Z3309 96)⟩,⟨(R u12 Z553 12),(R u96 Z1638 96),Z2413,Z3595⟩,⟨Z854,Z1879,Z2706,Z3866⟩,⟨(R u71 Z1156 71),(R Z2061 u72 72),(R Z2907 u116 116),Z4085⟩⟩,⟨⟨(R u7 Z296 7),(R Z1505 u32 32),Z2333,Z3372⟩,⟨(R u6 Z653 6),Z1707,(R Z2460 u64 64),Z3707⟩,⟨Z926,(R u6 Z1921 6),Z2764,Z4032⟩,⟨(R u57 Z1234 57),Z2154,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4113⟩⟩,⟨⟨(R u12 Z425 12),Z1550,Z2359,Z3434⟩,⟨(R u7 Z700 7),Z1746,Z2487,Z3749⟩,⟨Z1022,(R u7 Z1968 7),Z2793,Z4049⟩,⟨(R Z1345 u59 59),(R (R Z2220 u105 105) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4129⟩⟩,⟨⟨(R u12 Z481 12),Z1586,Z2383,Z3522⟩,⟨(R u12 Z752 12),Z1812,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3823⟩,⟨(R u70 Z1099 70),Z2011,Z2841,Z4067⟩,⟨(R u12 Z1391 12),(R u12 Z2236 12),(R u125 Z3251 125),Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4165,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1453 u61 61),(R Z2275 u76 76),Z3318⟩,⟨(R Z601 u5 5),(R u1 Z1647 1),Z2418,Z3613⟩,⟨(R Z868 u2 2),Z1886,(R Z2721 u61 61),Z3875⟩,⟨Z1196,(R u57 Z2074 57),(R Z2911 u116 116),Z4089⟩⟩,⟨⟨(R u71 Z313 71),Z1512,Z2339,Z3378⟩,⟨(R u70 Z670 70),Z1721,Z2465,Z3715⟩,⟨(R (R Z948 u67 67) u115 115),(R u70 Z1941 70),Z2771,Z4037⟩,⟨(R Z1293 u58 58),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3136 121) 125),(R (R Z4117 u51 51) u115 115)⟩⟩,⟨⟨(R u12 Z437 12),(R u96 Z1561 96),Z2366,Z3443⟩,⟨(R u7 Z706 7),(R (R Z1769 u3 3) u51 51),(R u57 Z2505 57),Z3759⟩,⟨(R Z1053 u69 69),(R u7 Z1977 7),Z2803,Z4054⟩,⟨(R (R Z1371 u89 89) u123 123),Z2224,(R u125 Z3193 125),Z4133⟩⟩,⟨⟨Z516,(R u96 Z1619 96),Z2392,Z3566⟩,⟨(R u96 Z781 96),(R Z1846 u116 116),(R u52 Z2658 52),Z3833⟩,⟨(R u7 Z1124 7),Z2025,(R Z2858 u115 115),(R (R Z4071 u51 51) u115 115)⟩,⟨Z1405,Z2240,(R u96 Z3297 96),Z4149⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1486,(R Z2297 u61 61),Z3327⟩,⟨(R Z628 u69 69),(R u1 Z1656 1),Z2427,Z3641⟩,⟨Z882,(R Z1902 u69 69),(R u125 Z2734 125),Z3879⟩,⟨(R u96 Z1207 96),(R u57 Z2081 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4105⟩⟩,⟨⟨(R u1 Z382 1),(R u96 Z1520 96),Z2343,Z3385⟩,⟨(R u70 Z677 70),Z1727,Z2471,Z3722⟩,⟨(R u52 Z961 52),(R u70 Z1949 70),Z2782,Z4041⟩,⟨Z1312,(R Z2191 u59 59),(R u125 (R u121 Z3143 121) 125),Z4121⟩⟩,⟨⟨Z457,(R u96 Z1565 96),Z2371,Z3472⟩,⟨(R u71 Z721 71),Z1783,(R u52 Z2542 52),Z3769⟩,⟨(R u6 Z1067 6),(R u71 Z1993 71),Z2814,Z4058⟩,⟨Z1375,Z2228,Z3231,Z4137⟩⟩,⟨⟨(R u12 Z528 12),(R u96 Z1625 96),Z2398,Z3572⟩,⟨(R u1 Z804 1),(R Z1850 u116 116),(R u52 Z2662 52),Z3841⟩,⟨(R u7 Z1130 7),Z2043,(R u52 Z2865 52),Z4075⟩,⟨(R u96 Z1412 96),Z2250,Z3301,(R (R Z4153 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1491,Z2329,Z3337⟩,⟨(R u6 Z644 6),(R (R Z1687 u105 105) u113 113),Z2439,Z3663⟩,⟨(R Z892 u66 66),(R u6 Z1912 6),Z2755,Z3883⟩,⟨(R u57 Z1225 57),(R Z2138 u58 58),Z3097,Z4109⟩⟩,⟨⟨(R u65 Z405 65),Z1532,Z2351,Z3425⟩,⟨(R u7 Z691 7),Z1736,Z2482,Z3737⟩,⟨Z998,Z1958,Z2786,Z4045⟩,⟨(R (R Z1320 u89 89) u122 122),Z2203,(R u125 (R u121 Z3150 121) 125),Z4125⟩⟩,⟨⟨Z474,(R u96 Z1570 96),Z2378,Z3495⟩,⟨(R u71 Z730 71),Z1800,(R u52 Z2554 52),Z3803⟩,⟨(R u70 Z1089 70),(R u71 Z2002 71),(R Z2829 u51 51),Z4062⟩,⟨Z1384,(R u12 Z2232 12),(R (R Z3236 u59 59) u64 64),(R (R Z4141 u51 51) u115 115)⟩⟩,⟨⟨(R u12 Z549 12),(R u96 Z1634 96),Z2409,Z3579⟩,⟨(R u65 Z824 65),Z1866,(R u52 Z2666 52),Z3860⟩,⟨(R u71 Z1146 71),Z2051,Z2895,Z4080⟩,⟨Z1428,Z2255,(R u96 Z3305 96),(R (R Z4157 u51 51) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4162,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1440,Z2266,(R u96 Z3310 96)⟩,⟨Z580,(R u96 Z1639 96),Z2414,Z3596⟩,⟨Z856,Z1880,Z2707,Z3868⟩,⟨Z1158,(R u57 Z2067 57),(R Z2908 u116 116),Z4086⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1508 96),Z2335,Z3373⟩,⟨(R u70 Z661 70),Z1710,(R Z2461 u64 64),Z3708⟩,⟨Z929,(R u6 Z1923 6),Z2767,Z4033⟩,⟨Z1269,Z2161,(R (R Z3103 u116 116) u123 123),Z4114⟩⟩,⟨⟨Z431,Z1552,Z2360,Z3437⟩,⟨(R u7 Z701 7),Z1747,(R u57 Z2493 57),Z3756⟩,⟨(R Z1025 u5 5),(R u7 Z1973 7),Z2794,Z4051⟩,⟨(R Z1346 u59 59),(R Z2221 u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4130⟩⟩,⟨⟨(R u12 Z484 12),(R u96 Z1615 96),Z2385,Z3524⟩,⟨(R (R Z763 u8 8) u32 32),Z1821,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3824⟩,⟨(R u70 Z1102 70),Z2016,(R Z2853 u115 115),Z4068⟩,⟨(R u12 Z1395 12),Z2237,(R Z3262 u123 123),Z4146⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4166,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1454 u61 61),Z2276,Z3319⟩,⟨(R Z602 u5 5),(R u1 Z1649 1),Z2419,Z3620⟩,⟨Z873,Z1889,(R Z2722 u61 61),Z3876⟩,⟨(R u96 Z1198 96),(R u57 Z2076 57),(R u57 Z2926 57),Z4102⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1513,Z2340,Z3380⟩,⟨(R u70 Z673 70),Z1722,Z2468,Z3716⟩,⟨(R (R Z950 u67 67) u115 115),(R u70 Z1944 70),Z2776,Z4038⟩,⟨(R Z1294 u58 58),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3137 121) 125),Z4118⟩⟩,⟨⟨Z440,(R u96 Z1562 96),Z2367,Z3445⟩,⟨(R u71 Z714 71),Z1773,(R u57 Z2506 57),Z3760⟩,⟨(R Z1055 u69 69),(R u7 Z1978 7),Z2804,Z4055⟩,⟨(R (R Z1372 u89 89) u123 123),Z2225,(R u125 Z3194 125),(R (R Z4134 u51 51) u115 115)⟩⟩,⟨⟨Z519,(R u96 Z1620 96),Z2394,Z3568⟩,⟨(R (R Z787 u72 72) u76 76),Z1847,(R u52 Z2659 52),Z3835⟩,⟨(R u7 Z1126 7),Z2028,Z2859,Z4072⟩,⟨(R u96 Z1406 96),(R u12 Z2241 12),Z3298,Z4150⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1487,(R Z2299 u61 61),Z3328⟩,⟨(R u6 Z638 6),(R u1 Z1659 1),Z2432,Z3642⟩,⟨Z884,(R Z1903 u69 69),(R Z2749 u113 113),Z3880⟩,⟨(R Z1212 u72 72),(R u57 Z2083 57),Z3052,Z4106⟩⟩,⟨⟨(R u1 Z386 1),(R u96 Z1522 96),Z2345,Z3386⟩,⟨(R u70 Z679 70),Z1730,Z2472,Z3724⟩,⟨(R u52 Z967 52),(R u70 Z1950 70),Z2783,(R (R Z4042 u51 51) u115 115)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2193 u59 59),(R u125 (R u121 Z3144 121) 125),Z4122⟩⟩,⟨⟨Z466,(R u96 Z1566 96),Z2372,Z3486⟩,⟨(R u71 Z723 71),(R (R Z1795 u67 67) u115 115),Z2547,Z3771⟩,⟨(R u6 Z1074 6),(R u71 Z1994 71),Z2815,Z4059⟩,⟨Z1377,Z2229,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4138⟩⟩,⟨⟨(R u12 Z530 12),(R u96 Z1627 96),Z2399,Z3574⟩,⟨(R u1 Z811 1),(R Z1851 u116 116),(R u52 Z2663 52),Z3854⟩,⟨(R u71 Z1139 71),Z2045,(R Z2883 u64 64),Z4076⟩,⟨(R u96 Z1414 96),Z2251,Z3302,(R (R Z4154 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1499,Z2330,Z3339⟩,⟨(R u6 Z647 6),Z1693,Z2450,Z3670⟩,⟨(R Z894 u66 66),(R u6 Z1914 6),Z2758,Z3884⟩,⟨(R u57 Z1226 57),(R Z2140 u58 58),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4110⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1534,Z2353,Z3427⟩,⟨(R u7 Z694 7),(R Z1741 u66 66),Z2484,Z3739⟩,⟨(R Z999 u116 116),(R u7 Z1962 7),Z2790,Z4046⟩,⟨(R Z1321 u122 122),Z2205,(R u125 Z3155 125),(R (R Z4126 u51 51) u115 115)⟩⟩,⟨⟨(R u12 Z477 12),Z1571,Z2379,Z3517⟩,⟨(R u71 Z732 71),Z1803,(R u52 Z2557 52),Z3806⟩,⟨(R u70 Z1093 70),(R u71 Z2003 71),Z2835,Z4063⟩,⟨(R u12 Z1385 12),(R u12 Z2233 12),(R (R Z3237 u59 59) u61 61),Z4142⟩⟩,⟨⟨(R u12 Z550 12),(R u96 Z1635 96),Z2410,Z3589⟩,⟨(R u65 Z830 65),Z1869,(R u52 Z2667 52),Z3861⟩,⟨(R u71 Z1148 71),Z2054,Z2900,Z4082⟩,⟨Z1430,Z2257,(R u96 Z3306 96),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4163,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1450 u61 61),(R Z2272 u76 76),Z3311⟩,⟨Z590,Z1640,Z2415,Z3602⟩,⟨Z860,Z1883,Z2710,Z3873⟩,⟨Z1176,(R u57 Z2070 57),Z2909,Z4087⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1509 96),Z2336,Z3375⟩,⟨(R u70 Z664 70),(R Z1716 u2 2),Z2463,Z3710⟩,⟨Z935,(R u6 Z1924 6),Z2768,Z4034⟩,⟨(R Z1291 u58 58),(R (R Z2164 u105 105) u122 122),(R (R Z3104 u116 116) u122 122),Z4115⟩⟩,⟨⟨(R u12 Z433 12),Z1553,Z2361,Z3439⟩,⟨(R u7 Z703 7),Z1748,(R u57 Z2496 57),Z3757⟩,⟨(R Z1027 u5 5),(R u7 Z1974 7),Z2796,Z4052⟩,⟨(R Z1348 u59 59),(R (R Z2222 u105 105) u123 123),(R (R Z3183 u58 58) u61 61),Z4131⟩⟩,⟨⟨(R Z500 u3 3),(R u96 Z1616 96),Z2388,Z3563⟩,⟨(R u96 Z768 96),Z1834,(R (R Z2592 u113 113) u122 122),Z3829⟩,⟨(R u70 Z1103 70),Z2019,(R Z2854 u115 115),Z4069⟩,⟨(R u96 Z1402 96),(R u12 Z2238 12),Z3295,(R (R Z4147 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4167,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1475 u89 89),Z2281,Z3320⟩,⟨Z607,(R u1 Z1650 1),Z2421,Z3632⟩,⟨Z876,Z1890,(R Z2725 u61 61),Z3877⟩,⟨(R u96 Z1200 96),(R u57 Z2078 57),(R u57 Z2927 57),Z4103⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1518 96),Z2341,Z3382⟩,⟨(R u70 Z674 70),Z1724,Z2469,Z3718⟩,⟨Z951,(R u70 Z1946 70),Z2780,Z4039⟩,⟨Z1307,(R Z2169 u122 122),(R u125 (R u121 Z3138 121) 125),Z4119⟩⟩,⟨⟨Z453,(R u96 Z1563 96),Z2368,Z3446⟩,⟨(R u71 Z717 71),Z1774,(R Z2511 u51 51),Z3762⟩,⟨Z1057,Z1979,Z2806,Z4056⟩,⟨(R Z1373 u123 123),Z2226,(R Z3210 u122 122),Z4135⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u96 Z1621 96),Z2395,Z3569⟩,⟨(R u1 Z798 1),(R Z1848 u116 116),(R u52 Z2660 52),Z3837⟩,⟨(R u7 Z1127 7),(R Z2034 u8 8),(R u52 Z2860 52),Z4073⟩,⟨(R u96 Z1408 96),(R u12 Z2242 12),(R u96 Z3299 96),Z4151⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1488,(R Z2302 u61 61),Z3331⟩,⟨(R u6 Z641 6),(R u65 Z1670 65),Z2435,Z3654⟩,⟨Z886,Z1905,Z2753,Z3881⟩,⟨(R u57 Z1220 57),Z2117,(R u52 Z3072 52),(R (R Z4107 u51 51) u115 115)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1523 96),Z2346,Z3388⟩,⟨Z682,Z1731,Z2474,Z3733⟩,⟨Z978,(R u70 Z1951 70),Z2784,Z4043⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2194 u59 59),(R u125 (R u121 Z3148 121) 125),Z4123⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R u96 Z1567 96),Z2374,Z3488⟩,⟨(R u71 Z727 71),(R (R Z1798 u67 67) u115 115),Z2548,Z3799⟩,⟨(R u6 Z1076 6),(R u71 Z1997 71),Z2820,Z4060⟩,⟨(R u12 Z1378 12),(R u12 Z2230 12),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4139⟩⟩,⟨⟨(R u12 Z533 12),(R u96 Z1628 96),Z2401,Z3575⟩,⟨Z814,Z1858,(R u52 Z2664 52),Z3858⟩,⟨(R u71 Z1142 71),Z2048,Z2888,Z4078⟩,⟨Z1416,Z2252,(R u96 Z3303 96),(R (R Z4155 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1500,Z2331,Z3341⟩,⟨(R u6 Z650 6),Z1698,(R Z2456 u64 64),Z3684⟩,⟨Z900,(R u6 Z1915 6),Z2761,Z3885⟩,⟨(R u57 Z1229 57),(R Z2141 u58 58),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4111⟩⟩,⟨⟨Z421,Z1547,Z2356,Z3432⟩,⟨(R u7 Z695 7),(R Z1742 u66 66),Z2485,Z3742⟩,⟨(R Z1001 u116 116),(R u7 Z1965 7),Z2791,Z4047⟩,⟨Z1322,(R (R Z2217 u105 105) u123 123),Z3158,Z4127⟩⟩,⟨⟨(R u12 Z478 12),Z1572,Z2380,Z3519⟩,⟨Z739,(R u52 Z1809 52),Z2586,Z3816⟩,⟨(R u70 Z1095 70),(R u71 Z2004 71),Z2836,Z4065⟩,⟨(R u12 Z1389 12),Z2234,(R u125 Z3240 125),Z4143⟩⟩,⟨⟨(R u12 Z551 12),(R u96 Z1636 96),Z2411,Z3591⟩,⟨Z845,(R Z1874 u5 5),(R u52 (R Z2668 u51 51) 52),Z3863⟩,⟨(R u71 Z1153 71),(R Z2059 u72 72),Z2901,Z4083⟩,⟨Z1431,Z2260,Z3307,Z4159⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
