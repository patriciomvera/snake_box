import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 203416228479026) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 3424633) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672799) (lf 136354877866086) (lf 69823216672799) (lf 69823216672799)) (lf 999920078253801626)) (node (node (lf 385031) (lf 3187075) (lf 385031) (lf 385031)) (node (lf 1053937981860438178) (lf 1187975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 53332690051161)) (node (node (lf 47832447049751) (lf 3375401) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 16644186232) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974313) (lf 116560715481146) (lf 101717107974313) (lf 101717107974313)) (lf 121510599237829) (lf 139104396091565))) (node (node (node (lf 1597587) (lf 2089147) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 3408255) (lf 127004935774371) (lf 127004935774371)) (lf 4228259873) (lf 139103053766869)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 14362402902) (lf 11879686315) (lf 11879686315)) (lf 118211393151171) (lf 123709890961617)) (node (node (lf 48930482233367) (lf 3260721) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363464594523139899412) (lf 15704342552) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 8120999977)) (node (node (lf 14966841503) (lf 3178845) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455804051482) (lf 126457259802696) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12617996333166656897046) (lf 69826438324303))) (node (node (node (lf 581639) (lf 141304224653533) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 12080021509) (lf 26940786663433) (lf 26940786663433)) (lf 6644359235) (lf 53332690001999)) (node (node (lf 5570256915) (lf 3424531) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 16912539772) (lf 3154468903) (lf 3154468903)) (lf 119311039013063) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3440955) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 131952670539816) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62128917192777) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 3309923) (lf 2885984291) (lf 2885984291)) (node (lf 4094074925) (lf 14631485526) (lf 4094074925) (lf 4094074925)) (lf 48934106603545) (lf 140203773452495))) (node (node (node (lf 368669) (lf 1153061708313116862) (lf 368669) (lf 368669)) (node (lf 792726454291169416) (lf 15301640197) (lf 792726454291169416) (lf 792726454291169416)) (lf 97926681115943859833552900) (lf 140202833862863)) (node (node (lf 83418980840616371454885892) (lf 3195163) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 14228267092) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 10805813403) (lf 3178821) (lf 10805813403) (lf 10805813403)) (node (lf 3825655849) (lf 138550545711156) (lf 3825655849) (lf 3825655849)) (lf 5704933395) (lf 68727060930605)) (node (node (lf 55528894275619) (lf 3285391) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135011022429847708) (lf 17047437438) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 66526426767385) (lf 132507192107217)))) (node (node (node (node (lf 548871) (lf 141303956054201) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 3539321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866551) (lf 136355146301546) (lf 140200551866551) (lf 140200551866551)) (lf 53332555767837)) (node (node (lf 647215) (lf 3252619) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 11275395112) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 53332555800609)) (node (node (lf 100615985488019) (lf 3506473) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405347) (lf 17046839422) (lf 3691405347) (lf 3691405347)) (lf 15906513101) (lf 6913040457)) (node (node (lf 6375596055) (lf 3375445) (lf 6375596055) (lf 6375596055)) (node (lf 101717040857256) (lf 125356808634426) (lf 101717040857256) (lf 101717040857256)) (lf 120960776315076) (lf 9298240007368016167084))) (node (node (node (lf 73733) (lf 1144052859522465978) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 3539327) (lf 100617059360931) (lf 100617059360931)) (lf 11806195463340117327904) (lf 123709890928845)) (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 15033491552) (lf 11879686309) (lf 11879686309)) (lf 7896134315035445444742) (lf 141302345441489)) (node (node (lf 84626873552489231146975240) (lf 3424565) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101716973625493) (lf 17046683672) (lf 101716973625493) (lf 101716973625493)) (lf 16040730831) (lf 7583899689)) (node (node (lf 53328528793625) (lf 3211615) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819341499) (lf 138551887888456) (lf 12819341499) (lf 12819341499)) (lf 122610110881943) (lf 110620845065368920025317422))) (node (node (node (lf 1630343) (lf 69826438225983) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 12482723845) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 10403111059) (lf 3277077) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 1187864) (lf 7449468967) (lf 7449468967)) (lf 119310502109321) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107859607) (lf 100067638165556) (lf 101717107859607) (lf 101717107859607)) (lf 123709085573321) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 3457381) (lf 3422871587) (lf 3422871587)) (node (lf 8389107741) (lf 128657222615126) (lf 8389107741) (lf 8389107741)) (lf 66526426882121) (lf 9372026984762365821102))) (node (node (node (lf 1286289) (lf 141304358969585) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 15704342533) (lf 1400875) (lf 1400875)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3178785) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703087) (lf 1786001) (lf 7583703087) (lf 7583703087)) (lf 1053962173263995074) (lf 129757741613220)) (node (node (lf 10805813397) (lf 3342661) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136297) (lf 116560447045686) (lf 66524279136297) (lf 66524279136297)) (lf 1744981) (lf 110016824881924623227781164)) (node (node (lf 55528894341157) (lf 3457393) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 131956428636256) (lf 4228341807) (lf 4228341807)) (lf 123709622509769) (lf 132507191877809)))) (node (node (node (node (lf 9518817198302440767492) (lf 16711876792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 3391869) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019321196298414) (lf 138554572243056) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 68725718556701)) (node (node (lf 1695889) (lf 3326211) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 12214919222) (lf 7315234859) (lf 7315234859)) (lf 56630687948871) (lf 12986944728738332016672)) (node (node (lf 819742003734659206) (lf 3260715) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 12482723864) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 7584145449)) (node (node (lf 10805829783) (lf 3490133) (lf 10805829783) (lf 10805829783)) (node (lf 136351858458792) (lf 136351925076026) (lf 136351858458792) (lf 136351858458792)) (lf 990910679573102740) (lf 62129856929895))) (node (node (node (lf 1122437) (lf 208915598770236) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 139269) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1441185969377509408) (lf 139103322218653)) (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 15436144742) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 9445746397716005191840)) (node (node (lf 84628054252200188107194376) (lf 3359031) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103366241058964) (lf 109962437656616) (lf 103366241058964) (lf 103366241058964)) (lf 14966972615) (lf 61030211084331)) (node (node (lf 6509830173) (lf 3375457) (lf 6509830173) (lf 6509830173)) (node (lf 4094124077) (lf 123159530176596) (lf 4094124077) (lf 4094124077)) (lf 122060287959190) (lf 140203907735783))) (node (node (node (lf 756683911430455428) (lf 1720444884026638398) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824421) (lf 14227767301) (lf 97318121824421) (lf 97318121824421)) (lf 46734412128323) (lf 12913288357932668928030)) (node (node (lf 46730922074131) (lf 3277079) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 12080783412) (lf 11879702695) (lf 11879702695)) (lf 972891882211819656) (lf 59930162520133)) (node (node (lf 1946378261) (lf 3440961) (lf 1946378261) (lf 1946378261)) (node (lf 101167352037526) (lf 117659824472116) (lf 101167352037526) (lf 101167352037526)) (lf 132505178579145) (lf 62129722712141)) (node (node (lf 87650737709102135901454371) (lf 3359083) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665325) (lf 139652339056726) (lf 103916399665325) (lf 103916399665325)) (lf 66526963769429) (lf 7584211053))) (node (node (node (lf 1417349) (lf 141304224751841) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 16643981317) (lf 58827831894059) (lf 58827831894059)) (lf 117111747322053) (lf 140202699579551)) (node (node (lf 954862087519248516) (lf 3178789) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 91882494582086001678942224) (lf 15302008932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 14832345237) (lf 3375433) (lf 14832345237) (lf 14832345237)) (node (lf 8120639541) (lf 125356540198966) (lf 8120639541) (lf 8120639541)) (lf 51133264076821) (lf 132507057873069)) (node (node (lf 88255274414894044227608580) (lf 3391859) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228309023) (lf 126459138850916) (lf 4228309023) (lf 4228309023)) (lf 136904298930389) (lf 1153054011731837104)))) (node (node (node (node (lf 1204359) (lf 2072795) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 3506557) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358201) (lf 139654889193596) (lf 4228358201) (lf 4228358201)) (lf 123709890977997)) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 13422878792) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 18143619768341) (lf 3457327) (lf 18143619768341) (lf 18143619768341)) (node (lf 93089501971846011145191444) (lf 1785880) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449747535) (lf 8121098341)) (node (node (lf 12819095707) (lf 3424599) (lf 12819095707) (lf 12819095707)) (node (lf 34638576115739) (lf 117661166649416) (lf 34638576115739) (lf 34638576115739)) (lf 52232641470487) (lf 69826572574823))) (node (node (node (lf 1105927) (lf 1711436585126035516) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 196613) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 3422724115) (lf 3244303) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 16107233392) (lf 3288719403) (lf 3288719403)) (lf 99135164195684672269221896) (lf 6913040483)) (node (node (lf 1270046982634954770) (lf 3506487) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 93694038668630720082395158) (lf 123156577386536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 53331750412361) (lf 13355938164705535475786)) (node (node (lf 88521290514576) (lf 3514795) (lf 88521290514576) (lf 88521290514576)) (node (lf 33539064504349) (lf 131955623329876) (lf 33539064504349) (lf 33539064504349)) (lf 1777753) (lf 140203907735727))) (node (node (node (lf 630801) (lf 141304358887647) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 1785861) (lf 101716168335497) (lf 101716168335497)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 46732801155093) (lf 3473689) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 12483436602) (lf 12819226795) (lf 12819226795)) (lf 1486230763086635074) (lf 7315693605)) (node (node (lf 6241394717) (lf 3547567) (lf 6241394717) (lf 6241394717)) (node (lf 3825655861) (lf 126455917625396) (lf 3825655861) (lf 3825655861)) (lf 8855378520966094717072) (lf 68726792478797)) (node (node (lf 93469629776035) (lf 3539307) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100905971869) (lf 15705260138) (lf 139100905971869) (lf 139100905971869)) (lf 66526426865689) (lf 7584194609))) (node (node (node (lf 918828892453732484) (lf 1157564759124410592) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380184383522) (lf 17046683653) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 7822338331541218279556) (lf 9371954918371161129118)) (node (node (lf 30238650343447) (lf 3162407) (lf 30238650343447) (lf 30238650343447)) (node (lf 797232803100295312) (lf 15704662122) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241755205) (lf 15973802182)) (node (node (lf 2214846491) (lf 3162443) (lf 2214846491) (lf 2214846491)) (node (lf 3825541145) (lf 136351656640566) (lf 3825541145) (lf 3825541145)) (lf 12544200349672429731860) (lf 139104396091621)) (node (node (lf 99517413499043) (lf 3539315) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705591) (lf 138553766936676) (lf 69823216705591) (lf 69823216705591)) (lf 1117015867454570708) (lf 1153054011597390000))))) (node (node (node (node (node (lf 286725) (lf 2039929) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 3449251) (lf 125906229469349) (lf 125906229469349)) (node (lf 96114251522628260181950494) (lf 138553901154406) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1810525)) (node (node (lf 647175) (lf 3195139) (lf 647175) (lf 647175)) (node (lf 1053944579064430763) (lf 196615) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 53332690051153)) (node (node (lf 84022336846697872777953286) (lf 3408169) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 16912449553) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 130857387475110)) (node (node (lf 4228112411) (lf 3244369) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297269) (lf 117660227125306) (lf 136901614297269) (lf 136901614297269)) (lf 121510599237781) (lf 139104127590605))) (node (node (node (lf 1597603) (lf 1925339) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 3441023) (lf 100617059377319) (lf 100617059377319)) (lf 4094107697) (lf 121510733455517)) (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 1785863) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 141302345474265)) (node (node (lf 48932092846103) (lf 3309873) (lf 48932092846103) (lf 48932092846103)) (node (lf 11363464596172608667668) (lf 16107044888) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 6778593321)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834534455803985946) (lf 128656283091016) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12617969311018801217558) (lf 69826438324271))) (node (node (node (lf 1122439) (lf 141304224653501) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 12080685108) (lf 3288670247) (lf 3288670247)) (lf 97322144410151951708749891) (lf 69825498701911)) (node (node (lf 82814444134824463330082835) (lf 3178773) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 17046683655) (lf 4228243499) (lf 4228243499)) (lf 114912455614601) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3506491) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579116744491030) (lf 136350717116456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 101553310987325458780586000) (lf 16040960235)) (node (node (lf 3422855203) (lf 3375461) (lf 3422855203) (lf 3422855203)) (node (lf 4094074909) (lf 123159664394326) (lf 4094074909) (lf 4094074909)) (lf 53332287348809) (lf 140203773452463))) (node (node (node (lf 630813) (lf 141304359002361) (lf 630813) (lf 630813)) (node (lf 828755251310133384) (lf 15301910628) (lf 828755251310133384) (lf 828755251310133384)) (lf 97926681115943860034904068) (lf 140202833862815)) (node (node (lf 83418980840616371656237060) (lf 3244315) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651750) (lf 14362001425) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 15839568068)) (node (node (lf 10537361557) (lf 3195205) (lf 10537361557) (lf 10537361557)) (node (lf 3825655833) (lf 139650057355316) (lf 3825655833) (lf 3825655833)) (lf 5839151171) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 3309935) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135011022027194524) (lf 125359358771296) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 123709622509781) (lf 132507192107185)))) (node (node (node (node (lf 286739) (lf 17181909208) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 3187075) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833775) (lf 138554169589866) (lf 140200551833775) (lf 140200551833775)) (lf 68725987057741)) (node (node (lf 9961593105864873607174) (lf 3260675) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 12080021511) (lf 3288703019) (lf 3288703019)) (lf 47834057990211) (lf 12986944728738600517712)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405331) (lf 11274616856) (lf 3691405331) (lf 3691405331)) (lf 14832738501) (lf 6913040425)) (node (node (lf 6375858207) (lf 3391829) (lf 6375858207) (lf 6375858207)) (node (lf 136351858475188) (lf 126456320278586) (lf 136351858475188) (lf 136351858475188)) (lf 120960776315028) (lf 9298240007368015970476))) (node (node (node (lf 172037) (lf 2072701) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 57349) (lf 127005338427555) (lf 127005338427555)) (lf 1441185969646010416) (lf 139103322218709)) (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 15301640199) (lf 12685025453) (lf 12685025453)) (lf 8486430125394151096454) (lf 123709622460577)) (node (node (lf 84628054252200188107210772) (lf 3473717) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103366442524836) (lf 98967321215016) (lf 103366442524836) (lf 103366442524836)) (lf 13893198023) (lf 8120770601)) (node (node (lf 6509830175) (lf 3277151) (lf 6509830175) (lf 6509830175)) (node (lf 855787295844155546) (lf 139651399532616) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311441649815) (lf 132507192090855))) (node (node (node (lf 1122313) (lf 210015244632158) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 12483338298) (lf 3288670245) (lf 3288670245)) (lf 111063963566275) (lf 69825364418639)) (node (node (lf 84672462880915) (lf 3162391) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 11274616849) (lf 7449600047) (lf 7449600047)) (lf 972891882211819716) (lf 106993846205060452603936802)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 102266661453876) (lf 105015642742935) (lf 105015642742935)) (lf 132505178595529) (lf 1941613)) (node (node (lf 6644097059) (lf 3408231) (lf 6644097059) (lf 6644097059)) (node (lf 68723570810925) (lf 131955757547606) (lf 68723570810925) (lf 68723570810925)) (lf 48934106505241) (lf 9372026984762097385646))) (node (node (node (lf 1417361) (lf 141304358969569) (lf 1417361) (lf 1417361)) (node (lf 32438747504683) (lf 15704563818) (lf 32438747504683) (lf 32438747504683)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703017) (lf 15033171985) (lf 3288703017) (lf 3288703017)) (lf 1679437) (lf 129757741613220)) (node (node (lf 12684894365) (lf 3162439) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136281) (lf 117659958689846) (lf 66524279136281) (lf 66524279136281)) (lf 51133264076883) (lf 132507057873125)) (node (node (lf 88253503491431971867082756) (lf 3482023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 136354475212896) (lf 4228341791) (lf 4228341791)) (lf 136904298930391) (lf 141303419347153)))) (node (node (node (node (lf 1204357) (lf 140754200232120) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 3416479) (lf 56628540153895) (lf 56628540153895)) (node (lf 1144019321196298398) (lf 139654083887216) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 12839366271999003951132)) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 12482723847) (lf 3288703013) (lf 3288703013)) (lf 98531217785703672605851654) (lf 12986944727638820388896)) (node (node (lf 963857191810515078) (lf 3309867) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538661834789) (lf 13422362648) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 8121016393)) (node (node (lf 12819112095) (lf 3539285) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (lf 1761367) (lf 69826572574827))) (node (node (node (lf 1220741) (lf 208915598639164) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1187845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1441184869865881632) (lf 139103053717709)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 15704342535) (lf 15906349229) (lf 15906349229)) (lf 40136939708425) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3408183) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 116559507521576) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 59930565173291)) (node (node (lf 6509830169) (lf 3408225) (lf 6509830169) (lf 6509830169)) (node (lf 4094124061) (lf 125358553464916) (lf 4094124061) (lf 4094124061)) (lf 118761685827734) (lf 132507192058063))) (node (node (node (lf 900799099506311300) (lf 1720444884026638398) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716168335525) (lf 14228168788) (lf 101716168335525) (lf 101716168335525)) (lf 55531042021443) (lf 123710025195735)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 12214255633) (lf 12819243183) (lf 12819243183)) (lf 972891882211803272) (lf 59930162520101)) (node (node (lf 6241361947) (lf 3473729) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552431766) (lf 14631206964) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353741) (lf 62129722712109)) (node (node (lf 11208532131) (lf 3391851) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 15034171488) (lf 103916399665309) (lf 103916399665309)) (lf 53332287332377) (lf 62129856946225))) (node (node (node (lf 1417373) (lf 141304224686305) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 16644087928) (lf 58827831861283) (lf 58827831861283)) (lf 125907840344261) (lf 9371954918371161194702)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 15435874321) (lf 97318524526761) (lf 97318524526761)) (lf 5436448837) (lf 61029808365607)) (node (node (lf 14832607389) (lf 3424585) (lf 14832607389) (lf 14832607389)) (node (lf 31339638497305) (lf 126456051843126) (lf 31339638497305) (lf 31339638497305)) (lf 48933972254741) (lf 139104127639781)) (node (node (lf 95119098552483) (lf 3424627) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341879) (lf 128658162139236) (lf 8523341879) (lf 8523341879)) (lf 136903762026697) (lf 1085498367919390896)))) (node (node (node (node (lf 1335431) (lf 2072763) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 3539325) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228358193) (lf 139103322218715)) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 14227767303) (lf 7315234853) (lf 7315234853)) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 48929945346069) (lf 3178801) (lf 48929945346069) (lf 48929945346069)) (node (lf 11363464596172608782372) (lf 15033171992) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989323) (lf 7584129097)) (node (node (lf 14966579355) (lf 3473751) (lf 14966579355) (lf 14966579355)) (node (lf 34638576050203) (lf 14631370824) (lf 34638576050203) (lf 34638576050203)) (lf 47834326425623) (lf 69826572574799))) (node (node (node (lf 73735) (lf 17249050861) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 1089560) (lf 26940786663461) (lf 26940786663461)) (lf 5570601027) (lf 9298154428528259072156)) (node (node (lf 5570207763) (lf 3260687) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 16643981319) (lf 3288719399) (lf 3288719399)) (lf 114912455614661) (lf 7181475939)) (node (node (lf 87421711769747) (lf 3522871) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947558) (lf 125355600674856) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62128917192783) (lf 13355938164705535475754)) (node (node (lf 123156108132496) (lf 3539297) (lf 123156108132496) (lf 123156108132496)) (node (lf 68723570860085) (lf 136353669906516) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348821) (lf 140203773485287))) (node (node (node (lf 237573) (lf 141304358756543) (lf 237573) (lf 237573)) (node (lf 101716705222821) (lf 1785989) (lf 101716705222821) (lf 101716705222821)) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 46732801187861) (lf 3490073) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 13422362641) (lf 16040452267) (lf 16040452267)) (lf 1486246156383649867) (lf 6778560549)) (node (node (lf 4093878293) (lf 3391811) (lf 4093878293) (lf 4093878293)) (node (lf 31339772813353) (lf 128654940913716) (lf 31339772813353) (lf 31339772813353)) (lf 8855446076609906966672) (lf 68726792478765)) (node (node (lf 1351717) (lf 3309933) (lf 1351717) (lf 1351717)) (node (lf 851282596235411612) (lf 16107913328) (lf 851282596235411612) (lf 851282596235411612)) (lf 66526963769417) (lf 7583965233))) (node (node (node (lf 253969) (lf 1157564759124345056) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 17046741118) (lf 129204361732267) (lf 129204361732267)) (lf 8412634141899923931268) (lf 9371954918370892693662)) (node (node (lf 47830836387863) (lf 3211559) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080961229026328720) (lf 16107044881) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315497029) (lf 15973802150)) (node (node (lf 2214846487) (lf 3195211) (lf 2214846487) (lf 2214846487)) (node (lf 8120639529) (lf 138550679928886) (lf 8120639529) (lf 8120639529)) (lf 12544182333624451366932) (lf 132507057823949)) (node (node (lf 125905692565667) (lf 3252619) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705583) (lf 139653278580836) (lf 69823216705583) (lf 69823216705583)) (lf 1117012018962530504) (lf 811091))))) (node (node (node (node (node (lf 155655) (lf 8120901689) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 3473785) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911309487) (lf 139653412798566) (lf 105015911309487) (lf 105015911309487)) (lf 53332555767885)) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 1053944578930204834) (lf 1105944) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47833655337027) (lf 53332690051105)) (node (node (lf 84023517438318590189256710) (lf 3424553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 16912621692) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 7584145509)) (node (node (lf 6375596059) (lf 3342673) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 14631256122) (lf 136901614297257) (lf 136901614297257)) (lf 119311307415701) (lf 139104127590573))) (node (node (node (lf 873787397950718084) (lf 1925307) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 3473791) (lf 127005338443943) (lf 127005338443943)) (lf 4094107681) (lf 139103053766861)) (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 1785991) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 123709890961569)) (node (node (lf 18143619751945) (lf 3375413) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447589) (lf 16643981336) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 8121098313)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (node (lf 11584825526706189451290) (lf 131954818023496) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12617996333166656798742) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 1153060608667254972) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 12214255621) (lf 3825541159) (lf 3825541159)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 10134659219) (lf 3195157) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 17046757502) (lf 7449468971) (lf 7449468971)) (lf 119310502125705) (lf 6913024035)) (node (node (lf 102815008776339) (lf 3522875) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091751) (lf 138549740404776) (lf 105015777091751) (lf 105015777091751)) (lf 101553901283135817486237712) (lf 131407546245323)) (node (node (lf 6644080675) (lf 3391845) (lf 6644080675) (lf 6644080675)) (node (lf 8389107765) (lf 125358687682646) (lf 8389107765) (lf 8389107765)) (lf 66526963769431) (lf 9372026984762366017742))) (node (node (node (lf 630829) (lf 141304359002353) (lf 630829) (lf 630829)) (node (lf 828759099802173576) (lf 15435874309) (lf 828759099802173576) (lf 828759099802173576)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 99516339626131) (lf 3277083) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 14362484822) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 15839568036)) (node (node (lf 12684861595) (lf 3227973) (lf 12684861595) (lf 12684861595)) (node (lf 8120639543) (lf 102266795671606) (lf 8120639543) (lf 8120639543)) (lf 5839151123) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 3342703) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (lf 119311441764553) (lf 141303419363537)))) (node (node (node (node (lf 548883) (lf 17181909176) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (node (lf 140200551833759) (lf 139653681234026) (lf 140200551833759) (lf 140200551833759)) (lf 68725987057693)) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 12080701492) (lf 3020251173) (lf 3020251173)) (lf 56630151012419) (lf 12986944728738600517664)) (node (node (lf 118209782145171) (lf 3195179) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840803) (lf 12080021528) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 8121098343)) (node (node (lf 86441664369572614550798358) (lf 3424597) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1116994424628740264) (lf 128655343566906) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 118761551593620) (lf 9298226494919463764140))) (node (node (node (lf 303109) (lf 68726792364093) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 1105925) (lf 127005875298467) (lf 127005875298467)) (lf 1441185969646010400) (lf 123709890928797)) (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 15301927012) (lf 15906250925) (lf 15906250925)) (lf 8486466157489704943750) (lf 9445746397716005191888)) (node (node (lf 84628054252196339615170568) (lf 3506485) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366442524820) (lf 100066832859176) (lf 103366442524820) (lf 103366442524820)) (lf 14966972619) (lf 1925227)) (node (node (lf 2214830105) (lf 3318163) (lf 2214830105) (lf 2214830105)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (lf 122609976533143) (lf 140203907735787))) (node (node (node (lf 40134926082057) (lf 210015244632126) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670217) (lf 13422362629) (lf 3288670217) (lf 3288670217)) (lf 1613893) (lf 69825364418591)) (node (node (lf 1220629) (lf 3211543) (lf 1220629) (lf 1220629)) (node (lf 91277957943850287122169894) (lf 11275477032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 936859236700815496) (lf 1876069)) (node (node (lf 1286173) (lf 3375425) (lf 1286173) (lf 1286173)) (node (lf 104465954168998) (lf 109963242962996) (lf 104465954168998) (lf 104465954168998)) (lf 132506252353743) (lf 62129722712165)) (node (node (lf 3422904355) (lf 3424615) (lf 3422904355) (lf 3422904355)) (node (lf 68723570810909) (lf 136353804124246) (lf 68723570810909) (lf 68723570810909)) (lf 66526426882073) (lf 9372022478413690945710))) (node (node (node (lf 1679505) (lf 141304358904033) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 16107044869) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 810733704834072708) (lf 3277089) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7583703085) (lf 15033573472) (lf 7583703085) (lf 7583703085)) (lf 5167996997) (lf 1892455)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (node (lf 3825639465) (lf 14631223350) (lf 3825639465) (lf 3825639465)) (lf 48933972369429) (lf 139104396091627)) (node (node (lf 88255274378863047984037892) (lf 3539313) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 138553498501216) (lf 8523341883) (lf 8523341883)) (lf 136903762043081) (lf 141303419347121)))) (node (node (node (node (lf 1335429) (lf 2089213) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 3441021) (lf 56628540137507) (lf 56628540137507)) (node (lf 1144019321196232862) (lf 138555109113976) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 12839492374438441746460)) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 12483354682) (lf 4094042157) (lf 4094042157)) (lf 98531217821735768159698950) (lf 123710025212121)) (node (node (lf 963870385950048390) (lf 3457325) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 29140480991253) (lf 14227767320) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 8121016361)) (node (node (lf 14966595743) (lf 3359063) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399003) (lf 139650460008506) (lf 34638710399003) (lf 34638710399003)) (lf 52232775721043) (lf 62129856929871))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 1089553) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1597507) (lf 139103053717661)) (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 15704580202) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436416069) (lf 9445746397715736690848)) (node (node (lf 10404224882845128286226) (lf 3424567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 117659019165736) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 59930564976683)) (node (node (lf 87046200935750735069642768) (lf 3440993) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8389107771) (lf 126458065109076) (lf 8389107771) (lf 8389107771)) (lf 999917878962077846) (lf 132507192058031))) (node (node (node (lf 237585) (lf 17249067231) (lf 237585) (lf 237585)) (node (lf 92919941079177) (lf 14362001413) (lf 92919941079177) (lf 92919941079177)) (lf 46734412161093) (lf 123710025195727)) (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 12215001142) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 55531981545509)) (node (node (lf 2214830101) (lf 3506497) (lf 2214830101) (lf 2214830101)) (node (lf 104465886920854) (lf 123157382692916) (lf 104465886920854) (lf 104465886920854)) (lf 132506252353737) (lf 68726792478821)) (node (node (lf 11476967587) (lf 3457387) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 15302606948) (lf 139100906021045) (lf 139100906021045)) (lf 66526426865737) (lf 7584210993))) (node (node (node (lf 1679517) (lf 141303956250849) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 16912449541) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377215173) (lf 8265145767599913156766)) (node (node (lf 30238247673875) (lf 3227941) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849705) (lf 15436226662) (lf 132503030849705) (lf 132503030849705)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 8117414157133615939732) (lf 3457353) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119913) (lf 128655075131446) (lf 66524279119913) (lf 66524279119913)) (lf 51132995510293) (lf 130307900350669)) (node (node (lf 99517145063587) (lf 3473779) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 131956697071716) (lf 8523341871) (lf 8523341871)) (lf 136904298930377) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597575) (lf 2089195) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 3359103) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228358177) (lf 123709890977949)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 14228185172) (lf 7315365933) (lf 7315365933)) (lf 127007486189767) (lf 141302345490641)) (node (node (lf 18143619768329) (lf 3211569) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363464596172608782356) (lf 15301640216) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 7584129065)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (node (lf 32439015923739) (lf 123158724870216) (lf 32439015923739) (lf 32439015923739)) (lf 52232641372183) (lf 69826572574767))) (node (node (node (lf 188423) (lf 17249050845) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 11274616837) (lf 22542605918217) (lf 22542605918217)) (lf 6644342851) (lf 9298167940976408625308)) (node (node (lf 1812127763) (lf 3293455) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 16644104312) (lf 4228259887) (lf 4228259887)) (lf 119310502125765) (lf 6778806339)) (node (node (lf 102815008792731) (lf 3359035) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947542) (lf 126455112319016) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 53331750395977) (lf 13355938164705535279146)) (node (node (lf 123156108116112) (lf 3228003) (lf 123156108116112) (lf 123156108116112)) (node (lf 68723570860077) (lf 138552693194836) (lf 68723570860077) (lf 68723570860077)) (lf 48934106603593) (lf 131407411994831))) (node (node (node (lf 368645) (lf 17114718399) (lf 368645) (lf 368645)) (node (lf 101716705222793) (lf 15033171973) (lf 101716705222793) (lf 101716705222793)) (lf 97926090784102505085681668) (lf 140202833862871)) (node (node (lf 83417800140907063963435012) (lf 3522841) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 13422960712) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 59930162274341)) (node (node (lf 6241361941) (lf 3490115) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813337) (lf 131953475846196) (lf 31339772813337) (lf 31339772813337)) (lf 5839167571) (lf 68727060930661)) (node (node (lf 29139809902627) (lf 3342701) (lf 29139809902627) (lf 29139809902627)) (node (lf 1135011022429913260) (lf 16644784248) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 53332287234073) (lf 13577312605488510795824))) (node (node (node (lf 385041) (lf 1157563659344281824) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 1187847) (lf 102816082649251) (lf 102816082649251)) (lf 8412670170696942895236) (lf 9371950412022486253726)) (node (node (lf 47832447000599) (lf 3227943) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961228892078224) (lf 16107315312) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7315628109) (lf 130857387475110)) (node (node (lf 4228128799) (lf 3342667) (lf 4228128799) (lf 4228128799)) (node (lf 8120639513) (lf 139650191573046) (lf 8120639513) (lf 8120639513)) (lf 12544200348022960848916) (lf 132507057823917)) (node (node (lf 125906229436579) (lf 3375481) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705567) (lf 128658296356966) (lf 69823216705567) (lf 69823216705567)) (lf 1117015867454554312) (lf 811059))))) (node (node (node (node (node (lf 286727) (lf 206716306915384) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 3506553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911309471) (lf 131957099724906) (lf 105015911309471) (lf 105015911309471)) (lf 68725987057749)) (node (node (lf 647199) (lf 3227907) (lf 647199) (lf 647199)) (node (lf 1053944579064422562) (lf 11274616839) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47834058006599) (lf 53332690018337)) (node (node (lf 84023517546408279781031942) (lf 3457321) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 17046683665) (lf 3959873587) (lf 3959873587)) (lf 14832771277) (lf 8121016421)) (node (node (lf 4228112407) (lf 3227987) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 123157785346106) (lf 136901614280873) (lf 136901614280873)) (lf 121510330671253) (lf 9298240007368016167116))) (node (node (node (lf 1089541) (lf 1794235) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 3506559) (lf 127005875314855) (lf 127005875314855)) (lf 4094042145) (lf 139103053766813)) (node (node (lf 401425) (lf 3326217) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 15033171975) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 141302345474257)) (node (node (lf 48930482233365) (lf 3391797) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916265447573) (lf 16912449560) (lf 103916265447573) (lf 103916265447573)) (lf 14966989007) (lf 8121098281)) (node (node (lf 2214846489) (lf 3162463) (lf 2214846489) (lf 2214846489)) (node (lf 11584834533905444192282) (lf 136352864600136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 122610110881991) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 12214902838) (lf 2751782921) (lf 2751782921)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 10403094675) (lf 3227925) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 196625) (lf 4228243495) (lf 4228243495)) (lf 119311039013061) (lf 7181459523)) (node (node (lf 120407194820755) (lf 3178813) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091735) (lf 139649252048936) (lf 105015777091735) (lf 105015777091735)) (lf 101553901350691461298487312) (lf 15906726091)) (node (node (lf 2886000675) (lf 3424613) (lf 2886000675) (lf 2886000675)) (node (lf 8389107757) (lf 126458199326806) (lf 8389107757) (lf 8389107757)) (lf 53332287348761) (lf 9372026984762366017710))) (node (node (node (lf 9887797121271134814212) (lf 141304359002337) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802157192) (lf 15436128358) (lf 828759099802157192) (lf 828759099802157192)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 117108525670547) (lf 3522847) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719401) (lf 1785873) (lf 3288719401) (lf 3288719401)) (lf 1053962173398221003) (lf 15369535652)) (node (node (lf 14832345243) (lf 3293509) (lf 14832345243) (lf 14832345243)) (node (lf 31339772715033) (lf 109963377180726) (lf 31339772715033) (lf 31339772715033)) (lf 12470386349580669698066) (lf 110016382146554406048989228)) (node (node (lf 55528894308389) (lf 3375473) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341815) (lf 128657893703776) (lf 4228341815) (lf 4228341815)) (lf 136903762043093) (lf 141303419363505)))) (node (node (node (node (lf 548899) (lf 140754200232120) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 3375485) (lf 30239321546787) (lf 30239321546787)) (node (lf 860289795624386718) (lf 136355548954736) (lf 860289795624386718) (lf 860289795624386718)) (lf 68725718556749)) (node (node (lf 1433745) (lf 3293443) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 12214255623) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 12986944728738600452128)) (node (node (lf 118209782210711) (lf 3244331) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840787) (lf 12214255640) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 7584145481)) (node (node (lf 10805829787) (lf 3473749) (lf 10805829787) (lf 10805829787)) (node (lf 136351858475176) (lf 131953878499386) (lf 136351858475176) (lf 136351858475176)) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 565253) (lf 208915598770268) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 1089543) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969645944864) (lf 139103322218701)) (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 15435874311) (lf 12684992677) (lf 12684992677)) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 84628054252200188107210760) (lf 3522869) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101167217803412) (lf 102265856147496) (lf 101167217803412) (lf 101167217803412)) (lf 16040714443) (lf 61030211084387)) (node (node (lf 53328528777241) (lf 3342687) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094124085) (lf 14631469140) (lf 4094124085) (lf 4094124085)) (lf 122060287959238) (lf 132507192090799))) (node (node (node (lf 79791760605864921497911300) (lf 210015244501054) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89462576903014139050622984) (lf 13422862408) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734143692867) (lf 12913153249393488019486)) (node (node (lf 29138736029715) (lf 3227927) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 12080021521) (lf 11879702699) (lf 11879702699)) (lf 972888033719779464) (lf 6778806309)) (node (node (lf 2214830107) (lf 3408193) (lf 2214830107) (lf 2214830107)) (node (lf 104465954168982) (lf 116560312827956) (lf 104465954168982) (lf 104465954168982)) (lf 123709085556937) (lf 68727060930667)) (node (node (lf 6644129827) (lf 3457383) (lf 6644129827) (lf 6644129827)) (node (lf 95509714816837451367415836) (lf 138552827412566) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 53332287332425) (lf 1974385))) (node (node (node (lf 1286277) (lf 141304224751857) (lf 1286277) (lf 1286277)) (node (lf 32438747488291) (lf 16107217008) (lf 32438747488291) (lf 32438747488291)) (lf 125908377182403) (lf 140202699579599)) (node (node (lf 954848892909928580) (lf 3424547) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7583703081) (lf 15301640209) (lf 7583703081) (lf 7583703081)) (lf 6241755211) (lf 7449927719)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (node (lf 3825639449) (lf 123157516910646) (lf 3825639449) (lf 3825639449)) (lf 51132995624981) (lf 132507057873101)) (node (node (lf 88255274414894044026257412) (lf 3359091) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 139653010145376) (lf 4228309039) (lf 4228309039)) (lf 123709622493385) (lf 1153054011731837136)))) (node (node (node (node (lf 1597573) (lf 2072811) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 3473789) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019320927797406) (lf 139654620758136) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 123709890978005)) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 13422362631) (lf 7315267629) (lf 7315267629)) (lf 118210990497987) (lf 141302345490653)) (node (node (lf 963870386419851398) (lf 3522861) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 33538661720085) (lf 14362001432) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 6912811049)) (node (node (lf 10671579287) (lf 3408215) (lf 10671579287) (lf 10671579287)) (node (lf 33539064422427) (lf 116561655005256) (lf 33539064422427) (lf 33539064422427)) (lf 52232775720983) (lf 62129856929839))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 1187973) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4765294659) (lf 8265136760400524181660)) (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 16107044871) (lf 1433647) (lf 1433647)) (lf 5436416009) (lf 9445746396616225063072)) (node (node (lf 1270031589472165906) (lf 3473719) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 34638307581975) (lf 14631108648) (lf 34638307581975) (lf 34638307581975)) (lf 1712209) (lf 61030076801067)) (node (node (lf 123705863954589) (lf 3490145) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064504365) (lf 128657088397396) (lf 33539064504365) (lf 33539064504365)) (lf 122060220711062) (lf 140203907735759))) (node (node (node (lf 368657) (lf 17249067199) (lf 368657) (lf 368657)) (node (lf 101716705222823) (lf 14362386518) (lf 101716705222823) (lf 101716705222823)) (lf 55530505183301) (lf 140202833862875)) (node (node (lf 46731190542357) (lf 3424537) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 12482723857) (lf 11745452199) (lf 11745452199)) (lf 58829174300739) (lf 7315693637)) (node (node (lf 4093911069) (lf 3522881) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 125356405981236) (lf 1515577) (lf 1515577)) (lf 8265082710607389065360) (lf 59930565189677)) (node (node (lf 11476983971) (lf 3506539) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 15436824678) (lf 139100905971885) (lf 139100905971885)) (lf 48933972287513) (lf 62129856716849))) (node (node (node (lf 1679533) (lf 1157564759124410608) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 16912523388) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377247941) (lf 9371954918371161194654)) (node (node (lf 47830433718291) (lf 3309861) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 15704342545) (lf 132503030833321) (lf 132503030833321)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 1302559) (lf 3539273) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 131953610063926) (lf 66524279119897) (lf 66524279119897)) (lf 12544200349672429731908) (lf 130307900350637)) (node (node (lf 125905424130211) (lf 3506547) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341855) (lf 136354743648356) (lf 8523341855) (lf 8523341855)) (lf 1008925627905638600) (lf 1153054011731607728)))) (node (node (node (node (lf 1335443) (lf 2089179) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 3383707) (lf 96218610196643) (lf 96218610196643)) (lf 4228325409) (lf 121510733455565)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 14362001415) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023060679) (lf 141302345490593)) (node (node (lf 31338296188951) (lf 3244337) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 15435874328) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 8121000009)) (node (node (lf 14966579351) (lf 3539287) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051498) (lf 125357748158536) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12617996333166656897094) (lf 69826438324327))) (node (node (node (lf 319495) (lf 16980484285) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 11275378728) (lf 2751782949) (lf 2751782949)) (lf 5570617411) (lf 1826911)) (node (node (lf 3422740499) (lf 3326223) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 16912449543) (lf 7449485359) (lf 7449485359)) (lf 110514274869385) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3391803) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437233557518980268054) (lf 128654135607336) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 62128917192781) (lf 13355929156955920744490)) (node (node (lf 2617548835) (lf 3260771) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 139652204838996) (lf 68723570860061) (lf 68723570860061)) (lf 66526426882133) (lf 131407411994799))) (node (node (node (lf 630789) (lf 17114587327) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 15033475168) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 123710025162911)) (node (node (lf 83418980732527781374738436) (lf 3162395) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 14227767313) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 6241624093) (lf 3539267) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136309) (lf 136351522422836) (lf 66524279136309) (lf 66524279136309)) (lf 5704933443) (lf 68727060930637)) (node (node (lf 55528088969251) (lf 3211631) (lf 55528088969251) (lf 55528088969251)) (node (lf 1135011022429913244) (lf 16913219708) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 66526963769369) (lf 141303419363565))) (node (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 1105937) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 1843297)) (node (node (lf 47832446984211) (lf 3309863) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 16643981329) (lf 3691421747) (lf 3691421747)) (lf 14027432139) (lf 15503769766)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 109963645616186) (lf 66524279021593) (lf 66524279021593)) (lf 12544200349672429617172) (lf 139104396091597)) (node (node (lf 99517413531813) (lf 3408249) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672815) (lf 131956831289446) (lf 69823216672815) (lf 69823216672815)) (lf 14967087323) (lf 679987))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x343c53c8d0d06761ffc017802d005600a464f824f1202240c44f8895143a262c2bd8a51191e18fc4274d0d805a00a4498889f12023432687cd0f1202227c498833b060e34464108a489a1f00b40148d0d993e093a685c7110e2e29b452688691a1317b44054cb59a1232d45204d09805a00ac17f831f0676341e6278924996b33842f58cb49a0b17ac681c86b101525c652a83190242047c0c080f300b600045158971197534060d98a5d109e178c67fc63f0b6133ee2f1865d0b6133ce33485b699bf28c4515880713fa227c50e884f109a148466e497192e21ffc0d98a5d100e3336017802b13fa27fc44f8895143a262c2bd8a510bc616c431f865d109e29e24b8c33b199a24c21ccc78f0df50c66090811f030203cc18c897101fa337c5228a3d041a016c001800114560f94163821911f62214470813507320e541a9838514e200b46788a4119ee0c6a66fc0f3063225c407e8a45147a083466f8a71070a0d4266fc0f30302047c090831912e203f45228a3d19be083402d8a31000228ac678835514820c045248135198a1024470851314f2221445b8807011627f41648cfc99bf047c090831912e203f45228a3d041a03cc016802b19e233ea66ec7a7011524be44e892e92e3060402d8001145632ec52a8319147a048408f818101e60cd419b897114e2083466e8cdf14c925c6679897099fb227c50e884c92e306940d98a5d14ca08340998a33145a017c02d8a31005e00a4001800114561bfc37d8483093e129c3c78a4d0e4a29b43da87b1013e29e432f81a3109a104450e8393113e04d44b888df11c212e4440888512fe23ec2a38089043533ce377870d0e2629b46798a4c99f7290467cc31f19ef249c44a8cf593fe201a679c1a5036629742f4855519ea1ad432e8cf299eb21b4679c80719aa29e2678c38106a133be44d899099db15ec675c9c913d6263a674c31f19cf2644672c9b91259338e509898a99c30e1c4084cdf836629742f5881110161bec1c3887110d61e3c5208a7514f221341e28c8c99bb06cc52e85eb1022202c1c3887110ea21ac5208a7514da29e41e28799191a213266dc5b10ca6296266ac84d199727f4656ca1f143932ae101832a86330834090811f030203cc18c8243195603f45228cad14e23354289820d1942290402d8a31005a00ac0008a2b1996292409a88e106aa22141f28409116e29e404582c9109a287444f8925064633661e28cd7903629d2665cca11482332c1808925113e24f41d78cd1073d33566508a41198a29241d78ccb124e22544a78cd10855334e2f8880a99a30f941aa4cad841a1c9c38a8a6d14ca1bec3c787b114f232b410e82c7109a333e50e8ccd913e32e64fe8806843b28c40018a2b0116087445c88fd93f623f2656c71500b6000c0008a2b011232e2655c18100b600045158a55197608346558a71024206945198a2d00be28c4017802914560cdc1098211195a2992655c71519562992665cca119822902664c39f198f227c49e4cc586aa330e5198a2d080e101404f4cc1860232fe016802b063d32be5288a4d192f127c652439d88ea134a1cdc08b196e22da1cbc88111be04da18cc20d023e0604079802d00560b0464b839b073a0e5c1218caf0426291438a8a711942290418c8927112a253c2154cbd8be6202a65dc107196e2332657c1810582325c1cd805b000600045158caf1973087447d8cb7910a238409b4cb583662972659c9991963280c5114caf94ca083409081a5146628b402f8a31005e00a451580fd14aa32ac5388cad993229343948a6d0df61bfc3c787b10f6a120c53c884d0f66027c50e889f12e212e4656808b116a22044bf81b30a8d32b629b853914ba17ac43a865f0d6932ae3958c99149932a60458495117225b64fd896c994f120c37f4ca58bca16ca651c7b10fed31e663c892699430e0c1a84c9f83660bbc52e8a6d193b17ac64dc8751015326624f86fe992f017402d8003000204d413a8c9591ca324e4f0891099230c041dd831a991f179c2d84c8d85fe2874511889f112e24944a68935063a10b408c833c99171b9c372850d0efa01e2644c6e70dca143423c4c7f8a6631fa643c7c30a66027a642c6bb0e9a1cea641c6bb0eaa1ce2640ca0f143e274263fc2e1013d31f65f2870d17d131ee3828be898f3284c4ff4c77820203fc63a49cf93d6273a63ac215042e310e621801098e703342bc4c71889a1b8a637c0cd063d31b644c89c898d703f419e4c6998c22652633c5b90b5e3072632c895124e0c72631c88501a6220c0084c61913e262262fc9250639314e00881e918a51896312807898bb22dc62dc06718b322144554c5790fe004262ac01118a7019c43f8a0b115131464fe8c4f943e24c2626c3f91099312e3ae8c49878a20c2623c49f0b5d311622c8b9c89c313842254c438116220c50688b6988322dc0454c3f905e30f644b8a149877127c61cc2210dfd30de24f8c35844e1bfa619c475173930c61b28806985f080c3734c2d96b21c345ae4c2b976a1c345dc4c2981d601e45648c2786c62b52612cc251786176c5cc4c258b8a17245ce4c2386ca0dc45a44c1f983e30865fb8c010e0a303a60fcc1f17e21c345fa4c1f8e0e1c645ff4c1d983a307c5d685c51761307e2e885bf178530765dd8bcd0b762faa60dc033018e058c0a4808d00f1) (ReplayFast.packedGroup 6 0x27a6c8c98d0d26363e44b89b49b1b2644419889b143131866308a1c9b170e0c4074d899b06253a6c3c8db1136281c4034d858c8e1a4428cc5191095360e50989269ae7194c2d84d6b8b7235ac2dc8cfb0b66297424f8d729af3284c4e24d6d8f0201e26a3c8071a8b04c469aca071a4326e446d4d118bce3382658ccb1109933765188a2b19ba1bd264fca4514aa0c640c080f31a2234d46a28d21193d35165228a551a8a351a6b5ca510ba6175c52e8a4d0cba35fa6a3cd471ad629e26a3c5b906c6016c0008d6314e217642ef85e11ada294452e8a4d14ea35e409a88df1102246c5198a2d00ba28c465285b10a62127c31f865f14ca213c04f8a1d056e227c4a684310e1a1c541784d45948a351452a4caf8bba174c6574d4586c6351c5388d5f14ea35e46a24d819a1a213c532863f1aff127c2da4d7d8f3e1bd26bac86b14ba174c5288d57191d357e6ae887110de29e452e8a6d0bba174c5268a51194a323c241849f0c7e299442787991446225c49a89cd06761ff437a4d478b72200c2ec85e11abe351c43c8a511aea29326bdc4710b1135e618383b5067610b46bbc931143e25326bacca50b62127c34b8a650b1211d43838a609a6b29546888a450632060407983371a6935ce2ee8a4c9ae3225c5004d679236359650588de90b716e442d85b09a8f16e42ec85df0bc2294452e8d65149934d62dc83631a6a35ac53c8d671a8d35be5008a0312a1359e2dc8d671adb16e451985d90bbe17845288a5d149a18ac2c4858b194a16c425d865f0d6e05a40dc4d6b8b72357c6b3c80b14e1358e2dc880a9a6b16e41b18d6314f2359c5388d351a8f29d46b58d47085934d66b18a79041a16e41b1887114ba17742e98a4d14a232646478a650c7e084c4278a3d143a227c670894d148234d42164d679ac629e42dc8363100617642ef85e114a229745268d6514ea21dc3e78d671ad725346b4c89f143a33fc4274d6780ba016c5188001085a10c41da82bb026a237c440891b194a0bc424f821314c93596439862b14da162423a871914c1358e10685b906c600b40158d5d14ea356c216894f112a249c1918a411abe29c44358a5d0bba293464c8a65042635866708a3c9abf17642ef8a5119f629726aec86710c629742ef8a709a2329141b18319005600a468881309aab213c290884c9a67206452c4d1191b6226c50388d5112a262c469889f143a24c4079802f005635546998a751aba235c44b89511a21357653c83f3109e0cec403863f0ffe29c42bd8c8f14a134466ad842d07ce34426adc3b51a2134ce40a8a7907e60cec1838d329aab060419b8d5514ea235c44b895111a6227c50e805b14620004515842d08620ed415d8a49026a23844428821104a22dc53c8a6901161e844264d5591ae225c4a888d3113e287402d8a31000228ac40a8a790862213c42682bb1aa9356650688e09aaf199c52c4d558a420e6a6a9c5f310213546113820314ca1c145304d4f863e35364b889249a97332c4274d1f8b3e147c4254d198f36212a4b8c89f143a213a18cc97101fa291418c8121023e03cc68f8421083a34626a4c3851a5f093c51e4d1987ca00b401580291a32201c5388d2d14820c8c49388951206093c51e8385069d34661f2802d005600a44ff8a05112a226449389070646093c68c8a409a3f06cc52e897101fa2914090811f005a00ac68f8a711a5e29d46a48d2b1482352c1e283229a9724b444d89911a7e334c5284d4994ba21d44358a6d14f234dc52083831a7a351e1da8d459492350e4138a589a6f00b401583c5064624944938d37125134f64358a7910ea29b469e8d3f14a235062f888109a7f00bc0158d309a7b26244c5898d1a6f227c44a8897143a253c50a884d08561f4c4184d2f805a00ac40a8a791a5e34f469b8a409a7b21c4695c3831019347e68f81b314ba25c407e8a450242047c5198a2d1a5629e4204840b081a292404f881514ea0ed440389ff1402225444b8a1112a220c4215874b05ca1f64536886d0f6e15343fa4d3b84061b9269cc47700f1347e4b880f3023e048407e8a450366297468f8a790302017c02d8a31005e00b40158a2b1a5629c46968a411a7229d41e28323124a249c494892d113e225444b889b143a253c50a8991109a213c21588330b32192c15f857b0116184c45a8a0b134134e60798d2d1482347c53c802d005634bc69bc3231a6b0ebc699c81b149134c62ae857a9a5f24b444d8991124a227c50e8871005e00ac427880b0b3217c42bd8a509a5b0e0c1a74d2b92e206cc090811f0302017c02d802f0056000440389fd13fe227c44a8a1d1316284442785990af6296409b88df1102209c40c89a1149229d43098d29876a20ca693c899120d346668c8a3c9a4711ac2c44d178f0a01e24b8c9711a46345a692c6070afd348e52a81b314ba34846828a789a43060402d800114560fb41f98135020e238450688cc9a2f25c453883190242047c0798d169a3f207c52c4d1d93fe346e5098a109a2f0f94016802b0052108420e880713fe281444a8899124e241c191824f148228f468b8a451a330e041a74d1787e6327e1f38d1114f125c652a897114e20c64090811f030203cc02d80011456327c65d4d158bce2042689c3851a1f089c1a84cdd8f4a3372686c875109a1e645364cb58cbe16c264fccb5147a)) (q (ReplayFast.packedGroup 6 0xd3c1aa8385041a34ba13cc87114ea00ac014813111aa22544c58907148209e46a74907878a365a10eca45043a20240d98029005604c446b889712a2234c44f8a1d069e0f942168da314f2218c2048a75076a292210ec1b3043923661f2834e843b00a4015813111b2226448388d7112e26d4469889f143a29140168d4f1482365c1e28a7510de218c5368a790c86213c348884b07ca0fd420d853b0f320d3c10e8d488a27295409180f30a26047c02d836306de34cc5228a4107ca34b2699ccd90bd629742f38a510bda29346ad8a7906ae0d8c1b78379148a290451e8ca11a2634cc5324d5b805e00ac431886914ea29b430385411aaf36442bf4d33805e00ac3878a6d10de29d4303857f1312262c4c6889f112a225c50e89b3142a21343498833105e1e3c29b83ad0e961fcc128832a99b30d5c408451394aa048c66c85129a171ffc2bd4cd98bce29442f58cd914b9144e289880a99b300bc0158029036604c446a8895131615fc3038cbb9a6629d2480c4450955144e52a812301e632ec28985eb0bce202452e8a5107ca00bc0158029036604c446a8895131615fc3038a7510c629e41f9834f1489144e52a812301e600bc01580290a2629e4435886314ba29d40d9813111aa22544c58d57191e349452845139976061c1f28a55024603cc518800114560fb41f983f5149229140838d2d069e233c1aa8a41070a22241068a3d11722404045889f0a2633fc50e891114ca241452e81b319b2365a65dca55024603cc017802b005232ec2f585e70bda29745288a4d036604c446a88d711b2225444b8899131626d44ba857f0c0e29d44378a6d0a821a4425c863f090616da65dc123005600a46858a7910d6218c4348a5d14ea29b40d9813111ae225c4a88cba9a17295409180f31a1632ba6a7c3831021342e0158029036604c46b488d299bb25c44694123824235840914cc58ef601e2661c89f143a32d6425878f0fed048e0918a7114aa03cc2ef85b9195f336c52e4c9f8e2a28f248cc76b0fe5048e0918d6292231e944254905946628b41178c9e90b7280c48241239232291452a8123024203cc0008a2b10b6061c08388cf111222e466e83e51a5a29042dc8a3114560fd41f6808b1492144c662834f041a0e1451e8901113e287467f89111095327e65a809e92231e943cd8a6514da32bc43a8a5c920300b4015802912022494127841b0645216e016802b122229e442d8d5d1a5a327c53a49119a1629046a78a3d122229946578cc29223342c520802d0056244452e85d314a2323c31f884f143a227c4928323078a29d4437871114d9353e2dc8d47870a2042685c3830b72204248ccd6314aa048c09080f312320fcc66ecd7514f1335e4428832923316e4016802b123229e46b58d5d14ca29d46858a3d19c2327e52083c5085a362419149199232290417f8c9f19872974438887514ea34dc5364c9f805a00ac2e98a51191e18fc6a749198b720e5451e891914ca32bc52e887514da0bbc218894d113e28746c08729149924665168a33004e0e540288a3d108e16e41098d5f1222297443d85dd0ba6293452888110e16298423a858d09a60ca43f586ea9223343443a8a1d14da227c177894d08610e562dc8ce08633191c42840038632327c6b08003072a29c2470c4750dc5237e3bf8d6c872b00ac014837d1a8d000e18c8c9f1ac203f452280f300060f9469683951481221661e8928872b0dbc6cb8395078a04d666b8a488007327c07e8a45063235840c080f31ab6000c53c805b1ab60d5c431886914da0dbc1bc8a41147a328469682270812299409a8ce08847181c6c68d3e859b30f44c641358e0a1c3c5308a4d040632ac197816f07c20aac159826709921baa001c0f303020c6464f80fd148a35846ad800300b70d5c40640039ab60dbc1bc8a41147a3284696822714ca000c4278d0d0c862972001c22714ca08345208357143a227c4a689b1000604d4217805b14ea21c44378a5d14da190c3ed869080b7287444f8989044e2994106805b19c209e62f8805d9a7e294202dca23112e27344cc8a1d113e26c402d800114ba190c3468ce10c0e294409b85f311c229344428489116e017209ac3ad076a0cac53a820310de29843828a6c8007288c44b89cd1332287444f89b1129a017c02d8a31000228ac52481351986237c47088e50a262204442888d128e25fc45b891101161e9c001842f05d229b443a8a5d0c861a442a2848900bb167c3fd8cdc8007289444c8919143a227c4e18a4106ae017402d802f005a000c1d68423079e0cac166820304f2298436087550dbd356e01580290262234c46b889f112e28744a88d5b1a5629046cb8da11b4a29e26d3c2270df536964108a49075e34ac5204da1805200ac09888d3113e287446b889712a236842184da38c86213a6adc42d0862368453c88631ab629d26d0c05b14620004515884f109a192c15f839a9ac303f452280f3005a00ac2dc85cd0b8e165c0918a7114ba202c43888751ac229d453683e51a5a29041e2834f06460e144938a3d112a0bbc4a784329ac321c443a886b14ea29b453c884f143a227c4a68cbb885a10c41e282ef1ac2290264fc18100b600045158c9f066a32ea6cfc49f0df136763938a3d1b37089c6784d99995a26c26cbc02d005600a409883231b2b360c46a4d9385ba) (ReplayFast.packedGroup 6 0x1b6c1338b0115ba0e1c2f985ed15a22b845728ac91a6303646984df1875e10b26f7c37106020ebc18d4865816202bc4328ca28ccf199c5744ded9152019a6f5c35f15a937a631f86b29bcf1e4c57e4de58e3e2b726f1c3c506e237866e48832987f30fc5004ddf84ca089c56a4ddd8aba376e06c85789bb30ddc4034dd78b3e15ec6eac483089a13326e9c65715d1315e4408c569ba3194c5744dcf8912167a6e5cdcb140d37363fc8afc9b9733bc2bc4dc9942a371e44b8a01100d37161e288329b87036418e49e381161ea445e89ad13c525e6505897887bf111c280847e87bb0f7c03983dc9b83074c1a4832e9b7f20cc507889f143a31326dec22704c936ee28485050dc536e63da822b0df534be2538d2e9b6f04fc3004db58a1611e26d9c4a51b621be42db87b50f66043c04f4db18046129437c86ff0f6a08c26d7cbe30bd62f126d6cdad173a17ac5cc4dad8bda17d45e14dab8a1611fa6b4cd691b562cc438e8b9e9b571ca438d8b3a9b531ed43fb4da5978a1c145e34da18f622bd26cec06b00da02c43c687f89b1b2eac3918bfa9ad335a45fa4d87806a00dc52787231b031b9c5314d7586e635b602681309ad72f442f38bbe9ad32e943918b409ac3357c5d087231679357e384870b1661357640c8bdc8c4b189c3124d5b893a1be26a8c7b10df122fe45f831e9a930dc44034d438b7e34fa69ec7f905aa1fba4bac9eb12e934de32d849b0b6934ce24e8d2f8f661be2692c4751a1b1d2c3714d0189061c0a67cc7b10df5337e1fc8da299b729a43aa8a60999b338c4ff4caf87e6213264fc20d0df528c623a858c92930d5c407493d841a0d42493c89f132a167a483c82f120b32b450748db8c86226a45fc2ff1489226e1f9884e9127190c6d188899966167a09aca031331048e0008a3880b7287c4ca400180b629c41be8000800722ec4f089488003000407e8a4500b629c409180f3000604d453c454787b20f5c6574135805a00ac014880713fe281c44a889b124e262c50888db1a7e04c452881a5036629744448547026a2902444ca33145a1034204840b1492027c3308815103a215c53a8a69076a20cc41886030e9e1acc2a68a6c8007016c5388123005a00ac40389ff112a249c09a80290056048c02d8a710002201c503889b11b604c40d98a5d13fe22544c58d3f14a228444fe889f143a24f407e8a45000603cc520854707ca213452c8819104e208c53a8a4914d20ed441887310745151e5198a2d004e0d3c1c08a3d00a21c9c395872114da293453085ef0aaa0e72000c0f30246016c5388a5500020ddc016802b0052201c4ff8a07112a226c49388db06460c7c098841d0ffe06cc6668a5c8a2700b401582ff19f1047e101805f8ed61b92000c05b14e20df452a812301e600ac014805f000229e46c38131034a06cc289400180be016c538837d1482047c5228a55024603cc017802b00520004515880713fa27fc5028a07113e225444c889b143a262c4ba88db026206940bd81b3020e297446788891172241c532890514a215fc66d86030bd229645268653117d017e02d8a7106fa047c5228a41024603cc015802900be29e46c38131036629744368a6d0e1a3674532405f80b629c41be8a41023e291452a812301e6017c518802f005600a40008a2b100e27f45028a07113e226444d8a1d12ea236c098817b0366041c52e88cb119e2204444897f1172241c5328cdb0bd21a6c52685b7090612e428c88930a8d146628b8518920b06cc52e8d010bc60f942d883550cb62412483ccdf07ca0d3c1c08c9e8a2729744038cfb14a21974017802b005227fc50288951132262c4ba890719b5047e08f805b14e2048c07980f90a2532be3bf8078934f282c4d3451386d62954017802b0052201c4ff8a05140e225444c889b131625d446d8131034a06cc52e851314f2197467d8cdb14a2241e2f4857f149a180c45fc5b70d66120c29b84b88a2700a4015836b100e281c44d88db026206cc52e89fd113e28744988a5507e633343ff85129127127c3928a4c911b00bc0158d24823f016c07c812301e629c41b58a55005e00ac014880713fa27fc503889f112a226c4988a1d1316236c09881b314ba047c2f185e914a229342bd87ff0a2629e4436872514d9144e5188a2b07e62134427833b0a42193c16489af0847022c44988be823f00a40158a7106d6201c503889b11b604c408f8a54843b22ec44689ab0c9d047e0d98cae80bb214421887d70d21016e079851301fa291410e8123023e017402d442187760e8202ec05d06de290213cc5410d21017666c8d2d19420f941ab8379147a089c532805d14ba21ac2f88a7914a234346308d3e80bb0f9413c8a7510de218c5368a791b461c3c50e8a4d113e17cc4c4805c84f30f945198a2d004e350c52483b5084629442f98053149a09e444f8a1d1b4629e4434870f14d909e64a6842f05ca1c24133820314c1087628980fd148a03cc09180fb043a202c016802b04f206cc52e85f114a234ac5208d3f1322226c496813586460f1409a42799a5629046cb8907026b0ebc09a421d948a00b4014821d14ba21c443a886b14ea29b453c8279084229046968ca10706353c1f2820d0be2294469e8d3f075a109c4c5832b112a240c1278d5114791086016802b00520f141918d37124e0f9421088951206))) (q (q (ReplayFast.packedGroup 6 0x284c4f84e678e322c02732c98b112a26cc3464e638aba122422c8c698b3e31a42bb4e61816202ac0488a8100da28dc256847f099937562cf8dd50aed397e048808d00da01a42ff863b102a19f272ec37d0366201c3468d8f9b1e280272dc3ad1065396634b880a932b03f40d985a1132a227c4d8868c9caf06cc3464e4b8906392a72ac4d315b9394e02d89fc9ca3033406c832d15a1393e3718af09c9b03f42d04e4b89a22b72724c98901fa227c4ca85a09c7f12d418e4e1d823210b26ebc3e51bad37ce0798dd79a5a2b526e6c78f0fe533ae2ae8576849309244e4c81f15d1270e05780ab112f0e146de44b580b62492124c4b50bea2bb42f98ae10b722be45848643112e092457e88998f26212a124c4b50bea2bb458486430be62b842ae824915f21aec2dc80b1015633ac4e18989131e227c44c89951392167c6ea86de938716e42f98ae1161217d45768643112e02c40578e190c0e2c144378cb491531e3c42548978aba02c40558a1d1446227c44b89891332375a432c483099912d622b824915f21aec36685b915ba22a457085f115da1c6c384872315fa2bd45668ceb10ca2c243218dcd143a227c4d889c30dbe113425a858f0c061a2a6e6cdf3070a37326f9c0af015609941138dcd91b62b52675c7551b9a21bc58248a98d76157422c857b131e22644e48df30dbd115e56480cd04921b342dc80b1015e01b40358069146e38fc7148b050f1a22a458084570ff22bf438d871d15ba2b342f980f113a30e1c406445795f21aec1248ceb15ca115c57680b1015e38743038ae10be62b7438d8afd0fe621a43c78b090366274270ecceb15ca115c57685b9105e284450a8895112e26cc4c689c70dbe386457085f315ba1c6c25a8afd0d1621a43218b089c3315742bc4ceb88ae2bb42dc85e71c322b8436f860719d5274657c82490d7616e4321884b143a227c4d889c30d1a1a4436f8607096a2b842f98adc938b06a434848a9960a01b403586cd0f1a2be470e8b090d7628cc05880af01421c64390870715fa2b3457a87f30f1e377c40389fd13fe227c44a89d1143a27145088c830e76212c36f8e17105e10e4276828f0a36057c03384d912f222a26efc0af01560d5c1b58dde9c3b1b3438c87071c39391e3838af49c8b08b43814e43845a1bfa675cceb0afd115e2f5845715c939060d982789c7f2be43aa8e369c7b33dc1914e3795d220645824df3816202bc3a587550e9a2c146f98afc9c6328a44abc42d113b22744ab4d9d8f2633b6321884a88af16e42fa85f115ba2b842ae845919da1b7a124caf90d9a16e405880af00da01ac0ed8457112a23544a78a211c622c046ce8e37159a079c5688e41065e0cac06683ad07aa38fc3c68ae515920de471e80f301fa2b541a783e50812092458481b3109a2bb43c7879315fa21d43fa4e4183b638dc56681e715a22b245668e27019a38fc57281db011e0234035806906f238f407980fd06562b541f0834f082a10a6431880c84930de40988249085138fe2dc85eb0bda2bb456e8ac91c7706cc02683790261389e0ed832e9b3b38c45808457112a24cc1ab8e3b15a20e1c1c18acd15aa367456c83e7060e08fc19d4d9d9c622c0422b8895126638ec5688ac907062b541c38acd10120d5c46a81db1c4e2b9407e8e3d019a36741984e3d8b7204b4095804d03662b742fa8aec9b3b1b3405783d51b3a1c7457e4e2788ae22544998e31160238ec56883871c4e2b3271dc35703b602bc05581e7159a0e141308ad5041a0bfc19d83e707e62b644108b089c730c1c19e4e37815e02ac1334c3d987a271a71ac383065538ce05780ab070a099a718c5b908ae22544ff81db015e02ac3908acd04ce0d5c4034e2f8ac6315a716c0fd1c370f9c19e445788ae2b3470d8e2b8e422c02714c81915d138862af856118a9386e22b8acd03ce2b4450889f11316076c36d8e1b1c422b94713c5ed1c4938862dc8e2115c217cc712c72315b9388e437880c926324c450f88d29c4315742bd8e1f819a0cba70dc38315aa1c8c56e85f30bda2b84572855d1c35373605880af0e961d346e64e1d95ea219457e4e1b95f21aec2dc857b019a0cc41d6888115b20f545828e178eaa20c270aca7d1466028406880d718a9383e05880af1be721bc3fc4881860e200222bc9f103b62be435d85b914fa28cc05780ab014237cc57a8e0f16020984133820d044e0d5c404838715aa2b4456481e103d20bfc70a8afd1c2e386457280fd10020cfc21d855d0aca24c45708011113e17cc43f88d315ba220470584571bd938662f685e715ba11645704e17931616e438d8add0be617b45708d3115c9385636680b1015e21943fb8b090f1e384e1f98cb1867632c449a4e0f9be62bd40ed80af01560984106822704ce1b3438c8afd10ca2c241ab8ad50b72201c4fe889f1262383c07985b906ae201c4fe889f143a2b2407e8ae50e3e2b7424f85b70c7e212c708c78f0df1383e1ab8e0d87e60d02259c5a3096604b2705c1ad01aa04aa704c01111f6220e50688829c0f06cc2194c5d98ba022a702c4830b45219605880af00da01ac3d888651c071e343f94e0185320a4c2194dff85fe0cf26f9c98b1be513c63a0873b09e213626fec79f195d37ee0d583f1086137e61c382669bef18845744df581aa0c726f9c1db0b7202bc05587070e12) (ReplayFast.packedGroup 6 0x15dc2bc88370e76200422a844f039a0a3c70a4e839caa160457a8593016202ac54080910d4621d457e8f0b15ba3a0c26984d108d212b2785c5811e062bd22c0cae91046160248cc0b1015e1eac48c4f098be60e7277ac75d08b23a1e4178e5f859a15da725ca03131916062c08e5515d2180c4058e4b10ea21a45768b090c86397c50e8a1f13622b242e38e569cbf21d4576886916123bd46d14e4b95f216047258e5515d2180c72f8ae10c2e207c5768b0515fa1d3c5848643120e226272fcaf90b02392c5828afd0e9e01b457480690c0615a431e882f10d6283c5848a1f0f26287477a884c9c97395457480b10156180c30d862115da2b84405855d0b76218c4378b0915fa1e4c321884b144628745018a1f133226c42cf8e5f1c9516062dc8e5515d2180c74386a315da2b242c088691612190c0d9868d136e26e4513884f1deb0fb4773458180d201b47148e870d4618f42f98add0b0201ac57e878b1de93a1e7148ae91e12207c74349c79406271a743c06d00d638a43c58afd011e01a404887c90df23c2c31e85810be61b8c7438adc9e1739542c98a81012217d456e84a9088a3bd2784c80d160a16e472a8ae9016202bc3018eed0fee1e3c3d88b091e122bb430b8ae1159215744178a15141e280c50f898d143a15e442680d915a20e0c1f98ad49e13395458286030c863a72783c72915993c1638e8acc9cab2ba440c8e549e071c3c57e4f019446235e50188d69deb1c6c7274e559caa3bd45808ae500d201b42f385eb0c793a9e1f98eb89cab2ba4753861715da18dc5728e5515923bf456a8f0107f23b9a780c5b101e62c1456a81b306c6209c56c83b5060e10b46bb833c9dff0bbc2184ea78c6e3bd45808ae91caa2b5458280b1015a01a403686030c7a1ad443a886b15fa2c241f98eff1d4e213277fcafd0f263ba275cc2ff1b8a0d647714e5595ca3bd45808ae90c063ae430b85eb15c22b245828e551a9e2b4272ac0b101560f1406c836f1b8a2854501898d12520c743ff85790afa175c2268e549d732b9477a8b0115d218dc034806d0c0618f42f38c8f0b5e043475c8efd903e2c2275ccb050bce2b2457681b31d72204457a8069146e2a040488383070a03b4566858d12020e743858af09d73211c047808d146e2a042528025045a209c56c84151a520ed41f6834d14220d5c5098eb892e7280c4b94ef59c523bd277dc5e5188d3be67368ac89deb3a4477c8ef5100d3be65748ac90bbe1764576861715c13bd677a8b049def209c5744ef58c0627fc779ca1314222ba46948ee69de31c7c5784eef93fe284c508882f1ddb02c40578eeb8e961fe2770cee115e93ba64118af89dcf209c56c4ee59b9a2132771ca15126a0cf249dc95912753b86383871315e22b742f28e0e9dbf1f5c2184edd8042129408885b69db711642bf4ed194263b4276cc0b101562a0404884d109a6119c25647f59996212a3b6c0b1015e1e3c3cf87f50eda2be272fc5c31cbd3b5e05880af0e961d543f987ab15f13b5611086fa9c1f1c4c7074ed38f1e2132768ca11105d383e56e839d816202ac1ce49e993d627a2666cccd0aed33963bc8e0e93232644672831c9d9f0fb44264ecd8f321224765c88910953b2607e83631c9a0fcc763ce6b06793b16627898898ef0cf463b833a917322e40454ec39b321a32760c37f1bbe2b3275fc9b9136d3af63a7882e9d77201c5804eb9929e10b275bc1db0dcd3206640873a9d6b11bc3714eaf8e961fca754c26704062bc244ac5c71591199e3a586e48c6f18dc44a86670122023440f86749d470eec4194e95959a1c5c57a46378c6e227e30b8ae8912b199c31b8091011a19ec30b867c8ccf3aa444a8ad50cce3a545828b090c6e18fc3018eb316023a7457e889f0bca3a8a44fce9d15fa1c6444f8af09d3b02c40578eae913f02c40578eb5113e2874425884f0f1e0fe456c87f71d3a2bf275ac0b1015e02ac507882f0e961fe457e8725073a2b72759c5e710153ac60468a81018a0442756ca1b125e0c6a754c667012202347544ea1816202ac39084d308ea2bc244acea116023a4444a4ea5920a20ca44ac8951d4a2bf43338e95160a3a845808b090c7e180c05880af100e3ab4757c7f90fee1d2c3c7882f120a212a756cea116021a5c755caed0bbe2b2244acea515fa199c74a8b05161218fc30180b1015e024404689fd13fe227c44a8a1d1422212c417878f0e961fd4754c6971d3d3a963338e95160a2c2431f86031d4a3a9e50e889f141e20cc417874f15f220941da8ad89d4b213c74e83ed15b13a8e3928adc9d4318dc2f388110c6e179c3338b091d2a2c1431f8603012202341c18ad1078a20cc507889f143a213c1f68ad91d3a2bf440588751d3f17fc33c4e9d9132209457c4e9b8d1a3a664198e979a3626ca74ac63701220234310862b0cf13a4e17f831a9d230df45644e5d883a1a326e8c5df1cb918de03680691ba217fc31b4e8f8406099a746c0b1015e1fdc42087f29d1702c4057886f0fed3a263888acc9d0f1c6c5784e85816202ac2684e838e0a2bc2740c70d15e939fe05880ab1cfb127c2f684d09cf717b44084e798ba6395a73bc0d9063d39d62e78e5f8a821a2a6e8cdd11cbd39ce1f9889b067639c65118935940624d2737ca23139b280c4e64e6d8bb20df44034e6b933a26e449c4e69932e)) (q (ReplayFast.packedGroup 6 0x22ce48a829e83a323bc0e8418d91ce0632061c8c10185022e45e808a915f22ec04540679166019a456c8ad00cd2246457806680232244008488f911e0042445c88b0021221e44380109f8f1c3438a8b4104061c4c5d28fc588ea1b9a646c35d191936ce00e8db29b6300746d84c75807e31d279fc0491e7d3b7600e8edc985300cc614487f805a21fa2a3c7790a8d3b662f98ed89c170dbc7054d7d8d8235f279ec0491e79144e1af85129a9317146a44c878092321a082c03d02090bc605382f0836b02940da40df8056037a070c02b01c107be01681ee83d700b40f541f1805a07c20f6c02d03d9041e01e8106843700fc10d4219807e086224ac0410929124e020849288bf00bc22f445d805e1172230c02f08c1150e054854281c700ac071454581521512027c029009d118e017846281bb00ac06e4fbf815e3efa794c0b11e51240602489009b6b00dc6da4dab806e36aa256c049095912a602484a889570124255447d806e11f22abc0b10aad156e058855a8ab302c42ac40ed806603b2077c03301dd0be605782f885fb02bc17e41b9815a06e20ddc0ad037501460218050837b02b40de40538086014a63fc04918fd04460228110822701140894117808a045a08ac045022908c6023823088f300dc23c40f1806603c217dc0af05f508d60238234846f011c11b4233808e08ca23fc03708fd11ee01b847a890300dc240420b806a082a104c0350411081e01a82069baf14046eb4f319e663cc21efc03707bd3f0e1a0833d041a1ffc7e0ce050e0121fe35c86c30d8a00440f6887f141623c27dfc2a105f53ef60d9836f08593eee03b83e29f731fc429487f89f6f1c7c5cb4fb58dfe08346584fb38e322eca7d8c70f172d3ebe1ae8c6a9f5b111437f4fab9b321a424eac9eb13a93ea624f85e909953e767ce88069f4f09542664fa587fe2132653c20d194d3e8e340884a9f43333c6764f93863624a6501892893a7080437248b79426274a455cf950f42022c45b8a0d11563e4c3ad875900cd3e7e23986ea9f3b28444ff4f9b819e04aa7ccc76f0ee201e27cbc15d106522d645a808a9f2b18341e688329f2720c441783cd0796182c0334f9185960b2419d4f8f88023e36324884e9f1703541e6831c9f13057418e421d843a022a458c067135a22c27c3c74f10613e163f885090fed3e0e17282669f030bfc07e835d067e39ac2d24f7f920a3af27bec60b105d000e001808a9107220c0084967935a259a62cc06718b224724b2c9fb12c93dee066831c9ef31ffc7264963941a258a7bbc78f1eeb120c37c4f7381fa2c527b8c01f01920eac41282809423284c50888309edf1bfc106833e9edb140c3c54f6b8f3e212a7b4c4970b653d9e2ef812e9ecb0b9410682649ec7125c2d74f6191a604ba7afcd35025d3d761d688309eb7209c5d74f598e0a2ee27abca2310953d5623484ce998b11cc37147898efa33123c3c78700ee1e224b5ca0b12d53d4e113834c9ea30c1c1fc83a09e9f08b41aa4f4d893a1bfa209c19d0342323a208c413013210427a5ca15136a183441981570d193d262008f478c9a213a7a2c0fd0b96168a7a1cb3917d22fbc5c382ef07da10aa7a0c12d025606cc59c804d17393cfe25485250a661fca79ec40718fd18d631a863300f118be317863100f13cee32086910a2a167a1edc07500ee0f6a79cc1a108293cde2dd8cea9e6b0cbc195816f01dd3cce40f882717293cc65f08f2f90422e12796c3b5171932266448f2b806e1b9a794c5090aad3c9e1b08f25860e3c8e1f3833a93e327c44004f2183ee1b9278fc80d070e3c766b08bf1173e1c5c59d4d93808e364a78dc0d916313c6601980370b193c5e552809e9e2b365418e4f1386020bfc5b24e9d8bce162a746c709173139a63848b969c2b1ae435d8bfc910322047348e4c916b282c45a4ddf8e122f5a6ebc44709c937565ee85f3173528764008e690b3d151e531854716ad280601980370b1d26364c6899993922c224c6caf5131a2c140e68b0115e23954574860313322bb430b8ae10b7e1c643908afd159a3b5c4178a15140628044038ddf159126664c681cd15e23954301867f0c862c1458088470e322bf443c8e9c931b07345808af11caa164c57480b10156180c30d862115da3074570855d0e321c7c57e8add102a3a34584878f0c86212c5118a03131a26646ea41038116040c45d89e111a126de180831a839b2ba440c81cc8b03046470c41cd95d2073430b8aed1caa160457a8603143a16e42f98ac915ba1224582881f1612190c0d9868d136a26cc4db8a03142626e44cc8a11144e16946e28da3113603cc6eb8ad0943b385457e8a1d16123a0e434880a943b385457e860315d239542c081cd0c2e2bb47418af50b263b6456e85c3160a02c405786431e261fcc3c78ced143a287c4d8868d03662b22789c74b0ed62be43cf8f11920e33b2741c5931d062bc2787c755105d3c2e3a5882e9d072bd43848e829c2b073472a85810b2638547854f0d8c0634a2785caf50e1e3a0e76c8adc9c2b07342c08af50be6262e3878adc839b2c1472a858115ea18dc05880ad00d201b43018ae10c7a3a0c35a85b90bea2b2456e8f0315ea1574244870915e202c405787f90fee1d2c3b5878f15f21b0440681cd1426265c2d180fd0e2e2b541c28acc839b262c50889d313e2) (q (ReplayFast.packedGroup 6 0x418283cc80b0bda41de3918b9aa0eb15042ee868a9bb7174c6ed507381b22c2a838c63f209303cc6475001966e41246a690011d662f72837caf3155e3172836c72b173d41965098b28a0a341943725049a0a218fc8248d4d166e2f748348efb20d71c545eb50698e562e6a828d05117c1419e1d7831ca0cb076c6f750638e2a2f92828d04917be41445a950618a7a1a2a828c3ed075e213c5118a29125235c444e905106e237bc403842b03b6092c37384751fcd41461d78b4320a20db43bc89b720bf076c372505d9df6325c6cf8535033e19e282dc375100d416637386e320af0ac410350558ef21fba829cdbb0aad41465a19039181d413e177842aa09b0edc825c1e3063541267598d4ca08f0bbc5095037980e15045d14d4d9a9a40dc8238bde896316ec2ae8a23144e392c09a84b1122d411e5f08bc116a63fec8238c1d102e0c045d78b3717ba2f642ae8375205a201c5eb89fd00b632b42cf8f771095249e49389fca08f2f845e08b531ac63fec1808baf0aba20341ab8b1901b23f645118e4b125241162bd831f1d6f113475b50438462008c0e98c88a08341045d885bd173941062dd85c3172d40fe6d18fbd207b2274514503797c22d4c81b8bd2a0771de4372503985de0db4215503797820c042b48b3707da0db41d78da3144628845148929127e227481ac31d07423ef4216814f016e05e4819c13701be231c471503187f20cf2817c359063940b6360879f12b240ae510884aa05314cc25450279c9a2dda812c4751755408e7ba859ea0431de4371501f8a4a155a6a6c3931a9940763908b34a0370ff41fd8c5c916707941d882eb04da22ca80cc0f3069d405e46388ac9e2f02a4052869092c32ba478b44b19d7e167c258868a8a2b0bbc505401188be00444b444b1888214542bc857701a612c42798960a02b0c044ac5013902e2f626a6cd4d202320545ef4d4d9a9a2e12807c88711c522ce3ab88b29a9b2d4c6a68bd492c3117c4b0896b18ae1b14249500d919e22e2805cfcd12b228826a6cffb17c2353459b50098602338c6c18959063e26dc35e86bf01b6034c1db8c571bda401e302900588b615da801c721166d35361f68d4d145940063908bd49fff0dec7fec37116550da67fe836906ea2d227fecb2b06be2cb2516c3af14593fee5f08bd31ff3190c5e04ff7860e0cea7fac58d088a16ca7f9c66f0ce200727f8c5270a6213427f7c3e7076a10aa7f6c53f0a7631727f5c0fd0b493fa65ba875516e13f9e59c85db16613f965fd8721168d3f8e16d82df03b13f8611587029fbf012402285b29fbb2c447e68b0e9fb706cc3474fcf9f9e3f661f6884e9faf30343aa8bfa9fab3f345bb889916e93f4e6068bfb1fa30ed470b4fcf91362d9255ccab9180e1d545fa4f2b806a3caa7e6c3f9109d3f2e04c867a8cef00d4019832e8ce719dc04d86729f93067c0894e639cc63efe7df85db0bc22c6a7dfcb9d0bbe2c4a731cbeb164a17745d34a95953a2a52562c71d0e4e2fda560cabd165a0d8c5854abd86f20d845874ab98e9e1d745f94ab58b8e1a32558cbe30bbe2c72556cb1901fa2db254eca9d1786173458d4aa195422e12554c58d02e21622552c10d069d2a8641883bb16a52a762e285df162d29fe00f8a7e95333a8c417875d16ad2a565f58bcd0b8e2c92548cb5516a217145af4a8d87761d74540888510612a2603a8148950b012402387028b37166c19f4a0d83aa2832540c1e7192129fe0748a77865e0cb4535c2af041128b6180836d03ce0c6a50fc3e706c210aa509c1b306f210ca506c2a3040d282e18383e706c2084c19d8d770855280e2de8e62804b29bc01249fb94ae280a4fcca5313f527de52389f893eb29dc4fb49f394be27d24f8ca7313e527be53d89f093d729ac4f749e1949e27aa4e0ca4313c126fe51d89c0937b299c4df49b994c626f24d6ca3f1371267652589ac930f296c4ce497b946e261a4a5ca3512f5010e0188042807328bc01c42cf804e252a04fc2cf1f7d0146018805080a700c4029404f814600ec027401d803a027a00dc01b013d006600c809e804b2ae40124a03954200924fdca9d004927e6548802493ef2b0401249f5955200924f9cabd004927c6562802493df2ad401249eb953200924f0ca8d004927065428024937f2ac401249bd955a00924dcca89004926b654a8024933b2a940124987950200924bdca7f0049025604a80248127024c012404980920092023c0470049010e0218024807300e4012494b945a009204bc09700490116022802480cf252c033401192960042453c94b114d022e4d6808a911f26b444746cb93c21b2a457c9e1115d22464f0889091172784445492193c22482473c9fb11cd159e4fd8566910f27ec44348f593f623d2467c9fb119d231e4fd88c6914b27ec452495f941a25ea486ca0d121923ce50688f2918b2834462490b9416242a47cca0b11f1232e50588ca922f280c48b41d194060742061ca030185256650989f0917b284c45e493f942624fa48aca1f12290a7e4ac829e831b25640c6494592b2251246ec95911b922ee4dc88ba92bb26e44ce48b393d622ca400c9f91001256e4fb8800922f27cc400491593de2002477c9f510011b2e4df86ca91cf26f436548c193821b2a2b3c9870acd110e4af8442917b256c22148bb92ba110a14fc917053d) (ReplayFast.packedGroup 6 0x331c1cf82c50742286475f8a151252392c446910722062b2c54388af1882239409b80db064215e40e090e2a207392c883884f0c8e192442682c512520c048818373158e2a0c884510d81b60c82884c8af1882239488451039c96441c4278649109a0b144948301136e4274804831d03ba036488150b98c8e19243038ea3142a35c485c8b43218e42da85cd0b90ba2174c592510b8602427418e80d3026d42e63038ea3142a24a472583010776223485c837515762bfc6208d59220e442609b80db064215e40ee90e2a20f15840698578a173181c7518a151c96223450c8ebf141e32b46b8892906020eec85b89b7213a402418e8abb15fe077406990b89a3f192c68f51058a3e167a444c64b11122442881cac7150642e2880c8070bb22c6a87fc37506020eec4ff89fd1a36360c49f8ea3106241344db909d063a13f40ee80d30ade37b44568887122a359448586c7026e09dc1d250fd86ea43ee1b98b24a1731144843c6472171114645a845118810ede1db908710322d8287cc6bb16b543de5ae879916b143d65ad879316b943ce06b8130a1e31c845ab50ef8ba222d4620905521de438c6e550ef81ae0344228cded08a2220a876c6bf0d7a220a875c6432149421e1db908721d320645f650e786da0ebc1f68301124a24b46c18cc7195a33bc4a783a1073e2134427842d085606141628521029e0bac45a8c41084623a46f68d59135e06d409b864f01b217042b28e1909f215ea869cbe90f262f9a843c301210e434c5a28c19164e0dcc1f690d0a1cb41546ed90e38abe158444150e1817a041a86fc6f9094a322286ec8b5188222e44438ded20aa114286dc823181543660eb827ea1af221c0c088e3026d33fe4998a21067a213c0798cfea18b313c6638cad0676213c4268f8f041e191c86250d5862e37ba869c819076d43461d790a8a19f15745e850cd87ce2df2865c715180943263958baaa18f0ddc585507b918208b42db86652135230611684a7213510f61628c5c862f174440389fd195a213c3238649109a27fc6c1909d127e338c0ee802d0602431c49f8ce303c607740f3802d0602181482a907b116231044ac87a30f4e0b14460843d073e0c5c2bd50c7a18243142af8577087a2562862c88b110e239445c8137058a0e9a861c8b5188237b482a845b0afd43062b080d31b9511462af84510aed42fe80680bd0741403619e8f91201a041285ecb25158e2a0c40389ff127e0e84840839ea177113437450b98a321a2a85bc5d1100d42d6215824b136d42ce8558276a16304dc64a8276a15f2fd43c98bf2a15b1aec5e450ab8abe1b1c48b50a981b23ef4853cd89063942962ae85a0a1470ebc0d5842ca14303f4585509f8aba245a84ec3010772424606d831ca10f0edc84388192122306284dc01d0032011a848cc15168a2ef4848863f0c86422e8458bcea1330c740a883a0a1232ef45a28c1506ea423c4fe8cad10961e3c8488bf90e2a1cac6018ba9212f11d437d90578dce1b8c0e99056a12b35644868277074a424e05b8136a1231c8460a508f900e42362ef8b26a1171c543958c031df62ea283fc9ff1412360c49f889d06020fb41d7907ea11324a46b8831d100e03342dc858aa10f0edc40c8bbd1832421c3218eb3179d421e5a290871fb240d6514889d144224fc511892906020fb41d79034a10f0dcc593508382a24206162839aa0ff0c741d0842b1f7a10b405b814f05ce037c46388b8a0f302dc819500192c60e821dbcb53076e2f4a6e5cdcb100d35363d586f899d31e4c6264963928a28a21dbcbe1060240046a68b37076e0dd44b186490c8e2ebc52c8aa315ce2f7c2e8880713fe27f46718d83195a420462088b919d2256482690550aee15e421e80d3110e07146f750558c12181462d504d86ea4026180904c99d32ebc5518a590abe158444381dd1bdd258e59b8375175e174440389fd195a212c3908bd517be1e3c40b8bd911321e7c5ed8bd71b3e34bc8299054892b201c2ef8b14876f2f7c180859320f23f643248647175e29645518ae717ba40248408c41117222d44b188cf12da2c642e9837301b241fc1db8ce91bb6078c4c4898f132624544ba892f063a0ee46f6880b0bda2e6c02684550a7a12e438b844109290ede06c83730ba60c0434286090c0a37b41db81e306462494496891519de34842bd8d75087a117a83fc6490602157c2b0907f1546296444181dd1ab22b9c18085930ba60dcc06c831f1016249449685ed198e33bc6908b9b0afe35d40268455035e04b462d8137020e0edc7a8508187f621343d19012a0ff2b9c5518a590d021a142b786090c0a41ec8408b18a0f707740f18e20a0130c040f3907b201233a458c5009a0f61a043428b1903ce2b9c5518a5906e6036480488d520fd41ee18090831632079c2e9837301b20c7c4968cef0afe116483d50858e0a2f6a841c6810d0a15bc58c81e721030dcc18f892d1a4241fe6ba907b9a122e6a674c37301b233a46ed507997ba288c83c8baf15ce2a8c52c892911ae392c180880b101a16e42f6835716322e6c06c831f063a35d40ee81e307721a146ed857f20fa11546f65079975e41e45ea8ae7154629645138ebf144624a47258301101616e42f68b1917360dcc06c831f063a076c0ee81e3077241ec6f6907d0af61134373507d8abe158462b507b8c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8c5758a5d06023a8c41886032112250421e815d063a24bc50488070b721cac8928b9c887b13f418083bb0c2626844d289a31aca019c80482910eb624941d281370016003406087150d962452004c949076e0fb40048b33087a365e1b78b0a887f006c4d6443d947a2b2c18083bb213210f44278a23144224a468d893f136e0c7475183a1073e0a340e080b70c1622b4458889111ea244c47281ed026e385c0428276887b42645438acb06020eec3248647087a28545078929198e32b418e83a1073e213405b9080887b190c59a86470c9242645438a3d15960eec75188310c161a0404388071d662d0a043c30113fe27f46c1893f195a26dc1cf884d053610f2004c30107764554004835706ea0dcc043884f144628845138929026a24fc75f83a1073e346c18083bb1d463e54418860b05222c94541880f0b7244dc78b8a39115a224446388e5087d324e05b80de8acf006c4f840878c862c9489b880e8013455418083bb21323d9c0028a15141e24a46638cad197e26dc804831d07420e7c6d1884d109e077405b82c50c9204dc47188e5118e324c06f82770e6e245c2b38009229e3acc5714005a1320c041dd8ea31062180c3058cc9000a213c5118a21144e235c494893f1d7e32fc4db831d07420e7c0ee80cd016e162c2dc8f1718b622b4458911b1302231c4898085010e06040bc80df04ee1d3c8ac40059d461a1434086430c7e180c18083bb1b2e00140518ae31d3a323c56380cd01e63c5409740059d461a143408649077620c4664860b21320c048a58891000a00f401d88e5026e2a0c1d0812f11ae250284cc301077642627b3c30107763d9c8958a15141e24a46b88cc7195a32fc4db9009063a0e841cf8da3109a213c0ee80b7058a192409b88e311ca231c64980df04ee1cdc48b85670012453c57f912d8bbe3762895c30107763a8c41886030c163324895912d109e288c5108a2711ae24a449a893f1d7e32fc4db831d07420e7c62d88ad1162077405b911b1302231c4898085010e06040bc80df04ee0cf43a78b790bbe4562896cea3228e1a0453885138a2629127b3c30107760cd48968a15141e235c4948cc7195a32fc4db9009063a0e841cf8da3109a213c0ee80b7058a192409b88e311ca231c4678c9301be041c13b8737122e159c004914f014a028c7b38afea25b0c041dd8ea31062180c3058cc92256455c4278a231442289c46b8929127e3afc65f89b7063a2a041d0839f18b637b444881dd019a02dc88d8981121623240428087030205e406f82770e9e45642ef912ca2b31a44097804d0a89455e75183bb0d021a148a38d979b2e28e28a3cea30d02451c8a58807157545561b69154887f447c06f8137064206040ee85a50b4210fc44350999f2a28545078929198e42628aaca9b15be29441808b1522a2453c8a9d035109d45467ca88851f15453e323864906020eec8a58a15141e24a46638cad063a0e841cf884d229b033c840514b8c8e192418083bb1d4620c43058cc918b622c462089db229621345118a21125224fc88d83a0a2970c041dd87a3058a1e741cf8767128224a45404cc98602332280bd01701bd452656f8a5117760dd424a914786020eec4ff89fd1a36360c49f8cad1d463e541d0884f0c16192488d514594323afc34650618c1641828a1c823167d3e6e5438a3d15960fec1fe830107762c2c2ef880713fe27f45038d1b1b0624fc6568d211d463e5441889b7063a182c14d80cf1f36316c4488ded1162212c62088e51216276c455879b026e1d9c1d281e104ed450605a85650b4144fe3cf8c00a27b03342c5513b8a721a4289cc0cd1d3944de2f38b16a1c31ccc13b4001805600a4000812c9f370fec1fc83fd0602191c3218685115e31046cb88e511a2316c14883a5026e43847cd513590462c82899c8072263177c563512f88ea1baa896c5b917762fdc2c684751cc544ae18083bb15fe2b7c3908aef225616e42ed912515b544ae40389ff1b060c74066858f08ea44a63958adaa24f24b4690812ca24b11d42c45123936e4024890c1dd18a9447e2b280bd0b4144762378588a2370c04804831d112202dc4728136a217208c6044cf799ee41324a4c3b712922fbc5a3910b222b0dcc594510b8c0e3a8c50a892906020eec18e80d9165125261db83ed12922ce4885911522330dcc58d511586020eec88c884f222a288a88cc301077606141d08941222b24a418e80d91635442e59c911506da2bac52e83010776445c885884ca22f0c041dd82c5073e25044a28929143626dc540883103b6199c5f1511596722a9c52e8aeb06da4442889c301142a283c4948917198e0e841cf81cf0e6e09dc03081e3026e034c190511186020eec8878d552217288c51089291a3624fc84e90091d460e84307910b1aca37b2887c301077622bc45a88e5221e3a8c418860f0c2237b4664d00905223324492510f860228545078929198e442c1d0510996720c041dd8beb06ea44044ff89fd1a3624fc6568831073e2134398910390462f9a880d10117d5252618083bb0c0e3a8c50a8a0f1252331c65683a1073e213442782c50c92191c85c91030b7244245658a87115e23944a4910aa21328541dd836d058a24a418089b720120c7488581dd0ada239448b8c930e6e09da881c6071d46283c656884f0c8e192442683bb0602) (ReplayFast.packedGroup 6 0xfe46354317862e41fc59c8beb1fb218fc8748ffb20c63bec3958b9ca343129437c519f8336032a8cec22f0df5466e45788eca3331a4427a868ca32f08bc381507fa0fe3f628cac2290699464e0b180c701d941fe83f8d5d1829464618083af1f7a0e848c7c93f129d422e6c18cfea0ff190c31f831720fe422c5a2507fa1aa3e241bb85df100e191c32483170ad220645518ae720fd46363938bcaa30b1c5460150d590322cda840c81916310ee618083b89f132c6440c8b26862f0c5c5f58b3906ea2ec41808b1b01b217648c2905a876f0c0418e83a1073e034c0c29080862f0c5c5518ae7166e2ebc5ee83ed21a90c5e1db83171fb10ee61dc8f88862f0c5c40c8b44a2f3415462043178d02191c324917906e60c5c56f8a9b177641fc82d4d3589fa316a18bc3730d021a1406c831701462bfc0988d3520b50c5e18b90c0a2f345e48c5c819177946264868276a30f1c9c57d5179a1822b1c340864706ea33dc82d89ff1b06330482a9179150643528bcd17b22bb206455f43178c8e19248ae83fb062d43561ba85d120b627fc6c190d4876f0edc7ec830122f22d0c59983770ba2376406c918593fe360c83351798c8e19241b9917915be2a6c5dd85df20fe37626fac301077237d28bcc3730ba603648c0917923070c04868431781b2174c1b986470c920c046ec915d13fe02046c18317063d460605480a501461a4c098917f91ae26d28bcc3fb0c8e1924860915d81b2174c1b983011bb233dc4ff8a0719c6360c6908cc1063e0774877803d007604b21dbcb0b076e3f6285ec72717710ede58a83b707da213485e915d2183206460a50bd8c8e19241808b2506ea43041d790bca2d71cac54b515d86ea201c63c909c99ef0dd467b43b78ba22c92004c00916a600241db8b6316aa45ac8ae9179145145f61de883105220e7a8bcc89d161a45e4406517b87fa0fec620517986ae45da8aec009076e2d8c8ae8b4f22d62d547ec86431d662d42818c307206145de1f69164a2d700245aa8b2b16be45ac5118d71161a0dfc8b6c5df100d45ae0048b5f076e2d8c8ae8b4f159e2a2c5208b5516562c341bf85df100e27fc5038d711a363afc8b6884f1e960ff41fd91730c1645ac5b1884b0f42451a8b9c84f07f60ff4419882f0d16421c1de917189ee31728b6cb2b06fe177c40389ff127e346c5678a8b148218fc32486470c862d448b6860b0c1a45c442691731882356462d83bd10620a448bac39f07460c3c09b51738f4e2d643958efb169945c65678a8b14820fec8b5cc4118b60ef48b58830a2db2cac1bf85df100e27fc68d916ca2df0fe467f516d905e45ae3a587210e562d5c4708b4ca2bb2cac8ae8379161945a61bf8b0ca2cf1cac5a6515d96aa0fb48ae8a1b113a2c348b2c3b522c706cc2165161860e33fa8afcad10032007400d89c0a2bb2d548adc6071a51451e4118b5a88c31c545ac400988c200245f0512b82321a32844c5c517a1409668d8ea29293181c5d7443b98b622b44b2843a8e6b201c341c5df163111860048b47222a25240048bbf168e2c1c53c8bef06020edc1dd846121321cd460b8683124a24b44978cc71a42286c1d0839f1d4620c4148860b112223940c08b29101616e42f98bab009a04bc09681a9212506060c080bd026d1a0e5df8735182e0eec3418a1b113a3ef4594468387760c0418e80cd21322c1c5618a791d4620c4301860b1d3a162c2c78bd10b7217cc2268b291756033c02691230ac6121434190091162244c4db81dd06020e841cf911b010a06148708a1c8e6b2efc3908bfb0e6a24bc50d8a091d46201c301912a8e6b2efc1dd872117f60c0418e80cd0e6a3a8c50a8d71204a201a39ac3bb06020c740669009177e1c845fd9099160e29e4301860b2112162c2c788ad128216e423a88c70742201c5d5911b016e281c0c0817901be3484026812e88c325240048bbf168e2fbc18083b70776446460b8461142a283c50c8cc71d7e2ca439a9151228d1cd63058734a28f0c04494831d1652033c5a389b703ba40245838ac314f2451c4589123074a244c16182770d8e245c2b18eb317a11cd65df880b0b7217cc5d5853d03661a4a230cbbf168e446460b83bb1d463e54418860b0e6a24ac492892d12ea016c69084610eb645664118c0c8daf1c5c6024461977e2c1c5618a7918b622b44b28b29101616e46b585f3175601348ac83e90877452c620848722ae167c36b843b08c145660c3817d025d455e29c84870971452e0c5864118811cd63018b07158629e418089b720120c740ee88b1019a244c74e858b0b1e2f442dc85f3089a2ca45d580cf009a448c2b184850e6a451c1d28683928225cc09a84b90d06167a8a3c18322351cd6161827721c21cd445d895aa2332efc18083bb0e422fec88c8a15125235c418e8807019a40962dc85db204a163288cc72117f62efc7518603223224bc5048807225716e42ed9125175544661dd8bbf0e422fec180831d019a163c23a90c8801325241db800916720fb488c839b95d62974553830107763c5450a8a0f1252331c656831d074221344278d5502a202dc88b818507353c5618083bb1d4620c427e8cc9134a054c0ae83a1063a30ce4948940934b184c44889a28d972ec418083bb0e422f8c3658a15125235c418e8807019a16e43958c330b191b2e5d883bb0e42)) (q (ReplayFast.packedGroup 6 0x2f8221dcb472232305c1dd8bef0a7224ac492892d125e360c4ba805b1a42286c4a78ea31f2a20c43018607177e3d9c5d5918908762ca2832c1fb0dc910ee3018bef0c0e2efc7b38bab0c160eec5a38b07158629e402690651ad6459450983e907d60bac21d50658c062fbc3038bbf1ece2eac8d780cd036635d229ccb4707760c048e18c9103b62fbc7e28bab231214e45a39119182e32440ed83bb06023f145d58569160e2b0c53c8bef20ca35ac59486450c823e2c0d991010c1614f47518e970d254406880911b18820fa48c8506599220eec180831d019a2d1c5f791af1d46286c44e824b20c946c63948c128a7332440ed8fc5175620ac5f7887b0f9e14e48c4c5dd165114e65a39119182e32440ed83bb06020c747e28bab0ad240243668b07158629e45f785391ad62ca47c580cf0366454c30588b12246276c2b184850b3e28744cb86c71a361d9c4185153a28a3a8a29cc0cd07762d1c5838ac314f22fbc8d78ea32362286450d853d0a723afc44e91890d1a419462d81ab05ce310288ccbef06ea3efc88c5117800a002460c9153222e2fba8e1d1c5177d445e5a3886f1826445c38e8bfa914b22944565117968e21bc60982ef075e470c88b8bbf168e0ebc18091c5a3022ca2832d065168d445e5a3886f18260bbc1d791172387360c4a79064a22f2d1c4378c1306da0ebc180831d019a445c2c784750e522eaa8e0c81917c146fe3638886a2a700145f78b47182e454c59451bd91c22eaa8d9c485237146260d8815d0d19454e1d7912d13fe28246c1889d1bde092c50951178c422f82873c47518dd3d0e066858e98df17942c4439b83b631ba043c6210b1500161808009010e00145538a5d15d62ce47a18bed07760fb41b6839b176246244278d55109a445c8a990e7142a283c50d8929198e227484e83a1085a06148cdd19b0369439e52e8aeb06da0eec55388310e96439c5168c9120be2f8a8c4c36d07760c045118a21145224a468d893f113a427475183a1085a183c0bc911a87370db41f6839aa2ab0614886515387760c041b99181124a331c1d0910f830a443a8a8c8e512261b940ed832101a615bc09b8917010a43860e790e0873715a41cd514f92520c728a1ca211a3624fc751883122fa0e843af911382a6269281acbe91672354c3948b9c9e872ce45758aa706020e4c4378be907da0ebc1b68f4312a2253c4a68929127e32b480489b707420e7c4278d979aaa21340ee8185058a31043c99188800b00146cb8b3307da460c5854f9ba2262cda6cbc0051f36021c1f68b371b2e213c6d1863f166a2c2c2f385af06de4594365894f0c0640926cbc5691b2e40d2889c7932285426668d8932800b3e6c1dd8301000a0fb484c91550c0e3a8c5078cc7195a0e844278d55109a0614889509987760c048a783732132454a889ca83158e44361808a0f198e0e7c16283a1142a24a48d9808b115e310448988e522261584871813703ba44328a7c607230222164428ea2a1330dcc84c830122a2294454d914ea3030dcc6e150e9910a0c7284ccadf0c0e03642e99180a0f31e6c59140059f360eec04383010ad243a432483ed237a0db484c8005142a283c4948cc7063a41e41d051bd8ad20dcc00283732377286c44e9164a1d315a41f690e9109d46e62b1859ea36f346c67f51b590462f228d9c02b005a0c82365cc8f1d3a031436551b19d463a5c34551af8c06162a8d6c0a91fd9460e1b79182a2132cf43828b3a9f373e6c86ad0d516893e6e04380091f3644245de83ed06da460c593514d8aba167a8a4c109069d4426180886f10322f6c1f683af06da0bbc2158951129e2534494893f195a0c744db90090742213c4268d5502a207740c2879d0f262a8c573909518813f9e2f68c469f373e6c7f38bdea2030dcc6fa900918b5431e1f69039875e40e27f3cb190012021c7f390b9945222748d2508f89a61b8c267850920a314942ad4fe786e621bc1f68301109e21346aa864915462b9c5ed83af234a46443ce8951115e24a44728df5063a033c09b4f9b8ad20fb440c90e9164e213c3248d55109a2c0c55f830106e60ebc8d2919112a2253c494893f1bea0c748a6839e9ecf17cc89246cb8bce3a742c4919301da111430080751046125629584e4862f1dac3714087810e2d0c18b90fb17d60eec180849507da2eec3038ea3141e331c65683a1073e21347b3884e892b2fac24a8b42810f0c5c0438aa714ba2bac59c837517a61b2c5d8910122120ff41fd90fe8d9715a41ba839b07fa1b2a043c08706ea431a7b3c2c52171021e18b83bb1f7e021c5118a21125235c468d8c91100e20c40ed86d90e963d9c5998fe7225e2cea043c3171ece2a1c51e8acb1f36213c6aa8649010e44b45854087a1320eec4ff8d1b1d4620c430580869ecf0c5c7df8f6707da45227dfc607216e34747514f67862e12561f690990ad20fb47b34317862e288c494849517da2ce45f587210e4e2f8c5f4877920a112567df8317092a423c5ee51ab83020e8224aca231ae212545a28bbd0ba2416a24aca231ae243541ba905b0ba212527dfd08f1f7e2f728d4c90b04ed469e60486bb17ed46961f691a3875e3ef27dfd08f062e288c6b8912d144635c4585905b153a3efc38a905d163d423e18b8a231ae220645a28c1506ea423a874c36d206941fe3948ba6a0c7) (ReplayFast.packedGroup 6 0xc0475180070c1e1844492918115062c5c326900099ef336488790ff1e2a4444003894d23ad001e7518611235e183c4588913077620c43a78301198e32b467b839f23e2001c13b4f15a222443c78a5111860232fc6c1894f23ad443e54683bb15de475c4a8894f1252346c6488831221b076c3334f158cfe3c5487fca1b113a475a85ac0d9025942ce32587291b59402606280ec9993239c55b8a6d15f60fb480485f116462ee41b98cc8a0132bec5368ab7216a0db4664c3bb0602332450a8a0f1252331c6568c91063a40241cf83a1109a35540ee80d3030a0b1445c808b110e244c8594cc987760c0475188310c1e184466488b118b6276c87f8767150224946638cad073e0e844268d55030a0b1462050ff860243f449490ab063a034c89150fd9282288c87e50b5a16a0dcc59150b597720eec180867f21fe285449490b4a1ff2bec5368f149b2b02945638adf1b2a2b6a87dc02b0052048c65f9127147141fe46e899ea0f31ca45cb48e7a3b6239a623c67f1349239e1dd83010cfe2adc5368afb07da213c5118a211a3624fc751883122fa0e841b6815309fa22c44ed88ad12520eec1808a8119220c743b381dd016e221c85589a4887b10ec0049079087a1c9c62390fb20fd09be1378a0f221a33f2137c55d07760c047518831235e1844307875d0e9e22444568c5b11ca31048f88a23144204d448b893f073e0e841378137030200342d1848911cd41fe39383ed15fe2aec53890ff141e33dc83f50ff8e4e0fb457f8abb14e20eec180867f1e2a33dc49292109b2b03648c08d951ae941fe83f8bbaa0b70334900500187760c04888911b200247c267bc3bb0602331c65683a123e235548874c47988e10f439390fa98c742ac3648c62988f10f439383bb241e24bc50d920c887b0eec180867f181e2adc5368afb06ea1c8462385b920b633dc4ff89fd1a36360c49f8cad1d4620c41dc84fd1162276c3b3843d21fb0e7c398884c887b27fc68d8ea3077620c46c18375077224fc39083fd07f643fc21e4c47981e1c845fa863f21fa24bc504905b0e561c545d28bff239a311c5e550fd87760c0487e91dd177143f61ba8301077642d283cc43b001241e42dc90fd0e4e482483f83bb06022eec908d181164941fe2f7907ea1fb0eec6078ab714da2bec1ba872120b633dc4ff89fd1a36360c6568ea31062213c42583b909fa406c45887a113b61d9a83cc43b001241e487e9209241f0c041dd831d019a1c9c59280d9177648045ee520d90621d3c903520b928a286a904c925195a226439392079812445e4118bdca12f1c9c57f5079981e2adc5368afb212e2ee49038925125e32b450d8a09109e212c751905b0c22183c38a85d920f2445a903c3bb060247768c08b22a12f0dd41dd872117ea0c0484b831d019a163423a91d8a12f2494656884b0f1e1cac38a8ba5212e2ffa85ac31d019a48045ed443b8876435284accef12b5370e1b78dc29b2f1574599443b88760c0400490b5212a2afc5818c1107da0ebc1b68d96a12b0c048ee91fd0be217ac40c9095175a2c5c1d7836d23ae36248c051d787da475a84ac3010c9a192c5518ae707da0ebc1b691d712a2253c4a68929127e32b44db831d20120e848f8884d03ba054462087932129481638e8bf8a407111423d52018c2e162a8ffc81916d9476e1b691daa3fb21c440550b587da0ebc1b6884f144628a4494889d216947ee3948b66a3f317d4405443b887643528fbc65f0cb6426a8fac7191675365e6cb91d6a3e703646ba51f187f6345e3ce884c8f071e0c68b51ed806a00dc37446378c6e47b28f7c033006e294c31585908c6f02b405886370d6d47b605680b10d6947ae315858aa3d3010401e85a2a3cf206457351e58d82256221dd1df08761c9c6ae51e38a8647860338984a3bf30448eec81917b5476e1f691d7207a213a8ecc72b1749365e4a8894f129a24a449f8cad201226dc1d08d97073d475e1d7904ea3ab18ac89251d3945a2f528e6c5bf17b647345dc51d181b215ea8e7c5ef239b185c892492b8bd2311a21dcc150e4e3042004c43b16c62cac5aa892b0012473c31f864316a62d448e88d29239a286a8e8c6030c0e2d3c365c5e70d9616ba8e7c3ed16aa2cac4278a29239b227458691cb86f245da8e4d1af238a37b48e3c60b0ebe20ba8e2c60d23870efc41951af877a46463b088308b0304d47258581214946264258a23144e44ae72581351d7e386489590a4a2d33a5c4174009925620ac43c8008a2cf0a6c418511787f60ff4211901b13ca0ef43d491018eb620c2495c43b16c62d54595800916c224ac4378b5d220218fc3218b51222e44663948b4ca22f17b42d7849f222b1c445ac510196aa0fb44278a29113a2cac1778b0d21df0de40d98430925710ec5af8fff087624ac58650c584263fda495c43b16be2d545b0892b169e17444038a09113a281c69089fd195a27fc6718b63159e2a2c5208b2b07da06cc7e9884f1aaa368c21883b30762192417390ef1172002c007830d119e4314083824d025d43c62c48a91888e140423d492b88762d7c59590f108762d7c595916908762d7c5b18b2b22ce24ac3108b5292572d7c5aa8475125631bc5118a911b8d3f4e1f69162925711d46378b5107da368a21dc009000a445c5a39115168e10ec5fd8a81125e286c7e985399046))) (q (q (ReplayFast.packedGroup 6 0x348444e8e0113ea45c419d8431041a0b9412f89ad04824adc09851718026005400b8e0113ea4b245234e01802e005400990a913e2177c5238dd9141222745038ebf13fe360c68d81b30cfe0bfc1ac83c51f160c6c7de8e0107de0fc494081b30bbe28d451780271ba220e4349851722e142a652382ff06b2005c00a801323de297c95289f5259642a44fc52cb878a036430392c4a153291c85483f107de004c00a8017254a27d41e291ef14be0d6478c92bf0b7217cc52b8a4f259628549408dc4a59b190489d52cb81fa0bfc51a8a2f004e24a449a8135239a0c6c19f8485037e220c8a58c41090e3faa854c013002a005c95289f5078a47bc52f81b3148e0bfc1ac90a9085a27e44a892bf126a31ac52b52a58026005c00a92a513f64b2c8f78a5f257e294c8c192c6a597291c00b801500264b261f392c6a57f179c78c52a5a3de297c00b801500264a9452380fd0b8e06cc17f8359146a009c06c855d025623544698ce31b06313c02d8ddd063a0cf48ed90a50b46181430483c123cd47be52382ff06b2005c00a80132596295c07e92bf10e247bc06c85c1259238fc4c8831d096618fc301892d13c234842fa812b034a1ac2259c55d0b82036425952bf948e4b2c52b80fd05fe0d6400b8015002627d41e292bf0b7217c42fa8a53149e03642ae84b3a45e0c74492892d00b6348425952bf8026005400b89f5078a291c9658a5705fe0d6401992cd0c06264495f89f8932303642e089911bb94b361e28a472596295c07e82ff06b200dc019859114a603642e08e3f063a18fc492892d189e348419e812b07e6069453d886b0d614b2e2f58f1914a6036452382ff06b24b2418e8d83101621ac53d83f319fd4b2600b801500260f141d789f5258f206c4ce52c5863a24a4961ca151b893b6e2eb8edaa58317ac8fe52bfa402261a95ec12d12620cfa95dd0e9106132163c98c84a5731e8445a52b781b24a92200c401067a062442752b587964642959c40101f20cf2729c8071ca6168a940d28114bd4ac640d89f4a55f256c4008cef125e15ec36d831ea55b261c01b80330c42163a955c037006249bc6c352a98b7e201a953c5b91e314a964fc9253806e00cc00b80150026494a924d24913e94a8e00b8015002617ac2fa8a57137e293c950c459245d47be00b8015002627e42f891eea53f183c41752958b72005c00a80131e324a54529529d8872136292cd259127128063018a009b0300dc01a87191b014a6e027812ca53312247a25297922a27f294ac5d9137d4a4e3828a62a147005c00a8013103e261a1f5c3eb21454a461fe8f8ca51f0ddc80043198f360c62946c79b0c9621420abc43102ae10aa27ac4f309ea33aa945d289085a05640aa8e18a513057c0ad8e18a50f1e6c323884a9b2b192c6ca528587763e72926c037006a4932941c3ff1f222132940c017002a004c3018607140227e293fcd55043949f61f9833aa4ef346c93b882e8aeb15d418f527b8e4226b293cc7ab1b3d49de67189590da215da93ac80713e149ce38389bca4e30844620526f8aaa134a929d2530b1d49b683e88f103d549ae64c8d86a4d31be437f87b504611afe35e86bf18ad499e0388031006a4996131826705a20bea931c70b1359498638e89aca4bf1c74531525d85de287a92dc95b24b325747a24e3f8aba170406c8e3f1c99495e2e08ec8a4ab16ec0d98e651bb9494e3108986a4a30f143498e971071493e22d845318a949363a5875d0dd2298a925c915141d492600b80150026491e40c8986a48b190c7e7524386fe201a920c765078e20e291fc5e30b1548f63bb877500f148ee03a80730f1948e61d68330a46f123c2488c42a46b0f5c1ec8078a46724ec40051d18aba17048e852318e2e2d1a917c55d0b8203644c8857aa45b1554268522b888a12b2914c5c70c823faa913cc05244b1c2c5a352238f1e1fc2910c0fd1651487e3828c12a43b17046ee4c6598ca24ca90dc705180914561da851485830b040e382749dc70fcc17f8ee3189148661e481ad0865485e19e91db07e222d28f1c831105e0f241e384f523c548563fe831a93e72bb400d801913e5484e35f8303122d314e0f08c52a4230f2c3b28830a41f1afc1818958a41b0e0c1a651e78082316c8f35209832e04428f3c51d23bb062c62051db867a0b1c19f44858ac612142d151d7844e0e1413151cd819e0c1418e4d398b1616340b98d38a2ab006c00e8044a2a311e437551438f561bea893c033006e164288dc5e1100d4446411910f9bae180287fc5b30a62240287dc5e10b962f3252dc4770dc518be30d8ae914b618ba859d1e716053c565de8819175d3b2e315861717bd10ee004843b000e2d041f68ecb1e2a28f456583bb0602288c51089291a3624fc7518831235e0e7c1d0860f0c221d2c3ae88911162454459d50018bb203646ec8c7906393e6e2df90a4851b070414682769d9728f4565867f1d963c567cd884c9d970eec18091429b2b1e6c67bc4871d9533260e281ec91cf16fc2ae85a1087b394c403426fa0be0c6a003c43b0602002433f843d11ce33241f68cf70b7217c42f585f5000e28e41b990fa800f0c041dd85b91b2a001c1b98a83162a2c5c58990b30c9a09ba67eccfd141d001e18083bb0b72365483c90b3000e28545078929198e32b48c083a1109a2a0c8aa40078776) (ReplayFast.packedGroup 6 0x297c00a8013002e19dc4e083c51e56298c22c880f25461ffc4df886581b215ec4c98e4b125e285419186d918910c6651d831914f6005400980170cee27040198a0114a64b6406c81b310ca0d3c079812b11aa338c9708a4b8c0e428a432c03307ca10248c18a4a8633203451d8a4f14ae190c5008a530aba005c00a801324a627d443780250cee270496c80d90366495430483190d222194095907f21d5219600b8013002a15044f085370c8619dc4e0803325b200dc01880f301f60d3c1f290c312a204d4432859ea18706cc51780271f7a10c41e082e923590c665008a53149e295c32180150026005c33b89c11e56298c92a86090366036492989f510de009401992d9146a28bc01389b5136226ec72588d7195a227409580f301f60d3c1f28fbd08620c641e082e92185293e0098015002e494c4fa886f002e004c00a80251e56298c40885ed0e36293a929c0150026005c33b89c11402294c96c86071b8a285472589bf21474b2c3ff8dda9403005c00a80130cee270450092bf14ae26fc8518a7b101a350452f81b30c86494c43789f525021a34956ce971b89494e00b801500262804851880d0cfe4ab443d48d981e62362500c0170026005492989f5002e005400989f125b2201c4ff8d1b002a004c00b8677138228046e252f387ee317296cc0150026005c1ab867713820dbc4df52d78c0e33aa949c723149d49ae0198031006a475a926c0251e564a4a924c55d0b4547b636186c5110d36060be817f109d291e16982fa946f06e435a454785ba08ca1eac42b058f20c415dcd1b129d097e1c0832e80df0b1c03741c9839206fc18d406f857610aa019ca370066005c00a8013006a097c521926b07aa16e403789f11b0229bc5238a6306620eb48f6874b0a8e3e744fa51279cd6168a523c017002a004c03789f125f2291c1ea85b924d6201c4fe8a09189e2274924842b085a0b9489389e125ae295c96c924d041a4bea96cc017002a004c037927ba4f627c296bc3d5002e005400985e9137e06cc52f52ab861615844ac524d806200d4130524984be290c01980352471458e34985170a89449e0098015002e01bc38f89f09f8702d462a4d81802e00540098d8100df005c009801500de29ec9248a4707e6005c009801504be290c0198035137e0cc41d683d524d63f0c4fd85eb224e297a7e1d163002e004c00a825f148600cc01a832f070e26b41ea86431f85458e52383f3002e004c00a825f148600cc01a89bf06620eb41ea85b924d6226c5118a29026a227421681b314be17ac2f88a5714a603f4852512783664bcc2164fc394be17d46c34de9834a37a2539c935026a3f0a037c25f148600cc01a833100e201bc40a882107c10f560098015002e097c5218a4722c60c1c4ce83d513ea49ac019803525ae29ec1f98a7314be0cc494083ad1066286c44e842d036628ea539c013002a005c12f8a43148e458c183899d07aa27d40198035065e0cc41d69127004a29cc926883094e7291c96b8a7b07e649ac12f8a43142a286c6b8889d25b210ac53982ef070e28fa893c25f148600cc01a8331075a291c0098015002e458c183899d07aa27d48938833142a35c496c8c9b14e5449e12f8a43006600d419883ad065e004c00a8017224e29cc1c392ab1359449e0098015002e097c5218a4722c60c1c4ce83d513ea180c8938a530c1e184496b8a7b07e649ac51a8a2f004e4b644ff89fd1412346c656889d106221346aa884f085a10ac15f817f052e317296bc013002a005c5239163060e4b5a1eac033006a0f5419852fb937e47be07e83409b0336044f85163802e005400991ef22c54be60098017002a47be8f78a46a2c749ac8b152f78b823932935c25f14860d5c33b516384be290c0198017002a004c01a9163126a24ec4a88a0925b229cc1978331070e0eb44d689bf085a10ac17781b314de4aac52f5163802e0054009916312a235c493589f125b328ec00b8015002639b496c526b948e0cec106833d04be290c0198017002a004c01a832f070e26b44df821301fa299c93589faa5eb21bc40552f3929e346c9408832a2c7097c5218033002e0054009803525ea29cc979833114be0eb48b189bea5eb200c523833b041a097c5218033006200d41978331075a10ac1728261071d4bce12f8a430066005c00a8013006a0cbc1988387075a26b421582ef193629ba12fc25f14754bc6413899ca5df288c46d52ed995a236a825c3c120953826704821aa5d70f0418d92e9852610aa973c2250e014b9695689f4a5c7181c75152e1902a27d296fc6071b89491e92389f4a5bb1c2c4de52db91ea07b296ccf1913f14b5e410899ca5ab253c68d8dc4a5a7175440341cb839623f410d52d185c2105a967c6030d614b264948935113a0c6c19d823b256f0f14215512185fe0d641f881010679078e0f19120a1230f0c8484d6f900e35bc21652a58c96121c2cf4df186b20f9c6f8527f85ca0982937c793109947be1f383f3133a208453d5171806e00c493746159122268c30a50a988a6221a700d27f109d097e00b80150026261c0098015002e291c1ac82ff215227c412f8a53071620644fa438b878a400212fc25f14be005c00a8013006e00cc4c386170b1d097e00b8015002642a44f88a4706220e2c17f8359006200d42ef81b31bb227f45038a09189e)) (q (ReplayFast.packedGroup 6 0x4c0c97d92a8a6071574047808d012227fc4fe8ce31a36016c2d090eb260225845768603131a186c2bb8b0525fb1134686882e8dfb0e7456e80b1015e1bf43018ae90c2e18843928aed160a2bf432192fd13fe1fd468d878f1d5e20ba37ec39d15ba4be457a9301260616842d287ff09064bf44fe87f5189e1e3c3958acd1b4e1bf456a820d25f60cfa97ed2f925fa2bd2981c39d15ba4be457a813512ba288c503872b159a212c3c78da718622b521ced2f9073a26349808af115ea02c405584d109064bec40389fd195a016c2d280f3109e0f945648feb15aa0d54113872115994c0605880ad0c7e190c3578aec873b4be457a80b101560e7426884d315c2120c22692ff12ba281c97e52ff8aba4be457a80b1015a167c31f864315da1abc301857719c627fc97ec80725f73b0456452f98b261bb405880ab01221c4c56e92e589a248ac26952e1876a2d9296ec3851019166e3ff859aa5b328a444e842aa57f0d442a3834ea54f0084077518f87ce0c1c50f918f073d4a4e197832b02de4a4a951c32b25370f441e98078a52b0cbc19586e50dce05bc2869293856601e228fc6431096167c28f84929a2f0af468b43bf905e20cc3af83bf1bd94a061c38050a4f717dc93ac051099949ce2f38588a4d7143c0b98078a4cf0b443f9525f8aaa17bc356524d844a1bea4eccad50036006400e89f6928b3bec64b819f02211d5e35d875704da1cfc1d1894513b148f691e8833248f1a143408d6ea47b285450d8d71113a201c343842ca46b21346aa8d81057e3102791cb931e462dea8fbca39158e22c28eec6fb0df212641168048a3734aac1848886a2e3019c4ee8766a2ab1b4c90a49bf9592006c00e8019137d431617f909b86b20cea29fc53f0c0a0c6283dc1b10c121a327efcb4d0e1e2d727ccc79116b53cd6795833b067a084c07e8b1e9e572f1c8628b829e330bb462e4ec9886e46e2009c013246937a600991f69b0f004c8aa478380261e0a69cc0132479322e0098d389183004c4604c538026426a542c01320f5025600980948127004c04940458026011204bc013012d011e009804694df004c7ef404980260122533c013150918d600986348f13004c3c44a6380263e6252fc0131e69237e00988de8c4b004c3124a578026322a03cc01300f1293e53e80a11466290e06c81b3002e498c09890e51146013a51fc72515f928ee286847a946b14042714a2f9b8e2542500c165029127c6151827e935b004c4d645178a2e47724d6c78f0f322a144de4885865a0cc41c382089073157476443198c861a2a0f2c3c51071077e22d845318a501c62aa84cc806f168c28e85a0806716846f4812a804f07940ef8c54802f0784181831e802b03f40954013802e0054009803313e24a5401340338066009c2dc8017002a004c18c8a5f006e28fc93589bd00e227848b8924c8633174c51d40718bae28ea01bcf2b14c600cc0138017002a004c4df85d70b8227844fd8a2f25b900ce0138017002a004c95389f8806322146484027947600cc18c8f2b14c6005c00a8013004e290c1c1838124f5009e0098017002a009c4fc803125c900d63f086b280630c445008a67063200c401a8a15189100d65008a6725b2005c00a80131ae249d400b8015002649ac4d68d870be63c62018cf2b14c600cc00b801500261d2c3ae875514de27ac3d58da70f5600cc038801707224afc6a686fb045e0be43f98f3f09823c62013c0d91e56298c188831925b200dc0188017002a004c01383c124c6360c4a789ff006a26b41c882eb14261c8c52f89e10bea134c2aa8a350049009e06c8f2b14c64b6400b80150026009c0f38a4f132624bc5168323133a0f149584a4f9402299c06c802706320c4411c839114ae293c2bd4a579e56298c00b8015002615744fd8a2f2525293e7958a63004e0c641888239072228045338017002a004c22c89e1145e295c6ee8a4f0bea4a049235091849a10ca527cf2b14c64b640138319062208e41c880170026005422c89e1006e00c42698a3514de155452f8a4b25ea27d251acf2b24bd28be01b8031093e17b426748a190e247e2013ca0114ce0c6496c8033002e00540098a3f070a27c401a89ff140e34840134035802e0054009803306320e144f892d9100d009e51f80d91e56298c51a80370062005c00a80270026338c6c188a1063e42440f0803508b611642298c5b13c228bc45189fb009e127c09884cf036617a452f403599c600cc1138f2b14c600dc0188017002a004c01a857b0aba1c7c4fd871913c2127c13084cd14de1fa438048a181b23cac5318a35004e1ffc2bd845b08b2114c52788a11bda013c0d68130945f28d451780271bda316c62b88a301ee4a6a931c3c103d20c8a929c10f0cd216c2500cf2b14c6005c00a801300660c6492983851401100e07983548007000c2015261825e090421852539e56298c00b80150026498a861c10f06a9428e1e680d5064529ee325891094a71e7c4264a4f945e009c182830318ad24f6079893c94031c1c4f84319802a004c00b8f2b14c60c644f88033006200d43908a3f04c6089c9394677836604aa18cc017002a004c18c8a5f0cee27d44e0c871101919de18c8a5f002a004c00b8f2b14c619dc43a802524ce498233bc31914be005c00a80130cee27842fa88128cef4b645008a530632) (q (ReplayFast.packedGroup 6 0xba478c4ca3816202b45728e550cba1aba451c0b1015e328a09cc999027202c405780ad11462bf46f986b30c7e32d46f28593108e024404680b1015a04e46f986b30cfa228c57e8e29160a288468d8eed1d533aa44184e89944635c47364df3827207344518afd1c522c146f98ef9160137ce3018eee914738a45828de50272157456485c1016202b40508a3311462c0474089ff13fa338c68d8cad00b64c041be932b1d1218fc35986031be620bc4198af50ebe0f2462d8ec09d13212c2cf878f0f32120c37c8af49be71bb430193211319228e7148b051bca04e431b80b1015a07342fa86b3159217042ae8add0c7e3b3457a8091011a023c451915f135e2b544e18f06914718fc42385931592023c04688a315b210541f6884f144604d47268df30b41262e0798d2c9147024404688270cf904e66f2855d159217047148b05011e023404881390c22183c4b088a3160221ac43a8b0915fa262c56a89af15a23a24754c3b51dcd3a261f9836301fa29f40508a331d12346c418874b0eba1d845788c5b1a762b34177842b12a2253449a81351a3e0d0498092709d130fcc1b180fd11aa24cc4a7899714420d042158e4d0b4600dc426806f05da1e6477f49af86c603641e282ff18ca4c5a4c5c8a316020234047809112c2262c57a89c3135e21ac58488750122023c046915f08763b9a4d7c8a3160221d457e898b15ea270c5668383102217d43948adc9317228c580887515fa3a241c288110bea262a4d4c0af01560d5c1bc836f159a2b444e18af50e0a3aa2451cac906fa38a458281390c1e18446f2855d1592170433f8a7d014228cc40389ff13fa281c5048cad189e016c690889d11462b5407e8e4d0b4600dc4d483c700ce37b445689af242e1ff48dc848f1dfe02141f7865106820b244264eff814229f45198ded242e0c2445888ff18b6479c6208341034e498410d4efd8f3a3e924d4c80713fa016c07e80371c9a38a4582867f1f3a201c504889d13fa32b40508a3313520a5c0338c5b135e3bf432881a707e235ba77eca7d01420fcc91a842c935329f4050842b07de0fcc1f88423135e1942451cde51592170440389fd011a023c04889610aba228c68f8efc914737947148b05159217044038a09113a281c69089fd00b6200c046808f012204e44b0860f0c22180c2ae85930ad202c405680a114664ca4436865715fa1abc2fd84af2656316c45189a901f6069c2d0812f03163bfc027532b878e1d847ce49a9908e19fc4d486510b3e120c3938acd0e1a30d457a53299bca2b242e0880713fa016c656808d011e02444b0855d14fa028458493012652393c620884d0f463ba2994c8031bca2b242e08e29160a201c43b89ff1b0604e430786110142023c0468a330122316c1e38f9d26521d943ad829b15e22be448c8af50e2a2b3469d915f26070364191530181f619342d051058a42441268fc05b195a347a727ca7d01420fd41fb8c4098d3207c4b0418d83fa0cc209ccde50aba2b242e08e29160a02845198c6915fa21d44368b0116120df47368dcb13fe27f450480d101ae338c68d8cad0aee20cc4178d29089a13ec14e874b1122316c4728139031a3b0457a8ed71c9d3b0653e80a114f631046eec3f50f4e21320c6c0fb0c9a36041fb818c98d32b249818c69161221ac7368b0098d34c0c6ee8add1bca157456485c1016202ac7408b01039a17d498084d309a211342418c689d03201c7608e809bbb0234047809112c237942ae8ac90b8238a45828ef515e24cac4178a151c9615dc6ee844d15a24cb637382031e0d4c0e6f2855d159217047148b0513fe338c68d8577105e11343a5875d1c9d379605880ad011e02340488ae51caa379458085eb26054c965118a211c96346c990d2fd0aed4c762268d0c9bcb4c745788e5515ca02c4056808f011a02444b086531bca1aba98ece5515ca02c4056808f011a02449928add15924cb4990808d011e02444b0881f161217644038a071a4227f4656867f14fa0284413882315b22be41f68ecf0f461e84427931d04394cb6714808f011a01ac034809112c2209c1f0532b8e9e3ba2994c74b1c523e74582532795b2209c4b053258bd24c0a991c3b510614c86564835706ee0dfc5688cab15994c7e1e3842aa63b06240bf812b025e033406c804d15a22b341018330a6371e4c76753199032258298bc3f318d54c561778432a6274b6442748a9995a22a2988c08f011a02444b0530f91d206d2985c0b1015a4c2c357530d9b4e2b32985c653073a2b92981d3030d5d37962f48de4a0030cbc0628a5e9a170ddc80080d91a154c260d4868ca60f0a5c2155305816202ac23a84cc9f2f360c68d83cd1f2e0c8a981c65312c147868f08544a5ff1c9458052fb8e9e3a1a97cc70f15e9380e05880af00d601b47458e02a0470aec2164ef18e122bd2737ce6f10992ba64ac893318d51bf64cb8e4c873b0e742e68ac88b3b32b468c439d873a2b74778839d25f22bd497d880713fa32b402d859d2602212c3c786fd223a164c0488a3f89521be237ecae10aba408a2cece29160a0e7456e92f915ea4bec40389fd195a27fc68d80b1015e180c417874b0b3a212c3c787f3147d16767148b0525f22bd437e92fb100e27f44ff8d1b0c0620bc3a58ae900b6190c2ce8aed0c2e2b8463892fe8dfb1bf457092f915ea) (ReplayFast.packedGroup 6 0x24471989c3159a1c8c38e8add15fa399c8af824915c217cc42592f514422c1468d8dd31891092608e8e2515ca38cc4e18acd0e462b7438e8afd0122023c0468e6722be2b240568aed0c86495406c8607160a3a2c97a87ab0491399e0568aed0c860e0c408880d1aa616e44378ac91cce2b82719c11d015a2bb47128ae50c861b340358af50e161c143848acd15fa2b741c28e331db218dc570820b0b7627444378ac91ccf2c140d986071d8633b2712c6cd00d6399c7428b011c4a2bd43858acd070a38cc31b820a9c4b3a1458089c31cfe38945664e858e421c1c38f8acd15ea30dc56e4e67815e02ac7338b010e421c1c5668af5070236f2733c383102217b456e87090e462bd44e18acc9c570dbc5254dd38eba3b5c57e4dcd8b7643aa614c1d3041104860568008823b0474566870b15ea38ac0908c2915aa047456683f3015a2bb4391871d15ba2bf473f92f515ca16e42f9864315922b8442880fd1947288c09a90a48edb1e6457e886f0ed930a63c78c2902423a2c57e811d1e0930a608e8e2b1599048608e8acd016202bc5828c2919461d743aa8afd02422be2651cc29160a04745668ad507e6023c046809112c21c7457e8ca3109a288468d8ea8994702c40578dcc824304843f94c298d9a01ac036839b0f1929f617388b4873702340478091149d04863d5870b15e9047636680b1015e023c046806b012201b408e8afd02421e3c1cd8b010fee1fcc437878d149f208c4b04637815e02ac13381d304c90e6e08e8afd02421e3c4018847015a02c405787f70fe620ec43c412195aa02b457680b10156048458083650736288c6b888070e0e1c7c2dc85c515ea2b74268849f15c90e6e6578ad482432b541f9884d023a2bf456a83f3015e02ac0478a231442289c49a81351a363afc614839b15a20e1c133826503ea08dc0908a4f15c90e6e49a8929039a02bc055835905fe431431b8a7d041a2b84572826107363a72614c93507e602b4576808f011a024431f864315ca2584614915f06b20bfc31b833d20922b82614c0ad15da2744670886f0bce209c5828ae122b62b6253ec35905fe31ac5644a4f99c22b242dc83631ef231aa090cad50d9a02b45768e7f15ba048457085cf0c6e2b444e8886f160a2b243038e568c6f24d449480af01560d6417f90c5041a09840ed8e77159104767338ac90c6e1b3408e8ae115aa0fcc0568aed14fa028451985d303660d8c61486470c92293c4a889b5085a10c414a82e91882415434985411fda2b741e18ca2949f2b541b1871b1252235c72580ad15da174c11c8add149e328e2f68ca298530d8c0568aed0366174c1f9889b144e28a475f889d113f1a443ed843080bb0fcc4cf8135113a26d4511805c8c6f1b3408e8ae115aa02b45768ae50c8615742dd8ac91c9a04e609a92ee823b1f3c56a80ad15da047456e854102422b942e18ac90c860fcc0d9897113621a42090c1cd00da49cc2f38e9d08f6111475885b2823b073456a83f3108e02b457680b10156023c04680910be633848af880b09a20d6417f887b09062b2408e8ae51d3a3ac464788190cf1047632185c718d639ac7f540ad816202b47148b0502722b8444f8637023a2b742f786af0c7e0484580886b10ea3c245848afd15e230a456a889b14421c7468d8acd1896328e6708ad0985304e4570811d15ba18dc0908b011e122bc443a8afd1e323c12090c13915c2047456e85ef113e02b405886af024202440468b09261619f4614849f1dc130a609c8ae1023a2b742f78e84824302b444f80b102722b8408e8add0bde374c357411d9c522c1477b8ad9076a04745808e9118522c2465185c902423e72614c11d16023a447148b051dee2b641da81390cfe028451983ed18523bfc5724c2982722b8477b8ad9023a2c04748889f016202b42f186af0c7e2b247ec85e1199d26a60ac842c824338a4582863710da2bf43a7881d15f104767148b051dee2b641da8637113e04e457080b1015a17c443588750d5e2c2457e863f07da3c1c57292731d3a11344d48ad51f9a0c1c5118a29126a25cc44e8c291fde2b2419e842d01e6048408e85b309061f6c25c4c2995aa023c046806b012201b4614835922bd26a677b8ad90c6e21ac58483ed015a227c058813915c217c4357863f10ea2bf47148b05076a3c645648acd13520bbc9894f079dee2b6431b886b16120fb4056889f016204e457085f10d5e18fc43a8afd1c522c141da884f145222747838f19159a0bbc21589a915913c6609c8ae10be2351a783cef715b218dc4358b0907da02b444f80b102722b842f886af0c7e38a4582884f144624d44948091011a164c33e9201019a0ed40478ad5060e3c1c817915e9e0f2b54035806d18524c5c5644eff8b9235bc7ce8807159206b44ff8a091a362274694842b09fa0a5c4d24c27a5fe2bf24d4c9a9184d3ba61e282ff0639328e09c8ae115ca178c6514e81803e0522661c74b1eb918de7408afd016202b444f86b32622195c584813915c218dc2f88b01159218fc2dc80af06fa201c66189fc9d0302c4056889f0d664c4432b8b0902722b8431b85f116022b2431f85b91d0227f465688991dd1227e09c889f15c13be64278eef830e1682776c3ad06ae3e72773c3e510993b4676889969d830f246f9c6111065115630784550aed37961b28340996b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0e048802303a612a437f4c27823a2bc43718e51184d3c060e986fe9dff047457886e31ca23c0a6f5c11d15e21d2c3b98dea9def1694770ccb31b453ac600f80ec9ca30474578874b0ef237ae0348b049b8f17446e34de7a64a33b231bca15225628621d4cacd06fe2b22034c63715c202b45768deb1d6228546b88069216e2c02034ceb1142a04d446b8e4b1bd602b45768de70c6e2b84303882b00d601a477b8ad507063944572855d0b7615e4066832d07c202b457683a9104234b47708b089ca32b541c18e0f159a02b4576806b00d239ec5648add0ba606cc0268131025e394407983e1075234b277bc0ad15da37ac7588a1b113a023c04680911de22c244b0882715b20ed47e98ac89de302b4576882115b20f9c8b28ac89bd7379c1ab811d15e202bc0558eed16020dec6f54eed9c1e2b341bc8ac89bcf023c046809122be379c1b78ac89dc303cc6e64eb18c6e2b84056824915d9379e6f38091011e02348af863715c202b4576860707760c0441b8a1512520c7406c8ac8987f17443038c3e9bd73a3c5664c3f987e201a60dc3bb2575272606c835d0639228e1da925c8c6f02b4576811d15e2306c5808f0915ba228c56485dd0122023c0468e0f22be07346f58af51de23a7457284890b1e11bc4e48b090c863ac431b897b1dda03cc2d28ee1132d3bc6048808f011a31a458488a318362c047078069159203b40628eed1d630244047808d1c1e457c1c28ad51d620f141f98c8d11353bb600f80ad15da2c24048808f011a228c60d8b011c1e457c6f580af0156204413285e7046e2b941a783e51b462884770cd1b1c06379a707c11d15e202bc0558df8983702b4576808f011a02447078c1a9223191c4884e0f823a2bc46f58af51c1e02b45768ac90bbe047457888a304063b842c2832f1dda0cc2770c11d15e230bc4514deb939237aa755d3231e6137ae58488a3023a2bc405780ab1dee2b646f58b0113862b547588fcd1442346c7018ad11bf3080c6fc4e03877620c26f5ce0315ba228c08e8af1015a2bb405780ab011e023404885db1d560d5c13382650406089c6f5915e9d570ed47ce4ea9823a2bc404881cd1d52163c237897b095230e2754c11d15e201a47548585185e03b2754c06919c203b2750ce9d018a323a701c8a3023a2bc40568aed011e02340488f0908ea2c046178c1b9592457c89689ff1a363122451c11d15e2023c046809100da2b347558af511462c04395872715ba2bf47508475260a127c48c85b909322b24272924313fe346c41786030b1e2584056808d00d60244036881f104e19ec60d860091472b347558af5023a2bc47848add0e522bf44518b091c062b547548ed7815a2bb408e8af11e122b34047808d012216e42f38ac915ca0de40d986431dc208b477884a90df21e3c4258a29113a3b5a778cacd023a2bc47848add1592013457281cd015a2bb4046802108de044c82c858f1a5a03341f281311e02368a770c5e7023a2bc4784808d01221bfc2548021004611bc0898ca120b1380e5668eab15ea04745788f0915ba1ca457e88a316120cd47588ef1041a1bec37f878f0906212c51181351dc216e42f38e0315913bc65668eab15ea04745788f0915ba1ca457e88a316120cd4758808f01223bc43c786f90df608c401184a90bce3b82758c1cd015a2bb431f864315ca3a747588c8e9de32b347558af5023a2bc47848add0e522bf44518b091096288c49a81351dc216e42f38ac915ca0d9c2cd8fea9dc32b3408e8af11e122b743948afd1d533aa44084ed987e64312755c11d15e21c5438b8b011e122b722cdc59b1c990e6610683989d533a0c58480ad15da0d5c566811d15e23c2456e8ac9009a023c046809103663aa4568838315aa3aac46b89511daf45dc9934eab815a2bb408e8af11e122b742ee81cd026204bc06680fd1d3a2b92754cac9015a2bb40d98357023a2bc47848add0bba2b3402681cd1892285446b913d02613a960ea82089d230f9c71c4e8b892248a2742c42d08660af41784e67902a2c22730c2ff067d047608e89989c8f0bfc50a8935067d228e43488a29c670334712c3ad0659380e7f58ae49bcf3bdc56c4895815a3aaa3b6c2ff1f5d0e7601080ec82433a94426411d823a04847128ae48493181c417412182422b74124812115ba0e7408e89c31de109263918acc8243164c1ce82490f1e0474423876d1db2270c2f986cd015a354c405838302422b64412881b1c0621ea3b6c0ad15da2b240d98643023a09241ce8895108e023c046809115c21db46f3838322be002492a8ad90c0e206c582476d8f1e02b457680b1015e270c57a87990eda2bf458287f30c0e1d2c8b4868c9bcf2b840568aed159206cc2c9811d04920e7444a878f0d9a391c7198af91c06379a723c08d1cc200840118113257d38ce2ae80ad15da190c37c84830b3e04d44da868d0c0e205c5824a4f8c8615743038ed10b3d22560568aed112a02b4576808f011a02445728ac90bba2b7473f8af50f3e293c57c439d96020e747234dd3852e0a74219498d89fa13dc349439d960209243c7839d023917e614a82f088af191c89d439d8e424c32124c11d015a1b347128ae504922c0439087070e3e1c641ce8acd15ea263456e8afd1b4e089c2fc87ab0dfe115c25e858e849304747128ae5015a2bb4321808f011a) (ReplayFast.packedGroup 6 0x3a562dd8a4e9d274c8c747c9051fb139fe5a583071691386e1ac8e1a9ccf1574732d24b105d39565c78b890e0a2e2a728cb8903ce2cba727c0730c7939265c7875d171138fe06c8c1a9c6f03240a44e2996922c345a58e0f86c60f9c8b24df78e121c145d24deb96ba2d643878b4c9b0f017400c8d869b432ed46c9cb5917ca38ac58f4d0d96ba3e645ac4d0b92922f4a673c5d3036639946ed4ce584460d3233bc0d906de19da019c2ff0aba03f406c85c106ba31ac499893919c634844ae85790c0600ca632cc6518d531be02e801b003a00644fa4c53899e1344282847e984f2e8438d8bfe96130b4c1324b05833a31fa580c70b16692bf616f808e95f3043c2d84af5959a2c5a047c05d011d2bc638e8b3c800f08e4003443b908e10ea002c31100092b661b193168f8f0bfc56c47c58f8a02743e34aed8ffa46e2572c5d91a15001e4238006804f00b401341df805a077a570c041246d16062e0858088770c4421d4005908e00121c5c37d07152b761ac8ee295b30d7471f4ad59b3e437a568ca6520dd2b361b792ca9593170c9664a4b86da412a519c77b14b527c62e692429387170c8ab49bd8f6a493228bc0a90a2d26662f191ea91b30a44870489585ae436225ac1d513e10ea60649208839b017400d8019003a26f208ecd5b015f017400c801d0036299a056c19f06a9024602e8d92811f006c629406b977a30646e68bce80d323744c9405d9c6e01a43a5806b15c2047457886e503b60174564408d8ba237246e2405d8122023c046805d22be0f140568aed06de03641918ce7149501ae0358add023a238457840ab88ea163a02ec1cd160201741d4805d06ae047457880af01563a3a0e6ce0f159a017444a81cd06c22b52058c3f91fed0286066832c80bb22540508a231ae23aec02e8af5112a073456a8e0f159a028451189351c9604745788711096a2bf42268e510dc5017644a81cd0142288c725806b15ba39fc57280b1160a017456444b5823a2bc40358add1e122b840568aed0e22084c57e8e5119ca12d458288690c0e2c242bb87ff24f9028671b80a11602225408e8af100d62b7403488070e9627fc371847511b22b824bdc6071e6d02c6034874b00d62b7408e8af10dc625ec23a8ae08143266456a8895023a2bc40358add1e122b840588ae50aba2b2402e8b05014239244bd405d823a2bc40358add1e122b8456a8895015a2bb46728afd1cce03f40d9864300ba3732058c08f011a024498c811d15e201ac56e80b10bda266456a880b1e122b8405680af160a01a43a588d9129e3bc4584887b07e63b9244ac06b15ba047457880ad15da22545808f0915c2174c5644999933216e444a8d4f1601266608e8af100d62b744cc84751466270c5824a33823a2bc40358add08ea1b8c08e8af100d62b7423a8df718de2b940568aed1ca237ac57e8af91b3a399a4e1cd0d00d126667148b0515c202b457681cd160223644ff90b691b302b457686071de5100e20185a2839b0474578806b15ba02b45768f091c1e0e0c570880d159a39ec5728ac9036607344da89bb1c9604d444e897b160a33944318afd16120bbc6e688d921dd25ee08e8af1015a2bb403486070e9631c479b439b803e07f452f41cd815a2bb4047808d0122028434686071ca902860568aed0c862662036c3c5123101ae1cd8e51023a2bc46138b010dca076c7148b0500d202b457680a1144624a4036882d0c0e2b840e68ad512322b44707806b1d2924661ac8e92839b38a458280ad15da01b43038ae1011a023c0488961184e2c041cd8e51096a21a405780b10fe6208c41387cd15b201ac4e1800880db02845108d1b184e2c047148b0500da37147768ad08143309c580839b1ca212d44348b09015e02c43f9878f011e02340488ecf264d01b66138b01015a2bb47148b051a3637145688e0f159a1c5c57a806b15c2173c036406b984e2c0408e8af10736394437281fd1c1e38a458284b510d22c240e6806b095e023c048846f12f603a474e858b09523b5c11886fe80db38a45828069023a2bc41cd891915f21d6c3ac8c271602394425a8869161202b45768d1b1b8a02bc05887f30f1e02845198833075a0f2462d8ac9036601b446988d7195a26d442684571c9d01b60508a331c522c14034811d15e20e6c48c8af90eb61d6444888c9184e2c045688e0f159a394437281fd00d612bc047806d009a04c409780cd016a0cb407083830ad208c47d68478984f38a41cd8e51015a02c40578803184e21e43fc4c278736394405880af0e2636843f9439b811e02340488afd07362be46138e55a6322c12613c74f00d112d605880af0ff110a63ac8c5c80d7047457886e31ca22bf497f811d15e21b8c7288afd25f210a45728e5524e62b84035806d023a2bc43718e511bd61e2c57e86e703b6023c0468091096a457c61389c315aa20545848af90f260bfc047808d01222b2406c835d063e24946568c4d264d309e035806d023a2bc43718e511bd61e2c373808f012241640e986fb102a1f2225ac11d15e21b8c728932d15f910a608e8af10dc6394457e932d095e164c77f8af5023a2bc43738c271e0601ac03686e31ca237ac3c581db011e0234048915f20b2270c56a82ff0852120c25480211d522b842ae8ac901b20d747a284b5063d10a604780910dfe1be412984290f91)) (q (ReplayFast.packedGroup 6 0x489e9138bfaa7f7169c25451118342066488853f98e9e380a9fbd03d23954fd655c8bf918161d3460853f3909e21349e7879927a54fc60d081990c014fbe206840b00354fb60b18148984b30945d38bcd0b862faa210c30108414fae5f28b8b16b2468c58f53e9971e2d745f4918316454f9e5dc855d17954f965db86c11769461660a918516894c4e9898b38a7c72e0c2ae8b80a77f4efc5d9513fa27e30229f0cbf30f3e2fc29e6cba9279a30429efcbf127bb1c3c5cf53db870e0caa9eccbf918064f5e3858b44a7ab30645e7864317d94f069e08bc4a7a72f943218bc6a7a3486c5fd53cf98262f2c3218be8a79b1c3c60153cb9756304c3878c04a79338545f986c117e14f1e5e88bef12f62efa9e2cbcd0c862faa9e1cb4117ea1c84607508997de422460b53bb98224eec60a53c18c862f8a9dfc60717c54ef69de93bf162a171c5d853bf8b76170458d53bd97862eb42e98b16a7771c645fc53b996ba1c645ab53b7898e4ed62828478a767188c74e53b18cbe196c9bdc01b26f54ebe282850b0d6d166e4cb89330b354eb66758bc088cb119426684ff08953aee0fa8ebaa75717bc8d453a9861e24529d3c0d916914e9608585b6a7471eec6cf53a183ee32229cfc44d185d21f6430881510f94e7624f8700a73719c4337808ea71b08bc1aa938d0b5a3f829ccc3bb1c064e5e90583a0a0df1794837539583660f146258e84a727088c1aa53918816103400e4ff38b1a2aa407644a1803a12847f953318f824cc29c7c4a500914e369c4835522ae4d4c9bf8044a71717642ea8b12a71310348615387878a10b29c2c4a71e7a101420380aea7072bf437f53818eba20ba9bfc4a50e054df608685b0a6f7006400e89eea1e706b48795379821a16da9bbc7bf0f7a361a9bac7b30f6a361a9b9c7f70fde0ab417c537191ea22b29b7c671021e1bdc2db536d8f121fca9b5c3811ea54da625284a7003201224fdc01d0032006c4fd5367845e23042db5365816a041a7b1c727167908a66c3810d04523d8c022536384ca098c15482faa6c30e04672535f80f211dc2c4535d80ea05a42ac86aea6b7297c077807304114d6637d822f02394d5e29284a8a6ab0be479f4d1d9a3a34a29a9c7c10f86361a374c20525261ba27f9cff30b6d4ae65a38b63185e2fea761c7af05ea1fca72ec55d1439107e3d192b8883317143218607083e20cc20c92a913fa281c6568ebf084b39746d144198c8610642128ec31b45107e3038643142a283c50c8d71195a3afc9548da3083e1a327f6c5d91bb13f0e1e2806f08560c6c975823b04363fb40f646f387e61bcc3618fc29a6b0f144a88a1514464adc2168c491b8a0a5c91a81591a694b3e1e28951142a10b46e281a5259d31de49a89170d8631da9a8c42b1b120c6a9a7c38500a14d362f385aea69717cc6a3534987024a4a9a3c37d06ca2c3a9a2c5f31d053f0e1e2835905fe21345118a21145224a449a8d1b113a0cec19e8dc518924bac18e81c902ba13f47e15343854a0a0a9a0c40b267f08bc1a6533d83ee1b9a99dc2ef21dd40a637d90290dfd4ce61c7832a93c721346aa89e2a60f0a7498352e985324ba299bc3610612083c93e4ccb99963b3a99ad33516761c545f853358e0e1c8459e526b97f21c845a2405d80ba49aa940c05d25014a4e02e9292a5470174951527b80ba49ea94ac05d2529004e02e80129bd301746f4478380ba1e0a69cc05d1a71322e02e8c8a918301744604a8580ba2a1200dc05d0035006602e8018803b017400e4ff380ba3fca31ac05d0c691e2602e87889e7b017479e4a6380ba298a6d9c05d1b65237e02e88de8c4b01743124c8780ba321a52bc05d14ad014602e805080a701740294c7f80ba31fa03cc05d00f14a5e2ae929725514cce3d99331893a1c02997c05d0c46187c03c532d902a4702994c36f23994c9e15883308acf017400e85669497220c62d830314954c8602e86350f15143602e82031a761b9c2869292a62f0fcc609531396de084c5f2529b80ba4a6a988c2af261b05cc1f0530ba2ee4c1615d9322a4eb017493a52ff98623e661f38f98806b1f7c01a443f80ba007421f4b0580ba0d4437f8b050df54be67849164a5df16c4966c0c502214b2e16f8230a4e30174314862d00f149862e18dcea4871c645ed52378e0a2e22904c715165d478602e801b003200744ce48cd8e1a2f5a462c70d17b50b6646288cc84ff0b6413f51b98e3a2cda8d4c05d08ea449437186e71552143c1588078a2d314ac22484e2a2af04341aa513d83ee3f8a89dc021022538de0cb8e36a2571ac43f586aea1d705a40dc50e18c92310286fc1690d5d43663838b58a0df126c2d7504b8f3e2d6a824c70516ad40be2aa86ae9fdb23e44784faf878e0bb42154f99941222744fe8c4f13fe24fc68d83b5060e34a499191af1fee0e841cf84fd02a61d3c6f6806f038e46a27aec2e504c93cde08580929407181c3218a030b7615745118a21144e392c09a8d1b1d7e33ac70c859f105e20cc18c845b02b612443b291e09e334b9412ec05d04ba0142784c2bb1a513b1e1fc83071d8d0d0e1fc830706853bd62ae85bd1de93c1e38e8b2a9e0b00245a54f03905e3bfe482889a9de71c145ae4ef185420be22c0c5810d193bb638d8b4c9dcb2d2c771cecf1daf24149914ebb8442098a754c5eb0b5d) (ReplayFast.packedGroup 6 0x1c5c5955587926a4312ac2cba909122f3aac1c7b710c156062038405003555fe3018907920e2132abed32f0b1d159e00c8566a8e71864a3955458c2e1622727c0771c9d54ceaa285d12a6555ee57b8ab314d234d460543e3855e0f8aabcd427162d55de1e28b5eaaeb190c5d6557387da4332ab8cc1729fa2e42ab7c711167155b694d94feaad72ccc1098b68aad337145ad5567925201b2ab2cb3d180a548c79a5563809201142da5561876a2e52aafcb7f16622e847938b66aabb2fb4aadce8f170d05260a493ed140201cc44255598be2544435754db90ea536aaa7d54f1821555e29a87c8aaab195432c801caaa72ea45a2872317f155465b7860716d1553e5d4871b17f1547ea8f8be6aa9b2e8c3918b3eaa97552c5cc85d7162d552e2de85c116255526425879f2a5d551e6058be716422d6c796948b1f7955165cb85db1761550e27e8830a87f32b402d94eb17562f4460290cf287e373aaa0c3e7171154fe3038e8ea9d753ac425553d969e079c599553b96b62edc5f38677164154e6427952f11324c5aa9bc3f316f154d644d8b70aa6717545ce55318aba373aa97c89b16e954b659e879f167d54aea41884aaa530fcc5ba5527980a54965a38717175532063a78c811f0d4c5e98b8b76aa470fcc5b95501aa022ee2a90c3c51f0d547e3038bb696032c045e3551d974217245e3551b97122cbc3858b8aaa332e2438e8b2eaa2f537c0894fcb813a3f2aa8ad3d717f1543ea878c18aa2710ec5ab4c2998524ffc19555118ab2026c2939418aa1f2e546028c13168e14545be5447a88e16c2a86cbf1167a28b45ac550b9e4e42646945509967614545b8550787ce2dcaa07d0411732503c5d65505a9822ed2a81d4cd179d5406608860717d15306a608c02a9ff03bc1984e8f9d1e34a2a7ecd29120a3b3aa7dc7991d9d3c9e1098f26a9f320cc1da8dc5169553de1da83c5169553d6419882f1e5a1d3c6948b8ea9e740f476754f181fa40c2a46cbe5291a2e1aa4ecb8d18162f9c59f91cb164143eea4e90fb0b9a2e62a77c3ed16fd53b66058bc917ce4b5c5db54eb909e522c3cf94e2a9bb14c42554fd59faa53745c654e9971e10ec5ae40c981920112a73d3d3297943368668b94a9cb2e4c5c386071701538e1f68b8aa9bf067ca6f53c5a78a305aa70cb95183250cc99154df832e1802867d0cf177d536e32c94db0c01537644c8b8ea8ef3b3ca3b8b86a9b7063c35954d9970e190c5c154d787020caaa6ac39f29a7060c09b5467a8ce2f345dd85c11649519ea338bad0b9a2c5213bc3a507420b0c13b4f2b97062dac1f38f2aa9a32ed45d68bb124c22e5aa65d4cb1701533e78b8aeaa99b2f0c3038baca9970eec5a741eba6e207aaa64c3e716ed531e1f38b68a98b0bbc59d4fe1860e2de2533c0af1fc2299aa61c0c5008953063038be4a95752ac5d954bfa97a1e645bb8fcd171d52f65c58fcd16e5087e10f81d8a9772f3c5de8b611a622c9aa5cc1f303b152de5c78ea316b952d60a38092a9671d7470154b18e0e300aa57cb710e0a2ddaa56ce0316a952ae5dc8705176952a62978dd6a94f0fcc5b2496392c60e7aa52c3bb0749528e2d980c514dd39fe7898e7ea9432f245f3948b1b45527e1fc8b68a93b2c5c2e48b12a93708bc1aa549997d62c942e98bbaa92f2e4c1fc8b7aa92b2e4c6018c0b16f61e7c62654938c021abc0c79418a9230fb45c4548f87da2e4aa46c79f1d9d522e1f68b8ca91351844198f0f1e59521e5c98bed16c2468c59354859c522d52a41d4830f321e4c5fe548397fe1e7c603548196e20d7c5ab547f98261c9460b50ada15a2f12a3ecbcf16c22dec3b68b26a8f706746c3547996ea1d3c5bb547799da2e0aa31c3b528c63a8aa3acb911d462d7aa39c61d00f150d6a379435105d51c65de855d179d51be7518b5d1d7a2d6aa36c17102e60cc2a35cb8301fa2c42a34cb81177e10ec5a754678bb216fc58b4033977a2f3c5bd8b6100662c9aa32c19d0332032c0495463a4160e7aa30cd291711517e43d8d8aa8bb2fb42e28bcea8b74a6c19853d1a7a2304aa2cc1c91f85515e74e85e7018a16ca9fccb911812305460793f916bd51565d58713180950f69f3855d2879514e3888c04a8a32e2c5978711171d44565ae911516554e661809398a89f2e5460c8b632866380aa20d441172551362e485bf172d50fea1f8bbea1eb43d45b1544b8a02111c23c544997161e645c754479c6e1802a22cb91182e10ec5af4f2b96d63cac59a544397263064a20c43b16c150fe5d585bd17a150f63a78bc8a877460c593543981ca032aa1bd00106a100060008a38a86b2e343a78b8ea86730343a78c12a8632dfc5c5942f8e2e2cbaa16c301075e0e82a15cb7f17161c3c5c7542980122e52a13c3af251d33066608a48a84b2efc5ca8b631652305c180838a881f02742074e519ca22d2aa0cd4190c01412e8258b58a8472df41af8b62a8431d547ce541f8cca007400c8a6ea83b1e4c796541b971e306c5ae5419a7da162a9fbd3f71fb1444604d9110a82f1114254541598161e7c60154138e322e3aa08c0190049503e2e78bc2a81b0dc41ac8b78a8172fec5d5871b182550266098719182d4fb606393eca80f2ae4418540597f62eaca01c709180950065d185d5176d2a2623e848100422a229ffc07500ee0f829fec3c516ad))) (q (q (ReplayFast.packedGroup 6 0x5aa63858b2eab7356e41ab96a917da2a9c5f78b6f2aba2c6cafc94fd060e148450a87a7126a4accaed56a9ab720d5cb5483872d3e1ae4b568c95219a5af6594918316c532561f68c952c072c9c8c18b60992b0fb473f94f9076a28545078a1b1252245c6568cc7113a15845299291109a0e7c1d08e292c061e9c146909d19295ab65de8bbf162a2d3ca7c82bb23495aa6b548d5f17f15aa66af8b3b28c25aa45b8569d977a2efca638b33162a55ac6bb91caab730e0c1c295b91abe5a72b2ed6b12d7a5974b5656a9a1323c9ab2ed3bd2d514916b5a96b12cba16e492256bd87060e1400494291e0a2e0c5c08b872d772c443219254ad5b292456b8b8317022e545c98b8916ca5ab45c356a9ad625aec5f68be32d522ec2b5dd6b12d57597492296b4acbb5aac60c5245a48a2dec5e793d510732c9c1838838a48b59741f692451d1e34a43218a1b162e5ae644e96b786c64592922ca4515a62dac5019244ad6b2ef45df8bad2d67190c74756af94922b5cb578b82ad632e2c6018c0527a63a3ab54cbc316de57e435c855d2d515abe5ca8b9317122d94b56ca0311b55aae5fd8b7d219e34a435c96a9860e492ab32cbbd177e2ccc5d6966516295a9e3848b4cace359c45ff53e9a7d22ee2b52c3af19195a8e5dc931727d15a865d58723168d5a7e5c48b5717f62ecc5f18b1d07da460ab4ec00917155a6e38e8b46ad331c7459c5697a12a15daa88cbe30e162ce2739c30704260d847395493aa22524a4c5cbe5180a2f1c9f98dcd07ca262a1adc35b06e62c3ab4ac70916fd5a4e3848baaad2359645fd568d8e362eaa912d68f246e5a349128bfaad1f53a46095671ace22fd2b46c7052a255a2e6fb93dd17e95a26608879918315a1e5fa879917f55a165c98bbd18325a0e5f69681964e2d84b3fd48f230559f616a87caac3b58745934ef597563bd45e85509aa122e22b3dd4830f223032b3cc6170be21622b3bcb390a2a2dbaa08c01b282159d64828248ace7530c53b56718e122e92b37c459175559b615482ab066159ae3878baaacd31c14b1049b9803226e290fd21f17f558865a08b772c4224cc7935237a46e2e3a7bfcbf517e62f8c9df8bc51efe3672b33cd771e4d599632193f6abcf39c41a0499f9e8a03f41b395e7133d598e3918b34a4b70c1c92d56618b7a172c58a565f83a6011ab2ed3c11d1d224e24488929b2f365c59a565ba9421e7ca3b565997e652445295657977a2e045db8bb3177e59343aa8ee2acab0084088549fa93e2e02b29cbd10f3e2f22b28cba30f3e2eaab27d3e117f559365db879f177d592e5d496498e2e2d12b23cb970e2e2ccab22c5bf1771590e1ad8b5eab7b0c34ade564187ce460a733c6071ccd4e5e18383b526460f9c9cb509fa13e2f32b1fcdef16b558f629784e4ac772ffc5bb8f27168158e65fe8b751e4e2cfab1bcbc918d62c82b1acbe703662c8212fc20304bd504ea098b88881f026c2075633855e059403c50b1885610b415c81792161325664a8136ac632dbc5b48b491bb62c3ab17cb570d722d62b16c3af16b958ae299852f0896025ab14cb8b0e262dfab13c6c12bd158964178833076a3922b11cbff17e254149c05621a7ce585c5bb561fa6462e3ab0ecbbd179e48745b05619ac323002228c27308a1586e5da94c12b9155ae5c0956b1fee2da263ac5650c8a31d2b0ccf2716f1585e1838958ac2b0dd45405613977a16fc5e749b9803600744dc5611891e221ab07c58f14ee0cbc0fc932eac1b547c605560797da2dec5e79607164d5826b048bc8ac170c1c1d04fd1a91253949df8fd12a3d58265f38b2116ea581e0d98014ac0b01341784d67826e359c178560399225212abec0732af9571e5d4958d2b8d580634695f8abff2f3ca818d29170557f6ae38ba8abf72f0c5e79165170557e66948b86abef05ec0da55f5944624d456c4e319c62294a815c55d2055229e4538968abe7177c2ec8bb0abe32d542ef8b0ca057405481555ef87ea46b2846d08d17d953ee60894fb172557b65888d29164d57ae3828bcaa75341f49d48c56abd30c0448a55e792760d02af2c55d16d127ce00e89f2abc70ebc1b8842aabc32e0c1808b50abbf2e1c1808b54abbb2e643218b9cabb72bac10e55d98152029434955d79fb22d2aaeac60b0ec620ba710c57f0aee036c71055d385fe33faae8cb5b07762e32ae7c765077a20c2ae6d2111bd9572e0c2821cab9334a45c555c79a522dfaae2c3791fa5570e50a8d352b830fd497949c580ce316c4c28c410a8a2712adfc407080a159aadec30f15c156ee05280a7086156e60048b88887f006421f55b792fe1512adac765078e20c2ad9c6470c92310462d860d079220ca4d4ca09113a27fc68d83c9135220ca98fc2eb263d37ce1e68df2aa8b17bcaa24ea585463a92979cec125e54a2630892891065063e0c78161037156c6079812eab5f4e2c58a85e1172d1ba603b86e8ab5b2dfc2ea8b80a6934d249ff94d6ab570dec1be8b0aab532e2c3cf8b8cab4f3b3c5c055a59d9e2d2aad1cb8f189a2ddaad0c9d51449567e308860f1bd956763cc8b72ab3715ac8f25209a4122e2aabec0eb2af9565e0c49596ab330eec180839eab2f05fc0975595835a3172ac9c41f1bd95646427884b262e1e64a91558fa9062132a9bd537182d56365d4958b972e181c5ce5589969a) (ReplayFast.packedGroup 6 0x9ac4c58a02a1cb21ec4064a0397c631ec5f2498b940609ac6018bb517e254145ff9623142a392c09a8a0f195a286475f898b16b22e2c18083bb125230145798aaf14ca4a448f88b1f0ba603648438321188207a40f090e493172ffc4c588110bda1c6c5d0498b980a262ca73502b98322f3c9ea902aa3130c047334a0384d64624501951597f254463828c10a31309ac40885ed2d15280e135921f23564ef450186072d0e2f1458e93c12311280eaf587050c8629b457d8a03104654aa8d5cf59176509ae135921323562fb452e8aa715d62ec45c38bef07da0ed4a888b552bbe5a9c58d5511870e5442909c3572a0a46ea8d5c26b23562e4c5de8bf91832523cb01838727ad46ae909826b2d2246ac30394f9142a392ca8a8b632d5f38ac59455158c0e53e450d889d06ae54542d880f32d962d2c8bb8b0cad230d5c1c18387248a5afca85c6072d222df4a858b46ad23181c6948a15143624d444e9177161e3c9c5855245ad3a2e02909c26b06ae1f3ca68921317da29745538aeb17c62ec45c38bef17861ae41f6855d248a2d54aef9659922e34d2922c38316de58cc58d5213a4262e4c5de8bf918322f3c9ea86b90aba3f645118a21122e40541838b6107062dea909d6592356181c922800924263c12922c385248959661ab8383070e4914a7286072d3909ae13596912cb15ab669a96ab926a386ab53c36f01b2453e8a78d34ad23164c5f28be310225a063848dacacb309ac5f78bed17ca208cb2d89051fa158ce183895912662b62727c709173909ae1358e4f1716300c5da962f96b20c045668b1eab730d6467f555dad9a2d8a727c26b1c9e2e4c5de96811831393e727826b23562044a8ac6070bda5a9a727ce4f29a35414b584e4f84d6393c5c98bbd17f230645e793d516c21ae4936c55d1e773f6480a8a209c9f09ac3e78f3b1c9e20428d5c8232cad3cee5ca8bbf17f6433c5b183010c0e371435c924a9c9f12b4303969f0d7218f49098b4a895b2e045d98bad2d6a0ed4321860d0c163a4c3b28c9484d712b4188826b171629945578c03176a30145f8950529c6572450a8a17141e271c72589d5195a368c5e38811104616e42f6898327922ff45d091bb163e18043aa845906f2135439f86df0aee09b4139926c84d709ac40885ed1046501472796d717f1393e7e88a0f195a5964b2b96950c0e5abca7e4983818e0cb419793ff2c6509ae4c18b9314ea2afc5818bbd17f230645e793d5291e1ae42dd855d1fb2288c5108a271c9604d448b893f1d7e401c035859f060e0c34187907b01e6123c2488b7b1a5a3284445888705ba2394456841503020ec40bb83a304d622e24c1c7cf13065394a8193bf0c0e18343058bbf0c860ed47498765102232565288adf00ce261445889231bda35945df95030c863f64514889d144e3afc510893f144604d41f685b9192a12bcb328b15047206cc348842f0a8a02241784c95aa065634a6884890ffe46ac2d249838f9e5ad440885b90bee12bc41193c9291228545078a191c9604d46568ebf111a596c7eb93c715862e545fd8bd1219e2ca4732845b08a606cc186830f110e3cec34989830a89031e063816301dd12b672795b9261a180c64a84ad17da2a9c5758be317622e1c5f7955d2bf21ae41da83ed29fa148450a8a0f0f4e392c6638d932bbe0c1c5b78383102216e46394d938742245c0c2855d043932563018c032b92285472596b1176a364c3018c9510220d5c8dd4c959c9e4c3430188090bda46ec58f96ab06c62dca256c4ad0c065ae42d8881101e632545c495152d962d2aa8ac3872d51325625696b910220d5c2d880f30c06545400496ad2d960e145b1962f1929545625696b910220d5c2d880f30c060e1c1c188232a2a522450a8a0f126a32b4b60870b2d215b065a3903116595ae625685ed2d8212b42f686032d725a9eb4f96c52d4d5ae625685ed2d725a4eb498bfaad7356e4727930d095a20242f696ab0c060fb4b698bf928c22dc458e96b914355b4e25685ed2da65b5e3848ba8adab06cc1f68951136a288c7e98431210e1a4c9488ecf07620ecc15f853d18b95b4e25685ed0c0653f441196af8e125942639c7ff18e60cb2b55c32d02e203bc0109379021a2a942558ca105ba026c20a4e699cd22eca909d6b514922b5c5c18b9517264f8c5c485bb0c86280ca7c884b1b4628543d383f71c9604d4909910715c2167a256c7cf2b7212b430196b5248a20441c18385001250a478296bb17054916b5a96af277a5aaa256c6032d6a20242fb924514922b5c5c18b9517262e245888643140649547e784ad2bad49162fb86032d6a4914256969f0d7218f631e8c1916522d8cb2ec301159918f6283830115ea5972283cb512d662d82256ce4f261a0cb4195817101de18f400f8021018a142c2838209194234b412a82dd099a105404d84acada3208c7e856cd959a2ca2b65d6ad2d9a5b2ab67ce2b16215b36b56835700120e14b4f86b9192a30645be90cd1d715ab6b568b80ad6b5ad45c056c5ad8a2e04b65cb9316225b26a7c96c7859a38aab62d6ad2d8a50ee60c948f28755b161808acd2d871c24589565d979e4f5492a8b2695eb53e450a89170aba2bd2adcc603101a0d5cadc91bb9716300c6028be529c62c7c8dd95c8ab73180c3e7880d2cba34242c995b92d835a545c456bf9712)) (q (ReplayFast.packedGroup 6 0x2a3c5be8b492d622c3aa68c3e70aba532471689331b0647946e18b5aa9932c345948a3915062b1c59094c91a69496e5288adf15362efc5a78b69298e2c5407e925a8c7b21d48fc454785521fe2258c63d17262ef45e7881f18324f5425894d116f512c631e8bed103e30645c993d51fb2288c09a806b01e612c410b83831a5a32841cd850d0a8d53462ae830724ae2c9a86bd43f180537e61f381b301fa0d8c7168939126a34844a8812f267610c40258b4505ca37e2258c63d177a2f3c2ae8c0317da2afc53a8b93042e1b345b08301103e30649ea948f1fb2288c51084b1026a245c49f860900d61b0c362942d017a435aa1fc70f175118f631e940f903e534264ad40f17622eb45df8b97076a0fb4321965b112650fc51087ff141e26c449f96b5238a41848be8c9498e3181c6388d2916d62854af589350ed63c9c96bcd3b166931c63038d29142a57ac725876b18e24b5ab34c60128961b8ab08c0d906de4c76917931d18355436360924aa4f724d448b86c12c7138160fe8c888c7b085c40f863d2a1a38145c394e517064f8c5ca85bb104649ea702c217103e18f4a8693bd2cd20e0c408839b104614347028be7257e29745538aeb17862fbc360879f291a03cc2ae8ee329fa288c51089590eb61d643088135061a0c3c45696110b4538161cd850d10464afc0798e04a4f74c94b2d4e058c0e49649de81b31a5228545078a192a12392c09a8cad1d7e1ffc2bb965b0d2611345e885371c0a49eab34c217103e18f4a8692592cd22f0c5f78b6f0aba58cc3609102acd3208c3038d292bd7283ca848cad060e596c5be550d97622e043b8966527bb0e0c286463d903e5504004950d10f63d6496e92591cfe4f7430394f90c7a285450d87fb1c9622746ed9484aa832e045c394e517062e54b5d8b4aaa234954588550d903e357c10b5509942a283c656965b219e3034a64c6c1122d357e9de8f5924b2357c967d5df27b9357e30392cf0c7a1dac3fd86e3089a357a9eec3b514ba2a9c5758b552d622fba967c60729f218f450786c1195a5284606525996362c5c59492258c0e5aca7accbb1175a2efc5a78b1507da397e8d2903d1b4538563888b2e9ac3540430396769abf397ca7c4771a98e2da458a836317622eb45b48b1522ca09ae6bb8e2c842f09ac10b87710bd62fe46018c9b2a211dc610b8c0317f209ac6af951117f2300cb6b88750bea1dc44094d5f842e300c5fc826b10d6202c2fa96d6842f207c6af8e55042e2fc45fd96871dc6208c55c4217842e09ac6af8e1517fe1d746b0886b180a54347714e15842e09ac2f58d5f1c2a21ac7ac92590e0a304ca6492251645496e18383592d59489657d8ab714da52ac5ae8ce11cd31c2c5a04e15842e35841354c27860e0eec1ae922e842f357c1358e15184e2fc45fa8bc5042e17d49ee42178aba2fc45c483b51abe2fd45778a6104d639a44358bfb2d0e52444268ee329fa288c510875f0ec2184449f889111622394489821724b22dc210bc935060e3d4448b839f0302236410b83429cd3357c5fa8bf104d6204c734881f244939a61ab8b8916e254241839541070e2c745ab8c6b126a4b3a613cd5f1caa357c7348c271cd2357c6fb4e6984d617d46af8e6917fe2f1c58f875d076a20c450a8a0f125224d46568e2d16e6496c4358c051d9e54364119482a9570ed418096a6a4b7204c6c583852a1938b618383631c5939a613585f51abe39a4405886b24b32044912c38507064892734cd5f2bd61ae413585f51c2a357c405886b1cd23384b344f198bea2042734c55d1cfe245c50a93230eba304c5918b77135e2d7270ad4ab1abf09ac43a8d5f1ac317ac4054d5f84d65a7443a8d5f070a35845c48b2f0e4647e45bf4d61ad3a357c1c183b5070a09ac7348d6114c22aac5778b1d178a2d5c59d855d060246044928915279220745fd94912d4d3586135887510165a746af838504d617d46b04d5f84d65a747348d5f17124f8c70a8b649d1b2cbc3918b7e9c2b2e0c5c58b111c2a2dfc2fa8f189c2b170422c84890e2e3d145978997070e338c6988b4a9abf09acb4e8e6906ae357c5f88b73178e0f9c183855d1c2a31ac58f4e15926625644118e149abf09acb4e8e691abe2dc41f3830706ae2f142ae8e8d163a170407e8c6b126624e44ac895d2792168c40e84890ee22e7a746c5f5173e2c74244925918d5357e135969d24b6357c7465663acc62e62746ce8d1e33207c3b84d5f9cd21ae41ab8e830ee2357cb61477190ea155435a86ad02da51cc0dc809b01323c643fc87f70ee21f3292dc26b2d3a39a433f96810bea5b0c35c8357103e357e92d83ed2d6e39fc1c38d5ead6f157435c8959126631ac3848b669cd3326c2fa8e68a4b7433c5d58bd116522df4244925aad630fb4b53569d84d65a4643a880c9cd339a45da5113a2fa444c1d04a8d97662d3c5dc8a8d16654c566088bed17262c9c1d7830106ae06cc8c180d907ce0c745bd8d83070a253c98a8b44ad172fe4a888c02ac5f286c44e8e0eac4759dc5f44fb19f622ee2b01cb230e362c4aa95d4c72d6e2da2a85cacd162141265c58bb52c5e2f92501d04916b909ae40f826a93170c1c8b28b0e84d709ac4c592131406542c5c98bbd1832523cb01838727b1542e501923729ce48941c296a30e0a5a7aa73c35707060e1ca85969c9317) (q (ReplayFast.packedGroup 6 0x409ab50cbad162a38b45b4568f97a22e5459490cf16fa0c1c9198e2cad0717b4670554d87da4fa2a4ad6a117f5523638d8b7ea8a31fe47dc8556a4471c1458e5213a34635dc3b650d1abd224927b9cb71165a1c8c5b34e3faa9a2fca686cb6916922dbc8688b0e89633dcc5d642178962085c2f5881f101620442d8887506ae03cc6868383070e208ca87948328a23b3c511893520625b045bb871116e5343625882170bd620441ab880b10ea207c90983851046510c71f968f1a1a38545c54d0d8876343271fcb63172a0c0471f52138962085c2f585b101e6202c43a8811103e208c1ab92131726300c5b08c19291e2c9c5bd96a529f5484e73f8e3f24262d2c5c78b65171a1d3c56e5213a9063b3c6868ee314465aaca3c4e3f977e2d8c5ca8b29286638fa784c7171751085e91196c31e12488cb418383042e21a4411921317263064a4a8e712d6d484e10b84b11e12488c404882310d216c40799683070e0e0c1ab948d24263c22a46d245291a2e545c68b65165e0fcc10995e714a55236b3396b917ce5acc738948cad73181cb5c96cb9a520aec8bb5245a48a2ec2911d6830962202c2f69223103e3c241c395472425488e258880b0bda3c24b41838724465b16b258c02a447085cb418f09070612c440585ed1046207c7c1838706ae484cb3396c52d6624d491156c5acce49143039638accf2fbc59490cd16fa2d1cb339164a62b2ef498a8b60ad07208c7848357103e59748248b932d062ef2824d65d20924b3c5c08bb1162a2edc1da83ed036638c2b61c81f10f55aee30385d32d722c42b2ed65d177d3db63718f6d0895551eaa387170e1e2d02aa3cba50e222cc2784d5470962085c73d8f0918062ea42869648ad6f300cac4966996f63c9c5a24f09842e12c473d9547103e208c7848b8717ca2fbc5f3879f29fa3b8c301874b130659a2b59cbe52b1250be5b78f2716713c2610b84b11cf6551c7848f8396fe2e2cac4942e9e13085c2588e7b00a6551c40f88232c9a181c7848c0529c62c7c8dd95c9076a06cc1bc8a1b167a22747c14f09842e12c473d80532a8e207c411964d0c0e5acc28696b71e125272b5bc6072d6d58e6ac496b72c7235dca4e56b996425ade3cf94fcad67085c2588e7b2a8e207c5d5850d246159365c08bb517622c545df8bb72c9a0ed41f68ecf036638c45148379113a2ccc7c1c42f04063e0aaa3d6b3103e208cb2e92cf2d062e4a967d0492a8e2e1c9678b1aaa8f597430394f9142a283c50d8e4b195a2274aa3879f2b4a53f4b6744f184e613c2b2ecb6318322e545f7965d165150fea1f8c10ad6b370c58d56b3977a2e045da8bb1169e2c541da81b306de207c5df882307da38c45db56b18406535a717c5651c5d5ab60fe92948b03190c2c056778a161b8ab13d505163e3a8c166921c8dd32c6c3748b2098cb03641ae8c64aacb1c445a2543d989a2dba9e6cbc71796496e3888b348dd3190c81644b1842e12c43748b9318062f3c92d881f183250f4b448ecf144624d4a938b7b07064f3440855279c5a2c9aa1ecc030c7a50c65d495892c91496e3748c03177a2e4c2588b6106020ebc92d8b271b862494656943129f63062a18c86b10164f362fa93cca4b71ba45c98b61075e0c045de8bcf0aba300c258887524b64b745a28b272302208c4928c0b0d82245292dc6e916c22f3c5de8c03103e208c5bd835917260ebc2ae9677164d1ba6258821724b650c4a1e83831a5620444c185f50d461804a2588230dd23db4371543d842e12c492d881f286250f45c58b8117064f8c5ca8b6510460fcc5c78799109a288468d8ec1116e288c4e68a9315ae2924a7a8b8d0c1e1d3c7c391e50d821cec1e3830b061222c46f6891318ae0b042478d7ca87b085c258925b103e50c4411943caa1b1c44596543dad025a1c93d93e7219e50f43cc8ee2a4f75a1ca8694831d9e3b8c511874b28f20c1c69d927aaa1b2df460694e1060e5432a18c81f10ea18f4ac4943125e734acac495271582488c49a8f2b25e62dcc1839564ab13080c1c39294a5e72b049799223126a38b4aaf87171659488e1f683b512a22854511842b26462134172874b24454bce58987171615496e10b925b103e5624b138b1114922b5c5c58b8115262e545a58b8f06de0f146988a15144634d46e292b514f60fd430792f29a6303642e08e4b125234c475b8322ac4f207c92d88232c4d58461808bbf2c222ca2b13c3b52d025a1c686962727ce433ca1e967b1dc5589e18096872c4e520c7678a23144224a48f28dc316415a765878a3915062b1c1ac8d35126a245c37990c49a1b2d745b18d0d29922d6ab43cc0517fa2ffca4194c8ac4f53846069627141d5a065da8bbf17722edcb2694c98e9e3b8a92dc4b110ea207c31e925b25ba20341ab88232b1253245c58a65155e2bcc5da8b59180a52ac58f5589975a2e0c52a8ae3153e2d445e894ab162d5326a64942f16fd5326b23855d076a5324ac496778602370c4928929122a1b04606948b2af553265868b2906020fb4a64525b903e39fcb2d925b171629945578af3176a2d646028b73076a0f9cb538b1eacb739fc5d68b8314aa2b8c54f8b6b16a22f441da83e72d4e2c5aa55c3ed295557ae1ac83631619496e43a880d06ae208c73f925b17022e545a594d196ca26bc588525b876a496ca688a4515a6) (ReplayFast.packedGroup 6 0x245458d8a0f22b532565aa8e7f0c0e5ae2293c217103e20647e58f390c7e141c41c8d2d01e6067c6c385270a6a32545e78bed1832523c770806a992b34b490683831abe157407988110b721684800899703a6346c119932304a23aba41cc63f277a32545e78c1910722dea64ad3bd24b2357c2ae888116fa5544747450796c62d545b086070a0d29ee34f8b4f103e2064256cbbd095a21ec6958770895b12b45d988230f9e2ef45d88a1d0706204464a96652c9a080c26493490dd528763b88bbc895b1f3c5de8bbf17621b3425694e710211a7e26d8a7b0d3e195c5c88bbb179a1574600863f22163cec60b469f89b6300488584db17225b7c5dd44db94f6287426d869f17161b04a844a9990462ff23e3c6c122b11a7e40c87fd0cae195432c867f0c7e444c34f8a6515e607346028c03056e538c7478e93109e183c3088a211a3624fc8be95991162244c46c469f8c7e19fc32b91130d821a7c8ac882329162f245d1884f196654c234fc6b90c7e19fc32b911306220f743fe87fb0caa19642fa8e5d23c23f6421d8a23144224a468d893f0f8e1a7c34b869d153248ac1d78dc3164d48ae1dd93230e961b8c3728473245611a40ed820103ee13441908079008603340a1817495331b1436186b90ffa0c445fc949115de2aac5308bf515320eec6f9917d0c1e5b923e3c9290bea0c444098357070a4fec93687c72cb62f3a3e3c7c7077634c4b4e526d97f20eecb6c51e197a230645fd83af2c21397636086b9062239748f0926d0e961dac7498c0aa4db17d443a88130aaa34f43fc86e500360aa412d8206a3c31ae45fc8aef15562984a558b1c8de71bcc93e4e5da6f62fec606876b1a79136e53d8a1d0cae18fc26d8bb5178e2e2c9368c04917b206460144db94f6287432b86550cb218fca1d8b8327c647845ca8b8110320adc56b8a4915262e4cb5f8b7f091216f4a988e5d0922265c09a8303060a338c5118455109e3dac1fb8423188225f444184db089e22f2b5fcb93078a17d4b5f8b8f246e1e644258a2310222c441ab8d30ad7f17d45c9831110ea34f43a58813189228545078917195a39fca7583850ed65afaa1dc819287536966d28bcaa87729ec50e86570c7e0c0433f911328762b8c5e88a55153e2f3c74783ed075e183c3088fd91446288449489171a3624fc2b0855f0ade45f41cf8321115a0704443543b8aba0c04a1d83bb122a249479d96e19b862ca269ec8750aaa34f2b6ccdc3163945ce17a87f0a2270c0456f8a51177e2ef41d78e8f07da3a4c7ec84fd1442346c49f9112943b287440c9172ac4f2cf43948ba0a2e745cc5e38bb51716589c60151738d8245cca84c8231719530640c94e4a2e7207c36087fd10320c447ac88232a12302c9718be69eb33d645c050158fee3ca679487f08f8f2c9c5bd83af0f8d287653d863f143a2abc5f28bb514ca2f1c5c585bb0aba0c0440f8c05202a245c4ad89b31442285467796e1103253048b98c02ad6b28847ec5681965239345be4af58032007457a49e18032007400d89e0acc71c2c596554186b2462e1b78b0e95eb006c4fc480f8bee203a50eca7b143a2bd440c8b9295eb29ec57a8a1d103e462aa88c70916e150ee5e7926d1831462e40c943b17d9454eb318bc49dd70ebc1808dc3145a2c2a57ad18b143b28745c18b81105653945c3863f2a21287650e881f15ea208cb4045098a12156a50ec82b0622287440f9540943b208c50e4d5f9056540c7478bd095eb0c04415831115e92876180882b06222874a848d5f1fa1287631f88691d0616e4180882b0622287457aceeb2a062bd45e14eeb876a0c042ae89152db22494b5a4a1d901a0d5c1808bad143a2a6c5288bb115be0ed458a877103664b748a98eeb1666183430591cd224528762b1848f14393bae5d883b5125a360c4948ebf129e28543488433189214dc1728eea94f7085c600910b1032085c60a8823042e2eec5c88301179a157448b8a23122a283c6008abb15fe29c4604881f182e0eec4188df314a629ec3ad8759203523be4ea88eeadcf288476756e59bda22b462b88f501a60c74190836d03d95b8e4728180a7f3208c9fc510b8d82442ab70c0db0c1215e2b6fcbeb179a1574b6c90c0ad4f0f14b5348ab8f4622aa1dfd1af077d4fce42393f28453043c1144c6585fe3192a0fc669283d4e36205938cadbb19fc00256db8f864672ab9c7cf2ae545ce78b917294870dbc52143b78a420eda4e2cf1713894e561b793948a3f171428f51e38152478aaacc6172ab154e642395388de700fc3795235814e48d2449c5c31125518e1809462a5ff0d9497f459d8c961672444c5f123f912462488888abb72a9caed538d8f864e3292bc55d24ad4d760b8935c8a7f16ec29f40078622001ab3dc023274119de2e9867698370c0460d4e1b85fe386a542c22f150954c62de9530aae71bb4b3d54a586025292990c50f2641230611788c0a7f70e4cab950fb900643ea9d8c53127f54a7632e93b089db13b494e4a35888e28d202ec2b300b95b66180860724963a8ab69c0a5014e10cab67c64503561a32378c84b0de24a5ab66cc050e0e2feab61c6431ed55b0605b8276ad73492ca7c42179032085a870d05521c15adea778b9d169a460c58956ab973a2d348d28b12ad4b0ebc48c484390863e7c0095027a77a4f9c5e58b23279e))))) (q (q (q (ReplayFast.packedGroup 6 0x202a521c5d3148548ae33286690036507a672c40519c9487e1ac8361165547865b88b77236b1c6c5b351ab86b237fa8b9c2010dd5456e3488d991ed5451e22290588c4f189c312878313a5451616a8264a12b011402383508023200c41380109bb742546ed4e4f9c9e2f8a63dcc7b17c531863038643109e318470c4ca399463daa889c20327b5440e1f98f8f11363104ad98c5b143606c41e48956a153392c48b857706160c2485450bb8b762fec5b88bf92782396c58e507f90d2274254cca9917ea39a67348bfe95331c1454c4df7ace24f7c38d8df7174140665fd969b1825402e43d89d09f635a645f44f9f85f21fca79dc407021234b2779c74b21753b363bd8cc49ce701d4039878a9cb7157430389949bf301cc1028a569ac31c5c5b344eda5461dec7cf41cf8c82191445c842312fa13b439e8739039e46fa453c3c5208d1f6e1f782e908611bce02788a708bd195e17f83590de6195a1e0c36f03661a443ed843308620f041e183f72bdd357e68d81e4835f18240d7868c98ef16ec33b907f21492a663888b3a917b392c46b892914851f1e5ab8ef316b1195e17f83f306b25962283cbbf17de433c60c8b7d1fae181c17f8e6489eb085c32b863f09ea2e0c5c58b4b27c62e045ca8507171e1e644258a23026a54c45bf87c707063c623e3c63f17062e3c3cc884b144604d428acb6525ee2c42283c2170a0e19543e38f828a0f085c32a8b8b171248dc3e3969489eb085c32b85070a2a206427a8c03117a208cb4348bd903213d410b8657180a18fc6018e930e96196432a81cd10ea34f497944f5842e18fc27a88bd0d822a647ec8a23144204d468d8d5f07063c646b08c772a6246d26b0c3831e321fec5d68bb9172e59847664d5f917a1b0454c82170cae1b043fd882324f6302a54cc2170cae195443a87c710464bcc60548bd89ea085c31f88bd1fb2288c51081351a362a641c18f191f6231dca988bcf17960ed47c391b498ef2e945d483b51f0e208c5d14a99917a085c31f84f51fb2288c49a96a115322f3c5b58e931e4e1d2c96b4a99904615747ec8a211a361a7c5bd9479264522f610b86570caa21d43e392f328611f1e43a85f50aaa204c94092e489eb085c32b87c7042e195c5df90cf17a218fc27a8c13117a0e0c78c966a917b5624a8744f590ea34ac59485c109e9145628a88bd17e2085c32b8c050c7e3a4c3aa8a988a2b141c40c82170cae18fc28a8bd1179e2f147498af58eaa46d228ac515042e18fc57a8c772a2a3f645108d1b076a208ca034c77842e195c90f4af595ea085c32b86550cb218fc43a8d2b27f65a3c2ae884f0d3e288c4ec8b7b026a3a4ca98874b1a7a2d9a57ac819042e196432a8af50cae2efc31f8bbd2cae46ac74988750f5e1d2c8b98d3d2c8d141e5ac8507042e195c5b186590caa457c15b8b5116b218fc5a7855d159e2904aeb8a23161a170409a89170b3e4c04ade469f860e402a256c60719c6346c97e897a802312b45f5869f172230045e68bbb103e4f1463b8011218131de5e693c517762fac6b090c098e3080cb568a7b84ce098c1688236907306cc1b18e2d12620052293cb430e2e2e9a28ac8232791141e360914689eb2df44408b28895b12b440c940e895b145436095090a2a1a7c293881f0a0e206410b863f10f612b453d8d2b0d82440c3fe801118322dec92b8b26802316ec36286c30d721fec1da86071066285450c8e4b026a3afc4bd8d3f1c3254c48f490a50d1602d427a80108a4f1ae410b863f103e3f2c79c8507103212b42938a7b10720e0c90696ad0a1a08ca53dcd5f179d20e635c85270d821ff43fd88391a7629ec5f78b6f1ce62ce253dd3fb0b7631c453a8b03157e30645bd8b451fb212441b08c77144520e63a5876b18163a4c606452797f22feca9f8be28a0f2d3c40c85068a2b085c31f869f0a2a2f945da8bc717162d642ae881f1f96301479c8fd91446288409a8dcd01e634b4b0b8b728a2b085c34f85151696149c1c18b8317022e1c2dd93e310322e4ca72881f1f962e5479c8d2d01e637e46e6452796ca4f8c5c182170c7e53045c38b810b76265458845158d3e29ec29385151072396c5a88d2b1cd7206443d4e5b842e14547e58f391cb600249068d2d0466007c7e44e5b8a2a085c7e58f390c7e0e1472d8d2d01e639ac5f78fd9144604d440885b9214939ae079855d0c7e16ec2d0813514463f646b08e5d9032306272dcfcb1e720e1431f8b6316aa575c51181352032373241cc69f14f6206428a8839042d145640c8514992b2c745b8866d9c9a19ae7358e2c8a2b085c336866b0a4e18fc28a8c9516c231bc608840b26c2559264ac2170c7e149c335866d0a2a32545a889fb1796102c9b0925a992b085c336866b0c7e32546b089f317d2102c9b0956e9bf3265c639cce31a36256472d8c729ac316ec303855d1a52285450c8e4b026a245c75f8d3f12f638648f48ec9061e0c3483d868d18ae06cc46180dc992b15745208acf16aa457c1da86070b760adc41996b9142a2864187830d026a3afc2cf96cf15c1145628a8b6116f62fb45e785bb18222c9c6fc968a8a2b3254b108d611cba2dac28a8b349cbb588c2dd8e5d1e75325664a8bc316d657fc50d889d2217383c58b4c958aba325467085b91cba2dbcaa88f3b961e34a4770c1b3228939762ae83071102) (ReplayFast.packedGroup 6 0x9ac70757119cfe285450d8929113a5c44a42521397262fb45bd8b2716c2484c5e7571b8e2e2dfab8cc33d1aee4e1ab8bcc6b1aee4592b8acbe3163a2dc45c4883917895c4e1c29258ae230f1418d570f88de4162b86c7bf24995c2e2549656ae13322482c820700ee11e29bec5eb26f95c1e1138385160a3d4aa93d527179d5b1eb28849d0a925b1aa68cb4b29a22e02b82cb7f171e5c0e3948b2eae0314ac2249656adff089c1c286fb0dfe31fc7a9535ba6b629da28acb8317024f8c28a56fd8e961b8c9fa56fb90221a6c40656f9971e3fdc5bb565b870e596aa62d4c508555bde3e096f589461be2b79c93523555bc66dc801a8903142c24056ef87e62deab76cb6b2bca167ab75c2d505a21beab74c6990d3a202a72cc2d705b61bea34ac6951cb15b9629885350df15b7e5e88b6316fa1db45945667acce2ee2b67c4a71d515b1e2fa84d104b2204218ac9c70dbe0c5448b56bf8d42202ab5dcba50f262e8ab5cd0af17f53eee03a8fba8a0f2d8c6068bfb0d76141ab5bd657012231fc37d55a185c21f2239cc7392b422132b59cbad1762236c5b456a3893a49d2270c4a309c13c465f38bc918165834788569d97322e745d28d9d17455a6e5db8be71792293c6055699808e5a3e02486fead1b57ac70950bb976642ec5f1567196ae0bfc5b8566b96ba446459556698dfe1be416f87c8a707089437f4a67a706299ab33c793176d434e8698beeaccb2ce438e8be2acb720442628264acb30e147a956578dfe2bf437c5617895230e4b0b452b8a5e14ac37c56518df614cc37f56178952011c37f518babd6462a672d6511741136e1c28ce4842f559426d8653104e085a968d2d12c2e105ab26c711167d5436a868b728a23137c288564b944604d497b4ec59d8a2b62b1dc55d25ed58e613482e2ac4f213c4828830ac470fcc7f456218e462d12b0dc2b10415585e16987f6ac23008c82c44f58e2e10fa26dd5651006209c26d84f4ac0355ac371850300f15796af28b6a93930bfc4e45223963e488c59155ef80ba1b92adec70f182555be6c0842caad71b9c15886e2a95f52bc5b95565903e0042aaec0d9064154161ae8cb0a9cf29a45598af718b950be5308aab15de3172967c50f0f15491602480450b6d46ee5b08b7b05fe2d845bd8b2720930d7473b4f83ad1a2fea0c0c2f504460992008c827042e18fc008904910324b3c0c091bb10463e0c5f28c05167a2c7c5c593f718053e0e7c18357248a539cab28fcf1446288451389351a363afca1796bb2ab9539e60c8e4f293f39c47e74f8380a239ec7c1964b2c9a527c5609666a93f3f3cb1c8a230c0e24d4b5951bba376527c2f6881106ae4914a8294e72acb599c5ca54e7a3760d5c92295051f9e55945118935285e539c2e98b10aa0b30645f68b270ba65592a4fd1bb280a3f3c51189352a0a20442dc9565293e4f6cab555659f9e288c49a8a271d7e288468d955d9c9e50bca1dc607287657b2a82d1bb06ae4914a028fcf144624d47278a271d7e288468d9505285f50bc5c35505a9ce403c3038b11287706ccb004e4facd22e4a0c0d2cf0302412440c8011104e085c33486650c7e33841c385b90bda014c63894051f9e393c5108d1b1fa25414ae34e4f9f9e28a444e8e4f17622c545de952b1701393e0298c711f9e288468d95c72a0a586ca1d8e4f16dd50ee7e78a271d7e288468d943aaa0b300c3848bf8a59f41240088827042e19a4332838324f616a440851bb967a2c7ca82837923754126413881910465a149679049162a0dbc5a7541f8c0e507aaa4c7f90fde0b5417c55478e122feaa9fc717169950c63039430aa631c8c5d455158eaa2d6aa87c10f1b0d3da653781111ed153063038b4928622c3aa5fc833106258343aa93be9c9f226c5108a271a363afc727943b8c0e0924345868d0e9614dc0d98ec3137d50c6b638dc4987b30f436f541f905e3714ab4875516ad4c5643792dca4af495c5b1525baa92548c427507b81b204c2816c3c51919403e8078b970ba62c4a807c5cf0bba2c52735cb7b1a1b37145a44181802206042f68e6b1015227e2e981b3113d32d626884cf0a0a156a584d63b171d060692c88271612004498a85ed19c2085410b863f1cf6202c1ab818110f50f061f9833c842b2e548668bbf2d7a2fba0c0ce7f281e288c4948181035f2e1c5d88b1b16aa0ebc6e14181a81e28a444e8a271d7e288449f8a232d46205c0d7818124b506bea4f8b15169e468c5c04181925239fc0c085d316222c3459083af205a15b418e4181830206bca6788d7000224d473f81b323321a4429d821507da4694686843115164acc65a421591ae000454983c11695060646b8001126a39fc5888b0d15062c3c59083ed075e3d447fb8e1b20f642ac816818101820854807540fa97e3f64a538850a62b206441382170c7e2c240298df710f64bf4406965d06ae4c54ac88a23144228a44948d1b113a53e4a4294e527bf32448868c48a7b72c541b18b68a5fb0e1c63852f3ad6e2dfa96bcbe317d21c6c5ce52a3a3562d3a584c011103221ec6848b08a4f749ec6504b09a4b2004458485ed1a8d2c261c28011104e085c33486651a8e16a40298b08a4f702446964b09a4da088c5848352a4db023c9b1525ba9c62c7c5ac918317154966aa3962717fd495e17f955c917b174c45e523790f6)) (q (ReplayFast.packedGroup 6 0xed41f6896f129e2884215842d246a06b462d496f876a2842081c42b085a0b9caca400d884625bc2ae90a50b3e040c0068492afef27fc5108851182e508c40357f5893211a42664cc580f21e0c662467b97ae42145ea46758cea207c33d57f3afe24dd42bc57f18aba2f02bf7cdab0d5d5fa638c8bdca6eb342c5ef446589321192889cf53044e2c121f4c2e707d243ba4f7c9ef0be6322e23a8aa893df03ac0398bab16525fa46a78b7d06c6322c198911303fa2d1c026858b0c0618d4938932f02ce2fbc2ee81b3155211bc37089ef1016032c43d80f3025e235c4da868d0d2618fc7fd85370b5e042c38b8c0526ea4da4b7587f299175fa4075807319155fa6bf78b7d07065fa45f057ef97c22ca42b48d6b01fa0d8c2f88bef036616e45d597e9070e2d1cbf6c04d2fe15fa640c957d0be22fbc2b48d6b165203ac197880d0dc221ecbf688e12fd23012918d2fd24615fb62c98bab0bba03ac0d997ed0dc634ec372846f168e07f44f78379009a5fbc5be80fd2fe304bc4698c4f1c5a3cc2bf7cd3b00e60e0c196816501960424b859375013a4d5437c57ed8ef23064bf686e12afa2f82bf6c0eb00ea516c5ca929307065fae1358b7cafd32eac69d9230afcb5f9c371809d05aa5f943f757e78dc63ee43fc97e5898e414abf1cbab2fc31ca45a357df902208561c28be1104e43341c38b6316fa2efc5948b95075e31945e88b6316fa0bfc5948bbf104e2e541d78dc3124a313c70d80f31ae6085247fc70d182d23ee4138be08917086c47d88ff1106022c2b186410916167abeecb632dbe2ca449a89511f79258e4b18fd8afb73f3c48294f8afb3085c5c252d5878a0bbc96a842aa5930f141f98dc51a6a4b2450d57d7862253e2beac81f17095f4e1b783f315b25f4649a8d34af972d947018b48af932e4460d8b5eaf8f21cc92f57398e322fea860d73921815f0e40f86650b4e59a2b9cd7cb2f8618fc40f97c90ca6195432c9739103230646058bbd179e584c44c8a23026a1c348a697c718055ce68e788192e715f2631f881f2f92206460c8c0b16f62fb45de88990ba2288c6b897cf900e0dac593417b82fa05ec19e57c9af8618fc40f88191832302c44c8a231ae22dec3938725168a2ea423a97c9185e0d7c1b58b0caf9b1c3460257cb90323042be4c8070e4a16e48d48ba8af8f120cb2b57c5944635c4954566f977e59bc5fd57c390324eeabe0c36316495efe10286e4a8230074a084cf19b0e023c67857bd9a762b3a8cdc9ff2551053e0bc814f23355eee58889c916955ee630e94732f6f080452b57b58eb21d6c45649eb803a006400d89eaa53f1d7c94f57b3836a10c2bd8cc9f06755ebe0f68322af5b0ed45a5550b970e542c5a54e87af024ef47434a8d951a2e02ab3d56714295eae1da88a3057620d293ac4992e0e49d2732c3070d763992bd4cbc316de2f9c58d8be3060e38b435d9232a24f2eb45c08b690962449cb50562f92ba168aaf9d62f1a51567e3be87f2a5474a8c5b45507abe62c542e88b1aa98f531cbd251afaa0e4faa1dfd1af2b3e0efabd3c1d704615e965d88b4f23462c52bd1c6e32ad64b3abd0c6bb2f3b0d7cbce579b915a37b4443979b01fe476abcfc137074942f685e8b32a72310349c88aed8032425206ed28b1a36338c2ae90072482114c44888ad11922bb419e8c6b01fe0372151c2a305015e7617f9296a493010401e9249153d5e6e45a8c5701fe00dabccc13303455e5e392872716614f0e11096509f673ecc5dc51f5aed62c52562d3c3158a47d45a15779803a5c2aba0d7352ef2303ab9ad7412e6a2e9a622cbb1188a2f8abcacb8717da2dbc5f38be30eaa4e5abc9cb8707ce2dbaba0c7192e815e4652b820100f15e3e1d88c5aaf1b2ddc38c8b7099e3457c678843eaf1700f4081578996f6554469457878c0e53e2bc2c70717115e0e5da870717655e0650e8b80a8432eec5db8bb328422ef2836d06d16755dfe5c4871f16fd5df6585866d16595c96b928becaef70e0c9a0573bae762e1ab1cc2e52c715de65d2871f17e95dde5d88e1917855dd615487f2a663089c99857738e0e376458e57719ffe201abb7c22f19f15db61b78c1a9c0f2e1c7038b10a64f0174993540da81a308c5af576b83660d8c00a576998222d741dd8b8e89e713e4279868aaecf302c35d8bf8aecb1264225576396b62d747c38b60aec31c34601575f8e3e2fc2baec9010dc55d6e7178958a5ff2ffc5c592ff16e5534ea6983a4aeb31ffc1d05757a0a61fcabaad74d0e261c543b58d3b16615d2e386974aaea70bdc0ff8266aea31c4c5a6574d8e0e5d42ba4d7492e995d3eba78bf12ea31c4c5cf574f8e0e1c7c5d052ff94ca2bcc97f8c02ae9b2ffcba5c71317495d26386872517415d1e5f68b9323462d82ba2c52b1bae1b8c7399600ae874d1c40357418e4a2e7ab9fce1717195cf65b3925d16615cee7928b6ea95b52b45c357398e4a2ea2b9bc4e100395cd638d8bf6ae6730245fb875518295cc638f8721166148169028b44ae5f06c4216572d88921be2b95c86910195c76b8e8c10a1d30bfc1e290e8ae53089c9b15149a292024ab93c36d161543a687481e4a28b49b457e91448b37285468d81350b363faab92cbc316de2e1c58d8e2d2e470ed45088932ae434264716571f8be63382b8ecb2316ee2fa45e58b8f04d7) (q (ReplayFast.packedGroup 6 0x45cc6d9810f212b06846964ea18df21ecc37f8afd0f621e3c6a68bc317de10e47508b6f070634ac1168e230fbe1b8ca549173089a2fb41c185b9178642540848f3b1a5a51dc5118e4b22fe2ec4675860327e2342a8bfc58528c945ce75a84690bed410608481471a5a032c9f880e50a1601e2750c6f90f622fbc62a8b390dfe08343c783f306c22c6c07e95e7109931564e887df1a751ce61068bc3066a008c2228499094630bc3719053167208c43bc878906c20adcb758bed1b5221a45f783f30e720d0407e8b1a8e732fbc1f9814d06c22e745e18aeb154e2974499893519c62544511931f113635547a48ffb188255f462d8bb12082157422a4439901621d46a78b6f10222c6c5e180fd1d062fbc1f983570f1e1f7c3f3884d144624d409a8c6b06821ffc106823f0dc61bfc24184451e7e168c23a93bc847f202c43a92f517da353c5b7881116362f0c07e8e8317de0fcc6708b3915d62a9c52e835717c63a843c787ab047e21345f38a2314421d5435d89351a36241c39c933718d656d470b815f09f210e41858c549d43202c43a92f51022353c74183571d413fd658d8bc301fa2fbc1f98aeb154e29749de8bb114e6254450a8a23263e226c6aa8f491ff6209c5c395f9076a183c0814ea196de2c6c5e180fd17de0fcc37d820d068224d4511889b1cd73fec683cbe317da208c4138be70eaa5c9211fc78f0f5621345f38a230eaa1aec4e389350dbe08fc1a04c7b8dca34bc0fe83292d3231ecb2b8019093e1ed4b75975698f7042c8cf85b098b32d3460d8b7e91971974356484185fe31ea41ec3c5257518ceb798a22896f39fc25b863f191e03cc42094f90c063a7436580cd0c6660bc683883c908328548b98a1a896f179c42080cd0b16180cbed412b98322fb45938b7b16c22e4c24591a4820f179c083858b0b1a142c23d8021088a3fd4088819f0b5d041e2f381070c7e4d3464780c51fe603b4222807508f5041e2f3881106ae021c7358107124a32b40958c1917da2c9c5bd8b6103660fcc750842c8257041c4948a15125a3afc6908925195a021c2f3881106ae39ac066812b17de2eac59485dd036612da095c0cd0bce20441ab8239290e54d4908889b189237145228ad3161e2dbc3b1860d18b24e52083c0870bce20441ab8eb3019a39ac501948710f61f3c02982390b26041c1e28bed164e2dec0d982ff07e60c7c21881db05ca0984106927d126a288c7504107ada60c7419182ff2ce20c140f48a8f16ce2c3c5b781b30bba3ef474283f707ea246c46588b5020e115c8bf812aa90f2d345868b55169206cc2ee889b1446289c46b8ebf096f04c425b86909cd703344a8894d125232b45018e6b214f226c5a44e6b819a25444948a0312aa3afc4a68cad129e346c85382ff2ce2213c5478a4515a62dec5b38b0f16de39ac90883f707ea06cc2ee8f950c16115c62e50a7819a25444948a03129a32b4750831c9f5b2094a944ea1878a226c5bd4a0396c62df47748c18908339fc4208951091624a45a4906716c921067e78a23125220f4a479486907b39fca4283c50639021e759883d010d18ce5b6848b929a32b44a889351f9e41c41e0408790823acc43185e710220e144388a03010e014c1ab8ce1303a49cc74e844d10323eb43198445094e11ec03a807701da3a8431f867901320bec130820d1036205c8538bef17f62ca45b18b7d181a2e540d98df109162542853ce7f2a72288c5148935113a49f4c1646338b6616bc0cf86329f5b094c4e98fad08f5274e03a807701da007c10548419d66179c853847708de210474e89d3040207dc03c80e714dd274e41d86e4908318d442089d29407179c40883851d66280c853847521fe20f474e940fb03e4b328d7d4833066288c5149173926a2274c1750a79d6649cc31a884122e531ee1d790a71be1280e2f38ce110220e14759886306ae21c4c0e9831191e18fc40b881b30164f447e792231406289c51480cd0232046c75f889d0b16395430191af0d1a31ea501d40f1452227472a91af1406488ca078a23125239fcc11582db05a2dbac17ce7f305d60c607985e719c220441c283571d6621c4431981d102e206cc05ce7f3016520cc1898339d9e529c4265831944628a449a889d305f60a41e0982d96922c3c8d28b64b0172fbc5b18b7d172a433470d8d77301560a65aa982916dd60ae98b8b5d23562ddac14c3f32355609e426982587e62db2c11c36f20cd608681e91a2a1ff179c87f8c8eb03f026c0cf8901269918ce96681110b160084319847ab03b21bc75954dd8b1a3fcc0628021191e53742d9448b98261d3435d83570e32305c1c28b7d05fe08e459486cd026a24d446b89c7160e2b0c53c87050dbe30140f0940b197a17cc4388bef010e2f4407e85c72ed6448419f91db019e122a043c945192e3bec062810b010e19e47f8853504b24e72c0dc71f182d606610b8be0b02f0f141d78c1910362e520ddc191037560564f79813840a01e2c08c86f2fca514440682a904b60be2c07c023301b074c814580ba3462ca2c04c1db0645601e4948bbf1b860c04c02c8fb1729600e6ba82eb01aa316a910c569244235aac00d00f173a175c58d514f878a453abffcb7d272e2e52bfecb6b272e2e0abfdc4bd08f212a42c2923e815f18046db8143015e08acb4c57f98892565629584e49423) (ReplayFast.packedGroup 6 0x609a057c0af004607f437281d70df21f7c405829f0bea17c4644429f83ae1be43d880af2d5a0e0c01181fd0dca1f7c4cf880b0b721de43b5878f0ef6565452b874b06ae51b437395891d421ce414f8a11019a031c62a8cdd0c7e18047fc4cdd9096288c51088d71a3609245b491f5175931565bd83f327aa3374b034a118662516c1d69781306628845148d1b113a09242d3499f9d66342464447398b0a27bc198945b30660eb45108a291a36227439c41d78906267c43a81d6933f02bc0fe86e72b1236e4011880b097a32247599357095210e63d9937283af02bc0fe86e50ef61de43a596ad07060d5c52b946d1b72008c43488090fbe1bec10681d708722b540758e9c887351b421c80eb0b151ce641885a688731b9c22695891912047414f843916722dbc7fa8bec88734ef421c882728b604f49ba8ffb019a0f4c1f2884f1446289c72588d7026a3afc2bf96ed23ea3b4221cd3bd2f0210e49fd87391fee2dec9858b0e8e7324cc49a8d1b144609249ea8fce853f113460c8bef177e433c47d86071d0d02be0578021053e21d48bf87391a9e267c37c91dd094a17da4cfc29f10ea02bc3ef91728e7302bc62a84a5015e31542228c2f053e1b8c3ef86fb041a1d2c437886909064be48bf88750d9a0c449b6881106ae267c41387391c3a536c5084739853e02bc62a84450dc61f7c37d88750e722dba508cb7b14222f3aa6dd7810c0e09249ca93b39e76285262ac6f918aa49a29b6c29f10ea02bc97c917f0bed4cfebf88baea5f311a424c8c2f24d145fe14f80af1bf228cc23780790dc62aa407588092043163c02e832c853f02bc69589d1101620346d892690b72120c222849909461b9c37183290f121dec14f85f10b1e55f482986031b524dcc3c787b1302a3fec4258a23144e04d475f8ed1155a1692768cb171cae2f0a14fc0af13a234ac934880d088a1b9c37187890ef21d2c1928329062e128c22484990906202c6d885f7053e1bec3d887b50fc25de40db917f105204f40ba860320422eac60c8b7d17a2433c5948ed11e8940863c79020a2ff1874a6d502190522db45ef813d07e655fc0ba429f815e274469592690932202c6d885f7101a111437386e30f121de43a583250652076c18b848306ae16e43668311041a08c437b82dd1b525ba435086ab10c205d4099829f104e267e5f08bc116da2ebc59b8b9b16325fc41f9899e853f0a7c70ecbab25722df45e890cf165243344cf4a1197522c9c5a28bbd291e15744cf429fa082387414f8f3b1282288cc198fcf10923dc47fb8f511272257450885a301fa0ed45934a118aba4e5c5de429f951e29145698b6916ea2cb45bd8b0f16ca183c1da88311422286c175826d053d38768108b6916f62c3c5b295e5290e0ed49fd8a151436392c09a889d1c3238742d150219e76285451198331f9e21247b88ff7127225748109487164d4106bfe8bcea04303f42d1855d105e2ef27b8cb1116fe2e0c59793e3133d3cee49a813508262c445bf8b8327c63d12209d3fb1fed02beac480af082634ac40592691ee217cc2fa84bd20423cea7b8d357095236a411896509e775a64ac484131a5649a4241880d06ae202c2dc80af1bf217dc766807901ca12f424e84c1062e1b9c37183250e9636a400c823126e604ec67c878f22fe03cc0ce81911ee205d4414860325f24e54a3b8a23126a40c421c8b869b535bac6d44a4f83662c522d3cb27168a57145c9443997062e045278b92882721d4434886f015e5a64ac48df90826026c04c85a700ea04ec8bf80f3033a067c08482310df61bfc3c787ab0fbe58f425482810dc623841e984bd2f0220a421c88111b6e0d5c301939525f251dc5118935026a40c46e68b828b4f104c04c809b10d221bc05796992b1237e43c480790dc611cc28084a91a9a1bfc1188f3b208220a2209c0af2d3256246fc84e30b4e104c3c480790dc611cca0b8f3f212b027417c45a78df659443da801889c71be43d9965688275a64072807510d221bc05795890dee104c1c18231022e027472c80cb0282050c27188290ed61d22209c6f701ca01d4434886f2b1237e4408832d2536059498680cb0826047408b82dd267d104e25493b1013a14ac30082f910521dac79f40afad3234bc20985a72cae0064b5b8afd093e5bac72c90950e961de43c4876b0ef60394aca8c9d202a21a405788090b560cb40b280ca815f3274072849f15fa2304106881106ae4db407983a90b5a0f4c41493b3015e180c9ca92f907e60d044998939126a346c69089512b76579c5c38b8104922e4aaf3d487157e2ea45938bed201e0004b6a5487876a20d297ccc191e662fbc59490cd25f150e6c198a23126a38329cacb6f16fa2dec58796cb16c90f4e1e983aaa6db032c2d881430cf142563f987f110ea414a2d3cd2f2b1237e404c810b05f2425463d917f1b3e414c9b64413ad321bec37f878f0f621ed49b4810b194231ec8bf87890dc6169c2268412a2ff04eca1c4c7b8cbe17ac2d845a78dc6127c69795891bf2414caa4886f0b4e31ec40845a78216179c40485a708f201d40de81a3028a260a209c10b07ca104420981a10332206c41385b1019616e42f59375019a0e4c8bf8f30a33f01a4098517f909a288c725857f175d425608586f7046242549d251738dc61ed43d98d3b088a007437f82311a9e)))) (q (q (ReplayFast.packedGroup 6 0x26ec68d889d105e49042188763057e440a53ec5371cfa41da27bca231442289c5148e4b1a363afc44e888d1d8220bc34686932bb210c427b8dd30c8e19246f68aa314fa2cda55ece87004e02bc06e88271f0a208c8038a15144657b4a448b0314ea2afc5a28b7b177a30645c98abd1136174c31f96d51fce571a803c935200e2c9c5a28b7b17f22e4c1b18413041a3264a985007926a392c8668ff5217e3f445c48a4916ca2e545498ad7165e2c4456093370366174c5078a1b195a22747c78d5521de10b498f82e70792440c86e8561200d42fe85f8b7d2be62ca285fc9350b26433456083b51a524e54b658dbf141e0c1c8188a83158e32b46638e8f0312355485f4ff5962a2efc9ed96cb17013e1641390cd1d0e009c05794e51f0a24d47fa8f73129e0ed468d8823297d3fd601380af01ba2d145bd8bf9157a3fdc1068c990e4656327c2d0cd12a2288c7b98b7b177a30645938b4507d22afc53a8b030b4e3e3c1d88d5522f13dce303952b16293a1e01380af01ba164c52e8aa715d62fbc59c8b1b16de2ec45f18bed06c60fcc7438827170e0c1c1da8f3b0c1e3dcc4a0895114460e8498f8fcf1aaa06140814f7396de2c6c1b18be3126a5cec1068c991ee31c8c5ce4f3b96de0c1c1b18a1d1d1e53f450a8521126a4acc7c895da9d0f009c5e94c4597623114c008576943b57e4159cf0f104a2f9a06ec027143a2c6c50e8b170566209c40d8a1d16522db40139375015e4cfc18888db07e6288c5108a291c9624d444e93bd15062b1c51c8b15163a2c9c5608ceb01ba15e26cbcbb31e1e2eda50ec2b3104e02bc40d802726ea4cfc7fd8a1d195f4ef40d9868d136232b46578bd111362daa657c1b3277a1a344d88cad1366346c4da8e4b217626545478a4515a62da45be8b7b1a3e401c92095c11b45287601382b30d4b209c5e942b3804e02bc15986a51032388c1ab8963963243345c293bd1ff61aac5e88b6b060e1a7c44d90ad14461eac49a97b08d5719b45b646a5815e009c15997810d561a945948b11162e489459346ab815e009c1598b3916de2fb45c397a915821eac7fa46a5af024ef486686a521761aac60c8b7d172a181c707830724ee253a355d7810c86368c5118a21026a346c28a92f72f111a965e794cd17a22e0c56096ca856743340eb95e51b2e4cfc9f1881928e218c41598367143a181cb654631978615745d842b3a8e24f8caf281d70ffe0acc5d696b317660ed41b085650c86288c5108a291d263a3c4b18935127e22743aa87650c1a4cdc85883a0856751c49f181d70ffe15742b0860715c62a7caff94fd1d1e0d8450a86470c9224d48064027815e21d44e8880b0bea009c077c819133d009e64e88751a5627440778023056649a4241880d06ae202c2f885f5015e009c3d586fb041a08c4b7587f10e96208c4128b6d219a554c79d8f71142a4c8a21ccaad0b45009e43a8d2b13a203bc01182b3101617d4057802729290ace43a87b10df608c416e8da92dd221820ebd0cf103e4cfa013c0af10ea202c2fa89d11a563dcc43a880b0be234ac4e880ef004649a40138827193a02bc2fa9553108e1044251844900420454406835705661e3c3da801d0d4a04cc8ee81d68567211c866926909061bec10682311e763dc4b758a15076a1fc43a58830804f327443a8d2b108e02bc40585f108722744077802324d2120c010880d06ae17d4aa980270c621e3c37d820d04625bac7c287f10e9648ecab691dd1ee64ecc4184027815e21d464e8d2b13a2202c2fa85f101de008c21c843500423dcc013878f0df608c4b758f850fe21e3491d82b329fd009e2dc933f2aa62ebc5ea8b9b004e2884657402788b235e467192ab08aa4eb43088aa315ce2cdc66e80270dbd10e607788751a5627440119269094632740108115101a202c2f885f5015e0c9419482092cda0ac43f887f90f1e1ec43da87ab2dd21a84355801d108a3a1c21c52e18e462cda318c63116e21aec5ba4631a15a1ff41f9884d144624d4b1b8ad90d762c7221cc411034604cc21c97670c6247761da829e887310e431891f523ba52528fad2e116f5477614f83b5164e2f3c8b9c55d2c6518c63188f7288732ef45b48bbf17020ed40eb40ef90ea202c2fa89d1193a10e40778f0110ea34ac4e88c9d101617d4934843989524d5c04e84389d0f209c4cf40ef90ea34ac4e880ef24d118c6a4a81d783ae2884c1941d79a3624fc7a8917e81df353443a880d06ae202c2f889d11a563274057801f022a1be437f878f0f621ecc57e820d03ae18c47438659104e10440778331075a4ffcaca86a5026645cc866d0cd27f6529a8b9d17323ba2df45bd8ee316c9477675089331a3624fcb05917f97125cfc5c951739c3a3f5c7508935144660ca352c6590c021a940d14fd79fd22dea750cff728d60d02077c0c701de05a40d14e87815e21d440589d10bea267a70ecfd7183133765ea8bdf0eaa2f6262acaad178128465d4845917f1267e5ea8739a0ee2cda318c63106620f5c00985532a9118c619380ef02e221120ebc7b10f1e21d44068357101617c42fa85b913a234ac64e80af0fc2075c40d88df0c6206dc359863f0e722df45e890cf165219b45ca4739853e4fec4298a23126a104c7b9429f9d1a2e220ebc74b003e48eca7f83ad05660f841c988271e62554c4188a0f195a) (ReplayFast.packedGroup 6 0x5c5468384d5109a288c5108a2911ae346c44e89711e1e527239fcd530bce12a453f85b92d3240a4533822d301e0cbc41381151ec20cac06680eb082243341d68d07037a3e1409090070c7e5e620a4ca7f0bce354c0a486fb0df2597c9d884a90656026c19788271402160c30041498bce008c37c86fb088a128c39f867514fe583c2c188270292180239fca7f0bce026411888df0b06583a152c8110bce354c1528609ae5a14ac51f42a5815e2044711972b004e1eac15244d596fa3a1c5e842a58f1e354c54884d52c1e03344138a6281bb009c05786030186353c1c1972b1c4603746a985e70c1229fc39f809b054a209c41188df09aa011c3c78a631bae3d0a531d4950bce16e453140478df61be41168449008d298ea3b8a23144228a446b88b7113a52744b88c8317c62c7459d91cb171125c65938b4517da38ec5d448dfaa2e4fc469642a581860e0c05780dd0c1229fc39f8d4f0bce354c711972b004e3fec5e08be111be2c14203822d008e29dc07588291a9a1eac53184490e923a9444a82a50655237e6a785b907064834696822d01e629dc066883911a632b402d884b1eee169241ccb19166e0de47a0473f81860e0c05780dd0c1229fc6a785e7022649ec1a887b3045a5bd40234609ae0e030a06ec02701860e0c7119375104e5cac6a780af2226182406e85a90cd22a141a84609804e180c06183831c464dd44138983222602bc30088230a5618241a8822d26b60084aca8077185118261c180af018a5bc4116819d2419031653b80c526b503761c18fcb1e724834696822d2ce600847e440c3804e02bc061838720fe338471180dd0bce4dd4120882729ca182439f96d1141e286c656889d1f9a3dcc5f7473fa77e4dd441394e50b26180c31f89830c02208c26a960d1fa21aec3aa8a171436275444e8c830e7e3dcc2908271154e2bacae597948c13009c06183871c46338406e85e704824dd441394e5060e41fc86685ed00a62c0c53a8abf164e2fb45de8c1906c606cc302860911be21347c7878f0df6083419d89351072436a46fca23145224d444e8f231eca10c241cc95114463f4c42683b12b250906aa88b7a81bb030c83f83871c46009c0578d0701ba2dac5be8b7b0c862db44138b651d26208c7eb40dd815e009c061907f070e388c68380dd19c216e441c8241104e2c6241cc8271781090612088fa8eff30649ea877f11350376057802701860e1c7118d0719c216e41c38e2320fe02bc06e8c1917a22ca4193c26b1729037606e8b17163a2c9c58886431d262c643aa913481bb03745c182418c86038e3bf88da81bb0d8c06e8bc5179e4c2c57a8bc081bb236c7388e2c818702bc06e80c31d06207c4018dd525c22f52061c60301ba0c9c01380af01c620441ab8f7101862c9c5a28b7b048236c474e927301d203ac53789451b722a446978c6f22a62f7a120cc1903660fcc9ea8bcf12e2171c07e8da3129a234c5118431025e24d412083408187180c06e80e31ee2009c8bc80c31ff62f845b68bc11632609442785c70eff288c49a81351ef1030e30180dd01c63dc4306860b22f2030c40892811016009c19380af0b161624066846708e2208caca8827219a1414241877f21ba04cc300863f244a47742e388df16fa20e479848df9f9e237c51191f5026a3faa8eecb2923ba2c42912cbd1170647761da88dea1bb1dfc8669007244a190c46f90dd23ba0ed4588522597921d54bfe51dd9b46190c51188df11ae5dac8fa50dd8d02237c41683b52ffa171c588477f963a2f142e397148a0b1be43f284d081873dc440883570ad20c44061858b0b121414074877f2d3114162c580cd10220d5c1938027015e008c6dc9029041a209c2828b1d173e2f142e597148a0b162451d847b00ee141417c87f30f1e1eac41390cd292a60cc5118a21145224d468d889d1d4243748fa8e1681872f845b68bc11632171c06151798c06037407180af1b623a7493980e901d629bc4a28a911a5e5bc44cf9153904e19a4a2350dda93a433e4138bd89ee3009c0578b3917c608fc74e80e9128a3dc2071c0270c06037419380af0b72179c2f98f6101c6179c68340e38be616e42b480e316fa2d1c6b58b291756488456081b32fd9038e2f38ac101c62dac5968b0f16da190c9fb882716c9038e305860d0be6179c2dc85690622454c061c3f311b6190c5118a271452235c49a81351d7e22740008f171ef22c2c5418b13266e4c7c8d988ad1bda231c4438e2f01c60c2c07f911f01853de67bc8ad89ec32c9c5a28bed16f630649ea8bcf17520fcc0d98363009a03f44b88f60a17f3fec39c5077804640a2683cd0717a5401e70e97fe9f0b179c2dc856910061ce44138823219a5c5446f8b7d1ad63a1e59488391729237e427962714521d5444e949c8e732f845b68b19304a0d8c39c483f87e6589a3c0c0230eff11149344327815e388c97a886f0be61dfc1eb8327107e004caa485050b1d1dfe43788450f02237c3bf80eb0b1e2214011847a8e7316e46ea8be117822c6459b8aad009a25c40d98f6081bb009c0578e8701ba29f440c92f517aa17b439c4e87903e20549ba4abd903e2f4a077c0dd14fa4bd42f680af01dd29f606e8e87157a2f7c5f08b191582009c9ba80af16da01445d783f30366174c27b8d55109a2a8c52c8bd515ce2cdc53e86931366)) (q (ReplayFast.packedGroup 6 0x3b3c1d387ff1442310449f8271073d0f464c48993195a2274626842f07a22dea4a1cb930b720eb419680cd0afe26244c98cad11ba31344b8911316f50a4e59381b31726523c5d48abf14ea2c0c32386490b721e8c20f8c4112360e9c6ab857f0a7a263c4c98c6d11ba22744b88239052610bc3abc3b32f1d0a4e178829705261b7a1d3cd59164e06cc5c9948f157e29d458185b9019a034406b8137074e15dcb4b8993060e22741968b7b075a444c2d343a792be1ffc2af90e304e60e9c4a18ebf0d2614f462d84d907621d5a4bdc0af1c46052406e8209064e208ca448a0f195a2854725972b004e204403580470bda014c318897b16222dfc5c481b31db603345359833109a0f946968f53241a37040624a6b909238944198a1b113a10bc21682e506c60de45b28dbd165d25ee7118209015e009c06e88112e56052403580470c8e192419385ed00a618c42dc8d2907da0ed450a8a0f1432392c6568cc71d7e57643528a83163a2c4c22c85770afe3b3c3ff85610742420c1cf46a5815e388c0a480dd1a52286c44e8a191d7e283c6568a151c96271c1da83ed2e560824013881100d6011c2f680530c6216e40d991cb1c1e1a4c217853705ca1a940778b7116ce099c22c81db0aee3b3c3fd878f1d5e1b7a352cdbd16622cec76d8ecf019a1e3c53b822d0df518c65df8bbd17023fd458a8d2907da0ed4b6581b314360de444e8b33085e0f461138f5c864f02bc01380dd10225cac711814900d6082402383272aea2efa193ce232e56009c03593d5015e037440881490412011c2fb83d10c862e546948d1b142a24cc725832687a3009c40881491c465cac03593d5015e0374104804717a22e0c58b96cb06c60de45b5970716690c9e057802701ba2044b958e23029201ac10480470c7e16e4321897b1c322ca45ca844d019a06cc7168b7d0c620cbc4c1832d0d264ffc157930d0a6e444c30092752d46208c27240478c7e16e45f78bed2bf22e1c50a8a0f076a392c49a8cad198e2f4c1938bc32eee0334767878f054a0cbc4c1832d055e4c34889860114ee007c02343279c960fb45d88aeb154e17b462287fb0ffe3b3c6aa839f058a364a104c06b0292388cb95881101ba009c05788271ff617b44128cdd17be20bc50a89c71c962ebc5cd8bd516322f6476d84590d76033471386de80d702bc7118149102216e406e802700d62ec45de8b1503661a344d98d1b1a52365c4128b8080d7388c408972b01ba009c535806b17de556c01386a480d7009c06e88112e56388c53585b900d62ca40d9868d1366346c694980480d7009c06e88112e56388c53585b900d6338c72589b3142a20bca1d80af1c460c9a035c02701ba2044b958e23029201ac53585b904120f4441397f3019a0cb41d68e991da10f467478b82841302bc01380dd10225cac711814914d616e42f683d10afe08240668a211a36389441943d187a2209c5cd845917a90f461e8845916263b84ae343d1963a3b84a3042098afe033442783e504123f3c6968f53241a2a946e0935a84130f94413832d065e60941e88f5311b60822535c5b917da306459381b30d1a26c46568fd9147f2e4c39cc82717bd0c9e413882519b90ace3528b8680d7164c0578e23029220442dc972b01ba009c193806b0e722dbc5f78bb11d1e2e1c46d82b3142a392c09a9777214a03340798d9b14ed0ace01380af17c603741594739815e009c06e972b1c4620442dc8149064e164c39c95e5195e2c3a39cc0af004e0374b958e23102216e40a4832700d6164c2fb86310d1a06cc5948b151d1e2c4446d873926d6089c68784db080e4ccc6c348db845a1dfe582834c8e73031453b8d2d019a0f946304631829202bcb9580dd1366346c694863117f61b465ca8f0f104a3032318c9b1195a26cc68d88331b460eb41f2832b1ea6483469681d3018901ae2c98b2717da2dec5de81b30d1a26d472581351c3201ac8a680cd01e6120c197832d1b36390c53543278b260cd485d83270efe2c9a193c3270c622ca472d8bbe8c630cd439c80e31e06236c7258b15144225ec2ae86d118e50c9e2c98bef16362ec4318964b1135052640885b91c465cac06e8027015e179c0a4832716de2f8c5f78b1b17da2f0c1f980fd06c639ac781889b0eaa288c5f387ab14e50c9e0a488110bce388cb9580dd004e28fc7fd93d5064e2f445b5913706c6298eb65882717050c9e3218b7d165223ec1934a3f829220442f385b91c465cac06e8027147e28045318b7d165206cc34689b51366235c68d976b1c6620ca500ca01164d298e01380dd2e5620442dc85e7029228fc0578a630d1a29fc5108d1b1a5206cc5888b1d1e1e2094b1a4a7f9f9e368c413982494c7037405789b31362346c6568fcf2a6a368c7878fac947f2f445b58ed11073366444d4149ae0e009c0a48bd3100602bc01380dd10225cac6a985e702921cfc7fd85b9292a20e434681b3163120e64da89b111ae32b442783e5241a34b411680f314ee033441c473fa17e2f4a39cc9b514461a3446d81b3161d13567fd85b91f9e288c51389351d7e3b4439c82a596de2c6c7168b8682932044711972b01ba009c05782a502921e3c3d987b50f561cfc01184d5003928063bf8b7a91bf43345f78b7d18322f445948b9515825c5a26aca7f0bce354c2dc8a77019a160c41388df219a) (q (ReplayFast.packedGroup 6 0x1c1c389870d15e926e658281cd0b72006c00e80190092010c61480250e0a1c3c4dc89e1196a133c268847513f226fc2e089fb2dd2558a614c5b90036007400c80490086361c61489e1188a314c6528c2913c216e400d801d0032012402184d10aaa27cc4fd85c7137d311661489e10b72006c00e80190092010c268855513e6133c5828d8708ea3a0c10b89f90cf216ec2da89fa985316e440589bf10ea17744f94b058032023c00d801d2d1d2bd6a0889b913c2133c26884750aaa27e42e889f2956b007400d8019100e30c41bd837119e227da542c78f0e0129fe2f791d494fb158c3638958928b49144fd4839870e011a095c45707e610b421882950fb6150434890e10d25030e0618bdf104e5a1467080c317be209cb42821714fa48da061cbed140204ac4a28a77102220e4061858a94ef21ec759412b9022202c095887a94d70aac130494597da28049ec85e723525b1241ccbed1402179c4088b270c0630645bd812b14ee01441c48db10b1a02bc285847b1df639f431f853710723f6a095c357070e04ac53585f117da25145004a7781860e1c1ab812b8bce3274741873916f62d8417f812a94d73a0c4058a0110ea2fb2061c0c301d20e22061c0c3128b207c5ef40c398322d141ab8b27019a2c0c55f8a750712030c0138bed140206cc4a28ba90bba013409888d72daa28fa500c67f179e2c9c2e38a008c7717a46bf417382e618ea531cbbf0c0e3062149d01505264dca50ecda92dd61ed47944a118b5a067cb2b498fadca595c0cf85b293172eac33f92f3104e2e6a4bdc81f1735031611680c492bf011c1c180ee8da31c6c5ed46a592be2f543688bd713162f6c38d86a512f5262e40d806b17bd1b46368870912f739ec5cd495f87263cc440d8825104256245ec8b3700a2257c5ed87290e222e6c5eb8971893e39f46cf85292cd1257e59b8bdf163202bc64e8bd717a61c5c1bc81b3173617b48d48d4f175e4dd4c1285d3128713dc52948dfa60a3fba442c6f925961bfa352c7190e3a1a92368c7070e161a965ee8387166d1a3e61a84a5044e59446d391572d323d3c89e950e8cdb2e0c75089351446368a108cb7d17a22efc5948b950b8219b20b6d2e501363fc435686b502da06e20f5cded242e0fbc17f8309068208440f5463195ce207c58345a78c8614165be84d5903e2db2193c6f9094a367c56a81d304a65c22138c5f1240108fe4138b6c80d7009c035823f157a2fba11fc06b1056011c1c38383004e08fc31f832704e2164c1d3c3a707a30e4c79843a796fa2e5418388de864f011c1c38383004e21a474187b110c23544410840f2d6e02649b984c1202a0a4e2ab807705f109c611f863f00d620ac0238387070602bc53e8b4717a23bec6c6423f80d6011c94080dd015e08fc149827117f62f440d983271366346c69486d0864f1a3434785dd0a6e39f45d5427185260374057881f04e22f5440e8f0f17b109c674185b91dc108fe035823f04e10a4e03582719652207c58c423f8b8e01ac023838301ba02bc0d9868d1366346c694823f16fa20845b2423f9366346c4da81350b8e20ac7f58483105e3534104ce1d0293207c66e406b9056011c1c3838301ba02bc4238a7d00d60824138823f02922f1458e8b7101c7171c071427186ae18fc3218efb1782298c58b41498412011c1c180dd047e05245878b6b0366171c34689b31362346c6568f0f04e105264238047070608fc1048387105629f4035835701ba009c77f88331e1e0eb41388a23144e235c49a8ebf064e1eac37d820d0292433475041498be6202c023928107060d5c01380af05260522193d63517922ad45904293803e03a4413858d0b16221428580730c71052637d85050932597c19880cd104a0522138cfcf104a54ba11fc047070e0e0c415884714fa01ac94080271cfa3bec24f8c97128a152c0cf8e9f28ad08260238387070620ac4238a7d00d617cc06e8027015e2f8c5b7823f143a3bec507863f195a226a035c02700d6209c5e980af01ba011c1c183871056211c53e806b104e0d5c013882516322db4423882b17362cdc66e85dd036601344178f03142a18fc7fd88d72b62323a0a4cbc91642171cb04406b808e0e1c1c1882b108e29f41ab80dd004e02bc866806b029209c45078a19143608246568ebf113a2c445bf8ad7152629245b28b2f0bba06cc877931f0d26115c42682bf0a7a440a138c0dd015e208ca444209908e43345078a1b1a3632b444e8da31316082458b913719fe2c3a104c847219a45920a4cbe32bf22e1c58d8a151e7624d4152406b908e011c1c190cd10560d5c06e8027015e01ac0a482092bf22e1c5b78d1b22c1082658c96cb1709052642390cd10563fec7e78a23144228a468d889d10665224af695fd2bf647d43d585cb01fa29ca035c047070e0e0c4238a7d01ba009c40185e709a9011e013972b1c4601ac10480471ff62f7c5f08b190d4a2e12023c0af004e0374408972b1c4605240358209008e0c9c2f680530c62208c1388e1d181a2fec60c8b29175659bc5ca94870d7628544e38e4b0dbe3b6c0ed8e1e84e30c9c41180dd2e56388c0a480af0412009c408806b008e17b402986310f9e1924323897b17f22c9c5d48a112ece302ca478b9303660a4c4a1827113260f4444e85a684e32e4ca478b27157e2c0c2dc8edb0aee) (ReplayFast.packedGroup 6 0x16bc43c85b90bda004482c94052aa620bc50a8a0f1c96235c6568da114a654ea008c50325260ac403c878d0dc216ac01084e92afa00422d5c6e307065ab410190dd257e08146a78d2b0226024c2f385ab089620ec3a38f6d10d2085c3528828a1bb0e0c95f8099033a08cc90650bf8f4e0fec42650bb904645a43a450a5a6c602648a249e188ea4cf20f9c1f313c252e2841c09f04c1405e24c900788ce132a7fad57118293fc659185cd17953f8e1158fe30df53f2e2528fc98b5e196c7d6c5b3142216ba7c2d0fb179a2c942e58ba69e773b9c2dc8f3b146637e403c91a91e82398a79dcee70b7246a47318f411eca081437385b91dce46a47c28e631e823d94102807708de3d0c7ae82a7252603a40498f3b03b13e162dc8ee72352398c7b9cf411eca08147b8cd390dc93d96938935e9ec3197c2d881910d5d3d762c5932726413d0e37286e3040a11dc03c4f4181d618b42c54f3b845a08841c74f399fc6555c3e485330b5d3ca6594879316413c8e59185d917713c4ea8394989dcf3b9ca338f0f8b72263e4c785ae9e072ca4b138b269dff5b94b2b4ee7a8ce127c770d5af164a2eec2eb8ba69da7568c6094eaf905e3062752c22103b13a7e37d96510f9117f62db85b1093e17f221cc793181d02569218bd48127024c04a409780b610e204ac097012a0062743c9ff1a3620bc5ef476f8f5601dc3b787f309fe3a1a74cd72308253a1e4128e3b0e9139ae38f8baa9c7722548a14e33844e450a358c7b50f6600622fdc6b30d6215542fd4e279bd216da712d3f5154116665a48b4b1cfe166448a47bd8f7a047270fcbd11c33207c5e049d98d7620745904963a67e211c7fd93bd13b23c4c1888fcf144628a448b889d0d7260b42b395eb12c537065c58b731c5a2c7a6cbcda7103e361c5ed4d93903e2f6a6c3d1b917a935fe40f8bdc9aaf19bc338849f25ce00626a8cccf1f99341e1c189d899e32e0c1838b6a946f232c67d865d0c5a043c51b4cd19b3e127c3c78fb4995f21b432e88608b3332b46278fcd0b3240c2652c78f2f613256255890118ff00847f94c6f8ef234ea634c1d30461314e0f0800b002e0c6c0ad9016960b102c206933100312bd66d3868f044e30d463f819d06a12bb601e803f1cc22a3a165c84b0596213a570c21716d92ad65be91f5219a4b64c194a6f9aa611d465e928109a61a9c7b34a678b9a201a4fdcb3f070a2dd24fcc7d3086527de3828bd693eb103400c49f3a3a62cda4f5c8712d7d27665e28c95171126fe04e841693432f6c5ea899d8e362e6a4cac3830659261e1c18b7c9297171c4ca49458e0a2f522b3cb1f180a2f1c5da8b7302722f9221fc5e7093e3bec1a9cff119690b3e602881f17ad07360d985dd0d25006600c8b050399023e3ad83cb1061012630780398eb220ba00ed29f18b5006600c843f004a1c542b3401b8bde48b200cc9f5003a006c00c8d87011e261c01c4043934213f46f6861305364c0a01cc01d0036006401c82cf129600942b380431ae226fc63784f5108e01241a9841689eb0dc469a4353847233c2024c0250ace26fc6378945009207343d3804313fa32b46aa884f1412227462789ff127e13d44dc801d003600644a582cf00720d4c4ec836513d6267418383b5080210b41d0821d13ee053a4f5c9f3104a27aa4fbc05b189e31ac07e87ff06160c2457085a286a726fc63780431ae2007400d801912960b3c01c8d87011e0d4c1ab83811a6a457a4f9c04313fa32b44f98a53009207324f9c01d003600646c3808f130d26fe00e801b003226fc1f692c6937f010c4fe8cad00920734529881713d5012602189fd195a006c00e80190092023c769870089eb00942b389b9156a27f465684f5137d27861508260937f007400d80191b0e023c44d884f19a227da4c3c3e507e60d544fb44f5803a006c00c84f4928b00942b389b919aa2ad227ac63f0c862512021c0250ace26e455a40259b0e261c8af927b0036006400e84f5004a0124021843f110a2782021c98722be13d400e801b0032010c1c3926c935b213481e92b6930f31a49bd801b0032007427a80251b0e023c4df843f130e27dc4d689f31dce0d524f9c9f706da00941778a29113a431c4ce835507ca4adc95849e18e2207324dfc9f313b2261e634937b0036006400e84f5004a26b44df8c6926f60fcc4f089fb003a006c00c876d126a288c62692f1130d27ce1c28aec93c3006c00c801d14de299a2dac9f9101513d600e801b003213d453785b489eb006c00e80190092010c27a89e1188a27cc62989d913f62bd49a2937b01c626fa2dac4f513c2006c00e80190092010c6228d87011e32642f682170b6a3a0c33c49f598d24dea09cc0fd0272373227ac9bf0036007400c804909c6073457a8a6f13f613d400e801b003227d4634937b15ea314c4ec801d003600644a582cf0072038c4f988750be2204c1c3915f18db0bfcbe940e38c86038a629caf518a6318643a8cd298a731a44df89f30366006400d801d15ea29bc4fd8d87011e32848af836f26f6314c4fad31913e929be2f38a6e98a70d541f28da3207a4e1a57acaf50036007400c804909c5299e00d801d003201245338af4988b17d49164aed803a006c5764c2987e60d6417f914e95eb085c4b049f98d3a13424dcc5b90036007400c804900862c140e689b90ace))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e46c1893f00ea03c45c280cb1a0e04cca168b4e9c7f317c6c18baf1a0f2c645a982b116d9317e499894f19de57ac93e8be096034e6caab499f90ea17ac0138389102521be58885dd170d1cfe58e8b0b145a2c32374d3ef27210f6e1f3915e842321bc40a88191036203440583570422179c2f883db25ba27449968ffb0c5e3f3c5118a29126a2274556982e8c5f43345c18bc3162e2d445b5982111350f6e40c881510de202c10885e70be2203440183db07061cfa1edc86f101608442f883da8acf600c62043db903620649b6421190de20541ed82110ace27444af8f1c8acf21bc40585670bd6084440d8819102a0f6c317899e8d5728b46c491a48c5f4b7458c90cd16a62ebc5e991831709159e108886f101a0d5c40d881507b6159c3178b6317a204245948bbf2cde605c917462f8ace206499f886f101a0d5c40b881b07b618bc96e8e7f16a642043558bad170642b406c83af122a317a355d33f17b22db45c2906312664dec4ac462f87b6206c1088819267e159c14f88171c7e18bc5cf8b4d172e1aec775462f87b620645ea83db103621bc40683570422159c14f872316564a841d790f88acf0844437880b0bee0f6c0138f1e842321bc40585b9101a205c40d8819102a0f6c2f691f9267e3fec317838313a2257c68382110ace1aac5808b11161e0c1c37446aba67e2e143558b008c5f21bc8fc881b103220541ed862f26db4db4996462fa3f2202c2f692dd0c5d4dee35d8bd4a6db211c0048b84a6bf026c04c87cca6b71c2c5eb50d1908a1aec0028b8c9dd7434477552a1965e0c0459550f996162ccc59a92a116553ee61f68b849e37032c0494cefb05a2df24b1cb652f762e02422d0f916ad18be99f8ffb16a6258c1084109972a0c045b1404582120112263cea130590f6e437880b098e0f6c3bc86e510de203412d92d8898f0f6c3bc86e505521b8c43785f10c5e203412d82072a92008c9db43db8ef221bc40b87f90fe20f6c04c87b505c20b7c40c86e30dca11340ed881b0c5e203440583570b725f9c64e85f10d424cfc9db884500420eb408983551cfe2d4c18d8925125a245467793e51e3615ea1edc77910de3ee43f887f9102e1b8c40a862f10161f3426397e70be21a841ed535785be0b443f852d9afce4b64372533d8bda127c7f385351f594cc60498019023a11a4b15531b903e2cda98ccb3f0eaa2cea98ac43b165d4c36a8c8b8ea60b2d04597931b167d4c0e5d28ba329de49ba97ccbfb103e2f52763cb5116a6190c40f8b629c9b03f41b38ec71c994bde40f8b52a5eb014c93252f187525d14a398600a4cb0e1c1018d3b04ce0ab493252e5902220342f5887aa4cb080c932435386a616ba65ac5ed1cfa127c6cf8529196938160118e04a5c311b403c4663842e2f7a1edc86f101a202c3bc86e30dca206c42283db302211e4331844504a61bfa96cd7e525970aa417c462f98de1de4437880b1bf2004cbf397e505f1004e439862f2a9221142a9801281cb039404947858f0a5efa711cdbb2a9127ae25d93b48cc71de4372886f23f232740138e23071248941168207055e0aa442289eb0ff119863308662a58f21ec40f8baea56357d4426455bafea12642ad85290df1198e3318018a55712d43a4510fa21e162293dc53124d3067c00c52459c66089c9368b6322260d5c1c28b29248a0d5460b86fb0d62043c5e885cd1e620ebc996926892b758bc4ad5269982e49a460c5245a48a49b48898385182e0d5c5fd8b631c66089c1a386ff0df659444de96b71e7a06645ca8301075e49ec6f7831d2dc2076c0668bbf28ca032c0ec828303e6014c26284bf1fe549ee6068929142a385c93ad32d183149b61c09112a4d338747ce5245844e1bfc24c8bab17f6606c11386fb0dfe126496e83850fce014c6de47ed86de4c5496e934b070a306443a8bab00a62fbc1e281b30fda2feca018e331b7a30341728e1724830aec21947eda5ba21d498a8569070a20446b585e70b724d2c029836f2482099c3f686e4a4832fbc0d98c19078a4d2c5d592410c1a182c922524197de20cc50a8a1912523afc34692411ff549165f781b318320f145838ac314f22f84920892d1b0624a475f894f142a2b247de8433057a209c5ca83eb1c0622d46e98deca483076c6488f32a47717cc8d4522d825e04c405a80e0a44b594437f9029282e58428eec023003e597c37251d5a4c60c7c00b8323060a0f0c92751d3870a46e6406881122f317d443d401d92a228547d78ec1003907ae1b1875d0b82288c51089c7126a04d468d8c6b006e4c04760929f2b6a1ff4184830b18b6493c62081eb0dbd26fe04d89bea2c32ab456e8b6ca2bf0c1c9198ff69daf3b5c4264853942a283c49a8cad10a65b7a8a9c1a1003145161e29302a26b129cb72934c882b026c04e841485f75bac17d5103808e366c9b58227200206740ff8415148e0b84b2d8700a1f7202410a50ef8a5a2f6a871c3e52cb1438673d8052a0933fec42b4f6d97362f5c673c70f17b5215e5a98bd319ce2c623c6c67100311d1e5ae8b0d16aa16ac5a646a597de304c2d5c541039914b638d8bd48a07188c10b44478be23d942c5911d01cf039c04942b185fe4122008c83b0022207c10b8878802320ec281874b26ea139c8b484e90136027429680210046111c11992bf069a03cc08983e510ae) (ReplayFast.packedGroup 6 0x2b1c51c8b2116262c7458b8d35229e1aec3aa84590aba0c52133c3c501b2370c4d7883d12522f2487e8b8282572064297812b01e2207c413863d04cd137e2708b2685771bec12b87f684cf5a7cb428fd1142a283c65694a10d761d541338f5905762f0ca188b50857732b4725855d122e577c71586432bad099e58a8b1116362c348c48b168257207c41397df0bea5972078c52f103e209c40c80f104ce474c15d812b090317d4bef42bba7ea0aec270848109bd1386bb38b9328e22f3cb198b7a890339fc08580d906de20f215dcb2305762c9a133c81927ea14bc40f88272a9e042c24084df04ce0aec591426784ce0364bb68b8e89bf2efc5c096671dc512065fd96b91dc62e2215dcb291e523b8c588426781b21c6c1b78c58821743d47728b6281e303c4010801f10324fd42978217103e209c13385eb0ca624ac6b997df2d9e4df4029810b082200641128e592dd60b8c130878f041601dc03984e5288e180caa78287a19a241a133c819103e209c43d92c92d3e34244c5412ba77a3aea078c81f104e085c078851509021be424c940b0df608342978e7f103204ac6058b2718222deca4b8b610f265412095c81f104e03c410b84810256145437c8499281620649fa852f04ce433476b8dbe84cf14bc40c93f50f0e085c07884df103e04ac28380230a2a120437d88270df21264a0582252aaa0a1c270805321ea30e413382e5219a31248c582bb256d30e687a8e7f03b62a2662483c523163ab2270c81f104e2064129825707ba433415a94730c0204cc82094d11dae4e6487a4481903e085c078812b0a0e1454413852f10324fd43c7848127061264a0590cd3066288c51089351a3651f4a038c492f59120610b84df103e209caaa87c901361384b6384811512180228ac217103e5bfc6d3809b01321f22095c023271e46849c186ff044e04aa283c819103e03c410b93f50a5e209c9de850709061264a0585f72a9e5a6c6a393bd1cfe30e428a4507a77a4fd437f86f9044e1e3c73f85070a2a3c4461c9767177a2e4c8158b6098734fd47bf86bb299630e41dd8b551cce2d4261ccb11170e2d2ca7293e31bb503c610b881927ea14bc40f882701264f0c1108c390df61f2416a95a101323994078849f277a044c7a78ebb8a2a39fcbc09685076a542a078c81f042e4f0c11086fb0f920b5429788272816014c13282612e0e0d5c0ed80f125924b5cb4f4e65842e024c1108e650bd632646b9805302220e141324e65842e024c11086fb0f1e4f0c40f88272c2e044c2fa8f4f2fbe43344268a23144224d468d947d264636fea688b828a5f36fc40c881f042e20e44e8887b070e085c67089d11072209c40c869b0bea1a8c0298ebb0126137c4c1860089bf207c26f852e9b7f0e1c10b8ce113a220e440f8827103200846df869b0bea1a8c2f589830c0214ac25496689b7f206440f8217110320e48054515a7ea14546068bef172a2fec0eb8b7d1832298c7324515a7ea14546df93ce8a2b3f545118a21026a346c28a94072ece2c9c5bd947111022f3a6dfd3d51062283c6568dbf0c86434ca1e8b869b7f2dac5e48b832a061e4c6df52f38bea014a96bc71b25e54b26609954d171d4a863948b7ea35f49bca50498ba5ae1c6c4c551a593a235a28cacb8f17962c8c5bb93e72c65455eb7582608a5f14bcb9695948a5f14bc3e4963d01325c0287cc729173543863888b36a15b2e6c840c729166d3da63cc8e129dd70bfc1b692c89cef0f1c4194e3fa9f6300a6c4c94f218d341e68397271619341e1b783791655317e5938b7b16c22fb45de9641172529ee3888be89317262c5cb489f913e29ec01180211cf617b424b83850b5e16cc0cf8f6894f7021c10880cb042e3db244fc817210229ec7758c5f1036227a53dc087274239dc02980cb1dd638fc0438a7b03b6206c6838d889cef39dc0438253191142060658087042e418e40a8be09e3f033412f4eeb810e032c10b8bd7010e0844065821717b60e1473d80870196085c76ec70f173539de04380cb042e4b0476e8e7717a53b7610883851cf6014c132936305a646548ab80929cef021c065821716da032c71f95eb10363624043821716a62c640d980d910822e12683c211042e520cc198a231252341a44fc0cb1c7e362496088170422021c6848863219a4fa458082171cf60d5c2f691af2b1e03cc5138a290b623afc44e863f113e2c6271fd2fd070e43826c4c087019633be10b8bae98bf021c96080cb042e2f4a580cd0910c64702065c81b019504ae58087c901363b72065d2c1010e084406586ff0df24e0c61a8c39041a4cf4029881724ca2c0473f85b70256024c64493a503b64d4c40c8e3e82573b7404d88152cd1032e06584a70df6127c0298211214a0e143c78087094a322410192c11cfe04ac5c381af16de24946568abd189a2fba095c211010e4b0424f84a51912076c10180cb094e1bec02990a506ae0e14078812b18be206473f8e7716a5317e5878b0d2d4a2c42095c49f201e24b469080011b06253c75f821101e2317c5c78ad715262dfc5b28b11170a06cc40f812b1729317e078878f102a360c4a78925195a4334b5e8c4d19dd03c65a78b81075e531c6c489b68197127c04384a51912080c0ed967b01264b041068227044a094c9b4880d0216218c40c881b1076433473f86e318be)) (q (ReplayFast.packedGroup 6 0x570c45a8dd311d2010c0da47bd8b7e157466692a88f0f1ef400c466d8bd234da2ffc67f1b264f3a11ac1d30469169ebe890c48b37364c60945498a922e3a2ccccd7063515264138bda8a2b34d41e28f928a23371461485078c0644e2270c023094a2212263c1a12d6d11ae0ed91d685f7021c53b42f3903e2eac60280532a8e207c9188c0484cf03c42f88c9b03a1096e0e8810b01e22064a0a879f14ca2bcc557825b17ca17c41388875019a4b744098b73070e30a4825425b903e042cb278819282a1d543cf80f104b62f1c2f38d111022412c1ab838518922dcca918d1b2ba5096e0858819282a207cb27879f0216190c3aa8e93104e2e2a0e8c81901e24fd4085825b06ae0e1c1c287c7295e0bfc0e88271019a20f4b4541d19032042c40f825b070a52bc1c387c7244603c49fa8a770a5e369407e81d084b703c408588110be637da0e8cadd03a1082e30b85f10ca6338436541d1903e4f42085c0f11032207c08585f1110203b20dec71b2d7103b6078810b0be6014c2f885e71032207c0de907703a212fc2978267101203b4105826105ca096c5948b6317de131c1e281b32481096e076805304c20bdc997881f0a5e16e4179874b04b60bea18ac6b10e010beeb11932f097e207c03c86fb20521bfc3c786b1089211144268db70b1e288c51088270c7e033446b8d1b0a0e5c54b04882d1c2d0bce029826105ca207c37d878f104e433425f8ab51dae51ac56e8b4a84b71bec81487e908d61442105c25b2c36082c03b945081db41dc02982f304c2082c039881f0a5e1bec81486ff0f1e008422280ed0b1e180ca0593f5105e283c65689072d3a212c98b871b27810bce17d881f05e63a7a133c80d04c621ea0e8c38504cd06f608580f1041a089c2f885f30bce16e440c881f097e06f40e884e1062a2d8a270c81f1032179c2f8852f0b7217cc25f81bd03a217c42f38819103e138449989351a361452297ca0117d9145651183c5098e20c444d83f32af61d549e044e185fe398493e922083a312fc5bd8b7d1fae29145478ad316ea2c3c5b78b4916e22d9c5b581470d761e8c3d081b318920f1450a8a191436589c49481351d7e22741fb9329236641843468433083e22e43068ded110e07a4145830303a112feaf58b0f06de2d22131c26504c641dc17b820a837b206440f85f10bce06f45bd8fd71692051c25f8c48837b179c40f88190be206f426f84e11832131c9108e4689c30bfcb4644df87e62d8a0dec1bd19620bfc18acb0d16a2038c5aa41bd96c630645f783c52fb9051e5b785a716d5042e0a3878f01e2202c408838506ae338440c881f0216030c43d87b3037a137c18a86ff09c240a218ac81f041a0c5431f84bf104e433473f84c719623f5cbe544c796c6387462444bf941e32b44258b2917a22df45f785c70b350c56106881f062a180c41384c729f10c562c59193221d06f60a3880b1032207c408810b10f61f940de82590dee13420dec0f1028e202c40c881f1022042c43d87e5202e4cf43f386b1070a030c3c7835719c21bfc28a88270a5e06f425f831504c2180c0ed971129f114be00f8ff3295211c425f81f3265e36dc03c451581e2051c4058819103e204443d87e7070a030c3c7835719c217fc18a4507a19a214ca7c4315903e16242c584bf019a209c1308e7f03b60c54a3b8b631c3a2a2218ace7f144628a4494889d063e5212085c1470f1e03c44058811070a0d5c40c8ce1103e09c4b3c861710ea03348c994a90c024fd4413863f2dca555c32c86531dfe433473f822505aa505c25f885304c2513c0ed9539144624a449a831f021651f20a3c0f110220e141ab881919c2202c40f8315249a141c00c812b0df61be4106822104ae126404981470a2a185c32c910e8a2b207c4058819018621ec0de84bb0fe61d2c41390cd098e52b499197cb0cda2e52263d0cd142a286c49a889d098e5b7a0dec093028e207c2c4858d1552530c0de88270bfe10440d14507893a1c0412c84d10a92152c43d431581e2137c926831489bf20441c28ce1103e041c32986170d950c56078880b10220e1440c8ce1103e0c54061887b06ae1bec37c825709be026c25484e1a82e31fa26fc81f00325b9429584a31e7e209c3a58a3b1cfe50642c68603019a53e441e8a0f16c621142cc8b50862b09c4b3c861723262a4430095552dca1964b85412ba67a367a078c0f1042e04ac26f83151fce4e7433486b0862b207c41382170a5e04acb8390cd01e2206402984e105ca0c541ab8c9d2d0a3f4450d889d256e5212270c05309be207c413852f042e04acb8380f110320994130835703b63274b4297111fa1137e40f8827042e14bc0959707219a39fc078881909bd0c5640f8827042e14bc0959707219a39fc0788819062a098c26fc20d193a5974b428fd1142a286c49a889d305a426ca42431581e2207c41382170a5e04acb8390cd1032094437d878f0fce204c2f5965d2d0a33f47e84267a3ae0c546de412b8a5e085c40f8827103204ac0298267070a089c8eb8dbd20ee0c56154820a84cf39fc1338a5115be2a6c5de8bbf175a2c5418a8b4e84cf099c5b18b4b161a21145a891731691099e8668267172a2ca460c966f17a2309c5be42679cfe137c1338a5115be2a6c5d68b15062b5f4c5b442679cfe462c18a80d904ce3fa441e43159506) (ReplayFast.packedGroup 6 0x329e8dd94e481ef15a470a8b871a0a009c5c780f70bea47f46a78d03162233845c98b65158243345ca8b8524462e0c9f1946b0b8239545118935026a3a8465385a29cab2d9470a8a4915ae2a4c7a390e930664a34620878f14e6007207bce15170e341401380f725ea2e146cac82303a103de70a8b871a0a009cb8240d181ee0344034c57b00d204b2682cb4b170e38545248ad7152639546ca8b830bd634149608fcb172a2e4c5c286531ae65b3c079930916ca43341ac96f31a694c2670a810d021e5bc4b8397049b2b39546ca92d5a3762e4a6cacb1116960dbc0298b7f0b7a15742b48a4915ae2a4c308860f170a207c5ca94d125aa28545118d3518923d1c98495c1116237b43258d1f1b2a276c4258989083e474422c8766a613023ca8452d59696385449492b108d6102272ace150bea47f45c98b85103e2e549118b830c1e2d2c5248ad715263954588836f23f2351c43a8b8f256228545118d35256a570468cc64b1a314ac65a58e4b12524744204844d03b61b9c7285223893e194c2d74e55970a207c5ca8b4b14922b5c54990cd1cfe5a9c5884e15afb22e2c72a85f119362e3c9118e149cab488c5978b8b2e36488c72a85f3197a11d402884d3099e149493e87eb11c149f628488e0a44749f49588b83010e179c5c99223171e3a0c25b8b94a447488c1c38b4b25622e0c0438b9329ee49f45888b8b2faa2d945ca90cd0f32323442652b1a4fa488c1c38e7f16962c445c58b6525aa2e3c96b8b870be2340c5ca90cd0f324ac296bc0e321354b565888a4915ae2a4c1088b9318da426a911d27d16ca203468a8b8325aa21a443a8b9524462e1a96acd53285549f66a3838526965f542f88b870bce2e0c5ca864317162dfc24485b9127a49065c68823170924f67b58a23026a27342d2893d1af948c61b78c49270e374c1fa8c5c9cab5f5472a522190d24b72905c5ab16fd39569058b6524422e0c72a821117262e54bec8a4915ae2a4c9188b870be221d4a8d881316220e1c6368b4aa463482c9108b9523ae2d92911c0e31621482e5c597d91712482c2f99694a44348845c244b78bce084467084bf193a12da910d7d9171239545c592212d52179c1088b93172a338425f820b096d4886bec85e72417351ca8d51d79622038c5c151bb90322e128cfcb7f16962e4c62480ed0e362e3a076cb7f142a1c7c5c889350d9a2e145a5881f01da2e54719914316ca39fc106835924f9462e2df8b82a313089c1aa5173894e16ba8a8c521057e22d28a2c5ed19c201446848e7d093e0d4c34e8ea8a273184406b8dcaa21f4aa44ff8d1b0c1e1ef427d882ea2073b040248ded2b82107c4264f4787ee3d1a874c79d07ea2132852c6491b021a3284ec6492611426ebea8b94a11734e47a15041942a283c49a8cad189a0e641a14ea583ee3a92815ce03241656627c9c5e5235135766ae8d7f182d35766ae8f929fe7127c2f48fc89f27445c60a8f93181e30243c994c89fd301147e8c13b1e353e4e5c8882717b93dfe40f881526ea20749fa8837142a392c2dc884717b615e40eb89a117aa17b4bf44f6da33e15e27aacbed0a82304277bc7290b562ce2081c37902050ede84e83b689170cd424545a786b2169a544c311151118be423862e9b1712fcb8846f18de2214a62cc82b18b1358e9a59102983b15a4bf94afd866a50e2552c2ff2e31297e4158fd092bf211cac848418c863bda374c0e317c119c61b692d48c570d644204413866a104a077c83901dd06beaef81ae88130dbc8a2439b903e5f7a114cd631839052ebaa974a828b18acbe340e99072257a049c0e9012505060a08092827704ec0494115828a024a086c10d012502ce0598092804300840a5401f803e052a088c01f0221044e00f81128123007c08a40118736207c00886710cde4e6c04886e926820d3c55280510b5216b404988551b163d541144011903e10243748a5f069e043c00c8afd26822184008925910d208a611485271ec72cf43958ba08a4f1c5459b42298a4e3002008c40914be0d3c0878afd10c22a9440e801926820e6c04986e9092e08a423485e9089600443714a5f881a0242374c20304464004374834e88130e6c04d809d0812126c9bc933114be080c1194409813a0e6c204810d2002024c10196f7046512861da8b848813027404d839b069e12849b38409257e080c195881527fe4d248a84f598e1a3d8a788c36301b243a2772c1a50d5d3b5e60c96891c9e213275dcb6116f62ef472791bb05fe422a756d23b10461dac7b64e6790963f64a244e65904620745f04e4fadde306226fc4df169107965a98bdf16da559c0f24e4797da06cc5934835a9ee20d271fc62d088d37de3888bd69bb75cf45bf4dbf83fa0762359c6af10121aca6dbd0ad17b5369660c8b9316f62f3c5a28e4d164d34de411876b19af31fc5ed4ccd9806393c7388e3e98ff43845eb4c59a646539261cca6317dd09267018249169d309e5c38b5517da577c58d8bb11c060eec06c8a15183624a41ab837306ba55744088b3916de076c57a8c3523ae13142fb4a91aca2429251dcbe5225a2c7a500d49728f921be4378b7e8287050c049498bad5a039419649279ffe53dc7ce421f83ee087a440c4611655214e2ae85bf124e4aa241ed7cd18251f962ae85bf1a3d1f1e30783c5141222744ff8d831ae2))) (q (q (ReplayFast.packedGroup 6 0x17b45c184ad0c8626cc72b457d97260d340f58b65162203b45c080f70bea3c646a78357169653dca7c80d9142a4b1472589290ffe15f475b8408869b38540f58b652e0e0d322b3c38515e9145e1f2868e88d7076c2cc41eb9c2a07ac09591bb1726044c0f585172faa4b945ca8335219a2c445c780ed170203dc5bf85d70ace4c94235456781da2e040898b8f14922b5c54987ff2d4e2d2c1c397028a2f2c440898b8f01da2e0407b8e15171239247888b4b228a52320f5d7d501da2e045888b830b8251ac19a93e3022646ec5c98363171e03dc5248ad715262e548668e5503d64c945c4446ba4de49021a6d70502272c441a68c9b02250d361a68b110bea044a1a6c211172603b45c080f71c2a2c44029834d004e17ac5a58b83243a264c4978517053e53dc204846b12c5145e70a834d004e2d2c07b8b1101da2e042f58b83243a392c50a8993125e08445c994f70812443441b434d82262c42193c3270df5044e5c38211172603b45c080f71c2a01acb648b4a81db03dc5248ad71526044c5a58b1106de0d345978a9104222e4ca7b8c61170e06ccbeb8a151432286c46b8ebf113a381c7de82e701da16e42f986930d1a2dfc29e98030a2d03b61a68b2f1622044c5a5836f152231845c38211172653dc07b97d71436227470382e71f7a286475f8a1511ae06cc02880ed14922b5c5498e83172a0fdc61e8b7f10de073422b853d0acd30f640584750fd723843f584d2952303b45488b87187a328623a8f672ad649c261ec34d2e092a465c7834d00a22cbc70a80ed0cfe3284950434d9c2a03b4588834d0422227c4448b83170e4b5c5b2934b044e369c1c2805315210d365888113169603dc5c994f7069a2e1c0d997d71432286c75f889d1f7a30f45c78d050b72179c3468b830c86426a682cd471d06433261ecb9301ee044c5a5834d170e5f5c50c8ebf01da2c446ce85ab23522dfa1a6c11316962e4c58880f714922b5c549834c81db2c440898b4b01ee292456b8a93187a34145c980ed069b17c46818d47172a2d9463697db1d4e41c45c140ed822634145c994f7187a2d2c58880f71c2a2e1cbeb8a1b113a3ef4076934b0699366631f8efa81db2e4c5c4919f01da3922682cc3d1622021c5c18889170e4b5c5b28385187a084470a880d10e2218c8eb911316c930f65c28c3d143620646cc4c3d970a207c0898e51165e2e245888b4b06de24bc6828b9329ee0c8c06682711d1a17cc2c6844d104630f26cecb1101ee17c42f9920b170d36660898b4b01ee5f5c5c94d0584222e3c3948b7f0be632f48fe8863261132862f98475099e134c24e927c8d9716640ddc1db1f89044e70a8113004e17c40dd8387261a29bcb8245918be20ca410286e124e216422c1c6e51e8608140fe8e3e869b5f54866431987e2069c218411383760e1c940811316ca385418c8b8f042201ac5c9431996222e1c70a87cf25ae2e0c21f9704837738546a98b7f008e2e3c0dd8b870a8221bc588811316ca03dc1a68b2f19c2179c5c197d5172a0c6432189b5136204d46568feb1eee33b21a6ce151aa62dfc0238729171d06ee70a8d53008e17c46824113822606ec2c28d4e837738541c18d5300a6011c196832f055e5c149b58a471b79044e70a83831aa62dfc0238b8f01ee2c446a785b90be2179c5c38b830376044c2c780cd01260d341138b2f0b0634b40798f31009a190c83a89b511ae0de409645839c2a08bc1c18047171e03dc1f28583081a2e546d18d990b55160e70a973717090d361c1834d1942067489d4113870608b408941bb8706160c196832f055e4cbc5c24113869a32840ce811281ef03dc5c081bb0be21b2c6a38d9d165d444646083549b3b03dc5c081bb0be2326c5c782390e3a2e245c291cf2e091b2e0dd80f71702292456b8a9316ca1b2c438886b17262e546ce8b4b185203341388b84a1a317c464d91449b3b03dc5c081bb0be233845978c9b171e367453793309b3b06ec07b8b810be2338464d97048d9703dc5c08cd3037703dc5c08e151b3a2e3c06e8b85103e06ec86885e70d9543460dd8b651b3a2e3c1088b93170a207c5ca80f71702385406e8b4b0c06292456b8a930b16033461446cb97062d945ca8b4b04222e4c5248ad7152631b458841bb9b3a2e3c5c28e1501ba03dc5c086030376179c365866924561ac48ce41bb81ee2e046ce8b8f1c2a2e1c1088b93170a207c5ca860b0c1a03745a5860314922b5c5498b832e0e2cbc0dd858f0b1203342dc85f316222dfc0d98d7511aa234c46b8d1b195a25444da8f4708ae48c20ddce151b3a2e3c07b8b810c0603741088b85103e5c1c41183dd089a30f47b39225045a434423785852222050c0ba81bb1e35444623784771ece5c1c3c48a5700f24b6415488091e7e138c8889148a1a3385407b8b811b3a2e3c5c18603170e08445c98f6701ba5c1c912822d16fe2d2c597836d29ee162c0668b110b8e06cc88e8d7501ce235452b8d83301130f65c68b9329ee2e545c490d122fe39443aa8c3c9b3b5f546ce8b94a3af2e545c382fb23ad4cc638e8b889b3b03dc5c08d9d16fe211c984c7cf0be6202c8dd887aa51b074c1034d9d81ee2e045c38541095e211c3e78e151622014c43781b32e060bec5c1864301c61a445b289b1070a32b4b948d9d2e1a2e32682cce12e0903de2b480f70cfe) (ReplayFast.packedGroup 6 0xa7c98c81951b550b4e3b1875917e5065614f814905a6006c55c91d71c2a4434089800918c20652261c0091a1d0a7e14f8da685a731142618ab905a623048a4835485a7043c55c882b05a6475c63d8dd11c290b4e4159733188a043c1aa822705a53116261882b094e335400c840d080e0a7c00d84af157234f411393191c0e3adc1498c4510f1381e087882b18f636ae39597329a7b0a7c37d4cd5853e4672622d1d7022642e470a434b86961c0a4c8c65b0cbe00620c0ce45234204340c044c3853e1be21efc2270e010b4e8c0801a853f0b4c55c86b1053e395c415810f07bd0b4e4158ab90f62387416997330d620a7c72b810f0f1e006c37b835106aa0d5c1f2884d144635c4403847f8bc236721efccf319b90b4e55c86b1053e395c08791d71b3a385463d8eb7217203b420383550dee16cca1885e71ca90a7e1698ab9053e475c7058e1485a72ae414f91d71c2a164c00d887518c24b740ca429f90562ae43d88e1d0f1e006cb9985c90e3e4ac20cace55263212bc4158d9d0e4626448bd829e83031c041178e2680372ae47288d331ca20b4c72b8181157220ac00d84990df21e3c3d88e1d032a475c1ef8eb71df233b45108a271a363afc6ce941f0b8e06cc72a86910be614dc80b43df80a231120cac1951b3906a62e28fa0832b20ac24c973305a6395cb2b81811c0e0f7a00dcab91ca2065400d86b1232e006200dc18100a23674169882b26322ae423f8e15221a130cb9981a9003639543908991171106a675b81a92259130e55c8c45022642e475b447f9b3a2ae41698e571056060470391d72e660f7e533917b035305dc1698e57105606047039319041227fc68d948909fa20b4504889d13fa32b4415917f1fb20fb432589a908560b9c8384115822a0eaa0cace5105a6395c41581811c0e4c646ce81951d6e171c1ef973314ce27f45038d71195a3afc66e881f1c3a3be439081a887bf3adc55c91d71c2a42e488680ec832b06040288d9d15721d2c415855509860f7cb998d3d0bea21d4630801909a606549d7847e87bf18fc55c855507be0b4c72b882b0302381c3a58cd50fde21b45338e1d13fa32b442783e506aa337411786590031130e55c8555030201446ce848307be0b4c72b882b1c0e1d2c261973319aa1fbc3f9886d05ca299c70e8a09113a36ac72a85ef22e60f947a7834f06aa0e4411780932cda0be28b9c43119ba069430b86ae9b57299c504889d0b9a15747298853227203ec325910f20e20fd4218842b023220b46e54cd587be0b4c72b882b0302381c55c878f0f621bdc70e835507ca335453344c38aaa17d443a8c611b550f7e1698e57105606047038ab90e960f7c241849d0932367402884c32e66475c70a8e0b1a7a17d42aa887518c249ec6d5c4d31b561ab2705c82b1ba33adc85c8d0fa2f603b2261c0f3105617345338e5313fa016c66e85a5103e18fc70e8ef915721554415855d1caa33742f786170d5e0644b7894c324010f7e169882b0302381c55c84c300a21be437f878f0f620d244158d9d1cae2ae46878c45003601c4b998e5507be11343de860329be3372687c82b1c3a2ae475b8ef90b8e1fd44038cdd2e66354c8dd44c389c62ae2169cab9093e390c169810f22e50b4e415849f1b3a325c2db85b31caa18fc2f485ed1d6e5ccc3038dd08303060461b8e5683032ae46d387b1105638743c7874b05a605dc0c083852e660e0470a8d9d06ae17345338de313fa281c27e8cad1a42213442583e507ea192c8c4907101e6382a169c181070a089c99980190d620bd43f987f10aaa5b6c43c4181844e4ccc7a98d0f033a006435882d303024b9c26187f2a5634ac44fe8cad109a4b5e5ea882729214ac6415880706ae444c70346658cd2199400c52a1ae9a5d7a85cc82b19ba42e4188867f103e0022918cbf10eaa2ff285ccab910560e4c0a48e1d2172395c66e80f12417179c6a384b6a17319fc77c882b19ba042c1c98d9d217253aa0a4c82b0291475e1c180469ce339c466f51bb903e085c074882701e20024076519f8c862f5440f8e1c83532fcc3ac875b15de298455c87cf10563d2c0338ded130a06a42a28519041106a65778aab17e620ac34881a919ba207c70e841f19d946063959318a2f7209c66e4991a63220ac7038e570aba17045f987590eb62bbc5308aab07760c0466e91811322207c49289290c22387462d8d1f22f643f28b9c6b1234204328a4c4a52277129c08796f102194436413882b19b9426e35887f29d6f3adc5f150758e3e2fca838cf1117e61d94a734f118eb61d54a174ef98b26190c9e08eb78eaa2f9a746c64d1df1395e5e48755178939565db8755176539465d18755173d39262b4821719b9381e703931906f2367270ad51516ad381e5a28379164d36765908755163934163308860987b28546b88a91900e2f7200fca91032e007a548c0c9032e00824b1c5bf18611b562f191728b031df4470457d8a1611ea2bac35f05fe10021a6c3f309e907ae36a857481ef17347ce40ed970a03b48dd8b9301ee15f40898e49105e285470a81eb16ca0d345888b81103e16042fa8d471a9e488c9588b828b032e5407691bb172603dc2be81131c9220bc50c8ebf142a0d345888b81170e48dc2e985ed0b022e0a2bed1bb21362e4c1a68b11022603b45c080f7108e15f45c385d3246e)) (q (ReplayFast.packedGroup 6 0x24cc26b84d48987207c5b6881f17ae208407688470bd617c40eb85f5103a0c1c4ac86c112b619ac590436790420d9a1edc70f17ad0d9e4b3891f07b6123440e85f10bd6130c4dc435b86b62c341b38b48937320ac3e780ed103e2db4a7b89d713722c34b90976293af2edcb5090991f0d26e61f38c65163116669128599013a0264115970b228e595a2ccd0432449130e1ed85f5103e166487c84c292cf03b41ed891f12ce265c40f881d17b2346c4b4c74f2645259e40f8b1912d221ac2f888470bd6075c2468d2b12ce0f6c3e785f5103e2f5c4e88d6911e2120c7a28b6c92d317d44bd496787b617d440f8edc92b72e8c590929916e9247e40f901091e3274470288848d3320044ad893b09063dba1edc81f17b6207440f8bd90d32207c1ed8bd68d3321ac3d88d0510c21a646d443db81da123442385eb0be2075c435881f0d820f6c2cc835707062d4c18095e9075e249418e88bb963203645d7459990d62032261c385166d0f6e360884703ae207c1ed84c3100224ec5b680ed09af38b458c44c381da39fc183907f16590f6e40680ed108e075c40f83570d822db410983da891b17ac70c447f908e0022231d4e901da544c21d8f0684c7475c1c2822704c50b4e5b882d308c62cb43918d5316cd118e1698d5308fe2dc2169cb7105a6118c23fcb670e122dcc0858b6c88c72dc416993450be62df44058107070e2d246248a1b113a21d411f982c85a70e24596870b00d62dca12ec6df06461134066858c820f36740838e51157220ac104973305a639549a285f304ba21d466e847f10560824b998ab9020e39441698e55268a387412e88751d6e118c66e85f310220d5c7eb882702260c1c2458e0e88ff4d2c6d5446390560824b998ab9020e39441698e55268a097443a8eb71c3a395c0718fd7269617cc6a784c284bb20ac1049733020e32f4728416d8aaa17d43fc881304ba05b2169c82b04125ccc00d8e48841320ac169820888870fdc7c642d388fe1c1c5f982d313fa32b4529910d29210c266c0830885a70b4c72a8e6d1b390b4e169880706fa3672169c47f0e0e2ac440285b908fe1c1c5f9871500364cd442381071ca22ae43a5882b0aaa36742e68e570886118c7eb96231bfa28a444e82d326be197c3f982e505ee10c49388ee485a7041c7288d9d0b9a395c1698e2700310b4e66d847f0e0e2bbc1698bf30eb6006c9f088052c460a7c62d891d10563f5c6fe8a29113a1c5455c87cf056e0bc462244638aaa16e457c8e2713720bd49b082e10fe5110e0838e510b722ae42aa8d9d0b9a395c246867f17e61d6c00d93e115de2aac2b4847f19b60b4c3a58e1527fa382c57c8e2713720adc17a82230fe60b8416d8ef907ee0fb41aa844308c6076c0ec810c891b125c80344639b3a041c7288ab90aaa19fc3ad847f19b60b4c2cc88f11349110e6ce81071ca22ae42aa8bf30eb6006c9f08aef155611fc9e48cdb05a61f3c3ff8303060a110c0f688f120e237b4033890b18ae25a413a84d7091a118c3a088bb13ad23c60a690a3037224944948cad142a3dac419863f0c061aba221c8f111ee23d445a8c5712ce22c448f84d7091a118c0d68e85113a110a77cc4f51c620a7c4948127115a0c7419188f51c8b0c0c0f64e278cb641ba57cc65f15f1382e9fe8bf30eb6006c9f08aef19b60b4cb118121053e2692083c01b105612bc08392a12e65381e1fb956e820f20ac0838cdc9ba3408c41941498bce353ca6e41078292395c083801b042e179c55c8c9d103e351c6d5cd4f1a7b00240ca41078036085c40f81491cae12bc6d582671a22041a0a4c47f105605247eb8cdd103e387438b931904ce3adc0718d9c829320ac6d581491ba23ada0a4c47f0e122fcc6d583851a7a12244158149233e24f470e4dd184ce33726d5c4af00363c7269ec5cb1b39343e40f8bd88f1b19bc3c64cd5a4e2497a4abc5550ff111fe00d9230832b209c076401b90560654b998d0f1056006c7eb81491c3a0fe423f8eb71b3a20ac0ca97331572009c70a83bb18c2395400d8fd718ca327472b447f90562ae40ca9733217201ac70a4195905608240ca8d9c853f0f244268121145205644ab41958036588c4158fd706ca0a7c4d4847f1ca230c42dc81951d6e2ae43a58cd4853f006c0ca8eb710563f5c1b28ab90e960a7c5118d71186216e423f8e511b3a33565338e6d1cae395466a865b1df511fe415801b1fae11fc6184c459fde45ec6224cd58aaa3f2c24f8fa919aa197c35880190fe60b443804cd58aaa367c31d8efb0d620644bf7430985e210c214fc01b2c460b4c6aa829f00f601f4838429f8036588c4158fd706ca0c24618829f1412227498343098036588c426878f08fe39446cf8e570b9a367214fc2d3032a336c62d88eb1bda269c415801b1fae226cb118d55109a0d9461889fd1412313c44e829f010a0b2415f8de5086206d407e864e853f20ac00d8fd7186227f4627889b0c7e588c6aa81951d6e0d943768cdb05a641c47a381890802395c6f28309053e24ac728429f9bda23e4395821a832b4434415801b1fae0a7c61889fd195a19fc1b2819504110a7e2ef8d9c832b20ac00d8fd7188a0c1c1fc8eb70dda201c4ff89fd1a36313c9418d55109e0b4c55c87cf0c9241c402a91c5053e0652622cb8d053f1d545c441959566278a00dc82b0036) (q (ReplayFast.packedGroup 6 0x5f0cab288270dc65d14ab58e73259e05fc30090591c6e3d3c9f88e8082ff0e0c97240d7904e03b4ab286ed0b26113406b8c13024b2d048e58b2281af57645358125152e29345d58b97162642743c985770afe1fec2b080d70e76421c8f8826d08a10496aec85410d161a4c0bf8729150e2d1c5858b330f26191c2bb857f0fba157c0928d17195212e255cc74f14d72cfc3948ba2948f209c41194f493b342045ed49d78bda36da4dcc6a5175524162f58be90b26275c6d642498bce17b42f5882b120a5404124958b1372181c4ebc729167124162f385eb1a16559406e85ed1a7a0926685882701da55944158c390c065c1caa883f913ae0924411810b2cf634bc82989050f1e31345118a29125222740d786072f492416411810b137a34bc00c86650df6468456a94b504a218043f9877b2b2909264158d0b13ae209c0768c392aca5c1caa883f92a022764685882701da5594415810b2a3e1d3c9378c27120a09224ecc8231a15275eac489d3904603c24dccd0b104e03b4ab2958b166600240748729177126b60728f1a8e8f0f2c8b392148d2b212c335c78f1b4d13a61b682e707ea1e8c4d6439d9b2603b4180831115f629b455b8b2306ae304c1f6843b295634d48a78385177224d45bb982b29e204645e5848b1be1007e2f3882b073a007c88e94c30b150e762f385b10b6614c41ce847508de11dc87f80531016131c274858b01ce01e442a887b18f60064a4d866a89d31a5431c887b00e639cc3c688590dca4934103439d8bce16c42c48aa90d2a18e428786e2803f007c2c68aa9073a530a00fc46f021a202c23b84e908ea180c415801f0c7221ec7398bdb097e26e43a788210dca03b441a81db143200c475f874693732c845f38ba316b64ab42d5401f88de11d4301803324e218b434a801f2699267e06f800b2d81259e23a85f309a6133c292927c92b712242e58fea923f396477887f29203416437386e303a61f7c37d48f1a3f62cb2435d74316f1118659582b516be11841f1c2b516be2c345a4921f16562d4c40f8b6311e2038c5aa83e3127628243908e6d0e562d5c5a791cf16990f8e5a48b0d01fa2d7c2e6881f16c621ac3c784df15b20d043ff820d07c627f402d8fc091e32d4c5a882b516be2cac40f8b6310d61e3c3958d9f16990ad61c48b49243e23c44808b5125ee2d8c15a8b53123e208c87a491f933e34f2480cb0d12022d3c97b8b0d16922d8c0718d4116a924065a48901169a172c07e855d25ee2d8c26f8b53104e03b47488939126a257451185a31eee2132480cd53102220345a785b90bda17d45a88b5501c63b1c5b18e5b10c62d82478c8f1042e2d4a478cb2b07122d646a9953e90d7211c26f884d144635c41f1cb0d1cda2d3c3908b572e861cacaf893ab16990ad642384df16562d244358b5b07c6120c15a8b59042639bc6be42b587c62cac15a849f22322d72435c389161a211c26f8b2b10d60ad45ae884d1452227499d8b550bd62042435cb49243e211c26f8b2b16b22d241098cb1104a39fa1f1c38916560f8c5ac8e7b2a7d0f8e1c48b2b056a2d7438e8b571cf622142708d151e02322215ac389161a2d2490f884709be08444cf881116c22d542dc85e7036621345a780090c0e03b441384f684f7014c088809b120220441c4822103e5007e0298f37021a12fc33593cb003e03cc15a827b16c10ad607983e3104a0ad407690f729f90f8e1f18dea8cd720449b496eb07120894246c20104c10f8e480809d137e08dc33590cd262e12341f1820121060eaa1f1c3e314d519aea41958f120e288ca3c89351bfd0ad669c882501da0f748669463006209a40ed8749056a14cc9bb967c84f730447278b7b05fe0cf449a8a231dae21349378c030f1e302c9b48d3904f61d2204fc5eb0cd63acc04f86970c5218b4647934d2012480c2c6409f8cd63acc43880530bd600cc939923f019a464c435844508f601d403b89d31f763ac4a618c8f21fe31ec31f93691ad2351cb868225097e4fd41308a47013e0eac0768e7f11e254e45118a211252346c991906716c123c660c8c1b16c521ae91f85eb1d5216cc32d865f259a20447d69712908b1c145784699873a3ac4a51466b8bd633846b444c3966e228c5b6448daa1a0fcca4189070e9e59345fe440f85fe0fcc8db8c4886cf0b84a3d41938eba4c8a019cd030326130c01980270bea21ac8d24193898600cc013881d10420d9c2fa85f10bd621ac4068815070623c420796b7098e135ca0b81932f461aca019c4c306ce21ac019840b081a00643e0880d068a1bea019c03309862084076836707ca211c2f585f103ae19ac3d8972b0df60d5c106848d161e2c744ec915e891b207c5b68367098619ac3d886f909065cac1ab8033104239fc40e80ed07ca211c2f585f103ae16e48938699075e3194246469996a2211407e86988cd721ac4068033104239fc261881d108e17ac2f881d70bea16e433f83570cd6247c5cc871b1b5d247e2dc884703ae39fc1ab866b13722054aa7466b97962c8c5bb8c0717ea03f435d86988067130c40e882106ce0f942f585f10bea21ac40f880d102a103c1c4866b09ae00cc24689b917b519ae3d88cf90df2094c2acd4170dcd135e6dd8558898717ac40f8bc106ce130c205840d003221ac2fa92dd24b215343db937289872084076881f0986) (ReplayFast.packedGroup 6 0x26e61358f3093431e7440f8b9b0f3a1e3c1ce8da7103e26e459b479d803a2eac3ce89a093731ca4092479d803a2eac869832717a2170c0298b2917c220640e8879d24ca2d8a4d0d7e1024925ee0e88be08f3b007460c8125181a1e543cb832717a2434c5838a7915860e743c786f91b4e1bec2418b7d041a03f47c082ff06ba0cfc3228933116a346c3ce47d3903e42023ced1c91e61142e98d8b4687c325ec5d54339957a434a193c01d265a0c9c40885eb101a21ec40f8bdf073a1e3c8d083270672203440885eb10f620840768d15103e4dd437d8ad503a6076c6cf8053024a53d450c8ebf07c21e74b8480110a151e766d392651b15142e50d889d1b160ed428687d30c72376a1f0cba317ce16ac5904339864e20442f68339064e20442f6801d28150ce640f89a0864f0ce41ce878f07c20c9c3ce881f073a1e3c28589a11aae3f9a285c79d07c20e743c78d9707110f863ce8791067204941f0839d0f1e00cc40f9375104203b46cf8387070600cc4dc43399d661e7419c8855191d0ce63ce839d0f1e468441080ed0df608346cf87910066207c092835701e60d2428594c3044227e459b8b6d05de0f9c1838339126a25447f7933b17d927e658986398e522c2a285c5e70f3a0e743c791a1104203b46cf86fb0f2200cc40f83e1024a3a742c686030a1618e423d8e730dca094c4dcc7d3164e2c3c585874f2f551f4e2c8874f076a521c50c8a1b1d7e227477b8dda8f3b1e441f0839d0f1e4684092801d18322ca43ce85eb0fa63acc6cf809f0df21bec89a84d71372323c1a489f9240248fc9388a47003e3d742c14a478b1a41947ae827a93f30d24a6192cd03a6064437385870d6526e634b865f253a48fc46082250456024c1c447d3873a1e3c6cf8125003a0f843c88b290f3a17ac10a97e28f3b306443d8d091d6630e475e8e9713711e4640a801d238116465d4847d8e522d121f0c01d148d0e76092801d14d6207c5eb8125003a29ac40f8790839b54845ec41258b36007600e80c915e23042064c1cd2cce007442380c921ea301c1ce8b7718f62c8c1ae82ff01b220ac0769769283604941fc892921f90e7600e80c929061e3c63d839c8193007460394830f1e032437d820d18f62c8c5bb8363108e4c5c07696f9060e3a641da893521f905fe60386bb232903260e69483108e353c06483e10b2217b4b83847d02fd1646a41878f0df20074a4181cd1796032441593f507c2353c1c1966709063a545f485f500a612a404e97291ad10f86a41878f0df212646d38d6881930e0c0e6882b29061e3c37c9295040a032422286e31ce64a9c4ca8c7b07c10326423882b07064b946a78d2b10f617d4351869b29061e3c37c96ad2e8a12a42c880c91a5916464238c7b08290326064860115710e766d394e8839b20ac00e9483108e1e3c0e690f5073a2044405887b0f3a2f2c8d090d11e82027c37c85831eca129c2c88f5d2ad6135c2c380931ec23f8c00c479d803a211c0e690f5073a353c5bb8b2301fa2ae441388471056520c1ce880b10f659e400e81cd21ea353c98b8b7710220d5c60380ed076a40c482089351c2e254451190af085a3f64ba28a6f08ee069431f9558873b211c0e690f51056007459185e70be22f2c869887b01c634ac5bb41cd9056007442381cd0be22f6c43d8827073a20320e6c01d102231ec1ce401d8f2607345f387d3003a2cfc67085f525ea074455c401d8f2607345f387d3003a353c2fa8c448ce33d1c6599300803b1e4c4238f2906f219c4b338af118162bdc5348ab30f361e745ba9529003a24d44fc894f1a363b0494f8c271a2e539a613c0f917b240c40ca49f98f262dd45788c0b114631ec076401d86f20bbc4a8801d063231023e9c6712cce1e4c4238f2915e2302c3cd879d21ea2f6441380ed2ba20c0406c836f1b86306c6c1894f0fa519c63c981cd17ce211c7948af118162bdc5348ab30be220441ab89f9184e43d4ab48a1b113a19c44fd83f318523ae466dc119270d19c63c98af11816211c61390f513f219c4a458c7b904e2ae2613c793039a2f9c2f88811070e2cfc4238c270f2607345f385f110220e1c59f8a6f188927e63c981cd17ce17c440883570ad22bc460589f907060e1ca948b3f05de336c4a78d1b18f6343c6818d17878e4642687c14d079220c4a03874b1e85340e57b8a69134931ee3af8c7b1061336e2158c7ba19e3cb24fcc793039a2f9c2f8881106ae211c7948af118161e6c3ce90f5078a31ec50d889d0fa627e455c4ca987ee069c9c349f984e2033460d81948fa71f4c3af876113f248640d394e698f71e4c5788c0b0fa23122613c71d2d7107364238f290cfe1e4c5788c0b108e21ec6138b3f18f643d44058d2b16ea54a4071933b1792255468482491d7e5aec81b81cc98f71e4c6138b3f108e2bc433f887b181650c4b338cbd188b1ca4b5d4c27908e2bc433f887b0f26302c11c89d121ea50c4b338eb3101a2f2407189fa95e3206455ccbdb0f262f62535d57318091e463c88bd8948f343c6064905ad12300a352c5eb1d5216cc32f965488a309242f68b29175650cc4178a191d7e1a92092c3bb1391035e40f82490b72085c095882701da159c482817f148e285450b8a0f1432286c725897313d227546568ebf113a035ca198ab9024905fe4eb85e70bd6559441585ed1ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x2424214874b18322d1c1b98311009a2fbc2e18b07158606cc1e28c49142a286450d88d71d7e2274564938714260af4004800292132af400f8211183230345a38b2906e62eac026897b17de044c5e885c3160e29e456189031212349c68d8d211d7e254c0d983c5189229ac7ca8ac9270e284c3ac875b01f60af462e4429957a007c1088c19181a2d1c594837306222eac026897b17de044c5e88b0714f22b0c56a8a1b12ee1c5c60286e3244a1b94226846f041a074c0ed89c3040e093c14482a91e7e138c7ca817718920b9c2144ad5925e2af400f821118322d1c59483730dca076c6488f30957b52541888b47175646c43b5805f062e283423b8717180a1eac85d8d4c95730be403b90ba80070f145358fbd01f603f40014a8d90463fea534d0572449280e4bd88fb28511e5e07683bb258909e65b18be1042e208c074830a822709e45948b470f2e280c6c6897b042230e45a3837917de06cc5df8bab009a177408988d514d604c407980d916c6475c1c18e05257d280e13c897b168e1e5c1088c1917de2efc5be925701d26062089c2111832346c69488fb022509e65a38bab165201344bd8bef0bba179c5018a690b664d34079810f0c7e06cc53588d7136a09e427186d684f32fbc13c8c1294d32d1c5d58a690dad29ce7518b6294d706cc1bc812e94d3280c2f384a710aa45242d884c706aa08bc9158be094072eac50186d7168d280ea4a85e712f6202c4fc801f102e21ea4fcc811015e0e224bdc9f9182631844fc8c1310ea202cc0c8b4712f62eac594804d0bd6075c5e885b9177e27e4609821118322c1c53c8ac301d22d8ca4a80d906e6489450190571326392c22688dd125e2854068806901fa2df41169709078a43cc204843503b6078c372860f0e9620da501cbd116c648948e8844d20ad27e64bd97e2930f2094076497b8c7a215629c801e8f3b084440b801e8f230fb4767843b14522cac44e904e8d97085c66b44bd813a026433e420b841611463018f6684170f141ac86ca837f085c63f41bd87e633f4a90401fa38211440e7830b16c630646068c130e9e17c400f8bab078a06f46a38b7d05fe0d6495d80cd097906f66509018803f007c60981bd142a1c3c0e785f10616306409a8935125246c45a38d4716c60f145be891905fe2f4453c8ac310220d5c59496df0b96473407e833f07de12140df8e08803f073c6098c19061606f450a892908a21e445d5809f00a61e74bf0820b003e08840fb91571d3d1e761858451039e06f450a892927961e466098b6318322ca42f583c506de1e446a38cbd16fa280c48c80cd03b63a747e2869717f63bec90d4791a7564062228cc19061606f450a8be1177e2d8c494882701da04241dd96e0839f30346098c190e9e0c2c5b181bd14323afc50b89d513d22854725812517de1e445d585410fba48dc2dc879d177e30e48838e7508a22fbc5838a7915862f449e38ffb104e073c07682b9057a40aa3cec791024a06f450b89e9181a304c60c874f17561ca45a38bef0e1e30142a087dd05ca0c2c50a893505f6014c44b96df27f63cc23c8c30b16c606f450a8e4b073a2efc5f796af18310c2e3c88b4706161e5e8d88baa86171e445a38c1328a62f8459481bd142a24d4413812b17a21e5c1ab8383061643346358b7c8f2f20648dc4791ab1225ea1cec87b19790ce60288966837b06f493a430b81da0c1c4c38108837b20ac3ce4125803a0c2c019879110561e741858033003a04941938c0d0f2e1e543c88339073a2d8c42a8b4719c217d45d592f50379215650d889d061600cc00e81250f220ce44519804873b00cc5e8874f160e2b0ca9083c505fe0d6450a92bb126a03348908c41073a12f61388be0873b29e456181d7177e318c48b4339861600cc00e8b7d0f2230341ce81250f1e12f45b18d4f0bea0ce23cec8fb29c112f60198b7d105654841e28a15097a474c80c923b0e7f601c59444bd80660ce65d58da72fc10c2e193801d1c3e1e7400e879110560c2c19c84bd23a62df443d8cbd13a2142e92b8bbe897b0c2c3ce839d103e10345b687910672007440f89f8881b2c14b2c430b803a0c2c28543a7904203b2185c40d074e207c3c8882b0f3a0c9c1ce8125003a2b0439f85691aa60e24188923b27ea215425e878f17b21e5c3ca830a90ab103455e83a686170bbc306860b0c6229645518b6d163231542e3830b10620f1c6f688b507e237ec53989508617171c50a8a1b11ae24d444e830b078e411a25ec125097a1e4239fc40d15820e9c40f8791024a342c25ec82105de03b4a7a83b5142a286c49a889d054a411c7f78b0e874f1e444158327003a0e9a206c79110561e7400e840d103e21ec65e8d2b104e5972206c01d17c21e741ce878f097a102c206811c897b0e743ce878f0f22049441588210df21bec8ce811d01da12641168045076a34b468384bd10c2215491d8e25142a286c494889d2cca411c39f48558f2203b41da839d0f1e1bec092882b064e00740eb8d0b277a50d49638bd9142a286c97d8929113a11340d7904720ae1cfa25ec499104221540cd8cbd10163c6c25e80cd20ae3dfc5464791803a26843c84a47960a4daa4d0c81f1cb91e463c88bde861703f41b188ad1bda231c45a9217034e0c2c07080148f3b0c9c3ce89a1102a207c00e8b6d17822f4c5ef89f99632) (ReplayFast.packedGroup 6 0x3064ab5844d0f7a2f446f18653125617545d54429903e000c21497b9094110a640f80030c4e30642148bef0986142c266d32f0c465eda261c81f0943208c00f4429903e000c313832913a202bc43d4333903e305c1948bef02e2180c60c82851bf24cbc5df90b713fe338c68d8f0b0dca1b8c69d81fd089a4f1c6d88885093e36d2194c1710c06207ca39861b0c2e18741028c19177e1b943a588230f12007c6098c17105e28546b8880725521c942dc8bd124462eaa0b8c81f02e22d8c19583570652208c1998c17003e1e24281880d0fbe369c1ac8b7c8667207c0b8830b16c50ca640f817116c60cac30186e5040218949978c1906660ca460b4333903e2efc37281db16c6209c0768109077606dc50a89292aba2ca2195c003168e0dd460b417186ae05c419582050c4a10a4250805d2ced0caeaf7833282e305c4195820500f2143cb3b432b86ae57bc19544a188524a6c02e93110dc910a61ab832c8653207c185c377165109fe13f8baa85fb1c945d54285982e304c5f791c128fe2eac14282fd28122fec1858475177e30e47578a151ae242dc3868c3106ae0dec6028b7d22262d1a185cc19182e0c2c4ff8d1b1d550c2e403837106f64ae217ecc1717de16e42e88bbf23525ce2142d47f1756470460c8c1718262fbc3a5875d17f60a142e888e1177d0a1660c875d17f61d2c5d58c17050a30e43938b471a760b8e6f18b62850b30643ae8d2517f509fe3928c12846b0c3448a420b91ee07b20dbca73172905fe157816f00f100760898003036e0b8c8a2801d17ea2f6c413882302fd0076001820b003a208c0898d86841706dc089914505c6361c00181bf1582209c07690cd306628845148d1b113a064c1da94c4837f2c9c7278b7b179e2134511893517be38b40ca41b7842e2f6c089821717aa085c4fb417393ee2f5208bcbf90e3a3042089c1130006014408b8d0702e617b4684887b085206dc0958d37037e1b944128a0d05fa03b4a7494f721761e3c3c841bf904a510a0dbc17300a225c43654173822e341c0898173036e209c5ef8b5317822f6c5d783c5039a28546988b18836f000c00e80ed28860a14a7441739046045c001882501da10ec5a9411780a2044c00182e31582045c00e8173042e209c4b880ed219a3b3c5118a21145224d468d889d02ea06dca938b7a836f0ed47c3842b05de2cfa0bacb2316ee38b45e54173822e01440b98971037e2f6a0b9c11317be044c1718bdb0006014408b81730cfe00742578175304a21345108a251a3627a459b8bc114b22f64325874f05de478c3ee4175822e000c08982e32a72288c09a8a211a3605d45ec8b370c0628a444e8a2513d201440b985f5003a2b04177874f1f0e1c445b687dd075a12845eb83f30a6e3c6421884d1034a1274359867d098e066c04c83ab2f4e3a7a0bac82f28f22f6c75e8bb7164258ec5e44173803a21ec9ba8bdf1a124cfc7fd95391446288472581351a36082c8138ebd17cd045e08982e300a2000c13f8117196a208c4c393bd0a5e1dc49ba8ffb267e4c947ec411782260b8c13f8ac10006209408b81fd0dca3f8c69c878728da06dc11a81fd0dca208c373802301da3c644f586b30e8618fc37d8fd9041a288c49a841316d9045e08982e3104a433407680510bea10a413f8f1923f2000c41188850932127c24e817302ea0cc408b820500f204ec00c87bf1cb21bec85d820d0e962f7c5608e9916d905d619480e51ee1045e02884290662081403c8f1b022e064404c81750462180c35386fb09a61e3c2269833144628847258d1b1a520c2a0b9d33f00060eb419281730dce1b944f5874b1a7205ac359863f2c4e36947818bbd0b822f3a214c54f08e6134a185cbbd179e2c9c2e093ac85c734ac8bc8d4e84ff20940898d370dca1b8c10281fd05c611cc10b8051000603b413f8ccd06161d2485d852309a217d42f68d0b1ff63a3a185c78f0a6614a4a7e84d10bea342a171c217000628d441280ed05c609fc3a4878f05be0b849068ccd3066288c5148935113a130c584427f81da085c0018269112a09fc9068ac1199a2f6c1da8b3705de463cace8ab485fb17b42da85ae85c71f2c9554285876a1e4211ac8850dfe1be43a191dc8227206c089420ba77a212c5118a27026a3afc768868d0d16167c29b8483099a11342bb8a4e8227044c07688a10011044e40c881b102e000c0768785198a0f640898e350dce1b942268331019a433441d91f9101616e42f6933f17b646bc5118e4b126a15ecb5041138f0a331403a811308d21b8c40d80ed00a220ec8fc8d2b1016156c2dc85ed17ae4f345ed933f1ff61c44bbe411390361e1440b81fd050a33141ec80e5132a0bf44508411000603b408993bd267e3fec59b8bc116da393458c411380a217b41a98cb5093608d43e282e300323cdc7e8400390aa000c089820b16c60c2c2f984751aa627bc940878909a61bac2a898128617044c1058b63015e6062105c2111832044c001897b078a082c61c8dc50e7e2852105c21118320c2c5be82ff04150c2e6a98475197a17cc9a787ea8227280c9138be10a720c2c03589a08007000c5b18bab168e525436b80af2361000e5a38bab165201344bd8bef02262f442e1837300062efc0eb80d903663db415ecbe1103230e2001cb471b1a2af400f821116522eac4bd811317a2)) (q (ReplayFast.packedGroup 6 0x29c462146258a9a1edc3f74581903e156c5ee858106ee2c62310c8c517ad160640f85811a36380c6c18c910c27076c3338bd48b031b342c0455b8ab6073c2c0cd1b1c062074083439b85364dc41cd455b8ab6082c5f042738ab6082c5f0855b1a3620ac01982728ab7073c105855b103e042c001455b8416207c0468d8307760c0410b854f039e082c5fd8d1b0ab652cc609455b965217c45f785691ad6188400141cf841620ac2ad8581103e000c812824917a2184c10b85f117de2ca441181cf0c431fb4bf546138b02207c105855b204a09245e88d8307760c0430985f117de2ca4bf5881f2e0e000a309d6e1177d160668d8ea30b022db4105855b17c200cc5e9882b26ea179c5e0826b163116d6b7284c68b03082c5f08d1b077616047c3859f903a2f622c0c03317b621a4910880d06ae2f4c2b9cd831922076c02f83bb06020c7465f855b0412346c6e28b3715462c645ec88bb1c063e5427e93290bce448c53e8bc08ab7360c68d881106ae4f7a29cc39f074a060c84944ff891224f2168c3bb06020c746488311150241cca9e4273a6ea3a8a105c93f1a3631241f68dc50e965664134820b04e61b34083853905a233bc68d8c4904e61b34083882309fd153e408858b06ae3dea27fc27309fe1b346c189f289ff082c1c9920b18c2082c68d8dc518921d2c49f83ed2b3209a413986cd020e0b44423831107263fec5e08fd91452227427f934b27d61c24b5544ff9fb2288c49a82731a36371449f83ed0842054c62484fd2b320c048be82091b060eec27f8357197e32448aa8aed1bda0704bad44ff9fb228a444e8a23026a24d446b8d1b189224fc1f6959904e61b3408385390776385c6e2842102a613f4180917d0412360c1888393102216e4aa0982d00023de488f8c5321610b4641583930f56450c6a687491046112485d852b00ee1dbc27f82d10fde0be443a8e3304ae4dd425b8d53095114e66c183bb0602370c294c823163109ce10587cf1a36371449f83ed0842054c62484fd0e960c048be82091b0609cc65f8c911162076c4ed87670e5a143e3728106885f346c6e2893f07da10840a98c4909fa001433f861284e70c446838d1b1b8a3124105842f06de0d643e7893f07da10840a984fd2b320c048be820907762c3c8fb8a83162a28e46a389db1bda44dc3b3827321fa1ccc7178916885f0dbc1ac8d1b25c610bc5878b1b10ea4b72217c3111a0d082e68d8dc5127e0fb42108153189213f4acc830122fa08246c183bb041600ac05b88b1115a37b447b8913118e359421785291896143c4db836f01be15bc09b808511b22562287c1c10a1e07b2294cbb91b862c8a287cdc502a60c441c9823929d2548414684c3810a04da217cd1b1892371427e893f07da10840a9830122fa08241dd8d832b32082c01588ad118e22c447b8ded016e033430185691d3a037c1b78c910382001c0f6839b0eba2adcbad8bca84170c74190836d06de00b40e08b231162312c10542098c62130c56f820915fe029c0528d831a360eec18083ed1b8a10bc301894d195a143c066831d06de2b1a287ce9d15c6368c575827115cd1336573882315ed082657384cd1a36380c41182088a171c1c56844cd899a0ddc56344cd9a36380c3a584cc8a071c4c56844cd9b06417c64844c39b062b1c1dd83011b850e6e3698cc8836f11d42f7858c82e3207c551408d903e2ca40db8c13011a2fec0b8862118321d7430b8bef0006180c17d8bd10b8e21ec0d989d1197a2d8c5d5854124a105c640f80030736209c5ca8bbf036e304c0b8808d17f6180c86684c30c3617d42f58ef51831130e5df800317de5af4250c9d10667470443d41b7903e05c45be8603036e085c077881f16c6084460c882702122efc59480d906ba1e5a0dbc81f000602340db810b9046042a0dbc81f0c2e2fbc1088c1902e2000c30181b71aa60d5c1c38b2916c606cc1e28827219a3742194c9b916f906de40f808d280905c640f8003011a0e140b89245042e4cbc9a58b2900a61fb4ba98b6282e3023440f8d950005023640f808d103205c400192dd1a8e1a8c250881f104e000c9ee8b631652000c18887ed2cb905c6413881f0666185c5df832928e6080411c8819182e306404681710d9a180c5ca81b7089a1bac3a58f0b142a35c495c88070ae6306a0dbc81f1652176440389ff19c6346c2bf8f1f036d0cce1948819103e305c04681710c062fbc14284cd066510a63898baa8667207c60c8bbf216e27fc68d8827036e20cc10183ad29ad0ca640f81711032305c1948bef066610a44ff8d1b0c06209c60c8d29172910a640390b70bb646f45df43339032207c1428bef182e30640b886030f123c2c3118a151b8e2efa194c81f0c2e2d1c40c8c19104e0ca440f94248653207c60b83292195023640f8e5d011a207c1998c050942207c47f8c12811b207c1998c0502e2180c2148c17011a2d8c6fc9473265e2fbc5df90b713fe346c7858d3b08d510a640f8003099a085a046c81f062220ac19981710c0610a45df8217182e02345f7881f06663014bdc846b8e2a2d1a214c81f066630149978581099a5492199c81f16fa05c43018429182e130c5f78285103230641998b63011a0bfc1e28bbf0c4611ac52b408d96c6023460c44c3903e185c5df861b16fa10a460b832916c651cc0b88603103e) (q (ReplayFast.packedGroup 6 0x60e381937706a104263258bc0811b458c346401f80f249c46bd40038212000c00f84810119042604680030306085443a810925ea2d8a084cb29011a08540c1879d18320f14188801f000621d487d92e517a22efc06c836f11f62e54084931c842b203400192dd16fa0234594801f101617ac5e880fd0f3a30645df8bab06ae0e1c5b182ff078a12ca0c1c01f177e0234001966f04ee0d5c1c38215070a2d8c59485eb16fa0bfc5e8922f078a060a13bc00304f2007cb378bbf011a270460c8f83182621d44e88277248a2ca45b185eb16fa0bfc1ae8bd1078a48ba13cc01f3031030637186e508ee07dc1008e3f00f1007e5f0808d0be2208c64d801e8177208c133408d81820234199880a811b023405d4277afbe000a046c003018233845f780c1165206cc5b18be1011a162c0668f3300061fb43158b7c81832fbc00180bb0ad235ac59480c116c6215410887ed06523062060c003018220e425040c1980a02ec2f98bab1652000c13b8b6301821fb4ade4277980a000c13b93dd017617ccb494277817617cc1798be0836f03a480540bb84f2000c05d81838f3a3062060cc0516522df42dc8bef14f22c1c2b485f31ad62eac060894d036637c479840c1891203f41ae8c4f00b639847a2848512b63a2c63a40bb81762df45df8bef0622495a05dc38522266062005c5e92445001e6c185810306002c19580071bea2ca2003cd8307760c042c0818300160cac18e80cd0ab6305c5a3961517f60c440048007182602ec0ed8d1b018209dc41b860f177e06dc86442778eb2017c60640c18b02060c6c1855b182e002c5a3961517f60eec05d81db1a3603043338836818302ec0168d830b02156c0c18c1700162d1c826820917c20c44004867f07760c04195831d03ba2b0c4d280d305224562005c277047202ec0168209127e346c1dd83011c0620cc14d84fd11220e6c4728959051a030400581c129a509de2c081830ab6305c6c18d1b077620cc18583b88307060c13b8d1b077620cc6c183112dba3ffc00284c30a51060e13b8d1b077620cc6c1823903060dc41dc41839a36380c1dd883309fa02ec14d802d041224fc1808891073623940c1428d817624fcacc81c1018109de68d855b1c060eec41984fd01760a6c0168007041224fc1808abb07da566421081c102a622c44488ded13b6268c13b895920fa030411c842e84ef0a6c36987330ecd060e4ac80c10016070435f839e818302ec68d8e0305360eec41984fd041200b44588913115a23d444888e5127e0c040f68e1704ee030409b808503060a32294c3b90602082405d802d1a360eec4198e0309fa0e6c4ac829b0cfe360c345831c898702ec68d8e0305360eec41984fd005a001c1048d83060258541ba831d077245c4345852886432c649478bae852300ac307856f0d4e22b205dcd8306020eec190802b000e082449f8d1b1c0620cc27e815d09861b3405d8291112245c447289590e6614e2294cd1b1c0624fc180895907da1cccacc42919b060c041dd8d1b1c060a44aae875b074b14a459042919b060c041dd8321127e346c7018291074a02dc8be8183106605744db86c306ee40ca361c301127e346c8be85810ab60fb460b40bb9b060c041dd83211a3620cc0ae8e03136e156c104893f0ade02ec361875b052245f41d28183026e238c46380df06ee481a361c0bb0ade057427e802b112223241b780de8987360c18083bb0642346c419815d1c0600ac4db855b020e130c2b780bb0d86037c1bb91168d87346c1dd88331c0613f42c08209127e0c0446188c91aca2244908829122fa2fec35fc3a507fa04da261cd8306020eec1908d1b1066057470184fd005626dc2ad820912b2130c1bb80cf15762fdc35f95cc89870c044ac8d1b1c06041c3968d8307760c84419815d09fa1cfc01589b7000e16042ad8209127e0c442618bf715562fec8b8837529020a448be8ffd1c660e945f880b70d8a1b0c445888f11ca244c36b44c39a360eec419815d1c0613f40158209127e0c04908920f112222c447288c91226267c26182768e7f001c1dd8d83136e156c60786cb86ee2c8a003c0070ad2346c1dd85811066380c27e92b50412360c188876f0e7e00b4365823906ea00241dc8c468d971dbc39f8d1b1c061d741dd8833256a3e1c49f86ca8edf0e4c188882b1a36156c3e793f917b9001e68d82090ab61dc453885810f9e2eec1df890b1aca37cc60b83bb1066380c49f8d830602001c3b783210ade034c26189590dae0e823b8cd1b0b021f3c701875d256a0eec7c38833127e1cfc3b88bbf000e1b2e3b78153294a1b2c0e092db121d1dbe0168d1b1c061d741dd883309fa4ad47c38209127e0c0444888b10736239447b891312b207b436580c10edd1dc639f802d1a36380c3ae83bb106613f495a8f87041224fc6c183011be60efc4588d65121623dc36584c3063a0dd40f6800b0edf0704a6a44c39a3637cc1dd88331c0624fc180856f01a6256409b818309851cfe68d83bb0b0220cc70184fd256a3e1c104893f1b060c0418889b706420d5c1ba8377005605747fe8891116222b447288c91226267c2b780d312b2130c1f286d71586508c7a991ed18091b5e1fd83fd11b25e7a261d5990842130c46c428d851a5662365c3bb06020e84a5282c305191a9e8df89588d1715bc4d246279576) (ReplayFast.packedGroup 6 0x2945038a091a42227409784a101e633ec583442185222b6c56385e1084204a419b80211596028c05280a915be5d0c38f8a05140e2bbc4ba8d210dfe04c424180d909724e7c567442185221082266c82115ad12860948ad3066e029c05283f3086110be1488adb0b920cdc4038a071a42085610a8ac686570a4456d85db02522b4c19b880713fa32b4389872515e62bec37d8cf90f1e0cac583429189422bcc053807f00fa01ec02c80550152015c2818afb099a1e3c287809b01321c64577829129ce1f2464c8ae30a7228144f487dd0e9e10ba29cc337100e4aa42dc8529a3522b7a287c4cd09422bcc2878af70f7e1e1a287c50315f613343c784a115e6029c05486ff190e2c1c28787dd0e9e42ca287c12915a6279c656832b989a0caa280c501160d142e35886fa8a0712845798cf9160e13343c7850182522b4c19b83f32b7640f442644cd89421bec57944a18c6204a4569833707e656ec4a68cad1bfa1332217c81516050f661ec8ad686a349c4892421582522b4c19b80a3014a0d42104c70d15f504a62178acf066e128410a85b90a0210bc567833700422b2c05180a5158e17642f08adf15b6389c57c80190446082456b840506aa03cc2818951129e235c68d8129019a26645818dc50c0648fa281cacf0466206c58142098a0210bc5678337075e5b4c1808951129e24a4104831d160603348f5450195d644c42178acf066e12864038a09113a5b4c11983af1606206c56b4215842a2b8a240c6430c6110be02b805900f601f403f805500422b2c233942f085e142a233c3810a1910be010926d1595108656d807f00fa01ec02c805500ae140a19bc37d158d09de0108acb0e3e2bbc3c48d3a849f1c9456d402180f601f402b807f00aa016413b8ad100421c5457f402180f601f402b807f00aa016413b8ad100422c0c108871115f500860108afb00f601f402b807f00aa016413b871115a108ce1e296d2804300841bc8ac682c7085c5734021866e2b3c13b8239049e5b4cadd83ad076a0f9456b84811c6a26549068d2d03a608cc86e94c305ae0eac41381630041093e19b8acf00f601f402b807f00aa016413b8ad1014e028c4a8894d12aa216c6568ebf0e2e1c2c56d8aef0c7a10847418b07085e353c0ed8ad30426093a217c07b00fa015c03f805500b209dc568805f29ce0dd46fe8ad288432bac41580a5015216e41dc85f30d26207c9ba437587064a5219bc07b00fa015c03f805500b209dc56883370e1650ba19bc3c506da5b4c4a78d1b105601ec03e805700fe015402c827715a2371419b871715b50cde301863d1ece085c9ba433388ce162213cc4a50d4909de02b807f00b201f402a807b04ee50bc13c829100ae016403d807d00fe015413b942f29ce1c7457d821116063c441088b0300d610bc5674277866e2b6c210837515fe08440578b03159e14a4250837515fe14a413b81db066602bc56783370a02143a294c0af06da2b3a287caeb06662c1c0578acf04222c0c56d8239014e028c052824f041a1bec91286ff0906143c2dc83b90bce26d456f8ac711ae47ca287c78f015e2b3c1088b03014602a440587df0dc60f1422696d312a2253c4a689731a3632b425c8fa31b89140658382111606240c261c20b06550dd68948337866e08e413b84c306ea1bfc37c878f0d621ed43d88b0718d214045718aff15ce209c56b8ecf144635c44f88ac68a03043c6798ae686eb18f4108923b0df22bac5818adf06ea04ac57144c38472461c57f923b0a010cde11c833715f6130c84b85018666044a261c337052211d4470956b2642130c7b38afe8987461c19bc49f15c6126413b8239066e2bfc31e8211015e2bac581923b15be0dd437d905703a61b844f59775040d0dd630385bb0aba1e3c3d88de7160d0cde19b849f15c60dd431844b381e63c6a1bad1a90b7217bc5758ac70c863c5c1bf8d8f14cd0cde56f849f15c615742df82771d9a126424181db014e028c19b8acf040a07f403c80e506f64aa450289fd1a4e016c12785a3041a03cc24c86fb1fa21ac219bc49f15c615742df848304ee076c05380a306ea12cc50289fd1a4e32b402d824f0b46083407986fb19f21e3c583884d07ca0cdc1aa8ad289673fb4563427784ee42ca1ebc863022509de1488277159e015c03f805900fa015403d94e707ae10ba250c0a3014a18f46308ac715b62b7c06c85d702622354104832b86562b5a217c3c506da0b1e16396d287af01fc03e807b00b201543a586e51e2109de1eb8aff158e09dc1488b0300d62bec21789ed113a0de4b6995bb075a0ed471a8ad709032b4c1f983d990422c1a13bc3d715fe0a44108881b15f62b5c217837913da2274add83d907ce09da217c05700fe016403e805500f6539c3e78125014e02a43ee874b0e9a1b9457744218e522bea1ebc05700b201ec03e807f00aa10bc1eb80cd0842028c052929506ae201c5038d2102622b1a1ecc3ad2da50f5e2408b0306620f5c1ec87210e562bbc6628ada89032b1c1bf842105220cc41d68f9d0e96143a217c721285d108640187211e762bba1dcc5b915d62c1ca6795d90c860924571435181fa04ba199c8470c610cae4138ae68653209456b430b8ed60a3418b42f38e861bea148c82315cd0a363d588230e9214048b48d4c84f31c8457f42779c6a2b4a10ac5cd158d)))) (q (q (ReplayFast.packedGroup 6 0x211c1198abb007e01041b8870715560cdc55383b904122adc4398abf07b22acc6be89cb139e346c5028dc5100e180c2dc8713152e2a0c7f6912515350826119820887b308cc55d8371157e21dc1ec89ff000e0b1e1638a9287b308cc55d870715561dac0948a9f100e16e43898715062e1b9454b8a8703ee15542348ec3021a2be4336801887730cdc5538041007e08cc55d83710e0e2aac5478aed126624dc6c189cf1afa1c345598ab70ed621cc3728abf03b601b219bc847046619fc43c833704662aec01f80411afa273c502912d15050cde40b8ab286571c54543423384662aac1958705156d0cae195817104662aac1088875154e2afc5618129153e00f4384870b152e2a1c73d838515062a3c0d983f304ed0cae1198aab02522a7c54587090e162a5cb418a86846708cc138c171158508ce1388233108e2a1c0948a9f0e222adc64e8009065303b4163c827154509c61198a8704e22afc10882c684e308cc5438271158621a4163427184662a1c1388aa710ea0b1e3888ab684e31bb45518217150604a454f85e7007e00f40208d151a9e0d5c54783f3068224dc49a89cf12a235f48bb8987156508ce1199589151508ce0948a9f02e22b0c3768233049f085c5514233913e2afc01e85e71a2a351c1ab8a8f15da0bfc7538933078a180c6c1854e825304a4551416395523d92094c129157608cc55385c5103e2b0c020803d0c86169401f8162846f1c4c54b423382522aec40f8ac30b2600fc0208233153616fc0b19248846704a455d8713152e473c10ac707155508263868aba82531bb410b81290be2185c1048ab70e0a1c3c5559125152d082663082168253207c561803f008204a40b1c99b139e35f44118ab28253207c5618aa70c8600f402085a50153171c54140a796d216fc5b540a590ae2eba051d44d173217545d6407f9d8e2d5203ecbdb04222f7203dc0ed00b2288c51089350ab6280202ccc4d028e212a02bd827104e60ca02ac6e7088a3222027c60f200900a60108029114a013a010c05700aa016403d807d00fe04a457f80a715a22b9c10b82150be2008456d91cf02c60822010cae702522bfc0538217042a59e42268271019a17c4563802115c601ec03e805700fe015402c8ad10146029405484890b9612e44bb88dd19b204c210ac0a70c622b1c0108ae300f601f402b807f00aa016456880a501522bac24085c722b6093c57b83ed0651058e0948c9b15fd0086053812915fe008456582151606021c0b1421580422b2c0948aff042a0e1c567838515a60bfc5638357078a08cc4a8894f1252346c18e8dc3019a2b7c74e86031b8908560948aff1a2a029c094816315fd0826a17870515f5029e318884700422b2c0948aff014e2c0c10a8ae3046e2b3c67088390b722bec1048aeb0772120412789b107ca32b49b5889915a62bdc1fc8328841304a457f8021159608dc567883915f6338403f807d00f6016402a80570bea4bd4104423780422b2c0948aff058e2b4c1c28d47044e203419585f510ea014c44b823726c50cae0948aff00422b2c1638ad31a8e16e410a8ae30c622bac871824e858f18c40538b0302522bfc05283f306b24e1c261894e842b18c40948aff00422b2c10a8aeb0bd6351c5698ce1159e029c5818847014a2b9c6b9882701e6433413bc3591549085631880a716060084565812915fe029410a8d4719c22b4c56782ff07e60d6411983c512a2374449486030c0e153c56f42158cfe2c0c318884702522bfc0108acb0bce2b1c56f81b728622b3a053c63100422b2c0948aff00fe01f403d805900aa015c1088afb014e27044088aeb0b72206c56b83ed049e0854571424f814a02a42408fab1b4508de16a8da6842b227c73d8209a85e1c6c56d40a78c620084565812915fe029c05180a506ae0e1c1c28acf158e2b4c1f982ff0862254446b893515b24314571820d2582021c64c8aeb15be403c83d4129865608dc581805700b201ec03e807f00aa0824a17871f15b61c6457d855502522b4c19b80a7042a093c583886d10421fbc56b874b11bd093e02b805900f601f403f8055041250bc3838af30e3e2b6c13b820d02522b4c19b84a107e625444a689351ae232b41a08807113603cc31f85970c762b8a11bc81b04ee08340948ad3066e2b5c40a8f25160e24d44a884a0842b015c02c807b00fa01fc02a8209285e1c6457d870715e61e3c3d88500841308dc57d824f00422b2c1048d3b159e0cdc05180a511c22b7c56385d91bb203646a24209846e2bec19b80a701521d2c1048af30e4a2b6c1638807140a281c4f48d210fba1e3c6cf821515c50b1e11b8afb0e4a2b6c1638ac6841308dc10442c78b721764294423782522b4c19b80211596029c1ec8adf046e1d2c3bc877b0f122c0c16388df078a2b5c567820301d6516a11bc32b04ee08340948ad3066e029c0528421160e08dc1f2843112a224d479284cc8843008456584212f7908de43693571a0a1ec48ee8236806b1e3c3f080350d6e18fc2dc8ccf10950f6619b83d9100e1764563442184ee08340948ad309420fccac3895087b3282444e89fd189e09dc106812915a60cdc79284a107b10cae5758631066e12844a88d7122650a462f28c8a84ef10bc571832b15d60a4456d8ac70bc210842f185031bb22b3c3928f4104ee2bea281c3370146) (ReplayFast.packedGroup 6 0x20c55385c5087a0102041c081157600ec54380a90106042c0ca8a96821702043958aba81531c84555403b950600ec0408abb015217340858081157627f46ec84671515042e0948aaf1b4e1e3c6568ecf058d02a60408abb06fa04a455782272ca2020c54f8af50d1e0d1c26385b10bc608cc553403b81022aec555803b0e3e2a5a01dc0a915062a7c0408abb010600ec01e837d0466173455388070bde281c690812d20b62a8a054c129186e2aba041c081157604a4557803b007a2a6c0b880a9150e2a0c2ec837d0466201c55389fd140e016c690810b025a020c0668a8b042a2a3c113825f0702366c9b58aab021e082454b849f12564e740c1865b0d62568210ac081157605c45618a9b150617641be880713fa313c01f803d042908de32f86b0842b0fcc6f2420981021c7c55d40a981022aec3958a970e4e2adc0548239153604a45578a8300a208cc7368aa713fa155402d810b093e17a4268410b81022aec54f85bf2491035e35893588153020455d837f1505020e0408abb007600f42ec90b481030204553808300b6035c54f80a9008102060408a97006617d48fe8ac3157e042c6308ab704120854555420981022a5c0858195a39e2a8a085c0d7153e020c02d8a9b24921704541408391a6035c54f8083151e042c55381951505010601e80410b4a190c1384195807600f40d983630b8e04ba085c083151e04a45578081152e035c33f80330bea47f45618abf02162a2c0138ce1156e2a1c00e8a6f049d042e01083f3124a2534507803f007a28ac76c8dc518920bfc1ac83c504ee24e40ac930709fa0c744ae89a50ae24922041ca0f01022a5c041810b006617d48fe8d4f1a8e2afc545863d0226312455b875d1555042e0418a9b11a604a45578081152e035c54f803b007a2a9c2dd810b15160e0c5418a6b150e10340db881b1ac5042e0418a9b11a600f433b8a828107234c0408a9701ae2a7c01d803d269617cc5438d4f15062a2c0418aa70b8e29aa041c081152e2a1c507863d11422adc55f871d1b8a1144555408181ae2a7c04185c30101020e54181711586035c54f80830c860206553810b0be205c456180810e361ca44448aab150e2afc060874b0329020e06b8a9f010200f402085a5133625d40418a8b046e2a9c38d8209155508de040810b0be2338419540838082035c54f803f1f022a3c02080d7153e05c4561803d0b4a04d4511808102522abc3948695150d0206138802101ae2a7c0858129155e2adc6308aa70b86084455f8083010200f451580410c8616944cb81351a3626d4511906119da08dc555806b1e962a2c9088c5b078a277c70b87a8846f084455f8129155e02bc11b8a8a82172a0c25780d700a60c9c1ab810b102220342fb887506f20dbc54392651515042e1938aab02160dbc545410b864e0d5c0948aaf008e042a193c4af00a6035c54f8a9b0b7a04a4557832715560ca454580af24ca2adc195c729150d0ca62ae803b007a036409688d300b647a2193c0d7153e2a6c2de855d02522abc01d803d08b201a406c8a8b0e462a1c41c810b8e362ada06bc0d702522abc551832702162a1a193c0d7155604a4557872302562a5a127c71d155508563ae81950e3a2a1a0cac03d1a8e33845478add1515035e0948aaf032a04ac2b38a97150e085406b8aa710ea1ca455b40d781ae06541c18a8b02522abc5418567150e04ac54b803b007a177453588d50e522adc1088abf046f156c194421581ae06541c18a8b02522abc5418567150e04ac54b803d10163acc2f58a9b154e19dc46a8ce30e5238ac55b8211157d06565518a8f01ae0d5c0948aaf007e00f440f8ac3032a08544138afc832b206455f80d706ae2a2c57689330ab6065210ac0af10460c9a06bc03f007a39ec4088a970b7217ac5538aa3103e209c5618a93042a2a2c06b8a8f068624dc4ba820881af04a45578215151602bc68a8aa3102217ac41180d722b908560948aaf1a2a2a8c4138a93102217ac5538a83153616e406c8301042a2a3c2b38a8710320dcc55f86070f2d085601f803b007a0d7495e420982522abc01d8041015e2adc3948541150e4e7c25c4129842a08240948a9f0dda3acc1274233807600f42ef81b31ebe201a10acabb042a09c2111c66f2b0508561ec8215151e2a0c1b58233154e0cac3838aab007e01043898a9704462acc6be89cf144a37f2111c129153e17a43b591a91a762a6c54585d9044508ce01f8215151e00f47068041007e1c1c55589371276273c5048d7d100e2acc38985d10ed62a5c4708a9a842b0cac541821515161c1c1118aab0b7217842ec83b884470ddc01f803b007a01043838dd91556281450389cf1a421c346be812d156e2acc06c876b1536238411b421588ce0852104c209151608cc55d8223157e1c1c555870d0e2a2adc6378a86844708cc55d870702e22aac2108a8f066e08cc415887904122a2c0948a9f04662aec3898715152e2a1c2f4820307025ab4a1b9001044637a42d84421866e2a6c1198abb007e00f40b88ac307e6379449d8a091cda2a0a19bc233157600fc01e84210e0e2aac19b89fd189e10bc5478de51d220fcc5498821158510be1198abb0e0e2aac1048a8b08ce0caa210cabb06fa2a0a19bc2331576201c38985b9066d0826104827087b31c3455b43b995360cde8d48a968413)) (q (ReplayFast.packedGroup 6 0x2f5c58c836307e63acc2f58249175e2f4cb6581b301da13de27b8a530ae514f658c8a590d861b4c5e08eb31175113e1f4800317be032c5eb810916320fcc3cc884d0e222cdc4e8902d16a5032e58c810907d2000c406880b01962f040718bd323f217c45cd8baf0a7a2f7c227877a8a7b042458c83e90006032c5e0836307e6200c03e881710362f6407688e524dd032e4018d09173614f403e80cb210114f640585eb17a63acc5d78d091736203458c8bdf28622d4c227c06b070e27620f1cb3710061c4403e410996da4b741f4810917be08444b8895c82132db496e8b3702122f6c1f4897121f104261f4800325ba2cdc52c880d101634ac1ab85b916322d4c1e2853d17a618f46308c9d17362ebc99f8bc1009a19c433b80ed0212285472588d71252474422a90f3239a102422781e282130fa40018bc1267e2ebc5a9880b0b722cdc52c8c491d8215cc27487b70ade04242104573904a2f622b7c4e90f6e107c67b84208a7b202c2dc880d06ae2cdc1f480031006296433f9431175e37547598bc11ff60fac624874b25b10fae1e281b31d3618343058a15141e28644948135195a3afc8e691b30596110c564856f085d0fa60198bd30fa608445ef880d06ae2c640d98975076a0fa45e08eb3175e4dd44198dd1142a0f9c7258b6d1c5624245a943e98fa608445ef8975076a00cc5e98b19036620341ab8e830b7220745ec880314b209ac5b692dd12122cdc5a98301159a15cc5d788d5129e26cc6ea8d7514260fac1f48ac901aa0bac21083430f6e182c29e925092eb211c79847d397b620745ec881517be1d3c4238f31104200cc5e98b1912ea2db41358e0f1782253c6848d1b17362a8440683870fa525d60198bdb25ba2cdc4b98d2b16a525ce5e98847102a3cc45ef8581129e229a4aec80312b925c665e811292bb42b403e495b8df6233233ac09d013219d24a9d80d0dc924e6758858e926f367c77d8c970f662842487c1b306f229ac9b28130921321a4695490396ce2c4c5cc826b173923fe6018be5163e4fdc59e48fb8c7e18047fd48e59446238e49a94f091b3503c87f48d38a624bba464d135044208946f480191e6e323a13ec019080a464c34c80e702de09f41d546998d32402488884aa918b07040f748bd92f20d0a450c0870422228419c48b98126162a45ac09d01325c2a458cb171c822e62193cb49064e2d42457cb1b17862dbc07e9828915b1ccc2174557aa92514484a8556915716c49ae9008911f223c5ce48a597321c5c5e34895973a224659c872917d1223e38b8be48187202c43a80c29117119c97e40c39d06030a246c2ad091922261109076910f0d2478d458580e6567c1548a56865f080c6708387185e1614197440b881627d2441c0f3206121fe38a8b3090b734bc358919d0031215eaeb8b6289db185c27684e50a46026c87586ae89db185ca494439824a10e21c0c203070213b242acb1f0b9a2f1a41dcb1d0b9a2f123f6c15f098d1fae083882e887310e460447cb9fd223023e3c82f238a1ede3ad875906851e766bf93c486d30da45a1964316f11e5e1cb83428dd31ba45e9479181fe1144211478797ae373c5cd47859b822f1a1e1c3c32e5d195e1ac85bb126a195a3bdc9af16a51dc621083428c4f1c5c5cd40218042189a1cdc02107350d360109170807700ec010834c8edf00ec0108e008ecf008401d87c68eaf008401d91508b4f00ec01085a68a2b008401d85148e9b00ec0108eea8e7f00ec01091028a2300ec01085108e6700843ab41e3804200ec0f14703804200ec8ea44f5804200ec27a400d8076008400646d78076008492746d38076008461446c5807600848a740438042010a081c03b0042040a361c021007631b20a7c03b0042053a35fc03b00425e6a1dfc021077d1ade01097b48d4f0084bc546a5807638ba34ac03b004222f2345c03b2151195e01d80210cad19de01d8021295519be01d93a88c2b008430a466d80760084521463b80760084ae146318076271210ec02100760872315c03b004257022f2c021007656ca2ebc021007638822e2c0210076278a2ddc021007634d220fc03b0042107a2d2c0211f3115be010803b149514e601d923483bf00ec01081de8a5300848f3450f807641f2281c02120a9140601d90ec876f008401d83b6899b008401d901a898f00844d244c3807646b225cc03b00424032250c03b0042452a240c03b1105114601d8886887b00ec62b442f8076008462044238076008445c4421804200ec45a440d8076008421143d980760084457408b8076008404543b9804222421bfc0211161019e010806686e7008445643478042316a1a1c0211bd90cde01d887e8657008401d88aa865318f478e432781c62c32163cb2b0ab65b9a138cf091805093e29a867c846731644174215ae6241b2104c71f17510656938923e83073f845c84171a97a3012094d7851715042e3938b368153066c1d54083ac8a2f2a040c81b170901066788400807f209c5c9403d807a463459a403da55242f201dca8301022aec01d8a8f06ca04a4557803f007a08cc5538aa3103e2b0c1f98de5126a24ec5118a091136201c533863f0bc22a7c4958a96807709c40408abb00762a1c0208a9f01062a9c8b58129155e002c551408381022aec01d8a8706f608cc541404181022aec01d8a8706f6) (q (ReplayFast.packedGroup 6 0x33842fa8bd304ee06cc83f8bdb0ad217b499f8bc1072a012c5ea8a59103a291c5ec87eb16da1aec50a8a1b06c6252c345889d0c8a19043ed842284ef00545a981e3173633842f68bc10bea2f4c1ca804b17aa3fec13b8bd710722f6c18cc75d0c6e20ba13bc01516a6078c5cd8ce10bda17d47fd8569267e2f4c1ca838700962f5435c8c73136639e20f1c01516a6012c5ea812f17b606ee41c8dde825f012c296401594b2036400a85b90b82174c5e08bd300664b040018bdf0da6351c5b640cb81b20dbc1e292c31c9624a42bc87ff0639005606c804b17aa200c00a8b9b1db6032c5ef871b00f900560978bdf01b20c442b4804b17aa0dbc0dd89891326338c62788dd125e22744d9926303c62f0499f801516da4b744318871209100561b780d9002a1db420e89c883c70dbc401807d14b24b045808e7b17a642741c281b316da60943ed86930786130a0ddc36f100604bc5ef807d095e012c5ea823914b248745e092c1160239ec5e983850d2a06ccc128951136a288c3498edf109904be06c80cb243a15e45e087ff1cf60d5c1e292c48197392c96140a180962f549c08bda8097032c4018109000600cc434812f173606ec028804b1baa11d4847404b819604240018869037604bc5cd80510066218c0508809009611340f1404b94b2032c084800310c62f7c0198bd310d22f6c0258b53025e2e6c58c81bb166e4dd45d785d301420e0c5b6827700a24eb465a8df684ef0de417781b31326338c44e89b3208e486418c87db0d260f1c26141e3aad61b8c26981e31b761e2a0f1c6e309a6133c3ba905081430284084881d000502860978b9b1cf62f04084800300662f4c0258b5316322ebc2e980cb10c64dd40dd8b3710d22f6c5ef8bd9095a3af44a78a15208e392c1d680a1183906ee0258338825f032c084800310d22f6c0258b53095e4bd4840404b963206ec5b682ff01960424001886317be0f144348bdb00662f4c52c81b3159a2ebc0f18bc118aa171c13b83ef07e2012c41992b518923e5430584c30e960d1c47084a1085e2e6c3488487136a04d4914404b8212000c0198bd303660bfc1ac80cb10c62f7c1e2886917b6285450d88d7125224d444e812f12320cfc45384330096076c106927f166d078e084800300662f4c065886317be06ec5b682ff159a2ebc1ac83c510d22f6c2f381e31d7e0dd450a89291dd2246406681db0b163f1430185ab17350dd640e81cc83c70d641e28a19125a20cc2838ee8837706ec58c80cb0212000c4348bdb00665c1c4b98b36837706ec5d7880317ae078c5cd8dd52351078e0658109000621a467341bb81960424001886317be00cc5e986071b8a28547258e2b1631045643a923b022504260658847021221d45ed811503762cdc08990f8822b04242f881bb166e032c43a8bdb235243e2084c1bb166e2c641bc810917be211c0658bd310f606cc1ba83db015e48ec5a989011736078c237804d0bba04543a5876b0f121f7c62488290df6285411688d701ce0504259812e822b48ec05786e5141a0c2c414811512a608b489a885b2b02430a08ac0af0dca283410382af05520fa4203811487d3138c42d8f3e87b70dd458c810903760f6c4238bd7001203b45ef8b3716a620945ec8bd307d21d2c6248a0f195a5b0c5e08f930c4d0fa65eb81bb166e238431343db97ae211c5e981bb07b62db4c1286e91782179c0dd8b3704260de41f48935139a3c9c1a080ed01e620942d98bd9090635f21f4c1bb166e0de40848bdf12a2288c8bb8a530ae603b21edcbd7166e200c6a787171ba90dd60658109108e21ec58c8bd3036606ec59b837917be2ebc9ba94310ba65b2c5a980ed01d22f5c1ba83e903fa0f6c1c18e7b257e2f047fd80f3104a328c5ec43e983762cdc58c8bd301960424423887b175e2f7ca188b5301d2189c5eb43db82122f7c0dd8b3706f25b2c07685d30366609427b4375837604245ef837500be60944a18bd8837706ec19cd58916a506ee19c8baf03762e6c0848bdf0196296458c8053117650c43698bd316da21d41c28bdb0cee03b426d972907b50ce60dd8b9b02122f7c4238b1906720e146a384671a2a16e42f88b5317822f4c7fd83c5207e0f947dc882517b23d4c27f8bd6867304245ef81e3065e2d4a0f1cb1916da0d8cc128a5905fe1b0c5e085e7236e14420ddc10917be296458c81e316a60dbc19c8b6d304a0bfc3698515037622ea19cc1e316a62c640848bdf070a4d2c78c8baf28622f4a0f1cb1902122f7c423838719c25c7c78c8e7b195616e45e993751ff60eb40d98e9a8213032c08481e3070e080c19c884319550ce610892f48213200c03e88470212227c59b90f9113e08444508112821304245eb8bc103c6032c4388bd31632038cb838b6c83c7211c06588710422200c03e8b370e522e6c19c811282132d4c401807d21c2200c03e87991782211c06588711ff62f4c366823902122db46a38f5716320dbc0d985b91c96235c09a870f1baa2ebc45d925523a204c43028ec90de50426065887117822f4c0718b188197200c1f4800302120cd41f980cb17ae113c03e81e30f32227c4e8884d18aa18cc5a9444f81962f5c58c810907d2000c5ef844f17b6203429e8b53070e2cdc2b78bc10dd21c5c388c63d173515be40683e9000604245ef853d16a60e1c40585b90196) (ReplayFast.packedGroup 6 0xd4e0a383f3144624d445782631d8e40b458b426b84b209aa19ccb3904c62cd2135c00304ba1cb409282ed01da09ac771425d84ee09744238a8c85db209c00a42e98e522cd213bcbe704c62f22135c27717d21d3c1358be684ef17fc3a78263179209ae411881d1ff5098e321825d8006096640f8014849b308c71e42299df6127c3348efe83cb1c645ea41e390761c647f841df953a200c53f8f84839b12742a584d0817f02fc0b9c01517ba0dec4038a09113a2f841fb89fd195a3604218884f140e348458c824d2b2d02fe00a8bdd06f6201c33f8be113fa32b45e080bf043a37741fa8bd7109a1e3c6cf9068817f00545ee837b100e27fc68d8be113fa32b47ec884f170a02fc0b6c0490ae502fe5f0801517ba201c4ff8d1b14b218ac1e38f9d0eb615ca006c55d0b7e4aa44fe8cad00b6347c7a3816d1f360b2c00686a7017e1bc20b6d2a913fa32b47a389ff1a363b04504889d0aba16fc68f910f0cfe18fc0b681a5036a1abc47586031cee0d1a0b6cec1027218ac1a1884d0eae10c209cc3c71ba63e72097d2a913fa32b47a389ff1a363b042ae85bf1a3e35c46f184f518920fd43b340cb8e0e2f5203ec7b11b524dca00ac015166e012c5ea88031b0e1c2c5ed807d17ae2f7c065806b16a5032e02580151b0e2f6c0778b3717aa1c8c5cd886916324d1468480330452200c03e9375175e032c5ef40ef802a012c0528bd31b0e03bc5ed40f98eba0bbc1ea40ef802a2cdc0258bd50e461c42052c67f002a029407680ef0011029640180a500fa2f7c0258bd501422ebc00a8b3701de2d4c0f3836d078a20945ec8cdd0d76385c50a8723138e24a46ea825c81df200c052807d17be2f6c035812e81c71e6c21740a1802a012c40180e300062f7c2b4867f26ea02845b6804b17aa005459b8a590e9a2d4c07c80ef26b503e62b4801500962f545ed801d1339028633f8569014203e45ef8b190ba64dd400a80cb16a60e0c097804713ae517a097c015166e012c9ad8bd481f3200c03e80a5809600546c340a1802a2cdc0258bd526b619fc7fd8569267e012c00a880301420e0c052937501c7361c03e40a18cfe15a400a8b3700962f54401880d01421c7403e40a19ff64cfc9ba887b01d2029200ac0e32e0e05b40018015025e2e6c58c80f917a6038c10880a1175e2db409c8bc10bda39ec24f85b306a616bc0cf82590cf214d49ce416d902a0052097c803002a04bc03e40f9802a02845d7804b17aa00cc43889c123fa47e42f5800313a20e1458c8b9b17822d4c5b6845923a20bfc76240e39006005403e804b02e500560258bd501f22f6c050801526ea038c5a98ce10bea2672071c0f917b6012c5ea8bdf014200549ba80331896286c44e8a0f195a28544948e4b078a038c5eb8003175e18444a48b1906de4ca420489c91952077c5b6965923a243a41f2876e81f3038c5eb80a1002a4dd4019800317be2ebc025883916a62c6407c82490bea2f040298263135e2db207cc0e317ae20e45a980a1002a4dd443a803300062f7c6a3853d16d9038e050801526ea00cc0018bdf175e012c5ea8a590e0a2f6c43a89d116322d4c06c80e317820924409838501f1038e050801526ea00cc0018bdf00962f543828bdb10ea27445a986ed0b26038c5cd85f502da204c3a5838522c1038e025870917a9028658c804b17aa028465e8b9b1bbe028465e8b9b01165c1c7598b6d1782038c00181cd04222f7c13583a6839b012c87741bba4e6236474e40a180962f540508b53070e078c6ef80a116a60e1c0f1804b17aa20e436840a1811619fc0508bc103762f5cb838b6d039a21a437441cd83762f5cb8380a11782022c5ed8b6d05fe012c5ea801514b2038c0018863103a2f7c5ec801b039a182c3068a890d7628540f481e1122e1a941a141bb80962f5484280a11782012c5ea8a59042221a45ef80030d862db41c2870903c5028600a8603010e179c74e8bdf019a028207cc6d316d9028652c8d4710222db41ab86d31dd2000c4948869103a28540e68bda8117012c5ea8bd3006617c40018cd310ea21c45ed8bdf0eba33846a38b5316da60941e2916115ba323407c90e90edd005600a8baf011632f45cd804b17aa1b4400a8baf01162c6410892dd17be3acc4058b6d178217c43748bd304d625d2045c1bb16a600545d7808b042221a443a8bdf00062f4c1e28dc51432286c75f889d163206cc7de9825070a351c68a85b91ff61a32045c015175e2f6c0458bdf10e2021c4318bd31782000c58c804b17aa038c5b687052e0e2f5a045cbdb009606ec5a98015175e2f5452c875d1632028450d889d01162f4c01985f10006351c1b78b6d304a1b4c66d8adc811719fc00a8baf03762d4c02580a11436227450c8ebf142e275450a892916322f6c5ea875d105629641e2836f036616ac43d8fbd08662e6c40e82e905da4d2c5ec812516da079435d8c8119060bfc70783f103c209d47c584c312263f6c28d808a83c7200c6ea8810837700545d7971f1736012c5ea81bb17b6012c5ea8015175e5c7c4ce4015963200545a9838703c62f7c13b89c117a509de00a8b5303c62f7c40d880300fa0e1c0258bd504ee2744408886300061c6c5cd85ed1ac62f040718b6c84ef2f5c40181e317be01f4025894483c700545a9804b17aa09dc83f8bdb13ee00545a981e31736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15a402c881f104e000c07480ed16aa09ccb5a422b904600520dfc35d29e20fe495991f10edd052652e814903232d5458d825900060054413867701d905265ce8149021202bc1098890829315a405282590ad22f8c41580e9036e3ec2084c569014900fe01f802281df0cf4498812c813f26244929044807f00cc40c80ee80470424011863d164e09645f68023007e027c0748b61029203ba08ac9d301dd008e01f801504b230640848023104e274c00e84628213008c5fc8ba92c42008c01f89d317bd030e08a81b4813f0964084803f813e008c5fc803f1806030c2f996d68187008c5fc803f1806351c9eb403f8322008c5fc8b450e462ea401f85f30186096460c8b2718c22fb46a98383037e2d820fdc41f068506fe3558a3e83235c1c04f40dd8a321084adb409f807e318412c80c30bce14ba01fc02304b200fc06e8a770256027a08bc43f1df65ba473e411587b223b206ecc110046481406e85f1179e2c9c011825919c2351c5b08b7b1c9e0bfc3b689331b062f7c76581d10a9e209408a40dd81ba2d1412c887b25ba14ba088ce71206103760118116807f5a2c011c0dd02223184608803f175211f401180dd022217c44088c611822096460c8385065e393ca3e893514462f7c93790da8223064401f8ba9022230440df87292e0e2d120dfc111182200fc5d48023057611f2088c259183206fc088948e837f064406e8875101a0d5c593802716c22ef40118bcf007e005441380ed075e0c04632922f16f6113496e8a688323300c06e819118c2198a0c8c03f287d03760118bcf007e2ea412c8c1917da4f542e1852f01ba300cac28191104a302c49e83852c91064601f802301ba300cac282590a5e2c9c5e78ba917da170c9ea8c1901da523c7ec8841145203cc44e974708ce0e0cb5692be81bb0054723825900462c9c5e7803f17522fb42e193d51832209c076948f1fb2289c5148ebf113a1a34348974701ba3d52088c82701dd029612c81088047008c08880af164e2d8464e8bed014a05242f380c324a6216a0a4c259183206fc5de411182222d1401f8270814b008c64e8bed04b20292088c023193a2fb412c811102920e1468a8bbd042e02820a4c0c30bce198a088c023193a02bc2b380c30bce1ce462f40238046044433181490ace0644413821318bd0646011811104b22fb40508bbc8293304401f85908223008c608803f175217ac0888fcb1912076c23e881106ae096460c8d4719c23aea088c2590046042610b80ee8047179c12c9237007e179c60882591832345475981090046044457c838507062d145b081490d2e196c74e827d01da523c18083af20722544494854e829334541c185e715f2323c9a683490322052464a84770a4a07ec938807921be06520fdc1fb20ca0a9c0ec41918daa1bec45593771e7207ec0ca4111821200fc68a85e7043e323c9a681110136064426b86b324e255ac832827b0b0e4c9a10fceb31a2a1a5c32d865f0376006472c822b1b7e087c1c44109807e3acc68a80530bce042434b865b0cbe3a7488e84470032024ca5180e709565bac2da8699071208044648260821334546478109070a0e0cb87810c82134d3464780f31822179c12c8c1916f6393c0848fcb1e6e530c9b4923f032a3964314862d06a6288c49a91ab16c24c9c2c14353a4de2134605878f1a7242ea084cc1121ae00fe01f85ed2352096401f8d0906a621ec60c81090017002c10b4353807e327491d8bdf067304acab2403f867218f401f82590a5d0ce612c923b007e044c15dcb27177a2dec12c8bcf1c9e084c5b08bdf18ca209c08ac3af01d900fe91d811507062d841c28259164e2f3c5de81130c7a2fb49ea9255001200fc9ba411584b204545938bcf1832354c4068f19177a21ec5f693d5015e2d8492a9375037f209cb3f80ec822b06fc12c82bb1e3217d41c2811510150aee19c825927aa2fb40df8b27179e353c5b091a9042e2ef415d9254867317cc33141bf84b2306429785f5193624140df42bb8c063d9c9ba42779be235dc748426b85ae5e9a12bc86900661ec4b958d2f0df6287480a82570525097623f80ec84b72434217405980b20052109c20319c2499437384c925e9016612e882b103e21ec001882701da09ac0a3821300d601fc2ad893314423b641cc80588427207c1358147104e03b4001821300fe156c499894f115e098c88542138426085c135882701da5c7c02992fd1046207c0018277020e096c7714213904e03b41358147060e207c00183ed04ba20ac43d833906c2002403593d304263c9c658893512a2208c3cf949c84d709ac411827684d709ac19c881f0006209c07683ed0576085c9e98a531442001c03f83831aa60e5215dc26b103e000c41380ed04ba20ac43d91d7000a01fa135c26b2e0e5592135c25d1056207c43d8003104e03b41f683b510464d2c029881f000609dc15d93d314a6288468d80071c2e09aa15dc3851b7a1f9c6d3426b80fe4f749e0425d84ba005415d833904d6207c001835300fe202c03593d3042e17cc1cac7172bb90d4e15d831106a50dee00a8353903e34f215dd2dd002a207c00182ed01da0fb413589d106f65594405880d06a617dc426878f0df2130415d437b802a207c00182ed01da0fb413589d10e5a32f44068353109a294c3c7825b27a628cc37c901f0575) (ReplayFast.packedGroup 6 0x3b4001882524b5073e415804b101621ec6a38003078a073c02c80c901da48ec4128107107e0b4a0e7c82b0096202c43d8d4710220d5c00184b7104a3e4c083840f05a506f6100912e8073182c01c40c980060c441c980090ab6351c5108fce8117000c41384b6809708ac02580270be2022c64d82670cf5022e045804b1e3a18f454c408b80962fc4045884506522ffa045c04b04ce0052025c0270096022c75680c0811700cc01385f10096351c63083c50006022c5918b77262e073a045c03300060f140138c61009608e42f88d471022094c064867f0e9e06f47718b0f01da209c045425393f654a459081cf991a563a084c1cf1b11012e0138c610066000c21d80ed104e012a07fc3f30b4d015e0058bae804f33bc005c0570ad200544e980570016009c6b440f1978a2dac59a83b506c203e2050c0b50679015e01380f10016028401980030ad24bd402b81091c0a221424180ff16462e945bb931704a62f6c9f38bcb104e208c7a280ed0192301c09a8307076a43f47714253804e0284078800b0ad238144428055040a20ac12940ff81e2002c02b81090ad220ac01392f51c0a221402a8205014203fc129c0150bd6208c6b9865325e103fe00580f1004e4bd407f82e9173103fe050803300ae002c078954b004e4bd456080030aba0054413882301da43340648ecf11e2288c51083071c9624d468d8917078234fcb1b83bf0d921b1c07f843c80af03c41c18057105615a401380a102122044b7d86a3002a0e0c413882313065d143004057814203c4005802725ea00cc001880b101a34ac2f58357002a209c41180ed219a032402b8a23144224d468d817511e20c1c4b49636804f03c42b480a1004e029208ac65b2d9d03c600a811501e2028443a92dd04a6002c413880d01da0d5c41194f7020e4c8c50a892904ba2d5c5958723169909762b4830105a25b6208ac253001635a412980a1006615a408a40f18456094c2b480a10066000c00a882701e203b423083892d2210ea129c015001615a405080330006085c413882301da094ca7b825d050e489411690572e12111437c878f058e0ad413996e6856b15a45208b4d16b62d4458683ed1d9e53f4771855d2cc219c45118a290c1e1d6c09a889d254a040a143c0a10016094c41380ed104600cc0018c9d29d2049421d9119058d0976050800b0ad2085c129882701da00cc0018599193a10ec15a4253814215a441380ed042e002c019800304ba21d464e92dd101a094c3c7831884a71bec37c825300a909762b48827014253dc0768823042e00cc001812504ba2884b83983284bb15a44158d1b04e65d8a005c82b0ad2028401980030bea0a1c64d81131a8e097400a8827001603b415b831980ae288c510893504e62d445868e2d16910ade41180c8850f028431e80a10ad20a1c0058014850f20ac2b480a1006617d412e82ed01da000ca7b828716ae2d741f6881106ae03e400a89d316550a1e4158569014200cc2fa825d05da53dc076827b050e15a41398a21129e028401980030cfe0adc58e8d470eba0fb425f8b0f23e24e5c6aa814f270d0ade050803300060a76180867706de00bc9178a54850f0284019800314da19dc591427b81da10ec001425d99c2007212cc2ff07e656e2050c2590141084e057821283234e343c640c58f821f0c00c936f27110046bbd878d0022102c3e0814880230e0cb838d2d241a004406241498816129c1a585b6814309740c881490ad2028410b882701d203b4b83800884bb05240508827104603b409281490006181ca7e41918ad20524050882701da085c0018607032203a4bed94f929ee0fb450a8a0f143604844948cc7113a12fc1db8e28832305240508823104e000c303882b024a0644b7e8286832315a40c881490142208c092882701da403c0018607089a0974a378a15141e392c656857f189a4e9c587425d8292000c13d80590c7e15a40c8825d0142208c092821710565d1441380ed201e562470284e1110a11e46da84a709d61804a5a8019056e0a747698c4d11e10aee3948b2c853b192432384210c0e288c5108e4b1a3622344178833238a1f1c14e94e684f705240508823104e000c3038fd51442346ca7a425d8322052430380a1104e09740768a1b113a0aec13d8b711c1e2c7215dc82701da2d9c7078b1284f7052430380030142097450c8ebf141e331c50a8e4b104e4334076827b0b9e11648439833252215dc2bf87ff0ac20ed41d0839f02a20b1409bc1371ab210ba13dc6071442346c00a825d8ad220cc10b882729ee03a4b1241918ad202942b48003032209ec415801d05da097213dc1910ad203a4138c00905da03b20c8c2ed029215a4076819104f602820c8c1490322000c9718a151c9615a41398a210622181c02c8fcd2bca58c20c8c1910ad2000c0a48015042e209c076812b00b24ef413880e9064d09c630382bb0aba09c45878fdd163a0c1c93b8a2085772f2c5b58bc51f9a1d74b3a42718c0e09c45bb831916e109c67e68cb32c7506460a480030ad209c40c8801504fb0ce410b80af064d06462b48191067200520c8c31100060524303819084e320ac00181490c0e21ec68489d1064e06466e294312982283c9768b16829329740c88259029209c42b4882b20160072138c1490ad209c400a827b8256085a138c109002a)) (q (ReplayFast.packedGroup 6 0x2384132878308ea55ac31a858f01d60da437381db07c6206c73f81de84cb46a4028831f0be611d437388e104ca07f4179908b0e8603ac2c7805d02ce0cb478d86fb06920e3a18fd3ab08ea2384bfa97650a461422179c4750dce07f4ab588e1264239cc2c796012eca024a132c4752ad61b9c470928d20b209949908e731271099617988e0839f2e445ca8b4b17262e345c18b11170e29240e741df819a511418f81df18f25dc210fcf4d2d6e066437d82e107ca1e3c37f8499093e354c23a86e703b623843a593ab23521d0c42e85b9098a1f243bc8a330f121f8cbfc826506b6087c47d97f71a3614bc62483e2843f180c3118e870a5e0f8c10f82ff15110d6eb56809320410b4e3bf84752ad61b9c4708227045a4a34028902101d6024c23280788577127c087810d08d25c0422542798f561fca10fc86b00f709e410f8b7316e201ecb31427987aa087c5b9807b165a48ec6b0423f905600fc1088966843f087c01f800b16d2318413c421f89aa0efc03d8b2d043e1f3c415800b16d20e748fd421f80f62ddc1088b7b00d6087c004823e843f08445bd800b16d21ec410f881d05a509e613c8b6716ee01ec15d4279807e002c5b485f116ee01ec5968d53071229bc38e8b70843f08445bd800b16d2318403d80af247628cc37c86fb203e161494686e50e9608445bd800b16d201ec4fc85e716d631840a3923b16ce16e4057821e847f08fc076421f842201ec596835b16922dec0058b6918c22dbc5878a4507123124b9583eb16f901ee58783e9022a2dbc10f8b6b00f62ddc41c8b49002a207c4138b7d16ca433472f407b877e1f3c03d8b71236a002c5b4882b022a0f6c65e407b80162da41978b490f9e045410f84d516fa20ac00a8279104e01ea13cc8230249087e282821f16ee08445bd800b16d208fc25b421f908e04541f487cf05f62da40058b7b113e2dc410f8b49228a46d210fc11516de2c3c3e782fb16d22db44138b65219a460a08ac3e9007e002c5b48c61022a4784095803f00162da42f88ce1169200cc5be8b0f10220d5c6308b77022a2dc46258a1b113a32a45078cad16d643a468c842f007e002c5b485f119c22d241e28b0f18c22ddc08a8b71189628544949329148a14048f089c70eba087c36f844d2a8a2db210fc03f00162da42f88ce116920f145878c6116ee04545b88c4b142a24a49948a450a0224340198b7d141e32b48748b6b142e27540f481e10902158c48b8e7f060209d4642882516e904561f4803f00162da42f88ce118c246a402980c107de09e408a88c9091a49c40ca8447043e22aa1f7c3e9007e002c5b485f119c22d240198b7d161e20441ab80c10e96312450d889d1952283c6568a15125246a41e28c6116ee08e45b5888921d2167421788f307de185c93898270eee04921f7c6cd0be2153c223858b06060a2406697ae87d32b841f48b6f007e17c4670804b16910fa657083e92e3e17cc5a491ff081e2dea1f4cb0f07d22dac2e3867f028e06cc5b383ef04222ddc2a08b6d0d22207c4d88b7d195a257a1f7c3e916d62dcc5b38053002a0fbc1c38c712a210fbe5bd881f16fa2c3c5a483c5207e209c86643e987d2180c570808703762b842f3841d16f50fa68ff8b7b0cfe2b841f480590bce0fc404583ee87e347fc5bd8ae10cfe0fa402c85e707e22d9c68891ff16f62c3c6868a191d063afc2d58b7687e3107457043e9a3fe2dec5708b0f07d22dac2f383f10bba2d9c20ed71f1692103e26a808a87e32b842f38b0f036647fc5bd8e9b078a0fbe6708b4887d32c3c0d991ff16f6171c5b68e9b104e47d21edc4d510f50f565b4800b077f47fc5bd43a7982a5f3c5bd40138ef240ec102801287330d5c28695aa872b29645d7860f068d05ee504889d13fa313c1f8817b08590ba600a8bdd105a23341ca8baf0c2229643078761068e23ac3a78bd9002a2f743938b3712921d745ea874b1a762d4c00a8bdd0e4a1f645cd839916da0bfc036928f26a2360c1f8894f05d10e6600a8bdd14b230dc6d38bc10f7604bc5f043958eba184a0bec42b02fa10ca1b5c6110c1e360c671857b063e0c740f581c507964b6c1b941c3975e360c204801517ba2ebc2ec80d919c615e43088a590c1e346c95a837311ea15ec0e1800f08a61c9c0f641c381b2176467185790c22183c68d83771b064ad41b9896511ea0d0c1b5831d239a070c21e436b8bb203641bb8d8319c615e4307857b062625640f581c508be1cac0f64361802a1c945ee435d8e4a2f6a1a9c71f17a90d2e0d285fa85a317a4168433986161eac48f4329941222744fe8cad13fe346c3158343068e21343ab88eb2f650c663cd87950b3e2f82174c1b508650b4624f8e431f9604342d942c796322e141b594f107f20c1c15bd2b30edd0ad61b283f3050e491c44d4287944628a46b8889d100e1a24216427397ca177c58f4267809600fa12ec2ff23b5094e23a85ef0aaa08ac269820100a108ae2f78350839f44b41bb89ff140e3e740d48d1b1f2e3afc1e587a30f421e4c01c86308193281c75f89fd195a4292045c003009620ac00588111a8e0d5c67781cf019218fc02c85b1037603cc3018ea716da022c53b40c98016012c1e2800319de0c440648a23144224a449a81351a36371430181bb0b1622bc0668ee9063a2dcc5b38b6b0ffe4982064c04b0192) (ReplayFast.packedGroup 6 0x49a41aa415197a600543418bdc80df01bc1d7830103e101be1d78301072600545ee837100de2f847dc80b51d9e3f646aa80b7085a10ac6c08757057e230c1ec89ab02a227fc0e78d83127e193c18e83b7285a06c40d98c9282a300545ee806f17c20e4c7dc80b51d9e0ebc1b88fd91aaa02dc21582bf085a360440381ef02aa1dbc39087150e564aa45ea8bd7173604de02e8bae816f0ebc1808951129e24a449f831d073e50b41628185016e054409b4155802a2f740378be107263ee405a8d551fb23b3c1d783711b0207bc0aa894f08561d5c15f88e912361dbc17885cd00c206d20aac3af0602360c49f831d073e50b409382c5029d02d61d7830106e2288c5108a29125224fc44e8def063a0e7ca16842d25d610ac1258155057205e405b8d6680df0e4c037863f03be2f4c32e8247178101be5ed83af06020e4c00a8bdd06e2074c1268b6d07ce09744ff89fd1412073c0bd8d83189e22746f7831d1e4a3a44975842b00de08ec05a8119038909760d2801517ba0dc440385b903de2f4c43686b50aaa2e6c12ac5e1163109360e981a5072600545ee8371102a2f7c00389ff100e16e40f78bd310da1ad42a6855508162e6c43087130f622f5a0f7c68703bd074e1d78301072600545ee824706422f0400a8bdd049a2f4c0f781d2849b00545ee8371062221b42f1865d19f616bc079827716da2be451b885b0a9a155464a4247802a2f741b881cf047b201c10dc5cd163107c63e7801517ba1c34392809517ae2e6c02e8320839f073c0f8821a843f246c178421b802a2f741b88b8506020ebc4ff8d83063a282444e89fd195a24fc5f08fb90c9a10ac216942d02aa14e405b8cb683e32e140f7c9ff000e40420efc01517ba073c0e9d12d1631073e5c289ff13fa001c6568bdf1fb2418a0e2c10505e2248446841a3802a2f743908707166e38cc5eb4173802a2f7458c8e6d13fe346c67181db02e60f146248ef315c905ce366816d0b2600545ee8b191cda27fc68d8ec113fa32b445b837d14b2068c14c83b506860dfc5c288f703e207bc46281c5104220945f080bf02e62f6420f884b0a361d020d1c1db002a2f743338f9c82db00545ee816d033b28546b8816f9cda2c620b6c60f1a5205b45c2416b8b7e183c1b887bd100e13ec6af89fe82cf24ac5cd413d802a2f7409dc5d9163104b6080833d0316239a04fc80713fa347c887877080d30bfc40389fd189e32b494189ff1b06346c4ac87471be60cfc19e8069162e443c729852911cd01a64038a071a4227fc6c182ff01b20ac46e5812d047a0daa007c05d095e000c60b8bbf16c6308c5f0806903ae003a034cb7d05fe367c24f86ff041a0b7c33285b701e60cfc40c89331e66001c60c400f96fa2ca45e880fd16c603640018c170bb20bfc61186ed013e313c02d96df067e0974b4080370b46062c21188fd12da124c00784370436091c03440ab979a2eb45a89579170501d65b48b49161e509c5b2405d827a01d4470809100ba34e43b98475185e46a42f985b927563e4c3a5813b015504f6470805d0ed611d4bb2874502d502ae4f080e70156059c41290cc8277207402e407580ba024447087431b4d017604889e108ea30bc8d485f30b724eac7c986e703b655ac470874b00ba4c8405580cd232601d409e80e729862084b008cc511f60a1409d918902de0eb40ce8c15049a2d820cec831141e32b4425843918463e720b7c281075504ee8d485f308ea0244617956b11c2017499080ab13c204f407380752c02209c9d58821050a3e4c8c988fb0b720f944278a231ae205bcad08da702762f720b7c0751042024424e8c35137d04f623a809100ba1b9c24c831f04aa1bfa03ac09111c211d4ab5805d264202ac4f08075027a16d41f291a908ea024461788e12ad6017499080ab232603342f985b927563e4c3a59601198a18044148b0502de484a0b5c09108ea1b9c24c831f04aa1c0209ec09111c211d4ab5805d264202ac4f0816b00eb01d473980e7103204f4bb2416ba35211d40488c2f11c255ac02e93210156464c06685f30b724eac7c986e70e9612bcb008cc5201246240b5881f17be05be0b78a15154105be6b8816f18462f720b7c8072f9105ae0ed882911f60a1430081cf1d2643020b3c6030c463fec74383a7105e28545078935195a213cb6f413b9846201a02ec8e101221e2402e91a90be611d46178779146627842dc956b0e960a044de816702d605bc24c80e702763fa40558f1b1cfe180c31180f310521ec437d84d5041a503419f89331276346c5048835074d05be04884750dce238437c86ff0fc23e9a0b5c827027a5d9407381411e3606741d541678d62047209ec52b09cd01760b7805d015502468d485f30b724eac7c984750dce076c470874b095e077c3bc87890ed6059c13281fd03aa074c048838d19f24ccc1698827043e5bc4339813d075605ac0d142d3801250a4a6c81ce84cb059c0ef91a90be611d482c88e10f1203ac2c7805d071e0cb20b3c8e103be1e2423a82d302ce09943d8976f20b21be46ad801901d612647f4416791c2077c3b587890ef211d4ab582d304ca4164075957d0b1e20a40b3828107a60d14203850a850339641404265a35217cc23a86e703fa0e420efd1a90be611d4ab588e104ca1e0c31a858f01d620540ef839105a5077e7c991a90be6))) (q (q (ReplayFast.packedGroup 6 0x97611d81a1039e00545ee816117c2006c5e0867f14b204bc123cbaf0bde1c1c8d48bd4847700545ee8b9b03de05845f0801517ba073c00d8bc117361724403863f13fa32b444d8b6d001a08ec112cda7166d086e3958b36834300545ee81c504362f7c0b08be10c7e0684112421b802a2f7400d821b1781089600a8a9082c300545ee822516da0d9409d886d0cc2006c5e080a9001a20545ef8f2f02c206c44038bd50b921c1c5cd8bd70aaa36a20b0ca09113a27f462789ff127e0f9c0b04225827621b4330801b178202a4006863f002a2f7440a882117be2e140e783b500de2d4c9b08b3704ee2ebc99f85bf2552214c7ce89fd09061d2c02d86f905e61e1a09dcbdb02762f84330800d058906864fe8cad1fb2020209dc01517ba2f6c00d8bc1039e04ec9548725175e2e6c9d5809482772f6c31f89fd195a3f6444c85731709006e4c8801b17b600545ee87270e1a0894190401b80362f7c00a8bdd0cba2f844c8800d0c7e04ec5b6889b144628846b88d1b03422e6c58c8e6d175e09dc59b824705ea1d2c0c04247975e00545ee882f0c06439c12e8246834300545ee87130e562f5c4de8b3683031fc434e87f282c30c1c1da8f251fde0e7c10696388277006c5ef81cf002a2f7432e8be10c7e19fc52c813b170a3ee47ec83b51d1e3a4c5118a2909fa35c444e8807085a4c1c58c85d9035a131a09dc01517ba19745f089910152003431f813b0b5a16a40b08181163220945ea8bd717b21c4c7b58b9b144646a46b88e6d175d04ee00a8bdd27260d5459b822f20d5006e4c880a9027621cc00d8b6d05722d4c9b080348037068400d42b980de02020d0c01517ba0d9409d88730cba2f84006863f1136206c5118b85126a3c9410682d3006a31bc5ea413b802a2f7432e8be1132202a431f8bdb02762e147ec806f14462d4c49a81a116da0d94792820d0641068600a8bdd26c2042a09dc393010102a600a8bdd02762f6c054800d057104ee42f80a905ba02740d0800d002a2f7433e82d317aa04ec5c2841100de2d4c37d8bd70e2a119c59b42d3802a2f74383871f17ae4e745cd413b802a2f745f0863f0152206c5ef840516da0d941f2884f144635c44038a29113a24a409d8b9b0e2605545eb413b802a2f741f28be10c7e02a40d0809d0cfa213c5118d71080a1554968869721ce05bc5d740a983420f94006863f0cc226444b08be1082e14c40548bdb0276093e5ea8161802a2f743908707166e0f7c5eb413b9a9606c2054c01517ba0034393870d166e369c5eb400d8a6a0cf400a8bdd001a2f8433087b90f86188200dc81b16a601bc5c2400d801a006c59b4035966e00545ee872b0e422e6c5ea85550ef240ec2a39548803700545ee878f0c7e212c51187270e421c546b88bdb17aa2f5c11b81b0801b00545ee800d0f1e18fc33f8a5900362e144258fb9144628845148d711a36227401a8bdf039e0a7c1da8d291dc610ac3a5930709fa0b943ec84c717b64b4c4ab8b9a806b1e3c00a8bdd0c7e006c4258a23126a2e140378b53108e00d440b80a916da0d94792820d18de555c19084bc81534dac63787c4806b1e3c00a8bdd0c7e006c4258a23126a2e140378b5317aa00d45b6936b03a500d600a8bdd17aa0cd41b290310e0e1c7c5eb8b9b1fe6315200dc01b16da609401a82d30c7e1e3c00a8bdd10a228a444e8a231ae224a41b2880702762f5c3d58155012900d6006801b16da18fc3c7801517ba60944288a231ae228a444e8a21116e346c49483650a6a2f6401a881b17be201c0aa8bd519ba025470b86bb0e761ac41d682690151055600a8bdd0dda0d9452c86cd015a3cec5a940ad878a169c17f9458806b00545ee8365108e2f5c3e287cd05aa0b6c00a8bdd0f1e1c1c3898bd51736206c4ab8bdf0e961e244838c490c062d4c01a816107a5006e00a8bdd108e14d43c7863f039e212c5118d71100e16e40aa801b015a2f5c9af87cd0e0e1c4c1278bd517364e4c89e85550b5a043423484ca815b089c05686b082ab04ec0aa8bd6827700545ee870d0e0e2f6c5ea87af132206c200dc01517ba1f14aab80950d1e12f2006c85917c21a6c34e878f0c7e19fc00a8bdd14b2212c5118a211ae2346c45b82df10e62f7c0e7813b17aa1c1cada871f17ae1ac43d5801b0cbe2f643f588311782320c27787ed12c6299c006413b802a2f740e788070d2e06c44c887b517ae1c4c5cd90e702762eba16fcbdb0f1e00545ee885917c218fc4258a231ae21a5c34d82df17821c945cd81cf255202548928bae867b0b848a942df93220b7c190cbdb002a2f74392870d173632645eb425584aa201a18fc2ff25050bce2aa87ee85a7205c5ef42c78e761cf436384ef0a3622f426c42c5802a2f743e782b98e1a0ae4393822597ae089459b42b9802a2f744ad8bda853332b493790128503083437d8bd684ef00545ee872b0e2a1c845cd8bd700ba2f52132c763068d097677d8c97247e197c966424d970a313c656801517ba0b1c1839282848f032c5eb423b802a1cac5ee41f19a4622e20f7c71317ad077e38f8b9a83a71c1c5eb41c1904a2e120d8c01517ba2f040e78807255207042e48baf0efa06c20e7c01517ba07161be8b18838300545ee8bc1100e4aa42dc8a9d0b922ebc1a88b9a836b37e4aa441b191c22e6a0bcc1c104e9055629a82270f7e) (ReplayFast.packedGroup 6 0x1c94101854329ae2ab401b40a9803600545ee8035255227fc68d8ebd0ae501ce00d801517ba2f0495489ff1a3620cc01a801b0ad20ba44184035802a2f7400d8569001a2f6c01a81cf017a2f540398be110da208440e8b8517b20ed40548bc1036216fc4ff8a091f3a346c44e875b1d8234a41ca891d025e3a1421683e510c21ec4835412f97b600d400a801b017a2f5405481b113fe346c2b4807317c220845c28d2910da180c006834a81532f6c00a8073006a006c5ee8be1163239b44ff8d1b01522e6c0e78821170a0ed42ec8f9d0e9602f45ea806f16a634ec10d407382da02f45ea81cf00e62db400d801517ba04bc5eb82d117364b4c39589ff166e346c3478c35270a04f20b6c16d17b202f45ea8bdb006a00545ee801b14b22f040d889ff13fa346c65687e51e8e1cfc1e39100825f02f45ea8bdb006a073c00a807316da006c33f8bdd14b21c4c38a8b9b166e05bc0b98bc1036204bc09e838116a505ce05e8bd5006a00545ed807316da006c5ee8b191cda17644ff813d02e6360c1c0840916a505be00a801b033a2f720b6c01517ba006c0ce8bdb017a2f543b5872d006a073c00a801b0ad22f7452c8ec102da34ec5a983c51b8a3124307834d05362c6445d85d91c7905b65ed8015017a2f540a28bd70a4e2f7209eca09113a27f4656803500363b040e78569170a3ee41da813c828b1dac3d586fb06160b5c41284b50dc902f65ed8035039e00540398b6d17ba006c52c80bd100e27fc4fe8d1b195a05140b68be12b6a1f947a3873f03462f620b6c01517ba00d40e780bd100e27fc68d86cd104220745c28161820e4c8a0a2c01517ba01cc5b68bc1028a2f5c16881de828b00543838bdc817b00540398b6d00362f742df85d517822e6c16881d2806b2f7c40a8be1017a27f46568035017f206c7dc40bd802a2f740b7801a810b043c2db403597b601cc5b68873102a2f84426878f102e2f643cf8bd71b4e00d2039c01517ba0cd41b28073100e27f46568c4f017a02145ef881b102e2e14c198bd91e4a1e3c6fe8280810b02f41f9801517ba0d9400d8073100e282444e89fd189e32b44ff8d1b0ad219fc52c8ec1109a226c6aa813d078e02142c98f49221e0b1419482c923dd021600a8bdd003615a41b28073100e27fc68d89fd195a282444e80bd07e63b0409e83c71aaa226c423867f14b202fc0b68343068e269c48e864f010a0c2209ec42d106210ac4199307072a14e205ec01517ba0d9400d8073100e27f462789ff127e346c52c8be1102a2f7c76083d102da2e141da83e7060e3a448be83a102f60d0c05e8396815315545f0886d0bd20f444658f0d170901ce09e801b839e01cc5f0801b16a601bc797401b80362e6c00a8bdd06ba073c00d8b9b002a2f7412a81cf00e62f847978a071a4227fc68d81cf00e62f8440a80a917aa00545ee8bdf10da006c5cd800d0cfe29641da8d29264605143a584fd07ca21843d68d3b17b22cdc58c875b02c2131a0cdc361173501ce00d8b9b002a2f743928b1917b602a45ea807316da066c59b846716a600545ee806f170a206c5ef83c500362e6c33f8a590bc2201c6f18f9d13fe282427e8d1b1b0622740d684c7011e2f6471981ee835b0f1403081ad21463e2c7428303123a23cc0f6419b802a2f7400d906882c306b40ae81558bc235b2054c01b1736005438f8bdc80e7006c5cd801517ba1c9400a8bdd06ca006c5cd867f00e62f7c40d8b19049a178465c407397b60fcc00a8bdd06ca006c5cd8baf14b201cc0aa89ff1ae2346c27a8b530152066c417874b0e3e05843728bd483430cc41968203071d066e1e383ad175e006c5cd867f14b21fb4275807901d60cc40b0c01517ba1c7c13b8bd504062cda054c01517ba0fcc1b2801b173619fc52c81450151055600a825517b905164ff8a0902aa346c44e9307106101ce0398145051200545ee83f306ca006c5cd867f14b209540aac9ff1352346caa184c680e700545ee8335003601cc5cd4145802a2f7419a801b173602a4039c3ad078a2d4c1a980730f12081469d9338815300545ee83f306ca20cc50a8a1b0e3e1c4c4948d71113a2f545eb8155100d006e00d8bd7002a091c5ee40978efa44ba00dcbaf001a00545ee805d1df62f0404b80a9028a2f7c0e781611c6633740cd801b1429066e624926d16a5058609d8bae815302a45d74097802a2f745d7805d17aa025c92140a9802a02a45ee4097975e00342aa809717c221b43d887ef19aa0ab43fb413b84ee2cda065c277175d01f62aa886d00f902a65ed805d03c9025e5b68015001a3bec5e08bdd304a02a44fe8cad189e21343c78b1918aa173456c8de50ffe08346808096815300545ee8365001a3bec11e8bc0803735c411e400d802a2f7400d8bc1039e08f431f800d003604ec0b08be1034208ec0658bd704ba2f542aa8015097a2f0405489ff13fa346c65695b511363d1c1658b6d058a2ebc2f79017049e14c493d80191e9e0d541a791890336221c0498390858b073c00a8bdd17822964bf885bf1d82027a12ec1cf002a2f745e0805d175e3dd442940cb802a2f7431f813b02c22f8400d825d0e2a032a15cc3331171097600a8bdd16da226c51187071ae206c45ea40cb84ba2d4c11d813b166e073c00a8bdd02c22f8400d8bc10c7e2c6453389fd195a3f645c283810195)) (q (ReplayFast.packedGroup 6 0x42617680ed007e00cc001811700960424b35419b8be20bb40768033000601ec7a08117007e0ed4401925d129a32b4767908b087105662f8967908ee185c88e920105da194c41184ec822f35a4025c04b06ae354a078cb2306f22d02025c5f110220bb4076803f00960ed407840f990460032025c19b07064a040258b4117ea03e408b8e6881f30bb4076803f076a29b4019800300f643345e58175126624d468d893f12a2288c9919625143e10b47a384fd02b20542078c03305da066c1c190cd00f6012c076803f0006067407c80f0833b0bb4076819b070601ec1839281009600fc0198003022e122c451910881f303e45858b3b29e242640c940f981f2228c58e88e312a1066e025803f0066000c17680ed29ee53a46a9835704f62cac5ab83ed01f1012e2f8803f14de01740259114830f0cd4560800305da03b418385e707f233fc68d83350376180c108802305da34a4076417396aa001c499416f83aa0a8a0b6c25b04e9059e05c801482b7229459a41558c46003209ec105004504ee246878a820b206400640df969e0d6495183c301423ef406f82d90209042e43d80b9903e003204ac827001902060ee848080df00ac0168322803703b45c840158006305a006c00d00de2f62006c0b916a602045ef801517ba006c0068bd314b2025405fc3c506e2378c4038f9d0c1a182c4fe8d710eb632b42dd834708860fd405f40c9909a0a1c090406f80de070205cc01517ba00345e98b190bbe0df465c800d17a62c640d9801517ba0df42ef801b14b232b422180b907ea02045ef880713fe281c5048d711a363afc44e8d85027210840648f4b23320d0a05cc00d17a6006c2218b1900de213c4268d55021602e45ef410b801a2f4c0d9801517ba0df42ef801b14b2201c91e8c3d140e28241e38ebf113a10c415f80c98bca26347be40b9801a2f4c0d9801517ba0df42ef83111056201c5038a091a423afc44e8431085a0afc3ab82951236251c4bf83cf00c6056c0af86930fae15140aa82f0814302e40504081810201be00a8bdd038a00545ee800d17a61a0c037801517ba00345e9810b17be006c40389fd140e28240648cad1d7e2274767813b027a2c620a8c3ed0a72109c6ac8347051645d209ec78f07da00345e98a5903663f4c218869307620ecc17282bf0a6e130c5ed87790fe504ee00a8bdd003600345e9880713fa32b47ec8ecf141222745038ebf00de03241f68a5917aa2c640d98fd308621a4c1d883b3057e1d5c261891b0e420bc2037c10b17be00545ee800d17a6006c1f6806f109e288c6b8873480df00545ee800d17a604dc1d983b10c0601bc1f6884714b218fc7fd86490c8e1a04342880713fa281c5048cad1a4222747678431057e1d5c21788c31236140c5d78b19245a04ec5ea870717ae3bec0ef413b902e439c5ec8b9b24de581209bc3ed050e491c7ec410b80360fb400a8bdd001a2f4c0e78029876a48f442782871d1d006e006810b16a6006c5ea932d17be00a44ff8d1b1e6234a499193750e9604dc0758f42826f00349968bdf02162d4c00d8bd5026e00a44ff8d1b1e6234a49ba825f027504de7988b6d265a2f7c0e7801517ba00345e98b19006b177c5178e0e805300545ee800d17a61a0c01a401ba65a006c5d7801517ba00345e98b191cda282444e8a071d7e27fc68d81b306fa17445f08a5917be4dd476081390e3220bc0148067130a1c7c04640298ec6404200dc01517ba400c00a8bdd03a6418c5ef801517ba042c5f0801b16da1c7c11c81cf0ad200545ee86cd001a2f4c52c8b190bbe06cc40389ff140e282468d8d21113a383c09c8b85104a1fac306860b06e600a4463922c825f13cc22e410b80de3cc2065c30508a102fe05f8647085d02fe4ff89fd1a3632b4195884a81531d6c1de8f9c812b00340a84073894e0c5201ac01517ba073c403401b92ea006c42f800d102a2f7c00a8bdd0036064454e81cf100e27fc2c08b531a3619d49b580348037073c40a801b044e2cdc0068bd3002a2f7403989ff216e032a039cbdf003608bc1138821170a346c2c08b53006b00345ef8d2926464dd43a5881d17b233743a7805d17b61ec451986e50df2081480f8f9e8037006c67c8bda8037073c00d800d17a600545ee8719033642dc09b8bd4803720845c2800d002a1f3c504889d003621f41f28b19001a2f4c99d8224803700545ee806f16a61f0420580a8801b006c01a800d002a2f74386872502ce2f5a00dc01517ba071404a8bdf102a2f84039801517ba006c5e0803525520a644fe4095812a211c00a8bdd003600d452c81cf178216fc40380bf16da169479840bf812a006c01a801517ba2f042df81cf100e27fcbf885690e4e1c343928b3717ae2e6c5238b1903862d4a04ac03500e6073c00a8bdd00362f042df8807141222747d789fd195a27fc68d8be11e8e43a4162407380e600d43e78015012a21dc4238bdf00362f745e081cf255227fc68d881d17b21d3c75540bd830e062c7cd409580e6219c04a40a9a6d6042a039c1cf00e62f7c40a8095817e2f82039c01b002a2f7401a8bc1255227fc68d83e50ad2003452c8073075a0f241e383b5078a106c5c28b5301521c9c174860f072a2cdc4c080950f1e0c64430862b17c102564fe805b140a27a400a8bdd00362f042df97f1006a1f3c33f87dd012a) (q (ReplayFast.packedGroup 6 0x12a008c105002100761b181b31136288c5138a29126a3afc44e92b30d2246643ed8fd30a7622b2008c01d007e009417680ed0046002c023801117322eb402c8109076a2c5c5e585dd116226cc4dd8d1b113a064c8238bc5065e2cd2008c06b004a0044043810b13a100460358025070634ac68a801110f5021e0358ac10172021a02bc0570045021e011800b007e009417680ed000621ec4058eb304925b2c58a4047808e04248a240478046002c00e8025175a32f4084810a803b003440f8819008e03a40438593004a06dc00e887b101d024640c8022810f000c012803f04c6164c17680ed06ae0e1c1c193bd00f643347ec83070222288c5138a29024612c407e81011c9624d409a8ebf113a15748a68b2316164a2c34f853f266e497422083b10d7d011e0848047001a208c012881f03a2206443d8cbd1ad1011e006881f00060bb42c9802501da0cbc05788230122049440c9477004621ec5118d2b126a01ec560971d120653c431c403f8172011c05d838300f600940608be905da03b40438b39007e2f0c152893512a2228c0118a232f26000c40b91ae81770094043837a807f00940608be9010e2ce417680ed100600fc5aa80bb010e00fc0128b55167203045f482ed01da031400190c7129e03c6003813c818b011c043803f07120644062814910c220242d883490df500fe4018167008e0e0c0128087007e2ce41bc80c117d201ec17680ed060e03c4bc98cd1112903c65f293131ed10306023803f004a021c59c837914ba0bb407682110046002c1da8bb1018203c400183ed022e2f940198009070601ec91d9313060e282c2458be319620bac2168e990f4a069c3b18102822f0bb40768025010e0844011800b17620304078800307da011c01f8b3906f20424aef8b550712001c510811710a218fc6d9934d2276323a08bc21100460bb407683b50f1e468408b8929145a0c746488be3019a076c37d86f914ae08b43e5411785da03b41f682110046002c5d883b5128228541cf8c491b8a09a4398874b0c062f9c146927282130844035c06b004503c69a28257006503060128211004601640788a2301720bb406080ec81e30844012802305da03b40238bc3126a0a941c18b55000e288402c80b901833f640014047804a011c5f28087167229ec01282110046002c5d88047010e2ce46a9888e808f021c01282ed01da0304023972b001103060128087020a008c00590351761021e01280c1010e34545d880cf801604f2043c0b9007e0e1c17680250182033c0118087035e24946278cad04222fa40768b552bbe0e1403d81bf0005033e012838501820bb40058bb10bce033c74184b70005033e01282ed01da0e1c5aa8007129e24cc1c2807b06ae03c45f1803f17d21d746f880cf183503c6060803f004a0bb40768803113e008c00583b51762179c68a8d4719c20d5c03d97932bbe2d540038933129e33fc6f88015103e3a0c5f48375142a24a418e80cf8232386a060c02505da03b406080cf0422008c0058059176204244068d5301e221a4029888b00062d5408acfd9000e2882084c0cf0422008c0128bc305da03b41c2838702e60a92078c02517c6033c108802300162ec402c82ed01da0ed45e180c117ca297440688111aa621a42dc8b9d00060fb4b138fd91d1e1d8c3b28a231442131c09a893f02a65d646e740cf8172033c1c28025020a4392067c0c1004a2f0c1769793054a24d451180b927e6000a060c0b9004a2f0c17680ed0006041401180591fb2288c5108935000e0a945aa91d7201502ee5f28167218e1e64a79403f804a2c6a019c02505da03b41088023001600cc5f28bb50bce345474183570006538c01f807b060e122c7078b1e807f002c5da85e7004a0bb40768d4f16b24fac003894e80670844011803f05da03b42f38e831a2a00940048383006500fe00596468067061c03d4025807e002c019800305da03b44018025017603045a780a500d6084c5dc8bb30eba3b8c21c8823175d030605d803f001600945288267162a00fc17680ed0066000c105894f12660ed41f6836f085610b417280c1022a351c979889681830dbc81881190da502ee01f800b004a2c5401f800b004a0bb40768b3301762d3c01980030416253c8638bb90c7a2e5c1f683b506da10ac173842d1442265c1808a51195232745d68d550a2a1b142e5842303ba033c08c848508a102ee01f800b004a2ccc019882b017601ac5dc801d20f102ee05280258be2326c012404b85da03b403d83071e6a40c48508f2a804b00942f88ce1004a012c05d800c809700942f8803305da351c8668e7f097e00342f88d4700f600fc4158033000659e48e7847700a6208c0928cb1041a04ec06040258066000c17680ed009610ecb35802505da03b4019800307da045c02585f102b204245918ba501e201340cd8d4f00f5066e59185cb0be20bb4076830717b603f490080cd01dd0566019800305da03b42f88b0b1022353c1ab807b29e224d45118f73260904262f88d4f05da03b401f83b50066000c03d925d12a2253449a8cad1c5a33a41d24025822e012c2f88025001a05646a78b3503362f2a012c117009617c417680ed007e00cc00194e902122cd459580250416096403d40258be200fc415803305da2cd4595815904ce2be47e491351182009437d87bf1051) (ReplayFast.packedGroup 6 0x3ea16bc56900950b569b58d9b044e105408783672de24dfc08642d38d9a0b3e0828186858b5e5c8ec8b4084a703a43a780ce84570d5c88984be812f094c04b822a80e7089c0394241807e09020f5c7fd03d503462e080d0801b52d4006414382860032156c61f001904fe09f800c854b19a400642a38cb2003214ec65500190a66329800c852b1874006428d8c360032145c61900190a2630b800c80df1374006404380de010a143c3f30cad09061209394850b0d7c18f42818ed60ce213ec3af053900be0178702813b027450e40ababc202aa114c22920b909ee1b78ca881a3158406842778bb244e213ac4452ff509ce97f808684e34ef4a76401f8bde007a133c02f0dad098eb1f80e884bf4074057425d86b23ba212dc02d0735096684680c084af20ec03f42558a2603b2127c855010d029e05380de849b5e3406f42499e46033a123cfb3014908fea2e80c0847b4ee4048423b98fa03c2117d61301810896ad6801a84475004074421baa3a021a10bd26b0181084e61580a4842330b4048420b888a27aa0f7cd4301d9077e1b881de83cb180400641df86fa2c320eec6650019075660897610181074e06287ee83a3201c3838a3b2be1000e001913e839f000c1d340ab800602aa0d0c003034107160018ac48387000c3ce41c180060a120c1c003030506fe00185fc8043000c01041bb8006469a0dbc0031ab906c60018ff4835f000cba041ad8006319a0d5c0031f09069e0018ee68347000c770419d80063cea0cdc0032f91064e00197348323000ca10418780065cca0b9c0032b7d056600196188293000c84f413d800654da09dc0032aed04ae0018c20824b000c8c241238006519a08cc0032849045e0019474822b000c99c411380064222088c0031849042e0018e628213000c1c7410380060e4207dc003168503c60018bea81db000c53840e98006302206fc00316f1033e0018c0e818b000c43c40c18006305205dc003174d02be0018bcc814b000c5dd409180062d7a045c0031649021e0018c0080ff000c5fb407b8006307a035c55d0c0e20cc74d8a15141e06cc0d58e4b026a32b468f85790b42450444d82cb0d4d01660018a9480af024c45c857d0b19012e0018f12808f0df48b6403f80064d1cbe08b7880672ac43838272804f10344f2402580064eea011ccaf04461ee400c401d96962e4c6f1801a80230c1c9198e90801743c43a440039006059c001800b008d000e025801105da000c00580250c5d000e025807b007e000c17680ed19be03c4510400380960044005803f003a0c9c001401d80224bda005c02705da0094008805700b202e4005802300664b2444f969f1dda0bb40768025007e0044025807b1cfe015c02c80b900064334005802300664b2425f801d113e5a7c8c19602803b403c5a78a51172e5e9458a83af12aa06cc00e8c8d1d7e115c05b8ece8017012c03d800305da03b486680590b26004473f803f001653dc5a78a5106b2001c3628933129e288420080de80b300cc01280b905f6009a02bc0b90022009417680ed0012015c019802505f5015e052804b00220bb403d8003097e433473f8cd08097033c025805700b201ac5da9707025641e4599406b8172009402585e70066041491b405980ae00cc00882ed17fe5c1c02c94e9000501660198d9280af009c1c2804b0dda3454052404b8096029405c802500ae0bb407680032e0e001202bc0b9004a004403f8b5100962d3c01f82ed01da000c7ec8009144604d46e680f31a260292025c0330022009c9a5804b1fbe00cc008803f05da03b44018057164658b45e5816707da40fa02bc0b90096009c9a580030e1e0bb4076803f16262e64a778e5e8097009cb83801116b2009cb8382cf05da03b401f8bc7163e538c72f403381720bb40768011004a002401280030422008c00582ed01da00440198b4f000e0fb44a797a4806700ccb83800305da084401184b7009500ce17682110046004401f80a50172000c013803300f639fc25f804b0bce122c0458e288097004401f802505da03b402c8115064d00ce012800300220bb401194f701da00fc6a3934b0b72179c02c803314822d645868b4d16a2215c1f688930912288451387ff0aca210468d893f1d7e03ec8e2917d074241843cb403385da04540764027804a02e4138801181f200cc0258057006600441088d11004e008a02bc03300ae014c07c801105da03b405c8003008e01ac10880231116041c749406b81f200cc025c00d070e14340e84047807e009402c80911ff100ce05c810500460094008805700d600cc02c80f9007e0bb40768003008e53ac02588ff14522274a4e8d4f0b72056c49e84891626472c598406b80ae004492c4057802201ac0578057070634ac6a98217010e08441eb40af80d600441c3971f13a232ac10182171086021a02bc06b062200fc01280af042202ec001923b04fa015a05dc211103e4d1402b40af80a201ac057823f102a044a057c0b9004a0e74089406b801a03e4008802505da03b440f95651032000cb8f85f30046354c0838357070601ec866806b060e25bc67f4087804a008c9ba8e7b004a002c17680ed1a52286475f803f162a06cc9de80590d1901ae01180b9008f009402c800305da433456080468097000c1768011004a0d5c1c383830066433402c8047a93e))))) (q (q (q (ReplayFast.packedGroup 6 0x369c37c919d023a505c251935481eb025c5198eb50dca0abc0bf8079032a603c81488b51fd2089c17c80190d6215343f9407d800a01f431f860301720a340ac801480fb01f40b340e5846a19ba03ec0e501ea055c09880c1015e0294301800501aa01f469482ec80fb03a4423855d141e025400d81b10e5e57a403e415981823a3c176415782ae001207ac00501ea055e146818681eb03d4098c28d000903d600880e5000a1d2c06a860301ea043c57c85b70d461a842f48131094a1fe46da82a90dd504c605c935f0fdd03d605c801510b6000c077c09503610396144800481c31b8ca0b86f881ab0a2c14a80788023025400840d187fe1082059c13f03c901f66fc8090809b1c5c05d401388921252008c011097e024406f801b07ce03a4082818701821b34003894f144202e406080df01da00542dd8a53125202b2008c2cf0e961b9406f801b07ce060c05980a5000a19fc07480ed040603ec560801104a6033c06087530ea20bbc40a8015087249bc6588a231452083c49a90ab113a0f0450f815708621ccc1a188eb087a03d4afb4011840603ec00d80e90022037c1f3808702b224d451180b914a60052008c203158207f410280df003602cc052800501d2013400980bb00fa3b3400a807901ca3fcc057855d002203cc0a18f1a80b30a642d8404d8e960162008ce91002224d43978a231899004e257874b0dc6113400282030026030456080fb040a006c05980a501be03a4076808b009a035421a846d09c201e4057814d0aba03f406887b700221b2421e40d5802604244c181a301161b8ca258ac101be006c1f3818308f236d49ff81a1019a03bc07e80af05320792059c0df000a03a4076874b0ad20c7c05d82cf03ee041406080d5062228cc3728d3b1d6a3d0c6fc81fd01f62b04049814d016606540d086b7015e06ac94d808b118e03f400d8183009a03841f380ee81ab0b3c08280c1012212fc0b380df05fe03b43a583f320be1452033cdd703c90016002816680b31e04371400585a60014048874b00fe5efc0fb82d300b203a403380a501aa05b43a5807f009604c442386e3089a041411581c302b908ae69786e3018a552496c820b1f590576057855d19d605744c4416d81e2181c1844005800a0bb20aeccad122a1cbc4254005800a04c609881b68283089c74f413181aa0b4c03f874b1a76024403380ed026205046d380df0df6083412880ff207603020a0c2e500fe34ec04880a5108e1e3c3d98141027a12fc4268a29113a10ac1d782ec828303c41138141003605cc3478355015e070c04580f318ed05061f69183011504c63a582d300fe019c06a8d3b01220294423805901e204c43c786b102821fe4062903b1e421b8c0ed815d044e30d4222804506aa022c1f28f3d2306006a0aec07f0e9634ec0488847027a12fc4268a2312520c6c1d782ea828301fc3c78d3b108e1b8c105822b186a037c09e8fb482631fcc37180dd84161be2010c3fb081a00844be84f081ab0bb408283930006211c03380a501e2030430381b0811b0b0c0b6406786120b4c03f884700b203c407480ed0e9620ac129874f0eb61d6406280670c0620b4306834306fe248c04581b3011a024406a80dd010e38c409e846701f61c5c0a0408d85ea03c41b7808d019a163c23a80bb04de06cc4968d831d7e253c22b827b1f7a0fd4210408d86de03c40d9831d125a360c690894f0262424474240678116211c41580c501d21d643ad825305a601fc02c80f10e96023403380d5010e050438b8d3b01f5050647080ba81bb00fc1bc846701f5035602e8d3b0631019e0d980ed012204ec1b78e9b1ba24b14324864707ea03543b8405985a601fc074874b011602e400a805901f60504193815d00ce0236470810a80cf03c40d980ed00ce0fb41f983f507ee006c40d832101821d3c3ad808d01ba26cc68d88330bca0f2416f40dd83660234349868d210e037432185e50846013450a88cf11ae243a046ca21144e346c75f85e50d19019e188856906f203c40d980ed05f6006c40d832101821d3c3ad8dd107920dcc1a18067118e0b744c28a23144e235c75f922d009a023217dc37901e25b2c184415d864e0c440a085690116016407d837901720054169807f01e203a4076860309fa0bd404a801b07da0bec4a6815d195a013452980bb00ba021a17dc3790366374c99d9165085a0ecc17d415d836625444a688d7195a04c416e815d118648b218cc6e514660c62193c0590172002417643218eb2206c06041418116016405c80a50282024400480f128620bac0604141828207de129830882830b4c03f804b014a016405c80f1011606cc3ff874b021a0814371844d020a030406286072a9215dc29b8d90821b0b4c333807e80b3022c169807f01e21d2c1848059014a50c4073cd3b01210166169807f0e9634ec169807f06120c8411c808b0ffe03a43a5809102760bfc181830506de037c37281f70402016452d807880b31d643ad874f01e2022c0d980ed029a1edc1bf843d124610d474280e70282254478d813501e6043405781c300b21682190c01b03060c042338090863f0b4c692807e863308142ab4309820a030217dc06713ba1da217ac5b90096449408542f381220c04176c09500350bae40d801a85d318fc0df42df83f6212a16ec44305b7107c42642d98e46) (ReplayFast.packedGroup 6 0x5c5308bf917e62fec58e8b71020e176440392851f3a27fc4fe83cb079a346c6c188b7195a313c3f58049056215d4142837f0686107c489884b02f20b1a00bc069017a00dc00b81678b72078c0d14017897e059c0838255100e3e744ff83cb079a346c3f5860f05320d0c49580170321059e082829912560822034c03700d23fcc5a640bd806e0b440d180bd02ce3edc5d9416785a2059c719821482cf0414168816717f22c74083837705a5059e0b2816703231c7c5894167820e0ddc6ec8f9d13fe281c1e583cd1a3634840b380490fd6000400b834282cb041410440bd806e0b440b240698e3e2d5a01bc0bd097e01a4048801501be03e417f80a5015e1574045807f0246001407481bb006e256457488490df901a605e80f9020a12fc09182ef00d202365d98bb7177a1d549428f5b170101a625f8123032201a45fd8c0d03ae2ca45be86bb011901a608384bf1f3a095440383cb079a27fc68d87eb0c1e0d0c0f58b1d178a2dc42ae80fd00d107ae00b8b21162e5e845874017900e27fc6c18ce301b2005c287857b03d609da0c8c10516f62fe4bb38b2728e2023617f808c817b041433f80bd01da030403f8091014a022c00a80af0cee006c0c888250009064606c836f078a312495d8a1506060c147258929243a4744931861104cd02f607c810503be048c17782fb017a2ef41e2819085f749147f240bd8246077c40389ff1a360bec082812303be201c4ff8d1b061e281c6908001141222744fe805b1b06338c5e79767164e51c4b0e94bb0fca256406c920f24c6116c05e861507ea4a2a187c10517f20bee0838c4885df041409181df100e281c690800113fa32b44ff8d1b16c22d5c5ad8b63169e2c345a882dd2b6a19c4175c7e50e7d0b4e942828f812a2e2213bc08d04ee0c0c1828266811b176406c92ae80fb190c42992a9090627f445486f8806f02bc04580fd05fe029409180d90aba25644008ae905a6265c497807d07f200dc00b831d051e0232172c0131c210b86597872b16fd0abe6a8863f055d0b7e106848315090b765a7855d16a10b4e477873a859f2da42e88b6e836b246c0da42c396aa3b1c85342c18e4602ea157c9fd189e40c4154c0f3037d095612a8a4083df07bc52a428d827a2132145c467168109eeb3395a684eb0afcaf1426fa5061712131ccad189e3294c1942578d761b3c1318b8c846f24ac11b8194848b43645ab4243976a2d649478b1e846b02d44ff884f1d9e360c49f83b68457288c6b8820f8246201a100cbc72a465f1442641f7853216ba0f8c5e900f6078e24f8fc8836b10c42fc842c8333369c0e2419786de022a0cac49f25ce2644495418baf8a3b3a065cda716ed00be7258929011603641b791d10db600ba05ec4530b7e0c140658267084602f4945418786ca3c920bfc67f0edd010602081018c9a0404473412d825a3e44013c0270f5105066d3868f05c20502065c303019505d6ba88b5882df49e45ac416d97c61c7c5ce4167a0ea2e8a0b2cb570e3e2d320aecb4d0bc22c320abc1570e32056612b880682af2d745918ff11bb105260f19742821b2fbc1f68b8681eb304c1f68b8e81df2ca45be8b951c5a2f42071c175171d03860f8807880fb062c77740778136234a026cefd1f1e038c4254045904a006a011c0951695001600281f6802330d4a0b86e2800b0044002874b00fa0114167804d05320264052807710da03842f480ef0816008c087975d0b6d03be436862481c321b457c88cb004615342054099812e178c91f8af9223a16bc87584ab0a9a1aba03bc045002a000c3a58005059e041402680e901821d6c14c808b0d9a021c07680991252273403b8d7d090616bc07785e9105a184405d86b70e2e23d407d8d3b012210247228dc280ef0bb47678a29113a0ed41f6807701c203ea073c0890d82147428d8d7d0e820b040e383b507da0864070c379048610aa04cca231d9e0bb2026c04501d200141678105009a21b400a80030132030400a80fb05da02bc04386c101da0ed41f68ecf1446288451489cd1a36227438b80bb012e02940a48ec1061e0c343db843d091e35f412182450855026600a874b01820bb403bcecf1442001c073404d808a1d2c0028011059e04140608077012a006c0b3808700063b3c510800701225ac4026407785da04141c983dd010e34ec026c0fb009a34ec2aa81b4808b04140c3810d01c20aa403b874b000a0044081809902de011403e815701361b8c13a844515f212a42aa80f50fe5055e086874b000a004408182a30e960014008807d020a061c086810301c237e410086f90f62030404d86e31bae005407d809106da076c04a801b07da32440f289250266331ca1640e18e9600140088105030e0434081809b008a02640b780e10dc6375c03e80f51c8604c615181e5027e4b8400640f58136375c37b811d080e03d41d5411d8546079409f8e3703320d52070c1030132026c6d382f90fe21fcc2aa86a915f20382081c6b11b4e467400c854d25961fca07ac19706a9011608281870e961b940828187002201f4002874b0dc60114697885b021e197c57c85b7026209d2022c6e3055e047404d8dd7008a11b403c816505460792022c2af0dc6047407a80451d9a05fc03c8fe903fa3c8408188da808b026cc078479008a04c69ff8fbb02e60c941a7411d8d62)) (q (ReplayFast.packedGroup 6 0x20945fe4027820a52c4012c0b9004e5ce401387cf0046005c01280cb019e29845f181930452012454e8bc5100e06a44ff89fd1ae21e3c3e88d1b195a3d2c0cc882f256a093430583470099032e07c80ca819f1c6401340cb804e1f3c0c98ff30196288c6b881568197009c38c8bf325ae49ba024c63f1df64f02012c105004e1f3c0124027804e2fec7358105004e01246098c190046005c7328937020e044c1e28f9c8093009c5fd8e6b020a009c60c8ff317a2399404a8107165253dc07b4027820a008c00b80cf004e2fe45fa93fd01962f8c0248937173e176c6f18137051d01265f18bc5278201246a440cb820a2fe49fe802301962e7c0dd85e11639032e00b80950239009e06780170046049c01381af020a2fa460883c504522f2c54e81a91bc61e3c15a80ca804f06bc01186ed1fe62f2c097872d012a04146088b8f01ea001c05a8ecf1aaa253c7a38275004d04be0828c1100460f149fa8ff11f39049e067812f012a005c011812702f253dc0ca8e33219a042c0cbc80704aa35c427a4195820e042c7ce4179926e2a7440389ff13fa360c0038cad012a05be54e8b871982536405f8fcf1c665282093c095024d053e65683f3113621346aa81890b2e12e2093c67f002e008ca7b811d01f2041c4188f9d141e286c656889d0e3e2dfca778ba318364e6476793871aaa1e8c093814e823b17bc2aa811d219a05b431f82a3053a589c00c874b1d86041a0b6c2890d5e063c0f280f90a56375c2c4411d8512089c99985ef1c66369c2c486b11bae0472097c023019e036611c8065812a01860828a751726523c18083af016a3b3c7ec8d55016e578c703842d057e1d5c48d82f100c201949758c3302a1033e0828023019e2fe459d80d91892285450d8929113a025409740ad87e602b2097cb892922578c1258dee81b3041405e8bf8819f071400b80230dda15a40978037017a0364067412f825e3fcc10a412f804600dc05e80f9012a249ca7b8831142a283c4948cad0e42097c12b8b2f2bd216547ec412b8356201a06cc9370429033e38f8a9d100e27fc68d8831105e057c9088a071d7e27f402d8cad1af21c8451e8b351672033caea834312d6036436f87fb0d7a147a06cc1e10d9e0c4c3528958819f057c27c87ed06e6190c4b28ec9025d01264ff89fd1a3632b41878e332a69011e2f78555202e30ec06c8194804701245b18b57002e1c7c5a680cf00462d540958a231ae2011a095cb491136366416140239fe62d445868a67020a2d844ff8d1b2646008a06ccc971e6e1ac2067c105017a2d82060c3f9080209ba024cb570e3204145ab8b6116ba1c8438f8b2b169a38cc02480c113fe346c0b0802281832d54023c047161901260828b611c66041c1688b51161a17347ce809529ed00be2aa891e802f005c024812b020a012405280c1005e03c40b6809080d74ef4035402f802e012406781af014a024403f80d9142a3fcc01780ae81b3041462580c08093005c1238105009203645fc93bf17c62d5c2e88de281b3077c0828179002e012402588070e3227fca808d1b012a52da024c049002e091a024c01700922d5c0ef92f902de04140d78bf517f229844ff89fd1ae2346c65685bb256a4a7c31581f11a322f12024c0170092077c0bc83c50e322c8c12480d91f3a1b6471e4179820a005c012416f9fda2c72024c23d002f0414024801701e2030404880a502db181c6e28a151c9638ac045406b820a005407880c1038601ac057404982da2ecc0248fb682db077c0828017009254cc0b68bf9277e2f8c5ab88071f7e065a0b6c017009254cc40389ff1a3605e40b6860702dd05e608282090093077c02440638e0e2c7a024c0170096018c5a780f90091018e082801700c605e45fc93bf17c63efc85b8197971227fc68d88250fd505e600b804b002e201c4ff8d1b00c605e405e8c4882f3041400b8807140e34844ff8d8319c6018c2578a7517da00dc11c866d164d05be07c87ea817b03e40834063820a02e45b08b5516ae2d8c61f810708321c1c0b78b50802f005c05e8045832e024200bc017008a02f403f80870d72029403181050122030409d80db063a4b14492856b1229036e2b8856d24963712031c0bd05e5011605c80bd0122065c03180bd020a00540528091018203b409d82170d8a4aec1f680450009018e08280bd00fe029404880c100c60f2c0f49211142a24a410b832280c7041405e8091060a0c0c3ff807f014a0304076806304ce04ec432808a80c70c0c3ff80631be6184406d817903c5085e06c808a83d70f3430880db258905e61e6861102f215e20f1c2cd0bad05e64c98e4b125e285419186dd106d02f605e80172f0502f60bc80bd0bb22c7205ec017017a05e40f18bf08377201c0dd89fe83c75dcc4ff810517f206ee003828e8337076c2044179817a005c0bc8707163e3fb44ff8191800e02545c54179820a52c205ec0170489023640389fd00b632b4746809e80d301a401d8b6a80d3443c3f2863a806f041410b40178172041401b801701da030404880a50116005406c8069011a1b4c06f408da4f202ec03f8e3305b101a600b8005002e022c052809106de024406c8105018202540cd4017806e02f425f8069002e2ecc04692791f6d02365d987211666012411b81a280930414046401781f2041403480bd097e) (q (ReplayFast.packedGroup 6 0x25e0618009003a19fc09d94f7012e06ac4038f9d13fe27f46b8874b1a36360c0038cad00b653e46608b8316fe2c4427a86e51e8e0fd40ed8f970636010c3ff92a50841025ea7b813b00ba048c40389ff000e03e45248b811706025c5c640c3801200743e78ff30186018439580ce8187002400e813b05323fcc06190cd032e16e40d18fcb00b228cc14483a903ca03e4aca40c385323fcc42d8af9021e16e42f185b7100e030c25289ff1b06001c588819b1911034639590d48187090406d401d812a007204bd10f0b7e4aa47ce89ff13fa35c43ad8d1b0fca18ac27a405f81a2048200ec05f003a021e08c9274803b017c004867f003a024404380a500360c240038a21129e0eec18080ed03d619dc1f68ecf1c0e10b46aa87a70185007604b805f00121f3c00e81131e2a032c96a812725520ebc11a401da9ee00745208b4f16b22d2c5a882dd07da16fc95489a91f3a27f45048cad113a42fc983808c803b19fc00e800701b10076a7b93e3171629245c18b81221e16fc954801d09223e744ff89fd141235c4308863b05360a5c6c18cad113a04e4204817d1bba030a06cc9ff041d025e3e780d9012e05d43e7805f01b2025cb14800701b727fc04c40d98226018411c8124812f00242f48555053253dc04b8b5916960fb407c904b16b653f4068ce31019b180c77240bf87da27f40bd8cad217e1dba04bd4f70012164c02f867f01f2034404b9209000e03344a78a2117fa2cf4a7184e9017d034607c80090bd2155414c813b03ee126c24b8ecd2f22139414a81e5031e1aba066c71516663fb458540bf9c0e1dba04cc1a3100d025e4ff8007241101960038cf480bf019400a8095061204ec04880ed00360c041f680070a2a28840ed8ecf00be000a032c0090276025ca2a809500c901ae38a871316610196004813b012e026405f806b13fe27f45048d1b127e32b444e80651482044c5a58b51169a53dca7c88311e8e0fb42e48d6f09fa26a40a8842a80cb01940f340bf8276025c3e7823901f206ac40389fd195a02fc82595a4817f0194030409980120a2409d80970bc648fc14c80cd0132433405f80d11e42220409294f71cfe065c18e8925189e557c39585e1161503463c48169225502fe14485e3223a0a6491f94c30b61023e06f94f1011501ae403815b0436172443f406593fe001cb14403180d60292004c009047d008611b80908013002407a8b5501a2036c004c00900960434018808f00ca0026018813b00420174047800921922d1a004c13b004201740188009012a02fc78240318062012c06c810da4ea082417140d98062019408987cf01b10196025880713fe025468d94f903d2181c12040318276008402e803124ea2d8c5d585db100e087c4ff403184721f3c0188065022500c60108031012a2a7440389fd195a27fc6c18d1b03d2001c0b74031827628ccbc881551a5e26f40ee8019027e079407c97f905ea30d401840d18096034206dc0210276017407a8b550216034640389ff000e0aca047c009012a4b5201cc10f037d00c60a680f9012a201c4fe8cad13fe346c12a803116962d245ad9291189a02a401c81fa806327fc0038b65011e2e32010c02100120bb40688021837a036c00a80a5012a03c41848607010e024409d801b022e0c041dd80070062285450b92c51442076c4ea80d32522244402f80e900061b0452990ab0041036e0de80db177e49d45f78b631f7e3cc206dc7cf037a025411c824517ca2d545d880f514ba04345c395df0d8a001c28a80d3129e27fc974833701b6201a122c2390096201c4ff8d1b03d20904bc3806084833c540038b80837b06f411fc09101e2005411bc23705d9023e4ff89fd1a3632b47ca808e837b06f4068c00901a108f638a90d481a30254904408f811e00e40688342843f001cc0241e996aa044c5a594f7026e53e20f3c1e901ed02fe5248b8710de02fc92041bd83ce2d8c5aa81bd16a206a407c904a837b079c5ac9751037a04ea0f3c13b03ce49d407b821f03262a7440389fd195a3dac08e876b11c207a210fc1e701ee04ec0de81e98e26033a0ded0e705221e240de82ad00f1079e09d809503ce0c041dd800713fe201c2dc810b1462449406686032589079e5c58b87172a1c4c5bf8475062e56a40d48f93170504ee05c87cf004e0054048807f061203b409d82ed0602001c1f6894f1442213c95b884d0a2a381c3ab82bf03ce07a410f42378612001c1f6894f2346022a117c0bd0611075620f8fa5084103467c7832b1096213432380d0820b04140ea41d3820a074a114c10504b10076082801c839f04140e741b1820a06c210bc10528e1085608291f48413041453141f1820a09020f1c105047d0786082827283a30414ba241bb820a5bf20ccc10528810656082822e832704149ea4191820a5052092c105024905e608294e082af0414a4b412f820a09c2093c105291d04760828c0a818b04140624113820a2d8207bc105180503d60828bec819f04145d440cb820a2f3a026c10517f101263b28264804f02e40828025004e2fe45fd80f92c9e041c771828e804f1c1c0138049004a01344ff81d0809b00940c88b58809302e4012807b0e0e009c012801716b23014024894f13fe201cba785b90aaa0a2412782990d5e06949c3809529c501260128b59078a346c0038e171716) (ReplayFast.packedGroup 6 0x3c00e801103be005c010894f13fe288440380a707e621343ea92b68043003c00e80170022077c68d8d831b8a312495a875f0fa20084007801d002e346c0ef80111b0600ac95a880713fa35c40348060804300ac1e280a707e6097415a829f0ae2131a007c021005a003c39283e0801f00b4008800703be009c24f800f1e1e201a007c007001227fc4fe8d1b189e31240078ff3027500b6010801d0022077c01386cd000e1bb401d8725172e2d9c52682ff07e600b201dc007003a00440ef8d9f093e1e3c37f820d00763fcc043403b85fe384a010c0090161007605c8021003a077c013800700ba0bf2010c01d0012166a00ec01d03be009c003805d002200843928b67149a00ec6b8812a803b00240ef8027000e017400e80b904fd00760ef8027000e017404a801c8043211c00883c503be009c36680070dda0024536931716ee16ec17f86d301fe24a449a8d7103923f0c8d580a1100e253408d814e803b211c00881df219a065c2dc801d0e4a2d9c0868b7e803b00245bb810d171d004604a8010802f0f140ef800914da2ee45e58083255205ac20c8de31f3a27fc4fe8a091ae218446c18cad0fca22742dd8e07002d004600880210172077c003801d00861c9c04b8da70f1e01d402181df024602ac403932b00ca05ac02c8d711492192c31d407581022884ad340178c760fd400b401180420f1400381df004e002402e82c51b4e30d42999417002255ac3a58f9d0b72058c08840218172008404787270e4a02540ef809100ea025c5a34075800e009c61b938b00e9025e00493148123001c0049469186e2e5a047c021012a010e0ef8009171e092403240218172077c01380070012017416280f90281001e05c8151001220f40108097000e12fc048809f004e1b343868a65176a2dcca9182ff005b00ec369838b125224d46b880d3015a46ac403814f1299008604b8007097e024404f800917fe29b45dc8b77020a0a1c3698d710ada201a003c009107a002404781df000e02da00bc13905361084204930e800f001c7ac8007012e002400b870d042639b458f40178472001c04b80170d9a27fc68d8d83256a1c345328bb5078a4a7c760824306e62c7c18188f503da1022003c0970012001c1248806800f00241e28097177229b45ff80170d9a0cd4010867f13fe28144fe8a091a36360c45b8007139e32b444e8ec11b8a31245c78ddd1c0e183c591802d0812010c425829b11f2242c21080e70699025e0ef802700424eac04b40218012070404d802101e1041600493170b75026e00481c1020a2a7404d81df100e27f4656815b023208ec004815c82b700240ad415d99da190ca4188251ccd04160b48009020a077c004804b100e27fc6718da10422012c0ef880713fe346c386815c82d300240ef80271f265d220aec00917d24b7c5dc4119801204645e5415b96aa43dc6768b508233077c54e880713fe346c95a89fd195a2f0c52a8f9521d2110c08c4151801206da08bc05d01b100960048229039e27f46278cad038212fc0128113077e0bfc08b413f8e4e435209dc05d1b3e127c9d187c30dfe1e34106947905523982090c49f1c860aec2db4119a50e10bc8e38346822f017464c8d9f041a1e3c19f884b01e60ba2086c2ff000e45ba06cc725019d02de0048210805b2094a41402b805600b445f40b18d9600245ae80b1100a02da061c64d07fa213a05bc027001216e459182490bc246a45d240b5817249d2058c0650a91027e0048c2c81370024082409780125d22048c009011f03dc022c70d23bd002600481df0089018e0318b1c801302e40044087aaa20b3c6f1401d802a00745b1408184822d3a03ac087100e27f46568c4f00ea1e3cc198517109901d637d8da7041a433473f833b00e90186528803b16d101663fa92a8803b49d45ca8bbf17a2001c8cd4009812a007403083090122006c00380150116002404080590276023c04d8a21060203b41f68ecf0a2a1e3c0ed85590df1016618480910036001c49980ed00b2178c33b80a480b32be402c888301bd023e00d805d014a3fcc00a830904fa022a040c0610612024400d80071442253c1dd8301002a03b400e80090cfe02040478603051202940d881eb07da381c95b8fd90cee4e1c3ab930e811f00743588061061202440038933002a0024045808f01be467400c83090122001c499813b0a9a34bc14e80af29e2037c37d8da70c121be411681e50946050c2c2820714ad023e64f80b081031ac4184801b000e24cc00a8d9f015e4d640474061812a018493a8b63172a001c4ff808117a2299c594408180c249d45b18b95000e27fc00e80091fe62eac88d8b2880c30074004867f02761b343e780611482044c5a5808129ee0fb404b856900ba06ac4038f9d13fe28244d48d1b113a53e498384fd098d025e1f68b51022629045a7910f0b7e4aa47ce89ff13fa28244d48ce31a36227404b93070699025e02d8cad022602a45a88a41169e0b7488787e525123a3404f84cd0f462132040c113169619fc2c98ff3161a057440389fd141232b4627889d0102216c0bb94f72b4a0fb421582bf0edd02065a58e7f16920fe494182b680c3007437687cf0186025c65d80cb25aa049c03083af016a3f647678f470602355405b95e3085a0b9c29c85c51f12173440389ff1b0629f44db91cd0101)))) (q (q (ReplayFast.packedGroup 6 0x24dc0044001800e03140048001004a2a7440389ff13fa338c68d8cad04661d2c01a8a5f08ce1b8c6fc844d2a924f1c25d8e1128ed00d63d58e331a9a46743f887ef05f2154415090ba804b00040628009093e49e40d3880713fe346c52f8233186a1d2c96c898e8003031400487cf095e017449b8a9d100e27fc4fe8a071a3632b46908ebf004a000401a9489020e20c4796815f26462e545c394d9171256d4a3b860b05961e843184035800e1eac71991431a9a4674116849926e6024c26084bb0b1900ae3d5830b0ed60c5c13587010976074a014c80713fe346c00487eb057a329c1579550804f49b40034025801224dc54e8807140e348400089fd195a27fc68d805d16522c4458e8b1b162e030cae795d5238a03e40d48343083e2c82004c0b90011003e58885cd1705002600780f7008a001c00792750012009c78a8025024a047c0c89833144635c47368f88804f001c007927525aa03dc0048025077e049408f81911f1260cc5118713126a033ca788f930195009600380f708ce08f2007c00f107a003c0048025005207842dc97492352009a014c007001e0094004870d171e2ddc1da83071f8e084c5918e6d006a00ec05f4025801e00945c580f92d0d00960078009000e1c54386828a801f001c004800f005200946028a79172a2efc0158b7d219a1c545a3811f181a010c7368b2880871b0418383b513fe27f44d48d1b127e47946279323073e157c7fb87b7038e19ba015c3b5177e29e4602867f066a03e460686c10056075c5e892a90b7e4a5c4ff8a0513fa3e741868d1b139e016c01687b711f2269c072848f10a6394c0c486510112441437a8715043100ae1da8b290bb239b47ce89ff0e96346c69484290c060a642f485550b5e1abc24d818f00ce1b8a012c00f00be00ac5c58bb516e6010c5fe8025178e08044b1910f0b7e04043d087a300b202a4568402580562e2c1da800f176a017c86680290cfe164c14c8025141e25344fe95c9085a4b4c4038603034a2e842dc902e8087001c0158b8b00be2dcc183800f176a4334014867f0f9e0024366872d023e2cf40218cad189e0094c198d550259010e5c58a65141e2534ae4802d26464c7c024402b80be4334007802b01f201844fe820e8057017c8668029001e164c14c80f90e260184507894d13fa201c0218a21005608941118ce516ce2e5ca7e83072b3500ae86685e90aaa01941da802b1a5101965c08e6d1621010ec198a530f4e3cb40214061995a313cc198a530dde56a40c38b7480bf003c02f8b8b29c62ed41da8a6501f22c7c5fe85d91cda3e744fe8a0900b232b444e87b7109a381c20f405f8e2a017c007800901f2004459a8b33165e54b40c5405f8052003c00480f90e261c5402f81a32c523394665880680bf001c07c82990bd215542338b2f167e54b41da83ed00bd00a60078029172a2fbc15e8bbf1a3a42da014c00f00521c540308b33165e2ce41da85d10c0e3782030c0090096201c4ff8d1b04661d2c69d80068023119c003400f801201849d59455000e018400493ab001e06ac40389fd189e32b40088467023e43343c2983314a6594cad48b7500762c82030c00900c230145ca8bef00ca2df401a8b2880cb001c233846a80c300240148061219a01947c98475153a0c5c40389fd195a294ca504065800e00a43898b7f173a052c1da8ce5019100a65c594e300522f92030c0070012119c0308a9d100e27f465694770f3e03e4a50406180123e4c035401d83de2942008c06b1ec5003e2f18299003a0a2488e858b0b5e01dc2554009801e5b34004801117e21c340ac949114c22e244ff89fd1412016468d8cad113a51849918a53260e012627e834c802300243838a651716538c5e383b500222ed42df92a91ade3e744fe8a0900b20124656889d0a7210aa008c3b5178e29942b48011163e093c33f8a671bc23e7402c87650ec6131a02cc3ed1351010e703817e8077299c62894f08067001c2f782b8805b18448e1402b819a10b2013cbb50bb22c7a012cb8b16e60fe41838cad189e05c49418d5500490026007800900562e245d983b5004e2c72015c0090e0e2e2c5da83b5163e009e2ec80bd1f3900762f182890b1600742c4402588020872011c00703fe07d493880e08013001c00485e31e820a2414c807b2e9e15543578f610371008629082bf0439007614c8af903ee4fb40f280f91bae01bc0094011876a2f9458f81372d950026004800f81ee1c1c026400982520ed407c810700663e72003c15103be003c05c8b6300122d740898a41000e008c3928b4d00ba2d3c0088b5105ba4aa42df89ff13fa4cac68d8cad1d82005e874808c8023003c00380090172008c5ae8725169a01745a7872716562d8c61b8d9f09be1e3c5868e891099003e00780b5001e00248ef872721aa005c78a81df003a032c95489fd00b6313c6568195042e00441df80252f39004600380210021009689080070dda34648748ed90396108a010cda7044e30d479e84830805007600780b5003a002400791df000e211c39280cf1fe6009200ec00f0012477c00387270e4a435461b80ce802f002400791df03be009c08b80068023001c00492d5033219ac767400f83be0024008801d001e005c2cd872701720f145df8bd116fa16fc954816b2f3a0bfc7ce89ff03d6360c12d806c802f) (ReplayFast.packedGroup 6 0x4004801d00ba3c5400791df24ea007c0ab802b144608ac6b88ff3216e03d2015d26f01f2047200fc007003a000400791df08ce04fa00ec001001e477c38c804c801f0004004801f001e033c93a92d5006a0efc0ab8307003a3c5401992d2803b001c0048001003a033c02f8a3300f203ac0aa858f08de00ac6dc82830e563a9486a4035800e007c0078001019e119c068402d800e007402f8a3300f203ac0aa858f08de00ac116818d1b724d0c6df400f8002007c004805d1e2a1f3c93a92d519761bb401683bf060e00d47f980cb032a4aa408092971aa227fc4fe864b195a313c0079283206229f43648790806b000496a800924ea007c01683bf060e049c02e804b100e00ce13189fc805b017478a805f1d9a01e407c80d70052032c954807d13fa03d4656804505ca3b3a014c49f054a021200fc001009a05940009275009a1f3c96a80090dda007c78a802d1fe6032c10b92a913fa32b46278029077e0c1c00786bb122900b600f800124ea4b54004804b100e27f46568ecf1fb21e3c6cf8192803f000496a8009005a0094024801e805b49d401483bf126e078c0c98d508053009c01b40178686133416d400181720004019802d013227f465689ff1a36005cb0f803501f2016200bc0070002005c014802d802e00040198009005a00f402188071f3a27f46278061100e27fc68d800126460b8202dc0071c0a1b8ca25805a80c3001c02f84671a7630bc10190cd0f12512c6448055008a1ac418a821523420834750403d800208cca998dc8805b001c00b800100660024702801d00be1d2c69d86e3289600f4021880713fe27f449f8cad189e016c866806114f22e546068bbf16fa02a41da8759060e38e41d080651a3600b2032c3b92dc5018600386e31a7621343c788850df6082c933823080b7017c06a86e50dc604c4081404382ce028a01ec0c51c46155a019c007002e00240198a151ae206744034033808600f40198017000200240bc961f0082201c4fe8cad00b31c949814043800e00cc00b800100531d2c0144041833a001a01ec007002e00f43a58d3901d605542c7858b0dc216e4030403d800e005c0198001005100ce0038009002e000402f801d146601e407581550b1e162c23785b9100e27fc68d802b03fa063466186e48057050c78d959503ca5b94508819f2e1500a669d82c4803b017c71d830a802f00040d780f90002005c06d81071a360074418401781f2041c000801703563e7400ec3b52efd005e07c810700020024bbf83b51f3a16e40858fcb05120a642c4816d0aa611ea007c3070181000605c8009001e01740008029005600f44fe8cad01f227fc68d817919c60074a7a827b0c22005c7ec863f0c06010401981d103c901060148009001e0174000802b007a27f465689ff19c6007407c8d1b29ea05e413d86112646005a019c0070e9606ec372847308d208140fe814300f100ae00380f9001e000400484671a7643343a5819d100e3e744ff89fd1e5a346c656817924de587a014c009001e000407c849f2cd2367c29a81210f1e01747f981c1035a333cc1940178012003c02e8001172a2e3c02d8016801f02e4000800f01f200a40a489ff13fa346c6568c4f02f2501cc19941d01c500a607c800f000200247f981c1005203e4083800f219a00040048efb192e18fc07995392c4e288c10a89352062504a00bcb8117064f8c9958016805300240d38ff30051003e0048001004e0712000c0b900021554004804300660104015874b034e01440848f9d075a003c7968059000e1e24bfa898a801f003c0154061a4723e72015c007001200cc0d3880713fa313c6568043008204240288001005e15547f9802b01de3b3402f97f52d5a3f3c03c80d5028618fcaca81e480bf37e4003402b820e3e74796802b2ac1016e8c58b80805f15543d582791a9a00bcb758ab8808300cc02180010012016c3a58041034e201c7ce89ff13fa0eb479682151a3632b4627882f00b2001c30190cd1fe630bc75080ef041a213c999863f0342375c06381e48083016c007c74b0066010c86687cf00121bb439692791cca069c00788071f3a60cc4fe8215189e3a8416485c51e9201045d6405b800e00cc0048d3b01f2041c0d38f9d1e5a01660048033034e201c4fe8c4f008600047f9802b01dd00ce00480010086016400fc0070aaa17bc1448f410066162400f81f9021205b4238811525260a8c155909a80b300240248000801f288c5108d711a36201c991800e8093001c2aa85ef051205b47a080330546008c00f82210d62076417b82a70301010e00380010aaa0024013805100860a046fc8ecd2fea035c699807909ca011606a82a30165010e0048001004a069c40389ff1a360b4407c81071f3a3cb40158035a6462e52015c80713fe338c00e89fd1a364c8c6568b8117062e247a395b505d5009601385ef00a207342f78555051205b401982a32de1000605c8007001200048668025008a2a7440389ff13fa28246718d1b195a227400e8233006a1d2c0218d3b0dc637e4766802b089a01e49e3812f029a3f3c6aa83b50f6e051c70381d4808b00940008009093e367c37f878f041a069c0f8880713fa32b4627983308262e52012c001004a002402e8043953a201c4fe8cad006a2a7440389ff0077346c05e9322806b2e54a6c8fce804b)) (q (ReplayFast.packedGroup 5 0x3c00c802b0016004442d810f0cbe36cc02d800d00121e2200cc00b1fe6000a005c0b90066000400380f9000a02940788607105e286475f8a0f195a000c00a80c50016007c04e80210f1e0a340ee8018804300cc0008003001e031400380f9000a02940788607105e283c6568a191d7e002c00f809d1a5e414c37d86f90fee0a4c1288054803300cc0008003000e03e400280a501e2181c4178a0f195a286475f800b1a5e031400f809d0072006200fc0330002000c00380f9000a02940788607105e283c6568a191d7e002c6978015093e367cb2b878f00520a32007c001001e02bc045801f01be00fc05c8015007a00841764025800204f406f8015142a283c49a8135195a0d042d182df05190086019972329e1007e00080070172005400181a7001e02bc04580a50aba19c402180fb06f203e41768001006600dc00280e9014a157403f816107da3b8c50a8a17141e286c3d08e4b116632b444e928b009e005a007c001001e00fc06f80250b2619fc07c800505da00760008033017200549cb88df1d263b8c0c28020801f000401280031fe602ec05c807f05b20004001801f001e0074087807302e50096019800101e2001c05c80f9014a181c3f58a0f195a286475f82d7011606cc00a8e790c8e427450d889d01d2009407d91cb05d90096000801500061f3c11c802701be04f4146803f03aa1e8c0da400b8066000405280f10c0e005405781c300624ef4212400781720004019800b027a037c00a8003007e001c00280950036060c1318a0f2645001e0018145000d002e001800700ba02540164007817202540008033006e0054045807f0ad2006c024867f000e03ec1da8379004a037c0c1800b015e38b44998d1b127e4c8cada8d291ea21d8c0a984c68017000401980df07da0ed400185e3126e33fc68d893f26460584694839f0e961eac301826900150096000807f000e03ec0018049004a0b02003c0010066012400d808b0086037c00380af1c5a00ec49940078006011c029800680930004019801b002a022c078804901f60de405e930a809300cc00080f1003600540458043007e08bc9854043804e000a01ec001045d000e05c80950002006c07c80010066005400280031dc500de00080ec80670004184402380221eac14080dd062d001e2f18fcb0066001c01182211daa36e40f98261132249c43f387e90d59001e02b8006806b047c00340339e82001a015ce05000d007e6cd8006801f4dac0034001812a00040074009935a001a000c00900020d5c88995aa803b0b54003400f807e0002004c0010012001c1cc800080130df403140018172000400791df01b2) (q (ReplayFast.packedGroup 3 0x29400480af0aba005400d8183076a4c8c7718a15141e245c6638737073d000e0018145001d002e0008033006e00240578007014a003405d85bd001e000c02f800b01aa157400a8023012a016c074800500361e241da83ed26463a4c771814d142a283c31f864d0c961e3c7258cad198e182422a801703ca09b409983a2801b00cc000800f0006001c0528009015e157400680df007e022c02080fd00220014012932305d90046005800f00061dac01a802e801b003c001805f1d9a01e400580070022008c06b8d33008a004c6eb805100e10026004800101be164c005867f012a03e401f801b000a0072004c0070006) (ReplayFast.packedGroup 1 0x5c80030066000407c8005002a10e477182ec800b03e401980030002094a001c0b9012a00040198003000a03a4005813d000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h45 h52 h58 h59 h64 h76 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z3860,Z884,Z884⟩,⟨Z1553,Z4155,Z1553,Z1553⟩,(R Z2324 u105 105)⟩,⟨⟨(R u7 Z293 7),Z3318,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1053 u69 69),Z3942,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,Z2436⟩,⟨⟨Z493,Z3508,Z493,Z493⟩,⟨(R u57 Z1223 57),Z4010,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1403,Z4079,Z1403,Z1403⟩,Z2154,Z2794⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3144 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3882,Z928,Z928⟩,(R u32 Z1595 32),Z2361⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u70 Z1086 70),Z3960,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1783,Z2472⟩,⟨⟨Z534,Z3548,Z534,Z534⟩,⟨(R Z1294 u58 58),(R Z4027 u76 76),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),(R u52 Z2662 52)⟩,⟨⟨(R u71 Z732 71),Z3742,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1451 u61 61),Z4107,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2193 u59 59),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3198,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z3907,Z957,Z957⟩,(R u1 Z1656 1),Z2387⟩,⟨⟨(R u1 Z386 1),Z3405,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z3976,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1830,(R u57 Z2499 57)⟩,⟨⟨Z612,Z3593,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4044,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2028,(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3773,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u32 Z1492 32),(R Z4123 u45 45),(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2227,Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3262 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1000 u116 116),Z3925,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1718,Z2416⟩,⟨⟨Z446,Z3443,Z446,Z446⟩,⟨(R u71 Z1156 71),Z3994,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2586⟩,⟨⟨(R u70 Z661 70),Z3632,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1380 32),Z4061,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2074 57),Z2768⟩,⟨⟨Z854,Z3823,Z854,Z854⟩,⟨(R Z1531 u96 96),(R Z4139 u45 45),(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2243,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3097,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,Z3864,Z894,Z894⟩,⟨Z1573,Z4159,Z1573,Z1573⟩,Z2342⟩,⟨⟨(R u7 Z297 7),Z3322,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z3946,Z1057,Z1057⟩,Z1754,Z2448⟩,⟨⟨Z512,Z3514,Z512,Z512⟩,⟨(R u57 Z1231 57),Z4014,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1947 70),(R u52 Z2650 52)⟩,⟨⟨(R u7 Z704 7),Z3707,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1422 u76 76) u96 96),Z4083,(R (R Z1422 u76 76) u96 96),(R (R Z1422 u76 76) u96 96)⟩,(R (R Z2164 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3155 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3886,Z935,Z935⟩,(R u32 Z1608 32),Z2366⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z3964,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1794,Z2478⟩,⟨⟨Z548,Z3566,Z548,Z548⟩,⟨Z1309,(R Z4031 u76 76),Z1309,Z1309⟩,(R u71 Z1994 71),(R u52 Z2666 52)⟩,⟨⟨Z746,Z3752,Z746,Z746⟩,⟨(R u125 Z1458 125),Z4111,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2203,Z2829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z3911,Z963,Z963⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨(R u65 Z405 65),Z3417,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),(R Z3980 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1840,(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1356,Z4048,Z1356,Z1356⟩,Z2042,(R Z2749 u113 113)⟩,⟨⟨(R u1 Z806 1),Z3780,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u32 Z1497 32),Z4127,(R u32 Z1497 32),(R u32 Z1497 32)⟩,Z2231,Z2856⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3295,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3929,Z1004,Z1004⟩,Z1722,Z2421⟩,⟨⟨Z457,Z3469,Z457,Z457⟩,⟨(R u32 Z1172 32),(R Z3998 u45 45),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1903 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3641,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1384,Z4066,Z1384,Z1384⟩,Z2117,Z2779⟩,⟨⟨Z863,Z3829,Z863,Z863⟩,⟨(R u32 Z1536 32),Z4143,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2254,Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3102 u116 116) u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3874,Z903,Z903⟩,⟨(R Z1582 u96 96),Z4163,(R Z1582 u96 96),(R Z1582 u96 96)⟩,Z2348⟩,⟨⟨(R u71 Z303 71),Z3327,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z3950,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1763,(R Z2460 u64 64)⟩,⟨⟨(R Z521 u76 76),Z3522,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1269,(R Z4018 u76 76),Z1269,Z1269⟩,Z1952,(R u52 Z2654 52)⟩,⟨⟨(R u71 Z717 71),Z3713,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1427 u76 76) u96 96),Z4087,(R (R Z1427 u76 76) u96 96),(R (R Z1427 u76 76) u96 96)⟩,(R Z2169 u122 122),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3899,Z945,Z945⟩,(R (R u32 Z1612 32) u64 64),Z2371⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z3968,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,Z2484⟩,⟨⟨Z553,Z3572,Z553,Z553⟩,⟨(R (R Z1320 u89 89) u122 122),Z4036,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2704⟩,⟨⟨(R u32 Z755 32),Z3758,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R u32 Z1483 32),Z4115,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R Z2219 u105 105) u123 123),Z2837⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3236 u59 59) u64 64),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z978,Z3917,Z978,Z978⟩,Z1698,(R Z2406 u45 45)⟩,⟨⟨Z425,Z3427,Z425,Z425⟩,⟨(R u71 Z1142 71),Z3984,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1850 u116 116),Z2547⟩,⟨⟨(R u6 Z638 6),Z3616,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4053,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2049,Z2756⟩,⟨⟨Z814,Z3801,Z814,Z814⟩,⟨Z1512,Z4131,Z1512,Z1512⟩,Z2235,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3302,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z3933,Z1019,Z1019⟩,Z1730,Z2427⟩,⟨⟨(R Z473 u76 76),Z3488,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1186,Z4002,Z1186,Z1186⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨(R u70 Z677 70),Z3652,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 Z1388 32),Z4070,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2130,Z2783⟩,⟨⟨Z871,Z3835,Z871,Z871⟩,⟨(R u32 Z1540 32),Z4147,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2261,(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z3878,Z919,Z919⟩,⟨(R u32 Z1588 32),Z4167,(R u32 Z1588 32),(R u32 Z1588 32)⟩,Z2357⟩,⟨⟨(R u71 Z311 71),Z3335,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z3956,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2466⟩,⟨⟨Z528,Z3540,Z528,Z528⟩,⟨Z1290,(R (R Z4023 u45 45) u76 76),Z1290,Z1290⟩,(R u7 Z1968 7),(R u52 Z2658 52)⟩,⟨⟨(R u71 Z726 71),Z3719,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1440,Z4103,Z1440,Z1440⟩,Z2183,Z2811⟩⟩,⟨⟨⟨Z88,(R (R Z3184 u58 58) u64 64),Z88,Z88⟩,⟨Z951,(R Z3903 u76 76),Z951,Z951⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨(R u1 Z376 1),Z3385,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),Z3972,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1821,(R u57 Z2490 57)⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3578,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,⟨Z1343,Z4040,Z1343,Z1343⟩,Z2016,(R Z2721 u61 61)⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3763,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,⟨Z1487,Z4119,Z1487,Z1487⟩,Z2223,Z2841⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3245,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,(R Z3921 u45 45),Z985,Z985⟩,Z1707,Z2412⟩,⟨⟨Z437,Z3436,Z437,Z437⟩,⟨(R u71 Z1150 71),Z3988,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1874 u5 5) u45 45),(R u52 Z2554 52)⟩,⟨⟨(R u6 Z648 6),Z3620,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1376 32),Z4057,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2060,Z2761⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3809,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1526,(R Z4135 u45 45),Z1526,Z1526⟩,Z2239,(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3313 u96 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1029 u5 5),Z3937,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1741,Z2432⟩,⟨⟨Z480,Z3498,Z480,Z480⟩,⟨(R Z1210 u96 96),Z4006,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1923 6),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3661,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1392 32),Z4074,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R Z2140 u58 58),Z2790⟩,⟨⟨Z876,Z3841,Z876,Z876⟩,⟨Z1547,Z4151,Z1547,Z1547⟩,(R Z2272 u76 76),(R Z2911 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3052,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z3861,Z886,Z886⟩,⟨Z1560,Z4156,Z1560,Z1560⟩,Z2329⟩,⟨⟨(R u7 Z294 7),Z3319,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1054 u69 69),(R Z3943 u76 76),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,Z2437⟩,⟨⟨Z495,Z3509,Z495,Z495⟩,⟨(R u57 Z1225 57),Z4011,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3691,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1405,Z4080,Z1405,Z1405⟩,Z2156,Z2796⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3883,Z929,Z929⟩,(R u32 Z1598 32),Z2362⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),(R Z3961 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,Z2473⟩,⟨⟨Z537,Z3550,Z537,Z537⟩,⟨(R Z1295 u58 58),(R Z4028 u76 76),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),(R u52 Z2663 52)⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,⟨(R Z1452 u61 61),Z4108,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2194 u59 59),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3199,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z958 52),Z3908,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1661,Z2388⟩,⟨⟨Z391,Z3412,Z391,Z391⟩,⟨(R u7 Z1124 7),Z3977,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1832,(R u57 Z2502 57)⟩,⟨⟨Z613,Z3595,Z613,Z613⟩,⟨(R Z1348 u59 59),Z4045,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2033,(R u125 Z2728 125)⟩,⟨⟨(R u1 Z800 1),Z3775,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u32 Z1493 32),Z4124,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2228,Z2850⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3291,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1001 u116 116),Z3926,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1719,Z2418⟩,⟨⟨Z447,Z3445,Z447,Z447⟩,⟨Z1158,Z3995,Z1158,Z1158⟩,(R Z1900 u69 69),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3633,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1381 32),Z4062,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2078 57),Z2770⟩,⟨⟨Z856,Z3824,Z856,Z856⟩,⟨(R Z1533 u96 96),Z4140,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2250,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3866,Z896,Z896⟩,⟨Z1578,Z4160,Z1578,Z1578⟩,Z2343⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3323,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z3947,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1757,(R Z2456 u64 64)⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,⟨(R u57 Z1232 57),(R Z4015 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1949 70),(R u52 Z2651 52)⟩,⟨⟨(R u7 Z706 7),Z3708,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1424 u76 76) u96 96),Z4084,(R (R Z1424 u76 76) u96 96),(R (R Z1424 u76 76) u96 96)⟩,(R (R Z2166 u105 105) u122 122),Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3158,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3895,Z937,Z937⟩,(R (R u32 Z1609 32) u64 64),Z2367⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z3965,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1795,Z2479⟩,⟨⟨Z550,Z3568,Z550,Z550⟩,⟨(R (R Z1317 u89 89) u122 122),Z4032,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1997 71),(R u52 Z2667 52)⟩,⟨⟨(R u32 Z749 32),Z3754,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R Z1475 u89 89),Z4112,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2205,Z2833⟩⟩,⟨⟨⟨Z141,(R (R (R Z3232 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨(R u52 Z964 52),Z3912,(R u52 Z964 52),(R u52 Z964 52)⟩,(R (R Z1687 u105 105) u113 113),Z2399⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3422,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1130 7),Z3981,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1846 u116 116),Z2511⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,Z4049,Z1365,Z1365⟩,Z2043,Z2753⟩,⟨⟨(R u1 Z808 1),Z3786,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1499,Z4128,Z1499,Z1499⟩,Z2232,Z2857⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3296,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1006,Z3930,Z1006,Z1006⟩,Z1724,Z2422⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,⟨(R u32 Z1174 32),Z3999,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1905,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3642,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1385,Z4067,Z1385,Z1385⟩,Z2118,Z2780⟩,⟨⟨Z866,Z3830,Z866,Z866⟩,⟨(R u32 Z1537 32),Z4144,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2255,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3104 u116 116) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3875,Z907,Z907⟩,⟨(R Z1583 u96 96),Z4164,(R Z1583 u96 96),(R Z1583 u96 96)⟩,(R Z2351 u45 45)⟩,⟨⟨(R u71 Z308 71),Z3328,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z3951,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1769,(R Z2461 u64 64)⟩,⟨⟨(R Z522 u76 76),Z3524,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1274,(R Z4020 u76 76),Z1274,Z1274⟩,Z1958,(R u52 Z2655 52)⟩,⟨⟨(R u71 Z720 71),Z3715,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,Z4088,Z1428,Z1428⟩,Z2170,Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3900,Z947,Z947⟩,(R (R u32 Z1613 32) u64 64),Z2372⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨(R u70 Z1103 70),Z3969,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1803,Z2485⟩,⟨⟨Z580,Z3574,Z580,Z580⟩,⟨(R Z1321 u122 122),Z4037,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),Z2707⟩,⟨⟨(R u32 Z758 32),Z3759,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R u32 Z1484 32),Z4116,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R Z2220 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3237 u59 59) u61 61),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z979,Z3918,Z979,Z979⟩,Z1701,Z2409⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u71 Z1144 71),Z3985,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1851 u116 116),Z2548⟩,⟨⟨(R u6 Z642 6),Z3617,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1373 u123 123),(R Z4054 u45 45),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2051,Z2757⟩,⟨⟨(R u65 Z821 65),Z3803,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1513,(R Z4132 u45 45),Z1513,Z1513⟩,Z2236,Z2863⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3304,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3934,Z1022,Z1022⟩,Z1731,Z2429⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨Z1190,Z4003,Z1190,Z1190⟩,(R u6 Z1918 6),Z2607⟩,⟨⟨(R u70 Z679 70),Z3654,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1389,Z4071,Z1389,Z1389⟩,Z2132,Z2784⟩,⟨⟨Z872,Z3837,Z872,Z872⟩,⟨(R u32 Z1541 32),Z4148,(R u32 Z1541 32),(R u32 Z1541 32)⟩,Z2263,(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z3879,Z921,Z921⟩,(R u32 Z1589 32),Z2358⟩,⟨⟨(R u71 Z312 71),Z3337,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z3957,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1777,Z2467⟩,⟨⟨Z531,Z3545,Z531,Z531⟩,⟨(R Z1291 u58 58),(R Z4024 u76 76),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1973 7),(R u52 Z2659 52)⟩,⟨⟨(R u71 Z727 71),Z3721,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1442,(R Z4104 u45 45),Z1442,Z1442⟩,Z2185,Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3186 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,(R Z3904 u76 76),Z952,Z952⟩,(R u1 Z1649 1),Z2380⟩,⟨⟨(R u1 Z377 1),Z3386,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z3973,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1826,(R u57 Z2493 57)⟩,⟨⟨Z607,Z3579,Z607,Z607⟩,⟨(R Z1344 u59 59),Z4041,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2019,(R Z2722 u61 61)⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3764,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,⟨Z1488,Z4120,Z1488,Z1488⟩,Z2224,Z2843⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3247,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z988,(R Z3922 u45 45),Z988,Z988⟩,Z1710,Z2413⟩,⟨⟨Z440,Z3437,Z440,Z440⟩,⟨(R u71 Z1152 71),Z3991,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1876 u5 5) u45 45),(R u52 Z2557 52)⟩,⟨⟨(R u6 Z650 6),Z3623,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1377,Z4058,Z1377,Z1377⟩,Z2061,Z2762⟩,⟨⟨Z845,Z3816,Z845,Z845⟩,⟨(R Z1528 u96 96),(R Z4136 u45 45),(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2240,(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3314 u96 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z3938,Z1034,Z1034⟩,Z1742,Z2433⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,⟨(R Z1213 u96 96),Z4007,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1924 6),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3663,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1393 32),Z4075,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R Z2141 u58 58),Z2791⟩,⟨⟨Z878,Z3854,Z878,Z878⟩,⟨Z1549,Z4152,Z1549,Z1549⟩,(R Z2273 u76 76),(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u52 Z3072 52),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z3862,Z889,Z889⟩,⟨Z1571,Z4157,Z1571,Z1571⟩,Z2340⟩,⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1055 u69 69),(R Z3944 u76 76),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1748,Z2439⟩,⟨⟨Z496,Z3510,Z496,Z496⟩,⟨(R u57 Z1226 57),Z4012,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R u52 Z2648 52)⟩,⟨⟨(R u7 Z701 7),Z3696,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,(R Z4081 u45 45),Z1410,Z1410⟩,Z2158,Z2797⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3149 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3884,Z931,Z931⟩,(R u32 Z1599 32),Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),(R Z3962 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,Z2474⟩,⟨⟨Z538,Z3563,Z538,Z538⟩,⟨Z1306,(R Z4029 u76 76),Z1306,Z1306⟩,(R u71 Z1991 71),(R u52 Z2664 52)⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,⟨(R Z1453 u61 61),Z4109,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2195 u59 59),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z960 52),Z3909,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨(R u65 Z396 65),Z3413,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z3978,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1834,(R u57 Z2503 57)⟩,⟨⟨Z618,Z3596,Z618,Z618⟩,⟨Z1353,Z4046,Z1353,Z1353⟩,Z2034,Z2729⟩,⟨⟨(R u1 Z802 1),Z3776,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u32 Z1494 32),Z4125,(R u32 Z1494 32),(R u32 Z1494 32)⟩,Z2229,Z2853⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3292,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1002 u116 116),Z3927,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1720,Z2419⟩,⟨⟨Z453,Z3446,Z453,Z453⟩,⟨Z1163,Z3996,Z1163,Z1163⟩,(R Z1901 u69 69),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3635,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u32 Z1382 32),Z4063,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u57 Z2080 57),Z2771⟩,⟨⟨Z858,Z3825,Z858,Z858⟩,⟨Z1534,Z4141,Z1534,Z1534⟩,Z2251,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z3868,Z898,Z898⟩,⟨Z1579,Z4161,Z1579,Z1579⟩,Z2345⟩,⟨⟨(R u71 Z301 71),Z3324,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z3948,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1758,(R Z2458 u64 64)⟩,⟨⟨Z516,Z3519,Z516,Z516⟩,⟨(R u57 Z1234 57),(R Z4016 u76 76),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R u52 Z2652 52)⟩,⟨⟨Z709,Z3710,Z709,Z709⟩,⟨(R Z1425 u76 76),Z4085,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R (R Z2167 u105 105) u122 122),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3178,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3896,Z939,Z939⟩,(R (R u32 Z1610 32) u64 64),Z2368⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z3966,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1798,Z2482⟩,⟨⟨Z551,Z3569,Z551,Z551⟩,⟨(R (R Z1318 u89 89) u122 122),Z4033,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1999 71),Z2700⟩,⟨⟨(R u32 Z751 32),Z3756,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1481,Z4113,Z1481,Z1481⟩,Z2214,Z2834⟩⟩,⟨⟨⟨Z161,(R (R (R Z3233 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨(R u52 Z970 52),Z3915,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1693,Z2401⟩,⟨⟨Z421,Z3424,Z421,Z421⟩,⟨Z1132,Z3982,Z1132,Z1132⟩,(R Z1848 u116 116),Z2541⟩,⟨⟨Z633,Z3614,Z633,Z633⟩,⟨(R (R Z1370 u89 89) u123 123),Z4051,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2045,Z2754⟩,⟨⟨(R u1 Z809 1),Z3787,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1500,Z4129,Z1500,Z1500⟩,Z2233,Z2858⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3298,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z3931,Z1013,Z1013⟩,Z1725,Z2424⟩,⟨⟨(R Z468 u76 76),Z3472,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u32 Z1178 32),Z4000,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1386 32),(R Z4068 u45 45),(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2121,Z2781⟩,⟨⟨Z868,Z3832,Z868,Z868⟩,⟨(R u32 Z1538 32),Z4145,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2257,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3132 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3876,Z913,Z913⟩,⟨(R Z1584 u96 96),Z4165,(R Z1584 u96 96),(R Z1584 u96 96)⟩,(R Z2353 u45 45)⟩,⟨⟨(R u71 Z309 71),Z3331,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z3952,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1772,Z2462⟩,⟨⟨(R Z524 u76 76),Z3531,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1277,(R Z4021 u76 76),Z1277,Z1277⟩,(R u7 Z1965 7),(R u52 Z2656 52)⟩,⟨⟨(R u71 Z721 71),Z3716,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1431,Z4089,Z1431,Z1431⟩,Z2171,Z2809⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,Z3901,Z948,Z948⟩,Z1640,Z2374⟩,⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z3970,Z1105,Z1105⟩,(R u52 Z1811 52),Z2486⟩,⟨⟨(R Z601 u5 5),Z3575,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4038,Z1322,Z1322⟩,(R u71 Z2004 71),Z2710⟩,⟨⟨Z761,Z3760,Z761,Z761⟩,⟨(R u32 Z1485 32),Z4117,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R Z2221 u123 123),Z2839⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3240 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z980,Z3919,Z980,Z980⟩,Z1704,Z2410⟩,⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u71 Z1146 71),Z3986,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2551⟩,⟨⟨(R u6 Z644 6),Z3618,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4055,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2054,Z2758⟩,⟨⟨(R u65 Z824 65),Z3806,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1514,(R Z4133 u45 45),Z1514,Z1514⟩,Z2237,(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3307,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3935,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1733,Z2430⟩,⟨⟨Z477,Z3491,Z477,Z477⟩,⟨Z1196,Z4004,Z1196,Z1196⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨Z682,Z3656,Z682,Z682⟩,⟨Z1390,Z4072,Z1390,Z1390⟩,Z2135,Z2785⟩,⟨⟨Z873,Z3839,Z873,Z873⟩,⟨(R u32 Z1543 32),Z4149,(R u32 Z1543 32),(R u32 Z1543 32)⟩,Z2266,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3142 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z3880,Z924,Z924⟩,(R u32 Z1590 32),Z2359⟩,⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z3958,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1778,Z2469⟩,⟨⟨Z532,Z3546,Z532,Z532⟩,⟨(R Z1292 u58 58),(R Z4025 u76 76),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),(R u52 Z2660 52)⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1445,Z4105,Z1445,Z1445⟩,Z2188,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3187 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z3905,Z954,Z954⟩,(R u1 Z1650 1),Z2381⟩,⟨⟨(R u1 Z379 1),Z3388,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z3974,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1827,(R u57 Z2496 57)⟩,⟨⟨Z609,Z3589,Z609,Z609⟩,⟨(R Z1345 u59 59),Z4042,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2022,(R Z2724 u61 61)⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3769,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,⟨Z1490,Z4121,Z1490,Z1490⟩,Z2225,Z2844⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u125 Z3252 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z994,Z3923,Z994,Z994⟩,Z1715,Z2414⟩,⟨⟨Z442,Z3439,Z442,Z442⟩,⟨(R u71 Z1153 71),Z3992,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2560⟩,⟨⟨(R u6 Z651 6),Z3629,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1378,Z4059,Z1378,Z1378⟩,(R u57 Z2067 57),Z2764⟩,⟨⟨Z847,Z3817,Z847,Z847⟩,⟨(R Z1529 u96 96),(R Z4137 u45 45),(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2241,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3316 u96 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z3940,Z1041,Z1041⟩,Z1743,Z2434⟩,⟨⟨Z484,Z3501,Z484,Z484⟩,⟨(R Z1215 u96 96),Z4008,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1925 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z694 7),Z3670,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 Z1394 32),Z4076,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R Z2142 u58 58),Z2792⟩,⟨⟨Z880,Z3858,Z880,Z880⟩,⟨Z1550,Z4153,Z1550,Z1550⟩,(R Z2275 u76 76),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z3863,Z892,Z892⟩,⟨Z1572,Z4158,Z1572,Z1572⟩,Z2341⟩,⟨⟨(R u7 Z296 7),Z3321,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1056 u69 69),Z3945,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1751,Z2442⟩,⟨⟨Z500,Z3512,Z500,Z500⟩,⟨(R u57 Z1229 57),Z4013,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1946 70),(R u52 Z2649 52)⟩,⟨⟨(R u7 Z703 7),Z3701,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,Z4082,Z1416,Z1416⟩,Z2161,Z2800⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3150 121) 125),Z35,Z35⟩,⟨Z933,Z3885,Z933,Z933⟩,(R u32 Z1601 32),Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3359,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z3963,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,Z2475⟩,⟨⟨Z540,Z3564,Z540,Z540⟩,⟨Z1307,(R Z4030 u76 76),Z1307,Z1307⟩,(R u71 Z1993 71),(R u52 Z2665 52)⟩,⟨⟨(R u32 Z745 32),Z3750,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R Z1454 u61 61),Z4110,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2201,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z961 52),Z3910,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨(R u65 Z399 65),Z3415,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),(R Z3979 u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1836,(R u57 Z2505 57)⟩,⟨⟨Z619,Z3598,Z619,Z619⟩,⟨Z1354,Z4047,Z1354,Z1354⟩,Z2035,(R u125 Z2734 125)⟩,⟨⟨(R u1 Z804 1),Z3778,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u32 Z1496 32),Z4126,(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2230,Z2854⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3293,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1003 u116 116),Z3928,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1721,Z2420⟩,⟨⟨Z454,Z3467,Z454,Z454⟩,⟨(R u32 Z1168 32),(R Z3997 u45 45),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1902 u69 69),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3639,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1383,Z4065,Z1383,Z1383⟩,(R Z2086 u45 45),Z2776⟩,⟨⟨Z860,Z3826,Z860,Z860⟩,⟨(R u32 Z1535 32),Z4142,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2252,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3101 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z900,Z3873,Z900,Z900⟩,⟨(R Z1581 u96 96),Z4162,(R Z1581 u96 96),(R Z1581 u96 96)⟩,Z2346⟩,⟨⟨(R u71 Z302 71),Z3325,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z3949,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,(R Z2459 u64 64)⟩,⟨⟨Z519,Z3521,Z519,Z519⟩,⟨(R u57 Z1235 57),(R Z4017 u76 76),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R u52 Z2653 52)⟩,⟨⟨(R u71 Z714 71),Z3712,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1426 u76 76) u96 96),Z4086,(R (R Z1426 u76 76) u96 96),(R (R Z1426 u76 76) u96 96)⟩,(R (R Z2168 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3897,Z942,Z942⟩,(R (R u32 Z1611 32) u64 64),Z2369⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z3967,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1799,Z2483⟩,⟨⟨Z552,Z3570,Z552,Z552⟩,⟨(R (R Z1319 u89 89) u122 122),Z4034,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2701⟩,⟨⟨Z752,Z3757,Z752,Z752⟩,⟨(R u32 Z1482 32),(R Z4114 u45 45),(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R Z2217 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨Z164,(R (R (R Z3234 u59 59) u61 61) u64 64),Z164,Z164⟩,⟨Z972,Z3916,Z972,Z972⟩,Z1695,(R Z2404 u45 45)⟩,⟨⟨Z424,Z3425,Z424,Z424⟩,⟨(R u71 Z1139 71),Z3983,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1849 u116 116),(R u52 Z2545 52)⟩,⟨⟨(R u6 Z635 6),Z3615,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4052,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2048,Z2755⟩,⟨⟨(R u1 Z811 1),Z3789,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1506,Z4130,Z1506,Z1506⟩,Z2234,Z2859⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3301,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1015,Z3932,Z1015,Z1015⟩,Z1727,Z2425⟩,⟨⟨(R Z469 u76 76),Z3481,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u32 Z1181 32),Z4001,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1914 6),(R u52 Z2601 52)⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1387 32),Z4069,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2124,Z2782⟩,⟨⟨Z870,Z3833,Z870,Z870⟩,⟨(R u32 Z1539 32),Z4146,(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2260,(R Z2906 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3877,Z916,Z916⟩,⟨(R Z1585 u96 96),Z4166,(R Z1585 u96 96),(R Z1585 u96 96)⟩,Z2356⟩,⟨⟨(R u71 Z310 71),Z3333,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z3955,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1774,Z2464⟩,⟨⟨(R Z525 u76 76),Z3534,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1286,(R Z4022 u76 76),Z1286,Z1286⟩,(R u7 Z1967 7),(R u52 Z2657 52)⟩,⟨⟨(R u71 Z723 71),Z3718,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1436,Z4102,Z1436,Z1436⟩,Z2177,Z2810⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3902,Z950,Z950⟩,(R u1 Z1644 1),Z2377⟩,⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z3971,Z1110,Z1110⟩,(R u52 Z1818 52),Z2487⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3577,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1339,(R Z4039 u45 45),Z1339,Z1339⟩,Z2011,Z2713⟩,⟨⟨Z769,Z3762,Z769,Z769⟩,⟨Z1486,Z4118,Z1486,Z1486⟩,(R (R Z2222 u105 105) u123 123),Z2840⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3241 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z982,Z3920,Z982,Z982⟩,Z1705,Z2411⟩,⟨⟨Z434,Z3434,Z434,Z434⟩,⟨(R u71 Z1148 71),Z3987,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1864,(R u52 Z2553 52)⟩,⟨⟨(R u6 Z647 6),Z3619,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,Z4056,Z1375,Z1375⟩,Z2059,Z2760⟩,⟨⟨(R u65 Z830 65),Z3808,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1525,(R Z4134 u45 45),Z1525,Z1525⟩,Z2238,Z2869⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3312 u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3936,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1736,Z2431⟩,⟨⟨Z478,Z3495,Z478,Z478⟩,⟨Z1202,Z4005,Z1202,Z1202⟩,(R u6 Z1921 6),Z2639⟩,⟨⟨Z686,Z3660,Z686,Z686⟩,⟨Z1391,Z4073,Z1391,Z1391⟩,(R Z2138 u58 58),Z2786⟩,⟨⟨Z875,Z3840,Z875,Z875⟩,⟨(R u32 Z1544 32),Z4150,(R u32 Z1544 32),(R u32 Z1544 32)⟩,(R Z2271 u76 76),(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3143 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z3881,Z925,Z925⟩,(R u32 Z1593 32),Z2360⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3341,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z3959,Z1079,Z1079⟩,Z1780,Z2471⟩,⟨⟨Z533,Z3547,Z533,Z533⟩,⟨(R Z1293 u58 58),(R Z4026 u76 76),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),(R u52 Z2661 52)⟩,⟨⟨(R u71 Z730 71),Z3724,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1450 u61 61),Z4106,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2191 u59 59),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z3193 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z955 52),Z3906,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨(R u1 Z382 1),Z3390,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),Z3975,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1829,(R u57 Z2497 57)⟩,⟨⟨Z610,Z3591,Z610,Z610⟩,⟨(R Z1346 u59 59),Z4043,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2025,(R Z2725 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3771,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1491,Z4122,Z1491,Z1491⟩,Z2226,Z2845⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u125 Z3253 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,Z3924,Z998,Z998⟩,Z1716,Z2415⟩,⟨⟨Z443,Z3441,Z443,Z443⟩,⟨(R u71 Z1155 71),Z3993,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3631,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1379,Z4060,Z1379,Z1379⟩,(R u57 Z2072 57),Z2767⟩,⟨⟨Z849,Z3820,Z849,Z849⟩,⟨(R Z1530 u96 96),(R Z4138 u45 45),(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2242,Z2887⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z3941,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2435⟩,⟨⟨Z490,Z3505,Z490,Z490⟩,⟨(R u57 Z1220 57),Z4009,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1935 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z4078,Z1395,Z1395⟩,(R Z2143 u58 58),Z2793⟩,⟨⟨Z882,Z3859,Z882,Z882⟩,⟨Z1552,Z4154,Z1552,Z1552⟩,(R u125 Z2305 125),(R u57 Z2928 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
