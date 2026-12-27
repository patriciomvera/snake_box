import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2176713 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 1712273) (lf 16107233392) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 15906480331) (lf 132507057873125)) (node (node (lf 1269787) (lf 12885426228) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 4353827965996922093590) (lf 9445818464107210014928)) (node (node (lf 15235063971) (lf 136354743648356) (lf 15235063971) (lf 15235063971)) (lf 106115691405487) (lf 122610245099679) (lf 17181671612))) (node (node (node (lf 1351813) (lf 425989) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 14564253893) (lf 15638257893)) (node (node (lf 29139004497941) (lf 12886089792) (lf 29139004497941) (lf 29139004497941)) (lf 2213861519564692815892) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 981886983818403986) (lf 126456051843126) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559979) (lf 66526963769369) (lf 1007667)) (node (lf 774711505958748292) (lf 9371810785588751548590) (lf 7181475939) (lf 140754603065566))) (node (node (node (lf 9887797121271134814212) (lf 15704563818) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 1663051) (lf 16175145129)) (node (node (lf 100615582834835) (lf 16644186232) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 16174948557) (lf 140203907735787)) (node (node (lf 4228112407) (lf 119859653066816) (lf 4228112407) (lf 4228112407)) (lf 35738222026797) (lf 121510733373595) (lf 8523800631)) (node (lf 100616656707747) (lf 141300197744801) (lf 57731139264549) (lf 3162371))) (node (node (node (lf 1433745) (lf 12483354682) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 3246879176145877762056) (lf 139648178307096) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524279136281) (lf 14832787653) (lf 9372026984762365821102)) (node (node (lf 53330676293663) (lf 14630518874) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244527) (lf 14832853149) (lf 140754200232120)) (node (lf 3837138962656239321096) (lf 13624729795) (lf 1062977070778040484) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 58827831861283) (lf 13893165251) (lf 62129454243941)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14832738501) (lf 15906726117)) (node (node (lf 102815008792731) (lf 15301640244) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 122610110881943) (lf 9445818464106941382832)) (node (node (lf 12013887651) (lf 136354877866086) (lf 12013887651) (lf 12013887651)) (lf 106115691372703) (lf 140202699579551) (lf 69826975227967))) (node (node (node (lf 319495) (lf 12483338298) (lf 319495) (lf 319495)) (lf 1417261) (lf 15638143175) (lf 132506789404841)) (node (node (lf 10537312403) (lf 14630920282) (lf 10537312403) (lf 10537312403)) (lf 4279914870218672078868) (lf 14966972619) (lf 62129856929839)) (node (node (lf 10805813403) (lf 139650191573046) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 16711885015) (lf 1859763)) (node (lf 1368103) (lf 1581121) (lf 6913024035) (lf 140203706269886))) (node (node (node (lf 1286277) (lf 16644087928) (lf 1286277) (lf 1286277)) (lf 4228243495) (lf 12175256455500821782594) (lf 61030211084331)) (node (node (lf 118209782161559) (lf 10200973336) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552431766) (lf 5839151123) (lf 132507192058063)) (node (node (lf 12819112095) (lf 128655746220096) (lf 12819112095) (lf 12819112095)) (lf 35738221977645) (lf 999920078253867210) (lf 2039929)) (node (lf 127005875314855) (lf 9445602264933595545776) (lf 4280113054993776934948) (lf 3227907))) (node (node (node (lf 1695879) (lf 14362402902) (lf 1695879) (lf 1695879)) (lf 35737416605737) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 119307280507029) (lf 105564391079976) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 14832836757) (lf 508967238281003088)) (node (node (lf 87045020344130017658339344) (lf 131956025983066) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356211743) (lf 53332690034775) (lf 8523833451)) (node (lf 97318121824421) (lf 8338874188302428700867) (lf 1892455) (lf 3227927)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 15503843527) (lf 62129454243881)) (node (node (lf 12013723795) (lf 11275477032) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 1695823) (lf 15906726061)) (node (node (lf 120409073885339) (lf 16643981364) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628641944) (lf 999917878962176150) (lf 958563)) (node (node (lf 55528894275619) (lf 139653681234026) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309487) (lf 1144036915530023070) (lf 572024230804963390))) (node (node (node (lf 1368199) (lf 14630821978) (lf 1368199) (lf 1368199)) (lf 15906218155) (lf 15638143173) (lf 136905372803301)) (node (node (lf 17044108140563) (lf 15302008932) (lf 17044108140563) (lf 17044108140563)) (lf 4353710855362368127014) (lf 16040845519) (lf 69826572574799)) (node (node (lf 10805813397) (lf 12483035194) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 1777817) (lf 8121131061)) (node (lf 56628540153895) (lf 292766964886405152) (lf 15369789603) (lf 141304358969585))) (node (node (node (lf 1679517) (lf 10201653272) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 120410282221763) (lf 4058770143806306730026)) (node (node (lf 118209782210711) (lf 117657945423896) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 1728659) (lf 140203773485287)) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (lf 12953559227) (lf 999919527894007962) (lf 4464643554372395663416)) (node (lf 127005875364007) (lf 9445602263833815416992) (lf 128108474425509) (lf 3178765))) (node (node (node (lf 927837191354318982) (lf 1106016) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318524526761) (lf 6241787981) (lf 62129722712165)) (node (node (lf 119307817394325) (lf 125355600674856) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023593) (lf 120960776290452) (lf 508967238012370992)) (node (node (lf 725166411895472272) (lf 15435874400) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638576148527) (lf 52232909938767) (lf 8255266875)) (node (lf 128105521160359) (lf 15369543875) (lf 4353927054535982366758) (lf 3309863)))) (node (node (node (node (lf 303109) (lf 1187973) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 127008023044291) (lf 66527500738601)) (node (node (lf 7748434236364146507923) (lf 12215001142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 5302214727) (lf 16175177933)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 4501284810151336230938) (lf 1777753) (lf 974947)) (node (lf 95119098552483) (lf 140200551866527) (lf 436900847076114464) (lf 141304358887647))) (node (node (node (lf 6198790635083801870468) (lf 15301910628) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 1044949476048404616) (lf 136904835899561)) (node (node (lf 47832446984211) (lf 15704662122) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957927) (lf 62128917192781) (lf 69826438324303)) (node (node (lf 14832345237) (lf 131953878499386) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 122610379350219) (lf 8121147479)) (node (lf 88858040197222780681601030) (lf 106115691389089) (lf 15772442819) (lf 17249018049))) (node (node (node (lf 385041) (lf 1105972) (lf 385041) (lf 385041)) (lf 12819226795) (lf 129206509461699) (lf 130307900334251)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 14698569923) (lf 140203773485231)) (node (node (lf 8191210140627843104918) (lf 128657222615126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953559197) (lf 14832853197) (lf 141303956185273)) (node (lf 8486322024707362447494) (lf 5033746499) (lf 130307766132901) (lf 3326221))) (node (node (node (lf 663569) (lf 15436144742) (lf 663569) (lf 663569)) (lf 132503030833321) (lf 7315628109) (lf 62129722662989)) (node (node (lf 7969822190145161576596) (lf 136350717116456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 1761367) (lf 141303419363561)) (node (node (lf 1335331) (lf 17046683744) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 69825364451359) (lf 17248788669)) (node (lf 8560118009301034123428) (lf 1679557) (lf 127008828350631) (lf 3178821))))) (node (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 56630687883331) (lf 1071984270166769830)) (node (node (lf 1204243) (lf 16643981319) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 14027432133) (lf 16175177963)) (node (node (lf 50031738724379) (lf 14362001460) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 4353854988144777674774) (lf 9445818464107210014896)) (node (node (lf 11476983971) (lf 139653278580836) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 140202699612367) (lf 15839494332))) (node (node (node (lf 1613957) (lf 1089588) (lf 1613957) (lf 1613957)) (lf 1053944579064430763) (lf 15637995717) (lf 128108608659625)) (node (node (lf 10182728842672787832836) (lf 14362001425) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4279914871868140961828) (lf 14966989007) (lf 1957999)) (node (node (lf 981886983952621714) (lf 128655075131446) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559963) (lf 1777879) (lf 811059)) (node (lf 1026913085091496068) (lf 9371810785588751548574) (lf 6778806339) (lf 140754603065534))) (node (node (node (lf 1286289) (lf 16107044869) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 58829979623499) (lf 16712016041)) (node (node (lf 118207768879251) (lf 17046683665) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552530086) (lf 1080978823360118928) (lf 132507192090831)) (node (node (lf 3468267126628559306774) (lf 12885688384) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35738222026781) (lf 122610245066907) (lf 7986798679)) (node (lf 127004935774371) (lf 141300197728441) (lf 4280131071041755430980) (lf 3187075))) (node (node (node (lf 1695889) (lf 12885426183) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 1053962173398221003) (lf 129207851638955)) (node (node (lf 88520954929301) (lf 11274715176) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542185) (lf 14832787605) (lf 9372026984762097385646)) (node (node (lf 53328528777241) (lf 125358956118106) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244511) (lf 1810637) (lf 136904768684216)) (node (lf 3837174991453258285064) (lf 14161600707) (lf 1044961022799544484) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 14430036163) (lf 66527500755045)) (node (node (lf 10403094675) (lf 10200743953) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 15906480325) (lf 130307900350669)) (node (node (lf 120407194837147) (lf 15435874356) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495894168) (lf 122609976631447) (lf 9445818463007429755056)) (node (node (lf 15235113123) (lf 139653412798566) (lf 15235113123) (lf 15235113123)) (lf 140200686117047) (lf 1144036915530088654) (lf 69826438225983))) (node (node (node (lf 581639) (lf 12885991488) (lf 581639) (lf 581639)) (lf 11879686315) (lf 15637995657) (lf 16712016103)) (node (node (lf 10537345173) (lf 786449) (lf 10537345173) (lf 10537345173)) (lf 4279914871868140847124) (lf 16040714443) (lf 69826572574823)) (node (node (lf 10537361557) (lf 105565599039546) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 14564384921) (lf 1728691)) (node (lf 56627600613411) (lf 292768064666533936) (lf 15504023779) (lf 17249067257))) (node (node (node (lf 1417349) (lf 17046741118) (lf 1417349) (lf 1417349)) (lf 7449468967) (lf 12175328513094859710530) (lf 61030076604459)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 855784546461073558) (lf 1761491) (lf 132507192058031)) (node (node (lf 14966595743) (lf 131954281152576) (lf 14966595743) (lf 14966595743)) (lf 35738221977629) (lf 999920078253867162) (lf 545000433883349080)) (node (lf 100617059360931) (lf 9445602264933595545760) (lf 4280131071041755185188) (lf 3293443))) (node (node (node (lf 1433759) (lf 14630469639) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 5167996997) (lf 1062978719843958954)) (node (node (lf 119307817394327) (lf 117659019165736) (lf 119307817394327) (lf 119307817394327)) (lf 66524279119913) (lf 14564237461) (lf 508967238281003056)) (node (node (lf 88521357631641) (lf 136354072559706) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956087) (lf 69825498701915) (lf 8523833435)) (node (lf 101716168335525) (lf 1613893) (lf 4353927054535982596166) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 15503909063) (lf 66527500754985)) (node (node (lf 14161207443) (lf 426001) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 5436465223) (lf 16175177957)) (node (node (lf 102815008776339) (lf 17046683700) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120665752) (lf 972895731106496662) (lf 958547)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309471) (lf 1144036915261587614) (lf 572024230268092478))) (node (node (node (lf 1630343) (lf 786437) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 15637979273) (lf 16175145189)) (node (node (lf 47830433718291) (lf 15435874321) (lf 47830433718291) (lf 47830433718291)) (lf 4353710855362368126998) (lf 8781650092566125297862) (lf 69826572574767)) (node (node (lf 12684894365) (lf 125356808634426) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 16711884953) (lf 7852564533)) (node (lf 56628003266595) (lf 106115691421881) (lf 15772475619) (lf 141304358969537))) (node (node (node (lf 1679533) (lf 11274616839) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 6715326495144419672198) (lf 119856968712216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813337) (lf 14698602707) (lf 131407411994831)) (node (node (lf 12819095703) (lf 14362083414) (lf 12819095703) (lf 12819095703)) (lf 12685107373) (lf 1810525) (lf 545000433077911608)) (node (lf 6715398561535624495238) (lf 1597507) (lf 130307497681093) (lf 3195149))) (node (node (node (lf 139273) (lf 15301640199) (lf 139273) (lf 139273)) (lf 106114751783081) (lf 7315529805) (lf 62129722712109)) (node (node (lf 101715094446217) (lf 126455112319016) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023577) (lf 118761350267028) (lf 132507192107241)) (node (node (lf 864779649745649808) (lf 15704342624) (lf 864779649745649808) (lf 864779649745649808)) (lf 34638576148511) (lf 69825364451415) (lf 8255135803)) (node (lf 101716705222821) (lf 13758931139) (lf 4353927053985891008550) (lf 3309867)))) (node (node (node (node (lf 565253) (lf 10201636888) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 127008023109831) (lf 66528037642281)) (node (node (lf 1220629) (lf 12482723857) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 6375989323) (lf 16175177901)) (node (node (lf 837756402579759250) (lf 119858981978166) (lf 837756402579759250) (lf 837756402579759250)) (lf 4501275802401721630746) (lf 66526963769431) (lf 974899)) (node (lf 125905424130211) (lf 140200551833775) (lf 436900846807679008) (lf 141304358887615))) (node (node (node (lf 237585) (lf 15435874309) (lf 237585) (lf 237585)) (lf 15906218149) (lf 1044953874094915720) (lf 15638241449)) (node (node (lf 47832447049751) (lf 16107044881) (lf 47832447049751) (lf 47832447049751)) (lf 105015642841255) (lf 12396716465226540220432) (lf 69826438324271)) (node (node (lf 14832607389) (lf 136351925076026) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 122610379350171) (lf 8121147447)) (node (lf 88859811084653856798556166) (lf 141300197744825) (lf 15772442787) (lf 17248952513))) (node (node (node (lf 647185) (lf 12214255623) (lf 647185) (lf 647185)) (lf 16040452267) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 48930482233365) (lf 128653061865496) (lf 48930482233365) (lf 48930482233365)) (lf 66524816023607) (lf 14698569875) (lf 140203773452495)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (lf 864795044787617948) (lf 1810651) (lf 136904835801273)) (node (lf 8486322024707295297670) (lf 13356277955) (lf 128108474179749) (lf 3162383))) (node (node (node (lf 1187977) (lf 15704342535) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 14027432139) (lf 62129722662957)) (node (node (lf 7969822186296669536392) (lf 139649252048936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 48934106488855) (lf 141303419363537)) (node (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (lf 69823216672815) (lf 69825364418639) (lf 15906611389)) (node (lf 8560081976655523119240) (lf 15369609413) (lf 131407143297191) (lf 3195205))))) (node (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 56630687948871) (lf 1071983720075411622)) (node (node (lf 1543675923) (lf 16644104312) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497287824) (lf 14832771277) (lf 132507057873101)) (node (node (lf 50031738740763) (lf 14630469684) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184553) (lf 4353854987594686316566) (lf 8892402629997261095088)) (node (node (lf 12013854883) (lf 128658296356966) (lf 12013854883) (lf 12013854883)) (lf 140200686117051) (lf 140202699612319) (lf 140753327849660))) (node (node (node (lf 73735) (lf 12214902838) (lf 73735) (lf 73735)) (lf 1053944578930204834) (lf 13356277897) (lf 136905372803303)) (node (node (lf 86321931657363) (lf 14362484822) (lf 86321931657363) (lf 86321931657363)) (lf 4279914871868140961812) (lf 16040730831) (lf 62129856929895)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 16711885015) (lf 4501537042519412064306)) (node (lf 1026915284114751620) (lf 9371810785588751483038) (lf 6778806307) (lf 140754602934462))) (node (node (node (lf 1417361) (lf 16107217008) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 58829979639883) (lf 9150666052579048063144)) (node (node (lf 100615985504407) (lf 17046839422) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530070) (lf 1728595) (lf 132507192090799)) (node (node (lf 10805829787) (lf 125357211287616) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 122610245001371) (lf 7986798647)) (node (lf 100617059377319) (lf 141300197728433) (lf 4280131071041755430948) (lf 3195139))) (node (node (node (lf 1302663) (lf 12886007872) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 1053962173263995074) (lf 1071986469458690250)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 14161584277) (lf 9372022478413690945710)) (node (node (lf 53330676293661) (lf 126458467762266) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 1810589) (lf 1153058409375531192)) (node (lf 3837174995301750325256) (lf 15235342531) (lf 1062975421309026468) (lf 3326223)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 15503777987) (lf 57731273498665)) (node (node (lf 12013707411) (lf 10201735192) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 15906611405) (lf 130307900350637)) (node (node (lf 102814874558611) (lf 15704342580) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120780456) (lf 122609976533143) (lf 974965)) (node (node (lf 8338730055520019054755) (lf 131957099724906) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117039) (lf 1004422578034032798) (lf 572024230805094494))) (node (node (node (lf 1122439) (lf 14362386518) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 14564335813) (lf 136904835915945)) (node (node (lf 702645114753925252) (lf 1187936) (lf 702645114753925252) (lf 702645114753925252)) (lf 1499191) (lf 14966972615) (lf 62129856897103)) (node (node (lf 12684861595) (lf 117660227125306) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 136903762043033) (lf 15168323762)) (node (lf 30239724216359) (lf 292768064666533920) (lf 15772459235) (lf 17249067249))) (node (node (node (lf 1679493) (lf 1187975) (lf 1679493) (lf 1679493)) (lf 7449600047) (lf 120410416455883) (lf 4501501009324950700106)) (node (node (lf 118208171532435) (lf 102264782405656) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 1794259) (lf 140203907735759)) (node (node (lf 10671579287) (lf 136352327729216) (lf 10671579287) (lf 10671579287)) (lf 106115557187757) (lf 999920078253801626) (lf 545000433883349048)) (node (lf 127005338427555) (lf 9445602264933595480224) (lf 130307766132963) (lf 3326211))) (node (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 7315497035) (lf 1071985919098699946)) (node (node (lf 119307280507017) (lf 119858042454056) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119897) (lf 14832672917) (lf 4169459615997977296944)) (node (node (lf 106113677910169) (lf 139652607492186) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956079) (lf 69825498701911) (lf 8523833403)) (node (lf 92919941079177) (lf 1459208065340948484) (lf 4353927054535982596134) (lf 3211559)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 118211393151171) (lf 66528037642341)) (node (node (lf 12013756563) (lf 1187892) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 6376005711) (lf 132507057823949)) (node (node (lf 120407194820755) (lf 102266795671606) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 999917878962077846) (lf 958515)) (node (node (lf 55528894308389) (lf 139654083887216) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 436900847076180048) (lf 572022031244836926))) (node (node (node (lf 1122313) (lf 1089632) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 1044953874766020804) (lf 132506789388457)) (node (node (lf 47830836387863) (lf 15436226662) (lf 47830836387863) (lf 47830836387863)) (lf 4353683833214512447510) (lf 1712209) (lf 69826438324327)) (node (node (lf 14832378013) (lf 126456320278586) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 16711884953) (lf 8523817079)) (node (lf 56628540137507) (lf 106115691421857) (lf 15504007363) (lf 141304358904001))) (node (node (node (lf 918828892453732484) (lf 11275395112) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040468655) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 7895918115861830975622) (lf 10201333784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279136309) (lf 14430134467) (lf 131407411994799)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 12685107357) (lf 53332555817037) (lf 544999333566283832)) (node (lf 8486285992611741450374) (lf 4765294659) (lf 125909316706469) (lf 3244301))) (node (node (node (lf 270353) (lf 15301927012) (lf 270353) (lf 270353)) (lf 132503030849705) (lf 6241755205) (lf 59930565189709)) (node (node (lf 6789122479188201341064) (lf 128654135607336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 120960373522580) (lf 141303419363565)) (node (node (lf 864779649745617040) (lf 16107044960) (lf 864779649745617040) (lf 864779649745617040)) (lf 69823216705591) (lf 52232909938719) (lf 17248919773)) (node (lf 128105521225897) (lf 125907840311491) (lf 128108608643271) (lf 3309887)))) (node (node (node (node (lf 1122437) (lf 11274616837) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 8486466157489704943750) (lf 132506789404901)) (node (node (lf 29138736029715) (lf 12483436602) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 7449731143) (lf 15906676941)) (node (node (lf 981871590655615122) (lf 12214599734) (lf 981871590655615122) (lf 981871590655615122)) (lf 4501284809600976371738) (lf 53332287348761) (lf 1007715)) (node (lf 125905692565667) (lf 140200551833759) (lf 1859683) (lf 141304358756543))) (node (node (node (lf 368657) (lf 15436128358) (lf 368657) (lf 368657)) (lf 15906349229) (lf 1044953874766020744) (lf 16712081641)) (node (node (lf 84022336846697872777953286) (lf 16107315312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642841239) (lf 14027448525) (lf 69826438291535)) (node (node (lf 8117414157133615939732) (lf 139650460008506) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 121510733439179) (lf 8523800679)) (node (lf 88859811120685952352403462) (lf 106115691323553) (lf 8634112179769926238370) (lf 141303956250817))) (node (node (node (lf 9961593105864873607174) (lf 12214919222) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 129207314768067) (lf 131407411962059)) (node (node (lf 3246879176145877778452) (lf 131951596797976) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 31339772715033) (lf 14832836819) (lf 140203773452463)) (node (node (lf 35736342749209) (lf 136353804124246) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 14832853149) (lf 140754200363224)) (node (lf 1384489) (lf 13624713411) (lf 130307497435301) (lf 3211535))) (node (node (node (lf 1319057) (lf 15704580202) (lf 1319057) (lf 1319057)) (lf 132504104607913) (lf 13758980293) (lf 13429720636300764741676)) (node (node (lf 7969822190145161576584) (lf 12214255668) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 4353854988144777773126) (lf 141303419347153)) (node (node (lf 11476967587) (lf 128658162139236) (lf 11476967587) (lf 11476967587)) (lf 96114251522628260181950494) (lf 122610245099727) (lf 17181802716)) (node (lf 8560118005452542083208) (lf 1876165) (lf 1071984270166999238) (lf 3342661))))) (node (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (lf 58827831894059) (lf 12027736546106338197510) (lf 1908841)) (node (node (lf 3025491222364862709779) (lf 17046683655) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8855301943827363070096) (lf 15906513101) (lf 132507057873069)) (node (node (lf 50031738707987) (lf 786484) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184537) (lf 122610110881991) (lf 9445818464107209818288)) (node (node (lf 15235080355) (lf 131956831289446) (lf 15235080355) (lf 15235080355)) (lf 106115691372719) (lf 140202699579599) (lf 2089087))) (node (node (node (lf 188423) (lf 12482723845) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 14027382921) (lf 16175145191)) (node (node (lf 10268876947) (lf 14630469649) (lf 10268876947) (lf 10268876947)) (lf 4279896855820162596884) (lf 13893198023) (lf 69826572574827)) (node (node (lf 6241361941) (lf 136351656640566) (lf 6241361941) (lf 6241361941)) (lf 103916399648923) (lf 14564384921) (lf 1859795)) (node (lf 1026915284316102788) (lf 9371810785588483047582) (lf 7181492323) (lf 1153061708313116862))) (node (node (node (lf 1679505) (lf 16643981317) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 58829979607107) (lf 1925227)) (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (lf 828762948696850582) (lf 6107619411) (lf 140203907735783)) (node (node (lf 10805829783) (lf 126456722931776) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 120410684874907) (lf 7986667575)) (node (lf 127005338443943) (lf 7121298999747529801888) (lf 3984965149814424109092) (lf 3219847))) (node (node (node (lf 1433735) (lf 14362001415) (lf 1433735) (lf 1433735)) (lf 62126769446959) (lf 1053962173398212802) (lf 1071986469458690218)) (node (node (lf 101715094462613) (lf 102265856147496) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 14832836805) (lf 1974385)) (node (node (lf 53330676293657) (lf 128657491050586) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211759) (lf 1826911) (lf 1153058409375531192)) (node (lf 3837174995301750308872) (lf 15235375299) (lf 1062977070777794724) (lf 3195157)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 14430101703) (lf 66528037642343)) (node (node (lf 10403111059) (lf 11274616849) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 8707854109071898132676) (lf 15906726093)) (node (node (lf 120407060603027) (lf 16107044916) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120780440) (lf 999917878962176198) (lf 1007733)) (node (node (lf 1351717) (lf 136355146301546) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 1144036915530088606) (lf 572024230805094462))) (node (node (node (lf 1237127) (lf 14630469637) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 14027366537) (lf 15638257833)) (node (node (lf 1237015) (lf 15301640209) (lf 1237015) (lf 1237015)) (lf 34638441930791) (lf 16040714439) (lf 62129856897071)) (node (node (lf 14832345243) (lf 119859250413626) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 2040025) (lf 8121131109)) (node (lf 56628003282983) (lf 292768064398032928) (lf 15369789635) (lf 17249067201))) (node (node (node (lf 1417373) (lf 10200743943) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 129206509478091) (lf 4501501009324950700074)) (node (node (lf 118209782145171) (lf 105563317338136) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 1728707) (lf 140203907735727)) (node (node (lf 12819095707) (lf 139650862661696) (lf 12819095707) (lf 12819095707)) (lf 106115557187741) (lf 990912328639266970) (lf 545000433883217976)) (node (lf 127005875298467) (lf 9445602264933327044768) (lf 128108474425541) (lf 3350935))) (node (node (node (lf 1695919) (lf 786439) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 5436448837) (lf 1941613)) (node (node (lf 88520954912905) (lf 11275075624) (lf 88520954912905) (lf 88520954912905)) (lf 35737953443865) (lf 120960776290500) (lf 508967238280806448)) (node (node (lf 106113677893785) (lf 15301640288) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 69825498701855) (lf 8255266907)) (node (lf 101716168335497) (lf 1614019) (lf 4353900032388126785574) (lf 3227943)))) (node (node (node (node (lf 172037) (lf 1106053) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 127007486173379) (lf 62129454227497)) (node (node (lf 14161240211) (lf 12214255633) (lf 14161240211) (lf 14161240211)) (lf 12282388643) (lf 7449747535) (lf 132507057823917)) (node (node (lf 120409073901723) (lf 105565330604086) (lf 120409073901723) (lf 120409073901723)) (lf 4501284810151336230954) (lf 999917328870719638) (lf 1007735)) (node (node (lf 55528894341157) (lf 139654620758136) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 436900847076180000) (lf 4686022498755334094910))) (node (node (node (lf 11342651529) (lf 15301640197) (lf 11342651529) (lf 11342651529)) (lf 15906250925) (lf 972891882010476680) (lf 16712016101)) (node (node (lf 47832447000599) (lf 15704342545) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091763) (lf 62128917192783) (lf 61030076833839)) (node (node (lf 12684861589) (lf 128655343566906) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 1794139) (lf 8121147495)) (node (lf 56628540203047) (lf 141300197744829) (lf 15504007331) (lf 17249018097))) (node (node (node (lf 253969) (lf 425991) (lf 253969) (lf 253969)) (lf 11745452199) (lf 120410416439491) (lf 130307900334283)) (node (node (lf 7896026205551422750854) (lf 125354526933016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558569) (lf 14430134419) (lf 140203773485263)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 12953559213) (lf 53332555816989) (lf 141303956185305)) (node (lf 8486322021408760414342) (lf 5033730115) (lf 130307766132933) (lf 3293453))) (node (node (node (lf 401425) (lf 15435874311) (lf 401425) (lf 401425)) (lf 106114751766697) (lf 7315497029) (lf 59930565189677)) (node (node (lf 7969714099905612644488) (lf 131952670539816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 120960776175764) (lf 132507192107217)) (node (node (lf 864779649611399312) (lf 16643981408) (lf 864779649611399312) (lf 864779649611399312)) (lf 69823216705583) (lf 69825364451407) (lf 17248919741)) (node (lf 6789194545579406164104) (lf 15369543875) (lf 131407277777095) (lf 3350935)))) (node (node (node (node (lf 1220741) (lf 11275378728) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 14027382981) (lf 136904835916005)) (node (node (lf 29139004465171) (lf 12885426193) (lf 29139004465171) (lf 29139004465171)) (lf 837769598262853778) (lf 14027448523) (lf 15906676909)) (node (node (lf 981886983952629915) (lf 125356540198966) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559987) (lf 66526426882073) (lf 1007699)) (node (lf 125905692598437) (lf 7084410014100092207262) (lf 6913040483) (lf 140203773386943))) (node (node (node (lf 630801) (lf 15704342533) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 1044953874766004360) (lf 136905372803241)) (node (node (lf 87421443301523) (lf 16643981329) (lf 87421443301523) (lf 87421443301523)) (lf 100617327796375) (lf 16174948559) (lf 132507192090855)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 121510733439131) (lf 8523800663)) (node (lf 96218610196643) (lf 141300197744817) (lf 1876069) (lf 1157564758855909568))) (node (node (node (lf 1302673) (lf 12482723847) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 981897982156300482) (lf 131407411962027)) (node (node (lf 3246879176145877778440) (lf 136349643374616) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524279136297) (lf 14564352149) (lf 8855513644349823500462)) (node (node (lf 53328528793625) (lf 139652339056726) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244535) (lf 14832853197) (lf 140754200363192)) (node (lf 3837174995301750325284) (lf 15235326147) (lf 1062977070778040516) (lf 3244303))) (node (node (node (lf 1450129) (lf 16107044871) (lf 1450129) (lf 1450129)) (lf 7084346957107568115856) (lf 14832738507) (lf 13429734148748914294828)) (node (node (lf 7969822190145161560200) (lf 12482723892) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 4353854988144777773078) (lf 132507057660081)) (node (node (lf 12013838499) (lf 131956697071716) (lf 12013838499) (lf 12013838499)) (lf 106115691405495) (lf 140202699612375) (lf 17181802684)) (node (lf 8560118009301034123400) (lf 15369609413) (lf 1071984270166999206) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2176713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7419889fd13f61f744f78215115a20d409789e98ac601523eec7dd13de27f44f4855112c21dac4bc8a0914221dd43d04a118fba27f44f4855112c21dac4bc870f0cca1dfc2d987af0f5a1eac3d48971128625d44bb8395123a0b6c4dd47dd90e222b44f789fd13d215444b0876b12f21c3c32a87dd0d821b441cc897512e20cd414a877f123a241c3d787ab128625dc16789ba941328243c186550f51282619589fb8f06196632c872c93d327f44f7821d042a27ec4b0876b12f2284450a8a0913d21e743c049e993de085410e89fb12c227f43b5897914222854332868312ea1a244b78717066a1e8c14a89e8942b19543cc877e94231ca432c877f0f3a0cd2504c6650eea1e8c195872c93f722b443888350a9e27ec2b0805493ff16142c1807093fb27f44bc89ef06420c9410e8215115a20d41aa8351140601544a18907141228444ba8a1312e227fc3d5872d0cbe1e8a509c5b30e5928463d68a0f8d821e8a4ffc9ff12ed282639386650d8225d45048a0d8ac61df2505c5e50bbe18e40d04a09906a21c44e089530f5626ba4fec9ef0652087410a88ad10e220d43b5896106aa01544fdc55f0a9e27ce26d84d9002927be456883513de27cc3938729067227ec4fe89790ed625841aa83530a9e28162af805493fb27ec4f789f30e520ce419d88ad10e220d41cc87dd140619a24fdc9ef13e61ca419c833b115a21c441a89f912f20e641cb8071089e27ea4f9c9ef115a21c441a89f312f227f43ee866d14120ce419b829b053a281400a4a0990e222b44f9897913fa1f743338835140527f64f9897913de22b4438883507320cdc19d829b053a00544fe866b14070d544ed49fd915a20d422989fb86aa0d4c02a49f393de22b443888350ed625844f9845d13f20ce414d829d002927e61aa89fa93e719ac4ed83550ac20ce4395854e93df22b4438883513fa04b44f98117023227bc50087dd12f227ec4ed89f89403199c336823d090201524f9c9fd025a22b441a89db13e527f64568871106a27f408c808f053a025c086811312c20ccc3b58979072e0e144ed8071128627e425384a90a2e1dfc4a989e18f5a1eac4f049fd915a21c441a89ef13fa0444505801505360ccc50189db0ccd27f65008977106a21c44f7871712c21dac4bc89fd002a0a6c1998a03072a0e14333891d12861a0c34482db141127f64fe811d025e28044bb883510e227bc5068333140628143364a0d8e2e0a543c1891d120e1a0c34482d5141325d44d8896e940f14ac28949fd92c21dac4bc8a0112ee20d443889ef0e2e1c3c45681090732276c1998667052a1b04368891d120e25d44b882d513f9280641a887114120a6c196801514162584503876b02a228044bc4a0b915a20d408889db13e1282641a887113de22b4199814f1406199c3368481140a0054503811108b60154038823b04ba0632503c961023a1dac09789790f561e02502c8ad10e2117422c896100e21dac1cb89789407053c4568871106a098403886d7095625e44fc876b12c204444ed49f392c21dac4bc89f9115a21c441a8323025a0d441a9894300aa241c229847f089e27cc0898151002a16ec33386c10da225d44b889ff12ee28063d587a493ff1c5c38782e713fb183c3a649f392c21dac4bc8717115a21c403886d90cce16b43be896f0f5a1eac4ba89f312ed27ee45688350ed625841a9845500a927e64568871106a19ac33485b90b76005408c811312c21dac4bc87dd8db21b5c03847d38fba1f1e02087c70fa527de35285ec93eb1c5c1a88943120e27ce17389b08f831f0400049f18b72117433549ef8b7216ec00a49ed800201043e088130fa127963b489790e2e044408c8117115a21c441a89e500e2160c2a484570956113400a80550536084434f869b066625bc4ba8395070a24744a189e712ee27ae3d587a093cb1da44bc8717022222b441a839713ca120402a82310d3e1a6c199896f12ea0a543c089e9923a1ebc3d5894312ee279e16d89b093cb1da44bc85490afe254c3c089e38f5e1eb43d5894313c325d44d7c9af12ed277e4d7895293bb14643a549cb899a1c5c4568871106a277422d84a908ae11344b9854b0ed21dc44bc89310232044400a8055053608441a983330f021e0c1ca87ad0f561a7c48e897512ee25bc4e589b093bb133445688350a9e15242c184b112f21db43b4893112e604444ed8783065219a24edc6910d1e01524ecc45b0b0615224ebc73105452756307874a93a71ca44d949d18e820dd43c749cf8826143a4e6c45707d1272e16a8906939301743e288150fb9271e3ee805c938b0b6c3a649c387be0f74332475585fa03f23a9c7550e1a1d4a4e0c4d509ae00524dfc1c30c0126f606485129377183c39b874c9373104c4d9c1c90c0126c639786150e9926be43888350e7226bc39389b3099e134400a89b10e9a185430d896f11de066c4dbc607136b0ff42f149af935e26ce1738906935f1ce44d986070c2a26bc4b789b10e9e26a41fe87750bbd26ce39c874d13631cc448349af8c1e18544b885ab12dd26b6485860f121d26ae1738916935314644d3c3fd09dd26964d0891713470b9c47e49a185aa0b6c480499f933e26044c486091325267e4cf897b0c1e25fa4cfc60b0c2a261a4cec9550a3625ba4cdc11b000601524ccc01f011604ac08d805f00a9) (ReplayFast.packedGroup 6 0x2cfe39785a10ce218542e147c5902a1f1259ec41308712cee0b383b08fa71f4c02e4b3985160aca593c07f00fa0b9c16a8b271141028605082a4966f0cfc1d64b358e6e1d42599c2e7051a0cfc4eb4a2d810201fc3d68a2c966318bc2fe47d18fa201023f2c2d50fc91f0e2b3856b0f852cbe38288bc965b07fc0e48898965718bc17a889096530bcc3a747c38a9222a23e0c7c30f812c9e5918898964b1c2c45e4b2387160f3a532c4d314c9281e0648a0696431eec58f8a490d32283258fc7810efe159453e4b1d8122034a58dc2f7163307240ff4a4986b2292258bc4870906177a58ac6cb162707342ff4b1185ee0b0a587ca1f08bd2c363d087a5071e272a56fc41b15bd2c1600984190bfa180436581d296032c0434e869f16092c2e41e8839161316ac2f14b0796021a6c34c8b05940a0154581c3590f012c063be877f06ae28162b08a0495ff0e3436787a695fb1b3425f870895f70e2c3d24af9882217f257bc72709e52bd6178875294b3149c52c4af385e21d32578c6270bfd2bbe3b5879095db09f41e44aeb8e620b9c5344ae98a361d3a573c1c1058d2b9639582c495c71db43c84ae18c0e1d2a56fc6c90bf92b76398874c95b7181c3a64ad98d461e3256bc5190ea52b560e782c695a71cec3a64ad18e721d32567c37514dd2b3611c8054959714643a74ac98c321d32563c36b0f1d2b1630d874c958714d43b04ac18a5a1d8a55fc36b05612af62ef877509dd2aee31b8762956f1d0455b4ab986d629ba55bc36b0f212ad62b1878295670d943c84ab18b5a1cb2557c2ed14e52ab639a874a892f1cd43a74495892a125a555c60f0ea51f9639d874e8f9f01743e787e495531ca43334aa786ba1e42070c16701c12a9639e87909547046419d4aa18d2a015254fc6130e992a7639a879095371cf454cc6ab0f192a5e2b68794952b0ff42ef4a7d8d3229f2549c6ab0bdf167c2f545cb8b3e17ba2e3c5c70e22172a548c6430ebd29ae1bf8a6a951f07242ff4a8d852a0e5419a4a8b8b0e2a2636d87a0950f104c2fe4a8584ba01c2541c6250eb92a0620085ea892f125c3c64a7f8ace1e3253ec69b00a929ee355878e94f318f43ae45f38d6a17ca53bc3f909dd29d614982b094e71cc43a74a71852a0d4419a4a6f8ada1cfc3c84a6d8d621e32535c295058929a639c874e94cf15cc3c84a658afa116c2a84a638d3e0152530c62d060a1d7a52fc6c70f452976292876294b714943b04a598996144a52bc5290eb929562b5879094a7159c2884a518b02145a527c731054d006600c80170541293613e81fe94971b1c3d04a4986ae0152523c7b90ec1291614c87ef852e00520dec05d037a1f7c40887ee94871ee4155c2fb0ebd0a861508715055529063d7877c947f1ee451ec2fb0ec128ee2098a3094730ff421f4a378c3e1d7251ac52f0eb928ce20986008fff1f7c40887fe8ae31d0c2638571080a13f2518c4cb0a46144a517c6210c0128b6363870894571cc43a84a258b3e171250fc47f1449286e26585250a2128662f185e109161a5c02a49cb895e272a4ffc6dd095e01c24fac21d0cd927962d086710c9d277e39a878e9397098403849af8b6e0052330c481046201522a1c66112e61dbc4b08a190a8626bc4e5866112e61dbc4b0876912f228642a187810f5a25d43d589770f5e277c4a149af8cc225cc3b48979135e28642a187810f5a25d43d589770f5e250c3b789610a96277e26989de8a8726bc2a18a190cc225cc3b489790ede25844568871106a0d541a9805513ca15342268a1b0f5127963308973135e150c3b4897906461ea24e5c9e50f0526be33089730ed225e4456876f12c2150c43889ff072e1e8c3d689750f561ebc4a1857f135e254a2a1ca190cc225cc3b489790ede2584456883513961e643c0835506a601543be84810a861cac193854e8a8719844b9876912f221c4456876f12c2272c4ff8a190f321e7c12d878106aa20d41a980550efa122c483835112860cf42bf825f0b0a0cec08c854313ea25dc50f891d059e1c843878a29854a026c27a4a27836217b250fc2cb05860c0406a49f58cc225cc3b4897913961dbc4b08871115a27fc50c87990f020d5441a835300aa1df434e896f0d9e27d44ba49cb943219844b9876912f21dbc4b088ad10e2272c3cd8a1b0956153419187809397286433089730ede25844e58a1e944b12043be4a238e560c9c2a54a1f8cc225cc3b489790f4a1ebc4a187ab12ee1eb44ba8a190ede258450f8a21899a152a50fc66112e6241c173876912f21dbc4b0870f115a21c408b80710dba26ec4b84a1d841a0cda50dc399072e01c250cc66112e61dbc2ad8960942f16dc39649f38b621cb24f7c6cd0f5a1e824f0c6710b85272605d80b9138306d40db87dd93920002330c9f312f227bc3ee866113c2254a330c6610cc6086c10e88ad10e220d44e08a1700e2129c22c84a90a2e0054048872c942f0e642c487a893f3134439649f38fba27bc10d821d042a22b443888350ed627e44b0845d08b611544f9801500e2015408c829d0ac228524f1c09b054d27864f787dd0cc2086c456887113c60e141cc894300e212a44f087a093c727bc3ee866113c61e8a50ac33502ae152a508c1190a951f764f7821d10e220d43ee84cf09a20052504c0b7056527f60d882b093f702dc27f47dd93de)) (q (ReplayFast.packedGroup 6 0x223427388ad0a32148c45284c70ad21ce4040807b09fa100421c86070e961d4c39782f5116218ec4484c07898e13fa602c6b50f19300e349870698030dd43c84bc196da2f0444c8bff11412cb617a8b2d11212ffe3d78afa97fb131c2b484fe97f722945fcc4cb139d2fde395845d13e20cc42a84bf585aa26ea5f9c4c713f52fc631b875c97df1ecc03f807d07160bec1e74bed899a1cb2579c6070e722bca5f3c51f14d11fbe3f7806300be156c2c641e3832a078a5f0c05f109a039c04480d297bf020403d86070c3210fc1fe88b096db0b5444a47ef8fde2db25eeca9911692f6e5bf86ab1172284c45a4bd380fa01ec0648b97860203f25b6c06300be156c2c847ef899601f403d884d10322db45cb8bd311322f6c4468527019203dc053851301fa0c044608737116a26bc20c87ef0e592f6e5e9889917b6230439b8bed11692f6e45e88ad00c601843d585250ec2225416682fb05fe22844488167175609bc5ed87a317be1b7a5edc7ab0ec20bec5ee88a097a71cec3a28bad11812e5e5b688ad17b62f84460852317ce2e5c44c8bd3111a1484170874e97a7148c040807d00f62f4a5cbc07d00f62c8c4508b29172d2c8e03f807d0f5e2c8a5f6c5230996020403d884d1032104c51d8437019e0fbc00a89af17d30a5c3964be7859a2f9c5f44beb8d4a169c2f54be996da22f45ed8be11182020403d8523087e0ff44d888b097cf0b345b68bdb17c22b6c4604be18f5614943ae8be10c8622425f0c7ab0a4a1d744568bab17c218dc4584be1916a1eac3ae86070ec20b3445e8895032a2f843d18be7114209bc5f18899072a2274146833f05452f9e3d583b30efe19bc5e14be1912a22d416687ab117a01fc03e806300c21e7c36f8be111420bec1e68899067a2f9614582a297c3077416687ab04de2f84446830111322f8e0d881de97c30ea444a82cd01b2059c1858bdf87620cf419f877f113a195414a833297bb0b341ae83ae97b72f1c46087ab0a4a1d7431b88b117b31ccc44a4bd786ba1a8c3d14bc78e6222525e0c07d00f60b3416d82f3113222340648bbb8a4e03f25b6c08100fe1eb45b6870b178e2f045dd863d11821cbc31988b097ab032452c4bbb91422eec3038af38c822bcc4484b6d979623045b68737116a2f363138a2c96db1eb45c2866f0d2622c45e588c116da1cbc456808100fa01ec5e088a1179a2ca44468bd381fa03fc28684ed086d2ca62908b2896db1cbc5a08b6c979b0b3434988b1179623043978bcd145a2f4645a8bcf8c161d325e6c2cd11821cbc56d4bcb8f5a2f262928a78978f1eb45c2857f0996020403f806100be01140218b670e161c1c3cf86c7116a1d1439b889911821494318876105f60d6c14a872d1726047419d818b04412f165c9872c97871ccc0ca8a2497831eb4040807f00fa2f045db87070f461dec1ae838b070a0f4444c889d1786189c45a4bc385260b3432089fd11212f063d6808100fe01f43cf83cf079a0b3419e877b06a21c2c44e8895051a2f04320863311622304448819513ad2f06166863f0c62224445881950e660a8a5dfc1950b912ef632f833a977718f44604bb9913a226414a8334976f020403f87090eea1c125dac08100fe1edc5d9c6250e112dfe3b48b7e97631aac39e87690f192ebe33785c28fff1ffc02e4bad916a2eae040807b082618ac294843c9753181c31b8643116222442cf8a26974f0a2c3924ba5832a0a8a5d1c26f07552e8655b8898973f06542e34b9d8b3e1c925cdc0c905f203f25ccc07d00f60b341768b97911a2e5606480fc9727003c00885bc9723059c2cb49af909a20642da89ae971f01f403d82cd05e603f44464b8d8e121c2c3638693116a182c45842a7832a0a9a4fdc74713f5079613781e49717100421b4b8980be010c5c3c09702392e16040807f0d821a0c3834b7b84de1baa592c8b916f62d042d08b77117a2c942e24b83867a0a8a5bdcb411172168431e8b7a970301fc03d82ff16312dfe353878c96fb156c2a44b778b422dda5bdc8bd16ef19c42e24b7185f62262592c7b716492d8e5b1853111192cb603f807b059a0b845964b6d917216842e28b438c0e18543058b4296c72d8c28c8b6d16ee23045b887af0f5a228445e82f316f318543a94b7196c62dc25bbc7ab16e12dd60e7860496e7073c3004b6d96c62db45b8c4e90f012dbe303843896db23145b185bf0a32011c0228b6d0d4213a43c14b6d8f6e1eec46088a10e5e1cd45944b6b88c215425b4c36514a92d9e3d6877e96cb1eb43be4b638a5e230419e809b1682225417682a096c301fc03d86070c3208044484b5f8b7a1cb25aec36514dd2d6e35a85ea96832d045acc52f11812d5e14982b2969b01fc03d82ff04012d2e397873716ad2d0628c8b4d11421cbc0c78b41169622d45abc60b0e952d2e3978b4b0ea20b3416d82f116ae22625a5c72f00fe01ec3038619169622425a0c7350e6e231445a8b590ea6181c30a8b4096b31cec44c8737116a0b341788b57912201fc03d81c903ed2d561ae8375079a0d4444e4b538d6a17b25a6c18f169a22445a8c19511292d3e17a8752969b01fc03d8b4d0e6e1cec45a889903920bdc0fb4b4d8e5e01fc03d874b0c0e2d2e10082cd0e9d2d2630c874a968f073c0c64b4586be0aca592c08100fe19bc3388b24968722d45a0ca2d1179) (q (ReplayFast.packedGroup 6 0x73c1654c9f80a2013c3504c9d899a156c3c08c9b9442152411e812d143e015264cc5ab192f104430043a382a6055c50d43a1874601ac1d04b738b6e2dca64ac8ef12ea25e4498826f06ca0eaa5c3c2950e5a0ccc19c8393170d324e1c989ca99231c5c3a749e98aca27a2647c3c3076e0b0a646c05100a60d6a5b8c73716e1322e1c480c5058932263a28c878b4e1c92642c0230bc5320e2d385ec99030a4c1af82b098ff066c2f04c7d8e8a27f2542c031150931ee36783970f4531e613a86cf0e1131de00f802309e531d631885e698e708d41ad4c71851a0a2c48a4c6f899614942784c6d890a1df2635c39d0b121e92634c88500e1319e0a9851698cb131c3924c638b3e16844c24813832a17123edc8130fb53186146872498bf0f742304c5d8a5e25aa62dc01f026e29f262cc569189d315e00f802309e93156397874a98a70a341514c51872a0b2a627c74309f93136387878c98970a2c5044c498f621d72623c63d175931163038bac9887020403d8b8a988318242e14c1d8a5e307261fc51d172130f614a872c987715b45bf4c398ada1a9c3b4873f0f1930de352864c986b059c1d64c338eda2742618c59f0c1a2efa5fcc52317f130be5a588b49733182c45885231731308e44680c911312fee3b4878e97bb198c19d4bc18d561a9c45a85b311712ee602f8043176f025408d4ae18d4a17aa540c68917ed291640c884d1489282e36887a08fdf1cdc3a544e78ab6139a32cc08f0669139e50588b1115a1964460872f150222f430a84e7114a1ce428d874a89cf1fbc2738ae117f222d2570c7ef09ce22a450588b1115a19644608a81117a2b844628bc115e71cbc4dd4ae18c2a1cbc3b587350ad62f745fc88a50a362ab2540c4e70fde2a045fd8659118222b450588b10e5e1ce428d8ae115e5292e3d68a4a95e7196446088ad115215a439c8a81176e28b43518c1911892a062738af315022eb6040807b109a018c21e843f07de1072540caf3176e1a8c32c88c1116a1cdc50588b10b3e182c27387ef09962a042874af3916a2eb432c88c10e6e282c458872f115a139c45487ef0ef21eb43dd88c5114215ac5dc8af311492ee6454876b18461e425d6c659118222d445688a9175a2ee44624c2d853e1cb25dcc65911821cdc50588b10c161cbc45687ef0e9a1d2c5e0851b11492eb639b876b0ad61e345d0c08100fe1a8c35a87070d0622e25b8c60b0e5e1d3232cc8ad141622c427387ef008a010c5d68659118a1e943b0875d0f420b345b8863f0de622443bf833d07660d6c44a83950e6606545f2889896e31e843d28761174222f41ae8bb90cde2dc25dcc8b50eba22c432188910c0e2f0c44a4ba98e8a2ea25d0c8bd06ba011402386d10d422dc63bf833d07662ee44504659915a22a42b5876b175a282c2738659117a2e8454188b50e7a1e325aac07f00fa0d745aa8b71079d2e86040807f0d461c1c5da8683116a1ad445c4659915215ac3b5865911421d8417d88990e821e445aac07f00fa2d525c4c4c717391966454856b0ed6196419e8b8917412ee616683ad0756059c137888d061222425c4c761059a0c0417f888d1122059c552c26f0761196637388a90ad61dac02280470efe1a84552835d06d60d945dc8899113a2e2414a865906652a965ed8aa511692f6e315875c975b282c45884e70fde1eac3db88c5117a2f6c45284cb0a1e10045d68a938c121cf45494bdb915a1eac46287b911421edc45e87790e7e22a42b5876b14de2ae43c683651772226444e8b89052a2f6a615c56b15dd2e663038a3896db2db45cc889898530dac1594c278d461e3a612c61f0bfd307631b8a38982b1aac45e45d18ba21cb25dcc35d06d60d945dc4a0b982a30743ba8a0b1182139c45487ef010201ec40c884d115a0ff421b8401184a229426385690a3613f2612c3fd0996102c28884f3011200542d889f302fe179260aca0b1182305427387ef0e6a1cec39c8737118a226445288b50f5216ac2658511057a1cb2611c35d00be010c1b583651132227414a8335023a2e240478510983b282c4608c1509ce22a43f78c03117a307451cc08100f628e2601c08100fe300a60ecc1d0c4222d260ec8ad0f422314355873717631dac60b4a0b982a22a43f78c1d117a282c45c876f1762187c45a86a5115a30943d08c22984b1eac611c8c518371cf460b4bb1982a282c45c8c1d117a139c454804510321d8c3ae87ab0eea2314456856b183613845d885ab0bfe178439681eb030a06825d8cbb11169306e040807b087d282e022881900c6011c34485ad0cca117c00983dd1415305660a8c2309ce020403d806100c6306c34486df07fa188421f4c2380c2018c2d685ab0dbd306e60d88b507fa308631085de9837018c60a80610bd2306c36f4c1f8e621d2a60dc04510320ff42ef85e50c7606840318047002605f422f866a982b1a8c4548c150d821afc46288b5183622b260ec693010201fc3db86310e15306e2b5873d18331dac3c64c158d261a8c454808100fe22e43b78c150c3a1b1c38588c50f6e23044568735182f15ac3c64c158d26020403f806100c61b943d686330e15304e265850e98230d943c74c0f8b421712606c6230bbd302e15989c905611f7e3ef805c96b30d743cb44e7915214c42738b5898131a4c5b34b8d810201fc3038b8c89cf) (ReplayFast.packedGroup 6 0x36563b68ca89aaf355c6ca89610ae6254a6cac56b0ada25426abc97912be15a44b64ca99952355a6c9c20f0cd136462c385890019363e25184ad087936366b483e50a25362e4748617129532d610e8cb49b131d3c3a6899d0c3223bc28d88ea82bf211c4bb8883117e264c46f85970b2a058c0af84b7897212dc3e9442d885a10c43824d87816e140a6b3cd6711c136166c288e505ea232a6c2c2e105be231a6c1c74b0e6a1cec4944d8182a204726bfc9830c3223ea6bec14b02e135ee12d825f031935e60e686049aef249c49d8d53132d35d610e86850ccd35ce03784a91ae319b4538821e9adf189c2fe4d6d994a1d2a6b5c06500d216326b4c033005e144a6b3c8cd1aa6232a6b2c4ad08392d4e2d3873d16a5358e6ab8ca91aa61cf44904d6186ca0dd448b4ca98f22354c6544d5f9aa624946aecb7f1245356e0a8811a9ab32d8c4584d5792562adc48a4d558b42170a642c0211909354e3a08c009aa312c4371858f80d6164a2c5c58f00da162a6a7c06900ca164a6a6c4cf0b721cb26a5c15501a935261fc84369a8f0fbc21b4d279a5a349a6a2c15501ad350e2da85fc9a83185c30d89809a7f02ac278813d09a2048a69ec003000a0a7a69dc96f0a42235a69cc8d3016e246a696cd2d12a6147c46a4d378026062422f866c9a6b16e42dd80149a6713cc09c84ee9a63033c1624d2f8456199a696c51b0a422342695c8590a362192694c5ff08521812693c97712ba147446f4d25920e240c28d89109a470a7c01780310591348601980310c0921e62d688790cce1794440c17d11012b4630d8ad09a3f18244794d1d923e0c0446b4d1b899a13cc27884890a72157453880549a3314bc689c62b0ec5336e1468ba585c62e9266bc35f05ae0eaa582c52f157529c633282310cd922263a2887c910b059c17783b0910308b40d0487d85260d7c16b89fc90f3270c2d683ff08be199243ac51d13f521c62da8b048be71cf42f94015908a0052432c82d10c92186415886090bb209442e4859906a216242ac84910a921464258850909b2104426481590462052408c81b1021203e41e880e901320e44044803903e200a400c82910011fde41887f690db0dfc5384071903201c23f4c8190fd100b600e802c90d3008466d4817849e344a01cc01d007101c640b8070801b0034038400b801601c2004c00900e10056440801490cb21a400a486190ca005242ec85d00292166438801490ab221400a485191120052426c87d0029205642c80149023214400a480f90f20052404c8750029200e42a80149003218400a47f790da00523f4c84d0029019e033801480cb019400a403380660052018c031002900b6016801480d301a400a402f805e0052020c7f7008100063fb800080bb202402e47cb90121f2a3f3c80910051f5640787d48f9320443e447e390221fa23f0c81510011f6640a87e680bb1f8c02e47d58fc20172020c7d900811f363ea804080031f3400047cb8f9600023e4c7c9000127d62dd89f498171d146054b05801a2c124e4c0271391270601489c0978b02545e24b0d80662c32583c7bb160d1a2e2d6868a988f14bc6234acf8eda2b3a2f9c5a70be532ce39a874c8ecb0c243b24ca18c1232ca649c033192532663108c9899170a5c6504bc38612335a5c6c2f919152c9e3068bc2962b1eb45c64aff8f6a2bfa575c5b7162927fe1668b26880f146c5754169806627fa051c07502d1005e00b80a2817b009c05e41bb805206ea0dcc02903710fb601584068037006c1f644bb80f212ea66dc22d19b5345e3dc8cdc9a2701fc6894bd38a5a2f4a5c2c7ad17092e063168b80963b00bc58e441d80661072261c081098502b600f80ac850301fc140427f80fe09fa142c07f05090a1e03f828682eb01f40ba4039805a00e20bbc07d02ed05c603e8170939700cc4e540d3805e034a06ac02f01a9076601881d883a700c40e940d7805e035a141c07f0505069e01081a682e701f40b941d78062075a0edc03103b5075601881d4834b00840d241a38042068a0d0c0210341330603e8cc098bf11f462f4d158a3e27ea689c22b0505344614a8cb09a1f059c17283ac9a1b00dc07e4d0b88b61522684c41b0c09341e341877e9a0b116c3324d038962128c3844d018a421d4a67fc45b0b661b4c3324cfd806e03fa67dc5730f1932fe1828cbe99f3196c2a74cf78a422aba67ac129079533ce1f883e88d171a2c332847d0bbd33c60a883348d0b1a14343805499df085419947db8fb60172676c231044133ae25a859a8adf15bc3c847d7808220243eb4ce98ae6339e26384fc99cb131427e4ce38ad62dfa670c6390ec51f163e2800095532aa41994cdf81360a923fdc8150ff533761a8877e8ecb190c29a876499b705f40d24cd9806e03d266bc03719ab14d407e4cd38a6a1d8a668c5190ec5333e2b58c04999b08741994ccb8816144a664c6430ec5331e1f885de8cb30a7432c4cc587d61722661c2d5136133060a2812902e132fe31c875e997b190c3b24cbb88b20fa265cc40907e210ea65bc3fb0bbd32d619d8333025a2802550c6890ccd1a5e34b8aa0978b025c5e24cb38b3e1cf435585ec996307241614caf8e6a2dfa656c61716f532ae4e8878f19530d9448b4ca7994e1d043a3895e994f246439f8928994b1ce439d89189947262c39f89569943)))) (q (q (ReplayFast.packedGroup 6 0xacc2b380af143527b64bc831506ca0cfc3c78c950d6a36ea418cb17028236bc6e088311212208c44a89050ad627b44868db915672acc48049ed91c6132c2d089ed122218643a6874b1b3a0bd428c88c90192144c51d840116b6242a4f6c56b13da295a418cdc1162e05046d78bdf199e20c456888b11072258c4be856b1b722acc4a24ad185d62b22454c82b114225243bf87810aca276a418cdaf1062258c4c0856b1b1120c6568856b106222a46de896695a336bc5688cdb1bd6336c5748de98a4a2f6a568ccdb1bd617a452b863d15a1333e5ef8dc11b5e224440f88ed11ea15ac6dc8ab311d12f7e6e08b17028236bc5ef88f1112223b4667860714ae23e430588f30a462fe451d8def02aa16d42db85911bd2200a667c56b199e23e42928c0511e62a0c6e24ccf999e23cc6e68aad0a42231c6ffc0c9147537366ce874c97bf370458b814109962f7c6e685670ad6258c4b585a10a4a295c287860708022d6c6f2cbf912c937365ef8dcd0c0e295c4c08d4119b637926e6cbdf1b5e37340ca8cdb16ee1e3435a85231bca2f6c5e489869bcb132c2918c771bc937ee45988770fa53796460894d1642264a5efc5231bca181c30c861317be25ec5fc8a3b1bde05542da85b70b2220246f4cd8f018600e26e0cb171b82050206fc16701bd370648988fb130637a44cb8dfb1b8137f64428cd711c20c044944dfb899614943ae86070ec20b340ca828d0b4217241f589e309e537a647d8d7f1bcb0bac3a64b178282379458b85671bd223bc4bb890705d6300e5fc8c029bf3132c6fbc5271beb03242884de9962e159c6f281411bd215ac476890512d60bac5fc8a9f12c937a658b85671bca05044cb88fb12260bac5fc8df4962f37940a08b17132e23ec48982eb1bd237d654f898a9bd323ec2d58de91bdd37ce29384ee9bdb063c5994de985d62b6a601ca9f12e12c5e0a08daf1bd237b42f487910f1a2b441b286a30d6a1a4c60187010e0637cc13d8df5190a2c5a6f6cde90bd236bc6f64df58b5a21045904df39056374c4a44de99b5e2acc6f44def97f228ec54384b102aa16426f4cdef1b5e1e343518de90b562a1a6f8c5e30bbe08ec0d04de9907a22d44a38b2115a12c5e4f48b171bd137be6d786211bdb18cc5684deb9b3225326f4ca490f09379e06482c49bcb37740a04de384de22126e9c6891ba627a43be4de183622d4a6efc9291112253a6eec52517e1374e34f85ad0efe08e411785e50cce19ac1fb84ab161d2b463c8878d06ca374c5bf86b5130d05060a08ad11bb718dc51a4dd984de0b8c1d54dd786ea0aca6e9cae90d5626344a588bd108a36e2574c83d116a251c6dc898495a30504568891311c624446928ae91b3e1d3a574cae9121e374630d8aac95d3208c44a8b2095a32b444cb897911f6257c1758ae895a3355c6d78ad1114a20b43c8878d06ca24fc6dc895916fe1ad44ad8dcf12ad2b466ab8daf1ba22b446e94dd58a6210d26e9c81f112216743c8836511d236e447a85a716fe23cc47b861d0d262a52568cd5715a133ce2678cf29ba30a346d78ad118ca23b2568cdaf0f220d946e882eb0e9e1d34568851b0c0e184c4ba83fd12e21a4c2d585de9ba31e344a68d9916fe1ad44c989891b9f1a4c30e8b498b562a520a0cd571b5e05044848983169237364c08d89907222c43c88d530f1a0d9448f894505f636e43af897d16fe1ad44bf862512f52d266b388f0828305045a4895d11d6359c4814b499b12238c4888d25169136266d78d891b9623b46b3896a9b970a346324dc98e520b126decdb919b625026c4c5a11b7a224440f88f911ea36e46cf8d889b7b336c6de8d67129936f62d08d671b3321244608db9131d359e1758d888283355c6d78141105a257c47588a51206336c49f8db912b2354c3c68b7f12321ad44ad82fb0ffe255a0a0cdaf028225b441888ed1152241466d89411b72259c6a9878d16fe246c35a896905f625943ffc6250ebd05060a085190ffe241c28e88c91b8e359c48947ff8a3236bc6de851d0ffe23ec3c88d6706ca37223ffcd990ffe370c4704d9999b637246b3cdaf062a36646e18d669b931d8417d8301119d36f64bc8835115a23bc66d89431b7225cc3c68b7f0d6a25d454189708283131c6d781411b79371e1808760828336bc0a0891314de2254411837506ca23f448082fb1b721d7c4f6890c96bb02bc16249ed8f1a2dfc35a890f0c4a242a083c10713d905062638daf051a050447d8b5d0e4937165bf88f696bb207c44885a111ea36e45ae88e8828336bc0a0828d098e1c942d08a6f1b81370e2998da882830a342638daf02821c921f6c84b118a26446dc894e828316842d1859f098e36bc27e84ff028236fc1f68dc1909623144c88db90fff336c4a7449d8a5e2f6a1f6c02b06ee1e3424e87ff07d936fe03c80750b3536f641a88ad11de241c66d828d128636e44b985a10e4936ee31289709b7336b42b285631b6f276c6daca490efd36ce1808ac29b6322a4006800900161fda6d7c76d0ee625b26d6c77d0f020d644ed4dab852e07526d4c3070ec1369e50f83e9091612243be4da5920a15a44814da392b21b444ab4da1867a314a6cfcd9f05e20b9c4714d9f91d20bac4804d9d9b3a0b7c17588fc9b3b238c16a88e49b370bac3a74d999b2e32a266dc33f19b5365e3b6876b125d) (q (ReplayFast.packedGroup 6 0x1aac4c48b7f131e16cc460884911f21a8c06c8d1b1a5225ac05084cb0e5a0a6414b8e7d1a41028617480a118a60364693876d0f22220c45f878d13261ac472c884706ee1f1c2aa815e9a5316cc266855b0e5a152414c829708ba348268dc5b31a36162c265872d05320a5c72e8d209a3716cc266855b0e5a0a6414b8d2108ba19b4538854f043e39c40e88d291a352ace738854e90f31db4125878d0d461e441b2835d1aa6050418a8ab311ca23a43dd88f716fe1aac47a88f30b6633dc46382f91d0637e473688eb0a361d2c30386150bfa23c4208868910f13a0e40f8e8315a2162a741c5b3103e2244266855b14a21cb414c829710063a066b9845d0b2639fe0a8854e9cfb106428b82bf0c0939b6266855b0a922884396845d012a0a5c4014e5d9ae610642c8815514612ace1758ac515652b462938ad0956705041258ab319ee0bac3b6879106ca0d746a983151cba3794736858b0996149c63b8ad105f2386c54f89469cdb1db46a9879106ca379418a84cd0ab6315c6cd85190a3613bc2788e6d07de02ac053857d1ad2356c14b854f0e5a16ec62f44718b3611c42cb4e7b83a21812559c2eb0eda092c3c8814119ee2acc73cc2eb158939de6fa88d8814712dc3e380a30aaa166273ac1cb058539c6095808b015939b649f87bb12b52ace5598e6c84971db41468141062a159c2b6824b11f22574738878f1cea38944a687bb13261aac5fc89889ceb15ac4b5856d12ba159c15488df05a239ce2938e729ce3159c2b5896b0ada25741ba82a905d20a3418a85231ce5379648b87bb1249092e73885190ad6159c14683151bca23b41258e729bcb159c175874d0c2639d46f28d569ceb0a3418a8e729cdb0d947364e73899a156c62b84ef09e228842a4809b0256022c08d83dd08fa0a94036805f067a11844ed87829cdb0dd472e8e6d0f7624fc6fc8d609ce3366c125874e9cdf37e449f4e6d9cba24946fc895a9c331e441b289430f7638644ba4e6b8c422a1a734c35d06ea0d9448e894305f22b960648ae51be9399e34487829ccb028c25b859a9cc70cfc18c4e618d121792050c28d068e028270cc61b1965294626980c9058a0b24645829903a2348c70c841914a1397e2698df49cbb233c3dd88dc9cb712b47284e5986f20ddc4e34dd78526375a72bc531134d021641180851a4939561fe85e49ca7181c30c861312122d244854e51912a0024006800b1029393e28d895e95a3132c06482c9058a0a5c14c8ad11a4539366ab87909c970ff45844e49899613ca723c59f0c1a1722722c00d00123906005880284973674176824b118d132600588548553249c72088de8497159c2b68df911d502160648a5904960b1200bc2a9002e021426484fe9c871ad44c44e418ace15b46fc895c9c7f149429988d09c7b0ff42f34e3b87fa13d2559c51b14d10fb6269852d1be909ae13586ea82830c540a083ed1226208c44a876d099a156c64d8567156636be2ad877d0f0213346d78c9a9c73243c355890a9c6f2434353890e9c6b1e043bf869f140938ce2d585e09c6306c447e4e018c4e2a1a1f6c141062a0fb44bc8835115a23bc3b684cd0ab636ec64d89770ace0bac7004e2f92ea1a9c4b94e2d86ca3892715c5ad0bc138a60c1821e94a70acc3c880af14a5389e4a78e25867e343a5f8c53517e1388e66d89829c43253c1af89289c3f0cfc1524e1d852e0a644284e1b8192385a70cc4d31c26073c28b857d1b89385e2958e158826144a709c1cf08363712708c07300ee079a125c2970532102c6914247848e092c0ef4e0f8a561442706c6ab128d382e4bf86a712f938264a486a71295314e1a2819318a5381e29a8bda8c6318c43af4c9d93b62d562dd82130ccd058619f816107590fb60a08b550eda1dc447d89910ab61e043be83ed067a1a241718e0313052d560a08b55193938160a583cc9b8b003400480308d1b16b434685e49b8316ac30e85e0993b0c5464e884b118a23ec4cb84cd0ab60bac3c0877d19360cf411e8e0313062c043448dc106b512e633c84b90dd13276266855b18ae371464e82eb05c623044a68d9916022c1c4c08993032a35045bb4c9d9b8a156c3c0877d047a0cf42668c57062a38042b38c9d1442152402380631332380c27a88b10d12317a700cdc50ab61e0419e877d099a315c18a879106ca38047018e0516021a2434988b916fe22f2702c4cd0ab6315c4588db9160e25f45bf897e9c0706546294e018ab61e043be823d099a25341ad8137159613c26d7c3591492287c245854f1b5e13d26e2c55b099a315c4488c9b0ace1e441b288e91b722c1c6e288f496ab2d540a04deb8a5e1d825aac31516aa23146dd4c9b8f02326c3be4db79b5a157c2b08db6999f276c3bf4b55851a0c542ad87811b76333c5aa4dc1825a04dc2a784f51b7b12a462f4b558ab61e043be823d062a010c452835b16aa29ba6ddc55b0f021df411e84cd18ae32746d4813700aa287c2a78daf8116356a6d4c4cd0ab6362629784f0999f0cf42928c6f0ec2026c16682a497bf1a9c6194b179286222448e4ae985321cb2568c5130a22106420a859100d607524f6c61f161120c62968da8828305046d78b17106223bc4b7890713da2b444bb49ed91de22b441a85250ec2295c4f689731b72336c4a149ed859a0a344bc89ed12860bec48e8d5306ea) (ReplayFast.packedGroup 6 0x7c00e8ed69dd70b9c5394ee9903e3b9e13e820094a71d0452945a984de16a2772c04b003a00840fe820104a20a0a771c1b10e8a17b2770c3090ec13b7e3d185890b0e0e340384edd84de335a76dc1950c2e3aa276cc52f09e53b5e07f80fb028e05ca76ac023003a01344ccc43b133210fa769c7ab1bd50aee15d86049da31cac767c52f18ed3b36254854e9d97007c00e816d018a03d2764c9fb10213b1e29488649d8b0b64761c74714113b060a487a49d7f052c0b94c0f832e303a75ec7430a010f8e1f184a108393aee20184050fb92b363bf877d0bc204ec5664eb986a60d544f4805509161df275bcdbb0ab61e043be835306aa122c02a4eb58222153a759c3db08393ac611883389d5f0cd4117833a9d5b185c6aa4eab8e662dda754c5c51d4f1c8c1514ea5872a0cca751c46b0035150e2a1877312613a86456800b0012216274fc5a5051e1c9274ecb0d0a1d3a6e2c386db0f513a660a680d29d2f16d42db884c813b027414882a49d2b00dc21d49f78b4e27da2edc5d90bb6123a6b8c7291ae13a4e1fc8e3e9d23002c006802e9d1f1afc2ff4e8d803e008c27b45778aee1e32745c08901593a2666f84f09d0f18544784e858d5639ca741c26707553a0611e835a9cff185c5bbc19516ed39f63c68b7f0d56261273ac203062d078e012802903c621ca739c07900ee1bc2531c69d14c539be7088195115d39b65bf898e9cd716b4344802100461792734c5a716b5399601580270a0127862d089e09cbb16ac7354a5185d60b8c4a643ed867e2e8a143c6b30f1d050614b8e74810b37f4489876d120e050418a80850f7224041b28e230ace15ac2b689050f1e1edc48788e31206134c3dc890104de244c35186a70d56243448585b314a21cb422d845d0b5223241f6852d0742144404880c7102a39440c4818504c6199c11b82869c472b8c48045a985de059c1d741ab8b5206ac2f640859bfa24444718e231212186418a8e5b0e9a1d2c1668d9d05ea02144644e5b9b3e1d32711cdfd1222238c0a083151c460b346cf8d9d05ea1eec464890f010a37f4471861b0e95021669280851bf203241c483871cb62962711cdfd1226238c0a089111c461dd4729874c9c47241c3b683fd1c7e240c2b68a6f0f1a0d9448087bb121e2dfc355890d1216380e3448b498c422d2257bc52f0c6e0ff457b85e29bfb005c0a08e0312f223ec3dc894f1c461ee44a7833f11f61edc4ca826f110a37f455d88e09c07005c47d899705d6050472e87bb129e0cfc70189830d261d3430386131692262a093c165024e165a72ec01711f6265c1758ac5132939661fe8e3f8996148c27749e3831e278a70cc52709e13766266855b09e13256266855b134d005e0a0801702be325255dc5351575325647783150f721edc4a1833f05c632526bbc47d0a9d359e26584cd1aad34a61fe84f29a3737e445144b780f212da64ec61f0ec5057e00b876d051a05040af87b911d20d9464e85670ad615b447688eb09a63894463852d07da23941678a529a2703ec07e813102e532763dc88e915c70d945714c578602314e29a8d12972f03242968b9694a319943ba8548939f14a44e747d98b3a1c920afc15f0282005c3db87b914a21f64601c36515a30cfc6ec47d98282005c3dc87b714a21f643b683151282233c2b5878d19521aac1808d19128d29463b6896916d2252a3ecc1410fb2005a4ccc4a109851f663dc89990fb235824ccc76d0f2215ac71689408fb31edc3dc876d06ca2504415894b0ad62dfc3c689490d461aac4a38d190b661d642ff82b9039e1cb46a684d10061057e0af876d0f1e005c3b683150d461f64266855b18ae1e4453785671c7e152451084f109de11f41ee8e710156029c4cc811b008a01b40328c9d18bd1f662ad8141002e1ee43b680d91c4a1e44537856710f224fa0afc01702be05023c5c52f134d057e1b2835d0eda0c54528815f0ace15b43c587b90eda233c7378caa82bf1f64266853318ee1e3435187b90f6e32a4450894b06022dfc355894902be251a528c3650eda0c5406c87d90ace15b43dc893f0ab621e66378e7114411fae25384608fb3156c3c686a3099a315c3dc8ca90f6e252c5bf86ab1292251c2d98d290e5a0a6414b88611ae611742a781511ce231bc2c947d59cfe1522340c6810bbd0de62f288810cd50dde26d8ae8868f10045ea43458c3a16ac34985e08147263c2d08980814312b42c84017851a005c477897705d602842b380a311aa0d146ab8df90a4e247473484cb0a2202bc159434591aa159c47782eb051a0c5473988ef1b36156c26689a91acd028e2b3897705d6028c6018d5684970a5c0c9c5bb0e59028e06c8977099a156c2a58e7109e2146455740a192ee23bc175876d1c32050200bc76d02820c5412587910f1a0d741bc837706ca1a8c43c88f9108e21244608883117e35dc4a687bb13262dfc35886ab131e39644c485b30142237c17c815f12d62b444ae8347002e1464051822913d2064c39584d1099e0b0c0e7885483271cb42778299052e0fbc42a40a38faa1fac05140178eda1e443c686b11cb21f641468a51068a064c00b4347851a04941a3810313b6199c101831a94a30de41bb87d50fd60d94732415f8b6613342ad8a511a521cb414c82971d023482050c3150eda35dc3c681410f220d944a687bb1326))) (q (ReplayFast.packedGroup 6 0x57c00a8b0b1965057e0af8351003a0014010827d1dce0ee40fb86290702076a1dcc7bb15d9057e412804d10520ee4224881b000e00140018855000a000c003881505aa1cc4425837505261d0400f801d106a057c18182b3015e2b2c07d4449800e00140018855089220d2536c623161111264258741000e00140018cf710290ee60018005000e01344258825102a112416983b91033219427dc52509bb132c63b44498f72206c29a83b4877320a41ba82931d850ed600f801d00060c1c41880ff01f605b406b43b387ae1122026c04d0f5e1e8c27d8003009a2dbc6a28825076629b44248005000e2054169881b15ee1ebc77f881f14c20b3400e8021071a076c1de81f68767209402684fb16de20b40018d450f5e159c00380051032215459e84c50f4634ac764801f003a0ecc3c084dd01f60ee407b43b3803e00741da83b301e920660028003000e20541458b6f105a1ebc3d1835d1d8620625b7c7af1dbd2cf641284fb009a00140018007102a1cc439d828b0f5e2f3c39687a30b3a0e141c6838f105201c42c38583105a1fdc3b98c6489f7013427d48199b86206a27dc7af0f4101364118825000e001400184fb10322dbc42a873b071e01b402682d50e62322443285890f4a1ed400a84c30e9a008c00e86070c1e2cf441e4c89800e0014001882509f620645b7885500d600740108c890c0e2c2c42286c7101e076c309881f04fa07ea585c6070046008430a860f161532fe584883c99130014003800316de215427c8d2b0e620b5439d875096df0e3c003800500061ecc3d285670b1205540a58835105a2bdc43a8810966b185c7554af7803e007418380f4903313ec40c838f1dd520660038005000616142c48e9c89f7209427d806f0d9e096c1c686d90dba2dbc40c8007000600144078015104a2bdc42a8a6d0c1e13143898b3518ed2bde00f802115ed206642087af197e1c9c3d28f071df6001c0018005101e2f3c40c8c8910923c0c63b8dbb0a4a1632644c007000a000c6448814997f001c0018005101e1ebc4208f071df61a8c3a285a70046001c00280030042178c40a86071912212465f8efc99131d143988c8696df209427d86d91082001c00180050dba203c367804d009620e42de86a116de3c146448ed110a93c1627d86dd000e1b6403780050b7a3c12783cbcf000e001400187711e062002782cf05099a132c2c64f05979e1cb25b7cbcf098a1cb24cdc74505be2b1227dc82500e212c425784a50db61b5c4cd8007000a000c5b788410f5e3bec27d881496df008c00e8b6e89f7001c0018005101e169c3d287450d46001c002800306ba3c1440f8cbf10aa29b439882b30bd61d4405784fb0a3214544324f058e8a06c477f82b09e070e14780c35106653bfe16888229dfb289c4014e9d8fee131c416499b80e21b5c42080050db6001c001880f095612bc2588825009220e44cd88490f6632243d28e9d070a046a644c7b30f4a0e1441482930ee232243998822933701c4258899b1dd53b463d78825000e00140018efb1da21dc466e88009df70a2c4114eeb8f5e1e924cdc0710dae013402586db000e001441c88410006203c25584af0962209440c8049070a1e6c414899b05261dc47688e9d898a20640038005000615443fb84c710ca3a7428b852701a53b463978c889a7b0b340fb4b358a322cd2642c7730e492f3e7758bce98f70954140416186c605825e7c007000a000c7688855190a217440a8731179e1d4c63d874a990b001c00280031da2215439d8d3d19093be63d78b0c9deb0c0c6be4ef3864a087a69ec007000a000c768885514db0b54411457b8af629b263dc0050006001c40a8ed110aa0bac40f82ed10363bd443082cd0e6a1cdc39c884b107a219469e81c901920b2260fc1c5070e0b225e7c007000a000c5e780151da2215439486070c2a31ea5e7c007000a000c76888551de62f3c60f87bb10563bac77a874e9def21741b2829510013bd6003800500063b4442a82e710453bae3958023003e3baa760c21b0ccd307e5e78007000a000c76888550e6a1eb44254bcf800e00140018ed110aa307c5e78ec10e6a1cec425885d056e1e8a760cc1f059a32163958023003e32125e7cc1f059a001c00280031da221543958023003e2f3c4258735190b3bac7604c118eda30425e7cc1f059a3bcc003800500063b4442a872900460084363880f0e6e32142f28bcf107132160038003000a1b1c4078ed110aa1cdc77987290de61bdc64288390c161d44011801d0a3210fa779c007000a000c76888550e52008c010872f10721a4c2f24eeb8a3213ca774c6bf1c013b06003800500063b4442a87290e9e1d4c397860718f7321441c4c1f800a001c001881518f6212c76088611dd23b4442a87350e5631dc28c8c1e9d83001c00280031da2215439a872b18ee14647754c7b9de63b0463d8ef31a7a20ac0018007000a3b4442a88150d9a1e842c38835080e20b2779c01f0e56000c003800518ee14647688855102a1cc400e87a30f4a1b1c36786cd106a203c03887370296055407a881105da2ca44308ee9145534f61c2838b1a793b9e00e80211dcd3ba6003800500063b4442a8729003a00843038c85107218647744ef18e622b22777c15702a20cda63dc07118f60e6c69e4ec187320e7469e4ebf9d7e3b040b94eed8092) (q (ReplayFast.packedGroup 6 0x1d4c16688290e961cc440a482980061cac3948031005e00cc39d87350e6e1ce442e8851101e219416486050f3e145a026c0030099208e27684e9086d207e116821e81bb000c06e481b8c02203a26ec2d515a5091e2d986d10c0906be166875281bb1a8c3558d21101d013628c8d2b0e5635a2024c1af048e17b200ec2f706fe3442003c2f70591001605b80dc8007007428c8007000a000c26e8d2b105a01240268848809314640038005000634ac0248848809b146402688350a3a206c1808eec8eb716cc36a8ec0803b007441142698da21e8a011c7ad0f4500861348884803b000c0038005004220e4399801d107a207c011875b0a5e18ac76a475b8a5e057a27dc14d01a9125e0a6811c80e315cc5bf402390aa29a462c401f8c321d4a00ec8350006001c0028829099a1fdc00f804d00e20c0440884c509f620b43a184971056059c2b4801f0046007427e859b080212d421b875b087120a676780708c4b1ccc66d44fb89f601c60108839000e00140018070892f008441c801f009a001c002800305f601c65a5885480970344165401f803e207c0108839000e001400188150e6601c4425804b18ea125c42a404b803e01c44258021107200140018007102a1ccc0268829109218ac32187b9101e1d8439e85290a6a02146a28801009629aa038c04d179e0e2c5ff807102aa0b12038c04d179e0e2c5ff87af05861e8c12f8070828f131c63b404b809a012c002800301aa0b04035814703aa0f3c31282809a8b01345e7800305860b1c1c480d498ef15cc27f4829903e181c3a9401f906a001c0028003105620a463b884b003e204427d882d02ce15b42cb85530a5e3a3263bced31051299e3b58a669053001c001800510aa001c00180051052316643284cb0a4631da536c7ad0f4920a60108839000a000c00388150e6629a440fc007000a000c62c8855102a207c173882a903f001c002800318b221540108839103e2d2c407481f859a001c002800318b2215440a82eb103e29b4176881b004220e4397804d179e32c41c5882898b30b3400380050006205400f881105ca218429780489083131c62c4049947e013200fc04d0092007c00e8db30a6603fc07d81470f7205ca414c84b009a0dfc414876d106a00140018007102a21046fe4071896201c263ac7b90ebd29962b387a4908301347658bcf0092001c002800306ba0e2c1bf83871096046c038879114de1e3c2b588650fee032453282c71082072435a880e94db01345e787370e6a20f4425838b196127b62a484b10cc9211612982828dff0be4124c0c914d5008601180210492212437f88450d2631d237fc00700060014124884913da203c73588410046008437386a51a8a179c33786ff0ebe1ee44158ee514d91bfe01080231a8a179c3378e6b1082001c0018005049221244f6880f0d4a013417f82fb10061bfc4154d45849218dc4244b6f84de1bc2585c73d01092bde12e81d493db008c01089ec94db200c37fc26f0c221baa124c007000a000c12488030dfe2dbc011801f000e001400187530a32392469548258f6a209237fc2eb104509260038005000629b44078737102a1cc412488610dfe2bdc00a8b0b0e952bde02682f70c6a3b9a412c38b0f451bfe28c84dd000e00140018d2a849300140018007102a1cc4536880f0e6e0134173874f0a32092417e88110a3e2092124c0050006001c40a873114da203c39b82e70e9e1464011801d0042092457b863504021bfc21f4249800a000c00388150e6229b440782e713760052121c24904860eaa536c023004229b265fc5ad1cc1013602688229507159c55b482589ba21920afc7b7150501360af8825009a20ac6a2884b06d632fa0afc5191dbe20b4026882b104a1d1c1678007000a000c768815f1d3932fe4128edf105a1d1c0af881b0516013441582cf0092007c00e82b3015e03dc0ad81730292051465f4d45904a3b7c416874702be206c026882b059e001c00280031a8a14642998ed09a8b000c00380051dbe20b441a8d4510aa1cc428d8f029a8b3b7c0af881b009a012400f801d00061eac75f80f701ae35140a987a49e07013441588251dbe20b43a382cf0e9d3b7e0af8edf103532fe026882b104a0b3c5e78007000a000c1d68b37067a32fa77fc76b0ad62ada77ec5271c913bee31485fe968b0a2c1678b449dd7086c19d4edf8a4e1372768ca7310a93b2613083a69d8f086c1cb833a9d571d1c14582cf06d202ec1594b37859e0d7c59b4d158d4e2fea65fc33510012bb62e0874c9033159c3d0415f906a001c002800302be2154412873b19ed0ed62b48d1482bf000c0038005103220d44128007000a000c3a3851d016e2bb45fe87f6809b000c002800702be21243dc804d10962094011801f106a3aac1da881109e6132c416851d197d3aae41a80050006001c7638519197e3a7629a881a997f15b43a08007000a000c05b8aed180e1fda3b3c7bd0c7a1d9a0afc15f10452cf60e9860482bf2094026884b02be2cf2644c6b90fb52dbe011802119112cf600380050006200c5b788390046008459e8c898c0e184c65f4b6f8c322cf616a87310e821d3257bc023004218d42f3415f904a01344258741000e0014001815f102233dc41a4aed8046007c565c55b0893133427a415f904a0b54398804d1096001c00280030606) (ReplayFast.packedGroup 6 0x1ca417b82c48f8714bc040807f00f6018402f804500c63c4445e8f1f11621f0c2d985b70c5622e421e8e51034a17e439981fb1cfe22423e1c4e71e2222f478c88b50f5623143e1873d17813c7e39384e70f153c463db8f188dcb1b943824bc197822dfc3c688b90eda3c7c44e47c38e4e018402f8063008e159c78888a5115a143c288856b0f860f946d884610a9616ec04787e89e3f16cc45a873d0b7616e43f487290e4e018402f80630f1a1e543b5835d1b6204645ee854e9e3b0dac3ca47c38e4e1f0a78dc1190a9d3c663ae86371162018c030805f0eba29e4273877d0cde011402386a10b66394445a8643164e2242622c09301ad2c6e6228b1a9e2f01fc03d81c905fa07fa789c2951a9a1cb426887e8988703fc07e808901ad2c6e62188b50e723c4c458872f1e2e181c58d4f1798863c4c458872f116a1ce427c808100f610f421f83db0e9e3c5603f807d00f6018402f8063059a2cb444680fd01fe022406b87e9039e39440ff82eb11213c4e62188b50c4228e2621cc43188b146c4564c439e2213e4622873916961d2c4588713189e0ff46214f118ada22b2622c5e918893c3e3978b1b89f201fc03e807b00c2017c031874d0e960b3428f888d01fe03f40538e5101ae0b9c17588a1112218bc58d4f0d887a3acc21f4f0b84fa1c0a784c35910793c1e17f875e9e0b19c43264f03922a24f46f0893695ef0b1c57b82c49def1cf45fd4ef3843a19aa6c1c6151b050a1e14d829d10b9091612282869ddb00e421c4ee78e520ccc6c0c33b025a3602772c4cb0a4a13ba76fc06f04ae097433687a9090215fc22f4ed5891a04ec02a4ed3882628ec70086031a86030c2db80309da30d4c3bf4ecf8f021df41aa8a7c9d9b18a4765c1c70bfd3b0620686009d7f162475cc38f0f493ade3d786dd071a1e8a753c7b314c13a7644c800b0012003442e4e9197f228ec0aa80d29d1b1eec13e870a9cd717fc2fe840d039e00ca730c4cd1d9a2882724c0931a9538d6446800b001a00244084e1385160b3c15843e3887e0f8c21d4dfd826e02b26e9c7111d4d3716352890c9b73256c4968ad1127d36de471890b11fa240444488fe9b6b0114021838b072a0d6a6d7c26d0fa5000e0018eb69b5b000c75c4d8d80063a42531c00314c5333e0018cce9aeb000c6dc4acd80062b3264dc003193535ae0018e349ad3000c6db4d4f8006384a6a2c0031b89348e0018dae9a43000c6d64cfb8006374a65ac0031ae931de0018cb480cf000c0334c598006353a032c00300c900be001802e987f000c6914069800601a2018c00300612c860018d688067000c0194b1f80063482583c0031b1927a600189e88d2f000c34b468580061a12580c003163d29f60018a7c9493000c5904a2f80062c0250cc003149128160018b069407000c502466180061982500c00314310156001805493b7000c500483d8006276a414c00314050ade09d812f066d03763948a2e809b000c4148809006200cc394804d0c02203c06e852f10aa14645a5404d81ba14bc42a860700990376001882910120adc06e872b006600b43f484f109de0fac2458c5914fa276c00a883d109a1e0461f843d18ee2cfc42a4c7780060194017802d0f721d640b980fd0159316600180dd0e560adc277848b10520fac27888090cde00cc0168137102a1e0461f843d0c0e1ccc2e18b9f0b3e200c317880e987f000c06e80690dfa130a414c2b70e5620a43c5885490530adc06e8693002a206c39589a70a3220a261ac76b19f520f611e872b0d42327c1fc883989de13d441ac53101590ade00180dd0fd21dd43bd8b1f002a20d4001885901ba1dd43f4877b163e00542ad802f006628c46b587f710ca15a42b28ccf109a1dbc03380690a5e2f6c40786df0e8627ac73e885081bb0adc00a80dd106b215440d804d809a20a2318c53101ed037631880dd10c918c6001872b1071037600180dd0aca01943f485630c6205cc430885900d20adc261855b0fee154c0178033005a15a4411852f01ee30fc408482b8a3a165a318c0030f7236d206ec2b7002a1ca43be87831056218441a87f7107a1eac428885901ba18c45e7c76b0ad61e4a41ec7830efa20ac43082b7002a215441e8519103620a2511c47d08bd212e1178ef2909308d4141481b80061ca401880330c0e183c40d483d8e5621242784835800601943c188350efa20ac15b80150e5220f43d5879910aa3484026880f0c1e20a2424c33d0512026c40a873105ce0a9241ec0030e56019403487bf0b2620e62928d689057000c1db83c306a2348a15bc00300ca00bc01980690fd22c844308859056e1df43c18b650f6e0cf442888550c6220ac41a859314b220441798c34906b1cac2a58a23105b04b408d482b80061fa4590886110a218c439a885918561fda318c36b1ded0ade00188590fd22c84430872b00ca00bc01980690ab60adc58f8b670f6e164442a851710ca101c40a42b7800601a42ad87f70fd227a442c8b2110c21cac032802f00660d4c4008773056e21442c883650a2e29bc43242b7800601a42b1855b08be1ca43f489e9045e19ac4268353053e200440a87790aa6216459088610e5600bc01982b70a2e35a452c85670a322e4440842b780061fdc3b98859051221946b584c714da292c15b880f0b4e1d0c39284070e66215431888089053))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc619288c515e223045b6c52f16c318ac5a6c7ab0eb92bc62e78325118a27e445e88ad15d314845bc49f98d8e2bc244ac0af016e28ec452432580c6018402f8e51112a230439a88ad0e5e33dc44683250e961d344dcc5190a362db44524325912a230419288a10b7e0114303861911220c0c7918b60935f0044056489589ce0c94450852f112a22d44d788bd0d561ee451e88991372295c6378ee50ec22f842118a30937322d42978ba9175926be3de8bc9188d22562978325114222b4040807b1756346431588a505f60c1c21e856d0e7e226444684010a3a361a192c9af064a22544528bd309ce010c63780ad0996173c57448958e7e13e44d789b90d460c943c38b4d170222542e7862b13f239aa5a6c8b5188e30524d7c8c10e5e1cd44d788b50c161f0a4d7c8c10e6a1cbc4dc86a3064a26bc3e14a97915a14846ff888c935f173c3038619135d26e619288ad152e181c4dc88a5169a230439786190c16146c44888b51e2e3c3a5a6c325152e26e4452873f115a15b43c38b4d170222545e8878c969b0c9454b86070b7e01145a649b98c0e16fc02289b911823c9c5a6c8b50c1a224417f8b4d1e473c8c0d24f2793723c965d588c09373181c2e786190c1622444dc88b4952f2a5c39a873d0e7e230445a8bab11492a5e54b8ba0976b167c2f64a97952e0d9444e832506ba16fc14a85cf0e5a22b4030805f00c63c944528bb509a63c9a792c2950f0e22b42e7806100be0114031856d0f1a1dac3b48db111723c9410e833b0a8e19ac4fa86830dc62e040e78f29834e0632793cc171b612f462e7806100be018c3b5872d099a36c254bc8ad152e2f441924bb58b9e018402f80630eda2ed25e8c5cf00c2017c031878f18222ed63b5889d1b62134c61e4ba191821cbc3e1c8ad0e9a1d2c28c851b0f85279e1788ac8912b018402f8063052a2274728873301090c9644c8741112a224416b8325144e22d44f38ba096b719ec3e84a278e82167c3068a2693cf0c9444c836b0e8222b45d58a96864b139c44c806100be22b42e780631dfe36c4192871d0b422ae455b88b9114a159c26985490a9611745ad872c864b279c45a805f00c2018c45688991dfe36c43518bd1176a22f435388b909ce226444a88910e8201843c3805f0b9e018c7288733010a065444e8f290cce1e0c10e83251e4d3ca64488bb5117a185c78fc66f0b892f4644c8741112a224416b8ba191822b263978ac893cf22643a086a3112a224416b86ab117a2e843db89e694131a9c65649e79e3e230244ac89913ce22f45e888c10c7e282444a4f278e5a3c9626d84d90fd128263a0836b14113c8e03f807b040205ec0ff4f21840207fc0bd81a497a32f4435189e7117a22643a082db1e3f1cbc45685cf0e9a1d3c305851b116a38044524bd193ce22f478f88c111320b6c397874106d6018402f88ad0b9e018c4ef879517f630443b585670ada22e444e8db109ce1a0c45284d30a92152c22e81190fd2087433386bf17a13c7e4f388bd11321d041b584e717f622e43db8b2d8d061df2504c4e700fe01ec39982cf0516384c50481a9114a07ec4f18c6e941301fc03d82cf0516384c50481a9111a0c240ff4a97952e22924f3c8990e822cb44f388c09e2b18b40ed81f6965b139c44c836b0b9e018402f804300c614bc3218e510ec60b3c1458309111a2cb445284cb18de02b4046872c965b1d045044b2b96562cb2787ca69111936be0318047099a1344267845f13ea1fa2534c2f314d136ae1338dae9a7b0b146d582c89767020403f86c71765308e30f875e978f13643964bb985ee32c2508c4db14212e3e534874b165a183c45a4b5b812a2ee414d87e896a311742a44b2f8c2a32ca4d9c62313652c560c782a0935f2a3c44847c385b62e3c1798c2311491c26397874e8dcb0f9420e45cf8f8623042e788b10e5e139c393806100be018c37283df162a13c44d787090b6616ec45a87e90c16029c4468e5116370bb43a64a2d859607c416249af8e4e139c58a84f10f86230439b8739116a22944d7808914751c2645c8b150b9e1f0c46088b1010201ec51688a5163610f42008413116a182c38488bd0d4a17ba384cb15010201ec21e8413116a10042e788b10f862304305859d010201fc5ad85eb118a1a8c3d68708963728b4452872709ce2c5427886e507be181c2118a31011226bc3f48181030e2f1c32088910dca0fac3e188c10b9e22c4397859d16a21722516cb150dca0f7c1f587c31182173c458872f09ce167458d88c5168628b459785bd0302061c5e38c2f975e2d925e3c5cf11621f0c460807f00f622f43228d3d13612cbe2e788b10f86230458a8b1b118a2d0c7874a2d8f86230458a8b1b118a13e42e786e507be22c45d68a2d1e2a26c445e4b158b9e1b943e188c111621cbc28c84310a4614c4452888d0e72315430588b5165a29a2570ce3f08391b962e784e70e4e13d445884ef16c61f0c4608519185d173e3e188c1178e1f0c46085ab116a1cdc2d688b90b3a020403d86e50c0e173c3a585190c6610dc45e840115c11b963e188c10b5622d439b85ad11721674040807f00f61b943a58519087e10f42e984010bd61a8c3528b2e8dcb16ac45a85ad0f862304040807f00c2018c30788bd162a1a4c3724f1982320ce2788c72709e130be2d98c2e9cff13d4045854a9783) (ReplayFast.packedGroup 6 0x97c02f4c1581a2144202fc04300bd303e02185891b22002c0048e9d006200bc1654bcb8e662f2a5e4c1dd17912fbe3388eac97cb1cf45d94b5785a62d5a595c67716552f8639e8e6897b30a646984bcd808604ac02a4bcb85c63b6a5e4c78701092eee0158eba802f1e1c00b4bb38ed230125d6c52117212eae3b68d5e97530bac7784ba58e5234da5d0c83b1bf52e6618a8d94971f1db46554b858e6232425bbc7350f192d8e2d08f04957f1d0455f4b578e8e312a5a1c73109b92d063998e9e96571ccc6074b25896235ca583c727160d2c8e35a8ef695f31b2c7664a678e7e299a57ac73f028d2bc62db8d78950b1db46a94a398b763bca45ec2f7183d0f5e1eb8ea2916b0a5475248b18b5e33ca456c2571c51212e0c4884a903f05f440f48a5811e3a62450c5b31d2d224621d84a1087d2236021800b0012003440747b18e361c345d2470b8086002c004800d10c113ee57c81f089cf023c27d41f180860024006800b163d01fe47c81c91311018e18082fd11d61ce447c406180862a1202fc00b1a89010e02188b103e201fc031806100be394445684e7080e22922e7c301157501fe02188b100fe07c2040c3510f0101fe031806100be394402188b10e6201fc448863b1472139c29885cf0a32229444687b10e722e3c45e407f916a018c030805f1ca20bac4508043116201fc45e861b15ae28e203fc08100fe1ec43dd870a916b018c030805f1ca20bac3988043116218cc31088bd116a1cdc56244e789ce010c72c88b095c306a453a45cf808622c42e78a9495a70b3c5f24ac38362384a54bc29b0e5927fe265872c93731cc472848c58e62366a460c295072a0b0a45cc56d0a05227606482f91a79226600780ac8f63010c34988b08de7102c21b463987ee13d218fc639063d0c96637808914350c7e29982dd86121d8a0f8cc1d118101f60c281d280f7061439640478f66370a021c2dd064a23143d582dd064a23140238bcb0f6222d45c280430b9e1cb45ec81f1111a01f403d805f0de60c7c448860d164a371c62280f68de70b7419288c5008e2f2c5c284e70efa010c2e7872d00be018c5b1875d099a1bcc5d5404780c6018402f88bd1ca2139c3c0833d008e2f6418f8891032a185c44c82cd1d51226616e81f11586223218fc2dd03e21d94446404789ce19bc3be82dd064a1eac462404587c235c2021c325118a0b740f8888d0f56010c6e188a080870b742738325118a1eac3c0877d0cde018c030805f1ca222642df80450086011c1d4835b05360c7c0d2889d11222c9c45a87b104d21a8244ec2dd03e2223403f807b00c20c2478a820091330b745ec81f1111a0c9446285bf00fe01ec0228bef06020a5c45081a511320afc0fb889d1121226616e81f1111a01f403d8cd485bb230416e873b11321ce44528737116a2a5c4ff81af03e2223446082dd0e76226439c88a5019201f403d8bba85bb018c030805f1ca20b744ff88c117b222b43a589b913611f0e29884f085bb22f419288c505ba1ed44508bd9118227fc45c87c29523087433348b995220c9446282dd0f6a22844ff88c10e761cdc39c8899116a229454b862911712a4619288c505ba1ed445089ff118207c44468a910e761cdc39c8899116a229478b8a9711712a4619288c505ba1ed44508ba113ff23041928b4311890b764608325118a2d0c16e48b995ea224216ec8c100c6018402f8e5105ba22440ca8325118a27fc2738bd90efa1e04337833d1d510b7619288c500c6018402f8e5113fe2f640f8888d05ba0bf445c42dd864a2314031806100be39444ff82dd17b222e419288c5164616fc27385cf008a010c023877d0f021a846da835b052a3c4c522c1c1058522e656988988e130d7c5ab42dd85ba22d41928bcd11890b762f4870883e307c445e82dd0e130c9446287ad09ce1df433788b50e122d0429788c10e5e182c51247098e120c9446287ad09ce1df433788b50b3e020403d8c49087e2eb446083eb17321cbc2e147098b7e139c19288c5170a1c243d6877d0cde22d42cf808100f6018c303863d11821cbc51285c316820fac57084368fd318f462441f185ba22d43048325118a139c3f488c10f561df433782dd116a167c030805f00c639443998b27144a170c448818f152222e417f81f0917301fc03d864303f507c61f582dd010201ec030806303b607c4009875d0a52107421c47e985ba22d4456852116950b76030805f00c62ea4460872f0fd222e416e8b2b0392224430c8e51032a168419288c5010201fc5bb85c5117a19bc36386270e091c2626783ef17650b765d488c111320c9446282dd179222b42908708912b0a2c15a47e989ce036402187e90022133c1f780ad09e91fa619288c50da22bc42e7806100be018c02388951426132c6d784cd09a2117c2c687e90cda1e843d4818316561ebc1cf48958512291444c8bc905ba225415a4bd38a5e2d325d9c4ef1ab213d25d5c58d0f411ec63d88bb2913b018402f8063052a394466d889c97030e2c5884af183522bc444c8b2b9702230459588ad0b9e0c9446289f9117a2eac5c0c5cf064a23144fc88bd17de2e0431588a1112217fc13786170d461b4445c8bd18ce21baa578c325118a2bc416ec2d905ba0b8445088911d4e2302578c1a915e12f263a3873b1e4a22925d5cae911812ea61928b6d1189)) (q (ReplayFast.packedGroup 6 0x66c47582eb02f61d2434985d912b626ec4ab85ff0c022d1c39a8ca512be05a41ce8c8b058605540628ef906252d1e4758e7912b526de7a984cb099a254424b892d0ee61314481828d136e39543448959168e255c39b8c86968f132c4db8e550d26256c34f8f53092e134426788650e561c9c5a3818d0386073c4758d9d194a2b125a3c183168e088a72ac7270f0613842f24b479af63a5a4dbc4cb092e24b44818f5309a2133c432872b0e4e3d54027813b06b224fc1738f5712b626dc72a86890eee2d1c79689571eb2063411182591eb632ce659895e9eb71b743d14f5985ce070c1f688ea968f24b41ae836506be257c48c87a30f4a35ec2588223168e1b7a72ac7271ca93d5e3498dc116ca17844ab895f0c6a1cf400b4f558e4e298c72a4f5389963d4a24bc4cb092e3d4e3988902869f0d3c1a680549ea3188427d4f4f8e4e17941ff84e11e9b1e0c7a5c3551e930d4c02a4f478f021df47a0c35514c52a863938aa0936f1c9c4db4ecf88861f4a6c0caf91602324e1a989e895f31eb476744979e821d2426584d1099e2194266872b0e4e36043038f4912ae125c48c8ca50e9e14647a285ff0c02324c2578f4712aa26c4564895b11d62be435f800b08ce3d2c0c682111e9a0cd4084805507f2130421f80371a4d3d361aa8a7d13d21df402a8cdb0df60fe421f4f4b831e05f41998903067a0a2c4eb4f479b02181c2658f4912ae1c9c7a284cf1926125c6528f4109a2219439583fd1692178c0be819b06660cec475812d158a1a5c4ad4f4589963d244ab860709a2133c432872702f6070c4758619136a2552649c35d0996125c6528d811e92255c30384cd12a21c9c2ff86010d46272c1cc895f0ed61e3a24bc4cb1b023d244ab860709a2133c4328727039e2dcc2ff8c931b02181c26584d1099e21947a4895716e61c9c0e785ff095e3d043a484cd0e56322c7a2895f0e6a1d3c7a3817d06660cec09684969e8f132c39587271af63d1a7a4c6070996134426788650e4e184c30588eb12aa066c4da4f458c0e132c26884cf10ca1cac3938c8b039e2dcc2ff86c702d2256c0a68615067625540be89b49b033d043a484cb09a2133c43284cd0e561d343a987350e6e32944af8957072a322c0e78d811e8a3d1e69b80c51a4d3d1639386db0f5212b43024d81872a085c74f8d8111693d062658f411e87246416a89029e830b3426584d1099e2194395890305d60b9c475893f03820dfc16147ef86ca299a04bc53109de0fe42788bcd012e0fbc40a89a7121202ac47f81211aa6046c6ad8c9b00da152462f85bb107a084c3c1866706ae1a8c48087ef1222286c3d5890312261cfc60847ef8d4614c43a4872f1e82244c36086d10a22242c4d68d250fdd3d0639a8c109e7f047402a814f1e7b0d4c1088332812f025c79dc0a70f853c2678488f10c2625ea784c60b0c3223ca021c0431e113b560218ed49ddb010c7764ecf80863b3a77cc0431df1000e02180029b5b010c6d64d8d80863632531c04314c5333e0218cce9aeb010c6ba4acd80862b3264dc043193535ae0218d6a9b77010c6dd4d4f8086353a691c0431a4534860218d2099f7010c67d4cb5808632d263bc04318ed002e021800a8013010c004400d808600326c8c0431b211a5e02186969927010c649468580861a1262dc04318b52c060218b0094fb010c53e4a4980862922517c043145d2c360218b0c9433010c50c4a05808628120b4c04302d1198602186609403010c5004039808600e24e5c04313950156021805493b7010c4ed483d808620f2414c04310512a7e39b8a9e99bb1ebc66e4f398c4e1b2479bc4110c053cd6021805f0012003400580330c053cce2cf860b0b852e5617e8b949e631a0c3344a038086280a797c2f30a3e1d4a796c73105ce26ea795c23903493c9e17e8de68993010c00684c898d3010c2c1858518d13c960218f250b12161c0044f25808616242c3800b1b222152791c7a3183a0b2a4f4c04313d13c5e4ca836b129530a638a870d18513c56386870f14f53c4e021862b087210d429a80389e1f0d743d44e4580861e8c3d08a8b02ae0e6c7224f05808620f43334e41808600347204c4780860b1c3008c470bfd275639b89d49def02240694cf182ae33c25dfc60d0b3e1ccc5df4ef384be074a778c71f0ada27ea76dc5691759087e335866504b6087a766c0430016002400688009d77199475d866898170d7c16d8c0a9d7716ec12c821e9ad3010c3dc8d689d5b010c1fe89a70bbe178c699848d04760152754c305148d3a9e25383e108bd28ce3178a329d4b033c1654ea3833635ea74fc6dd0f51354e0a68d529cd3055c7344e998c3a17fa74bc6210bfd39a60a7854a9c53103c2874dff8d6a243260fc641183d37ee17088fc938b1cec4e24dc7873a0e6c7284dc58d9a1e826dac38f071a39426d7cd551219366e06680649b2b02fc0324d878406193a6bcc8ff052623f26b9c47f08c135c6499819511cd357e0a9839e9ab315442a4812f0235354e047811a9a8b010c3d28c470f4134de02180091b1933ce2cf8cf29883167c6204d31921e37144854cf38bd6183430488f699b71094213848e99ab127c23d84c282eb05cc0ba8131006e03ea655c39b189532462c386d70f41312e36c87a29893098436f4c4782a6272a622c0370401307e01b81fe983b) (q (ReplayFast.packedGroup 6 0x3d627c1ce2511b13e0614c839b038a3a927bec39d01960b2a79bc6db1e6d3de61ce8efb818a0b2270ec6c71df5385620c80329aff03447af4ae99efe161c004485180960b2c7528f5f1ec63e64017404b873a012a15fc7350e72257c265873512261cdc4c5873912be35fc4a782e71ef2385406480d1019e238415f81d1039e353c02f88510a1e2ba44bc42bf9c2a1cd439b898b0e72257c0678f6301923de46bf8749082628cc28786010c0a0c4c3138e1d057e0b0a70ac7350e6e262c39c895f1c2a3de639a873912be3de42848f809ef31cd439b8f889c3b3e0c7c349b38b5626ca6bfc7350e6e262c39c895f1c3a3de40e88d7f1efa2b7c02f80d114753df639a87371316189c70e4d7f8e6a244c39b898b1ef2072447d82eb039e3e7c39c895f0b6a16ac4288d7f019e3df27c6c3f11be13de670e8f9f0e6a244c39b898b0e72257c7bc8729052e180430286070c521b2436588fb1f0a0bac0688f7d95ae144a7bccf9f0e6a1cdc4c5873912be3df47c68f9b1f0a0e1c3658f971ef20b2a7cdc7350e6e3ce44c54f8d8b6e181436486cb00153df6068838905953dee20d8389070e3dea70ec7350e6e262c39c895f1f1a3df215fc7390e6a257c39b898b1c3a1064394891311c20bb415f86011f36181c7d24f9b8e6a1cdc4c5873912be10642848a3300723e9a7bec7350e72257c39b898b14763e7c39a873912be1cdc4c58f9b01a23e8c4288f7d03a2072402f80391f1d3df67b18f9b1efa00e42918fa787de351c66a83e89f471cd439b898b1ec61ce44af80d11f3e073c5b98a330e6a1cdc4c58f630c0a3ddc7d189909f4b2b5c2874fa38e6a23ec48989950e6e262c3108fa1966a260a7cfc7350e72257c39b841313153e6e0648a5905f23e6a7cec1c914653e6e20c8e1d15aa21427ccc4190c093e5e14c81d1070e3a927cac37f06693e4e51d80cf1ec53e466238bb89f1f2fe429184a31a8d3e360678a3a9f1719c46564ae98e6a1cdc4c585b50e72257c2588e011cba265457489829f13262c39c8a3b12bd3e1e0ab84b104c23e16004800d10a13e0e258815704c2002a7c0c7350e72257c39b8bf913153dfe06784d70a2d3df67b18a329ef7002c7b64f799ec618127bbc6d50da634da7bac6c90d9634da7b9c58901a20e740358c8b0bf63d6428b84d700c93da617a8f689ee3117410f4f6f873a1ea27b6c419083600240194f6b839e16dc00586db1a113cd60068009001621922facf3503e217d439385169ed3186c3a94f679a6e0e6c60e87a89ecb07fc0fe823305053d8e2db85b5005d3d8631786029ebf1b6c36e8d369ebb018c3964f599b22135428b4f57872a1ea27aac18502fe07ea660c251050104be24687b9025e0f341e48135060e01541188cc1066d04be246823700aa04bc15b8335049e0a6c140868304413d4e18283c9079609dc09a805499131aec6444f4585f229aa73cc38f0f4539560e482c69c9b31bc7728137091601526f6c0ab00a936862668d3f94421524088845500a933be393866d196729c44564c878a36018a602c30105fe00e25b4c52518252d1e1a98cee965f190c29782ff0ec52c4639b873b12412bb657688cf05b6232a576c2f305c2245a52ac95d11be25ac49389770ad221d24f2c7710ede24ba3f4c52f0fd126de19e833f151a24d22ecc727099e13441fe8865092f066c2f140ed89961344267886501da0dd448c835d0e560d9449f806312ba0bec16181cf12ae13343c38d5712a21dcc24b8c0512b1125e26580ed06ca24fc031895d077f1ee46ba422392aa189447540ed8f0e132c26689510ee6393206dc2190015018e2658063127e26dc5a3895b0bb225542668951092e24b43b984d1099e219439587271206036c16682ed05d60b5446888eb12322e340e08b11058e06341c5820312be088c4ac8d750426323c1df83c113d207dc3c180ed1a7e20f2111c6a713c9036e26584971206018c49f89b7168e256c2ec89551ea6134426788650e561c9c06d895f0f5e35d44ac89bb12ae3adc111818d03862cd4475422384460d5c118877e81b72cbc4ad4063899617644aa8b4712b63d4c2668951092e24b43b984d1099e240c43284c515da0b9c30a833f190e0a343a4872b194a2ccc0ca88eb054a026c3a9851914aa0d741d6815b01b623440318cfc94ab0b0c0318d26936f132c24b892d031e240c4db8b33127d26de7a984cb092e24b426884cf10ca29544f48357047606643bf87af136d295626585d912aa2d1c4ad86151ea6125c4968a5516d21e043d78cb296d3240c0c78da094ab132c24b892d12061344267886502f613344a887730e560bac16a88eb12322c441c5895f0e6a0d7452a4b478996240c26585d912aa2d1c341869b149224fc7a984cd12a2125c496877309a2133c4328ded1e8a2da26f6c92d05ce321c5b4cded125a1cac2628727031a088c6bd82590046257c39a8aec968f132c524893f1ea613344a88497125a134426788650e561c9c5a389e912a6240c1738b6912be2d9c1178239031a3d14643c74d0e6e32940e7895696d31dcc39a8b68968f132c524893f099a254424b892d0ee62d944af873506ca295652a895295db0a341738b3315da1c924dbc95f0e6a02122ecc4cb092e24b426884cf10ca26dc481819b11d60bac0c78f53033a27a4393872b0bb236843c145d99206) (ReplayFast.packedGroup 6 0x8c58887351252027439b82bf194a1b1c31481c31b7208644d18e150bf936e639b80231622070c0e38629013a0afc652805f1eda2b7c3938fa4813b1cdc011873b013a247c5888ca50e6a24a430c88e5038e368a136c58904d9368e5fc8a3b0b12161c69b4c0f8c4e3b4a4d1c5b70b6a217239bc73b00462c4439a89290d8e1cdc39cc6270c051cde0118ca508262c4215fc73b0046268a136c58700bd086626b80cd15ae144204ec023194a2c4439a873b12521b1c72e40238e720afc04e826d181e240c47582190d8e1cdc412893f1b46008c363839507360e744968f35095a17f430e862512a9368e39c8c0f12060274475826d0b5625540ca86190e6e0afc10c86c705d61c6438685c50cde1eb45b387a3067a0d741cd839d07563cd413284a30e0d1cde15f826d1496086639c82bf181e027447589030e6e08643d48f5706ba0e2c6dc4c878b563d4210cc737181e1ce44ad826d013a0afc3a48da30cde321c4aa867112b216cc333866509523a242c68f3508ba07441cd8eb70432019c14c82cb05863b3606083129d1309b460787391b46256c64389550ce225642d987370cde1994481809d11d6065430d82eb057e0e740aa87a319161ebc49f826f03be06a430282cb07c20a6458f4c8784da16ac39b86210bfe073c6434e778e321c344094e4585320a5c0264da38e72027460788eb12b6186c136890305d61c6438687530a32018c6e3881312a91cde607873912b60afc13687371b460274475861b12060bac3a9851900c6371c59a89549b8f16ac3108eac990f09b42d58621190d36460a88295067633c41178220990f02741fe8df0981f09b404e82bf0e7617d23d8c8ef0c3625d22fac5f50b12161c3d8879d0f322144607872903e121462c48587190e07444288729052e3854302485183a20b2c428850d15e1321e14c800903a23a923d8c5f50b0e16243d880cf053200241cd8f228f6317d42c385890f621e8c722839507360e2c6e38f891d9a3dac0f8870b0b56189440447b18bea161c2c486dd0d8e1e7c6c88c0f1ed6394472080150e56206c1758ad7164117d664385f50f421b1c3d84c87801e3dfc643839b073a3db2643cf7f05321ea42fd8ea48beb17d43d48e9f1afe322c70a85171eb21cac01882ca8beb0e6c1ce879b1ed63db42fa80690b6a3e1c16086048beb36342fa47b195162bec3d28f891b3e0d741ca839b073a371c7668f6b00121c2c40183ed002909b639b8c87130e1ec439c8957013a0afc3a4826d0f521e9436786cd0f6a22340688df9062634f2136c7b104d938a614b8064990f1cdc485809d11e6186c3d882eb0e72255c4b88c870ea534062918eac990f14642908c871ced2ba6574833a8f630afc39b873912ae161c2c4888d073625c4485809d11e60bac4eb89870c361ec43d787a3183a26dc68088d8970329043c0835914c526de06482f905911ec639b890b057e1ce44ab85870b1222341cd8947136e23640648b81013a23cc17587b097030cf419f8935052a0ccc574c25705951ec638d870d054a1ec404d897b07fa3bf24ebc6cf004526de39b8971128e159c04e874901b20c4c5d682bf0e6e1ce44ab85870b1222341cd8bd90282203c4b88521013a23cc2a98063136e0b2412f80231ed2261a4dbc8f30a1213bc1fb8f09169d027615f87370e721c6c3868ae91216255c031809d136e159c2c485870afe25c4446839b038a3e0440782971e4e2e0416182cb11b2251c16685090e5a062c7738935067e2eb42a98e88936f027439c873715d2018c4ab82bf1bf226dc291883b0a1e144406880cf111a3d9c40782970e5a1ea47af818104aa109421181fa936f2ba4136c7370e72255c6fc88d9057e0e2c4a38395126a0d74136890a9077148c714409d8e6e2ba439c895712160afc04e835d072a0e6c1c589351b22251c6fc88d904db38944b8409d8e6e2ba415f873912ae02744a38f5d0022018c1368d91117a14241f78f5e84db1cdc574873912ae3df4091409d8e6e2ba415f873912ae3d747be8971013a048e2918c12813b1cdc57480110e72018c4ab890b057e16242bf809d136e39c4091811d187a15941ef84f4813b1cdc46c87370e72255c2bf89651b22159c0b3852105da11c42cb859b0aa6155c25a809d07621d4c1368607130e1eb463c409d8e6e22cc41d87d105da0f4c39c80630e6e21dc41d871b0e1a0a9404e89d701361f0427a819107ee25ea7cbc1c505953e261cd839d00193df639b8ae90e72102c4ab4f5f89e634cc0564f5d819237e417e8d9116f307141644ae9857e1ce47c48ae916f20a6414b8f3710c903a627a80e909dd3cde317840d13a52de639c82bf1f122ba40e48f97170224fc7ae85b50b5621944aa8f7d16f20e6c79a862f1e6d2de615f8f7d05ce1ce43a482cb01823d7c3d187ad1a4e2de44ad4f5d8e723d727cbc73900c6285a574c1c91f2e012c57485b71ed60e6c36e8c8b0c0a143474f4ae983923e5c025885107360e2c7b68ae91f36181430187270b6a3d8c303851310c2146417387529f370e6c7b68d7f0f3e132c28b4f9783921ca414c82971c2a181436e829705321ca40e486051afe3d640264f8983920afc39c89031f121ca414c8297102a106430286dd1afe3d627c4c2bf0e72240c0e489ff009616dc2da8851102a0e6c7b68f7f0b122ba27c3c00d082a)))) (q (q (ReplayFast.packedGroup 6 0xa647144fe98e6a16cc67f82690b0a1e64123866704ae07c2456c5b319fe143c51d85811a6e3ddc3338605041e22b26c6cd8d1f7f071416182cb05fa3fa26b1d01f0f1931668128a29205e13c262ac4ab18bd1be62668641206a189c21184310646156c5b28607165a28143c186f907f2376481c9037026e0d6c22d856716aa08bc78287292086164c62c806b02aa029c0ea82cb1a4e31547df870f1ac5412e4c090498e662442823c92b06d62452822c93b124e2a144cb50438a26022459050418b76036c333503f8b76084c3354d79821604546bc8054a07b289c74e4ecd85960b0c766802ea077144c39680cf0b7600ba81cc549205e153a81bc54b1ec22f340458d7996aa0192638cc711af140d626690338ab64094218903194523764817c1511f6940b620184fc9b1b00246c6805f059540ae2be85810a262f6469b8141164126864d089ab11f940a649983651289409e004811aa04b15247b0806d18bd408e1af8944a0431e3c80fd01f0d561a9c4c2501f930e1ad44c6501d84b2094c11f501b8e9a406648f82d51211405e10a866aa02b1cb414e829b1641401639485bb20093eb62bf8faca0270cbc2a84fdf9fb2263c47c898913263f7c49350118d4a2dea807cf151225403616f8a9e9e2b243c78a890aa01709843d04a2f8f5e28ba7dfcfcb1f7d401604c80648647156c1914d77839218125f7c297053201a2418c7b91061270e4798bef12f50c8e4e184cd0f060d4c1aa83231aee01527d7c6650cd21c9c197854e9a17136c68580089efb053c03284db0a95270e7e989c30f061df47b083b70f3a0e927b0c4cd1f5e152a4e1cf7d1ec23f4c266806f04c2270c0338431084613c47da8089144228c48028592a0131cc4397890895e7260c4c58af31329401e48f82e111ad40163ce877ca00709846c98ebaa0030fec02a4fff8e8a3f7a7feca111fe615227fdc00909523c6e26d8f1a9e0724d478188e69ff3008c7e689969fef1b840f84ff59276265c5e488f89c6f38dc48943199276244414683189fcf008c3a64e63851a398a7decf871f790e7e037839e9ec33d847f34ff398be0f740344ff18e36008c18c893a9ae335c447f4feb899a3fac2a64dff9bfe242a7f7c92905aa244a7f6c6b50f2d3fae7da84f09fd3023c06a4faf9f6a3eba7f3ca29029e3ed42668fae9fcb153c08c8fe39642316259ec62d16793f8600480149fbf06c44fb49ab9356249c167894c935726844d54fdd89b2136c0344fdb9fb61db43b489369fb724f43b889909f97008c7e589969fb3008c4c4873d132d3f5e66189129f6b022c7da4fcb8e7e25727e4c0231cb53df67be8fd300163f2c7e48f619ec228a27eacfb912521d144c54fc99efa3f4c7e4800a9fa7055c0a78a209fa309bc4a24cc38046260c4ca8cc312513f3e39985c89f9b008c3a089269f933f247e5c5bb1f753f2603584cd001e28a47da8fae9f8f0e5c1cc800a9f8b2bb43a64fc392f62c8c4be4bef930e2fbc4c24fc191f6279c4a74fbf810a373449d4fbd8f221e3c7cf86ab1f453eee13082590ccd3ee639e874112413ede1ce839b00153df67be843100da13340078e6109e23ed6095811a97d316c45f44fb38e6202127d8c0230e953ebe21884f080f701ec3024f8392e224d44a38f8312153e9e0118fa712b93eb6269850e9f5728643c14fa98862108c2874fa780461d0c4c44f879f0e328c4af4ba9932e23ec4c18ba91225390e721898e9f4b367c3a94c55932e260c0118c549ed73dac4aa4fa392e215b44ab4f9f932a256c2b689749f3726544c38b531319328e39e8ca29f13318c4be85a712f53e1e3a18ca29f0b008c5d44f8192ba15b44bb4f7d9ec239824cec99d1301393e4bc8e4f132d3db63c1877d06a21efa7b5c56d12dd3da62db8a969ecf3d9c3a3874512ad3d9e48c874312413d8619187829adb35b449388df16ae25727acc023124e1d1c4ae4f5186aa0152773c063134d27064e082b09dbf054c0a6833a9da7053404780d696a318cc54a437389b22d421b8c37106e6271a744c00b1f0939e61398387079d36e613e862903fd329650183570ac221b41bf811716230f241e682f902e128a62668e6118be153a39dc731145102762ad84cd1ad61df43448a63025a04dc730854f18be13d2011c0230e76027239ac6d10f510276652873512522c4404e8bf90b0e162474e49a39b3a1d4a3facaed0ea51cde2878511083608660638d36813b1cec01187351252329458886dd013a071c136409d8e76008c10c873512522c4436e87a30e76008c39a8929194a2c4436e809d124616cc39b87750826091c12b8edf0cda0f7471f47378b661b7433382570826181204ec7350e76008c4948b110dba329404e8e5d123d027639d8023013a23921bec7f506f9027639d8023013a249459a88fc84331cd439d802312522c4436e809d124a32941ae825d071a245c39b88e50826181439389a30432247239bc25d0e6a1cec011892916221b741368ca4857f16ac31185fe820f040c083426d88263d8210cc5a91196030c70b409d8e6a1cec0118929194a2c44363809d122e1ed454587a31cf20e3474e409d8e6a1cec0118929194a1cdc04e85890b0e09b403089d6813b1cdc39a873b004624a458886c7013a08642db81d304ba1ea210cc73b0046329439a892916221b1c700409d8e76) (q (ReplayFast.packedGroup 6 0xcd41998111042a0152866ca031a7d2ebe30383eb175e0c8a1d9c49b0765396e40a9009140a396a83dc35d13bd41ce22485311ce13f7e3fe801a9f67033c20580329cb73f643038e5a9cff11547d54815902a265c7ec8e7f0c763eca73fc815132e244c3988e7f140a4334531811110da18ec8394e7f902a253c3198995132e262c6c3cf2d122520562eb8e7f0d1216b42f288151b0e066c0cf821f140611547338055026e11226c3c5d71cfe1a242d685e50c66361c34485ad110219ac22a855b1f55361e3448d870472280c7ef4e7f9cfe18cc40a8fdb0bae3f642ad8e3f21bd3f7e3df877c9cff18ec31988150bae3f643038e7f14c615847ed8d630ace133427a812b144139fe7ef8fdb1fb2358c2b3855b0f060d641ab84cd1cfe20e27efcfd920f6396a6c3c7bf1ad5205631d90cd14c60d5408886330d12407c3378607102a26244c787690b4e3f7c14a8d87067120566b58fd9102a21b43df4815902a373286fcf811ac54376060802ea0fb41f447350db8a2e10a428850d985d60bd446445d78bae0c8a86bc34f1f2943563c8878d21061aac81a434d869a08c41994e6d932639b44cb50d386ba40827cac2951f29427684e8996a1a3280c5104ffb9ff62842867c8810ccd433631990cb8ab63db2864c3930722002a718c55b0f052056398890b11c638c440a50c79f021e3278cc29d1e31431622e83e90cca12bc62c50c388022faa41cc4cd140620e2264c00909910a1e14a8286a17b116c36186649eff3dfc85e50c19d5e280a85fc457001942f628b90bb8b5e16c401750b989b2003408b85509863262447c89811862244285bcd611c4142d6475895712b224640d88c82a167008c4c48745124d3e6e47b8987124a06c47cd50b1869e0cda191c55b064542be3388b26a15b0f343ac83c69deb28641e68ef5079128761a98a1ca14f0a6c108833aa14b12c43704daf9f0e358a5cfcdaf1aaa2e7c47a5023a04624ca7a4c78307e63d2284fc7911e7a2dfc841509d924e0dac4a64fe583a64272191c3ef06451c1e25184b10e0d3cf64a489ed956e248a37cc4d90faa27b482d800c8647133437c878306460d4c85243238f060c8c26686f91b7a153c08890a6902b244c4858b5312190c8e84f8783102a133437c8323215a0d541a9877d00aa1eac3ab847d1fc92b6e198866a902b1e0c19186f915b63cf485684cd0c0e2052856ca390a8a3f0a40ad0ad0e522f7478d8855102a00c401782cb168621725eec7290a8a2f72856d0ab08fa3d2a666c29b199942ae2a783290cd53f0e14d8fc2a153161414e81191d8e3fea79ed09f15b71be42668adb1b7a153c08890a70f052b6e37c8adb053613341918f3d2149429e1a983f900a942962a4854b08fa044402a50a392460dac4a44adb8df213347fe8dbd1e3621540118323102a42843988adaa14300bc01882cd05aa0b2442e509f899a1be48448d3ea13b12b42588604a1130d4c3c14ff78536019c03480651fed420e78b8924a06b251c1b589209f87087419d4ddf8d4617ba6a8c91f128a0dac7e14c598cca416c37146f986460fac37c90892106156c3be87830eae1d643db87b9191a108c2668dd918b2190c3159039026e40d425480550ace35447ea8ddf1b6e383484dc93311ce2efc49a4d51a05635442c98b551c52055457b4b17962e24c2837c08520de41c449988e7166a23fa2c7c06f0b1d4266266903909e1425e3558a26a12b0744161509399fe2bda848c92511ca2b4448b508f8d5617c2846c4cd207228a462f908b80da3ed26efc93d1316377c47d50898df21eac6dd508792fe23dc4a58625121d21f647b894b10fa2492842c94706be2482841c6370df12c5e58b88eea10321f4493507f818a34da83ec99b122941ee39888ff120237fc6084fb3927a3ecc48950799c8a1cb2807c365201d41de3be878314321efa706c76d15c638343c650758586039c165506580be34dc1644bab9756419449b5073932a265c4c588fb133624a2838c939002e243a837c937002e2432836c08f005d3886710893ca0d724d41b28946a0d30dac49550679f02265a832cb7f1271418e05584f093db116c4f65061926215b4496505f92260b9c4a74e0d9c1a252a82ec12d176d40de4fd88daa0671cac165805f206600c2552c947154a23ca37cc3fd0df133d60968cf494e7008c53950338e56072c1654fe992763f4647c8989129a222449346f9899a1be27d6cfd111e12bc614989268feb07c45788b1e8df3156c37c87f500da1f5462f84550f0628643be87bf0ab61fd43ea84311bb2026c0368c5f08aa1e0c19e843308460c8c30385851fd23eb42a590371f4e05140a68e710cba025c07e872d059a0a2456e8981115b1ccc152480f836e02e45dd47f5a066156c37c83230c0e22b432284310f060fe46ec877d1ec20cf47d5809b1f6a04dc3df835b1cc215fc3cc822f20823c143948cff145a31c43fa898112221ccc4d582a48feb203c79d8d270fe9203e69a8861101e3cb440a4cff811200ba456d0330ab60c8c67f8f610862108c4568fe90b252cfe48f8923124e2cfc492505b8cca096c335505985aa0bb44655057926630cc48f5055926a2a1449049a193421d32829c19903ed414636c8d92a09f06640c6504d8c6203ec1818172a06b152422d84f11ec240dc812c06b0dc5045608a80649c53) (ReplayFast.packedGroup 6 0x433626690cca1e3181c7f350cd9af2008c303855b0a960dcc2a4865d0ca61cb43c18095105a38a44d05073a0e63eba6bcc4cd0ab6152c58d83730a92042c22a883d1af14316036806b0dbd341636b8d04a183181c7d850bd91ce2f8c48a468d833e1a3261bc5a7186d37360118dcc844f1a342f28227047d302e1498c0a829305240a980fca1031b7c3d4505784ee0f1a824c0371715409e4c490b32101089e2d88226a0370a746c34a7188b629c2809cb2711f13e060fb8f618f5a43da78cc6cf0f4539fe34290bc9b43002c00688089b0f14ec8604b6ba04e00345b54d5387361e8a661c303079d2ece1cb8c7700cd2c6e7b08af3899a152c7da84f48df316e422e86f8940b15fc3d04815818600ba0fbca0503ee265440a8983132e3f6458d8bb30ab6244c5798cc320262382661c4cd0a621f0c277848b211a330c350829506fe0d32579c1f712262054502855b132e0c8c7d7853121fe2bca5d9c1f712f2265c7ec8913176620f42b0910919f302ac3e14bb39636281419190c4963707dc4c58a05132a361c4cb41f7902a07dc58d900913012c6e0fb872f20910af681c844883ef20547ec860703ee260458d86071fb220540fb897b13020af44be8cf909a614ac5d985671bea406a67ccf6b17650af60fb88151fb2260430382bd163734ec3a542bd83ee20547ec8a050c8a26044bd897f0d5600dc48482bd0ab62c6c41e816f0d221a3c6a98b770f2a1db41ae89331ea204443958cf92161354e2b38f6b09a614ac5cd90cd20ad2c6e40a8a0503ee156c48482bd12f625fc355898116362ddc3b68f6d12652c6e2b38f6b09a639fc2a442bd92f625fc4c08f2d128907de7ec8a05057a264c0fb855b131e26245d987690d56159c83384d31aa507de15e8989140a264c35581f71fb23e0441e86910ac2441c0218da112761db458d84cd0d56148c2788e7114fe28826d0c4cd0ac236840888f1921e2153c14d845d0099441e4c987bf129a443487ac83d0ac2437e41487809f0328141918f81218b13342ad84491eda3eac22a90389f03281415e899313123f643df894d0efe44748864b1b9f022eba15ec1f71fb2181c58d81f70ab60af42668b4b0a3234b62788d2d1f5d40ae73884f09a5b39c451442bd8c0e3f640fb855b218a2d2c3a685191a5a0b3482c84d31c7e0fbc2118fa92056144c15e903aa18b181c72f874aa0270bb44d84b1b92162c6c46c4fa399aa130c25286649cbf241c29088c88a7b23fc17688cc8493157c7a5877e83ef205450286451fb2444418182491312264c355853d131e1da472f856720ce134c29581f71bea249c5918c3306ba24ec1a88d5314061dd413b83c89cbf1da46b141f783ee281412489930a7a263c3b489890d563f642698bb30ace354e2a4844116c507de5028249132614f44c7876913122054322911106063f642af8a03143209dc86f8671006e181c2958a251766063c2b3823f03ee397c4eec2570306076a29ec531222209244ee853d107a05bc40a8a050c8a0c0c01b91188a7b205450286451f0226244c986ab1fb20c8c5d7893b1eda0d4450182770a7a404c2dc90c4975f1db43c649dd902a28143229111060600dc295911f102a281429584d30c8a444418180370ab6354c7184249902a281432291111fb22ebc48589dd1f4614ac1244fa3930a1da47d18d6284930c0c30384d30ab61d3416a892109e238fc124908c93bb181c4ee860721ea441c3a550f5860600dc88f832321e9354e1a88a1906b211542a790391aa603ea88fc83d02de446605580fea22f04640344baf9fb2181c4ee859f099a156c5d784eea223281488888152232445c11e8c9f00aa122c2ad84cd0a6213ba886c6ab221944767a5911b8abe1df288cc55b2222445c41e81370f8713343e15117940a1efc2ad877ca22b08e411a81f6a22711547a551118ab628143df8780a21f20f43c14ba99752251a886cc111275442e2618436a21333dc4704f19853a046478c833504b208541c18a031ff529c653890ea9b0f361c4a7510792e2146c4ab510592e2148446c510390d207da880c21d03192ea6173890a940b281440a8fd90c822ea287fc2ed11c143f614d8338a1e304442a784a921e138160ab8e04a1e343c419a50fb84b20cd287cc20d066543de2ad8b01165a1df453e8c5b025a43ce51484488f0b1a6c1ab87849d43003475050ef940614e429d90e586a6085480b87290671431e498828d120d291614b8a449c47388c47f4a058c822812809c2151e32396c42a4faf899a13ba7b8c0130b723dc272dc199042608fa652c455147114f6393853d202d281672d8a050cde23e440a898121e62622502ce5b131228144c786b50ed20c8c7ec855b1c7e431a561ca0304f63292502ca051cb63f6487b894d21de396c19190e51222404c56182951ea2055c1c884c908b61b0c7988faf042a280a809ce5b064643944888ac3052a3d44809839107261c9c85e84c8958723e44a689891fb2249c84e8ac2a1ef0c8c83390f58ab638fa879cb271221404e1c983910992116c36190130cd131de2dd829b18ed1af635e84050bd543c61c08383099143be571893aa1db0e4c1c884c8a1d7280c6d050e98a42222a873c07500ee0eba720c0091c81124e24985eaa1cb1a0c22a84c10abe123a871c4c1091d3d468708b471ea1201640284baa1c3))) (q (ReplayFast.packedGroup 6 0xb3c16b88e2a2a31e0c2478f4aa29f43344874b39859e2ce28a6c91f124619c4492514b833e179a5fdc36b17f5452611c81a6a1eb14a489f4ae781922b9a124d0f50491451e03082c6a1df0c242968cc897ef134c14d829d164211745fb883d0eea3ad25fbc6f921de2fda808c13302e13d4e1c287b306a202042af8ec79ea604ba55dc307157535ae2b38be49aa318448084a939aa2260a34ac695196d1ff62f283230bc11af675782208d1b0a54161467b8b9e24a21eacd6b0d1a3d2a0b1c1630b2d0126593867b0cf209bc17186090b3e3f3c0248a930d7a0f5400d87f90ffa1f6c020836f06960eaa133c2670dd50926124877c97672ecc14e81191d8d42e629a82dd8c860b72755c45d21712ece36c821b176616e422e866c901f0b3c7558e130566203c27e51458f221e341ae86a318ed2f1e2dc8bc69d8b3b1446f46818b5a1a0281bd0371245450e4748fff122d4506711891296f30bf45bc4cbd860a32f289fc6430eb9312e1c68c4a8ecf0c1c29a8766a27b23844fd8928a2771aac78e8914a2731eac5f85137924a222447b51358f5636ca885d10b12913c1e3218f06a1cb0044009829ea16f121c26150a984ee067c8994bb7976e1e92837c78720dd413601b904c9f7b1e1c7de4121801e04827fbc29d1fed3f062ad8fc090a30e6c428477b82ae1dea097c12f1a2d427e34890e49fff18447ff50058b7240122ecc63b0bb130ae0118c2a9a0b1b9c6824e4d9daa3932752c2991d49423604e8cfa940b1b4450285b304d22a2c3d0858900c218140f882590cda3eec2408ea693831d0c15980bb017227027f8c7171fe141ce3c3909ea09b14c48264f3f8e7e2a626bcc02d1af136be3c38dae82433cfc090457b8e7e15ea818c55b20e53fde3948ff69f8b008c7e24fbf80d63efa7e0d03108d536460118fc095bb008c56e4a698a3629a2428c6dd10a101ee2db807a8ef701ac6c8412f8ef604ba6c1c72f1b051af639f86bca0bb13b48464f7d82ae3df2802c72720093e3e2078f8e8bb3132c2ec4f1d8e823c72778c51d1de12b160118ac49653008c5944cf98aba33e25d9c6d9176534162f48d049f5f42a45084f7f8e4e3dfa726c23d1c993cee2688f3a96eb16dc5ba483b899620ea74bc5ab1d2d39e617b8e789d4716c47514f338e5e3cca6ebc7411bad2b260118ac893cf008c4f34cf7804633da6a7c1d11a9d231601188c4996b16ec65a4aaf80462aba3a8c0230ea11d3e011874e9363008c4d84e49862a42da3c2c7bb0f092dae2d88b6a88d7156c7d743b388d60eca193c32720b9328e3c38ca28a17142c7244a2387ba288a76ac23d1da944ce1818c449c571a247154f65948a07041cd8f64836706cc2f642438d5e090c2f6513193aa252a897c9d5121d44b62b68f1ca25712043505129894e10f27d9c5290a223ecc28751278602334a713c8e11c4e244a88dd11b120517c630885f0a04b255c4ad88eb0c224092892c56d17c9207e82d881f0cd5447e1cf87a89d8b0d7c1498ec4959f0b941524757959e24fa113c227099a36ec2ad875709e22884277812b064620f4846511b925a254c49f8e2511a121f643e8938a217251459a88e8a2132cd449b50db92aa240c4758b3512b143364848671121942d648488e3195a2402504c671141140967b390b4961723fc58589129fc312d43744f7186ba2d5a7b7c25d03b538a64bf86ab1305368603690249af300cc034910a9a0b407c35289909937002c7f04bed8012368258dc17b00612bce00880d2945b37fc48949a1899a156c64d468d8d3a446a2ebc2d11221089e516863b145a3e0434685d71636268447c84cd1f0228b40fb8a2f129a1a3449d85d7204e3dbc1138af28d1b28b42eb89a1127626240fb85ad0d1228bc68285e5129a1a3447c8881111227c433389270db213247148bec8d1b16b434485e50d1a066c5018f7110aa087c26d8455221128b651690ff03ed28b626689a11f0228b44c9911f127528b626689a11af207dc36c86d7099225344c489811f02191449d89931222436c7d3895d0ab62534488833f051a1b6436b84c9027e1a8c45f88470c0e0dcc2a58e69022a05340bc8a2d124e26ac1af8e83219a2eec2f7411586e604542a55123a0e6152a516ce291459436e4d0893b21b6031c06888df12ee249c890c35f1c4935e62668f81134224ec4c98d79223f26044c7867113121dc42ad8549088230da866c0b905652ede1c6838f09912dae34f819d0bc926862668f81219a26842eb8b6b1637431458d4b6b9342156c5b58bb7223d21f643e8986a23f26a422b511d94c61e0c2f28bef84720d6a5dbcb6b0ab6152c0fb90cd134226a42a486071ede443485f8bb713e61cb42e68783105a023c0d78af6976f2edc5f7911980a211825b5c63b134117464ac8ec311b5115e30389a2844f280c34f85610abe28bc7b7910d0f422dac142877908ae089c5f785d09637156c57949a1899a3e0486689a1218a156c58d49a1a01226825e2c9570d4a256a4d0cf81219a07dc303855b1936152c3d78bc5004626825e2cf6f178a20b408d9111993e1e0a1cfc06d073d44361cd87a888af01b4008845702361542866c4cd1f02433432286890b5a175c2f288810cd611542ad91099cce152c11c9107825a015285ec9351272239c495826f2179433631d900903ee433487fc7af1a45) (q (ReplayFast.packedGroup 6 0x1cb2112c63b034107ce266882d07fa11244d385311ce2153c2bf89a90b0a160c5c98a2f013a1e743cc8acf143a07d42308011002616bc396829f044a321c53881f3038a183c7d24c87921e252c8e58938844b242c4a391cb126907d634e8d5a83e713341fe8449134e14c4738854f0e52023488e91e91a96013c2308013053e08941648263062607d40f985e2943b18845848e9702f62872567c82d013a1e741fe8449099a269c2988e710b0a160c54b8acf14e200248e186bc959f20b404e879d07fa2a8c12b84cd0892269c29885850f322a5c50e8a2f1352321c14e808905962b3a643c4cd105a26a44d3853107fa11247388585013a1e6454b8a1d145e37f45468acf959e26b43988aec959f26943a94aa3954637aa50ec6210b563a5c8cf8c86905b156c50e83eb172620b44c089110e66263c4c986710b422b3c78dc99f0b852b3e5c9882d143a0fbc1fc8dbd159e2e4c63486dd131e24ec3b88a29020224447e090ff084210c44a68603067e0c640e8835f124d2b3e2c285831e3621547a591ce943b156c5c9882d130224443998a1d172624ec1468fc1159643fc298809b129a237c19f8ace943b2e4c4168977172631a41cb89110afe2574266846b1aca2b2c81885190a621ebc04d854f143a237c4a6912b05ca059c3c18dfd15460a740448257000b0b2c0028926905b20b43cc8d649f7f14ec50190a7203537ae26684ef089214c47388dea9acb156c3be878123b608f4350482d8ab620b2589d1dd162520b62c285830afe20b48f3459583161cb223ac3e11ac911be23a846f0b2920e620683e8905b20e42bf8b93105a3cec69391eb145202542bf84e7172643fc8f6839b058a3efc18951eda0122bb28f5c0110b061334224903908c212046ad5111921e18544844d5ba1fe32343c1482d907216148f58a291ab620b488851eb8b0647a480488391726133427784490a3214c481c911908c20f840098c2d23c13bb63228eec985b39ec61651e980a20fe441a48398b0a160c2bf883923cf29c4004800b17da005469591e58e5e478e30a8fb0a3c3267c7d851dd8b6a16dc03351d9934a3f9a41ac4cd09de20d42244839a3ba0e5c2668a410f0640247a5835306aa0fe441c91d909de2b2c007829d1e762a8c28c8cff04ae0b2c57651df8c5e07e28eecc9f23b9038648e88cb01c2245a8eec3970b0a160c8ec91db08c23d2c78d91cf00cd476e26683f9090240c42a751d980220fbc41c9031143942260a787a89ff714647d845518dae116c4fa85509ea3156c34890888bc31ebc6ba43298f321e742ad8585099a2ecc7fd819314e201343968f5117ba1a3c334854f06521e0a0cec5b1033a17828ebca6300aa1e0c11c85e0a3ab1ebc4d051d38c160b9c56e51d18b06044409b854f21f629c423051cf8536002c10b8fc7066547361cd8b789d031df43c08c9f1d01472e146833f05ce1cea6d6cdad0f012bb6576874ea393367c3a751c784ee0f1c0f5823ea38b160c2c281f0882f16d420b800ca0370e5c80d8066a3870a6c02651c1a0123ec28dfc5ab07ee2a5c396829d139946f64c9897f121e46ee7c288f6972714bc5b08b92a37300b40198482a36f023414f51b582ca0eb288fc6db223d46ce0988c4297271eac5c951b1867e0eaa759ceb3090546be27382caa35b0a546c3511785c6231a538c5830b0a00322a8c4cd0b061b5c22d8a710aa216e488b413182e604c409a84f0a1a316b4756502b899a4344501902aa3570044009829f1a9946a6107827104c544fe05384f297272e4c6ddc2491b75446626684f5207202b41f3911897272e4c2998003800611aa5c9cb931a4537ae6fe83369a4713342ad8781000637f427a4b939a462e4c1bb8deb1ea714bc89f4deb861637aa5c9cddb1725348e3d98f531a45469e4c28b3512153b2e36a8ecaa34b072417f91a3988e32c28d0c6d50cd900c6019803100ce273430185b30dc1467e0e38df0a33b0e5c74f519b890a130a8ccca1f1e35465e0358065053a1af2575caeb0015465625684b10bf91af635e833aa327095c12d85fea32308543438666a31f382c4c1518d8bf61c128c5d0db12b546261838c52a30f12ac2538b74a30b084419c5183929e2e8c47d5181a2e201844e585fea2ff1a9c3b48b62939b00c40198600882f105c4e6517d8f7229828bdc7b9010142fe037806d09b242fc2a451798c0217f412f86e0a2ef25d4483917712e538be7178978a2ef23bc59a896ea2eb1a443c14d1185fe34428b8c601183a17f27a0d1711e82177a8b9c5af0b62019a551c29d154545c62f18df111020a6c1995033847606927eec4d91fba00bc8194eab8bc608ec2ef4cf380d601b4755483f8e8a33ca3e9c83f10f622dc3e9516f906e21cc45787d2825f1ee40978080a28f032418091471bcd41961d29064a2db09d48b5c1c503fd45a639482ca952f16c454b50fba1f60ce28b3c1b1157d459655b88e4a2c7250c55b891ca06b034469b41938536064a79ecf3d206a1e42834c18f03f53cf65f28f3c890710f421d84830985289e4738933144e2452159c2b31bae41a2713c93d1c42389c4bc513b86122b0282ad055173224aa82ad05522c62e6489d5163973224e28b0c52922ad35ce2a88d730a95457e59a8912a2bb0d74591515b966a23ca8accb7f12f9455e17f8cc8a2ab261c7c588f2a2a7) (ReplayFast.packedGroup 6 0x11ac8df8fc085c30b5417088c90a62371a26ec0051ff235740028ff916fe137448649e3954600144f18bb50e62244a5dacb77000a27544c54b778a3232524f1c00512522a8c7f789130e620a2c2d5862107fa178c4f18aca9547159c0028ff91cda2a8c2b3800516ee26544c68be5130d2dde2b380051ff230c48ac8c31000a159c7fc8b7f124607cc4864aa381ba2ddc0028995131a1da42b3855b000a3fe45d587911eda0d742ad800523b61a84118834d15460fbc7fb4b778ace00147fc8b770c2a2ed25bbc567186200147fc8d5d000a3fe45bb82d5186f2dfc4864b77800a3f9c387872f231e2dda618c00513063fbc4d84c2d8e5e3f9a5dad15913052ece387907281bb00143df80dc8d0f1a1c6978702879b08dc11e83cc9727003464d4b3b8db2443258fc9bb12692c5e1ca87a4909b0034004800b10992c4e309875095c305b46614acf871a3c62538c6cf1aa529a665688e6945f3dcc0254a01822e35ca4ecc1c31c3926ae0638e0e93532c5c4b848358d5e20d20c1c18303a526966b890bc83b744cc0bd81da90cb249416a890e90c308b411048598222298a41ac1b7176920b61b08ad09023072415f47f586be2b82135c67304d51e76811891e8f3316dc0e18c9683f31dc44c981f912fd1dc66a08e8711f11ce62d58e988cbb24c448e835f1285195e500819f00a90d061a087c68ca327ec46f45859b1625122c1c62511ed15fe48f88fd0c4a23922accb3512891546493835f1c2514ee29184f0885300dc31844238a623a521d8c03703f5098e3138f80844f3c247f341f58d8e1ce20f8c69716a100167b0800483970e6c0e582970595045617e803722d9025e4498e6f111d00160fa8097001e07c41fe8005172613342ad854b23aa04547d78f3b012a022c6858a131bb21b64291910d085107e630c88f683eb00142c180970b0a002436c8bb303e22e4c2ad85e11e7607e40fa822707fa267c8048fc483eb2e4c2bf800503e2025c2c1858500121b640fc83fd0ab63cec2f08bb307d6133414c837703ea25dc488893b1302237c4a6873305ca0cfc0b38c3107361b646c681c50a9e198c1318265076107d604b85830b0a00245c9857f000a07c436c81f907fa267c2ad8f3b03e90c3e4bf896f11ae23c47d688851289092649888cd167624aa113c977122224ec46f8927224225320fcc4cd0b66284c0468dd9084210c42fe4097800a092404b84cd0aa214ea04bcb9303e20ff41248423133e0fe41f783eb000a13342ad854b23aa156408b810b00ca05341138055107a16ec1258783046a08e43968185012e39c418784f103f214646db909b23823f4204bc227099a156c2a583fd133e14c404b851113563acc56e80371fd1156626682490ab615242a581f108460fe41f783fd000a2e4c08d804f19f204b481587830ca6148c4cf8d270cae470448889811e1e1ccc6b6411b80aa3d4408d442387de0014266855b0e6a16cc36889d91fa6460421187f484932e4c2bf800503e20fbc2ac83fd099a178412486510cae0ff421446578bc2092c432885910aa2044430900914d110a6693899f085119462ad800507de15642c285830afe14c467c883d0efa0c8c3cc8eb3208200b22acc5850b0616cc36887f5238a2c7c2118b1283e3156c0f8453b80da116c6ac420d861e07e20f8c1f1041914e64d589a51221125e31d849688eb0e6c7cb4329a0b237ec46441f18b0a160c2bf8005172613342ad846b159614642988249207211740f885e1065216b488e81371ccd0ca623a8cd50bc2267c77683290853470449d894d124e3b144ae43298bc2092c18c872d0cba195c3c1877d026e37f41ad879d001207148d44319811a01320f8ca130b661b44046804d03e21fd42148b1284930ca412440dd813a3592002cb9301ba14ec49d898f0ee2244429c8005099a156c2a591d50a9204044a68c55067e3c3c18c453b8a720ff480480dd20ba2e4c6ec851923c214e426680050ab6152462f8c5501ba41746ec8431084214648ea83fd2012180c88f81c9239114e6002855b0419118631085ab1d550c368629088842f0c0c686420d899a448a101c39721f1037600280dd07fa156c10640dd800a0374101420d899a152c50881111069080e5c9898112221ccc4c789930ce21684266855b0a9640c42a483eb1ffa317c62a84a700f63c6a0facd27238103762ad80dc83e70b544d840dd800a2e4c26685491422152c088883518aa3ff462f84a700f6267c7ab900923aa4762002c1f3000a20b42ad83fd0b061334224903901ba00440fa846081bb13341fe8449207211045c989a70a62263c49d8771132631a42c191e9223237f4230809d0f06004c1f087990cde30b461b8988800b2e4c0f98c69072e20b41fe84cd000a280c2ac853b1352361c106829d216214e41868f5e800b2e4c0f9891118d20e5c4bb882d07fa13344d3844915461464298809b04ae237c06e829d01122e4c2bf895d145e253417281670009037626689a70a620ff42248e710a9e11045c98c69072e2a8c12b82170406264c4c7883523d221546fe91d107c203744c485a70d4a1e0c337865083e7156c0f945398a72280c1fe839722e63efc755842911612876750851b1e6926a61ca91ac861b0ff4266853109e6029c29c85850afe2e4c1cb91731f7e3ab4458863b08560c348d9429f8b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14645df815f1119231652688c51c69200e373881b0a32002c0068009006600b450e88030eb2120a401cb210a32206c5ed888d001a002c0048ddb1012167c7a98e411a6e00cc5188f3510063a842c6851d13d638d43518db31dc63a72590c51910362f6c4468f531c82003400580091bb6202469b803314623cd474486ab1d42147471a8db32079287640d800d00160024582880916422874321870b1c821ee46ba8e51166a2132590ccd11035287650e8e35149b002c0068009006634dc5188ea10a3a3cd250ec3a9118b1464006800b001200b469b8d1290f306540ef485589962c8240dc4c90016003400480331a6e28c469548038a32002c0068009006600b43038855111a200c264860b1189200e005800d001200cc69b8a3100160034004881b10aa2234404860d10063a8479a90b90a3a38d240dc5190016003400480330c0e00b440d48558c0e1464005800d001200cc016805f0c06287442a875d10f2181c0068009001646e250ec00900be002c69b800d006614643038a1d160e1802462cbed10370ff421d45cd9f62181c166800d00160024016805f0b9a22344ea86131726293440145cd859a00340058009005a34dc02f85cd100636e400a881b1ca20b5472a885c8b9b231472842258d262d92056c3fd006601940348067005a3a8405686331a961a4c21d87270a5e148c2988a4909923cd471a870b044a35e427a42258aa6156c76d8db0815b01a4033806507fa00cc01680ad0ac62d3a056c2250e4e0ff40198069005a269c27a8531015a130c21c85cd1af337f43c140ad80a202b2112c3fd1af20144029869d07f608942f24d7980d2019403383fd006600b45a7c4c31af210e428c852f0a62181c31d84c91c6a2d3c7204e27809e08547824d078f76341a712c4f3091231ba710c50d02aa45c270ecef30c01383e01c843e939b26cc20c81c90c4616ac64b88111d4a273414b8c8b1d4640d26fdc06309e1338617f8ce09bd7128c85f4d93914e00144614d8d8ada15a449480051235362e49089291faa1aac5d84d418ae63cfa5fbc94512c63bfc48f434186860d0255fcea70cc9278e79c8d3690f31bec21e4659899a3fcc7f180651ffa3faa31fc3390666053c76443a19c423924823432592360dac4a0426d9aae1e32066c7410f1d02460d48abe811b14947a987ab0c861d8c89d82ff04da02341fe86431ea63b944f487752295023629286430ec60bfc89d8f530f721eac31f84cb01223b94279846b1ebe158c4f48e71001e0044044808d2086286c3968ea70ace16f484f83251c4d0246321913b0a4a1d8c17f8f53059a18fc0488a31081e1eac50d80cd0b2205441d183f907de1ee41d084259e9634bc19a43a19436159c1d040cd8ace0fe43dc87ab0a4a132c6ec8ab30b0239c46de80cd07430c944ca8979122624f47108d40864b3f5482a42b39b162472066cbf71e96438487d83a681231494321876305fe44ec0488dd90ab621e40aa8ef68123190c89d85250ec60bfc1f782cd1ea61ee431f84cb0cb22da42128091009e159463783251bfa33fc77b806b05063d542b287830e5a16ec64f409187f219645b48ea7107622941f787b90f5601541598325019a024400489e30ef243ec1d042b3914a02bc3d58fd50f7214942658b21015a13c43bc8775207e35747ed8d73203e0aca4f1c83b015e1eac7ea87b90996003c19280cd012200243ba8eaf0e5a35cc2de8d971b261a8c159cc711faa0acc4f189168cb302bc3d58fd50f721494265856702aa3bdc069859109e201bc3bc83a70cb241546b94d8b91fa232c6bbc9171c5a24526b9c94f122624a45a2893c9adb0c8c2354d658ed21dac4b34d5d853646124f1c78d1822278a559cdd90ab62aca31fc63f0f6e295a6adc0b70e8e14745fe426d9d2228ec5fc8089019a37642c88d8f096207bc1364d598a66134489f4b5b8cf22d6a6a9c66f1881352e3498b509a83253c19f8e25230642e44704d2f853a470a686c0af056929e63de8a7882c7155c0b14d0b9e663ec41f585190a36018c2774a9992ea25c44b08543153225e2676c5b3198718b48d24cb782aa163264dd0a9200106960ff81fd04ee06925d5c5ab151e26cc1c489ca963710341f8843887f701545318cb6817f00dc1818c3704fa36e4899805f02da02fc11d822d0472471c2988148817f00dc13e83031b7244cc0e183fb02da01540d280bf163610341f8843917562b841e88153026e03d25d5c6fd175502fe18180a5017d0fee0288053098206941fd8697231a10e21f4c7290e560fa20edc303006e076c0ff458d8b1a00142c94c8782de33f24fbc993131227dc4c741f7800a07da634c27322d530de0e3827303fd30c620884bd08713086037806b04e607fc03083c6976b10042e540bf817e05b466c4bab8b5630822ecc5d921a11bd658086f50f052e963948d76876b131c1da4aa38a1e144c2c38589012200bc69b86d91749278e2ad892f0ad624c226ec0e50a290b867b58b7e81bb159c0028ff91cda0b8406e8aa3000a26544c68769124a159c2ad890f1686181c0028ff91756358c3c883511eda16ac1ae8a6302220cdc19a829b232633b2170caa3000a3fe44f182e10e62159c61b42e18ace00147fc82e109ba183c5bf898489bb2ddc7d842e18ace00147fc84dd0c0e2ed46ae84cd05c21d3a5dac4cd0a32) (ReplayFast.packedGroup 6 0x23bc6ce8d9f06fe0b3447182ed118e0a546f388eb0a36084447680231dee3d12108c8e305da231c3988d9f1b3a0b340118005010a239c14a837f1a8223bc00288fb1b3a367c01188e30e620214473837f059a0bb446382951bce23ac2b6851b0d1a2b0c5ae8f950666044408b8685140e23d46609095187e09ec10880090d9642847ee8417064637ac3824cc1800a23ec5f288f28d0b0dfc14a834d0d0a1a5c4788c3f169623ca61fd0950586073c1104b5d800a367c01188e30e6202141a888e6958700146ce8d9f0046238c398808511ce1a343dd8ac28d1b23bc47182ed118e1cc46cf8d9d059a008c69e868d000a021447382951bce23ac1a8886d0222046461f8b4714062d7261fc00511f623dc61c88f496bb20f4503cccd0df24282346c02311c61cc469e868d0192379c5ec8f450e560a5c61f840b140d1a3601188e30e622d7414a88e7010a008c3988d3d0f5e2ffc3d184b10b1a05b43464b5d91de23b4475802311c61cc469e8b5c971b1ebc5ff8b8d18f73a843d14b5d8a36008c5ae8bfc8d1b0f3c1e580230e6234f411a8c7b19821a343d188fa8d1b008c3988d3d002e1a344734d3d87160dfc47d801711cd209641286c70d9a32dc69e4e1d9c3a17f277bc0af17f93bce337864c98d732446558c6b001136964818da50ada00144894eed9c721e325e2cbc520493bae0ab858c9db716c40d04ec78e221c3c33982050c9d3b161ae8c2a9d7f159c5d64ea588421802751c7ab0f4a1e8c8628ea1896216323cbcd570f2d3a762b58be49d330b341d54e95895a05540044427839218a46588e5502a6311c7ba85b7039218a43018f39001209d48b691df084e40cc3824e6b85fa3bea511c52f21a11b1651184ab0ccd1b0e36186c500111b8620589bc895f003c5b98e6b095e1b82356c7b91bb5124e30486ad09261ba2245c06d09150836320820c9d23182c7f34e8f8e4e391e33384ab0cd534263698d089a73199c336848108bd135e1f58e4689ab135c26a80648a0313f428085691a713a261c88eea9d0f02ac09d84f09cdb09bc30b81de9ca314cc18387629c830c1c5234d738c8614bc3b18913165e24a4321852f0eba1ee40468ca712be0c2447080b71ae639042358dd907f20fbc7388b5706ba1092720c97912be356c4b649d393a6395241ac74510690e9e19c8333029e0e9a71ad19b1e1937f64648d5b120936e681689c09af32a2c6bc8db187320e5c0044d7995161e947ad8589001135be1a787b91d8d02a605480648113286c7d484f301123d7a1b9c373142201926a0c0c1058934fe10e90fc9a6f0e3c1c680089a57134426780650e4e125e1fe8496828706640a1904e99a310341f7843498cf144c710850e97db238435388da97973f940044ba38b5618845cad19522e12d3e5a7896297271b4c36a800887070e0c0044b219c2a1814590806089b7265c4ae8af512d5136626d84d900c901a669d8068969f18544b44b2182ae319a034d0070e9d019e353899280cb0194034806700112c1e1f784f4959b042c2a74a79839218a41d846cb8d961b240044a4d8b6242ec5834a1d882235ba1d8c5b31d1d0a064b1861711d908361d8820c845708ac14049b98a421d3a462c0111ebd22360bd81d290bb253c002894082eb00dc6fa80c9172a052c0ba48558b12161c00442bd94060af2426c0270052225442d424d8f1a09343c848098c762a52400c9291232329c61a47f78efa177c244c48915991e5647a82ff12451e4e46e876511ed1c5e1ce80088b9b2504476862512c513261cf87a309621e92245c06f074d0a1e39e811b050e1e421bcceff12bd0a1e3b586ab12d1057e297846a82bb13bc278848b1799046e3ca87170f2502b629284130c562fe46c78482809b1ecc6258c911d7e0052006c56b15c5002e34485ad06f10026005800d0012013405640338c4600ca026ce51009a1c2c00a84c905ce1cbc08d405f802a1324026870b02be002c006800900be0b6c3a7872f015b02b45f64143845607ea02fc04d0f0e34dc006800b00be002442e814320ca0a1c1634143802a13240af82cd13721d3a026c015099201340af85cd002a1324026811b82be1d3a026c01513721322019c5ab0c01005600a8ea0806304140ae83630aea02d40a1402d8ed6350200ac04d001600340048033005a0054446862b00610056026800b001a0024019802d002a00c62978482802b14bc006800b001218dc40486431c8217a4018811b0b1a013400a87ab13d61e943b086df06ba0b343fb85651aea333c385833d17451fde0058009001a013400a877d0f023484337833d1ca22f2c385403180160024006804d002a3a24018888d0d561fda018c62b00611fde08d8f351d121cfc2b6858d0f1a003400580090ed61da43b687f7109a2004266855b1ea234fa40dc38b05911d9e09b878082370034004800b0ecd0136006800b00121d9c005800d001200cc016863d0b1a14bc3f4843b07f201343fb855b0cb213340048a2109e204ac08d404d9d42292438587e91d12013477f8e9c900714bc53c404d8fd23a84004800b001a1d9c79a8d3700be3a243db804d21ee0b2c6d8835d0ed629ba3b3c52510a9057e0af8a4d1c6a200c5c987671035057e004800b001a146440d8a4d1c6a200c5c98033005a23141848e511c8218f421d83eb07fa20244018b931036)) (q (ReplayFast.packedGroup 6 0x13e4143897f011202444c380d9124a2a0c3b2879310fa18344fec9fd15ab2a1c1a9882913d21df2543c7810aca333a541c94b124a0b3c14584f9050e25fc29a87ab132a420c53389691bb22a4c04d833d11590a1e29a8091130e173c64a9139210626547cf828685332d241fe877514c602ac27b4091921e4624543897f12962a0c4ca8089053214cc64e8301124a0a2c4ba8c9d059a256c04885ab184a1a8c8964a87950e315c4924ad3858a03f407d8149015605ca543ca8312ea252c32c88f7132a2a1c19e8a931dfe25a2549c53301ae156c6ec80ab221d2a1e0ca873315a52a0e3d58e06946b16cc3688269141628d406583971796163425489f485330a64296c62b1c2e0ecc061c0c31ec50a6614c8c53060e24942968a538f5637a2296c4d312d21c9c04489951e2e1dac3158c27150d0a6618080c905321cac56a84d485330c042968df5137a106c4e5815705321ca48a349cb97b2294a14cc52d137a106c6fa8157228e272c14b82991641037e17780de94a738542868c8a9453055c8c040898046264c04489950e7a1cfc3a0898712b62494219c62b082628c426580cf08660eca044ca29130e1d0c4ad84cb0046264c3a289250a52455c47b800514a6295c6d98ddb147a02244bf890f1296161c2c480091956023c312893894a7008c3d589929453008c4c9852f00462d844c949c398be127c01b9128914324041b5891290f324746c689188cb30c2462943b387662a1a2c7c40d1c3910ce2da85b700c9057e20c8d4281af035c0af40e7826e2fba06bc0d720ba36a206bc55b093600148bd80d7129625244a7894301ce30e449f40e78ab645ec06b89490936252c480808d0a4a3b9463788e910f202ac5eb855881af156c8bd84cd000a172406b890d1322039c29984ef1bb228a4055811702e6163c04688f505c610cc49190a30516294a219c0c90865163e06b8973000a264424d85c912b215b46d7855b099a039c29984ef1452045c6ec80a701ae126c0028f69114201947fe8c3d07b6163c5ca90a516790a762b6859a81af035c073c52f10f1035e06b849b01ce25fc0028995121e156c26685c90a6613bc6ec80a70cb2023447b89c300ca3ff41ef85670539270e29984ef07d63da45df89868cb3035c24d8005132a13342e48f9f0cb23da46d74659800a126c06b899512b61cfc7cf855b099a14cc2778dd9014e45ec2e4806507be30f483940e78ab61334073853309de37640558bd681cf126c26680050b9221e429280e70cb121e62ad84cd1a5919664ca85251f3e2a5c03285af053b30f455b892481cf156c007829c81af14bc43c855b22f6133424d800509de37641f58a290222046408b8e7102e62f5c32c80d701ce10cc5e18a930e6619c462089c288670c043b1843301f9039e00288790ab613342778a290232045c6ec8e7122f604440b98bd70cb2035c07280e7166a25ec549873d172e0b82073cdd90ab613342778a291ce203940738879022e45ec088817317ae19642e48a83172e1d8c651864311de30ec86d4a839886023456088e515063ea206bc6a712123e2c06b88e28cb3156c26684ef145204445eb8117023221e435380050b923da47fe86590ace16d41ed8c3d172a18b45cf88e31f1624225cfd165166a2dfc3a0891e90f3156c2668005122614bc2778a2902222f5c4c18d73166a23ea2e4c52f10f200147ed855b22f6133424d84ef1bb20fac51481110232045c738817317ae172406bc08d1786455c06b45c98b261c743878b9f131a25f447a81950c2e17225cfc70f0ed223ec4ca89830ce2185c5cf4bd787fe298c7a64a1192921da44a74593921a1da4489429d899a001408c829d142239842c785931cd21af2001c55b00061e042998f4b2332348a43ccbd70f5612745eb869509361eac0478d65130a248c34a890d17ae37844a4849b18ce1eac6bc897d10f23d4c47a487984de06c430882cf10f137ae3d58f529acb1a545eb876f09361eac047891b120a25946338d6521ea1d944a88ea31ee2234a6f0c7ab0102345c1c2848d1add371619c90fb044135e67a389e90d3e3b42047c295072a2c5c3d184b1218a1b7c791825b116a0cec1aa808f023935963b78fff11d92f5e6b289910ede25b24fec7450936252c48788f7131a454c14581b11bc2169c4ca89fd0bda1eac5eb4d4184ba0762563c7450bd224044898e39158d34f61b583aa99871cac3938cc299830b9415042e985d2233c88b88c885d3330417482e511d1330648082ef11c5319e4b4876f131931862c38dc4987f1b5c36c800897ef3edc20d8b7496bb43d43d58d72964b1eac6bc4ac3888a3b3a51ac5b304d21b4450581570b1a132459284ad16e9281e3998c6093cb154c2cb449b8c7a126a4ebc95f098e25b24e7c90511fa22764808eff120d209614582d122cd1fce2b58a848fcf25041b2892e8133026403242b3856624a23dbc69b13d1032e3d181570f4100be065802e8d2b279449b877312cd1a365fb896e8d0b248c4a489731dfe259a2fac3751fd9126e3db8a34891312243be425184be094438143b38a5218ac20989cf0962319a105c49b04161fcc3f3805d0af20eca20bc7a5071e002213dc6330d29084647182ed118e0b543988d9f1b3a0b34011868d0422239c04287b5071609ec4758a710bea227213dc38b09f22ffc4eb88248423) (q (ReplayFast.packedGroup 6 0x15d62638575016a13fa4d5c855107626ac004456f86de15ba62bc52b09aa05d25cdc52718252d6e05380fa95d7102c1f7842295bf0bdc295803715ce04545cd84d502da37d46c7800895271b2c0af81190b6e2b7c5754a698e7e33a2302cb75019e0b042da860494c318a40e4860285771ca415d4a3783a245a473d4a358b0215f400449bf85fa28d2061c9bf0a26143c06380c3172926fe39389bf09a928d606489d31caa0e2620c8e44870f0e1c1c4800884a31b1c30e8dc10f6a1ce4128888c944f289c0a6800e944f41b40a680108b8f1f445ad81970b8d26963988fb0927b311c16149378c5e07da3a6c62303ed15e62bc836f0f210bfe01182ff0e990e8669b88550f490bfe124893b05aa23fa124c249126e24ac1d088cd011a24b44988a27122a0bfc6ac424991ce0e8449b892b0492126c49c849d0f5629a449e493791fe092424d87b91aea24e4530893711ce33941d088cd04921ee408e892f0c3e0aac52b8931134a2452502c61f0a5e0ff421d843f08221ef21d0c24918ae0e8214cc49d0a660a621d0cd3d04921964473853311fe126c49c83a1127a1eac51b8933166a24dc5028a34874324c4495891504921964473849b127209bc47f8c27067a2a4c1d04d599a3209226a7c15301a934d66a782ca99d714cc4d74ce5966a24ca60dc7b9093929a649888cd02ce1b9c12481dd007202b4496851d0ada350c48a8ceb049223fc056892d0e7e24c42b6852f0c5610f4668843f08020ff4499873320de16cc6729078944705ec0d046fd9e3e1e0a304c62b09a60eca1d0ceff125d092612483a10c120bec5824609925624c41d086090492173c2978ddb07fa18dc4668039087e10ec0b384b509421ef437e8a950e4e16c4372878b173e154c2b385988f7b0ff485b84c3152a179c0298eda874324d430488e7074224e43088915049223fc3de893d104a24ac5118f028f7b1eac6ed824887431fa447f8249126a1824473891503621d141d087bd1bb50e8648a892b0742384a304c609011a24b2304cb2f0c120c244668305125624544988a279a8624f40028d5b125d182658282498c121eac7a98248934b356c496485f9a8a2da2124c6090fd2217c49a893311ce18342978249119a289c3b08db3059a2692513c7ab0c11092630487ab11ce217c49582ef01b224e4137893514d22a1c19e824890bf24cc47386090fd224e447f85e12211182624d8608904f0fac7e74609927a24d4499859f1272182460d892f0ab6209c496808d1dca0fac47f8d711f9d209e49a86ab144e0474495873d1266209c44d885f165e239c47f8d710091289e498811d125624d448a8a271a6a0234466892d1a873bc455c4c1b926224f43b5893512721aac60d4a69925624dc35289330ce229a269ec5351c8134d608e8c458a66050418480d7152611ac6ec883d01ce0d6c19182351889333e3988ac48d2b333c34a453d8eda14f449847c385e626c229ecd970eda1e1c7ed8d350f8614f25c2c55b20ed14f647f853d17091f0e6cb855b0f0e3f6c3a487c30ab613340559039107a115483b4d358ab61d2428c8521213237644668455015620f483b4d2d839213441654d2388a6087a686c38b05ee0f22685c2e713612eae5d58bb8999f00147ed47f185fa14ac0ba41bb8fe206ea651c91f0c2a249264ec7ab0f453256086872c901f1d144074c678e8a36e2621c72f1a15204e3998812811f00140474aa3800a2a8a61dce451d9930d628e859a984f0b3c69e44938b3e124a612c49b1d452fbe7dc8f3c97b3391481d45f58ed217d215ec4cd05790c360a8830c80e31cfc0384ab3899a2aca573c29715cd044e089919697af13548214bcb89b23ff2540ca811a5d05062668140978735bc8bd4bbf8e7e30d241ac60910692e7e26a8fb296c30a5474444d19e6e391208ecd6901ad0436267811c80cb0434032411382260192067c0cf00c902960528064814f029c03241198232019204ac09500c9047626880648117022c032409381260192041c08300c90046008811c801f003c08e40d3801e034a06ac00f01a92cf6207852b0a292c5658a898696771a247474b2193762c567f3861311ed2b4e037806b0b1a2cea3aac0370ea904a609981291a7d2b0604888dc957729ec4b24a238c6e14bc1fe8a231576132c01c83e29143228447e4a3d8f6628f255ec57312320dac49f437786ee092c03244fb9d9613ea541c97119ee2362526cbd9148a0192087c10f00c928963c185e7067a2c5227dc0090da613ea4fec48d07960f2409a823700a903b627c856901da3e7a3c9c729058e061c57b455d9a1a03ea0a0c0ab0aba13c2076c00512d1024629a8e41012103062cf8a068123243c060895b21de022429a81410f562654048893920e203b4399897f0c6e0ff455e8d59149902460a089750f562654048879312d215ac3b580c112b602244fe80c906020a5455382c493fb43544ca487d899603241808295137a2b4c2158ac08f2714d4143c46b15260fe47a541418182256c87780890a6a02444c38db30eba249430389fd10f9030648784f9011214d4048828712fe1ccc3c983011b66455c3b187ab11ee26547cf819520e20a540608a83052a1eac30389871a9a05043378a248183003c0608af682830a5469a80650e5a087474786670dc643240a04a83932a02242e48d628f27) (ReplayFast.packedGroup 6 0x27a43bc8775042a2d1c46d8b8706720d741c98e8f0b7641b42d48e1711c1163e297858f067a3d2c15083f9013613da2c7c2951a9a1e0c8878691034e163c39391010219163e12580a909e1135e0ca873309ae11aa0c6c49b03190ae6697872c831b18ac4c189130e6602d42d98d191576063439682b9194e021412481930b1e34ba15cd07905723b020c6c0b50b6628144a7862b1226260c47d872b021a06340e78c971b5208746b2882911b50636086872b016a16cc55d8a05093a18ac4c189130e66329c0428249043a09743bb8f4b229228e433383f9031a33542fd8f12957718ac26583b2942f06a47364a0590060efc05a49ed881a34ba4f5c4cf09e213bc055883d1e91275e2d99014932308bc3344939829e003a255c6670cd612ac22f43a79af61b8a010c6a300422afc2fe425d866618fc1d3825d0bfd236e199839307220022421cca70f1920ae1b580cc8d630c9455d467b80721ef2155c3eb1aa902d615580b50cf635cc47d467b931626440a38d3d132a18442d3894f1f16260c771867a8d0b18dc1fe8a5d01e63bf205ac995132235cc47d803912261ef47d040b3816a02cc3ee42ab8c5626441558d73132a23ec34291270072244c59a8a0513051a164ca88fb12262cd44c18d1905320c2a155c0d70f720aac7288a570eba257c4eb8d570a3244f22c1c96311ae356c48f41bd80de01ac2c6919c828f160c5e981bd028e00844c88d73231e457c47d41bd837a160c3518e970aef14bc6e383fd021a05ec58441df92aa1ccc48141bd828e00845d6858317a5051e2c1802117a62652010c1bd1582022406b88db004224940ef857712b602dc0a34577837a035c46d87870b0638bc2b580210112172452b87b920e5077e0de8ac10122407c3c38e2f0a3a256c046815f807202b2010c1bd01ae236c3c380890b9238bc2b58aa7004206f456087870112035c46d8583203e290c7048e2f001a24e42b581670d46057c415895a82bf0a540af85250996285c06781131a6a144a010c1bd15821e1c04480d711b6160c80f8a431c1238bc71b800d127215ac4c686bb1176210c43f85c90aae15542bb87910fa20d741a48d11004223da0dec6a701ae27ac3428b2f0d4e035c4f58e09203e1e1c71789ed17da1a1415688db116e21ec35886b30bd2172447a803904de0bbc05689590e7e147471b8a05231e185c0ca84c71682077c2ba81bc93db035c46d87870b0638bc2b589eb1c121a9c2e48cd3060227b25bbc40114d127ae35385830f720aac3c3875d0a3231d418380d711b6295c6ab8959098e40da46dc9690d4e259a2c1c5830c56407a2c1c62b0b06261c4c28d310c86456c682458393d618ac2c180d71a6238745bb862b1c82394c2c186a5124627ac4ac86a3193a0d745ab8d3d11b539065bb86a313d618ac2c18c9d06ba035c6988e1d0d4a248c14582cf18fa190c47a49eb8c56160c3518b77193a27ac3d5881910aa09241c68e53011a39a472091369cd318ac0468b770d4632744f58855071a394c3d5881904920d744c388f315a234c2729c94b12921a944a34e418d4a23d444489228aff15fc48b4e1d958225a44ba895b1ab6249270bc5330262029c07b4dff8e662e9a6c6c9051192356c47e458396ee1eac6d987ab1e0e160c682c62b0c6e25ec4be86a512fd160e3518c9d072a09241c5835d0c5634c41748583131a23d41f689488b07160c3528d8c98533b0c4a94bdd92c62cd44824bad9a0a262a5bbc9951a0a18ac4c54373852a2f1c2668c3d04960dcc08c8b610a9e39840048f7d17b92c6635f8666942b285487d854b0a9e12a40044a15822e2852576c72b09dd15e63178b188aef15e43ed8c890aed273e398890090bb15a42b6885c8f7b0ff431b852f087e10ec25087bc853f34bc14f489d87ee1792438ce170a56031c5d1850e876b21c46974263876a238c70e891104c6242c30988fd1202454c72f875090331e843d1839710a90ed64718e1d1222098c485861311fa1c4480483b512263b8c48888c912021a8c44e8d310f5a1a4c5b28553120e20645d6489d8d1216b433388810e730ff465f43b5939e098c4858e1d1222238c00281f712262ddc71c8dff0d461a0c1da90091c5616b486743b58c263f12131c2631c3a244446488fd0e72241c1da89028e73387448888e30e72243c30d8e5f1f491ce61318e1d122223f4480915311c61ce444e89128e73292c36387ad1516297c2c480610e722b244844a938c36394c349890e84c7387447e890122a6241413188fd119202dc4888005122624046148aec84c7240c70e891111c62404482800512262ddc35188a11192098c2d98e011c81098e48186a3120a001471b80051222008c72e8e010826098c80487290b6e180c04281d311fe01ac12b825d15260cea720c90f0b52241a70ec30b1a32238c47e890b06162c1429789090ec61d8431e890f212e1eac4894b778f0e22845bb89de95db397c5764b778e1e1dac482890113ce2bb45bb8908958f1e1c5634e159eaa070c0a14bd7935e22645eb4e13a03e046a6e0c137066d2b1e4858ac711f92f165e289589b7300446974da98c4a09222c1c583129536364a3862511e535c64918b35124935be2b991449ad302248384d658b660a5461e875b021a28e410e91872192002476f8c8a9ab316d40674ce9880217ba672cb2711f9)))) (q (q (ReplayFast.packedGroup 6 0x1464290851b1116228c17e84cb02e91d7e3e988928ddf224c39885dd11561d7c37747d38e6217723afce450e5614643af88ab0a361b84451475f8a320fbc46246ef80e6223c28d88a321d21b560648f27146237e425683868bbb017c3a744898ad215b46c9405f80be227c1738892877b1da43c8434595ce315a02fc6d51176017c3d788c30dde0d14244405f91261d7c02f88ab00e6223c17682d51116225c2ee8dbf0a32146c45180c91e4e0ef43aa475f91561ca4395875f1432224c17682d51116225c2ee8e451b4e36fc28d840b11451d7e039888f00be09dc380c9e90f01017e02f86ef912e0b54449405f80be222c176889280bf22ac03a80790bba017c451851b0b3512262448e7280bf01cc44782cd15ce13546fb8073111e1bbc46182cd00be01cc44780c9117a28d44538ec51155017e06488bd15ce13541e48ae11bce2f0450c805f1c8a12b46d346ef87162ffc3d18ae109623a8460e89b68dab22ac44982ed11160b5444b86d50bbb159c5ff85dd11851b566df8073111e1904039888f0a362b7c45145dd8ada346a244c6a300e6223c35386ab116e22cc2d983b58c5e2a3a022c0451c890d16039888f0c2a183c4578bab11650b7e13b9052853b09dc0e0905280ef39141f78aec80e701dc45f88930e62015c02c803d00b600ec01f80731742184c3804251899614cc6fc8b97029604c204bc5671bf101de12888c3012e1a8c64e835d0936051c3d580770a5e17845438761113e0cf474c409780ae016401e805b007600fc0398ba10936025c45d425180ae016401e805b007600fc0398ba1093622ec3088e8483c315ac6b140978c2239ca039c1e1117e126c04b81e1117e224c0398729007a016c01f80590076015c3e981dd00ea01e445d8b3504a222bc0bf861f1be206842ee8053009e035c8eb829d114e154c461868711550a763d5848884a3078436a88be83c3094444981dd0e62078445d861b1f9107864498d0703ba01cc0bf81a104720a7430e87291be21774449873100461cac5b388c3115602140f0889b114630f41da429d912601cc0ee834484a3224c03981dd05be22fc14e88bb04a20d161a286ed82fe068a128c29d1176224c16f88bf0e62008c039872903ba1874725817f1be217741f88d2f1c8a226c128801711850a7644982df117e1cc414e8ac485bf01cc394803d00b600fc02c803b00ae025c3e986ed100622ec0a387b900ee01e416f46ed900607748c480391176185c3de88ae85bf0b7c376457787de13ba16fc66f0ce222bc30f87f6853b224c76188bf05c6227c3dc8ec3117e0b3401e805b007e016401d8057012e1f4c3af8c230ffe45bc45d81470ce2236a039c03d007e015c02c805b007601cc8b7829d117e1864737429d807a00fc02b805900b600ec039916f111a063c14e8e110c2e126c45d429d859a34620f0c07500f2146c14e4073911a0b7c6e786210b56063c03988bf0aee1802039c8bb0c4216ac30d807700e618040d481e085bf373c45d809700ee01e45a4866f05be1bbc45f42df9b9e22ec208888d031e186c03b80731c22078416682df05e206a444b889f070e0b0a446c893111a22fc683ccf511760d16175803d00b600fc02c803b00ae0d148b781950c32384267ac73105dd236e03b80790c0e1bb2446c49b0dab22ec04b86d48ddf051c37746d5807a016c01f80590076015c3e986e7028e01dc03c86ef1ce619bc33886071c6622ba29ac5ab07f50dde67a8a2685df0bac562409783ba3a8c04b88af031b1a2471585b3031a220417789f111b50bbe3448e2b0b660634440866713e21b54177817b111a13641bb42ef8b661a2475285de812f3a8c68388bf077e227c04b82cd05de1d8c29a888a8d0f15ac2cc40978d0e22ec30b85bf03ba025a683c6871176185c39787019d863f9a343cea303ba126c45f872f0c321a1c3dd889f05e23f9a343c5b30d7e1a0c33386650e061c04343824f08f609fc50c8d069cdf224c1758e6e9d473a8c7608ec385d6224a751cea31d8318ac45f4ea3807a00fc02b805900b600ec3108ac922dd3a2667b88e09ae716cc77440b59ae602d273dc45d1a5d1f7644188470fb939a605484f4945346545144e538e86251a1bbc5ad06ed39062d98b189c2f00144354e09851631f26d4c3051af714bc6644d5587de26bc2794d3585fa139a688c19f1c79341656288fa9757188c5d54bcb89b22f2c6de854e98eb18740fb4bab89a22eaa5f6c7d50b1a15225e9c99723ca26525e4c94f132e26544bc891320be1cc44dd874f1fce26c4203898b0a32181c4c180630b563ab25d6c2e71fcd2e1e86f877c96831154347855f21552b3626c813b026e2b3422e8098957f425483f82c4957b23b45e4892e9577029c2794a05802616ec25549db847204dc02a48db899a1cb40bf83191bb1210e08780a921e51b1626c81190a9e444c50a4325864a1e322c7c0890f19135e6ab8842864b1e3c55e8324831b16b471586891102177c362866a816b063424d80b5074f16b431b86891529063624d818c83cf0a540f3878309de45241aa8727021a08744ed8e8f074d079e2b289e906a60a5410a8d4d11b62e1c19c8e8f0b76022c279418d91f6260c489818d131614bc502894f016a265413784d705c618340ca89791cda079c31281a9036200d4124892915aa0a546a6858f0aca) (q (ReplayFast.packedGroup 6 0x4340e781e31106018c3938027110e0ea40148025007e147c42789f910fe037c429861b03c9037e317803705fa3d9201fc02f03c6220c262806300463992017c02f0b96219a017c027110e00bc0f1888310de00fc594884e807f05d443b85271bf2214401f402f83c60b6c441402790de078c44185cb00c6219c0ba8877004e148470d884e804f00bc4298025004e17cc06f884e8be7078c44185cb00c6219c0ba8e1b10ed172e0f18883004621bc28d802a805f05d443b802f0c46172c42789bf10ce215c43781e3080e220a2e5c1e311060bcc42b87310e6d00be43981e311061cbc0ba8877039218bc26885cb005e104420685f30c12213c17e8abf21ba16dc623460990ce078c44182f317cd17ce2e5886702ea21dc26881e31106395442b82fd109e147c557402f82ea21dc31781c903c6220c3008b730c0616cc2da86a310f61da4017907b1a5900be0f1888302ea21dc01790dd0d96213c3e1887e8b9705d443b85038c5e072451d84130a0628ca282c4130c5e0bdc7ce89d30a072dcc6ac42f5882616ac72e86210db618047b9917085e305d43178876856b18bc209852b0185078e0f1886302ea306c43b41e383c6219c014802705ea216c3a3885705160b3c15a402b804e00ac2818bfd0ada0bc217ac17510ee18ac0f18867004a009c597912710a6213c437851d01bd0bc670b888683c705d443b8de902ea21dc0f1886b01ae16cc30441e38f72218c3d58887093621bc0ba88770ed615ac3158a5d156e216c60280ac82eb141443385cb02ea377443982f110a6183417a82cd03c6215a17ac1750a0a219c2e58a5a85e322340bac88302ea0b6e398885682eb220c01185cb0a0a219c17a888702ea1fdc42782db05e217cc42688568be72bec2ecca7110a90bc617883458bb2214a178c50510ce172c17885f310b50bc6064863515f50b6e3fb884f11061414433886311260b3416d82f110b60d1442948938fee213c4418b7110e61414433874f112e3f9a3fbc8830be21cde4dc886e8be30bb442b417590fe05d442785f113a905d60ba885316421766175885682eb21fc307850510ce14ac17a88871fce0b342ec885b01921b5426a851102ea18d645e88548bb317cc7f342f585ea216c2ec85f385aa215a2ecc02905ea216c0118027112a215a17ac5d90a0a219c17a80c90c6a1cac26a86d510a6184c58985f3059a0b1c59e850510ce13540148b53095212c443d89f519dd1b5617e8ae68c6b0bd428288670a5626f4205840f1c8a17cc42982fd1e4e0e1c0ba45f38bb20bd4282886716260b341788de7070e218a2ecc2f50a0a219c28c85d900c62f541fe840b17d22aea2ecc023005200ac3fb42f5909e176442982f50be22c4a2ecc84f0a0a00a4015885705da2dc455788730a3218ec2ec88928be3148443745cb90ae17c444185cb110e17cc30787ad10fd17ce2f888830e6217cc5d688628be7172c44385f111061cc4282886710de3f9c67b85f305aa0bac427885b10a60e2c7ae8e448be721bc2f888830e6214144338fe719ee0b54175884f10b61b5442945cb8be2220c398850510ce00a4015863510c6226c16682ed05aa0bac427885b10a62b9c26a85f310f61cdc43f85cb0c0e2b7a2e5c5f11106008c014802b1f62172c28c88730c76434239bc0230e6d228e5ea86d5113f102c722489b90de17c44418b7110e61cc4282886719ee1d3c7f3884f112f1464303861310a6018c45b48938be621ea447c2e70046213231ac5f111060b9c011884d07521e1c2f887bf11060b9c5b888730a0a018c4478635112621ec558868107ee3912449c029005617ca447c5f111061cc454f88528be317c43d588868be31cf44468853005200ac24d887f0d5617c2446c505011a219a38fce3d033e27a2282c71f10d6131c3a18027005614142b4886e91170e341e6471f8e86009c0158005110e1c7c441886f0a3622e23fbc8730c16172a39bc0290056183c847471f800a221c437856d0e6e1d0c013802b0a0a140c38f851d109e449c42d811d110e2adc43147378e8600a401586070fee1cdc31b88828e6f17a43a481f710d6131c013802b0e6e3af23fbc5cb10e51cde28d886e8ddf1c9c2eec5b10b5e2aea244cda5120d0a0e30385df133d09b63dd8d7480f31904785407592d2126c4b5407382da365410b405f84da02d202dcc3310f21e3202cc3c503fe08040e18f2a80af0a0c834403f90aa1cda01ec29519d900ee01e888b007622fc03990b9111d00f601f88a300ea01e401e88aa807f00ec45f8073011a223a01ec489186900ee01e803f00ae016402d803b00be45bc377860b116622ac39788c51146104c3038073111e148c06190e90bb91bbe01e803f00ae016402d803b00be45bc39787f680bf017c44987310e9e01cc44786ef1166146446147f780be3f9a377c8930e621bbc45388ba8ddf22344558a31113e01cc44786350dde225c02f88c51146018c3fb835f11362a5c3a78073111e1464290888b07fa2bac55d4a318f7628c2576c111144128d629183fd1a5634ca518c073111e18d43498e8d18da28643bf48db8b6e2aea462c51b0bb9230e6958dc6916f2bac75683fd0b622aea457cd2b134d1ffe13e87fe914f017c4dd488d8e62224a3ffc303183d1fde02f90e68fa70b0c69a82ca8ebf13448d146ef8dde01cc44788ab0ebe) (ReplayFast.packedGroup 6 0x356c490439b87361c5a274c1c1222912661ff83f700aa020c092880e81bb1cc448390090882037428d831980c6146439883fd134e13cc4f48b6b1cbe240c27f80a681bb4024398874908820374031890309d20ff42918e591b8e13cc4f4877512162dac42b890d09fe029c18c8cff0932243c3dd86330e3e098c1898af689331cc40538cff0632183c24c89cf0f5e244c5a9875303520b34163832889ff102c45844e98e620374804890309d2298c2b28e5889d31dfc39880dd2012240c03184e907fa4022274c731141a2864480877d13d208e45b585e50b5e126429184f28933154c2748cff014e144475f88c881bb1104804871301ba15a438684fd080222c41ec849909fe1cc42fe87cf122621cc2f885ab10421a8c3328e3690431c3462645f18e62208405787110e1a242c4d68e390ea617b416681a90be2218c47e487394921cc480480dd0ad217f43e788730f0618cc38f88e315263e92439c73101ba15a4804844110ee21cc1ff90e290e71cc4386887290ef1c342b188739e9645023e7c73110ce1f3c487886f96ce2d944f4823910d718cc71e48678f5e29043bf856314311f3e5a4873112021b9c389870d09fa100443545fd8882402438980dd0ad21c3427e8401116213fc05783d909321cc4531869d0d121a4c486886f14320d5448088ff0bfa219c3e7486f8e624024349890f0d12243453184410e2603742b4870d09fa1004458886f00e2244a437c7310aca1e043d7890110ce21ae4d68fa51e5e0ff431d84231191219e2b285ab10ce181c549860111c6070c054854c90cf1d247d28753136614e23e7c821121626b43e78c830ea623f40d482cd10c7391416345fd8d4634c42d585fd0c0e188c7d2485b8b5a199242bc3fd0b5a202400547fd8e261264627474d815604f2353c155163918763c6848f8f0e1a8c7148e0b13ea25ec2d9810d18790376398844101ba112480484cd0ab6153c2a485670faa18741ff848f159611ac2518e710a4e163230ec0051226156c718870d1f563d2c71144498e62241206ec731120a1d2422084cd0ab615242a7900914c61a24349812b01ba11242e983f720f1019e0a380668bb718ec38f854d9a5638ea2a3c2950a8e00221fac5af0e5908862a683f50026045c266855b01ae1f5451084510ef6037411085959e961a6c3c1454d87ea1334679845d0b721f545018215202e08f4777454787261af2226c98f121a0b5449143f5822e0fd42ad8a2087eb113469784cd02ae05546c383f50fa911362668d2f00da28040ab811706761654089406780ce263a1fac117066a3abc22a8fc3159a0152110c01300d6133450182210faa3bbc2288f4a87ab03248e68f2484ff265c493901f13a1060618a83d506a61ff40c0877903421d3442d84d907aa1ddc3bc8f4b1682177c5e583f50231060649d87fd0302066c47c885704fe11342a38c3c889b1ff40c08f4b07aa1ddc652898f000a265c0cd88f906a225341aa877906a60fec30381f70c3a176c4c984b50d4e2dba13fc7fd033605f414d835107aa1ddc3bc83531e96001419d90c90722113413f854d0962128c7b685db0e09217626c81190a9d216e00289970e4e16b42d585af0302263c4c48fd902321da435a8a7f0a95215e0ee893b07aa216c7a583530eee1ff41ff81a110ae060463a85de90b7156c7188e6714c61a4c06e8aec8ffb0f543bc87770ffa16b42d585af0b6207dc08c8bcb0bcd215e00290ca89b725dc4ae90670ad200144b5402592ba211c46f8d27004a136a2ebcd9d11f2175c4934853899a2852427c9451a8625ba426c34b2369203e3e085f28fbb126c4bf40b392f625144788825121100ee01d87dc804b009401d80b28b8f00ec2e347f780760094561420b804a00ec105434180760d023efc03b18cd1f6e01d89c08faf00ec40740498076009402447d1804a00ec6d547cf807600946054371807600941b84107804a00ec08347cd804a00ec64447cb80762eea25bc025096d1f2601287ca8003009400047c5804a1f123e3c0250f911f0601287c08f87009401d89c68ee3009401d87de8ea300ec01287da8e6f009401d87ce80bb009401d805c8e0300ec3eb40418076010231ac03b0f99182601d87c68be700ec3e845f1807627222e5cd431191147e4a1885d127d13ee5f280b48567092408e8e49093623f41598c45212110d60168924873b28e423f8a0485e30b1c17882c2868b0b1c6a782c285e30e7406a42db95e224ea127c641086908ae5e9898283c718bc2d984fa818f05b406380f8804f1ed46308026835b289c28941758e920a0c7f340df835a06dc479403f849e08aa00fc7490ea21dc447b801f12fd00be3a4874f15922672015c8eb158a256a013caff001100960ba8877004e2d24437802703c6220c011817510ee009443584cd1b8e00fc28c802a804b009c349887f0d1221ec0128863005e1ebc44381e3110621bc0118ce2807f078c441806310ce05d443b85ab0c423402017c027004a218c014c69d14321a7c380402790de078c4418029068a078c441802302ea21dc178802f109e009c42b82d510b626fc0158866805f078c2f88882805300a4439402783c6220c0ba88770a36009a014c1e3110600944318a49136221fa012c02510ad009e15a8866804b078c441888f03c6220c01282e710ad00960ba8877005e))) (q (ReplayFast.packedGroup 6 0x906399852f1486449c103894509361104386870f169a2acc05a8d5712c6003430e8248824b0094386870f0e4e043409281cf0a5e17fc5a686a3016a359c3c6420792de1ccc4834125804a14bc092419d923e1ccc47e41698b061ccc6fe4125806200943ae87b9169a359c05a84cd0d1a02d4386870f0e6622843c840b18b96240202fc25d043a08c4350403187fa110401283270b56126c386870f0bbe3aac2f1869d0d1227a40a38ee5006202c427a89db00be1e02058c10d03362c1414c86ad061500c624d91270062330c33d40318b563aac4f4878a804b0374220904b0b5605a40588025107241e2012c0b101ba412c2d581690bbe1a4c4c98689131e3aac4f4869d14c6178c012894d12221cac08684cd0996066c0e7817d12d6257474b88f90d4600c427b8531062624f2058c0dd209616ac0b485df0d26264c344898f1d5627a434e8a630bc600944a68911124e02c4395810d099a132c0cd817b02fa25ac4ae88f90bfe1a8c01884f70a622082018c12501ba211c04e8bcd13b602ac19c88df127600c4416826b0fed02c606e904b0b5605a4220872d107202c20b4c0dd07fa412a012c0dd209616ac01284cb1a0102c62ef8eab0bc6298c4f4817f1cd1009606e904b0b5602c401283f7033a41e2012c16901ba02c48258a490b56177c7558acb14c61a244f4896b06b2263c27a84f7088e11143c0810d0f5e05e429884af048200920b4c0dd0162412c4ae8a49132616ac22081690bbe3aac531869d0d1227a45e68359131e435c3c082bd0f5e25ac038899682d316ac1fb84e520f102c682585ab124e05a41fe84db0bbe298c05580b082d3249c82584db0b5605a40ce8eab13d213dc29880b0833b25744bb8a4913260ffc2708a191cce1e044c78c390f5e265a0b4c927209616ac396819d02d205fc4da419d87ee43942ef84f50eea35e20b4c5ab0e5a02540ce84f507fe28640ce81690f06298c0b7813c833b15945318b4882d3136c058410989b613f2058c95d0e26237c69389fa813b123c1fe80dd10e6123c0ce86931326298c2b2827f01620bc44c4809d0eee181c2f1819b02fe05ec0be81691e820ce40848c97230105a606e848f033a1a24349887314c6159413f86070bc605a44cb80671cb2257434f8441057a2efc4b5416981ba21cc058848f033623e40be817b02fe0674349899314c6159413f82f1131202743bb8689131e049448888470c0e00143d7896b129a17fc30086a30f3605a4199813f127620b410342f18c22125c47c40b1833a02743bb848f14c6159406e88730d121a7c0868499000a25ac058893b05e237145468d2f124e0fdc27a80ab1cb2218a058c0dd10e6027424c87af129a06742478a630aca09fc34989930d12263c48886070e1a02c435186a5131217fc0d48551021a20447c69078840f3b1c3fb40b181ba21cc247819d0d12263c33787110e1e193c06e8873091e0674344898f093200144b5844314c6081c10280b089330374439899701ba123c0ce86890d2604344398993131e1104386860d16fd0bc6086812b0c720192103c98f0aca0f4c223884312d502c6247819d14c6049406e8873108e18d4344898f0412081c18a810d0aca1a7c22087150e2612643e382bd09ea25ac04d80ab0fee041c04380b111bd027624783fd091e067453185650ece123c0ce8a630aca09fc30385e301ba21cc04e8f4712761a7438984f709ea1cac08684cb0f02066c0bd8a190a621f3c52a831305e2265a13fc7270b5e16c42e98e68833b123c0ce86070efa1dfc4f482391c790676439848f0c0e037413f887f0b5626240ce89930c221c7c47c419d81ba21cc0ce827f12ee156c4b5877914922d9c4a68717132d0676303848f04fe27a40ce810d01ba21cc3bc87d50c0e27a40ce85531c7a16ac4c485af0e5204344bb85d5033e08b447c83390c22022c4c984f30a4614c4524851909b617c446f427f81ba21cc488848f0c0e09fc3c1833d1e960d441ff894d0bbe179c39385af0b62063c27a809b014e330446f427f891e181c220827f0b5a207c715427f81ba21cc247887f0b5616bc2d887270f0624ec303870f110613d42f38cff01ce08e43d787bb076e06845e0827e91070ff4247487f891e181c54a4499840a082424c471781ba21cc38b893a90e7123c30388730a5e376c69589a70eea1c7a43dd01d21f11f562ef872d07ee34ba193c4cd0ab6035c3ea854f15620c9c73345cb91fa172c48148778b1a002480587a490e7126c24788730cf5017e3d5805e90e7181c2478cd30a66126c1fe87bd01e61a1627b84f313d22dac08645858d0a1ef2247c60701ba1104825849b10e61f744b7887711e214bc3088b4d0eba1d8c4bd80b50f72161424780d91a3a21ec4aa84cb0a5921ee3878ab8891f126c43b86070a5e1d743dc8585169a02d443987dd11e218444bd876312de1c3401c8ab3061602b44b181df001a09242478bbe90ef181c439808d03be14bc8ab90b91ea62d3448f88d70f72213c05a48738c0e126c399890f120e185c471852f22ae42e40468b4d1d5223f446481df016a350c480486381ba2574410c8df1ab625da407c5b510711a662b1869907f2438a3e7c0dd129a0d944ae870f14de25da38bc70d001918364bb85670ad62df44b545fd8bfa185c68f45fd91ee18344c345f19722253227fc8d912ca) (q (ReplayFast.packedGroup 6 0x77c1df82f115aa09241b183610ace1a8c323809d0e2625ec46b851d0ffa313c7a987c307b23eb43f086eb08da112a193c20900fa02541df82f106ba126c012870d0e1e1e1c135836b033a0a545a389e906e60a642b5832712f638a43c643278e1a1c3c3998eec85e313844a2426b849240a41b284e081bb0824012832700fa09ac1d28095077e082424d8025013a1104389820706862b545438c8d088602d464e87a514ca1b6436b88550012130c65b81df05e2054433780dd0efa1ccc4f488c910ea08bc0ce866b1b921b948028c051045110e386870f0f1d0e9635186ab193a02d21a1c34300f909ae03e870d0e1e09ac1d2820900fa02545438ad5077e126c04e84410886111c41e8ed5026e175433685f18e4e36222eac33d04921c543878e74888f264475d44438d460bc21d2c07d012a0efc104849b004a1104389866f01ba1ccc464834315aa2a1c3be8207200627a41178669074a1b5c3cf839b020606740ef8da510e90e966d083a486871c34387826b8f5629ec05a40dd88da01f404a820909361c3438780dd0f5602d4714878e81bb24241df894511ae0b9441b866f0c8e2b543be8207049227a40b3834304521c04405867c812b082403e849b004a035c22187ab012a30941ae826b088e19bc2c1848f09320a648a782490ce219cc41b897b01ba25122c3c765012236cc24c8169033a16167ff8326888f09ac03e844304121eac24d8147013a0bc62478f5305e109ae012807d088602541048c2501ae011c1c5826a812b01f422187ab0412126c52b810310aa025469e8867071a393464f8c9d1afa09548564095841201f424d844300221264247808d028e027422382f10ce22512008c7ab020616242c3885501ae126c40c839704b6160c7268c9f239e0cdc19980110129160e3bf8c930ef9111e03e849b0412123c046816904de126410384430f56296c0a3809d04920bc48a78671067e335c4428d1c888701f410480b501ae126c012870d0e1e0a640f08206864f25ec399890a84d7077c1358206841301f424d802508821c3c1938209016a110c6ab8daf064e355c05a870d0e1e16b43448ad90cc911167778590888701f418dc08d09361ef42c2803884ff2c1460287bc841301f4102c7ab1bb506ce61287ab093621dc62480ca8207217c50d40dd8e1e040c73140878f5e00a203ec0dd209601f44b580251312211c22082091276021c102856513d2298c11481030365081606e8209127601f44b580870b06412c0128989108e08144c78103044a264c3528ec6841303748258205131e00944c485831af21eb44c98441013a1c345f58401116234bc13f83fd041227dc0d486a50f5e1c443968d2b11f23b8c49388c1072a0c4c298907509ed09fe104844101ba412c01289890b0635e43d68993013a1c34102898f17d610044588d2f13ee06a403e896b0e4e16c413f87831e960ffc27a8cff014e38fc4318c51124d09fe13f8a628413110406e904b004a26242c18d790f5a264c04e870d040a263c5f58401116227dc0d486a50f5e1c4410485b1075a23e47718927072a30ea104c0dd209635e43ba8779004a26242c187ad13260274102898f0d4a1c441fe83ad0bca23e44408ee3116a249a0d9c857131d021e06e858303661ebc4a6893b1222412c03e896b004a26241028087131d081606e904b0d120374825844110ad06ce06e893b0b062444825807d12d600944c4908d131e00a4043894c805300a44334087888a111c06e8847013a110438a87130e221c34387833f1cc60c6c1ae836306be0d8410482050c96249c3fb803b0bd617b404f8087080206a405788b1020f391416541038886111c04e87110e1a041408381030fee1adc0d9458381ba00944c4899700fa25ac220904b0baa17c42c145d581ba412c03e896b004a262434485d48be31a8c35a885b131d17564c78e9d12ed0eb631d85650759172e31d8e59146a0eb6531871e86870d0c1d645838e1a1c3c60b89768aa7161c41d4551899638620fbc5af21ba1e4a03ec0dd20961104266855b0a92159c2a780dd000a265c01281f713121c34387855109ea0ffc03e893b0aa61a243498d628aa7156c00289970e1a38c47d5812d129a475c60885ad0d6a263a03ec55b099a3ad403e4551899a156c2a79039025601f60c08a631c61009606e807d004a188482544e58e561ebc1c58afb171a142c64544e18e66240224cc90d0e6625f2120c395235e2a3203ec62b004900c6369866c804b0094018824100fa02c2247c90f0e661f72135c299033a160c6ad8733119105a6478873311c502c6103826b03be02c40ce81691b76035a058c1df040e06743d587b9016a02c4399884f11ad09ae52b808d14ba04963dc830a80fb0094092852d004a14cc3ae803104820494247807d04bb1dd4831883c80fb00940188241024a39442998b4d016a081c0ef856d04d6196403e844104ba123c386870f0cca1a8c192448f8a662d3405a820703be15b424d8e510e1a2eca178d0b50dd61ccc7d642bd8f0608fc4f4426b816a126c386870f04d50a66482873312c509ae2d9907281db03b44ad407d80de1cb403e8c9684bb156c5f64241804a449c24d8b2f007202b40128031224e049459782071486126c04e84410e1a0904487890111c614bc5a68ab3016a24140068249187a16cc0a390cd16f5) (ReplayFast.packedGroup 6 0x181c5a1891880571cc403183fd0bba3ab431d8633005501d63a480631a4e146403a8d2502e60a041fe8dc70c6613cc756807d0e5216c407980e515ed0a064758f8512a909c61758adc82e71d244ad807511d633d469240758e92349c28c82fd006e09c4317863b12ae255403a80c501fa05b40b94075850209c431d89550c8218bc4ab860700ea1d240318d270a32008c69282d7006e0bf4277856313d20a6414e8aba8533256c15e829912b21a945f586e9080212d46a342d792b63cb449f42998d220a6215ec95b0cde19c44ac82998b723e8c21b84091d4e416c004428184e219044ad863b12aa0a043a48d27006e0bf428c83f907de015414c80a71a4a070416f8d0b127d0a6617e80fb1dae0a7486e427185021d240318d270a3209c40e242818e92349c28c80ab009204d46fd41c5806e0bf40f38009038a07fc02a83f9087e121427742718e92349c01b82fd0a3205240628d2d01fa255c03e816d12aa05ce49f91d31a4901d63a48d27006e0bf428c8141126e05cc0f380750012094e062875483cf00dc17e81e700aa22441f781ff038243745ad41ff83fa08cc0ff41e787f212f421f4173838a07fc1388253140601dc16140758e9224dc28c8d27028200dc17e8075001231a40b940758a321d2469382fd006e24dc0c6800502da01d20c6cd8f196e16340a580fc80eb00dc17e855b134237642358cf90f7e0fe41f78a7d00aa029c274878280930bf467e40218042258c18f88ed03ce06344b48075128209bc0248967028e2f42024c31f00ea01243d5802115aa24142e68248846f0d741d2407580921784482818d12ce01d44b441e780420c7c1408969031b1fa4024c04912c102b617d8a6b06fe0ddc7ca40758042258c18f8b3511d9012605a831f11da00844b1874900921c742e48d9700ea126c1408905032a02b44b2909712362c9c3378c5d104e079a056cd970936172456a83bf0e1e0c7c0108363046e27a43ba8779042a1d6c1ce828503460af2024c74900ea01241df8967063e23b40108bdc8093008418f8941031a246c16b8299120a012401c80ad068a0c041b1c2950b66359464a8691039e087479443458dce0c7c476802112c6259c0a38f8a860302d454d8964815b1b9c18f88ed0042258c2b38d671aae30f45cf80ad0b76259485789668093250405a8533060221f44a8873f063e23b40108963032a20bc68c804912c90b5e18f88ed05c6241214cc0b50fce092418f88ed128209bc8d88904831b008414c831f016a0ab4476894105ae06343a0802112c60dac50489670b6609bc373834513d21a441d5833d157a389c10a875b0c7e0a1437682bc868b0c7c05a82ad11da250416b818d0e820dac4a0831f11da02d401089631412259c2d9826f0dce16a41d588d3067a14cc3c1910f0d1e02ac278872b021a18ac02f8abc846f1d2403a8021063e0a0448d88ed12c61c746cb8237120a25040ca826f184e0cf437e42378e9208da1a1c195142d0c7e1a28f53011a254418f896106862cbc182891b1a8625021a2c8d306120d0e3a48c5d19910c9e1f083268043376c01087b9128100866ed8021063f1eac05a427f980a01f20fbc5b10b5607da0c6c9650e7a1ac2010c31b093609fc4b285ab0c3e063435181470d161a24010418d84fe25944a8818d063e187c2d5896111a6350c48d84d12349063613f89650c3e254439f87871aae06342e4878c84ff241424d834311da209413f891a86871d241a1891b18ba33821a1c74900ea1aac3c38d571e3909a65058a2904d10c9e20a8c5885b72a1448d423792d601d46f08d1722f602d42468bc306ba0dfc48d8741077e34544b3417187d234ba069c06f00d61632014c7af0efe1e0419387af005205c475b80d30bc2263c3c0877f091a028c35082371c0a3a843d1838512761ebc75b80d302e23a843d1838b1eb200144b5895d098e26043b78a07122105c65448bb681a72a2c7928bb6805317843d787810efe05c41c680d300523c9477c8b9a80531ebc01487af0f021dfc2f08171131e26242d38385000a25ac4ae84c707160b6c859876f20961c92069c7af0f021dfc2f081710716249c002896b11be034c26d895d1a4e2fca069c7af0efe1e042f0832702e20e3c1c5838d1e4a3be42658517163a034c5798b5e82e324443d789fd091a05c44c083278aca298a0b8c9890cde16fc64f86a1046e0f3419381710606404a193d0c51c0a1e9a186c00521620ccc1868db8852f11fc75d87a28413286473342078e6238dc48680250e221c3c7798b4883bf38045fc8a3b0c4e1b2471040dd893614bc51f87b917b63d4c0ce848f093216140b4409d852e0d1204ace45019e2bda03ec3fd087610fc25086e507c63ab2012c209004a01f404a809d03be05a41df82f1040e0c9c3d58ad51b6609240ce8db711120372193c07d0936082401280b5064e0d0c4bd8e2908850d0e3998f1481671c3c0ce8ac70e6602ca0efc07d04120274299870f011a3b840ef87ab016a081c1938a6e81bb1ccc4bd409d80fa082424d848f00fa02541df86470412009404e871301ba0d7410382f1064e02d43d58c9d0f4a2b5435186d90ace092442a836106c6077c1a187331192242c28e87fd189e1f0c1ec8f530fc205a4225826f0cf21baa1a1c02500fa082404a80dd040e0c9c05a835d0f561e9464e86d910aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2052079c0a70816208a077c3bf0bc2132c0a28d75010a071c72c85ad0d12215c1fe8dc70aca27a403887790bca33543428abb064e08cc4408459086e3c1407980ef0dc63eec1e341c7a012412a0a2cff91c363f62099c0ab026505065fc84130b022e52017c3bf0c0e00c40fc83030a6200ba037c2f709a207247c840318bc20efc2d686891c56177c1ff83f714322e142558e67045a27a2017c0370c0e35d41df899f186e0164017843f19a210f41fc8411001201cc0b681c305be37b467e402f805e107c2088999216e2ad2017ccd50b66120c25280311966180a015d0f10bbd00063a4802b0a36000402481dd0f6209c4692400180921d24692802b0a361464693806f01ca25bc0ca8619005e0f4c398883302821c8c00085c508ee3f3a0a0c02b0a361d246928049005e1464693806f01ca25bc26783ef09e6026c0ca82eb149d0006391828f05223f3c0008fde80df00bc26783ef0a3234cc53e402f80de1edc3a48d2500920bac3988d270a32039401741218ac627a42ad8f4b02423572072c3fd0dde2d42038c56313d2156c1098a0480df1d24693806f014e1d2469380ab00923494015851b00e23e140f8896e80e30bac0ee85b10b6e3c2456e406f8e92349402482eb0e62146427b83fd005d012607285190e9200ac28d88ef00de349c038814507f201540558f11009222bc4b7897307d604cc692894305ce05cc2d0873109e204344ec89710c1630ba072c02b0a3614643a48d2711de01bc0a283f900e20154457896f015604cc692894305ce05cc0a089610a861cc40e380e51239071e457896f05fa01dc213819f9d2225c20a2c02b0a3614643a488ef00de22bc4b780711a4e00dc69284f7015601540cf8975028a342c4a1419f8c82130421f414580e21d24693802b0a3623bc037851909ee02ac02a804912e622bc4b78037004611ac52489750c2a05142438d49087e10043178beb12e105163a48a490056146c477806f0092008c3c18a4106a2393c7178d57175e24c2024c0710056146c28c874911de01bc69380370046051402484f708d613bc05583e300aa443c41e8641033e0d6c2f08d571531067e267810d043a28e4747847b033310746a440498056146c28c874911de01c469383f900aa02ac02481338606321a024c02b0a361d24693807107f2015467c896101561464477806f115e25bc692894305ce05cc341878316ca3d2c0998e4f126201246b08a6682e726c44ba41458e9201c4015851b0a3223bc03788af12de34943988d270c5e05141fc8055015613c408681e3038605ac1d88cfd12ea0b3430a8fe6828b16cc317803709ee13bc21f80ab021a0154887883d038611ec51c877d103e0d6c1e281fa80eb0bf486e82c680e300ac28d88ef0a321d240378d27006e01c4266893708d637641f780a700ea270c5f68d8f0a9101d6002804f00a620f42dd821316aa1df45c28e7f16321bec78640718e923494015851b00e2250c173851900de22bc4b78d27028a01d44b94145809e014c887883d067a08bc7a58a05218e043439d84f107de029a03ac7491a4a0b9c015851b12c2150c26387310b42014c01187251362431c2ca897480e300ac28d89610e9201bc027878506ae25d488789730f021ebc0388e4e80df00ac28d87491a4e01bc18182fd123a27a42ad89610a86131c1d6896f1a4a250c166807481cb393c6ab8ab680eb0a2c39880230e4a27144d8859d0b3e16842e0897512e225cc59986bf232224c2037c9e9028a14643a48d2700ea3494015851b04ee03944ba817312e201bc31d893712de06640f9891c83330d5c015851b12c225d413b8749033200b472741998f5e3432037c0371c6a01bc0f381da82e709dc0298037004618bc2bc81ff133224740d484ed05160b542ae40e5828a1d2469380370a32190407282bd017d0396015851b028a1d246938641215225bc01b80e5031e1ffc0d48d250e62008c4b8859f0c1633144b8896f176a108a0a2c5190e92349c03a80371a4a1cc4015851b12860b9c76b84e309da27a40a2864101ca108c0cf819912de2aec206828112e1051602990f1133103de7a58a8c81cb190413c820080eb02ac09a8cfc80571d24693851900ea349448c82d5005603944758731005d0396072814501ed056e11081e2828b026c0b940f792320b5401589550e6203dc748895681ef018c27889e90c5e00dc48c82d50056255401180f703fe0c0c49f814512b609e40fd823b045a39044ac815b0d461b1c5fd895e82b71c1420f8602828b07cc48c40f787de0b54015895500c60a640e381c30c5e00dc15e80bf001224fc6ca80f702b6051404c8d2f166e24b20b9c91905aa00ac4aa8173053326c44ad417392320a644ab8173006e0fbc1fc8063053a015413c82a709e2029c7aa81c30b6e050a153c3f912320a2c16a829d00aa0a644ab8953005605cc4aa869b0ab62544153893f115a0cf45b38378857b104425f843c854f02fc25f8e8c853b02ac2b28dfa85330b5401589550503182c56e417385aa1cc414c40e592320a2c16a802b12aa1cc403184f3013605cc072828105331904317895b1376255a140c037084622441f288db0dc9039648c828b05aa00ac4aa806309e6026c0b9803709de34cc0728423087e22442428055098609e45a1860b12ae103470a8aba82e71cc415388ea81cb) (q (ReplayFast.packedGroup 6 0x844b5892f067e0b9c39883a90e9e33dc7f3851911a6132c146802112d61cc4152809b1a52258c2e6860b056a2592131c02112d6101c4a841ed94da27bc1cd41098536440206ac0d503da0a7c08441ed8c420ff41038dcf1612103413181ed0065042610383fd03de16ac23089e90a9a042426891b684d339c44ed833884c703541fe86210b562a5458d8839093e42da103c6210b560ff45848df102fe16ac084c72d01ab0ff4183868501aa34ac1fe84610c422c2451185ab0c02100426584c50a3214bc7ac81091b9e14bc31085ab152a34ac06a86890bae14c428c874f040e1cc40438262821304244ae40d58c4216ac54a86930e5609a418386210b5634ac1fe84611612288c64c84cb021a2a54191837d0a5e0c4c1c382cb01aa01ac34484e5095d0df61fe868486470c1c1fe85310d090c1e69583fd08c218845848a231d2e16ac54a84df060e0ff434b86f70156383a183c4df1a560ff431085ab152a0e9434e803913310ace000874e850f0cfc15042698c4216ac49e83fd08c2188458481c9144507be2d88496833b043427784f107f202a402a40f395aa156c0798d2f0d89017602e837c824b14c428c88cb00be249c55788fc81c312dc2cd40718b6609a202fc0711252038402f87ab0a5e1d84185807112520494490849b033a247c07088e50bc2453467241b3899206ca038c1250936249448e878700e20494490819d123e0384472805f023a14bc23588fd06162c9c3b1866f0645067602f80e10072056e24d87bc824b038402f8d19024a1272070c19d00be232c48e808d12321474070862d0dce45f46bd8f530a5e1eac47e8929050e056c48d82b30b66078c0368b77090607bc30042b39ea61eac49480e100be232c48e808d22fa23f4143815b12361dac65386e710f241ca0adc15b01ad0a1e6bb892881e7156c07987770df1067624d892481c324746d4808d1af63d4c32182cd00be232c48c851d1242126c3d5892901c210d448d40e1893614bc02f80d715663764235845b01363acc01a80e080bf23f40ce805f0eb235ec0ce805f0eb22c14143805f8a66017c3b14287833a1d64472891f093624943d5891d0a66314c4908b270cde362c6b68020833b14cc3b2875d11ca23f431e8bf1123e35c456a8bf10eca370c2bf891480e3362c48d405f8a661d7403883cd00bd01c62ad82b280bf23f418488e50a661d7424d8b4d1252247c6b8892500be01c435186ab124216cc2ff81830ccd01c6299875d093623f418488e5169a247c6b8805f123601c440085330eba1de419e830911ca23f40ca82cd0aa2026c15040718a662d3448d88fd0612239424d891f1ae2249448e878300e204340ce8d8b0f0601c408685b3076506762998b4d11fa0c1c48b830911ca126c48f8d71124a185c0ce826f050e329c37885b3010a12d4396824919a234ba02fc777033a14cc5a683070612097434787270e56132c0868287194e017c0428914879b14cc5a689290936249448e83cd0d121a7c53189e9124602ac6378c3912310f3629983cc856714cc26684f1000a035c12e86f9014e064c15942878936249448e875d0ec62d343dc83091252245c47e88e5180609241f2828700410f966c58924879b2a541fe86ee81cb14c4072439f98f62bea106c3cd127600144b587b713d208d411c839f14be2624507898f0b4e08345388a6d1e4a25747d384c710d60f664888773140e2602106ca5f216614e4493894d204e23e43fa820c873f27a411c822f046a1edc2b283cd000a0f941cf83d90d82111c78283e7161d0f961cd83e38e0e27ba1ecc98f0f6e14e41cf83d90012357c0ab8a4b07c60f9443581c687cb26242d390b3122224ec1468005190a25aa1f1c00512d61314263895d0a4614421ecc92706ba244436787030c82189c47c8e0913110f366498af8878b0e641cb80090d9a1a0c4f784a90cd20c843bf42b194961b1c52f8a61095a0e6a0fac41303e906de0db836705610f06681800887771b6442a43b189ea026c51243a594c602ac342439d83ce0454004438f8fe21b5426a41d98a463b9a0ebc1d703b2350412f8c76871324e419c43798e8e14021bbc85110a9012e36d86dd1afe0e6c0048c8b1ee6135402583890a2d0d161cd832797ee106c26a86050a2d0c7e729893e815b3bfc05a400380060d44056430392f623cc8d38986819b1acc0664301892a1d4440242ff8b6630f216bca7f1be90af622f866884af1d145ce418384ae060a153c59f1dc50a760bd81d485330e5463b42798dba295c42a85f716d109c603583990d7903b60768974846704b451341f192e205144ab40258e22009432641bb8f9206ea0a2c56d0ad202d4002802081f71e943d086cd1a6d03e61c78ae081e713342ad910f02223ad473d8852818f41e47fc402f9aea132c293825d0bc20efc0178f6d06a227a42b1855b00e208540638d2f014e205419983c101df0eec07c40c78a4e132c1f7840b0b7203cc77e8fa3088a137421b402f8a4e03bc26583bf005e24ec47f8731018e102c4de82ff1229031e6ba84cb0a4e097406380ab014e01c40a240c78a4e0efc49d87311aea132c12e84f10aca01c440a8fe7059a0bac063904d11cd03ce20a8cba81df03bc1818037026620f40a2807101e616e4053881501f505168878e93143103ce2b180711f4603cc77e80fb07de) (ReplayFast.packedGroup 6 0xf4010835d0006049c6ab80b5194e2bba0a9c0b5194e0c9200ac399072e0052079c03d06ba03cc08682b90b66008424d8127082903ce697810d057203cc331833915aa3d2c3bc847d1dc903ce07981278f562b52079c0f3021a0ae469783bf0006122c84f89e9024e00240a99005015220f488783210cd1049e12c90fb105219a2079c10d057216cc1df8003011e0e6424d8da081431494712408f987e3b2201ec4cd032603ca001c003007a156c1b9403d81ae000e0018395052a00f404787ab193a105c4f48ad50962098c1a982030029023e01e8295024100f600183950f56327420b808f15aa09e436d8ea1196e322c3bd40038006069c5978021093600f40a380b5081a0a540938c95000616d40d3803d021a14940678a1b0a261dec0504003824e069c14a8c95021a000c24d8b2f0a5e068c129804f047e16f46aa887d06c508fe1a98691042a08fc43d8284834f0a540938c950b560c6c582852f0c6e09fa093c49b004202d43b58295034e27cc6b384cb01aa102410e8b3b024e2a82204c49b1b5e02d20d3c49b004202d43b581a7007a3da40a38d670996163c24d8408834f126c01080b50ed6069c0468f871aae110a0d3c43b052a0484001849b016a008408491770ad611144a3897b088e23ca084c109229245d40d344478936261c0a38f8b1309111624d8021016a1dac39e8442821316ec0844443a28a358a21dc021016a1dac14a81cf030e1cb46b384cb1f0e451424d80b50ed636ba21ac49b0bfa1f744bd861111e1106e2598008824f049c37144178f562c5a093c391024d105605a876b1f79023e3d58b87011d10365df918a80071ee4001438987120cca1b1c0d7011e355c7c3849b0b921d246b1837c811f126c3d5808e807b00f41b14409828e1d241be8bbf165e436a1f4c899135e0f162de8c948303159c7a383c506fa15ac010818101ae359c5408ab08303159c26d818109a61e0c42c854a878b0ecc3d5894c870b092449d437d816a265a133c72f0e9e000429082b511c1094e4f4819c83cf1aa413340218042241201fc5bb15210086010896b007e2504173873112c2101c67b8fe712a2234c0f388ed056a172c12943118a4634a2186c81514b1006e237801a85df1e0c19e873a85b716bc44e427181a644320f9c7ad1b0107a656a877503d107ae3c181e9955206be10a89e882af1b043d683c50f4500fe186896505b606bc4a8832312da10240f9827102ae00fc4e6891b150a24bc6e786230296055c03685ab06460d446788d2f083200cc8bc8e2b03d207ac1e3403f85b607cc138814b02ae05441868965035e2544191802112d624143988023010a24bc1a88eef10da33c401f872b1a5e0c4420c887084e30c344b282db035e2544191859108362e8a0f9c30d12ca0b6c0d78951064600844b5890512c607cc4b487bb04e21644177827d0c52340a138c7bb061a259416d81af12a20c8c4b6840902ae052c1be827d1c0a0f3c1a882f704e10df6010896b120a0bbe7c288ec83e700844b589050e6207cc17788ec83e7258c010896b061a259416d81af12a20c8c4b68409120a0df44b3838503e6246a1bec021195e25aa191ceb710a906be16d830d12ca00844b589050e62258427c851b0b1606bc19142db861a2594010896b120a0f944b6840d12a20b6c1be82eb11da0c344b2801d1b2e2584537835d09a22ee21bec30d07d2259216dc30d12ca0b6c1be440d861a259416d802112d62414398840d0e9d00fe1e583c70f7600fa204c30d12ca159c1f28d57081210361868965120a00844b582cd05aa0bac176891b11da234c0e480c915ce26dc26a8f7b0a2d0fa6010896b120a1cc41f44409804225ac4828731061a25942b383e985b61d3a1f2c7af1d6e2a2420b43858b66072468483871772001c72280d11eee3e62191c7e512350c365248969004225ac30789050e620f94186832312350c36010896b120a1cc45248bf512d1020652483510bc21ebc1c280810efe27a42b1856504620c321f3c7af0743324462583a087cb00844b583cd800227521d9c7af17010e7e298819c804f1ed40138acf10a9009e3da8eb9004d0c8e010896b0e6225847f38cf705d6234c45188ec853f00844b5806312c20c8c14f8a49073e250214fc02112d6132c000829e82431594090429f804225ac4b48fb113aa0a7a1cfc40712090df648d802112d60ecc010896b05aa241216dc02112d62fe4000427185b624ba131c15104e106be010896b035e0ddc00083b3035e0ddc166826311da07240aa837d128105561c587af103605541cf4263804225ac1758904835f06bc5ff8940835f098c010896b233a0a547ab86db001228bc00081af11820b341d9c3230e9d06be010896b052a3d5c8ce86db001228bc00086c712d20e5439a81c9039e23b435e861b029a06bc162419d821a15dc0ce439d87d631021c1c63b1a210e06053831286fb00844b582e712090da60ca8e6c86470084224896a84c7098c482426184c2055c2588008860f0e041c1425392c6182c4b241e7804225ac309861912ca03544b141c580023ec2037c5310266094c1838037038a079c39384cf0996120c037841c860f14c4320839c84a705b4129425b81721f2a119c3690f85049e14a825b04be2d8419982330595038609380e084c7098c4b0429f969e03544b2426384c6))) (q (ReplayFast.packedGroup 6 0x2cbc0af4089811e126c3a4873d06fa06b404487190e1a02840d180390f7a03cc48087ab18d6442a079c0a10a5217a424d80030492132c0d180390f7a10d43d58c6b1d0215946aa8e4507d213cc1f581b301e624220d9c5c3229e19c431288f4835b458405041a38142449c128842b17a9023e050831b01420234047849b0006092405a876d010a123c1358a7a811f028404685e9086a132c29282ad0936000c3d58db318d61d8474085651aaa39141f484f307d6023c24d8003210e0922047c49b028e000c124808f0f2a23c40b489e081e7251419f830e811f023c48089091f162432047c08f067e189418740a1965e0282060c2f1171102860608db30f5606cc0608db301e6126c00180a1049103ce0018249063e1eac04285cf05e103060d9849b0006092401c82e901822404474894b051a068c3d580f305e2251459a8195170622a20d1c03901e606ba060c1b30936000c12480c11216068c05a900f1615068e06088c90936243c47181b304de00fc2d4888506ba0cf43d58a871849030601f81f1028a00e40d98003049206b4002802103461dcc26380f311e623c43a180c0835b126c0018249016a3e1c70641a3807206cc24d8003049203cc0d181ad007e000c00a824883e3126c01f80030492240c468893f11d600544ad41af800606bc12441b396da000c1248207035f06bc4818223127d06be0018249016a1db401f81450e7e02141358790835b18944bf41a38c4a235a0a9c0050041053e28786a70a2504be39f8003049200fc0a28b98807f250c09788ef007e126c0a780d90cf5053e001814f0491012e1bb804b068a1ea20a7c96f0c4a241a097c08d165e000c1248943007e017c16c82930cba30a201fc8d5217200fa050c0b50eda0d947de403f81421eac46a803f1c0e25c2050c90711de126c56089430006092460180b4807f23542f48003217244d44d4403d8f5633ea00ac33f1bc5004600187ab0365000e01e80a1000600fc0088f67002a172424d80d71bc204bc0a380b51aae2d6201ec0a1000600f401f80151292251c24d914312950286297800300be00f401f80111ece005406b80211d5224fc28f8943029e0c2405088ce829f005401e80111d5200fc4a389490a3e1d843d584fa815b05f4430403d815a1d2401e87e906f9028628e80a0815b02b43a4803d1bd60df2056c015007e02b463185bf000600447b385c900be053c06b80212316453c2638dfe829f00fc05685fd002a051c0a78c630006017c0a98ee311ed054e00a80ad029e0044001805f195a23ac2df85c901ae00844718169098e0a2c12b414f815a00fc00a89850936051c8aa8749029e0df4002803f12e200444ab80030a5e0b7427f414f807e00440f88015093617246d740ad807e1d2401e837d015a08144bd40ad8e9200f41be87e90e9200f4056837c81e714bc31b807c815b001400880150006017c3d58d791c3a25f47ff8f5311e1004624d80f3002a051c046831b007e000c02f8435029e00444a382a711d1004618d8015011a45dc06b80210006017c056831b002a00420a7c31b002a023401f800300be25f44bf88f11ffe25ea079c525011a0c6c01f801501ae20c41a8917b025e345c4f483a3193e132c11880f31aaa0e241e24127854e25fa079c4cb000634bc58e8cca807f035401f40a1816e301a01fc49b16da005406b803f028e172400184d7016900fe00a803f01ae008201fcb250006017c05a8741002a051c01f85c9182e45da047c559129100fe8be8003002a172424d80d7011a051c24e87ab02a500f624d80150b92051c001882b00bd0056001803d0d46028400a84cd024e0a7a00ac03d002a00fc69782b90cbe0ccc649819301e600fc04782b8807f068c0c9803f0042028401e86a30006049e093814e834703cc6a68331002a068c15b883c834703cc1f784f509de04ac675414f816a329c6ab8c1881e700f400a80f30caa20a419b40f3802a00f410d8d4d01e6053c76c83f3034e01520a7c015007a086c07989af0a66053a01fc03f13e1053e56a89eb0ef227a410a833681e714bc00a803d01e6086a050c03d002a132c0c980a1029e019410d414f8996149407940a1829e132c0c9803d002a068c02a80a1035a06bc10dcd2f177a0ae20d7c1a300aa0fcc4f48ee4835b022c6a685b908a62b6a0d3c7291a5e0f7480b41a3802a132c292814f06a6067610a8333066e1ca4697901713e20f840d6414f8996149401e80150caa393419b814f107905c62058170829f013c15b815c81e70fbc699403d802a31dc01e821501e614bc0ce40f3835e00f2047c08b0be100fe10d8215044243ac50180090952398442e8331178d00f600a8c77007a00fc6a6808b067500fe01f803d002a31dc08687291a5e19b41ee84ef0a6626bc7388dc0807f005415b808f107a3d2c554403d807e00f4047c48d08fe19a201ec015007e0adc01e403f802a31dc0868d88807b3c1400a80550e522d1a00ac003002a0cb4197814f1a9a00f408c808b192a01941df808f0be2049c41e856309160af201ec3bf002a0cbc0c984cd065a35342dd814f0006023c69c8127091500561ae8003007a008400a8193043a132c079803f1d1e1a8c7e380b5194e1dac3cb40f3802a20a469f4015807a000c1df80f31a9a16e419581a30746023c33683e108b22da400a85908347) (q (ReplayFast.packedGroup 6 0x4502046c901059a09646cf8ba90a62063482f8907071e051c6d2827b01ea071c04640f581ea04d213dc38f054d06363208037071e06340f6413597ca243207ac683006e19042d68e2b0d0209ec0cd83f11e96195c86e8783014a04d407a42a789120a7e011914083ff0724268857903fe211465842979206449448342938c52072415f8a8f0e52109a142c0e507fa14c46958d330d2d09e639485b703a216d413c42838b5e16c4067427f81922de213cc0cf0595017e7f3805f0e9d000e0018e4284d7000c1c0426780060f62106c0030419098e001844c84b3000c29c42578006175a0e3c003038d07e600181f8818f000c06342518006136a124c0030c1900a60018028847f000c1ea423780062f2201dc003007508d600190448457000c115422f80060a0a051c0030145088e00189f68443000c8de421b800643b2103c00321650816001909c83fb000c7e641f180063fe20dac0031fb106ce0018fca835f000c7f841ad80062cfa0d1c003187505ae0018ff482d3000c7ac415f80063e9a0adc0031ed901fe001807e82af000c528414980060aa20a3c0031a4905160018d268277000c6cc412f80060c4a093c00311f104760018976822b000c423410780062532081c0030f7d03f6001898e81e7000c49340df8006264a06ec00312b9035e00189108183000c46f40b580062622059c003130102c600186448143000c4cf408f926a2dc4499408d8e9e2d2c17389088113100c420407d833e25ba036c40f08160e6c083406b9652233202fc60b2209001636081570f5a1a0c5968b67000a0d5c14b8a18800b1eb4596868302ae1b04002813b06b608d411783e31e0a16e45878f30809b000c493865112b9011e00189cf129900fe01b8033071e045401f804d0382011c68980fd1b9201b40b58f0d0982195a023c0c5008d013601b81fd059239ac0cd80478e1632e486e403f822a00dc0a4870b1a2612fc44882c1087a0f6c0fe819b21b900f6298807c8067072426885ab127900ae4bc837d1fce364430582671315006639880ab14c61e0c27685dd0055004619183e480070064019803d002200fc05a852f000609241df808d063628fc06e8fb9010900fe00887b91bd100f60088c1b0a5e00444018011077e28fc7548bc4806714bc00888030f6632f46ed80331206256c4758955166a0efc4ac40338a5e00443d9875d0c0e12746ed8cbd147a017c401804d028e0c0c019812711ed00ce297801110061ecc65e8ddb093a0134181803302d223c447a8671073a14bc00887b3197a376c4788a3d00be200c023849d009a0c0c3a2814709961d743038d3309e633a45eb40338a5e004451e805f10061ecc65e8ddb093a01341818f89028e1d743038ee2803300640088c1b0022200c297803305f6017c182801112ea25c44778fff077e25ca019ca470021006600c80110a5e28fa00cc1450022023c001824900be1d1c00c80470065006602f84f90022000c1248749007a00e4401852f023a0efc3dc815b148e1274166803f06ba0dd400c403f8042017c0018249052613e470e8d8d0ba2356c4638b3511ad00f66d480108067300405a4019984a0df2008c011007e01ac49f80b3119e1474044805f016e1d1c28f800304921d24542837d000a2ff401040118022006406c80c08033004403580030492022402f835f22350046044805f007a0b3c0018249067e006401f874901420df4002802106be004463881450e8e2d5c2638a75006602cc46c81b50c861f5c28c8b4c8067004432c874901420df4008862d00060924044805f06be00f4167874714ea06a40028021098e00fc638808f169a14641bc84010066180405887d8818301ac46880b3a1720042050c08900be000c124835f014201ac00880032172446a050c089025d02461d688ae811f000c12487490ee61db4047403d80d6240c0448011007e1d2401e837d000a42e46c6403d8112017c03589030e8e12240018e22802301ac00881af0006092400880b5011201ac02f803f0eae024401e802081230e9c06b403d800609240448011016a01ac653800d007d00465b68011093601ac00182490112001470e890b128e421456888f28023022402f87450bd2000c124800500421dcc24d806b18e21eac00884c910ee04fc0658db70d4600f48a9888911d623c440e81a3190202e40da80df0f9620fa01ec745127e03044a24011800a01ac044803d002101ae001808900be126c12480a101e6294c081835f22a6057c52d830b012201ac48583ed11e501ae04480f30142294c0018db70112017c29484cb014203cc0af8a5b061626ac035813114a6040c52b9153000609240598c71067e068c0578a590856337c31841a38e8a2d120afc7ab0141040e044805f01e623a448082d10936252c4a38611063625147048237054d03ce050878716b902ce04680a10a522d340508553000a022424d80030c5618dc3d58a5b02060c2c42a85870db246ac5438c9d161e393480140a18112017c24d8003049202d43a0808d010a028431586370165028600182490112017c05a8741011a0214265849b14ba0c2c18d852d0165023e010800506f9022605080f30096023c044803f000609244858947067e068c46c816705ca2cbc55240f38112000c05a80f320d6068c0018f8281e710cc050408f8112028424d8091130e) (ReplayFast.packedGroup 6 0x31541cb842d025a31ca0e5c3790f060cf41918f4b0396093e10780c0843716dc2da80a6841f14c453b41ed8b6e40520e5c10706fa072c1ae820503cb0de4191829b052a047407e80dd224a02d461e85b70b6a0464069c6bd01a60e5a0e5c0d71a1e0472082c10703620df408e856b039604141b6811a82cb132c61e8513019e0f7c6a3824f007104160e58105070a04740d8837d0ad603f43b4816509221e340d981b503e2132c61e821b0b6a16dc13c8113001105960e5816483a72f9405a4165823a06c41be856b020e03f433b86750ce207940e9816503da0dbc39b8807023a12ec2cc41ed823a2f3c1be41d38ad6041c08a81d283cb15ac08381150aae074e30487c306de046a0e5c105070a06c41be80fd0cee19d4338800303a604740838a671dfe03740e580f283a70df435d811d0ad6041c3b4811506de1e243e685f30aae059418085988397132c0dfcf931879041608e81b106fa15ac08380fd0ed219d408a8365001a046c38d86b90d76192418b831d068204143e141b18b7e027433787ad14922c041068b6481870e6c36d8377064d027607e80df0ce202ca049c09d01260b1a019c3771d361ea474f8a2f0011009e019802701ae00fc0d890f10185060e0c181d30cce19b4009868f09520efa061c0330362009c06b803f056606fc48480330362009c06b803f1202104c06b874f13ce146415480c311c506fe06a8032836303540e34185807e1d3a01ac555006902360a985530536148c1cd82530f521a4442a9051041e0efc2dc86668067009c06b808d0066071c48480d71d22242a0a3c7ad0bb207b2019c03301931a4c437406d8bbe179431d8880806b155c3e84033804e035c01f8211006600043a940338066084406b80271202243c0a381850072238c01a803f121607940d481b111fa032403685130a2a13540e58854830b009c06b803f006e0aa43a940338422035c013803f15ae00ca0a3c21101ae009c01f8ad68067054c10880d7004e0ff401f803309f23f9c3a983190aa60a6c66a86f3077d00ce10880d7004e0ff401980011f4900ce31d8999087e12144574027810e06140a383e701ae0f040198027121e0614154814705ce08446e68133006e242c4dd82cd05ba1464011890d1a6243345f5840105ea351c6a4830d00aa06fc16f42f5804e035c1e08033121e0614154814705ce08447f042e7856a0354164c1f91b99061606b83c1004e243c4ea8fb11216035415c40fb98620022013c3c101ae009c48480fb0e9e3f9c56482a9028e182c47182b5121503ee01387b50066035c166832904ae09f401b864115fa44cc7908db504720f22013c3c101ae18cc013800101f606143a740338066243c1e080d7059200047d8874f0c0e061401982e7121d0b260198027121d00ce1c586e70782035c01982f505723ec41e78fe68067035c00080d70dce0f047d882c90c0e186c10882b9059a00cc47142f581ae0e2c37383c105ea242c1088fb113760f3e15482cd17aa032444f82c48783021c0e342c981ae1d4c04382b8830b035c01f80d3059a1ed40c2832904ae09f407c83c0830b1ed4069838b07d2163465b814b05920b141e7818504fa297c0ea43e987161ed436687a287c716dc0e7893c87bb1bac23986f080b71db402d42b18f5a0ac2182c5b506090f6629b8590801f14dc00743d58a6e11921e2c53708c50efe29b845e874f14dc233411f8a6e047a1d1c5370b1500862a78020873b152401043978a96008208cc1190041043e0878020871f158401043898a8200821c0c5450041042e0858020822304440104117822e00821bdc53f00410de62ad802086e7114401043638abe00821adc58100410d1622d8020866315f4010432f88ba0082196c45500410cae26c8020864b134c0104323899a0082190c6e701410c7e3058c42819b0dec066405b82d2016a02cc3c300b10c6e3958aa2862707f48394311811e0e1212dc0bb04b505060a08dee84830a54120430f899e3552185c38b171901a603480b2861307f465441b78e8a06da07dc7b501f501d67228074860b1c9c46d4303821a2aea17dca8301690bce3a285f485e318ec64d40bf8c5e02fa174c1fd171d076627c81d8826714c409942e78f6a2bea16ec4cb13550b6676a89fc85a31b2450e42cf8c7642a2160c5b3234107fe17e81fe857f132c188429b8ac63a4a090c29b02410af665180f28573444406b42b79e860372154ce5f01ad0a9e80c80b285273fbc1be427ba0be0df2130cd3b016508464d680d681eb0844093403f9b3e0964166808d05ce0bb4467803f128e03d40c641ff81921b5426a8260831b00dc31781fe81eb09646cf808d05ce00fc4a381c905da233c01182cd14f218a414989bf0d8e1b2c28f905f14222a9c735403f811a0b9c17688cf0e62367c12c838f000243046cf8259011a0b9c17688cf071e000439891311b3e096404682e705da233c166838f00022d2c4a28531007d02366cf8259059a240417988c904f600044818489031a03d401b8135054e02345d442a789a218bc72a81ff22da278a046c08d225d09ee48082f31192367c1c7825884c3072472a82c90e52391420c8f9904c2145a0c6cd9f04b207245d4890105e6232427c8001011a243c4ea8135a0120246298809081eb096417382f3119203141668f7905920b9c01182590726)))) (q (q (ReplayFast.packedGroup 6 0x964078817b020a0a9c490891d005e13b48a6831e820b05ec08280f30652095c01b8259059a18ec1788c2103b614ac10b88910431076e07980f110ca248447e8731079905ee06a80f30652095c15a80f9800203c4432809901f1041607980fb8652095c099825881f3360c15340f181e60ca412b828504b2095c0798329059a19043ff803704fa08040bd8f2b206603c205fc7ff0c8209f412f81db0d9202fa078c7ff006e09f4320820102f61b9c1d48de507720f4403c8f6f02da1b2a04cc0f30652095c01b8259059a026413e86410ffe1ed407c8afd040230740bd8f0b0d2640ca063cc3701f5026612c80f30652093c0b7886504ae23f404c82bd0a62178413180c701d600044d240eb8f5e0b7414d8273071a3bd2063c0f300460f944908beb08022694609800081331ebc0b78153006e0b3c31d83b305e2298c02a83fb018e121421f843919ba1c9c39485af01e203ac58681050131093e07981530046095c12c82cd0a62085c057824f00020adc43c8c06849f0b7414d8273071a28641e341ef82220082054c03d0152093c07bc2eb01e902a606a80b501fa0b1c1be403d81aa0ff4695863b0b9600f41d6814509de153404d80a91012178c34e8e71031e276c07b81ef01fa035c06080dd04a209c41d9837d0ed236ba138c10704e2054c2638287070a2a344fd812484e3040c3c0424f828a29ca0f7c0f701aa172c01e814514e608e207bc0d50b9600f41d680f7007e0ecc04e890b121a0a5c489409d828a1cc404e40f781aa172c01e83ad01fa02d406b80c101ba04741728107076644941be40a9875a15342e5803d03de1ca42d780a919fe298c3be878301ee093c06b80c105ca0b4c08380f3076e2f02127c2cd065200fc1db82c481ef0eb40f7854d0b5e02a45318783067a18ec1fe85e7031e026c06a85cb007a051407b82a1047308443a940f7875a07bc2a685af0152298c695863b07fa0ec406b409d813a0bea073c0fd01be09445bf40ad974e03ca04ec2ed13aa237201ec63b01aa00dc01e409382320e5a02dc351140e0e12003c1c9000d010616980c0802b0f843f5400f81fa19bc04e80b300820df40a98271016a169c12780df0d4a021c08383fd001e03cc02d85af002a14c4377405b87fa02d4404822f1dc6049a00ac11d018200542b183ad1ab6049c06e85a9057e0d741af83851ce2109200ac11d1cb20b7a007c3fd010e003c31d838303de0eb42ed880900b6179c3c1839f1ce21ca467f80e708ea0e54056833a801f0ff40438127012a005429886ef0d0a035c2f2809b0156055c0c780931c8a003c39684e32239024e0438107002604343968295050e0e1200ac251010e041c08e80c1028a059c00a801305b6068411c89e50f0500560608127010e041c72280f70126035c00a838481ef39140608127010e041c5f4826b09ea035c0978563002a2bdc1c284e701ed09ae722826b212502561fe84cb0a462fa46998303025e0c3c04a43038a462f54205830286331e0c18bc0e709e908fe11f8df8849f093c04e804106fa021c059430d82be09e663280dc849f01041be809d016608963d68225041a3022019c0c3006505fe1928295187a2a5c13c90fb0a8e06c42078f7e82933d1c3bf83631e95031e2d88c7e80b716bc66340418082027405980fd0ed21e1c08e866f00b60d446bc87830f760de409080670ad6043406381b51ac5031e08e856b0f0e16ac61e81f10f19016e04e80b30cde03f40208149049e02d46e7806701661da417a8385023a15ac05985ab0f061df41ab8a1907fe177c2f286230342288c009817f018e132c647805a818f1e1c063878c85eb373c06f85ab070a0c8c3c18a1907fe13d40d7837320f22f7c079424f8292010404e80b30cde0c34191878314320ffc27a824f064603f406c82f4861b047474e80fc8603449406e42f59ce235ac1cb4149813a02cc07e80d5029202d20f2c1f103660be45ea8df91ef6272a0a4c3791d3a0472020c0fd023a041c02082710291072e2658df28083035c083811d013a02cc3378301070a01040f28d0e80830c041c2809d01660bd4083811d02ce04540e5804083cb1e1c08e80fd06ba081406a80b51d3a0de40f28f4c8603041c716811c85eb041c08e87870dce040c6bc8e2d0709052605a8b2317ca0dac0a44271813a0354059404186920d2c02041cb8cde11a423984791e961e0c343837883370e3c0e5417d98220e12049c10d1e9e004c0bd819b025e024a007c153072a09c4396810d1e9e04840bd817d0f060b2c19d8355018a003a138c5ab0b5e16c486e82c505960bf40ea825f04e10106020880d0cfd0b7e6ad80dc858f09445f242a9864639c427a83f7023216c461e427982320dec1fa41cb86c601520d8c35b06620022080c77f0efa0d8c50c409d8b7e02745248100823f0e1c588410582a2047a080c5bf01fa06c41be809d0cde041c08281cb070a0d940808b23016904061be8107070a0d941bc832301fa1da408e8101035e04b427782a9072e09e415dc5271ce10aa61be856709520aa4365858d0012149c2848507061228dc0e88a61057604bc16342a986fa041c1c28365023a0d6c13cca6f01b906be1ce902f004104b66de8c5f21160e5a080c37d020e0e141b283790f060cf419180fd09ea13c40968021020206bc1918249070a0d941de412d9b7a) (q (ReplayFast.packedGroup 6 0x5ee72383be825b0c8c09684f082db130c66a86d70cd105765df878d0ad6254a0adc0211b7a0e5a082c781020a1e0a096c323035e04b42774151899614ea09ec7ef070904e65f180b480cb2c1c032412b8a223514287410f8aa6080c6d888551b464202082ca7d020503b6156804081c7000411540db86ce08ca052c6a1014902fe07e8beb0169029602a89e909e204dc3c140758b1221542a9852320a20eec820825280b71b3c3d687b70e05014e524856300a6021c34e837d02b6380c07e805b05e9014e52480df0ac6071c03a815306460df40f2805301fa2dfc128824908fa072a029c05300a2443c41e85b306a2029203ac56300a2016c07e813b221e20f42f083b707860d441be81e502d60e1403a87f301e501d60ee85b30bd2014c03f8a451a4601d202dca4901be158c02d84cb0396004423e837d03ca09245bf405b9492037c06e8251017e016c0e3808718720df202dc0d70c8e036c05980a300b5036e2b180870d3a0ffc071815b02d502fe0b481e505f20c2c1c58bff02aa1ebc394872b1c8a1e8c2fd8da680b7131c3b780df16fe0df402d80288087010c05a40bb8ada2a7200ac02318560c8c1bc80bb002a28641a8853d0f2229bc2b3839d072e11f419684ef09ea0aec06d4015985602ec1bc878700461e0c00a879102360ef405f870f0a7a03b4709898d01aa327c8c78615020a0c1c19881c4820b0de43c18323020a0e040878f011a5e048e1f7880e821f008c3c8870f04623fec0ae41058042198419b40ed86f21e0c191910f0d1e04440f784a9065e0c1c21240159856159c2b6801481b703b468a8958802b0de43c18323072e0e7400a910f0d220d14197865302160444095810f02ba002429e84f50a7610842188fbd039a180a00ac4810882008c00a80db204203545fc8f6b01da45fc4ac40db8ed2048c4ac40bf98560de41918783072e1e1c011879102360ef4387853d0222298c887918f203e263430a8bf9038902ee1bc83230f0e008c0818781067a02ec2b387910e4214f401f8dad170e1cec2c940bb8efa1e0411e839d072e287c883409988fe0f5203cc32d0cd501260888049196a0462024c32f0b721992021c56b05e5010612b82590092010c02080bf0f7601e2024c04304b202ec50c87830272010412b803704b20b344f48277009208b4082862f2265012612c82570082010c43381f1052604cc09c82a70176012404c82cd01b605b409e859d0b3e028c7828b93016904f6024825904ae0104021811d10ce0a4c1bc856b0ed607c409c81c70132035c145827901be0ad40178e7c81b704741bc856b0ed627a413b80da81e304f472380f0827b1ca42dc8119067104e612c80bb1432012412b80410086047416682cf005201540f8816f0f060e3c09c8cfd19b2146429580af17fa037205dc05300a2095c09e862f0a6a0104024856304ae04f415a825904a218bc05d87af03e20a4c028803701be01648878b7f04c504f62b1825901761ebc0f882930092095c020811d006e037c05a813d0ace15ac128852b064a0e7466a847d065a10fc21b82630c0e430a09ec0490ac6096405d80430f5e056c11a4135950a0e12082c9dd220502ee2b180430ef9029605d832d043e00841ce8151014903c610a9017060e0e2485840e38b56303205dc5b30da6038a048cfb1005e0002024c0490c0e096452480bb0aca024205dc60700860964524878306b20242024c2591492095c02081dd026a3ec4024804104ae026416a80271226010c12c82b5005e0a6c48582631f560de474e89068123026416a804104ae096410882b90b560b3c1fd4043859a096412b80410122010c13e80ba81b703c43c840bb806e1904790823b0401010604c83290082035a052c00901b60b0201dc0bb017200ea04fc1150ea200ec04f85f28087041412c8043014a0a6c50c8028814b010c0a980a504c61dbc08280910146026406b828b038e03fe06e816918c9029612c85e1008707c4149810501be035c04882a7038e19bc04c8259014a010c07f826300ce028c07dc5c30dd62dfc61985c51656193c8bf82450322082a052c10501f6037a021c7690eda1dac07e8385107a010c0b7838f014903ee12b809106420ad412881f1052609645bf80fb01f9041643280ff04c6095c04c82d5004e244c0118091054e34545bf82af09120ad4650890a81ff095c12c80fb826620f2052c1111a7e04f419580a5065e008207cc76917be1e340c083848123026412b80f901ae0b4c04880c081f303ec53140f186ba0dd41e3834f0709038e1a28664818f1a8c7824099813205ec4904099813203cc078886504b203cc47e873114320a6c1e6409981320fac07180f30652095c06382b5124203c443282590c1e14ac01b8023005e0a6c13184c317162faa04cc0f101e60ca40638259013205bc07c80fe81c703cc1948257018e02642958037081e041421b84a30a2a038c77e410581e203cc19480c704b202640b780f907d603fe01781ac81f30ca42958257006e0964167863b05e2015421f848503b1031e12c80f3065202640b7816d04ae00dc16680f9059e18ec1788055018e076a07cc0f901e5026607980f110ca23f4398817b12420f3412b8259059a03fc71f89e920ae0d7407980f110ca02641498329004609640178d1504c503fe16680f30652095c01b852b01fe) (ReplayFast.packedGroup 6 0x15a02ec01b099600ac0de8153006a03f43b780a3001e09440f980df0166043409080130e56131401381c700ba10446d883a7001201f40e78c8b11823a54062814d1dbe3d5c58b8241025e109443488170bee01fe3bb8cdb03f501f60b480ac80bb01745b9862f00f9017606e816901e6204c60385c3024e02dc1f5862f0846030201ac01b0996083a00dc02b00360a6c2918553006a3d2c6d8819304a6013c348819c806b0a6c7a585530a4607cc0a980a5078a043c69783ef02e1006e01581f3004e071c10781070166037401a801b0a32051402e815f016a0284047859f15aa09740ee877913d2158c0908215116a05b4079807f03d60ccc35181a71dc617bc824812680ff0a2c083835d1b620e6463e8b391c8e04c409380af0b72029c214405d8056083c08380dd006a006c0a281f301be02cc01381c7037a0174045807f02d20a541ca872d031a16dc2da81270686068a03fc15301fa1dbc0518c64806b07cc01381c7059a0104172807711820a541ca872d018217a43a181870a62023c5a382528037083c128802b03e6037c06e811d0166041c08a8315004e054c3c381c700fe057c05a80a10b3e023c0448c070ae202bc00d80f3052a0e54569824b05960b140d481d505fa17b406086af02ce15d401a85968037131c27e84030ae2301c2cf81150fbe06dc12d80db03221fec00d8fce8113054c0f980df022a0a24145828f052203cc1ca824b168e27a41cf80c102ce02243e087f90036058c23885c6811f02cc05a859f0142054c26380df01fa02fc3b784030e4a03f406f8b35001e0454145828f05221f143f6822303ce06e203fc1f301be02cc0838027038e17a40de805d01fa028c045808f052a30f41ca85b70b6a1af483682cb03520da403f408f82a61dbc07f408b81fa0a24145872d01e616dc2da83950d7a41b4696807d966a049a02ec07d13da284a01ac03500ba0eba03ec1bd02a601f417f86d10b66091c598818280fb284c39a8d2f024611646d84077804e0b3402082e300fe2302015c1c7005602640e380770646132c082813c80ef026403b8107070a04743b6836500fa022c2b587910612046c0da86a3011d022e03e852300ee041c04c838506ca1db41bc812d0116159c3c88309022e06d2045c3791c7e0fbc29184f1025a0a6c5fc8397036a3ed40458bcd021630442dd8213018d01f603b810701320e140d9820a80ef026401f820f00ee01f414f80cf128a1dac011878d06121a8c0478281128d033e04c820f00ee01f43b5803f0046071c3c8878d06122b8c81486a3011e3a4449a408f94762fe42098e1b1f2603445ba8b3107b2033c01c8f8e80fb00fc0e385670ad62fe403e4077841e148c01f809906f204b403b853d0eda35cc047407782b2083c01180990362159c1bc8e3f07de148c278812d0f220c241ae8bd900ee045c125850d1f2e09aa0acc20f06f238fc1f7852309e20264096829b007e2fe41cb8fb51ce2022c5e6810b1bea16ec1098f050d460ba418841179426391419781228133026426581170132132c0d98d67021a0c8c3b59145038e02646b3810501fa074c0e380991ace132c082810706461dac55b80f3021a04840098727039e05641688627074e17fc34c8f4b0de9056610180dc820b132c01f82b28133071c04c802a817b008405e409982ca047404c829b1e96041456a802102061dac2b58d730d0606d4089c7910f1a0d7435181ea820b02640b2811d020e03f405e856b0ed22adc5f280f3037e02d205ec52306f204140ad409982ca06cc128809900420e8c56a81030d0600843b587910f1a45141ae82050d460a540f58b471e960d543bc839f02b2094a04cc16501fa1da412880dd03660474083824d0f221e342b78ab706ba0814351800300ce1ae43b88295187a16d42db87e301a6020c08983a3017a14640a28131020a080486e8305013218c421781d0817b29a457a8401015e02f453082c501b204ba0b2c21902ca15ac107829b1e96148c3b5802318561e341ae86a302ee07a408281cc82ef0a6c7a5852302ee0a5461e83330316094c027819f0b7a1b84187419f9ab228ea0bbc29b17de0c4c0ef8a3b181e16d4452842482cb083c10c802302ee159c14d8f4b0a461dac3c8878d22c60d7414a8c3d066633c40c583d904a6103c251821517aa0594717417792de083c01f81c717f2067a0acc3f9098205dc0ac84f484330de40108105041e148c0adce3f02b613c2107c03f038e0aca082c531041e13c47a580ab0209034e010837904323d2c1aa83f9041e13d4738889901a508661bc810502220cd2010c37915aa040c341878300423d2a015c27b0056260a10bc625024d011612580450e5907b62878511083207b440a411792260df44a78979080e257a024ce71135e1092010c32d0042012408b86c2830b071c0c241d1852a30f42db811321ba0b2c0e885f90835082e1288ae2827b041c1be813d01b9080e0d98202831b0bf40c641db8c0e07e417e83e2826f13bc1f783f9026e39c40ed42038ae61dac5df914500cd080610d8c3c82b31e0c1aa8f4b1ce213ac7458b6122a2113c004839302b107960508fe683bb2b54107825d1e99076e7a58d2f014a3ac43c141cd8ed604dc2788dfb1ade043209bce71035e04dc1a9889904a506be8878d3f035b013c129415b9ce2056a0c0c0410e9d))) (q (ReplayFast.packedGroup 6 0xb2c062812e802f000c0048005020e035c11280190d1216b41fe806d0cce30fc846880901aa32fc36c829d0f36063c351812702ae04fc01080f3002e0e1419f804501ba057c06f826f045e02d45588be91c8a06841e982291ba60a842f581ab04860f74202809e8043037c404812704de03541fe822f0271006606a80b501be003c07e803d1aa2049a001c00500061a2484685ad16a2040a001c009000a03540da837d020e03f4001817d0012001406a80b506fa04746bc81030d26352c072886b0e5200841804013858e03f2004c005007e002401387310026035406489471376252a009c009004e1cc401f800507fa035406480130d1216b40ba4013800a002406480d50026009c398803f007a00cc00c82bf013602546388e1f20fa24d2019c03d01aa1cc458a40198012009c01f800c8027002401f8005002607cc06a86890b5a0ff41178add004d005e14a8edf0595004e0048027002e004c0198005001207cc01e8d79004e00fc01a85650ac61de40068027057e148c2a98db10032012201ac00501aa0ff40048027007e1e0c17789a709ea0d541458531024a22644d7826a806700140048d79004e00fc3ba81d9001900ae1fe85310749005e002800903e6035401389751e5a25c2009c40700c5002601f8023000a00240238901129e004c49580170b960032009c009128624040028d7902061a4c0728cf7119d0026011800500261a4c004873100560ff45a880e510d61c9c18c83ad010a01ac498402b801200140098693007e2d44072886b0e520034010c2bf0536172c44082688037008c0ae400d800229ca004c0231226241c00488ff001a002400280130d260de4191878307fa0c5c4354009800a004c349890712260024011801b0ed615ac5a885ad145a1e3200dc00500261a4c004890b12260c8c010890d16a202f4394915d01a5004e004803f0046001411b8103211a35e401e80130e62005c58f8d6880271a5401f8907121e08444858ac7121a23fc47183650b522aac5f088c9068e0002004c0d5000b071c0158153004e004c01980b3070a1dcc1468005016a167c004801b028e0c3200dc033000a0024015802700260e140598153038e00d400d80458996092c291808d0776305461f401b816a167c00d4035806600140508009016602d42cf802b004e004c1c28153038e003c07e8b27024e006c265823f0536148c052804f061e39144ff85bd11320aac279401b851a1dcc18640098066001405a802b004e004c1c2811d0166054c0e3804101e6081c01a80a10036011406e91ab0011011605a8385040e167c3b98dca806b02cc2cf8027070a0a340a981c70f5a2c041068b6518b605443b98278803703f4007810706be02cc05a833f022a028406f86a502c20eac426849309721f42002c02b004e00cc083800500820b8c172812701820ac40c640058056004c01983850166041c013801b0b3a1c6405185a50b46001436880df006a012c5698057032a2b44736835d03521cd41238e950089015e36883b5024d00d61c28027067e001406f805d0bd2045407991ab1dba1c2464081bb0172020c06e84cb0069006e01580270066041c0098385067e047405980570f5a297c580835d041a343c5b280c118b6154400d82b1042d015e019802b004e004c0e380df00b6015a022c0450e560b2a02dc107070a0cfc06f805d0096016a02ec3611d05016e059828d020e0cfc15181970c4a049c152825101be04740b08115031a03040a2816701c1015e019811d0056009c0838013070a0cfc0a980f306be3b7468780c1024e0ad41c280dd02d2131c1334033805600cc01f81c70566015c0a381e480af00ac0e38027002600fc02b82b300662514499833f12f6008c3ce891f201a23c438483ab1fce01a405782650c0e028416e8a5900b61eb463c841f0395002626581530536148c2a9805d077e094c348807520a214446cd800880bb154c0a9829b077e148c26585bb0e5a062418d866d0802377a02bc20f006600fc01584cb038e1d3c7f3822700be146430380a10f5a2c0416e8e870d9e09d453e870280a301145d24035942616cc3688153031201ec782866d00a2129c1df4033807e00ac0e3820f099600cc02b80350e9e071c173826080af00ac3d68a5f0d8e2a2c065806103e900d60c2803f038e05cc29089b105ce2372019c03306ee030c72287a9083235fc28b401b8f5a297c52584c91dd5004e015815303e6006c39584cb021a004c0908057043a00d408a81070166037406f825100ee057c05a807d01e6017403f8519028a00dc044883d221e28e47478f4b19aa0662044c12106aa04a4055874d1da610a203fc17919ce20d412d8c0680ef009c2f486d100ee31dc4fa8db10732129c0f182470686049a03ec21d002607cc1ca8299116a3f0c61f86d71e9620a40a6841d07f228e416582c519aa070409780b11ba9017609081d70211015e00d84cb005607cc01381c7006a041c06e805702be023a02bc02b02a600d407e876f0146006c265810d002613140f98027038e06f402b860703f21e641d3807d0c0e1c9c08681f303f2070c3008799001236c4090801309961cac0ed8c8b0fa609042858edf084a212458b886900fd015e00d84cb005606f401a80a3001e02cc086872b0e4e07cc01381c700ba051440981270c5e070c01b85c50286) (q (ReplayFast.packedGroup 6 0x132c000800501fa001c1bc852309e204dc096400780020df408e8ce301bd001600280070022000c265802f0e722fa455881a11c8a013c4d782be8023000407981f1000e0df408e800b0ad604d4000837d023a001c005856b0ed6000c344800d86a2044a003c007038e00140008003099600bc01c801b02d606d42d990790832148c14d8f8f0986351a003c00106fa00140e381f102d6000407980b3024e037c00184cb005e148c02e909701690016000837d023a037c0018033005e01940f8805b016a1aac0028bb106f10016001829b1432000405981c701be38fc3c183eb1aa500060038001010e000a000c005000e000400680030f5e0e2c3d190c517fe3a8425886df04aa219c64f811f05362862002c007004e00f407b81f9000900060038027007a03dc00183c10022000400f403d800e003401ac00317fe1ebc1c587a3096200c401a90c50dbe3a8413f82731cf24044686403580061ebc17b838b17fe1e8c2588c6b195630fc6908cb702960b641628bc10796212c335847f143100c600182f717fe00440e48154800b001c00180270f5e0e84002402b80061ebc3178070801b001c001800d014201041e08fe6802b000c2f08867193e1ebc291829b02561a8442a80eb1afa222a006c041000e009c00180110019001e00a8007132a244c07b87311a09005600e802b002a001c4c1891300063e1447d88a301c500ae00389131d1225e200dc047000500567eb800780360054003832306f2395a005c379000600cc7338a1907fe0cb4005401b8ed6005400380030062243c398804501ee35a4034802b0dfe035480f801a8057001c07b8069002a14c406a802b07fa3e6c377822e8063008c01e8035002a011401880230006021401f80f701ea23fc6e886ff000100f60038003002a00c417c804503ee008c34487391102199c351803c8063008c0208031006a00fe00a800701aa00ac1fe85310dde05d2018c045002a001c001802f0062000422b403d8ed61e3404b815c806b1cc401a401d806600f200ac0150096015c0038023007e014429e8061203e29fc1bc8323072e39c427a83f7003a39142e9872c80a30de400182a910d900fe02580070046014406a803e80a3012c00388d5120e1cc4176803d158a23ba025c00700061a242d680330e722204025807906f20822025c0070d1216b401987391102199c35180230ed6305c00380330096014202bc057002901a600180310c0e2b744874057808a3614003805700d2000406a80a9047101a6003806906f20762034c06100ae01140118035007e1cc448e88ef133625c2030c0d5000d015e0228007000600c430380570002268a02bc0070b5a1a2472c83fd057e0a6c42b83790aca01b44d7817a80a3241c66788ee808b011401e8006808b001c019c5ad0d12202200ec003073a1e0c23e8a18800f001c4bf890f2376000c0038033003a25fc39788a300020114317806e803b001c00ac8dd12ea33dc48740078066008c00181c7002a001c028897d00ae24cc042801d12f6228c1e6401d85f2071c0e4801d0c0e134401b81db0349015e01186ff05c101460038015038e00cc011861500a21db4042801d203e071401186d509aa478c28c82d680a3185400a81c70066000c028805711fe03dc4d840518c2a001c0018033002a0be40e38023003a407c02886950f1a277c2b3906106ba14ac57240518c2a00540e380610065007601181ff00021d2a003c033002a071c0118051003a24cc04289330eda25bc00181c7005e00044aa89d512f6001c1ae80ba803b00540e38033000601ac050801d03f101460e380690029001e0018bb90392001c3958e451cd63ddc0288ba523520f6c4f480e880d7000c37f8001155901a630a80910005018600180578dfe071200ac01504c2235c5578908808f21b47388056802b005402589b0802b071c4d88069008e0184019806306ba0052034c615038e07142818032808f000404e804680cb000c26580630a46092c1c38253081e013c1878bd880c7000c17b8523149a29140d6830e80a31cac2d9805080c3235448382ed1361015e14a800310da0dfc1a88ccd168e04344f48065221d00ce0318061123e00cc49980570046071c0208085137625ec15a8f6b150900ce019806380ae0104110897f0e5e30b405082b5056500ce031806100ae071c02080330591012629381ec806725f43b4918f01b20124001897d06a2008c1bc83230f0614c427783ef1a5e00ca024cfe700360124050406380ae01040e38003005e0aca030c0411361005e1bc801680bf018400bc00306a2017c8878017065501860018351071e0d8c41e8055042a09dc72d80f080bf000c1a88783221e07bc19783450cb634bc1838f0080bb16cc4eb872d0832053a02bc05704c201044d888dd0a4225d202dc62f0b66050202bc1c70301012e86c80f480930ad446b404793aa242a022c0a11f6100ce5bf8d150ace0d741ce834d225500261928be9052a30f42d78283023200cc00481b107222ba2019c0330ef205fa01fc76b03c100d64868ce3120d00ce7a38149071e298a010c02d016900662d9862f03921d7a00bc1111a7d00261958092800b008c0008a2a80070014004810701ae000c11283fd01aa0064344908d0b5a32fc0368809031e199c0938c3f0db21e6c0ab829d004203cc00b872b0586) (ReplayFast.packedGroup 5 0x40018005010e03540da40058002008c06b80b3000e049c00481b3002a07e4002800f1ced002600380010046049c00a80df00061ebc59a813a8003001c0018001024e035c00487af010e292400c813a8013000408e800901e60df400980110d12002c2b5800d02690046009800106fa047400480f300060ea407e801101be019c5bf80f90ad60de2008c01b0022373c0218384802700041be80d7001203cc0038003038e02cc009826d1aea037c002816b01ba09441a880170ed6131c066801f001a20f43488775003a14640a28253035e02ac0b78ccd1da603ba00ec5a30b4a0072006c0170ed60034001401d81ba1dac2bd801c803f005c3b58ba68027000406b8007024e02cc07e80150025006e00187bb0d26160a00cc0b300272cd406f4001800629240004009800629240098003010e004c000811d01be0df400c80fd00360374671800106fa03f43b4800f00ce001c004802502d5006e000837d003200ac07e401980020df400980df000a03740058e030041004e0008007024e07e40598013038e035c0ca8019001e028c2e240198bc2000a009c00101ae02cc003812701be004c59a80fc8027071c000800702d6000c1a8837f199a0a545a3801b0a62094a003c007002605a40d9803102bd004e00a80030002004c00c808706f900660098007000200cc00c80fc8027000400f8013006a0df200cc02b01b9004e0008019016a001c00980070002037406f8019016a1aac128802d00be2ebc1c2401f800202cc00c80b50b3e028400380dd022a037c00180f3003e003c07e86a5004e0df40a9876f01ae010414581c717d6170c040840508060e143ed8b6306e21fec1eb40278002006405a801f01fa001c163401f8002000c00f85e106f9007e3c38001003202d400380dd01be0944016805f046900660008007003e00d41be80e7003e000c17b8018803f001c0008251023a0374001801f06fa054c01484c71432014c0a2804c803f000400f80fd023a001c01380dc80570474013cc3901bd007e317800101e60474001802b06fa35d400f803700a614c40998059133220f402a83ef04ee396c03981e2803f001c06e8145018202dc00f801701da375c1c2401f800e2bd406e401d80762bd200aca490005001e0018a49000d004600187bb02021a6c53e819b1605001e0018007010e001c2658014800f0074000837d0006001c0fe85050369001e000837d000a03f43b48003000e141445190d300c5001e00080b3038e0014051837d01fa1da4033800f01ae037c0798007014203ea003c00101e6132c00280fd06fa037c0038b7f17be159c0248384800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176713 : (runProg 6 (evenMask 217) (s2176713,get4 s2176713 0) p2176713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h64 h90 h100 h106 h112 h122 h123 h125 h126 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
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
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2176713 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1003,Z1746,(R Z2644 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3972,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,(R u70 Z1941 70),Z2780⟩,⟨⟨Z580,(R Z4050 u90 90),Z580,Z580⟩,Z1411,(R Z2194 u171 171),Z2906⟩,⟨⟨(R u65 Z828 65),Z4150,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1562,Z2421,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3907 u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),(R u100 Z1827 100),(R u100 Z2676 100)⟩,⟨⟨Z433,Z3990,Z433,Z433⟩,(R Z1290 u154 154),(R u71 Z1991 71),Z2802⟩,⟨⟨(R Z631 u69 69),Z4071,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1456,Z2242,(R u57 Z2925 57)⟩,⟨(R Z892 u90 90),Z1582,(R u57 Z2493 57),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3930,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,Z1852,(R u100 Z2692 100)⟩,⟨⟨Z503,Z4010,Z503,Z503⟩,Z1365,(R u100 Z2049 100),Z2834⟩,⟨⟨(R u7 Z703 7),Z4093,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1483,Z2311,(R u57 Z3012 57)⟩,⟨Z926,Z1623,Z2545,Z3317⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3952,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),(R Z1901 u69 69),Z2742⟩,⟨⟨(R Z553 u140 140),Z4031,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1385,(R u106 Z2148 106),Z2856⟩,⟨⟨Z749,(R Z4132 u112 112),Z749,Z749⟩,Z1536,(R u126 Z2365 126),(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z974 u148 148),(R u65 Z1679 65),(R Z2589 u122 122),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,(R u100 Z1773 100),Z2648⟩,⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1216,(R u70 Z1949 70),(R u126 Z2784 126)⟩,⟨⟨Z609,(R Z4056 u90 90),Z609,Z609⟩,Z1421,Z2203,Z2910⟩,⟨⟨(R u65 Z835 65),Z4155,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1566,Z2427,Z3229⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3912,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,(R u100 Z1833 100),Z2680⟩,⟨⟨(R u106 Z454 106),Z3998,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1294 u154 154),(R u71 Z1999 71),Z2810⟩,⟨⟨(R u70 Z661 70),Z4076,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,(R u100 Z2257 100),(R u121 Z2943 121)⟩,⟨Z898,Z1587,(R u57 Z2503 57),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3934,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1127 7),(R Z1874 u5 5),Z2704⟩,⟨⟨Z510,(R Z4016 u90 90),Z510,Z510⟩,(R Z1373 u123 123),(R u57 Z2080 57),Z2838⟩,⟨⟨(R u71 Z720 71),Z4097,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1492,(R Z2323 u125 125),Z3052⟩,⟨Z933,Z1635,(R Z2565 u178 178),Z3321⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3960,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1174,Z1905,(R Z2750 u125 125)⟩,⟨⟨Z557,Z4035,Z557,Z557⟩,Z1389,(R u106 Z2156 106),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z760,Z4136,Z760,Z760⟩,Z1540,Z2383,(R u57 Z3116 57)⟩,⟨Z978,Z1687,Z2594,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,(R u100 Z1778 100),Z2654⟩,⟨⟨(R u65 Z408 65),Z3982,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1226 57),Z1958,(R u126 Z2788 126)⟩,⟨⟨Z616,(R Z4060 u90 90),Z616,Z616⟩,(R Z1425 u90 90),(R Z2219 u123 123),(R u57 Z2916 57)⟩,⟨⟨Z854,Z4161,Z854,Z854⟩,Z1571,(R Z2432 u112 112),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1093 70),(R u100 Z1839 100),Z2684⟩,⟨⟨Z475,Z4002,Z475,Z475⟩,(R Z1344 u155 155),(R u71 Z2004 71),Z2814⟩,⟨⟨(R u70 Z670 70),(R Z4082 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,(R u106 (R u100 Z2264 100) 106),(R u57 Z2950 57)⟩,⟨Z907,(R (R Z1613 u64 64) u160 160),(R u121 Z2523 121),Z3295⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3944,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),Z1883,(R Z2723 u181 181)⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,Z1377,(R u121 (R u106 Z2100 106) 121),Z2843⟩,⟨⟨(R u71 Z727 71),Z4123,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1511 126),(R Z2328 u125 125),(R Z3076 u188 188)⟩,⟨Z942,Z1639,Z2571,Z3372⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3964 u112 112),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1190,(R u6 Z1920 6),Z2754⟩,⟨⟨Z566,Z4041,Z566,Z566⟩,Z1393,(R (R u106 Z2166 106) u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z787 u112 112),(R Z4141 u112 112),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1545,Z2393,(R u57 Z3123 57)⟩,⟨Z986,(R u100 Z1722 100),(R Z2619 u179 179),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3902,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,Z1786,Z2662⟩,⟨⟨Z417,Z3986,Z417,Z417⟩,(R u121 Z1258 121),(R u7 Z1971 7),(R u126 Z2793 126)⟩,⟨⟨Z625,Z4067,Z625,Z625⟩,(R Z1451 u157 157),Z2223,(R u57 Z2920 57)⟩,⟨Z872,Z1576,(R (R Z2459 u64 64) u176 176),Z3245⟩⟩,⟨⟨⟨Z188,Z3926,Z188,Z188⟩,(R u70 Z1100 70),(R u100 Z1848 100),Z2688⟩,⟨⟨Z490,Z4006,Z490,Z490⟩,Z1350,Z2025,Z2820⟩,⟨⟨(R u70 Z677 70),Z4086,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),Z2304,(R u57 Z3002 57)⟩,⟨Z919,Z1619,(R u121 Z2531 121),(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3948 u90 90),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1150 71),Z1890,Z2733⟩,⟨⟨Z527,Z4026,Z527,Z527⟩,Z1381,(R u121 Z2107 121),Z2847⟩,⟨⟨Z735,Z4127,Z735,Z735⟩,(R u126 Z1523 126),(R u106 Z2360 106),Z3096⟩,⟨Z949,(R u1 Z1653 1),Z2580,Z3380⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3968,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1202,(R u6 Z1925 6),Z2765⟩,⟨⟨Z576,Z4045,Z576,Z576⟩,Z1407,Z2170,Z2890⟩,⟨⟨Z792,(R Z4146 u112 112),Z792,Z792⟩,Z1550,Z2398,(R u126 Z3200 126)⟩,⟨Z999,(R u106 (R u100 Z1730 100) 106),Z2636,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,Z1760,(R Z2645 u123 123)⟩,⟨⟨Z368,Z3973,Z368,Z368⟩,Z1213,(R u70 Z1944 70),(R u126 Z2781 126)⟩,⟨⟨Z590,(R Z4053 u90 90),Z590,Z590⟩,Z1418,(R Z2195 u171 171),Z2907⟩,⟨⟨(R u65 Z830 65),Z4152,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,Z2422,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3908 u90 90),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1054 u69 69),(R u100 Z1828 100),Z2677⟩,⟨⟨(R Z443 u42 42),Z3995,(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1291 u154 154),(R u71 Z1993 71),Z2806⟩,⟨⟨(R Z632 u69 69),Z4072,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1457,(R u106 (R u100 Z2251 100) 106),(R u57 Z2927 57)⟩,⟨(R Z895 u90 90),Z1583,(R u57 Z2496 57),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3931,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),Z1860,(R u100 Z2693 100)⟩,⟨⟨Z504,Z4013,Z504,Z504⟩,(R Z1370 u123 123),(R Z2061 u112 112),Z2835⟩,⟨⟨(R Z709 u143 143),(R Z4094 u112 112),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1484,Z2315,(R u57 Z3013 57)⟩,⟨Z928,Z1626,(R Z2562 u178 178),Z3318⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3953,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,(R Z1902 u69 69),Z2745⟩,⟨⟨Z554,(R Z4032 u90 90),Z554,Z554⟩,Z1386,(R u106 Z2150 106),Z2857⟩,⟨⟨Z752,Z4133,Z752,Z752⟩,Z1537,(R u126 (R u106 Z2372 106) 126),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z975 u148 148),(R u65 Z1681 65),(R Z2591 u122 122),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1025 u5 5),(R u100 Z1774 100),Z2649⟩,⟨⟨(R u65 Z399 65),Z3979,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),(R u70 Z1950 70),Z2785⟩,⟨⟨Z610,(R Z4057 u90 90),Z610,Z610⟩,(R Z1422 u90 90),Z2209,Z2911⟩,⟨⟨(R u65 Z837 65),Z4157,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1567,(R Z2429 u112 112),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),(R u100 Z1835 100),(R u100 Z2681 100)⟩,⟨⟨(R u106 Z460 106),(R Z3999 u112 112),(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1295 u154 154),(R u71 Z2000 71),Z2811⟩,⟨⟨(R u70 Z664 70),Z4077,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,(R u100 Z2258 100),(R u121 Z2944 121)⟩,⟨Z902,(R (R Z1609 u64 64) u160 160),(R u121 Z2516 121),(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3938,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1129 7),(R Z1875 u5 5),Z2716⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R Z1374 u123 123),(R u121 (R u106 Z2093 106) 121),Z2839⟩,⟨⟨(R u71 Z721 71),Z4098,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1493,(R Z2325 u125 125),(R (R Z3073 u64 64) u188 188)⟩,⟨Z935,Z1636,(R Z2567 u178 178),Z3325⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3961,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,(R u6 Z1912 6),(R Z2751 u125 125)⟩,⟨⟨Z560,Z4038,Z560,Z560⟩,Z1390,(R u106 Z2158 106),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z766,Z4137,Z766,Z766⟩,Z1541,Z2385,(R u57 Z3117 57)⟩,⟨Z979,Z1693,(R Z2615 u179 179),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,(R u100 Z1780 100),Z2656⟩,⟨⟨(R u65 Z409 65),(R Z3983 u90 90),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1229 57),(R u7 Z1965 7),(R u126 Z2790 126)⟩,⟨⟨Z618,(R Z4062 u90 90),Z618,Z618⟩,(R Z1427 u90 90),(R Z2220 u123 123),(R u57 Z2917 57)⟩,⟨⟨Z856,Z4162,Z856,Z856⟩,Z1572,(R Z2433 u112 112),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3923 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1095 70),(R u100 Z1841 100),(R u100 Z2685 100)⟩,⟨⟨Z478,Z4003,Z478,Z478⟩,(R Z1345 u155 155),Z2005,Z2815⟩,⟨⟨(R u70 Z673 70),Z4083,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),(R u106 Z2265 106),(R u57 Z2955 57)⟩,⟨Z911,Z1614,(R u121 Z2525 121),Z3297⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3945,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),Z1884,Z2729⟩,⟨⟨Z521,Z4023,Z521,Z521⟩,Z1378,(R u121 Z2102 121),Z2844⟩,⟨⟨(R u71 Z729 71),(R Z4124 u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1516 126),Z2329,(R (R Z3077 u64 64) u188 188)⟩,⟨Z945,Z1640,Z2573,Z3373⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3965,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1194,(R u6 Z1921 6),Z2757⟩,⟨⟨Z567,Z4042,Z567,Z567⟩,Z1394,(R (R u106 Z2167 106) u122 122),Z2886⟩,⟨⟨(R Z789 u112 112),(R Z4142 u112 112),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1546,Z2394,(R u57 Z3124 57)⟩,⟨Z988,(R u106 Z1724 106),(R Z2620 u179 179),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,Z1789,Z2665⟩,⟨⟨Z421,Z3987,Z421,Z421⟩,(R u121 Z1260 121),(R u7 Z1973 7),(R u126 Z2794 126)⟩,⟨⟨(R Z627 u69 69),Z4068,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u157 157),Z2229,(R u57 Z2922 57)⟩,⟨Z875,Z1578,(R (R Z2460 u64 64) u176 176),Z3246⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3927,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),(R u100 Z1849 100),(R u100 Z2689 100)⟩,⟨⟨Z493,Z4007,Z493,Z493⟩,Z1359,(R Z2034 u36 36),Z2821⟩,⟨⟨(R u70 Z679 70),Z4087,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),Z2306,(R u57 Z3003 57)⟩,⟨Z921,Z1620,(R u121 Z2532 121),(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3949,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1152 71),Z1892,Z2736⟩,⟨⟨Z540,Z4027,Z540,Z540⟩,Z1382,(R u121 Z2109 121),Z2849⟩,⟨⟨Z739,Z4128,Z739,Z739⟩,(R Z1528 u90 90),(R u126 (R u106 Z2361 106) 126),Z3098⟩,⟨Z950,(R u65 Z1670 65),Z2583,Z3382⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3969,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1204,(R u70 Z1935 70),Z2766⟩,⟨⟨Z577,Z4047,Z577,Z577⟩,Z1408,Z2179,Z2893⟩,⟨⟨(R u65 Z821 65),Z4147,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1552,Z2399,(R u126 Z3204 126)⟩,⟨Z1000,(R u100 Z1731 100),Z2639,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1013,Z1763,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3974,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1214,(R u70 Z1946 70),Z2782⟩,⟨⟨Z596,(R Z4054 u90 90),Z596,Z596⟩,Z1419,(R Z2196 u171 171),Z2908⟩,⟨⟨(R u65 Z832 65),Z4153,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1564,Z2424,(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1055 u69 69),(R u100 Z1829 100),Z2678⟩,⟨⟨Z448,Z3996,Z448,Z448⟩,(R Z1292 u154 154),(R u71 Z1994 71),Z2807⟩,⟨⟨Z633,Z4073,Z633,Z633⟩,Z1459,(R u106 Z2252 106),(R (R u57 Z2929 57) u185 185)⟩,⟨(R Z896 u90 90),Z1584,(R u57 Z2497 57),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3932,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),Z1866,Z2695⟩,⟨⟨Z506,Z4014,Z506,Z506⟩,(R Z1371 u123 123),Z2064,Z2836⟩,⟨⟨(R u71 Z714 71),Z4095,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2317,(R u57 Z3014 57)⟩,⟨Z929,Z1628,(R Z2563 u178 178),Z3319⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3954,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,(R Z1903 u69 69),(R Z2747 u125 125)⟩,⟨⟨Z555,Z4033,Z555,Z555⟩,Z1387,(R u106 Z2152 106),Z2858⟩,⟨⟨Z755,Z4134,Z755,Z755⟩,Z1538,(R u126 (R u106 Z2374 106) 126),(R Z3103 u123 123)⟩,⟨(R Z976 u148 148),(R u65 Z1682 65),(R Z2592 u122 122),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u100 Z1775 100),Z2651⟩,⟨⟨(R u65 Z402 65),Z3980,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2786⟩,⟨⟨Z612,(R Z4058 u90 90),Z612,Z612⟩,(R Z1423 u90 90),Z2214,(R u57 Z2914 57)⟩,⟨⟨Z840,Z4158,Z840,Z840⟩,Z1569,(R Z2430 u112 112),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),(R u100 Z1836 100),Z2682⟩,⟨⟨(R Z468 u90 90),(R Z4000 u112 112),(R Z468 u90 90),(R Z468 u90 90)⟩,Z1322,(R u71 Z2002 71),Z2812⟩,⟨⟨(R u70 Z667 70),Z4080,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,Z2259,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z903,(R (R Z1610 u64 64) u160 160),(R u121 Z2519 121),(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3942,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1130 7),Z1880,(R Z2721 u181 181)⟩,⟨⟨Z513,Z4018,Z513,Z513⟩,Z1375,(R u121 (R u106 Z2096 106) 121),Z2840⟩,⟨⟨(R u71 Z723 71),Z4099,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1509,(R Z2326 u125 125),(R (R Z3074 u64 64) u188 188)⟩,⟨Z937,Z1637,Z2568,Z3327⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3962,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1178,(R u6 Z1915 6),(R Z2752 u125 125)⟩,⟨⟨Z562,Z4039,Z562,Z562⟩,Z1391,(R u106 Z2161 106),(R Z2882 u184 184)⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,Z1543,Z2388,(R u57 Z3118 57)⟩,⟨Z980,(R (R Z1715 u36 36) u42 42),(R Z2616 u179 179),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1039,Z1783,Z2658⟩,⟨⟨(R u65 Z411 65),(R Z3984 u90 90),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1255 121),(R u7 Z1967 7),Z2791⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,Z1428,(R Z2221 u123 123),(R u57 Z2918 57)⟩,⟨⟨Z860,Z4164,Z860,Z860⟩,Z1573,(R (R Z2456 u64 64) u176 176),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,(R Z3924 u112 112),Z141,Z141⟩,(R u70 Z1097 70),(R u100 Z1846 100),Z2686⟩,⟨⟨Z481,Z4004,Z481,Z481⟩,(R Z1346 u155 155),Z2011,Z2817⟩,⟨⟨(R u70 Z674 70),Z4084,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),(R u100 Z2269 100),(R u57 Z3000 57)⟩,⟨Z913,Z1616,(R u121 Z2528 121),Z3299⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3946,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1146 71),Z1886,Z2730⟩,⟨⟨Z522,(R Z4024 u112 112),Z522,Z522⟩,Z1379,(R u121 Z2104 121),Z2845⟩,⟨⟨(R u71 Z730 71),Z4125,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u126 Z1517 126),Z2331,(R (R Z3078 u64 64) u188 188)⟩,⟨Z947,(R u1 Z1644 1),Z2577,Z3375⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3966,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1196,(R u6 Z1923 6),Z2759⟩,⟨⟨Z574,Z4043,Z574,Z574⟩,Z1395,(R (R u106 Z2168 106) u122 122),Z2887⟩,⟨⟨(R Z790 u112 112),(R Z4143 u112 112),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1547,Z2395,(R u126 Z3198 126)⟩,⟨Z995,Z1725,Z2623,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3905,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,Z1798,Z2674⟩,⟨⟨Z424,Z3988,Z424,Z424⟩,(R u121 Z1261 121),(R u7 Z1977 7),(R u126 Z2796 126)⟩,⟨⟨(R Z628 u69 69),(R Z4069 u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u157 157),Z2230,(R u57 Z2923 57)⟩,⟨Z878,Z1579,Z2488,Z3247⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3928,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),(R u100 Z1850 100),(R u100 Z2690 100)⟩,⟨⟨Z495,Z4008,Z495,Z495⟩,Z1360,(R u100 Z2038 100),Z2823⟩,⟨⟨Z682,Z4089,Z682,Z682⟩,Z1481,Z2307,(R u57 Z3010 57)⟩,⟨Z924,Z1621,Z2537,Z3308⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3950,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),Z1895,Z2738⟩,⟨⟨(R Z550 u140 140),Z4028,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1383,(R u106 Z2144 106),Z2850⟩,⟨⟨Z745,Z4129,Z745,Z745⟩,Z1534,(R u106 Z2362 106),(R (R Z3099 u122 122) u123 123)⟩,⟨Z951,(R u65 Z1673 65),Z2586,Z3384⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3970,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1207,(R u70 Z1938 70),(R Z2778 u62 62)⟩,⟨⟨Z578,(R Z4048 u90 90),Z578,Z578⟩,Z1409,(R Z2191 u171 171),Z2899⟩,⟨⟨(R u65 Z824 65),Z4148,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1560,Z2419,(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨Z1001,(R u106 (R u100 Z1733 100) 106),(R Z2641 u123 123),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,(R Z1769 u36 36),Z2647⟩,⟨⟨(R Z391 u137 137),Z3977,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1215,(R u70 Z1947 70),Z2783⟩,⟨⟨Z599,(R (R Z4055 u90 90) u112 112),Z599,Z599⟩,Z1420,Z2201,Z2909⟩,⟨⟨(R u65 Z834 65),Z4154,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1565,Z2425,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1056 u69 69),(R u100 Z1832 100),(R u100 Z2679 100)⟩,⟨⟨(R u106 Z451 106),Z3997,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1293 u154 154),(R u71 Z1997 71),Z2808⟩,⟨⟨(R u6 Z651 6),Z4074,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1460,(R u106 Z2253 106),(R u121 Z2942 121)⟩,⟨(R Z897 u90 90),Z1585,(R u57 Z2499 57),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3933,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),Z1869,Z2700⟩,⟨⟨Z507,Z4015,Z507,Z507⟩,(R Z1372 u123 123),(R u57 Z2076 57),Z2837⟩,⟨⟨(R u71 Z717 71),Z4096,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2320,(R u57 Z3015 57)⟩,⟨Z931,Z1634,(R Z2564 u178 178),Z3320⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3959,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1172,(R Z1904 u69 69),(R Z2748 u125 125)⟩,⟨⟨Z556,Z4034,Z556,Z556⟩,Z1388,(R u106 Z2154 106),Z2859⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,Z1539,Z2382,(R Z3104 u122 122)⟩,⟨(R Z977 u148 148),(R u65 Z1685 65),(R Z2593 u122 122),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R u100 Z1777 100),Z2652⟩,⟨⟨(R u65 Z405 65),Z3981,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),Z1952,(R u126 Z2787 126)⟩,⟨⟨Z613,(R Z4059 u90 90),Z613,Z613⟩,(R Z1424 u90 90),(R Z2217 u123 123),(R u57 Z2915 57)⟩,⟨⟨Z845,Z4159,Z845,Z845⟩,Z1570,(R Z2431 u112 112),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),(R u100 Z1838 100),(R u100 Z2683 100)⟩,⟨⟨Z474,Z4001,Z474,Z474⟩,Z1327,(R u71 Z2003 71),Z2813⟩,⟨⟨(R u70 Z668 70),Z4081,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R u106 (R u100 Z2263 100) 106),(R u57 Z2948 57)⟩,⟨Z905,(R (R Z1612 u64 64) u160 160),(R u121 Z2522 121),(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3943,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),Z1881,(R Z2722 u181 181)⟩,⟨⟨Z516,Z4019,Z516,Z516⟩,Z1376,(R u121 (R u106 Z2098 106) 121),Z2841⟩,⟨⟨(R u71 Z726 71),Z4101,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1510,(R Z2327 u125 125),(R (R Z3075 u64 64) u188 188)⟩,⟨Z939,Z1638,Z2570,Z3328⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3963 u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1181,(R u6 Z1918 6),Z2753⟩,⟨⟨Z564,(R Z4040 u112 112),Z564,Z564⟩,Z1392,(R (R u106 Z2164 106) u122 122),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z777,(R Z4140 u112 112),Z777,Z777⟩,Z1544,Z2392,(R u57 Z3122 57)⟩,⟨Z985,(R u106 (R u100 Z1721 100) 106),(R Z2618 u179 179),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3898,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,Z1784,Z2660⟩,⟨⟨(R u65 Z412 65),Z3985,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1257 121),(R u7 Z1968 7),Z2792⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,(R Z1450 u157 157),(R Z2222 u123 123),(R u57 Z2919 57)⟩,⟨⟨Z863,Z4166,Z863,Z863⟩,Z1575,(R (R Z2458 u64 64) u176 176),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3925,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1099 70),(R u100 Z1847 100),(R u100 Z2687 100)⟩,⟨⟨Z484,Z4005,Z484,Z484⟩,Z1349,Z2019,Z2819⟩,⟨⟨(R u70 Z676 70),Z4085,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2276,(R u57 Z3001 57)⟩,⟨Z916,Z1617,(R u121 Z2529 121),(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3947 u90 90),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1148 71),Z1889,Z2732⟩,⟨⟨Z526,Z4025,Z526,Z526⟩,Z1380,(R u121 Z2106 121),Z2846⟩,⟨⟨(R u71 Z732 71),Z4126,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1522 126),Z2333,Z3095⟩,⟨Z948,(R u1 Z1647 1),Z2579,Z3378⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3967,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1200,(R u6 Z1924 6),Z2760⟩,⟨⟨Z575,Z4044,Z575,Z575⟩,Z1406,(R (R u106 Z2169 106) u122 122),Z2888⟩,⟨⟨(R Z791 u112 112),(R Z4144 u112 112),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1549,Z2396,(R u126 Z3199 126)⟩,⟨Z998,(R u106 Z1727 106),Z2626,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3906,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),(R u100 Z1826 100),Z2675⟩,⟨⟨Z427,Z3989,Z427,Z427⟩,(R Z1263 u90 90),(R u71 Z1988 71),(R u126 Z2797 126)⟩,⟨⟨(R Z630 u69 69),Z4070,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1455,Z2233,(R u57 Z2924 57)⟩,⟨Z884,Z1581,(R u57 Z2490 57),Z3257⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3929,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,(R u100 Z1851 100),Z2691⟩,⟨⟨Z501,Z4009,Z501,Z501⟩,Z1362,(R u100 Z2043 100),Z2833⟩,⟨⟨Z686,Z4092,Z686,Z686⟩,Z1482,Z2309,(R u57 Z3011 57)⟩,⟨Z925,Z1622,Z2541,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3951,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),(R Z1900 u69 69),Z2739⟩,⟨⟨(R Z552 u140 140),Z4029,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1384,(R u106 Z2147 106),Z2855⟩,⟨⟨Z746,Z4131,Z746,Z746⟩,Z1535,(R u126 Z2363 126),(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z973 u148 148),(R u65 Z1676 65),(R Z2588 u122 122),Z3385⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3971,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1210,(R u70 Z1940 70),(R Z2779 u62 62)⟩,⟨⟨Z579,(R Z4049 u90 90),Z579,Z579⟩,Z1410,(R Z2193 u171 171),Z2901⟩,⟨⟨(R u65 Z826 65),Z4149,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1561,Z2420,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨Z1002,(R u106 Z1736 106),(R Z2642 u123 123),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176713 ok2176713)
