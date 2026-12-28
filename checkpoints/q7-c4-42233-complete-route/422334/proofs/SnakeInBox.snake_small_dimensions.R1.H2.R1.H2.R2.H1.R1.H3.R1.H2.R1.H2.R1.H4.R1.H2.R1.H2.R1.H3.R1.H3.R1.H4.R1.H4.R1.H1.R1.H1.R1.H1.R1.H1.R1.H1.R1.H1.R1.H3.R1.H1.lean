import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1821655 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 11879694508) (lf 1810525) (lf 3424599)) (node (lf 117658348617879) (lf 105015911276715) (lf 1062977070778040484) (lf 117659019165736)) (node (lf 270367) (lf 1459221259950268482) (lf 7449927759) (lf 270367)) (node (lf 1400875) (lf 16040714439) (lf 3326223) (lf 1400875))) (node (node (lf 1433759) (lf 12550824083) (lf 6376087639) (lf 3539301)) (node (lf 1269787) (lf 4094124061) (lf 57731273498665) (lf 119859250413626)) (node (lf 12013854883) (lf 127007486173379) (lf 1657385143260479568) (lf 12013854883)) (node (lf 129205167022243) (lf 51132995510293) (lf 3309861) (lf 129205167022243))) (node (node (lf 1220629) (lf 3825623079) (lf 1585318752055656528) (lf 3359091)) (node (lf 1286173) (lf 516143) (lf 130307900137643) (lf 125358687682646)) (node (lf 125906229436579) (lf 129206375243971) (lf 25502253116) (lf 125906229436579)) (node (lf 11879686309) (lf 12617969311018801217558) (lf 3424567) (lf 11879686309))) (node (node (lf 117108525703317) (lf 3825639449) (lf 15369789603) (lf 3539325)) (node (lf 4228128799) (lf 6644342851) (lf 893029) (lf 4228128799)) (node (lf 127005338443943) (lf 14832738507) (lf 3326211) (lf 127005338443943)) (node (lf 12819243183) (lf 119311441764505) (lf 3342661) (lf 12819243183)))) (node (node (node (lf 13020446866) (lf 3959857203) (lf 6241869909) (lf 3490139)) (node (lf 13745439023113) (lf 855787295844221098) (lf 61029808365607) (lf 128654135607336)) (node (lf 10805821596) (lf 125908377247941) (lf 16040943847) (lf 10805821596)) (node (lf 58827831894059) (lf 663629) (lf 3277077) (lf 58827831894059))) (node (node (lf 1204243) (lf 11363464596172608782356) (lf 6376054815) (lf 3457383)) (node (lf 10404224882845128286226) (lf 499757) (lf 128108608659625) (lf 1736788)) (node (lf 8338730055520019054755) (lf 126457663250626) (lf 811091) (lf 8338730055520019054755)) (node (lf 1417261) (lf 121510599237829) (lf 3162411) (lf 1417261))) (node (node (lf 46732801122323) (lf 1396149973103820838) (lf 1859683) (lf 3506547)) (node (lf 10805813403) (lf 12819325103) (lf 1071986469458690250) (lf 126458467762266)) (node (lf 125906229502117) (lf 129207314800843) (lf 208914457788476) (lf 125906229502117)) (node (lf 15906218149) (lf 119311441649815) (lf 3359035) (lf 15906218149))) (node (node (lf 954848893111279762) (lf 12416622745) (lf 15772442819) (lf 102264782405656)) (node (lf 10805829787) (lf 13356277955) (lf 7315693645) (lf 10805829787)) (node (lf 126455515504802) (lf 15906611405) (lf 3547567) (lf 126455515504802)) (node (lf 16040452267) (lf 1794139) (lf 3195211) (lf 16040452267)))) (node (node (node (lf 1376393) (lf 417827) (lf 6241820701) (lf 3440993)) (node (lf 119307280490633) (lf 855786745484361882) (lf 13208337187768711561254) (lf 117659824472116)) (node (lf 2617548835) (lf 1026937276964839618) (lf 16040943791) (lf 2617548835)) (node (lf 102816082665643) (lf 5704933443) (lf 3408153) (lf 102816082665643))) (node (node (lf 5570256915) (lf 103916265447573) (lf 14967070927) (lf 3457387)) (node (lf 102814874558611) (lf 103916399665309) (lf 1925227) (lf 1884262)) (node (lf 55528357437477) (lf 58829979623499) (lf 1859763) (lf 55528357437477)) (node (lf 7315267629) (lf 120960776315076) (lf 3457325) (lf 7315267629))) (node (node (lf 46732801187861) (lf 1515577) (lf 6778806307) (lf 3187075)) (node (lf 10805813397) (lf 1441185969646010400) (lf 1071985919098699946) (lf 10805813397)) (node (lf 1026919682631049378) (lf 1053962173398212802) (lf 16040845503) (lf 1026919682631049378)) (node (lf 3288719403) (lf 118761685827734) (lf 3375425) (lf 3288719403))) (node (node (lf 5838659603) (lf 11584834534455804051498) (lf 13134568226422340206660) (lf 119856968712216)) (node (lf 10671579287) (lf 15235342531) (lf 130307833233612) (lf 10671579287)) (node (lf 128104447402121) (lf 5436465223) (lf 3178765) (lf 128104447402121)) (node (lf 8781505959783715651750) (lf 122610379350219) (lf 3375445) (lf 8781505959783715651750)))) (node (node (node (lf 1679533) (lf 12550840499) (lf 121510666338460) (lf 3375461)) (node (lf 7969822190145161576596) (lf 499771) (lf 1071984270166769830) (lf 128654940913716)) (node (lf 11476967587) (lf 56630687948871) (lf 7449976913) (lf 11476967587)) (node (lf 129205167038635) (lf 5839151123) (lf 3244315) (lf 129205167038635))) (node (node (lf 10403111059) (lf 846777897163571348) (lf 1004422578034032798) (lf 3408241)) (node (lf 120409073901723) (lf 103915929829532) (lf 13355929156955920744490) (lf 125358553464916)) (node (lf 10773348923201055662114) (lf 12175328513094859710530) (lf 1777849) (lf 10773348923201055662114)) (node (lf 11879686315) (lf 1761367) (lf 3506485) (lf 11879686315))) (node (node (lf 117108257235091) (lf 466985) (lf 7181459491) (lf 3416479)) (node (lf 14832607389) (lf 1597507) (lf 7315742765) (lf 14832607389)) (node (lf 6912532515) (lf 6241787981) (lf 3195139) (lf 6912532515)) (node (lf 4228243495) (lf 48934106603545) (lf 3522881) (lf 4228243495))) (node (node (lf 118208171548823) (lf 105016045559979) (lf 130307497681093) (lf 98967321215016)) (node (lf 14966579351) (lf 46734412128323) (lf 1957999) (lf 14966579351)) (node (lf 8560081976655523119240) (lf 13893198023) (lf 3326221) (lf 8560081976655523119240)) (node (lf 3288703017) (lf 122060556427418) (lf 3490133) (lf 3288703017))))) (node (node (node (node (lf 1335443) (lf 11879694504) (lf 6241869909) (lf 3490135)) (node (lf 117658348609682) (lf 105015911276699) (lf 1044961022799544484) (lf 119858042454056)) (node (lf 2214830105) (lf 117111747289283) (lf 7449927727) (lf 2214830105)) (node (lf 58827026571307) (lf 16040845519) (lf 3178773) (lf 58827026571307))) (node (node (lf 1695903) (lf 837768498751226002) (lf 6376087631) (lf 3359079)) (node (lf 50031738724379) (lf 4094074925) (lf 7047274537) (lf 125356808634426)) (node (lf 15235080355) (lf 127008023044291) (lf 1657385143260479536) (lf 15235080355)) (node (lf 837765199746654370) (lf 12544200349672429731908) (lf 3162407) (lf 837765199746654370))) (node (node (lf 29138736029715) (lf 4228276263) (lf 1585318752055656480) (lf 3391859)) (node (lf 1946378261) (lf 516127) (lf 131407411962027) (lf 126458199326806)) (node (lf 99517413531813) (lf 129207314784459) (lf 25502122044) (lf 99517413531813)) (node (lf 12685025453) (lf 12617996333166656798742) (lf 3473719) (lf 12685025453))) (node (node (lf 117110136316053) (lf 3825541145) (lf 15772475619) (lf 3383707)) (node (lf 2080595991) (lf 5033746499) (lf 7315693645) (lf 2080595991)) (node (lf 127005338427555) (lf 15906480331) (lf 3350935) (lf 127005338427555)) (node (lf 16040468655) (lf 14564384921) (lf 3162439) (lf 16040468655)))) (node (node (node (lf 17716936713) (lf 3557187619) (lf 761941) (lf 3318163)) (node (lf 48929945346069) (lf 855787295844221082) (lf 56631493189671) (lf 102266661453876)) (node (lf 10805821592) (lf 116561924366530) (lf 131407411994831) (lf 10805821592)) (node (lf 58827831861283) (lf 1712334) (lf 3326229) (lf 58827831861283))) (node (node (lf 1543675923) (lf 101716973740197) (lf 122610245099727) (lf 3359083)) (node (lf 10404368998033204142098) (lf 499741) (lf 15638257833) (lf 1753174)) (node (lf 1351717) (lf 126458200178887) (lf 811059) (lf 1351717)) (node (lf 3288703019) (lf 121510599237781) (lf 3195179) (lf 3288703019))) (node (node (lf 29139004497941) (lf 1396149973103820822) (lf 6913040483) (lf 3539315)) (node (lf 10537361557) (lf 12819325087) (lf 1071986469458690218) (lf 126459138850916)) (node (lf 810742502202319010) (lf 129207314768067) (lf 1958111) (lf 810742502202319010)) (node (lf 15906349229) (lf 122609976533143) (lf 3391803) (lf 15906349229))) (node (node (lf 954862087519248530) (lf 12416524441) (lf 15772442787) (lf 1245208)) (node (lf 10805829783) (lf 13624713411) (lf 7315693613) (lf 10805829783)) (node (lf 1384489) (lf 8707854109071898132676) (lf 3383707) (lf 1384489)) (node (lf 12819226791) (lf 12765570287955625001034) (lf 3260747) (lf 12819226791)))) (node (node (node (lf 147339658756124) (lf 417811) (lf 121510733455565) (lf 3490145)) (node (lf 119307817394313) (lf 1548349) (lf 1071984270166999238) (lf 119858847760436)) (node (lf 2885984291) (lf 125358554316997) (lf 16040911055) (lf 2885984291)) (node (lf 129204361732267) (lf 5704933395) (lf 3424537) (lf 129204361732267))) (node (node (lf 10134659219) (lf 101716973625493) (lf 14967070879) (lf 3285391)) (node (lf 120409073885339) (lf 103916332548268) (lf 61030076801099) (lf 1917034)) (node (lf 55528894308389) (lf 58829979639883) (lf 1851570) (lf 55528894308389)) (node (lf 4094009381) (lf 120960776315028) (lf 3391797) (lf 4094009381))) (node (node (lf 10182836931263069331474) (lf 466997) (lf 7181492323) (lf 3219847)) (node (lf 14832378013) (lf 1441185969645944864) (lf 1941613) (lf 14832378013)) (node (lf 1368103) (lf 1679437) (lf 15973728446) (lf 1368103)) (node (lf 3288719399) (lf 122060220711062) (lf 3408193) (lf 3288719399))) (node (node (lf 5838725143) (lf 11584834534455804051482) (lf 13134568226422340206628) (lf 125354526933016)) (node (lf 12819095707) (lf 15235375299) (lf 130307833233580) (lf 12819095707)) (node (lf 128104447385737) (lf 5302214727) (lf 3195149) (lf 128104447385737)) (node (lf 1450033) (lf 122610379350171) (lf 3391829) (lf 1450033)))) (node (node (node (lf 13691617436) (lf 12148170915) (lf 121510666272924) (lf 3391845)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 1071983720075411622) (lf 1523770)) (node (lf 12013838499) (lf 1468220762757849154) (lf 7449976881) (lf 12013838499)) (node (lf 102816082649251) (lf 6107586579) (lf 3277083) (lf 102816082649251))) (node (node (lf 12013723795) (lf 828761849185206420) (lf 6376071249) (lf 3441009)) (node (lf 120409073868947) (lf 1564735) (lf 131407546245347) (lf 126458065109076)) (node (lf 99517145063587) (lf 120410416455883) (lf 15638143161) (lf 99517145063587)) (node (lf 11611234469) (lf 12617996333166656897094) (lf 3522869) (lf 11611234469))) (node (node (lf 117108525670547) (lf 466969) (lf 15504023779) (lf 3441021)) (node (lf 8117414157133615939732) (lf 4765294659) (lf 7315742821) (lf 8117414157133615939732)) (node (lf 6912598055) (lf 6241755205) (lf 3219847) (lf 6912598055)) (node (lf 7449468967) (lf 5973401625) (lf 3547567) (lf 7449468967))) (node (node (lf 118208171532435) (lf 105016045559963) (lf 130307766132933) (lf 102265856147496)) (node (lf 14966841503) (lf 55531042021443) (lf 7449960551) (lf 14966841503)) (node (lf 8560118005452542083208) (lf 14966972619) (lf 3162383) (lf 8560118005452542083208)) (node (lf 401453) (lf 999920078253801626) (lf 3539285) (lf 401453))))) (node (node (node (node (lf 1597587) (lf 1466419) (lf 761947) (lf 3359067)) (node (lf 1253401) (lf 105015911211163) (lf 1062975421309026468) (lf 125355600674856)) (node (lf 270365) (lf 125907840311491) (lf 61030076833871) (lf 270365)) (node (lf 58827831877675) (lf 1712209) (lf 3195157) (lf 58827831877675))) (node (node (lf 1695919) (lf 1482805) (lf 6376087583) (lf 3408231)) (node (lf 50031738740763) (lf 4094074909) (lf 7047258153) (lf 126456320278586)) (node (lf 12013887651) (lf 127008023109831) (lf 1657385143260282928) (lf 12013887651)) (node (lf 1053937981860438178) (lf 12544200349672429731860) (lf 3408169) (lf 1053937981860438178))) (node (node (lf 46730922074131) (lf 3422871575) (lf 1585318752055590944) (lf 3424627)) (node (lf 4093878299) (lf 4228341807) (lf 131407411765419) (lf 128657222615126)) (node (lf 125905692598437) (lf 120410416439491) (lf 208914457788476) (lf 125905692598437)) (node (lf 15906250925) (lf 12617996332616565440534) (lf 3506487) (lf 15906250925))) (node (node (lf 117110136348821) (lf 101716973658265) (lf 15504007363) (lf 92369177608216)) (node (lf 6375596059) (lf 6644359235) (lf 893005) (lf 6375596059)) (node (lf 95668787273890) (lf 14832738501) (lf 3449251) (lf 95668787273890)) (node (lf 11745452199) (lf 14564368537) (lf 3342663) (lf 11745452199)))) (node (node (node (lf 11275534473) (lf 3557187603) (lf 6241820701) (lf 3375457)) (node (lf 84628054252200188107210772) (lf 855787295844155546) (lf 13208364209916567371846) (lf 1474612)) (node (lf 10805805208) (lf 125358017388738) (lf 131407411994799) (lf 10805805208)) (node (lf 10994520702001000833058) (lf 5839167571) (lf 3162391) (lf 10994520702001000833058))) (node (node (lf 1812111379) (lf 101716973740181) (lf 14967070935) (lf 3391851)) (node (lf 102815008792731) (lf 4094074909) (lf 15638241449) (lf 1785946)) (node (lf 55528894275619) (lf 1663051) (lf 679987) (lf 55528894275619)) (node (lf 3020251173) (lf 119311307415701) (lf 3244331) (lf 3020251173))) (node (node (lf 46731190542357) (lf 1396146674166186006) (lf 7181475939) (lf 3252619)) (node (lf 12684861595) (lf 105015844126878) (lf 1071986469458493610) (lf 128658162139236)) (node (lf 1026915284316102818) (lf 981897982156300482) (lf 1958079) (lf 1026915284316102818)) (node (lf 8707709976289488486564) (lf 122060287959238) (lf 3522875) (lf 8707709976289488486564))) (node (node (lf 1237015) (lf 101716906541208) (lf 8634112179769926238370) (lf 116558433779736)) (node (lf 12819112095) (lf 15235326147) (lf 130307900350669) (lf 12819112095)) (node (lf 89464347826477860678582280) (lf 1695823) (lf 3211529) (lf 89464347826477860678582280)) (node (lf 16040452263) (lf 12765570287955625000986) (lf 3342667) (lf 16040452263)))) (node (node (node (lf 1417373) (lf 3959840803) (lf 121510733455517) (lf 3514795)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 1071984270166999206) (lf 125356405981236)) (node (lf 3422855203) (lf 1630279) (lf 16040911023) (lf 3422855203)) (node (lf 102815948431523) (lf 6107619411) (lf 3522841) (lf 102815948431523))) (node (node (lf 10403094675) (lf 103915996881045) (lf 14967038159) (lf 3342703)) (node (lf 102815008776339) (lf 103916332548252) (lf 13355938164705535475786) (lf 117661971955796)) (node (lf 55528894341157) (lf 58829979607107) (lf 1908953) (lf 55528894341157)) (node (lf 7315365933) (lf 118761551593620) (lf 3424565) (lf 7315365933))) (node (node (lf 10182981046451145187346) (lf 3825639465) (lf 6913024067) (lf 3375485)) (node (lf 12684861589) (lf 1441185969377509408) (lf 7315742821) (lf 12684861589)) (node (lf 56627600613411) (lf 5167996997) (lf 3162371) (lf 56627600613411)) (node (lf 7449485359) (lf 1777753) (lf 3440961) (lf 7449485359))) (node (node (lf 10256777031044749778962) (lf 11584825526706189451290) (lf 13134568226422339960868) (lf 126454038577176)) (node (lf 14966579355) (lf 1017924579749298371) (lf 130307833036972) (lf 14966579355)) (node (lf 128104984289417) (lf 7449731147) (lf 3244301) (lf 128104984289417)) (node (lf 3288719405) (lf 122610245001371) (lf 3424597) (lf 3288719405)))) (node (node (node (lf 647215) (lf 12148170899) (lf 121510263619740) (lf 3424613)) (node (lf 7969822190145161576584) (lf 4094124085) (lf 1908841) (lf 116560715481146)) (node (lf 15235063971) (lf 1468229558850871362) (lf 7449944113) (lf 15235063971)) (node (lf 129204361715875) (lf 102157552558725185994768402) (lf 3490077) (lf 129204361715875))) (node (node (lf 12013756563) (lf 846776247694688404) (lf 6376005665) (lf 3457393)) (node (lf 837756402579759250) (lf 516155) (lf 131407546245323) (lf 128657088397396)) (node (lf 125905424130211) (lf 129206509478091) (lf 15571026104) (lf 125905424130211)) (node (lf 12684992683) (lf 103366625961301253300994070) (lf 3359031) (lf 12684992683))) (node (node (lf 117110136283283) (lf 3825541145) (lf 15772459235) (lf 3473789)) (node (lf 2214846491) (lf 5033730115) (lf 59930565189709) (lf 2214846491)) (node (lf 10847144907794660253730) (lf 7315497029) (lf 3227907) (lf 10847144907794660253730)) (node (lf 7449600047) (lf 5973385241) (lf 3178821) (lf 7449600047))) (node (node (lf 86871620378770) (lf 103916399648923) (lf 128108474179749) (lf 1376296)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 7449960527) (lf 8191210140627843104918)) (node (lf 8560118009301034123400) (lf 16040714443) (lf 3211535) (lf 8560118009301034123400)) (node (lf 401449) (lf 120960977551514) (lf 3359063) (lf 401449))))) (node (node (node (node (lf 1597603) (lf 434227) (lf 6241869853) (lf 3391835)) (node (lf 18143619768341) (lf 102816351084699) (lf 1892455) (lf 126455112319016)) (node (lf 270361) (lf 125908377182403) (lf 13503516619794991923246) (lf 270361)) (node (lf 32438747488291) (lf 663631) (lf 3227925) (lf 32438747488291))) (node (node (lf 13825851550) (lf 11363464596172608782372) (lf 6376054863) (lf 3424615)) (node (lf 50031738707987) (lf 499765) (lf 15638257893) (lf 128655343566906)) (node (lf 15235113123) (lf 117661570228418) (lf 1657384043480219696) (lf 15235113123)) (node (lf 1053944579064422562) (lf 12544200348022960848916) (lf 3424553) (lf 1053944579064422562))) (node (node (lf 46731190509587) (lf 11437260579666500304918) (lf 1585317652275527712) (lf 3473779)) (node (lf 85837127663781805736280084) (lf 4228341791) (lf 129207851638955) (lf 125358956118106)) (node (lf 125906229469349) (lf 129206509461699) (lf 208914457788476) (lf 125906229469349)) (node (lf 12684992677) (lf 122610110881991) (lf 3522871) (lf 12684992677))) (node (node (lf 810733705035423890) (lf 12416622761) (lf 15504007331) (lf 98966247473176)) (node (lf 6375858207) (lf 6644392003) (lf 892973) (lf 6375858207)) (node (lf 126455515512999) (lf 15906480325) (lf 3482023) (lf 126455515512999)) (node (lf 12819226795) (lf 119311374647448) (lf 3162443) (lf 12819226795)))) (node (node (node (lf 1245321) (lf 483379) (lf 761933) (lf 3408225)) (node (lf 119307280507017) (lf 846779546229620890) (lf 13208364209916567371814) (lf 116560312827956)) (node (lf 1335331) (lf 125358554259650) (lf 16040943823) (lf 1335331)) (node (lf 10994736874783114616866) (lf 6107603027) (lf 3375385) (lf 10994736874783114616866))) (node (node (lf 1812127763) (lf 99517816152213) (lf 122610245099679) (lf 3441003)) (node (lf 120407194837147) (lf 103916399665325) (lf 128108541542568) (lf 1867876)) (node (lf 29140078370853) (lf 50033081294923) (lf 203416228479026) (lf 29140078370853)) (node (lf 3288703013) (lf 121510330671253) (lf 3260715) (lf 3288703013))) (node (node (lf 46732801155093) (lf 1396149972701069334) (lf 6778806339) (lf 3449251)) (node (lf 14832345243) (lf 1441185969646010416) (lf 1062978719843958954) (lf 128658296356966)) (node (lf 1026919682362613922) (lf 1053955576194228418) (lf 1827007) (lf 1026919682362613922)) (node (lf 1433647) (lf 122060287959190) (lf 3350935) (lf 1433647))) (node (node (lf 5838675991) (lf 1531963) (lf 1876069) (lf 117657945423896)) (node (lf 14966595743) (lf 13624729795) (lf 130307900350637) (lf 14966595743)) (node (lf 101716168335525) (lf 5436465227) (lf 3227913) (lf 101716168335525)) (node (lf 16040583343) (lf 12765561280206010400794) (lf 3342675) (lf 16040583343)))) (node (node (node (lf 1679517) (lf 3959840787) (lf 121510666338508) (lf 3539297)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 1044962122311188646) (lf 126455917625396)) (node (lf 11208532131) (lf 56630687883331) (lf 1076488969238724782) (lf 11208532131)) (node (lf 129204227498147) (lf 5839151171) (lf 3162395) (lf 129204227498147))) (node (node (lf 12013707411) (lf 846777897163571364) (lf 14967038111) (lf 3375473)) (node (lf 120407194820755) (lf 103916332482716) (lf 13355938164705535475754) (lf 119860995244116)) (node (lf 10773132750418941878306) (lf 12175256455500821782594) (lf 1908921) (lf 10773132750418941878306)) (node (lf 90673421238059478307651620) (lf 120960574849172) (lf 3473717) (lf 90673421238059478307651620))) (node (node (lf 99516071190675) (lf 3825639449) (lf 6913024035) (lf 3391869)) (node (lf 14832345237) (lf 1441184869865881632) (lf 893035) (lf 14832345237)) (node (lf 6912548903) (lf 5436448837) (lf 3187075) (lf 6912548903)) (node (lf 3154468903) (lf 5973401685) (lf 3473729) (lf 3154468903))) (node (node (lf 118207768879251) (lf 105016045559987) (lf 128108474425541) (lf 128653061865496)) (node (lf 12819095703) (lf 1613893) (lf 130307430383788) (lf 12819095703)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 3260685) (lf 6789194545579406164104)) (node (lf 401455) (lf 122060556427466) (lf 3473749) (lf 401455)))) (node (node (node (lf 148439304618014) (lf 12550824099) (lf 1826911) (lf 3457381)) (node (lf 7969822190145161560200) (lf 4094124077) (lf 7047274597) (lf 117660227125306)) (node (lf 11476983971) (lf 118211393151171) (lf 7449747505) (lf 11476983971)) (node (lf 129205167055019) (lf 1744981) (lf 3178789) (lf 129205167055019))) (node (node (lf 801725406134829203) (lf 846777897163456660) (lf 5973352481) (lf 3482023)) (node (lf 981871590655615122) (lf 4228341791) (lf 131407546245291) (lf 119861129461846)) (node (lf 125905692565667) (lf 120410282221763) (lf 25502253148) (lf 125905692565667)) (node (lf 15906218155) (lf 12617996333166656897046) (lf 3408183) (lf 15906218155))) (node (node (lf 99516339658901) (lf 3825639465) (lf 15369789635) (lf 3506557)) (node (lf 2214846487) (lf 5570601027) (lf 59930565189677) (lf 2214846487)) (node (lf 127004935774371) (lf 13758980293) (lf 3293443) (lf 127004935774371)) (node (lf 11879702695) (lf 14564384981) (lf 3227973) (lf 11879702695))) (node (node (lf 117657945956498) (lf 103916399583387) (lf 1062977070778040516) (lf 116559507521576)) (node (lf 1318945) (lf 1459212463857246274) (lf 7449960495) (lf 1318945)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 3244303) (lf 8560118009301034107016)) (node (lf 97318524526761) (lf 122060489179290) (lf 3408215) (lf 97318524526761))))))
set_option maxRecDepth 524288 in
private def p1821655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193614e84e10c9a1cfc2a0464f899206fc27b460982321822326c1330e55192e24f86868c930fc420a81bf0035191e02e8645847608e40e3814c8c870d2c1a183f1061a0ec2320c20904be04cc113463f857a0964167463388ba0c1c30ac34b05e906fe26481bf09a1182e083826305ad18260dd814a8b9f083c15e825902ae09242dbc5d1059d05b612c815702da002c1ed8766894312842db454787ae151a009c5cf002500062e780008b17173c2c5455f8c16157a2b0c6330ac117ae31985ea8abb19342ae45878c9a161a2b7c64d0add17a632985e88b57194c2d545858ca616122d4c6510b51168e32885a28b1b19442c6459d8c9e1672303c6590c85181632c86068b9719642e545798cc615e22edc6630c0917362ed85cc8b2b176c2ca40c78c2a031a301c6150c1117be30a8602836f18fc0db452f8c9614ba2d8c6490a5d1676322852e8af3190429745778c8e14ba1cec5ef073906de2d881b6818f167406340138af2004a2bac575002515862bb801280031584000455f8abe00022aec55d00011c6e235871a8ef300f43bc41dd88ba077238bc4670e2d06ae0dd87d6831b06ac0c647b186be1ec23f6c4ad0a791fae083826105a11fa606c841d0fcf006415c47e586920fda3f1c349099d18c61a484c88a170d24231850b099118b631f86308b6b193c2da457b8cb218b20eec4ed09920d7c23f401f8af6007a0edc1dd03b60922156c04b055a08a23f0c4d70a811f7e20286b68b8b081c0378257049a17141e147dd8cae17fa3e2c7c50a411f6e22586b88ab3156400045df8c9a177a3ecc035019601aa3ebc11902a11f56202853e8fa706ec14447d182b2115c24747cf83420a223e6c4d70d7918de21685528c4718dc31147cb868e0bd23e4c3950d6d1f1e29187c58a821bbe32b863889e70a4414480cd0ddd13c6278801909e5178e32885e28f8712943b247c181ee03ec39147bf87ae1d8a3dec2990d4d1eee12c820f057a0922321c6430a5d1ee60f581648eef10dc21a80268b6f04cc2db87768f6f03dc1e947b5800a001c3cb47b388961134367457b8ca215ea2dbc5b7044d1ec6175834e8edb14bc3b683ba8f5f0f7c1d947ad813a027c01980828f57081c37e47a989b614fa3d3c1fd0a4d1e9624f84708f4714fc39e83a28beb193c2fa461d8c9e18722c9c64f0b251e86136853c8f3f131c1ff479d840e1e4c129879b8cb6170412545c78bb6171a3ccc03d01791e5e11185328baf18f42eb4795894e12523c9c2a70a8518f631f863c8f23087429945f988b6051c25484828b7317e42dc82288f1f1354226847280e3092c03882488aff15fc00f46138c2a184a3c6c4d70a7d176600280bb0bb11c4e38984b68c1b041c3b3860d08851e2e14985428f130a742a1460d8bfa18323c3c7290ca918de33186368f0b0864145478380c6027a3c0c4430a861dfe32b860e8efb13ec229848c8ef7081c113477988da14ca3bbc1330e4d130e26182908eeb0f743b9c10708851dc60ab848e8b83193c2e046278c9e189a3b7c4630991171630186150b8911b6001800508d91db62ff86590c851dae0ab876983fa05b23b3c06f077d1d960fe85228ec70e341d14761871a0e922ecc34f07fd15a62b485d88a8f0e3420583a50e7a151a2b2c5650c391d7e15e824a8b7b136c2a044dd889a137417e84708b1f16f4331858e8ab3194c2ac475d820e0b5a2b9c573003d1d6e08082c305a91d6614a82d08ae315c40094757871a155e02783a48aab155c2aa4755809e08a22f3c18503160fb41f580a3014e0cd419886e4862319442f342b585d60d7c18842b3856a00541594753807601f23a8c36506151d3e33e84a50d5d1d36269847e8e97071c00d46018c9e18022fec6630bf91d2622e85328b03017405d803e8ac7007c2b185808e8f0a74139474585d20ca23a1c0bb0521169e32785a68e83150c39fc5650b691cf62b285f48e77112c246473983d6009a2d9c6590b65186e32c861a8ba316f433185d08b2f19442cb47378612006a39ac2990a851cce215873186920ffa32bc6590cad187e1ef853c8b7715a42dd45f78c3e18fc2fb45b98c2a16e22f9c6590be51cbe133853c8b6f159c2db472d885a0f4a2e4c4050a8515ae2b585c886ef0c641dd8377091916be2cd86330b5d1cae104829d044d1ca633186228e4f112c239472581b2106c1b08369099d1c8e1ef83ce831b07440c6472185ba0d5419b83010bce19442ee471f890612041b3830a8e3b0e04388471b8342134238cc44d09aa12da38bc15f0956125a38ac44d09b612d2389c6550c57198c315471183de009a387c27d07f11c36165870b8592009a384c4610a6501c603980710e0d170e2e186298c7e18a2383c15902b61b6e36d80008e0b01041d2470381b6006a380c2cb086e154a086c10d01f91bfe05d83f88acf159c30f46fd80de092a37dc4330df310c401346f788c614ca37ac48508fe12b40a546e3800204d437146f3843e1bc611080088ddf132c26881cb0ddb0d8c00d46eb8686006a2bec5110a1e009a2b9c57d0ab7004c2ad85728dd313ec24745558aaa0002373c4690696133a372c0010dc7004c2aa86510ae11b8627086df854e150236ec34505e91b6e00f85590ca615f236cc57d003d15962b2865a8daf0bb417584c88dab0c1c1da46d380c60ed2368c0cb0035) (ReplayFast.packedGroup 6 0x18fa4aac2650475254e14e854092a304840b2494f8ece18fa4a6c1190299158e103824c8a0f158c283494b800e0c9a0dac00500cd06c60d881b505ad2526225848e91c30984470494789b611342de8473052604ac11b494585de0ca2327c3070c9d104615584110a8523f60fb88fc9287139c0fd85228e9b14fc17b874c92830a642a0493f82561c9a49ec34b07ed24ee0fe82d692730bc4194493781760a3a49ac2a7045124ce270892708e11e8e26b87a29263189c246492f8a7205f2496c76705a124ae205878c925302ec1fe49278ace197429f492585da0c32491c2ed11f1248601d8532923f018c1d948838dae220a48ec1a1099d18d611d823701aa18d248dc219046e0ac615782b10035246610d8461047608dc240848301aa0d9c31ac1cb0035158e2b18634922f12ac397491587be0ec2489c36901b2006a488c1610929243e22f84610011243610d890b843a0022484c05d00ca02fa457c8af07f117ae19c85eb0b35092610382530491241e082840d0885241627d8698920720cc34f4901910e0924125815700de19d247fc6790d2e173c34548878d86221c34f48fd83f615ca43dc2db10f523ee06c80cf0519228e12a88a291f30d9c18648f7819a02f247ac4e10e4d23ce0dd81a289fb13f42bf48f188c6126a477c239047a099c0a648ed854e1522371c2fd05f61b8a475c06f01191cfe39f872a91d30e54473c4210775239614a82090941238e083808c91c3102c462852d0aad237e1ca8421077d2376205876291b70fdc1c184c891b3143c218855291af07f415387c691ab0b3c2a087678cae174a0ecc1d903a60b3a1ecc3d90ecd234e204854285470e3c20483a4825f0a8c0978226835f06bc16748d18ba6195c3c948cf833e1342466c19f05920a42039c20704a60b0c039824a8eb3094c15e8758919703ac04148c9895614f2463c2fb0ab92316153804f08161d5e11485b50cb61e4a2dcc04f07b216e43ab48c389c21522460c87d0a8122fe0b2849a917b00b4054484980e60efa15fc2bf10910d661ab83590ec5076e0fb81db0a4522ee22784510aa922e60bd817f03be080245bc75300460ca231fc1fd0c7d22d604f809b01d60422459c32709351b9617e82fb0dc922c62bc8654915f0dec1fe48ad81e60b32077c0ef021113ae27582a90a9122ae27784ed003522a603182388db70c5c18c86da914f0d9c00d43c387b6109c1e148a5851606f414848a3840e0a9c25048a18532173a44fc14709012276153825f026614aa448c449112211c2081c2ab02060b5a295c61d0b6a11cc295822685ff0d5417f488b911611c244dc36100351b8e09686e2913303c403e489788ca119c004489584960764126420d80860834114473787660ed406c87368dd3114c37448098a622022449c3d106fe1d12448c2f7076102ae2cb80aa911f19542ed83ea8b9b1734330475584c21d52446c4a502661e3a445c5670aed2226131810705a9221e0ab881882ab115c0aa848e8c131824265488585d6220e1af830c910321a41db40e78ab6039a2b7c56f0ae901d6015807490ff0c2c242473f8e7e1e2243ec73f045121ee1cb83ba90f31e243bf844090ef129c29e4871871a0eea428c4a710a120ce14a883290db21b41fb46098c121202203c40710e121d614a87ea90e711ac299487181460fb2437c86907f921b607a83fc90d70d2c0044869819600d4033486781960eda432c1810995218e14c810705a11f7e20587de90c3101435640ab81c600bc05540e781ce109c36c485f8cbe184c221485d80560e641df485b860e0ec21c9c39300920e9242cc6290aed0be600f86d90ae20be42ac48578bd21b6242ac451089e15621c8c39107261562429c2f70905214622d882d06461c7a427c11f034521362dc87608b5f0c9401342f987220be41d1418f815616bc0c7484b871a0efa424c29502020b4214dc20905360144114484788ba13bc24244e389c60e242904845826611d22c3c5870afd210e1bd87b090830e3c354455787ba155a41fc48308fe07240a5483d8bc6177241dc1fd0c1520e619c83110ae120de0b28007022e1c7a41ac3d70d5120ce0fe825f059d20c625386b0905f0e04193482d88b6129c2494297860e0bd20fcc45b08fd06de098829703f206140db45ad8aba16b40c7482b841e1672414c0a70dc9209602a85550b05173e0fe85ce8c570c0400085e085cb0b941b883a5074601241ab88248b33176c31585e7096d137e105855d0b3106de26f81b6904f112c2288822904b0c042ee85e30aaa115c18e482188a2113c225876100922082411c37310430c742f2c0010bc9207e34984210d21207635b84210d69206e36c858500a5190614a86409033083c12448178326133240ac3b505d20f42409c2bd05320b3a279c1a109e520461c483870ae5203e35382bd04e50f0e03783c2901b058c24d480b804a0dec404c4d1037e068a403c0f9010120160838444900713ec25a480181ea02f23ffc44d08e11fbe22e86490fdd1ff623587fb843614ca3fcc4690a651fde23284928feb086c299811d046d1fce12c825b0cc91fc626b84e10d991fbe22e830706960edc26481bf07fa13b436847d780de19c2331c007024a0d3426846598ca2106c1d84653860e0022328c3b501ae0ec2324c4130c91193e17583030c9d191e001821d0c8d)) (q (ReplayFast.packedGroup 6 0x1f8e3a8819a825304a40044197832e009c23587e2944717341384a21807e002250fc7350d4527d62a789f4943b1fc429f87110cb6174c30e84710d46255c34249f58336202c441c00505d60fba405c19b06ca0c32388c7f10e210fbe1f783fe8e33008c07987b107fd1c4632b853e87df033c07980bc8337066c4fa8719110611dc4f78711060e0fbc3f28a1900111c46405871913ea283c3884a09856208f2441c719101627d4442871090171c644fa819b127a1f9637f80088e231c44266828507f91c6638c819b07de27d423b89ef101627bc3f2480b9016009a3f2c7e5004d1c6650489f507de27e44418005004e0e0c38c4883833627d41f7888507fa02f400b8015124a068a38cc8830e320c32504c9f503de220c504471980321c62504c1ef102e1c624fdc929001127d60cd89fb141227d418389f70ec527d64fd8a0908ee283c4fa4a1b8dfe280c1fb4a19804e0dec4944a1780b20eca50ac54308161f8435e49bf841226fa509c3d3079a0f8c44c4a11847e22bc1fe4a0f86be0bac1854887910e1a02506c4d70d65282e26b86a69413153c1fc83f701e6281e3d88a05804a0b32501c2eb001128064da83d093ff22bc1d949fd85d20c9a4fdc54f13f322141fb48bf895622fa4fbc0bb001127d61fe89f3850614ca4f8c1570dd122be01a88ae93a719744a0470b8fe21502384c5f511c10ade00b8019056d066e0cd870907de1c2a1fdc2a70d29066e384819b07de009c0f381ef07f61184265853513a5278646b867a878f0f1c19349d380061d8c45783b287f70fec23589ee87f7008400380030ec602f400b830c83371c2400389e113a6118423e819b004e02e407d83fb0f620d0c185419b843e07ac0cd812893df07bc0f384ca93c3001c185801706be278407d80f307f5278600180bd07f922be06580bc8e1327843848023000622bc05e80cb13d91d1e104874693db14d41d949eb893627a6090853293c3001c4e9846108fa278419d887e80d7026c04e80d100d5279e352869710ea19d24f2c6bd08a61aea4f0c9d308fa11843848023000e000c4f080bd002e21fa4f1c40b0d71278621883fa93bf10c41fb49a984ce26a24eec61d08e21aba4edc267046d2766233853292b711844ad43bf877e01bc335416782ce04a24ebc7b30d9a114c36549d5904e19ca384c21f0e1210c410f83f70a660cec49249d3800e0c3a4e8c9d107ae0f6c33649d18d6a0f7433742c781e200e404142c5858a0b1c36c485988a621623b1c8af0f620ff209dc76307460e3c35f40c78276031a4e7c5090aa527364868532939714c411d413d827a1c7a4e4c3cd079e0c9403c8026938f018c1f049c588b612a424a4829814620a24e1c077007d27063b38832937f0a744a989bd8b9a09ca4ddc4030aad26e61da865100cd26de013831f02b926d6191800893670a9c1684711870603ec38849b18696068a4d7c1fd0f8d075e14c88630ba6195c2e441c182fa05ec0e08200835b1194004415d8eee0f4a064c09501920422088c11103ae06b40ae48a784360022375c7af122a0354453439187f20fdc05986ea82bb05741c88138935b0f7c1e649ab8eb62042444c1fd111126a609d8236905f12544178496833b067401349a78d0220ec33745738872154a198c3310ae506ce22685bd09b61c4a0d7c1b3035d26960ca828893470e0c01349a1850a17a24cfc0b30035267620a841300350f861f083b49337018c4ccc0d307651df61b38369076d18d60a3889f09060d9c31a43cb8796201a2e1c77d0b86092a4cbc0d9056d26560e581c9047d264e3b389409323102c3d4485f820210a442f498f8dde14824c6c0cf0879262e1e78989806601f24b8c531092e1fdc0f6c1ed02c922f620983fc8347133c26481e903451c6626484cd08d617a60f381a28b57035c11c45a386f20bbc1a645a1895612522afc5150aa510f6078897087df03ec07983f88723168c2cf42a1855207ec1674137826e157c2d040e587de0fac07288bc80f701ec00440c782be05ea023c40b0f52197431687190e2a19542ed863d0cb6187432f84db089a24cc26e84730a42148c17d8113035a0e1c0e888110db216ac2f483910ab2063419b80a7008e101c150843d018d261e107868a930b0d841a7498387ae1084220475f84a61d7a4c0c44b081613844bfc38d12fb22c429f497b8d4619ec45186a491ff1a2c14c88fe92f303dc166497787fe0fdc06780bc92eb005420e497389c21a8a4b8c039017925be333868b12db096c15e886292d7144401347a588961e92482c9050d2d0ad615a83ff07ee033c1b2841c90b321643be48e3809e0984471476d81aa0ae2038c38d07ae1db42978319062e171c038496989a613243f8496783c205f24b2c6c10d020a9c270825f0941258e0f68026928b209c33749238fbe14fa47ac8270ce90b9629482e49147138445147ab84ae1eaa20cc49f11e9105e20b80170831239627087c68c9f0bb432746638a62198a462c25f11c9209e13088c4825f097c097482385c6208a173c2e7104d202e1c1880a901b119c406491d88d62472478c50911e10bfe16e82fe852f117c14b484f83ca213a479c379128911e623c8922823304644794899807222624b0c513004d257e149804104711efe20587be92bb0a9c3bdc2530ef5256e10f853292b30a7446049578532) (ReplayFast.packedGroup 6 0x87c48141678fc608640dd816682530ffc09488a50442280a189c4a706250fc60de84ce832310b4093836503220c4c0938191086610c41f882f708ee009c51a8a5308021acc35487510f45064621889fd0866065c09383f306ca100417b849d0de20644255850b124a1fc401385330a2a126c0f285650d5e249c52287ff0cc21a24353856912ad15963f88219051a0a4c2b2853b8a761aba2b2c5670cba15220c8c6f1024e26741d784330862065c1f983f108020bdc24e81910336001400382ed004e14cc2578a330446099c0a18565047d0646452853114120bdc24e802703220a342b2c2930fe2275c35785650a911bc609383f3032e0c1c4ce819b02521bc445245bb8b8211f634d867d0f761ac20ffc1e903ca126a0cac89d0cb504a610f81950521049e09382eb07ee049c17582ed025200140ff847d0ec6200400b83130a6a28aa23ec4330ec6001447b82eb000e11f42dd89028c43209c33545bb844614dc50841ff824e0bac1fe80b310da0bb409482f7093a03bc218842d004e07fc2dd862109561c3c532868c8e1f275c3f886df13ba196a310c5bb05da0bdc3f8849d002214d429b85330f5a081410c868d0dbe196c30e853b13aa1ae22ddc2f7094e240c529820504321a3435486b30d56135c1c686df13ca22c20ffc2ed05d20bdc24e830706061fc4299801b043209f4143870f03fe12ac0e689d702561abc23886210b762574346453b8a761ffc34c470f832212bc299827d120207340f181df093514ee3ff88450d11067634c86bd11c619da0b3c2b1051104a6436819d1479049e0cd8129024e14ec1fb83f91436267c38787b104fe27640e38025101611dc25681668a77066c093812910860ff413e80b30a76240c3f3830c8f9f136c35941278252066c0cb81271436267c10f89a4824f210c4fd821f0512049c299412983361f3c3f286ff07ee0fe41c8870f0172071c1a4800908d604a23f2c1970336299c4fd8885032e066c53386f10e911f3e0cd81970f9e1f940cb819b0f9e28640044a6b850e133a534c4cf050e14ca533c91d07ea1f4a3e7c21f0f9d1f4e10f87d2943310cc11080bb119a28624cfc3f707f20d7c4cf4a6181720a42389c4d70e261f8252eca610d75279653089e492770a9c3f0489192761a223e9c1a1052114ee0cd8197043229a429d8365075e267415887d30fc514ee534819b0432299c44883ad0a76221411d8533125204740044891833629a45338197110a0ecc02e82190a66002410c849d123a049c14487f105261abc44885670cba2972534ca69061d1c464eb87f10e2211c42b3865d0b7a1524505c40b0d791c463f886cb0d0a1b344f184fb03fa1c445054a698336299e10c890294cb08642994a638d761b3c530c40b0f45297e27d89ae94bb16f43594a5b93460eca52cc7870f1928b632b8a4493db1b3c2e78688920711dc2994751871a1aaa0cdc19b094e22141868903061d066e3a8819b13d925ee4bd868a93db2214186890386ca268c4f645658aca11c2453c8a10d0916ce35989f10cf9066e3a884770a6612b423e8197114e0acc2d98401033610541d7899d145a1a6c52482b311fe1e2432d86610b8215a40088a59044600f401d83ff01de240a52cc011000604940e682030042020c0848903812e295c52c89030d0129663d5866a945b0fc42a98a2d0a22131410181cc8b671d4423b84ad0a66229c29a85b294af0af434d45b387661a6c14c8041040a2954343869704be08a42d985d30c7d295614c88c58b9e19f2453c791114d1d463a8830e90ff19fc34784e111891d4623b8751141e11f443f8017149a14ca529c8350d55294632d8a4a949f102c35d4a4d87fa21b43cc47bb82ae1eea525c54305321e4c3454a4991ae18dc1c08328948f0a64153868a948b150c29f84d70f79290e1bf83289483135c29140398072002246dc40b0d3906761a488da825306742658963025128fe49d8686910f1a7c15e8886947b28d4013447588ea28ee2918a3983fa1a1251bc46b145128d626481e9099d28ce2888816832714440c984ca8a17273c231850b0866152c47884cb03ca009a518c553145a0fda517c143046d28b61be87b0945727e43b183b3086622ba13ac29d04e928a6019800893e711ac0ce84ca93470fdc4d183fc930f081c4c349a381ea22ba465c09f0c8e232c04d480b910a0c341b283f68df3287c2a187a90f79065e0cb880b13461c6417682eb0df227ca405c197101611dc4fa42778592080c13b490184322402513c3ff019e10724d1c2ed05d6133c4f786d7050a0ffc07d89a2944711c430d8a0b8c72148a37cc2c90df127ce4f983fe94130664267427784ee14ca38cc0fb0e3127d637985329203087c0a748d7885a0f323f1c2191411154627d88d684ef0a0413b81cc83370ea43a841978fc627d423b89ef08fa066c1b284010aa2065c1f784a7095a21fc00883af07522674299820512160aec16689790566080c07681cd012e060447f8a0b0cf619a412a89010ba22222505c29914461e222a8c3f10aa21322485c5330ffa242a0cbc7e313ea11dc4f7819b0a660fbc3a883a9133a0f3c07b803b032e00221f7c00506960fba3f1c54f0fc5220e5138a0b0a7d1f8e0cd88830fc5289e3c48a078f1a1a623f1c19b0fc610544fa84770e3214cc3cc8a0707fd289634f806f0cd1))) (q (q (ReplayFast.packedGroup 6 0xb7e20582df0cb6203a16fc5f50d1a2384335420d83860ee41f4869d0d721a3c14c84e10896127c3708209108e196c336861d0b6a1674130820d083211c416f83188387070c3584847805e20ae1f1853c8dfb01a411c823b056e1bf2034c035019601a23fdc3e304d614f2382c2050a5a1c1411c47cd8412209a393ca4b0cb616741c689448c5f00c439a45b78ad221d214ec6950f8619e209fc00514160ffa05ec9ab0f4d00be35880bd005e026451584ad093a04fc3468a23053a135c27d89e0827f00bc05e809914561174299853507620ed44ce8037108e04fc111429d8d1a19f414e82090a6a0ec41da84010082292c32d85b504be08a22d6c7cd11850e762db8248806316ec32d402f943e1abc415839f017a12741f4844b09c2261c017869f0d220a742a0865b0c3a16744de841908e20b7c0188319825a0e72017c69b130e1384225849d1282196c32e86550b82189c2ce81d30ad60e5c1cc85ad091a123c3468319057a00ba2d6c65b0c3a106432a856b09f213ec2a982bb0d1a11ec09681350b59185645388ff130e25ec27089410cb617043af44778d2208244b2434590fe1a720e1c6af0d3613842258941113a195209bc3f907ee23cc50940e386d213da05eca2b017a026407185371456267405e80990292211c50c816b062612b409b805d0012117c1a284850656134c14b832d1446200c2dd862e82d711843fd41378292272c4ca8484817b28ac257826708ee02f4071c535076102f651584af04ce11dc30a87f101c60c4c0b58225093a10044ce81a90a6a1b4c0078a3b00120b6405e82050d5e275c29f897d0cb6195430e856b0d361c9c14c82bd137a09c40188113026d02f651d8533145e0bcc0e183ff02d2008405e4a3b84361fd42998123038518563fe8267143e0c4c0718615001111de442880b024e0fdc18184f7075e2652071c0e3043a017423b899c8c2b18541a2832a914f229c3514a3380ba0022422c845121528ae41584ad144f295434d48a191421a72511c9ed0d4d20ae4158a1f8a6a28424c7c98f0a7d230e3f2867e90571a6c357844b0d561aa41c684e1128220ac32d44eb84b207f42ea863b0cb61d6c3e187a7118613ac28182ab10212286450867e943b083c4bf48cb80c609a41f288ca94330f7c50845ef8bde16c2508c3cf079a23cc4c6c3f7131a0ffa4bfc40b12fd26f6107829912820af44de48e38cfe19e4471866494170df41a74a05820e19da3cbc00708be1e5a4a6c69f129a19a24fdc02314090d160118005068a02f41ff46fd838e033400d41d1857a1bf20c7c2cf05a2074406e818e93f31a54225869693db1ef44f649e58046008428b46318a1e18c2422c93d032e1ffe1a5893d0ffe2112401c453100506fe1a481be93bb1e1c4a440ed81da03dc04e49d59362287a4e1c6cb149e26c6270853e935f27e449849a5859606f400449a186c20ffa4cfc3f9076e03cc457493187f222bc1db48659262196a1c8c3490721172e14c86570b96250413884d310c9069e1f981a68923065c0c84245892209142bc489d8d521aac346838d113925d64a086a289b71be446d89e31416136c4a0494d820e23aa4a3c2c909e600223cfc0bb0f3e11d2189c015062524de11687f88c53142c407407780ee00222f2c54f13420ffa0e9c6290c7a140c4a481d30a450c6e2f2831a8dc7112c39386e308e1240e0f2811f02d1070e0e381c302ed0e460df839090db02ec110886c920326544ce48f783ce0a2a44ec2090af111b62368881844214ca436c0591385050e1578143043208da422c00708d226c2421c7350d49203e39a869a89e711ac10f84f2837b08840de4391933a0e421b8c371091918562348614837706ec4a644e985fa13a423847a98c36195c4a342758af6195c3d482750e29038e02e83b6805f083c3a3875f01c600bc38347ff87fe033c45547e5853226ba3f1c45509190e76000839c8fbb1d444ce88808f771e44004431380ca0c4a23dc29d041209c204cc47b01311d464ce83f88de30d3c494453b8fba1e4a285c40b0d51066e0cd89de88eb088449b4313933a0eda0c8c2190176064437f42ed828a267213ac401065a0fda0dec0bb0dfe229414583ff133a03641b0841c837323cc1e941a7914a26720cdc3450011065e00c897483230ffc1b082b102cf1e1414781e70349049e09383650132129c1868007000a0644189899d082a12ac49288850802065c17b849d07fe14cc050820502ce02f401089cf0aa6069c27c82030fe2291450e865b0cba195430e863d0ad611d409581cd0526203c2268a3a82cf026409383650626129c492888503220ffc4ce83af095610040cb82f7093a29a40b387f10a7e196c30e853a8253009c05c83fe813302640c8812706ca283c51340998322049c2008197093a0ea420a83af133a154c29b84f90252142c0cd800505d60bb41ff8533095e028421e80bd040a008c01080e90a2e0264373800f030206f40dc81bb047e05dc0a986f10ea21a5c35282a704ea230a3a8c9490c4a1c3e32b8a4a8de31a543518a1f04eb173413a450b8322049c1b28129032e154c27c899d075e100424e816705ee221449283ff14d214cc13e82870a1607cc0e6812b0d1a1fc42b2c53f0cb616d44ae450b8fe2275c51186ae88ef050c11d4129824e26740c88197060e066c09480bb0012) (ReplayFast.packedGroup 6 0xc041ae840e81cf0a9c28185d50c22196c476851b0a32139c27282cf01ce110238dc6f30e91179622e87e30e1a143c0dfc1bf06921c6c2f284d08fc7082c3bfc8d90ffd1dee45281a485ab0a9c41d415582aa1a32160c2c103ee0b520aac1550cb6142c3c9448f862e1f8a0aac68d003a1aa42fa87bf05ee055424e838d054e16d4103877b0256120c224859c82ab0f5c2fa840b07261efc1538627091e1c843bf846f0c56055433e477f862e0b84246448f85ee0f5c2fa8393071a12b431386010b8216d4039877b0256120c224848d091e0ddc18b87068c63081c2ce45d78a46175c16b440f8712103c220877f11d9014626984d70d7a1174105863100a11ffe3e980268e4313941c4840f0a421bbc476401d80560074348868f0d2a1b8c34b849f08160f5c34c8a07120a217c0234051804e0b2c3e9401d80560fa435480510d82278c1c683d7054e1b8c3f886cd11da1e8c32d801d0a8d1b8e42186e2803b1b3449d865d0cbe18b4309870f00391b8e38687d3004e082e3ff82210176233200ec6010d96275c390859d003a109c105881a80a31aa435884e100a2196c36f434b804210cc1a589a480a31aac20585f50c3a0e341eb805107261b8a3e9c021086602e40de87d300120d2e1a581288fff14440cf87ff08d2215e1a584d0908710c446c83490a1e277c1ff819701c60a14266481b8776217436d47218d9a1fc439088028dc7138424f86e28f87081c458478b832e038a1ccc6270b82081c039859d072e0e6436d855d091a14042bf474d895a227a397c4ad0e5d163e20585f30cae1d343df4579828e11f40bdc17f02f6077c0b44337820e096c0e8858f11d501c626a84fb0ace18b40e98857066d00ae06780710af21aec361841f086210cc01381cf07ae102c421865b0cbe17d430086130ec2212c483870f0882110c0158387020e206a2bcc69b0af2033c20f86ab0d520d661eb845708aa112c14c840b0a86196c32f85f50c02184c3df87611096110401583590c5515e634d85790d511c1602b8008842f17cc32b86070f161c1210ac3d708160e3439a865b0cbe17d4300859d0c261efc3b0887b042e085448384430aaa041c2c180528af31aac1c6820f0af1137624f87c30c461dc219bc71509ba0cda3aac7550ce501c606780710d621aa420f869b0d56112c294822507ae102c52588790cb617d430082e5077501c6358869b019e1aa420f86ab04120af41298070904b094c3bd8229025a2092314c4fb0d7915e62bc86550c511036002800704450146028840d074913ae27084ea90ff128c4f846eb8f321baa275c4a509d5032645780c88e4f0f5c39341d3893e074a0b3c21902cd21d623389ea908f001c4b848458806260a407c20912b11d7e103875e8fff14444a343ef87de24f23e6c21b13511bae0e586ea8f370e3c4dd43c786fe0f1a3ccc1cb12251e5e104840b11621e22393c051081a2132387c4290c5f040422145ab8a021b620c7c8b11495033e067818f0a7228421cec5ab0cf60a9c0ab81fd073916ae3cd89408387128c33e40cf8b56063c0e1802f0a7a0f8c067845d108916ae0c7802f0b5614f41f18137130e1004317847788ee1a32317c9870532292c32d86610b6a15a44b782530452173e027866a8b571a740c7802f0a7a0f8c336813712da100438785d288fb050448c429b86ca11fa0d7c25304b6199a0c7c6b10d36063c35481c3053609a4017840b08fa14c422e85b90b5606bc457814712a911f6529802f0c5e11f414c85cf0e4e1a0223ec40b0e6a196c2fa85c111ba0bdc241814708f918be20586ab148a06bc32d81470bea120c17b88dc85371aa40c7802f07ce1cbc205862e835f00c4522418f8d361aa40e1802f0f2e117452983e909620a642058a4b0cb6195433085f50b6a17042b585690f321a4412982bd07261dec14d81af10321d1c23d8159031d1e662058a4b0cb617d446e82f7090604ac525865b0b6a1a3414c877a8f2f0a644c386ab142a0e3432d859d08a61aca393c147113e1c7c27787fe8c9b11fc5078119946a046426745ab8b560fe230ac9fb0aa5033e0b5802f0b72193437e8531043a1e6400b8015019e13d430a83f68c9b0fe41ff819706c210744cb84f501ae08e4298821d0c2b280c23f45b9804627942a980f30e320fe41ff819706c213d41a7845f08fd16de46c896a868b046c24042df857a19b412d82de827f0fe41ff8361069e04fc3cb42df8d6a19b4431820d8ba20746107825b03a1070e0e182df04ce09a41068345114d083635289c3041a19d21a2c1c305be099c2db869b081609a41a245b791421aea16fc6af005e14f416f83e30d521ac422586ab09c2287434d42df85be1a6a2d5c3ff032e0d844cb85ab08390b7e16f840b068b26c418cc6610ad225b433542df8d3a19b414c84e10a820836330856912d9070e0e18319068a16dc18c82df041916de0e1831907c609ac1e7806d0c2911de41386688633094435286cb0d2e0c64326826b0d0d0d16106825108160d1435186c10d2a0a6410485b90ce609ac4534345841a112c1a2826b130e25ec270897f08ed0d1622583450d2213844c3897e868b102c15385430cb617d4470866904121c9a106c69d0d721a3c1a286e104d6198415e85b70cd9070e0e18a1107c6083418cc6a50d761a5c3e68674841b070c50883e3041a)) (q (ReplayFast.packedGroup 6 0x119c10f80270e1a145408f40b3856a10b40418431003a009c28a82c900121fdc23282ef092a07a4532816100220cec05983e6867718841fe40b381661f643aa80ef0ef50ad600e833b0dba173c00e84a70676225c19d801d0e86009c00e8009056a17c219dc01d0e86000c05d86ff004e0ffc1a4833b08e91d0e164855e8dbb1b743a1477b8a7202523aac0b30fb2042404b43e787ce1e823a1c01d112e1cce00483210d9e157c01343218a260c8424946f18dc61fa4378438386fe0e0c249472d8a8613841fd47278ef60a4238ec1e303be12520f4c1e503d212522ecc5d900111c5e36087ab0ce5058e35c81630ea91c463c786b28bb302ec2ec86fe8ddb1fa41fc46e3802e1f9a23ac197083a069406c84748dbb087c4ec801c8bb326842ec46cf8b861ce438e84948c6f07ac24d45478a8e1b02086c07f0219188e1fb83f90172170c17780088c431fa414645f186421b722e7c21f13b1058e1038694823f12540b1811f14c2009a2e1c49712c6124a2dcc3270e2e0022248c37d06f2124a246c4950702125a236c63b0cb61d943c68688881f173c1d242f188a612da028c2f900a109ee110874283e306040f84151839205420dec007107d06e609b86ed08fd04de24181c908fd047610380cf84a61d5a03bc26b0fd9011e3f8840e803b007421680cf008e02640de884308da01dc09b821909fa14cc03e82f10e5a06e4004838107fe047431b827b00d208f209bc01d085a033c04c81bd026e065c0128201008e210c2368077091a070c357840109221a341f182070b7223d435d45b9840e1884451867e80ef011c00e842d019e06f442181370802127429a88d7055201dc24888f3063e09a43fa83ff04f62922248c42d11ae0f3c18a831f00da292415d84910f3a1a5a248c68d040e1acc12985c2891b009421687fb0552003c03e872d037226dc1c083ff001218dc14185390a66048c0be41bd803a10b40678099026e011c01382c9041618dc4eb86af09f207a435888fb093e10741b085f1062a123431282750d650266011870105961f4c4f24047803a10b4067895b026e065c2dc81bd0132188c0234099803a10b40678137032e06f41e581a50132243c24887e908e9188e3a488d905061cca03bc42d11ae0aa41e7831f00ed06f621682c9041606f41e5890f013116e600e842d019e256c25687fb0552003c2dc8623004a05a429c81c08c47009c164863712c6078c49745b992b6008c1a585b8885f005c00a84f68133256c29982190296120404c86f487970da427a42318a3600220c8c2190a66146c00480bb032210bc1e58027007e08c42fbc8f7051d0bc617982f10be112462308491121d17c650983fe8ab70644004451b843e21ca28cc6a907ba19aa154c3cd079e23cc15444fd84d220aa275c25b0cd913a625682670af1124600e8491026d109e0d2828c87b30ffc4c283f88743094c12c86788387070c35843778c4621fa155c14509010aa644c83fe838f0f3447983f6821f078c0be407191020022028c1cb0571011e1a58026803b0074355402b8bea16741d182130422231a00ec051038e275c3f88047003a1aec35c86bd0a3219fa00ec047038e0144015801d0fe2275c1f4838d0552043c03886cb0d9e1a1c52783d714ba264425282fb12fe197432f82130c7a184c2ae87650e1e13fc27e407187421fc44eb821907ae0aac128826900e20dda155c3a108160f5c1c682ab052608dc11c812b008210642fb83a485570e8424f85470a92010432d823b0c3a24fa154c38d008e071c028801d0fe2275c1f483d904a209a44e88377084e1b2c53182a905560bf417d857112fe084c1088554884f275c1d08071871a127c205842709f61e343d1898f0cba197c17d838700e2184c3874427871a127c33b868905520aac30684dd09d6109c21485030c3a1b64274855a8a3313ec26e43a18d0a1b3443f840b14b10dde1bb86cf0d0e293c33a878d03fa1d9c30543778fe2103c2a389d7093e1c441d082fb093e0e342a4865b0cba197c33086010c4e184c2b483770a321c3c0384519940a2242207c6cb0d0a1b342518a5e87b3011c0e38051005600743f882190c8a01042a38293046e06fc0dd814d0512065c0cd870c808f1aa4015801d038e0144357850b04321ac4133849f07ae1acc3d484fb0c1e1c3c0234235842615720c8c0bb0f3e06441ff41c78056014437141bf837605340e3847483230d0c158415988662692028c02b003a1794207845f08c2014452986a9121e06fc48784610432272c11b804100ae0abc0c8841f071a102c3b085f10bfa0f643354051805600742f28147046a1aec35e80510cfe13ec0ac41bf84d206fc00c819712521bfc1bd834e846b103c230802b003a179448783d7029200ac10c80bb0322059c20f8293046a00fc036884b0bfe195c2858542881f00ac532801c85f3005c00a84f484931d9433e41bf8432064405d880702ce08c401f4159894621fc311876482ab08643a440e784d2017e10c82b1123608e40a4805f0035007635586b1003a0554354802b09f211bc27d80e70d32117410586fb0416154c16581bf004d039e280850308160f5c27c82a7040e094c39380e70bea170430083d700e61efc10382a70816094c42680490e4e15fc2ef840f083e154c15d824902b20be427382a10ece23b2207c3d710f6) (ReplayFast.packedGroup 6 0x1ce15388ed040e094c43e404785d2202a021c02f008e17943588047027e1a340a28169141a1aac359820704a60a9c22984fb12762304389865b0cd6010c2da85c10c021674037822700e622541cb81130db605620b4c3e500ed056603783c30e0e158a0a2c047027e1a340e18a0d0cfa1544359413f805e256c10c80ab0a66117c0ac890f01021602025c61d0831011e017804b008e023628d808d041604b609f802708d210c42878390816f04240688998811b008c1a540478d6202ac3468253040e0a9c27887f107ca011c135853d024e0ec41da84010082015643e88ec808f1fc40968046809700bc00780550096082c28d8169011a082c0d7866b0d561a3408380b6827f082c0ac8009004e02ec19d40b780de081c28682bb0efd023610c814304ce14cc4ce81c10a6a11d41d8404b8d621fc404681af0d1a081c153866b0d561acc357810700de13ec24f850d11821c8447287c50586012c1c388fc811b01540178143133a099c10c87f1001e19ac35586b30d5e041c12d83db00de13ec24f87a90b22189431c808d0dd2148c020815303e60ecc29a817c80ab00bc3f980b700aa04fc33a86c30d2e1f8c083806f040e0aec286413f8cfa1a3445186ae825b128433e40b7805e086429980550416146c3fc8159004e10c42ad40558d621fc435984fb0a8d00be34d80b700aa00bc1f2853d04d602ac091c8ff0d620a9c46240b780aa286405b410f893e24ca05bc00f00aa00bc091812d03a207842a9810f13ca117429980b707fe1d4425e82aa821f0154017800f024607440f08553025a16dc007802f0d1a0a9c0d7810f004a0df41fb8977080226740018793028a05a433081790ad207cc3ae866a821f00bc08789630a2e04fc29c81e3115e05e417683b283c327ec0f080f30ea205141a1845d09de12021a1c0f30e320f6422f813683c327ec1668739010e078429c8179028a1d444ce89fe83a304b402a802f0fe617c447f83fb04da117429e853303a214442878027016e0fe43a883a9026d02de22e80af016e22ac1a2822283a311742a982bb0c12261c26984ef073a1d4405089bf144904b600784e902d60fec22e812d11b20cac2e8412d88ba1e440b589fb065618cc0044123801e015401786dd0c4204b42a9834303a200844f2831910161a6c4c382991282196c33085b50ad225bc0d788c10e56010409583b50a7207040bd812313d10c66002800704461fe20e8c055001e0d0c2a9802f063209440e885530732159c01384010a2228c4498439992c6003c213812b02f2078c01343438aa600bc1338319004227940e087fd02d10c662a9802f021e074646c837d07fe1de44bb410f804e258c087412d8dba00bc15d81d1130e0c6407983f90802159c32d865d0cc216d42e0856912de279c15381af0fd6089c38b866f025a112c24f81d307310c664c389fb05760b3439c808703c209440bc812b084e250434f86690d1601bc083850c83a300bc1338087004203cc0e08751147605a2043c9fb059a1ce44b34055886210cc2a5808701560f9402a81d108ba14cc32483b300b2018411188ab13e5074634d83e50c860744269802712d227cc40b84690012267450b41d18c8626f405083fd117a19242358469124a064e004810b80b20ed202ac0ab07ca1a3402a8077144600c449d405580aa1a6a055c3e5123e018c1348901021501561078299010a0e7c1f487f109e2042c3468941137a094c460865b005a030c2e080550ebe02ac2c1410b87ca09a436981270a79021e34d842d086210cc2a580870632117432485330fde042c0e884d313e613241a183f5086610c401387bb0012064c15980370e050746007866b12da096c2ea85d30b82195c0e88953110e13a4348431986321b764b984e10ce608343604621944e17c2043c42d0c42261c34d868d035e021c26b82bd0cee1b14502806f0a19188631083fb0d0f003c27443fb8d360fec4f684fb0be118863f883198d360c644a0420d841a25b22f8c6750d0e1b0c352820d12ad109e4c3865b0cc216d42b4842712dd175e4c3865b0cc216d42b4893512dd174631987ba8b7b221423c84cc8acf2504476868a88f3221423c84d08287099c0a1454793ae1abc26e867c8a1b092c2e889b2897319cc35183370d8111d623c8126884f0a9c11340878d361a34043840104a626f440780a10082109a043c69b05321a3452586610ad21d6408e82bd0f3a021c33544278ec60eda1fdc69b05321fcc0e189ed09ae231433a868703fa041c2eb43e789e2049a19dc4310e610ad6286891084f70c9c2e1414b8e3e20fc0a58019061506fe24882ef0b8502ce269847f0fe1015e00e805708660b2c4e785cf01720b2c21980210e4e08641fc86ed032e109a035c4650929015e00e82b5085a10c405984ab094e294c0b1806b000a088405d8027037e17dc164820b052609ec29b853303021bc411d84490082015c35487f10a8e0cec3594163800e009c1938515101901ae15a842d0106007405984ab0022129c24e8431004e082c00484650a6a14dc532806b0d661aa408fc16307f6047c2b3865d1321058e3f0865b0c3a16d408f81630d29047e388867d02661a32059c2b5086210b400e811f016600140138515059209ec0f28349864e126219dc5bd0cb6197433085f50c5a15a425c832d125210043b089a6823f)))) (q (q (q (ReplayFast.packedGroup 6 0x1abc26a844d071a083c297859d0aee19f42b486110c7606dc0fe82590eb6241c40887a6834f00bc354405d805e007428a8057086610c421684a708b620b402e89fd037e11fc09b853305f20f2c52640678956019a0cdc06d077905660108025139e118c367410d821a0ffa094c6730d0a28e4305412789c2112c432853e806f00dc004410d86f20bbc1ec40ef93ca03cc2a940cf88b614ca05bc35b06ae110204cc2650c69023622d84910f6211fc17c81b880e3154c09f807108ca1b3a038c553059a04fc0f5834880d71fc432b857b0e161ef438a897480cf14540b0849501de126202ac63f0cf9010e22d803f860e256c038402f805e00fc21683df0e4626b419283230086016c23185090dee273c486803b00121f0439c86cf13e602dc03e85a1094e14dc4d784d30022027c20080410742015202dc98d069e0f6400b843c808700bc21689ad06460c942e7808d0bb100fe017803f08c614240468047086210cc021802713fa07fc41684790995011e2848463139e04fc1f7832711e2124c43a81eb117d010e01f808d005e1bdc2848463086210cc3248163076e268c01b886a807f00bc01f804308b6129c299804700b60c1c02e813f07b227f413d803d092e00842dc895080bb10c4219827a80b704dc241899d0456046c1db80370445011e017845b0a66129c2e78a6504420024183813708fe20fc4ce8169076e0be4033404380ba010c01f802f0a6e016c023880b000a001c2328533108e099c111405b807e010c02e8885005e10c421989fd00b614e452d405d8086221401f802f0a6e01743a1880b08ca0c84094405d807e010c29b802f0b9e2214218843313fa016c49481ad0b85016e209892509e2049c2e14043808600fc01780cf07620ed4278899d00ba02ac13580590566016c4ec81250236073410180250042058a02ec0cf076a010c01f802f00d604fc02e89b910d200141ec405d845a017429989d9035901ae06783b10802010c01f802f086210cc08684ab04ce26e42a58005004e0c9c0b08498808700bc2e7803f00861d0c06783b1076a1fc42008159015609ac02c81650a6e026427c806b0011056606783b1076a010420087f1007e0944017815904ce01520bec10505a105661368a65028b017444b40cf8a7200fa021c03f0a720ec41da8041008602ac1f984010fe210cc218803f04a200bc29b854f034e009c298820503d20a3414985490cb616d4114868c80870ec41f9899d076a010c13389b90a9e08840d3404384da08b415785f70df500fe017803f0086116c2538877060e14cc1d48763007a0024090848d13fa125a021c03f019e0ea43b180a100861fc44de869a808700fc442802f019e0ea42e78a1b13be27f402140cf87ce14f2021c02f0b9e22141d489290df6145400485350fed00fe017803f0086116c253813708fe26741db84f506c6268a021c03f005e033c02188c907aa04b420083b700821aac33583370d3504b637c86610ad219ac4b6869a8173154c07983d907fe0bbc3fb40438172033c01f812d0a7a0ec41da87f10802010437c865d0cc218f42b4802f0e9e04fc3f9804312de191c0ac814502f300842a980f307b20ffc003846505de22fa0acc163004e25dc00485150abe11941778636825b02e4067803f07aa04b41db83f7133e0104196855309f21fc43f984b902b21b1435383370ced056613a87150b2218b44e9894c825b00fc096414f8e9e1be432e863d0c5a1d9435987150d09051627c8248827f144c30a40ef88ca0c9a05cc02f086210cc077803f01720ec4096c401021b1be43308569017719f44ab869a817300bc0678431086603bc0b1841f007e02e4189864710021bec004802f039e0f5429a8465037e0ff4200899d03521be432f8613088611040808105102102e601784310866058c0a7805b000a009c193802f0a2a14d415984f1093207940ef81cd133a0edc02087f10fe61acc2eb894112761a2a02dc22300121194299403f805e173c01f845b094e21dc2998a65026e0f94110883f133a1f742a589c5033610cc0b08026807f033c05c810d005e10c421980ef0b9e00fc5328647035900fe4038433086204b411080bb004e00fc2fb82c900b6229415c412d805e173c0a784330df6002429a8465037e07a438e812d10de0eda096c4f10fe210044ce81cd0526152432d861d0d661abc33e888d0d1904361d8854f034e088410c89b881df12ac464854b004e05842d0849908ca0f1a05cc0cf001e04b4086802f027e00bc2e787dd028a02e2067c02f07ca033c46486510866004407787ac817313c400a814f017206b413b40b98e86154c28980b9004d04360178743095607040af8145001204342328321082a188a0a2c005044202ec4d280810dfe0eac01f410d8012119439982cb017302e4086412d819e00bc464812d027f29943238896825b0ed402083b108021fc43f980558d1a081c1538054819f00bc1f280ab11920ec43f880110802033c076855309f202663a7846d0c3a026431c865711da281a067c0b70f5902663a786b30a460a7451c888d0cf9010e40788ed0d46065433d402f805e010c2168099025a0f7c15481c7015621b4200813f12b6243c0048533060e08141f080410d1a0a9c067413f935a011c1f08041027d04b6105851b025904fe3f8813e823b0a9c08e413f8d1a) (ReplayFast.packedGroup 6 0x14fa04dc5e30639020e031826907ca00440a78783013603ac085822d0106232c10e830911521d2c11d410b813609a41f2878301d6042c4e380828737221432788f90991089e3a08226831b17742f085a9003e1554009818d084a0e6c20343ab80c622d21cec3e504d623221c6c21b07190e6619187f6851f1e9435841a5851e17dc0d2413384be1b8415381330cb50cde3ef83370f250e5e28c840e827b12b4230813c872312b43fd8686871b08744da81ec86630ccc198433f8cd60cfc356437d8d560de61ca86ac86e32104356436384ce08e20f6c1ed09250d6e210860c869b00bc40f404788b6099c0a3804702fe07140a388b8847b016c2214231895a003c2bc422189561fea0f7c00708ce20ba0e4c45d0a361d2441f82210ca506f6021883e8343123424b882f13fa06f20c8c49f0a020dc4290414d84320a3a034c219029a1bdc034414d843200940cf85f7051207bc44c81a1047a08e428d8533032205340e4846907be006440b8057069906ee26584d106c60d320c8c0250432146c29983d1029a0724234819100320d3440b41a1843217dc01a87f9046101a610c81a1046e08e40dd8289051e03cc0348026834308641bc81bb034208f42998469001228a401a828b06b6009c49c80fa86f30a2414780f31132009c1adc4350a720f3a034c035019601a405f83df0856262a1acc36507690d5e03080d90765026e1f2826900c6026a1a7c6110c1e17d432b82a312be234a1a5c70f088202a41b785ea86931ab421086aa868b0e3c35643438aae19aa19fc79b0d190cee1c78630866f1cf41514327880a0c4e44787d483c3116c067879103c107260e4814c83c3078418942df88c6142416f88f08617118c1b185a306150c4e10d8a0081f703ec3db430b897a124a096c7f11106101409642f3805e1afa16ac1ff0cde1a4434087930ece0b52176c11702c90b7e42784d0859b0f6c30642c986ce0ec215cc3b107660d9c36842b5837608da157c4e10fa90aae10385ee8553073c1da429d876a0d943d7429b8d1a09de1cf866b005e1ab4285879b0e7a1e4a0f0c21b0ea626d40f042759326204a0f6c1ed092d09c61998505096909963cc80d908d20d9417583f10035093e18383b70f3212120b5c7af076a0c2420d40af8f2205ac5328009060e02bc42d424b820a031416b422d87ca053c05589c7123e08ae1b2841a844720b4191845b094e214408b816f0295085600a841a841706fc3394203831209c20ffc4050d7d07ae017816383d6058c35a41f38fae1afa0f5c1630f91079e3b9866e83cb0a642a241e3914a1db4145407d87660ed41b2830d000a0ba440a807d03c303e41e641df839a26220e8c4011229073e1ef88930e45073601180f90e8a26b2019c3b5137200cc00281c18e46290c1e841bf80de0f6c46f410b87ca042a0d4c117105d04ce09984a509c214aa0d3c0f902f1065e29882f482f300bc21c4163871e0e3435f414f80ca09a41f2899b013d04fe15381fd11a20b3a096c6a112a61a4a07ec54b0a9a03f2086c02f09a2049440485e9004a00842b940e1879a0f4421a84370076002401385110cc502e62878509065102be22e88ab090a05240a0889b034501ae07080df049501763f2867c808f12a444f403d88b62732017c02f00ba00f400e805700d6273c284846307de02bc25381dd115a25e40238851139a0fe41e7830b025610041f1847f09a6261c05c8477128203260d7842681731a74275873f0d1d02be02e802f003a01ac2848463139e015c01e88ad12f2011c1fc83cf015e14d424a40af832e1e2c42784ca808f00bc02e801d00d6015c023409d8d3a19fc043c29912ae1d9c2a2406b80ba021c01e8027005e007403584a7011a116c02e83f707fe065c1e580af0536006a043c02f00ae04fc00e406b805e015c02e806b0802236c1fc80a1019101ae01780b909f21534043802300ae007402e809d0d360324050810d07fe0fe4196806b0b7e0f6419f82f3041e0af420e849701a6054c07e806d049d047e15e8253048d03263f889bc813b00bc02e80b909f2021c02b801d095614d429b801101920cb41ff898d01d2027409640c98fe2053a05cc08700ba008c017801d02f202e2043c02f00ae00f4166802f003a00f402e89610aa5019e281806680e307ec26c852280cf056c4a4405b820e19aa01ec05d005e007402b855f0a2a079c01e805b08c605644f784d1094e14d43c5836309ee0f3c1fc80150879016e02e803d005e0074010851500ae157c0f581c10576009402d83d9079e0284457853507c614e4367800f0a62116c23380870c8a136c32a86610ad615a434d874712dd00f602e8021005e007428a80570abe07ac0e08025007a0c9c478403d804a00bc00e851500ba157c0f5802100ae070402d83d9004222bc01285150abe07ac0df816300ce01c40d48009002214dc01e80c90c8a069c08f86b2838f10a442441c1800a119424d82ef12ed06fe22d88b280bb017437d41b98532253a02ec05d041606e434d8299005e00740db840b0e6a19842b48054837300bc00e805d036e19fc105869d0532118c28882bd041e18fc2e585d2836f118c25582b4835b0d6410a41a785be1a7202ec431085a00bc00e805d034e06a6033874e834f0174359802f085a294c017801d085a10c402b81a7083e073c033869b0d56)) (q (ReplayFast.packedGroup 6 0x116c24a8851022e04ac415800f148a03240a5890d0259032602380c8825b19842b4845b01920a6431a8054817b04c401e861f005e1f7c3f88927026200f430f80bd105614f401787f1025a1a341ea86b30fbe1aa40858531068a0e9429f80410cc208e411d8569052604ac33586af04b6041c3c7851d05ad02f601e8131017a14f2096c7df0fe204b2092c493064a0f3c2a980f70d9d02f609883e3007a187c092802f0a661fc405e412587e204c427c8399139900f609283f1026213e401e816f08b6088c24a416f807a00bc09287df04421fc4346812d82161aa4081c345068500f61f8813109f2040c1cc803c8207099c01786b309fe1d3c0814125805e088412883f1026213e41cc816f0a62116c2338247008200d45148a330e46153c0f1869b0fe2203c092812c848f0f7c3d782c5076905be098822107e213e41cc849502de1c8c3bb853302c22434136416f87e204c427c839913ea1a6c24a815304a201b40b78a2902be19f40fe82bd041e091c2e085d5102505be1ef83f1026213e41cc89f50d36125401786b30f5e0ed4200836508360c3417c848102de092a12cc4d7010d092e26b829903ca19842b4805484431acc134826b04421a6c52b867d06b61a32110c02f04d20fc4356824b04b2116c3f8866b04420fa212cc13109f20e644fa424b8d1a101412c824b0f19096634c87930497098432f86610c2615a427c82a7020e26cc16b82bb0a3e154c20f8444819f08640674131805e1acc1f884a70fe212ac24e819507e2129c255849d09fe040e33e87f110c207f4125866b04c61ab435782af0cb61974330861d0c7a15a43c787a71112040c09882c31021092e0fe801104d2053c491865b0cba1954330861d0bea18f42ed85690d521ab435783710f1e04ac098824b0546010411d821904b209d434d424b83fa1e9c21d83ed04b21d6c1258810829f09a41f2814f07550fc635884fb0d6507e625381f88293093c0a48737076a08e4183890c849f08ec127823e87df1bcc067424f8a62093c486421d88c208721f4c74f03290f8606a828c86ef0ddc520413d89ae04f21dec5030b550de6270894086b7270449d425d88121cd212ac25504ba199a1a4c2e9107d0b5641b81a0809f19c402786b6841308243c442c7880a0e5419384b312f9074630d865708e214fc17b81d0832b1abc33e81950d190b161b28924856724b42a140f1872a101429d83ba80070acc0788002856700e4078800484e3088c3ca425f873a020a049c395012508c63fe8a32843f0f940da421d88be28ca10dc3e50a7906560ca86de8413173423d420388b212da0edc20f0aba15642bf82c50405038601780e08393081c28641918896064209fc44b09b903d612f813e81df03d4077413d89461542097c0070279047e2298270817f082408f4067893e019a058c5090edd00260588008816b02d4004405980b2002201ac035001100a60148008800b001405f4003800602fa060c6bb0d3a18a42d6408f880618ba018c4d3115603040178065017212c401886a90692023a086c4210d59023e3ef853f0fbe058c32d85f514a60e941d1865f0c2619542ed860108de110405b86ab0d1a1ab41dd885d10f60b9404783ed0f2e0d2a018c02f017200c425687fb00ca134c22e810c824b1d9c4b7410d8a6602f610286a90d1a02f43ea865b0e1219aa05ec8270ce102e601884ad00ca00bc276845d01721fec1ef8033060e073c29988b701c102e60188169007700bc08686aa80630194017845d00761f7c01880b9130e02f429e825111fe291c113812b0f6a1c7a05ec0b9005e00ec03288ab0182134c4c380bc817300bc01d806511560304269845d017214cc10280bd8fbe1274092865b0cba19842da85c10c7a15a41d081db0d1a19f409781fd0179049647687d50d2502e622e80b90a65036e2b2869281730194018802f0076134c22e821f0de620fc17482f70172022452987df0d5204ec2fa865b11da1a32044c777079900c6017803b00ca134c22e83d5038600c41f18533040a1ac435485350172022437980db0ea626da06dc45d0a6602e43bb802f0fbe22ac269821f0de61c0416580ad107e0ba427c84bf05ee0f4c146806d0526152432d85f50b26189c1d188e30a521dc205cc02f09da117401285110cc6052c41f840d05d6233a018c03b00ca00bc269845d0062256c05c40318fbe00c42b340b98fbe1ab41ea87d50cb617d4354813b05ee14d441f408f864e1ab201dc02f115613b422e808f0a660f7c32881cf060e00ec00480e1024a168c05c84d0811f22ac017806504360f94030801109a60874047809f058e14dc0e482b30b76036c32d84010acd0876455802f00ca086c1f280611331086e08682d480ff248403f410d86f20336356866b080a024e1ed835a811f01841f2809680cb1d2410c84ef11561174032826709d2051c11887ed095a0e44049808f012208fc0b48483019a283c08680eb8a22143c07e802680cb1d2410d821d0012086445584d3077a019418383b7080203aa1dec749005e134c10c87df01d502263f983bd0fbe0f840fe853f04ea196c35086a50cd2169c2e0838f0946055c1ee8769049a02241d243e7857a075a1f0c69b0d060f6615e81d70cc90f2e355860d0cd5015602a869a87871adc34e81d70cd90ef63ef810b8bea196c29f40eb8062) (ReplayFast.packedGroup 6 0x2cc2998a650a7e08bc34d865b012a0964300819a80bb0e7c52982a5025a00bc356838f0fe21d3c10286ab00ba061a090c39f14a60e3c017840b040a1aac18a8207092614243f881c9064e25fc32d865f06e617d4300861310420b6a05dc54d005e1ab41c7839f017604843fd815f009e0a94529802909260c5410286ab0b1e17fc4734205873e294c10286aa80530e7c5298487071e1124232845b00521fc4355832712fe08141088822824302ec2a7854d081603b40968121092a116c0acc74f03921bbc17041218f7204844ec41098e9e1fc40ca40ed88c6056424a87b912a2276205dc54f0a9a00bc356840b094e12ac29b8535002203b416f8463036e19842b480bb0e86009c172842f021209d43d642e588c602c41a389f4836f102c469853f13aa06c414984d3043206da170c24909c21aba16fc4ab094e04b40e486ef093a129c06e4187805e1ab41c7840b073e248c193865b0cba195432f82e30bea18f42ed8613074a0e8c12483ed120e00b41aa812d09620d2a06ec7f1049102de1c7840b11a61e0432d86550cbe17d42ed8613074a0e8c1f583ed047602dc01682dd01ba0c0431585dd0b2e0c4400f80a9067213fc0c3871285b70f5c43882e5108906c639687d482cf1174018864d02cd030e1c7865b0caa197c2fa85db0c260e941f68775120e00b402940a9805a030c05440e58cd6013612d83e6808b01340228403020e096c1c787d50e6a06c41ae869b01ca084410c8533089216c20e6c49f0c4a18e439d87d103220c6a0a3c49f0896181c2bb88590b62222c31286390c5a074c16d86030fa20644038c071031902461ef802f09a61fc4048850f0a22009c3bb81cd135a245401988f3127208543fe8a65034502463f884d3005e051c04883df06ca0d8401983b509921ff42348a3281230244492839a85af0b5c123846908d6016216bc2d7073607342be42d7805e024448a801906c2038c2648a350a1e1ddc01380790e45008601085528473117c53241bd8b9e116c25381bc82cf11740188480800b08640b382390512032c01a82cb00090b1e11a8064858b043434042b5805e1ab2152c6ab021b00bc08642a38b460ca41c084c883bf0c7c3e541cf8d820abc179418d89f6200c17884e30a46063417f417b89c207f446a4147922a1ebc0e7839b0c9e28da097c91503be1eba04cc26b043502461ef89150ca2106a032c4ad025e099c0a3872f02f2003c048809912aa272c11f890d0e9a120c0e5830500ca13d20bcc147095a099c023817a804b065c3794021804a00840bc41bb8a5a1ca42fe81ba8353116c0d484808147028c0528189030a0cc2106c66b041a1aaa12cc6810d8a07fc12c425184a219aa0efc1df039d07360e681ce84f71a5c34c890506ed09860a4805908be1bd20a4c3e504d20522128c3db077d085600c8214845b28cc1d941e1845a0f7c0f0424f804a008413d420b84161b1a126c4a50c9509161668405005e1a4a0f7c0cd0d55024e33a86c9080a024a0afc15f03dd08d60a3891704ce17e41d6824e8233117408c848483bb0e2c278836a83931fc429f41bb848a0f020dbc2b50995031630286570fbe1e3429f854307da0fac27384e5018a0b8c1b9883882fb0a940be41578d220e54349413b8fb61aea095c2610d8501be128866b040e01bc357844b0a5e171c12681570cf90326268837b037501ee232846700f5000e00183d0813309a443b84a708b6026402385f90192051c10c8091141e0d9c4ca81eb05be13d2092c2110469040e30088e881b71f7c081405f83560544265404f809e12ac2318509092a057c0db8124809f0724255850904d606dc231804f073a00bc3ef84930546077402f85a30162134c0f5812b0276036a0f5c48305d21c7a09dc4ab08c600bc28481b7009e07241ce87df04d6294c15181dd00be124c2d180b109a604ec0f583150a7e196c30088e682771afc35a86910faa094c10382a70cb6089c2fa812b10a604ea151c6ab03d6294c231850909260c54017810d040b0eec2ff86570d5a0abc35741f394ca1a6a0e4c66b095614242318493062a12540a981b7009e00bc15186bf03e6083434d81c914ca1a4a0e4c107040a072420f82bb139d0a8e33584ab036e013c20280930d5508161ed85c4824b118c2848495092600bc29988090616168c2658019109d013e2318509092600bc1cc87770b5e273c092870105761f041f1869b0a66242c3ef81af040a0a643468a510eae0f0c2fa8397071e013a13ac7771391072612981c8843b087424142658692211a131c6190caa11cc2a0812b0526276a115c26b00c622a448f80ab076a0d5c115426188961b0212bc94b02c9095601786ad080a195c3c44251844a095412b866484970b841f5887106aa0b9c1b98301107a0c7211dc3870846110209bc47f026e13d2111c2dd0601023e212808e84430ecc1da8265061903962b085750b36157416e80e482df113c053882910aa0cbc36c404b855e012c32d414b860e1c6a0a4c063029104c602c83b2825b00f43558131025a0fc401e802f090e1acc35684d708420b1c0a5820714a60e74041868c829710843ea82c7064e196c10982110c02208c1dd4131825a00bc066412d807a00bc1be411789ae1f52064c45b113d02f62418117107d00f61f8813109f20e6401e80bd07de1a6c30f802f0fbe))) (q (q (ReplayFast.packedGroup 6 0xac1dc800b004221fc00086af072219f2016c40b0a8619842b48001147d004e00983dd001600bc356838f08161dd4308860f0c2e184c2fa86570c0a15a41d280450745004e335802b0772008401786ad0026007e00086b080271abc005802b09fa127413483e300260864010802f0d5a0e3c205839101ce08e40088017116a1c140a082370526150c418865b0caa189c2ed85b307d600c4196891c8003112c00040138016089401786ad08161a6c01683dd0026138427384e504ba0e3c32d86550bea176c1f583ed080e029c2b085750b12177c0298223074d004e016839f0a3200bc356869b071e102c1cf89230caa176c1f680a5014e101c32e863d0cb617d4193802d07ba00ac005822509fa127400f8047002600f447e8526808f102c00f835507120e9c4c7852700a607542c3401f86de0dd44c74013801600ac27e849d005e1ab41cf89230cba18b432d85f5044a00841c7840b00260e9c02985830b12161400f856103ea0a7c3e383bd0d6100f6016843f005e1ab41c7832706de0e2434d840b073e248c32a85db07da02940538407007a15c44088311117624cc16e833909fe166201ec02f073e248c3308569053e23f415e82d2805b1a6c015800b044a00bc356838f081600b4220823b0712011c32d865d0caa17d431685db07460fac1f6840705ba029c052801309c2012c01e84b1067201242f6404b871e102c32a85db07da029c1f5865b0bea0e8c16e840700961b942b884510622166419c404b871e102c32a85db07d6196c2fa83a305ba0a7c02485ed0672179c0d940498816162c061401385ba0c0431585dd0bc20c4400f8013067213fc0c184e70405011e34d802f04ba1ab2016c38f0c22183c2fa86570c0a0e8c29f8a4513aa0fac17b84d3065a0462015c02100160a94015869b044a1ac40d686aa8057008435880210056070c1cf8a53001609bc152802f0d5a0e3c20586ab0cfa0f2c0fe8269008e039c1a9802d09ce248c0c381030cb500b61c7840b009217cc32b8605042e0e9420883ed08aa115c2b8802d0aa901262d285ff0c1e05b4483856e808f1aac010802b03860e7c529826f054a00bc356838f040a1abc270818680570e7c529800b04320084152802f0d5a0e3c205826700ca0d3c358823b011e1aac10286af062e0abc2708981024a19740e9857e80171a3402d80470056008401786ad04ee02141f180770386094c2058793040e0e3c32d85a70b3a115422b840b023a01242ac856d0cfa002c3b540478d1a00bc356805b0d5e112c19d865b055d00061c7840b055e138424f804b0cb6197432b897d12660454313863d03a6084c17d82fd000215640c881cd0bda1b6427d842506720c9a015c021005e1ab41c7840b054a011c02e83d700f61a5c4fc8695055e13844c0849f0cb6197432a83270c0200ac0e981bb06e6071c2bf407b87ae0e3c205807b0cb6195432f85f50c02176c30983a50f7e0e4c46f83eb07da110c43d808701be16743cb84df0151021e1eb887107260b9c16d407b88161e4a02ec691039e04ac3e14047808e1aaa02dc0210d61011e34682a508de00bc35683d7071e102c1cf80f10f260a9c062865b016e17fc30785f505b500a610586c0804300bc356839f00520a9401089d1071e102c1e54029804200bc356838f073e105c20580290956013c02387f10a32003c02d832506460c3c1a8810b00ba07741d28267122e031c486804107920d8c51082b10df9016e014804f008e1fc4010802f00b60176205810b067d016e02d85150a26009c3bb83d300f6008401786ad14ca021a02dc029095600841cf8519009e011c3f8802f0d5a0e3c20b840b0732124c24c830f089214c40b0812d09e2042c3bb81c9074a036c2a983d30cba197c020868d01f61ce44bc863d0c5a184c1b1836d0d66023c15884b506a60cb41b58385088e149408288fc808f00a422d804f0956008401786ad071e102c1cf8519001e011c046805b07de0e6419182f50a2a0bdc0ae83a300da17ec2fa85950cb624ac0ce405b805e021c3564029805204b404a805c805300840148487005e1ab428480970a6e129c25887f3073e1464205874f036e197432f86610c7a184c2b482e10476023c283805b0581025e2848029012e0e6424983c701da273a04ac021005e1ab404a829a812f0084014853d04da0e3437b80210a7a09b401786ad025a017404ac0cf010f039434d405d88160562014c40b08c6116c0968158804302ec01786ad071e102c010849d094e12ac29b82df0a12118c4e781b7083e19542ed83eb065a19f44b4808703e60652010c0bb005e00a4027850908c6273c2498495070600841cc877703d20322010c02104ad00a6243802f0d5a0e3c205839f00ba1fec0af82a514a600a404a82c70d56163c2ff868d0d661e4c19b820709ae1e8c32a885d12fe176c1254095873e294c243838f005e102c3f881c9040a048419380c306e60b8c04d858280bb02ec1cf809500ba13f4415810908b609c202ec39f0042017422d882d0f2a0bb40f540958176102c1cf85130a2a009c04a80ff01d2025c1528a5300ba1e04221845b0526183c16a87851459025e1f18274812b1454289802700220e7c04a83e309fa01e404b87d901f9025628a8513002200bc356838f08160e7c1528a5300ba116c16a826908fa07b418a89fd03d6) (ReplayFast.packedGroup 6 0xab40ec8009026a2042012c0030d5a1fc43ea865f0c26196c15281af004a1ab40ab86910cce101416640258b82158c00bc2070c021fc435684050052005c33781e7011601ca00bc601002d0086255815f0037116c255801f073a000c1f78043064207e409b870d06d201440254017872a06fc2ce844d0ced002603582c30565000e00f80170a36002400180b50af9000e00480590ff211a41438003099e0bac00d88fb10cd006e00487f9050e11a400184cf05d60d0401782190836014a001c05900121fe4143800311f60da4009c02f0835000e3fc82190012000c1db83b10196087a001c4d30ff2086428d8303060e0544009801b038a00841d98041043200240508003054a00bc35687d50caa176c20283ed023a055a010c7f904320f9400785390a6a05fc1f44013802e0024056857c8013005c02c802d0ff2086400484bf051a072c3cc801306060c1c27b4013876e0ec406a821e8013016400b802d0ff200240108025076a004c1db40258606017400d4013805e000c3fc80170752106c1a0801280470ecc1da83030835008628d8059002e00b401780090ff2086423484f9008206d41f280210332131400d8303004a0ec437a83150802142408e86950d2e127c093402188d20a34267872505d60ec2004c059002e00b4234800300120184068807f01d5004e01283810a120caa004c059002e00b400482eb098a23ec1db4009802a016400b802d0ff208642348003099e28d401786ad00120f9400780b10a1e0cac14b81ab040214e429a817f0025002602c8017005a00bc32883b300420bdc20087f904321ab405881b10cb6187435784e1051d000e00b80590a36008c0018027001200b2013c3df0ca211a417582e9146a0222001c0230a36005c02c8003003601a40328027005b1bcc26189f4804f008c001801b00d2005c3fc846906060d0410c81df146a06d40138079005a1c8a032c0350ff211a41a08a6a8007008c28d83df00b2066400183b10f5e021402ec5310de60bac504400380b2008c0cc80190006229437986e70835000e02c83df0046000c0cc80190a3609f4036841a80070664144828d0a621bcc50486e705de000a011c3df002e016425d805f097e12f4375853314ca27d41468023003622ac02e8065004a0ed419182d710d101961ef82e9079a0fcc10a405d87be0ec4174802d0799008e00a88fb0571005e0328199033e008c29886f3002e0f7c02e805f00361944174808880bf0da4164405d89921b5c1a086510035005e03280230de60864298805909e600bc0cf8199002e132436b86f506820bbc02f801b0ca20f94356800f0a7214d4100817f0fee004e009868d072a01bc049401780461bcc03d82e900ca020410c853100b213cc0cc805d076e0ec41f2832b036a005c027808709ed017601186f300f60ba40328081043214c402c84f3005e066402e832b009e038c043c53504c9020602c807b06fe154a03dc0650982008c3798531052e0e6c0cb405d876219641b483610991008e02c84f30ff214cc3a480870516008c02e822d07621b8c492405d80b213cc3fc808700ba0234510405d87be016427987f90046017404080f90aa5008e02c8087051613cc3fc80650332036400d802300f6288403481a70aa501ee02c80870ff20232011c05909e601940cc80870516036400d87f9004601ec046c23103c501ee03d8a20810f019402c84f30a66118c48184490e921fe401786ad033e0664004803504fe006c4778069035602341b282a5076a0f541f28086811b0164279853308c61fe401a80650332002400d80690e9209fc47781ab033e240c224802f0d5a01741d983d5054a021e0078539040205dc009868d072a0aac1df406580b213cc032806d0a62215c379406d8ff227dc148406580b213cc032806d010b1fe401a829080db01b403280590a62086437984d105d60ec41f281b510d20f82036c05911f6021420d406580da0194042c36906c21332032c05900da23ec032406d876e052c2de406580ca27d4327841b076d019622e841b00c9016602c82850a360a0c3fc80350e9203cc2be8065001227dc386841b067a1df426640658b7a0eda02cc51b00b21fe4140846900ca0214268406580b20d1c386405993ea118c38d86f300ca00bc35682bb0596153c202806d008228a402c811d0e461a441a68157048a199a036c449144201b4123808107ca064c17b879d0d2e043c34a4085859615f203dc06901020f941ac805c80d30f7c14e406584321fe428d8a6502aa08c451080f700ca15f4034819904f223ba034c14d099a1df41584065898e0534158836106be0eda02ec3e50261016e32b87d480a70ec410f83b68097005c18483b7036a21a401b828a8093187c1ef8033076a08cc10e40479006047c19a818c808b196c32a856b0bb60fb41f580a5014e0cd4199859d08b2076a01ec02f0d0500b6288877680570c24183802f0172117429982a301c1008636a871a803f000435440138d221b040998680801704b44ee81c8800300ac1dc800b004200bc35680010722007c357400180560004009841f0772002c010802f0d5a102c1cf803d095e13f43f9866b020e0f9c34d80690526150c01686610ad204a201ec03108ba05540b38533121a00f429a83cc807b23cc174811880031acc01086b1005e1ab4495865b0c4e)) (q (ReplayFast.packedGroup 6 0x1dc2ce813b0132127435886af09121cea004c0030d360af40058253001a170440c8153005e1ab41ca810d0c0200040028987095600241ce859d0892125c18a883507750026000804f00061a6c15e800b001a170401786ad072a1eac08680090ced0036001869b005e1ab400582950cb61722003c0070d5500060008007000a000c01786ad001a003c253845b034202f41838a470036134c02d85d300a9003e00283a100221a5400786788023001400380030d3600bc1d082bd0d5a261c14a8011057e18fc1678681058a1a140fd81f7072a1384202818f137a0c4c228816e8023000c34d82550ba50036358800500061a6c2438122800300bc00086ac800f007c1dc800d090e001a006c00b001a11bc1dc802f0d5a000c34d8253052a0af4002898704aa10141f382b30b7e174c08e82270412040431f82a10226044409c80bf0b3e163403a400d801a002a007c0030d360af40028a4702f500360028003130e1a6c14a8253001a003c342801304520104008401380061a6c2da865b06f100461ef80050006091c03483b50f6a0c32007c25300061a6c14a82bd07be0e7c002898704aa174c431817d005e1ab420285c9023a196c32a80410b6a15ac03483b5002e1d1c186839d014e0b6441286ca801b000c34d82bd106617542da86410d5d0006001869b057a001400084050d1e03d433f400b8d1a001600f800504d2053c10d83e500c602ac0088173045608fc486835700450016002800b00061a6c0068267007604b400789d7005e1ab400f839f0c3e024424e840503ca196c32e86550c3a18f431685db0d6612dc0c2818b03121ac435780470f49003e0068267001e12b423e8178801b002c358800b0006000400281c30182000c34d800707720832002c00b001a001400e86ad0cd6000c026869a800b003400580030d360014106400d800609a400f814f04360f940318149002205cc11f82b70441002e00586ab002612ac00884a70002000c01786ad080a00340a786b909c20272006c02f002612ac00640138002000c34d84fd0026099c30f866d057a13ac01781d70d59004e27e802f001b1ab420287f300061a6c1ec81b90e69002e00f800304be0ee4106869a8013083c14c84d7080a01142a24007800e1aac002c02f00060f7c0028009025e0854005801701c6035c1d7841b00660d843fe823108d2068a005c3df095a00ac024400982d20b5a003c0030d3600bc356820f025a1acc20284d7057a0a640f2865d0caa18b42b5880305e2028c139400580060f7c002845d006200ac2998651076a121408d80af063200da002c4af0c3e0b5c00b826d126e08c2001c001000a001c00486bb00061af402b86ad02c600343d9846f0fe204b424f881d0fbe045c02d8327028e24cc005865d0caa174c31c8333066a0844121824102b618b42ed82a10319001e00286ab001a001c0018013005e127c00a86ad025a0e7c00487b3000a0e5415280190432098c2fe825107ca08aa00cc395093e1f5432d865d0caa1874313859d0c7a18b40e985db0f4a123c3e88207128606440c68698802b003400187ce8027000c006846f0fe20024006824d000604b4003839f0006002400687b3000a04fc16286810d1200f41ca82af00b60c9c20281470cba195431c8333066a24cc108862d03a6176c038400d80121ac400286ab005e1ab400f86af001a05a41ca80cc801b00bc35680050cfa00840fe84a3003e1abc0048003029209ec09e86b2800f00243584005800600140038009005e1ab400986cd0d0a003436540138006002400389d70026001412687f103a218e4096824d01b9004e02b86ad000a002400180010d7a1aec006867e800b007c00983df000a1a3410c822a800b007c0038003005e1ab409680130fe20e7c00487d50cb6197432a861d0c4e18f431685db000a1a6434a869700ce1e9424f89430fa2011a002c6610ad219743168007003e0024001802f025a1fc44eb82190286005c35984b70cd6060412d8107000a0a4c16882bb052203bc484400584ce000c3e680048027001c001802f0d5a04b400f820700121fc41ef89d70faa094c153865d118218b40208069076a0ecc20d80d3002e0c343fd826b05d2027c35983cd011205c40ba84b70a96153c0f8400d822e1e1c43f400780021aa41ef800d000e0c1c42d8651002a004c1da801900be098200ac3df001a0c1c1da865108be29940da400d92b6003437983df0006009451483b3004e005406c81a4804f0094514802f07be05aa012c3df00120702006c3df0012256c01a80390551002600484d3001a116c00f803f03f1006e22d81a90342093c0b2400d8012000c3f840098036007c00680090379006e15a8003025a00243ea865d0c7a1d3c124400d8012007c041800d043200bc356801b00431aac1ca81ee803707842998145002d002600f8003073a002448b823507aa0f7c3f8802f054a1ab402d84050c1e08f2004c01f00120e7401786ad0b9e006c34680170082101408e401787be01f2004c02f003e0e7400186ad00421fc43ea865b0c02002434881bf0ccd002600f839d00061ab43f887d5004a054c32f86130cb6180415284ab040e00241ca859d0892125c18a801707890026001801f073a1ab43f887d50cb616d40d782070cc215a4012865f0c26170415281ff0d8219bc40282a712ba) (q (ReplayFast.packedGroup 1 0x4341ca82510012000c34d82bd0016094c00685c1103200bc3568395000a261c000859d09161ac2000c10d0c4e180400080050006261c1dd83d507ae) (ReplayFast.packedGroup 0 0xe0034300802f0d5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821655 : (runProg 6 (evenMask 217) (s1821655,get4 s1821655 0) p1821655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h36 h58 h59 h60 h61 h63 h64 h91 h100 h105 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u127 := (R (R (R Z4112 u36 36) u63 63) u100 100)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u32 := (R (R (R Z4090 u36 36) u96 96) u100 100)
  have u48 := (R (R (R Z4105 u36 36) u100 100) u112 112)
  have u56 := (R (R (R Z4109 u36 36) u100 100) u120 120)
  have u62 := (R (R (R Z4111 u36 36) u100 100) u126 126)
  have good : Claims4 f s1821655 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z1213 u72 72) u96 96) u120 120),Z2329,Z3719⟩,⟨(R (R Z525 u67 67) u91 91),Z1465,(R Z2589 u122 122),Z4038⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1716 u2 2) u36 36),(R u56 Z2812 56),(R u48 (R u32 Z749 32) 48)⟩,⟨Z1004,(R u71 Z2003 71),Z3390,Z1004⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1261 121),(R u48 Z2383 48),Z3783⟩,⟨Z580,(R u62 Z1491 62),Z2651,Z4081⟩,⟨(R u65 Z832 65),Z1784,(R (R u56 Z2880 56) u64 64),(R u65 Z832 65)⟩,⟨Z1048,Z2135,Z3495,Z1048⟩⟩,⟨⟨Z421,(R u27 Z1324 27),(R (R u48 Z2456 48) u64 64),Z3833⟩,⟨Z633,(R u32 (R u27 Z1539 27) 32),Z2736,Z4125⟩,⟨Z880,Z1884,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z880⟩,⟨(R u70 Z1095 70),(R Z2194 u59 59),Z3575,(R u70 Z1095 70)⟩⟩,⟨⟨Z460,(R u32 Z1387 32),(R u121 Z2523 121),Z3879⟩,⟨(R u7 Z694 7),(R u1 Z1650 1),(R u62 (R u56 Z2764 56) 62),(R u7 Z694 7)⟩,⟨Z931,(R u70 Z1940 70),Z3327,Z931⟩,⟨(R u71 Z1144 71),Z2253,Z3641,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1223 57),(R u62 Z2335 62),Z3739⟩,⟨Z529,(R Z1476 u125 125),Z2607,Z4043⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1736,(R u127 Z2843 127),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨Z1019,(R u56 (R u48 Z2025 48) 56),Z3417,Z1019⟩⟩,⟨⟨Z368,(R Z1292 u58 58),(R u48 Z2389 48),Z3789⟩,⟨(R Z601 u5 5),(R u62 (R u32 Z1496 32) 62),Z2677,(R (R Z4102 u36 36) u100 100)⟩,⟨Z840,(R (R Z1795 u67 67) u100 100),(R u57 Z2926 57),Z840⟩,⟨Z1057,Z2154,Z3517,Z1057⟩⟩,⟨⟨Z431,(R (R u27 Z1344 27) u59 59),Z2488,Z3840⟩,⟨(R u70 Z661 70),(R u127 Z1575 127),(R Z2747 u125 125),Z4134⟩,⟨Z889,Z1892,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z889⟩,⟨(R u70 Z1102 70),Z2205,Z3589,(R u70 Z1102 70)⟩⟩,⟨⟨(R Z469 u66 66),(R u124 Z1417 124),(R u121 Z2531 121),Z4018⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),(R u62 Z2770 62),(R u71 Z714 71)⟩,⟨(R (R Z950 u67 67) u91 91),(R u70 Z1951 70),Z3339,(R (R Z950 u67 67) u91 91)⟩,⟨(R u71 Z1152 71),Z2276,Z3663,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u57 (R u27 Z1231 27) 57),(R u62 Z2348 62),Z3760⟩,⟨Z568,(R Z1480 u125 125),(R Z2618 u59 59),Z4053⟩,⟨(R u1 Z795 1),(R Z1744 u66 66),(R u127 Z2847 127),(R u1 Z795 1)⟩,⟨Z1032,(R u57 Z2072 57),Z3433,Z1032⟩⟩,⟨⟨(R u1 Z386 1),Z1307,(R u127 Z2422 127),Z3806⟩,⟨Z612,Z1513,Z2700,(R (R Z4107 u36 36) u100 100)⟩,⟨Z858,Z1860,(R u121 Z2943 121),Z858⟩,⟨(R u6 Z1073 6),(R (R Z2164 u105 105) u122 122),Z3531,(R u6 Z1073 6)⟩⟩,⟨⟨Z440,Z1375,(R u57 Z2497 57),Z3866⟩,⟨(R u70 Z670 70),(R (R u32 Z1610 32) u64 64),(R Z2752 u125 125),(R u70 Z670 70)⟩,⟨(R Z896 u66 66),(R Z1904 u69 69),(R u127 Z3257 127),(R Z896 u66 66)⟩,⟨(R u7 Z1113 7),(R (R Z2220 u105 105) u123 123),Z3614,(R u7 Z1113 7)⟩⟩,⟨⟨(R u27 Z490 27),(R Z1450 u61 61),(R Z2562 u58 58),Z4023⟩,⟨(R u71 Z723 71),(R u65 Z1682 65),(R (R Z2800 u120 120) u126 126),(R u71 Z723 71)⟩,⟨Z987,(R u7 Z1965 7),Z3372,Z987⟩,⟨Z1158,Z2304,Z3707,Z1158⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z1249 121),(R (R Z2378 u112 112) u126 126),Z3775⟩,⟨Z576,(R u62 (R u32 Z1485 32) 62),(R Z2645 u123 123),Z4058⟩,⟨(R u65 Z824 65),Z1763,(R u56 Z2862 56),(R u65 Z824 65)⟩,⟨Z1039,(R u57 Z2080 57),Z3445,Z1039⟩⟩,⟨⟨(R u65 Z405 65),(R Z1318 u122 122),(R Z2430 u112 112),Z3827⟩,⟨Z622,(R (R Z1533 u96 96) u126 126),(R Z2725 u61 61),Z4116⟩,⟨(R Z868 u2 2),(R Z1875 u5 5),(R u128 (R u124 Z3097 124) 128),(R Z868 u2 2)⟩,⟨(R u70 Z1086 70),Z2170,Z3569,(R u70 Z1086 70)⟩⟩,⟨⟨Z451,(R u32 (R u27 Z1380 27) 32),(R u57 Z2506 57),Z3875⟩,⟨(R u70 Z679 70),Z1640,(R u56 Z2757 56),(R u70 Z679 70)⟩,⟨(R u27 Z913 27),(R u6 Z1920 6),Z3319,(R u27 Z913 27)⟩,⟨(R u7 Z1127 7),Z2227,Z3619,(R u7 Z1127 7)⟩⟩,⟨⟨Z507,Z1456,Z2573,Z4032⟩,⟨(R u71 Z730 71),Z1698,Z2806,(R u71 Z730 71)⟩,⟨Z1000,(R u71 Z1997 71),Z3380,Z1000⟩,⟨(R u32 Z1174 32),(R (R Z2325 u105 105) u125 125),Z3713,(R u32 Z1174 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1214 u72 72) u96 96) u120 120),(R u48 Z2330 48),Z3722⟩,⟨(R (R Z526 u67 67) u91 91),Z1466,(R Z2591 u122 122),Z4039⟩,⟨(R u32 Z751 32),Z1724,(R u56 Z2813 56),(R u32 Z751 32)⟩,⟨Z1008,(R u71 Z2004 71),Z3412,Z1008⟩⟩,⟨⟨(R u71 Z312 71),(R Z1263 u91 91),(R u48 Z2384 48),Z3784⟩,⟨Z590,(R u32 Z1492 32),(R u56 Z2654 56),Z4083⟩,⟨(R u65 Z834 65),Z1786,(R (R u56 Z2881 56) u64 64),(R u65 Z834 65)⟩,⟨(R Z1051 u69 69),(R Z2138 u58 58),Z3498,(R Z1051 u69 69)⟩⟩,⟨⟨Z424,(R u27 Z1333 27),(R (R u48 Z2458 48) u64 64),Z3835⟩,⟨(R u6 Z638 6),(R u32 (R u27 Z1540 27) 32),Z2739,Z4126⟩,⟨Z882,Z1886,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z882⟩,⟨(R u70 Z1097 70),(R Z2195 u59 59),Z3577,(R u70 Z1097 70)⟩⟩,⟨⟨Z463,(R u32 Z1392 32),(R u121 Z2525 121),Z3881⟩,⟨(R u7 Z697 7),(R u1 Z1653 1),(R u56 Z2765 56),(R u7 Z697 7)⟩,⟨Z937,(R u70 Z1941 70),Z3328,Z937⟩,⟨(R u71 Z1146 71),(R u124 Z2259 124),Z3642,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u57 Z1225 57),(R u62 (R u48 Z2341 48) 62),Z3756⟩,⟨Z531,(R Z1477 u125 125),Z2610,Z4049⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R Z1741 u66 66) u100 100),Z2844,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨Z1022,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z3420,Z1022⟩⟩,⟨⟨(R u1 Z370 1),Z1297,Z2419,Z3801⟩,⟨(R Z602 u5 5),(R u62 (R u32 Z1497 32) 62),(R u124 Z2682 124),(R (R Z4103 u36 36) u100 100)⟩,⟨Z845,(R (R Z1797 u67 67) u100 100),(R u57 Z2927 57),Z845⟩,⟨(R u6 Z1060 6),Z2156,Z3519,(R u6 Z1060 6)⟩⟩,⟨⟨Z433,(R (R u27 Z1345 27) u59 59),(R u57 Z2490 57),Z3841⟩,⟨(R u70 Z664 70),(R u127 Z1576 127),(R Z2748 u125 125),Z4147⟩,⟨(R Z892 u66 66),Z1895,(R u128 (R u127 Z3245 127) 128),(R Z892 u66 66)⟩,⟨(R u70 Z1103 70),Z2214,Z3591,(R u70 Z1103 70)⟩⟩,⟨⟨(R Z472 u66 66),(R u124 Z1421 124),(R u121 Z2532 121),(R (R Z4020 u36 36) u100 100)⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),(R u62 Z2771 62),(R u71 Z717 71)⟩,⟨Z951,Z1952,Z3341,Z951⟩,⟨(R u71 Z1153 71),(R Z2297 u61 61),Z3666,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 (R u27 Z1232 27) 57),Z2360,Z3762⟩,⟨Z571,Z1481,(R Z2641 u123 123),Z4054⟩,⟨(R u1 Z798 1),(R (R Z1745 u66 66) u100 100),(R u127 Z2849 127),(R u1 Z798 1)⟩,⟨Z1034,(R u57 Z2074 57),Z3434,Z1034⟩⟩,⟨⟨(R u65 Z396 65),Z1309,(R u127 Z2424 127),Z3823⟩,⟨Z616,(R (R Z1529 u96 96) u126 126),Z2712,(R (R Z4108 u36 36) u100 100)⟩,⟨Z860,Z1866,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z860⟩,⟨(R u6 Z1074 6),(R (R Z2166 u105 105) u122 122),Z3564,(R u6 Z1074 6)⟩⟩,⟨⟨(R Z442 u2 2),(R u32 (R u27 Z1376 27) 32),(R u57 Z2499 57),Z3868⟩,⟨(R u70 Z674 70),(R (R u32 Z1611 32) u64 64),Z2753,(R u70 Z674 70)⟩,⟨Z898,Z1905,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z898⟩,⟨(R u7 Z1116 7),(R (R Z2222 u105 105) u123 123),Z3615,(R u7 Z1116 7)⟩⟩,⟨⟨(R u27 Z493 27),(R Z1451 u61 61),(R Z2563 u58 58),Z4025⟩,⟨(R u71 Z726 71),(R u65 Z1685 65),(R (R Z2801 u120 120) u126 126),(R u71 Z726 71)⟩,⟨Z993,(R u7 Z1971 7),Z3373,Z993⟩,⟨Z1163,Z2306,Z3708,Z1163⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z1251 121),(R (R Z2379 u112 112) u126 126),Z3776⟩,⟨Z577,Z1487,(R Z2646 u123 123),(R (R Z4078 u36 36) u100 100)⟩,⟨(R u65 Z826 65),(R (R Z1768 u3 3) u36 36),(R u56 Z2863 56),(R u65 Z826 65)⟩,⟨Z1041,(R u57 Z2083 57),Z3446,Z1041⟩⟩,⟨⟨(R u65 Z408 65),(R Z1319 u122 122),(R u48 Z2440 48),Z3828⟩,⟨Z625,Z1534,Z2727,Z4117⟩,⟨Z873,Z1880,(R u124 Z3098 124),Z873⟩,⟨(R u70 Z1089 70),(R Z2191 u59 59),Z3570,(R u70 Z1089 70)⟩⟩,⟨⟨Z454,(R u32 (R u27 Z1381 27) 32),(R u121 Z2516 121),Z3876⟩,⟨Z682,(R u1 Z1644 1),(R u62 Z2758 62),Z682⟩,⟨(R u27 Z916 27),(R u6 Z1923 6),Z3320,(R u27 Z916 27)⟩,⟨(R u7 Z1129 7),(R u48 Z2230 48),Z3620,(R u7 Z1129 7)⟩⟩,⟨⟨Z513,Z1457,Z2579,Z4034⟩,⟨(R u71 Z732 71),Z1701,(R u56 Z2807 56),(R u71 Z732 71)⟩,⟨Z1001,(R u71 Z1999 71),Z3382,Z1001⟩,⟨(R u56 (R u32 Z1178 32) 56),(R Z2326 u125 125),Z3715,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1216,(R u62 (R u48 Z2332 48) 62),Z3733⟩,⟨Z527,Z1468,(R Z2592 u122 122),Z4041⟩,⟨(R u48 (R u32 Z755 32) 48),Z1725,Z2818,(R u48 (R u32 Z755 32) 48)⟩,⟨Z1013,Z2011,Z3413,Z1013⟩⟩,⟨⟨(R u71 Z313 71),Z1269,(R u48 Z2386 48),Z3786⟩,⟨Z596,(R u32 Z1493 32),(R u56 Z2660 56),Z4084⟩,⟨(R u65 Z835 65),Z1789,(R (R u56 Z2883 56) u64 64),(R u65 Z835 65)⟩,⟨(R Z1053 u69 69),(R Z2140 u58 58),Z3509,(R Z1053 u69 69)⟩⟩,⟨⟨Z425,(R u27 Z1336 27),(R (R u48 Z2459 48) u64 64),Z3837⟩,⟨(R u6 Z641 6),(R u27 Z1545 27),Z2742,Z4127⟩,⟨Z884,Z1889,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z884⟩,⟨(R u70 Z1099 70),(R Z2196 u59 59),Z3578,(R u70 Z1099 70)⟩⟩,⟨⟨Z466,Z1415,(R u121 Z2528 121),Z4015⟩,⟨(R u7 Z701 7),(R u1 Z1656 1),(R u62 (R u56 Z2767 56) 62),(R u7 Z701 7)⟩,⟨(R (R Z945 u67 67) u91 91),(R u70 Z1949 70),Z3333,(R (R Z945 u67 67) u91 91)⟩,⟨(R u71 Z1148 71),(R u124 Z2265 124),Z3651,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z1226 57),(R u48 Z2342 48),Z3758⟩,⟨Z550,(R Z1478 u125 125),(R Z2615 u59 59),(R (R Z4051 u36 36) u100 100)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R Z1742 u66 66) u100 100),Z2845,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R Z1025 u5 5),(R u57 Z2067 57),Z3422,(R Z1025 u5 5)⟩⟩,⟨⟨(R u1 Z373 1),Z1298,(R u127 Z2420 127),Z3803⟩,⟨Z609,(R u62 Z1500 62),(R u124 Z2688 124),(R (R Z4104 u36 36) u100 100)⟩,⟨Z854,Z1852,(R u57 Z2928 57),Z854⟩,⟨(R u6 Z1063 6),Z2158,Z3521,(R u6 Z1063 6)⟩⟩,⟨⟨Z434,(R (R u27 Z1346 27) u59 59),(R u57 Z2493 57),Z3854⟩,⟨(R u70 Z667 70),(R (R Z1581 u91 91) u96 96),(R Z2750 u125 125),Z4148⟩,⟨(R Z894 u66 66),(R Z1900 u69 69),(R u128 (R u127 Z3246 127) 128),(R Z894 u66 66)⟩,⟨Z1105,(R (R Z2217 u105 105) u123 123),Z3596,Z1105⟩⟩,⟨⟨Z474,(R (R Z1422 u91 91) u96 96),Z2537,Z4021⟩,⟨(R u71 Z720 71),(R u65 Z1676 65),Z2785,(R u71 Z720 71)⟩,⟨Z976,Z1958,Z3352,Z976⟩,⟨(R u71 Z1155 71),(R Z2299 u61 61),Z3670,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z1234 57),Z2362,Z3763⟩,⟨Z574,(R u32 Z1482 32),(R Z2642 u123 123),Z4056⟩,⟨(R u1 Z800 1),Z1746,(R u127 Z2850 127),(R u1 Z800 1)⟩,⟨Z1035,(R u57 Z2076 57),Z3439,Z1035⟩⟩,⟨⟨(R u65 Z399 65),Z1312,(R u127 Z2425 127),Z3825⟩,⟨Z618,(R (R Z1530 u96 96) u126 126),(R Z2721 u61 61),Z4113⟩,⟨Z863,Z1869,(R u128 (R u124 Z3095 124) 128),Z863⟩,⟨(R u6 Z1077 6),(R (R Z2167 u105 105) u122 122),Z3566,(R u6 Z1077 6)⟩⟩,⟨⟨(R Z443 u2 2),(R u27 Z1377 27),(R u57 Z2502 57),Z3873⟩,⟨(R u70 Z676 70),(R (R u32 Z1612 32) u64 64),(R u56 Z2754 56),(R u70 Z676 70)⟩,⟨Z902,(R u6 Z1912 6),Z3317,Z902⟩,⟨(R u7 Z1120 7),Z2223,Z3616,(R u7 Z1120 7)⟩⟩,⟨⟨(R Z496 u3 3),(R Z1453 u61 61),(R Z2567 u58 58),Z4026⟩,⟨(R u71 Z727 71),(R Z1687 u105 105),(R (R Z2803 u120 120) u126 126),(R u71 Z727 71)⟩,⟨Z996,(R u7 Z1974 7),Z3375,Z996⟩,⟨(R u56 Z1167 56),Z2317,Z3710,(R u56 Z1167 56)⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z1252 121),(R (R Z2381 u112 112) u126 126),Z3778⟩,⟨Z578,(R u62 Z1488 62),Z2647,Z4079⟩,⟨(R u65 Z828 65),(R (R Z1769 u3 3) u36 36),(R u56 Z2866 56),(R u65 Z828 65)⟩,⟨Z1043,Z2086,Z3456,Z1043⟩⟩,⟨⟨(R u65 Z411 65),(R Z1320 u122 122),(R u48 Z2444 48),Z3829⟩,⟨(R Z627 u69 69),(R u32 (R u27 Z1535 27) 32),Z2729,Z4118⟩,⟨Z875,Z1881,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z875⟩,⟨(R u70 Z1091 70),Z2192,Z3572,(R u70 Z1091 70)⟩⟩,⟨⟨Z457,(R u27 Z1383 27),(R u121 Z2519 121),Z3877⟩,⟨(R u7 Z688 7),(R u1 Z1647 1),Z2759,(R u7 Z688 7)⟩,⟨(R Z921 u3 3),(R u6 Z1924 6),Z3321,(R Z921 u3 3)⟩,⟨(R u7 Z1130 7),(R u48 Z2236 48),Z3632,(R u7 Z1130 7)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1460,Z2583,(R (R Z4036 u36 36) u100 100)⟩,⟨Z735,Z1710,(R u56 Z2809 56),Z735⟩,⟨Z1002,(R u71 Z2000 71),Z3384,Z1002⟩,⟨(R u56 (R u32 Z1181 32) 56),(R (R Z2327 u105 105) u125 125),Z3716,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 (R u27 Z1220 27) 57),(R u48 Z2333 48),Z3735⟩,⟨Z528,Z1471,Z2594,Z4042⟩,⟨(R u48 (R u32 Z758 32) 48),Z1727,(R Z2832 u63 63),(R u48 (R u32 Z758 32) 48)⟩,⟨Z1015,(R u56 (R u48 Z2019 48) 56),Z3415,Z1015⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1291 u58 58),(R u48 Z2387 48),Z3787⟩,⟨Z599,(R u62 (R u32 Z1494 32) 62),(R u124 Z2675 124),Z4085⟩,⟨(R u65 Z837 65),(R (R Z1794 u67 67) u100 100),(R (R u56 Z2885 56) u64 64),(R u65 Z837 65)⟩,⟨(R Z1056 u69 69),(R Z2142 u58 58),Z3510,(R Z1056 u69 69)⟩⟩,⟨⟨Z428,(R u27 Z1343 27),(R (R u48 Z2461 48) u64 64),Z3839⟩,⟨Z656,(R u27 Z1546 27),Z2745,Z4133⟩,⟨Z886,Z1890,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z886⟩,⟨(R u70 Z1100 70),Z2201,Z3579,(R u70 Z1100 70)⟩⟩,⟨⟨(R Z468 u66 66),(R u124 Z1416 124),(R u121 Z2529 121),Z4016⟩,⟨(R u7 Z706 7),(R u1 Z1659 1),(R u62 (R u56 Z2768 56) 62),(R u7 Z706 7)⟩,⟨(R (R Z949 u67 67) u91 91),(R u70 Z1950 70),Z3335,(R (R Z949 u67 67) u91 91)⟩,⟨(R u71 Z1150 71),(R (R Z2271 u100 100) u112 112),Z3661,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u57 (R u27 Z1229 27) 57),(R u62 (R u48 Z2343 48) 62),Z3759⟩,⟨Z562,(R Z1479 u125 125),(R Z2616 u59 59),Z4052⟩,⟨Z792,(R (R Z1743 u66 66) u100 100),(R u127 Z2846 127),Z792⟩,⟨(R Z1027 u5 5),(R u57 Z2070 57),Z3432,(R Z1027 u5 5)⟩⟩,⟨⟨(R u1 Z379 1),Z1303,Z2421,Z3805⟩,⟨Z610,Z1512,(R (R Z2696 u100 100) u120 120),(R (R Z4106 u36 36) u100 100)⟩,⟨Z856,Z1854,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z856⟩,⟨(R u6 Z1069 6),Z2161,Z3522,(R u6 Z1069 6)⟩⟩,⟨⟨Z437,(R (R u27 Z1348 27) u59 59),(R u57 Z2496 57),Z3861⟩,⟨(R u70 Z668 70),(R (R u32 Z1609 32) u64 64),(R Z2751 u125 125),Z4153⟩,⟨(R Z895 u66 66),(R Z1901 u69 69),(R u128 (R u127 Z3247 127) 128),(R Z895 u66 66)⟩,⟨Z1110,(R (R Z2219 u105 105) u123 123),Z3613,Z1110⟩⟩,⟨⟨(R u27 Z484 27),Z1428,Z2541,Z4022⟩,⟨(R u71 Z721 71),(R u65 Z1679 65),Z2786,(R u71 Z721 71)⟩,⟨Z979,(R u7 Z1962 7),Z3353,Z979⟩,⟨(R u71 Z1156 71),(R Z2301 u61 61),Z3706,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z1235 57),(R (R Z2376 u112 112) u126 126),Z3764⟩,⟨Z575,(R u32 Z1483 32),(R Z2644 u123 123),Z4057⟩,⟨(R u65 Z821 65),Z1760,(R Z2855 u120 120),(R u65 Z821 65)⟩,⟨Z1037,(R u57 Z2078 57),Z3441,Z1037⟩⟩,⟨⟨(R u65 Z402 65),(R Z1317 u122 122),(R u127 Z2427 127),Z3826⟩,⟨Z619,(R (R Z1531 u96 96) u126 126),(R Z2722 u61 61),Z4114⟩,⟨(R Z866 u2 2),(R Z1874 u5 5),(R u128 (R u124 Z3096 124) 128),(R Z866 u2 2)⟩,⟨Z1079,(R (R Z2168 u105 105) u122 122),Z3568,Z1079⟩⟩,⟨⟨Z450,(R u27 Z1378 27),(R u57 Z2503 57),Z3874⟩,⟨(R u70 Z677 70),(R (R u32 Z1613 32) u64 64),(R u62 (R u56 Z2755 56) 62),(R u70 Z677 70)⟩,⟨(R u27 Z907 27),(R u6 Z1918 6),Z3318,(R u27 Z907 27)⟩,⟨(R u7 Z1122 7),(R u48 Z2224 48),Z3617,(R u7 Z1122 7)⟩⟩,⟨⟨Z504,Z1455,Z2570,Z4027⟩,⟨(R u71 Z729 71),Z1693,(R (R Z2805 u120 120) u126 126),(R u71 Z729 71)⟩,⟨Z998,(R u7 Z1978 7),Z3376,Z998⟩,⟨(R u56 (R u32 Z1172 32) 56),(R (R Z2323 u105 105) u125 125),Z3712,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z1260 121),Z2382,Z3780⟩,⟨Z579,(R u62 Z1490 62),(R u56 Z2648 56),Z4080⟩,⟨(R u65 Z830 65),Z1783,(R u56 Z2869 56),(R u65 Z830 65)⟩,⟨Z1045,Z2117,Z3488,Z1045⟩⟩,⟨⟨(R Z417 u105 105),(R Z1321 u122 122),(R u48 Z2453 48),Z3830⟩,⟨(R Z628 u69 69),(R u32 Z1537 32),Z2730,Z4123⟩,⟨Z878,Z1883,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z878⟩,⟨(R u70 Z1093 70),(R Z2193 u59 59),Z3574,(R u70 Z1093 70)⟩⟩,⟨⟨Z459,(R u32 Z1386 32),(R u121 Z2522 121),Z3878⟩,⟨(R u7 Z691 7),(R u1 Z1649 1),Z2760,(R u7 Z691 7)⟩,⟨Z928,(R u70 Z1938 70),Z3325,Z928⟩,⟨(R u71 Z1142 71),(R u124 Z2252 124),Z3635,(R u71 Z1142 71)⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z1462,(R Z2588 u122 122),Z4037⟩,⟨Z739,(R (R Z1715 u2 2) u36 36),(R u56 Z2810 56),Z739⟩,⟨Z1003,(R u71 Z2002 71),Z3385,Z1003⟩,⟨Z1190,(R (R Z2328 u105 105) u125 125),Z3718,Z1190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821655 ok1821655)
