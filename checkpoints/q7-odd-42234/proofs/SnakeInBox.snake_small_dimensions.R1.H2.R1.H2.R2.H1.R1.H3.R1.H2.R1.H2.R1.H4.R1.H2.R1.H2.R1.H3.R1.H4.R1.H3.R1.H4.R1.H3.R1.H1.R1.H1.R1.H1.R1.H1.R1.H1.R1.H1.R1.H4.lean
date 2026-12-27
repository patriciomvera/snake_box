import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507057873125) (lf 286739) (lf 286739)) (node (lf 1324087980348203042) (lf 3309885) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 35738222026781) (lf 138554169589866) (lf 35738222026781) (lf 35738222026781)) (lf 53331750412365)) (node (node (lf 99516339658901) (lf 141303419314353) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 3506533) (lf 4094042157) (lf 4094042157)) (lf 140200686117047) (lf 136904298930391)) (node (node (lf 50029859659795) (lf 141304359002337) (lf 50029859659795) (lf 50029859659795)) (node (lf 1080961229026328744) (lf 98967321215016) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 46734412128323) (lf 69825364451415)) (node (node (lf 53328528777241) (lf 3375385) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953542185) (lf 1572928) (lf 35737953542185) (lf 35737953542185)) (lf 8560262142083443769480) (lf 1603340847750348836))) (node (node (node (lf 13423149193) (lf 9298240007368016167116) (lf 13423149193) (lf 13423149193)) (node (lf 10920724719606218145800) (lf 3227975) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 95509714816837451367415836) (lf 123709085556937)) (node (node (lf 47832447049751) (lf 2089175) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707709976289488486564) (lf 3482023) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1581121) (lf 9150593986187843141784)) (node (node (lf 981871590655615122) (lf 9482770506747171700928) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834773) (lf 100067638165556) (lf 33538661834773) (lf 33538661834773)) (lf 117111747322053) (lf 122610245099727)) (node (node (lf 1008894837821505688) (lf 3391779) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115288719529) (lf 139651399532616) (lf 106115288719529) (lf 106115288719529)) (lf 120410416439491) (lf 136905372803273))) (node (node (node (lf 13825851550) (lf 13503584176538449985582) (lf 13825851550) (lf 13825851550)) (node (lf 8560118005452542083208) (lf 3342673) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 139100905971869) (lf 6107586579)) (node (node (lf 963870386419851410) (lf 141303956185273) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11745452199) (lf 3219847) (lf 11745452199) (lf 11745452199)) (lf 106115691389089) (lf 15101288653)) (node (node (lf 12684894365) (lf 3482023) (lf 12684894365) (lf 12684894365)) (node (lf 101167217803412) (lf 105565330604086) (lf 101167217803412) (lf 101167217803412)) (lf 118210990497987) (lf 1585320401457250336)) (node (node (lf 93469629776035) (lf 3309867) (lf 93469629776035) (lf 93469629776035)) (node (lf 7084382990303170461848) (lf 131955757547606) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 13758980293) (lf 58830516477995))) (node (node (node (lf 29138736029715) (lf 1657386792662171696) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167038635) (lf 3211615) (lf 129205167038635) (lf 129205167038635)) (lf 69823350956063) (lf 1540282755446358086)) (node (node (lf 101715094462601) (lf 210015244632158) (lf 101715094462601) (lf 101715094462601)) (node (lf 62126769446953) (lf 98966247473176) (lf 62126769446953) (lf 62126769446953)) (lf 9445602263833815416992) (lf 1008926177527169180)) (node (node (lf 10805829787) (lf 3260687) (lf 10805829787) (lf 10805829787)) (node (lf 105015642742935) (lf 117660227125306) (lf 105015642742935) (lf 105015642742935)) (lf 128106595147973) (lf 141302345375905)) (node (node (lf 125906229436579) (lf 3522869) (lf 125906229436579) (lf 125906229436579)) (node (lf 11584834534455804051498) (lf 136354475212896) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7449731147) (lf 68727060930667)))) (node (node (node (node (lf 1335443) (lf 139104127639781) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 3375425) (lf 100617059360931) (lf 100617059360931)) (node (lf 68723570860085) (lf 139654083887216) (lf 68723570860085) (lf 68723570860085)) (lf 53331750395977)) (node (node (lf 810733705035423890) (lf 9445818464107210014896) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7315365933) (lf 3457387) (lf 7315365933) (lf 7315365933)) (lf 105015911309471) (lf 136904298930389)) (node (node (lf 10404368998033204142098) (lf 141304358772929) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959857203) (lf 109962437656616) (lf 3959857203) (lf 3959857203)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 10625756950164884652056) (lf 3522841) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 66524279119913) (lf 138551351017536) (lf 66524279119913) (lf 66524279119913)) (lf 50032947060803) (lf 130307497435301))) (node (node (node (lf 147339658756124) (lf 9298226494919463764140) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168335497) (lf 3424585) (lf 101716168335497) (lf 101716168335497)) (lf 139101174472891) (lf 1008921229322191048)) (node (node (lf 87421443301523) (lf 2039929) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 3473779) (lf 4228259887) (lf 4228259887)) (lf 35738356228129) (lf 52232909905947)) (node (node (lf 2214830107) (lf 9482761497348356702400) (lf 2214830107) (lf 2214830107)) (node (lf 33538661720085) (lf 116560312827956) (lf 33538661720085) (lf 33538661720085)) (lf 954875284611965122) (lf 140202699612319)) (node (node (lf 2617548835) (lf 3309861) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297257) (lf 125358553464916) (lf 136901614297257) (lf 136901614297257)) (lf 981897982156300482) (lf 1117024664621449416))) (node (node (node (lf 3422724115) (lf 140203907735759) (lf 3422724115) (lf 3422724115)) (node (lf 58827026571307) (lf 3473749) (lf 58827026571307) (lf 58827026571307)) (lf 9298023808194401632412) (lf 186922681647124)) (node (node (lf 18143619751945) (lf 25502392428) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 3441021) (lf 16040452263) (lf 16040452263)) (lf 141300197744801) (lf 16980336853)) (node (node (lf 1548445) (lf 3178761) (lf 1548445) (lf 1548445)) (node (lf 31339772796951) (lf 119858981978166) (lf 31339772796951) (lf 31339772796951)) (lf 117661167575234) (lf 15101321377)) (node (node (lf 55528894275619) (lf 3440943) (lf 55528894275619) (lf 55528894275619)) (node (lf 9150449853405433495704) (lf 123159932829786) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1712333) (lf 13355929156955920744490))) (node (node (node (lf 29139004497941) (lf 132507192107241) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167022243) (lf 3375457) (lf 129205167022243) (lf 129205167022243)) (lf 69823216705583) (lf 1540282755446259734)) (node (node (lf 101715094446217) (lf 1720444884026638398) (lf 101715094446217) (lf 101715094446217)) (node (lf 11216124835161333661736) (lf 109961363914776) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 6644342851) (lf 1135030265628426396)) (node (node (lf 10671579287) (lf 3522835) (lf 10671579287) (lf 10671579287)) (node (lf 855785096552431766) (lf 1523770) (lf 855785096552431766) (lf 855785096552431766)) (lf 128106595147913) (lf 6778806307)) (node (node (lf 125906229502117) (lf 3506487) (lf 125906229502117) (lf 125906229502117)) (node (lf 105016045559979) (lf 128658162139236) (lf 105016045559979) (lf 105016045559979)) (lf 14027448523) (lf 59930565189709)))) (node (node (node (node (lf 1122313) (lf 139104127639725) (lf 1122313) (lf 1122313)) (node (lf 100067236438178) (lf 3547567) (lf 100067236438178) (lf 100067236438178)) (lf 35738221977629) (lf 12396644407632502292552)) (node (node (lf 1237015) (lf 9445818463007429755056) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 3244399) (lf 12684992683) (lf 12684992683)) (lf 140200551833775) (lf 136903762026649)) (node (node (lf 102814874558611) (lf 141304224686305) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691405347) (lf 123156577386536) (lf 3691405347) (lf 3691405347)) (lf 11953940561512800755778) (lf 123710025195727)) (node (node (lf 106113677910169) (lf 3277083) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524816023577) (lf 119860189937736) (lf 66524816023577) (lf 66524816023577)) (lf 58829979607107) (lf 129757741613220))) (node (node (node (lf 13691617436) (lf 62129856929871) (lf 13691617436) (lf 13691617436)) (node (lf 128104447385737) (lf 3244363) (lf 128104447385737) (lf 128104447385737)) (lf 139100906021037) (lf 5839167571)) (node (node (lf 118208171548823) (lf 25233924152) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 3375481) (lf 4228243495) (lf 4228243495)) (lf 11806208975238779568176) (lf 1558295504352788506)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1026937276964864197) (lf 9371954918371161129118)) (node (node (lf 2886000675) (lf 3309863) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184565) (lf 136353669906516) (lf 136902151184565) (lf 136902151184565)) (lf 5436448843) (lf 1117024664621220008))) (node (node (node (lf 5570224147) (lf 1144046262788374734) (lf 5570224147) (lf 5570224147)) (node (lf 58827831861283) (lf 3408215) (lf 58827831861283) (lf 58827831861283)) (lf 35738356244535) (lf 14564368581)) (node (node (lf 10330428900450345582600) (lf 208915598770236) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 26941189365801) (lf 3359103) (lf 26941189365801) (lf 26941189365801)) (lf 141300197728433) (lf 15101239501)) (node (node (lf 4228128799) (lf 3195149) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579666835947558) (lf 128655075131446) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 55528894341157) (lf 3260721) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638710399003) (lf 131956025983066) (lf 34638710399003) (lf 34638710399003)) (lf 1941709) (lf 131407411765419))) (node (node (node (lf 10182836931263069331474) (lf 132507192074449) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053944578930204834) (lf 3514795) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 96111964126363120197550110) (lf 14967038151)) (node (node (lf 6789122479188201341064) (lf 141304358887615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 123155503644696) (lf 106114751783081) (lf 106114751783081)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 14966579351) (lf 3277077) (lf 14966579351) (lf 14966579351)) (node (lf 31339772813337) (lf 138550948364346) (lf 31339772813337) (lf 31339772813337)) (lf 128107668906181) (lf 1876069)) (node (node (lf 1026919682631049378) (lf 3309881) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 104466222637226) (lf 139653278580836) (lf 104466222637226) (lf 104466222637226)) (lf 13893198023) (lf 68727060930661)))) (node (node (node (node (lf 145140367032329) (lf 139104396091597) (lf 145140367032329) (lf 145140367032329)) (node (lf 31338833158153) (lf 3293509) (lf 31338833158153) (lf 31338833158153)) (lf 68723570810925) (lf 132505178595533)) (node (node (lf 47830836387863) (lf 203416228479026) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 3375473) (lf 15906250925) (lf 15906250925)) (lf 9371810785588751548574) (lf 136903761928345)) (node (node (lf 120407194820755) (lf 141303956250817) (lf 120407194820755) (lf 120407194820755)) (node (lf 92484965266054652776169490) (lf 131952670539816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 125907571876035) (lf 140202833862871)) (node (node (lf 123705863938201) (lf 3211553) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288719541) (lf 128656283091016) (lf 106115288719541) (lf 106115288719541)) (lf 129206509478091) (lf 132506789388457))) (node (node (node (lf 148439304618014) (lf 69826438324303) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160329) (lf 3391821) (lf 128105521160329) (lf 128105521160329)) (lf 139101174472885) (lf 6107619411)) (node (node (lf 819742003801809042) (lf 17249018041) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11879702699) (lf 3473785) (lf 11879702699) (lf 11879702699)) (lf 106115691421881) (lf 14698504347)) (node (node (lf 10537361557) (lf 3326211) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (lf 47834057990211) (lf 53332689952801)) (node (node (lf 87650737709102135901454371) (lf 3162411) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115288604825) (lf 123159664394326) (lf 106115288604825) (lf 106115288604825)) (lf 7315529805) (lf 61030211084331))) (node (node (node (lf 10403094675) (lf 1144045712696787118) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 3359067) (lf 102816082665643) (lf 102816082665643)) (lf 35738356211759) (lf 118761551593620)) (node (node (lf 119307280507029) (lf 16980484285) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446959) (lf 3473791) (lf 62126769446959) (lf 62126769446959)) (lf 9445602264933595545776) (lf 16980385949)) (node (node (lf 6375596059) (lf 3326221) (lf 6375596059) (lf 6375596059)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (lf 1477224663142154308) (lf 17248821457)) (node (node (lf 99517145063587) (lf 3391797) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576115739) (lf 125359358771296) (lf 34638576115739) (lf 34638576115739)) (lf 6376005711) (lf 129758144315562))) (node (node (node (lf 99516071190675) (lf 132507057856689) (lf 99516071190675) (lf 99516071190675)) (node (lf 3020251173) (lf 3375461) (lf 3020251173) (lf 3020251173)) (lf 106115691405471) (lf 123709622509781)) (node (node (lf 7969822190145161576584) (lf 140203773386943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030833321) (lf 131951596797976) (lf 132503030833321) (lf 132503030833321)) (lf 1613893) (lf 53332690001951)) (node (node (lf 35736342749209) (lf 3211543) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023607) (lf 117660629778496) (lf 66524816023607) (lf 66524816023607)) (lf 8560262142083443769540) (lf 59930162274341)) (node (node (lf 30239321546787) (lf 3506491) (lf 30239321546787) (lf 30239321546787)) (node (lf 104466155389082) (lf 2064508) (lf 104466155389082) (lf 104466155389082)) (lf 16040714439) (lf 68727060930605))))) (node (node (node (node (node (lf 548883) (lf 139104396091627) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 3162431) (lf 96218610196643) (lf 96218610196643)) (node (lf 68723839311931) (lf 139653681234026) (lf 68723839311931) (lf 68723839311931)) (lf 53331750412361)) (node (node (lf 117108525703317) (lf 132506789224625) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315267629) (lf 3359083) (lf 7315267629) (lf 7315267629)) (lf 140200686117039) (lf 123709622509721)) (node (node (lf 50031738740763) (lf 141304359002305) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080969475564880044) (lf 100066832859176) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 53330676293661) (lf 3424537) (lf 53330676293661) (lf 53330676293661)) (node (lf 35737953542169) (lf 128655746220096) (lf 35737953542169) (lf 35737953542169)) (lf 8560262142083443753096) (lf 130307766132933))) (node (node (node (lf 368669) (lf 9298240007368016167084) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 3342663) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557187765) (lf 132505178579145)) (node (node (lf 10256632915856673923090) (lf 2089143) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1433647) (lf 3359091) (lf 1433647) (lf 1433647)) (lf 35738356260921) (lf 9150593986187708924056)) (node (node (lf 981886983952629915) (lf 9482770506747171569856) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 29140480991253) (lf 102266661453876) (lf 29140480991253) (lf 29140480991253)) (lf 125907840344261) (lf 140202699612375)) (node (node (lf 1008911880453079196) (lf 3178789) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288719513) (lf 117661971955796) (lf 106115288719513) (lf 106115288719513)) (lf 129206509461699) (lf 136905372803241))) (node (node (node (lf 1204243) (lf 140203907735787) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 3375445) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084401006900703232156) (lf 1744981)) (node (node (lf 1253401) (lf 136904835801273) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 3375485) (lf 12819226795) (lf 12819226795)) (lf 141300197744825) (lf 16980386011)) (node (node (lf 1319069) (lf 3514795) (lf 1319069) (lf 1319069)) (node (lf 103366241058964) (lf 109963377180726) (lf 103366241058964) (lf 103366241058964)) (lf 118211393167559) (lf 193520556703776)) (node (node (lf 1351717) (lf 3440941) (lf 1351717) (lf 1351717)) (node (lf 9150449853405433594024) (lf 136353804124246) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1679563) (lf 13355938164705535475786))) (node (node (node (lf 46730922074131) (lf 13577312605488510795824) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816082649251) (lf 3244383) (lf 102816082649251) (lf 102816082649251)) (lf 34638576148527) (lf 12617996332616565440534)) (node (node (lf 88520954912905) (lf 210015244632126) (lf 88520954912905) (lf 88520954912905)) (node (lf 11215908654132681343016) (lf 100065759117336) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 4765294659) (lf 1135030266031145116)) (node (node (lf 10805829783) (lf 3293455) (lf 10805829783) (lf 10805829783)) (node (lf 12819292327) (lf 119859250413626) (lf 12819292327) (lf 12819292327)) (lf 110514274869385) (lf 9445746397715736690848)) (node (node (lf 99517413531813) (lf 3359031) (lf 99517413531813) (lf 99517413531813)) (node (lf 11584834534455804051482) (lf 138553498501216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6375989319) (lf 62129722712141)))) (node (node (node (node (lf 1597587) (lf 130307900350669) (lf 1597587) (lf 1597587)) (node (lf 95668787273890) (lf 3408193) (lf 95668787273890) (lf 95668787273890)) (node (lf 68723570860077) (lf 138555109113976) (lf 68723570860077) (lf 68723570860077)) (lf 62127843418185)) (node (node (lf 954848893111279762) (lf 8892402629997261095088) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 90673421238059478307651620) (lf 3342701) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 140200551866551) (lf 123709622493337)) (node (node (lf 10404369013426501156891) (lf 141304224751857) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3557187619) (lf 116559507521576) (lf 3557187619) (lf 3557187619)) (lf 55531042054213) (lf 69825364418591)) (node (node (lf 10625756967207516225564) (lf 3162395) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 66524279119897) (lf 139650862661696) (lf 66524279119897) (lf 66524279119897)) (lf 58829040083011) (lf 129757943210180))) (node (node (node (lf 1417373) (lf 9298240007367613317292) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 3457353) (lf 128105521160359) (lf 128105521160359)) (lf 103916399665325) (lf 1080978823360118984)) (node (node (lf 100615582834835) (lf 3080313) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449485359) (lf 3506547) (lf 7449485359) (lf 7449485359)) (lf 35738356162593) (lf 1558297154224275530)) (node (node (lf 1946378261) (lf 3162371) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782372) (lf 117659824472116) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1026932878649893058) (lf 9371954918371161194702)) (node (node (lf 2885984291) (lf 3162407) (lf 2885984291) (lf 2885984291)) (node (lf 136901614297241) (lf 1736788) (lf 136901614297241) (lf 136901614297241)) (lf 1053955576194228418) (lf 1117024664621449384))) (node (node (node (lf 5570207763) (lf 140203907735727) (lf 5570207763) (lf 5570207763)) (node (lf 32438613270563) (lf 3490133) (lf 32438613270563) (lf 32438613270563)) (lf 9298010295745849426076) (lf 1531270608053633044)) (node (node (lf 10330428900450345598996) (lf 208915598770236) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040583343) (lf 3473789) (lf 16040583343) (lf 16040583343)) (lf 106115557171377) (lf 14698586269)) (node (node (lf 1302559) (lf 3211529) (lf 1302559) (lf 1302559)) (node (lf 34638441930775) (lf 123157516910646) (lf 34638441930775) (lf 34638441930775)) (lf 117661570236615) (lf 123710025179345)) (node (node (lf 29140078370853) (lf 3178801) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150449853405299277976) (lf 125358956118106) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15906513101) (lf 13355938164155175485482))) (node (node (node (lf 46731190542357) (lf 132507192107217) (lf 46731190542357) (lf 46731190542357)) (node (lf 837765199746654370) (lf 3408225) (lf 837765199746654370) (lf 837765199746654370)) (lf 69823216705567) (lf 12617996332616565440534)) (node (node (lf 119309428007061) (lf 17249067247) (lf 119309428007061) (lf 119309428007061)) (node (lf 97318524526761) (lf 116558433779736) (lf 97318524526761) (lf 97318524526761)) (lf 5033746499) (lf 1826911)) (node (node (lf 12819095707) (lf 3178773) (lf 12819095707) (lf 12819095707)) (node (lf 1515577) (lf 128655343566906) (lf 1515577) (lf 1515577)) (lf 119311039013061) (lf 7181459523)) (node (node (lf 810742502202319010) (lf 3522871) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 105016045559963) (lf 131956697071716) (lf 105016045559963) (lf 105016045559963)) (lf 14027448519) (lf 59930565189677)))) (node (node (node (node (lf 40134926082057) (lf 139104396091621) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 3178821) (lf 1384489) (lf 1384489)) (lf 68723839311925) (lf 12396716465226540220488)) (node (node (lf 30238247673875) (lf 811091) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 3285391) (lf 15906218155) (lf 15906218155)) (lf 140200551833759) (lf 136904298930377)) (node (node (lf 120407060603027) (lf 141304224686273) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691405331) (lf 125355600674856) (lf 3691405331) (lf 3691405331)) (lf 11953940565911115702338) (lf 140202833862875)) (node (node (lf 123705863954585) (lf 3490077) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279021593) (lf 123158724870216) (lf 66524279021593) (lf 66524279021593)) (lf 12175256455500821782594) (lf 1062977070777794724))) (node (node (node (lf 385055) (lf 62129856929839) (lf 385055) (lf 385055)) (node (lf 101716705222793) (lf 3260747) (lf 101716705222793) (lf 101716705222793)) (lf 139100906021021) (lf 6107603027)) (node (node (lf 118209782161559) (lf 25233924152) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 3408249) (lf 7449468967) (lf 7449468967)) (lf 11806208975238779568160) (lf 12765570287405265141786)) (node (node (lf 4093878293) (lf 3227907) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608667668) (lf 1474612) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 3422871587) (lf 3375401) (lf 3422871587) (lf 3422871587)) (node (lf 101716973658265) (lf 138552693194836) (lf 101716973658265) (lf 101716973658265)) (lf 5167996997) (lf 1925227))) (node (node (node (lf 3422773267) (lf 1144046262788374702) (lf 3422773267) (lf 3422773267)) (node (lf 10994520702001000833058) (lf 3424599) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356244527) (lf 14564368533)) (node (node (lf 88520954929301) (lf 17249050861) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622125) (lf 3383707) (lf 35737416622125) (lf 35737416622125)) (lf 141300197728417) (lf 16980386005)) (node (node (lf 6375612447) (lf 3244301) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579666835947542) (lf 131953610063926) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 40136939708425) (lf 15101272273)) (node (node (lf 10773132750418941878306) (lf 3309873) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 33539064487963) (lf 136354072559706) (lf 33539064487963) (lf 33539064487963)) (lf 1695823) (lf 130857723322570))) (node (node (node (lf 10182981046451145187346) (lf 132507192074417) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1053944579064422562) (lf 3195235) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 96114251527134608856825886) (lf 14967038103)) (node (node (lf 7969714099905612644488) (lf 17114718431) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849705) (lf 125354526933016) (lf 132503030849705) (lf 132503030849705)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 14966841503) (lf 3293461) (lf 14966841503) (lf 14966841503)) (node (lf 66524279136309) (lf 139650460008506) (lf 66524279136309) (lf 66524279136309)) (lf 128106595131529) (lf 59930162520133)) (node (node (lf 1026919682631073957) (lf 3359035) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 104466222637210) (lf 1917034) (lf 104466222637210) (lf 104466222637210)) (lf 14966972619) (lf 62129722662989)))) (node (node (node (node (lf 110512261243017) (lf 139104396091565) (lf 110512261243017) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 3342661) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 68723570810909) (lf 123709085573321)) (node (node (lf 47832447000599) (lf 2089209) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 3408241) (lf 12684992677) (lf 12684992677)) (lf 9371810785588751483038) (lf 9150593986187843240136)) (node (node (lf 120409073901723) (lf 141303956119745) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 136350717116456) (lf 1482805) (lf 1482805)) (lf 117111747289283) (lf 123710025162911)) (node (node (lf 123708011454621) (lf 3277089) (lf 123708011454621) (lf 123708011454621)) (node (lf 101717107974313) (lf 131954818023496) (lf 101717107974313) (lf 101717107974313)) (lf 120410282221763) (lf 136904835899593))) (node (node (node (lf 1433759) (lf 69826438324271) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 3178833) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 139101174472877) (lf 5839151171)) (node (node (lf 963857191877664914) (lf 16712016089) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11879702695) (lf 3506553) (lf 11879702695) (lf 11879702695)) (lf 106115691421873) (lf 122610245001371)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (lf 1468216364308684866) (lf 193520556818512)) (node (node (lf 11208532131) (lf 3195179) (lf 11208532131) (lf 11208532131)) (node (lf 136902151184553) (lf 125358687682646) (lf 136902151184553) (lf 136902151184553)) (lf 7315497029) (lf 59930565173323))) (node (node (node (lf 10403111059) (lf 1974385) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 3391835) (lf 129204361732267) (lf 129204361732267)) (lf 35738356211743) (lf 1761367)) (node (node (lf 88520954929289) (lf 140754468831420) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416605737) (lf 3506559) (lf 35737416605737) (lf 35737416605737)) (lf 9445602264933595545760) (lf 16980287693)) (node (node (lf 4228112407) (lf 3162383) (lf 4228112407) (lf 4228112407)) (node (lf 12819308727) (lf 105565599039546) (lf 12819308727) (lf 12819308727)) (lf 1477220814650114056) (lf 15101206689)) (node (node (lf 125905424130211) (lf 3424565) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638576050203) (lf 1835104) (lf 34638576050203) (lf 34638576050203)) (lf 7449747535) (lf 130857655943338))) (node (node (node (lf 117108257235091) (lf 141303419347121) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009387) (lf 3391845) (lf 4094009387) (lf 4094009387)) (lf 140200686117051) (lf 119311441764553)) (node (node (lf 7969822190145161560200) (lf 1153061708313116862) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607917) (lf 136349643374616) (lf 132504104607917) (lf 132504104607917)) (lf 42336097181763) (lf 69825498701903)) (node (node (lf 53328528793625) (lf 3227927) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772715033) (lf 119859653066816) (lf 31339772715033) (lf 31339772715033)) (lf 7969930299079227113608) (lf 1603340847750594628)) (node (node (lf 30239724216359) (lf 3522875) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548349) (lf 2080894) (lf 1548349) (lf 1548349)) (lf 16040845519) (lf 68726792429645))))) (node (node (node (node (node (lf 548899) (lf 132507057873101) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 3277119) (lf 100616656707747) (lf 100616656707747)) (node (lf 33539064504365) (lf 136355548954736) (lf 33539064504365) (lf 33539064504365)) (lf 62127843434569)) (node (node (lf 117110136316053) (lf 141303419117745) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009381) (lf 3391851) (lf 4094009381) (lf 4094009381)) (lf 140200686117023) (lf 119311441666201)) (node (node (lf 50031738707987) (lf 141304358904033) (lf 50031738707987) (lf 50031738707987)) (node (lf 1080969475564880040) (lf 102265856147496) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 53330676293657) (lf 3473689) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524816023605) (lf 131954281152576) (lf 66524816023605) (lf 66524816023605)) (lf 1663051) (lf 130307766132901))) (node (node (node (lf 630813) (lf 8855504637150434525356) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3375433) (lf 97318121824421) (lf 97318121824421)) (lf 106115557187757) (lf 132506252353741)) (node (node (lf 10256777031044749778962) (lf 1761463) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 3288719403) (lf 3391859) (lf 3288719403) (lf 3288719403)) (lf 35738356260897) (lf 1794139)) (node (node (lf 981886983818403986) (lf 9482770506746634698944) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538930286629) (lf 105565196386356) (lf 33538930286629) (lf 33538930286629)) (lf 125908377215173) (lf 122610245099679)) (node (node (lf 1008911880453062808) (lf 3195173) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 136902151184567) (lf 119860995244116) (lf 136902151184567) (lf 136902151184567)) (lf 129207314800843) (lf 132506789159081))) (node (node (node (lf 1543675923) (lf 132507192090831) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 3391829) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9298023808194401697964) (lf 46734814781461)) (node (node (lf 18143619768341) (lf 1153058409375531192) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 3391869) (lf 16040452267) (lf 16040452267)) (lf 106115691323553) (lf 15101288605)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 116560447045686) (lf 846777897163456660) (lf 846777897163456660)) (lf 118211393151171) (lf 15101321425)) (node (node (lf 29139809902627) (lf 3457325) (lf 29139809902627) (lf 29139809902627)) (node (lf 9150449853405433594008) (lf 138552827412566) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15906480331) (lf 13355938164705535475754))) (node (node (node (lf 46731190509587) (lf 1657386792661942320) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204361715875) (lf 3318163) (lf 129204361715875) (lf 129204361715875)) (lf 34638576148511) (lf 1540282755446358038)) (node (node (lf 101715631349909) (lf 210015244501054) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124826914795126824) (lf 102264782405656) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 5033730115) (lf 1135030266031079580)) (node (node (lf 12819112095) (lf 3326223) (lf 12819112095) (lf 12819112095)) (node (lf 12819292311) (lf 123157785346106) (lf 12819292311) (lf 12819292311)) (lf 128107668906183) (lf 7181475939)) (node (node (lf 125905692598437) (lf 3408183) (lf 125905692598437) (lf 125905692598437)) (node (lf 11584825526706189451290) (lf 139653010145376) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7449731143) (lf 62129722712109)))) (node (node (node (node (lf 1597603) (lf 130307900350637) (lf 1597603) (lf 1597603)) (node (lf 100066833784994) (lf 3440961) (lf 100066833784994) (lf 100066833784994)) (node (lf 68723570860061) (lf 139654620758136) (lf 68723570860061) (lf 68723570860061)) (lf 62128917192781)) (node (node (lf 954862087519248530) (lf 9445818464107209818288) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686315) (lf 3162479) (lf 11879686315) (lf 11879686315)) (lf 140200551866543) (lf 136903762026697)) (node (node (lf 102815008792731) (lf 141304224751841) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187603) (lf 117659019165736) (lf 3557187603) (lf 3557187603)) (lf 55531042086981) (lf 105784551419033653416149022)) (node (node (lf 106113677910173) (lf 3195163) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737953443865) (lf 116561655005256) (lf 35737953443865) (lf 35737953443865)) (lf 58829979623499) (lf 129757943210148))) (node (node (node (lf 1679517) (lf 1957999) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 3162443) (lf 128104984289445) (lf 128104984289445)) (lf 103916399665309) (lf 1080987069898670284)) (node (node (lf 118207768879251) (lf 25233924152) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 3539315) (lf 4228243499) (lf 4228243499)) (lf 35738222010401) (lf 1558297154224275482)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1026937276696404162) (lf 8265145767599913156766)) (node (node (lf 3422855203) (lf 3211559) (lf 3422855203) (lf 3422855203)) (node (lf 106115288703145) (lf 128657088397396) (lf 106115288703145) (lf 106115288703145)) (lf 1053962173398221003) (lf 1080992018976014504))) (node (node (node (lf 1812127763) (lf 140203773485263) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 3539285) (lf 58827831877675) (lf 58827831877675)) (lf 9298023808193998979228) (lf 1531270608053633044)) (node (node (lf 10330428896601853558792) (lf 25502392380) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8781505959783715651750) (lf 3506557) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141300197728441) (lf 16980336845)) (node (node (lf 2214846491) (lf 3227913) (lf 2214846491) (lf 2214846491)) (node (lf 34638307680279) (lf 125356540198966) (lf 34638307680279) (lf 34638307680279)) (lf 117661570228418) (lf 123710025179297)) (node (node (lf 55528357437477) (lf 3211569) (lf 55528357437477) (lf 55528357437477)) (node (lf 1531963) (lf 1785946) (lf 1531963) (lf 1531963)) (lf 1679557) (lf 131407546245323))) (node (node (node (lf 46732801155093) (lf 132507192107185) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053937981860438178) (lf 3440993) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 69823216672815) (lf 14564384967)) (node (node (lf 101715631349897) (lf 17249067231) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783085) (lf 117657945423896) (lf 106114751783085) (lf 106114751783085)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 14966579355) (lf 3195157) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558581) (lf 131953878499386) (lf 35737953558581) (lf 35737953558581)) (lf 128107132035269) (lf 7181459491)) (node (node (lf 1026915284316102818) (lf 3178809) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (lf 14966989007) (lf 68726792478797)))) (node (node (node (node (lf 145138219417609) (lf 132507057823949) (lf 145138219417609) (lf 145138219417609)) (node (lf 26940786663461) (lf 3195205) (lf 26940786663461) (lf 26940786663461)) (lf 68723839311917) (lf 12396716473473078771788)) (node (node (lf 47830433718291) (lf 811059) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 3309935) (lf 11879686309) (lf 11879686309)) (lf 7084410014100092207262) (lf 123709622395033)) (node (node (lf 120409073885339) (lf 141304224555201) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840803) (lf 1376296) (lf 3959840803) (lf 3959840803)) (lf 112713432342723) (lf 123710025195679)) (node (node (lf 123708011454623) (lf 3522845) (lf 123708011454623) (lf 123708011454623)) (node (lf 94298575369917379513745432) (lf 125357748158536) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 12175328513094859710530) (lf 136905372803301))) (node (node (node (lf 647199) (lf 69826572574799) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 3293515) (lf 128105521225897) (lf 128105521225897)) (lf 106115557138605) (lf 5704933443)) (node (node (lf 100615985488019) (lf 17249018089) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 3424633) (lf 7449600047) (lf 7449600047)) (lf 11806208975238511067168) (lf 14967070923)) (node (node (lf 10478020867438799962132) (lf 3260675) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916265447589) (lf 128654940913716) (lf 103916265447589) (lf 103916265447589)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 6644097059) (lf 3424553) (lf 6644097059) (lf 6644097059)) (node (lf 136901614280873) (lf 139652204838996) (lf 136901614280873) (lf 136901614280873)) (lf 7315497035) (lf 61030211084387))) (node (node (node (lf 82814444134824463330082835) (lf 1080995317913600174) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994736874783114616866) (lf 3490135) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356244511) (lf 119311307415701)) (node (node (lf 84122774184073) (lf 141304224653501) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622121) (lf 3408255) (lf 35737416622121) (lf 35737416622121)) (lf 141300197630113) (lf 15101239453)) (node (node (lf 2080595991) (lf 3260685) (lf 2080595991) (lf 2080595991)) (node (lf 11437233557518980268054) (lf 136351656640566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 44535120453641) (lf 17248821465)) (node (node (lf 10773348923201055662114) (lf 3277107) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 33539064422427) (lf 138553095848026) (lf 33539064422427) (lf 33539064422427)) (lf 5436465227) (lf 130857723322538))) (node (node (node (lf 10182981059645553156114) (lf 141303419347177) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1417261) (lf 3228003) (lf 1417261) (lf 1417261)) (lf 106115691405495) (lf 14430036119)) (node (node (lf 7969822190145161576596) (lf 17114718399) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607919) (lf 1245208) (lf 132504104607919) (lf 132504104607919)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 8191210140627843104918) (lf 3326229) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953558569) (lf 109964048269376) (lf 35737953558569) (lf 35737953558569)) (lf 128107668971721) (lf 59930162520101)) (node (node (lf 1368103) (lf 3391803) (lf 1368103) (lf 1368103)) (node (lf 855787295844155546) (lf 1966192) (lf 855787295844155546) (lf 855787295844155546)) (lf 16040714443) (lf 62129722662957)))) (node (node (node (node (lf 11275534473) (lf 139104127590605) (lf 11275534473) (lf 11275534473)) (node (lf 10920724719606218145828) (lf 3162439) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 95507501207548606221221916) (lf 132505178595529)) (node (node (lf 47830836371475) (lf 2040023) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218149) (lf 3441009) (lf 15906218149) (lf 15906218149)) (lf 9371810785588483047582) (lf 8265118743802991411352)) (node (node (lf 120409073868947) (lf 141303419248833) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538930286643) (lf 138549740404776) (lf 33538930286643) (lf 33538930286643)) (lf 125907840311491) (lf 140202833862863)) (node (node (lf 123708011454617) (lf 3293473) (lf 123708011454617) (lf 123708011454617)) (node (lf 101717107974297) (lf 136352864600136) (lf 101717107974297) (lf 101717107974297)) (lf 129206375243971) (lf 136904835899561))) (node (node (node (lf 1695903) (lf 13503521126143666798638) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 3211601) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 139101174472861) (lf 5839151123)) (node (node (lf 963870386017198226) (lf 16712016057) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819243183) (lf 3539321) (lf 12819243183) (lf 12819243183)) (lf 106115691421857) (lf 122060489179290)) (node (node (lf 1286299) (lf 3416479) (lf 1286299) (lf 1286299)) (node (lf 103366442524836) (lf 139650057355316) (lf 103366442524836) (lf 103366442524836)) (lf 1468220762757849154) (lf 193520556818464)) (node (node (lf 11476967587) (lf 3244331) (lf 11476967587) (lf 11476967587)) (node (lf 136902151184537) (lf 1753174) (lf 136902151184537) (lf 136902151184537)) (lf 12249124497688531386436) (lf 61030076801099))) (node (node (node (lf 84672462880915) (lf 62129856946257) (lf 84672462880915) (lf 84672462880915)) (node (lf 102815948431523) (lf 3440987) (lf 102815948431523) (lf 102815948431523)) (lf 69823350956087) (lf 52232641470487)) (node (node (lf 101715631349911) (lf 2089087) (lf 101715631349911) (lf 101715631349911)) (node (lf 62125695672361) (lf 3539327) (lf 62125695672361) (lf 62125695672361)) (lf 9445602264933595480224) (lf 16980287645)) (node (node (lf 6375596055) (lf 3211535) (lf 6375596055) (lf 6375596055)) (node (lf 12416639143) (lf 109963645616186) (lf 12416639143) (lf 12416639143)) (lf 1477224663142154248) (lf 17248821409)) (node (node (lf 99517413499043) (lf 3473717) (lf 99517413499043) (lf 99517413499043)) (node (lf 32439015923739) (lf 128657893703776) (lf 32439015923739) (lf 32439015923739)) (lf 5302214727) (lf 1941613))) (node (node (node (lf 99516339626131) (lf 132507057660081) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234859) (lf 3424613) (lf 7315234859) (lf 7315234859)) (lf 106115691372719) (lf 119311441764505)) (node (node (lf 1269787) (lf 141304359002361) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 138548666662936) (lf 132504104607913) (lf 132504104607913)) (lf 46734143692867) (lf 69825498701855)) (node (node (lf 53330676293663) (lf 3277079) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279136297) (lf 123158187999296) (lf 66524279136297) (lf 66524279136297)) (lf 8560226109437932765320) (lf 1603340847750594596)) (node (node (lf 30239724199971) (lf 3178813) (lf 30239724199971) (lf 30239724199971)) (node (lf 35738222026805) (lf 131957099724906) (lf 35738222026805) (lf 35738222026805)) (lf 8781650092566125297862) (lf 68726792429613))))) (node (node (node (node (node (lf 141841429446674) (lf 132507057873069) (lf 141841429446674) (lf 141841429446674)) (node (lf 100617059377319) (lf 3350935) (lf 100617059377319) (lf 100617059377319)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (lf 62128917192783)) (node (node (lf 117110136348821) (lf 9445818464107210014928) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234853) (lf 3441003) (lf 7315234853) (lf 7315234853)) (lf 105015911309487) (lf 123709622493385)) (node (node (lf 10404224882845128286226) (lf 141304358904001) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691421747) (lf 105564391079976) (lf 3691421747) (lf 3691421747)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 10625612834976808796184) (lf 3490073) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 31339638497305) (lf 136352327729216) (lf 31339638497305) (lf 31339638497305)) (lf 43435877294147) (lf 128108474179749))) (node (node (node (lf 630829) (lf 9298240007368015970476) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 3408201) (lf 128104447402149) (lf 128104447402149)) (lf 106115557187741) (lf 132506252353737)) (node (node (lf 10256777044239291965458) (lf 139654621479094) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3288719399) (lf 3424627) (lf 3288719399) (lf 3288719399)) (lf 35738356228145) (lf 52232909905995)) (node (node (lf 1286173) (lf 9482770504547611443392) (lf 1286173) (lf 1286173)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 1335331) (lf 3227941) (lf 1335331) (lf 1335331)) (node (lf 101717107875993) (lf 123159530176596) (lf 101717107875993) (lf 101717107875993)) (lf 129207314768067) (lf 136904835670185))) (node (node (node (lf 1812111379) (lf 132507192090799) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 3424597) (lf 1400875) (lf 1400875)) (lf 9298023808194401697948) (lf 186922681647172)) (node (node (lf 18143619768329) (lf 2072701) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 3416479) (lf 12819226791) (lf 12819226791)) (lf 141300197744817) (lf 14698586317)) (node (node (lf 1286293) (lf 3383707) (lf 1286293) (lf 1286293)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (lf 113263121064130) (lf 17248821471)) (node (node (lf 55528088969251) (lf 3522861) (lf 55528088969251) (lf 55528088969251)) (node (lf 9150418326558640242840) (lf 139652339056726) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14027432133) (lf 13355938164705535279146))) (node (node (node (lf 46732801122323) (lf 1657386792527724592) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167055019) (lf 3342687) (lf 129205167055019) (lf 129205167055019)) (lf 69823216705591) (lf 1540278906820018198)) (node (node (lf 119307817394325) (lf 1720444884026638398) (lf 119307817394325) (lf 119307817394325)) (node (lf 11216124835161333678124) (lf 105563317338136) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 5570601027) (lf 1135026967093543068)) (node (node (lf 14966595743) (lf 3391763) (lf 14966595743) (lf 14966595743)) (node (lf 12282290327) (lf 125356808634426) (lf 12282290327) (lf 12282290327)) (lf 119310502125705) (lf 6778806339)) (node (node (lf 125906229469349) (lf 3424567) (lf 125906229469349) (lf 125906229469349)) (node (lf 11584834533905444192282) (lf 1867876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7449862223) (lf 68726792478821)))) (node (node (node (node (lf 13020446866) (lf 139104127639757) (lf 13020446866) (lf 13020446866)) (node (lf 100067236446375) (lf 3522881) (lf 100067236446375) (lf 100067236446375)) (node (lf 35738221977645) (lf 139654889193596) (lf 35738221977645) (lf 35738221977645)) (lf 62128917192777)) (node (node (lf 954862087519273109) (lf 9445818464106941382832) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11611234469) (lf 3211631) (lf 11611234469) (lf 11611234469)) (lf 140200551866527) (lf 119311307448473)) (node (node (lf 120407194837147) (lf 141304224751809) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959873587) (lf 119858042454056) (lf 3959873587) (lf 3959873587)) (lf 11953868503918762827842) (lf 123710025195735)) (node (node (lf 123705863954589) (lf 3244315) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524816023593) (lf 117661166649416) (lf 66524816023593) (lf 66524816023593)) (lf 58829979639883) (lf 127558718357668))) (node (node (node (lf 1679533) (lf 69826572574827) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 3195211) (lf 128105521160357) (lf 128105521160357)) (lf 139100906021045) (lf 1080987069898653896)) (node (node (lf 100615985504407) (lf 25233924152) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468971) (lf 3252619) (lf 7449468971) (lf 7449468971)) (lf 35738221944865) (lf 1558297154224209946)) (node (node (lf 2214830101) (lf 3195139) (lf 2214830101) (lf 2214830101)) (node (lf 11363446580124630417428) (lf 123157382692916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1026937276964839618) (lf 9371954918371161194654)) (node (node (lf 6644080675) (lf 3227943) (lf 6644080675) (lf 6644080675)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (lf 1679437) (lf 1117020815994978472))) (node (node (node (lf 3422740499) (lf 140203773485231) (lf 3422740499) (lf 3422740499)) (node (lf 58827831894059) (lf 3359063) (lf 58827831894059) (lf 58827831894059)) (lf 1564735) (lf 186922681532436)) (node (node (lf 10330428900450345598984) (lf 208915598770236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1450033) (lf 3539325) (lf 1450033) (lf 1450033)) (lf 106115557105825) (lf 16980336797)) (node (node (lf 2214846487) (lf 3178765) (lf 2214846487) (lf 2214846487)) (node (lf 34638307581975) (lf 1490998) (lf 34638307581975) (lf 34638307581975)) (lf 1646665) (lf 123710025113761)) (node (node (lf 55528894308389) (lf 3244337) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638710399019) (lf 128657491050586) (lf 34638710399019) (lf 34638710399019)) (lf 15906480325) (lf 130307900137643))) (node (node (node (lf 46732801187861) (lf 141303419363561) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064430763) (lf 3490145) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 69823216672799) (lf 14564384919)) (node (node (lf 119309428072601) (lf 17249067199) (lf 119309428072601) (lf 119309428072601)) (node (lf 132503030849709) (lf 119856968712216) (lf 132503030849709) (lf 132503030849709)) (lf 6644392003) (lf 53332690034767)) (node (node (lf 12819095703) (lf 3227925) (lf 12819095703) (lf 12819095703)) (node (lf 31339772813353) (lf 136351925076026) (lf 31339772813353) (lf 31339772813353)) (lf 114912455598217) (lf 13060772240729089523746)) (node (node (lf 1026919682362613922) (lf 3211577) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 105015911211163) (lf 138553766936676) (lf 105015911211163) (lf 105015911211163)) (lf 16040730831) (lf 68726792478765)))) (node (node (node (node (lf 145140366901257) (lf 132507057823917) (lf 145140366901257) (lf 145140366901257)) (node (lf 31339370061861) (lf 3227973) (lf 31339370061861) (lf 31339370061861)) (lf 68723839311901) (lf 114912858317001)) (node (node (lf 30238650343447) (lf 679987) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 3342703) (lf 12685025453) (lf 12685025453)) (lf 9371810785588751548590) (lf 136904298930329)) (node (node (lf 102815008776339) (lf 141303956250849) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959840787) (lf 128654135607336) (lf 3959840787) (lf 3959840787)) (lf 117111478853827) (lf 123710025162959)) (node (node (lf 106113677893785) (lf 3178785) (lf 106113677893785) (lf 106113677893785)) (node (lf 94300641436780481776779288) (lf 1638472) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 113813212455107) (lf 132506789388489))) (node (node (node (lf 647215) (lf 69826572574767) (lf 647215) (lf 647215)) (node (lf 128104984289417) (lf 3342667) (lf 128104984289417) (lf 128104984289417)) (lf 106115557138589) (lf 5704933395)) (node (node (lf 118208171532435) (lf 17249018073) (lf 118208171532435) (lf 118208171532435)) (node (lf 91277957943850287122169894) (lf 3449251) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 11806208974138999439392) (lf 14967070875)) (node (node (lf 10805813403) (lf 3293443) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (lf 47834058006599) (lf 1843297)) (node (node (lf 6644129827) (lf 3457321) (lf 6644129827) (lf 6644129827)) (node (lf 136901614280857) (lf 119861129461846) (lf 136901614280857) (lf 136901614280857)) (lf 5436448837) (lf 61030211084363))) (node (node (node (lf 10134659219) (lf 1144046262788145326) (lf 10134659219) (lf 10134659219)) (node (lf 96218878664867) (lf 3539287) (lf 96218878664867) (lf 96218878664867)) (lf 69823350956091) (lf 14295802005)) (node (node (lf 101715094462613) (lf 17249050813) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695688745) (lf 3441023) (lf 62125695688745) (lf 62125695688745)) (lf 7121298999747529801888) (lf 16980385997)) (node (node (lf 4228112411) (lf 3293453) (lf 4228112411) (lf 4228112411)) (node (lf 11437260579666835849238) (lf 138550679928886) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 44535120437257) (lf 15101272225)) (node (node (lf 95119098552483) (lf 3375413) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638576115755) (lf 139652607492186) (lf 34638576115755) (lf 34638576115755)) (lf 5436465223) (lf 1071986469458493610))) (node (node (node (lf 86321931657363) (lf 132507057856721) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703019) (lf 3342691) (lf 3288703019) (lf 3288703019)) (lf 106115691405487) (lf 999917878962077846)) (node (node (lf 7969822186296669536392) (lf 17114587327) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751766697) (lf 128653061865496) (lf 106114751766697) (lf 106114751766697)) (lf 111063963566275) (lf 69825498701911)) (node (node (lf 1318945) (lf 3162391) (lf 1318945) (lf 1318945)) (node (lf 35737953558553) (lf 116561118134336) (lf 35737953558553) (lf 35737953558553)) (lf 119311039013001) (lf 55531981545509)) (node (node (lf 25841275035683) (lf 3440955) (lf 25841275035683) (lf 25841275035683)) (node (lf 103366643761306) (lf 2031736) (lf 103366643761306) (lf 103366643761306)) (lf 14966972615) (lf 68727060930637)))) (node (node (node (node (lf 13423018121) (lf 139104127590573) (lf 13423018121) (lf 13423018121)) (node (lf 10920724715757726105608) (lf 3211591) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 95509714830349899919622172) (lf 132506252353743)) (node (node (lf 47832446984211) (lf 2039991) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906349229) (lf 3457393) (lf 15906349229) (lf 15906349229)) (lf 9371806279240076607646) (lf 9150593986187843240088)) (node (node (lf 837756402579759250) (lf 9482770506747171700960) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638579221) (lf 139649252048936) (lf 31339638579221) (lf 31339638579221)) (lf 125908377182403) (lf 140202833862815)) (node (node (lf 864779649745649816) (lf 3326241) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 136901614297269) (lf 138551887888456) (lf 136901614297269) (lf 136901614297269)) (lf 129207314784459) (lf 128108474212521))) (node (node (node (lf 1695919) (lf 13503584177088541343790) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 3244369) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 139100905971885) (lf 6107586627)) (node (node (lf 963870386419859607) (lf 16711884985) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16040468655) (lf 3187075) (lf 16040468655) (lf 16040468655)) (lf 106115691389105) (lf 15101288661)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (node (lf 103366442524820) (lf 102266795671606) (lf 103366442524820) (lf 103366442524820)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 11476983971) (lf 3260715) (lf 11476983971) (lf 11476983971)) (node (lf 136901614182553) (lf 128657222615126) (lf 136901614182553) (lf 136901614182553)) (lf 14027432139) (lf 61030076801067))) (node (node (node (lf 1220629) (lf 1657386792662171728) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 3490139) (lf 129204227498147) (lf 129204227498147)) (lf 69823350956079) (lf 52232641372183)) (node (node (lf 119307817394327) (lf 69826438225983) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446957) (lf 92369177608216) (lf 62126769446957) (lf 62126769446957)) (lf 9445602264933327044768) (lf 1135030266031145164)) (node (node (lf 6375858207) (lf 3244303) (lf 6375858207) (lf 6375858207)) (node (lf 12416639127) (lf 116560715481146) (lf 12416639127) (lf 12416639127)) (lf 1477224663142137864) (lf 123709622460577)) (node (node (lf 125905692565667) (lf 3506485) (lf 125905692565667) (lf 125905692565667)) (node (lf 94902964506261946789871642) (lf 131956428636256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6375989323) (lf 62129722712165))) (node (node (node (lf 117110136283283) (lf 141303419314385) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703013) (lf 3457381) (lf 3288703013) (lf 3288703013)) (lf 106115691372703) (lf 123709622509769)) (node (node (lf 50031738724379) (lf 141304359002353) (lf 50031738724379) (lf 50031738724379)) (node (lf 864788446912544936) (lf 139648178307096) (lf 864788446912544936) (lf 864788446912544936)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 35736342732825) (lf 3326231) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524279136281) (lf 125357211287616) (lf 66524279136281) (lf 66524279136281)) (lf 8560262138234951729288) (lf 1603336999258325028)) (node (node (lf 1324083581899038754) (lf 3277117) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 35738222026797) (lf 136355146301546) (lf 35738222026797) (lf 35738222026797)) (lf 1712209) (lf 110016382146554406048989228))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x38563b287e90a1a1dea4f1c9e315a62602709c7e71195384618788989c1f1d94706c7df0ef5154e3338553019931a600389ad125f2b044974931926214146344e0b8306315e62b80389c1314cc3334e07850a09fc25b4e05860e0d4a701c7cb0f8a16d42c94e018fce30e26ffc069065933f60368cfc9bfb0ff42594dfb870a0c241fe832a929f253c0144df9839e32926fbc413070a33da6fac3fb1be736444664df199e622ba617cc2f156937be3188ded80da19226f5c50b0ef524b61c588ae925724b44954de9889e0fec26e4de78fce23226f2cc2f148d378e455806d1bc32aec66c86489bbf104c4664ddd80da0cb26edc77b185e29f26ecc7e11baf23246c8cd911589375601c883d12c6299454a424d849a094435686ab01fe04146e9c5910b1a3122516cabf1459111e27985c10a5d1116223802b088937464898dcf0db6337a6e7c8db1b9b1b746954dcb919a2b0c4a38ad118793726197833106d60fec2704d438c4a350a66fc43d19bd371e2e585c70f15371636b8cf911b61b6466f4dc38b8616a26e0c5d100621b644144dbf8b9a14a26dec5cd0a5d36ee6d98db9903e2a0a6dbcdb31b6b206c5414db391b610ec5414db1870e004c0684c6382c605bc26e4a838d9e318a353c94715062a8c3e186a7113136be424861d111d36b61dc819d01f136ae34a87629b5310e419f4da7828634aa6d2c2fd09b1368e1c288ae9b4332144554d9f8592090a6cec8911b370afc4434d99927a29ac39e4d97840609026cac64b1b2729146c8c93d1b1f2acc4554d8d9a4a22aa515caa11455362e3ee878a9b131bb439e4d8788ce34f26c2cccf1565360e14d80309b0311744714d7f928e293c3304d7d919235ee6618ac29af3251c5688d3c9aef1bdc6bac45d11c935ce65a86609ae32adc5294d6f95a6293a6b6c29b068135ae01c847112c22a4c5024d6983ce1e643c64819888210fc40c4d6783ce1e64400878c9acb25dc55f89969a5f17646974d638cae0d0a6b0c3ad19d5206640c80309abf0bc426b4d5d88460cf26adc3ad05fa135a4b2ca67127700e449d89649ab3183c3a04d578c721bb43564d55823a1af26a9ca45158e29aa6a8c60f0abd353e27885469a9b205401849b5956e26d26a5ccc314f1352666b8ca49a8f14943c54d45903222426a1c815112134ae40c8d2a9a8330b44ed4d3f985a291a69ec6f711c934ee4718c4398862b4269cccc314d134de1638040927f24fc5364d35949623344a18acc98cb31945684d3393b2282a698c943157622ba697c5db11c1276656389d89a5b33744704a7b958e29ea695c81b0061261e53889869a53278c693cad31411349649f8ab493172afc4c54d23956a2adc5064d21941a347e49f8d1d956a22b268dc1730939346647285e711c5345e01c810912ba2636560898c9a2b10a41f94d139a0e275a688c59709ed343e4578d0d998a2392685c6610bca2382684c83511c1341e4a38ad111c9341617e84de9a0710bc1f94d019092187c4464cff8a4e00c267ec6310c9526de20188cc928325044db4cfb8e42169435e4cf9903e00c267bc8b119eb2334679cab319e32b1c5624cef88f630fa676c6f111c932f665e821e997f32fc4f14ceb85fa1382674ccb10655339e4a38ad111c527864a289e099cb212c0204ce3948a24f4670cab3115d337e21d803099bb33144574cdb91622acc56389d9065d33664a18a4a99af192c53fca7f1542292266ac32f19a7292c668ca7113bd333e5638a44944b330c51249dd98ee2772666c3ad1997079c11e4cc99166331e4718cc59562330e5698ad099832ad455b8a9c935f2abc4d749f3928e27ca65fc947156222c265ec9b7128232e265dc7970a4a160a65ccab9116132de40488da996b294c55b8ad69967257c510caaf14411c66484867f0e321d8a658c8b11907320c4ec4caf920632b621c88da995726444dfca93137d32a618484090655329e2e68030994b142c3bf4ca38686328621b8c9f886a00c264ec6331131326e27285b30b26144464cca2d157e284a64bc78f0f1a173c40b8030992b1e3c3c685cf0a5132362fc8c8c992709a43ed4c918eca1f7c3e24c8f95a62a0a646c2cb0081322e12c80408b8b17141498030991309641fa4c87891e12340204c8594f6320e5638ab299032bc40368b2e98ff017c3244c7d82920fca63dc47907e531e63bd8c77928229fa63ac09b06a531ce47588da98e31ca4637c727008131b649e89d9065931ae498806718d324bc0034c67927a29143244c65928e290a623c00703a2311a631c6cd006131863ea87db053e317e2e2803098bb0b1c0e04c5b909e3166426804098af257462ac02918a724c44a84c51925a019c495c92b000d313e2d387d8989b019c625c06f1893001c623c02912562afc4a74c4595a6278a620c0390c2231044ad4c43928e2ac44554c41957e28ea407c811101e00c261fc42307e530f623388e298771fc461cc413119530de29f85a109ed30d60038c33807224bc560895c9863257401c4c2f919230b649f8ac8985722644568aa315a62ac2614c4f30fa5309e1d380f8984b021432c4c2386f222ba610c1e70f1d306660c8c14983f0e145a04c19982e30640f38c1d9682306e1c78b029833305c1be837903ce2c1a60bc36b067a30566098b41070a2c82609c37306f22c92608c1390061) (ReplayFast.packedGroup 6 0x7c1218fdf848a3f760dd82109fb72a644714fd99006236a7ebc4291fab369c2704fd38b4a1f4a7e8c19709c13f3e2fd85ed111d3f3644485ef11213f2e2d285fc9f930dc463a4a8995422a2275dcebb115d3f1e00d80fa9f8b330c72349db956e276a7e1c70117493f065598a85958e2a124aec13709b525467d0883900722574560895111921fbc3f680289f7f09641664fbd8a3213da7ddc5230f253ee640587d30b821e2a7dbc16d07e53ed631c8ba29f67211c7d8c8450081369e6d388da9f5f201440380309f5b0a0413f832a9f57203c46d4fa984c20fc24adc95b00713e9e149826c9f4b17343c84fa382ee1d0a289c55d0abe138c2894fa1883623327cfc2b505660d427cec46f1f371bf4472406980d2106c1964957805229944ab4f998e023e5e31c86609f2b224c3bd4d1d956e0dcc68e4f938fba1e427c8c7e111953e3e3af88909f1b22242e5888e9f17183c5688e2c9f1310a446d84d909b60a642e88f87828600c27c2c19b09b93e0e4a5892f925e001a50cca651431314e171802918a627327c0c0290a1e254c50bcaaf142d3dfe15482a706a13df613383f09ef7225c72d4f79947a28565608a149eef10a446d4f758f4e3dce34c88c494a72adc52986649ee31f7c5d64f6f80b204e40464f6d837a07c27b5c01b01e13da60df83f09ecf006c34c80f89ecb026c5754f63996a396a7b0cd7b11953d7e0b180c09ebb0a3c1f84f5b84d20fc27acc5190f153d5e0f38d5c9eab108c26d4f5382c204dc0d04f51848e32427a7c4f90bfe15ea7a6c3fb11953d2e2d184f69e9318e45d24f47923a189c4474f4590c2232c6788a9a9e87148c3c54f4187f20fc409d8c609a9b1f743ea4823902e3532410c821005e208a79fc2e31e7b00e44ad89ca943b2afc50e4f3b861e119c1f14f39987a238c79bc45716813cd6016802b1049349e2e1803089331b2439e86ed1659125e24c803b092d293e1bb81851cb612cc6938a4e9e672b245368eed11993cc62378f2f8e162392796cad1187932362448c8c9e570b141364f298dba1b6c0184f278dae1b640184f258bae1982791c02d005e110a790c341067a05140454f1f96d6100c5c14f1d8b9618a278dc30f1e3311441a84aa5954a226278bc5510e753c560ed878c993b142c5cb4a4b949632745388aaa9ca718cc7294f13890a0102788c29708853c3e1848307167d31e62858c7919393c362e486289e17120c0204f09913622845e14e118eca2fca6ccce111b32396a4adcabf12b531e663c8aa89e0f13cc2d54f05913236643304a8d957e2a32781c03901462584549897c9e030c241954a7f8c8e29fc3bf4eff8fea1df277ec0c51c853bee3ee88c89df30b84433494380da250c5664ef78fe2142c77ac8c91a7e191a523cab7148d3bce37b8e8094fb2adc53e4983956e260a778c3071bbe0db47754eef959228a655b8a289ddb04c439e4eeb9592279c1a949eb942227aa664c45d06f23322774c00b00b638e2773c0911c0937a66f488e29dcb079c11d4ee38fe22322770c3b909ad3b7e0c287429dbb33144704edb8fe2375a76ccdf1136d3b5e41688e29dab2b644328a9f95422a7a6c2c8ab1b0a191a769c9010ec53b462d487d89d9f1e5c6a34e898de23a22668ca4b19a20cb2766c45711c53b2e3ef8e3a9ae735cc4704ec981360ddc72d845d13d20d4a763c7971121257e4af80389867001c0fd8c329d8b204c71a4ec3905a2232760cd390e7939ee233830f11ca39ec1a9493f927e22ca537ca7114dd3afe3f088c89d7b002c08e8e389d7733cc4684eb99be2377a75bc5170f513ad631c8e5a9d671f743c64eb19cd21372757c40911992b16048805c927b24f45628dde9d5b22ac3ee8c2e9d571f7474b4ea9927a2b144644ea7915a1fc46174ea588263a72751c8cd039e3a8656789e106552b4642f8a9995a22b4c54c4e9f810a03ea74ecd7b11993a6e4648e999af6238274bcc2f11593a5639e88cd1d2733c45354e859d0a3a02748c30706553a2e02f8e8a9d1f01fc1a144a5894a1cf2746c3c3010a0f22745c4f90cb13a2662188e09d0f215c3e94cb3996600e2742c93f11553a0e036832e9d03183c39d4e7f88ba35d473ec3511cf72b5c4f3cab713cd39e60e7832b13ba329273bcadb19b2191a73ac3a301f139ce0368e719bc222c2551c3fd07c527a652a8a7113d1251e4a38aa3113136665288ac7154929166cc8a449cdf0e44736c185115e2ad639e893f927e2ad2735c44f11c939a61fd88cc9287250c5258e429ccf026c0c286651ccb293c4a38a690e79398e0c2873c9cc30e4c4584e5f9ade2ac272ecce31c85396e04d86649cb31994698cd3114a9395e521809b128e293c3324e499c920cb272ac2e110c1394e28586469ca320b44454e4f8c62191a726c60f1c971bb439d4e499ade275a723c82f11c138ce3b287df1c6539166d08ca49c8718c43244e419b421df271fc8b3190a1df271ec631185538ce4178e3311c138ee3b2877c9c7316ac35e4e3788ae33b271ac8ff11b5283e1c888b0928b25145074e3395a2251c718ca790ef938be4178e2d8dee2382467c6310c9234fc4674e2b985a384a6a8c50b1aa138a604d8e27861e0d4a616cc2d14f938961cf833c9c47183c42f4e218c1e219a70fc5090ef5387631d892a9c37026c70cc45106a5385e31a86371891)) (q (ReplayFast.packedGroup 6 0x1cc495896aa15b300c8508b8aa15742845f950a987a2061c1c38f00a14f013435950a58eca1da43b3863914a229ac56a86610cca056c39d85d7214a300c8508b8b1526114c4eb8c3113aa24bc02686aca14b11a447090a300723a0454a883ca14711a447085e5196614ea850c6dd0db642364078cdf11b5226644c8b68a0c727ec356908d0d5522668318898a13f2eec3768bcaa13b0e241848631115e2acc5588abb199e28446b7909b94de198484cd0930e75425e5878bd3039e0e24457906f1565226644c8be6a12b14440038a1aa12713b42eb86470aa216dc841489997562ef45e68bdb11322cca848c071143a25aa44cc8991629423e1848a10a11b1984332908902aa2844083830b211724cc4c74d65829e0134094810692cf141429d466381fe040c5288a6b0e761cf40bb85b10baa061c6b289971332198c26d84df145a256c62a84eb07f60b3c2ca824f0fd6259a844c76920e5421e2ee90730b2a14242da8780a10b1774841c5111426287650e853aa10311a422b9058a0ff198433285dd0aa21cec5348cc311ca402483ec4691e0541ee4bd895ea0eb402482eca1115a92266319830920ea294453586610cca1cec39e85d7029e22641b78381070e35943568a5d148e41c44d04d65829e03fc08281871aca028a44cc5d7039e18cc44c87670ed241c45218a4d13aa278435686ab1e0203fc08285b120b941c63b487670c8e390c285806720e122660e78633061226844e1889914ba33644f086ad0d56390c5498f0101fe16c4036840520f3061c83bc939133541d63198309199e27644fd8a110c8e390c54986ad0d561d9c3b487650a161434037806d00ce040c83986611ade29a439d873d0baa061c2ca8a33133541ce2ee90718a76001c511506f8612333c4ec8a11065e3c043b3876900de019c202892b129e41b62868646a0d724cc51850698dda2d82833cb2d0dda2caa832cba7174a1bb45d15063979a2ef4830c6ed17b5417e4cc8186a0bb1014624505b932e061a82cc6330e761cf469789551336061c094812f0d5a19245238a5c9a27115c6898a92a0af26346185055986225b403850538c721992828d051071e0e145805051960e0e24592504f95ae3494826c8ad2097412c1be83891641412e580837316052a4e1fe8a92a08f411c8248bc90e022ee2824c6f10dee2eda823cbe5178e1bb45eb5045861e0d42821c25b0fad41062f685f70b0140fe2288403096140f61348f40a0772f846028afb0e7a1cec0c0903982f640de306860718ad40d60438437067d40ce04d8668a06340c4581839315c540c61bf837d15bd40be5a887e7169940b61c98013044540ae0b381a0a053208c01885270f21409e16282c9038140965aa8b6f20123032811c2691f5e1f52810cfaf0fa5407e01f85f30fb629c4135501d8bee17cc27b501b82e202fa80cc5f70a99403679b900ca02f115c2338b409e6f23948048f36a023404480acc030fce2fc2809d00916a6391c5a850119806402c5f8500f9c221f9c3bd500d96b635d459f500b8eca1dea7f7cfef17fa1f9c5f5500988ce2392803cb69169e0c3c23383e0a00b00ec42b50038bf6215c397c03b0e651cae397803d0e55400643788750fa53ffe290857a9ffb05c40604ff19fe22c0c1bb8ade9fe30e341ba8ae29fdf1f843f88be89faf2d345548b209b8b1b9468ac1470cb12a9e3638aa695a70c0414c8ac7851a1f52560c08501e92a960048aa4957f3abc46487f116612ade20487f115522abe6a088ca955b1f4c538882a95571e4452fc1bd14bd2aa60e78ca8954f1ad43658a7100612a9603f8aa186820cfc14d81ec95270c241c08a77839e0caa53ac45106ea12c2539c5a709ed29c63e982930fb529960c2838d096d297e14781ea94b70c1c7f84a5992263f5a52ac9151b8928e623a8d14940f0ae47f74029940e00a2003ca07000d267e503899e92ff281c4bf4975940e25d201cca65007124de5328936946b299451a499d94ca26724b9ca6512e52556549895492732a4c49c4935952624d2519ca931465274654989d092d32abc4b44933955e24ca4d3caaf134d25ee557897a92df2abc4b7494d955e25323b7cac10edd28be5608a2e93772b044dd49a5958226924b6cac112d9280e55f8a0293732afc4dc49ab957e26aa4bbcabf12ed268655b89a094232b1c55245bd958e16f20dccac703710156563805493f72b1c52d49f5958e27d24eacad314b10a2e508828a826b284409a4959942225624e4ca1113f52626508898892c329c44b049c794e2297a4e2ca7114a9259e550896691332ab444c49c3955622624d0caa71131265655488988edf29cc3b7499394ee1dba4b4ca750edd16f651c85bc8633275418c42b793920ada145c9c70515259e4e2828a92c7270c14541b9934206e209ac995026925864c9813480ab259c02a495992d2015201cc963007125564b0803880532564014495392a600a249cc9550051001e49c8006926f24dc0034935926a001a499c933000d3fee2e880309ff31d9463c4db7922636da7bac3bf1ee93d9e1df8f669edb0a3c7b64ff7921e3dda7fac3b11ab93d5e1d68f569e0f17047834ff383b2078c1364ff1912a0c440e9877c9fdf0a341814fed830a0e0c2594feb82921ba4017844c9fd3006c07c4fe78b4a1f627f2c44f1a753f8e30b857a9fc3) (ReplayFast.packedGroup 6 0x1f6428f85f51b854266516894e92d31e54865860f17e90f664728457217e391c5fa41f7a08e07dc3b883d912d22ecc5ea8be316762f1458e8c0f0c620c2484088e5201211ac234845716ae227c6058389115e2acc55d8ccf14de19240369058a10318c456b8adb148e35c484d89a092d31dc48238969210230345f28b1f178e2ed484e8b3ca10325a4823909917462f0c5868bb716562ee43198389115e2acc5588abb199e27ec6618a6f0c921ab4472806d0206420284cd04712d242626bfcd7f1561437e537873aa1332ccc5e68bdb06121dc486f863915ae2b6c5238d711a4a26845378661115642645d850df91ca11ac23484570c722fdc5d588ab1576378c5379058a0ff20243e988db0b86436a4b4cbfb177a1dc4823896921ba41fc59a8b29165e2cb431890df15ae2b5456d8a471ae227ec53786490c8e198433286ab0d5a1cec39e804509c6163407f8551018a144403889751435437e804889f164141fe5e6907f17b5437640488db0f16173486dc1490dc141fe823907f138a2b6c86d507f8c721dc43308309175641fc86dd00921b3227c5a74969966625a45e650d7996a23824b4c96917b541fe56b8adb148e2684537909892d318e43ca8bab21962fd47408a6d14d6291c6b889fb0c92191c35686ab00da019c081907e87b307dc1ec896917f143564a28adc92d325a45fd50d38c06315a4b4cb3312d22f6a868c7950f19433e44f8b46a19b0b841c084b0a1971e6c5cb50c9877a23124b4d047177a25a45e650c795ae2b5456e89db13ea251419683e31fda12cc0948047029a43160848073218725bc4c750c188ce0d4a4b4cb150c720c24321896908ae0e041fe8d3d15ae2b5456e89db1ae226844fa89451e020cb4330866507c63fb40e2804509da03fc857496992d242fa859ce5b16a525a64b48b81216637445fa50b38c72391c4178ad715aa2b6456d8d7113f62a7c53786610a66430c8598b970d1a149486050b38eda1dac31c90b2a1871db43b586390f362e5c859c60f0a6e217c85987bb020a1aca860c8c50afe0ef400e49698c720c245088ad512d242fe8558b8092d3391c5fa8dd117010f660fb8771208e25a45ea8be31676302c5e28b1d181e18e41848389115e2acc55889d913f6284466183d892d325a459950bd905e3a224b4c96917f542ce0038a231d0214ea4b4cbbd162a411c859896915ae42b669290aca153147c27b4d798fca31524b4cd7913f627643b88bf7179a239422b846908d6238444983d916fa42845ee876b0eda1ef441c86b312be041449943d98712239422b846908d6238444988af15622aec6b78a6f0cc2199427685e52152257c0e283d912d142ce18490b316362c3c85dc639216b28446c750b3861235e450890a78c722f326bccab3215907de0fb8be691330b5c43243d992661ef485341f7879a226482381f707b22f545f18b3b18162f1458e8c0f0c7241ac0e78d1321650f6682383d917862f1c5868b2b071241ac0e78d1306122acc5588b7914f6276466190a1065623944708bbf080e101423584690eca20e424cc77d18621fa462a43d9a08e35e459e8b2f16722cb431c849911563a245598ab113f628446b78cc3062a0c5c330866511ca17940ad846907b2257c35984eb126535e682383091af242d45eb8b0f17a6073c689838920d62dec5598ab1214229ec4ec8cc3179e1df419588e511c220e43f487eb080e42e623590b788d2315a85ac3090c72251c55890b511562c6a85ac3090c72251c55890ad97ee41ae1c488ac9af341ac8238765215a35e45878bcf2142344c5bd50ad981a2c7c85690a59526320c6d14d798eca429458d8b172142414458388ad08ae35e455850a59126073c68990a5170e0e2445690b395662ac455d89d913f635bc6618a6f0cc2199485488e4a14b1d948598389115a331485250b3a1422ffa852cd13039e1d9444990a111ca2ffc1c488ad15662ac455d89d913f635bc537866121521992835c309208e2f945888bc917c2344c31c838916fa22b48508ab317ba1d9450841f7a08e07dc5de4f05818a1cf20fbc1f71799198e187905c83ef2f6c0fb8bf91666113c31c83090cc6284456a88e517f5198e58a87650ed21d9c184844f0cc642b4549838107fa275c4ec89f314160f8c1f084b1020a0b5416d8933137a0952331c1cf089e41ac69e41f783ee2cca24cc6390ece1da43b28b3521422c9422b8d3d15aa2b6c4fd8a6f09323ca4355873b0d5a060c13a85b1056f041462441f7962a0c2431c81cf0cc607dc6078d3d15ae41ac4d041f7861218e48528947138628444d08f0514d2275c4e289c713ca2b544fb873b0e7a2a4c33286ad0d5623942eb85b102ee053c5c580ff020a13ac856824d07c20fec20284db09ba253c1b583a5059e256c4958b591f3e07dc15b50a5839e18e43b286dd20d623948568c031e522a4c40789d711b6275414890878d5616143ec506b8eca1da43b3863915ae2b5453e8d7113f6198435686ab020a41ac8434663839e0c2431c90a5128e270c50889951e0a29a44eb89c5138e2b54549866521522e2c54981cf061218e435686ab0e7a0f441988f01018a0dac1b78662a16325bc4a950a982b611a447085e512aa266c356873d01fe42a2852cbf90ed21d9c0e783090c72190c85289d913f61ab407f810507a20cc47808387215f))) (q (q (ReplayFast.packedGroup 6 0x453456b89db1e020fec46d87dd07fa29f48a486cf21ba44cc56c8a9f0efa1d943ee8db7101e452c5fe5057962a073c82b88e3187a113c8a19151074a36cc8b2c8d922bb136414c8a82a287227c79c5057962a072c0e7914f0dee1bec37e8ad715b2276c54f913320ae36cc367914ca0af2b5c4ed913315aa27d453e81cb038a0c24352905708d2115c4af8c312292236c1fd832d00ce450c895505795ae276c8998a7d0d4a457482b9148a2bb2b5c4ed913315aa27d44f383090d4a236c1fd832d07c6019c0368109131e26344bd80a506a6457444f8b40a2bb2b744a284b105aa30c28a7cb150612238456b8ad515ba29f44ed894521ba453c235913722ba3c041fd88db0fba45248af908122c736ec8b0c89d1775457e3be889320dd457623588e122a6073c8abcdbb17cd454e56e8945226e2b5c53e914915ba251489b8ad513ea2b5c4f3830911b6227c1fd8b4107c605541a9514f8d4a2c544708ad715aa27d456e8945228e276c899830922a6456c8a78f01065e0fec46d86cf22ad453e47081cf1b661b3c8a7515b913e405a8a9c6a5162a238456b8ad513ea2b744a2914713b644cc184915307f60cb41f1806700da04244c58997030e3b028acca6f0e79454e3528b1511c22b5c56a89f515ba25148a389db22660c2453e88db0d9e45248a9832f22af01b43ee8adb14de2b5c53e914f0f0214348aad0790e79454e56b89db2266073c8a751519b762d328a7cad9153e45363ee8d2b1b762fac8a5c86110be0b5c81b51498fba1b3c541880f103e2e0c5bf8765039e1df28a3c9db22660c2422b83fd09623c0419683e307c20b5416d81c5228b019c08489bf931e26444df8255228724cc8a0c635227f1dac4d0513d80da3fb4699832ca277097c3ea458795ba251456a89f515ae276c1fe84570d4a3c0489b85bd0b0d44d66db8b19105e44d289cc6310cc944de1fe89d182fa12ca2dec4050612074413c8b1307c236ec22b8b068b0f2b5c4ed913315ba251456a89f50612115c1fe905709620f8c1f08f01065a00dc02381ab0212263c4c889a71266274449c81d50a0a0b942c387f30c1a16f289ad08d162d44ce184840721e701bc196505795ba251456a89f515ae276c184845707fa0f8c1f0832d0962011c08482a520ad38ce0fb90f31c662fe2898c32d02560f8a897c013044144b63e285b50f9544ae4c689bb04aa0f940238108a25326ec6185127901a1e4288fc0130abd43fe5598abd13b227d44a290fe9c67447c3648e33176144963f9860d10bd12663b2883b093142de0c3873e9c672c2c1c48e330dfa1bec4568ab3157a2a0c53d89d913ea251487f8b77087636ec46d8ba90fba20440e790b6a1ff0c2422b83fd21fd448e0e78cb11e0144860e78780a1e707dc5fc90f3223f1b245da50f38d9243cc5854d17855e345a87fc32d07c612c47f684b3008e04a416a807312de257a879ce33218f1bdc44e8ba2a18b0e9426c50b79c762eb2719c3090d4a38cc5d48dbb16ee115c1fe8381218e239284bc047218938ce0e78d1316ee36dc5d78e33175a423636686cf211907de0fb8b3297231c1c38290fd0eda24bc5c88c30a0ff18cc4578ab31562333c4fd8cc30c8e1ab435588e511c2040c2d985e1216d2e4623483d99076238a0fbc1f717b50a2e4178c3c83ef2fec18483d903ee2c54145838921fe1bc437e86fb174a2f5484b8bcb115e2acc55c8ab11576333c4ec8a851282330c537907f1862257c4ad899713962e4450890e71bda191c32484e900de019c62a89330b6e06bc3a18dfb030d439e1c490dd8612439a5c8c94d174a0e2418488930c6a18dc49981c51bf60cbc780806f00da10140c38c550e8617fc30485b10c1a2e4400b8bd105ce1e5c10d90dd21e606c45e7882d0f9543fe58a8389175622bc5588abb198629bc87f8bcca12f0e244578ab313b229ec4548309039e425c88ec32f2233224c322877ea1ff239422b846908d6445c82c428b85162274605428b851643fc88c511b89d2144283fc46911c620b441d907f179d26165158984a2330f3444e88a52049445e3198309070e01b46f68a43149a27544f086ad07a20cb266ac38705a301b466a8dec85172b6c5378ad513f62b5c5238309079a22745d88bd30c661bc44d08ded0d5a1aac07f81050206161488b8bed05162ffc83f880911b61f640a48291058a1b8413585cd037a1e42145c4ef15aa27ec56e824d0eda16342c787bb125e24ac4a78c31080a072c168828aa22f13bc68987650ed224bc0038999146e061c39f85b10baa165288ac6350c6e24aa889c4ef126544463198baaa21f02cc07a510d8c8224ca885c457071e343a884c1770e79441e5c1910591b61b744075103a0a222b2880c8ad198a4022745ca7b13b21dfc745832e87b32f6c1ec8bfb21ff1bc45e650fd8ed618fc50850fb830e1d0a1ecc3d917f543e61fe832ca1ef0bec2ff888ca1c3256c50943d9a1c22fe41ec8b32a1e3182439d50eb82ee13721ecd0f121d60f6287ac78f0f160a740f550f39026221a6e3cdc70c510f665c08dd107b143c622b90eb11c943be58d90cd180943b617084b0a1d72b5c874cd2517ee41ac58a50e7880a43960e5832aa1c7088c11081a90401438644e81f694cb0b8453250bf979a42763788bda9b87370c794509b85c221926e1c81f11b60a6c14887910faa) (ReplayFast.packedGroup 6 0x61a8c7ceaf159a29bc5618cc31592276c523846908d60c242048f012266437419681c500ce46368ab91478df6451a09ac1351665462e81b873aa3131d9459a5187966a20bc59b518580d603428c1cdb911b501964ad8c3122da39c4323850d0a0a253c032892ea30345b46c2517f92b630c48bf916d1ce145fe0358063129e1404497517da2f6251c3bf8315126145ee3b48767125d45e637b9138826b04d45ed517797be20bc5ee4135826a2fe28bacded22db18d431b892ea2af256c4af89330a02253a8a1c1bf04d541f6235907c9c6745346fd41f7915e2acc4ec90dd22662aec5378ab1198607148a6914308d611a446f914e826b38cc0fb813517f544f61fe913ca26b18c45e35057971611445ac4e3192b60b6c4a7458799a2390a1edc9471c6104d682b858722ae2c6c8259051026a0f6c2decc4311c90f6e37b88a5161904d6234846b1b762c4c18486cf226a36dc6d98b190fba203c58b88ab0eca2acc55c8ab1157a284453d89f5150a2a7c6618e0f0efa324442f88e10c8a0c942de83db0e7204d481b51578b0e415c837c38917ed161e82b858720de2fdc4578ab322da455a8a7d14f030e1cf28b9c309115e2acc4ec832f00da019c86e9133157629bc5588cc3157225044fa88e311ca1bf437d91651e22256c6188949132e272c4a7898d030e04243a183e70c1218340d8801705ce086a8b8c50b0c8e224c652516585560acc10e4f11915e2acc6678f10a29b22bc5588cc311ca1bec37e88e31566276489989f5199e07141849161229a18d4323916389d228428a6c935126626444af8109229941be1848b1b1b762c4c4578ab314f6276483788af156627d46dd8b130b7a072489a9142a29b0abc1f3514592b6253c286864ea28722bc55989d922662ac46618ccf11c2238c37e86fb08d23c464ad895f129e14048b089328b0f415c35285872286451437e86fb0dee3c445c38b79115e2acc8b188df22da45348b2516d93b229ec18481cf20df44748375165915e2acc4ec913313ea0c2446d83fb07c60f848b08d16a2c7229479c51618c6e019c73845018c6a14043234f11a0ae161c352914308ae0ff44718f11229a448c5fb515d9a4a27da788c30908ae0ff489e86a520ae161c8a188e3228a1bdc37d86fd1e223c044f08abd115e2f0c8b08f23914a2d52788c6a520ae161c8a286fd0df61bdc22b914311c6458c37583cd11b63c8c3678f1122b9458e18483fd227a4586184916113ae31144f9835320f601341f15161861244cc196806720f645844f2507b86a63e7c83d80a4a2bb458c4f08abd115e45745aa51638612115c1fe86a522660cb4033915d16aa22bc559916193ea45828aec1cf105a0ff422b830922ba275c4f089d913e62af450583e3115e03f45f690ef1112223435e87970bd218a28aec3fd08ae0c243529133065a019c8ae89f722c30f8c68b83e0a2bb34944579153914a2f0a8a4c64709f21e428a2c6a522860c24472846b08d2115c5c388af15662aec53d89d914de44cc86e873d229e061c8a49144a29f265c4ad91479a5e1cea8a2c06d065e07148a9514395ae34948a188af170d450e56b89db21ba44cc1848add128a2b544fa845707fa44dc25883e307c23c0419682d503564512862d14104a9161e18486a516362c1c22b83fd0b0e22bc47188e515661bf437d89d913ea44cc19683e307c2019c68b5057962a415c1c08b810d9e450c86286f71b6e45846d950c586122c548a191471b66453c8628a79150235bc6618cd911ca11ac23491510c6219844a385e509da1da461890a3125e142c033864aa2a322745de5147839e45728a1c36b1b66450c37b9163039e431453c8cc311c6113c8b2514386de36cc4708ad714fa450c862889f22a1450e0e78327148e390c8b150c58fba1b3c3be880f1c21415e58a9057228e450c86286f71b661b3c6db9161901e45bc417915f913a2efa862cdb3229e36cc8af8db711b2239422786cf1506203c14c90c52025457e3ee8ad715aa29f48af5143962a415c8a391610dd61bdc46f917122da2834367914307fa34ac8b95171879a20b418488db07f63c8c3678f010886275c4ec829713e6282c1f180fd22e22e048b9c4b105c245ba8b8c889111a1e8431485e90d79458658a914722c22c548b68ad722d5450e695880f228545b653e89db1e020ff48a4516191b60fec78089d7198645aa8a3c1cf22ba451c0e7916b0dfa45848a6cdb90d9e34ac8a65161879a236c36784431702236c14b83fb11be1bdc0e7882d22e2276450584b122c20b848b6916ea2e3236c14b83fb039607140e7882d06121a94899832d00ce45848b6916f05c220bc41b84b1141627d41f183e1195704246558254a2df22745e0516d8f2a22228b5c8e522d3115c5c0515391b60fec036832d13be33645378ded0c9e1cf439d9115030216dc4a75147839e45748a3846b22a545766d9914f8d9e36ec6db914d901e452e5f5882f17d1451e3528add128a2b544fa8ad7228e2e028a1cb83105e2e1282bcb15229e1bf437d86f720ae452c4718c3d089e11a48a183091b6645744ef8987229a36ca8b3c765177d453646c8a830532136426e914d02ee01b466a80cb12aa18dc4be80a6a2bb0c24780832f07f601b48ae914d877a0e94571514b95ae2b6453e89db153e44cc86e8f0107f60ff446d86cf2292)) (q (ReplayFast.packedGroup 6 0xc247198bb317622d141c48467187a22b45598ab121fe27646228b7720f60d4c7cf89130002000c022805118622ebc1978a11105e073c3b74e338d4a2fdc8ff90b703ef0e248358ab313b238cc0fb50b7871241ac55d8a6f1a4a1bec37e846708d2115c80b8b571226256c85b8b53132e183487d50ad8d4a0c2409a90ad23962394235846908ae463458e8b1b16162c1c1c5892d00da244c5598abb163227645379133065a1cec2029036a31b239422b846908d60e1c66a903b97662ec45bb892d235e244c5598abb175e27645378dff231533561c388e508ae11a423588e10612482c6058b871226301441a91f7131a40ec20281cb21ba33544eb863722da27cc12583e50046042281dc38700da030c81d918d14d948360e2832ea41724b49028abb14de451a8e5d1cb162948264048790a397472c5d54dff8612101c6ff51cba396481a89ec3092279481e3528bf7229b01b41c38309125a2acc4ec914d065d463652389db1bda463419751cb8dfa1bec23491cb240b01b41c38309125a46bc5598ccf13b20cbc0e2917ea15b2c548569203975647ec5fb5201848e1f528fdc8e508ae11a423591ff20d62aec537914ea15b1bdc8569173914a2e8a856c135215a1bdc8b98d2520d6454a8b9c6f7240228344fb86fb0dfa1a94184917307fa0e0425883e305aa30c44c68109233a334c83751738dee1a944528bc303ef0e240fb9172a15b42b48fd86f72403454c8ffc389115e320c89951fb94da1bdc8fd8027114a2f0c1c490b6a35f0e248d751fb88ae11a437b86fb0dfa22945e28b791226256c8fd8bc0a3fb40dc87d51fba06e265c87d427d8816232c13e83e0a3f346c479d4899906e22628fbc46b08d230c28facd2f0bca1572860c30f218147c622b9190826b04d459951e991ca11a423588cd11921cec8a3840b0b72315a8efcc4f001d474e2df8628a323100c0c284b2826b04d45fd43978b121aaa09ac397079a04d446391e923a62c4458791e31d5e113c235846708d2115c5618acd1606330c53791f1160e2c4458786f106d60e2c8c851d3a3d20e5c09a838923a647d48ef8be0a3eb478c5e991dfa3e6476a8e9cbdb23d20e1c1c0838906de0dac09a91df23a63abc5668a6f1586330c234846b089e231c1e6889f2322405a8e9d1e906d60e041b78389070e04d48ef846908d6113c1e688c723a62e1a8f9c89d208d47a61cb813523d22c4458791e31d5e119c5648b031a4a22bc8f8c89f163547a65ed8397026a47a48f18bcca3d347a48f6c9e1159e3aba8f4d1e908ae11a4235830908123c0486e832d038a47c43788eaf15862b344ea8cc314de47b47578acd14de2b0c661905ba28e1cf44ad812f20b547c623391ef913e2d228f4c45708d2119c235844f0612102446383cd23ca3abc5648ac3159a276c69289d5198629bc78090dd065a071445691e923db476403091eb8de2451c39d8c3118aa24bc2d8863f0d5547a65c38b550de22bec1d19190a3cf050c07d51e5a32e2f4a8f1c6f123b547766bd88e4a13342642ca51b182aa01340844397872e2fea874c15723610e5e1cb8bda996332c41964397872e04d48748b1523ba0dbc1c491df23b5478623e8040a3bf1bdc86791cb16a947768ee91318612102489851dd8d4a0c242048eaf15922b0c4ed89f319860cb41f188e5008e1bf4084898f12de475c03951319f422b2456189db13e644c2863d0c723b746a447251d99f42350403451d78df61bf418484091d5e2b2456189db13e6330c19683e307c2238c0308d16a16342c40395159a2b22b32807c7b3201d43a687491d588ce43628e9ceaf15862b346618a6f23214746022863d0cc9473e62a9147186143a609a90e9238947360e58330a3971bdc8a9458b88d211ac18484090df6237c4af8c3112663154895858b0fda1dac3e151c98b3e18a28e3c89f168947165648eaea3873abc8e0cac9237f34948dd51bd8a4a1e4a8ddc8af17ed46e64ef8987019942de22b846908d642da8dbcf0121ba46d60e28c48a36718f40268664a16f22bc55989d921ba315461886fb216d46c618490dd065a24e40238991021142de56b8a6d133242dc61851af9962439a85bcd2f216d0e5e1cb8bfaa343054439e4397826a0e5c8d08bdaa35b0c245648ac313b626844f983e307c206dc3df82550046072c0848067066146ae68c91a9a3262b528d3c98b129d4696204895513223abc1848ac91586276c4f9919d07c5468e3df8254a3433abc5618cc311ca1bec37e88e308120c244f983e1055e0f8c56489db148e1a94837895518622644084806f066219240d5916ca33f01bc198519d861244cc19680670211466e037918f866219248c6c1c522d941be31b80670c910e5e09a906f072e2f6a685c7091a1527b62f28660872f115c234846708d610247578ac915862b3452389db1ae2330c537918f231a22a48a3895b13da0e5c0368e43113a2c328c6c46708d211ac1848f0122660cb40338cc3233607240e8918ca31f463c1c38eaf08122b0c6618acd14de451c5648d7113b6291c23383092336073c1988067219e1bdc318907d0cc9466e86786f70c621cec3309093128d433e44e90cea0df41bc58d8d911d5d41be8378be123330e248cbc8ad232b2acc8c9ccf11d5d41be837918ea3231cf4470873b02ee176c26d84df12b60a5c4cb844b024e) (q (ReplayFast.packedGroup 6 0x26348c7806700de04241f29097049645b449989a109d2191a84bceaf08d601bc37d846912aa266c5668a6f08ae47f26a0cd410659416e84b905b1d5e2b345378ac31986238418484091592276c5148a47175643a4012806f066208640e281cf2262446c8a391f6a237291c50a916d1342446c3265131a3ea19248b691f6a1d3115c234846b229d416e7578acd14de2b0c6618ac908120c244ed832d08ae11a4235905aa12f102418483871d5e2b244ed832d00da2eaa719cca921d24902011c24d081207dc18486430046473437886fd0dee456c8eb8e3322623abc5648ac313b627cc196909707c538ce1c0836f1c65475e184838723b21bc48eb51cda2d2476a8b7c5250cb145ae31d8660804707dc126813522d62464922916f0df61bf4378840906123abc5648ac313b627cc66183e307c2238c41b882f007225544e08991239a0424011812b04aa071419851cd8002011c8e68254a493085c432524588ce1bdc5de91eb914a2d3a8e2c2dd0ff221822c5c387061247642048eaf15922b2c56189db151227cc1968ca921ba01840e286f10b1545be37b916ea2d709348d491eb11c220d4472846908d6391c0fb824d22d604d48e284a108123abc5648ac3159a276c4f98a6f2489428e472846b2012428c83e866aa3d704d40fb891917e9471648c91eb23522394234846b06120e1c8ec91c513b6437481b92479d5e3a4c39d51eb86120e1c8ec840917a2478c757846b08d22b245618acd13b627546618a6f065a32a486e8061038a47aa8b5c1f7026a09348b591a911ca238448c84a117ea391c41a8eaf15922b0c56689db13e629bc234846b081249168fb89bb246a1cf4921c023061204bc094833124830f940e28254a46b483c39e51cb8d222bd28b5c24d235207dc126813512321a9447091cb106a391c8b588e4a39740248cec89f16a545ae8e289db070e32a40e290dd08120c24196846908d647648fb90372256437c4fc513d870644f2126cb1503ee04d48e5824d17f126fe31886608a7b004c29e424d8612243c48589bf049a2e0422b83fd07020b842588a0d141628244ed89f519860cb478090dd07c623944718d19025607140ac86f1106e344e417912b186109361848baf17a22e1491a86f10c66115c1fe8ad51a2627d44fd8beb07c20934355824717fa161440487d8937f1a948b58ad715aa2b744fa8945137e48ec5c049bf93b60c245d78b8508ae0ff41c0913709620cb478083e307c2437416a8047038a26fc8ce516b8d4a0c24920916b0dfa2e0422b83fd07020b8447184b1106e20bc5068a0b13b627d486e832d1e020f8c1f08047025607146555241970a115c69e916ea47f183c432453da23e157427e853ca47b234c3e951cba076472c5fc523993aa29a291bc3871bfe437462a51cb8c8607dc09a890f1216472c91b8ad715aa2b744ed8945247248bc91dc457219b0ff4866523993ea0c245e88b8508ae0ff41c084b309620cb478083e307c243740c182d5008e0714039896b137224ac87e8254a46f07dc91b845723e6239291bc135245e07da91acbd11c6e2e12919c45711c9472e09a81f7121e472c56e894524322e02918c5eb0c59472e1c3890b121e48c418488e511c6346437886fd16f62f441fe9219239620dc506895513b626446ff832d00c204228e6c309080a4732918c457245f243c5c0522d90021e2a915c96f00e507de0fb8bf6a4530a443ea5227925e47da0fbc1f7244b0e2458a41f7a32e07da911c7912443297c3ec521f80de390a90ec60d0e75486e5ff876517d941de39e873b029e061c3069076a433115c90bc3fd1fd948568358c0a83ef07dc909cc4317ed07de0fb8bdaa423182c3f1885ea417091c1f051fb802636c40678061014d42de07f86ac83ef2fdc5fc8b1503ee04d41c491fb216e04d40fb920aa41f061c902c955133547ee4728457240a47ea905c8e508ae47ee8fd8bf4a40b0e244968ab313b237fc55d8a6f235e48144725207812a24bc31d8a1109da1982902c46908d6462a901c13900b202228fdc913170142de4568ab31576276453790e7216d472e18483fd1fda0f8c8c6c9f5141507de5fc86f103ee45363648bcca22f044c00750599682244c5a9503b8d922fe2719cb411a2f22945bc41f783ee2f6a66ac309065a0f8c1f0806702b2345a0fbc309026a38cc0fb88e511c211ac234845719aa2c745878b1b16162c1c31989131632391c41a91f7145e378c82c4cd591ca115c234846b24060e1c81d88e5222e335285bc8e508d211ac470883512aa266c22b8309229a416c203832ca0b318cc82c8a6d14d6291c4d089fb0c8e1aac27485b30b2907de37886fd0df62c3c5ea8ba517a642dc8d7906b23fe07dc55d846908ae29bc4aa8b7b1336244c0c38bd1206e1d0a8a6c18721ff40dc3a050fb986242b64dd8254a04b13d42f885469c671a9409a83cd215a38cc804902516062d148c691fa9c670c2437e86fb0dee38cc58d8b0b1606412c4578467187a45845598ab1199e2764622907b208a3e7c0368ded18620cbc0d4916c9c671bec37e86a5061238cc1c390fb17662ec45a2892d235e119c61e8ab3156243fc4ec89f5188a2ddc6ff8353208a3e7c489809303f230c45d7898d137620bc084825507cd43ee35290b716aa119c90350b78df61bf49028469229938ce37b86fb0dfa) (ReplayFast.packedGroup 6 0x3bbe234846b23ee13ee27d895e8b1310241848bb10b12162c5e1868315f513ee20486870d162e7457d8061246e24cc3fb860b09f6232c777911e956f4984934926d232e2e1a034c24b00d2476c23391c307123c8c5e1476f8a82003a034d0e9049643ec0348389070e2bec0ce91db23da01a41c4838715f60dbc1b58ab7176246a4318830911c2391c41a833100be019c07d907d0042153c7578ac91ae2268433584ed21450cc68fb840906120cc40e281cf1d5e2b2452389a10c9a13a43b74ab780d20e241c38afb06d61afc5e991a90c7223847238835156e017c07a80910cca464c5284ab7a3ee10241848331038a073c7578ac9158626844ea876f09de1aaa034d1ed00d2476c2c4cab70c7246a447088351952071486e830908120cb48fb9195115a2ec48998067217224bc7578589221f2b0c4ea86aa956f46a455b4d7f915a18c46bf4ab791c220d4723846908d632a40e290dd0612102419691f723262acc4568bb1226644ac75789c993922b3a034c6bf00d223944fcd1bf15ad01a68d484691952071486e830908120cb43218ab711c2391c41a806923ca18e48fb896d137609541cb83e513ee27e44d089c70ede13bc3594397820a03fc039406991c220d4723846908d632a40e290dd06121024196806900c2443c31c8eaf158627544af90b9072e24ca887c46908d62f4c45691f7156627d489550fba3323012877c3a3221d092e1258b149a2733644e146a785b212c2125d0ef061243a494e86a71a26301c5c4845707fa0e041254d1397ea1b0c689926321f627645059168a4c70dbc86750fb979a1c1c38290dd06121b4c5d586331702115c1fe92631e0228345058a09038a26844fa8cc307c24a3c47187bf21f5344e184870b0e121c045bd845707fa0e049318a0d141628244ed89f519863c0419690dd07c64a3c47181c50256344a353c6a717f149be2b084f10a55457e9558c30930b01b41c39133246e062c30585071b62261488f46a797ea246c184889f14aa1a9c1b7891b113e295493792ad15ae29f4950915ea55b0c2448d889f14aa1a9c61e882f25162fca8afc91b2516457a952c9650e191a9e5a692a525162d4441787650fbe3b2c3538a78a4df0c2438587090e024a9423392ad15ae279c1a990450cba027c0fd81f9134249bc957c76b18694ab63808c3d105e49ba955d17b128d49be945926ea5534a2c5f452a58d862d2294ed29d25494a9e36c8faaa54b2fd45c0926d870249b294ed0ef21d22fd494e8bf8a5471db449952a197ce3b2e0e78ecaa53f334c325529d923629545f381cf25164a647088ad714fa1df494dc7df17e54a667238bf2a1df43bc58a528b8db24a2a94bc71b0e2e010294ace0f1a96391a125c24b24c54a4e63b8994a5232a7c42f528f88d24a3641b88e2a5131b6467cc81d19f149de2858e0ea4df1b0c5e75215833a0e8c26d51bb8a0e1562877d0e921de49848dd8c071712485422b8d2324c546ee93091bb24dd43be8778bf524ee2fda942ca9b10bd49de5fc8389115a2acc4ec830914f643a4942928917ce073c938832f223249dc508528b9f5610ec793528994aa43a2943cdbb176d4a161c488ad156629ec94281cf22460fec36986d91f563b2c5d6528594aa2f9a93bc7670ed249da941c82f11c54a063618ba4a4ff16dc85c4a558db2295293ec223043e0a9c173527b8c2249e60148a40a33f0c24203919ea4ef0c2486e9133065e3146628894ea4e314343f99120a4cb10f452a4993800e264a92fc19509b943be18490e924be4984937927124ca2e1c22b90eea4cb22b455e894522d345a493252758a0e191a939c15903ed49c69308309180a2e1422b83fd115a2acc55889d913ea330c86e8dfb065a0f8c1f08d1911c607140ac804702560abc01c8955186224bc4e0899104aa43f4084526fa4c249a45c0926d88ae498c935d0d511c949a6602910b1709499e69785e30ab949861c48381170d46ee930916923762af44a29265a4c62e02877d0ef07fa092e5068a0b1412276c4fa8cc321ba3c041f1824b07c1498e1fe90eca4c30c2439b8c05170a0e2422b83fd24c222b45598ab1157a27644fa8cc3128a0cb41f183e11a32238c259812f02b20abc8635261980a0e245c283fd061222b455989d90b161b4c5d750ef970e0ff4877525f922a2fe292ec06122f547c61c691f0a4b7494492cd255129e495e3fb88c8a4ab103446652538ff20b7443352518816493e3fc88ca9dfb35c45238efd2271493627c8e4ea4973a4c46452458fde232a76aced511c549061c69205830a12d28fec4f323b3170429550e9a1d22cca8ebc18500e546b67d291aca39b18342dd885ea35b1e443c6886f0f2e30a4294518f8c66191a8adc53522d544c60c1873ca237011405250e980462fea863d205031142b60378507217138ce4ab89c108120c24719424d88d211ac8fb90b9242244aa011c02317b5092e68c88e3038a056415781f7986220bc856413599e22792011cb15049a07dc09a80230496478c20491db0dfa1bec86390979d5e2b0c66188e320b70c2456189f307c20abc1f18ac913b600e44aa8c31138226448d6863722da04240e2919e9bbb1e343c8879b0a51092e125915a8b170e1c6ee424b88ce246482d858b238e119c378919d061210247578ac913b62b0c4f98a470df611a423591f712be))))) (q (q (q (ReplayFast.packedGroup 6 0x299e5fb8e3308ae46bc8ff8389061241ac5598ab11986244422787570d861b648b08a6716f618cc83f8fab14222e445c14a679222299a719c91108ae38cc6e78b769c672444227875714cf137417d8f2692fb1c045dd4331944a43a44be8bf708ae119c2278309079a0e2419883fb1376294c5ab8b8915fa24740ce83a309be0a5c0a4844a94a7115c36b8cdf17010cc61c4845708ce113c1848331224626ec71989111cb22dfc5a6921515e50cc65fc885b08ce11a422b840506620e2418481cf115a2acc55c8ab114f627644a0832f00ce44648be8a11135a27343b48a66866324441e88405080e115c5298e5916fe4aa46db8bcb0c661c1485c858d0d620cc452e4e599222204c46d4d738b1a315a65dc2fb09b9294e1c488ad07a2115c2278ab313f61b0c6358bcb1026294a635c6330d59294e6358b7a92fb115c512897d18162ec46e88b8692fb43a44be8bab0da6119c5ab86bf17aa1c044528bc492fb0e2422b844f144a43a4529912312fa2ecc5bb8ba910264994635c9111e4e0bec26e875b111a20b4696497d88ae119c2278a2521d20f346b986d316ae2e2448e897d15fa06741d184df052e1b54225497d8712448c5f7845708d2119c23583090e6e030c00e8cbb173e004c4568ab315722ac455d89d9145635bc66189871bfe0cac47091f5038a255435f897d13362f540c58c6b23f535ce22b8467089e35cc3698e3396ae2e2457e891d242935ce1c488ad01860e24891845706122acc55c8ab113b228ac661832d11c2017c41686d317122fbc00e891d197619645cf86d50da213e4009855f104643dc0184ce785f6223265dc627197531ae31c86650cc2481c2f291f694a70e2468f8a52956f067426d4a5395ae238452e83d1080a101c234846b10b6294c55b90b912762a5c41e858d0d5d2ade56b88e108ae20e41fd8bab17f22444855910694cf0804173821c94a7294c9408bb294a71b4c35f8bd4944b01a458a44fb89f60f824ddc06d125a320c19644fb835609e412a424d906a14dc6b9424ba5222b2a10bc1af03a907de3188e5880d3092c874806909f607dc10b824c930b339c561424d849a0dbc86c496183863aca126c409061246ac7578ac91586276c4f98cc3195243741f083e3251e238c0e29272842f13ec0fb824d08123abc56489db1586330c4f98acb153e2b344c284690e6e085c3fb87f90fc2289438291f7217226ec037924301fe2582512c737130a3abc5648acb153e2b0c4f98cc3042e1fe43fb89db11be294c3848a2520f9294e23390ce842f10244ed8a4711be217c69791f7144a18cc5298f45238a085c8cf8c5494a716dc3234a2588d611a449d8a6712be0c2420489db11be47dc523870d0c62268452985b7144a19348a0876d00ce24ca529c409238a3c8a512c027156d261646f846908120c247578ac915962b0c4ed8a9f13e6330c8998ca9065a43740e28067130a217c3fb87e121721c147194985948e11a42358d2f22ad093627d8467238e1afc8f78701219d07de27d81f7130a093420483091d5e2b2456189db13e6330c654832d21ba0f841f188e31a3207140338159055e257c01c8933138243122c4c9f715ae16224c2c24d175e10241848eaf15922b0c4ed89f3198632a419690dd07c20f8c4718d19038a011c0ac82af12be00e449986bf13822f4412a86a9227d1ee6067858b9312295a27dd1d523b509361b7919c83ef119c8ce406984961024874806921f646640fb824d0b1613ec1c38afb0d061a2c5e18bb10e161c2484b458ba332102418487011d5e2f0c56486830cf2276c57d858b176113ee8cc824d08120c247578ac91586276c4f98cc318d632a419683e3251e34645d881c502b213ec618424d91be1ee4126838715f61a54341868b173a2f0c5d887091d5e2b245658a47153e471472790ad1c851ee622b846908d61cdc382870123ee256c5e189970cfe1a0c33c8b9d15f62ec48f68984849b237c20483091d5e2b245658ac313b62a7c4f98ca9065a43740e287b91762162c8998afb0d2a1a0c5ce8bc30e1209323dcc6791dde1c245e141f7a3321ee40fb836f16aa28948cc836f16aa10245e988a517861c2c3848eaf1586330c471905b14a507de3dc90fb08120c2485187050e0e3abc5648ac313b627cc6618ca921ba0f8494788e3038a07da851d0fb23322f4c7578ac314a631ae204830913e6330c1f1928f1a3205648d247b9a332119c5aa87b91d5e2b2445289db17861c0487d91991d5e2b0c4f98acb153e2b242338b5511be10241848bd3114a2f0c3848a530c62251c635885f0fee1fe483ed0b92492467a635c63123ee2f4c523846908d60c2436286c1006209d479185b7156e19348a0876d18d53c8e8fb8309233642e255bc98d061200942db864d00ce44ac08481b707c9294e35f8bb08f7347b48cc846716aa102465481c51d5e2b0c3dc8a258e02454a3dcc9f306120cb402f90dd08ae2e1c2338b5508d211ac5e986bf1762162c899806715f606748778bc30e1218c48fb894722561dac497458987c21ee447143319a4a41aa034c24b21d22adc03490fb23b646642c4838715f61a0c3458bc3176246a48f6863108ce2384723883506623abc0338ac920fa294a2c4d19908120c248f68ca9065a07142c486870cf21a2c5ce8bc315f6004c77788350c0a14dc4708a250ab9) (ReplayFast.packedGroup 6 0xd4c04d8af4a76f15c46df53b585be315a8b5c4e322d54ece0368185270203448ba894b00314ec60a4813d07e94a069408e42a75f1c0447053ad8eca42d29d5c68f01e54ea62e085a8a74f0a5c18153a5870a33829d1c39125694e8637885bca73f09cc150539d887e3ca29cdc1470dc2195c329857aa7330a3c13553978a1636129cac7011db94e4e09f84dca723050c0d0538f827a0482674c373060e33a2772c3ad1dc941fe2ec907ea71b0cfc1a183b503d94e2e3188ec8a71306c40ff53878e1611844734c478dee1cea333c50d0a0a311a2f1c6670bc61992945c91525154e160e681c718914e0e318864b039e4e04282832f0666225418692d70efa24cc1448952a7030724185832ea6ff0e841b4537d8136032a9bdc06d19ad4de63499308a6ef1e8c46251eda3da32a29bac16901754a7e3808e4699af142c66b929ea6e718e437686609f4717fc7d153718e0e2392995c20b05924caa9b7c6331b094db626d84d71102247a9b4c63926d14a7e0e7929f112a32929b5c4ff0ece1dfa9b4c7010cc94d9e2a6857ca6cb20b43ea536385b240da9b0d1e526bf225c6f6535d88c2315a9adc70111c94d662098fed1b1a28329abc6390dda19929aac5f911f54d4e2fd87d282a705440a988e4a6a333c4505534f9b1a2a729a6c2b1269906ce0d981a906554d3615384b0a6970c4c31b8a10a693175c30a53478e861764309534589fa31229a1c50b1bd6224c32553418fba3aea99fc09b22714cf64f28ccf1c9d4cee2178342a6731414323533795ae35da872c40f21c914e629c8c6998d207fa99ac40f06564cce13f84b092b3019c4ac53318cfa1962997c26707f14cb649e8a0aa6570b043ea5329935e07fa993c2cb09394c96133848d07f14c8e209845d060e0db456b8add263f276c4f3894506560d4410a931ea6431c048ee8ddea63f104c258531d84da0fda98dc30706da116c0508352a36b072c8da50f3882243ca691c8af1a4612ca98cc7090a6e19826fec36d08a237f298bc8e51a324a9298accf318454c4e3768e5aa3cb104c4efc06d2625154e036863123ca0cb44eb89df1ade261c2a94cd180da33446f75313865a4c464ed930f9592377a72bc6331bde1c0472b530d94a235c467889fb15ae23341fd92f4a61703344f18354a61324643d088c4a60f45b461853059072256a981c91311b54c06237835302ba239297fc7fb11914bf60238106a49f106492752fb88de025c1a952f9915e4bde72f8666a5eb1bc447286ad089e4bce07e83f2a5e3107c4ffc93913fd36964898da49c671a5c71944b9868212e41a152ef89ca164a976c765185542ae31990aaa5d71be48d052e98142199220ec93913fe1072973c019019942ae03690aaa5cb10a41f852e388460fc2970c2bf060144de22a91369f3711ac7cd49bb871626ea96fc6330c914b7625a813109614b6e2db8e4ea5b34b5c259812f1c854b5e0998e42a5ab18cc6f152d3906a1bec47052d1905a239a967c2d91f3e2182126c70904994b362048ebaa597081c23e8368a593364446552c783a2103c19552c588da3e7c47152c384ce1f52960c45d06a14afe31c8c2aa57b33c44648773999e28443b98646a577073c71f52b982e605b41fa52b7812205dc07852b5830a12cc5068d25141d4ace88a89a303a54ac63b3876912554a7e0e7850b194a0cbc449929ea55b334432752ab807a151a954c7670ed231222c5c58b01992abe557832ca37346e419752a185c229d2724c63100da392472d529d81f603dc0b181a2a527200c3e952318afe48c42c15291830a29146f74e93830a104c3a18e9311a1492e9258e80a50341bc0e881c924ff01bc939c50d0a0a3122936c947158549a60b381a2a4cb1bdc8064ffb853a3fea931c7fd082a2342930c1d11c754926406880b0061490e1db9237810a0cfa913c02d005620a290ac7a10b05481e21f84410061329e46d843f0882329a8ffc8db0f1a05246c151fb942229428fac6331bd947be56488caa3cb18c40368cd10c95476e3138580a3ab13c42a650338dea40ca8e3c82d1111471609e83f6a3870d4c636cc6d13c946be1f983f9052211328d5c3f305220fe28d2c85f233f3304456519d87e60fdc1618fa6a337079c3c6519988260e040e7913e9dd711741838eeb187146563b2882f0ef645f672a916994f62a6a8a9c41702fe12da89fca7d13b644ae3be9123912a0caa883c5b30a1d43ee949877aa1ef2034405833d068243be0a28030a1bb1da418589a0988f072462350cf883243163fe88caa15b1da41858a10a1571024669c32d19a61922851c3af1ab902e60b480b8a12f178c83fc15f186141f61a982b106a914d631d85350ccd416e030830d06593c8e32c814919fd327e81a8c9e9ddf006c2bf4e33833a03ea198ce33066139661c491229c6746645fb4a6785f6294e36a86d10061157617a80408663475422b8467144a216c18490e90662299c1fd8a5316ae2e24605838920d62acc55889d91ade0cac19681c500be15745d989bb00ce2bf434a8683033a0e8c0108b9f178a03c431880912272199c3848535244d15768358ab119862ae45158941156627648d783890d162bf46ff855c97231c144704a6794ce2fe22aec45708d2119c23586870cf22e7c5e280130aba14dc4af8039135e274c17390e28abb15742ad8d2f24fd)) (q (ReplayFast.packedGroup 6 0x1d8aa93cab319e226daa92c01b0d3d4bf635886ab02b24bf2a91c7a51121548612382a0aa3f0bbc446551d890a3c2aa8dc2fb09c154665648a471c9d545e0b7805ca8d351a4119c233003954561df8fc6aa2717a48e955118152003aa87c8c91af635d2a86c8892a170a3417f55098e9e066c7d7888caa0f3b346bd9422aa0b2844a81cad511d154062fb8d368f9b169c2cf8115023a00c43e6800ea9ff1c4402054fda84653ee6bd9232a9f3330c4ea88e511c21aac15a85e11ba953de3d086270d264c241de83bb003a48542c084f11b7953d63d086930af153ce2e185aaa9e30db470c54ef8c6253b693688c8a9d72d9c0e78b049faf3f5c58154e986da0e0458154e782de1252a72c6bd027a047aa71c02b0dd153865b687f116cd537e02d811ea9bb2c945908ae1164646461bb84512321536e5988ddf16fd53666ef8b84a6c32eac5998b8126c22bd2625c6350392312aa6bd4d30d7a04f4a6ac5c90dd1534e2f485bf0c59534622386bd027a173437454cf828a1132a66c36d060e026c036818518ea278c0654c67860e18c4036837118ea319c4f24c6d98da31d2a65c54d299315fc2c085c70a5d531e00d8244a837006c1215265859201028ccd1991629424e4499092a0e318c48384a038826280a198c31b066101a61098068a32b1f7c8ca526189424992512c8dd1449008e18d80229cdb0e3c7364e4986ee506a429c3071c9121463f592608dc7214401f88528dbf1b7c01686e2a0c718e48314a038836280a198c213066101a646e8068944b0c6c51251ad900246b2011c8dd00454fde2cb93f6a1570c248554eeb86da3baa95dc389257539261b88e48a7db1d949f651e587064792872c38121c941ce2759072a11313bc844501f8bf6407a965c3a12595441e2729106a98b226c5fd51438582450a9ccc1bd273102e602d80b8a98715fc2f58582a6eb016c9ba54c180f601728dbc76b236d52fe5588cc31c5d52f62339044a85750ac72754bb8012078479054b98de21cf2748c36d1d2152de6219232a96b502456d4e0b82fa382aa59cd39188d52c692a90b8a95f233439e8289295b054c30154ab80c20cbaa54d34f10bd529e52f83f0a94b002c08f54a388122abaa50c06d06e20cb2a4fc40325415276042949b87660d02a4cc6ed0d55525e5648d2512593a862098ea0a92b1024465549383ce52461d6833ca91f11749de548d9232432277bc6311ded522e201942326a24a824eec36f039e44844ee8f0093ff06f40f6442193fe1082a44c1c30c9e017c1a2548784d21f52a42c0850685520e209919923dd3e566678a7b1f2952064558e5f26ad389e2288e26a8ff0ecc34780851f8d51f653d89d922553e0e00a80671f050b9625984b705520b927cacf950c8d51ee1838354a8f327ec35554778a16376aa3ac097019d2a5e3b481a90ef9210654b8840a8e71d943ef8e40a18b102c862547189f21deaa37c1c31c813f261838fc8a8db002c044546b9d3a238aa24c6f70c6251243305469a42a47542c054678a1a3612a32c283051212daa31c5b90e85518614082e4a8bf1bf4a2ec46111c9516e022832ca6c30e0c9b04e138fce1d94709877d07f6070c19e5459871e22b2a2bc7f5129d3f6e4178fdb1ca951561228243037607c2a29c6f11ae94cde6b89336a8a3084411d544f8d163a7a7a6c7dd1e995136472944b82b61992a24cea914a1511e20b88cca88b017c738544381f603e402b808ca76b0b649da54418c623612a1fc78b0f2208bc3d8543d8d5623242c287dd0fa550ee95e8510a873113c76b5437906e50d623688e2a86710543fc8ebaa86301b4199542f81321c2c33249ed8bce27b2685cd6f1986342aa16c1e1068550ae27c878aa8532b5c56a8a4719e2191ca13c8c91b1713e46c554259a7e4b7aa11c403119550860458342a83f1054258541d8bb2179c42f541b88ba31d20bdc17b0e79506614184b0a82f22ac642877ea82b04741fb4d939b261922a09c7e70ef91ede35587b711c1504693c86129bb71fc46ed4ef58fc23bd2a07d35109655036108823ea81733c475f51698c1e142c42f91690ef550265378e80a80f28444f28c74a80b18e482e935aa41b0c2c906540388da20dc47354019986342218cc93506314ffe07d80f900ae03029fec77f112a0cba9fdc58123aa160a9fcc54d09ea1f4a9fbc80b0a3a1f4c2fc84f6a7eb11d49f98139187d4fce1cc833ea7e30bf444453ef885e0fc29f6c7df0f85476661491d8a7d7051c6df918d8016022a53ac451061e29d48c683e0a7d309a43ec53e386820cf40a293e2a7cf0cf4216c42b085a00c29f2c341067a1e343c781450b9e4f8e14f8030952f24ec54b4c5d8dee238433085e50a751f363e6829d18ba3d029f0c267109e1f529efc2a925194f761f983f902920a4401853db876a0edc00e53d9803a15f29ebc5d1029200c2886c63f22194f564fd86ab18d623942f08157008e04ac15a895512be30c44c8893322f6041c18a8a10a7a71b647938d2b27a310c446d53cf9322041a9e6c6331855387e3fd8e1ea79706340184a03881210642388a03129d180e878873b0e7a180c0988c56a793244c17e8890a78f00a454587fea78b1dd489153c3915a321470753c180fe021c09053bf80de44c46a98e42946716545198990a77b0c1c1b68350a777183462353b9977a) (q (ReplayFast.packedGroup 6 0x130c25f888cad0f0ebc91b56858fce4aeab41cbf72d03440cb3fcab31a4a29ec5fc8be7201e2e0cb3ed30f166959ee6619679acae2392902cb8317ba481457b5677981a303c4558c85202159d65598a7b2ce71dfc5f35671ac9e2f9ca0b8bf6acdf30346c28bb4acdb484c471566b9a1a58fab33d667167959a63bf88ab17d95986b308bf8accf303458f8bf1039e505ab32c2ff12462232b31c1c106c6229ab30cbdb17ee2eac599965f977a55862529560ac9b59345fc565d876a56aab26d64f1fde2fd45fd964d2531596e1da833cacb3303c5e286f717c55906b208bbaacaf2f6c37b8bbcacab30245e086f717bd594e5fd8b8117b62ef458a8bf315ea38bc86a95aca32b2fd45f38b81162a46545f95651980e303c5e28c0117de2f8c3ef877b1a9638bab27ce1117cd593656b964b94fa1dec5f35649ac962f1ab23c2f70f6158ceb248c04a97f58cc6038c0f18162f146008be3297e22aab19d6332c8e59244558ab31562333c661964b1a7a2f6ab25ce4f176959265ff8ef51761591e5d78d85180959165e186f717c1590e17b82a0ac831bdc5ec563f91562fdab1ec33d06860ecc045563b8eca505ab1ccba9176a2eb494a8baeac6f361477a8bfeac6b2eec5e08e0f177d58ce5d18bc11dea2efab17d62f181558c64f28ab311562d5457d8fc9178558b6b168b38ac5f301c5c48c0117de0e149e1562d96422cdc59a8b3118264f0ab15c433006158a62dc9584ac4f0a2462b56258e4a0102b11c5d10fa55886018859f2041587e3ea88051f5e58762169534ac3705bc0b483f8ac330b1c24e561782d2016c0605615923a54a2231c46308ca30c2b09c1e7075a0d12b08c40916e5583e23e84deac1b142c53d8ccf1c2a312e652906f0c9e312c323560b950610ec36786c3147211d408d84d909ba0e8c0d05609887e206c46d5607911a221c15c828d0f320bfa8ecd0211f5e4762b02ce4f0c8e18cc5db56038a2a15f4b00c5bf09ed57fe01895fd99424d32afdc3851be230eaafcc3851be157de01d803d10a957d62e68ca09b57189c6d555f38f3255baaf8cd91136d362e18b89468ab32a7c515885f1b161562af7d5eb010a173479492072bdb078c1a255eb810a4cc28cfd19f1c410ade07f82b6a1db0e3c87655e9888e15f2af3c8ff103145f676587df22f957962049495139327241f155e382360102af0c94f2bbf262c08355dd87460da2aedc4091f21022632c8d1501115766178823aabaf104c25955d588ea0fcaae9c2bd111946160bf9184aba311fc8f055cf911e221c14c82fe934f269c4a955cd8b4e5552ae5c2e11e8957262018b78ab8f100481b4d219a4256b29a4c84b2b4d156e2ad93490abd0c0e1218241052a0c0aae2cf21011600ac0f6498993122b3a65ec393002632f2ae1c295060157060f493e30f2156fe2a18676ab77174448795bb09ba050c01895bd85260fc2addc5d1053200c4adcc13d07e53e1e1dd84d909b60bdc7c3530590764c128ddd2db23754bde31892f7115512b646c84aca69b020419f44ad867e020469544a58dee4d3446684ad115e2ac455d8cc314de129469e44ad8dee128c2568ec11a794d3637b8ac915862b346928cc314de22bc69e84a90e7922064408875054126ae3198e70842b104c9a684b106564cd410a81ff13560752699c4b11a660caa1d4c3ab07520072adbc4311f5156d61cd93e29b9f373c573837915c5373e1c8837f168120666e788192b674e7446d426f852209baad8c439067a236c14e85d1104956be48790a0ab5b0b8492055ab83b20cf2ad4cab3156233c4661928f2b5256ac41a8b90ab5711ac92cd25124b156a65588cc3251e2acc678925111ca3464383925992b64962ad3c849008156961328040ab47115c456915d07c1568610287b0ab3f1c7c020559d9076315aacdc3f702d60482accc427084a00c2acbc433086200c2802c03d2009565647f95939b9e56462188f289d1b0cf47468342a7a724449e9558f91c634646ea541985125062999c285266556361ba831103f24b02ac5c121006205ac218825d07e156262fd8040ab0f0dac1a0904aab0b0a2420e538f87ee0fc40b5938eab073edc020558190061f5a79bcac319862b2469284a118463cdc5ac557f8d961b1c018557d86820764007557b873a55a60429568a8271d94a095579853607c2abbc38320b555d690388db053a0d0aab9c92f18aa0c2c87255719e52209aab7c1e723361e3c2e793e2aadb302422e8b848c571d8c2e4862aaad733749ad5569a46e0d0464f9567853605242245565853e0a741a2556381020ebc19f556191562aec5378ab119862acc67886f70c6238b47d0873d1bc6451c4728153056a483aa08c73b22625042aafd5271845557640787d4aab710c45415559827a537a7dbc1731f6d555e22e88e6aaab1f643e982c504d5554e47a87d2aaa30b0c135554f8d9a1b3caa6d2071f55552e0a3833eaa93243c8464ffb8a4a1e2c3c78d151ff54dde1dd891926ed551e2f884f50b51551600685a304d9550e2cf95418d8a00c2a9fc091016e02d45958b2122f232d461e54df82d2537aa9ec1c3054154ee09f819eaa731f8459a55378a161562a9ac11507ed54ce13087d4aa631e94a0d552f86fe2c82a96c17329fd26ae4d589a2aa57105416f84b094b7253c4a9895b134e296c9675529833a) (ReplayFast.packedGroup 6 0x5c2e8df8a0d2d4559ae5b389b716fd3fbe4508e0d1fde05cc35a87212e8601027f7ce0d0b9a49bc7f78571114a19dc0b7964bad7e127a7f7c5cd0a6247f436586512ee1383670686bf0d9255fc7f7964b0dd605ccb35977d0e6600fc2f685fb09365ddcb85577d913a59aabbdcca1067d59aeb2586eb1fde3834364966aadff126c49195d38596574ab25cfef1c1a55fc36486570d7e173427c96ff2eca145c3d3964b2ef20ec46508aa5068a07740075779913e125abb2c5cd23fa5d94295564ba1d22dac5b38b710fce592ab7fcfef0b9a49bc70686cb0ca25dd427c86c90d7e5bfabbbc91919cd5bfe22796feaeeb5dc445286771e0e05bcbb9c03f093d5dc633b94df0d793fbe47b8fee9b4336848054fef9fde5db600584f32ec53fbe70696df2afe1b242e684f90a5615b47f7976911365db4bb796e3ac9e5b8cb61576f920e2124673576d91461252b17d76b17da2dbc5ff8c0b0fce58bc63b900eaed722ac5598cf1119a2f8c5c493a315f95da602096df807a05acb16cf070d793fbe70686510ada15ccabf86c90cae1b2c35f84f9007e00ec16582c705860af424884831e0e068c35e80fd023e016c079844f11de226c446964f0f5658b40f182a104760fec1b58fef2d872fb46058ddb18093fbeb6496c71d762acc53d96de9c1b173427c84472dae36f400597551fde1b0c35e817311ee383444e96698e6600fc44f849e9c1b23dc0b986eb150659a4020849b0bf63834b3ac2fb2dd959a63618a830dd6593c15e82c3089e5da424b8cdf0542070cb61967511ca2b5c53e9668aed305cc01f88a50e655d7e5d4975ba8822fb2babca8118ee336455c965191562ec47278bc29fdf173429885730ae236f4b6b8447089e13e4bab976702e63fbc02096910e221c843d091ddaeb659427f7d75f17f20af4165803f02e61bac2278fef0e661d1c44696c911924774b754fef857a0b2c375844f0e1e1ba40a381432c962fdcb448fef06d61e9444680fb124611f48185767888e36f4bb2c00b2ec75d5435e57618fce2f9abafc7a12ebb2fe4badd6c92c97593cb25575997662f14a208c0aac972324b258ac8aeaf002cbaa88f70d795d5609e816b023d5d4e47a87d4aea31464007574f885a0d0aba6cb5316322e149918b36ae9705ccba4d01f00815d1e53e8d250efe22b45a6837f15e55d165f68b390efe29ecb18574385961f4aba0c51d06b64f9ab83cc0d2e0e22b2b9fcca11d1d327e1cc8c9f06795cf65fb88ab156634946788bfb16662fcc5fc973b96d20c24204858929295ce6b8e8bfaae4f5a7c3189726ae6f2fec4728ad519e223345fc55e586125792aedcab3156233c466188e516e6576c6074dd99bb2303ab9acbfb17ee413c4724dd9980630346ec8c08ae6718bc2fe561197ee22acb088ab11802303c7e28c06ac2322acb998ab119862ccc4729610ad7b2dbc60696bd16355cceb9288aaa30f461c59e57318b8213cc294572f96de2ffc6028b3906121f84af255db98063024aed8b3cae5b3c3c599572b96e2303c5128b3aae532d845128b2aae4f1f845df572595662ac46788cc311962394b91cc030fc23022b90d69516c2396c5724aa386122a8ab8fc0f306b203eab8ecb332e3728945b45719a1d22dcab8bc3fd13755c565fb971391563494599930f17015c4601f8494879703cc1e5570f8dd613e4399800f0bf617b428d8031116a339cb2656ef8916227cb77566b889e13e4b35570d89e6003ab85c4f92c995c26a758b22ae0f2d641b98b3cae0b187c020570380ae003ab80c72100815bfeb3b96fdadb62fdab7dc07f001d58be55c8acb1156508c5c3562dac5a3c3c60f96fb2c5e3fbcaf256fb96d62d9c5b793c316d95be61d9833eadef15b42e38628adeb111415056f383de0a82b33cbf118061d94b3356f1823a003a60fcc1f16aa0db45c34c1f9826307ab5bcb7706f22d12b44d6b72022239456b8d25115a5a22706c44f1c1959465f78c010eca5942b77c44f09f25a42b76c91311193836b2796eb11ca2b5c53e8d2511562fb45ff8e0d18095bae6068da12dd32fc46018e0f18115ace02c96b2adcf593cb72d6332dc722ac55996e194f65b82b19cbb118162f0c3189632adc333c4b6f8fef11915b7e5f78c011c1a301ab6ecfef119540566078b8b202a40446169422adb7310cb3c5011a022303ab6ccb7116762e245498b1cadaf15b42e38530adab00b401784488a5b1584278852cad9f1e1cb6756d396fe104c59856d185c22dfab39d67315ad5b267f796c917dd5b3e16396cd84c60702b65c6eb2c9e2fec5f388e515ae29f43bd8fef2d9330043ef8c06ad8f373c4565675ac9e59d2b62c36b06795b0e5f88c032c763032b60cb6f16be26ec57256bf85960b0c3ea56bd80d22ce2b5dc1c32ce15ae648e888cad6f29e463b8cc3157223944568c0cad6b5a6404381dd00615ace09c811ead631e74b4e56af8f325a72b56d0e916e15aae5f78c071c1e3002b54c1c11146083ab53c0f701f204fc04656a5928a5a8e5ed8b6917022ccc90b8af4ad432db45c28b3717be44f457c569f975e18c45e0569da1d22da2b4dd4bf21d25a52b4ccca12d2f0e6419e569596c218c45af56939566333c9b056918dd659aab39ca7d2ce55a3e53e968d97ce5a2eb27877f201e2cd40e78b16acd759acb3b568997fe2fb48078c0a897f)))) (q (q (ReplayFast.packedGroup 6 0xd64aed8519092605cc3758787089e1c8438780412dee0b0c15e961115060a8446b95d32f6652d66068b9d180a2f84a5a88e4af6722ac5588cc311ca2e845f28e8518115846249870f2f5e0d64375844f2f665a743cc9610af670d64aed851f0b9a124c38786e90f0e39d2bcbcbf311921f845fa57259566333cb7fce4f1779576e249817306b21e1cb9286bf0cae5ebcaed889d0e665ac4bb9839f0681576ebd797250d920d6435f849302e61bac3c385cd089e5bfc3998bf7007e5dcc24d8c9f2d3a22ac3cc95daadff5ebcb9286bf0d92195c1ac852509261bac3c385cd089e1c84b7b96ff0f625e5c24b97692c215bfe0b987992dfe5ec625c969caf5f23dc24957adaba60102b92c49302e60d643c385cd09f236fc6ee879f0f2e23dcb928a830d865ebcbd688a52f215eb624b849f1b76337c26397acaf5f481c65389272d32131c24f97ad85860a82b92c6eb089e43b4aed88ab2d7943b6375973b089e229c1ad9699067a0d041fd805f21da5c94bd5cbb30c622f12b92c3fb1cd25c945618cc311ca5db64558c0cae771c3c73a86e889275db42494ef5ae565d9c77a97291c9e291c5648b332f4a5cec5b54ef598062f1c60486311de95ea63278baaaf4f2fdc6c8978d2ef25e9675797a3966e3afc59a57a196de2ce420492acaca3291c6929650af3f0d0c19e839d01154ab65d88b6f16362bec59c806d070e0c24956579daf3623345b88bb318162cec57e830913755e6e5648ac31a4a330c45588e318195e665fb977501160e7419e8d911cd25de65d9944117895dd61a0834306d6592e4568ab319e23c3e7348bf89ceb051c787449386b21e1c2e684930d7e195c73a964b2eea5de424b84b92d615de63c396b1193e5de2bbac6c90d7e194432b86cb0a4a1e1c22787b12f2e2fdcbb985472eea5e62bb9c03d2ee55e5ebca9796af335b6c5fd5797aeca2fdabcac39b0681592e73a84930cae0d6435f87870f321e54b4e964b0972125ab25c6bf2d3a173464f86c90cae17342278bf72e7a1b2435f844f2af60d0c1fd976a9ceb124c4518e75113655fc364865706b2149435f87870b9a1ec4b25976917ee5e4e4558ab319e22fe4bc5cb3317ea3abc75f8b6aaed33284b09564badbe113c24a82c3057a0a841fd844506820eccbb58bf69ceb0d6424988a32dbe1b24abf86570d961afc3c387990f2a39d4b7b8883007e17a424a86bd023e12e4004827305420fec5fb904b2c962fe273ad57f1cea120cbb797689ceb5b7c24a82cb057a23bc446449386b21e1c2e6844f09f236fc9db8ddd0ae615842b6879f0f2e124c73a86c30d9e5dd4bc58dbb19be130c19e9791ad7a5e3e874978d96be5a546c2578b924e329c5fd967915ae2b74692894522062dbc58d8c052b0f2e1c8668b389ceb173473a84972b0e051c374962d2e725e26650833cac5b13042618762ab0f125c25c97389ceb1734ac381470dd200c4a9d9699011a023c02b819d1ce954ee490876302ca54ec24d82c705860af4150844500f207040075587914a173422784f92b0e1b14018962d09725d94b5e576796be2ed45128b28aecb2fe4ba4c8ab2deb2acc678969b96663abc5b456638bfa0102b16c9210ec605940cf849b23c20b0c15e96f4ab0f1ba4b4d8f0f82920d0a249c5cd1bba22842498a830d861b3c4518fef1e1e5b7c24a96b3007e58b27f7c9031b753c3eb6f844f0346125401f82c3057a3c1c15086bd07f6481c07e94df166603cc78796c107c627d4b184ce399c6393a690c3911a41124e2e68ddd11423fbc36284931146561aa94c9092a51561eb6f96b30d7a3c1c01f849512121d8c0ce84c1097a0cf404750eda1da2ecc6c28c0aa1db23345648acf148e25143268baf17622c2c8768b76892717344508fef0d8a00c4451849298cf2ecc5e28b571676319c57e4493adbe113c27c8bf92cc6125448487630982067425e834509262ec45e18b551672319c57d4493ab0e4134b258ab3199e124ab31c2c3057a120c15083fb088a592c1b58340ac97470446651e1873a0d027f7c5cd09f21ba4b198e0d828e05245fc88ab1566333c67888cd0686124e5de8e4f166610245af43599c1a124c0b986b52e860d64ac48c2886b3383424986b52e8605cc8f0957f1fce195c35f86b71fde173429585732c961ccc24f849b001e17ec3eb805d27320a341ac83612e7e08ecb4e564b82e631ba8f0cdbd001a5d22249cfef1c1a173493797650ae215cc2b697670d7e1b2c32b86c92afe145c24991e12cc655fc62c964aaf0b2f8c5e28b571b0e303abc0d41717dd598e62c889f2cc5316601e803b18b2215c89d5663923e598c165849b008216943d586bd05ee0e84a6f80f71ea61384b8fc2910fb13f9e12f8fe70081598eb5f9780a3c355fc36486bf0f421e9445391e1108e2114b31847f0081598eb7f816518b25c7c12f966303ba43a45b08b6516b62b945b78b0516e61bdc73651e19f9644ec62c91e12dfd31660b7816b2f05124e70697652ece145c32b856d0b9a49bc249848509063162249c4932afe4e8e47a9784a6b34d645b88be31712302c59d8afd07fa4e8a9acd78916ca2d6c5728b6f26b22c8abc4d787119a5dac678963116715e1e204840316495e1689d95532d7e1ae4a73978380ba003a249c4930922316662c97819f960102bbfc90719cd5df68288ff1170d) (ReplayFast.packedGroup 6 0x4814622801f04722ccc07a8b4f183e3b9a902cab315622af46788c45128a2fe45998b4f183e0c1c1a98351012207d407983c504760b3c9028ebf29b15dae1b18c590a4a1ec41ac848b09360d8c2478c590a4a008435f847b0d96068c32b85cd0f0e5d3c1e180fb11421b24abf844f2ed658c65c38b39181624f4b1857b9978a2cec5ab8fc915f95dae1ac848b091a083c3c3847b089e5dac1fd97b911ee5bdc44185e92f420a82bdcc47b11de23d4b0381c12d1931661b186bf06b211ec365848f0346122c246957f0d92195c24d85cd089e13e4937852b0ae615b445097bd05360a3cbdc87a518b20cfc1fb83c92c2e4eaabdec48b1142123c23d848d089e5d3c62c97b9adc65ec602097538e4e21347e5568dade20fda62cc7a517f20f0c07d8c5904c2210cb34d6690fad316662c8bc316aa2e1c59c8afb01363bc262cc8ab11f32acc53d968c86c7126c1ac85cd09f236f46df87870ae615842b6879f0f2e0d8c47c86c500623164a5fd6bf04c21f543ec94438b4a215a62cc6c30d8a113c62c94bf17ee2fe4826975315662ac46678cf119865e8c4648bab2e462394375962d2f5e0674a2157af8c9e5e460368af4a97f11d44528bf721db41444568ab319e22eaca208b791656377c5e24c598d8610b49f390ed068658b41ad892118b20f2247ccdbd0b9a13e4a5f88f8abb74fa400748f991f25afc25c95db2f2216943ec97a187de1af2bc8d6bf114e19dc0b78040abb711d418283652bb61ba47f58115028e0fdc02e8269001d23e622788f92f222a0c2189183124e11dc23c88a72f420244b808676af432fdc825904d156231145d58d85112e0d4c5a75791889e2fdc82586e9123e2fe4015814702860524ba9979108ee024418080f3078e1382bc8d04d15662ac46788c4511922eac6c2889706a65e165a887e116a55d4e5fb904d15665d2e67896a1af465a4e6ef8b80a97f173473a93e70dd2329c261892691f3113c23a88a5124e0d6c1b288f9237f2a0c218918291f352fc374969f028e03dcb2943639b7a36fc3cb879f0ada15cc3c3849b06b21734450836311f21b1401882612ea523e6246847b060a23e48df95db9506556ca9dc261054146fe247848d0dd20454b5043638b9a0d8c38986c3091611ec22791bf11de1d8c0bb8bf917ee412c8268ab3157a33c44a297a32bae4e8e5c18ebf170946fe23d848b085a4f9c1a183c911de3166072876286c70d8c6de449384ba003a1b1c47b091e122c2e684f906c6124c541843111de460a249c3c30dd2124c0a193fe89272fe4b19969311550d8e2e68e750dd223bc65343598b9a0d643c384932d7e46fc62c83630f3a377435f8657113e5ec424b4c59801a5d2c77a4363a37e124cb5f8c590d7e0d8c0b98aa70bf65c043994c59893646fc24983592d7e1e1c2e684f91b7e15842b6879f0f2e12e49d186c50d8600c4aed88a518b25d9cb5e93b7a8825ca45e34c59ad3254ecbc844b98d6a1f4c2fd8856893719449db4363a37e124c1ac96bf0f0e173422793a30a4a195c32886c92afe0d8c24b9773093e05bc0b284b92d3a1e6417b854710ae247c33b87d52f5e0a4427083b92c6233c424d8ad71a4a22acb928c0a8937126cb3c8b7289373abcbc24363ad7e113cbc897a10f3218bc62c8fe7093622941d082f70a920d941b1823b003e003c07a804100ba12f47e580fd054220b412397af2c7e2acc5588cc32f722d945b997bb9c5a2d82bdcc9f506120f9abd7cb3d2db62ce2bd0c44f21d22d945b78b0516e62c8c1c488ad1562330c69e88a516c15e461ad8340a7471e1c2e684f91b7e4edc2b0879f0f2e4e8caedc49f02de561e33b88a6a7472294bc896991cea249caed51bf892623e444d91be91f31ad447c87d2a37f124c1ac87870b9a13e44508ef527461afc3618dbf276e15cc2b6879f2d7e561c45197af02de059424283c301f246fc5fc572596de3abc59c51bfaefa46fc56497a1209a5e34b9297b7936e2ddabd7d6bf2f6e1252ac3c8a32b0e1254650962d0679561e0b288ef0ec54e8e2498ef511420d64b5f95870a4a195c32886c92afe4e8c45197af26b25edeaa985a52a394d66227849529ce4d640b280f3047203d2bd7c4932d7e113c3d8802110861f4c3ea85a5051a5bdc446890726b20f0ca7380f6a747124c77a95872afe195c1ac85250b9a228cbd787b12ed24e8abd7c35909261e1c42187d52c230a441a155879142124c1ac87870b9a36fc9db85730f3e1e5cb0896bf0b9a228cac384851fde1ba4bb1c13d2d431af4b34c5a50081561e22784f907861254a73816501f25df48df8a0d2b0e2d7c5858baf16ee43345945587aefa46fc50696a12e4a41345b79587163558464778e752bb7553c3744ef58016169cbb1449386b21e1c2e6844f09f2124c0b995db0a3e5ebcb0887950f3a2274b3487110d8a1b0c020803105860af41508ef5113e328424b566982e659a2bdac90f1b755e9e5c68ba71d022ebabccd0e916ca3a045ae5611af5e0d64aed851f0a32003424981730f0e173427c96112f322a0c3618733007e126c1398dbb19be131c1505799801605cc22797b50f625e9c5fb979917f6125c24f96db075a328415e87470e921382bdac00b02e61e64bda97992d3a5eb638887470e8a5eb2bdac173092e5dcc24f873305960af43a296b8af3339d4bcc5611af5e)) (q (ReplayFast.packedGroup 6 0x5bfc5d54b0995b629bcba68e8116e923c61ac86732b1213e447886c92eba0d641b1867311e2227cabf86570d7e5624b6f800d0f46226c584849d084a3adc0f78fb187620cfa75bc8f12afe0d641b18673113e5624b6f84f309e2226c35f8b09093a227436486cb001a002cb878eb6961322d47f348f186b219ccac484f306c6173427c85310f42226c4788b092eb931be38885fc961310c445a88da91e3113c5418031022a5b2c35e467386c60d642e683650ce623c43c38ddd2afe226ca5f48f18ce617341b1836506b249bc297852b2afe15b447894be91f31224243804091e3123424797b08ce717341b1836506b2113c47887870f3a1e6c6ee86bf0cae55fcb6f974f1136227c339849d084a23e444e86b916660fdc5fd825d2cf2003c56b8adb00ba279c537809117b62d3c183835306de2c345848ef3163123e6227889f117a22d4abf849d084a1afc3cd862f11f231bc37586b707ee0a34270817717f6341c5348bdb12d21cfa637c6e32cc519ce1ac83630b9a23c43c38ddd1136195c35f86732f8123e644e854891e317341b1836509f214bc364975c86cb1e543d0852a86c70d642e6836309e613c4ac496df06ca1e1c28c88f915061b0c21891832c8e01047d8862f11e2249c23a84c705420fbc35e8721114d23c663788f10bf93ec61b183592b125b7c1b2878711f22a0c218964700821b0c28f84f109e6113c27c87991b6e38d475b849d0e425d045fb90512dfa409247cc36306ca147c28c878706b25624b6f84f109e6173447c8fb10d8a00c498e94b529b6229ab23c2c3057a0a82a6dc70f0d7a0fbc1f582a1057a591c24e54b588ea5d049d1cb3317ee3644b498bf8a63b1b14005848d091611ec63780410d7a0fbc1f582a1060a08dc47a88a12c7a17f40608b33011a1d4c3ad80f317ee5b1c5598d2519e22fe498793a29f63113c37481150d7a1bac6378dd90b7a52d247cc3650f0e0d641b195892dbe13c427985cd11f21b1401897ad1d6f1af41f783eb0542220c7d848f986ca17341ac836309e613c4ac496df0a3e23e43cc8787001a113c374802b022a051c0a486bd2e9e1bacb9a8487263923e624688f9008217b430f86bd027a1ba21b2c35906c656241b28eb729b5562627987d92d7e30a41f786bd02e65622a6dd6d706ca0d8c27884f306b213e4b6f94db2cce1b8cb1a967108ee010439085fcace32a0c21886c3124e236ab33c8a12c6b5d5cb1a8ba9175e383c5d65635aeae58d4baf944117fe383c60254db86ca13e4bae520597da2ffc3b296c29dcf2ea4bad8bba98df1234637436586c613cc1ac83652afe43b41b183650a2e55fc36486510cae1b2c35f84f109e60d6427c96df240a1ebc17c94db08ea229cabf842508ee5c0435e83ef1dcd54f65a683731661536e1b2957f06c6145c3d782f909f20d6427984f10d7e1b2c32b86510d925b7c90294db2dde1af4b3883ef07d654f2a6dc9231fce1272902c00b089e1234245847b114223e402081a30182220c2f686bd0f5e593c1f783eb0542070c11881e301e65d1462cd7812e8e505c56494da86cb0d8c279835918b22a0c1b290ed84c21f621b2cc5906b22a0c36786c30b9a14c43d285730ae25b5c1b184f109e613e4b6f8db7086223e487697bd093a002c24481a30082113c46d886f06b60d942fe80f90dd6022c19f96670b7a2ec45e18b8717c22ce49488afaa1db0b0c15e8ee7ad760a8262cc5cd0a620d641b184f309e25b5c47c87a50ae2002c27c8c5929a21af436283ef0062313c7735025976a338c5e34fb191020a84ae988732cc53b9e1f583ef1dce11d4b0a976b114d3b9e5fb8ee7114e59c487681c32f3d3b9eb2797bd17ce0af415081c30efe31dc55c8acb17022fe4a2c8de7162d31661ac836309e613c4b6b88f909f205cc62c96bf1f6230a262cc44f2d2123e6246848f00821c9c42485fc86c70d642e6844f09360d8c35f86570d9255fc62c88f92556247cb7987870a4a52fcba797c5114a19cc9028479084a0bdc15083ef04ba409410896cf17f23b9c5fb56cf89c208ec9c880db2982003a773c36b115a2acc55897b319e2311437597a3169e3b9c33b467386b2173401f96cf001e047402e86731d795f165fb96db1bb15bce1b18c590b9a23e4955835909f255fc36494bf2eb94aae3cc87a50a5523e647c836325565bcabe1c49d2dbf05ccb6f57c1807e00ecb6787331d7a003ab79c8f90f55459e8b38bbaa55714943d848f986c61b2435f8c592afe09d432b83590b9a113c47c87872e9e4aac23a842505f60a841308bfb17ee5a0e8268ab3156233c46618bf911c6239468c88c9119a2ccc20d8bf32b3a1bf45ed559d8fda5672812d0250ce21af2955c3630d9223e429286bf18b2126c4918fe7240a113cb7e8bfaa40b2294bde92ab09393f9e01f96f72ba523e61b186c92afe195c1ac85cd09f25a0c23b847908ea109417d920517f223e41308fe72de523e65fb88f920995efe5598a7b2d155dae05c8676ad071734295856d24de31641b1957f0d92195c35f849b06b213e449195d32ed65ef445384892d0609840208fb30b4a1f5abdec8a5093a05bc0b98676aed755fca6cc42d240b5d3c14781dd2d1931661b186c90cae1b2c35f849b06b21734227848d091611ec24781a318b21e1c292974f2ed61e6431788a10a925ec45fb88ab1562) (q (ReplayFast.packedGroup 6 0x41444568bf92a4f549ca208bbcaf97228c47587d30d720d0c19e9703079205d403c97cab0b70fecc2ccdf317f1615e5128ecd1649615604d90c093f32d3c58a97dd06fa27e28f8cb6b18022f745c18b1723e22bdac22cc0f176a22ac5598ccf19e2193cc2288ccae7b5cf45fd58539106137ab9ec3312e793adeb1f8ab3199e3adac28cbbf1c9e2eb2c27d81111c9610e8129842b09b310c809584b8fc22182c24c34109960d0ac23cab119862aa679c8aa911c552466509490b03f0dac1a25013a026607c5b5584587f6017c1a1582397b6238461e9822b0872ac4661984196d260fe61e8b4eb07b4094696583b9a5a2fdac1cd02511562ac4c1bccc3306b6044471583396da289459b583196d6289459a5539aa722cdac17d0e916c960b6b2b97dca9b7536c82bd05716e560ae4558ab13053330cbee566fa26a59bac13d025169e22ac5588cc3304b30f45b458238dee2d1ac10c45d16b55916b228c0ca26b44d45da581f9c8e2db2c0cc923303160763a784dcb0370e3c66e5819ac0e1f52bddd7371d9a5eec5b2581784b6605617682a0a6a716949a9581396ca1bdc5b056dbadb660465c0980f88ae2da2c06c39b0679602e5de8e5b15e960265df8e5b15ed601e4dd8af485072194141885e87cb0f941f182ad04a96016be08030b0075e1c599841316b5257642188fa827704ec4ae58018fc24b32bffc3c301e1549e5af952716ed5ff67278baaaff722ac72f9138a72705149c957f99fae445cbeb8030afef01b46ca57f5968a2ddcaaf8b5eafe7136426e83b91ea55fc678396fd0e4e23eab60d6c116455fbe4d381d2afdb2e142288b52afcb5f945a256d1ada22c4abf5cb4f2fd30c3c50840b5a63a02d2bf3cab12d8d5c86b908b3eafcb11445bb57e387922a82b75d6eb2427409490957e1875a0d0205ac8f101695f661b488a6afab1f4c16287d8af670dcc1c58ae2a56b2d9c61e8b4c816b5ecc05a92b52faa5f6401d84b8afb302d4bd992b52faa5f648018fd30e655f66bd997d925695f7e5fd97dd96d25f6e8048b4eafb31c840208dbd2afe1ad412d87d8af9f096cbe7800eafaf5f0402057d5816a5ecc3d492b50ac215b4ba98dbd0e5255fcbe9c6b500825f464279042af9f080c0e057cd969a2cc41b9832caf9701044278fd7001d56965e28bb3167633f457e52b5816a56945fb87a929a2148432b957f2f8a078cbca92b4af932dc479c8c0eaf8f4eac07b83b903455f165fc8bf711562acc67897c4a56b078c1a1834119460fec1b583b32d8e2acc67888cd16e22e245f18b5715fa114495a57c5af8a2afc76d8b66af8b2db47578b36af83213c12d87d4af7b1fc45fa57b3816a5eb627c96e2addf5bbc5b5578183c60cf2b44d68917ed5dae19f822f06855bf62fa8f06a9ff1c54a7f55a58f5602d698e80b495532d6c22e8b3e816b5bf41ac8aa9016a173424d8dbd2afe23c493792ab05f65a7465095a52ed621bc26e8c6309b2059c1cc9586aed75a7489d800f2e7e5d1e14787d4ab4b17346508dbd2afe0bec47896fd06b2569443784dd09b20ebc9c855a58b9a36f4abf86572b4a1694b8587d4ab4b410c3eb939919453f5ead287d4816b2aa4b7e85cd1b7a195cabf88f10a564aac2b68fd700765d1cbb586b90fa25a74bbf800f00ba2a8405a80a907915dfe0ee81c106820d74107576baeb6003c08c86bd02e20172badc25f0fb15d1e4919669958e22327ebc9231f66223414682ef2cd1043e08781191fad5d168288d2cae831bdc696573797162de47168b7cae17096c0204fd7ae6e00c2554d6fd108617346de957f0a5615b4bbf96fd0b9a49bc295856d2ea6210c6de957f11462fe47eb96fd0b9a49bc295856d2ea60d644218dbd2afe44ec95588f10cae23ec80087d50d72096c147829106860104007805d012202a4554977d2e162dbc5aa8451170d3f5e39486b520860102554d72d209641345598ab113b231145b48fd706a611445bf8b0715522c92b9bd13b001d5cd6b598342ae1f11445ab5701977e2f74a6e8d3cadfb4c74b5d56cf88ce2d12b44d689115a5374b488ab314f65b3ab79cb6f17da2ffc6058b550fce40246a5900aad975a24b6588aca427484c47056ef88ce2d427afc37d162d32e665c8bf71ebe40c445656cfa01e2fe2b61cc13183e2c827afcab3156229ec6618bf91ebe2392808cb7108ce2d5a7afd02f08ce5b0a552c0fb154a3d7c07b4c2d97e2300c6079011185a379ab65cab314f62f9c5fc900f205e119c5b54cb9981a2d648088aff18ee0dfc65c56c3ad862d9a817d02f16995b0e8078b6aa05f2d44817900aad7713e45fb88ab156629ec5fc966717e55a465b3845716fd0cc658a8b6906622ccab38c5cd0a554036b2b900caccf403c5f354dd96d6115c5c154dba02e2da2a5ac1cf16754c763648dbc9fcf0bd44464b099ea61372478c6bf1b7919ce2288b7e87d759ac4668de71e3d0d8ea6e8b2e86b313e422785cd06b20d8c33984f309e25624b6f88f10f0e146428f87950f3a227c44d86e3161200ac1f58041093a3fdc21286e90e221af42fe83ef0bfe0a841678bfb1fce40965fa882f17e53f9e4718ad9153e21945fa43eb889e591c1fd83eb08621af437597369613113c5418031022a051c36286bd2e9e2fec37588e515ae2b545238cf117b62fe4bd18ddf161211dc02087211d6f) (ReplayFast.packedGroup 6 0x638e72a8b1cb1c3022c55058df87620cf2b12c7212c496376c66800d31b9432e5fd989715aa2b6c6788a6f17f2432cb6488c8a1972f6c5fa8e81219563760f798150a2a1eb2c6dc42307626342c6cc00d0a3a227c371820d0062096416698d7852e0fc2c6ac86131a71f845f958d187e20ae426c58cf97322c5c5df8b35175a2bdc318937ab19b1e1c28e9815ab32605401858cb85ea1372c56d01517f25a3c56b984eb14f2dac7158b66b0e32f9c5fc968f15ae629cc569870ae5f60e45b7972f181563269098bfab18f0df45a249f9914a27e2c22d8452e315b2e661984f17f50cc638a86eb2de632845fb8bfb11562ac4661833111c919ce3398b66a02b40545b94cb98dd65bcc9b696cb0f4a5a741cc83af19715bce48e87110aba1372b65c7af05fa135c1b583a12cee5b2cb79572f970e115cb97422b85e2135c11582ccb18b63145b78c0b29f62e1ac62d84f15ae34941a1910286bb1e6417a84dd09ae21bc166835d0419630e59481cf16153b7676e88aab183343445658bf998662f6c3e88e4b11f22ac5598ab114f63114c478bbb169a2bcc59898bb813651eac5cc91f2fe562de2129814b16b2394c538e472ad962ce5d794411781605612c9814b1632d5422e8b86b15f2dfc6ba8b4cb15b2cccc428bf8844f096411382a0983b3074c55c37906fa2c1ac54c5ed0bf62232c53cb831aea2d42c50c2f13141629659b8b532ada2e141b684b0b1470bfc44658a184060b32c4fd103156629ecb278be716661dfcc4ec1cf16295ceeb2788ab15662ac455d8a7b198629bc5f388e10ef6403c15a87fd177e2e64b9d8bdcb1372f9c3f38bf2ad032f9cb408bff1c56302ac4ccbe717f238acc464edda04a3b72c4bd02511c13f9e42589071fcd62565ff8c0b1c562fb2813d6f7204d568612e988b07e256841fd84252f536254bd48b54b12b5b0c4568ab119862fecc49d025310162465a8845d17055d16ba28bf6af532ffc60297a91815623eb1d900b0fce52d2c46cbff17d22cd458b8b51039e33a2c45c25d038162261838b53310f3b2c5814e99a04a3a62b29cbfb17ea61f4b29588588262e02686d87d1a19089e11382cca96b52d458e556daada2d4ac41c8ab1562330cc40d87d11c561fe2098f90b0fb2e0422e8b4eb0f72e040c28af4b0f309a41fc4c11816a0d6460885cd0cae55fc7aec42d1eba5d3ac3bc4232d0d304605a83590b9a36f46df842d07e604746085875868603ac19e58739e6230c2c38cbf91c5738ac807502780825b3481382bb111961be7c88bf4ad9b5b340205845b08a3032a10c42321465082c34c8432c41617e3e997d510ad5ea67c88ac91a4a2fdc6118b8098231e1c291842d2e9e0fc41f98493182147c68bc8bbca2fb43a4c18983316ce2c145918b5b105e45f2397c03f0e5d40368f8900c816b5464b3880b50f4e617cc37969d016a5ea432b957f2ccf22f4c34829b067d47c65fc8ad715ba29f44a2966723e161bea8c88f0b0db2b245618a7d19866094817586b96d2409479c8add128a2fd458a8b8125422d3aa8cc0b50f0e617ca8c865730d21afcb585869917a0d02c33ca25166561965d598638c622ef2c30cbe7162a2e045498b32b0bf226c05a57f196d25ec65c08451169d5ea6a8c8dbcaf4b18c453f5519816a1e6c6df449b86860cf41db808a816b02d43c3849b0d9236fc3cf87972f4a2fdc361969d0d861b242e684f9194e546449357a5893613e44508bf70d925dd65de875da8822eaa24dc75d0b9a02d43c3849b0f2e1e646df86572eea2fdaa7dd4fb136d5dd635f97a52eea43a44558b71156633c4b1b57a599465a72b9dd2eb0c05126e24d8bf6924326dc6bd8ecc89371d742e680b50f0e126c6df87b10cae2482b9ac8ab2deb2acc6788e0dac6e2fe2490c8ab2e6a2accbb497a48937126c2e6878709f21584292879f1c1a2484b7a973b19425ea433b814700ae0cf406b808aadeb5cac45296f520995ea62e68ca2924315b42b0849b0b9a2484bd8973b2f5219dc0a380570dd2022c0698762af6341444568ab319e258dcb9557a98ada158424d85cd2e7619dc4528e7506821ba41e480dd0ec53836bbc8e0d2f1a57c478795199946017c9dbc8ab1566333cbd44f0f96ee51045bc4e0da76e5d9a3aecbf706b202d43ae8e0d2afe195c2e687872a321e644559735156633c4bd88f0f05f6241c26e84d91946228c9a497cb83220f1abd8c90719ce23ec2f696f6ae6b2fe44558ab319e239a4b9a5519816a1d7470685251142195c2e687870f625464bb49764af4b33c4b4d8bf8aa3322ac5598ab119e23114a8c973517f123ce4798aa6ae6b0d0cb1bd803119954661fd844511465462a93d85d17f15466a4d8dcf119a2dc45e28b8916ae2bf41878e1a9c1b17343c384f90dd222847068c0b17622f0c7278a47159239d4b92475d8936173405a878706b213e435f8dbf114215842b6879f0f2e1d7435f8bb1178618c46028c0b0d8a00c4389951912121d8c0ca97b12c6d546635f8bb11786302c5b78b872a3226da3aec5cd0d8a00c435f871309f2616cbbc875d0ec6228ca9381952f1a22ac5598cf12f625fc4bd297350d795ec6be097b0aa4f3064a9388ac8ebb1afc389875d12125f2cc2f4d1f9592414468f585f97f23644c2ec8cd11923c7c3f08b6d136e2e12be5d7c12ea60c14150825f2f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c12e83f107f60a6cc4a988d038207d4c4755a19fce5dbc02050278d9255fc1ac851f016a2fe48d58bf7023a22ac5598cf1001e097473483f09e6f55fc79b90ec89271b241ac84f90926409c3d48517016a5934b71502789261b24abf83590f0e149428f80b51822400cad096f12355400eb1c90ec89271afc364957f0cae1b2c32883310b9a0d6427c8493200649bc81384f30a2e1af4bb890ed0f5e046cb3b967f03c65d3ab3fcbf72cfe22aab3bc2f92b325fcc1f8887f10de594612c9662a04f124c2e69003114a1b24abf835909f202d460892ab27ba047435c800f21da09741f883fb3131400e24986bf0d9255fc19885cd06b21e1c3cc851f016a229479b86bd023a046c007825d0382547c1078923007e409a79bc6b927b9124e36490030d7e55fc32b85cd09f2124cb2885170f5e3cdcb278bf917ee22ac5598cf107d623245f387e7282e2e0c0e18ddf2e9e2cca79bc4f31852313c876882d05220a3cb3b9795068a0dac1d98f372c8a5b1c5598ab119e2330cbe497bb2e6e23342018b729e6f3cdcc1d5677b1d659144558ab3156233c466196372f76303ab28c4930d92400cabf85cd06b213e405a8c11255659348d5811d001e09741f883fb2d015936abf82612c99124e36490030d7e55fc198835909f2124c27985170d7a1ebcb288c2d17f22fdc4558ab3156233c466188c917ce1f9c5ee8bbf0dee59dc69e565185f6313c80082912fe5124eabf85cd06b202d4acc83f307e2047424950038d9255fc2e683590f0e1e6428f80b51822400ca8f8bf907e20fec4668ac91a4a440c5fb564daafe1f64b1cc6b92355547e17d95990541400e28f957f0b9a0974b7893dc8e8f1e543d0853086630cc444e874693f356641fa47478662226c4fc83310d6e17341ac874715061b0c364872f200614c43d384b92356432c8be88b5194d4a56b278be717565e945de517da2fa5c62865c90f1b65400e3a386c31506400c006872f13f20cc437585cd0f0e1e743cd84b917f64094865827311c22b6c53797b5060a0a84903979917e9432e3a396cb15051d1e4fc83310dd61d1c39784b92195416626e88c109ad400e35b835920b11d1e3a389f90d6a1bac27c94ff2faa59323a3c9f906621ad4375874720061f4c8655059a35602d23a3c3310f361e744fc86b50dd617341ac86bf0d8a1c4438a87470e9214a4018985f008200345fd86e3312e2b5467890592a4e0bb444f84dd041a0a4416650598f3a63624fcc3311136227419887950b9a1e8429886bf0d9255fc32b8365001a1e8c35b86eb06b213e439789f927ba09ccb3398ad03de43a417d82a12d5a0fecc5349f986621e542e687a10a621afc364957f0cae19443d1802106ca1ad437583591852313c9a99001105a21cc13082910e6605c40b380f309ba2fecbdd8adb14de27e4c3d873c93f32f8c5b294fb16f90cc6b2892950e460cc4c7489f90d861bac27c90590dd65baa82cc51920b22f846028b9d181a3a0469c9896a0b341644558ab11986625c5f28e851741416676e8c0899732fdc5d5944117822ee47428b8e93f35944a8f83590d6e0cc45418cb92c4a322442d96bb0b9a27e429887a51b6e2fdc3758bfb09f2627cc278ca715ae349445698ab114a4164581910b167d27e65fb83310f320d6435b8a831972589464486eb13f2547c5fd4c898862322265cd51f06622a0cb5d86b706b232e2a8fc3310d862a0c393872911fe5bdc020884b2a3d32e637584f919722fdc4558ab11b6e330cc278bc728822ed265cc43107e50cc6b5d96510dd613e4198835d0e4663221aed6332ef262cc4558ab3199e33c475f985086631734b5d83310dd205240a1814700565944c74800d0d6e1bac1ac84f9252a1c8c392835d0a6230b43d281ed07e632e4b4e981f2d110d7619892952ca21c8cc7496250b9a5aec37481490286051c015800d0d6e1bac1ac84f90f0e1e641f9827106ba6314c225295ad763ada902c0f307913ade27c8eb686635aecb2886eb09f21c4c38783312de658e49028c2d28822efc5e0929517755bce27c870f0e265aec19897590b9a1b1401887490e8e63a4a7f96510dd60d6428c96332e8a5e345fd87b1204a34b4a7d82eb06d6137c78743318b9a1b1401887490e8a1d1ca7f96bb2ca20d6427c82ef111a20b419897450e261c3c38a86eb2eb230b44708ad519e20fac46683fb2de55d162e686c500625b2e35b835923550cc6a7f87470e8a1734362803105de223416287130e1e1d24b5d86eb06b213e43c3879905425d1419897592d962b0c73457458b9a1b1401898e929fe0bbc3a38745111a0b143c382a10f3220b438986eb319a10acba28bfaad77594436496bb31d163be5598cf107d62f8c5c48e6f15f963b659c8c0b16de1024c4a56bb8a3e5aeab9dc3fb30b26252b3bd67717f22fdcb9d8df2aca363a435a84f918524d4cbea882d2c4a0104c769650acdf400446d56518e521bacb3788e12ca22b5ac76c6b52faa4d4c020872930be63a435a97d526a6010439486c9189e55fc147828d0522098428b851f0cae059c614882d0dd60d6480087af09ba63ac1a2836b30765e5479b583b981634b46074f37b07630345b98b8b1e6e26dac75d8eb18162cec6078b89070a34b2c75d63715922b0c6928cc31156238460658e986b202d42e698e78d6e4f72c72c25d07f1) (ReplayFast.packedGroup 6 0x241447d887312ca124c26f456d8ac2546427983310d7a002c09e811f007600f42e68031016a1464278800d0f0e0d6427c856d0f62617c139875d17f62fdcbac90252f1a248478782f71bea0a823aec5cd027a1ba408f81610062537c07e86770d061d5445293eb1bb240943ae82f709be1374651836b07f65cb4bce96c12022119c5aa8b5316a21f8475d475d9bb240943ae963d06820dac54d985d2c96302a54dcac92f36349480b96c716dd1d76b978dd88adb1584a8c84f306621af4005813d023e058405a85cd0dd200c428c84f1001a1e1c1ac84f90f3215b48d68c29189e20b4438887305221d8c26e8a9b2eb21d746068b6f12422e1a54dc5cd027a1ba434188a527d62fe41a191dd2c6d15b635e813d023e058401d803d0b9a1ba401884f904e621642b68965123a0bec26f82a106d632845fb88a7074622c45598ccf19e239a4ad24965aeb22fdc3aed78d2be23c3a2b6c5cd027a1ba401894df0cee1d543a9868319ce22349f58bf9052e0d0cb8a456192ca226c1ac8a9b150656dc1ac8a9b150646ac35c89650eba2a6c2b68561150610c419885cd06b231cc1f885fd04b2561a3aeca9b15062594361875d016a0cc42e683592e6214a431784f10d7a046c2188c73200759441f84a9b92ca1d7405a85cd06b213e4450835d15361ba4608c11527b92a6e3629003006125963ae8787016a0cc42e6835912ca1e743cd8ddd2e62002c278889f0d7a04f408d803121da347c54d8431116a460a54dc13d0dc600c43748c112b32605402085fd0bfe1d6c82c8bf5059e2fe454d886510ce4094b914a9b953658be67895f99d7e2fca68fc42d09353046371800d041a347c2fe804104b20b341678bf916665a845678945170253a42098bfb314a12c48128c111e89347e2ff8bf517f25a845658ac3153e330c5c08bfb204a238c42f8c1188ba1f845a849658eba1e1c05a83310b9a0d644b28a830d9e1b0c2189183124e605460885610ada400c3718d1f2b0f146475e95f898235cc4294862f21da13c437186bd0bfa578a4b2c5cd06b22594018811518f925963ae833106b225942b0856d20061b8c6088d1fac7217f2608c3590eba259428c900318221e7c01580b50f0e0cc42e684f91d7a561cbac8d1f302a57e6020811b31ca003a68fcbf71a3e5a82ac3c79f0a3222940078bf917f6097481283f107f656648ee88cc92cb02d42e6802b0dd21d74198835909f25cc429487b121da002c27886e32356561c08d962f12ca58ccbac8b331e1e57e4b50496586b20cc405a85cd00561ba4b9885290eba1ec487686e32356046cb17800b09e2561c39b86a50cb622944b2562f89e200ac2e69599319a0bdc02085fd0eb23efe3ad84dc92cb1ec45fc96a112ca2b248128d252e0d259637196a115922b2c5618d25153e330cb8398b511c655b44b2804105d6089c1fd97a892cb238c0af85d30bfa17fc432870d27be25923aec0b5066217341ac87950f321e5c3ae97310a52003427888a327ba5684106813d02360104018884b05de3efa3aec787016a0cc42e687972e6214a400584f10d7a04f408d80312b0e1d74218918310fe21bcb288880ab0f1e1c216974f2f3e4f9c04580eb01ae561a3aec0b50b9a1e5cb9883310a521af409e86e9006213c4006879906b21d74452820d18b2220c4168bf923ba2e04955cddf166547765648ac31a4a330c88197073162238a813cb351bbe2e0a441c6bd0236220c80a8fbf0081316648e82fb2b32137426c819d078d1d7605a87972e620cc435e813d0f320d6427c975918b2409c3ae8bf6a04f2f0c8288eb997862cac75c8b78a02b187c637488391060bbcb314c598b9a1ba401884f9123a0becacc84d909270dac5fb8bab19c62ef205ac493113602d21b2c1e3068102d61988c5906ca1b2436584f9202a02d400584f30d7a047c01e985f2eb940562498c59113a1afc1b286c906b213e4b2691dca01b0a5c1664c5989261afc1b2957f0cae1b2c32883310b9a0d643c3879d0f36147c010862f016a400c44f91ab0d72046c44e961718b260540d180f32ca5316637185492cc50d9624983310b9a1e5444e836500161e843d1802123fa1afc364957f0cae1b2c328835909f21af462c902729be047c01e803b02c25bdc42c80f32eee405444f900ca04f227c8138f5d17f62f9c5de8bf92d1e61c456486f71bce2f72813c91905f6566426e84d9077a3d4a62cc4930f2a1e848fe83310d7a173444e87a306ca1afc364957f0cae0d646148c4f2faa43b4416884510e60a44147804102c241641a18c589e6f2fecc3e93b898b35ab4b8c96371af65eea249c6c90b9a0d6427c902709261ea428b80b51e6e5b8a249c4930ca2409c45086c90d7e55fc32b86cb06620d6427c88a32556002c00684f30a2e1af43d796172cee047c01d81612cfe09cc62c81e32fc2526c1a183fb312a58bc4558ab319e20fac5c4970f16e13166b2787af05f213e4b40844531da0a840e1822f046203dc62c56818f5e0be427c890709ba0fecc2c98ecacff210c614567786b20cc424985cd204e49bc95584f32b4255fc28b87af05f21af436484f921da046c020884b2e76089aad0c84911f621fc2fe52ab89260d6445186510b9a409c45086c90d7e55fc32b86cb09f202d4608852b25564f742b9856d023a1ae408d961721da56840d180f32efa)) (q (ReplayFast.packedGroup 6 0x87c0fc8c32a0af2fec19ccbf706b21e6405a8338a00716840204f09805e538a19cc8a50f22413452f8ab319e22fe446688c907f60a241f8844f2d0509ce5fd8bf70f320d6419c80b504e5259673a979e84e72fe44558ab319e223341fd8ab1198625944918273114e1e440f08ee7027a1ba42e48d5507e2113c24388e3105a59926aacf2b2c0d25965fc966112ca303219cc3590f2e1e6405a833892cb2cf46fb8b8a8673008413988a50f2225940f08ee7067235545fb4ee78d7a170c2168eb787e60fdc161826c8673047409e86b90236068c19c866d1bb313dc0074339801e13dc33a80f3067203e26aac3c92d8e2acc6788bf9119a0fec19f81470062022c2e18d5492cb1e447f5896514be54d265ccce7006131666858c56985b41444568d2517022ccc9878bf892cb22943c88a5f0ac20fc42278bf912ca2fdcb6188ad15662af4678894517022ccca0c8c3892cb2fdc5fd96c3115a2acc5588abd19e2330c4a288e31702346459994472bae2fcc61c888182a656722b0c29b08990d6636086c500621e6405a85612b320d6444048838c3e58b2440c8a70f2211d40f494a686b31e6405a86c12b321b1401888a50f22077c0f48a5f18b20fdc23b811d0d72003c1ac84f68ebb22b45598ccf17561d1e7218bbc8ac302d436086c504e600c21acc545044d0cc614d83f484e71e440f493a2846f0ec455042278082046c35e40b5844e226c2b0822721960cc405a85cd046e14c4297889d0f4e1d1c22386bd0d861b3c541800d001613e41ac811f007a00ecc2f830504e645f490382a103864a521acc331016a173411b8531044e22743a385610d86432c3d384470d7a1b3c54185730ae210c4876811b113e236c0d19617118203e4b294227816a08dc2e6852f0ac22a0c27c822711420d643ae963486b314c429784f92cfe23fc3d28ca712c9089e05a8237088e173429783310ac21af4367800b0a6215c493784f9044e5dc408f803d06b2617cb1a4359816a08dc22385cd0a5e0cc42b086bd00161b3c113811f00761b0c93785310ae25dc45418359189e0a44b3743598a621e94297800d09f2593c139975720ae329c903888103861dfc7734227816a08dc22385cd0662158435e8a832dae49bc1ac843121da046c44187ab0dc617f402082eb044d220e05a8237088e173419885610d7a046c54184312dae49bc1ac888311b52596b27975717ee2ef4baf944131861dfa441c86f200515862b0889b110602d42e682370a6215843d387470a5e003400585712dae111c198835909f2534435e86c529be047c01e803b02c2617c10587631182246c616836917f24094c3683ea910702d42e682370a6215843d387470a5e5b5c223926f06620d6427c94d10d7a1b1408d803121da1b8c2fe80411106246cc6d98dc910746546164561816a08dc2e6852f001614c42b896d7088e0cc427c94d10d7a1b142b088a11106047c0b0876312122592441c3590b9a02d411b833129a249bc2b088a10d8a00c422386bd09f2046c87696352b422414020884b11f515862e680b5046e14bc19894d10d8a111c35e800b0a6215c4b6b926f09f2158408f9771007a05843b188832002617a441d64f2dca24744b24561816a3adc2e680b5046e111c297833129a21b1401890ed2c9e1af408d85310ae25b5c937835909f2229433b856117ee1eac37196e10bfa2acc02088ad05d6089c21595992d85158635e80b9001a1e941068bf717ce220c4378dab01a63d745fc97bf209908de11b889b19721b0c05a85612a320cc411b86cf09e61af42e6874721961e74005811f00760c14006803d15061e1cc2f827305420fec9039719113e61aa65cc2371136173419880b50ac254642798519046e1d1c00583590d7a04f408f80310dd200f40b0985f1972246c31588c309b60a5c26f4cb997f62fe4c2e9025306e2b0a249cecd16d10f2e45d88b50c5508de1e5849315061584a8c82370ebb30a4627829118e508de1e588a30ac2546428c8359066202d424986cf0d8613cc35e94df0016047c0b088a11fde1d743d8869b007600f407e8a83001a1e1c27c827310aa23ec46b963d0542023411b80f319722ec47848b6f170e2d5457d8b3917c21144a664cb9969e22ac5d5978d1e1e1144559944113ea2a8c595475d8a321a6c00584f90f3223fc71a8021194e0fec04680f32eea4ab21e5c5612a32002c24986cf09e60cc435e811f007600f43618a830a3200343c380b50b9a13e46ec875d079632e4b2291adadb62fea1e5c0b509261b0c2b095190a321d7434d85cd0f0e00342798a8300161b3c19886bd023e00f401d8dd902c2537c1ac87990042082c1e55057af1e2fda1e5c8a706d2415c04683caa0af481cbcf475d8b9a1e1c2b09519001a13cc28c84931506002c36783310d7a047c01e803b1bb20584a6f80fd0d8613c405a9771114a1a8c2b6808d0eb937666db8cdf0f62617c17b939e8ebb5cb43ae8799124e236c1fd8bf711562acc4fa8b6907c62a6e80b90568ebb0084bff456da40e61d2249c5612a3213cc00580b5066217341ac84f90d7a04f408f80310dd200f401d81610ada2284249875d189e0a441468a9b1212137254dc4f912c91d7642a88fb1212228c5fb9759169e3c3c98a985c89271584a8c84f3066215b445086bd001604f408f8161016a1734374835909f2) (ReplayFast.packedGroup 6 0x4c0461e9305129d598eaee87992e795986acc95d4aca31f3c1fb564da95a22b2b25c8ad198a58cab1cc8b31562330c5fd9633a04a238aaf8c4252b7957765fb8bf91d5a087aad3c5d1104d568656a8cf12b422fe2ad2cc39166556865998c39170152b65598cf1215323245fc4c0db16230326aacd5516650ce64558ab3199e0ce26aac8ad156633c4b4945eb8f2e087c05a87910bd635540f481e1295a3adc08e86b9114223bc1f8826d007e003c2a584f69aab241c482879914be3554abf8feb11de0fc26aac799053623bca534619909222322f5c0b50f221e6410f85eb03d2078430c842d084617246aa90a9091a123c17f95a7111942a61fc86b702364d2447d46199d6e045435b80310b921864246847b11ea628a30cc3f111f6212c13645eb8f32087c52f95a10bd655fc30c81491fd600c423d85c907f23f9c35b811b2b4e23ea30cc3f707e20454246847b190e00c417f88490c3222322f5c79914be087c14a829b03be3c24a0a94a7091a123c00780411092168444685eb215156863cc8a5f273e0a5414d83f12b3b1234247866d9a02010210fc21f016a1e44336905183ca2a0a336c21f016a1e4433687b120a21e4443781eb0536460c361892714be07ac14d9415186e56749d8c47908ee0102336cbfb17ee02d410f87910cda41460ef8a828cdb1e6410f80b50f2221bc6db905114be07ac14d94150cda003c37592b90d6e40740208331090e6302437c1e9150519b605a821f0f224f4c6db87970f3207ac015829b23061b2443f886f011a003c8818ab103d60a6c015827514be4ec4ace8bab0cda45fe35c83f68cdb440c5588cc3089e2e046228ab3199e414435e84f7044e046c2a582a3090e068c33a866d078603d468c8b33162a2d3c57a830726024ef40fc917eab3b07ac14d94a6a76316842fe854507e230ce227967a866b10b41f9421f866a087c61993530d6a617a619c0b5043e0cd43c891dd1866576cace859f0b4a09a40ef87d50062215cb5f93b098670474a7186bd297e5afc2cf85a5006230cc020559d816a484e00791dd8b4e13dc3e985f930bd3f969f48269038216943ea82c910ad0cd619a8bfa9dcf35f44714335843e484c19a80b50f22087c5fb90251fca079c0f081e929c63b9c35c957f273e22ac3d88ab3156233c466198972b3a59644539655119247743f08b8317ba12945df559d801e55062a084f6866b087c8129213066a113cb3652138dd6484a1f6c6eb1db90cd65fb8335043e55049b081db07da616c1f843ed87da1af42e193dc87db09b41f682b9273e62e44559587956633c4b508bf8aa830cd4a9ac0b52a3307943c854e3823a46ac1f986bd2afe4e7c0a494cd8b861ba2a57c6b707f10cd610f94af204a0cd45fb54afa6c2297c1f894adb0b62fda61bcc37001d4d8605a8790985b10947b4988a8d7761bc5f94339a6c22fe219ac44f185a238c23a904e843f087c5fd433194be0cc40f5421f8672087c9618799016a1aec3c881e1041652b40b981710e4a3edc19a97d8998f0ebcaff46bba586341c55587d90d7601040b983f886730ce45fb4c3382de30ca19cc21f0f2e02d419c879103d2331aa56d2c327eb341c0204cc791562acc67893f517f130ce0a3805c8673087c9618d070f3202d4455879114be1f543ec882d198e113c2cf8a5f0082046c19c8c3327621ba2961c84725854fd69cf8d07119a0fec9d1804102361af41f983f70b3e11e43e8862930314e8eb5f8f7ca73f1b04aa052958d065852683c5a5108a1f4a19cc11b0662550a10fc21f17f509ce23a95dc843f087c3cb879906724a541398bf688e311dcc6542738dd6341c18d86eb079a09cc388871517f22c545cb8bf317562ef4b1f80410c622acc55c8ab115760a8c6858ccf19e225046618d6f130e49d447088e52272056c982896b08e2030c718ce43119a04cc022807088e32ef489c815b12aa28144af89af0c622bd4c058393002611c487191851c614a5619c821f0f2e2fdc37592951a0f2fe44558ab315622aec5cb8cf1198629bc35f8d06a52b2fdc4558ab31562333c6788cc31ade23844728bf317f22e5c5d58b33177a0ad441c8631227249d40ad9294a5d7106492252959c862334037841918ad341e6838bda86731e5c10f86eb0e1e0ce418d83cd17ee09ce4558ab315622aec6928cf1198629bc47088e504e60ad441c8bf9172e2f6c79988c921e2233439e87ef18ae05f4ac251a188322332683c8e511c20ad4abf88cd0e7a09d4a56433997ee22ac5598ab1157633c46618a6f11c2239415a8b3304e62fe45ed91a112a109ce47288e1056a30045cc8bdd295e232210fcbfb04e6087c05a8339252a2fdc5fc88ab15662ac455d8cf1198629bc5f98b332cae2ef45ed8d0711c220ec97589508673087c05a929506714db6004811d00fe3b9c36392ad83d25d3a94ad57f24df07a43c85057a35655fa619c3f506b30a6cabf42738d7e087e3cb879906b209cc6199057043e4776211847507324fd461f83f11aba0cfc9b6811d03d2078404580d304da45f61608368a0af59845fd4c3384e60d643cb879920ae229410fcbfb17ee22ac55d8a6f130e2ac46618ab912822acc6788ccf063612841e68bf9162a2e5c5f98bab169e2f6c464837d1f3a23348a387ed2b0a04cc09886490c9e1d0c31a86370aae034457a90a30386))) (q (q (ReplayFast.packedGroup 6 0x2e0406488ab17b62acc5588abb1a4a33c46618a6f1e66232447088e5228e1fec4e8c7fd056a2742064c0c91155442ea2c910b15662ac45b48cf1198623942278e6905a9459616a95b72c5532e651d861290ff21fc2bd4a619f5e32e216ac3f307e20454b8340c782fe01943d7854f10b6507c06386c3162a2eac5ed88ab14c22ae45588abd1282330c4a2924116d20b5468bcdb717010b5637e87b30942345c76682d52b1e07348b2524190062a0c13084311a0e4e8caf183f69a2f113c4b3981085ab1bf4ac788e305aa459415992dd2482071c11080171292252c88a946718a929861c7837d1b6e345a4b3d5b71505031ea0f817f00ca1ebc2a7885b162a2eac5fc88ab15662ae45588abb018e333c6788941198629bc5ed965711921bec37e88cd0ff61ff44b38a611d620df48f54eb1a2ca238c15482b1043929860e387790c9e36140998e1692cf256cb978c56818f03245c0838f018d03265588cc3156633c448e970f105a21cc422884711c6010422781951d61031e5588c4519862acc6788a7b0e6e2eac3d9854f10b61a94250944724c6031c32d88a5169e61f44718d1912ce00cc7cf870d112a03245304967956231146618ab314f64a9441e9301151e2254064c49918a9031e5598cf124c62eaca238abd128a2ac46618ab91282333c5de87090e1618c4b9d8c552dc6266450f82d508be12d447181890566088406480c71b2a259c97b573b97561434bba5737900e4e7ab97ca3b0262184c3a14d1796fa2d0437b8d16ae2b1bec37e8c31288e3152b87c627123a4e7c4038ce6ae0f098401856f7956633c4a23541f82fe2f9a16dc2db283d5bce2dd88c893a300a462a8a411862184c0a987408843315421089d118615bae14789feadcb232479991e92b0a23329aed44726b901960328bf2adc71c2c6188c552d974b5c46644998a1a1fec3bd4065893205fc58a8be700ca363cb568bf912ca36dc472981b170101965f388ab15665ab45fc86c90d86595cb278be711562acc5588cc3188a36dc5c08965175647acac688e310760e3c6678a7b2696019468c900b0a0a24ccb65895e80cb238c41d8d190fd65b2c03249659b6e113cc3e9811085e4fbc681811d15061b241478964adc3177c97756d594f633c470956c1923a5a160ce8daa89332fcc0bf96852c9e2c545998be725761fac3f486c9175636dc5998b1507122f9c0e78b81115a2ac46618ab313b229ecb6a88392d822394230849900de104419956c1907220ec4568ab313b2333cb6096cb8dfa5b2ab6acb81115a2ac46618ab313b2333c69688e302be117cb6086fb2d971b0c5ed56c198ae019418590f2ad0b2fe40bf8bf32c9e2c54599968517cd5ab66788de69c032ccc5c08e0117cd5a863078b96ad1300bcae055b5ab6a5b54c0655cb871e0e4456f4db9889e087e621963282ff2fec5fb878302fe36e4404879120a2087a6ddc8ad156627646fd8b68843f1e0c0bf8db910121e44ae5821f1b7621bc945969c9b772024b448dbb14be1f54881882d1562330cc2b8b689b770a6c40481e1240e167caaa4db997ee36e40bf8dbb2d420e6421c951990de0cf26ddd5cb02fe5ab4b508dbb122a1e7c81295190fba22ac55c8a9f172e2fd47118bdaaa331e0ca8c8a82ad43363456b96a0ad773494b57cb331b462e02b50c21f2b965a82b56d5cb043e05fcb568dbb122a5a72b56d1031562330cb50d8112c6536e66dc8bf6ad13460c3618926ad072db461e8b529b73572cc13821f82fe36e410f55cb82fe1e0c40995cb10de1e42aeec8a52cad572e0bf86c31026087cb57417f82fe2fea87bc70f0cfe19da612c5a723ba1af409e92489103100cae5417f82fe2fda1afc68f184905fe44090f72bba05fc1af88aaacef02ac007435facee2fe43c18c2f0fba47743c881e903c255542cf835f00615a060f4939eacef2fe4b36cbf531a630ba87bc8812bba05fc3c18b692cda22aa3c2c78521ed59b6c138bf91562330cb3697dd11be2d3c4168ab319e23bec1878ab1188a2acc4fa8d2523ba1e443ea87d326ca07a40f082470b3e0fec1f3800f006203f403e805d067e02441b590c0acdf4094b36cab1198660fab32c13d0d79598e3ee9364958b2ca41b98b4482ff2fec5fb87832cc605fc400879103d257740f095550b3e00c42d38799158a0d7e007811300fa052402e835f067d2b1645395550b4e167c0188b69158a2c0c007830f08ce044c03e88ab00ba2ac404880ad188a40c41a94ac5aaaa167c562836b20620df41c795ff16812b16aaa859f0062169c5b488ad156231145a7800f2182044c03e8ac4acc722045fb536593ee2b5c1f088e3048e4d92440d5dd2ec916261c4839315c105fe5fd8bf92cc657743cc858917ee22ac3cb8b69157a251455d8a6f1562330c5598cf1172e2fcc0bf88a52cca20e441d88cd07f60cf40f4888111ca4e7cb2b488188062e04206840b089e11ac46f90b921e22f6c48e8880accb2ef476688e311c22e04227846908d6595c384891d119a22061fd840b081a0cf426d8c5703d2066c2d7803082ff0dac1cc839d1702604457a8ecd0806508c259817f28323464440458997ee22ac5598d2519e22da45f98b4f061e119cb328589119559965588cc3169e0c3c58a837d188a2acc4fa8cf108ce09f4206966529591e0e3c180b4accb2fcc5a787ed061e) (ReplayFast.packedGroup 6 0x2404542af875a078c11d406597ee05fc03287a50a8e0abcb2786cd15061b2413a88ab17ce2ac46228ab3199e29ec1098b9717e62eac70a850b1c8a312c3278d8503862ccc959805f112e481c1a29795035236dc5c0836b25822d3a157cbf7055e151c4558ab1198649045b492331a2d5dae1918d94855f2fdc0bf854700ca0abc5f3518187fa0e1425842af8f4a0aba4b2cb6506122cba194c16100810abe3648b971756142c3618bdb055e224c6c242af8dfa1bec285924116d222ac5588cc3156627d4667885b1c8a0abc471896523ee2ccc0e49180855f1ecc46f958f055e070c6c2864f112e017c1f083fb0651151e5fb817f0a8e54de5fc9165aed62f9a546d6ad1565151e5fb817f17ce310c54697e10a8e238447282b522ca22ac5598abb19e229bc5fc8b6917b63e6c92a90c521e2473a8b2ca8d0a8e2394470882d00ca113cbee953730212a366218bf9151a151c472844f11562acc6789164afc301943d28b96ad23566416a4a8d951a2fdaa9bc3a105fa1e94360891d09be13640cd8195033a00c4530801f0536187c11d820700812a363d9854702fe01943d2885b2d222e5c5f38bab17f22ccc4558ab315722ac453d8ccf19e228ac66190cf1f42238447282b52f92253c546883d0bca176ca9b57c99c3e224c93a56e58646192ab48cbf92f92151c0bf80650f4a5a445cb8b6911562acc5588abb19e2330c53790c511c2239422782b5302211acbec8bdb0c062332b48c31b0f4a2e545b388ab15662ac455d8d2519e2330c53788e52466113cb4897d917b243c4b7257d98d825f62a58d0c529615f6617e83ad123a328426c57c980ca5cbc2a388ab1562330c47088e5105a113c76c802d2c41151e2a38bf69897142c53d8ccf1895385e327864700de385ab97c8072e5d151e0bf8be717f2151cbb5d76b11555efe2159780aed72accb568bf2ad37252c51e80150ab5151ea8f8546a23352b445545478a8e55fc5fc88ab22322acc678976b2d355e9668397a4aed7019488c8547156633c4ae686eb2f7e23341fd976b0b3e00c4117c147045e39d2bb5c6bd00b25daa117c22f067d573600695ccaf7f2acc67888cd00ca0fec00781d91cea0764b1e57bba22a3612bd4c9b71e1e5cec2858b76af4b01044238fd69deb24746b0454797f21bac88c854700ca3bd4ba4579d96ca3abc5974ef583c622ac5598cf11cd23a3c35f82f91cd25e742d38ef520021af4bf997648a8f151c784579d9cd2003cbb8c1d704be0a822a3d11900ca5dc45fc8d9105f21bacb1b88cd123a0fec4558ab31562330c2a385a71dea341cbea84dd2f3706540204547ac6e0be4bc78ccf05f258dc48e88cd07f65e3437587a509ba1384227822f0742238cc0b849f2ee620b463185472d721d4c33b8bbd2f332eac5998def15e95e3e0ca875b1f665ae2bc6c3b9033a1382bb8cd912ee15de62d38a70aee3019488c8bf903c60be473482a104b6341c02097572ecb2da44db8b80aeaf24740ca8d60ae772d744db8b74a2334464a8fc8ab156633c477d8bf8a2331bac0bf80652eba44645f7973b2afe5cbc59888ab156633c4a8f573b82fe44645f780650dd65d744558ab3156233c4661973b16625d5c46683fb2eca09a4133800f2ee20474374859f0d795d96bb294150dd2003cbbbc59f27d1547e017951eaeaf2acc6788bef0d824e7cbae951f84c2377c466951f16fd5cee5f786eb2eba5cbcb9d9641119a0fecbab826904ce003c08e86bd19f6545c2cf973d828e00c288cc6eb2eba019488c957f04c25cbc5fc8b3311562acc678802f1bbe23345c0951f87f65cf4a8f511980ca1e944558ab314f6333c6788b9717562fe428588cd0c8e193c1fd805f2232070c194c32906862ccabb8c147022a1af42d2800f2a2f538ca8b8040aecb04540a483f6aebf58742cf87d8aebb169c68392c3044d5d66aa58030aeaf58741f8859f089e3b5c3eb561dac3a00c2ba2d2c300815cf6a0a81d7001d5cee360973b045a08d49f3572f88560be4b97573b885a4e7cb97c26103c60a82032c06517ed274651e89d0adc7010408d9056ac574fa47ad859f2b314d7622f935ca8cf184c39d49d19862184c39fc17d0e7d01960bf806517cd031e2d3954080cb031c3648065018e327c4e8817f0f5e019406386c70d7e2c545fc946721d22ccc5b48389115a2acc5588cf1198623942279164a8cf2fe45ed80b51b1e0d7c6788af5072622b45588abb1a4a330c5378f3311ca113c76c91e916d1507e00b8222a2cb55fc466826122170fec1f84ed9885a0b524e8c065018e274464fc8072afd27460bf87af00ca031c3638b1511562ac46228cc3157225045598cf10d7e595c33d8bdb0dfa1bec5fc80b51db227445b490e924aa0d7c68a8af500620e4c13a88c90ff6315c85c8eb111c6070c1598c9f208a2d3a4e8c6c713a220b4422884711c60104227811b27b93b665fc8b1517020e3c8858ed916d1442e0638bf911562acc6788b8124c62ac466186bf17b6442c22f92ff2e292746acc89d0a217019406388e3105a54ccabf49d1aafe09848bf87d6819301ec00740c780ca05fc3d780c7162a2f9c06486cd0d8622ac5588cc311ca113c4b290e922ca2da2064c54f10b62fe406485af0d822f6c4558ab315622aec6928f3319e2330c53788c911c223948a389d081932fe42a7885b2216)) (q (ReplayFast.packedGroup 6 0x2acc4ec8a832c124726c308b689fd718c4bab4ef580ca327c45088750d9208bcb278a8304ea582445196c32e5a2f9c4558ab3175638f45df8b2b2c1a2e3a64fc06511fe21d64558ab319e22fe411783ea892b2e0c5ee8af716a20fbe0c2937c845f019442183ef10ea21e47d7822f00ca12543938c9e9d730ee426f4c9f82860524a8e84dc892b623c47d84832ec508be1f78807273e01941f784951f5e04549928803045e327c63886bd1fd6594264fcc9f07dd3836246903d001d12561f788030fba08bc4558bf9156633c424a8a61af0e232a24acab319e22c8c61c8b5a87df12541f78065120e3bd4421988f0d7e1b2cabf8a611d721874be9988f1e1623ea24ac49500ca0fbc11786c911465b0c680d6f5115912561f784952afd0fbe03288431c1a1e941f7890705fa223477a8d011d733ae439386289deb00b401798689d73210c47d95531a0e4722680c843120e1c4c680951d11f50fbe032955100ca210cbd293f51c1a1e9411783ef1d721c9c394804105e622348e9862904b600b4c344eb9908622843d2869b11f6228cb5f8ef5028e4d621f7ce0d0f4a08bc03288432f4a22844558ab327ea1c4c36088fb1146554c3ea96bf2d86169c1f794e72a8644ec007805d00be2fe46788ccf1d7259ac7219744af4b4fd4117806511fe5cd2ba2d7a916bd59a66548362a7eb38343d2806510864fd448382fd08f6223447d87270e2647243e953f580ca4fd4aa8d66915054fd61178065108655449fa88fb0e4e1ca4ba253f5891a123c9fa5551920a23bc7f583f104ce31c4421903d2eba48a6a71800e9c1b08bc03287af1c1a48a46db97d7120e61a4ae68843311e5e9445088a30faa4134aa8826b222e2acc5588abb11f63f9c17a800f19e235bc53786eb0e2617fc9c9805d0122627c5d991391789627e39d979cafaf210c483988f19ce1874beb522980ca210c23d84950fa661a42cf842705a938369148a83045e440c5598cf11c1a48a4541822f245201949cf8feb1086341c3e98c870b860b52914c065245259a601588432aba0a4471a522980ca1ebc7848843120a189cb34449580ca210ca99422f845e327c117849524526266015957ea45301943638031108654240f1913b0fa60d0c2d396fa892b02d4117806510861ebc36386bf06be55fc0158495120e623c65082fb19ce068430e8f0b09b91256032822f108648a445187d5051e3a32117c065045e3ebc3ee8495028e052419f989586d65932c47c4850e5223eac37d86f178961ee4569871956633c4bb2586f96f226dc5b0570faeca2fe2117c065045e125647f954e845f1254032970f045e1ebab9dd73b173d08be77a8149045d611e056800eb06f1a7c2bd570f8f4a1254b878064afeb2df44db8b64ae1f3c244218ef5028e05243ea89ff0685572603c800e9deb3c24c34449580ca210c38989050d8223ecb9b8d072d7e1f5424a847b19425c3c9cc87af067a08e477a4495920a210c38988a3114223ec36187d5273e572413097f517650fbe08783ef09295726123844f0d864e7c1488261051e0cf41a1836b00be22ac5598e7113ea225c318969507c257245e2406580ca2fea0bfc0670ccd01960bf8be700ca2fda063c89721e501960639847306e05fc03287a90a9e1eac1098b3315ea0e2c4568ab31576333c4ec898715ea0e2c3648a830d862eac13a8bdb00da378c9c0864f22da4454286894b129e00640c080d0b0db534c31685ef0fa5616e1309414818f031c5fb55a39506234c17b84d8837f0b040df82109b732b5c47340c782fe01943d587a9306e568cc238b33018e36e27a8d6571db936e65f9902517ea0ee47a88a8311b2234c17b8db909b13d463668a8319be0bdc45594731566070c5428f510541031e3618bdb17ea128406180c70d0a616a063c6c317b62fd425080c3018e616e5de88ab15662ac455d8ccf1ade29bc3648a83175609d4c2d40c7818e33ee367880e818f006c05a80c707721b243668a831756337c17b88ab2ee22acc0078ccf015a03dc07c805f00b206443248cfb1126225c02098172596070c5a783731895616e37b91791c861cf40979076ab472fdc03295a3204a611cc2d8b8116660e144568d2d1562595c66188a5310161ae44b8648ab47568c5fb585d85360a5c11d58598dee555aad1d847306e2a0c36798590862568cb5dd6bb15ad60d65c083851665568ead19834b0b30194c1b86c3124e1b3c7d542eb9022281c175955d0fb217d442b55a3905a2e04599955d16d20e1412383fd0612568ac23cbf7306e05fc03287ab308e0eb421c97811505611ec1b817f00ca1eacc2d89272a9e4094c2c83b30d9a2a0c90381e3115660349f39846b0b71b0cc1b5859aa9e40943668a83240e078c46d980d05265b1c5588cc32c662aa422793eeb0af078c018585194e255faafad5eb2bea5a1aaecc2032bb161161b98e04b07709a40e055fbabf62e02c1bc06502fe609e5fb981f97ea2f9c76d8bf8b03704fc0a0833eb0332b9457389b715f95ffe0258072a3a722348e987d69b1744546c5892aaeef2014bbb57e183da06f4baf406580ca2feabecc2c307e55d5e1848946aa130a4463052b385ea211ca84524180be390a88ec25907e13bd617e86c12fb23bd4bab8d3703360abc01850439f5e211c8214d17ab3211dc26e4c4b94f6276488e8a108a8f) (q (ReplayFast.packedGroup 6 0x2dfc5bb86671e1d32ae25884b3054a05346555521847223ac032551d968a2c846f68ae2847308ac03282392797240c846423980ca08ac364822f0f5208e411588ab157a251455989f513b254745b497f115061b3c4089509279554764518064a7972e0459983091bf60ff48c081c307c20b3ca9042399142553c0328a830d9a234c46b81e3016a44ec9e5803d0c5a4fe4539800f06860cf403c8239306d4f2ebe098ab00813ba60f1980c84572fe4455822f045659b268ecd1d159137662fc85f51bb1318e63188aa8cdb0a7c1a1422b97f20194a8e884f045619b477493cb0f06228c47588f52ec64e7c3c8829503d241345598cf1119a5f2cc38904caa3b08ac33687832a3a5d8e3629248aa3b1e443ea828f273d4f2e42698ab273d3f4e4268fd29dd308ac33687832e8e4e7a115c22b045e09961328bf880b7016cbba8ee898c72acc678951c84572fe433693cb0f3e08ac032884f109a1e0c11788a311d623d44558ab319e2010477d87912732570c62787d90b3e5d8c0f081e9001e00c408c807d00ba05240548c6307920cfabb1ccf1311a58da9e5c66d04562fe43c18065109a213c11787b111562acc67880411df61e440f3963700ca12143c1822f0f625d1c46688c907f61f74a1f879103b608b4aaa84d70b3e4f2aba3c1e5224d08ae1158bf884cb59b4455422b9b2208bcbcb80650cda228c115879f316222ac559974719e21e0cbb188c9119a1f741fd87d30faa5ea43c8859f0b4e096c132803b14be5fe4018800f00fa0cfc02e83af017d5d8e11788ab156633c433680650f065f4aba3c03d007e16943e99763249108ae115822f0f6219b44558ab319e21e0ca8ec8c90fba1e440f3978a845719b43c18065045e629cc59951d00ca19b43c1822f2e8e62cc4558ab319e208ac01d8efb2f5108ae1178065314e01043d882f10f06588c3748143027a052411584d70d7a1f3ca1f58b391562acc67897d3925223ec77d97d2b163228403258a7807e1694c5587db0fa609ac405800d0c5e5d4c4508548ae8f19b4117878311562acc6789747314e55faba3c6cb2afe4924ba39126b15b3bec3c858ab8b4a29c2c53c8c90fba1e440f4978ab14b1694556444998c20a4422458a382ca05bc07c566bacd6232446694e10fe2100c5c2589f875a5deac34cab319e261465fa97d79dc62f9ab7ad69f2fd22d4a55fcbf5157e2da2b11c59f2c455336b648dd6a6932fd492fcedb17cd3c2e17b84d6954f301c5f79473180119b6117981e8bd72ecc5e28def167508be1178bf68673212c24188fa845f08bc3cc8797004201943368f0b24be1c9c39487230e262a9c34d93490bd6205441181151146010424683f3085a56640a0814506720f0c07d5349adea0102553c0651e162a9c6e485eaa4bf0194117866d24be547c2f5525f908620049f0975d0faa341c13480412453123c9144f0b91fe46fa6e4c8172afd19b6117879700ca19b439387290e26372440988ff1c6a2a0c366829724bd3726032866d0e2608bc3cb87290e4e1bacc288bf911562acc67897d71b923c2c02082f5119a23241fd87dd09ba13647f383af0c5200b40d04dc991562aec5378ab319e2372292fc629269222326e4c8c9313e01043ee85ff1fcd2a9e4218aa68cdb08bc3c180650cda204c71a8a8305361e42336c22f0f321e0c0328dc91146614447d8869109621cc424879130d22fe447d88491096228ca66939f2fae19b414d925ea99b22ac5598cf12fae628c73484dd09b20ebc7a986bd02865332c51c8ab156633c4c4657cb87f65f2ac34cbf90f2238c44558ab319e261a4c46ce692f97010426e97cb09b161a64558ab319e238c4b1b5799afae2fe2718c1e92afd37265fc8065045e61446e497d7090a120c336d39f102e0bec3364dc99b920194c2888a1089e08bc3cb87990d365e64beb88a3090a0c6c4558ab319e23c2446683fb1c620dac818833f2bfe5accbbac5c30d7938c64558ab319e223244668289156231145de8ccf17565dd45b48b4f25ae16ec187835318ea254c4b78e30af3322843cb87990f0622ac5598cf1199e008478488c92c6e1f74451848509062ef402088490f2207ac00497550d7a17a444684bf098a4ffcbcc576f90862004be94dc9b0a2190c35f86cb2afe2fe4032822f0f06208c450879911562acc55d8cf113b229bc93788cd07f62324411986904ea5e74b1b84a111460bec24284832e5a2ef4020976f0bfe17a43c8989f0e861af40e186f902ee04c4baa84e100860f1c0618187133225b462a80730fda372459a586990865f4ac28cbf900ca241cbebd87111555f4eb5f97a98faa5e969cc8790ae8b2a0c40d93d0adeb4b0c7d78115264959962d2966526b155462d29850a7eb200caa8422f845e2fda9accfaf1a0d21d62018cf113ea508c1f087dd240108be5f388751b6e22ac5598bf919e2379c1174875845e4fd443a94e717ce22ac9ac8ab2a9cf5824541422f845e2fca43ac06510ea539cb28ca83103610c471a560d956633c4aa9cbf317f2550e6f38be6a0af1adc82b54e7845e22ac700cab319e238045f953f5845e22ac5f98be700ca2acc47f9359ad5a2fe28e9cb830826623277acbf3115a2acc6788e019c022fe21f7cb7f17b22eec5a683ef15e5327e5c48be316ae2f141f78afc892b12545df4875993e21d477a87a51156) (ReplayFast.packedGroup 6 0x45a2909cd130c8d3f6e089822b0d8662c47ed92130f4e0ed4c328b6917562fec5f38bdb169e2e5c5de965708ce142c30786311a7a2b5c56d8a47145235c4537864b0abe602c942d1790e82017c00892b6a4273f6cc58822b02261b0c1b287ad0a9e2da45d58bfb17ce2d3c58a830f08ce61945fd8bdb177a595cb3c863115ae2b6c52389b51ae22684537906d22f2396c70887670ed2027caa4892f1702252c17083752262005c9c282229fb708ac089836517e93cb61b2890f076256c24b4c29d067922065d68bbf22f22f723c2c7df1fb50d9648594e682275e5c115878516d22fec1b2879d0d7e044c0118b3282270d9411587850f061afc5ed896930522fe45fd8b6917ea044c5f990250fc23cb45a7839f0d8e5704abf411386ca08acc14889d02250d96c148bf917f61e145fa8b6904562f9c3f886bf17b60d945998a25292a1e9c5668b9714de2274b2b8e8086cb2fe4c148bf517ce1fc45fd8785045622043d38365172e2fcc812860f2d5a4a12440cbf917ce60a45fa87f117f608ac3c28b690f5a2c54909868d17e640944108881016a2e041af8659003a1b1c03f96ad04962b542ff8e2f187a15ec5de8b4f0a825ad4007547791462d3a3c2d7970f0938e65d58ef717f11e165d58785166660a45fd8b69045638e45f3879d144938e65fc8b6930522fd41158a250f4e2e5c44e8ef717791e16c148bfb17ea08aca458bf329661e14115982917ea2fe4a458bab17ce593c71c87a728ee2e5a71cc22b16d260a45fa8bfb17f2522c5f9902529661f8458a88811702227c71c54b397f21f845ed88c91586330c7179150a91708aca59948b0f0b1e0c3c2548b845645445d58be7045660a45b48bf931622d3ca59948b0f4e2e5c77b8bf4a9172fe45fa8be70fe22c54bcd948b170152ce5b48bfb31622d3c233822b17b662d44b4889d177a52ccb3c58b596d22fecc588b4f08ce60a45fc98511586330cc329678b1673bdc5cb58b1913e08aac53c36f070e2b8abe7c91b0d2e06741de862b007a4ffabd4c2c70421281e7b6825b140e5142b38c91b09b117ae2f58afca88717444154cd1976a2f1c6688afe86cb08ac1da87a730520d94b3880b50a3620ac32b956486cb08ac3d3889d076a60a4c4c97a906ca003c0ec965d0d8e55fc65093e32f9e5d6ca21844886cb01fc1b2957eaf5329cc2d0854aa56b4ad45f85213b0521eb41159213016a1484415829d117a4f8a909d82930ca08ac3d6868d0d7e0d7c32c801d0d8e55fc03f88bd24260cf49f1829130da47743ec857b0b4a1532909c29d03ba484a612cca13036136a3c2c8bd2d124e7a089c22b113e1e743cd80210f0622f445d8c252d121e143c881e12aaa16942cf97a9006200ec007981b00fa044c9ff80bf00b95ea642b97a8b11b5c0c55058718a162e82c32c89d0455618614a8297068538e648d83b10d824e7c650802b2cce0cf414a84d909c25dcc0ce819501165acc0058e388497092c464579b92360ec4360939f19420cf4147829d052a1f543ec84d909c20b2c2d2979ab05308ac3d087950f46008444d8b69162a2fecc1486bf113a595c874889f169e2a94bee8467061e2bd456b837b13ce4ee2988cb3316d22e049889860b05308ac3ca8be70f422e5c5d5850b17f2226c5fd87a3162a2da4c14889d113e2ef45a78467267a60dc69fce4f1a7e5d9299ecb69061e2ef457a837b267a4ee2c14c22b113a2eac11587a1172e226c5fd879517ce142cb2b8bbd1c9e290c44f9828954b02141db86911549614e5868b7916560e041848e78b06f245c3d087a300420ef40ce869701f21d8c9ff816f30a55fe60ce869701f24ffc0b784da9a93142c19f833d00be070c6a457f1830a0342b45c50b2d155b3eb678b5eafa72d341878b66af9717c4aac5797913608aab88c29505361372afbd5f7311d5b0e1b78b38aab3556435e422b84562fdab1ac64902ff01bc0bf51c3813e019c8e149c9861e100ca118451139154f654188d324dd54d672a8b24aa4317d42d54f0f977e31d457b4db397ba061457b423983ce5e52115c22b04721e0c541881f24de019411582390f0636cc4518a83103e3fbc8268b690f22070c7874db39506207ca9a4ac5afd62da2193cb8306f22d4211cc327045e1eac1158a83087e078cc0686c90472019445096c52c9e2da4a9088ab1566619450846459c7a2de2193c2392c9e08bc11580650d9236cc3ee88a1115658d44518ab315625cb453d8ccf13b25e5c322953d158a1df45998373064e390c5a34645ac9e5f4cbab8bab226641bc71e86451776199c1975281807a5c426d9c22b00ca4a044818db2a50308ac364822f0472593c03288a32e5a5b0c4568ab3199e2284b1a97d32f962e145bf8b7725022e0abe5d64f2e5a2da4be983fd2f955f4e5948e3d16555f2e4568ab12c9e32c4bab864517554a069408b78af2f2d9c5b68b5f16d62c8c5b09281a50251ca2d0c03d0016168408f86bc847308ac11782390f5601947f788090f061e440e1886f22062da4787cb81156627646fd8b32847308ac11c87832e8e2a0a11cc22b0d8608ac03293cb00ca08e41158f0f11d6553aa90c897061e0d0ca228b449e1f08ac54182750d9e1b2403287b30d4a54844508fab11560fec5598abd13b227d44a288a32e5a5b0c5b497f107c60f84599832b196206ac023812b1956))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c1fd86cf1b6e023c7648a9b0fb21ae48748889105a2244627986506d622fc2bf82290382003c7d9805d01223d946688b2f2a7e2cf2668ccd126ca541c52389e711260d4ca8e5865918a15dc1224a4f84561b0c44f822b06ca242c44d8113149e62c4c328b68b1631b343678a831a56236c14b982cb0cb3dd48744a4f913a293ac16c8911f9a18a2527c22b06ca5cb444d8db71216044c7648a9b1e6e0d9448590e91b6e4354b278db70d9e2a0c69582f911b622247e683fb053620b442c82c9047a0daca838b2b165e2b845928b21167a18c437b8a4eaa0f33444718ad713b62684196863100da2bb2764cb6516c25a545ad8b7315ca2cfc37b8ec89ecb3d945a2513da27a2caa7b2cba717462ddc5948aeb1a53485c6948fc89e6f1b3440991fe94173d945d1422b913a08aa43ad1c703ce091412082f1042108ae115887514160ec479b95072a2b1b046505507ad020cf279bcbf9177a227c79b549f9cd252ca79bd4c5022608ac5d58f3717b54f960f3980c9c3b18f470e51c783c24f9280bc5cd0f15282e44f8a0a92872bd44a18eae941721d45058bf9177a2da408990c911362fecb968bab16662d3c57a840908ce31b6036837118d93cde31886f728525f7276bc6992a29282eb96822b0ee2226c5b48bab17b62ef45fd8b4f0dee42046c3456b92324ddc17e856b112121d643a8bf893bf1a5cc324875913e2da45c081130456598c4ef889b1e6e541cbc38bfb202e2d3c5fa8b15061e527c5058a0910ea330c76b4f379136044c48b948b16d22e0444f978717f63fc48e389e7169e0c3c79b578783ce0ed49f251c788ae100c5068ac915ae12c4a1188e3059e1f748e3548b8d2e0edc46249df913e277c44d9663045660b45b48b8102265e1cb968bab16662fec5a7948b144a0db457a83a5261e1a5c1df809113b63a4419681c300be1e3407a8199249160b65b48b8113be226ca83cbfb17e62fd481287e12a0d277eb31822b113e277a910c8010f161e34b98922093bf044c44d94692e5a2da45d58b8116662d3cbc389df06da4c3c1d28af513b60244196805f305a60a2c32c3bf118960b648b8697118a0efc01080f30332064c411811f0f16002c6df58298d7a4e7cb9888170f155e6eb5a837715c151a648b86930c4e23143b1946903324e7c64b8823052a2242bcbc3fd061201b41c18586acc7226c4ff55c190021e2c3c6973103d20784aaa5579ae6254d6bea93990fb143565d38ba316ee2ed45948aeb08ae486486a8d3c9c2334a4340422b84562fe26d5c9170d2623146d594688457227411543a5861e54d2115cbe7175608ac1d28e112af25702864c91b0d2e4322abcc91b02261a4c44d88c517f60ec41dd971ca67b58b430d80409c232f9c5b48bab074a57041d2822b022638445fa8b81113e1fc4a118acf128a1a4c5a7949f162a0efc00d88c51c371d64abc85829c230e945fa8b81177a2bd43f8840311962b244f390d90d030c3c1bb8e1a8aa714cc2ff8578874b08ac340836b175638441d294f707620eec1de889d2e5a4c445b38b4d17762cc45798b95013610242a95311977a2ccc58a8af5267a2e5a708c89d113e2da43408bab06d62f9c5c08b4f177a114418786311c2231d457a83b7077e4c42708c40313ca279c6788a111c22226c5fd9663119536ae48b86271b5603b490a95798b0213c44785469922e189c3b18143273e067c01e803b28d24dee448888f100e2162340c68116d14cf63188d3f870e4dea340cd3f113e1a027c7c2fd048609140dd957903e2138414e8f8e8d0308ac0898917118a1a0444d86970d26007c3af8b1517562f9c5a78b9717f6119c285933c8ebf0bf412182450376084416482c7111e1d7c26f4d3f97ce08ac0898917118a1a4c3408bab177a2e5c2858d3ead6b0db41b88ae6ab9b2b3c4a29190ab832fd4c598bbc8457226c1158bf930a22b0c66195c0a0e32fec5de96570c6253bc330914720e1570644e8bfb113e60b2aa5c9a1261d54d698789e729e1277e1c189de9c57142c7155521a466423c56a536780b204e4045422b845624649b354b3912e525663f833ea9170c248f2422b84564d9e44e89ff96d22fe45fd965729f62e02115c22b07620eecb4e422b822608ac17e823726ce1ba211bc5d113fd08aeb4e811304561a7437485d10b86172435e888711220afc42c803d2d66047c00482368457044c11582fd0776372c9b3c149028613826e5cfaf0dd227fe2e4889084575a74089889f1e120ec444e88c529a208ac34c801d0d3a3ebc37493592b9a188c9b3469d886e552a115c89d07623c2434e95ff005a20142e196232aaa1f64416800913fe126c1fd8b6917f22fec6e58b4e8227044c364822aa27b2d845d18bb916f244f4576521397ce2e5c2859212a78b2cc43ef8b34a70b54d45804a5b8016548435e422b8456226c52d52b78d9a2a0c903829d11b5296e08986c3022608ac52d91838f3a5a7445a9169a3061b349034a5b82261b0c115889d14b53f6e270977302ca34da52dd8b11fb65cb4089822b256e084c3d387a317ea2da45d58bfb17ce2d3c5998bdb177a2e5c23386311b0e45a41268ad715b22b745c08a7d148e276c4f389a1153e25141fe836d20da4b6499a931b278a296a95bcfdb2d394a165238a291ae229bc32592850abd45a642d90cb121e42343ee964f204a) (ReplayFast.packedGroup 6 0x226c5fd889f0cc72da45a786632fb930963ca89190762221c40a8c25104527febda95491e591cbe07086eb21aa1a94b70889317b62eac5de8b6917022cccb318bf520aa2fec4ff923315ae2b5456d8add13ce35c44fa8a6f128a45e433093bb226213b444f8b4f013e47e45f3872f162a5634950893307fe254a8fcc769256224cc4a7898f07fe47e282acb330dd61c9c394804105465fac5ed8b8117f25d945648acd148e35c45378e43227244c4764873b0e7a0114303818520a9598e1b29662a823175ca0857eb91fa553c8b4964eadc303843758bab177a2da45c0863111362fec9198ad5113e5faa8c1cad71ae245e2397c3b501c21cbc8c181e7238e084411e93a70679527e72d89e90d014e4e6678cf1293e284286ac16717ed164e9f68e150b25059eb70816721aa2da438987110e2a1bacc6298b917562ef40208bfb17f210249c998cb17ea2894c6688cb1f221f743f88bf330be2f9cb98879d0f1563365648ac31ae2330c89c97dd01224b2ac65cbbd17561bac18d8eaf15ea214c86c539397f6246c18d869327262894c64c3bb0f4e2312c62c6c30e261bac5fd8b8129f62fe2c60c943008143560b390d52e4f1b0c5fc50d597562ef431890d516d15486462889f07814e4e75787a1248f1a4c31393771f1f00749fd4eaf923643240ce83bd0d2e618c3d1802127fe03ec07c80ab0082023417a847d272536761dd8f8f26ed250e48b87a10c4e36720dbc2f32e4d059eb7086eb0d4a5484449889517b62eac5de8b6902ce62e45c083fd11362fecc089233277e2b5c56a8d7113ea45e433083e307c213b48d991b1036e422a0b3cbbd17562f6c5b488930dd60c6c5fc889b2d3a250c9238eaf02ce2b245cb8a471ae2393c2a88660b1735ed4aa4964e9e3b223c78e8888aa435b843758bdb17562ef45b486310612548444d8bfb211e26844e18a6b15aa2b2466c9653317247a45fc58b9aa9236dcc5acbf31c5e2fd2a90cbbd175618c45b486eb1702226ca908bfab1673dd45cb58b19bca37bac32d13d09b9618e1de86992611614e6bd90089ecf2bfc72d8b5882cf1a6400d87a720821ccc0b881671ecd42be1b68e91065a0724857583790025afabe3cb8f07fa614abcdc90b0f2a3cdab93c7a311115b860708bf6aceb0bdc0f28f82accb2b547664d458c463512b29c06f0c914f5631993d492a320ec4a85579803655e2a00c009280131b61838c6cabdf1cdc01148d991b23fdaab1c4372ac556ee1d995eeab4718cc3584959861a25626e1c6c91b85562e48896091e4d4ece1c193b299ab179c66a4f8f923a3e3aa8bc11d2a2d55e634797c6a803562c0924e1b8e1250023aac7551c3555d6c1b90c8aae311dcc6848d991b256ea3e6c7cf0f995516017957480d30c6c03452b38ea24acaa9fc7272cc954f6a9e9168aa3b11dcc6d4f5d805e3d72a83c6432e4d528e18494a2a9e30c1ca7849598c6e2562930c3cd24c1410e01590429c1b213c70642af85ee0abaa7ac81b2ce94fae2e89570a7af189ca7a520d8712483254dc3cd15354ea6250979a8673241c19c53658b665b8260fc31b183d4c761cc8da8a5df00fcaa252858b664bba936c65727d5477e27993a8a27b0a7c9eb50d5861249b47574f838772531a703d1cd0a2109fe13f82871c0e1ce44334d2388aa05f46914f6590121e32764c6f919a305f439e46459002341a2b6d26d2c6d08ae3228b8681c308ac361889d113608ac2b6954901c2044ca628ec920a233445fa8b6917562f6c5de98112cae2e5c5f38f650c1e18c4b3c850b076e2b5c9428ada9ecb08ac2b695491136531444f8f6499a333440618bf5177a2da45d58bdb16666044b2b8b9717ce18c403496790c1e142c56b8a47145235c486e864b0abe456c7c1505190121e2cabc878c99a3227c6684ec98ada08ac764954f20a20edc54188d711a60cfc19e8079051e07748ef5051845615b4a62889b2a92227c5b48f65953659e47b28baa9d93226c115856d01c2044c76482eb2d393b26115856d2a922da45d58b81177a2cccbcb8af499a35cb47648a9b19a1281e404886f0f190bae175880920a21e32175c3bf0d32227c00d8f752a921b343678a8311ae234c175977130da281c2c184470fb13eeeb278a1091ab23547dd920699a33344b3c50b3ad3e2f0457c965521653d9656b8bbd1ae218c4b2b8f39b0162d3a2b6c22b0ada243c070889b02262a0c4698f65113e22747ed8b6917f64094b278f3915ae2eac5de8b4f0c620c3c4d04fdb83d21e327b2c89f04562a0c2b688d3121a243c070889b02263f6cb4e8a4f83ca1e322b6c22b0d86227c11581130d9a1b3c2b68cf923fd15b611586cd01c2226c0898a4f1eca0edc95b856d11893d967b28fdbae5a593c44e8bab17f640945b48f3915ae618c4d04a4f84561b34070889b149e4adc903965b1e5a2274b294a4f913603841158113149e3d96b9c8a8321960a6414e86cd19be0eecad18fdb0479293eb27889b113a293a668d6a515b9293eb968ec921aa2a6c89e86311422251c56a8a432cf2192457f806d1679038644d822b0226242c5278f37113e200c48588db15060a4462786c33162227414b8fcd0a9a2224423829b263a33447ba8699041e23142bf80e101d21f640e086b92f053346485880311b62a0c1488c4f263a0d94b9686c33162227414b8fcd0a9a)) (q (ReplayFast.packedGroup 6 0x47424e804107e644f4683433b823a00f49ac9517067650547db94d0aa2f047402e901b2a2d4d6603c80a900b94d4e454872f05d612e4bac889f06ca003c2d3935326b200f43189135044e2e9c5bb8b4517663edc6bb975f87f63a72bacc84704ce587a9acc5a705d612e41b288a90e5e4d4c01e82270dd63edc1fd842d2c4617344168a730a6619845288d7119e22b5c54ec8cd17122a745ab5353808212749ac802d1db112e644d84b8866f047421683370b3e017480d86bc9fcb5bac0f6829b2829233ec2d800e897324c4454872f05d612e413493532eb23f940e088cf113e083c16382c91e81233e5d587dd2cb60ed41fd834100be233abacc8a90e5e0bac49884b926a607640ee94432fc14d4e1348009085e4fbcb2e83f7022a203c24d94bf2fc112e6454872f05d6227cc5c975926a60cf41a183b726ce0fdc1f9826104ce127425c803d001e215c03e962300614d4e216842b0b3e12e4007811d28861af49a9985eaeb322a4397975903da5bac14e829b297e0fc2bacc8a90e5e0ed40f184b9001e510cbaf94d126a61cccc2f8fb70b3e10b2a68c11d29c61af41f4859f2eb112e6a2185a723ba5f5425c94d0b17310bcaa798b9318b22e419e58b9b0b207b414e94bf2b6d61660f18a82b07720547a14931913624c2935c02d0056209a467c8cf17f1405e0f0983a926322a439782eb24d624c43ca901703c239d464b5017af86405cbcd57c3805607a464b579b885a00c408a8eb6af0f10b49f3833f03d24d9c75b5017902a405ab17d39315a924c693588a90e5e0bac498957397f22fd45fd902517b638b4b178ad4a4d722a439782eb1262227c93587950c8a26d440092c30f1a07840f485cd1db210b40189589093a3edc007807d2a2d49ae17588a90e5e462c44f8b4f25223b64227951917b655cc5bb8baf176a2c2c57586f724d656b2ab9c63117022fec57a86f71ccd54661db9168a523202c2cf97d530be12e49fb86bd023a576a8c5c79d2f0d45a621693e7067e07a404080309ee71e6c7b94931a2d210bc4988a072316234c36686cf150621bc24d93e7023a50544608d0304b25f0c3c9518b885e0e7ca8c4d7b8f2202d43c642eb977a0bac5d58b3311362f6c5c0863111521cbc5fd8d7b23162fe46ef8ac31986342c69e82b52521462e416979b204a20243ea8261150535ee5fd8bdb231635ec5fc518b97f65e6c5fa90d90dee4efc318985908ba0c1c1b68ad715b62b7452389db13ce35c4537894526364ef41a9866127764cd404f8953231607f449984e31c9d555e1859094a5231bdc6ef929115922b0c5668a471ae2330c537906f22f235d47648f02a767116416c84b49c73183c71c53839eea2e8271cd3b510c92a7660796592aad28a64a4894f002e072c11149b58f2a48b24c1c11507f124c647e91be85d72ccc5f382eb17011cfe0c0873c85d72ef45d58931113638e49d98bdb17f61bdc9df82eb162a0b844c18a2914da2a744da93bb1c4220dc41a873e9453073c53e8a4722e1260e58a8bfb0dee4efc4c18ad714511cfe3fa885d0e7e315a514cbfb113e62f24dacad7153a0b8437b938711ce219472a845f0fea40da4c1c2e1039e0e043188a7d148e26d44ed8d7124e24e0c111866100ce01b400b894912964ac4ab984e30efd0bae5ed8bfb0dee4efc10982eb0c1e260c5368a9d15ae4eec3a0817d145220dc41a8c5705be1fd47104a2991ce12ac43249838a1618c453e8a47145235c467e864b0abe456c033801512924ac449581c919490bae5ed8bfb0dee2e5c4c18ad71c5e2fcc175929115e9260e5cb87a704261bdc3188d71130645e43308af5012214cc00d83bf0d32532400596a6a76724c45fa42eb8f4e0baa4c1ca471306276c9d957eb85b22182aadd55b11b538e65998931113638e45fc4d7b9bbe35ec716576580825d162479744a64b321cba280411c1b383408e9324ae8b046cc3c919980761ca491490dd8b4e089a706c84f04ce38342d387da9c732f6c4928bfb17562f9c5de965717022fd49488ddf0fe238e457a8ac9172e3dd48cc493191521cbc498890b2e8924c65998bf9177a2eac44d8bfb17ce18c442d8bdb1702377c5648ac3148e43746618d0b1c9e41bc69e850b08be24c2ae0c8e511c2113c416903caa970c1caa5551582fe0caaa76c3230ef9274618394ec92631bdc3188ddf15922b345238a6f20da393c49889d0984b1a4c3cd88c48e9b038438a8711113e0ec448d87130f2a5d9446295c10e9a1d2c61282f509be0b2c4474c2590b2127c612466381c21c54388889f13fe0ec448d87130dd6198c0208bab177a2fec5f38bf9169e2fd431887f12fba2b5c56a8d7119e2396c4658af507f6067427082bd09b5198e07087150e22227c38983b112361bac5d58bbd00822fec31895152c9e198aa8ac2f52566545427057d18d2e4ffab93d72716d15d963d089170d26189c46293db27f55c9e5c0972701c21c4c5fd86eb29f51cbe3978bf6a0eb0c3c83a5427999e33c4a138e4eadc3079cb31d1c729cd281e404886f26c2281aa73c24504820aec10849e3830a0ddc34089e326f947e635a8a8311a65f4286ac8ff29cd3cb60c2818300e11cbe86a80e10dd61cbc79698b916660ec45d58bbd17f2226c5fd9055199e33c472188cd00be0fec19f505595aa227cbee4f2d81c21bac5d58bbd0c62) (q (ReplayFast.packedGroup 6 0xeec3ce82f703ca432400f824498bf566448d8f872be20fc41468a5f2ce222f43c64985afb2317c3c54981877a067434b80f48c170ec4a5d9786849b2fe45fd824d204a2614b4f88c91d7e541c5d6424d97f209345fd902517ea2e5c3fb860b049509365fc8bfb169e2ef45d58bf5162a2ccc5cb8af517e6629c183806d0136004c3f0824d155e0334985841b083226040fd8c572eef330c798565b8f9a0bac361965b17f21b049cf95992eee11e423b8041089e52fcc5287dd105a3b9c5fd5777a73e616c7ad98b8a9430c1ca50565b85d61f3494886c5273e492413094bf21da1ae44fc47cd85d61b0cb2d889f30b22d3c5fc97770d824e7c13098cb264e1274a5f97e10f9a2ab2c65c2d527ba44f435c87d8b0b3227cb2d82eb0d86632cc2c800b023a538c35e849d0d8200fc2d5585985d61b0cb2d889f31960bac36086c5273e624cc2c8bfab12707a468f5859b0b2624ac65c2eb31961274bb196beb1974a4417594e305aa3b64c5f800f30f2045492485611bb962fe2d3939f227a43b2c5cc00f0b4e1b042988aad14e637642a558b5889e3b9ac2ccad519e22e04c28d2ab17f160860a984b2acb70bac361803d0236596c35e86c1273e4f74b98816507965f645a78bf92fc25ddeb649776afc352fc130913d07ed5f663c7829d0f155dde5fd88c91586330c5c0975fa04a3602b91d0dd0236538cc3c800ea1bb00ec01e90dcadc307a41a1565b82361224b15d1ab273d588660487f117e13a6674c88c8ac3f2fe41f883fb1c572eac5f38bf31c562e5ab05c3711d0556261088242aae70bccaadc2070485552608a9517afb20fdaa79c8e52ebe5052a76c891110e0afc17f5027a04e379c5bf88c91bbe409c3f38b30a9a300a450d8510a3cb0c1c8f253c590461e2a2e3c5810afe171c316535386a64304c105141b0a22fe2865c79d076a5b82838cbd917be2e4c93b8bdc85d722741754ff3860e27fa7f2d4f30d793b0656c8a9f17022fcc5fa8b150fbe395274ec36d06ea2c0273ed3c5166d38161b68e049bcb2d345a887df16a5023e0a2808e9b8f0c1c5994d139d022e5a527c6cf150633e45274cfb9d3a62f2226c29f0899319646498bf15852a7667d955a85d70bac5de49ff9cfa238a2b5cd4111990cee6898dec85d7226c1754337add60fc2175c33705d60ec4454872f08460cfc02f833b12322eac5ed8bfb2cae390c2b58ccf089e29ac88484da8c8b3fccb75433791360cdc175833b1b6e1914b278bab16662f9c5f98bf90fce53bc498c30721b1191619b82eb067636dc42d87b3113e2eac5ed8b3317ce2fec5fc8b4f0c620c1c95e89e514a229ac56a9179228e38b47ce8d3d06963e7c6ea433b86760bac1d888a90e5e108c19f805f066e27fc25ccbab17ce2fd45fc87f11bca390a19dc89b066e0cecb2784b92d922f6c5d58bf929de2a744648ac9158629f466198b5167a53b45f844b997b62eac17588a90e5e243c8658a830532582c19d8bfb0c621bdc25c83bd11b2113c7f28ad71ae23ce225cc90f08521364270844f02ee1bdc7608fe48677226c19b82eb2a922f6c5d58bf9113e18c45998be717ea2d3c18387f1257a23245288a6b15aa2b245239070866f0bac454872f2f6a12e47fa8423076207840f489310f2a227c48c951d066e3adcbcd811d102a1e2c28e800e866f07a40f08645136a200419b800f06760102498c89b05d65ed4454872f09723fd40f483b108460cfc4989572953b390c5218a4719862b2446498b52e4524c6948973c8ad71bdc4728c651c8512e644d82eb09725ed4454872f0ad62eac5ed8631113e1dc45fc8b3317f62fccb2b8b4f060e42047168f31107220ec4a8895f1592291c4d0914120de4a8a2b5c7950c8a26d440092c30f1a15ac9108a5f30761464acc94150082003c23c962a8ad724643ca82fd0ad6371c44844b9913612e417597b52ae512e644d8bab05d622a439792912b32227c3b88bdb16662fec5a79657060e4204b3c844f05a90d9635e81150dd10bae1758bbc866f1474ac48ed885d7226c49882eb09720d9419b889f17022f9c5fd8bf3169e2fe4b2b87e72a1d12e644d84b886270c4c49944b9866e24c417584b917b62a745fd96c9204a1bdc4708ad515b233c454f88c91712638c60344b9897222a439782eb085e00243678a8303ba126a25cc337126212e4b648bdb113e2fe44648ac319864d4a54ecbab17b6593c44f8a9d26a72fec37b98bc953b0ed43188a9d15a93f9637b8fe49b972f645ef8bdd0f0a2c4225cc8a90e5e0bac217833709720474a0a8eb7233a0a3cc6288da897322a439782eb085e0cdc49884b91756372c08a849b2dd607b49f7829d089e236c5ed88b91542017c9a986f717f54d4e7218a4319862fec7f2d02511cd372e75b83f7005e00acb758d1e897322a4397842f30b2596a19bc8a90e5e0bac25c8d0711360cda683c2692eb2587c422804102360fdcbbb842c953b4e4c5fc433785d612e41b2893111521cbc44f975929a24d4c08e8d071fca00f49ac951700fa2a7445c8337117a616c17f8dca953b5d64683803d023a4d64a8b807d00be4f9c19e802f15395346454872f05d612e4bac889f06ca0ed4b979353023a341c01e93590676545cb2d805f028a2a761fd9621105a2a745d38b77176a2d145d98e9d1aed2a767218a43148e330c5648a9c9a0f) (ReplayFast.packedGroup 6 0x1d6c3a9808d01e65482434d03d14e6003a2e2c917111e0bbc9cf4337822a1132138c1b7049a038417593d329fe09c42e2889f119e21a424e94e30d821b1421683371a3d21a643480b5007a152c42c8d070d8229cc216800f30b64e7a467c2eb01c209340db85c5113e53fc13888cf0c4a187c020842d02360fdc362939f2dd6098475e849a919f4f4c48b88cf1b361274a71860b111a1b04362939f1dd70a7468f4d9b922e00f435d81650ec61b04362939f0d2e230c75e8d1f03ba6382467cd070d825cdc216888d2eba233c17f45c585d60384a7f8271122e17146cd8871113e12740b288bb0ec5366e2e282eb01c209340db94ff113e12740b28d9b036e093407082eb29fe09c444f85c5093a05940b7803d0042189443b86c5273e1d4ca998ebd17562f9c04680f32621371e5dd8b7f166218c4aa54d9b85d6245c3b186970f9b1f345d545c585d603849e9824d036e53fc2e282bf17f201044228b9717562f9c285968b15023364b7f45c585d603849e9824d036e366c30582eb2e0a0bac48b888d2e6e489c22683f11f4e171400680410a9240526cdc2eb0d77046cb154271836e0384175891704e2227c35d849d007a046c6cd885921ba341c00786c1273e10b4c2d4d9bab9e189421683f72a1a0a4c9cf46bb85d6038448b8271291606dc12693d329c6182c35d82bf00823f344229227273e022c7ae46bb9f1a22242168ed91052489c14e849a84e306dc07082eb27a6245c35d9521113e09c424e803d02361af49cf87532b9e4dec42c87d1052e0fda429cb8108262cca35dc1b70042038417593d3122e1a5c44f8bf904e2113c24e803d032605bc07986c10d8a4e7c0468ebd30b63ebc1fd8297111220b4a3594c484e309c4305c60b05fd09c613882bf00823f349cf913d2b790afe01e972310b109c6ae78f8d0c3e578c9ee41b781c20bac48b87a313be007c15f87110e2a010417981b7076a2314121874b0592223a0dbc0e105d64f4c48b889f0f46277c15f86eb0e221c5402082f3003e09346cd844f264e586416181b71f1a08fc3ee829d006204541fb83fb0d7609c45bb8b4517662ca45058eea84e32d3c3a488531b8e09c45c04d9ba7a6245c6cd41f1853a07c26cdc2f30f46366c0db8f8d1e4246bc1fc8267244d0afe17580e1122e1e8c4ef801f057e0bcc86583b51fe60912865c0e1057e0bcc01d82eb122e1e8c4ef801f113e432c9939619261606da865c0e1057e0bac48b87a313be007c9e990caa61708fc8f2c29d273d432e17987a31b3606dc7c693dd1e430454018844d2239366e01d803f058a49941fc83f1047e04542b042bf85d6038448b87a313be227c9e982bf076a23146cd849d29c63c847f9c1e3273d366e01e939f0ea60be49bd42bf85d6038448b87a3113e4f4c15f849d00821b149cf82f91f9a0a4c22683f0857f0384175803d057e21646cd4f45910e223c14c939e9b37046c3d193d3122e1b149cf82f911122b4e149844d07ed0afe17580e12e6e0bac07082bf089e046c01e89170f46277c00f889f273e0be4130937b11120fdc3a9882d0536231411f836b03ea53145a78ff31665214e5bc8b2b23ca2bb23a4cbc517662cec6368afc857f046c48b87a313be227c9e9818fa9c602f40ba818f235d093617580e1122e1e5444f824d0e221c5415f885300821d245699327057a0b0c6a18889102e5872569cad3022a4d9c4118f5d006218946cd8d4295a70fcc1fc842d0572350a3a4c7150f2a245ca90874b0e924c9c4dac2bd111d214e15f82eb049a1c54388889f01c21e5448b948b00821d2499382bd0e8a223a3a4d3d30e92045464b8561294d1d2636291ae857f0bac12687150e220afc07046bb976a2f1c5ac8b3d10a62bfa138d38b15e9093644f80e10f2a0bac48b824d04e200fc24e86c5273e208c7e6860b851a635a138c2eb01c20934138889f0c161aec36086c5273e3af4c4946bb8d761e549e9891700825484c1481151046325c2b08a5f07e21d4cae946bb80421e549e989170d2e522cc1481152c2e3dbc64b80f30ac2297c1f89327093a0af43ad888e8c170bac15fc795122e277c00f804105e6350c36282f30f2a208c01881b703ca499411f4271936a2004bae8dbe849b1e54175811b3051038617588a9049a059cb938b33113e198c17588a902ce5c9c59983b11236038438a87110dd65ed4be8801f2976432c5d582bf17f64094a7f8bf904e21aec1679671089e182c47446bb97f640945fa929915b22a7cc6a427197f64094371820d07f610d41388749059e0b3422788e915aa33c435d474997f640945fa98d31e890afe3a48ad3057e0af4b5f84e10336492215fc4db09b2066c15f82b924921f52569c49f10ae2b4c26c4749994210d42cf880b2aa90936175824d0e221c54985891b0e921b049cf80411a2f0bb468b57d1a1920ef40ce869727fe1e7401057cf877a0674be85787827e1382b2dc91b077a5fe2985c2eb049a1c5438886eb0d6e1b0c9cf804117f22fec9858cfb07f6545a985c8f92355317e13092490fb11f369888be68f5b243454e460b95ae35c45de86311e71093617586c30f9a246cb2d824d17565b245fd8bf90d8256644648ac3198658cc2278f8707e21eb4b758be721923fd4988424dacb60bac3e686c3113e1b049cf930b00425f3c305930b113e317c227824ca617)))) (q (q (ReplayFast.packedGroup 6 0x2ccc5c08c3908262b244ed8e91313a2f9a3a4c7dd2d7d0cde24e803d10ae4e7c1308d4d11922ccc5c08ac9060e3a742098a4713b62abc1958e4f02fe2f9a0f7c89f011e113c17586c318ce0cdc42981ee857f023c22782eb0d862fe45fd8303057d0cde5da8bc717162d6459e8aff082631b2181d763049b52fc9cf41db8d26006c1df98a3093a00fc0ed418f97f65b248128bf911c62b5456c8cf1153e232c5c08413270a2cda047c89f011e0bac3618b4f17562fec5de8631031e593c126987d057f58ccba58ad4849b2e2459d975f036f0c1c82e418f97f606dc0c78267113e442c0f7cbbd169e2eac57a987d18da2cca0dbc18f007600fc44f808f01c20bac0db8bab169e076c5fc8bfb30fa2ef431881ef04ce1b04c6541db8d261e9c00d89df077e4fec3b093fe836f1b0c175418f85d603840db86c3113e023c0ed86e3031e010438894e303e6003c12683f104ba4e7a126d6c92c9e2d3c1fd824d226a303c4e88b3c849b2d3c812824d30fa51aa126cb8908ba1d220f9c61b0a7e400c63741db85d61b0c18180410e221694a7181db001e3d6cc3c833727d1076e17598bf0d820b520dbc89f011e038417586c317562d3c0db820f17f22fecc3e8bbd0c62076c0f7d64f2d924094b198ad715b25d344d08a9f060e4e120edc3050606010438894e303b63d6c13481f30381076e30d8711001e07bc29f8fcb317e4e7c41682610542238c3ee8d7c836f0bac3d3801b0eaa277a047c2eb01c21a4c3cd81b7011e0074a9081db007e1d649fd41db811e06dc17586c301c21e6c0ed889f041e063c020871129c609320edc2eb0d860afa047c1b705d603843cd889f0ea200ec05f81db023a0174047951683b700ec01f875f001e080c0ed96cc8ebf1464bec939e8ea72de45a0933f15cd1d4607082eb113e06dc361879b057e063c020871129c61d443af81db24d61d4c3c78f690a46622c018475f9e2a1d423a9d26b08991d46ba88c36831f1b0c38a811b031d0afe18182bf00810c0e38a9722836f0bac36180e10f3606dc1818751023a58aa3a8c75104c60fc41fc81f3022a11343c64751aea243d2181c79b113e1b0c35d820f00821c44a71824d0d864a4402082d50e221694c5f913d29c6576a15fc5a50d8a317c9cf424d857e0c0c3a685190a461e24126800e8e9b529c3c74303a94e1e3215fc2bf0f1e1e2c9358560857f1464291800f03e61e34126d88b104d07ce52f89830ac106de44f879b05d61a4c00d89df077e24340db803b27fe1d44a7180c12d4d06de181821103b63da49d3824481c30bac45480e1036e059cb938b330e9a198a0dbc2eb01c2245c0db824d1fea108c1d8833f057e11d43a9875f003e4d9c1fb96eb0f4607ca3afd0c92cb61e8c0104753ad023fd215fc423187e136c0ce9366849b06dc07082eb057e11e423a8477049a1d7c0108a80849b0bac48b8795008209342e28fcc84e3187c13842bf81c206dc15f875305d61d7c01f803b1d5e1f3243bc24705991d4e17a82eb122e1e543a98d43058a56641f842bf81c20bac9e981b7122e347c4168d9b0ebe008444f8bf910ee53fc15f8041108a38ac43986c12b3213641b58d9d07e2091c5d5964f1b8e2a1cbb087c49c57038417593d31a3e06dc6cd89170ebe227c010887729fe0afc02088452c9e2fe4416824d1f9a1f7489e84d906d636747158a870f8a091c1f84e2b9b8e2eaa6ced8cf17d1366e1758917113e1e54864801f03e6488442c824d1a863f34acc8f851045347e07082eb036e1d4c3af8021113e2a063e68877aaea1c54be7475f922e1e8c6ce89df003d1d4e1758917113e1e54864801f03e609c431295990b8a529c86845c5902e4e7a138c88f049b0bec9cf41f3922e0eec3af9376836f038417593d3049a09c40db8847058a0b2cb0f41b785d6038448b824d036e07cc13882a327a6171422782bd05861d4cbac8d1f0c4a21dc216961d04ea591c0e18bf917f6593c5f38b971756329453c8a8118ee330c66c8acb11ca2ef45c08d190c621c2ca23927518ad347e07082eb27a609c40f9824d036e245c2e297592ba6489c161913d282a479424d47539f1a2224216961d282a00ac77545c590d20fec3a985c490d30fcc1f88115023a5bac24d45c59c562fe20f9c271036e038417593d3049a07cc4168847113e2fe45fd8b971756347c56b988083e709c40db80e105d64f4c12685c50dd621a422782c705862fe45fd88e515ae2b5453e8cf103e62eac6cd8dc79a3e2e5a6cdc03b007e3f5c62794f3001d07ce01f854b0fba232c1fd96d3282a07cc5cb968b175507ce360853103e5341e7b088e4919f099c7a048698b8a1bac13881b701c20bac9e9824d0ea6227c5fc8bfb172e2eacc5e8d1f15ad1d4e13387d513063eba2e2c271036e038417593d3049a245c2e28869090e0b0c5fc875310ee2d3c3ea8b9717562f9c68f88cf17021f9cb3e4753aba61f74b9b8b971756347c3a948698b8a09c401f854b036e038417593d3049a538c68396d710d22fe45cb8bab1a3e2b248134d1f94fa5a2c5f34d07922e4e7c12c82ef111a44f41f845c584e206dc01080e105d64f4c1268917113e2fe42e282bd11121f745a79737172e2eac467d64f1b8e142cb47875397022b24ad241f3807600fc5398807001e07ccb6645c585d6171444f803b27a6245ca7180c10d8a) (ReplayFast.packedGroup 6 0x17a4445828d052e5052700c89b045e1824a7188a31dea372428f9221001d37663648e0109163762700c6c917022154abf860929c6228c60a88af1566380467887830a3e2fe4599800f1872077c759485591361b24363957f10aa08bc914848b22ba10b49488dc91c621e4a948d60d115e5b1c1b59236a497007c11f5247aa862fca8aec89b045e4572914c89b045e228c8ae842d1eba0fc40428259051e0a3412e801f281a3a328aecc15115e5f647004855913655fc36486c712522e0442a848b1bb210b488c8c192d1250fc3ee964ca2335b2488c4dd9982a561c45748558c1223eca7188a322ba10b41f8825904ba376442a515d982a22bc5598cf130a13f2e5c08b3315462da2654c9611951368e5c48b5716762dc42288b891f9645746d1522183be1e328f2c3fb2db92e765cb8bdb1d0a2fd2540c17d2769182644d8bf7173a226c11787130e4e1ca48d78b9d113608bc38987270d8e18a4abf82750d961b2439186eb18e20a8c42582ef1502222c41186091155474e042834495031c4c393884b091a2a028d7c0411096241c17a8f1c9deb305477a500385f2091414e888a9a3b01041318c63990e0fc25cec89b0e261bac5ce957f0d8e1b245fb91772006228c5a7919918c6195c68e8ca12dc134765998d1d2f15318ebec8c630f6146665c08c2323232acc6789526a2ef1c9c3948f610081452e1d9956ea2172e04aaf8bf8a1bb2ccc5fc837330011026599840917f12e7638986eb11361b245ce50d397de2cec95d8b1ca19704647f2505d970e27245aa5057978a2e243408b568c132acc55d8cf114de5cec1f58be3178a2e2439e873b1d92060c30490d2a02b276467883eb2db22fba530ca6116b62d9c582948316452e76b649015173a2f84602924b181540564558ab319e22324801cc0717c63a145cf4ff38fbe52a27e5cb7115462e227c7c07f1d793e16b698f219e42379c59a4f69919a2d5c5f78b3b296a33a27b0c48d20ad3c866f391d29dc306447704eeb97fe2fb43f38c0a9db32fbcb6997cc950355fc36386b704b20bbc3148a8107e90d8e56789db06c62514b348b5a8b5755642d58fe5005a537a760c18309653af6ba7842b051e0fda616cc07185a2e12757c00b023a48a405f865300b93a46247811b0ea1350618384131a8136766ce93fe9bbb1b246ee80889c5747542e34e1187022b7a6eed05729c5366e6cd8e0d1b8f01046d5c84d2aa136760a181a29b3700f48cc4d419a8230e2636cc6d2845358e03d86589a5351c432c4135826a1a02616caf916a62f7c5e08b6d1c2246421b1d72d15922b3c4ed8945185a0d8a68fcb7117122f8c5ab8afd167634a45e24c6fa27a0a746b1466d853a19b2636d6a5159d319e4ed91c8985b104c1954ad9ab8a2a823a9c75316ed2a1e35e813d0b4118b62e4862c950344f444549d193ce3812298c5cd0a6126d65c4845d16ad260e5988bbb169a3f24579486981da007219bc337175d209e2858b8f1bde2ba23e6c261100e1f523d6cb9b105e2e623b0d14b17e11d6608e87588ebf09741fb4759aeea3af23a8c0bd034a05d23a6cb8f17262e6c7178b988cc737b459545c596620c1c5a64337905e2eb2181d17717c90afe5c18ff11b39059e44d8166849b5e4432441ef8f4e0efca0d41db922e1e8c4ef418f8be215e20b3c89d011d0386a508af4811f0bac45480e1011e059cb938b3312360ec46128662811f0bac0708693011e076c98498630f42189c1d892470e2253dcb16818e83b70bac047891b01c21a4cc6481db1fea108c1d8951d2b863094270833f2dd606749b383f683b70bac047891b0d86038434981db08f211dc12680410e22186c3b1939f033a07bc3ee94bf2d9107be0f78b32849b11dc48d8693184a54b423b84792679076e175808f123603840ed87110e2a010412682bf117a55c43609598857f246c34998c921923e3a126c6210e9e566468b9549006107ce15c83f083b7023c17580e111b2076c12688210dc6538c360959927ba0fc408d81151eda00c461698b7001e07cc020424d85d6023c360969083df2eac5fc8bbd31622bd20edc2eb011e03840c7c69312361e6cc6486c12b324f743a683f1022a146452f80312be23772047c2eb01c21a4c04789170f42189c44f818f03b61c540b28762831f0bac070808f0f42063c3d094690e221c542e298c083b74c9c4da849c831f36ac36098e6811f023c0c781db089e07bc1268bfb17ce40947609632849b023c0ed81ef01c20bac361824d24d60afc216882731260a4ca0a42bf8d820baa126c79b066d07be17587ad06060934360842d105600acc2d8eea83b7063c04782eb03b6063c04782eb01c21a4c3cd86c303de0cdc3a486210a46160c15f801c8e9310b4ade8826866f1e343c581e103d2148cbcd42bf85d61b04a8c41efa5223b620edc8690d8210b20c7c08f05d6038434987a7113e0ed4462918b121a2eac0c7844f03b62fe45fd964f177a58cc318962e83b709340ed82cb057a0b1c161823d0fb6078c2cf882a83b7127408d97e1273d063e04782eb01c2227c0c781db17f61e9c34983b5118a24348c596c930fa35f4b1941db85d61b0476c418f8d261e9c1da88c5121a2fe2047c0e105d6023c227889f057e07bc0ed83370d86063a19bc2eb01c2023c44f81ef03b60afc3d68b4f17562fe45de83370e92)) (q (ReplayFast.packedGroup 6 0x3be638807b091603bc3cb8dd881df01ec425889b0d9655fc177822f0452241c2418889227a136426e902b01de039432c4229891601ec44d822f0e4655fc3648f6117ee0bbc42588a31b5627241e296c70a922acc0fa8cf104520fac2278d1e9b57440c80a8ab2985b55e41e180f493933054b96868f0cb2017c6168bef2da62722616c40911e52726598856b17dd23ce5f98bf90fce48a23a8c68115f51526b638ab3156231146789027235d08a611e8f6d059902de2e28ed880f71afc03d848b113645dc2928521267a23cc114807f0d9240ec08987511392152401e81192afe4d6402e8651016e38ac966801c8a93010442685492afd272624591770a4a148499e822900f61b249b68751a6fa20aa114c89b091645dc29288f3267a148428b807b1b561b247eb82291b8e5d14007957f114600ac12f81dd114223d4b549491293a1d4461680fd1b362dbc5f68c0b16aa2e1c3f889c89b8f45dc99e8fd71b8e01ea114d177267a23cc7eb807b0916145c3648dab00825d14007957f1142044c015825f03ba318419e834303825aa432a82291c553f5e03d848b0a2e14843648dab0a4a00ec427800f1fae31bc415537d853e0a74747536daf8255fa99ec48b22ee149403d86c911365f1481dce0d20754c464568ab3156229ec622877b06aa2d32966c07f03c6627c747979507f64b344558be116de302c57d8b55170e573446652cd95662ac46788c45119a606482bd05716e145de47986c92afe226c8bb81132fb2609a8bbc6c900f638348bb52918d1e358a8d7cbc515fa2cec5ab838b3175466e01e85a529c945de03d903b9b565d92479c8f300f53fa65fc8b33259a2da27c7d7b32a5e2b824f1cbe116de2e1c5aa8bc313c62bea03dc6bf11362fdc245807b0a4a1b248d7407b80f645dc8cd81131bb35f64abf4c8b83ca08f261bc5f109ea3f92119c3b91fd101ee8bb807b04664db4abf842b2616318c9888040860b07843c8423380f6122c11985170a4255fc32b94d8846701ec245835f0d922084abf86c7261608cc61b811d1f1d08ce2158c6304ba077402083f105424f9cba7847b060a08cc3298235298530de03d957f0856318c985848b186e0102631c48d223901ee44d88a317ee45dc948848b0a4a55fc631865919164c4408e807b0d7a534c2f885790af61e7c00e4c8b89164a442928c630cb2017c81d8c8b0fba5e14a9c8373060e1e440e18cda9917318c948848b207655fc7fd930b0f3e41346438ab319e223441fd8c8b07e1318e8bb929109161494364957f1d5e4c446ec87dd1a8e1e443cf8a5f0536318a757c48b0cf61a3c0048eaea62300fc2458525186e5f640ef825d0f3e5aa2985c48f023646aa92fc18506ee4df28bbd25f09164a44292957f0d9245dc0f4951f0f2145de8bb86c92f2510262048b68a523466c92fc89b17ed32668838c99250946be27c91af1b1d34762168d1ca45322b45598cf111a22fe2902c5dd250946beb648a7b19e22324b55519b8d9244628aece4117cd449e2db873aa21730043b28bee94c333c453044cd899a134c9ff50338f1a222c15c9398950f120c42788fa8917226c5fb86bf0915152689d803f0b4a2a1c00787d700fe4e64b08448b89161524421889b045e40cc01e86cb2afe1b1c7d7862922ba1f52819c48b0a9254fc2a4848b0d9655fc7d780412f82122a5cec1e9224d24a670685599b561b24bb24549914222ac55c8ab11ade311454f8ab319e2122c5ce91af221624a42a4903b0082052c08986c9172e2f6c5fa8b69177a183c92a925b24a2497c8198efb105a466c42f88650ab22c543fb853705ae315a819cb6917b6052c4518d9b169e0c3c7dc8ca12d0e2bd404d837f20fa256c29b9032a21724a43648b9d0226228c8854549973a122c2d28a870d8e15243179752a2172fd45998b6917f210245a78ce906e63aec0e187dd0fe21e345f34d9b96d2442c5a74929891655fc364892908f610947ad8d9a92531b248d7889b1252122c3649205109a5d92902c48b173a23ec2479551008146be245957f2f821f746ecc8ab156633c436490a8973b226c5fb8dd911361c4c3948727173a08bc8d75199920642825cec7130dd62e728c8c7d722bb0a344454dd9913637645fb4eb3a4a24d44a954dd98d92122c6ec8ead96d2442ca3b4dd99c1a31c2245c6bf0915364686e8bf48917226c2458bf68e93241c19c860988f623ec42496e2891722843a486c71b223284364848b0c12044cabf8dd90672241c17d982d0fba0a74b9f8ead10920104242989509b13ab6483888f1e3a623c2f494e49bb32fe46eb87dd1fb65b226c8c7490c12122c08986c90d8e376481d8d911c61394617c81e3048938c6abf97c307d538062ff8e509bb32e048cc9191169e22bcabd885587222bd23a4c6c90916182408986c72afe1d24b9a890705f62fe4756982c8e931b24bc9848b91361b24363957f0c12122c23d84251bb221543a48f5d07e2195c14794910f6222ac3c9960c90ab226c304957f0d8e122c6ec86c9114621526ecc47b045e241c17d88fb109218a4af8889090ab2d3c5fc8b3306e659b4457448b8d8e55fc365889b10aa194432b8dd9085a3d7475e974f067e123c245961703c6068c01092049bb3215444d86c90d8e55fc3048dd9045e38042458ef51b92147c910800f14b704743ac8a5b0d7a) (q (ReplayFast.packedGroup 6 0x2d4245805b06be03be4508257026902d6245805b06be1b1cabf889b00f608bc364842d11464c2c63188a101de010442480b481df372461740b5885a318c020861d016a5d3c3368295111502d602f86530b060074bc082f906d6222c3ee80b52d8e2ffc5f08bed18162f0c5c38afb16aa379c4c4925e816b2acc55d8cf1130e232464f405b80ba226c245807b045e1b2402d85250a2e148405a8339120e228c05b80dd0d7a55fc17d8daf00820ca40c796df001e137c26e836b114209bc14d96a903820ee40fa822917fe2ce45f68c0b17862bec5aa96ad01362794a3d40dd920e5bf4783861d1b5e221c17d8828816f1d2403d40b5816a122c02d852501ba016c32886cb016a195c24585170a4a017444d807b045e1b244518203003602dc01e861d074a5f2c2c040b79fca16ac1d28161275502d602d805d00f602d4b7e884b1092089a05ac48b00b6148429284f9113601ec364805d045e228c365957f0cae047c05b83a5114203bc22780b52c6103be451889b078a122c290811f2afe145c292807b045e1b24a7191ab0d72075c020861d0bfa158c80180ee83af0f1400781d701dd02de451807b0d922284b0b80c115a6296a05ad64f182a5b1c5598ab1157629ec622898713065ee4817900f282e2cd424a83231e1d016e44d807b045e1b2402d80b7016a241c10488492afe0bec0208485045e2fdc114cbf911562acc55d8cf114de2324466979d0fba0fec4488fa309b9082603d89070916623cabf82fb1b5e010205ac89b00f608bcabf97d90169063e8658040816b02d405b80dd914603720accbe116722dbc6058b8715f65c949a8921681bb1b2444d86a52e5a22842a482290922095c023812b02b204245ff8be116722dbc5f68c0b17862e1c5aa898d0eca1bd4231856d0cba3bc205ad57f113601ec11797d91146122c34780b700b6017444d807b045e1b2405a803d0406082400d80dc823b30dc35e40dd80f655fc44d86c9016e080c17c805b00ba08bc450854d001a13d432c82110d7a017c12180fd01ba0dac6d18df107d502d6245868f00f6010405a929129c902de02d805d00f6047405b89070c11047644d807b091608bc6e48d46816f016c02e889b00f608bc05b86cb1146228408e818f10923a44020418f9136122c03d822f00ba228c08e80b70d8e016c364811f031d047603d86c909163abc08e418f878a55fc365822f008203bc0c7808881df2fdcb638ab319e203bc7c28bf8831f187417c90031116159c226829322fe17f205bc05d1136122c03d822f0d1e1b1c08e811f016d04763ac811d016a1af205bc07b0916226c117805b11461b2c36480b6823f046c24793dc816f1a3c0d180410c3a160c00d80b711420f0c02f80c101e902de06e8c15115e2acc67889d9016e3c845fc40b58c3a063a02dc89b00f61b2402e848b045e00fc01d83390d9655fc05a88a3023e002c02d8fe501fa5acc1d288a10a92208c3c981c303ca5df45fc963706c62b222a4c2570a910e960d1868f1859047e05a86cb0076017444d807b045e53944c2889b091601ec117803b00ba02d4a7286cb023e30dc45183390d92080c10488a104ae2dbc6058eeb170e2d542288c6c84af5b1c5598ab119e23114c0c83eb20ad08263478eee840736ac5fb40b580f655fc17786cb00ba0ce4425889b091608bc364848d11465f6463183fb227a158444585ff016a0f146ee8577048a03bc5f08b3918163bac5c38e9315f503beb638ab319e23da205ac68f0cb2017c05a80dd9672302c7758b8716aa307c6a040b5982a22bc55989d911e602da02ec0b500ba01fc44d807b0e4e1ca4020884b045e55fc177866d11da222202ec0ef00f61c9c39480b50082212c44d822f0d9655fc35b865705de080c4838483111244f426e84d900ba037481542039136122c3938729008203bc4518f610a4a1c8c37586c909221b2c934807b0d921c9c39480411ec255fc17780ef0cae1944245852509f2212c391889b045e593c4518203012223b447b888f111215bc3ee829327fe0b341b581f504122ce45b78c0b170e0e945aa4209ae5a4c42101c52100620bbc29293ab01ea55e42b9856f06d6222cb2787dd17ee434c4568a61156503be05a807b0916080c3cb80ef00fe55fc3368c2e840701ec3938729016a0104425848b11361b2cabf82ef0406241c241822f111244f426e92912055080e3938729016a01047b087230dd61b24245889b25221d4205ac7290e4e010424589c90a42145c29282030e521c9c39186eb00f61b2444d884b001e347432b86cb2afe0bbc0ee82570cda328c10480b5111649a47fe856f275612424e4c7290e4e27240204c2f83d21e4a4e4d89900f6122c4e489e390463b3a4e4c20331321ca4245835f03421c8c44d86eb00f61b24abf82ef1ec21d444838483086a13723a8c8a30923124409acb6f18162f0c5c38b5515f604d41f54491b1de5b1a114c9e32d8e373c5598abb19e2261c1f58c9e84071ca43938041091603bc28b8525113601ec36487231096003c365957f0d6e195c177825704121244101890709066284117964f11121f745fb904d185e434a101d26904520f140eb901513ca2accb638b6f17862e1c3a88b5483af0bbc3d2820303ae08f2248c48d31c908262488209059915265b78c0b1dd64172114c68f1ffa03d49d5801b0785) (ReplayFast.packedGroup 6 0x40dc3ea8465029a091c1f342ef82fe02dc706872300b61cbc09a93cb0dd62f6c25082a317f222ac114cab315622aec6928ccf1ade29bc7998e43137e44e439d873d0bae08a215fc90705ea08bc444888f0fba17fc15f413580b61c8c05b8e0d0e5e04d4756426fa62a2d3a09ac0b727ea05fc4518134836720249b08f64826b2e0409a8bf50e462ef402d8723016e38343978b6917b622ac55d8a6f0dd644c45588d6f22722acc55e8945188a27641518b4f06f211441879045013e02840a08b3323f2553a0a0c3fd266a43340d985391e2104d602d86eb0e4602dc706872f11562ac46b789bf177902de02d816717ee1c8c5de813509061bac05b8db71096241c17a822f1f1a222444787dd0bfe05041b5826f115d050626c84df2b32328414f8141089509be5fc826f17b50afe455826f95662aec6788a6f11961d041fd90ea816f02dc132425797e622ac5598cf11d7e2fe20bed6f516d902de0bf88ab0c622acc09a88a3016e3fbcb278ac4816f120c05b413580b6059c3918bbd0e46016c0be872f026a5e62114c14f018a483a09ac72300b605f4397813521aa228c60a88af00b604d4117817d11fe43545d58631044f2acc5998b6906123cdc7dd417d97ee1c8c5de813504ae05f4117826f2a6e1ca4393983b2f863474bcd417d80b61c8c09a822921aa05f4bcc872e82fb2fdc09a822921aa1c8c15186eb044e2ee45bc8b8f178a22ac5598abb19e229bc466873d082a05f4301422782fe08a424683cd00b604d486a831b0e4608bc42d87290dd654dc15f88af06d652bc24682c10572228cb638ccb044d0afe5598ab1157634946678cf11ade29bc5f98bdb137e2fe47278f33119a232439d91271e2e1fbca08958484531c8c02d82bf0e5e5cd415f8135045e212c39388ff1e3a0bcc4518f3704510afe5fb82570e4609bc5958b7905de4e92137c26f115e228c60a426f826a09bc02d8257175608bc15f8ab285df2cac5bc893d17890afea138bf884df2fdc12b88a31de9095e24680b684573c5c4df422980b608a412b87230dd65cb41e1826f057e08ac5f68b3116fe5c5c579422baefa1d9411583291c7a0bbc5aa4329af8e2caa177c6311c7a366457d426f80421c8c02d869b0e52367212bcb6f16d62d9c5ae97090eca3912114cbb116ee2d7c5d48b29214a2c2a113c0210d364ffc0d1813702820fca09ac05b02ce04d2104cadf293e2c0a101d0371df104d65fb8723026a2ef20ebcebf1789063e0f38b4f06f222bc5588d6f1e720ecc00d9662826b2fcc5fa88a30e4605fc37588ab156235bc55d8a6f15722a7c0eb81350546063c5a7854f11562aec5378ab11ade2ae454f863106362f6c5c08f392262080c30388312136219458a82cf03ce1e7c1d994c6840718c44558ab11ade199404f80a11cb626fc618895f12da2884038853b22d636520c7c631137e19945c08bdb169e02848988b9721e214dc0c787e518ad075e3918bbd17e62f9c02d88ab17562acc318964f03ae228c56241d7891a5ab405b8bf8831f183c29b8e2115021d0209acbf717ea1c8c5de813500b62eac5ed86eb11562acc5588ccf13ea35bc4df8b33243e2fcc3758d6f22721a943188b81306a2da41fe8d2306125d5cbcb8cb109da1db4033892f126625e44c780a3236211447e5413596662fcc02d87230d4a1bac09a8b8111562acc678987f17f223b48df417f80b62eaa0acc2cf10ed04d608f8bf516662fcc4558ab12c9e2eac09a8bbb1fd62d9a09ac8ab1566276453d8ab128e6383c09a8b6116f205fc184838521f104d6318975716d1047e1518bf501bb2ccc5f98bab17ce2ef404ed473039222ac5598a7b0fbe38544288e0f079a2ac46b78a85199e26fc89c817f243e199c4a7809d137228b48a282531062037208cc8312135043e5ee8bd9165e3b2c58840dd8f8e481480540b795061adc64440b5a0e22e9a03dcba71c862ee202dc6bf00f6016c421889b045e1b2cabf8faf016a241c05b40b5aafe01ec02d88430d963ebc89d9779016a1b2406e810f001e11243ea93991d1d043e02d80b50ab10376abf807b00b6210c3658faf22765de444d86c70d9224a406e800f021e047c5c38b6f114604645aa845102b1047e4518c151a01046605494c081bb016c44d848b00f608bc05a88432afe1b2c7d780410c3a16948c840b580f6016c36386cb016902de17d8888816b3ebcc02405d89ba039426c405b80f61b24245889b045e017402d80b50672241c08c85250a2e148405b8ca101ba1af4abf82fb1b5e063c194975509b9046602e807b016a241c19c805b1136122c11786c906be55fc17d84351b5e010424284dd09b205dc0b0836b075a5f6435e801d186e15f42ff811917fe2f845f68c0b0e865ab45354119915e2aec537874317b503be9c884dc816b228c02d957f0d8e122c05a85170cae536444d86c90a4a03bc02e805b2afe1b1c24580b50a2e195ca6c889b00f61b24328822f02325bf442588490d7a55641948ac106d62fe48e08e308233016cabf848b016a195c44d807b045e046430e866d30c2222a08cc05d00b655fc363848b016a145c32b94d9113601ec1178fe5023e00ec08c8161001e51fc0ee977f04de0d0a08fc5170b56195cabf86cb034601049d5866d05de15bc44540b5aafe1b2c02d889b00f608bc05a8823185d02d6451889b0d92))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ac43b5876d19e231146b788cd11924954177840b0fda09ba210c8af0787502c559435f968e0dcc59543298c6222bc7388ab319e23afcbd188c916a60c1c8b0806f0fda1fbc71e89530ed64a8a06ec37301b909be4a9894f126615dc04f907c83ff2fdc45181fe84af079c3c941ff977a001c04e8bf5045e05fc137825716ae2d046fb8b21284e2acc45796c7229607fa12bc007013a2fd4117817f170209bc5fc8379115e509c559409d84ae001e02d809d1fde228c194872f000e36dc0bed64f02fa363a003cbbd00b6047c04e8fef1206216cafb83290e5e22ac02085d3156235bc55986a517562f6c0038b688653240c23d842911b657c4541422780be5be2003ca8514f62fcc3188be71f76383c93b8317062a141449780071266287c51b853b0b2626fc41986f912bd0276451809c831f0a3c136409d813a2fda08cc1e707660cf204ecbbd013a04645a780b7022605fc3188bf5170223fc86a8379044e22ba08cc09d2ca22fd204ecbf300b602dc04e8113177a2eac5ed88ab1566333c55e8945156235bc6228ab9153e27d43188b6917022d3c08c97b1061e0de41779045006e20cc16c93b303f64b642f18fbb10ca1ce458a835f1666063c5cb409d813a2ef2101c2df0fca218204ec09d040610bc60c805b175622cc5598ccf249a54f2101c09d1702016c42d8bab2c9e10bc1018379182e3794a378b4c840718c45f394730386511499d409d970230544578ab9156202740bf8bdb1ade2acc6678771153e047c33985d304060ca459988af1566333c55e894515722a7c2e98ab11ade31144ec8b4f25b218c41778307277a0d7c17993350fc631549da80291862219425a8a1b03fa1ce470b916b1c0d0ca63188b4f0652594c59943298c620bbc22c8c3105e61f8c6bc42f390c2217c96d93b48407047c60a88af1566333c55c8a9f1562311404e817f17b619cc2e989d910662ccc5a783072636487c1e18203162a0bcc1948b9685e722bc5598ccf243e2ac4622931b157629bc55c8a2b233e0bcc9da984521e2197c8dd4203a1ca080a179c54f05e6467a1e1c7b51c790bce16f84ab092903761838e3c813b016c5d58b8100b630543528bdb118e047c33985d3013a0bcc5f38c15115e2ae454f87df10c20b641e180dc85e70ad4179409d97ce22bc55e89451566333c96c8a7b079a51cc70a8573266600cc37c809d084119ce02086098236123c36693dc8bc70c241fe913715464604bab8cb1008e0b643b5876d186916ae3f282dd10c115de4ad892b013e178a2b9c8af157a2514a399333156629ec70a8ab11ade2ae454f8ccf0c624b642b98c55106627b461845738fbe3fcc9b188608adb2dac2288b508acf19cc5a6444988922daa2acc1c30a93017c99d45398a16365229bc50718ad12564558c1315662aec55e8ccf14de25143a193b30c1e40dc5c7921f164d047e02d8167023d12461be8b1486c7111ca6983632a4a15e2232cb65169611445be444996ba49dc5b341d7977e2f044558cf303ad047e08f83eb91422ef208fcbf700b602dc08f83eb1756112408984648917509c6c7446597f2509c559963e889b55bc58a4449816e0fac08f8449023e607a224c3391d590fae02d811f007e02dc706848d07d608bc224844b0f160d9678385cd06c9112e4118815182109beaa9826f17011126706953687d7047c706826487bf2fd4afc8bf8878b325c0f2803085df1be497441ff86f2306a08fc0b705de07fc08f8fef1701047e0bf811f016e0bbc0ff83c527962e021e2c6310cb6016c1e2872e874b0c3c7dd411f816e0bbc08f42f391562acc6678a7b17e62f9c59983a501390bbe425822f05e507fe17783df03fe2fd21efc8092f822a0a0ffc05b0cb605fc08f872f17b62da45f98631054622aca3b81199562311455c8a9f15660de4228830f1e320d4c508809f01421dac3b6892f135a30c40ff860702310bbe5fa86a50546016c32d817f023e02dc089872f11462f6c1ef827f8c6222ac5588d6f157a25146228ab9153e2acc6678b6917ce2d3c836837908a20c3c3408f1906a62bd40fa80a1013e09fc33082ef0c0e14dc2f2909b10ca2e5c58a82cf00360ecc12142ef85de30c21efc8ab15662af44a28ab11ade31144ec814189423054b96863117b62da45a78b3308a23c6498d83fd2266470c13f81410cc10f164558ab316d23eec1879476823f047c5fb435fa42238e208fc11f237e235c1af411f823e05fa1e1c8ab156629ec66783a597e62f9c70a83a4823f22ac5598ccf14f63834151805b0d4a0d7cacb842f0b5e047c1d2cbf317b62f9c59986f90dea214490f8c56823f196c08f42f391fe0bcc15e8db511110d8ea6995e886bf318c54143298f3e293a179c84b11fe23ea177d2d9057d09fe37a86f90c620de44578ab315622af466789f5188a251496c89551862256c4c8810904fe0c3c82282770d020bbc4a7427787fe12c413b83de85df25544b888af1566276466780271ce2455c03881a91bf50afe9da8c5507fe12c213fc8af157a251455c8a9f1566333c5b68b6720da45ec62a827f0fea39020a6c3ff18a904d6170941e816f1ca4393804100b6059c45180b71c1a1c8c02d872f026a4f2c241884f05461bac1778bb916c22f145a3814d057e2f020a6c30f11562acc55d8d2519e227d45378f331192494439d873d0fba) (ReplayFast.packedGroup 6 0x3e345fb94cd154d1be627c84470b9e555444896e681bf006c06f8367042200fc1648f8d0b8e19d42a68363801603021aec3b9067e10d42119143086e36a400d8ed701e23f1c33783670d2a229c1088007007e0b243968c61067244645fb40a9877202a419f8435084636a4ab7801b05fa0bc426884cf00823dd4a3f80f11f8e185c33786950afa0d8c27c85cf2aaa0d72054c0a903223daa37ac38b061a52aa2f7c5ef0bf61d8a35dc3b120691ade3cd85e38d1a3fea2d0c087076e1a448f345938872243c46d44ab921a126e46d84958dae481a210c1cf14fe335c033806f2551102639b865b208e399a1f6c41305c24cb425843c3882611746ef930f263e2b3a160ce4913ce4c3a132c639262507fe924879103d20784693955483af1b243698b630de22d920d8c0d50ced05460a8814f06a505fe5fb83ed000e2fea089cc03309a2ffa02dcbb530e22fc2003c05b02ce001a070c37715f5001e5fb80e1000e1c4c089803f109a075c0ff411381c206c40bf80070e2609940898bf510864e7c138c807158e22220bfc0e10362126c00387131146099408986a50b2605fc3608a8704e20b0447a80410812216c5a78b3306e622b41e18ab28813001c389939f032a2a1c02d8ca109ba136c17b8295051a0a64c2483af2d52313cb81936702e90f0e4ec8cf11fd22ccc6548abe8583001c38986a504ca126c451817f150e623c020427196d2099624d9324836303840d881d7000e1c4c01f826483af169442680070e26324c9cf86bd2ef25bc20d8c8a3000e24140708bf5000e242448093250d4a05fe3d98bf9169e2e040bf830f16d105fe1bc88ad157a25145588c45156627d45b4840308a23acc78c8e192dee0f841f181b1009a32aa070cbf711422fcc5de83c3000e1c4c24a80e1022605fc0eb884904e1075e0bf80e10b260f0c00387131146044c36088c700b62eac5b48b4f17ea18c41878d9108424eb41b5837d06fe2f9c58a8af5238e5da403c80810b42003a0bfc3c30b26228c4638d9a81c322845f98bbd07860b0424a84ab0b26228c5c0817f000e01040ca95f7090a2d3c070836b06fa137c17e8b1481c3231c02084852bee001c5b48b4f061e18c43898113115e38f45598ab12c9e33c44ec80e1162a075cbe1939e83af231c7f48b3308121fb47d085e281c32d3c17e81d709162ccc20480e08957164c1e188a3169e308c5598cf1136e2da21e1cbf30582164c24a83c3095601045fa8007045e187c4248f448787001c38983c3170211ec47d882d0d824e7c75f95992be22b2c1f88a89048e0a3c6488d7b17cd0f0e45183c30ce722b4322c379169d1826583839315cd178e1849757065a019c8db44ab800e123c35d444d85c207ec86384b48583228c4508bf7000e1c4c16085930956044c2268b6917ea2d3c425833911f62e0415e837908064d04444444d97e6001c389859300b612ac08988c717562ef45b48b4f0c620c3c86e8421275a0dac1be844d17cd12ae5fb82c10b26001c389848d11f60b141f883fb1096231c4558ab319e2232c3ee96c9095635ea2c9cbf909371b0c003449591462fcc003890517ea001c484890117f22d3c24a8b808583228c5fb8007120224241608d9a892b0f0c61142c191d61254246849b05820fc42c9913d1af5164e00384aba73e0a6c6314495892a001c48288ab156633c4246849b058247941f8449b891a001c9cf8c6304b2403224ac00712022fe2245c1911d71094612883e086cb1e5c314400780b6059c00343299cea126a13fd0c300e1001e450800684ef2da4bd896a28283465c599411f96da2d9c76d8b70813b2d2c2328352800f016c04e80070e5d02de66789d92a2a191a003c09d000e047c05b814104cb21340ffc5a531561f6c8cd800904d505065de805b016e02740a081ff1756044c2458bf883ff228c0a0809d023e366c7898007013a05046cd80b7303e07f6483895c82832ef44518007016e027402d811302823fbc4048a070f16305427c88af1566333cbfe4141800e4f2c00380b727ea02740bf81130d4a2d3c5c088ab15662f6c5b4830f0c622ac46b782ef157a251462289d906f23c640a081fd03fd05065fa827f028107fe5c08b69169e5ec45f38379199e4b644fa863120da07fc2828e4e83ff0c3c1a9809f126a09bc4c8810904ed027600380b7013a23d40ff85a52f421f6a0ffcc87013b001c04e884d1fa644f4b1182d4813b027405b80072e46047c020409d800e02744268c8712cd027608f86090082169491e8a9c800f2fdc4518bbd016e0274089800703fe047c132817f0c622fe41948bf306ca22aa225cfdd1f050d965598cf117b623343188b4f16d2102424a81d709210ca6b2788ab156628441948b51061e2daa194ccf11422379cbe941d785fa0eb466691c7042102760ff8007023e02dc23d809d0956075a04ec05b016e001c0ff8bab08f6538c08f8bf9013a0ca4117890711f621241b2859308961e2a2c9c47b00b6164c2118c3f07e20454322942086cb016c1b245938c62593c4558ab3199e390c6788a110b2623341908b348b272844b5685c4865311ec02d8329084630fc1f881150b265332194cbfd16a62cdc1b983288957241c47d8849095601022c9d42103c207a41364577883223422b9cab319e2491a255c11b27ba3f942cd86bc892b0c3c4578e3d1566)) (q (ReplayFast.packedGroup 6 0x2ac1dc8081032e3daa032c3b90036112c121405d8156006c1dc80f700f20194119819101b2047c23e805d02ee021402f87271b5a133432f87a703dd197e055823300360ee407b80790e4e021402e806501b2064408f847d00824b2c02f93fb29ce21d40f180310c4616b625c8bbc899b0bac42794d527f511f63b7867681b3019405595bf00360ee405580f7010a1c9c6d680d905d6213c23e82f70062185c2e6858288fb02ac00d8dad077203dc04282eb109e01e439382431f0606ec00781e30a7e580c01840d9807e02ac11981910772006c06c87a7113e3dd426684d52cba562206cc05d015608cc0bb801b077203dc03c808500be36b40f7847d2296036223ec3b900360bf430e82431f0616040dd853f001d07be3cf87a501b31be439480d911562acc5588ab5199e35bc3a48ba3174a197c9b940d997622f4c5e187490dda2912032c0ab00360ee407b808500be019482085f70bda1e9c427857b09f22fdc5d58d950c662f32032c0ab0466064400d83b901ee01e46d680ad023e1dbc00d83b9015608cc0c8811f1b5a1c9c03280d8823f0764aec804081b3006c1dc80ab2b9203da032c0ad001a010496588a1113a1cc403294e72c06615a056c72d000e1cca02ec01b077202ac07b8079010a1c9c112800f087208cc0c88dad015a14fc02082f12596036402e9531058e369206cc00705d62a0c03280b383c6539a02ec0ab00360ee407b8079010a1c9c112800f0466064429f804125960bc42a084391b5a01742418d37099211dc8238ee503de08ec7d581c301bd0176055823300360ee407b8079010a1c9c112800f032214fc02092cb05e2150421c805d1206243c45340ad80360ee405580f700f202143938225001e10e43ac803103c658f2055c3b900360364055879f0f4e213c23e95f5015a1c9c08f8439044a003c2a08da9067a034c0f1822d0062135c28a80b30b5a15ea296c5d10dc1047e08f852d016711f405880ad01561e9c42780d90e4e048405983b90036228439c82f1058e08ec15781d90062003c28a859d2a811ce6020849f0a86108c1fb826104d200c400785151fc514b608f80d901561e9c23e879f016202b43d283b90036208439c97ad0a591ce606c872708fa02ccafa80ab0f4e213c3cf801b001a15042d6857b0a2a328401881e3055e591c108472787720204389c1971f8d16b6b6b84f70b7e17a42d6411f88fa02c405680d90772006c08f852d0a8215ecb0080d907721c4c7e3819702251c4e1dc808101a61c8a296c00f03b2576402085430af6185cbc4411f88fa02c405980ad0772006c08f80d3032e14b402081130a2a003c0ec95d88a5b00fcabe800d0a2a08441578030823f11f4afa80ab0f3e14b427c87a7109e1e9406c83b900363f1c02f80810e461454b8181a711422eac5fb8727123e136c45584231b2a047c6c68ab1112618cc31a8ac917aa2f446c5925a88fb02ac3d3884f07721c4c057873911a2017c04080d310ee11f442684f917562fdc3978d9488fb186c310804108fa1c8a426c01b01b202ac39c87a7012221342bd48778e261ce405587a7109e0244451887691a31c4c39c80ab0f4e213c3d2879f01b202441dc801b1f8e4c740bb819d0df11ce606c87388e2703643898739810a19642e6989e8e2702ac3d3884f0f4a1e7c06c80910772006c39c93ff02ee06740698da90df31ca437c8ba3176252045d246f98e521be45e98bc30dda39949ab46f991562acc5588cf11ade1be438988d11dc62f12468c8ab157629bc5598ccf25ee14cc7278f4f0e8521de5d58bf7177a411cbfd484f800e019239cc0ab0f4e036404883b9003606447e380810e722136299884b97562fdc97b8bbc8f6b1d245d5473982de1c8c39c97030eb314543a8473982de1c8c3cf87390ea317242bd47498e5e192239cc00d1b791cbe3198631176d1ca65f08bdf17c63b6c5ec47278c4236f42bd422583b210e4b1e40ab81b20ee400d80ab007a02c4057819110ea51fc112800d2995089606c83b9015606447e38081016202bc00d803d27f6539c0f185c9006102ae05480d90772006c04280790102034c0559703044a15fc29f854100820304178955a815700340ec91c71b2e0104055854329910896b818515194200c417b82248e47328478580308e272f445ef935717811be65e58bd926ae2eea1aecac9148e581206cc3b901b20d7419f4367920e35821aec35d000e1a1434a869901220fec21c963f15662ac46788d6f119a2f145f1935717a90d8611c879f10e90d76342868f0d2a1a640488bbd17562f6c5fb88ab156235bc8bc8bfa844b05f412184d706c208420bec03f00760bc41218d3709ad044e65095ed0061037e0898be717ee51cc0be40ab801e03040ec8205048102a61dc801b067e36a41a0989f03b2037c12182f109a2133c7ba947f01e23f1c3428225008202a445380ab001e14fcb0140a980360ee419f80df0486133c07882f11b52627c1a081d9097613447ba947f1f8e089402086851146030400580a920324d52112c6950d0a02bc45380070dbd037e1dc956f01be006c1dc80f106ce0d040ec835d0076084206fc3b9068208940ec81c3067e10dc21a8423313e36a4ab7801b033a064425e84d31eea037c07b95790d0a1be401f82070592229c003872d11f51be68a180410c2e1be42be85f918c2) (ReplayFast.packedGroup 6 0x4d6c5de439f807e1272045c50b15d101e644e8bbd1a3a243c3eb808b00f22e02045c08b085e3a3c0f48f2880f310bc03c8d1d121a23f40458d39208e2fec021890b079a0e7c19f936707e6113c44f88c0873f01e468e890d11fa0e7c3ac47d79a3a243447e8d39208e022c485890f00f210bc9178ad9089e1f5c5f28bd715fe18e40c28b49176a399c39e8b5914da0e7c5239494969301fc19f839f1cce2d6256cc08b001210bc68180591eba4e323ebd04700861f5c69b48c18e5e23045e48af116963d8c9ad48c18e5e23045778ba515b22d223ebc00b001201fc747833f271a0ed41cf802f053a0a3c75e88ed01fa045c24e803f0b521f5c6e58d531ac62f4457c8d4116a5358e7178ad515ba27ec4a28d63161e35e631c86ac9ac71e14ad68af29aa72bdc5e78b511a8318e47334d3797b61cbc1e68bcd11834d6c56b8ad515b635c44fd8a6f0cc244c47258ec90d5a1aac39e85d7020e13ac0c2898f15f22884726853a8eb32fec57a8bbd17562d3c56c8bda86532fec5ed90250eb1022e68e8079085e234c69c938f01163ca414798c481170ca40de828f0116051c45c833e8117022c018833f271a1734460878a9a3b34dc68e8d398d92059a69bc42f11b6174466580091a663eac018919d00b25512699c02b028e4e3268ec42f11b61744665938f05263ca40188329028e06f49c64079885e0edc91b833d067e059c04080791a220a3c0188d1d1a47174446d4d1d885e0edc19f8081246e059c03c8d11067a06f4147890f11fa227c68e803b04da203c0078031007a242c2ce8e869a3b0484a8b849d07e53446217959b27dd340682085c699af330c4ea92f4999b3a046a98e52999710bc46d8cb719f2207c09e8e7503c23ada655c3b1170132a621f88da993f2e543ef8b9899273dc45d44c898fda2322638d25718a931b6197832b02660a249784c61a24e191a24dc901093531464049222986f18e438192e8985f333c8a445758aea0aba616c6b10b6a232260fc6390e021aac33084eb0b29306e4a888e311c211b437d895a9827189c3d2858098230bf43d28f4696df4da438090d695b3026c99b917885830c1c160493d8dee24f2569c6331cee514a563c6930f42476a562c6211ffd2b0601582612ab92afe4898fd8956b2034a994aa78c761dac5084aa18b9a196254ec7a7110b1a4400d8f75077e367401e803b27f622147ef953092cf259c5e24a8b82921b9a544c38105c2073c22e8d75060e39fc56b8d3303f229f44ed89a1081e1044938832f0ece3142543c44f1ea92a069ea88e094ff17341a18e750cae1b821e5c89d113e43240ce95752f9e00f41e5419fa7f600f482087630286067a530c5f90b01296e02f80850c922ed2527c91b0d2663223ffd13d02921e442e684f32e3e00c2112c3ad2f7d07be6788ccf0c6623344648647051204cc2dd894f127200a44b88a1b15161ffc5278071064207bc1128a10949f000c024943a8fff333c31986470b7627ec28584fd0ffe07bc0388049008e28443dd95a283df333c32385bb20de07bc4954a458006011cad18c6b145b177c2ca4a078dee1bb45ac8007169127460c1812d096d272686f8ada935b05c407c4989a27e47ba4c2c24f07c10536200814c930736cc5c1496792ce2bf24b6cbc716f22d1c4268d391ae9102631c840892cf2e244b38b5680af2a8402b8ad8927b24f46bb4967981e596449e8d7492bb2bf458e8be317122d5c5ea8b9f178a0614132801301361ee249ecad713ce35c47bd8e4892532ee43188ba691ef1bdc69e8cb5137d23d638089be91e744d4003872e91db0fdc1f8816b264d21d622783f129b51cbe43a872f174523465cf850b17dd21de5a4845d16f521d63978f48909b2bb45dc8e6316f11dbe01f82fe8eb3238c56b8adb148e29bc3278b77174a2bac0c294b88e7346aca6783f28e672b2452e90090c721ab4355872d919223342da8729825a5612393cd7508ba274456b472396962c845718b4124322cfa34cd7810061197e3488d628b2f1fcca2b457590223c9a2b8c1e9006115a60e787f1227d15962b4802088970dcc178c30727990abe46d84311e4d0896958876b0ffd07be856830b0ffe047e3b68a1081cf48dc06fd13d2b6503663b092b4815724ec51186312272198478180030a7502a60188cf91e85017606c805d0d0a1a3c34a869901560ee400d811f087207bc054879f0ae215d42b280df022600c403c80e703c60abc1128723301a5ea206fc3b91b52213c21c83b901ce112c17892cb09ae0b1c16582c308ee120c11d90470386557406f444b80f2089400780e7109e10e41dc865f0b2e0cf4427844b208e00f442b81c3045a135c23c80df101e1be62ce87d28b2f01e4112800f01ce10e41dc80410b2e61d411684d7089e010402f8439077208b427089030e56411c2fe8bab105a1cbc3248a43199e330c55988e72ed9197ebcf822d09ae11fc6888040899b11fc1b4444b9206121426d436189ee57220f7c0d900ba1a3c34a87a51b6e34ac9e485c90dc1047e05583b9023e017c7b5817700360d8402e86990d0a1a5405487a5109e1ca40f788ab157629bc225847d978a36245ea444b8e7a427c5e686ed1db62f020f7c729180a2f4c6058bed17861fc43769159119102a608f805f0151047e02e86850d1e1a645d58bf7177a22ac3188de081b3))) (q (q (ReplayFast.packedGroup 6 0x23045f389dd27a634e4397850b2c0a29245268c7713c22d3c0d1850b1a721e8c4858b3317022c54183912121ca3a743ee84210b5e3d8a4eec1a30f421e8c46089f716d22eac5cb8be70a165cb45998b4f17022c548e497b11d3a0ff44eb8e7913ba27ccb2787dd07c2210c90049f797f6536c4608be71182068c3d187a1172e2eac6338ad711d220b44fb8b4f16665cb45b48b81162a3a741fe920b0a1639e44ee8d4d2c9d24c648595928eb3294413242eb807a00ec42c41a3913623040d1880310363704541889d1e5234ac0a3913d0fba227c175964f0e5e0aec4ca89c316662f9c63b8cd921f61df4b1a8baa8e4746245984593890a13722b7d64f242514c61838b4e85a3593c5f3899518ee1df4c6182d1166a2cb47fc8b2685a30b4458b8adf0eca0cea168c1cf05a22bbc57b8ff915d10f067438af485d73c8419f875919550aee4988b328347230448588db07f6052444d889f113a0bac65385cd0062337cacb829105360a5cb9694db112222247e6882d0a621b2432886d30cae411c8ef82bb118a60b43ec836b298a15bc42c88e9047e00ec56b83c10346276c4f393ab14ee02449a945318b9a14c404786270dc10bae44d890b11b60bac01782370dae1b3436d85c9110e1c8c5fd889f1136164c03c94db105a1b6c44e86cd0e5e1b5c82388c111d22b5c56a8a471ae227ec5d58bbd21b22f9c5b48bcd137e199404f8e530d56422483a47239216221c416889d0e5e226c82383fb11821c8c7fb82fd17f6227cb96889d16662eac5de90d917ce2c545b4836f0b0e119c05b95028e470524a76872708850bae44e889f1136242c46d814907f62304018920719be565c148829b052e536c44888891f9a20b417586c30c4e531415d872318ce2b5c4748a9d9d5a2ef24bec97d17951c8e0ed924a85770aec1088859001a3b42175c90b111220b444f972d1136536c44e88c1305a0bac37090470d1a231432c836b298a017c4748ad715ba276c4f3894523922a74391832d15c22c947248b2a94ef2c845a68a7716050bae36482ea9183204c3ca890b11810aee16482bb111128d6217933b07ee016409c8d108bbf177c12989c1146a00e438393648c57050c3154fe1833a24742704fdf8f2e60ea414c5d1053a3ebc41188289fbb0bd424184de9fb3222c26888869d1f174489e8e8e9faf135c53f828d07e129fe0f9830094132824793408d828a0234004820a941310eca8d49b385ea583a045c08b15d51156229845507fe571a0d9d209036629fa10dc37508a20b8453489b31412392c76486070c1a0afc4a58c31002e07ec10d4fd38e7a40e439d452d8a5a236a759c4411d653f2e4878f0f88723c3c7d54fa3a54e44f425549c9939248ca7c6cb2b20ce1bdc0038b3c93d3026c1bd8e5b13d243027c3d1831c5d277e48689de9f0b026c5b74f838102479a7bdc78b0a3a00c27b8c79b1e863bd42208f209ed724342558f45088233e27b4c4391a5621e4bc3833e9ec7436c46d4f61892a24047a24f5581023d3e1ce833e9e931bc472341ff9996202465b8ca7029207fa7a2d28911b501f603e800e9e87207c7ed471d8e3a567a79bd367067d3cd62b8833c9e430edc9a64f1990024342789c4db09c20af41804f0f87621a72783c5c30b9a314277ac79b015131c63c5878d2a6a297c204d1df0bea1f52067c40917ad01d606780d1008a01d2506ca0d159254aca238c709de32be45a98bc11ddf026c6cb439f807a0e7a775cb2d164a2cf45908b2b0e02543a281c92f0a063152772c84310062fe45fd882d0fba62d276cc7d50bea1f6276bc4132861121e243932e9d731a441db808501ed3abe24a92a69d5b1c045e647298e521ab2666cbf5172e33345f3416b87ee0fc40b5849c8c5b18b49fd4a338baa28ca277c6ab020e13bc845472797b62eac0b386df00f23ab4757889d0e5e227c1e6889b17022d3c5fd8bcd28a62b5c56a8adb15ba276c4fd8a6f128a31ac35591310e761cf42d88b3308ba0c1c1b68727266a469c6b24eb39e6a236a757c89b1d5d09361268b329d5f059c8f94ead82ce1b7c03c8bab077610a47fb890f0ba23e1c370844f08f6050c27082fd17b62f345998bfb17ea1bc44728ad715b6291c53791f51d0262cc57a4e938de23a6a748c6cb02cd3a3e1f995f1027a00c2743c1671756395c5e64e7f860e582a73bc6fd24b11ed652387b49ccf50944644e65b036068271cc63325be191c93a806b00c64d12718c26907ed38ae88788c89c432d2c8048b6499ff1e343c581e919fd386657f882f15ed383614e81ec9c0f5a0c6044df19192303a6f0c47907e120ae016802b086e0204b09882a979f2f2c5e7947317a137761d6903519421a626eccbc5178e2d845e095a9176d16fe2df87d29b97016cb244dc9ab3211e426e4233833a1a541194dc78f461a4444f8fe09b6b1c045ea4db396d22e045a7868115e936be14683009b5b2d841878b468f6f2ac46618ab313f61eda6d5c6f11f3a354c3014da399863114804865d2181304e34a801b1825365e9ad8cb526d136462e681490dc936360e4800127020cac09990b09ac72e2c0038b7a89c724bc8b684e30c951eee3dd86aa9aa7238415a88e49a830ebc21c84da9a0b0ee46824d378f3e351a68ed289055d2d261d8891b11892b66a4580852cce294a47ec80911831e2c2e691fe8faf) (ReplayFast.packedGroup 6 0x2b0c66197dd2cf2113c747424ba4921b5444f8bdb1012400c44d8bf9208e1f744648ac9158635c4661824b178e15bc7b3424b870e178c40087dd2cf2092c5fa45e38f3a178a461cbcd15ea01b47334387913e0e1a1e1c05f25bd0e1e1e1889b1012400c3da880d2492202c40087dd070e2fec5fc86d50336246c5998a25179a2eac5b488c92b322b247898a47077a47d457a438790122fe444d838720061f745fd88c91586330c85f88e4870f20248018e9d070e1b7a315cacd14de1cf45ed43878c5640e48068e9d089e0f0c44d87b52006492440488010fba246c44e819b1186133c5fc89f7070d230e406880b100256647ad84dd21ea0c0497082b92e621f6a315d039201a3a7422783c311361ed4801880d2492202c40488010fba18acacc8a7f20b204dc1f9462b889e415c545969d03363c4c82c88c3060200fc31586eb17f235f41c3503990024034010844f0786226c3da880d2492202c0cb83bd207240ec82b84db028a38ccb4e505792365a7281dc3bd2b3222d4789503987863a74404900321921b7a806ce9d089e0f0c44d87b52006202440087dd0f3640e481d90c9113a5c64806972aa0771e6c74e844f0786226c3da90031002227481c84cf298a27dec3389f72e522c8c59f8e5716c540e6924880b2b323d6c1f990f502225d4274ec6b71002492436a889b10121f745fc8bfb17ea2f6c125cb970c1e23241258acd11be50221e1c809113620043da8bf520722fe41e18b3d163e2d645c5836f07d90f0e5fc8b8107862c8458194e907d90f0e5c08e9d16660c1c1e18b14936b26d46075039b0fa2fea817cb4f162a2e049508b6898732dec3198b7686bb0d7461c502b84ce0b327f8cff115ce2c1c1bd8b40a04f2d945a58b7d15e2527c5dc47b591361ed2807c1e103811ed644f87b5200620243ee889d201d40563808b4708ba2de2807cbfb1e432fe45a78b81153a543a4b6c72f208e62f47b3896c8f6b3c84405842d1012400c92487dd0d760ec419f805f113a1ed456490a89afb35f4bee4d07953a341a790c809200649243ee889d113e44f40a38e75067e1e241d888bf29b62fec68a8bf9153a3c82806d0470e5e4034bee9429099d360e2708d8309b540366be96789e43227c44e97dd1a0e2b5c56a83fb1ae233c4790972128461d4a778cef117a136ce6d98bbca0074924748880917f21f746eb8bf69fff113c26d438796e62ed457f8b1f167a0e1c03694a29ffb24b457a4ff988ce57927fbd1c700fa0cfa4fbc9f715c13fbe3188d0a9a231bc4c4b407f828e3ca4364807f051e34427f5c43911b6051c95b8cf9053a203c2e88dc127d61b8232fc65b0e6e1bb432f965491cf11b47cf88e69d7326fc727873d0e7645ac0c385d7143a265a74fc0812639360e15e95c284532ac41148cc31aa526b604283af2b66559479443cb913a0ef40ce97cf135a0f2a32fc00717a1168604283b70042168432f889d154a149c91b8d830681197e75c83b70d223a7c0b1865f2bd603027f4c08523c13f8e7e595b09f17108c6ae951d2b8613827b4c1bb04193a8e1ba8ea2907b56448824033806600d441e4f638dee290c6678a471986342c5358f331e62354c91a43db860e073c1ed4ed188f6136a751c413060e3a8a3a4cbaf17a2301c66781ef0e913a867508dde9d5b021494e4e798f460eec9bb891905fa1a346e3803f1e39392649e8af486b30ed404296f906b20d02708d6c917f640945cb8f8b17e937e635f81669ae761f4c428d069a9b0db45c04d3f9a722fe240cc81915c62c841c18b40940f2d2c5038b46811334fc35e970d011134fe005803d219532ae27084d902ca4e4264ed2832e0131e6794881f27a131de4868d1c98771bc45fd42c7858e083a53bc381078515a61c08c3b082615a4564453785ae14dc88f4a4b88ce478a524cded0c8e022c579438d871a2b9c7088ae0871b0e341c38383160d0e36592838d160127de5128ae492632bbc5748c7915e5242e08683f891832f645ee87df17bd21e652591f490334ea4b5a8b24849b09345d544218b1e35ca0d1c89f03450b463698bda8347068c48582d110322eaa168c8791a722ccc5a7889d05a22a74a6241a390f2068c3d087a3118229244fb89310842242c0ce83bd141124c644e889f113621e45248d39208e24c2524c1a30842242c1d884391ed2236a4fbcbe713ee2e5a3abc757141124c65a782d11665108644d81a30f422e5c69c8bcd084224c403c8b812b162fec5ed8e531486330c71b8b6893ef2ccc58a8d3f15e9108644f8d39084227ce5e6889d17f627963808bbc932b44445e648799a72429c8a84587a14e2ef22b7cbc70c722f5a168c4211ba2068c183893108421e843d188c105a24a2cb27899518ee2e5c58a8df91755133eb678bb485a323040d187a30f4234e4183889b08420b4443c89e512162da42b78f630b922fec5d58467099e0dbc58a44cf957e0fec18381a30f421e8c0108bbd06a6161c048805f27720ef407884cf03223eccb764879900615be2b78baa85a334e40d187a10f4623047fb87dd100621e452c836b077a0b424f2c93103461e844f28ccf1756327432349dd83f62c52498c8c117cd108644e8bbd084224c4b9681a31a721e8c4608b3316d22f345c091c92f6218e41fe89d713e627544a383e12c9e091c401908688432eac0d187a1172e)) (q (ReplayFast.packedGroup 6 0x1b9c015819929da1d8c30588012322573c2f788588c1700aca76852f244e250c006901f007e3f3c1cf860a92871bac39a803b1f6e573c5fd882d18cd17de9eb89170c4e1a4c3d088c51f8a485407687630bee1bac07483ab2916226c44e81672032531439a800d007605cc0b690f52b9e20b442c8c67128620149ee4c67a9b6319c6dc40e99f8a1a4c3d08917118a189c824865901d24852824c9170f4222747e28693118a189c44d85170a42412456380ed0d7e294c3b190df232300fc01d8734a1bf573c2f785a926f62164436828d0fb141268ea803f0bf2573a7e2c627122e1e84349819f803a22740cf49438c4e245c4a1860b11213a4e53b8b0c936b3a4c32189b521be3a4c4da8bfb2322190c3cd90c902ce22745e490491f8946465fa889f2375437e0b38bd49d272fe43cd8e9321be43245fd86b717ea47bc44f8b45175a2ddc3f0845d1dcd437e35b8ba69d272fec5fa91ef0d6e059c5d98ba5175a1f8474949b597f626d43788bf91f8b2fd43cd98971d322b5444e87e1284e2efa4dac64317f62fd47e289b50fc2437a4dacbfb23de227c3cd8be3219226d4471919115a93f165fa889f0f362f7460090c9236d3e1e5ed8bfb1a722f343788f871f8a290a7c3cbfb0ee247bc31986f1113a238456a89fb0d5a1aac2c68591177a3e1c7279081009a555a04cc099012a30d2210c9550842264408386b0a403290c6b79368996b3cbc65a942ea3f311840bc95d68f731ee49b451f39e5244f414c8caa9b331bb46cc51efa04a53128f3cab1198660945fd4ea397023a8c5a74575921a15d28f2cb4b17ca0c0c61e51e380fa5e0a8f0c82f27d94776ae880411e16081cc2e4b91a18e256c9828b90a3b7480c39c4f23868207a4791833e9ac71bb437b8d628e071bfc381895ea3af20d43828d2ca3870fec67b51bf9e5210fc79481e9237e0d0a8e0c51f0f2146fe79481e90dba33e432b87909e0b1bb478293568c031bbc300873a8ad315a458a51bb97f646dec3e902531a63b9a8d7c7f117cd46aec5e8ad713ce61f41a951a794fa2684c44830716a1467e31c94069c53100c5648acf13ce25145fa84b105c22c0c7148adea337076c5fa519199e20f7a855cbcd16662eac8558af4a313102c9224a9995324eba8c1c9170d1223128bfc6390e0602643324ead87663ab28bbc5f910b145662309820a2970e7491b5149a81e233289fc89f21621e8c2d0513b819203da776c6ed15662ac455d8cf11ade29bc466828913f618e43328eed0e7a2844356814f009e253c1e995dea26b247417e86272a4544ae6738a52a23f18cc9cb5119a72a22ca30cc9070c3144460b38df91cf1443e4448fcd10b1047e188811ea20b1c2ca265103b1362fe287dc91d1942136c26c819b21f30bec01850eb8e3a23ea872c30f06fa4bb286fc167113a226c5fd8bf9204a2a7474d4d7397f2227444f8b330fba092c6fc8a9d1ae6510c44e8a9d177a436444f802b053e0a4caf883f71bc2113cb0b81210012239402c8ad71302279c7e48af48b2706542c950ddac2a3f9c38e50db8e761cf42dc8e0a983f2ac46b78ab313f6307a86bc94f0b2e07443c0404b8096475a86ac50b1126505c6f581cf03a2072488a8949129e16e4327855f00da0052869c153031533ce4558cf31f4143461b98307260143361b990cb883633da863c70728b934160ce891d1a09430e721864720de49fa684c7091a1142c6348948c81bf037c88250a98d124ddcc31802107954296378984ea13f072474e90aca10f210c36c8f272a124a9a7bcc5111ef2184a01ac6330d5a1aac5228107006a1652838c2fd0c4e1e9444890679006204c40d8dc0a0bb07947935059ac9e30aa82bc06b1ce141564578ab319e25bcc671503ba88e32244a7935d20734c14471500d8fea103c0e8912a9e5f11847974fe3906e3d9e22f88e29e431bf40a9873c82f71bf40bd4efd8266193a0f7cccf03de4b7a76bc30d00ce0cba74ec893112e312a281d17b0efa1dec0e485029afb492467f49858f8e1f244198831255d118e1878933125e257c231898499ab45ac28845518aa2191a226c3750899309e8998cd4959b1bdc82a47338dee1cca4aecff112b92216c31888494ff068c7f143ed8cb63ce21c1c00723b9033e49e80ce87030e041f6412587063b5a047c007011d04460038bcc801f04440074117822e003a03bc077001d016602c800e8087010c007400b80160492090c00b024102f600580bc8013002409040bb801202ea060c009018127de2a186850ced267e3c3857a92db186c2a18578918718cc2838d848bc74d3c711456f8c6616dc6c2436d8036309a1aec703014244e2125d0032492049c40488010fba1ed41c3824b113a15bc44d8bf90f3a178c864889f1dd60db40e1878f09f23c845da835d17150db6790836c8cc71c0474d436d96b22e2c183836d1d41178e5d588c3166515be2b7889b0bc518ae5ea8be30dda2f122f1d047124a227c5fa8bf911922b245618acd1ae2330c537896d17b662f474093828adf1dc4250889b17f223245de8bab208e2f6c5668a6f159235c4523872f1c9e1984332856f0c5645ac8938f17029e14440c3899f143515be3978bf911922eac8238ac90c56291c77e8662849722741c3879d20062034404880104961a441df889b113e294c4629047124a2fe43ee8bfb1192) (q (ReplayFast.packedGroup 6 0x20c47f945ad996e23f490487ff0f3e36fa2bac93912a6264449984e525f904d60e78389026a3bfc14092b1145104d64ab89531402253409a841e81a304c409980d08aa700340cf43ab853643ba0b3c89d113e059c1d59047071a03b45fd8b8117b62ef45fc8b4f0b5a24f467d805f15ea0fec1db833e8843238443b88e2881325f45798b4d267e2eea1d5c0ed17f6059c1d58bf50812238456a8cf12fae2fe2204cbab105e2fe44ca8bcd17ce1fc42a943ab97ea03b45d58bfb071a2e040b387370a9e2fe458a8bcd17ce1c1c38287f11dc62b245658ac3148e2a7c4ea8e551df220dc4ad8c311476184428685b12b462654210438d81da2fec1d8838d113a246c44f816714fe0eac5b48a9d169e2fec5fa8bf920122b5467897d6871b03b45fd8167071a2eac85f84090f662fe45fa8be702ce1fc44ca8bcd0aa723247158ac313aa055e35687f111922b0c6618ac9148e23844728d53106a055c6188a2f084216cc28285948843376c326804722f510265fd80ed02ce0e3485f8208871b10e44878fcb1d6614b2104d6c91d322fe2076cbfb0f3603b40928209136a0e3444e81670812227c823872f17f2625c56b8ad51ae233c48598ebf30122d42204c69316910e360b380ed041226d45fd9025113e22742f5838d165a54e43318b2a871b2d3c1c0caf51d0e2ef2104c167024a08243cd83b1238e0e1c3c6878b03d2148c28c8ca10aea00c2092c857081203b442b855317f640940b38b3317f20e345fa8bf3179a2eac5c08ebf159e251456189d519862b2c54f8ac913b61f843198413162a2bd4170838124760494abb91f922a6218c22f81cb1a5e10822f5cbd5180e2f14600929f15ae291c2f542098f36092c104485797f6215c076889f17f246dc5fa4877a02a21da42bc89f10ad21d631088698a46160a42ccfc31745215e1c3879b0f1a1e2c0f481e110b2148c0188519073e215c216800f07e5215e076838717f62da442b8bf917021f54416892090b3059c8ef985e90af2da4123889f17f22e045fa8403162a0b8453a8b4e8aa703b43cd89b50aa60e1c0b3878d0f16148c28c9519033e54d43a9d399007e477a2b1c56301e5154e07689b508131e6c1c3816704131e343c58a5f0a4614640cf40ed8f3608240b380ed08122ccc5fa854f17563e1c5f944099eca202452f878b08121f62194ce4f09f21cec2a989be84372b6c5378ad71ae2291c72793bb22d641bcaab908081db1e6c4868a5501d9082669c879b1e863bd422082091c4a01e43c7833d0762536c1a1805f09f2214c7b88f6b065108263cd8f431dea110409381c30436227c7b5879b00f2214c7b8854f113a082210dc3b1121e3fac19f420997f62da4a6d8ef10e5e411c64e902715ae2b6c6618d7114de1d4c823873d109a06141048ae304362bba429cf65101254d43c591df0a46146401f9399033d20961db81672afe02146b692369043254c19787b580c224ca305c4f9241117c60428f228aeb01f47d8454da746215a297cab514a512ae0ca8dc887570ec47fa84231f165bac7d883f71bc206749b386bf2781067e3ea87d90bea16a2076c0e9033e03b415784ab151503b66fc889b17f603a45fa80e90d26227444f819f01da186c46283ab105a40945fc8b8127f21f4c5e68b4f30fa2ef458a91df26b615fc99193db16650eae44f80ed0bfe0eac5bd8b0f10ee0b8476a43ab913a03b42ff852f17122c745e282e1075514be349889d113e067c076861b0c4223141b5852f16660edc9ed854d177a227c38093af15ae35c45a783b715ea4cfc5d5454d81d21a4c35b86d5177a2d3c57a80310e024ebc31c809b15ae46ac6b8830f0cd62da4299857f09f2477c87691948a5f227444f852f275e3a945c0452f968e2de41838e9287572a64432419f81d2067c34988c50756522c076862111365314297854d0be235ccb9c454d913a226c69c971d0aea565cb2788250da62ccc149872f10ea58cc5f391a715ad14be44d80e9070e26d45998c772e350ea647c83f0833f44f400e80ed0c36188434988c506d603a4a90889f113a067c2bf854d09ea0ea4bec83871e8a569a1d4c00d227a1f7444d8d331c1a00c41a18293231a21d43698821177a29c44768b6917f22e047149422833f44f4310889b0752067c37187b5254e14bc6379442875344f400685190a2e34cc706918d0685067e0cf86d31ed636f20cfc61b0c42067c35b838702ce49ac373419f9042510c47885a914e103b6349819f01d22fd434988c50756522c1d4889b01da2fe42f8824b169e2ccc5fd8b810ad211741c08b128be326d441040ed91361a4c462948b298a227407483ab075244f479386c30db23eac7a2829323de17c40b5803f007617dc39a80ed0ec517c654e8c6687531a4c46280e910a60ea43b188690b06160427885f70be217e45fa860b0da647fc6de460b913e250c5fc43a98d262314305801d27b603b41d480e910b20abc545d71d298921660748bf50d262fe442c85f30bde250ea6287d3236d21665fc86eb298a62f456a8cf12c6e23348db83fb2746560a305c6930c15214e34988c5113617342c1801d27b60ea407687630dae1bac5fc8bfb10a633ea305d0410bef1a4c44e93fa81d31e8448b86270bee03a401785cf29d903a62fb80e90d261e8448b88c51f8a0eaca4586270346226c44e81671516) (ReplayFast.packedGroup 6 0x26ac23e812b241d1d761e88735974e07bc5e443d19aa63ccc8a7434f8d1e0214b43834f194107ce1108b4f1f56153c0f984352d0e0ebc06184a10eba1cd414a8d5c83e708845a78fab00ba030c250854f07a21d7439a8423060211dc0f94735a08e0ebc06184a10e5e22b45598ab1199e33c44fd8cc30e6a10e43ae8da900be296c03d8e7125ea2e923aec8ad157629bc5588d6f156627ec667872f208e1d745f28bd7176a2f1c5b98859a16e0bbc75c475d957629bc5588cc3220223944708d531c422db45b18b6108de20d4417893b277628dc60f47359152247c5fd910111ca113c26c872987f6108c7b843d18d1e0214663834f8a421962110c735123a36b46d185af04421a540ce8b4f1f560ebc18d854f0da222b41a783cd115a2ac46618ab313f633c466784a10eba2fe43978cf711920f4442c872917490f4667b9085176e2f04ac29437025a0f44635475d981e2ed45e38df1204e33da39acdad1b4600bc1108695033a2d3c7d5805d075e153c36887351e2622b4211834e8e6b0ebc1108dad1b4618845208fc50b86174434a819d0b9a1d8c017875d1fb215e42f7873505d640646dac00d2aa91d761d78dad1b461884368819d0d2a1d8c7d5805d0f2e1d7402f80f502e20d8c060988c94830ebc8598dad1b4618840ce86950ec617443688fab00ba108c26d8479008217ec4438797148136b648a8fce9b473284b438221136a331a5e8cc0f18123a9c5f8434f9562330c5598cf1199e37646d1834f012203d402f8bd1099e4d6c5d24bd1988a330c7f78bd125be2d8a5e8cf31061e402496287011b6a256c92d8bd09b4733c46078bb518122dcc466925719c64944753830f081a139ca68434f9ade3114860936916c5088634a819d04421b0436196c10d7e1cdc5a78fab00ba153c4568ab1198631146d1834f17f63cc46d693009b47067434a805d1f561afc3608ca1075e45a4520ca4100be1d72520c34501ea5bacb0b83f6869f22b45588cc315722a7c5598cf1199e0d3c5b88b7316c22c145af8b6d286e3fbc82a893b1862290430896cb203d0d3e6228cc313ea1a941d7830f17f643049628467297a30f40488d19262e03d44aa80391b4602044c889c1128e00c40da827523460b3e1f083e7025a46c2110cb4f1f560ebc45486eb0e221c5402090b3044205fc9458c0f22022dc421184771ef908861d787110e2a01048598695033a4ffc00886eb0d7e2d3c7d5805d11522fec4568ab3156233c4661900911c22394416822107f6328421188cb29c2404c4278fb88443113c4568ab9128242fc26b8b61160a2d7c16781f7069e088285fc47707e20ae426b50b38c4e2802842c8af1566333c82a9026a09344146b55027a5ae561280fd25318a93f3e21c805d075e06747e74515875e0cf419f81e903c2572466385150a82170c27b41578c661fc471588c91586330c4ea8e4702ad40560f78ad4961f24240ce8b0f2d093fce0f78d8e9f9f562c7e74fab9f560df45a74fcf91b63f2e27082991e253f1634a819d123a585450084db1f6e1c74bb981730e693f0e4da8f129f6f189cb0a8a01252d3eae02e8b149f17202c2ce95349f0f20b461e4e51875a39443cc81e7086e325a653c1e7194e1e4a4bed1bd03ca3ca2189c31106250f463828707115a2acc67888c9119a0a245588cc313f630c44be84171f420f424bec98d0c6627ec667897c87a30a243198d851ce216ec0998c55083a0f44383870518610f4635683d111c90d366b79139013e330c7f788e51aa60d348af4f71919a2dc2639c48f07e20fcc0868ef5101e31cc3e94f6b9f1a2cba7a1c9fb18d53bd61348261022e04342ce80309de300ec01e83a902d50cee184833a9dab068c5fb4ec38f4a4fc2752d06f013e48026dacdb5178907c67b681f10fa93a4e3f88bd89d0f10a455f4de995662ac46788cc31bd2232a032c2c900c939ee33d85251a2939563ef91a49c530bf47144e5183ce0cf2714c3b92a6138962148e8f11b537e60078030956f0ee455b42af922a3a3c1574ddb833a0e8434a879f00363f1cb3a88752e7936e63cf956e9b63079c6994367920e10e46d383669b231744761946a9ae71e646a14d6da93a078c5294d3388725a5a67dc06d1b61334621c98de90a73d944378f4310121e2ca9a88531e525cc2171d3df05c533069a3873c993b0ebc7f04c7b84c20fda637c3ad1ab90efe3c5878d0a4e079436a803086b30efc042923706b2364432c4445a6ee068c1ac86cb019211147d7803105f25dc2633d13d1f99301e5d787f117512c3e7ee871c959f210c3ea45fd89e217f2565c79927e12ad62f991df0f21269e3cc82fd07420912289c60f0a250a1e9588a10842f0a1c4d382169533149cc164a8b8f2a1b5464b402385fa008a53fc3711cf5085e3ba821689cf139c8b14a75922a4282500c2f5123a06747f084df227a574a4dac02f00561b9a2d9c4e90d5626fc2d99089210925f662a85b50b764bf4326494391562acc667906f1b0a594c939462d8f4e006c032803f0c5924f628b946d0cb124863d18359003e394247ccb5906fa2c7a190c32130d523c608d8c7a8c0f181c377873a86ab07e41aa48778d0a213c2c147518cf657ac32c8d15003a5bec01885410ea1218e6788fa090af22ac66088668fff1bcc6684693a1121aaa331c7690bd70c544a345b18c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x98c21188f105da17342bc4263800e01ec32d8b4f1f56098a13dc65b04c7030c0f9c8ad15662ac46618c4517f62da41878c3d2012119c02893010bce038e000907a80a327d41878c3d2012119c86092c52602179c83d803900a201344e08a111e760f9c13d91a281b705fc454800700f62d3c7d583af032e06440f9822f04c6036c2a0854300820bd41aa80e32b9222b45588cc317f60d8431188770b9e222c7c38b6886c3328401881dd06790d561d7977b032201ec454822f075e150c02082f5067e134c11b40db845e064434283af01b60bd41aa86230b0215e407185cf1122134c19f4355832e57d4374426383220bb413180dbac4a010430e80da84c7108c1d784772a2e0fc412c826704c65e6c19f96f101c6580a176c4230a82150c02084772a2e0fc413196f083e7064403d800702fe57d41d788a9123e0bb4a6b80db0a860d540f9804081b71a1433b884f01b616021aacfab00f605fc0c88007169e05dc2a1804105462fec1668bdb16d222b437e830f08ce2fe45598ab115763a5c67889f5198629bca31925504fa473a176c07b2c4a1bac003817f1152247c7d583af03e6001c5fd82cd99ba5f720f9c4232ae105fe03d8b4f1f5601741d788a9087207cc0038db702fe06446d480e301a6213c17689f7067a01047f5886f1ed2132426a96eb07e20b32176c6850ce234020bfc3af1b5201ec7d588a9010205fc21c83af0d0a0cf402e886f2dd636dc110800711522a0c469829503ba135cae4844f0a82313c33b884f01aa15fc45684f915662ac453d8cc32c665ba20bfcdb708720ebc0bf9625101e2a0c35a82ed2e86135a0f9c43900f657d45208355087201ec342805d075e22a46d4833d01c6034c0f9854313ee41042f6857b0f0e1eaa0f9c355075e36a40698439067a06440cb805d00f657d40f98685169e3eac39880410cee14b42a084c909aa3da4ae481bd27de0b3616688ad105a479a1aac355075e0174469822086ab017403d95f503e610e41d788a91b520cf404086e10b9217342e1835517b6070c03d8fab00ba22a4c2f88ad1562330c1b085412b9207845fd98970de22f3a1b0c6850af21eac0f0836086ab1a142a185790af603544fb87ab03c24074ae4422188723c4c7e58ca883e710e41d7822080f701741d7807b000e0d3c0f984391b5a08864818a410a5a236c0cb8fca83e73eac5a7807b069e001c02e83af01860c6c250854f044222bc332813b086a07cc2278483090a01045b485d310b622bc55d8a6f156235bc622872f0a9e0c3c822835317b62ef4177809f13ba256c51d8355004a04c4660435592b625ac4578abb14de483c038873d1ce221620f9c4a10186001c21a83fb120e216c55d8a6f1566136c26c817703220bd4020884911f61bac5b483550e7a1cd209dc907000e0ebc2118cef08f607cc09d819102420024394d5c9067d19964578abb14de2acc4fd800709421d24332872916d2108c677847b01fa0fc43ae84d702ee1cf45d38c6b17911d7615c8dae8e5322bc5598cf1000e1cbc18d84a10c561ca45d18e71119a232409992572b091ca64578ab319e2333c003831b0942216446688c924ae409a332cab319e21cbc1e6830f086a199431588c924a210343fb875d0e5221665d286ed174d19961e68435061e2aec5378ab11ade2acc678872f06aa2324928840d0fee19943aecba30e5300a450d8a5a8ccb19943fb802920ee286c52d8ba6886b2acc6788f71119a18ac1aacabb14de2ac46b78ab313f6333c3978bd5178a2ecc42c8be28443001c1a7872f00ba0ebc2a7819d0d2a242458781f3115a08845598ab107f6328467889fb1ade18847b89529061e1bac50888cd17aa2f145d986ad19c604142d94221800e3f0a0f9c4231da101ee0f9807b2afe10d4b43407b84422d3c7d5805d075e030c2a78bfb00f622bc55d8a6f15622acc6788d2509421d741aa830f0e5222bc5598ccf29660d564578ab1188a330c5598cf1199e4c04962835517722f8c7f79055119a2324b65962686ab22bc5588cc3188a4b149808abb14de2acc8a3895b12be30c4509897b11022c345e28e9714b618dc8b680a506a9296e6678647257a139c2dd8510910322bc5588cc3188a4b149808abb14de451c4ad8a131566333c71e8c470c62393c37b84e925b60d34288475d99862e8c5d38bb32eee1bdc1e8407b9f562d3c11081f317f6153c21c88ad15662ac46678cc300f642344698a830eba22045d18ba71b0e2d7a440cc45198610e41d794b326024b1444084672cf122066b7969516c22d9468586470dee24ec8b58661144614ea3aed0a304c20774627968c80f73eac0f98221115a2ac46b78cc3169e2fec03d8bbf175a22045ee8d870c62028437b8b6b214621bc1a68be880f73eac0f98db7044222b45588c4519862acc5428439169e2fec03d86a51126225c494969f26024b1471792d3105e4a0c1458ba31276113cb4a8635146e0fc41238e0280f73eac11081f317f636dc4568ab119862acc66783af00f6017c6d4407b9ce201ec5d78e2f174511f651e8cc083e708845a78fab03e60d3c5fd885b208e030c250847d12261d72520c9132ac614b23aec3af115e44045588abb198629bc472844f1f1235048848b6488fb1cbc82388af15662ac455d8d2513f6330c53788e51aa611bc3ae8bd5178a2ecc5f18c6b1a16) (ReplayFast.packedGroup 6 0x1e9c442896710322e0486c889b17f622740e08bb905822bc20e0c41321b2226c5fd845d113a39245768185229102fe08e889d011e022435b889b17f6227c3648435017e2fe45c08b330ad22fd205fc89d011e55fc05f889b0d9243a45b482611d2204745fd889f1f5e1f342f392c3189e20b47d988ed0d6a1ae4107961b07f61584b91988b089e5e0c064946b12cd047605f889d011e1b1c08e8d39113607048748b692b3223c416a8477008216942278bfb2afe62ac876882d0fba3b9c5fc41c1823a227404780890d1a1b1c05f90d911362fec44f85cf16662ef45ed86f72afe0bdc3168af5013629fc5b4959911e20b5422784771f9201044f398ab15ae4b4208ec89d011e1b1c6ee889d011e022435b8bbd17b6209457a80bf03822da486c889b17f6047456b89e730aa0dec58a41c1913a023c34683b126121adc2118ff51f625bacabf865707ee0a740ee83832de1047644d8bfb0dee227444f96792fba38b42278ff5105a5bac7a040bf913a023c044868d017e04740e08089113a023c35b8d3f11362fec44f828c823b227404780890d6e34fc05f889b17f6227c08e9863051b626c4648ac30343330cb2b98bc823b022405f87a1113a023c346957f005600bc44d811d05f624649bb801d21d22da4acc88f10342345c020861d14c2223a08ec89d011e022435b8d3f313602fc3d0964f0d1a226c5fd889f11922b245618a7d198662f43759641023a34a20efcb7d1ac62de208ed57f005624f490186bd1fca047432b85e90af107061d89308817f34fc44d8bfb113a34e404780890d6e2f6c5de86f72d9247bc74d4089913a023c0e0828d1a721b7c04487dd102e0a7c149829d17f202fc19e8343117a195cbec40bfa3de436444d8bfb166602fc1fb8b69235230f205fc89b166643645fd80fd017e3fe45b440bf913647bc5fd98b507e1022636f828d1a72070444e808f21b2226c5fd8d7b038607940f4828f053602243c58795117647bcb588b3317f219641f8830700be113c5fa967b1dce275c3f0832f06de2c5a044c6df038235ec0f280210536077c147829503d200bc146889d011e226c5fd889f0f06147c328865705f20fdcbc18b6930ce60b445c84452036022405f4445913a227ca8890b11b390be644e808f0382147c36f8d7b03ca077c0f4889b2de25a7214bc5270f124f8a146c89d011e55fc0e090031af6226c0f281e9051e077c14d8c4f2d1a5a720e0c89d011e226c44f86650ce21a14422854b0dbe00bc4038629038243b43ec975b16d254d40df8291051a0a5c01090e9154a0d0c9368a732df50a5e3d18891117208f20e0c6650ce21a147d9882d1a72226c5fd87d10382046c1fc83f7089e0feca358bf8838319c434287d123fa169c33288450dbe00bc3148807108e20b469c889d011e436444d8bfb113e2da42338c3d15aa33c414b8659038243a42e784452c6e347a0e0c89d011e227cb7d81dd0382083c1da8920852f226c45b88bb117e224417c8295052e0cf487446df913a55fc04746858ce2199444e808f2afe201c53887d52a260a3444688b5111519c68a88bdb1a722fe4c4d889b17f61bdc332889d011e227c3388c650f464ddc88883bb05fa42c46e3801f1b3d19c644d8be731362fec37b964f21b219c45b488c92a1e2b245c08a7d0efa070c7fa8b15039e2cca338c89b17ce626c5fd86f721b2361c87494fd15ae2b545c08a7d19e20ec47098bf28ccb34e444d889d177a2f6c7088bdb113a2ef45cb889b17f61bdc44e808f21b2227c36385ed1b0e2da4c5e8e6b2d2117b656d8a6f1d022fd22f3c7d90fb63ebc772890b1f65173e73c937707760bf4423868d1b8d135644d889f05360a5447683f108ee443a0b8c89f02e23eca117c795104633fa074c1db30c603a209fc9190f420ec444d8bfb1fbe5f0ca148ca1006223947d8813f1ffd07ce5fd8b69045e07cc590919315aa2aa2117cb01160e464cb3241f396662e049918ecc83272fe41b591ed166505c634b80210796245c44e81a3113620b401e82eb032608bc0f988bd02e21d8c435851509aa3c643c58a5f23be1f6228ac6bf011d13560d1889b17f6111e1c3843596622d342e28b7f162629dc5f7438796662c547518bf882e3229c34b80210796064c5fd86eb0e2a05cc0b8816d01e61ce4a6d88e915ae276c8e4838718e107ce0c989170d2e03e40f988c4845f064c48b8697076e522c07c81f390e205c43b1417fa8262fbc5d9910b11a21dfa06dc69527b1035621791c50a5901ee1d7807b01b609ec0ce805d115205fc42786c11942145411790f7067e0cf406a87551b0505fe1d7807b01b609ec6d6819d2bea1a147d5805d115207cc2118435121226d428a87ab17a2510c4568ab1198605fc9d1830109ae113c23c88e3008220b44b684470fa5134ec4d8e9684f71a147db41f380f6036c32d8b4f1f56030c13d8ca1086a24240f944359b5a0674afa805d075e3f0a13dcfab169e01ec06d819d0c421c6413d43a5920e3f721b0c191016203d2176c3a5156505fe5fc96c91d2d036e06d817f00f657d436f40db81b601ec0bf82ec86ab4d3401842edabea3c24663422f800e01ec32d8b4f1f56030c0f988f105d9036e06d817f1152001c03d865b169e3eac02e83af018600bc117891f1e26108c0f94263ab92611c07a422f80f61a14454822f0c46)) (q (ReplayFast.packedGroup 6 0x3b444d808901d2246c04790d917f622745de8bcd17562fe415d8b331cae2bd434b90c901e62c54c6481db0f3a2e5c5fa8ef717cd03ce1b78213179a2fec5d58bbd1cae2bd40ce83bd0d2e2a743978ea501e6290c5268d6f13aa27849b48f990d5602444c080f900be0084197854f038a41ca079c21321920ef45fc8bab17f62a745e6891b0e5e4b7c323805f09f238cc2b2802127ae30945fa815717cd03b6074889d0112023c39790d911362fec44f80ed024a059c01080f3035245441f68a51199e2f3458a8af525be27a402f8b6908463ec20d4c89b011227ca0cccbcd02e22fe2079c0e9113e03ca0b8ca5d15922b5c35686ab20121cb20b3c1251136023c07480ed113a02243978bfb113e462c5de8a9d172e2fe45f3850b1c9e290c5238d6f15920fb4771919a824b023c5d540f38d2e0f2a076c3b1149e4de40b340e981e62274044808f21b2226c5fd889f170261f40cc8af501d22fd4076890d1eea049458a8be702e21e145998fa317e503b644d8bfb113a2ef40448bcd17ea4d6c56a8cf117f23b8c9908be71666462c0764199913a022444d8bfb179a2ef477790d881e7227404490d911362fec44f80f3177a2f34c3e8eef15e9064e22e8d9681e703cc44e8089011e226c5fd889f177a2f345cb8b8130fa4d6c56b8a4703262f9c3ce918b13be2ccc9908bf883272eac2858e4e81e71a5c061808f0112436444d8bfb113a227c07983b70326216c0d18bf9177a2f345d5987d202a4d6a0c9cbf500422ef45e68a9d170261f458a837505c2365cc5e809115ba03e44a28177096903ce047808921b2226c5fd889d113e03cc5fa8b3303262ef45e68b8130fa2c54990806917f231dc5b4419397ce05c63978a9d17562e045448b1481e7227c0d180f3070e2f9a079c1a30042023c044889b113a227c3ca8171192a325c78c878d0fba03cca6d819317f103ce0cc86970352051c07941a9801a227444f836300763e9cb0d419397f6600c68341718d2e245c3ca88c506d6226c04481a3011e227444f8a5f02e21f7440a81930756017c7b783f72e5a2fe4c018aaf1dd505c63ca8917011e1e2c0b8829529da07ac312800d0a51064e52f81c30d2e245c3ca88c50346008444e889f1046205c0cc81eb01e60304b0d819316d105c648b87951a86297c0d1808f1136227c3c588890a5220b40b8800d03d613540f98bf8811f0a3404782090f2a460c1b58771113602240d1868921b22fec44e889f17f22ef45e68a9d0c720aec59981a921524ddc57a8b1501364da44f48a5716d227ac368959918ea113ca538a8a83532e04c3e8d7515ae2b744ed89e7128a4b0475081a904290a36104808f0daa08ba104c08f122e022486c889b17f6227444f820915b22ef45e68af501360a34c3e8d96851b023c104828d162a436448b8ad915ea0dec44e8bbd013602245e6868911362fec5a482970f423ec45cb805f0026162c9b442978da23282146c7a3076a460a104c89b011e068c5fd889f0412076c854844684131b543688a53011e068c44d8089122e1a2486c8bfb113a2fe45de8be7179a2a7415d8b3315ea0b0431c809b06e22e049bb82fb003a2c5410481cf172e004c9b489e90f7246e45288b6902ee017c5088dc90cb2593c7d991d884131e843138ac71e8e17e42fb41c181122f32047c08911362fec44e889f011e1b4c54e8b81317a2b546789851051a0824047889b0da62fec44f889d0112070454e98bd15aa33c45c08a530cae2fe404490d911362fec44f966b2a1e3d74c4d839f23be43b2146c209011e226c3698bfb113e227404481c1153a62f456a8cf115ae279c5c08bbd0d12436432c8a5330a2021457a868116d210ac5fc950f313609849d1816a8413023c44d86d317f622740448a9d21b21f745fd8b812a1e2fe20e0c6d3011e022444d8bfb113a227c0e0879d23160efc3ee824b23de568421041c1913a2ef4047889b011243645fd889f04120704047889b01121adc34490d917f6227c2d08f2314a63fc4017968903d2147c14b93e7067a5bec5b494db0522403c187819f03ea47bc4ff4209811e226c04490d917f6227445c88bd04121b54a458d7d23de02fa104c89b011243645fd889f03832ccc5fc987d17022c545e6932326b5023e04490d911362fec44e808f07620eec1de81c1017e619c41691ef0a5e2da20e0c08f07762c5404786d30762226c5fd8b3306d6436444e8bbd077a2bd404d830701122fd45fc8be7179a1fc40e7863907b626243b48767083610640e08a5126d107060e78cf113b24bfc410408f8382023c369889b011222745fd8a9d0411070604791ef0d12246c462889b011243645fd889d113e1adc3ce8021079602fe5de8bcd1f0a2bd2047c08f0da2227444d8bfb01121b4c54e8bbd17ea2fe45f38bcd0fe218e40e080bf155907062c28e2a811f023c109889b01121a2486c8bfb113a227c35b802107962ef45e68a9d15ea429c04d89e916de2da408ec82d0a5d023e58a86891236231444d80890da62fec44e879d17f22a745fa8be7179a1fc404780bf905a3a6a047c89d11362ef431c8bfb01122a745298e2b0b0a29c2044c89d0a2a436444e889b17f60474044882517b62e047248bbc811334e405f811d113a022486c889b17f6023c5ed892517022ef47ba8e48811f227c44e889b011e022408e80bf1666) (q (ReplayFast.packedGroup 6 0x29bc1944089a2a2226c86c8bfb1aee2b5467880e92556033c3488079011e022444f9243010a0d640a486590b42148437240e9a1b2226c5fd91511aee2b546788ad7148e033c0478089113a411ca7d950f119a377c1fd8415082e03a45968ba5076e490419f40e9811e226c05f808915aa33c446683fb16d2227439789fb208e227c35686ab01fa16d41f99517093a052caf08ad71ae2454444d90d917f6027c8bc8baa819f227c047889b017e227403c896722a2022486c8bfb15ea03a40678b2f05822df2067c0cf170103a618d9151011e226c05f808921b22fec04d80e901e6033c9ab8d7115ae1cca079c09b03262df2074cbc9019e2dea05fc89d177a01e45fc80bf038218e444d8089113a023c82390d917f62f6c5258b6901d24c3472d40e991362fec0478bdb038203a432180bf0c7212840448079113a411c86c8af501e62e5c35b986317ce2fd43f88e9b1c563a6441685850fa629c4a2140f381e629446b88cf114da2b5c46691a11b5503ce18380f30c72456c98c935705de059c56a8adb19e229bc7d091a121e245520b3c09f060e34f46a9813f0696257c4ed896f126606bc891832f083601ca074c0bf038218e486c83070942226c044889d011e411c5fd80e917b62eac5cb80f31cae3a947b196531ca6393c93a908109d234f47988d53027e276c6b8931926ae257c62b834b126610640d7832a827f29b41e840e9817e436444d8bfb01d2618c1e040f38c72501450889a108de29445358ad504ca0f42074c54f011e022403c80bf038218e486c8307113622748238bfb17ea03a43b887f117562f6c25c8e2b29de5124033908881d3023c44d8089017e070431c90d9060e128444e904717f62f6c5d58be72102395c3cd98971ec6092ca1540bf81122f3404790d90c722ccc05f80e917b609948e5816681d3023c44d8089113a411c5fd889f14a235c44fd8ad72fba04fc5ed40bf80f2226c5fc808f0c721284044889d208e43645fd80bf01e6396a05fc89d1136023c03c8b33017e02245fc86390942411c86c8bfb17ea2f6c0cc8bab1ec635c432488f500be03a47d884231599059e03c83b115ea61dc0428aa12ad103a64fd8cf11d7e232446686ad0d561fe43fb812d09d6177484c40bf8762226c044889d011e411c86c8bfb10b602fcc3193090d1a059c07488e116de2b5404d81ef1415059e0478079017e618c31c90d911362fec44f8be315fa026c1328d9714a235c480889fb15ae04fe21192f481d3023c044889b113a411c86c8bfb01d20fec21188cd30a62da2074c13f105a02fc1d893090d1a24647d8833d00be059c0748e670fba3b0cb7587d481d302fc1d893090d1a618c31c808f21b22e9c57580e90eb1059ec4d8e67175504fe047808900f202fc1d893090d1a618c3d089190c72226c44e904721b22fec7ef97c3194200c4c0d84db089e365c5fc813f141502fe0478bdb12320ec431c889b011201e444e808f208e43645fd889f17f202fc0b38a6b15aa1cf469e97df02ee2a1a0b3c82d00f22fe41d8889b01122274047904719e227ec07486ab17e61ef46f3939317ce2eac35d822e817f216c05f88e1018644fc56a815783de2eaa074c89b01122274047904701cf33c44fd943c80f34364073830f16d201e415d40e791362274044808f208e2fec44f80e9317a2b5c073872f134222745de81a311362fec0478089113e2fd444e872f208e62f456d8a6f15aa27ec56b8d7121b22f6c5e68bab170245e4569809f1c9a16ca073c89f01d2226c44e8089011e411c5fd98bd15ae279c0ab80791b660edc92188d701cd055e074889d177a227c44d8bfb30fa227c44d889d0112023c8238bfb317a2b5c2c38add128a2b545ed8b33134235c44f389db1136023c44e8089208e43645fd8157179a2e04a478e05036a027c49584ed1f31055e6a68fc90c8627ec1a88353036a028404f8b8112d60494039832d07fa2f3427786ac824b104476040e9913a02242c38157121e068c047808921b2226c5fd889d024a20b48f795af01d21c9c214807911b22b0423b852d16660c040a184e1077a0e02074c08f11362274044904721b22fec5b490750112023c0d18157024a47bcad7889b113a411c44f8bab2fbe2274044808f02ae2ef444d904721b22b5c0748d71267d055e48790d911362fec22784671c4a2da2092c89b113a0224047904721b22feca8288e915ae35c409280e9267e2ef2092c1252c9e56bc5d54125921e2eac076c6db1e52337c40f88da81d3068c5fa8adb14de243c44d889d0112023c82380e901da2ee45768e81077a3dcc5c740ed81da1dc40d18bf511362274044808f208e2fec5ed8b330bda086a076c90f076232b434e8cf881d3243c0d1889b113a0224047904721b22fecb278bbd1e1e190c56b8a47166603a45ed8bcd049a3dd466640e9962a2b544fd8ad713ce0dbc1a98bdb179a2f9c04f85ed0d2623da047c08911362fec44e808f0e5e03a407681a3251629548f7964f024a055c54e950482af03b407490d911362fec2278467055e2da2092c0ed0346023c0748125149e226c1c682ba824b03a40768a552516593c0d1891b113a0224047872f21b2226c5fd889f1e4e10ec46d87dd053a0a646688b33060e270c66c89c5175604942048931104e01b4326412592360ef40ce978d1f9503ce6b8817081db) (ReplayFast.packedGroup 6 0x38d429684ad01aa39d41d996ea8c13572c304468d91922334a2382890d1316ec9e3468594ba2b246164681957a25145588c4508b605442594217842e232a242c48503f919c61c9912e8ccb06741ce842308ea136c48e8fd68c3312945de45dd83ce37d4c0644c186f20c1c55989d9065a2af44a28ab1188a4cd4c228fed12a6011491544bd897661920a0c14116d112ee48282f510da43aa240c4bb0336120c24280410c3e131430c8d2b17f2226c2408b4f17ee067457a837f098212f423d8b6910520cf40a044bb88f62da42408b4f061e120c24280410c3e21240038bcd0e3a113c482889b17ee1d8c25d85dd14a61b54345867919ce208c7d78af5177a593c1bf919e8977120c2428041097644f430c45dd8906121402088490c3e24142ee8bf908f62da4240889b17ee001c3328b151ac20bf4bc68b332f6642aa332c00709061214020861f109217742408b4f08f6226c5fb86650ba222841be8b69061e113c5fc86e7232e051c599833f075e32fc9dc466591362fdc2408b4f06fa2eac24184850082187c482871d0ec6212423d8b69000e2f3444684bf09761d5c4588bf91566465c6678b330cbf4b7c02f833e8ca30c1c83e462d804e180489287f30c1a215c39d874305561bcc0c28f3e8c3b2fe4a4b88c88c2f41747b245f78b1a1aaa2f6c3b91fa1179e55d8a6f1562330c79041a38732189430f95d121f5008e812802303464c0a011c1a3204a20b421c8cdf08522ccc2e486d716d2008cb7645dda9ea3c9a2e7cccf11262eac323864909ce141c626876d17e5168617e978c86772ac46228cc3156652f40fc8050836f135c43d84da834740940d18bf70fba204c6e68be717e62eac19d8af5036e2e5c2858da08677409469586d917b61b3c0d18bf71b9a204c5e686f1175626540a3964f227a16845b49075169e4c7419d8b328b4304f451c95b9169e113c1bf8d0e836f409469586d917b61b3c0d18bf71b9a204c5e686f1132a04f40a1964f227a16845b48a392b722d3c03d844f166606dc47245a191ba244c83a8b4f1d3e0e8c67590e88b17060c74a4587a3b619642e686e5027a31f22b8cb3500da2bda1a9c04506a515a65de987d26b515963ea950b11191586020861f0e2e4a52164d25718ad0b1e3808cc313aa342c22386ad131a041a107c1cf1cfd0836106820f058e0b2481e45539cfe2bd21bacb4f06ea2c522a6c0050b2a4bf2297c9bf2126392a18cc2b7063114569ab8bbc89eb2c9c0368ae889e7011c095810689df01b40f744ed8e7a06140f744e9881a42e226ac09307fe10048ab44c98d862f3225cc639177912ae5288d71199e2b5c72786490a0a2a02067cad7019e2b6a08bc11707e5122e56a89fb15ae291c324812b0d59111e8638d53186111167298bb283f720dc0fd89fe886b34bc21a4441a5621dfa21ac95b1971082e0dd820a88434ecc4ad4413983a22b2208c85d0e850abe1578bde881304445fd43db8dda2ef21e8c48509150f2e5c2837916a50eee1d791d2868342843648f2904c256dc51a84c300fe36a20d8c1b1172d03d66e88bf514ea56bc07a86c917ee2f345cb8bdb03631bc4742417787162bd207bce8917b503d68cc8bfa81a742848cc8a752b5e19f446980f51e521b6c36488d701ee034cb8c983321d25af45ae8b6503ae3a1207bc26121da2b040cf85a30a9903d6850867d11a6466453a80f708523ca436d86c904be09840bb80c9308e0fc426484c301e905de33e85170a820d84998986d068206c42bd40f78cfa03dc5b440d387721b248cc8a75214256bc36e8f290db6097c46b82f702ee195c06483610776010439896bf2faa3c2caa380d30ced0eee0588ee102e60dec33b43618a8a3d2a0bbc2f707724cc41b081230776147c27988a50fb254d43d481768777611cbc140f78d9229d41dd83b90036020c40786db04be61b41e5933101ee145cc2343cb819215049cd43bba33229d4874408381060eea1e0cbf118064f0c60443bf8db63ca4364959728021d7a12fc6db1e521b2412f8552852b0e2414a43bda7862f7a1ddc3b90e250ede10881bf108e1f521dac8ad190a1e021d3c01b07663e0c7564295839e336a0b4c16102d203e2120c01b074e0a540208207048200c429085c90b050db6057836c852b006c1d383b50062530c28b8241040a59dc89d424184820a5412143b58a42185c2c143b1874e3f1a1d5c41528ca3aea1c6cccf18fd0e1e46790ea87075ae430f8625095601021c0c8351861033e5238d71019d0dee27a837a857b0af478e437b8a8a617a056c03f007602b21b8c14708820cfa1b7ccdf2c850d8e57786ed15e10d660b9950086971f7c5bf4341a5721cc217cc79f0dba0be2194c79f1cf60be667c897c85ab0764bca42c1876657b215dd5112f050abe32f8bc08533591c88e42979e520bec655428d810a0ecc0f38340849b53b4c16876f0c51070629381c0849715c4b4c422f810e49bc018421b83ce1e7c8de4215aa6a1e42104c797237907ce2928d3718a1076e49f8e80839700fc1d095d11abd070640a87928353072c20c8ce8833307646374193b17a2fea0bbc1bf047905c63f48c6c82cf0a6c0ee839d0e5103ce3f787ed129d03a65f08bc32c8a1bb40038bd2817f412c58d96c316a9023e0f090a28113240c23d8e2480f301e45fc808f17b602fc0448b80819f)))) (q (q (ReplayFast.packedGroup 6 0xa1a0cfc0c1170201e40038bcd114203044519281177a18e45b48b4f061e2fdc03b8be717f2100c1bc819f0082052c6118ebb15662ac4b7b87fd0ff631146b78a1104b71d9c3b4826e833f01e44518bf7169e0de45b48bf9080601e45fb8bf926825afa070c0791b9e2d540708b8681831204482884321d607f495982f509ba44f43a28fe680ef210c0038801121e1f4c03b890501822b2c0cf81fd21d617cc38f8fe723be0ce4555419f80ee1204060c077120a210c40087d3121e001cb03861f23be0304c1b8041091e5dba060c07900ee24144218801121e581c30f87d3000e18942d488a1114616141c388fb21d61bac3a5825b090a22d43cc8bf711ba23cc0038bcd183a22c4a3c8ab280ef03041b1890f04ce210c40087d300ee123c02085e911de581a03bc0c1121e210c40094870fa6172c03b922d0f221e64198889f07e501de0608363058610cc48788431002521c3e985cb121622840038bcd2cfe17040cf833507e601dc45183fb2f063054457809115662ac46788d6f119a23c45f14363921e210c40094870fa6172c003847b120e2b2c67781fd06622ad2161c0c10866242c450884310021f4c2c28771000e2f3446e87b310b6228c16188f32d8e2acc6678cf113f61aac315906503be1a3432342c380f2243c42188010182521c3e985cb086622840038ecf10e21a8447785d107e6161c2e0842c8183030448c890b1142210c40087d3121e001c5e684850f2e1e64a8982c327321e442e09731098a07f448388a319ce12fc2279031006240d44588ab1188a35bc5de863907da0d8c5038fc91ed51316060890b114222ac5588c45114636ca161c079108620043e98007121e12143cb9513018222843508799121616145e6803f0586228c15c8fe723be373c2df88b312ba1744559891b122d121640084848183210c40087d3121e001c0608797090b1e343a9922c8183210c40087d3121e544c819884310021f4ca8989191142243c3cc8021124207f448388a31fce121467384bf111a4e6413584c50f22030407c97310caa03c2490c84310021f4c450951312161614487960711fe24840038bcd11562acc67889fb0d5618e4c374921800e2f3431588ab1566246e67881df2fea26dc83449199142210c40087d3121e001c2f980ad23be5e9248bc007179a22ac5598cf113f62da43558633187226dc5d9490f90022b3a486cab11ade414a485c07917ed23de3ea85cb0fa523d603b978291e34d5c5e24387920a0e1a18cc6470c9201ac939405380a616442c6831891d357ac2e68859293a56ec216956691b31a3c7fd48c58de2153c7408a6d148e394c5248b30917f29ec4ec947d10a2416c6ff81c9189122f637d8e76837b327c5cd418f837a063a129d12904a51afe35f8bcc91770c1c85748b996f2099457348b79d6a2ee245ac7d31852167468a80308ba337142e88628913b161444e86aa9153316c993489f8b8610b244ec6391099226e94d8be691175704c4b488597b647c45d5483f8eca2aec5378ab3150a2a444a986010fd2163441f87c28beb22bc5588cc3214a2fea1d4d3a30fb21f540b585f5075122061c292c690f720ccbf54877839e4aec14a832b0266165a330c73b0cc2175c86d487190021f5476787d32a26581a437c73d2e2a0d5ea3188c886a70d5c4b5804900e204cc760404980920d4a1abc97712b6446c15983568c6f39c4c35863720f51a669038f550d3121b61ce92071eaa3cd2071cd19061e038c028486b8cf645ba3bbc8930eee365242ed2731b09005e8b88cc1002e12bc1114859810a5be222ac1851a42299422a8742909f449c287484987e2098479446298b861f4a219c843100638d4acb84330b8640822dfc84311fe23ec44698a90b7e18a2422c30d126500ce37e803311c120a65598ab119e2330c4a888e0859f4e2416740ed920603b2413c7d32a26222a412c7d307e2172c1f9482188460d0c19f83ad03d9207e3f782851d7520663f68e96902b10e455f47f3861e4eb21dfc6dd077d1f6e1c288ad15662764879806f112e39c204bc179012e032a3ddd03b082a49123dcc68b073a17c20acc8ad157a25145588c45156627d422881588f4f0e7468187a3a6ce4cea0acc30f08063c6c81f83e103ea05620cfd707033d1e8622792828f3b0bf46b9479b860e4b123cac6270f2e221a2e5c26704c23bd4020859925de37e22dfc5cb0b7d120e4568cc505150ce648e861f0c4a0104650833909060bd4c0e478985fa0eb426c4785850240b23c1c7fb18a91dbea0e92a48eb34d9caea4757922a4a2c656829d1b811d564578abb130e034467b41638732574426b8e6502c600ec10583688e931b446ee47398da23284b434735a51e4962399c05f0f2213e46ca43a780ba1a3c1d342418d1e020c120836d83220db2192c77d064a232a398c2fd1fc11cbe22d8c308e5b4ca44af4727952e0c441a847198266107238bc79f1ff51c4e89890fe8dbf14143bb8313128d1b665588d6f15722a7c4f6941d1e4a4692364cbcb000e2fc2361c8af1562342c82a8c568d770ee403b80f08d6f55fc82346b58fb21f5480285f524c91a5e55d8a6f0bce451c6b5413f9a4a179c09f46938eca4afa348cab313f633c446487bb1dd914b65368ac915ae3ccc39d88c9119a47a4b1440e79126039a256c98d09e503560038ccb085e) (ReplayFast.packedGroup 6 0x1bc409f4725887a02a20b4c0b10322628c0b4872502e9019671487a505fa019252dc6331b2527b631c93af1aa6441462e89ed1965292e5fa87e117f10be617c8a4a94af22bc5588cc3149f595cc4b4a4b94961e7c2928c2094972ccc5fc890b11b22fcc5258bf4949b05dc59948d98f3e2362525caf50fc21872524d3b107e52906198878a946b4b7c264439d873a45a22f5c5eb1b15284e36086c5006128262c085f927f51e7648e879c858b0bd4162888c93ff048402c49f78d821b1487c891d1f9a22449d88fbe93c31dac4f049f38c4e3b1a4f5c799123a0bf40ca8d431b9127a62278d0493c73284312929493c31db462649df87fa2da24ebcfdf2f8657fa4e3cecf0f320bf454c878a938b1aac91c873c938757ac28f95eb0b9a1a9473a813d03c21a324dfc33f0686079c1e446bb8a3202a40cb86ba936b4f743c68791023623d435c879f09e25ccc02049ad91b61b34acb49a1848e4b8a129c2ad04a5265628f878a93131b3c4be4787a6ce25b233dc67b0a4a0c1468a91bf0ea200bc352424d8a4e5d3c3c381e9049926063f287e3129d01de6618d0b00ed25fe8e096fa90d31bc429646238c4621a24b4c8e3107625a24bec6cd006125b61fb9517031d25a6a2f8d191861259e01d818f0af125764898f7692a3517c81c493f922624c249ec7250e420102498c8db0d9a337a0b6c16d0245249e2c38e630b15226e44d8bf492472be415788c11cde248a16ac54705a90d2e5c2834b1705249648290ea9247131425c87df02b124865df87df1775247e6498bae8147175c31c853b144625fc05191b30d590f7654289fb112e22543e483dd0d61246e36a89e292331e2c3c8879f14bd245e04f892e8d233894b96456f8c722acc34887ed1d5114de4558ab3199e176496d856f254914be43085b910c9096e449825a89571bb429742dd85ba14da174c70109550b8e17182e8918b190c462417f8f6605fa48ac30b1b190fbe07083ee84531bdc11448b588ea22d244fc6d3113d23dea4388f6921f35b41d347a992061ea2372c02b18bd1a9635286e48dcf1a9437346e18d4a1b82005c6a500150026352800882431a9409045a98d4a16a2091c6a502451cae352872a91eb5bc45e648f1a22e2f32363c6c717991b2e3658bcc8d9f1b3c5e646b98d722f3208ac1151799046e08d8bcc8b37166c5e646cd8d9a2f32392c72517991c5638a8bcc8e231c445e6470f8e1e2f32362c6c517991b063608bcc8b4b16945e647218e422f322d3c5a71799167e2cf8bcc84b7225412d48ef8b923642255c6390955231631988c482ff1dc40bf40b7816e334a3cdc3730f3507ee23681fa916b0e8c7eb48a7a5fe52c2245c633091513a620584e8913f234c8f9484b87424772421c38520190a7e14f8968904b366c48543c58f320f122fbc5b71ef10dde31985f6812f0ddc04b436f805e0dba2bccde11de1036e06d85788f633ff448547af922a28223d5c02f1d7910ce45584328d330e7434c40838d1e020a2c9c9090b251ea621c8d228ea72454838474b920626b238fc79f2ce9044e1d681128d0f1a1c56246bd805e345a351c3b31b71172e13485ca87970f2c25c46a1901a3f6a34fd83512150c9e19384c48d371af45e6468db08e23d232ac37f15e902fe018807d1946627c0f6407980f202fa074c07901d118ae03c97e28c5301e490d45f380f2212a2f4c0791819174603c8e8c8b8301e4b1f45bf80f21a6a1e4c0790791162e03c8be08b0f01e45c3456580f2249a276c0790d3d131603c8bfe878f01e41e344bf80f22d5225cc0791809123603c891e890b01e4491443380f2302a201c0790d410fa603c8bc287a701e4351438780f22ec21b1c07916710d7e03c8afa866b01e4453433180f21ec2116c0790f51056603c8bec827301e43d540e780f21eba03bd45f1aa6256a003c85b02b204e407388a100ee01e45fb8007179a2fe44558ab3157629bc5ed8bbd17561bb42764077914204e40ac80e700ee001c1168bcc8587105c2c54287a0a618e402791b31386271c356422d80f22f6c5fb8bf917ce2ef431c86ed1bee39bc5998af5045a2c541c794591d2e37cc5598ab10ffa1fec20b89fb1ade253c77686ad23664ac2116c07917ee07f66fa885881cf01e409c80e717ed04e642188031c6a04e43148cde827304e421988430292110c148955c8273200c47f884311b618a490340e797020a1c07383cd00ee210c45188a108f604e40fe86eb05862cec59888ab156634946788ea91e6608b446642c3a07a001c5e682c30c722f141af8cf71d2e0fec3ee882485872fe45f38b4f177a0dcc18388af15662ac46928cf1142242b47548c451ade3ccc8d087670ff60bbc137428782b22f6a09cc8430f9a11ec81e807719de208447b81391f5d039e0ac8bdb01ce2da2116c7fb2b09039e4508007179a12e44508007179a0f6c4218007179a22ac5598bf913f61ab467880e7119a0f4c508419fa1762de20acc84311460304116819f070e01e448290eb17ee2fe45a78b8116d20de40ac422d920a421a0cfc0c11146067ca56807917022d3c6118bf6833f01e40038bcd10862414450819f177a18e43e68c870c3e03045fb807717ce2e044518b4f17f212343ee87fd0ff6521c3ea87d3111a159444383e90b46166411a822d008600c419e8c23024e2ccc559894f060e)) (q (ReplayFast.packedGroup 6 0x3ba44568abb14de2ac46618ab313f6037c8a68565114a067c0d286390e020b04355882d0b0a4a4a005d1bf1e52002c315425f95ca09945b0400b80a63ca4485800b00fe228457d97e680ff31cc62d8ac08017014c06f88d304be5bec329865700be46fc8a686d3007a242c0748565001601fc2a083a7002221fc2bf43a7a9b622b45588abb1986261c5ed8ced17165fc457f413997022fd45ed8b69162a115457a4053807a242c07480530222579c8df86d3027202148a5868f074e52140e18f2904ea0774b27865909f2145c02188a1077a22cca0b8ab315722af45bf8be917762d345f58b132da227ec4a089450c72355c376821d13a21aac0fc8dd28273014c8df95e702720d0c0e1889b121a242a09cc053237e00f479486db0cae194c09c88a1077d04e636995e71dd2007409c43bf80a61b4c02f91bf2bce044401e854f121603a4bf38c451ade2d3cb2788b31576261c1f78bdb11721cac3e48e411b66070c1df82130ba10efe7948275010e190c1df858d2df51f263ef89228b1b04444598ab314f63114647831b1c821dec2c6844f091e1c9c09081d307ee26a41238a19220e1f222c6c3f301fa1632395caf724be2efa2c6c9d50a57355c5de4053807a014c042914b0d1e1b4c42c9485237e5bac0e1914d0cb213e424b8bdb17f6593cb398cec892f113c9f794da8693337448742c1a75e23843788bb884b71bc4c1e41a597ca2e2c57f8b1f169239b20cfcbb91692213209cc1392461053e5638bfa807b242c074803d2bce1b4c45088b3157629bc8a68b9717ea2ef47268bda807b3ca40cf881101be09d48df86db0dba4534369890b01d2159401e8085229602f40a795eb23fa54d4a42414fa9b622cc5598ab1157627ec6618c451ade29bc4878be517422e2c5f88bc716b22dcc5a486391d920c3c87890b704b64afa05ed5b704c21eac2bc839f024216a41a4403d833e00f40a78f29102246fc36984030cb247f48769535068500f60cf814f1e521b7406f86d30aca204412f96fb0a5600f4936885b0f66453448580e905822d24457854b15662aec27b89fb14de2272005c6d3229a1cac79486dd01be159429581a5237e01fc05e8497001605d2295cfb3204255742d1970a85832f945be8bb915e218e45078701196a53e4558419f833e22848df819f2bce0b04369914d121603a44598ab3157629ec537852b17ea2ef47268b968a572f745ec88c10eca1df40e194848583067c48580e92bce1b4c4598abb14de2f6c5fa8b970c1e2bd476f8b80850f123c090419fa37e1b6c36e8f29229a1b4c48580e900a6030c042914b05820a1c32d95eb0a56067c2c688ad29b62ac46618ced17f516365f28b7d16962c445b2833b28b1067eba7819f0f550a1e4598ab3156227ec661828729b6243c6018bf116b22f1c5b98b1f0c724392143c7ab1eba03f4227890f17ca2f1c5a48d7880a71b4c8df8f2916aa09d48a68053029f22945aa405381d2242c4598abb14de2ac46b78ab313f60d1c18d964f17b62f9c5a4884d0e7a18e49ab8983029e4bb414386ab0d5a163402981291272198c9e7462b868607743154b5581d2242c369914d115e2ac46618bdb187662f45c58e6f15fd18ae1a181e30c552d2637686f1178d2ce637683ec965b22cc58dcab119864274c274b0f96ca0c0c7664b07a75e2ef257dcc451b652bbe22e9282921f33b49ad8bb8921b593c8ae45c199da2f6a21fc22d037e08fa03fc80304be037c46b8f292e5e174403f862a86933eccac040e98db603a2122cb8b071e2c7a074c90b01d20dac903914b067e0cf4043803103c618220efc01f045a09120cfc967024103a648580e106ea1b4cadd80e906d62c1c0cf81df0c8a2e2c5bc8afb121a0442160c43f0581067e2e080e106ea56ec36980e906d62c1c48780c315de19145bf8b8b16f22df45a08b7515f62d6c08895e70142027c1a48ab31576067c31c83cb13f629bc8bd90b720be35622e0c0e106ea56ec369836b160e077c1b580e1160e0dd436995bb0b0e162c1f48b6924c233142e041df91ba536c2de80e981d2077c1bc8a06960f10bc91b4afb9156161a1bac375183a161a577c0e117020a341ba4ae782be512a56cc6d3121637445ee8ad3a04a2b468a68acf8de234b2397c6f31861116622c872e959b0e1455e8945024a13021decbdd077a2f62564c8ab0b152b1e676914c958b0abc9418bbe84af1e6412b4ac3801a00fc9fb826c956b1b045098ca105f6201cbc784e0847b08ec11e87a5003d2abead596fa955b167c3ec4aab91ee30fa552c1151542408c47a4aa18b4e1f4a54ec9132ee6127c78695d2870717bc1c14a998b3e617a54bced91523098487693b10d7227e2545d1cd0c9d2a26a1b88e120fe238a543c19d15064ec450984251e152a0e2d286e514250e0641b8380950350dc7ce838111c129fea1b8f9d11c220d49074a778fa61f342cf803080cb01947614a7599863fbcc394a7391c2380439d4a658ef61e043b482852fdd10f617e8d2b122610f214ec01b0f4a515414e82448c0b181441a8ad11a110c9653d8cf1064906de4118197084e06da2f6c8ab15662ae45588cf1153e330c465925710c250dc1408c52887b10f42f64373969e242c1b98b3294c3241c17e93f11f9a3392171c42514a50a0e37e86fb11be219414193df1e7a0b8a52ecab11986) (q (ReplayFast.packedGroup 6 0x330c297909b1fc6310202dc2e511562acc6678252807b1324217800b007a2fc45da8ba100b61d94319836b1a9100f65fa82d1105e0b9401e8b75199222945a1403d91562acc5588a7b198649dc452803c85cb20bc0058b77199222945a2416d8eca10bc4568e3f1562070c661833d0f421e9a0afce472506057c417816c85a3242c5fd902511562ac46618b070991094e7938a35041307a42a441bd8efa39140de416d9fc61f6c1018c568273391c941882f283a057c12940ff96862d4c5a892771689016e02d83c080e72eb45d7929f1745012e2a39367233900f65bf8be917e22fac5778b4c8017242c5c0800b166660d402580ff007a14940399209038636ea039c04b00161b4cc1a8073166603fc01e816d05f214944578ab315762af44ec8a6f128a2da418483fd065a017c32c868f027105b676288131e520a6c104403d801601ccc1a82d102da00f4039819f800e2fd201ec00b00e61b4cc1a8bdb007a05b6450885b177a05b45cb403d80e6228403988a3001601cc59986d3306a03fc4578abb14de2f6c088804b0c865cb401e8ec507f62e5c5de86ed0e562d3c8788b692f62130201ecb6d17fa2e6c01e8b5307fa118c4578ab315762b344fa8a6f0ca643c207fc073009603fc168804b00e656540cf82f90a9e0f340058b33022260d44508bf5162a2ef44568abb14de2ac46b78ab912822acc4fd82e10dda4d5c3958d891aae1cec7378d650c1a262c514419f972e002cc1a807305a256541f5816d82221bb40ed8bf481ff31e479488eb158101ce5c08073229a2fec00586d3306a2cb2039c04b00e6204c76780fe829f337416040ff97f60b448a686f100161b4c025983501fe22bc5588cc3114a064a07fc0ff115e2ac46618b4918f2067c5fd40ff915e2aec5378ab119862d245fd8bf3172e2ef4a2f82c1107243c43958d5318ae09d479440c586162112039c00b0da660d402587710c862fec2b28dc318f2031422b80ff06120ff4034816d029e2b5c56a8add13b634944fa89451bf60cb499a8a0f15460f8409281ab03aa011c4d4897300e505b666e8b0e81ff002c3699835165e33740a740c596ca2dac5b6882f15a1012e025890a813b114c353404b97ce2e0404e800b0da660d42fa816d1666044432180c50f66001c4568ab315722ac455d89d913ea2a7c6b78a6f17b603fc18483fd00962a4c440832d0ed22fd41f2804526ae09de4528bbc81ff17d45b440c5ac9e2f6c4568ab316d2012e59983fd1cb20c24088864313b228444408dfb065a190431f81c9221a24d44b8804b115a273c1fe8abb157a29bc4a2913705ca12cc229895f0dde1c4a04ecb810bea002cb9686d3306a05b459981110c8602743d988ad15662af44ec89f5128a22045ed80c51422190431f839716d103163b38b69169e09dcbd883fd018604943eb409d8bea002cb9686d3306a05b459981110c86593c04e9059115a2acc4ec81110c7e19043218abd128a2da41fe8dfb065a072449a8971009637f45a7404b8306012a04ecb6517ba2d2c23283fd196233a445681c915662ac455e89f5142243f4622894515461904495809d1bfa03fc4b580c52ffd0f963b392b1126e25ac4e0860107c90e5e1fe8dfb19620724886892b137a25ac1f286a91cde0e5a300c2b70c5a0e5a231c3fd115e2acc5588abb0d022b344ec89f5023e43f46228a6f0c020cb4702804508c51f5e5518105117517d60b688a1121617d45de46af8392505a2fac16d001660d44578ab30d5e044431c89fb0bea05b4088863900162cccc1a88af1566593c50887c9860e51da395c1831b111abe0b6811107b60b42329c6a9154514ee4af84eb144214ea0b6c16d17f510c621888e48beb20f479488d70d5a098407e83f682db242c0b68ad71a4a002cb57416da29a0b44378816d114a62f20b6d14d00161b4cc1a816d0a9e22bc5588cc3121e0b045ed88af15622acc5de82b511be35bc66189fb0c723e645738d0b12be288462e84eb89d61aaa2b1c56316f105b60b68bfa833f239422788d7109105b6485800b306a33740b688a5317a1b4c84e914c82db2fec485914d033e1b4c0059835115e2ac4661890f0bea05b2315c27518ad05b60b68b7c8863113c424419f97f6242c8a68f29086209d4369800b0c8660d44578cdd15662aec160890f13b227ec53788df089e067c06183f301fa1ab435786410c7218fc2f08b2b16f22ee45c78bbb088e43c448a892e833f60d466e890f089e0b0446f88af157629bc55989fb033e18e497986ac8b1b2df46ba8b4a8aff2a9408d8fb28ac735d45a34497892e22ba28bcb31166a39f480544979562330c24b984f11be1f5a24bd3af11c62de422b8b6088ab041463443ef86e6592a1dfced90b510e9e18392be84a7094c648400ba73a002a0d2cbd916ca2d2c3f98bdc82db2f9422b8b648247302422b8b6c81d3603c5fd40df98124d6c5e0405396822df44578e5f117100f6bf68b6c8017242c074803d00160214347834300a61b4c79481dd0cb2145c450811111662acc55889fb1ade2f6c05ecbbd26ae0244bc180fd1aad014e005803d10b2014c04291bf06865bac347914b01be242c07484970da6453479486dd0db615940ee8659017a145c0d298472f0605b4091867702c2158a0d2c8b31562330c4878bfa8017002c45180e912161b4c029800b1e52) (ReplayFast.packedGroup 6 0xa3c113863311562acc5588abd13b2330c4a28b6908ae3b34599844d306a0c2484793350b9d0b965c082e50992002c1138bab17e61a7c5f39811092e2da22a4c851129d14ee31996528a6f1f74695877d0ef6049c333406b80d649e225cc6150a79125e31988b11562330c86388b11562198c6618d1911c61d9441d90b512be0c5c49985051b09124e6618c45218e1186962958e889b20b43ca8b9687df0de45c0434b975a1d945d442e5a7a600f2113d58b007903a6380910081bf18cc872405b8b2230d201ec90b01be229407482e52e7200f402d834b044d0f965d5980716650b9601e805b01be03a411394db0cb6002c42984c90f3e0dd44568ab315622af46678cc3188a25145fd8bf51552475cc27902f106e2e045d58707169e2da458a840107fe563407190c10126455a113c0e929b60b9411383ef17f50b96a6d8bfb06ea592a113c03d00b603a4a6d86a301c258e2074c0df044e03a480283e5114a22a2113c0df114a089a129c6331ce5089e5fd8b81204a33245a740df921600f402d80df044e60d412986090dae21b2129c79f0472079c9f2814511aa33e4653422792162fec11384970991089e02d8227007a153c39b84c901d220b417288ad1562330c9d78b7904a60d2e3cf861685cb44645e04227844e2e0c5c28b79115e2ac4661929f0991089e01e828f17ea13242a7822685c310bc9f2425385ca2c3206fc05b007a037c1b980e10d460dd206fc90b17f62e04264803d0a9e002c5d580df044f2ef431988af0e022acc5588d7f13f6330c7f78f2f1fc614ea06fd56d19ba037a02dc90b1702016c452864517022fec1138bf517ce22b45588cc30926002c4568ab1198620d45b48bab30221324863814d0701089e5fd805b099200f45fa854f0e6e22945f3800b115a2ac466198bd310222b455991d71562330c7f190c712be30c455e8945188a27645d588df169e089c5998307213e11848798e05291e12e48bd80930899089e46f88ad1562330c7f191d7218e256c55e8945085e089c58a82e125ba165c1a54227a3ae22b45588cc31fc6431c4af894d0426006418d8633186226944568abb130e2ae454f8ab314f6094c8c28e71044e2bd225ac4b528c212ca297c5d70bb235fa02dcbfb1216016c5de88ab1562330cc2787010991094e4ad8a3b0b2e094c28685370f021dec3b4816c82bf14bc0af405b80b6242a281c5bb1c9d11863198ccf14f628440628505076b5b943bf405b80b6132479395b7177a113c38085bc869718cc4568ab31572333c54f83c10a1a0ed42ac864c83a7309c766405b80b62fea0b6c8571df20b7c0e9405b80b660e4485405b97f6226c005803d02da0f342a78bf51216016c5f98be717021cdcb5d902511c63f8c2309835234a4f0c697850d18810b6684f813882db05b481282d912160d2c4528cc91bc90b660b68bf51216593c16c8bf286672294c4842d997ce10bc16c928315ae29f4692877d115a070cb6242d9914a61f20b6c03d0e6e002c0b682d909820ccc6018c090fbe2fc2260c92117810cce0b6800b0e6e00f416c890b1cfa60d448f834b0a9e130494d890b115e2ac46618ab9153e2acc4ec8ccf17d21d843f287e3270e3fbc7f18c571862256c96b90f300de269451d83330616184484d81d48983242c4578ab3199e18c45fe8beb0fd642b486142d9879a153c4858bfb177a2fd45f38b810a06016c31888ab15662ae45588ccf153e330c430885f270e0b6496d9835098106b6a3993ad035a04e202dc05b1759140e19b918711562acc53d89d910862ac46618ccf1e5e0e04721806f00ce140a0b6c16d1215131621784c482db13247938bfb001640945c085f5085e15245df8921177633245a3816d06d60e3c19e81e3161917d65e08549a72a22aa262d33b067a0ecc02544c18db231021e0ca3b078112e66618c451a323f8c863872d291d118e53d8ccf14225b94652403d807a242a229c3791e3500f65fd803d17010d36318834c81d32b04793403d81d2115c01e8b69089e0f96adb8f26857f0454018428f80162eaa10fc7150081048e5de8123172d03a601e800b01d234ec404882d0fa61f54b989209051e3c9a074c0e91a75057e93d886481d32fd40058bab043e2f9c4558ab11986057c5588cc301d1053631988ad157a25145598ccf072e053415f84b3025e39c21e0c59704a50e5e319906c84a718449da886682bf20dc32d873702be2e5a10fcbe717ea002c5d5825311562ac4661821e84a720dc4558ab119861cdc129815f171d094e9ad84c8843f3cbc5de40a18e1602840fb415f8a164dbc98b40e9a18e132201ec03d01d2131460194dd043d05568bd90b48247142ca2040e997f6242c01e8123170222ac5588cc301d24a0a091cb850246302410f84b8807b242c39b800b17ea00f46018b8317322eb44558ab315622af46678cc3128a05545f484c90c66230c8638fe304a62cd4c1a87db23ae25544af93b518ae266c20784b703125fdc4dd84fd01890556005803d175a2e6488f84c8807b00f45fd404d809a05544c2403d97ea00f40058bab172e13245c088ab1562330c7238705105e2ae454f921102be2cca168cfc11159016e6498ba916521d94c1a88ad1c7e2acc55c8ab103a207245428a9f198604e201ecbf505a200f402d8bfa85cb22b417091d71a5a2ae45588707153e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0e9814b12162a6c5fd81930c8a4e845be41938f66216c45783fd0de22df45a5830f0325074e4858bfb06e61ecc42d81d307fb22bc5588cc300a2163431983918bce53e20e9c3730f66216c3788b7d16962cbc1838c23032711742498ab08297049401e800b0636064c2c3858b17f60e1c2f484bf16d21bc43199453085e2b5c56a8adb148e27ec53786ad124e03f46819517093a052c32481d300be0dac19f41d395ae279c5238ad50c66122c32481f7009209fa0c9c1d31886064a0e9cbfb024a00f484e412592162e045fd8149009e12b4c07828f0292013c2568125306a22bc5598ab113b227d46618b3316d20ff40e99232824b05240278125095a00f45b484b5071e0e4458a8af50d9a1a6225ac8af1562330caee9232895b200c2bf86cd2b2e0fdc13086cf006104960928bfa85c3060c20084b2824b013c3d9814910b600f409294db17020b845ed4125809e05240929835115e2ac4661987d1006238c41686cf14ed04965c0803d0292216c027812529b62f6c3d982e088c3225c99c831285c32d3c5b488ab06f20c3c8808ab10dfa08266618c4508c10496401857f085e0fdc36786cd2e0d013e4858bfb115600f40928b1b009d04965fd83cd009e0a3c199812517e507de3198ccf0981049662186f111c2354c5c08839218e13ec61888af1356263455984f31e8501de9d08bda80a32e9c5bb94531689013e5f98051114a013c01e91ac809f01444528bfb009e014401e8bdb17022ef41a3876b0eda2254147965705c260d459988af03ee4efc5598ab113b2330c7f78f2f1aa602647888f03081e516a028cbfb024a12b4027828f00ee0144c1a88af15662ac44fa8cc315521efc5c08b3313be401a028d4db0cb61db444a8149102600f46b48375115e2acc5588ccf13ea330c6228aa91a3220ec3df8bdb169e2e048038b6928be014426a9352824b2fec01e8077051e013c4498209306a22bc55e8945156231146618ab313b21db444a8bdb317a2d3c5c08b3330fa517c37d92c5024a4cd478844ad97f600f425b4209885e306436786cd041239c2027c04f17f508261048030809f12b4452804e861707a44c4404f895a0d1c147803d001612d4c1a8b81115e2acc6678ab11ade330cb2b8bdb1aa62384a2f8bbd110a2ccc41c8e3d1afe013c7818c31061601b427144b5895a0b8401e96da85c30a3c03b82e10d9e1b341ce80310c1207a4457933b1566017c6678746895b2fec5c088ab1562330cc5e88ab007a2f6c14784b70cb6052442d8b4f157a25145588c4515661bf437d845d06f24d2c471895112d220ec4e584ad112e45b483d958d030a12d2256c83b15664d2c1bc8abd128a2aec5378ccf0dfa1bec08f892f0d9e1b3473886470a0200c427e84ad0c5512de5c09657317a2b5c692867280ef01dc48544ad830604cc66084b7096628ec154895a864729ec2568851199e1d9484f911514220c34939864b064658ea03bc07717f507363b287eb039913ee31988e111ca431c91988390952111c39e898d14da29ac52384c193f619242798c6a886b1cec2f3843485372aec5378ab3199e394ca334077970222ac5f3803d0536002c0a4885b2c9e2eac2608bdb17e62aec5378ab115660d1c4528cc311c220e4a2f8d53226235bc6678a7b177a221431880768983343445541cd839a1df203bca1120da013c03b8f031bd6061421a874085370a6c5c04443a2da284214dc3330016110c5d5814910b60a6c45298828537593c5f388a517e6237c37e86fb10764c145a7837918462acc55d8abd14f6333c5378945053512b670a8548888700f4b2b429b94763854148894f0c02382c30984b30a163bf2148c7eb26661df20d6d6091311052648581ad007a15945fd800b095a07fc65b983502920a4441684c116fa2c94567822716b6110caf7829b0b59130601e8565035a12b4148882d03fe60d44568ab119862fec5ed8acf1d9a1302148c809196e05243ea87d30522349a256c4ad1701031e0639652895b002c01e8bfb095a60d45ed88ad15662ac46618bab16662fd427d8be6895b06b401e856517f6002c1998bab11562ac455d8cc314de451c2564617a3ea29fc39e44ad91562acc4fd85f528be38dc3788a5b18d612b422346019c161d0a2fac6cf0d9a55320d6c1ad12151766898921d129d06b64558b811562330c0d6803d17f640942b28ecd06663444260c22716d10cce01e8bda835b22ac5c0803d17f640945fa81ad17b62ac46618e8909820cccb1944c19562330c559945f1fc64b4c6188a2f17ce129e5428a7b0bb2383a0d6c00b007a2fec5fa8ab119862ae454f9025035a2fcc4718e2f14ae130425388608407595c69641ad9562330c7668ab9153e2acc5428bdd17b224a446082030359176694291e08ab32cd47a48b2e89f729ec4ec8843199e3f8ca2f92d3213e125e6188f1122da594a16ccab119862ae454f8ab3150a0b6222bcab119862ae454f8ab3150a0b645ee42ab885e236a113c9ad0d9e33e203bc6f70fd601dc4a7403d92162fec5c0803d044e4f4cac587b310b622ac5588abd1986251426490c70555113618483fd09f637ea155d81116d22cccac788e305564602113c22717f50ed6186927307690b960e786330eca22c49768ab306160c3453d8ccf10a21dfc29d9272844f2e0401e891105ca204c26493d30016) (ReplayFast.packedGroup 6 0x31140248647208a139c0da8992808b0494025804d00162eac5c08b4f007a04443198007025622ac5598ccf0c8e192455e8945156227d45fa83790a0a31143198b6908a6389c22882e10cc6027402283ff24e5052e132937326ae1cac04f9090829318cc5b682af17820c3c8e885b31c7904ae3198bdf16962d942328379061e22ac6c28e71216a2acc5588abd0a1a14143b489f5188a25142298049013a4ac420083ff129d04965f38b81007a2284147803d009a001c0888633085e1ecc46e812511562acc55c8ab1157629ec6678a9f14de192402f933b067e070c1b58b4f0c66191c2828d6f188a04ac319939717ea2ef430387f50dda4dcc50e85d882571ffc3be8895177a2fd4967872b0c0e2104179412580962f6a026c03d11460132072c76515662ac466789fb142235bc33186470d560c5c7cb850b20e50356451803c809b00f4088800b01ca23fc075804d16ce2dfc5d48b4d0c660c3c06a8c22809b00f407288ff01d60444005804d175a2d445b588ab0c660bb206acfbb15650136025803d02221d9418d80d50c6601345a08b5b061e42d2026c03d022218cc9cb876510b601344558ab315622aec6678a11024a198c53783970c8e0c3c18b87eb0a0a2d2c42e892f030611f2092c1110c66333c3b28a11062e191c2828315126628fc1ee858f061e2d2c1cb829b1142281a026c633272e1d945b28b3f18460de45598abb009a39c2075c42f055634ac73a813d12d9035601e81110eca23fc42d88dd00162e9c5bb8b4506f222bc5598ab1157a29ec4fa8c451ade251406a8b5f2fca114c18782e114220a4407587dd0fd2236c4a983fb04a24432075c379115e2acc3b28a110c822af44a28ab1188a2a1453d82910e4e374c88687c3056620fa06ac00b174e00f447f811101aa2284575826517450396025803d0222002c0728b7f17b22fac5d48be9169a22ac319837915662ac455d8abd1ce227d44fd8a85023e311453789450ffe181c075856716ce0b848228049061e43f404e892f12560ffc61889811ba620cc12787c681d704441bc86331ce2017c217933b12da03f46ab88a117750396005804b007a044418d80e511562aec5378ab1188a2ae454f8ab3051e18cc07583cd0cc60694303812517062d44193856d0ffe0c3c0a68773259e30c2092c6331b0a141430387df275a0c3c18b8b4112660492075c00b007a0444025831b01ca22ac5598ccf051e0e5c3198abb14de2ac46228ab9153e27ec0758b8317ba2d441938b6b14b61ffc217805f1b0a181c99d850512da03f43588595146e28c449d84610ee64b3a075c00b007a0444025831b01ca22ac559828f0c662aec5378ab9153e29ec55894730fbe383c07581a5167e16c436f8b5b024b21ec3ff895e81d7012c005803d02220c6c072828f0c6622ac55994730386333c63f933a81cb2f7c5c28baf17fa2d4c1e58c230c661d944d58ab315764e5c026cccf023e4d2c5088a6f072e191c2308505147e24d466089711e59012e01e89011d5e00f4451803d2b162404759804f16d2126c3ee8111009618cc0728b7f17d62fa45a6856706f20c3c4578ab315622af466789f513f62a1408f90fd188a25142298e27013a10041ff8a350092374c35883d500990276187809d254211541f140e5807a044402586332b162404759804f16d203945c187f31681039601e8111009618ccac589011d66013c5b4849b0fba1cdc07580e507960c9c1ba80e128e622ac0e18ab3071a526a072c633272e22bc7388ab315722ac466789fb01ca2a7c3318647072e31ac282812b020a040c15b892b05be0f0442b85db10c103ae01e81110096562c4808eb3009e2da424d87dd0e6e0c6c07583cb064e51cc0e18495182d03ae3199397115e39c45598ab91562333c54f8c450cc6191c1cb850501ca50740758b510ada0c3c7138049259e057461a40eb8cc61d94a3985eb134628ec308816c81cb2ff45a987652fd1013e24d8111085e3c9c149866d27de0fdc247800913fd012e01e958b12023acc46e800b175a2ebc5a28ba928e622ac0e18ab9153e012c5b4830f275a2284479404b807a10bc025871d18c63c9a025c00b16ee00f4ac58baf09361f7421784c526760cf4585804b01d6039477c85ff1da500f64858bfb009e002c01e8149024a052cc1a8bdb115e056642d87b303a62eaa0a5c04f02b207fc092800b03260e1c3198bfb007a162c37885870292052c5b488531c6e400456a858528f105660c98159024a002c0c983870c662fec01e858b0de2161c18d804f0f66052c5b48e3713922b5c56a8adb0916291c4fd8a6f0c92191c8368c6b0d56249c28280470baa16540388975146d052e092800b03260e1c319803d0b162fec378814b085e335c5218a690c92249c02f8f4f06bd064e5fd81250292013c3d9885b007a002c0c98b7716fa0cce0e988aa8327064c0a58125009e1ecc0a4885b007a002c1c883330de252dc378863307fa2b5c56a8adb148e27ec5378c610c92191c3558c6b0ffe1cec2728a3309e50ff63788633218e33b46a988e1095237542f089c483a71bc431981d287230e444554193829604940a4804f0f66216c01e800b115e2ac466190c7072218cc0c9833287232ac46618ab313f62e9c6768e37089e2d7c68180fd1aae45ca0e9c3911561064e37894f8829704940a4804f007a)) (q (ReplayFast.packedGroup 6 0x3661b988af1562330c55989d90c6602d437885e703a607dc470898d070102d61b98bd916962bc45978c81060e3a0c3bb8c2a809b01140da800b11562acc5588a7b1986013405a80d9075a07c480986f10d9e1b3401882f703c6077a0f8c00b087235743c38da881b306d44558ab314f601345588cc303e2036407f902517565a0c61e844883e3002c02281b5052201341b9801f0d9e1b3401882f72c96113c9728f6d087d02ce0fa82b2809b013400581f1075a06d400f822d0d9e1b3408980310a8e02ca026c04d008a22ac5588cc30441013600581f1075a06d400f8d5d009a36a49b38feb187e131c11697a904850acec09972083eb608cbed88df2cf107c60058045036a0a4436686cf0062203c66f82f72ee2007c149822d06e622ac5588c4519862da45a78c3d297a20b40fa81f1047d0aae5ec8bdf1696012c5b242a58b4e0dec27b40b981721a6a14dcb4d16422b8c5a1806d26850a4e00586cf0d9a203c0188261152d0a465d588ab1566333c14891f515f22bc44628ae885232cbc59b88c5164d06d60da914c851f0dcc16641b5836a002c36d8ddc84f3404c37881fe836b06d41b988af1562330c0228221a13a5f720dac00b036a09e48a6804506e622bc5588cc315722a7c5598a85079a3ca413a8d1117ba2f7c1108b2e84f345341b988af04af2ac4127ccc3049d09465de86391e71093e0058429008a42742184249a2f61dea115cb53055e44045b6422581ea002a110c82f159e2f644609473039204e210ac6f1229907fe8f28b64836b089479441938326002a0d2c5891629064e1d7822083130ebc0ce82208297337406a4045808a052a0c1c15d166d05b60058439292505761b98b351642120c591414b80164a2c0a540678a1614e486b80672561052e5fd8be70da62fd44558ab31562330c5d5814b0c6613220a5ca8514f62fcc41794731c1e47849418e4719224eb40d582ad04f20f5c2ef41038016128446380671dae0cb4142841e81ab2eb42679282818f4a2c005407f8c663ed2025c8af1562330c9478c452602119c8808c3d21824c5c1c0809f0cba0552024ca2530622d9ca759472808b295400540438c66333c324864720de27ec02185010ae9010e3198ccf13f641bc32489331ba6263c97e403d999e07dc837908a8017242c5c0804501aa01fc01e800700862cccc1a8771022223740058103115e2acc5588abb114231146b78a6f00964584024404b975a012c5a24045970200f40219835020622bc088828f0c66031c1a388a50089031e021803d166660d408188af1566333c088828f0c66191c27c8abb14de1ffc4ec80c702ba01fc3b888dd02da1ecc90481c30656103c5fa88af157629bc3038ab3199e18cc32389ab00ce47d45588d6f188a2ae454f8b4f029605240a691cd18a905b64578ab31356019c55d8a6f156235bc622804997e601245a7415d808600f43e48b3282072e0401e88a317b60a3c01e81110c6601fc4808f4507f63474021972d166660d445789bb1566333c4ec8a110a760cb4033807f007a24047a283fb00863474b968b33306a22bc55989d9065606bc0888b69169e114408141518de6054439e414d92f230c4052865080930c1c3ff8ccf23ea18cc87e811f142224bc49984ab12f2263c05294f120fa01240fb410393ea0f8c08183e113b222bc55e8945096612c40c482a5132e26e449590fd089901fe48580d500fd04ae667853b064501fe021803d001601fc0039835166604445f38bab170218cc095414b8c0e191c37693731c9a45ac630908282933e7c420412b915e2acc4ec8a7b215a04ac508830716a6210c4a1412b912a22bc55989d9199e0e5c44090ad0ece04966268777065d04162558bd881471d941838c2a80ff00f4450807e813b14c4508407f808600f459988dd001623ccb27983511622ac42988946809f2404ac58eb3009d01362178e3103b21e8a024c6ef0e5d010e485803d1146010a022cabb14de2ac46b78ab313f6333c5c08bbd0ffe191c32486ed26e64d5c7258f0522d615440514043807a228401e8111051e18cc022804910123d8402188ab156627ec5ed8d8509f208542c294991779010e01e8111051e18cc022804910123d8418d83cd085e4f8403f8c73183206cc62d8041115e078473887d30b461664559804300be161401889fb137e049c061807112d6262c97e4049807a22845c0809d009a00f4088828f0c6601147b08771063622ac5598ab11576333c6b78a6f0c8e13e4024885b1026095c1ba8bbd0dda4dcc7258f1722d614bc2fb4049969e2aec5378ab3157a25145588d6f188a0de4024409d809a0a3c022803d022210bc60c89ab115e017c559933b13f625b407e852a809b00f40228f6117b501263198ccf0c92191c4fd809d08a20c3c78d82e10092284408284e7036a01344c94105855e2f041158148813b2d845b686ed0c0e39348b5814a809b0c3c87e8a8513f627d408f8a11013a0ffc026810502060adc1ea8dd30fc62612026c6b10f820f9a025c379115e2af44a28abb14de2ac46b78ab313f634944798ba3023e1bb4177937326ae1cac6ab873b0d56027c2eb85911ba624bc49a8c3108b25064999824913220b4c4b183ff020d011601e88a3007a01343d98111001604940228b7f17522d342b38b67115618cc1bc830f15662ac44d58a11199e) (ReplayFast.packedGroup 6 0x30f432d80e282570dcc02288ad1562330c013972d009a002c069810f001601140698373115a2ac46618ac70256119c0deca072fb904ae005804501a60dcc4568ab11986604cbee410f9c422ee438082aa81b30724745402797ea009c5f340b58c1e0a0a013c0b5009a030c022800b037a009c03d83af214661dc6d481c300be51cc5cc8bad052a3912013c3cd06e641345598a7b021e009c5d5812b05020362095cab119862acc1b9855902aa04ac5a8402786e641345598a7b1562330c1e68643041e45341b9855923ae3b2c0138b50837b02d4026800b077208b403d90a330ee22ac6d481c317562acc02f947314f62e640de8295912614e2116c0b5079a01141b988ad045a45345d5829516a209545904295808a0f344568ab314f62a1455c8a9f1562330c09c822d229a2eac140c8ad15662ac466192d3286e3e744ad893b186227f451b8103094e2cd2116c8ad156629ec5428ab9153e2ac46618d1102732f7418188c1165e21446488e3b035604e205ac0b517cd088e0aa8baa820727646678307213e45b4b2990b5020645ea0ebc00b08522122013c8ad1562330ca1b8c451572250454f8ab314f6002c25088c7060e43440e7829512b633a409989fd083e0a042cb80270446219c8908557145102d60058429009a011414980b506e601ec1a088ab17562ac43198291272e2e4a05acb4f115a2ac414983cd0132055405a8baa82ab2ac46618ab30de2075a05accc3001610a48a686f1086102660228bda809b2fd45f3804d169d015604a805480ef35bc39f863926ae165c3318095013245ac124404d809a40c402288ad156235bc6228cc3156601dc05a8bdb02aa0accc1194bd21820c3c2338d871f36038c1c08a0b01262c348bd81f90885055681888ad15622f6c6228cc31566196c11686fd0df62eac5b4928f297a43041878467187a038c6188b1503f2024c8b68154845b40c416641d79f3a2a044c681f6816b01348188045115a2ac4661807717b62b1c23381d72fb901de5fa8be7016a01dc005804d206222b45598ab1150a330c1168bf2852318cc66b422da50620bc22789a11921083e4568ab119862acc5428b11162e391c41791e127861f7c96986f10bc6326205acbf5009a41345598a7b00ee02d45a680d996a2621c59040b5809a01148268ab314f601dc0878abb14de2ac46228cc315722a7c4ec8ccf079a40c405a8bab04421bf437d80d90ec22fa45798b311626238c03685ab08da483424b40d99562330c5598a8514f603648c38e7d166a145c5808723286e1f0c71f87c5039a071c2ef40d99566276412a8b17041e2bda05ac04d209a2acc53d80771562330c4ec9031008a043c05a87611d12453205ac045021e2b1c8a6846f08da1bc42ac91d7159e391c540830712b6386458b829524ba21da03bc045016a01dc06c909d04590366026807711562acc66780d9169a2d145908ae3160601b4147d86b052903665f38af501b222ac55989d9051e083c599428f809a2c5206cc077175502d6026807711562acc4ec80b5045a03645f58b5316322ebc59b820f15f108b600584290bea1b3c366803104c256dc1fb84c31e6d03660228077009a22ac55d8a6f1566276453d80d9045a40c45a68b4516422b8c581806d039e1cfc14a93810dea4ff444a8eff24e508b6022804d00ee22ac55989d901b240c411688ab156627645998b1517ce073c2a9422d91562ac46619403188a2acc4ec8ba916522c2c57598c3060e1bd498092d3045a2a0206ccbd916962e9c5788b2f041e2c4205ac04d008a01dc4558ab119861ecc1e695c111ca113c12b80d9016a2eba12bc00b187e56dc9b38820816b40c48eb88ab1562330c6a988e51566276406c80b517522d145948b0b15d6630c540846f060e1bd4116c95b22f621da03bc077229906d65a588b715e101de0058341009a095c826404d97ea0114026807711562ac4661909d188a2acc4fa8213036a07d632a8b4e836b2f6c37d86fd16d24a3c4af8955135e26445a78109a97a43041878467059d01dec15804d801601341d68045036a07c46d49367187e113c03b8292809b0dcc4578ab11986042402681dfa04a61020a5c14b175d013608481b5008a0dcc4578abb14de2ac46228cc31566276466783cd175607d411686fd0df601344ec837317d62d4c5fe8b3715f21d94183806d14221e6c9c09306809b01141b981b5115e04241e68bab03ea2acc66789d91562330c6228abb14de08b437d804d0a9e077c147918716622cd45908e55094e28bc544428f836a0dcc4578109079a2eac5f98be704ab2acc53d87df10a20b62116c37304422fac5a98bfd166e2be418388e700da26ec97d8e830e7e23841428839228908861b98e4716a22bdc59a830711ce26ec741873f050a3f4a0facab314f62f645ef8bdd11822cbc428845683bf0dcc4578abb14de2ac46618ab313f6036405a86f11c8e354c1bb8434821301140da837303be5cb40fa82ab0f6622bc5588cc31566276466782210dfa1bec5d58b6917ea4a3c599822d12aa44cc4c8906f021108b602283732e5a0aac5b486fb0dfa22bc5588cc315664a3c5998039138260fc4fa89d911be309c1f38be7080a427c12a422183be0a3a0fac373115e2ac466180b50de25f7205ac373115e2acc4ec8ba70c6602d20efc7b3036a01141e68bab0526))) (q (q (ReplayFast.packedGroup 6 0x2ac46228cc31566276403040ab800602641b982130002002c2508329115e2ae45588a9f19862b1c03b8e47014f5a84141407795b2002a030c2211755000e04c800100060dcc599806103860794034c3730a6222bc55d8a6f1562330c55989d9199e002c250832b065e04cc4c486f1169e185c5d540618002000c404804524123d943cf83d32e62617c3e9882d0bf617e45678027817219da001c00b065203d2000cbf517ce009c00580011a66000c0e1947317e5000e000806100062f9a030c027001634cc98e8439008a3d548a5880f00c25bac03481dd0fb2170c6634069add657240f6802f0fb21b842d34061801610e40138f55101e34cc98e80450d32076445586cd2b922ac437c8cc3105a015e45282c08007009c0058001073234cc98e80450006018404c88a511562acc5588abb14f6330c537928f1f364b4cb3c8c31089e01dc8a680570d9e151a02bd6eb1c1a015c35a836880c3000c0058027000210e47748099114a22ac5598ab1157629ec6618a6f251e3e6c9698c3100ee2622001c0270016000469980032dd62da4026c00b08ea4b92001c00b1a6607645b4800b08ea0d0412b40018002009c02288a51ea100060008027008a0264001804d01860d1c4558ab11576330c6b78a6f251e3e6c96988a51756595c5de8ef30155000e01380010132030c1a3800b01a622ac5588cc325a601349478f9b01ea153c8a688ab156235bc66186f1177a4d5c4f680031e05013604c802716d201261a3800b09420f3445280551d121bc44558837106a16f45588d6b1ade056c28a4001804e0d1c022800b094201240268bd915e62cc45d4892d00da0e2c5598ab9156226ac66789d9153e2504661800116ce01543b08be91c8e4a0c96986fd1ad64f7c158810f16262a2c2d5920d0ce245846f68e170c6a4252000c92d1576261c5588cc315662764667838b00da01a49478f9b1bfe0c249698c3112b6257c4dd8e83134a25244bd840503aa315c72180010c9e029c28392e680ab002c23a8a392b6e03fa026c0450092009c00588ab1566333c4ec8a85009a0184874805508ea2eac97282470206461c6488b3482072acc0d28ccf04aa15c41478b1680c30114024804d020622ac5588cc31566009c688810f25a658cc0308b6923ee28bc09584a7025f0e2c57b4061808a01244558ab11986013401381031a22043cb1992d315662da48fb8061145e04aa087c00b074210a423a8a391ea60454785897c80c322ac5588cc31f364b4c9478c31145e2acc4ec8ccf021e44cc030832315ed04ae59a8559094d043e5d68337159e129a081c8ab1562330c55c8a9f15662a144ec8a7b17ba2bc45978ba702720e2c09540ff822a25f202ac1a52e125d9c5728b2326be3a0a026ca4d008a01245ed88ab1562330c969804d1566333c4ec80550dfa2da49478bab16662bd4030c309226601b44dd8405228901564558ab119864b4c5598ccf11ca2ccc5d58b6923ee2bd484f9174809b002c214829305222eaa024cbe7149a0114024805515a62f74578830311822d94597804d12ca0e2c45683bd1caa2acc55884e70b6e330c45f83cf250501565268099008a22b45588cc3158e01243218027001603d42a788a516d22bd44568ab119864a3c9698f9b12b647dc5598abb14de35bc1018a1513b2237c5998bbd061237fc2cb805509ce213a02aca7b0ef6092444980612366015203bccc3251e4b4c7cd895b0de22bd403b8bbc80cf1bf46b54049804e01140058a391ea6012403381a48093009c02488ad15662a14013800b08ea4b94123902519222b62033c00b08ea10a41d08f0b1e5101365ee8af106062cbc648838b05a10126005847503ad009e5fa8be7004e0134005804900f6019c08188ab15662ac453d8cc301fe0354224828b17e5040e033800b009a012421c8027008a0eec0e1810318860854809410397ba23040ff8d4b1c75019e005804d009201ec01380c30132019c11288ab15662ae45588a7b199e28ac66192d302062cfc5a28b43251e3e6c285860f12b6157c4a48015043245c2081c0990092002c026807b044a22ac5588cc325a62ae4515806701860df47ce943712b6252400a8bab1aa22e5a033c09900160134024807b004e22b45598ab11576333c6618a6f044a4b4c0338b3f168a2d0c9478f9b0a16183c4ad8f950c9e1d0c097859680cf22b45588cc3001601ec9698c451566333c53d80c302aa3e74a1b80671862040c2338d870213038c61e410396be2d748b89397038e45b2033c8ad156231146618ab914562acc4fa92d31f3a50dc618895b12be26344a489af021200545af8d5116b90126013804d018601141b9972d115a2acc55889d919863114087806720261bc48a6814b02ba0124109810316a22cfc095d1330645019e022804d0186009c1b9972d115a2acc5588cc3188a2764087812b00ce2cfc5908b4522664a3c7cd92d3213e3c4420281d11e01019e0958045009a030c01383732e5a22b45598a7b13b22ae44a08ccf118e083c87497092ece2c145918ce91d3a3b5c8369653216a019c09a420f808a009c1b988ad009a030cb968ab31562330c622810f025605541098103915a2acc5588c45198627d496994372602256c618895f13fa26344d781091646040c5af41559562330c3788ced20120554267410f96962d94087930108ce) (ReplayFast.packedGroup 6 0x4a0c375844f136901a6283864e80230dcc024800301860004022805700222db45ef822b16a6119c32d88af22022acc55886fd19863114071968280230004024805706e60134001804500225c72030c0570662414202bc8090016262436681348023002c1dc801100ab1c7c4c440118526002c404893120a222bc55c8a2b172e2f6c307801101aa26240f282f72ee2605ca284011802208c4305855e809b4534024cbf500c2000c000804500d243a4024807700ae0154087800b085222d4026819714be33e43c885230dc1015602a8e89244a461a024c06900ee0264024971c80ef0184022806921d20dcc04c8103115d01a602280b300060004404806900ee22ac55d8a6f01321bc4689407780161c7c3cf801b1e2a1e2c35d85192ced01a600088090016000c1dc806106e60264034871f0f3e006c78a878b0e4a02a435d8519032e5444c23817d00fe01044578ed91562335c135406981321bc41b98001101201844578ab11986238441687d32e624824ba381c300d22cca030cbf5008a02ac030807700ae096c91290bd1669015e1818b2f00ae489466e4077800201840558045101201dc52f87d5105a0432030c37300c2096c04c40558de20152030c0ab00060004022800b1012034c8268ab119860b0441687d514be0182055c001008a02ac05d9025021b015c56b8d251d122b2205dc37301321bc400080ab05f2015656781db0f59009e09c812a80072fd400180010016015469981e91312000c005802700aa4c749b38a39000234cc0f481e100be0e646d88045017604347448a5b066d04365788ba7162218cc1c98e7081772024aaa83710b861b8202ac0450006000405d90e9021a01545b48139801628e4026811b13121ae412c825d008223d429f8fbc80ab04340228027017606944578abb130e2ac46618ab914562a7c87480550006000409598312ece2c8c5b28ae5160a2d744178e4725a633ec30786fd03020b74432412b801628e4026811514be33e4198878c821f60c485e8b6481770154022802700060004812810f01762f6c5998b6906122eac57a838b125a26ecb258ab31562101420383cf08d611a44ec8a8519863a0c9698f11217206bc8968bf2821f01541098045001612844558bdb15722ac454f8cc32c66029c94c410d80aa011405940bb8f3e002c1d0842908ea28e40268f5303963c2c13680a9040a043445280bb26fd02ce81280f680ab009c001800101660154b8e805502561e7c0878f648257202407ac9890d9e1b34ba397310a521f4cc2f90050bf6529434d40d58016337c21d84d1155a167c8a19535047502ce022802700060d1c00584a10166069487488af01aa02e655886f11986354c34b88e4816700044048003001602cc3cf8f650f16079429185190e4a02a409e81431472072ca9a9399077d02ce022802703622bc459792d5174d009e8a680990de23b748a68001101202ac8df807714be1f5441681a5159e009a03bc00b00c3482429280f4804f00048df80ab034a01da001cbf5000201140019031016622bc5588cc3004e018405c81df001610e466581f109860fcc9b38f5d131101860058027087201140008061131207a40d940618002002c0138809000640c44578ab1198602643788ced11c2113c4168aab2fb9009e02280b3000640c44578abb14de2ac46228cc315662764000800b027204ac04c80610dfa1bec01386f7140e2b147c6928715da2c345d1846d00da39fc90688d31862070c8b68c2e804f026402280b3000640c44578ab313b22ac46618c45157629bc874813900c21bec37e86eb0256000481286e316d2009c2a78bab166640c44578ab119862ae454f8ab3199e2d3c3b88af500da378c3278a8b0c6a1444a1b90e0804f1b3411388d300160cc4013862f14be1e2c97297311b7e17f49d841398006002c000880902562624366971d026b2a442d286e4825702cc001804521d240c445780d50207088c5a740d5808a2bc45978253174d02ce00091bf229a02cc0018045209e02e66888bda8167000c000804500162024059904d1562330c07a852512321f5441682c1229902ce0008809001603d4292886b0db607cc8a686dd123251b41df4077808a2cbc51288ad16ca2ac4127914c800700040b6821300021dc40228373000602cc03b88af15662ac466789d9150a330c06a80b90de21bdc37e86fb140e3e345df8aed17462b14236882f00da528473f895b12760a144d18a3703aa193c3b681ab26ca1f2a06ac373115e2acc6678af1165e2ee46f78ba680ef02cc022800306e6084c000800b09420be44578ab915622a7c661874d2cf601dc5ed80b51c8d02ce022800306e6000404c80ab115e2ac46618d6f01aa0a4c05940d58de201fc79c40ab9012002c69b80f480070dcc00080450006026437180ab115e2ac46618d1101721bac08180d50305040e087810281ab000c04c8373115e2ac46618d1100020354087c1e5131103560228003013202ac05c86eb06e622bc5588cc31a222ae454f8ab313b2333c37190250426000400584a102065cb406a964b050618343078b970f3e043c3c984f92f5d043e00584a10fba33e4430812705523eb462941038016089c013879f11a626243668f1505ee62dc10889b501ff130c645402787a6234c36687910a525cc4278802681730dcc4578abb14de)) (q (ReplayFast.packedGroup 6 0x2fc45ac8c0301462cf2059c00717f5029e03084088133018403bc8a317f5018602280a727a60114053958b009e2ef403987010c72026402280a700c201dcb96964f23f60fb2055c701115e55ac2f38cdd15662ac46a981f70d2e263453a40a996a244045b540a7809e2ef400580451ba2242c030809911ba019c5d5964f169e0374599406780160bf44898439075a35843c4814314b20594695806715390266030890b0016011440a8373169e031c0278045001637445d587b310b62f6cb2b9101115e2da40e9829280e70134022406780160bf448987a51a8a019466f8caa80c3242c0058045009e0e84030809900ce593c0538753009a01fc5d58be7177a2da45cb87010152008c03940a9801610e46a44073975601fc39b964f16660c2403989e92a09029e022806700c2002c1d0890b11ba0bf4489804f009a01fc5f38bdb17562ef4b2b939705d22e5c44287a51a8a024466f92cb1b4a443c227843d19da13b406740a58016244c052823719bd029600589131fa9013600589130099019e022800b1226200c052882d00ce24c2052c0c71006002c17e8913111a3b0ca8992928133002c1d0842908ea3692033c90b018e03da030c00b1ba20112027c00b008a244c17e88a100ce013c409879911fa4f24030808b01320272045c00b1226204c2e4982c80c3002c489879911fa204c0308aca80cf002c48984391b4e3582027c00b008a37444508bfb00ce002c022804f087a242c045800b1226008c07b893081332294032408b91422fec0228067009e026476a87b310b6022c5d54099801610f449f408b86662f6a027c0451142019c0458099013a206c0278988813b002c17e87a51226351466f8ec3221e0bac16580ee809f01140458099009e2eac02288a506e618ccb27800b11622acc53d8a110b8a5cb44ae8b33061a14da027c04501160264452804e8133002c17e87a51226351466f8abe81170264045890b114a2eac5998be706e622c45598a7b199e593c0058045122624c43ee853726960a6a04cc00b008a244c40189310117011476a8bab0c66009c59940678016011403b8dd100cd01de005819d07721eba033c8a500cd01ce319964f1422251c5138ab314f2290c458807300ee2bcc4968b3080ef216c1098b33072e214429d838b18aa2ba4045969a80e704bc59a4067808a002c3a980c71216593c264837311622acc5d58ccf0c6628442e28a350c8e142c27a406180160bf44899067221e4f24165862519be3efa02bc19508fe137a027c363070e18a425f835f060e21e2026c93110362622024d3b109b9011648580018016000446e8903002201340248a550eae3abc02786d31e4e593c6998b6904ea01144798189206222c45598ccf14220c3c18b8315169a2d1418c8ae280930134005800100221ea421c890302220124370802b028e050c789931d03260dac02280568093002c00080110e9601241b58399008a044402bc8b1156235bc5ed8055977a18e459c404d8016000400887a9195e0eb4026829f006101360058011075a1a72024c00b195e1d2c44f401197ea0004008800b14aa228c02680ed11ba011447983730ee22ccc08888af15662ac455d8ccf188a35bc5378bdb07b60122026c00b12065cb423d869080931cec3068e850c0e12845d591f50a76191c8378b4f0e7a0544907818720fa265c4cc8977142a3354052404591420002013cbab1bc62bd2008c001114600440008027018e593c1b98b3311ba22c455988a111e60272013c00117b60dcc4568ab3156231146b78abb14de333c1b9800b1666044446e84a1114223cc044972d1756009c5dd81051421009e6678397016e2d3c8fa965302a2009c6c48bbc804f41e42028b6880230004088800b2332593c044972d06e622b45598a110c720faa001c3af032e020407d400197f601140058001000600448df8027263a34cc436805f03c207a4ae488a511562ac466180490d9a22ac5588cc314b601ca024c81d0df2262441682c0804f00040018011008a002c03d8027009222ac55c8ab1153e330c5fa804d00aa0cc48128b971c461f74185878c80ab013400583af03fe1b348b4404d80160ebc21c8279011e428c8b4896d1b52259c01689fe8093002c008843929260002013c0030016004403d83af0872030c000804509421ecc8df816d004e015c1988852804f22ac55d8a6f1562330c55989fb004e1bc42f397a71aa61cf4635812903a6181c90740279566333c32f8ba680232fd462180110092000401381392e3a00040248027000601540054027813200441a3804d00920004022800b094201dc874802716ba2c14455860f15722a7c44c806116d6391c94192d300cd01de02680990092000400584a1042601dc81288e111c622ac55c8a9f014d01de404805701e900465fa837319ba0264026804500ee43a400880490006002c250898904ea0dcc5f98bab166622bc2f392d31c5e4a0c5588c451566276466780c3162a45840548b4f25a650dc0a6903700de594c906916c81532aec5378ab119862ae454f8ab313b222643a18697241e0c1c0378131065901de02480030002002c02a8099042600441b9800b094222bc55c8ab1153e330c03b9013172e02d4b19407786e601144578ab11986002c00880490002089c4c486cf0d9a234c0f298150dc60dbc12e8bf31c8e) (q (ReplayFast.packedGroup 6 0x2265998061915e2acc6678cf113b2016c8678089013a0182044c8af1566225444b8088813b224c3b4876720da0492022c0451215026617e83b9053901be20d806f0ad5022e20d806f19a5022653d8ccf19e2427c50890cf1f420ed2022c045175501ce31d863d0052253c50d892b0a1e1aba022c04517cd01ae08a8faf0afd0116599804500b62e5c28588ab00d62acc44987690ece29ec6678cf10a725f248678c4c80d722ac7228ab3157207240e88a7b199e118c51590d5004a385a022cb3300d601cc02d8089008a1a543138b150f4a006c60985830a8236f2039cb3300d60224039805a811360d491296c1182638a41ac8d0480c322c4559909f00c101ce4568d25008a1a543138b150f4a006c504930f18222e02035cb3300b605dc032c8ab1566427c0308893112a4af2030c8ab156633c48678a7b19e612644a79115216a0c34939976b282d016e0008bf8809b247417e83a100ae08f47d982072e0a5ae2024c91d226a0bf460887dd1f5e20b47d9818d1bd101160e7906b156629ec67889d9213e433c7d092ff1dae253c9398440804722bc5588d6f198644143614011915e07bc559400b884e0122000c00b0046295448580230022562c0004011921601140058dd100210116022800b00464a2c026404faf1e1372026c90b009a013c02d834706e601845898b1716022c2c3b282f080c32f9c01193d300b60d1c1b9972d00c22eb459a807316d501861a3837316660b945d5405b809e2c545f380230016016c0ce806500c22d42032c05b009e0194033d22516650196011800b033a0194172806116890196005819d164201861d187ae80b7013c58a804f034a008c9e9805b17d22eb459a8b6b15ee073c18488b119063a0a02dc04f034a016c5758ae105ca2bca02dc02327a6013c0d2805b16622ea45b386330612416202dc04f034a216c011873700b6153c4588ab3156229ec66781cd00c22ca4591863325da198c18b831880c322c45598a7b039a27643b281cf05ca1dfc3be8b5f0fd20c246ff90fd1f01016e02781a511622acc55c8a7b199e28ac0e6805b16522c9c3198e150a16004c2ad806b0c95016e4588ab314f6073455c894113b21d9400584a1039e0b9402d877f171a37fc284808a80b722c45598a7b039a2ae44a089d90eca002c25088c705ca073c3bf8b8d0efa32f4816850909fe0a9c1738c6d018a273a011c90b0046002c6e880008047242c00580230872019c0278001009a2054030805b11ba32bc4508ec51a5623ccab19031011201945898b11162e2c145868adf0eca3662032c04f00ce008c000804d00162054030805b114210e476288dd11e632bc6959563206202240328099061e416204ccd3104bd01960328bd881132d445a68b45167e2d1c50380e51161016e0278b1517f6002c03380230002018440a804d09422d3c1be8bdb0de2440402d80a880cb2e9c5ee80df16c901860058815122603aa011c90b009e0044011800b1226204c04c806101da5a72030cb330022008c051800b1226204c04c80672e5a01341b9804f00c22284762807f07f6337c2d785cd16d21e2c3cb88b1156627645088b1521ce0cb45d585cf13c22e62030cbdb00220294011405b80b62d7a011c00b002237440088023009900f637d88391a59008e008806706e6002c011807f007a022400380a6807b00f4011807f00ce0dcc5a4806117e22f1c5ac8b3d176a22c41838ab31562338c05b8e5d00ca333c6b7916b0a164b5c8e883cd20c5018601e80230022019c0058061079a10a455f809c807b008c008806706e6013c5ec8b1117722d2c5978ba71162073c172830715662ac46258bdd213e35bc3b3800706ba2f940328701079a00f204ec373115e004442d809d03a62eb204ec373115e2acc4ec804f00161284463805b16522ea45858b4506960c1cc6181712575016e37888af1562330c47088391aa633b455989fb0c6626ac34b8c6b0d56179c08f804700b5008e4508bfb00ce0dcc458801111422f6c0ac804f00462fc46018b3d163e0b945da40238016008c744406792160114005891300ce06b41cc809d263a017c055ca5b17550276005843912265a1c14b4067966601140338bdb0016244c4098099009e228c04e40a58016244c4098099009e0272051c00b1226013c65b8f0719bd02765fd95ef16d102667bb800a80cf2294033408b92ae004c4e9927c80e718cc4588ab3199e276485687731f2a14ec83790e724e5019e00580451226019c23a8e2480cf01cc033890b068e228c027809901162fea04ccbd916222f745dc8b2f12ca0e24349408b809e002c2508b4921d22c8c5b58b61244a22c431c814f156216f441d88391ade2b9c6b540679216002c0228dd1000e01cc743806597f6013cc178061809e002c25090e916462d845af92250155013e005804f14aa01840058045009e204c3cc93c9122623f417e808b1a8a019466f8ec5013901860058045009e1e6417e83a10149013e022804f0016018403380992b160dcc05183e9178e2d1c59580c11ba20c1c479905880cf01840058045009e026403380a307d22f1c5a38b2b022237440038ba322ce112a033c00b06ce019a053d72d20b1028e02280610132029c059800b01460224b96890b06e618e482c40658016244c21e80648147242c04c8373008a018405380b30c72) (ReplayFast.packedGroup 6 0x48b400790e9115e2da45588cc3156633c40d7879709420d1c05c81d481cb2ccc5fd800f21d2016c5ed88ad16d2229407281d195662ac46788cc3035f3e845f98b4f25d632240d7894e81cb03945ed81ad19ba06ee378880119da2384ae0844f105a1f3447b81eb2052109c1f9400f9666016c00780ff9bee2e02007cb3300b606ec19a81d1035a06ec0e6800f03a62fec457851f0a4e073417e879901fe208c0eb86ca81ff566417e87991e2a60b40eb88f507ee545c1f981bf01fe09b20e9c1ad0f32074a0edc6cb0d8e00c20e9c8af156633c40d68efb0f15072633e81d2801f0bf43cc8801245a072478a89950a4e0edcacc83c5001e1a341f9801f0986090a0e8cbfb035a1e6417e81d1115e075e0548bda83a31e646a381cf8d96208a0ddc4a1035a1e648cb81cd114a07440dd8525115e1e3c0f286b7039e2f946018bc70ade07566a38fdf10460454b3041bb836e0744452847507420bf43cc801f0806090cab989a70376063c0ea85270a3e56641e2800f07e907563cc81d39a2a4f120dbc47507421e640db8f15132a59dc06497830f16003c29383c483a31e64400922d1e2a265429383c5001e59820e7cab119860d1c4728d530d2e2f6a0e6c8ad03972acc8c98b68839320044e341b388ea0fc2027c91d14a60bec212804e83634c14a1a895a835f3e7460d41ad800a242a000c001149506ae00089c2834b0004352419380021b9a0c6c0012e1d062600084448307000430e417f800205fa0bec001220505c6000956682db00046f84165800220aa0aec00111a1056600097aa82ab00041ef414f800220920a6c0012281052e00095b4828f00047844145800259620a1c001086504e60008c00825f0004246412b80021212094c00116ad04960008b888247000457e411780022eca087c001181d04360008b9e820b00045e2410380021ba207bc00117dd03d60008b1c81df00045b840e581ca01ac9d88721006503b63fe8782800b00145f340eba6ae36246b28d5681cb1b1c03589f904c2038e365803081531bc405440df8d8e01acb304005800200145fc8ea717ea034e00384d2800b000400280d317f103763fd8e9681b31bac34d407380d60fcca8b93b1127a00ce2d2869a800b016c5fd8ce1008a190c002885b166601cc5ed885b115a2ac46618c4500661e6c8f5403399e2433c97f8fa118aa2a3c4568ab119860364b56803281b333c486792ff1f4222b455d8a6f1562330c8e7407397b6595c5de88af15662ac46928cf119863ccc97f90cf1aa6031444b88af156627646928f3319e2433c97f894f1c3a0724195889312ae2a545588cc31aa62aec5378a7b00e6504c0198602818b35bc661910518b1013649e869a800b0014599800117f2034c003964f022222844518bbd074e2d3a002c05b01a60014024cd5500b5001602288ad15661afc02d8bfb16660374002804523262da406f8af519e23e8486789d90f66216c4568ab100922e5c0308bbd0cf2031402688c90ff61dd44a786f5256101368c98b6914f6387c0268952818b1b547d7404d81be29ec0268a1101b24432026c307018a2d3c9b581c30099037e48e82e30b41037602d8bf3151a22b2002c00517f5035607380ce800b016c599800501a73a9c5fa4005915a2acc6788045000a5a4a067c91d1f66221c444861f0ab900164568ab119862ae44a084a110b6190c58a81cf1d621afc0028e96818f105c67b40c194a61b4440382fb01825e3c6e48fb28183189c89540bb8fee3a5a05bc70122b618e438093af26b642b45738d5326d20e0448b8d6a816b1f54138888905720bfa059c01301a102a655d8a6f1562330c5598cf111921f7453940a79ade330c31c8701275e342c8828d531ba9029608b804081472ac431c87010f6e53e2032cd6f198618e40328ae726b5026686393051ece2e42002c7fd115a2acc6788fa10ff6255c4e982e712a6285c4d88c550fce2ac46228cc3157225044ec8a7b039e001410e90d103f230c4886870529f100160e78eb105ce08741008005122a1da4816850f0efd002e0cd800a80db04c4ac240659986018498293ae80c335bc661863926b64ebc8829319056a3752022c90b17562f9c022806100da016c0328373013204443198d8f19e242b4867894281330e145ed8bfb115608a413b406580ca01b60008b3b1db62cda030cbab17ce01140308b3300b657ec5fa406197ce01b4599812300c20226452837280db2ccc036806117cd01b65998373244a0e2c57a8695033a22941b6823300360ec45de809100be18c42f98d950a6613e42bd861b0c4201044258031028a072a022c90b17560004022885b00da0dcc0448bef16620e2c7f986c9114a0292044c06d06e60264452812280db0004022809910b602245f78bd916622e544578df7232e2acc5588abb16fe2d9c6678cf110c6330c6228a6f248e233446487b3000e0fec20c87dd278e2fc428394630bce451c0e9864f0afe01b4aea920f0f362d3204ec00117c6303c6618f9d2cb20d345e24099975602741b98045306a028c598922507161e9417e8af3114a02640528bf1120e0f4453040a580022eec5ec956117dd028e04e83731146016c5fd809d06e6229404e8045166660d4912838b17b6028c17e87a515ea2ef4b2b80990c624af45358ad514e5028e18f831d1a6a61aa04ecbab17ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1284061837317ea22bc5598cf11f422aec5378ab11986493c9698b4f286e3e74907835718ad037e0078bf4819f228c5fd80c309422f6c4558ab11986016c4528bbd0dee04fa05cc0b917b502a623a8f4104c21b1c15f966080c32eac0e88bda801f018400788a306e501864858b3300c2003c1c59225306a2bd448e82fd001e0dcc68285a1033a5744633861f0f32011434585ef227a5ae2030c90b00c22cca044c22911550186007838b15ea01840079225011260d41b980a917f62eac5ed965f00b503360778b64815306dc045c05b039622aa030c00f244a0e2c044983506e60114030808b15e901865fd88ab1566016c0308be73136593c19240618f6622ac5588ab310b6464c5b48bbd172e018406f408b8f4a0902044c089001f003c485406597b602345de400f80b6003cb894043915e009e5598cf10319003e485805b01e2033c054800f16660444032807f004e044403f800709022fcc5d58b4f060e022c0668b97115e2acc9e691930b9e1fbc02140cd833a241c3138695097a4372032c0f1019e02a40078b33000e04440d6891b02162fcc0328bbd169e2e5c57a8b15060e026c7308013257e2ac455d876d0ed631146b7898720fa094406687b50e05019607881ad166601940e6410b81e206b40078b33039a1e6423d89eb1d1e2982078c05b10b606b43b8800f0222001c59980cf01e22ef45ed808d116103c65ee8bbf0dda18e44578ab31a4a33c44fd8ea91e66468435585b5278d033e450800e8153228c007408d8dda15ba021ccf1023e15dc021400f801e242a032c18b02e9013e2dd8415278d003e59980f117f62ccc0e9808d001e216c08580cf00b602a44568ab30326016c0d688ad156633c47d08ab110b6019423c8801009d02a604680cf00b6216c054813483272eac0eb8bbc8153023408580cf00b6074c007885b115e2acc5588cf11f42064c032cbbd172e2fcc03280a883273ecc3e68a5282eb2474345819d0da256645298471102e0bec1c18040819f074c046800f019e11e40c581750326048c96a81168327216c4578ab31756333c27792de82eb1c6c0ca80b1252a05d4312813d0325062e0ca891d0da2299c6e440cf80b6042c0e9808d001e033c0c588af1566333c57a91f51755062e48e819d0ac2470c23840cf801e24740d6867905c6033c36a8a5310460bec4568ab11986062c0cd875b2d7220b4471844f09b222941e3419b89c2137423a83c6831724740ce8fe108e2137402092971105033e48e8799019d042e02d800f035a246c0e9808d10b6062c08581348317246c42d818b026b2eac09a8bbc83171e5c48e818b035e007413d819b2b32132c11b41af8cfe246c3cb8627123a160443a85430326010417a800a83372474b60819d08e24a5a0c5c67f123624743ce82fd1822064c0cd85ef0015042e0ca891d0c4e042a09ac1af115d042e38d867f0ec5033e33c8a5305f61b5441180cf112222247e6910f02161d6c93282cb003e229426f9711047e0f1a085ca53039248844ca88911f9a611c3a28d4f0ced03fe4578ab119863114868879b262d02364858bfb16660234078c0ff00b502360e983cd03ba003c39b81ad0ee2128409a81f100b62fcc58a8bab01e22ef43189055115e2acc55c8ab115762af46678cf1150a25046618d6f1fde261c7d092eb220a31544a780290d8626644c593050362286c0c5810b11c62d3c15681f300422e5c67d8eb115ea071404680910a6a256449541f38a9e07dc57a8cfd193614443b587ca81e3016c5d5813517e6128439b81e503d62e5c57a88ad15662ac455d8cf319e2330c4c38c8925d607ca046c475123a06741d18273136603c404684da83ef2474b60819d0e221c5450986bd008104d640086c1026a284a0f9ccfb18aa266486941f18f3a1e64acc86c5104627da0f5c70f123a067494a86250c3e284cacc93b11975074e0e9890a83cb0794362882283cb24744f981df85f6284a0eec6bf001d033e40080ce835f075c55940a981e62322026cbad04522efa007c00f121501260358049084e566453b859f108e0132024c1df03aa0bd449e400f80922fec5ed805b001e02a45d588af035a3a5cb4e8b33156633c446683fb051212841148ccf157629bc5588cc30ee23e840ee8bbd114a06ba052cab1198612841a380b9014902a6054890a83bf01ac0ea8e310e4224f41db93b1108e40aa054c0a917f5077642d87b3278e16e42dd873b0c8e1bac31981d4815301240548bda814b200405241d7999e37bc0f740a588ea01ac05283f9105a1f4406c88e08153003c5d580a9115e128402d81d184522ef2054c1d301522f6a052c06b30f21f543e98a771542099c2d28427014902a60d68799115e016c55d8a6f1562330c5598cf105fa02a446487dd119a29cc1fd86eb03aa22940e88b3283ab01ac34d85a5149103be5af80ef04522d820e9cb3316d2465c02d400f9216003c0ddcb8100b637dc599415b825621c441688e111c61bc422786c700d64f72007c00f17f5039620c8eba801f016c00790e901ca074c5ed81ad094222bc5b48ab11986216c0dd967b166622bc5598cf11f422aec5378ab11ade330c55c89412cae2e5c5de8bf3162a354c87892eb1052253c62a80c502a6056c70e89cd0e8219a40e2855524f906ee40081bb0d8e04d407141d397b62ccc0d685250f2e) (ReplayFast.packedGroup 6 0x2ac4661806719e243146b7903517b6595c716925501ba34f46a9894f18ae113c00780c50bca2fd470e86691f5e069c04886c706d23774995409380b62f9c5fd80a90e6e2294049865b16d22eac4578ab31562333c67880df218a033cad481ee81bf2da45a78467061e330c62297df258a346406f40f180022474c4d83ad1569039604188cd0e324b7a054cbe717f622bc55d8a6f156231146618ab319e222945b48bdb169e431492a8f9d01ba451c18780a881bf4c0495240cf8c664b7c33180630631015e00081a3123a0e6402b87dd31363ecc44640c9800224741cc8ab53135024e049805a817300bc529409397f6229406488ad15662ac46228cc30172196c35f8b692b52011458a8b4f2fbe0cec1878c3d297a430438292c51baa07e40498c3121fa24ba064c05b01722da44568ab319e226dc0008749170102e6452805b016f2da45fd88ad15662ac46228cc317ce33c48628bdb169e5f7c06e92551f360c3c37d80a9a58a315a04fc08317e221a45ec408b80021b1c6ee408386360006000890a80f350dc7f18b40800306ec000890a80ef10947d4406f942600bc372880d0b4a2a42022c46b26e100d60a994748037499c6964015945a00d2007d2d3059100168eb808a8003016c000837300ee00540008373166648941c58af5114a2ef41a380df0942003c0028ddb172e22ac5598ab9156233c48c98a9f198635bc70d8b6908ea006c380863926b600de6a99048803702a405c8bf3253258ccc2592111f221c2c9ef8a02800b00540008373166648941c58af5114a2ef406f84a1008a2f9c3f89749079a1afc0028b97115618145598ab1198635bc05b400588ea1a2c4528bbd033a003c119801b0762020c1b6807919e25ab44658bf307f63d6caea8121019100065998141079a001406f80150e6e12840078001177a033c31c80e517f6242423d88a3169e0c1c07888ad162a2acc55c8ab1035227ec5088a9f128231146b780bb2196315407f8c37006e1bfc62b806f13ba0b5c2a7821d10c20cc44b04037986e24e4502899112a62c541838639020200dc239984506a2027c0fc810722261aca080cc55162a0c1c62b806f13ba0b5c83e915b043a027c8da40ff929e20b47cf90eb11f6233c3758bf310621db43b587bd18ae24ac08086b281e300540a080e517f6228c5a7847b1212033c00080df04260c1c5de8639115a02ec61590cb15662ac46788c451ade493c62a80f107f62adc57a980b01363f2497c907d212d03c610b8ce881cb033c0008bbd0e0234b40678001177a18e406f8837115a2acc5588cf10176493c7d080c4819f00045de80df002a10240678b4f060e432c07288ad162a2ac40d481fb19863424798810b18ad039600a80df000a033c5a790cb081200045de8141001e03c4696870b0e1203fc0858c570ff20392085d0550d7e2eaa07fccdd286d03c61838409177a40940548af5125a2ac46228c75089e02e2067c409028204440008bbd079a001406f80150942003c1a38475017222b455c8ab1153e330c6968d0911c61c2c6b582a905462184c2587dd17e62a0cc2f80410b3e046cb3040b9905a40947a08261142501be61882d702bd000606f88a5000222845a78bfb115a02ec8eb90cb15662ac46788cc3188a493ca1b90d118ad0006452865b0282037c00a8737001e04445a78bfb060e01bc4568b1515662ae455881a903f633c454f8cc3188a43348689317089e000492b80b918ae0e0454485d3234a1f74c2f859f2b320fc42e583f2800304445fd8bf3253200043b7406f914a2d3c183811117f6196c06f80150e6e1284109806f0d7e2bd41f2841b083224b407f8ab315722ac4237846d19e22a7c661925701720e04085406f842622945a7830702222fec0a0800501be0054250800f01521afc8128bf31756000403785ec8173493c92b8fa118a902a61dc8a8680f318e4380809114a22b54335888b0a665c0c34381212cc1019e385846b11c9005602d8bdb166601e400a8067019e04445a78af50f622ac46b7826507d501e65ed80df00f2044459988dd002a019c7c78005115e2d3c57a818315662ae45588abb060e1f743fc87e10fee333c6788a9f188a29bc8fa8fa10c0e05445d5814918ae34dc7bf923f172d01e65998bdb17f600540338f8f115e2acc5588cf119863e8406f924f25a62d3ca1b8f9d0591019e4518b33002a05dc5fd88a517b6003c4578ab1198612848cb834701722ef4b2b8b692e8208a4c4b882d01522eaa00ac05b17b61284061801500ce033c599811100f2037c5a78b15060e22b48658ab1157602ec0d48c4514de22845de815120f23622067cbfb17b62ccc03c80df169e2c5418388ad03f6432c55881a919863e74969808b8176315a033c8a3002a019c5ed8bfb0116229445784a1019e07445d540cf801e22944578ab11986030c2508a5d177a595cba09897105a02a2045d69d002b016c5ed808b079a03c45998111019e0dcc00287710426030c25080df115e2acc55c8ab1157633c45158d6f14de3e8446491a1119a3afc30387f7005224e44a98a1b146e26444a6801502ea2eac09a88d90a262e3c376907726ad05d64578ab313f6333c31989ab0642191c97e84e70b2904d63b886430cfa1c5c2898b968117022c59940f180b62ccc0788bda821731546298a8910c903c6067800f17f6)) (q (ReplayFast.packedGroup 6 0x40ba804300fa011408888dd00aa22c45598ccf19e222844798bab25be233432388c900be0fec27c87dd2c26290202ac1750ee2010c03e80450222153c4518195115e2acc6678cf100aa494492b925502a90156250818d0ff2375a021c0550086053a02ac8a30089010e0ba804300fa011408880fb023e01544568ab3156233c46228d6f17ea2da44508af5169e2ef4128830f22fe026c37f907d24b1047e0008045008605d409a807d01f601ec08888ad15662ac46788c451ade2fd405d8b6924a22bd44508bbd0c7245fc5a78bf3061e3e4408f8aa7081a09ba09ac0010a4a2e7452940fb800224240a9813480ab00043458085075e067407d8d6d0041010e02d804317b601f402a88ad008a044455d8a6f17ea2e5c72683ea80ab05d403e804500aa22bc5598cf1119233c4667854f0ee2128408888cd0512063492a88a317ea1fdc0aac953142e333c5a78bab061e18cc32384e70a2101565ed8175115a2acc02288a300020114088815519e223243ee821b0cf622bc5588d6f00a9065e1578bc116a63ad457c419580fa2fd20a6ccf10299055602d8155008505de00080850d1e45ba0aac0c300fa011408884a102ee22b45598abb199e33c453781551192064c05d87f9031a2f6c92a8b970c1e3a143a186f320f1064e7f98bae831b2db45af8183a4ae03920aac00100fa05dc4568ab319e2055419883af02ea00048e388c9119a1f741fd89950e5105de0008045114601ea0aac00100fa011408888ad1566333c67881772cd6079c14688c90fba1e4427c8155231e5eda0bbc175000222b45598cf1119a0feca49417580fa058a0b8ce9317bd058ec3488ac80fb01f402d4155a31e2d7a0a8c7b901d33fcc5d540db80023fa40b8914a81a757cc000407d80fa010a046c00101d201ea03ec00100fa3944022800702222da45f98b1502a22bd404688a3169e034c5cb8e611566036c0858baa81b733c46678633023e462471c40d38002228c5a7815115ea394408887971236189c5d588a100fe2ef4458809b19c62ac427c8d6f1c12036a046c045000e2fcc0888bdb115a02340698bbc82a3000448383af02a2067424083a509be43ec49284bb0b9a21cc3c541518186001c5f9885b02222f6c456808d15662ef40f780b71755046e7f98aea81a72284022407d81a6011602d987b00b601145fd404b80021b546be80b901220cc2022c04b008a2da408d88ac80cf019c7f7873517e9011603e8b69008a012a051c05f25be2eaa022c8ad1562330c022885b1d2e028c5de401d8002068c1cc8e510f2e03a400e8151005a10dc7fb90fb0a32574429f857c82a3000472880e9003a1e5c0d1891d1046092c3ca89f30a460bd42be922d22ed05260008399206a04d6368824a80c303fc5a5404b80fa0cd4000804b00c21b140a0410980020544125406180fa012c06788ad09420182083c79701d213b400e8623000203a400e87970732328412596991fee14642c194c3026a1e2a074c00107321e5c4eb40df8816253c9e384e9207101f65b488ad15662ac46788cc3188a01f402280df114a5f7438280e9061e119c61e92c52c66256c3d9925b1ba903a6ad48b5281bf000403e80e9115a2ae45158ab319e2196c5b4804b0ee2216c72881070e6e229406f801d1756495446688c90c66102c08487dd029236147f985bb278e31543db8a1f147a2e5c58a87050971052648e87970cfe189c4f987950b020bd48bb410990b61dc43d986891b09037e42d88ad1562330c022865b018604247f98b4480fb22b4558865b00fa1cdc45280de82831b04125407d800203a44568b6900960524452815f02aa058c016802b086e05d474b87dd2926007403e8141148105d600081e11ce901f6000802d30da00acaaa85a70b4a01f44788ca32f0619bc33a899f0b8d058e9248163001a040a0aacab319e205520b1c0012492040c291830502a1057e000812f075e01ecb37815f005610dc04081972c263c4a0afc103249200320a9c001073200ac21b981b27ca3c4a0a8c02f2492167caaa4149915a2ac46228cc3156633c45b4885b114a2f6cbef8b4f24aa3e6c74b86fb061e30f4962895b01e637520a0d7311b6a14a2084cab1188a330c559846702110036000802f0b3e55540068dbf060904d643e816281d322b45b4804b01d2041c085811bab522fd2048c0010a4a0244435410b80021b54529802f03d2208c6518657045d041e69284a102032f6c07fc08310d103a602588ad157629bc5588cc3156633c45b480930d7e2e5c5ed80e917ea4a3c45e8e8081d322b45588cc316d2012c35f8bdb1f362acc6789255188a27d442d80cf2fbe2d3c37d830f08ce30f4962827d1baa206462b40cf80020e6481a86c70495031600083c327e502de00083af0cfa17c2049c0010a4a21ac36380919d5608ba025c05b30f6016c5f38bfb0122024c06280b7012212840498b69169e2ef45d580a1061e119c45782291c7a012c5588765041102de0488093016e03165b48b4f01d22ef205bc6bf012202da054cab11986595cbef409197ce00041cc84a101262da45fd8bbd01222eac4579055045218c45598ab117b633c46618d0b218a495403390b900461cd4ab588e310762fd45f9891d156902460488001177a0e644568ab3156256a4b6a80a681231afc0008399115a2accb6a8bf3177a) (q (ReplayFast.packedGroup 6 0x2da409280b7094205a4455806102bd015602d8125019a022405b8054819b0004125802b198d02260008125016e128400e8bfb025e054c125802f114a02244558ab11986046c0668a4f249256a454c411b801a007401f8301003a04bc5fd804306d622ac5598ab119e2330cb3c844f1cd21362044cbaf17be02245e0410395f20e4c58c40bf97f62f6c5de8bab0452016a05bc00d0086040c02d8001003a0034021836b0236008409f80bf016e22ac5588cc3156633c40978bfb066259e45b48467037a452c0a98f4d19fd04fe000819d289d02fe02d813f003a128400688ab00fa2ac46618ab317f62f6c5b48bbd017e361c5a7413fabea000208dc34f00010036006805a80cf00744558ab31562330c6788b6917ea2ef45a7925b251e3cc4684895a801b019c006811b17f604d600e902511562acc55c8ab119e22a7c66197dd2c66381c92b96ef0fc23e445b4941d09d1046e00081e70236202c7d2411b80023284a49400d800200340338213003a010c5b481f5175601745cb805b11562acc6789255010622ac5598cf114f62fd45f392570a161fc453292c880ab007445580550d81019e00e8b69001a2eac4528067177903ee00085a50d8a1b0407d869a801b00046ee86d10019019e4558ab3156233c45fd805b1986019a030cd2514ba0dfc030400d808600340fa808317f612845ed88ab1a4a22945de86f70a5a016a006c001023600745fd81251156610c006816524910036000801d00ba046c092828d115612845fd805b00fa610c5588cc32fba1bac0f387912e6204d400690050d365accbb44135803a22ac5fd87d33085049600e812391560534559411b8002046c9f283fb115633d402d411b914a030c5fd84a117b622ac02d8a5d029d041e8f1800081f303d41be812881e307bc07f8ba681bf03d41c9812281b319145c040c9824a0de409440b5962a0e3c5c040b1871e2c2a057c125071e03d2013c7d30faa02d42cf85a506ca581a00ec01d004e22aa054c855170101364748000803b016c000885b00860134054801d015e40c4061873901d102be00e80a910b6010c05780d901d102be00080b1015202bc02180ef11562ac4559801d009a216c1b5814901f25b540538bbc81630004026801d01861ce442d80e8803b0004054804d123a010c1b5801d206223e40ce81df01e23f8200ec00101520134021836b0d8a037c077801d1156077c0a0800103462474073805701610076026801d019103e6589839315e5037e00086c11426328417d8c9c818b1c4410f40a9808602a40fa8001018a02bc026885b01861ce4682844f17f616f47f98701174502c65598ab119e2330c46583fb01bd02be000804d123a010c1b580af114a40c447c807b0d06067401080f90162158417a84e101e3137c1fd8ca1089e23ba077cb1f07262bfa064c0c91bad037e447943909b102be026885b00860dac05480c5015e037c0cd811a81bf1d2400040af8002341439880af02e6127c6508625140103160008e51009a03c46eb40af8002278c39840a9809a000472882fd00ae375a026c04d018a2fec05488aa811703fc5fd404d97f62f6c02684a11156349407f404d97f6000404580c50942216c021836b015e1dc406788ab156633c40838135297603bc09f804d1912036406f413f80021a7408441078002031404580af019e041c45585bf00421dc4250885b0186000c12585af16d22f6c06fcab31562330c67892551f3604fc37d80de815f022c02180af02072bd406cc393162902be5ed808b11562acc05f8d2500860dac2b980d9005a00bc402859f20422ab47d99143015e133206cc001194203642d3833d02ce331a05fc00119e2452c7f483fb19425bac46587dd155a05f2045cbdb17f6000472882fd018a010c1b5814f011622ac2b980bf005a00bc402859f05aa555205fc0011942040c2d385a52ba20cfc26b8ee93036151c05f41039a4a03662508083020604f406c852c829f020c10983470942010c061839513de27c4455899d15662ac455d8cf1198629bc04580ef1f3649540c3835718aa43145f340c58942010c45280c52062030c45588f902d229740a7416996220df45a5414f800203144528043206201ec4558ab306d633c40a78b6924aa05a43b88ab11986030c250885b1f3604fc37d81751192037c3f68f5f16a1037e46480df119905d6000804320620dac400800d2bfa040a0b4cbdb000203144528043206201ec4558ab301ce33c45588cc301862da42508bfb027e1bac9238169105a0634ab1859f00623ebc17d882682d34ad40ba88e2829f000401080b70cfa57acab181690d8e47f401892471f6629c2062c8a510b6010c0fa80c3032a3fcc0628bfb099e053a0cdc37f169d06560008e5111562acc67892470002022c4558ab319e2010c1b5819503b239a419e41958002065434e81471f5e55520cac0010b3e169cae4989e831b1a6c09e9020827f2ac4661813e82eb1bec45341558f2e3d620a7d3a1174d04d6588839315e103160008ddd0b9a57aa011c631004501565598cf1199e015446683fb0189047e3fb87ed17f9038e0008b9d01c5044e04188ad1566333c67b87190c9d03ee9b38112813705c43f88af3177609945a64055976a01545af407d9a4a2fec07f8b652b522f7a02ad5a9175d010e021805a808b07bc5d74043b0f6) (ReplayFast.packedGroup 6 0x11c13f4011802e01740084067801a2e0202ec0010f2e1b147ef97c30061004600080170d460034001802b183a05dc42d80c300ba019c0088bb480cf000400b81770006003402e86a30056307442d80b080bb000409586a300ba2004019806b02aa009cae482bb1f65017600087971fbe5f0c2168031022a0204a168eb6805700047ef839c802f016c033807d00e600340478067002e000460e8003115a2acc6788a530daa1b44923842b04c20fc40b5857907ee0e7c82181210b51005e42d80c3002e03a400080730056039c0068089183a04ac0018cf707f65214b7583f102d623b41cf82bc802f01cc006885b00ba22ac5598ab9157629ec6678cf1128229bc00b806d10b601cc02e800d11562acc53d8ccf19e22ae44a08abb14de02dc00bc00d01862fc458f8b8b048a005a05bc02d016a134a02ec001000602144558ab319e2000436586c7248e00c403587aa805700ac5fd401797ca03745da816d24c633dca2380ed129e252c51e80170ef2071cbdd402b80e6216c02e808d0056003460e80b1818622b45588cc300a33fcc028402b811a003460e80c3000622b45598ab1157633c46618d6f14de00ac1a482c1056a237c2c68563119262bc52e863924c61982015c001010a57ac2909247085a0694ba7802b027a38c40f6405d801a01cc02e806d983a01b4269407380e6016a057cff3176902ae0ab8ab280e701cc03e809d83fa0002047c073011b216c06180e9011300046fa914a80fb216c03dc0c301d101ce02d8067801a019c5fd916500db000c0208033800201ac019404191562ac4661800300d637d41fb951707e6113c68d849d11c61a6c0b7882d0081019e204805da2ca00b6001806b090e37d401640418b4e1f3c0838a76806709a4718842d100a2ab2016c00300d60fcc22784890b7a01043758032801b00040018423075e00348b4808f02320cfc01695c900ba044409d8cef08f6048497181910eba135a02ec05b00020ebc0018423067e017cc3b805d015600041d78003001a45a43608001075e000c211800d067e023cae491690b360464017833d0a3a13dc5fd812f1e2655c40c895c31156010426c8ab10a8a30ca02ec001000661dc061885b01d2000400680030846046404683af22d20cfc04795c90a3a0cf4c3b859b09ee017419a801d0a8a259c9d8804125c60a8c12381eb0002000c211833f00be0cf40e188ab1566333c5d594b30c9210244498abb14de2ac46618ab317b6179c8a38c3122da06e458a81f9169d0176000808f075e108c19f9169005e572428e859b09ee22940d98ac30a95010e0418003079a2f645f588c90c1e37cc92b806d0e850036006805a806f333c67880e4801b00349a44021a35e2fd2006c001000661dc25083cd001a017409d8021021e03d407c837d114a19940ac8105028a050c2de8ab1198635bc685803680430004001805d0276003442d98770846030c03380430cca32740108ff303bd019e000800300ba04ec42d987708461284061807b0cca22ac5598d2519e2019caea806b248d0176000800330ee0ebc211805d0e622eac039809d01ee04340ae88ab15662ac453d8ccf0312022403e409d8002000c21183af0e6201ccc3b805d0186010e4558ab31a4a010a006c00d00b50226000800308460074035809d2baa04a2006c001000604ec42d9877075e108c061800d11622acc5588d25199e330c021819d123a327423884db089e11e42b081df1b963fcc9ad8ba2808733c4667885b0942491c02180679fe603c45da400d8002000c00683af084601ec23a84d300ee3d6c0f6833c801b00040019877075e108c061805d0e622eac006807300ce22bc07b8129021a05745598ab114f6333c04e8189003a01f609c948902fd01ce00082fd084633bc23d89072fe5019e5d588af1566333c42d84d31fe6010e0008003084601ac00e8c3f1b96113c2de86eb03a90076000842300e50036000800330ee108c5d5885b0186016c7f995d500d6134a001c0430006003400e88a301c101564bf8000803b0004021807d001a02dc00e808906d6019c05780551be6375c05883fb0fc207a40f083550e523e2c78f40b78006216c021800d00fa022408880af00aa030c7f940898086003403e80db183901f60008067001a000c088804303ce0a3403e80c9022e08e40a586330e6501f60008067051a079c044807d01630004001811100860dac6f988ab07f62acc1a28ccf0785022600085dd00cd01f600696b70085003600680030086228c2488b4e801b016c0008003001a01f40f388a1022222ac5598cf1011213e4c56408980fe36145d5407d80b64d240008003000e39448b2805a801b0004006804300ce0a340fa40678246016c0018061800e4592006c8a30007010c001800d016901560588b76803b2e141c78b18801b010c00180a90086000c06c80010006003409281e70472052c02f879109f24eda006c0db0007000c021800d00c20154092801d020640c406f80ef115656a436080010d8a092a030c04315ca0e4c582405591560004021836b003a003405b8125000640c4a5d812f114a054c06f80ef09422ac403e8cc30212293a010d8c71615000e000800d003a015403d8021008603e447c812506d604d4198806100ce00040ce86a1238e1a0c001826324923dea030c00d003a015402180f911f2)))) (q (q (ReplayFast.packedGroup 6 0xbf40a7811702a6059c28d859d0df213dc19a8c8d2baa015c7a980e8803f22b45588cc33136000c084800d0fba00444528b81169e2feca298a5317b500460018109000a033404782fd029e045c0a98167114a4b0c28d859d09ee08441b085412762007c0ab900104850036c4d8bf5000604240ed400580b6375c013800d009a00440028c1d08262acc4fd802100fe01ec3f087f70ff233dc038801117550086008800d009a00142098c1d00a21fe420480271566333c5588cc319e20034c5e8bab177a5b2c385863100f21b0a002c011009a0084001815f0b5e001403d87e10ff2003405a8bab004e01fc03988ac800b00840338004802301340108005002205dc19880510fc22fcc09d8a5280a300445fa404d80421f740138011000602040a680af02aa04fc082879100be13e428e97311156048c55993e9199e2eaca83864a804300440104027914a01340068051004d01360618003001a0044002804d0fba2294032806903261fdc3f08051183a22b455989fb19ee0a245d5863300e10146028804c80cb1a0c088870f0d82284c07a813f01920a64081816b01ae097433b879109e2048a026cdd700ca01344528011180e18cc44d87b3001a030c0c987f10fee1fe45bf8b4d18460de4039cdf3156627ec038404d800600340088005008e22945a783ef1d2d011e08887dd1136284c13080d30751011636386cb020603240184005801a00440618005008e01f4039807f009a30742098e97156633c44fd8045119a1fdc3f087f9175601c60618e71026600a44a98a3712de2914038404d80a201cc00280111156375c5598ab1157605c467889fb1ade29bc0264073822201ca03ec8a300e700345fd800517b62ef42528b80808f00140068089013a30744578ab1008e01945ed801102ee0cc44578ab11ade2acc4fd8cf1010a232446687dd07f626540a180bc80cb00340088089013a30740b1404d80060f345de88c91aae03ac46686ed0c7204b44c882890d5616d449c4047822206845fd4005800a22845fd4005800a00344528c1d009a011c00183cd115e3a5c5d58cf715662ac403286330512333c66186490c8e170409985bb08ba0432023c005114a003460e811117f6013432d88ad15662ac455e8ccf198631144a298bd00ca2eac5ed800d1f3a1bec0238b8080cb2ac46618ab319e200340088b4116962d4c2f394331fc6511c0074005800a01466fa8118809b00140068011029a05dc0ae88a5183a0cc4365802b9d2e1f7408d4005805601344508011001a030c5fd8bdb17021bc445585bd0586064c6f985e71bae117c25187f900090136015865b001a04445fd8bab17b62e0445585e715662ac455d8abd199e330c6228a6f128a451c8f5804781860de422e88e3010618da015c00d0022000c042804d114a4cc402385cd0fba226c07a810311425bac1d4401180b60044001806500e6228c006805100563074088885b018602ac456406580a200340088007114600ac60e807d115e04440328bf280030c14000416d9ad200020b4d3e50001059e557800082cb26fc000415f873a00020aec1ab000105666b380008107020c1a94119823200020abc78900010556351800082a720840004151867200020a7c19900010536146800082974b8c0004145a7e600020a1d42d000105063a88000827f45a4000413dad2e000209dc6a1000104e67918000826b33bc00041299afa0002092d6fb0001048eae4800080eb020c03a411b99fe000208bcddd0001043e80b8000821b020c20e4109ae5e0002083cf5d00010416a4d800082075d3c00040f98ba2000207bc0832b0903d6216800081e34f9c00040ef9eae0002076cd5d000103a66ad800081cf0e640004087810e0002042c0850001037e61f800081bb0cf400040db8686000206cc33f000101c6041807081a710ac00040cd88460002064c1e9000102de0f080008163078c00040af83ce0002047c3ad000102361cd800081030ecc000407d91420042039c001120a0214529866d1eba6184ace405180b601840084047801a0134013cc1d1d2d004602d801117f5005e095806b2586009c1d4893d0fa21a6a008c0110006005c015800d10b6011c0288c1d115a2ac4661807b0ad201a600080852bd6294c29392ac80a300040238011002e216c0618150808f000400880170056003442d808d183a22b45588cc3008e06ac0d04047801a030c0284011802e0044023833500cf000400186c1073901765de805d0c62441202eccc3177a2eac5f986311a161eea023c01100ce18645ed40118006004400b802b001a229460e88ad15662ac455e8cf1198631144a280470d7e61f468c88e3105a01745d58b81162a2e5ca2382db169e2fccac68c892076254c4a79301222a0c4c27e8d8480bb1f3450940478106003400b802b114a30744568abd128a2ac46228cc3156633c4667865b00221dc442d80c30256011cc3e8d1911c620b402e8bab17022f6c58a8b97288e3a5ca2f82db20764f1c5a8835300d101764008026808f0004001802b001a0214af581cf049900ae00083b301a5004600b885b018605dc00880af0002003400b86a3000600ac60e801102ee1dc442d8bab010622b45588cc3156627ec6788ccf1a4a00340618003079a18cc46488cd05122e04863944730fa346481d93c70d0a16ec2da864d25fa) (ReplayFast.packedGroup 6 0xd1c001800d004a00dc00e801b115a2ac46618005007a246c5c08af5162a2fcc5de8b9700323cbc009803910721c246964039915a2aec4c38ab9128200e44aa895b136225c487196f700ea03cc2578eba807b22b455e89451562330c6928b8100462fcc5ed9657007a006440c945f030a3ccc1d58c56806f007400d800d000a000c4528bab004a0f240238a53006e2fea023c02f019203c201bc003001a009400288ad15762af44a28a6f1562330c5598cf117022f6c57a987d162a2fcc0c282db003221ba012c0af0f3205b40e08823010e040a00ec01d17560cd400e800d0f66006c42d88ad1562000c013806b002a1b1c095887127ba12247d9401d803a2eac006880102b2006c4568ab11986001400188a5079208340878025006e2fea012c679004a04e201bc0030256056c4388b4b105a3602012c0550192294a00ecb8100372fec45684a1004a007400d864310b6010401a80371562330c5598cf1199e2fcc5de8b4f19125b2c7f780a10362253c13a8a12806f2f6c0e88bfa806b000c06680050eb2051200dc00310b61284012800d01de007401180410cb6229401b873703ca2e5c5fd8041115a2aec4c38ab119862ae45158ab319e22c545f98b4f0026322401a80471072006a023cab119862ae451581b11476185429e8a23144224ec531870d1aa500de5ed88ad003a008c45280371d2e33dc5fd854f00062294250885b157629bc5588cc3156633c41e685e7228e2fcc5a78c89036203dc51d8181198100760128003019a128442d804100d60074aea8334808322b45598cf1199e000c1e68633119a3fcc74b918f20ae16ec07b4025801a22b45d580250082011c5fd8ab11ade00144f28250808f00342508bab004a01040a480468083033c19a4025894200340128bab02162294020804797b622b4692808a808300340498bdb006f2e5c0118bfb115a003400180ef1562330c55c8941162a2fcc5a78013103200f47ce8755036203cc4a78ebb103e1e12012cbab001a042c01240338006010c0668005027a039c23a95d504164dd41b44025801a22b45fd8bdb1002000c2508d25079a029407f80490669008e0028af4804318cc82b401988be0f6200aca1301a601ac63d8a12801b003402d40118132253a006c019001a001401080230032044400680050f66004401286091d2e0054603402580060014066813508f64d9c03b8f5b02a500460068005002218240128e968053228c07c402597ce008cbde4011801a00144558ab11ade008c00180190222033409a847b008600447ad807702a60c040438125024222842c981970136375a011c06100310086451802080330064c4d800d000a008c3048e968047000c00c800d000a0044010d03109a5007e6b7917f0c72330c00183cd26d21c047cc8d0b012a111c27586ab145e165401282c680334d243d98019003e0084001806b019a075406f86eb089e16f45fd402197f60034016806c803f00545d5401990b6000c3d98005001a006430488ad1562007c01386c700d603d41fb83f32dd603e41ad80dc803f0064452800d000a18240018e9719ee1f741fd93a302d65bac07c4019801a000c0088335001a00140018011206222b469284a1079a007474b8cf70fba006404f87fb01ee049c00f8005206222b4692802100060f3474b809f0ff603dc55d898701162bc40598b9280432c7c07f8b108033062c00c80d4803f069401785c30b9a4fa40a04019923a0302008c0cd03665bac09e400d800a003400c8021003e626c008401f803204443d98023002b18cc00183cd1156007c6f98d851566105c20a8ccf19e227ec96f88c90b7600a449c8a3713224bf42728014804700345d5402180060014066808f026a4d9c06c4019a2ca00640068005008200845de80a9175622ac5598cf1199e5b2c3188ab11986000c1e688c91be6588428180f70512342c9ae8023251a2fd2010c01900821ecc001885b004200cc0238036804300844554047805a2fea020c7b3003200340028003079a010457a80a9175622b45598ab1199e33c44fd8cc3114a011c31992df003e2334464918f20ae018c20a96210b7600a449c987d0aea28dc4c88d190a99011e4528019000a010405488ad15662aec5378ab1198633c44648b4f000a2bd40019621008e2e0422e8bdb11c606142088bf480831ecc00c800d000a216c020804d2d8e2acc6678cf1175618cc46688c9051207bc00f92df231e511c03185bb278e0c6495e8311169d0136020800d011a22ac5598ccf19e22eac96f88cd00be0fec06c40418006006401988a5006f01045fd4019a2ca000c0218005001a00645d584a11156007c05f80c5142603ec9d88076803f22ac5598cf1006e232200cd165114a0064002801e808711dc133814a803300345d584a1003200de3198003079a22ac6f98d8515660a242dd80368033000c3ee804d114a12841098005079a0074b108af5169e07d44568ab315622aec6788cc3130e29bc509817117ea05ec9698ea719ee1fdca1b895f008603dc4a6801901a1013606680b105ee54ea010c027156100360068dd68023228c008401f83ea3a5a008c0e11d2d00368d7989b033e2fd4c4d87dd000a00340088021015100460028011114a0382006c00d31361ecc4568ab1003e009e5de80a717f50086c4d800302121f7400280cd011e)) (q (ReplayFast.packedGroup 5 0x137423882fb031e036c0439028801f016c009800f001a00140548015800a000c07780352061004e007800d00260dac00680050006182407080af02d203c41fd85271f264b22009c00306d6001406680ef01da40c423a88a52baa06cc019937522fa063a008c041175d003e0078bfb066a004c0078011115a2ac46618ab319e2003400183cd2c66113cc3e84a1002a008c00c8bab119a2324010811f01ed006600680030022003c00988ad1562330cb19987d01de113c00a8d1117b6294c36a802f01220cc401540158006001406680ef0296037c3ae80150d7e4d9c0838a12802b04bc584401397f6003c19a87b3001e00444568abd128a2ac46618ab3001a1dc40098015317a1c1c3828019003633c46678b85175e511c46688c9009e463a00cc013002222b45588cc3001e0054c5e87050e0e1bc455e8945001a006400dc0bb1702031c7f1987d2a56315a00cc0032ada2f7c08e88e2802b004c4568ab319e2333c00183cd094200545d588cd11920a240c18040802b003400180ef0942004c00888ad1a4a012c0804013801e00444568abd128a2aec4c38ab119863494006800500060054c5e86eb17ea0064009844f1702283468c8fe315ea2d3c00b8c308033167c4058a9927d21a6c9fb88f4802b004400780150c86003400188ad156633c41e684a101de010c037820d127a043c0a38e9719ee1f741448bf524ae03dc089812709f20a9401888f50b3e1a6a00acbab0006003400280930d8e011493680e2801f0044452800f17f622b45598643156233c401a8014802703d4009401599862ef45c08bf5288e3fbc82a8f2f1fc650cc62b400f97f60044452800f177a2eac4568ab11986625c81293af0d7e595a007cbfb001e2eaa009c3f307e20454b83400f801a229400987b3002222b45588cc3156627ec6788d25000a2e0457a8bbd17ea007c7978fe328661afcb2b8bdb1e66003a009c00301de00ca008c0150026004400d8bfb115a2acc3218ab11ade330c678805d170100560088bfb066a1ecc00888ad10b62ac4013802c8023004c00d88ad001a00540088bfa802f00140bc845b012e005c25940118cb6216c4568abd128a2aec53789871562330c5598cf1001a001400888a51702008c5f9801930fa2d3c00e80191d2e06143f7886e803b4c5c8ac8097002f0fec02f8164802322b45588cc3156633c4667800d0ee2233446482890082511c8c785bb00224f1a00acab319e2333c0028003114a005446683fb0786059200ac801258605640358015002e24f434d85c301e9004e5d58037003600340028003004a004c1e4804717f622b45588cc3317a294cb2b401397f6) (q (ReplayFast.packedGroup 4 0x66001800f114600340128017000a03848e140178006003400788a3000a0f24023811102ca03e404380b7002e25b41438058802f04441f883f304da016401d8120800f002c007800d000a000c00380151146059404380b90252492401880c904c2011c15082350051005605c80f4800f002c00780071142044400288ab15662ac455d89fb1ade29bc45180e10023065c02994330176031c49c899100220054830800f0222001473781b4802b003c08888ab156627ec5588d6f157629bc00280e10176014c0639433130e24e44c88011129e2af44a2800d168e2ee400b81850c0e1082008c00500060f3457680eb15e1002e0068019002a22b455d8987156633c4667800f0222128400580110176000c01a8005079a375c3fc8cf701ee0394098813315d62d1406588a114150066006800301de003c23d814b00161d7409a80cd02220064484859309ba04dc0048121024a041c529401980260014006800301de003c4519031026a03f408888ad156627ec5de8d5717b5004e450800e8017000c007847b029604d4066800d000a001c450890700264d9c0a180db020e3cac0c788fb007e0bd423880ad0e9e002c4118fe68027003c4838007000611ec0a58135022200340028013026e05847a98823001204840a882c504da04940834013819a) (ReplayFast.packedGroup 3 0x242c02d80010016003c088800d000a000cb638ab3199e37d405181648007228c00740018022000c00780071146002c0028111001a00540b28017010e02bc000848f002600243af8a528027021c02a812502424672000c00700160064001800f1146004c00680052d8e004400a8017004604440708ab91702031c0578165010e2ac46b78a9f1a4a0fc41f981bf01fa2ef431c83ed22fe2fd434286ff2866315461882a30036622c018852700021f7443d8bf280373e9c02a4011801e001c451800b000a0064b638abb14de2ac46b78ab313f6004c07080110221))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h105 h110 h115 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z924 u3 3) u51 51),Z3603,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,⟨Z1484,Z4160,Z1484,Z1484⟩,Z2013⟩,⟨⟨Z459,Z2903,Z459,Z459⟩,⟨(R u6 Z1071 6),Z3782,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1567,Z2255⟩,⟨⟨Z593,Z3293,Z593,Z593⟩,⟨(R Z1212 u72 72),Z4032,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1698,Z2394⟩,⟨⟨Z752,Z3432,Z752,Z752⟩,⟨Z1386,(R (R Z4096 u51 51) u115 115),Z1386,Z1386⟩,Z1850,(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2800,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u52 52),Z3645,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1506,Z2048⟩,⟨⟨Z493,(R u123 (R u121 Z3037 121) 123),Z493,Z493⟩,⟨Z1105,Z3830,Z1105,Z1105⟩,Z1587,Z2274⟩,⟨⟨(R Z628 u69 69),Z3312,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1275,Z4048,Z1275,Z1275⟩,Z1730,Z2419⟩,⟨⟨(R Z787 u72 72),Z3479,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1406,Z4112,Z1406,Z1406⟩,Z1889,Z2690⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z2832 u51 51),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1001,Z3696,Z1001,Z1001⟩,Z1526,(R u57 Z2083 57)⟩,⟨⟨(R Z526 u67 67),Z3096,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1148 71),Z3868,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1619,(R u110 Z2357 110)⟩,⟨⟨(R u70 Z673 70),Z3335,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4064,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1774,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3524,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1422,Z4128,Z1422,Z1422⟩,(R u70 Z1938 70),Z2719⟩⟩,⟨⟨⟨Z424,(R (R Z2881 u52 52) u64 64),Z424,Z424⟩,⟨Z1039,Z3752,Z1039,Z1039⟩,Z1544,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z561,(R (R (R Z3232 u59 59) u61 61) u64 64),Z561,Z561⟩,⟨Z1181,Z4016,Z1181,Z1181⟩,Z1639,(R u110 Z2377 110)⟩,⟨⟨(R u71 Z714 71),Z3386,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1365,Z4080,Z1365,Z1365⟩,Z1828,Z2481⟩,⟨⟨Z880,Z3570,Z880,Z880⟩,⟨(R Z1450 u61 61),Z4144,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u7 Z1974 7),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3614,Z935,Z935⟩,⟨Z1488,Z4164,Z1488,Z1488⟩,Z2022⟩,⟨⟨(R Z468 u66 66),Z2907,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1077 6),Z3806,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1572,Z2261⟩,⟨⟨(R Z602 u5 5),Z3300,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1223 57),Z4036,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1705,Z2399⟩,⟨⟨(R Z761 u8 8),Z3439,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1390,Z4100,Z1390,Z1390⟩,Z1857,Z2586⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2804,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z985,Z3654,Z985,Z985⟩,Z1511,(R Z2059 u72 72)⟩,⟨⟨Z501,Z3052,Z501,Z501⟩,⟨(R u7 Z1118 7),Z3839,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1593,Z2289⟩,⟨⟨(R u6 Z635 6),Z3316,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1286,Z4052,Z1286,Z1286⟩,(R Z1741 u66 66),Z2424⟩,⟨⟨(R u1 Z795 1),Z3495,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1410,Z4116,Z1410,Z1410⟩,(R Z1900 u69 69),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2840,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1008,Z3712,Z1008,Z1008⟩,Z1531,(R (R (R Z2140 u44 44) u46 46) u58 58)⟩,⟨⟨Z538,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z538,Z538⟩,⟨(R u71 Z1155 71),Z3876,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1623,(R u110 Z2361 110)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3351,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1325,Z4068,Z1325,Z1325⟩,(R (R Z1796 u67 67) u115 115),(R u110 Z2465 110)⟩,⟨⟨Z854,Z3539,Z854,Z854⟩,⟨Z1426,Z4132,Z1426,Z1426⟩,(R u110 (R u70 Z1946 70) 110),(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z433,Z2886,Z433,Z433⟩,⟨Z1048,Z3758,Z1048,Z1048⟩,Z1549,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z567,(R (R Z3237 u59 59) u61 61),Z567,Z567⟩,⟨(R Z1189 u8 8),Z4020,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u1 Z1650 1),(R u110 Z2381 110)⟩,⟨⟨(R u71 Z723 71),Z3410,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1369 u89 89),(R (R Z4084 u51 51) u115 115),(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1835,(R u57 Z2497 57)⟩,⟨⟨Z889,Z3578,Z889,Z889⟩,⟨Z1456,Z4148,Z1456,Z1456⟩,(R u71 Z1988 71),Z2759⟩⟩⟩,⟨⟨⟨⟨Z141,Z2788,Z141,Z141⟩,⟨(R (R Z950 u67 67) u115 115),Z3620,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1493,(R Z2033 u8 8)⟩,⟨⟨Z474,Z2911,Z474,Z474⟩,⟨(R u70 Z1091 70),Z3821,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1578,Z2265⟩,⟨⟨Z612,Z3304,Z612,Z612⟩,⟨(R u57 Z1231 57),Z4040,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1716 u2 2),Z2410⟩,⟨⟨Z771,Z3446,Z771,Z771⟩,⟨Z1394,Z4104,Z1394,Z1394⟩,Z1869,(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2809,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z993,Z3665,Z993,Z993⟩,Z1516,(R u57 Z2067 57)⟩,⟨⟨Z507,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z507,Z507⟩,⟨(R u7 Z1127 7),Z3858,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1609 u64 64),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u6 Z647 6),Z3320,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1745 u66 66),Z2432⟩,⟨⟨(R u1 Z804 1),Z3505,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1414,Z4120,Z1414,Z1414⟩,(R u6 Z1909 6),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z2853 u115 115),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1022,Z3718,Z1022,Z1022⟩,Z1535,(R u110 Z2154 110)⟩,⟨⟨(R Z553 u44 44),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1164,Z3880,Z1164,Z1164⟩,Z1628,(R u110 Z2366 110)⟩,⟨⟨(R u7 Z694 7),Z3373,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1344 u59 59),Z4072,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1800,Z2471⟩,⟨⟨Z863,Z3548,Z863,Z863⟩,⟨Z1431,Z4136,Z1431,Z1431⟩,(R u110 (R u70 Z1951 70) 110),Z2742⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2891,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1055 u69 69),Z3763,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1555,(R u123 Z2213 123)⟩,⟨⟨Z574,Z3246,Z574,Z574⟩,⟨Z1194,Z4024,Z1194,Z1194⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨(R u71 Z730 71),Z3417,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1378,Z4088,Z1378,Z1378⟩,Z1839,Z2541⟩,⟨⟨(R Z896 u66 66),Z3586,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4152,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u71 Z1997 71),Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2793,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z965,Z3639,Z965,Z965⟩,Z1499,Z2040⟩,⟨⟨Z481,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z481,Z481⟩,⟨(R u70 Z1099 70),Z3826,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1583,Z2269⟩,⟨⟨Z619,Z3308,Z619,Z619⟩,⟨Z1237,Z4044,Z1237,Z1237⟩,Z1722,Z2414⟩,⟨⟨Z778,Z3470,Z778,Z778⟩,⟨Z1402,Z4108,Z1402,Z1402⟩,Z1881,Z2686⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2820,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z997,Z3672,Z997,Z997⟩,Z1520,(R u57 Z2076 57)⟩,⟨⟨(R Z521 u67 67),(R u123 Z3085 123),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1139 71),Z3862,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1614,(R u110 Z2311 110)⟩,⟨⟨(R u70 Z664 70),Z3327,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z4060,Z1309,Z1309⟩,Z1757,Z2444⟩,⟨⟨Z814,Z3517,Z814,Z814⟩,⟨Z1418,Z4124,Z1418,Z1418⟩,(R u6 Z1921 6),Z2704⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z2858 u115 115),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1032,Z3733,Z1032,Z1032⟩,Z1539,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z557,(R u110 Z3204 110),Z557,Z557⟩,⟨Z1172,Z3884,Z1172,Z1172⟩,Z1635,(R u110 Z2371 110)⟩,⟨⟨(R u7 Z701 7),Z3380,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1354,Z4076,Z1354,Z1354⟩,(R (R Z1820 u44 44) u52 52),(R u110 Z2475 110)⟩,⟨⟨Z873,Z3564,Z873,Z873⟩,⟨Z1440,Z4140,Z1440,Z1440⟩,(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z450,Z2898,Z450,Z450⟩,⟨(R u6 Z1063 6),Z3775,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1563,Z2250⟩,⟨⟨Z578,Z3257,Z578,Z578⟩,⟨Z1202,Z4028,Z1202,Z1202⟩,Z1693,Z2389⟩,⟨⟨Z745,Z3424,Z745,Z745⟩,⟨Z1382,Z4092,Z1382,Z1382⟩,Z1846,Z2560⟩,⟨⟨Z900,Z3595,Z900,Z900⟩,⟨(R (R Z1480 u89 89) u125 125),(R (R Z4156 u51 51) u115 115),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u71 Z2003 71),Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2781,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3606,Z925,Z925⟩,⟨Z1485,Z4161,Z1485,Z1485⟩,Z2016⟩,⟨⟨Z460,Z2904,Z460,Z460⟩,⟨(R u6 Z1073 6),Z3801,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1569,Z2256⟩,⟨⟨Z596,Z3294,Z596,Z596⟩,⟨(R Z1213 u72 72),Z4033,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1699,Z2395⟩,⟨⟨Z755,Z3434,Z755,Z755⟩,⟨Z1387,Z4097,Z1387,Z1387⟩,Z1851,Z2579⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2801,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z3651,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1508,Z2049⟩,⟨⟨(R Z495 u3 3),(R u123 (R u121 Z3038 121) 123),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1110,Z3833,Z1110,Z1110⟩,Z1588,Z2275⟩,⟨⟨(R Z630 u69 69),Z3313,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1277,Z4049,Z1277,Z1277⟩,Z1731,Z2420⟩,⟨⟨(R Z789 u72 72),Z3488,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1407,Z4113,Z1407,Z1407⟩,Z1890,Z2691⟩⟩,⟨⟨⟨Z368,Z2834,Z368,Z368⟩,⟨Z1002,Z3707,Z1002,Z1002⟩,Z1528,Z2117⟩,⟨⟨Z527,Z3098,Z527,Z527⟩,⟨(R u71 Z1150 71),Z3873,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1620,(R u110 Z2358 110)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3337,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4065,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1777,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z845,Z3530,Z845,Z845⟩,⟨Z1423,Z4129,Z1423,Z1423⟩,(R u110 (R u70 Z1940 70) 110),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z425,(R Z2883 u64 64),Z425,Z425⟩,⟨Z1041,Z3753,Z1041,Z1041⟩,Z1545,(R Z2192 u44 44)⟩,⟨⟨Z564,(R (R (R Z3233 u59 59) u61 61) u64 64),Z564,Z564⟩,⟨(R Z1184 u8 8),Z4017,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u1 Z1644 1),(R u110 Z2378 110)⟩,⟨⟨(R u71 Z717 71),Z3388,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u123 Z1366 123),Z4081,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z1829,Z2486⟩,⟨⟨Z882,Z3572,Z882,Z882⟩,⟨(R Z1451 u61 61),Z4145,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u7 Z1976 7),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2785,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z947 u67 67) u115 115),Z3615,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,⟨Z1490,Z4165,Z1490,Z1490⟩,Z2023⟩,⟨⟨(R Z469 u66 66),Z2908,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1079,Z3817,Z1079,Z1079⟩,Z1573,Z2262⟩,⟨⟨(R Z604 u5 5),Z3301,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1225 57),Z4037,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1707,Z2401⟩,⟨⟨(R Z763 u8 8),Z3441,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1391,Z4101,Z1391,Z1391⟩,Z1858,(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2805,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3656,Z986,Z986⟩,Z1512,(R Z2060 u72 72)⟩,⟨⟨Z503,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z503,Z503⟩,⟨(R u7 Z1120 7),Z3840,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1595,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u6 Z638 6),Z3317,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1291 u58 58),Z4053,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1742 u66 66),Z2429⟩,⟨⟨(R u1 Z798 1),Z3498,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1411,(R (R Z4117 u51 51) u115 115),Z1411,Z1411⟩,(R Z1901 u69 69),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2841,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1009,Z3713,Z1009,Z1009⟩,Z1532,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R Z550 u44 44),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1156 71),Z3877,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1624,(R u110 Z2362 110)⟩,⟨⟨Z686,Z3352,Z686,Z686⟩,⟨Z1328,Z4069,Z1328,Z1328⟩,(R (R Z1797 u67 67) u115 115),Z2466⟩,⟨⟨Z856,Z3545,Z856,Z856⟩,⟨Z1427,Z4133,Z1427,Z1427⟩,(R u70 Z1947 70),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z434,Z2888,Z434,Z434⟩,⟨(R Z1051 u69 69),Z3759,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1550,(R Z2196 u59 59)⟩,⟨⟨Z569,(R u123 Z3242 123),Z569,Z569⟩,⟨Z1190,Z4021,Z1190,Z1190⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨(R u71 Z726 71),Z3412,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1375,Z4085,Z1375,Z1375⟩,Z1836,(R u57 Z2505 57)⟩,⟨⟨(R Z892 u66 66),Z3579,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1457,Z4149,Z1457,Z1457⟩,(R u71 Z1991 71),Z2760⟩⟩⟩,⟨⟨⟨⟨Z161,Z2790,Z161,Z161⟩,⟨Z951,Z3632,Z951,Z951⟩,Z1494,(R Z2034 u8 8)⟩,⟨⟨Z477,(R u57 Z2926 57),Z477,Z477⟩,⟨(R u70 Z1093 70),Z3823,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1579,Z2266⟩,⟨⟨Z613,Z3305,Z613,Z613⟩,⟨(R u57 Z1232 57),Z4041,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1718 u2 2),Z2411⟩,⟨⟨Z772,Z3456,Z772,Z772⟩,⟨Z1395,Z4105,Z1395,Z1395⟩,(R Z1874 u5 5),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2810,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z994,Z3666,Z994,Z994⟩,Z1517,(R u57 Z2070 57)⟩,⟨⟨Z510,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z510,Z510⟩,⟨(R u7 Z1129 7),Z3859,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1610 u64 64),(R Z2302 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3321,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1295 u58 58),(R (R Z4057 u51 51) u115 115),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1746,Z2433⟩,⟨⟨(R u1 Z806 1),Z3508,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1415,Z4121,Z1415,Z1415⟩,(R u6 Z1912 6),Z2700⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z2854 u115 115),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1025 u5 5),Z3719,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1536,(R u110 Z2156 110)⟩,⟨⟨Z554,(R u110 Z3198 110),Z554,Z554⟩,⟨Z1165,Z3881,Z1165,Z1165⟩,Z1629,(R u110 Z2367 110)⟩,⟨⟨(R u7 Z695 7),Z3375,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1345 u59 59),Z4073,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1803,(R u110 Z2472 110)⟩,⟨⟨(R Z866 u2 2),Z3550,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1434,Z4137,Z1434,Z1434⟩,Z1958,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2892,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1056 u69 69),Z3767,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1558,(R u123 Z2215 123)⟩,⟨⟨Z575,(R u123 Z3254 123),Z575,Z575⟩,⟨Z1196,Z4025,Z1196,Z1196⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨(R u71 Z732 71),Z3418,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1379,Z4089,Z1379,Z1379⟩,Z1841,Z2547⟩,⟨⟨(R Z897 u66 66),Z3589,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z4153 u51 51) u115 115),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u71 Z1999 71),Z2765⟩⟩⟩,⟨⟨⟨⟨Z187,Z2794,Z187,Z187⟩,⟨Z972,Z3641,Z972,Z972⟩,Z1500,Z2042⟩,⟨⟨Z484,(R u123 (R u121 Z3026 121) 123),Z484,Z484⟩,⟨(R u70 Z1100 70),Z3827,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1584,Z2270⟩,⟨⟨Z622,Z3309,Z622,Z622⟩,⟨Z1269,Z4045,Z1269,Z1269⟩,Z1724,Z2415⟩,⟨⟨Z781,Z3472,Z781,Z781⟩,⟨Z1403,Z4109,Z1403,Z1403⟩,Z1883,Z2687⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2821,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3689,Z998,Z998⟩,Z1522,(R u57 Z2078 57)⟩,⟨⟨(R Z522 u67 67),(R u123 Z3086 123),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1142 71),Z3863,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1615,Z2317⟩,⟨⟨(R u70 Z667 70),Z3328,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z4061,Z1312,Z1312⟩,(R (R Z1769 u3 3) u51 51),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3519,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1419,Z4125,Z1419,Z1419⟩,(R u6 Z1924 6),Z2706⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2859,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z3735,Z1034,Z1034⟩,Z1540,Z2170⟩,⟨⟨Z558,(R (R Z3206 u122 122) u125 125),Z558,Z558⟩,⟨Z1174,Z3885,Z1174,Z1174⟩,Z1636,(R u110 Z2372 110)⟩,⟨⟨(R u7 Z703 7),Z3382,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u123 Z1355 123),Z4077,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R (R Z1823 u44 44) u52 52),(R u110 Z2476 110)⟩,⟨⟨Z875,Z3566,Z875,Z875⟩,⟨Z1442,(R (R Z4141 u51 51) u115 115),Z1442,Z1442⟩,(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z451,Z2900,Z451,Z451⟩,⟨(R u6 Z1065 6),Z3776,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1564,Z2251⟩,⟨⟨Z579,(R Z3261 u125 125),Z579,Z579⟩,⟨Z1204,Z4029,Z1204,Z1204⟩,Z1694,Z2390⟩,⟨⟨Z746,Z3425,Z746,Z746⟩,⟨Z1383,Z4093,Z1383,Z1383⟩,Z1847,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z903,Z3596,Z903,Z903⟩,⟨Z1481,(R (R Z4157 u51 51) u115 115),Z1481,Z1481⟩,(R u71 Z2004 71),Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z3610,Z926,Z926⟩,⟨Z1486,Z4162,Z1486,Z1486⟩,Z2017⟩,⟨⟨Z463,Z2905,Z463,Z463⟩,⟨(R u6 Z1074 6),Z3803,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1570,Z2258⟩,⟨⟨Z599,Z3298,Z599,Z599⟩,⟨(R Z1214 u72 72),Z4034,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1701,Z2396⟩,⟨⟨Z758,Z3436,Z758,Z758⟩,⟨Z1388,Z4098,Z1388,Z1388⟩,Z1852,Z2580⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2802,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3652,Z978,Z978⟩,Z1509,Z2051⟩,⟨⟨(R Z496 u3 3),(R u123 (R u121 Z3041 121) 123),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1113 7),Z3835,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1590,Z2276⟩,⟨⟨(R Z631 u69 69),Z3314,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1280,Z4050,Z1280,Z1280⟩,Z1733,Z2421⟩,⟨⟨(R Z791 u72 72),Z3489,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1408,Z4114,Z1408,Z1408⟩,Z1892,Z2692⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2835,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z3708,Z1003,Z1003⟩,Z1529,Z2126⟩,⟨⟨Z528,(R Z3104 u122 122),Z528,Z528⟩,⟨(R u71 Z1152 71),Z3874,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1621,(R u110 Z2359 110)⟩,⟨⟨(R u70 Z676 70),Z3339,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z4066,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1783,(R u110 Z2463 110)⟩,⟨⟨Z847,Z3531,Z847,Z847⟩,⟨Z1424,Z4130,Z1424,Z1424⟩,(R u70 Z1941 70),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z428,(R (R Z2884 u52 52) u64 64),Z428,Z428⟩,⟨Z1043,Z3756,Z1043,Z1043⟩,Z1546,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z565,(R (R (R Z3234 u59 59) u61 61) u64 64),Z565,Z565⟩,⟨(R Z1186 u8 8),Z4018,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u1 Z1647 1),(R u110 Z2379 110)⟩,⟨⟨(R u71 Z720 71),Z3390,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u123 Z1367 123),Z4082,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z1833,(R u57 Z2493 57)⟩,⟨⟨Z884,Z3574,Z884,Z884⟩,⟨(R Z1453 u61 61),Z4146,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u7 Z1977 7),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z948 u67 67) u115 115),Z3616,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,⟨Z1491,Z4166,Z1491,Z1491⟩,Z2025⟩,⟨⟨(R Z472 u66 66),Z2909,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1086 70),Z3818,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1575,Z2263⟩,⟨⟨Z609,Z3302,Z609,Z609⟩,⟨(R u57 Z1226 57),Z4038,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1710,Z2404⟩,⟨⟨Z768,Z3443,Z768,Z768⟩,⟨Z1392,Z4102,Z1392,Z1392⟩,Z1860,(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2806,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z3661,Z990,Z990⟩,Z1513,(R Z2061 u72 72)⟩,⟨⟨Z504,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z504,Z504⟩,⟨(R u7 Z1124 7),Z3841,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1599,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u6 Z641 6),Z3318,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1743 u66 66),Z2430⟩,⟨⟨(R u1 Z800 1),Z3500,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1412,Z4118,Z1412,Z1412⟩,(R Z1902 u69 69),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2846,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,Z3715,Z1013,Z1013⟩,Z1533,(R (R Z2142 u46 46) u58 58)⟩,⟨⟨(R Z551 u44 44),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1158,Z3878,Z1158,Z1158⟩,Z1626,(R u110 Z2363 110)⟩,⟨⟨(R u7 Z688 7),Z3353,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1334,Z4070,Z1334,Z1334⟩,(R (R Z1798 u67 67) u115 115),Z2468⟩,⟨⟨Z858,Z3546,Z858,Z858⟩,⟨Z1428,(R (R Z4134 u51 51) u115 115),Z1428,Z1428⟩,(R u110 (R u70 Z1949 70) 110),Z2729⟩⟩,⟨⟨⟨Z437,Z2889,Z437,Z437⟩,⟨(R Z1053 u69 69),Z3760,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1552,(R u123 Z2204 123)⟩,⟨⟨Z570,(R u123 Z3243 123),Z570,Z570⟩,⟨Z1191,Z4022,Z1191,Z1191⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨(R u71 Z727 71),Z3413,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1376,Z4086,Z1376,Z1376⟩,Z1837,(R u57 Z2506 57)⟩,⟨⟨(R Z894 u66 66),Z3581,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1462,Z4150,Z1462,Z1462⟩,(R u71 Z1993 71),Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2791,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z952,Z3633,Z952,Z952⟩,Z1496,(R Z2035 u8 8)⟩,⟨⟨Z478,(R u57 Z2927 57),Z478,Z478⟩,⟨(R u70 Z1095 70),Z3824,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1581,Z2267⟩,⟨⟨Z616,Z3306,Z616,Z616⟩,⟨(R u57 Z1234 57),(R (R Z4042 u51 51) u115 115),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1720,Z2412⟩,⟨⟨Z775,Z3458,Z775,Z775⟩,⟨Z1396,Z4106,Z1396,Z1396⟩,(R Z1875 u5 5),Z2684⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2814,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z3668,Z995,Z995⟩,Z1518,(R u57 Z2072 57)⟩,⟨⟨Z512,(R u123 Z3083 123),Z512,Z512⟩,⟨(R u7 Z1130 7),Z3860,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1612 u64 64),(R u110 Z2304 110)⟩,⟨⟨(R Z656 u46 46),Z3323,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1306,Z4058,Z1306,Z1306⟩,Z1748,Z2434⟩,⟨⟨(R u1 Z808 1),Z3510,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1416,Z4122,Z1416,Z1416⟩,(R u6 Z1915 6),Z2701⟩⟩,⟨⟨⟨Z391,(R Z2855 u115 115),Z391,Z391⟩,⟨(R Z1027 u5 5),Z3722,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1537,Z2158⟩,⟨⟨Z555,Z3199,Z555,Z555⟩,⟨Z1168,Z3882,Z1168,Z1168⟩,Z1633,(R u110 Z2368 110)⟩,⟨⟨(R u7 Z697 7),Z3376,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1346 u59 59),Z4074,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1806,(R u110 Z2473 110)⟩,⟨⟨(R Z868 u2 2),Z3559,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1436,Z4138,Z1436,Z1436⟩,(R u7 Z1962 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2896,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1057,Z3769,Z1057,Z1057⟩,Z1561,(R u123 Z2216 123)⟩,⟨⟨Z576,(R u123 Z3255 123),Z576,Z576⟩,⟨Z1198,(R (R Z4026 u51 51) u115 115),Z1198,Z1198⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨Z735,Z3420,Z735,Z735⟩,⟨Z1380,Z4090,Z1380,Z1380⟩,Z1842,Z2548⟩,⟨⟨Z898,Z3591,Z898,Z898⟩,⟨(R Z1478 u125 125),(R (R Z4154 u51 51) u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u71 Z2000 71),Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2796,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z973 u52 52),Z3642,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1502,Z2043⟩,⟨⟨Z487,(R u123 (R u121 Z3028 121) 123),Z487,Z487⟩,⟨(R u70 Z1102 70),Z3828,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1585,Z2271⟩,⟨⟨Z625,Z3310,Z625,Z625⟩,⟨Z1270,Z4046,Z1270,Z1270⟩,Z1725,Z2416⟩,⟨⟨Z784,Z3473,Z784,Z784⟩,⟨Z1404,Z4110,Z1404,Z1404⟩,Z1884,Z2688⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2829 u51 51),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3690,Z999,Z999⟩,Z1523,(R u57 Z2080 57)⟩,⟨⟨(R Z524 u67 67),(R u123 Z3087 123),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1144 71),Z3864,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1616,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3331,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4062,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R (R Z1772 u3 3) u51 51),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3521,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1420,(R (R Z4126 u51 51) u115 115),Z1420,Z1420⟩,(R Z1926 u46 46),Z2712⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2862,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1035,Z3737,Z1035,Z1035⟩,Z1541,Z2183⟩,⟨⟨Z559,Z3211,Z559,Z559⟩,⟨Z1176,Z3886,Z1176,Z1176⟩,Z1637,(R u110 Z2374 110)⟩,⟨⟨(R u7 Z704 7),Z3384,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u123 Z1357 123),Z4078,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R (R Z1824 u44 44) u52 52),(R u110 Z2477 110)⟩,⟨⟨Z876,Z3568,Z876,Z876⟩,⟨Z1445,Z4142,Z1445,Z1445⟩,(R u7 Z1971 7),Z2753⟩⟩,⟨⟨⟨Z453,Z2901,Z453,Z453⟩,⟨(R u6 Z1067 6),Z3778,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1565,Z2253⟩,⟨⟨Z580,Z3291,Z580,Z580⟩,⟨Z1207,Z4030,Z1207,Z1207⟩,Z1695,Z2392⟩,⟨⟨Z749,Z3427,Z749,Z749⟩,⟨Z1384,Z4094,Z1384,Z1384⟩,Z1848,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z909,Z3598,Z909,Z909⟩,⟨Z1482,Z4158,Z1482,Z1482⟩,Z2005,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2783,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z929,Z3613,Z929,Z929⟩,⟨Z1487,Z4163,Z1487,Z1487⟩,Z2019⟩,⟨⟨Z466,Z2906,Z466,Z466⟩,⟨(R u6 Z1076 6),Z3805,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1571,Z2260⟩,⟨⟨(R Z601 u5 5),Z3299,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1220 57),Z4035,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1704,Z2398⟩,⟨⟨(R Z760 u8 8),Z3437,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1389,Z4099,Z1389,Z1389⟩,Z1853,Z2583⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2803,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3653,Z981,Z981⟩,Z1510,Z2054⟩,⟨⟨(R Z500 u3 3),(R u123 (R Z3050 u115 115) 123),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1116 7),Z3837,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1592,Z2287⟩,⟨⟨Z633,Z3315,Z633,Z633⟩,⟨Z1283,Z4051,Z1283,Z1283⟩,Z1736,Z2422⟩,⟨⟨Z792,Z3491,Z792,Z792⟩,⟨Z1409,Z4115,Z1409,Z1409⟩,Z1895,Z2693⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2836,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3710,Z1004,Z1004⟩,Z1530,(R (R (R Z2138 u44 44) u46 46) u58 58)⟩,⟨⟨Z532,Z3158,Z532,Z532⟩,⟨(R u71 Z1153 71),Z3875,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1622,(R u110 Z2360 110)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3341,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1322,Z4067,Z1322,Z1322⟩,(R (R Z1795 u67 67) u115 115),(R u110 Z2464 110)⟩,⟨⟨Z849,Z3534,Z849,Z849⟩,⟨Z1425,Z4131,Z1425,Z1425⟩,(R u70 Z1944 70),(R Z2724 u61 61)⟩⟩,⟨⟨⟨Z431,(R (R Z2885 u52 52) u64 64),Z431,Z431⟩,⟨Z1045,Z3757,Z1045,Z1045⟩,Z1547,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z566,(R (R Z3236 u59 59) u64 64),Z566,Z566⟩,⟨(R Z1187 u8 8),Z4019,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u1 Z1649 1),(R u110 Z2380 110)⟩,⟨⟨(R u71 Z721 71),Z3403,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u123 Z1368 123),Z4083,(R u123 Z1368 123),(R u123 Z1368 123)⟩,Z1834,(R u57 Z2496 57)⟩,⟨⟨Z886,Z3575,Z886,Z886⟩,⟨(R Z1454 u61 61),(R (R Z4147 u51 51) u115 115),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u7 Z1978 7),Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2787,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z949 u67 67) u115 115),Z3619,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,⟨Z1492,Z4167,Z1492,Z1492⟩,Z2028⟩,⟨⟨(R Z473 u66 66),Z2910,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1089 70),Z3820,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1576,Z2264⟩,⟨⟨Z610,Z3303,Z610,Z610⟩,⟨(R u57 Z1229 57),Z4039,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1715 u2 2),Z2409⟩,⟨⟨Z769,Z3445,Z769,Z769⟩,⟨Z1393,Z4103,Z1393,Z1393⟩,Z1866,(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2808,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3663,Z992,Z992⟩,Z1514,(R Z2063 u72 72)⟩,⟨⟨Z506,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z506,Z506⟩,⟨(R u7 Z1126 7),Z3854,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1601,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u6 Z644 6),Z3319,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1293 u58 58),Z4055,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1744 u66 66),Z2431⟩,⟨⟨(R u1 Z802 1),Z3501,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1413,Z4119,Z1413,Z1413⟩,Z1905,(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2847,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1019,Z3716,Z1019,Z1019⟩,Z1534,(R (R (R Z2143 u44 44) u46 46) u58 58)⟩,⟨⟨(R Z552 u44 44),(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1163,Z3879,Z1163,Z1163⟩,Z1627,(R u110 Z2365 110)⟩,⟨⟨(R u7 Z691 7),Z3372,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1339,(R (R Z4071 u51 51) u115 115),Z1339,Z1339⟩,Z1799,Z2470⟩,⟨⟨Z860,Z3547,Z860,Z860⟩,⟨Z1430,Z4135,Z1430,Z1430⟩,(R u70 Z1950 70),Z2736⟩⟩,⟨⟨⟨Z440,Z2890,Z440,Z440⟩,⟨(R Z1054 u69 69),Z3762,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1553,(R u123 Z2206 123)⟩,⟨⟨Z572,(R u123 Z3244 123),Z572,Z572⟩,⟨Z1193,Z4023,Z1193,Z1193⟩,(R u1 Z1659 1),Z2384⟩,⟨⟨(R u71 Z729 71),Z3415,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1377,Z4087,Z1377,Z1377⟩,Z1838,(R Z2511 u51 51)⟩,⟨⟨(R Z895 u66 66),Z3582,(R Z895 u66 66),(R Z895 u66 66)⟩,⟨Z1468,Z4151,Z1468,Z1468⟩,(R u71 Z1994 71),Z2762⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2792,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z962,Z3635,Z962,Z962⟩,Z1497,Z2038⟩,⟨⟨Z480,(R u57 Z2928 57),Z480,Z480⟩,⟨(R u70 Z1097 70),Z3825,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1582,Z2268⟩,⟨⟨Z618,Z3307,Z618,Z618⟩,⟨(R u57 Z1235 57),Z4043,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1721,Z2413⟩,⟨⟨Z777,Z3469,Z777,Z777⟩,⟨Z1400,(R (R Z4107 u51 51) u115 115),Z1400,Z1400⟩,Z1879,Z2685⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2815,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z996,Z3670,Z996,Z996⟩,Z1519,(R u57 Z2074 57)⟩,⟨⟨Z513,(R u123 Z3084 123),Z513,Z513⟩,⟨Z1132,Z3861,Z1132,Z1132⟩,(R Z1613 u64 64),(R u110 Z2306 110)⟩,⟨⟨(R u70 Z661 70),Z3325,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,Z4059,Z1307,Z1307⟩,Z1751,Z2435⟩,⟨⟨(R u1 Z811 1),Z3512,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1417,Z4123,Z1417,Z1417⟩,(R u6 Z1918 6),Z2703⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z2857 u115 115),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1031,Z3724,Z1031,Z1031⟩,Z1538,(R u110 Z2161 110)⟩,⟨⟨Z556,(R u110 Z3200 110),Z556,Z556⟩,⟨Z1170,Z3883,Z1170,Z1170⟩,Z1634,(R u110 Z2369 110)⟩,⟨⟨(R u7 Z700 7),Z3378,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1347 u59 59),Z4075,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1812,(R u110 Z2474 110)⟩,⟨⟨Z872,Z3563,Z872,Z872⟩,⟨Z1439,Z4139,Z1439,Z1439⟩,(R u7 Z1965 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z448,Z2897,Z448,Z448⟩,⟨(R u6 Z1060 6),Z3774,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1562,(R Z2218 u105 105)⟩,⟨⟨Z577,(R u123 Z3256 123),Z577,Z577⟩,⟨Z1200,Z4027,Z1200,Z1200⟩,(R (R Z1687 u105 105) u113 113),Z2388⟩,⟨⟨Z739,Z3422,Z739,Z739⟩,⟨Z1381,Z4091,Z1381,Z1381⟩,Z1843,Z2551⟩,⟨⟨Z899,Z3593,Z899,Z899⟩,⟨(R (R Z1479 u89 89) u125 125),(R (R Z4155 u51 51) u115 115),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u71 Z2002 71),Z2767⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2797,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z975 u52 52),Z3644,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1505,Z2045⟩,⟨⟨Z490,(R u123 (R u121 Z3029 121) 123),Z490,Z490⟩,⟨(R u70 Z1103 70),Z3829,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1586,Z2272⟩,⟨⟨(R Z627 u69 69),Z3311,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1272,Z4047,Z1272,Z1272⟩,Z1727,Z2418⟩,⟨⟨(R Z786 u72 72),Z3475,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1405,Z4111,Z1405,Z1405⟩,Z1886,Z2689⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2831 u51 51),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3691,Z1000,Z1000⟩,Z1525,(R u57 Z2081 57)⟩,⟨⟨(R Z525 u67 67),(R u123 Z3088 123),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1146 71),Z3866,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1618,(R u110 Z2356 110)⟩,⟨⟨(R u70 Z670 70),Z3333,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4063,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1773,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3522,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1421,Z4127,Z1421,Z1421⟩,(R u70 Z1935 70),Z2713⟩⟩,⟨⟨⟨Z421,(R (R Z2880 u52 52) u64 64),Z421,Z421⟩,⟨Z1037,Z3739,Z1037,Z1037⟩,Z1543,Z2188⟩,⟨⟨Z560,Z3231,Z560,Z560⟩,⟨Z1178,Z4015,Z1178,Z1178⟩,Z1638,(R u110 Z2376 110)⟩,⟨⟨(R u7 Z706 7),Z3385,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u123 Z1358 123),Z4079,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R (R Z1825 u44 44) u52 52),Z2479⟩,⟨⟨Z878,Z3569,Z878,Z878⟩,⟨Z1449,Z4143,Z1449,Z1449⟩,(R u7 Z1973 7),Z2754⟩⟩,⟨⟨⟨Z457,Z2902,Z457,Z457⟩,⟨(R u6 Z1069 6),Z3780,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1566,Z2254⟩,⟨⟨Z590,Z3292,Z590,Z590⟩,⟨(R Z1210 u72 72),Z4031,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1696,Z2393⟩,⟨⟨Z751,Z3430,Z751,Z751⟩,⟨Z1385,Z4095,Z1385,Z1385⟩,Z1849,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3602,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,⟨Z1483,Z4159,Z1483,Z1483⟩,Z2011,Z2776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
