import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2449441 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12080578612) (lf 286739) (lf 286739)) (lf 7315365933) (lf 14966972619) (lf 17248821441)) (node (lf 1187857) (lf 846777897163571348) (lf 139103053766861) (lf 3506487)) (node (lf 1269787) (lf 139101174472885) (lf 6913024035) (lf 3252619)) (node (lf 7084274890716363292816) (lf 13356277955) (lf 2056419) (lf 12885426183))) (node (node (node (lf 303109) (lf 12885737536) (lf 303109) (lf 303109)) (lf 3154468903) (lf 1744981) (lf 3383707)) (node (lf 10403094675) (lf 34638710399019) (lf 53332690034719) (lf 3342667)) (node (lf 4093878299) (lf 69823350956063) (lf 1612349146650951718) (lf 3539325)) (node (lf 1351717) (lf 117111747289283) (lf 17114816731) (lf 10201735192))) (node (node (node (lf 9740061023700435124228) (lf 139652607492186) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11215908654132681342992) (lf 22952001606) (lf 3195157)) (node (lf 83417800140907063963435012) (lf 9224227824150620029082) (lf 140202833862815) (lf 3359067)) (node (lf 2214846487) (lf 1144019871287689390) (lf 68726792429613) (lf 1089576)) (node (lf 56628003282983) (lf 6107521091) (lf 1153060608667254972) (lf 983057))) (node (node (lf 918828892453732484) (lf 12148170915) (lf 138003676373211) (lf 3408169)) (node (lf 2080563219) (lf 68723570810925) (lf 141302345474265) (lf 3408231)) (node (lf 12819095703) (lf 106115691323553) (lf 2105583) (lf 1089638)) (node (lf 3959775267) (lf 14832738501) (lf 140203773386943) (lf 12885426216)))) (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 15906218155) (lf 8781650092566125297862) (lf 3195139)) (node (lf 663569) (lf 4228276247) (lf 123709890928797) (lf 3440955)) (node (lf 50031738707987) (lf 139100905971869) (lf 59930162520133) (lf 3449251)) (node (lf 1335331) (lf 14161600707) (lf 1859763) (lf 15033171975))) (node (node (node (lf 1351813) (lf 119860995244116) (lf 1351813) (lf 1351813)) (lf 7449600047) (lf 121510330785941) (lf 3195149)) (node (lf 12013756563) (lf 34638576115739) (lf 69825498701903) (lf 3342673)) (node (lf 10478020867438799962132) (lf 69823216705583) (lf 7449894987) (lf 3441023)) (node (lf 29140078370853) (lf 6912794691) (lf 25502392428) (lf 12080783412))) (node (node (node (lf 630801) (lf 138553498501216) (lf 630801) (lf 630801)) (lf 864788446912544912) (lf 123709622493337) (lf 3424537)) (node (lf 117110136283283) (lf 1548349) (lf 1144037465621381278) (lf 3375457)) (node (lf 4228112411) (lf 1581121) (lf 8523735143) (lf 12483338298)) (node (lf 11678310534) (lf 113263389532354) (lf 210015244632126) (lf 17046683665))) (node (node (lf 647215) (lf 837768498751226002) (lf 8191345281055680184474) (lf 3195179)) (node (lf 86871553228934) (lf 95509714816837451367415836) (lf 8302034753247350751392) (lf 3359083)) (node (lf 1318945) (lf 106115557105825) (lf 1941681) (lf 16912523388)) (node (lf 102816082649251) (lf 1695823) (lf 9445881521099197104318) (lf 819240)))) (node (node (node (node (lf 1597575) (lf 12483084346) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 15101206733) (lf 3260675)) (node (lf 1712273) (lf 170428463464470) (lf 139103053717661) (lf 3350935)) (node (lf 120409073885339) (lf 4362592315) (lf 1603340847750594596) (lf 3187075)) (node (lf 2886000675) (lf 8338874188302428700867) (lf 3080313) (lf 835591))) (node (node (node (lf 188423) (lf 14228062292) (lf 188423) (lf 188423)) (lf 16040452267) (lf 121510330671253) (lf 3162383)) (node (lf 29138736029715) (lf 11584834533905444192282) (lf 6376087583) (lf 3473749)) (node (lf 14832345243) (lf 106115691405487) (lf 1630363544824922154) (lf 1105925)) (node (lf 99517413499043) (lf 1630405) (lf 208915598770236) (lf 14228267092))) (node (node (node (lf 1417361) (lf 16912449636) (lf 1417361) (lf 1417361)) (lf 3557187619) (lf 1794139) (lf 3244315)) (node (lf 6641530511650192507012) (lf 68723839311931) (lf 193520556818464) (lf 3514795)) (node (lf 6375858207) (lf 1441187619047702560) (lf 8523735087) (lf 14228168788)) (node (lf 1333091880732508196) (lf 7315497035) (lf 141304358985967) (lf 119856968712216))) (node (node (lf 1695889) (lf 1387141674136125476) (lf 9224371956382669815962) (lf 3391797)) (node (lf 101715631349909) (lf 139101174472891) (lf 9445746396616225063072) (lf 3285391)) (node (lf 53330676293657) (lf 9445602264933327044768) (lf 1712305) (lf 1105937)) (node (lf 1417261) (lf 6375989323) (lf 141304359002337) (lf 17046683688)))) (node (node (node (node (lf 873787397950718084) (lf 116561118134336) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 14295916691) (lf 3449251)) (node (lf 1812127763) (lf 12886417588) (lf 9298167940976408625308) (lf 3178821)) (node (lf 981871590655615122) (lf 4362592303) (lf 61029808136231) (lf 3416479)) (node (lf 15235063971) (lf 55531042086981) (lf 3080313) (lf 16912449543))) (node (node (node (lf 1237127) (lf 14630551642) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 972894631594852500) (lf 3326223)) (node (lf 29139004497941) (lf 105015911276699) (lf 123710025195727) (lf 3424599)) (node (lf 12684861589) (lf 140200686117023) (lf 7315693613) (lf 1089553)) (node (lf 1368103) (lf 1777873) (lf 1153060609606910172) (lf 819217))) (node (node (node (lf 1679493) (lf 17046683750) (lf 1679493) (lf 1679493)) (lf 417811) (lf 190221619118106) (lf 3277089)) (node (lf 1677910035) (lf 35738221977645) (lf 123710025212121) (lf 3457381)) (node (lf 14966595743) (lf 141300197744829) (lf 17114718383) (lf 15033475168)) (node (lf 1400875) (lf 13758980293) (lf 140204578824415) (lf 138548666662936))) (node (node (lf 1433759) (lf 103916265447603) (lf 123709890977949) (lf 3522869)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 6778806339) (lf 3424627)) (node (lf 123708011454623) (lf 5033730115) (lf 2056439) (lf 12080021511)) (node (lf 4094042157) (lf 7449862223) (lf 141304358772929) (lf 119858847760436))))) (node (node (node (node (node (lf 548883) (lf 138550545711156) (lf 548883) (lf 548883)) (lf 90673421238059478307651620) (lf 16040714443) (lf 1157564759124213952)) (node (lf 139273) (lf 828761849185206420) (lf 139103053766813) (lf 3522871)) (node (lf 50029859676187) (lf 139101174472877) (lf 811075) (lf 3375481)) (node (lf 8264866511433774596240) (lf 13624713411) (lf 2056403) (lf 12886007872))) (node (node (node (lf 565253) (lf 12885884992) (lf 565253) (lf 565253)) (lf 7449468971) (lf 22817710148) (lf 3178761)) (node (lf 14161191059) (lf 34638710399003) (lf 6510338127) (lf 3178833)) (node (lf 2214830101) (lf 4228341807) (lf 7449976907) (lf 3359103)) (node (lf 29139809902627) (lf 14295867589) (lf 17114816699) (lf 327697))) (node (node (node (lf 684626317392527492) (lf 15033204832) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702701) (lf 22952001558) (lf 3227925)) (node (lf 83418980732527781374738436) (lf 9224227824150619963546) (lf 140202699612367) (lf 3391835)) (node (lf 4228128799) (lf 1144019871287689374) (lf 16980484301) (lf 12080021509)) (node (lf 6912548903) (lf 12175256455500821782594) (lf 2089087) (lf 1187960))) (node (node (lf 253969) (lf 12148170899) (lf 122610379350171) (lf 3424553)) (node (lf 188435) (lf 68723570810909) (lf 123709890961569) (lf 3424615)) (node (lf 14966579351) (lf 141300197744817) (lf 1958065) (lf 983045)) (node (lf 10994520702001000833058) (lf 15906480325) (lf 9445881521099734106334) (lf 14227767336)))) (node (node (node (node (lf 1597573) (lf 119859250413626) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 1513254010252525584) (lf 3219847)) (node (lf 1187977) (lf 3422871575) (lf 139103322218701) (lf 3522875)) (node (lf 10404224882845128286226) (lf 7084401006900703232156) (lf 55531981545509) (lf 3473785)) (node (lf 2885984291) (lf 15235342531) (lf 1728691) (lf 15033491552))) (node (node (node (lf 1613957) (lf 123159530176596) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 117112149942421) (lf 3244301)) (node (lf 14161240211) (lf 32439015923739) (lf 69825498701855) (lf 3375445)) (node (lf 10805813403) (lf 69823216705567) (lf 1630363545496207434) (lf 3473791)) (node (lf 55528357437477) (lf 6912860231) (lf 208915598770236) (lf 12483436602))) (node (node (node (lf 630813) (lf 139653010145376) (lf 630813) (lf 630813)) (lf 1466419) (lf 14564368537) (lf 3490073)) (node (lf 99516339658901) (lf 35738222026805) (lf 1144036915530023070) (lf 3408225)) (node (lf 6375596059) (lf 35738356260913) (lf 7449927759) (lf 12885426181)) (node (lf 26940786663461) (lf 119860593516738) (lf 210015244501054) (lf 17046839422))) (node (node (lf 9961593105864873607174) (lf 1482805) (lf 9224371956933029675162) (lf 3457325)) (node (lf 1253401) (lf 106115557187765) (lf 9445746397716005191840) (lf 3391851)) (node (lf 35736342749209) (lf 9445602264933595545776) (lf 15906513073) (lf 17046683653)) (node (lf 95669055742114) (lf 5436465223) (lf 9445881518900173848766) (lf 835624)))) (node (node (node (node (lf 1335443) (lf 12483231802) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 1843409) (lf 3326211)) (node (lf 1543675923) (lf 170427658059798) (lf 8265136760400524181660) (lf 3440961)) (node (lf 120409073901723) (lf 35738356244527) (lf 1603336999258325028) (lf 3219847)) (node (lf 3422871587) (lf 1613893) (lf 3080313) (lf 1106022))) (node (node (node (lf 319495) (lf 138552693194836) (lf 319495) (lf 319495)) (lf 12819226791) (lf 990910679573217476) (lf 3211535)) (node (lf 46730922074131) (lf 105016045559979) (lf 69825364451359) (lf 3490133)) (node (lf 10805813397) (lf 106115691405471) (lf 1941613) (lf 1089543)) (node (lf 94569074278532) (lf 1712325) (lf 208915598770236) (lf 14630920282))) (node (node (node (lf 1679505) (lf 17046683748) (lf 1679505) (lf 1679505)) (lf 3557187603) (lf 190221820584010) (lf 3277083)) (node (lf 7822122132367603810436) (lf 33539064504365) (lf 1585320401457250336) (lf 3375461)) (node (lf 10805829787) (lf 1441187619047604256) (lf 69826438291535) (lf 14630469637)) (node (lf 1333088032240467976) (lf 5436448837) (lf 141304358953183) (lf 123155503644696))) (node (node (lf 1302663) (lf 1387141674136125460) (lf 123709890978005) (lf 3424565)) (node (lf 119309428007061) (lf 103916399665325) (lf 1859683) (lf 3482023)) (node (lf 87045020344130017658339344) (lf 9445602263833815416992) (lf 1153052362329948336) (lf 1187975)) (node (lf 3288703019) (lf 7449731147) (lf 141304359002305) (lf 102266661453876)))) (node (node (node (node (lf 1089541) (lf 119859653066816) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 14698569923) (lf 3482023)) (node (lf 3422740499) (lf 12416614552) (lf 1826911) (lf 3342661)) (node (lf 981886983818403986) (lf 4362592287) (lf 1612349146651181126) (lf 3441021)) (node (lf 15235080355) (lf 11953940561512599404548) (lf 17114833147) (lf 16912539772))) (node (node (node (lf 1368199) (lf 14630568026) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 990909030104334484) (lf 3490067)) (node (lf 46731190542357) (lf 105015911211163) (lf 140202833862875) (lf 3473751)) (node (lf 14832345237) (lf 140200551866543) (lf 8389501005) (lf 1187973)) (node (lf 2751782947) (lf 972891882010476680) (lf 1153060609606910140) (lf 1187940))) (node (node (node (lf 1417373) (lf 16912449656) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 1558297154224209946) (lf 3391779)) (node (lf 1677910035) (lf 35738221977629) (lf 123710025212065) (lf 3506533)) (node (lf 10671579287) (lf 106115691389105) (lf 139654017433774) (lf 819205)) (node (lf 25841543503907) (lf 14832738507) (lf 140204310388959) (lf 139648178307096))) (node (node (lf 1695903) (lf 103916265447573) (lf 121510733455565) (lf 3359031)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 6778806307) (lf 3473779)) (node (lf 123705863938201) (lf 6644342851) (lf 2023651) (lf 12080701492)) (node (lf 7315267629) (lf 14027448523) (lf 17249050849) (lf 123157382692916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611234469) (lf 16040714439) (lf 3162371)) (node (lf 270353) (lf 846776247694688404) (lf 123709890928845) (lf 3359035)) (node (lf 50031738724379) (lf 139101174472861) (lf 811043) (lf 3408249)) (node (lf 8265006124671624773776) (lf 14161584323) (lf 2056371) (lf 14228185172))) (node (node (node (lf 1122437) (lf 138551351017536) (lf 1122437) (lf 1122437)) (lf 4228243495) (lf 22817710100) (lf 3227913)) (node (lf 10403111059) (lf 33539064487963) (lf 8523620447) (lf 3211601)) (node (lf 4093911069) (lf 4228341791) (lf 7449976875) (lf 3383707)) (node (lf 55528088969251) (lf 954875284410613892) (lf 16846119099) (lf 1187880))) (node (node (node (lf 237585) (lf 15033221216) (lf 237585) (lf 237585)) (lf 12953460911) (lf 22951804950) (lf 3277077)) (node (lf 99516071190675) (lf 9224218816401005428890) (lf 140202699612319) (lf 3440987)) (node (lf 6375612447) (lf 1144019871287591070) (lf 16980484269) (lf 12080685108)) (node (lf 6912532515) (lf 120410416455883) (lf 69826438225983) (lf 16912449553))) (node (node (lf 385041) (lf 12550824099) (lf 122610245066907) (lf 3457321)) (node (lf 253975) (lf 95507501207548606221221916) (lf 123709890896033) (lf 3457383)) (node (lf 14966841503) (lf 106115557171361) (lf 2105581) (lf 1089656)) (node (lf 102816082665643) (lf 15906611405) (lf 9445881521099734106302) (lf 14630469672)))) (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 15101206735) (lf 3227907)) (node (lf 1319057) (lf 4228177943) (lf 139103322218653) (lf 3178813)) (node (lf 10404368998033204142098) (lf 9298023808193998979228) (lf 59930162274341) (lf 3506553)) (node (lf 3422855203) (lf 14161633475) (lf 1126035161941164210) (lf 819207))) (node (node (node (lf 1105927) (lf 14227898452) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 121510599237829) (lf 3260685)) (node (lf 7748434236364146507923) (lf 11584834534455804051498) (lf 6376087631) (lf 3391829)) (node (lf 10537361557) (lf 8523341871) (lf 1630363545496207402) (lf 3506559)) (node (lf 55528894308389) (lf 12027736546106338197510) (lf 25502392380) (lf 12885426193))) (node (node (node (lf 9887797121271134814212) (lf 835684) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 434227) (lf 15101272217) (lf 3162395)) (node (lf 117110136316053) (lf 35738222026797) (lf 1843297) (lf 3440993)) (node (lf 4228112407) (lf 35738356260897) (lf 7449927727) (lf 12885991488)) (node (lf 22542605918217) (lf 1679437) (lf 1720444884026638398) (lf 98966247473176))) (node (node (lf 1302673) (lf 33538661834789) (lf 9224371956933029609626) (lf 3178801)) (node (lf 1261025489527685140) (lf 106115557187757) (lf 9445746397716005126304) (lf 3441003)) (node (lf 53330676293663) (lf 9445602264933595545760) (lf 2105553) (lf 17046741118)) (node (lf 102266259734699) (lf 6376005711) (lf 9408965512754617893054) (lf 983080)))) (node (node (node (node (lf 1597587) (lf 138550948364346) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 14698586323) (lf 3350935)) (node (lf 1812111379) (lf 170428463366166) (lf 9298167940976811278492) (lf 3522881)) (node (lf 120409073868947) (lf 35738356244511) (lf 1603340847750348836) (lf 3375485)) (node (lf 87650737709102135901454371) (lf 46734412128323) (lf 3080313) (lf 983047))) (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (lf 16040452263) (lf 8117540287063797563540) (lf 3244303)) (node (lf 46731190509587) (lf 105016045559963) (lf 8523604047) (lf 3359063)) (node (lf 12684894365) (lf 140200686117051) (lf 8389501029) (lf 1106053)) (node (lf 98967120789636) (lf 1777861) (lf 141304224653501) (lf 15033171985))) (node (node (node (lf 1286277) (lf 983142) (lf 1286277) (lf 1286277)) (lf 483379) (lf 190221820583962) (lf 3490077)) (node (lf 7822230220957683957892) (lf 33539064504349) (lf 1585320401457250336) (lf 3391845)) (node (lf 10805829783) (lf 1441187618913386528) (lf 69826438291503) (lf 14630821978)) (node (lf 1333091880732508168) (lf 7315529805) (lf 141304358953151) (lf 10201366552))) (node (node (lf 1433735) (lf 1387137825643986964) (lf 123709890977997) (lf 3473717)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 6913040483) (lf 3359091)) (node (lf 106113677910169) (lf 1597507) (lf 811059) (lf 10201653272)) (node (lf 3020251173) (lf 6375989319) (lf 17249067233) (lf 105565196386356)))) (node (node (node (node (lf 73733) (lf 123158187999296) (lf 73733) (lf 73733)) (lf 4228259887) (lf 14698569875) (lf 3514795)) (node (lf 10109040946669330530323) (lf 12886417560) (lf 6510338139) (lf 3162439)) (node (lf 1286173) (lf 8523358271) (lf 1612349146651181094) (lf 3473789)) (node (lf 15235113123) (lf 13758931139) (lf 16980599003) (lf 17046683655))) (node (node (node (lf 1630343) (lf 14630715482) (lf 1630343) (lf 1630343)) (lf 35737416622121) (lf 990910679573102740) (lf 3522835)) (node (lf 46732801155093) (lf 7010609527555859234970) (lf 123710025195679) (lf 3490135)) (node (lf 14832607389) (lf 140200551866527) (lf 8389500973) (lf 10201636888)) (node (lf 56627600613411) (lf 6107537483) (lf 1153060609606779068) (lf 835601))) (node (node (node (lf 1679517) (lf 17046683768) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 122610379350227) (lf 3457315)) (node (lf 2080579607) (lf 68723839311925) (lf 123710025179297) (lf 3539301)) (node (lf 12819095707) (lf 106115691389089) (lf 1958125) (lf 1089636)) (node (lf 3959791659) (lf 15906480331) (lf 140204310388927) (lf 12080021544))) (node (node (lf 1695919) (lf 101716973625493) (lf 139103053766869) (lf 3408183)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 843875) (lf 3506547)) (node (lf 123708011454621) (lf 5033746499) (lf 2023635) (lf 12482723847)) (node (lf 4094009381) (lf 14966989007) (lf 17249050817) (lf 12080414772))))) (node (node (node (node (node (lf 1204357) (lf 105565599039546) (lf 1204357) (lf 1204357)) (lf 12684992683) (lf 16040845519) (lf 3187075)) (node (lf 401425) (lf 846777897163456660) (lf 139103322218709) (lf 3391803)) (node (lf 50031738740763) (lf 139100905971885) (lf 15235301538) (lf 3424633)) (node (lf 8265006124671490523280) (lf 15235326147) (lf 1859795) (lf 14630838362))) (node (node (node (lf 1220741) (lf 139650862661696) (lf 1220741) (lf 1220741)) (lf 7449468967) (lf 186922681532436) (lf 3178765)) (node (lf 14161207443) (lf 34638576115755) (lf 6510338079) (lf 3244369)) (node (lf 4093878293) (lf 8523341883) (lf 7315677259) (lf 3408255)) (node (lf 55528894275619) (lf 1630279) (lf 2072701) (lf 12080021521))) (node (node (node (lf 368657) (lf 15033368672) (lf 368657) (lf 368657)) (lf 12953460909) (lf 15101272277) (lf 3408153)) (node (lf 117108257235091) (lf 9224227823600260169882) (lf 1008928926708908190) (lf 3490139)) (node (lf 2080595991) (lf 1144019321196232862) (lf 1957999) (lf 12482723845)) (node (lf 6912598055) (lf 120410416439491) (lf 210015244632158) (lf 16912621692))) (node (node (lf 647185) (lf 12550824083) (lf 9224371956933029675210) (lf 3522857)) (node (lf 83573018345606) (lf 95509714830349899919622172) (lf 9445746397716005191888) (lf 3539303)) (node (lf 8191210140627843104918) (lf 141300197728441) (lf 1941713) (lf 16912449541)) (node (lf 102815948431523) (lf 8707854109071898132676) (lf 9445881521099733975230) (lf 15033172008)))) (node (node (node (node (lf 1335431) (lf 12483067962) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 15101206733) (lf 3252619)) (node (lf 1450129) (lf 170428463464486) (lf 139103053717709) (lf 3277117)) (node (lf 10404369013426501156891) (lf 1564735) (lf 1603340847750594628) (lf 3539321)) (node (lf 6644080675) (lf 15235375299) (lf 2081015) (lf 1106020))) (node (node (node (lf 73735) (lf 14227914836) (lf 73735) (lf 73735)) (lf 12819226795) (lf 121510599237781) (lf 3326221)) (node (lf 1220629) (lf 11584834534455804051482) (lf 8523604059) (lf 3424597)) (node (lf 12684861595) (lf 8523341855) (lf 1630362445313294378) (lf 3539327)) (node (lf 55528894341157) (lf 13893165251) (lf 208915598770236) (lf 12886089792))) (node (node (node (lf 1286289) (lf 983140) (lf 1286289) (lf 1286289)) (lf 3959857203) (lf 123159866671256) (lf 3195163)) (node (lf 117110136348821) (lf 35738222026781) (lf 193520556818512) (lf 3490145)) (node (lf 6375596055) (lf 1441187619047702576) (lf 8523735119) (lf 14227767301)) (node (lf 10920688686960707141640) (lf 5167996997) (lf 1720444884026638398) (lf 102264782405656))) (node (node (lf 1433745) (lf 33538661834773) (lf 9224362949183415074970) (lf 3375413)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 9445746397715736690848) (lf 3457387)) (node (lf 53330676293661) (lf 9445602264933595480224) (lf 2105521) (lf 1187847)) (node (lf 102266259726498) (lf 7449747535) (lf 17249067261) (lf 16912449576)))) (node (node (node (node (lf 1597603) (lf 139650460008506) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 14295916739) (lf 3416479)) (node (lf 3422724115) (lf 106115288703129) (lf 9298154428528259072156) (lf 3547567)) (node (lf 837756402579759250) (lf 69823350956091) (lf 61029808365639) (lf 3391869)) (node (lf 11476967587) (lf 55531042021443) (lf 3080313) (lf 1106040))) (node (node (node (lf 1122439) (lf 123159932829786) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 990910679573217428) (lf 3260687)) (node (lf 46732801122323) (lf 103916399648923) (lf 8523603999) (lf 3408215)) (node (lf 14832378013) (lf 140200686117039) (lf 7315693645) (lf 1187845)) (node (lf 98967590576260) (lf 1613961) (lf 141304224522429) (lf 15033573472))) (node (node (node (lf 1417349) (lf 16912449638) (lf 1417349) (lf 1417349)) (lf 417827) (lf 1558297154224209946) (lf 3178785)) (node (lf 1237015) (lf 68723570860085) (lf 193520556703776) (lf 3424613)) (node (lf 12819112095) (lf 106115691421881) (lf 17114718415) (lf 15033171973)) (node (lf 1333091880732491784) (lf 7315497029) (lf 141304358756543) (lf 10201530392))) (node (node (lf 1695879) (lf 1387141674136010772) (lf 139103322218715) (lf 3506485)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 827491) (lf 3391859)) (node (lf 123705863954585) (lf 4765294659) (lf 24831082546) (lf 1105960)) (node (lf 3288703013) (lf 7449731143) (lf 17249067201) (lf 116560312827956)))) (node (node (node (node (lf 172037) (lf 12885721152) (lf 172037) (lf 172037)) (lf 7449485359) (lf 981901281160872082) (lf 3547567)) (node (lf 10134659219) (lf 1531963) (lf 69825498701915) (lf 3227975)) (node (lf 1946378261) (lf 69823350956079) (lf 1612345298024710182) (lf 3506557)) (node (lf 8338730055520019054755) (lf 14295802051) (lf 16980598971) (lf 17046757502))) (node (node (node (lf 9739988966106397196292) (lf 138553095848026) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416605737) (lf 6375923735) (lf 3178773)) (node (lf 46732801187861) (lf 9224227824150620029098) (lf 140202833862863) (lf 3539287)) (node (lf 1302559) (lf 864796144299262110) (lf 68726792429645) (lf 327685)) (node (lf 3154452519) (lf 6107553867) (lf 1139548160517701820) (lf 1187942))) (node (node (node (lf 1679533) (lf 139654889193596) (lf 1679533) (lf 1679533)) (lf 12550840499) (lf 122610379350219) (lf 3522851)) (node (lf 204823) (lf 68723839311901) (lf 123710025113761) (lf 3359079)) (node (lf 14966579355) (lf 141300197744825) (lf 16040960177) (lf 835589)) (node (lf 3959808043) (lf 14027432133) (lf 140204310257855) (lf 12482723880))) (node (node (lf 927837191354318982) (lf 846777897163571364) (lf 121510733455517) (lf 3424567)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 6913024067) (lf 3539315)) (node (lf 123708011454617) (lf 6644359235) (lf 2023603) (lf 12483354682)) (node (lf 7315234853) (lf 16040730831) (lf 141304224555201) (lf 12080431156))))))
set_option maxRecDepth 524288 in
private def p2449441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c3d787b70b2a1c0c3108723137216fc217844e9373167c2ce87ab0f6626de18b88e6936b26b429985350f8e26bc048808f00e201bc2ad8572935f166c2f785ba935b02bc16487c3135e14cc29a87c7135a0bdc18087ab0f5e165c38187050e0e188430b86190e461ab434989b50f9626cc21784250f6126d6048808f062e17241a8854702e215cc2fd87b69367166c2f785b8935b1f0c16480af134226b24d8c59b0b7126be3e189a1134d26b63d488e104ed269e27b86959192144230fc61f0d29268e2a4851a934307343e1499d862225fe12a888e8c97192c4d248df849a2652460c4a50b8d219e12a82908c97219c36b41cd91be07322d7c30f064e0dbc17887aa84f3152428e41cd8e2e1e940d687a9039a0b2413c87af0602269a13cc6f70e2e1e944ce81cd04f20d2414e4279859206b43d484f7134e09e40d080f2839b16bc0e6844b0f4107363d281ad0f521bdc0d084f7039a230414241cd8f861e942cb870d0c3a192c38186210d6a19ec2d780af01be03bc07681cd088e1edc0b887af052a0c3c22184a512fe1f2a4cec5af0f861e940d687a9034226843d085970e061c34310861d0cf6192c4ce827f050e092c05780df05260734077499d8b5e1f0c3d287170592269c0d081ad0f5226843d085970e0e1864349899d05ee1eac18087af059205c4188835093430234045806d0ee6033414180f504c603a24cec4470f6d16be3d281ad0f521bdc35681a109ee1ec446085af112e0a0a2d7c6ad0dee1c5c3d281ab034a06b43d486d50f6216bc27b88c1034226743e380f30f4226a44d18422933b1edc3d889a909ee14d42878397089a26843d045af89ee1ec446081a1099a113c21184250a1a02bc141828501e60b242d787c681e703cc4ce8284935714cc2df49a989ee14dc1cc850e934f1f1c4d2c5350b55268e1cb89a1884a267e3b78737010202cc05d8880933b0bdc3d5899b84aa15da4ccc59f057d265e3898608910f221c035435583fa07dc1aa499581be0a4a4c9c31b01ca0934148499185960d424c7c573131b151c4c5c1c30a39262612782cb04e125262a48948930f070c3d249858c4e01324c1c2dd11e52606478859492ff023c04685f706dd21a6434870692fb02f421248838c0e220a4bdc44d0f4125e638b89778a6a16a24bac591017a25ce38686d9084925c616e85ac92df1ac4211496d83ba078422a8453020a04241e083bd110125ae1c183d9074925a620a846a91eb17f44b388db0a8623d24b3c5bd0b76124449649658c421c8c43748db860a236a4b1c3e10749257e4af85450a86222c0308961860a16f24afc5b90b760c0c445495d8b36167442e849f1079222e241888a92b71c544acc6210dea15da4abc44d09dd25561808280923304dc1f2891892a70c7446a4951921e164239fc49d09a118e63b1873f0c721d7a4a7c327124d253629a875a9297235c3824949863a17224a3c6210d6a11024a2c5a91287233438a49418c421c8c493493f894a24f618e85ca8d731c2435c493b8e4a1ad249cc8a70da524de010801f049a238a1f7c3ed07dd22ee12f82eb04fd18e60e188ba8c2b01ac30a8638926b127422a4933860216f2333c61f0ccd235646a85929263154c2e346638e12198a497c8cd0da524b62a18918925713d428d492989fa1472493c4a50b9524962e388cd0d91248e119807e92431864366488d911a1c8a1f7c3ef0b8d247e34682e6923b1c64338491b8e321b5248cc54500c1245e368864a922b22cc2e44913890a24461d18432921f1864383464d8e221932486c7070e121a4a485c5a3058124262a785c8920f01ac08686330c9f1c4c32748fd91fa19ba482c4a51201240e2a485c69203165446785ca91ff11041fb85c691fb188439185ca91f70bdc16048f9881a15ca47bc4330b0616e2332c2d10b59186e30d866487430e8421948f5891e16e2479c5990b5a23c638288ef8e321c5a476c023003e109a475c87b0cdd21c62d1833510e123a630b86e091cf127c2e548bb8042007445d81d291cb21dc33d46798c3e19e2471c27511c319c446fc61711bb1c142ca48db8606018236cc61d0d651ac636c86f30d612366368867691af1c643564675912219d246ac70311a7188439188b091a316642e488cf8e06233639287229197144c464c8a10b2d231e27a8512918b21dc39148c38c421a12460c24b0aed22fe12788bd8042007c13a48bb8cca186c45cc70b0b2d22de1d5844107f2146a45ac6b911671c24394469f8e021a7a458c5490b9122be25683ab0881227e44f8670915b166c2f988ab860216ea454c3ab09fa152c28d48a78e4a1b7a452c3e100c10f7627a851087b70f6c1ee46e98e4a1ba2451c1e9058d0f761ee85b88723108c1d383930721228636a889f8e321c1244ec0e501c6226244dc6f30dc922660e281c710db21b40024897815e109244ac31900d5224e08a846a9123186c36c488f81be0a42446c6210d55222e2408060911309941338018910f18cc442c04d0c1618a2441c60500092206002804d0c0a1c44313487f851e21f6381887b8e4a19ea439c8730c6121e635a88778c4221d6381859090e71c44351487184be0bac160486f864e1722436c06b0c121c4c319486b8c6601aa434c5a910cf186438d48658dea1c943814863819a10e2430c027014204b408b806d00c1) (ReplayFast.packedGroup 6 0x1f0c2cb87050e321b5433889a10a2214cc4d782c906020bc43d487ab11ab093c13846b188461ac4289489d8f761ec427a876f01021cdc2c888950e161c0c1c983970de61c9436b86b58dca1ad445b851f113a111237ac24d111d1b5e048808b13811abe38486ae8d671c2436b46498e12192230bc24d0c2e25c2303c4f50c0d1a0e27e85491315185e38d80f3052116be3e585fd0b5e1efc46a87ca89c31a5c341404f81460244046804f00a6138430b84930d66125a35dc89b0d75185e3e187bf0f7613d430b84870f6e13843d9808d011612744e987cb0dea165c3d787050e06117438c87250f421bdc35a85770886093406b87a9019a03da4e9c49d13a121de2c888cf0b8d09a6134858c8deb127443b86f493a3164c38387090e52240a2d7c08f011a16ba459c5770b8e22cc37c49cf81aa171a4e5c7c31393164c4bdc70512f31c644bc48d98b36178a44ac5911296108a359c5fb09dd19ee35988d904e517ae1c9842289c31f0c4e484e10146272c2f587b10f6612bc3e584b1095a1654382870b0e061c6437987250d5a1b9433d86b5084a1efc4bd830f0bd2151c44a843f051a148244ac76f01021cdc22283a9089a1e840598899112925ee3b780810e6e25ec222829505220ea412c889892f7037c4bd49cd8522227414746358c6a01aa2f5c447139117a62f485790bd5272e4e48595089a1c0c39286b5137a1e824e4c7b3009e014c249844b0f861e843db85950e061c9435a89c7893a26f2367c6d10d9d250e2ca87c291e30e7c21c48e991e216ca38bc0df01d91b7e16b85ac8147028c30bc7c30f8e164c38286170e2e23a42d446218dbe14d431087150b5123a629a87ba8deb1b0437a84550aee040412682550f5221c43d540a3814601c4036847d090e131a44ac2930aea1472444c25f05811b264a185c68d0b0934138467f81920a12319c29d0505186638186210dbe262a1a6c34d09a1183e14c80cd0539182e313858c8c1306b41ee4607835a144a2c4c5330a1d1366126845f838615dc28e88e90ded0e4639480f38e1219fa06ac729015b1c2437140a380e201b405184d90991028e029804f0146126425d849681471b2405187b1093601c403687730e7613643db84c701aa114422f846301e615ec2bf85df0f86113c3df85890b2a1c0c38283910c42185c35a86ad0886109406b80af0c0e02b40c480188c0f09ac075876f0e6e1c0c38287070c42185c30c86b50d5a1b342218441084610940498377000a1814303863f0182048c268458981d61f0c24d876f0e6e02043b9873b0f5209342ca87030e0a0e4431086170cf61ad435684430882108c21280d7012603941bb83ab015e2264056828f0032062430780050f561824160860b05e218cc44a87ae81e701b403884d9098e117c22887b10f6e0354051849b0ee61cec07985890f86113c342888904c600641c88594911303ac3e185890496126c3b9873b0b2a0e4444489c687231c0c38286210c2e1ad435683910881271e3e1849b0f561654381860f0c421bd4282899a8d0b136406a844f01d61ec43e1824b00da01c426384510f6e126c0c4826504c21eac2ca860f8f521dbc39b80810e061c1438386210c2e186434286b50d5a1b3422184410846109404980e506ee02fc00286050c1a181c30786570ca204344e3834902e613424e3c7a90f5e0c44217c2cb055d03ce05186c90b1a136406a849b085e03ca4dfc99b051e1bdc38c867c885f1f0c26c80d5089e1eec279808d011610bc31389bf01ea0a5c2ca87a913871c0c1268958937f01b43b980e88c4f004c00a8506839b1adc38c86f681e716343e187b10f6e113c2ca87af09e6023404580510e761c0c38287070c42185c30c86b50dea1ab436a86cd088611042128423099e134406b8093015e0ddc1e9816f01ea1efc0e681b301e60a620e6c76f0e6e02040c480050f7618140e6860707ba189c29c804c89b3136406a46c980e201b4029804f08c2125c2cd84ca81ab1ec43e180d509361b24490c7a10b2a270c38146c9811a022c07b80af12e511760b8859509a224843834389859216b21c2c0df02e2110c35a86210d92134213dc17109a1035606b849b0f86029e43c844281470244045807100da1dcc029804f0e76117424b84cb092626fc2f884d904f603540538091011a022c3b9873b070a1e8407b80a307110e162c585830936023c046838506de0b043d7861d0f5527061d383ba8c3b26f435e80df0622095430e868105210e162c1858b093601bc028830f070a1af430e868101be0a4412a81eb058a1eaa1c2c0910116014c39d8441074e0eec1c283a481ab1174029804f092613644df849b01aa1e844de88790f8509ee036804f0156046206ac7b10122023404587730e7609ec06a80f7014f029c1c4c01907120e141dd427b811a022c0368773138e023404580af084a09ec35580fd0c42035c4e049c781ee029c07440d5809e1cec05180d4938b02f421286ab1387037c31089c18d6a110a4dfc0170026117420f4199833216324dec0df088510be3e1842f0f42112c05787b112e725cc2c8486990d216524ddc6170e2e16a24dcc25510cb15dc4328596936b188437a899a9193167423b85bc8e47165438186210e4624f2217c7c3119210bc4d089ad89ee1442217c9ad01d614cc29a87c7135e1f2c4da85fd0bf6)) (q (ReplayFast.packedGroup 6 0x1e5a294c8b50ee50aa627e854911650a8e3cf82a90ffa214c41c884f049e1ee43c687e90eb616543828703123a1a2c34b893b119a110422185cb0b8e0fdc1bf814d065218d415181a30c1a14a450747798a2221ac29b888485531e7c4fc88050ff61d0c3bc87a710021fe427b859113821c14381868b0d2e24ec466825b04ba110422185cb07ee053419482a90c6a116c1be860c93f31e7c27b824f12b21c0c4fc8a138b2a21724fcc24f13f10b365098772840706ac166823f03ba080a509c72904aa18ea508c10911010a8e22a82a311a9283e04c845a941b022404284d49417093434b47b38f660044006800f0d852826367844113f6133a503c59513e327c43824a0589fa21324fdc37f07d6109421180b707a627ea501c2550d2d28062ca884e93ff165441e42038a72080a4fec5390e4927ee01f86990d3a220c280839a93f31dcc4fbc6970e4d27d606189f38c2619624f8c4f70d2d27be12788d7123a1a5c13a88d509f213ec05f80b705a6220c4c289ed8732108a4f5c2550e75279e27e869692c712743fc495d9056127441448fd862e23f439848fb918a1dca398c2cb0e611e7e3cf84a5095e20da3cfc84b093a21023cdc95d108d1e5e12a828e8f2705640c1478f846208d40cf449580b2015424a85ae8f1705c4269427989fa09e23bdc7730ef51e0e3c187878a6a214a3c2c15f022d1e0e3ba88528eff13dc29a850e8ef724f440347778daa1dd627b850e8ee70c9c2e5477180ee01cc264476982c603a2143c281050e09840d9475580ba045a39dc4f50d2d1cd61418281042206ca398c24f035a09c2392c1ab07b91c662fe89e68e27167447d40198ea20062384c74d0e111c063b487008dff1d6437f46fd8eca1bf237dc76d0df51be63a286f88de71cf437946f18ec21bc236ac75d0da91b463a086d08d8f1d2436346c38eaa1b0a120c59f048101fe39d807e8d831cec36046bd8e721af201bc025006d00b6399802c8d23006c3484043804a010a00ec083003901060418040803b00bc00e4041805e010203fc73500fd0046008807e801f003c03f400d801a01fa00cc78500311c263c180188e031e6c00c46ff8f16006237ec79700311bee3cf80188df31dec00c46f38eea0062378c79300311b563c780188da31ddc00c46c78efe0062361c78700311b063b980188d7b1dc400c407580ea0062039c073003100f601e8018807700ec00c4037806e0062016c02d00311a46398801880ef01dc00c403980720062026c69100990016348800480d71bc403546138de2184a308c6f10c211836380860c8c871c0432146258e021892334c7130cd118ee384863a8d2f1c6436a468b8e321b0a343c7190d0d19ae39286c08c5f1a5c317409d8d2e027232fc6970d1504a636881288c5b1b44316465d8da21b1a32ac6d10d79080e3798202832b1bcc0ca45778dfe15da31ec6fd0aed18ee37c85768c6f1bec2bb42038cd6080a0cac65d032918be32f819482531954094409d8c7a0272316c63b013901ae31b806a809b18bc026462b8c560132309c62d0099001630980048c231844002460d8c1a001244cc0331131257e2ca88469233023448c40ab815202aa47dc5fd12bd0eb62cf85bc8483097c47d4173810e0902061c08502e5007e00f80c2873700d41d6403f80460e6a00ec01d007d102e044840a8083007402040c1803e0302124c02b12c5034601380d081a7009c069408f811e09220c0c08d0301010e01b8042830f02340c34183811a060a073c03901cd072601d81c881d300e407441b7805206da0c2c08d03090e9601583a4836700a40d941b5805206d24cdc08d133519061ec864092d700ac4b549e982e20d424f3c59f05e224641b946ef8de61bba339c7090ce51bae38c86ea93cb04ac1b648e991d216524f1c15f058124662dd89190b7918c6318806a85c70b8c2d649e18452089c14749df865e277625585ca817302e4171827293b712bc22049d982fa0dba4cbc9970009086e10e821b051d275e17885ba83d708140f548b5916a26f24eac205057d274e0e285010a39272e20784e890e7102c439806a9383127c43b499b82a604ac0c147118a8e24a2305c7290b8d02ae055860a8d3b1c4434e43db882a11f42de89690687119c10a812f07b601821a0c34300f20d024c7c71b0d9a16b4491c12509a1245619784b70b951b8e48a86e2913b124424780608f57122c24680608e0f128c26a83eb08811bde2d085a5102d1b9612a8311051d1b5637b85768d6b00ec49146ad8ab20cec2f24675804e00ac21c465b841a0c2a304c1ad0cb61822338c79700fd0e36235846d071a0f220e6c99b039a26f2318c7110c61196e33a82708c830e0c1e44629804e04e449646058aee073422045af804e00ac21d444f93961f1a0edc7bf009e11f43d887c30f761dbc040873709ea076c2c888950e161c0c1cb86f30e4a1ad20edc7c310f2013c23e84770f861edc44e844f0f7613d43d88091011e16bc3d78591112a1c1438583990e321bcc36a86ad0dca10940ed87cb0bde26843d285110a66263a0edc7c30f76164438387090d9a1c1438c865b07520eac07584a50886133c268809302da05bc27a876f01021cdc20587a50d461a9438887130c0a18c43148641000a01ac02680c1037a069c12881db032916be027847d0f8622742d787bb09ea) (q (ReplayFast.packedGroup 6 0x28d6013802b087928ce1c98432946310442784a2f848e15ca516c583145717ec2de43298d121ca41944a298db218f20c5c86b03162562512c8910c6d028e0518a24944f009c0158751090e10f2051c08d0122028c2784a25811a02442774031806a00c422241cf8c460072017c02f039d23f612e82ae837b14040de851c872b15243ff421f862e27a2017c21f072a087c3f8885d10be00bc2fe8827059623f2511c16f09a126ae071860c843b08740ea495f882a11f421b494f882a1e7a1bfc37f0735196618b85ca85ab1e1423742d38cb2119a10fc2d5043e0b4c423421f85aa145410f895e920f15243f54515918a253a16ac2d50e52243c4af84a50a2a0e461c887ec8f1313dc42743918722215228ac8c505ab0b544a788490fce1e2428a879f0fa60a7c24d89071091145624d879f01d6211c20a859d08fa11ac4bf843b07261654382891b1086238428a82c913551e263c4802e943f041422a49f38a92215a32cc15f08dd01ae061806b0cb127be320846e92ff04b405080d0920f112c48349418386215243ec1c30b2621f43cb4907882a167423e8433086e25a4233812d0142045c44fc38307b201ec1e442d5805e253c424884705aa1e262e58317120d0b56017879f10561ed43c4845105aa1654382891d0d0e0c9c2e48909113e0b2c483c5fd1039227e1278273055e0ab405b814b143d0b562ca889f05a923fe193897e9187134426780c307aa27ca43fc5410e4900be0178801118a00bc43f8804917b0f54443487f929e1fea3d4c1c310fe164a36fc7a9001a004400786f88cdb14d43fe402f805e0e54336802f064e1b7c38a88cd0f3e172a336c66d072a00ba35cc151094621aa336c451005e19b419387b50f12093c16b86df0e361c5433988c3119a09cc15785c90b96242408f80950aa2052c483467b93021b7a336c02f05a70c9c1694651801e1b42298c00f0df9140e34382ae89ab102c26a44a98b2a1e521f7c09308850f6e2a7863087a3050c26843958dbe1c6c4878a1286530ab429285c885a71b7c4a08714854702dc21242a1913618da113c4b511fd088e1fb8440843f1c1447786de83af12a41f7402f805e073e4028801064e073a05ac63110d625cc2118399072e261405a8996839f24143fd418b89f613e44cb402f854600bc42487e70316207442382cb11c2210a0c5c7b70eb21c4a017c3db005e062c42f41a98c6218d430683951309062e3f787670f8a1e6412784a5064e172c39389ef0d7100be1ed82a3005e1fc40c5885c834719ec212419192b21b4c288418b8f921e743b585950e0a27bc42941738a922152017c24f08a2062c1a48531034606a42ca87050e161c0c386891d0dd6186c46686cf117a0b5416988d504ea02dc05e802f0f721e340b9832b06520a840c884a90b8a18c41e889848323140c06184d082e7093c2ca8705123a09d405e80b705a60b5445e8703119a1c2c30d86870b92172c25584a903ae1ebc318886b0c4619b4327810d0562064400e8173039d075e10f8223044e073c158810d0ca2189400e402f849e247445e81d713de00bc01981d283af020c04381d683530c9c0d489268ca7087c11381d08353213c3e087950ec627bc39341a388a200840d681a30352213c2ca8705123a0b543dc878d1446194c19583290a9e1ebe2ca870511ae1eba329c5950e0623342e584a909561724382891d05aa1a1c46b81a30042093c33b865308460dec34b46538c2218343298635021a088c1584a238b2a1c1448e82d50e06233446b85c70b9212ac25483290f5f18c431a8985072a19dc306418b894a062a33bc0b712e50e561ca8422831711440c5859d049e172c1958329062e208c3d787ad0f021654382870d123a1b3c16a84d10a06030c05e867704e6289416485bc8a07195c31883ef87de133a0c5c729121e062c2ca882283171ca433982d5049e22f4397861f0e4e1a1c48783170596288c15782ad11aa09cc0c580b70b2204343ca85030ca119de2dd82c9017a09cc33b86d912f9140e281860c944b120c3a6892c8a07140c31d4a23859628860b6835085ab093c16a8a1d817e09ca298c7410f4a1c4a1edc2a307b614c442f4a1982b20dba01dc011001a00ea298c4a514390f461e8850314310f4629683d10a61287647d885a87b716741ed87f1106a217423e85bd059223f6470885287b70f6c47e477989ee15443bc43db9442167423e85bd0b72085420a85af053e288c50e849b07b625a4233805300e22184320843a943b28842ce847d0b7a0b2414f85cb062e287451288e1082a11f42d787bb0e2523860d688e111a9289620a847d0b5e1f0c3894a1d8b3a11f42de85b9042a10542d787af061628741a14515835a1452511c59d08fa16f416487290ce6254446a81ad109d28863f688c508fa10542d787a50686126c2e583170e261f8247ec7e3094a23f250fc223120d0d0e2ce85bd0b720d0c23548fd905a1d443d888fd0e26206250ec12f027211bc21d8a1b8802190250cc505132e286443549ef835a27ba169c24f05a5286619485510b9123ae4758730942f0c5c4804a158f7a1e4444349658a92164c4b28702941f140c34b4a09838206f443649f98b262152169c2d3116b06a413846b98e521cb435786b9141218ea459c6890d8a25b415647a7924e27a430f872e87231dcc19381c30722) (ReplayFast.packedGroup 6 0x10602c80410eda002c00480070da21d7414f800b0012001c4e487010b3e0bc4058868d035a09341a485930e0a246c48e827504e2049c173820114a102c6003800900161c040d6824d0e721ccc00d85930e0a1c0c48e868b119a21ec13a84dd01621cf406c815509f613e44418095016e024c00c8365044a0f443ac86310d86127c2e383f308b50366003800900161c0429985fd0b7502c612681ad0b261c1448e827504e2049c38188cd10f61374387864d0162042c06c44dd865e0a440a785ca899b025408540d9849a1ccc00d8697147213e444180d90162027224ac40b09ad0f46015802708fa0f2620a843a87870b9c1abc6130d1d0166020874900b20d5c39e876d0016002400386fd0a2a1d64472832704aa0a4406b8a7486cb001c00580090032112451343578016002400386fd0e021db4193825506ca00641ab8759090e16bc20a80df0d860a4425784dc86cb001c004800b0e021bf453c86f904aa02f43ae88e3035a1d021abc76d099a00ac013800b0012001c2ca8703119a1dcc24f894f07a10ca627a860485af1a5c33e888e80b31d243b2804106ca1d143b685950e0a243c4778255064e29740138029050a0b2419485aa80832974013800b0012001c01480590ba21c04020830f066a0cdc19c807f05ae1d14141835705090b5e003800b0012130c361874909360b5c12a87390e66006c459863b09fa1d8209fc379078501062fb80070012002c2e8804100b21bf424d862d0bca15f43b485970e0a1c0c386893b0d9e176c3ac813f099e1be41268495098a130c03f82190012001c00586f10b2e1c0c09f86f90e0a126c1e44495800e0024005870111ae1ccc00d84950ea21a5c53189fb0881176e24d89bd0bb518b60058009000e174437e85a30e92001c004800b14d61c022edca750e791746003800b00121bf40048007001629e437c824d0de2165c20fc9e70e090f4653386c2879324ec12687390e66006c221844101ca038c52585010d2d0166020800b0012001c02c86f9049a17dc2f4830f0dfa1bc42cb870310f60a3c0e1874086cf15f42c185e286cb19ec3b242e5894e0f420b3c0e50885016652e802700520a0c142805906ae17a2020c0410e8a002c00480070dfa04fe52e802700160024003802905060a14378829705d61b4437987490b2a070c06f82550e0621ec14940e78c261a3c172405994ba009c014828306ce0a12020ca5906ca039c004800b000e1bf41268339027e151c39c873300aa006c02c85970e0a1c2c38188d7113621ec49d80410ea2107c2fb83c9092625d415184c50e7a05d437889d30ba2230c0b345d193a604fc39c87330016002400d800702261d2436881c30a421e5c1918a4a8793002400580070b2e1c0c49d8705123a1d6419c807b0692297402a85d10e0216f416482f104e602f439e81750792188c361811b093a110c4ac80d709e6059c2ed858c8c47131423343c9801601641e445d1827e002c00480070cf625d436385d1098a044c23545d18012002c00387590d8612742e8441f8672002c003857d083e131453d40418016002400386fd0b2e1c0c49d8759027e009c0128041082a1b0c24e89bd08861cf406b817501df112c07b40418a8e19d43b0800b0012001c37e85970e16226c4e98a710e1a245c381893b10f61d6412687390e66006c06f89bd044a0a4c22284a30386292c31880b10c46010407740e794b20d940058009000e1bf419c85470bf213042f3857d0de2039c00c84470ce9039e2cb870b1136274c381893b10f61c340bc824d027e1ce4399800b0012006c0038a7d089a1bcc07380df017a059c1128445020218b45254a7d8b2e1c0c49d887b0e0a235c12687390e66009c012801b12ea0a8c39e80f71187035c1128a4b0889176626085e68ba31d6439c801b0b2a1c14386890f11de1b3c4c785ad0b520804461436594b20ce402a800b0012001c2c1859b0b4616842ec811b0d86174424a836494d7297401380290b2a19ec382874511de27161c4828486cb001c004800b0ea21d6424e836502ce035c22186550e1a297a1b2ca5d004e002c0048007005205d437989c50e8a0a0c1b282848ba3168402a80070b46046c2ec85d10b36160c52c833900b205e40b380e714d6125c224867494f717dc2f34a7994ba009c0148301050929de17582be94eb009c012817f089a03da539c0df0de529c6225873c87a70f4c211412394de0d44091842494df049c2124a6d893a133a535c44d09d529a624e844293c30cb44f085c894cf11f421d4a65863a0a3a531c8ef0b52142646b86970a12108a52eca6114ba1d72530c00b0012001c52fc5950df9297627b869584961a5c3824155835a1a5207dc007004e009407f80fb02aa03a207ac0d702d203d252dc8f30e0129662ac855700fd295e1cc8397110129560b484d094a71004237468181be0a4426ec6810caa26f20c3c187030213740ab85e694a306bc4d649ab838613fc4d58292949f03341404a4d888a1aec28f4a4b87520eac4364a49860e0c2403048a58b7616e418383091149291e1888291148b1a5c33e4a4382620b12520c8270622205a51fc2c1040e0b1a51ec291044a0c6c3184a3b8aea09c20acc1590301275e2c289d6944b289428742e185c215042d54a3989f6094434b48bb852e22ea51bc15110d5089614882250525)))) (q (q (ReplayFast.packedGroup 6 0x1eac37f8145893e23ea0a1c0010d8217f4180807300ea050c12381450b7616140d9827e828b000449681b3050e09fc09d85850b79050e00085fd06021c641b5837302862464496858502660a020a1c9af068d043e1f68a3681671294267403d8be226c201bc001007a00dc1c9841307761b4437e84470032165c38288d70166108a076c4f501ea03b407d810e8167111c00c86d5072e0e6437e844d0de6165c381893b10f61c2c44d861b0e0a235c48d802d0d7a1a4421280b3017603d437884f501f602ec0598397073200b435e869109ea22dc0768143131503b61ee872501d9050e05d80b3072e0e6401686bd0d22143408780dd088a110c28c81510529043e504886b03a207ec44240fb8382194c28e40f5835603b60d2888080ab252c2134041893a1102015c0dd0962110a014c23f03560742013c24f0c11009625a8930803b12bc221401b895e172a005c59b0bde179a004c143028a172a003c5ed0ac2179a000c75d00821d3402a800b0012001c37e80250b2a1c3c30f802b06a21c0c43d80f5069e00a40fd870d0d9e24ec38288d70e721ccc00d86d1004e08f43a880ed01f61cf4226875902da000431a862b09460f5426740018016002400386fd0b2a1c1446b870310f624ec020874d00aa1c3c30f802b06a200a41a781fb01ea1b4411e80270ea203b407d870b0c360004399801b0c4a190c00e80c1084e14341cb81d30376183207dc05500821d3439c87330036037c0b589bd052a11141fa81bb035103d602a825901c60a42076c00b0012001c37e85950e1e187c38288d700aa0104091874c8173096434b40298016001c00480410e9a015437e85950e1e187c015834f0e0a246c05c86d1039626b2013c02500021d140208a5d004e00a422586328173002c00480070dfa1654381887b00aa00043a287970d8e23a405c8700805700043a28a5d004e00a401540d989ae0fb4205405580021d1452e8027005200ac0058009000e1bf4020874d00021d1418886c70172296a012c0070012002c0008745004a095436380b900aa1c0205cca5d004e00a404ec2f7050901fe06f829480ab0154000874514ba009c01489c480af0e5c211402580021d14020874d14ba009c0058009000e00a401283110d8e0a1416482f70e0216b402ac71b121e2982012c02509c21c3c53040258016002400380250d26243c52f40258522035c000874500821d3452e8027004a002c004800700520a14164835102d203dc539402b85920a12000c0ed0eb200043b680410e9a002c00480070dfa165438188cd127d0006003800b00120d5436385a301da1d64015873d008209ac52e805700aa009c01286fd0b2a1c0c386870f10f61b3c30f800101b20c3c04e801900fe03dc0b4818502a6134405c82c080ff0004003800b0012027400c8a3506aa1b1c2d180410dfa1654381887b0e1e187c06c830f04d6015c02a876900fe0c342db85e70afa19d204ec007001600241aa86c70b461bf42ca870310f61c3c30f800101b203d404e8007001600241aa86c70b4603b43ac86fd0b2a1c0c43d870f0c3e000406c80f50e1a1b3c015873d004e009406b80e3051a03dc0878a5481b303b4015873d049a010402a8027004a0a4406b80d901ed03d6015873d049a01043a68027004a0c6410d822506a6035c07d400181da1d640058009000e1bf4020874d0b2a1c343678703127621ec015873d049a09ac0ab87510e820a6407a8001063206fc147400180821d3412680ed0eb21654382891d07a20b9c381887b13261c3436788d70e721ccc00d886b0f5e221400081bb07a60a3c149810f099d03d6013802509461c1c07a844287a30b6445a41f783ee0d3a087c5950e16226c38288d70e721ccc21f86b908461d84399801b0a3e14041bd8996813b01043a6824d01da1d642ca8705123a0b9c381887b13261c3c49d88d70e721ccc00d82930886111424e86b90946193c31a810f0d3e0274211837711320e6a04ec0b70139055e0158a70817302e418640d982d206140ab815301b10d5653080410e9a0b2c382891d11aa0c44381887b0f2e1c3c30f834f03961d0206cc0410e9a29740058009000e0d4406c82c906a90d961fa851a86ab0b0436340ed80561cf422680ec85cf0b6c50e42dd8b2a24341a841618b3e16fa07dc16901ed03b6135804100561cf414c80fa81b30c444c840bd8bf6232203fc24d00821d3452e800b0012001c06b80e902b60a440b08311063a1b1c485876c80b3270c2ca402b800e002400586fd005625d43a8402b80b21d640058009000e00ac013807f0d8610542398447086901fe02c87590016002400386fd01d609ac020874d017a0c743b680d9093601fc4c1870081b3002c0048007049a26f432a86f109fa18f205ec24d0d02126c05e84af0ed902f602c87590016002400380eb04d601043a6807f0e0202c606f861680ff108402b8055090e289c2f8859b0b5e16f42be83670616061c2f384ed06760cf41ff807e80b3001c004800b01621c0437e80410e9a117402c801901730f4424e86c28163002c00480070dfa01043a685950e1e187c38686cf0e0a24744778171049a0b7405c827113d20d5418c831b02e21ce4399801b08ba16cc26b83ed1179016606f80410e9a05c405e80ed0c8e235c4be40418eca016452e8027005201043a282eb0509) (ReplayFast.packedGroup 6 0x13ee08c806102ba0be40f382be809f013c27d4569809e15a22d9c04f0b651236027848c896b013c25a4001809e00021e8c04f07a10d0e0278342801f013c007400d809e0032008c04f00210d4e027835285cf013c1734629809e18a216ec04f05b90a36027828c8483013c120423f809e08fa11ec04f0479089602782248087013c0214061809e0182073c20101cd1c1e41f801b10bd11ee027847f08f6018237fc59b0b3a210207ec4f701f91bce10982848a63013c00885308ce3013c26184c50ce11b760e188448ccf231400d42f5809e0bd2143c0cb052e0a1a328c5910e1a1b3c38188cd0e0a23bc25288c105c613444ba81d70b960024114806a87ef013c0088650869705944f141f9838613d40d685130da61b74453887b0cce19e4215851f051e0a4c07d81d104e209d41fb814d03f20d2c0938631123d1b360278485091201822aac4350c55009639486cd094a23044ef80250aaa133c4c785ad0b5221ac1e98201110913360bf84ee82971164229814b09991b8e2ab85e28daf090c2b946c9848e0dca361c3270d831a5c39385ce8d731b244bb46b584220afa1eac54907a91ac612a87f28d5b256c2d44695901e06b43ef449992d611c4233813107c21262349c39713991a3e302857707560ea427089cc846b013c0078011001a1c0201dc235009e00ea346c53914a110d62ba843481eb008407a4681806a292a035c08500d519d63af8a148ca713f44d1410f8112043a319c5a30d5917462cf85d08c5b013c007800d00221bc2312c04f001e003400887088c2f013c35a403b801e00ea027c04f0f75182617883ac8bd70954149444f8a9217321d3c1fd03f207421abc1970365022e17b85be809f013c3e5808b0bde113a174c35705d1022e3e1808b13921f1a0edc0cd0509022e04587c281230c44433408b8f7e013c3e584f70b36076c048808b0b221c14385891b113616e4299850f0a220e4c4d083bb074e261c28f45db849a0a4a0b0c2f102c1013e4a187031276233402787b7094a110c493828913e2250a26ac0d50b9910ae27a851c87f314d427b89a50a220b240d0827e87ab0c7427a81c30dc6147216fc72b0b9101b624f893c809f1f0c02787b1088e01b2051c24d04e501462e5814d0885013e027844d00a1020616f85ac80a302043e580510f8502062fa804f089a028a027c943009e1f1c38288ef11ae1e8421187031276037c2228377084a02ec04087370b5a16a41eb8201009a267c34d825705cb298c01f422387f2088a113c93b119a089a168c2d10b5507fe0698284809f17ec027408d863a223a027c04f0122023427680a3089a1f0c24d8920809f11dc02741fb83f60d3a0c6c89b117103f629a851081bb1a9420540db859209da06bc387074901c608a846e80df27dc00d406d80a21f2c2fa80a280a301443df405381fa03fc04f80e880a31eec028805303b61edc17287c680a31eec02987b7094a1eec02987b70b221c0c49d870511ae246c038806d09ea01bc02887a10bd6035c21b80cd0dbe251c36b83930a2606b43d240d7811a022c1ea84430dae035c21580ee80a7176c05140518f761644381893b0e0a235c2e1806d00e21edc26485eb0c12185c51980eb0b221c343678703119a1c1448d890f09ea1dbc040806f00da1cdc038850f0a2614cc0ff80db0f6601443e388c1131e14fc0128555009a2214354886b00121352028c59d00a2014c2df896910c20bdc4bf40db8b221c0c49d88cd0e0a13d43b780810e6e006c00e89c10d2e110411480dd01b6063452545eb8f6211042f586d68c2f10dc304c5910e0624ec466876f010201bc036873700e2106420a841707aa110c36087b301ba036c0c4801b138208a452542e5894a1dbc04087370b221c14381870d121e23bc46686cf131e16a44608025124e150429f855505ca221a2f8c0cd086d176e2c885fb12f61f1a2e8c2f704be0afa2dbc683102d16ce12f827f05eb0bcc17a80608b5f12942e3844107ee0e6a2b4c5790afe0b04163813d040e018228cc4550a2b197439644fb87ca04f403044f988ce11a42d281530256045a246c4b50b3e1234173828d05f216ea25ac59f0b7a16e417d828c89471acc3398a3b0a251176209844709cd10fe209860109e110d605c82570c19109e06480cf02310ffe20a8a5312d10ca6126832887db0ddc22043d580de01b40388415088212743d94001800222921e8c00114910d0e00083428077000401d4075800201d21aac0010ee101ce00080728073000401c4077800201da1a9c00111390b9e00087aa85bb00044b3428d800224b2120c00111e908fe00088da847b000438942258002222a030c00100c1086e0b880af0e2d06a625785c681a3112c068418382e20b720b5c12f022d055e24381438bf616e201bc001060201cc03a86c10bfa1c4c0a18157052e05ac02d8545023217040d4824106de07bc0c18217090e068400c86d5006e13dc358416b8002055c2fe830100e601d4360816b0b8216f449685850b36167c0d98347050a074e099836e82d700040a186fd052e1b040ab85fd060201cc03a87ab02d60dbc0d4892d02761b540d984f7050a1a542cb41a9935e16ec2cf834682d704dc0c141578002050c37e86c10e2617f4180807306b6091c0ab859f048224cc098811882af1b0c363856900021b044d785c10df6)) (q (ReplayFast.packedGroup 6 0x119c20d87018e021bf447ac6d50b221dde450877e8eab16944b5846d072624bc008800d046a1b5429a877711221c2c2c885308b3308cc2d2896b00a60c3c19d822f045a23d42378467022a0ad4088807507260e74030821703422482119c96b08da014c11989190b320d1c4b5846d125e1d5448584688b3325ac236834712d624bc1c987550b3124be26184670836107403b45998b320044006823500321b544b7877e923308cc48c85a102ba0d1a3aac011001a1d541d249198b4208cc4b5846902ca0d1a486c5fd0ae5242e2eb85b8846725ac119805311ea242c23346f786be1bda469c0a111a5242e03c822d046e01f41d985730bae242c49684c89217175c1a048f58836107403a46f786ba13c2119c237045a0ecc187823311ea24b42d086f691eb0e4c2d0859d11e91e0e3c1885e91eb249445c88c90b261c14381891b123a23342e482b30efe205440188250e621fba119c5a1068216742c28393061e249411988b9046e0ecc46a85b304fe03541efc1a1119508ce11682370ec20d641ef8572836f1acc3bf4053846616940db87b7056a16fc20a80530c82119c24d82d5001e0cec30bc30f07f70e4c16fc3fb124908ce02982d50466003a16ac16502ba0b52119c1b700f208cc11783b511ea004c0298641121a185c1c981a1093622e418782df061e246442948f5882a004c47a85818b02242a486c41508d2234c21b48f5886e234c3db46178b4201e40db8415002623d43db42d58c8211a215dc1e9033d06de16a8053002e0e4c1d2896b00be0aec0b2800f067607a430b82650b4a2434045892f036e067a497c5a50b0e16fc15a846e921b0c3c1ffc92509360fee48083fa857709942d2830f10ce11a423381130576161c0078617067624cc0cf40d58fd2213445880d50d050b5600b801307fe16042c383a512d6017416a846687ff014c1d9801707260e944b5846d00ba0ffc009811708d2243449f84c902860684187892e927f0c3c2ce8933834224be45c8925123f232c48f492d8c0215ca492c60f10b9248645c849b123e246648c8512923f0b7c42949198da62244466870b0b96284a486c013022e11a4007822d046e175c2b943ff87fe11b60b2815d08d311a42c1846c87ff003c30b83ff045e242e2c2819e87ff004c0078617022e08bc237858b033d014e02983ff11b701ec03e834691a704b408b46f78dee00bc40946f78b221bdc017870311a620421ffc8db082a014c03d80130b420ffc47ac117025a23961da843680ab01542c848e389fa20ba36ec6dd0fcd1bde01786f691b7014c03e807b002e004c1d2896b00ba045c1a385998b42130c236408f8b422392029c5a5011e0ffc15a80530b4a0e4c2cc48d586be0d6c2b948c3852e293a430c07d00f60d122ccc5bf061e16cc30785990e0a1c0c48d88cd10c222c442b48618b921dfc159460f909e215442d88b1125e1dfa2d9c85d07f7217c2c888a10f050d3615985c885bf22e41a682b3119605ca159c5491099014e2d283ff0222105403d8017098623941e283fb076a0edc02981998bea139a029c061066a061421b860f00a625fc0d885b2811f09942d2807d002e0e4c1d2896b00ba017c1ef81990b0e239416f84b9080e119415981b7032e022c16282eb011d0ace24d8265053e01f4009830f056616fc46188d48567099415988b48e7b236c40242df802e16944b588e507260e9402e83df0332161c45c83b5061e1cf4236886105760ad42a3856109ce0b7c0d088e3069b172439486b3121e144c50042df91720994009830f1186067c0dc88c905be226c28e834d10ad2326464885e91cb130c2ab8860833316942378467056a126c261819891c72174465885291b721743f88853035a232a0ccc265053e004c18785bf11aa163c0cc88c291ab22e446088c90b961ca4328c6b3121e16443bf884e811f023c3018572869b1e444228855105e1ffc1a68650919321743f888530f0e055440248c380fa01ec14280d311760d12460c8510f321f1442b87ef100607e612681f8917b129442248b989ee281245ac1c9033d22962d2888e913b129442348998b9624bc2874893894a210a447c58f0b19222e27b88ca8e7b169443383c50e79219e2d2846d056a16fa3d4c24d0f5121862338415074a0f7c1d884088f97070c4ca415b8402221a052c15b014a03a2266c601099910ae0c6842a8f8f107444947c38382153428e476f801e1dba3dfc60114611eee18385450b75027612f809c8f6f10541ff89ee819701843b080ca8f67104c4ab47b1820a28423d7c71b12ed1eae2cd85ef0eb91e96326810a8f4308b42b947718b721d34515476f801a004437d476d88921b3421b4769924a134a1edc55107b5032e0658280869b12944c085ad0b2a1c0c38688cd0d9e0d3449347658ade159410b476185fe0bf4030415989e20564273475d85ba1d342dd85b9091e0f423acc549139e09e23a8c5bd0b721d362a183d08a4f149c22945d98bee160c2be874d0ab2155c00783390bb11d362c1857d06ce17940b284bf066e003a3a4c58b03620c1c14247458ada13aa3a0c2c502ba0462177c2ef05da018239ec5bf0e730bec17c80608e6f0ef444347338bde1c4c16e871985f20d4a389c5ef0969123613f860f0509109e213828483fb17ec24641fb840207ea0fbc1fd03ed1c2612b81bb14c9) (q (ReplayFast.packedGroup 6 0x161e382870311ae23342e38549084620ba24cc89d10b911a6252880c883b1684235846f09861902201c4230fed0e06262807b0b42014c003857d0c82188a198c12f13c9074e298800f0bc104e609c81d2813f28343da4039813e00e215cc29d0e6907b62f68467080619020e4c31d100d067645088c681df093435840a9872603bc05485870b06162c20a841d04920e944b5805d00be0e0411e85b90b7e17ec16481c908d2126c0f6819d0ef61ca448789f90b2209e60e187ec83db13cc42e41c98202045c03c807303da0cc40e4819d033e068413c89410fd909e645c82b9119611b20cec19d108e21542528758833b1644385889b04f2204445e8a17104102a624c81b5033a0ed42db83a50b3a25ac237805d0f0a189c05480ef111d16de2ce87b712be057e0af88d28663205c42e88270b2209541888330833b16740ce40258b6e009442787ed10b621542c7877e804b00942dbc8b910a6205c42f878704aa28922ccc17f087d15be325877e804b164438282df123600942b1c327102900961938024893303bc1c98381917216cc1c085910e0a1c2c44d8a030b6d00963bf880e804316cc1c085910e0a1c2c487891b11ae23bc44d8867004a0084445875a804b1dfc3dc878d109a20b40128842833b119c0ce896a88db203c18b881e8703204c193892481df014c1c985a101de15f420a8007049226cc14d85590bca17dc06bc0d705310d060d6880281df03bc4d981b588fa0922077c3b507660d040298393036a17dc077829b0ab20d3612285728537130c262834c81df17dc1db85a10932001c2f483a30afe15642ab8563033a190423f843108e202941c0846d02a60dc4077829a88db003408b43818ec2230c4cd836e868312ec2fa84e708e609220dac299072606d214cc815104a0c441a041b58162194438d419d88ce227c23640ff8a0e0674007819b0ab217942b7823881af24fc29a877f11221c2c2cc8591102502c64bb80d68157097c07f4053853202ac0298225076602c41c08383083616941c981b5047a0be41348345061e08bc116821703420ae430bc84f10ba1fb442a860387aa208a15cc8b9123d0a6605580b107060e041d98269070e106c2d28299057211c22c7c9390d0513ce44a88348813102400842b98572229214cc0ab01620e0c1c083b30c2e09a619d833d0022130c2ab84088163014c34a847d016211ec2188415015616941f0830f072609a4176829904be1e840d082050362163c162858d022a13cc36a88cb0df90a6614f88c11172249446485930eee0352134c053076602c434a847d08e6105405585a50c060d1c1a281b582ca09a207fc265036902c6029869508e602ac19a847f067a061423d847d08620ed41f0830f07260edc07f8211040a1694058825f05020b1414e80a501dd03fe3d08335061e02c614f88c1053203fc3d48823100202c43eb47a98b221c1448d877f109a1fa43d487fc8f43097c45f46958492014a2f0c8950031175e017881688f311e403043df9062204c42a8801084613f41278a28827b04ec09e828486bf00bc1aec89510110d661ae835f09dd0d0640a885710b621f43f740d7901e199440f40ab80a6035c23980ab0682059448c4347846e1e821a0c0d7076602ac02983e1082a11f4239835908620d041ef8761068e01ec134855b0b0a235414043df805e203c40a88130d2a14d44d3435980a6035c1d980ab08f611f41c9822f046e0d0445c85b3061e28bc49280d506b20f7c3b240ab80a6035c23e839301560ecc26185e10bae05943d0834d846a19c419fc011001e003447a40ab81ae10542d0826900a611ec1d980ab069a0cfc264c5f70aae28ba1a6c2690c820034490847084d301ec0ae864108e102ae02980d70766168423f841500fa01e411b822d0c8211c408b80ab0baa15ca06bc05307c225ac12480d7002a106c490834d0b3a11c4134816509920d1a2efc2471219132623b8165099109a62ce841b002e00542eb85df0b760f44134493f905a225442749338db6224436c870b0b22108c418434d8726014c4b583b3049224cc3c1830f069a1e1c29a80d4869b22e41a647839066225442d434d8b521c6c38a86b3119a1e0c287834c92670054490841b0b4211c40b285d70bc2130c3d08010924304c40ae8116917f0bd4142446d882a11b423548998b4a1f1c1ff846680e3169420e80708cff1d84131867e90cf215c34187ee8b6f20442db87de8eab1d8414245039452108a217c41b083a0fee00c88950df90cc6281870485ab093c2174233917e1d1a029c053061e08cc20a82d507f616943db8115056a16fc1ff846710ce0cc419a849b072622643aa486784660fec2d280530f6e04541ff82b905aa24844338344924310542d28467067624bc2ef80110a0e163244cc4b90ede004444c4755873e0d521ffc641070601da1fdc23305aa0fec2ce87b711a60ed44af43fb85aa0c3c1ff83470eaa126c1fd4919868e132603e84c88d2b1a543f94899846a1b5427b85351131185e24d861690cf0e7c03a42d580f60b523aac233082a01f403c864108da11a22ccc70b0e3a1644168882288db234c47243ff846616843db815d11a610544724233846625ac1ff88670eaa175c2cc846d0bfa0d12485c85309ee1cf23aac5a50b710ffe02982330b321d54187839307fe16944b583930f8e) (ReplayFast.packedGroup 6 0x6e43f587ff109a07060d680fc8373164c385889b0e0a22e42a48979033506d6225841510c503de20a80cf01ed067e0e0821c833b1a0c3ee418585da082415f416b85662172010c021125d045e26186e28227155c2b940ff928a172207bc47b0875034620a847b0876034421940cb89da0ee427540ab852e032a038c00d0a61015623a847880a728fc23d4021878e01da000c05501ee167401083930bde000407f402180aa25ac01083e1074a106c03880f70b3a11c400a848300a6045c03c8477044a0e9400b8393117207bc49980ab00020f443b281a10a2624fa055c35f07bd014e02a896b00420f841d2841b00e203dc2ce84710226089417c83b30762014c05585ba81ff22e449980ff127e2254121851281ff21543f6884f0c0e2002055c56102d602aa07bc0550339035e4b887fc81530c9c52040a589ca0dba03ec7a104be081415d4055873e035c02985a100e2001c2bf857b004210b41f0847d08e611ec218847f072602a402a829f0ad20edc1d988c1022a044c05281b5030a03dc03e81e7057e0b2410880ff033e06e415b41b583da132419f853082d7079420440d781ae16941cf80a881af0e7c010847d08e611ec20a807100a60e4c0548055117216cc06b811500fa09940f382bf059203fc11c859311261c1448d81e881af11c406b8a3f04ce0ffa06ac855109e180c3f6407180e200840da822502d6118c230805301a901c601081b5044a01c426184c50bde0ecc00885590dad035624d839301aa074c0fcc2a110b9074e2c88703047a23343bd84f281ab22e42d3829f05f2222439e823d03a603543ca87c110aa1fb40fc8800836b05ac0cec3930f0624fc499877e82d70e7c038c02100a602a40da83e1074a118c230839308f611cc06b8a3f04ce01c206bc26503ce0b1a038c07505360d52012c24506dd0086038838308360094233859d0b42005c44c839301ae0e7c01040d780e200541c1841b004a13e41da874509d100960388383083600540ce80250b3a11bc169816b0b7d00960ce80d70b42009206bc2df09860ecc038841b07060b4c008819d072607b41cf80d685bf0674012c393093600920cec071073a0672121c7f7035a1f8a0cec0710b4a0e0c20d846f02220f54038841b0b4a0e0c2378111033a0b4c26180110766090a15bc5910e0a1c0c48d887b06821f5446f87fc815702ac3b24243870e0e4c45c839f0c9606841ce855900c207941218573042e174c15b858c85770bd415f40ab81560afa0cec19d00e10ace18e882284db24f440f419d84da0e4c164819d073a0bba0cec49b033909b6029839304da16cc2d2825f057e076445c83930566216c42a884f0efe14d42a486d30dd214b2159c49b07260e7c2c3859084db22e41c9839f04d909261fe84070ae5067612480ff05be21dc2a4808e8337262c3f4407d8dfa1be436a86f10da2164c0d6819c80e301c405485a5033601f402a85bf09360e4c164890b03a620043f6884f057621520e9c5930e0a246c45c887703a60e5428981ad120d0926429856f10bd01c603e805501521694159819b143611bc088807104ca22e4029839304920afc0f38061074609b2124c8b91192126c1c982c903a608e42b7885a833701f4054807104ca22e415985a5053e0154029839307b2079c15f82c905f20bb40cd88c88473164c382891b1172074c0f4c77f0492144a0cdc0d50ade230203ec0a9056601c402a8053076601f44d9841d022209942d28393053615640f482bf03da0c3412182390ae6066c23241ed8ab217dc1a6407d8152099415985a500a607b41ec857b03ce1ad403e40ff90b615bc4274071856602a444c849b143601c437e86f101fe274437d40ff81520acc44c8a1b00e201d41c989b3053501f605485a5056609942c6838100fa130c2e983b301fd01f613285a508ce0f6432081e700fa22d21ecc5a508ce11ac1ec811100c10f5603082f90b7d0d0644587750a6a0922159c4150152169402a8393056616fc16482f1136607f445c873d0682035444a83d4868322e439e87ed109e200442a8499057706b42a484a30c150ace20a8055072622e4136c93f0c9609243bf86d30db6256436c840304da15ba124c3410fdd023e18e882080ab02a42d2805304be015404783e1086211ec17a89d50f41035640f831d01a9023e1da808e8457097c17588c283ff14d440f408f80aa105421b80c9019e02a42d2808b00a60e4c1d1825f05ea018415f81e70e01015612480a900a625ac047805483a7213c159887680ab1694045839300e20e9402f805d00aa07fc2d2808b072610bc49f40ff801e0aec3c7822b0ae5023e02980a912d60e4c2d2807107f622e41d9825f011e0e040e984670c960684307857b01fd192e49f89330a25183e007855904be0aec115857308cb174c2c6405580e2097c2d281b3032e0afc1758055085f16cc21785910e0a1c2c48d889b0efe219a1eac82f0fc60f5440c442f90460c74307405591721d6c3dc884f109a1fa442986d500aa0acc0c485910e1621dc432889b096e025c3e186810ca50156427805510590aee15d800e83ff097c17588bb03fd074e2d2857d085e001c26184651146074a0ccc4bb0331189e03d88d28c4721343f588210e621ffa2f6c67f0eaa098437e45e183861b92150c8130fda215412a868309fa0a822dbc4490be1))))) (q (q (q (ReplayFast.packedGroup 6 0x99c0da829d05060fe4057815281af04ac06b808f030f1c4c112854505f226ba029c46300a500a604785ef0bea04ac45c8239030e164c382870b0e061c34477861b113624ec36780290eb61ee43c6884d0fd2214440f884303361f0c0e185ad0b52088c1d38081051714ec1c14029811e17d438686cf0e16226c30d87050bde25e43b387990f8a215c412884905661fbc3e181c30a3e00a41d488650172095c21a86810c56129c511418784be159400085f50bde164c0da87050e1a0a7448d88ef122e0a0c057815307f2061a141c3c90e6a0a0c0d8847a8473023c2f780d78b261c14477823910a2035c40f423991de25dc42b8803049a1cea0ccc51f051625620c3c81f10860bb43ea4153904a212417687d88257023c1698299025612ec23b80ca8257023c169829902a6126c2c8870310f61c1448e85a1025e22e40c3812b0332164438686cf013e1c0c49d870b11361c1448d88b9101e1d1c3be8811100e203440482390fbe288c4d488b70a721f0c1c141878b221c0c43d8705123a168409788b9044a07c43dd81870333188c0cc87dd0bc21fd20ccc24f10c9061e2c8870d0d9e027c381893b0e16226c30d870511ae246c45c880f0e8e1df44088807101a0d7440487df0fe6288c1cc8397054622dc3e1815082a7023c2d082d3053222e406582250f7603bc432412b93661d341af40cb819615f41a140cb91b215744d9405d882612ec2d080cb0332113402e857d08d604ac0a9405d8b42045c0c3805d02560e32176c1710e2d0b4e04785ef0533164c38288ef01620a6213bc17d09d904e620a813911ca0f2211cc80f102213d4169412983da0ee421940f780b603da05ec44b0865023e1a6823d011e217405e834d0472212c24d885310b213d441385930e0a1c3448d86cf04ce04a420a847d0866112c13d87da8253023c429885910ba209c1a682390b261c1448d88350252205c4d482ec8253023c413885d069a08e4425883510b209dc1a6859d05ee04a416f4239847220142cb885310b213d44e140bd869a08f405e40d1889617c205ec08f10a602f406888170592217417d880511c21fc217dc0bd069a0f44047885901a20f3411c8817104e2174176c84b0b221c2c42984f50fe2080c17640d1817a0d340478859062a0d3405e82fb0b3a0be411287c70e72150c00082f701a10c5617b882706aa07f442540bd869a167405e8381062a0d7e1af85bc862b023c40b884b104e214c42c84f510ba11f4112883503e21644382891b13520bb62c8870f0c3e1c34367870b11361e743b587c90fe21f0c176838302de0b3c26b831506a10e0e4c288850c621a940b68494862b0c544394381869a02f4047884b0b3a209c42c812905be0d5416e835f8aca16fa1aac83504ef21742c987051236214c4d488050d1a1c34367870b1136186c48e88d709ea1e743b587c9054609da16fc08b0aca12d2094c08f104e214c42c84f510ba1e743b587c908fa12041128477106a07c442585910e0a1c2c386891b123a186c44d86cf135204a4402867704ef1fc448581ad0f860e5c176827702a3221407686a5094e0b7a094c08f106a21742c8870511ae16742d3825f02520b1410288970f4104a6047885910a60a7c41a81f110ba164438288d7123626a4135835509ea040413585910e1e187c38686cf0e16226c0f8829f0f3a1dac3e487f10f860bb40a8816f02520d44057830f00f905464c2888503de18c4352815105bd0bb62a5851b07ea0bb21abc1e703621d921aac76b0f9229bc174434d811e217c42e878710d10bbe2b382ef05190d060b28a18845f08bc160433f849e25620f2c1e5057d04be23e82dd0b720a34314812f0f6e0f2216ac545060617020a9c4130196139c0a9844d0301022608082d4810b022404284d6861b1fcc32c87f485df04d427642ed9446133c44283eb01ab1a9416f408f85da08f404780d485db023c427885b0fda2154310868285bf21ac205816d09a50b4e3f981550fbd0b1e00683f685770f442df42b78d46102a159c83307321e0a150c70511de0202019c0350066147a14dc3d70b51099e1c98589000107be44282e9144221aa0f4c20506ad047653785ac81b70e6429f850e811f036c0f487eb109a047446e897910ae023c480411d909a164c382897910ae07bc08e42398b3a11dc2fd8770823b22e442685930e0a1c0c466887b0e1e187c11e8821011e20bc384811c83df16743ae85fb117904762e485511212235c48d89a90172047429985390472048c33a411d935224243af87910f7a1dd4288839701ea183408e8635051a08e2047c23d011d04fe1f8813e83d307bc0f48267047a254c3f0426793921fba0f4c54903d107be2a488b90b261c2c44d819a837318040c6c17f0f65036e0dc88b9031a1fac3ff884d02aa06b429985390b260004382891d01b620bc11e87ff0fd6164c382891d109a06b431181ef1021036e2ce847d079216fc05780da83df20842c98703119a1c1448e891b0ebe1e443de81ef0a9e099c2e583210ef209de05f82db04ed099e2a785930e1e187c38188cd0e0a235c48d875f0f221ef42e2823902461de211cc00909560d4442282c908ee08762fd85c083df21dc0fe88bc833b054c0958180831b22e402c818d033906e60dc885710a21fbc4f981e9838610aa0e9c47308b906e62c987051236) (ReplayFast.packedGroup 6 0xa760ec821485331134273428b83860752143c5470c310a0e27b805884f313f402c426984aa281a133c4a702cd08be02786f2817b105405e822e83cb0cec0f2423989ee2142117c41508d625fc1e4413f89fe04fa112c84f0a6a216a10dc25f0f420bcc10282c483cf079c162421589fa14b2106c31d03fd082e3ad878d0f72221a0f7c22f0589074e25285cb111a10920dbc2590c1906d641381710fb5066e2528384830f0cf42f3415382e205bc06041518e52093431d413f8752181209cc5011355046e009811a825b1594096412b85fe04aa097c5fb0f760b9c3a84035806a27ea08dc4fb023504b602782ee8257016c143407d80be01f2094c4fd0f85045e2a285de81530a7c054410d8bfa0b52003c5f7000d03de1e7813e8117167c045404f842a013a078c0bf0849035e0b684d081a715340e3892881971ca4357808e816b193408640a184aa29142f0408d84aa1a5c33e808c813f028409680d2811f092c44b8280807300e439a408184160834142405d864e2022029c7fd09ea1ffa014c0ef13cd00862f08854800f156419b85e88003023c02981870052023c0008671043212ec24d885b10aa213c4bc86cb0d6e14d442384f50f821d8c4bb844308821344356871b01360504359868101fa06943f640018052216c029884f10aa023c00085f7066a0172000c029011e168442d8855109e13d43e087950ec6208c01080070afe01742b285f5000214d44bc86470d6e1b84040883112ee22dc356871b04ae09640db80d7072e0c6418d886c810300a4423882310b6014c4278081049a200406581b50792086c3eb40818052027a010c0291046023c2d0805310b6215442784f5061e0cec19e80710aae02d408b83670afe0084418808104b2035e42a84f50f821e544bb871b0e421acc357861f01b603f43bf87ed072e048c07a4021811e0cec19e80711046216c42785a1013e093440080cb0f8e25a4233802102220ad41e2806103621232065c47308f625dc42382f30e361acc32480fd03420a1405780cd05da1f5a04fc85b109e027c42a40b5811e00a4029833b067a01c41f4830f1046216c42a884f09ea1f043ca87630bea211c05a883112ee1c6c38f87210d661abc33180f3015a1b3c30f80db01fa1dfc3f681ab072e070c3e18295051e026c0918150816b1594000808f0baa15b4014805306760cf403885a110b6213c42a8415013e092c126880101ee163405a8507019611ec03083c508cd032e1798356816b0e3c1c58268813f14d427a86ac80a7027c11e8029011e027c4098855109e13d43e087950ec6208c05a805309360c4412a868e80a717bc0298a030dc102d6014809f1026215442784f50f821e543b1830f04aa02d424d868e816b023c2f7830f0b4204bc06582250f76215427a88311026095434b86e10d6e19f43e087950ec60f7c45b8692813f00a442a884f09ea204c42d8255010318ec3d7405d89ea1884029c5e90a8e09e428e4029811e22e4014805d011e00a445c8053097608f406b83350b221c14385889b0101014e014823d0052023c078833500a6164438686cf0e0624ec385889b0e0a23bc46b891b1172020424d809f12ee1d9c3cc885710661fbc22189fd0f8622dc072873b04ae02d2040c5f712f2215c04087ee81e300a411e80d78b221c0c45c89c9136a2052029c08f005222e4029805d909a1ee43ad85f70b221c143858703113624ec4dc880f066a1fa402e849b047101762f4854703350156501870480a7023c01485f703a62374014808f00ba0cd42d085f7025e105445c891b04ce25e442b87ef0b221c2c44d80810986131411a86330afe014c09480550a660bac0aa8802810326342f4405d91ba023c2d080290bee04bc4bc885713d6205202ac08f0bee0cdc122813906d60dbc3c980f1079100a645c808f0b4204ac01480d7051607bc0a9875b0f721e34426881f10a2164443287050e1623bc44d808100ba1fa402a81c30b5207c428f853b075215520a9c08f0b4204ac0f784bb0052035c14581531172017402a81f10b221c14385870f11ae23bc44d861f12ee1d9c3cc87c510ae209441987ef05661e0c4c583970a8e17a439d830f086a048c31541ef811e1684095802901ae0a2c0a988b90b221c1438587030e1a246c477889b12761b3c0f7849b013e0a0c3ad878d109a1fa40cd893f0f86110c2a583ed13ce039421a86348507126c4bb828285171eec11282de8507027c3b3879910ae209442487ef0566110c51187c313fa22dc072888683df054c04780290b221c34367870b11361c1447780d704d604ac45c828303de1d6c3dc878d109a1fa440f8843033621443e1854b0b5a16a40408201051507be04785910e0a0a7c4bc81ee8507168414141ef8b221c3c30f870312761c2c44d870511ae246c3b387990f8a215c412883310921fbc15987c313fa262c45b85470bd20c3c09181ee85071c4c3dd822482a700a4047815303a712ec0e94153811e1684014812f0256035c12f88b90506126c2c887050e161c0c386889b12761b3c04f81530eb621343f4823983861f0c28f89e70886095c12c82388507023c2d08029025e04ac06b825f117216440a987050e161c0c3ad87b9109a1fa444d887b0f86070c4c5851f0a8e17a44f3830f04ae096414a823981ca1a020a9c5910e0a1c3448d88ef122e)) (q (ReplayFast.packedGroup 6 0x7542c9870511de1a2c0a0802b07c616b4332889512e608044c2804d0c9a1a6c0a583790a6a00fa015c0330b4e001c0ff85930e0624ec385889b0c361c14477839503aa00041a183ed117214ec479897101620b24336825f115e00ac10580fb03421232019c1d5028222e41f685930e16226c0198705129a0f8400180bb07c5050629d806300ca019c10540bb800e07fc2c9870511de0fdc06685a702820d3405d83eb0bea104c00385930e16226c30d870511de0e541f688b90a6623cc05882c904be0a140d0898b0386151c0e8823b0ae5075600382a103fd052619089dc8283165438188cd000e07fc4a483ec81cf001c106801a800f169c112800707d602ee45c894d0a76169c00083430b2a021624e87050e061c34477893b0d9e16b4100868b0886248c26880850d2e11540a0809b130a0a943d240078a66001c20983d50b4e164c3818007093605241a6400786ca0fc41f0860106920fb445c894d0a7614cc1ca85930e0a1c2c477861b000e08ec12383f307c616b405d89750d2e070c12a81d50106039a003c0070c02044c00c838907610d9630083ed117214cc1ca85930e16226c2098365131a28ba1b2c5a70b261c2c44d88b9069a0fb438188cd06ca0e541f883e10c0202ec1fc83fd029305241fd43fd89660fee000834287f30fb429d8129041502ee1f980bb07c50fce366845c87e306e424d85330b4e00041a18413089a0f641a68875029314ec466866b0b8e172c0f5845508a605241f983f10415044e206811287ef25c433643f58bea168c31983670bc50a86150859487e323cc090852308ad044e2fb811287db14d442642fb84ae0bea1f5c5351085082e29e85350415014625b805087c714d441643e18a6a1f521efc3670bd10ec60bc83b087b313341eac1ed06cd0d96498855306c90f3e25983210b950a6e14d881484f3204c2cd812f0fe609e440842cd919a277a14dc5a90a6a203a05dc0bb12e509d62ca870511de0a6c44a400989560024268400391ae000c21240b784a602dc13a403984c200e204bc4fd012d09c620a82708233121c16640c9882e0462039c0c900e5031e0638072818b03140394115822a01ca08cc41900e5005600a81188027004c08c40e9802603a20b3c4b102cd0f3641f849d109100b609d835308fa0324102802c826f167c17886090b760f941b6836b026e083c03040c38882108c26884cf07da030c1f586570d3a0e6a1e4c24d035a06421e3c33506d90f16422854910950f0e3fa831d10090ee61df8736876f138c1c643b5891608fa19dc3110675017602e883487671f7c12787dc87630ce41b743a9864e113a1d3c4af0c390dce0bf860106e50e96122833706e10e762cd812e872b14d43f4418587ca013c0c2438d871a0b9a1c7c44d0b310e3618186c8871705fc2fe829706020dcc0958247051a0b9c1c2438782fe1134278421d890e08721c2c301070717fc2e042df8b7a0b7c2dd43818002258a131c51508a50986130826300e500f6173803c86cf12fc1b342ef880e0bba1b3c4c100310b1612f82c4867709544df415182a224f20aec2c5057e05741a242c1867a0cec00c418585820614098806086af0bc44cc42778c0209da006c339066e0032199c0cf091210da03bc5a910bd01d619982be80e701cc03b807500310c96257852885cb160c21984370746033c03041ef846a23740f788270b46201c12a89e7104107be46e868b0f5a1e043a584af05ca167c41289510e5224540d481eb0a9e18d419281ef0d2d0c9612b82590c1a0c8e1e0845285cb12bc169c8c50ef50b1e22482e484e311ec06842358002206a0f7c8ef0d16149c2d441eb8b8e08a42e541cf852e0c041b6419f86a610a43a4419787c610ca016c25f05ee167c01640db884a20a2038c1ef006f065c0f5402d8e82174200cc00d0c59004613a8271024e08041e1400f89ee282a006c0710b221c2c44d800d0ede1a0c163400d80e2165c3828011001e003436a8037046a246c07e8011001e003436a84f5006e08d434b824d0dbe092c48d82c710fe23bc46b86bd0d2200b40d081a501b600640cf83890919067e008800d001e0954363824d0dbe092c000835705d6109a06dc42501b6108c1cb850d05a616c201bc011001e003436a84f5006e282c36f40378b36246c008800f001a1b5401b853307ba06844f3824b0bde1d4409e828c806f01c42c8870310f6067c03882c7001a004400780370c4a178436382f704be027424680af12e600620cfc00f03660c1c4d74139849a279a02ac70310f6070c3cb8323064a095449d88af00aa04e431a414d8e0621ec0e1870b113614742ba8293051e053427f8521037a186c06f80e30d02220c0e7819e86bb075c03584d086af0044007800d049a095436f88710d8d0d562cd824085ff12741c242e5890e10da161c41307750af6161858505790a8e24289ca84df139c27781370301025e1df854b0a55000e47788d70b5a16a42118201024e0f5c4c28613009a191434d8003018209bc50782a28007000c04b82e48547235c15182ff1105072640e87d3133a2032054ca41015207221a6c78710bd0d0e41c8535107d0c5618e881a83cf09940f342ff84a20bee282869685e71cfc41f42ef8002131a16fc3e509250b5600a80e885a7025c0938880859b17ec22e42b5863a2342159c4f70599) (q (ReplayFast.packedGroup 6 0x18ec32e8137143e0a6c229430d8eba20044118021909e1fb4475802086071c6438942678ea2000402ac2f704be0b7c02a81e90279071e0e38319051d05e645c8864827f104c22381ed06ce0fcc277824702f2044c00c411f877a114a004c70d0d9e1c0c4668008822f045c17340ed8182058c32240b7849a04fc27a8329035a1a5c31b857712b2140c1d586610d6e1b8444886790d560e6413380b701e203b201ac44111da00d4536410b812a047c08542f38e4e0bb6477828a854f0974153815b0b9e12cc07d42e98e4e1a2c39486af084a047c22a42b781ce0ada172c0d302c9079e10283528237123c1a9847d0b3e1ce408d81e685c30c5c037403380661c1216ac31110150b3612f8a76839b07343eb413b82760c241404199914e24ec0cc42a588aa1a2c35b41dd847e0e0a041c0830a8a08720e7c1df03ba073a150c69f01d10a6e18981ce833f067c064429380e610da148c30d1009004629b8010851700ac2d44275889610f2138c04b12b108f6423849d000220f205ac16f02da02d405540478be60cd4023419983321112115c12501d107fe0e180df00fe0a4c197832d0aea095c12c81651499075e08e80aa83a3039c055418b89361172018c0310315021e0188086808b01140e84141806201140a040b18062011405841cf808a00c41dc414d806201140a641c18062011452b4011808a004206ac031008a03520c6c031008a1ec20c3c031008a0f6a0bac04505d103d6018804501e903b6022803101d9043e018810e82d301140188a3c82cb01143404005806200120b1c0310c21056e0188996826f011401888b2824b00c4306411d8062220a07dc031008a21aa074c031008a18d2073c045006218c2061c031008a185205dc0450c5502ce0228884815701144c240a1806201144b6408f81762072035c84f10aa13d4035885481071b3422382e480d7204c41180a10fd9015617b8a4305bd012e12a8812807f21741c88812800f001c434403984c209fa001c039000200fc00183010716166c07d4003807200fc000829701d609ac1a4808f0b2a1c1447780770106000c18783370672006414d8031008a0fa42ca870d0d9e1c0c49d887b04aa1e5c14886dd04ce038c02a86310d4601ac025812501b101ae02280310c6218fc2ca870d0d9e01ac06084d112e6257202ac1bf038e1faa001c04500620d24075800101060b242fb870d0d9e1c14477836d06d605a40ba82450032155c2f4849b05360154268800280ef17dc000829705d6097c438833500ee0cc40ba80150026031414040838e0a23bc04185ad079a015602280310e1a1b3c381893b0e0a1a2c46b883f0fde1d9c41980551091023e14b818c80ef0bac1e3403f819a0a5c225828b12aa07fc16485950e0a23bc01f8255016500fe47786970b5a08e201cc0ab0072112c13882fd03fd00e60558039052e03ac03b80c30b2a1c3436787030e0a23bc487834901ce00fc12a808f01670b241758082811f165438288d7011e00fe01880450b2a1c0c43d88cd0e0a23bc46b84dd13c200fc4248757044e09d42d685a9023a056a01fc0450062165438188cd10f6278426e870d0d9e075c31886990e0a235c43280b311da108c252837b07a6021c01f40e7919a20ac41982cd094a039a061c23d015501de075823d008a20d4425876b0692217c2ca88950e0a1c0c38688d711de24ec36785ad00ee0474133820107ae22144fa86a501b102ae01c80eb0f3e02ac06180e9026e061c46e413781f6167c07cc81704d2214a074c79f01d60d2407485fd01f103ee2fe812b05bd03e614b859511f61c0c38688cd0d9e172c1878137039e295440640e980621e7c2ca87050e061c34487868b119a1b3c2e581eb065e03a441f883310921154113897305e6047c03540e9808a00c4073800390561d5c00140e7806207ac4c7835c81870b2417583010b2a1c1438188ef119a16b407d85630e0d02ae14b844b019a08ac14581ff12aa0b2446280ab11e6217a055c7731016205407388e880b7112c0ff4055943e099c02a80c28073180414b838b00b6103c1c3848502fe1134277849b015602bc07c816305aa03a401c40ab92e620d44e8882e80b711343b081ff038205fc14b8413087e059402d825f015507060dc8297097212f400c844d02fe104c0e0843e83ff0a2c461418d8bf205fc0ff818c841709842c5844b04150596226817f0c0210fc26681c106da0d9c46d816509950a2e130858b0417033447841b7918a239a018c0310caa1c34254418b84ae06da043c0451276110c07188cd044e172c0f582890315020e2d6881480cf0e043fd406580f20572022c0450f45018e0be820a809b12143df40498b4617d41fa86330aae0132023c2f10af215fc30481850b7501163e085930e16186c0318065008e019c02280490cea021c041828a81b30364268423b852e0dca11ac4470afa244a106c0610d9a2442105c447087d07fe1d2836683ab176406441d18f2a1d8c43641c1848a18040bf837306e2013c1a34187906a217c3e4876b0f3a000a02dc05f00b6125a0a0c5950e0a23bc46b867705c216a40a0850882970bb43ed40d78942035a0a0c25114ae108a07dc5ad10bd02ee24e8234816312b42588634809b0d9c0c38018807b0c0c01e403392360702015c5a7044a001e00381ff129a14ec2d380010686) (ReplayFast.packedGroup 6 0x172a06bc847016e217441180d7016e21744118317053e211c24f85390a6e13dc3b1868b020a03b405b885d108e127c3458452820b1a2c24f810481db115407686c0820b153c2a8852308ae041c08281d0826f087c3eb40d78e4e26da05bc2250b3617bc05b883106aa0a6c16e40b7844a035c4008855016e1fb2076c81304b6036a05bc23d108e1d8c05b40d7816a17bc2cd85390a6e13dc11e88470ec614cc45685bb10460b2417b8813010a1b2c06b804b026d021634583230d161a5c22a825b0319014e375868b0aea14bc1558458805320040148007100500a601488010ffe1ff42c9870d0d9e1c0c382891b00a61d0c4f380ed0a96153407d80e701d21a8c04287750a2205343f9811b06061fda042c5370a7203bc3a180b3010a1fd40fe87fb02de0362076c8010ffe1ff42c98705016a279c014870d0d9e1c2c44d86eb123602143fa80530e8610ac49580ed0a6e14e40a687f303fa1fec0338a2314da0eac023414d853e03ba076c1930eea144404b852d06ee08840fa80fb0cd2056c12e81e2805320042c9870d0d9e02d404287f5005207f406b87fa805320042c9870500521ffa042c22d029a1fec05a8703127629a407189c700ce1c1434588d70e86021417d880306aa002c3fb87f301de109450f8a0f01d902163fd874300ce02120a6c5f90e861f7411687050e0624ec11d824b01de168c19a87ff029a151c20983df0bd207b424d8185137a0e3c3e6423b80a61a5a116c5951001021638280850a7626ea10dc1cd025d00d624e8034833315d40cc420d88a2124a009c451002500562288014840311441e5400388de000a0ffc467000507ee2358002822b045400141f38906000a088c111000507be23e800283cb120400141dd88ee000a0ebc4730005073e20a8002839b167400141cb8b4a000a0e0c0e5062501d6223820c80cb01d403241978bfe0e32011c0230381061e02f821a801707f400541758bf20ec20a0c4470545049e2d181e48237168c3994113926e1d8a087c265023503ae0f7882281bb073440940018002000c11e845281b71d8c4098109020a0152060c255148d02d60008002813314b40e7852a81230f940cb405587820ef40eb404781660372019c16504a61a5a001c04700060c5408940039072061c41e8047103600cc3e885950e0621ec0e587f90006097c4ce880a800720f40018837008e206c01987d10b2a1c3c30f817103961fe402a82c905ee0b541a840559082015429989ae80ab1bfc02a81cb0ff2210441e80030bde1d4416f813d0342269a019c83d000601540e587f9108200cc06088e9107e1bfc048880b0bde099a048c03300aa20a441e8003106e011c40d85910e1e187c381887b0e0a1a1c48d875304aa0c440488351069e0abc156809903e626a405a40c189ee015441e8003106e011c40d88290b221c3c30f870d0d9e1c1401981cb0ff221043a9869704aa02e412b880b01820c6406d809302de288c44a84d7072e056c08740db8a66150441f82f7135d03061a881fb02de024e0e0889480670154414883d0b2a1c1446b809313da00ca049c70511ae049c06d4033808e206c02a883d0b2a1c0c43d81cb028203ac3a981dd02ea02ec32180330182024c04841dd907a1654382891b04021f94392883a80ab01540c3c83f0283272441e40559082072c3d587f8808f015441d400b8bfa0bc42cf8335008e002c2f282ef06960d042af89d680ab01543fc824d0281015641e85910e0a23bc02a828b107d015641e8839000613dc02a89b9101504b60c3886e80ab17f42cf86090482015208dc4910235044e0018837120a20f2001c83d0006206c09687f90b2a1c0c4668113129220ea089c841073a044a096c1dd107e000c096881a83bb000c40d89831079072e126883b0283107c4ff412d839607f44054113907e27fc052c2ed0e0900ce41e89731051000e41e87e5107220ec2c884f5050e20e4052883f00061fe43f2803313fd029641c8113025a18040a081dd014a137c2b5836e83bb0504300883d00061fe408b85c10a6613dc0aa87e4828320f400187f905920bc440588e10fc904b6300812d047e122c208854309da0da42b9412d8c0204b4052828d0ad62762052c4110c0207742b880a4825b180408b85c104ee0a32089c413107a044c41f81410651044e089884102820c3c209892d022e0a3413b849b03fd044e0a0833506720cdc1b3880b003208b42cd840d0226045c096835e845b20f400187f90cf620fa0a0c413028208b41b3849b061e21040ffc5cb119e27fa0a0c24706c20d6c1b1883d00061fe43a984ef09da0edc366883f1052165438288ef05c6050441c40038c020a4c41e800310821f9441d81c30b261c14385870311de226c43d893b065a0cbc24d83670ab209140ff823b137a1f42197c7110bd10cb618783350f2e202a194c329125907fe16487610b561044299892c800720f42c9870300061f443f2887b0ea607fc41d43298a6621a2149c83f107a04bc1c581fd0dfe1f44405887510f623fa02dc0c907420a4a026c17f089201343b0805a8627038c0b2430d863603ea0e5c83d05960c442ca87050e061c3c48e887b0c3e2624372834f03961f92181c3970a1600c44ac40bd89361e7c2d2847b01790a4e0648292810b1c1434588ef0b52149c042429b86060c3440941378c7a)))) (q (q (ReplayFast.packedGroup 6 0x165438188cd00de165438188cd0e0a003c136406f805a01a403780170786249a037c02d00d501a60f7859f002e126c0fd811100d20be439c83a30179016e02d881c80d724f440e405f9046217440088130f12093c170403b895e0a42016c487002e00b422485fb03fa046420984f102f605dc146821d016e01ac0ab830b0cb6081c108839f058e09242b980c700761602016c487088e17ec209815909e204cc09a8a2d086d005e01683d1091e026400b405b90960c5c40640178f5600b417b80a90592017c00b85950e06233443d81c9124e209c0c187da8007073c0018436802f00b41e8848f06120c1c1d1844700ea103c02d81cf02b2005c2da83e70402100403d8181028101b64e387ce805b1eac02f802d019a112c10581db03d2068403681ef033e10e41c9806f0cce020a037c30f0ba202a2036c02d01a2160c1af402d811600b403781ef00be01b42ca80a90e06233443d801b0392209c17f87da811700b41af85830185020e445885280df121c22384370b0604ba034c28d0b7d00b602f859500d21c0c38688cd10f61b3c04181ef005a0724054849d003601ba016c0690106097c016848c81071c3448b870310f6233406780af01060724054828d0b7e0734075801b0295020e146808a800707340e7800301da10ca037c1b509a101b6087825f057101a6041812e80bf017c3d5885c80bf208c03484870bf607f410d812f1026160c02f85b70666104c0ac406990460c743c4884700d207bc1a9806d093e1c9c345819b00de1f5c22a804b019a04042cf818680d3211c411819b0fae01a42c180d080d31d442b28823108e066c3eb80cd00d20aea04cc0cd00d30e8c13a406586320c32029c0691025009e42a802703fa012a013c02710460b9c2a484fd03ba07c4015863b0d121bb410a81fd005614ac1e0876310260c5c03281e109660262013c85500a600ac0628027051a104c13b849b060a17ec27e83ad01b9009e3f685fb070a17040b088010592204c013884e80a7215406280430fda104c2fd85490b8600ac27e876303ba121c17383b5022e07c41238545109e014c27180bb0ab6086411b8231042e06841ee86d3119a229c37489590ca606f42958215012e092c1be82a706ae204a05dc84f005610141dd83930b1e1dd2029c83100561d8c1b7830f017612bc40985cf0d82097412d872705d2015402940c58a9213f43f6838f02fe065c14b84d9100102ee3eb830f066a217406f87ed003a1afc270894105290266409802b0a5a077c295876301320efc06d82cf11fa0112009c2cd05d60af400981ca816f112c47b409d919a089c48a80fa810b0394071804480f306a40f580510b5e088c150406b8b06050a032c3170b9e1c9c345811f010900f62fa85e8805700f4015885b03fa005201ec22500d60054300804b102614cc4278789020a14cc032832710ba00f44d740658c761ca42bb865f0a7214dc3b1853300ca0ac41568121020e0b2405589af025a2172032c57709c214cc032885d073a200437a87d7082611341ec40658c761ca4292886e80c3180412382450d9a01841b3817d09d5017e22483a70fad00de0f98064802b0054427401982020a944e340158a66089406b88130b3e04dc00a85fd115609344004015826e093429985370a72089405b801901ae04dc0b5881310ba20040458015006e027405781d3108d00de409880105ee092c2cf827d006e01c403c81310202208c2cf885d108e017c03081e5093e1464036405f9046217403e83450432017a03cc131002606c4032c1e500c1017e12c82570262108442387630366017c106811506ea00c40ad86a7017601940b7872d0d9e036200ac0d710260894299808b05ee02dc00c813702d61084125859f04fe0a0409d803700e2027c03c806103ca005400980c480e301c4162407984b2095c125828104fe208c42e88470ec608140d8815d018a08641ba815b019601960a4890901f500de03c803700c904de05b885d10aa08f415440d7847a02dc06b4105839a16ec2dc81e5047d035e159885c814713dc0f081a7038a18ba00cc2251062006405b885d02e609042cf88130f3613dc034c04b0d8500661128831016e14cc00c8069039a07bc2df80d7015e21744118813062e0b2442389270e521cbc339861f020a03340514105859204dc411400383fe057c00140ed9436190431381fa81af07bc0e780c391ca10ea034c1cd03de16fc16481cf0e7201a406187d68147028c40040c388962442034c82302d6211c3d3885c8033208c11280b710ba14e429b88470ec614cc24f80d701da030c034831f0b9a1c9c396872f0d161b3c30f814d020a086400c885d1062204c2cf84f70fae05b404582f704be076c1a9820500c90536423885d093e208c18f85cd0e4e1a2c397861f0e5a1b3c40984f7029a1f5c418885d10c205b404582f704be076c0f385d082db127c4118151100105360348823108e1d8c082c1710f16011c1a8812108a9030e0768847016e217406183bf093e098c2e340c381da030a081c16f02da0742061c847016e217424f88230a7214dc082816f02060c8406186a9108e217420587688207208c423816f10ba127c2e687270e5a1a2c36784d3056e211c42e849f02061152082c49f10461d8c05980fb0642173439686cf01a903b629180b702d6211c42e849f04c6) (q (ReplayFast.packedGroup 6 0xbf42fb813f041e0dbc21984db0aba00f200bc17f0bee104c226838f03720f6402784bf06ce00340124015805605cc0b580fe8007000c3b340118006216a005c00310ad002601180070006002411c80588013165400180a51005000e004800b0436000c0088027073a0e2c409885d064a1f5a008c0090016086c0018027073a0e2c0088853101e0c943ea40118012002c001838b073a009c10d85910e0624ec13488170f9e037c00e400b8016000c00484870022000c1208583090e04342ff85c1060a01d2008c0630519002e01180030022005c00a87f100160ecc0bc40178022000c00d8852802b004400a824d0012000c27b8021106a1d3c0058279105e00c42bb81c30146117c33e86e10bb6147c2a681c0802b00a440240118012004400a81fd101d00564b2884c802300240fe801e8013002400b80110029005e1aa8002802300b43c4885d00060044180800904821614013804b1026230c00b87d6805b00240018011060209041aa80270b0a230c07c802d093e23ec017402d908620343e984f704aa005e19382d68013002400880030f12005c456802d051a08f409580dc802f00243c4884f10ba002442387ed0ec6004400a8027093e012c40980530c7618dc2a8854f0d8a047c50f80a108a611541e08109020e011407a81bb0329002600880150006009c00488ad051a04ac00b8057005f21e40364017805e210a004c011004e005407c80170b221c0c466802f093e06dc3b9805d0e8e0022017c2691019009e00185fd0b3e009a016c00b000500460088023909e20043f6802b0f120f22008c003002209042cf80ef002a0d545038017802e214a008c0150006004400dc00b01de05e2008c02f0046006c14f85950e0a247401680030692169c00487f7105a1f8c471824d048600440aa4009893e165438188cd0b8e153c0f587050d1625cc22a845300120bec04a83c1045500be42988050fe2008441a402390861f9c3fd80211055006e0178809095e165400488c50e0a1c0c0f580330c9e027200ac1cd000617f400a4017908605144074015820a1514146803712c1003e38180511276059a001c017006a211c42780031062208c0078023005202d400a80550cfa1b2c42a84f50ec609340e386370aee010428186ef0cf20e6404b803b008e006a02ac035001e008c014813910a9010605f82db034500d60118017001e00a405a8003008201642ca87050e061c3446b893b0d9e13dc01a884280830a0c4164017801e02d400b87890056008c014824d000620c442788230ec621544f389590c7a18dc33e86ab0cde197437781c701e227b404b803b015602cc0b480e700ca051c070814f051e116c0e28054807706bc16c86848063238c34b40179172005c011c0310fda213c05a80031062208c3b187890076204c025833b018218f431b8503037606fc071865d04060e64011403b80760102028c4fd00a100c6007859b0bde009c018880f00af09540bc4031801e166c2f78027007613dc1358057006226e4403403184d213dc3a3880d00621652013c75105ee097c013828d027a04c4038405789ee000c2ca87050082280c40440418006003c2f7859b04cd00c64b987050e1a235c17d80b90d2e1b3c4f6842300620e5c353816301b219140a9403b873a003a018c057006100ce46b8040801f185c2ca800f000600ec41380a710a613dc3828697013620d43b582fb051200ca007c03b10a62164007884b09ee1dac25380518e0a1a5c385889b0e06066405c82fb05c900ce38288d70e1e187c091891b09ee00cc04940418d16109408584548077010440f803b0b2a003c40e874b0e0623344ef808680831c8c01dc4a5001e20741e282b4806714e40fb8510805b044c3a140278b3e0bdc2dd4023872e04940c680b108a900860d684f70b2e281c382825104a6246c46b868d0a2603c4011400f801e2174411878902e607f440980270bf6023402987d70936104c14c400f801e214c27b80211372205a010c59f025e0164402400f801e22e400bc5950e0a07f40778696801f07f405486670435000e0078017000600a441180330042204a007c003084200b400b80b5005200cc00780170066007e0778a06801f1654382891d04661c3436787031276207c421880f093a003c127898905960cfc5078273031e0fbc08e863f04f6007a019c11b0005006e08184d6801f05bc39f4003801e000c00b802d0bad000e0078017005a000c0e7805f129e0b4a001c01700362004411800f10260b2c18b802d108e1e9c3eb805f089607bc001401b802e00b400785950e0a1c0c48e88cd1276014401d801b035208cc236805b045200cc403824f06560104111869701d213d434f837e806708a42e2868b079e010451c807b006601e2028c5950e0623343828687001e07bc0e6802d002e1dec24d8067011e11a40fd83170111003e00b800f002e00b4034894f00a22004411878902a101460e780c90312165438287030d16233449d822703d6171c02889db088603ec074807b0c72056c34f809b0736145c34b4069802e01a4007ca130e0a2014007885280d301a43c48017100200b411e8151104501a6034802d0b2a1c0c466801b00de01aa03dc37d08a501be2ca8703119a006c0d485c512761c143458903064601e2035c8cd03521714035403389ea00ca034c02d00d2) (ReplayFast.packedGroup 4 0x69449a80db000100160018011000a005442e40058006217442a8005003a180401687ed095e05cc00387d70d061aec4de400780061fb4005800702fe0db418784d50d0500760018005109e2174423849f0006004442e81730d71001600180110c72215442784f510ba0074418802d039600ac0b987ed0d061b8444d891b0dd602e439580fd0efe14ac29681a5072e076400280330d420c3c07b85ce805b000c0fc401d8006007442e8855006a1f5c01681cb005605cc3f681c30d061b8437386eb09c2085403f81d9061e00ca016c003003a00d43eb81d70c02217442a88130096062c1d4872901e61f2c3f6401d8006004442e801d05e6072c00580030022003c42a802b02e60a2c458871d061e1bbc14e82be803b000c11e803e8023000c0084013813e00cc0f4801c801310c401686f70026002201ac04d001100ce1668008806301dc004402f90e20022016c073001100a61308008804f0ccc00440258bda0022011c7610011008617a8008803f09fc004401d850a0022007c25f0011002e1758008800f0a5c0044003816a001c001800b001e164200dc009009215f42fa85a304be03342db876d045e01f404082c10bba23e2006c00903aa0ccc03a82fd0bee04fc10984130586006c19b800d06ce0ebc1ac8038803700240ea833300ea))) (q (ReplayFast.packedGroup 3 0xc00880050002001c411885509fa00ac00d827110261c541684001802218e4001802b016a215442380070b521c7437780970e3e1b3c38a866b0e3602b441184fd047a000435683bd0782095c12c815b01aa04a43f640078006215400284fd000e002400b87d70fda037c0e1800d001e168c005802f066a004a006c0031026012c52285ea8013000c0028007109e17dc42a84fd0056075401a8043088e104c09f8027001a024403a8393073e008c030820904262894014802502ea007c004804a800f000c00280b5108e08f4427885509fa1fb40038031005e00643eb4007800602d4423802b009618ec0c886c50356) (q (ReplayFast.packedGroup 2 0x1fb40e180050e361acc07980ad0c761dd406988a90a3e096412b8397010a059418d8294800b16a400840018006001c411885509fa00243eb80df0182204c0008005009215f42d1800f0bea001c2098447001608d43668021024e0d9c13784ef067a067451f400b800a00042fa80070826111c01381588013) (ReplayFast.packedGroup 0 0x18007109e000400186391062208c42a84fd0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449441 : (runProg 6 (evenMask 217) (s2449441,get4 s2449441 0) p2449441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h41 h43 h44 h46 h53 h58 h59 h61 h64 h91 h100 h107 h116 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449441 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1077 6),(R u71 Z1999 71),(R u120 Z3310 120)⟩,⟨Z315,(R Z1318 u122 122),Z2363,Z3578⟩,⟨Z580,Z1520,(R u57 Z2503 57),Z3854⟩,⟨Z786,(R u65 Z1670 65),(R u121 Z2939 121),Z3953⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4096 u115 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1122 7),Z2117,Z3341⟩,⟨(R u65 Z399 65),Z1430,Z2386,Z3670⟩,⟨(R u6 Z641 6),Z1544,(R (R Z2619 u52 52) u59 59),Z3879⟩,⟨Z845,Z1724,(R u121 Z3143 121),Z3980⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4139,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1187 u56 56),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3413⟩,⟨Z442,Z1477,Z2418,Z3733⟩,⟨(R u7 Z691 7),(R Z1582 u91 91),Z2771,(R Z3906 u84 84)⟩,⟨Z905,(R u53 Z1869 53),(R Z3210 u122 122),(R Z4009 u124 124)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z1251 121),Z2305,Z3509⟩,⟨(R u27 Z486 27),Z1499,Z2473,Z3786⟩,⟨(R u71 Z729 71),Z1621,(R u120 (R u116 Z2890 116) 120),(R Z3928 u115 115)⟩,⟨(R u53 Z1022 53),(R u70 Z1949 70),Z3257,(R Z4035 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4079,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1093 70),Z2005,Z3319⟩,⟨(R u7 (R u6 Z319 6) 7),(R u27 Z1334 27),Z2368,Z3593⟩,⟨Z599,Z1526,Z2547,Z3861⟩,⟨Z792,(R u65 Z1681 65),(R u121 Z2943 121),Z3963⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4114,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1130 7),Z2150,Z3373⟩,⟨(R u65 Z411 65),Z1440,Z2390,Z3696⟩,⟨(R Z656 u46 46),Z1549,(R u53 Z2712 53),Z3883⟩,⟨Z856,(R u43 Z1760 43),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3984⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4145,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1210 u84 84),Z2262,Z3434⟩,⟨Z457,Z1481,(R Z2433 u107 107),Z3758⟩,⟨(R u7 Z700 7),Z1587,(R u53 Z2817 53),Z3912⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),(R (R Z1901 u69 69) u117 117),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4013⟩⟩,⟨⟨(R u7 Z297 7),(R Z1263 u91 91),Z2324,Z3519⟩,⟨(R (R Z526 u91 91) u107 107),Z1506,Z2483,Z3801⟩,⟨Z739,Z1627,(R u120 (R u116 Z2898 116) 120),Z3936⟩,⟨Z1041,Z1958,Z3261,(R (R Z4041 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4084 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1100 70),(R u120 Z2051 120),Z3323⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R (R u27 Z1345 27) u28 28) u59 59),Z2374,Z3613⟩,⟨Z616,(R u27 Z1535 27),(R (R Z2563 u52 52) u58 58),Z3866⟩,⟨(R u1 Z804 1),Z1687,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4120 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1152 71),Z2161,Z3382⟩,⟨Z424,(R Z1454 u61 61),(R u43 Z2395 43),Z3712⟩,⟨(R u70 Z668 70),Z1562,(R (R u53 Z2726 53) u61 61),Z3896⟩,⟨Z876,(R u116 (R u100 Z1828 100) 116),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3994⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4151 u114 114),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1225 57),Z2276,Z3445⟩,⟨Z468,Z1485,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3763⟩,⟨(R u7 Z706 7),(R (R Z1610 u28 28) u64 64),(R u53 Z2821 53),Z3918⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1915 6),Z3239,Z4023⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1291 u28 28) u58 58),Z2328,Z3564⟩,⟨Z565,Z1511,Z2487,Z3823⟩,⟨Z758,Z1638,(R u120 (R u116 Z2904 116) 120),Z3941⟩,⟨Z1057,(R u7 Z1973 7),Z3293,(R Z4047 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1110,(R u121 Z2100 121),Z3333⟩,⟨(R u1 Z379 1),(R (R (R Z1423 u84 84) u91 91) u124 124),Z2381,Z3632⟩,⟨(R Z628 u69 69),(R u27 Z1539 27),Z2613,Z3875⟩,⟨(R u65 Z828 65),Z1710,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4133 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1158,(R Z2167 u122 122),Z3390⟩,⟨Z433,Z1466,Z2410,Z3719⟩,⟨(R u70 Z676 70),Z1570,(R u53 Z2760 53),Z3901⟩,⟨Z898,(R u116 (R u100 Z1842 100) 116),(R Z3205 u122 122),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4157 u115 115),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3472⟩,⟨(R u27 Z477 27),Z1492,Z2462,Z3780⟩,⟨(R u71 Z721 71),Z1617,(R u120 Z2841 120),Z3924⟩,⟨Z1004,(R u70 Z1938 70),Z3251,Z4030⟩⟩,⟨⟨(R u71 Z311 71),Z1296,Z2359,Z3570⟩,⟨Z576,Z1516,(R u57 Z2496 57),Z3837⟩,⟨Z775,(R u1 Z1647 1),(R u121 Z2935 121),Z3947⟩,⟨(R u6 Z1071 6),(R u7 Z1978 7),Z3300,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4061,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1079,(R u71 Z2000 71),(R Z3313 u124 124)⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1319 u122 122),Z2365,Z3579⟩,⟨Z584,Z1522,(R u57 (R u53 Z2505 53) 57),Z3858⟩,⟨Z787,(R u65 Z1673 65),(R u121 Z2940 121),Z3954⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4099 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1126 7),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3351⟩,⟨(R u65 Z403 65),Z1431,(R u43 Z2387 43),Z3689⟩,⟨(R u6 Z644 6),(R u27 Z1545 27),(R u53 Z2703 53),Z3880⟩,⟨Z847,(R u100 Z1730 100),(R u121 Z3144 121),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4140 u114 114),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u120 Z1193 120),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3415⟩,⟨Z443,Z1478,Z2422,Z3735⟩,⟨(R u7 Z694 7),(R Z1583 u91 91),(R u120 Z2793 120),Z3907⟩,⟨(R u27 Z907 27),(R Z1874 u5 5),Z3211,(R Z4010 u124 124)⟩⟩,⟨⟨(R u7 Z285 7),(R u121 Z1252 121),Z2306,Z3510⟩,⟨(R u43 (R u27 Z490 27) 43),Z1500,Z2474,Z3787⟩,⟨(R u71 Z730 71),Z1622,(R u120 (R u116 Z2892 116) 120),(R Z3933 u124 124)⟩,⟨(R Z1025 u5 5),(R u70 Z1950 70),Z3258,(R Z4037 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4081,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1095 70),(R (R Z2034 u36 36) u56 56),Z3320⟩,⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1336 27),Z2369,Z3596⟩,⟨(R Z601 u5 5),Z1528,Z2551,Z3862⟩,⟨(R u1 Z798 1),(R u65 Z1682 65),(R u121 Z2944 121),Z3964⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4115,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1142 71),Z2152,Z3375⟩,⟨(R u65 Z412 65),Z1445,Z2392,Z3707⟩,⟨(R u70 Z661 70),Z1550,(R (R u53 Z2721 53) u61 61),Z3884⟩,⟨Z858,(R u43 Z1763 43),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3988⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4146,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1216,(R u100 Z2264 100),Z3437⟩,⟨Z459,Z1482,(R Z2434 u107 107),Z3759⟩,⟨(R u7 Z701 7),Z1589,(R u53 Z2818 53),Z3913⟩,⟨Z952,(R (R Z1904 u69 69) u117 117),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4014⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1269,Z2325,Z3531⟩,⟨Z527,Z1508,Z2484,Z3803⟩,⟨Z745,Z1635,(R u120 Z2901 120),Z3937⟩,⟨(R (R Z1053 u69 69) u117 117),(R u7 Z1965 7),Z3262,(R (R Z4042 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4087 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),(R u120 (R u100 Z2054 100) 120),Z3327⟩,⟨(R u1 Z370 1),(R (R (R u27 Z1346 27) u28 28) u59 59),Z2377,Z3616⟩,⟨Z622,Z1536,(R (R Z2565 u52 52) u58 58),Z3868⟩,⟨(R u1 Z806 1),Z1693,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4121,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1153 71),(R Z2164 u122 122),Z3384⟩,⟨Z425,Z1456,Z2398,Z3713⟩,⟨(R u70 Z670 70),Z1563,Z2753,Z3897⟩,⟨(R (R Z894 u84 84) u114 114),(R u116 (R u100 Z1837 100) 116),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4152 u114 114),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1226 57),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3446⟩,⟨Z469,Z1486,(R (R Z2459 u46 46) u64 64),Z3775⟩,⟨(R u71 Z714 71),(R (R Z1612 u28 28) u64 64),Z2823,Z3921⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1918 6),Z3243,Z4024⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1292 u28 28) u58 58),Z2356,Z3566⟩,⟨Z569,Z1512,Z2488,Z3830⟩,⟨Z760,Z1639,(R u120 Z2909 120),Z3942⟩,⟨(R u6 Z1060 6),(R u7 Z1974 7),Z3294,Z4049⟩⟩⟩,⟨⟨⟨⟨Z35,Z4093,Z35,Z35⟩,(R u7 Z1116 7),(R u121 Z2107 121),Z3335⟩,⟨(R u1 Z382 1),(R (R (R Z1425 u84 84) u91 91) u124 124),Z2382,Z3641⟩,⟨(R Z631 u69 69),(R u27 Z1540 27),(R (R Z2615 u52 52) u59 59),Z3876⟩,⟨(R u65 Z834 65),(R Z1716 u36 36),(R u121 Z3132 121),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4134 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1163,(R Z2168 u122 122),Z3408⟩,⟨Z434,Z1468,Z2411,Z3721⟩,⟨(R u70 Z677 70),Z1575,(R u53 Z2761 53),Z3902⟩,⟨(R u27 Z900 27),(R u100 Z1847 100),(R Z3206 u122 122),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4165 u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),(R (R Z2302 u41 41) u61 61),Z3479⟩,⟨(R u43 Z478 43),Z1493,Z2465,Z3782⟩,⟨(R u71 Z723 71),Z1618,(R (R Z2858 u115 115) u117 117),(R Z3925 u114 114)⟩,⟨Z1005,(R u70 Z1940 70),Z3254,Z4031⟩⟩,⟨⟨(R u71 Z312 71),Z1307,Z2360,Z3572⟩,⟨Z577,Z1517,(R u57 Z2497 57),Z3839⟩,⟨Z778,(R u1 Z1650 1),(R u121 Z2936 121),Z3948⟩,⟨(R u6 Z1073 6),(R u71 Z1988 71),(R u120 Z3304 120),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4062,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1089 70),(R u71 Z2003 71),Z3317⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1320 u122 122),Z2366,Z3589⟩,⟨Z590,Z1523,(R u57 (R u53 Z2506 53) 57),Z3859⟩,⟨Z789,(R u65 Z1675 65),(R u121 Z2941 121),Z3958⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4100,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1127 7),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3353⟩,⟨(R u65 Z405 65),Z1434,(R u43 Z2388 43),Z3690⟩,⟨(R u6 Z647 6),(R u27 Z1546 27),(R u53 Z2704 53),Z3881⟩,⟨Z849,(R Z1744 u114 114),(R u121 Z3150 121),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4141 u115 115),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u120 Z1198 120),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3417⟩,⟨Z450,Z1479,Z2424,Z3737⟩,⟨(R u7 Z695 7),(R Z1585 u91 91),(R u120 Z2794 120),Z3908⟩,⟨(R u27 Z913 27),Z1880,Z3231,Z4011⟩⟩,⟨⟨(R u7 Z286 7),(R u121 Z1260 121),Z2315,Z3512⟩,⟨(R u43 (R u27 Z493 27) 43),Z1502,Z2476,Z3789⟩,⟨(R u71 Z732 71),Z1625,(R u120 (R u116 Z2896 116) 120),(R Z3934 u124 124)⟩,⟨Z1032,(R u70 Z1951 70),Z3259,(R Z4039 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1097 70),(R u120 Z2045 120),Z3321⟩,⟨(R u71 (R u70 Z343 70) 71),(R u27 Z1339 27),Z2371,Z3598⟩,⟨(R Z602 u5 5),Z1533,Z2560,Z3863⟩,⟨(R u1 Z800 1),(R u65 Z1684 65),(R (R u121 Z2945 121) u122 122),(R Z3965 u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4116 u114 114),Z88,Z88⟩,(R u71 Z1144 71),Z2154,Z3376⟩,⟨Z417,(R Z1450 u61 61),(R u43 Z2393 43),Z3708⟩,⟨(R u70 Z664 70),(R u27 Z1552 27),(R (R u53 Z2722 53) u61 61),Z3885⟩,⟨Z860,(R Z1769 u36 36),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3989⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z4147 u114 114) u115 115),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u27 Z1220 27) 57),(R u100 Z2267 100),Z3441⟩,⟨Z463,Z1483,Z2435,Z3760⟩,⟨(R u7 Z703 7),Z1590,(R u53 Z2819 53),Z3914⟩,⟨Z954,Z1905,(R (R Z3236 u59 59) u64 64),Z4016⟩⟩,⟨⟨(R u71 Z301 71),Z1274,Z2326,Z3545⟩,⟨(R (R Z550 u28 28) u44 44),Z1509,Z2485,Z3805⟩,⟨Z749,Z1636,(R u120 (R u116 Z2902 116) 120),Z3938⟩,⟨(R (R Z1054 u69 69) u117 117),(R u7 Z1967 7),Z3263,(R (R Z4045 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),(R u121 Z2096 121),Z3328⟩,⟨(R u1 Z373 1),(R (R (R u27 Z1347 27) u28 28) u59 59),Z2379,Z3619⟩,⟨Z625,Z1537,(R (R Z2567 u52 52) u58 58),Z3873⟩,⟨Z814,Z1698,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3973 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4122,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1155 71),Z2165,Z3385⟩,⟨Z428,Z1457,(R u43 Z2399 43),Z3716⟩,⟨(R u70 Z673 70),Z1564,(R u53 Z2758 53),Z3898⟩,⟨(R (R Z895 u84 84) u114 114),(R u116 (R u100 Z1839 100) 116),Z3199,Z3999⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z4155 u115 115) u124 124),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 (R u27 Z1229 27) 57),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3456⟩,⟨Z472,Z1487,(R (R Z2460 u44 44) u64 64),Z3776⟩,⟨(R u71 Z717 71),(R (R Z1613 u28 28) u64 64),Z2824,Z3922⟩,⟨(R (R Z976 u28 28) u52 52),(R u6 Z1921 6),Z3244,(R Z4025 u114 114)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1293 u28 28) u58 58),Z2357,Z3568⟩,⟨Z574,Z1513,(R u57 Z2490 57),Z3833⟩,⟨Z771,Z1640,(R u57 Z2927 57),Z3944⟩,⟨(R u6 Z1063 6),(R u7 Z1976 7),(R u120 Z3298 120),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4094,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),(R u121 Z2109 121),Z3337⟩,⟨(R Z391 u41 41),(R (R (R Z1426 u84 84) u91 91) u124 124),(R u43 Z2383 43),Z3642⟩,⟨Z633,(R u27 Z1541 27),(R (R Z2616 u52 52) u59 59),Z3877⟩,⟨(R u65 Z837 65),(R u100 Z1720 100),(R u121 Z3137 121),Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4137 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1168,(R Z2169 u122 122),Z3410⟩,⟨Z437,Z1475,Z2412,Z3722⟩,⟨(R u70 Z679 70),Z1576,(R u53 Z2762 53),Z3904⟩,⟨Z902,(R u53 Z1860 53),(R Z3207 u122 122),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4166 u124 124),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),Z2303,Z3483⟩,⟨(R u43 Z481 43),Z1494,Z2468,Z3783⟩,⟨(R u71 Z726 71),Z1619,(R u120 (R u116 Z2886 116) 120),(R Z3926 u114 114)⟩,⟨(R u53 Z1013 53),(R u70 Z1941 70),Z3255,(R Z4032 u84 84)⟩⟩,⟨⟨(R u71 Z313 71),Z1309,Z2361,Z3574⟩,⟨Z578,Z1518,(R u57 (R u53 Z2499 53) 57),Z3840⟩,⟨Z781,(R u1 Z1653 1),(R u121 Z2937 121),Z3951⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),(R u120 Z3305 120),(R Z4056 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4077,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1091 70),(R u71 Z2004 71),Z3318⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1321 u122 122),Z2367,Z3591⟩,⟨Z596,Z1525,(R (R (R Z2537 u114 114) u115 115) u117 117),Z3860⟩,⟨Z791,(R u65 Z1676 65),(R u121 Z2942 121),Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4101,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1129 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3372⟩,⟨(R u65 Z409 65),Z1439,(R u43 Z2389 43),Z3691⟩,⟨(R u6 Z650 6),(R u27 Z1547 27),(R u53 Z2706 53),Z3882⟩,⟨Z854,Z1746,Z3158,Z3983⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4144 u124 124),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u120 Z1204 120),(R u100 Z2260 100),Z3433⟩,⟨Z451,Z1480,(R Z2430 u107 107),Z3739⟩,⟨(R u7 Z697 7),(R Z1586 u91 91),Z2806,Z3911⟩,⟨(R u27 Z916 27),Z1889,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4012⟩⟩,⟨⟨(R u7 Z287 7),(R u121 Z1261 121),Z2323,Z3515⟩,⟨(R (R Z524 u91 91) u107 107),Z1505,Z2482,Z3792⟩,⟨Z735,Z1626,(R u120 (R u116 Z2897 116) 120),Z3935⟩,⟨Z1035,Z1952,Z3260,(R Z4040 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4083 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1099 70),(R u100 Z2048 100),Z3322⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R (R u27 Z1344 27) u28 28) u59 59),Z2372,Z3602⟩,⟨(R Z604 u5 5),Z1534,(R (R Z2562 u52 52) u58 58),Z3864⟩,⟨(R u1 Z802 1),(R u65 Z1685 65),(R (R (R (R Z3050 u91 91) u107 107) u115 115) u124 124),(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4117 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1150 71),Z2156,Z3380⟩,⟨Z421,(R Z1451 u61 61),(R u43 Z2394 43),Z3710⟩,⟨(R u70 Z667 70),(R u27 Z1553 27),(R (R u53 Z2725 53) u61 61),Z3886⟩,⟨Z863,(R u100 Z1773 100),(R (R (R Z3182 u46 46) u61 61) u64 64),Z3990⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z4150 u114 114) u124 124),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1223 57),(R (R Z2272 u107 107) u124 124),Z3443⟩,⟨Z466,Z1484,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3762⟩,⟨(R u7 Z704 7),(R (R Z1609 u28 28) u64 64),(R u53 Z2820 53),Z3917⟩,⟨(R Z972 u28 28),(R u6 Z1912 6),(R (R Z3237 u59 59) u61 61),Z4018⟩⟩,⟨⟨(R u71 Z302 71),Z1275,Z2327,Z3563⟩,⟨(R (R Z551 u28 28) u44 44),Z1510,Z2486,Z3806⟩,⟨Z755,Z1637,(R u120 (R u116 Z2903 116) 120),Z3940⟩,⟨(R (R Z1056 u69 69) u117 117),(R u7 Z1968 7),(R u120 Z3292 120),(R Z4046 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4089,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R u121 Z2098 121),Z3331⟩,⟨(R u1 Z376 1),Z1413,Z2380,Z3620⟩,⟨(R Z627 u69 69),Z1538,Z2606,Z3874⟩,⟨(R u65 Z824 65),Z1701,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3974 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4132,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1156 71),(R Z2166 u122 122),Z3386⟩,⟨Z431,Z1460,(R u43 Z2401 43),Z3718⟩,⟨(R u70 Z674 70),Z1569,(R u53 Z2759 53),Z3900⟩,⟨(R (R Z897 u84 84) u114 114),(R u116 (R u100 Z1841 100) 116),Z3200,Z4000⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4156 u115 115),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2300 u46 46) u61 61),Z3469⟩,⟨Z474,Z1488,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3778⟩,⟨(R u71 Z720 71),Z1614,(R u120 Z2840 120),Z3923⟩,⟨(R (R Z977 u28 28) u52 52),(R u6 Z1924 6),Z3247,(R Z4029 u124 124)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1295 u28 28) u58 58),Z2358,Z3569⟩,⟨Z575,Z1514,(R u57 (R u53 Z2493 53) 57),Z3835⟩,⟨Z772,(R u1 Z1644 1),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R Z3946 u84 84)⟩,⟨(R u6 Z1069 6),(R u7 Z1977 7),(R u120 Z3299 120),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4095 u114 114),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),(R Z2112 u107 107),Z3339⟩,⟨(R u65 Z396 65),Z1428,Z2385,Z3645⟩,⟨(R u6 Z638 6),Z1543,(R (R Z2618 u52 52) u59 59),Z3878⟩,⟨Z840,(R u100 Z1721 100),(R u121 Z3138 121),Z3978⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4138,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1174,(R u43 Z2188 43),Z3412⟩,⟨Z440,Z1476,Z2416,Z3724⟩,⟨Z686,(R Z1581 u91 91),Z2770,(R Z3905 u84 84)⟩,⟨(R u27 Z903 27),(R u53 Z1866 53),(R Z3209 u122 122),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4167,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1249 121),Z2304,Z3486⟩,⟨(R u43 (R u27 Z484 27) 43),Z1497,Z2470,Z3784⟩,⟨(R u71 Z727 71),Z1620,(R u120 Z2889 120),(R Z3927 u115 115)⟩,⟨(R u53 Z1019 53),(R u70 Z1944 70),Z3256,(R Z4034 u84 84)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1317 u122 122),Z2362,Z3575⟩,⟨Z579,Z1519,(R u57 Z2502 57),Z3841⟩,⟨Z784,(R u1 Z1656 1),(R u121 Z2938 121),Z3952⟩,⟨(R u6 Z1076 6),(R u71 Z1994 71),Z3306,(R Z4057 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449441 ok2449441)
