import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68726792429613) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 3277119) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356211759) (lf 136355548954736) (lf 35738356211759) (lf 35738356211759)) (lf 14832804037)) (node (node (lf 47830433718291) (lf 132507192074449) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009381) (lf 3440993) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 68725987057749)) (node (node (lf 120409073885339) (lf 141304224751857) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959873587) (lf 92369177608216) (lf 3959873587) (lf 3959873587)) (lf 114912455614661) (lf 123710025212065)) (node (node (lf 10625756950164884652056) (lf 3162395) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 136901614297241) (lf 126456722931776) (lf 136901614297241) (lf 136901614297241)) (lf 6376005711) (lf 136904835916005))) (node (node (node (lf 368669) (lf 139104396091597) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 3211591) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 864796144299327646) (lf 999917878962077846)) (node (node (lf 100615985488019) (lf 9445818464107209818288) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 3506535) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 139103053766861)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (node (lf 1387141674337452052) (lf 100066832859176) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 8560226109437932765320) (lf 9445746397715736690848)) (node (node (lf 2885984291) (lf 3227941) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550665770) (lf 117661971955796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14966972615) (lf 136905372803241))) (node (node (node (lf 1204243) (lf 61030076833871) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3359055) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 123709622395033)) (node (node (lf 101715094462613) (lf 136904835801273) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226795) (lf 3457393) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 53332690034775)) (node (node (lf 2214846487) (lf 3227913) (lf 2214846487) (lf 2214846487)) (node (lf 104465954168998) (lf 105565330604086) (lf 104465954168998) (lf 104465954168998)) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 55528357437477) (lf 3309867) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026781) (lf 138552827412566) (lf 35738222026781) (lf 35738222026781)) (lf 114912858317001) (lf 61030076801067))) (node (node (node (lf 1946329107) (lf 1974385) (lf 1946329107) (lf 1946329107)) (node (lf 129204227498147) (lf 3490135) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 121510733373595)) (node (node (lf 7969822190145161560200) (lf 68727731888189) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11216124835161333678124) (lf 3506553) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 127008023044291) (lf 122610245099679)) (node (node (lf 14966579355) (lf 3490067) (lf 14966579355) (lf 14966579355)) (node (lf 4362543145) (lf 117660227125306) (lf 4362543145) (lf 4362543145)) (lf 7315628109) (lf 61029808365639)) (node (node (lf 56628003282983) (lf 3408183) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557187741) (lf 1835104) (lf 106115557187741) (lf 106115557187741)) (lf 1745043) (lf 1941613)))) (node (node (node (node (lf 1335443) (lf 132507057873125) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487970) (lf 3408193) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 11732417495893935570974) (lf 2031736) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 1761367)) (node (node (lf 47830836371475) (lf 132507057856721) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879686315) (lf 3228003) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 68725718556749)) (node (node (lf 120409073868947) (lf 141304224686273) (lf 120409073868947) (lf 120409073868947)) (node (lf 3959840787) (lf 109961363914776) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 123710025113761)) (node (node (lf 106113677910169) (lf 3490077) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614182553) (lf 138551351017536) (lf 136901614182553) (lf 136901614182553)) (lf 7449731147) (lf 132506789404873))) (node (node (node (lf 1417373) (lf 9298240007368016167116) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 3408201) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 136904298930391)) (node (node (lf 963857191877664914) (lf 1007667) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3154468903) (lf 3441003) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 123709890928797)) (node (node (lf 10537361557) (lf 3260675) (lf 10537361557) (lf 10537361557)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 6778806339)) (node (node (lf 3422871587) (lf 3211559) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559979) (lf 126458065109076) (lf 105016045559979) (lf 105016045559979)) (lf 1712209) (lf 9150666052579048063144))) (node (node (node (lf 1812127763) (lf 132507192090855) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 3244369) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744825) (lf 8265118743802991411352)) (node (node (lf 119307280507017) (lf 136904768684216) (lf 119307280507017) (lf 119307280507017)) (node (lf 16040583343) (lf 3359091) (lf 16040583343) (lf 16040583343)) (lf 56630151012419) (lf 53332690001951)) (node (node (lf 4228112411) (lf 3244301) (lf 4228112411) (lf 4228112411)) (node (lf 104465886920854) (lf 119858981978166) (lf 104465886920854) (lf 104465886920854)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 95119098552483) (lf 3506479) (lf 95119098552483) (lf 95119098552483)) (node (lf 8389107771) (lf 126458467762266) (lf 8389107771) (lf 8389107771)) (lf 132506252353743) (lf 109411845445267746617638954))) (node (node (node (lf 46731190542357) (lf 62129722499121) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167055019) (lf 3440987) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 999920078253801626)) (node (node (lf 32437673615379) (lf 1711436586065559612) (lf 32437673615379) (lf 32437673615379)) (node (lf 132504104607919) (lf 3195259) (lf 132504104607919) (lf 132504104607919)) (lf 1035945575462789314) (lf 1004422578034032798)) (node (node (lf 8191210140627843104918) (lf 3227925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120639529) (lf 126456320278586) (lf 8120639529) (lf 8120639529)) (lf 14832738507) (lf 1612349146651181094)) (node (node (lf 56628540137507) (lf 3522871) (lf 56628540137507) (lf 56628540137507)) (node (lf 139101174472877) (lf 136354743648356) (lf 139101174472877) (lf 139101174472877)) (lf 1794243) (lf 62129722712109)))) (node (node (node (node (lf 40134926082057) (lf 139104127639781) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 3522881) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 188022797295638)) (node (node (lf 10256777031044749778962) (lf 132507057660081) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11879686309) (lf 3424613) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 105181121517887267174711324)) (node (node (lf 1286173) (lf 141303956119745) (lf 1286173) (lf 1286173)) (node (lf 4094058533) (lf 123155503644696) (lf 4094058533) (lf 4094058533)) (lf 119311039013061) (lf 141302345474209)) (node (node (lf 123705863938201) (lf 3211553) (lf 123705863938201) (lf 123705863938201)) (node (lf 1116998273120665752) (lf 119860189937736) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 100949364644900102929465414) (lf 128108608430249))) (node (node (node (lf 385055) (lf 9298226494919463764140) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 3539273) (lf 101716705222821) (lf 101716705222821)) (lf 35738221944865) (lf 136903762043033)) (node (node (lf 18143619768341) (lf 3080313) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468967) (lf 3342701) (lf 7449468967) (lf 7449468967)) (lf 954875284611965122) (lf 139103053717661)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947558) (lf 125355600674856) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 58829979607107) (lf 6913024035)) (node (node (lf 11476967587) (lf 3408169) (lf 11476967587) (lf 11476967587)) (node (lf 104466222637226) (lf 138552693194836) (lf 104466222637226) (lf 104466222637226)) (lf 62128917192783) (lf 9150666052578913616040))) (node (node (node (lf 10403094675) (lf 132507192058031) (lf 10403094675) (lf 10403094675)) (node (lf 58827831861283) (lf 3424597) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171377) (lf 12765570287955624935450)) (node (node (lf 101715094446217) (lf 8389615675) (lf 101715094446217) (lf 101715094446217)) (node (lf 62125695688745) (lf 3506547) (lf 62125695688745) (lf 62125695688745)) (lf 12027736546106405347394) (lf 12913153249393488019486)) (node (node (lf 6375858207) (lf 3162383) (lf 6375858207) (lf 6375858207)) (node (lf 3825655833) (lf 128655075131446) (lf 3825655833) (lf 3825655833)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 94569275629730) (lf 3309873) (lf 94569275629730) (lf 94569275629730)) (node (lf 4362575901) (lf 138553095848026) (lf 4362575901) (lf 4362575901)) (lf 132506252353737) (lf 131407546245323))) (node (node (node (lf 86321931657363) (lf 13577312605488510795824) (lf 86321931657363) (lf 86321931657363)) (node (lf 1053944579064430763) (lf 3342685) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 68725987057755)) (node (node (lf 10404224882845128286226) (lf 141304224653501) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 3375485) (lf 132504104607913) (lf 132504104607913)) (lf 40136939708425) (lf 53332689952801)) (node (node (lf 35736342749209) (lf 3227927) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023577) (lf 138550948364346) (lf 66524816023577) (lf 66524816023577)) (lf 15906513101) (lf 128108608413863)) (node (node (lf 10847144912193109418018) (lf 3440955) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1135012671898730652) (lf 131956831289446) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 51132995510293) (lf 68726792478797)))) (node (node (node (node (lf 110512261243017) (lf 139104127639725) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145828) (lf 3178821) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691372703) (lf 122610110881991)) (node (node (lf 118207768879251) (lf 141303419117745) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906218149) (lf 3359079) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 123709890977949)) (node (node (lf 2214830101) (lf 1157563659344150720) (lf 2214830101) (lf 2214830101)) (node (lf 4094107669) (lf 131951596797976) (lf 4094107669) (lf 4094107669)) (lf 128107668971721) (lf 9445746397716005191888)) (node (node (lf 1008894837821505688) (lf 3326241) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 67624193466427) (lf 128656283091016) (lf 67624193466427) (lf 67624193466427)) (lf 16040730831) (lf 136904835899593))) (node (node (node (lf 1433759) (lf 62129856929871) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 3260747) (lf 128104447385737) (lf 128104447385737)) (lf 11806208975238779502624) (lf 136903762026697)) (node (node (lf 10330428900450345598996) (lf 25233924152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11879702695) (lf 3342703) (lf 11879702695) (lf 11879702695)) (lf 1026937276964864197) (lf 9298167940976811278492)) (node (node (lf 14832607389) (lf 3547567) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091751) (lf 136350717116456) (lf 105015777091751) (lf 105015777091751)) (lf 120410416455883) (lf 1876069)) (node (node (lf 2751766563) (lf 3522857) (lf 2751766563) (lf 2751766563)) (node (lf 104466155389082) (lf 126458199326806) (lf 104466155389082) (lf 104466155389082)) (lf 62128917192777) (lf 61030211084363))) (node (node (node (lf 1269907) (lf 1080995317913796782) (lf 1269907) (lf 1269907)) (node (lf 10994736881380184383522) (lf 3359063) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 141300197728417) (lf 14967087323)) (node (node (lf 7969714099905612644488) (lf 13946297033705294348346) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62126769446957) (lf 3408249) (lf 62126769446957) (lf 62126769446957)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 12819112095) (lf 3293455) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023607) (lf 1490998) (lf 66524816023607) (lf 66524816023607)) (lf 6241787981) (lf 127558718357668)) (node (node (lf 25841275035683) (lf 3473717) (lf 25841275035683) (lf 25841275035683)) (node (lf 8389107757) (lf 128657893703776) (lf 8389107757) (lf 8389107757)) (lf 1080987069898670280) (lf 130857723322570))) (node (node (node (lf 85772108734610) (lf 141303419363565) (lf 85772108734610) (lf 85772108734610)) (node (lf 7315234859) (lf 3318163) (lf 7315234859) (lf 7315234859)) (lf 11880144576919061954627) (lf 51133398294557)) (node (node (lf 102815008792731) (lf 140754468831420) (lf 102815008792731) (lf 102815008792731)) (node (lf 450611) (lf 3473789) (lf 450611) (lf 450611)) (lf 12101424440460528091144) (lf 12986944728738600452128)) (node (node (lf 53328528777241) (lf 3424537) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719513) (lf 117660629778496) (lf 106115288719513) (lf 106115288719513)) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 100617059377319) (lf 3277117) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 131957099724906) (lf 1564735) (lf 1564735)) (lf 1531274456545656852) (lf 62129722662957))))) (node (node (node (node (node (lf 548883) (lf 110016382146554406048989228) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 3309887) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356211743) (lf 138554572243056) (lf 35738356211743) (lf 35738356211743)) (lf 14832803989)) (node (node (lf 47830836387863) (lf 141303419363537) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315234853) (lf 3473761) (lf 7315234853) (lf 7315234853)) (lf 1630403) (lf 53332555767837)) (node (node (lf 102815008776339) (lf 141304224751841) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691405347) (lf 100065759117336) (lf 3691405347) (lf 3691405347)) (lf 119310502125765) (lf 123710025179345)) (node (node (lf 10625756967207516225564) (lf 3195163) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115288604825) (lf 128655746220096) (lf 106115288604825) (lf 106115288604825)) (lf 7449747535) (lf 128108608659657))) (node (node (node (lf 630813) (lf 139104396091565) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3227975) (lf 97318121824421) (lf 97318121824421)) (lf 864796144299262110) (lf 123709622509781)) (node (node (lf 118209782145171) (lf 9445818464106941382832) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719399) (lf 3539303) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 139103053766813)) (node (node (lf 6241624093) (lf 3195139) (lf 6241624093) (lf 6241624093)) (node (lf 1387139474911428628) (lf 102265856147496) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 8560262138234951729288) (lf 9445746396616225063072)) (node (node (lf 3422855203) (lf 3309861) (lf 3422855203) (lf 3422855203)) (node (lf 94905178124558541550665754) (lf 119860995244116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040714439) (lf 132506789159081))) (node (node (node (lf 1543675923) (lf 61030076833839) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3457359) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 136904298930329)) (node (node (lf 101715631349911) (lf 140754200363224) (lf 101715631349911) (lf 101715631349911)) (node (lf 16040452267) (lf 3482023) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 53332690034767)) (node (node (lf 4228128799) (lf 3326217) (lf 4228128799) (lf 4228128799)) (node (lf 104465954168982) (lf 109963377180726) (lf 104465954168982) (lf 104465954168982)) (lf 120410416439491) (lf 1603340847750594628)) (node (node (lf 6778331173) (lf 3457325) (lf 6778331173) (lf 6778331173)) (node (lf 68723839311931) (lf 1753174) (lf 68723839311931) (lf 68723839311931)) (lf 123709085573325) (lf 58830516477995))) (node (node (node (lf 46731190509587) (lf 62129856946257) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167038635) (lf 3539287) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 14967070923)) (node (node (lf 1269787) (lf 68726792364093) (lf 1269787) (lf 1269787)) (node (lf 106114751783085) (lf 3539321) (lf 106114751783085) (lf 106114751783085)) (lf 127008023109831) (lf 1008928926708973774)) (node (node (lf 12819095703) (lf 3522835) (lf 12819095703) (lf 12819095703)) (node (lf 4362543129) (lf 119859250413626) (lf 4362543129) (lf 4362543129)) (lf 100344827939109294114947140) (lf 61029808365607)) (node (node (lf 56628540153895) (lf 3424567) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472891) (lf 126459138850916) (lf 139101174472891) (lf 139101174472891)) (lf 1794263) (lf 62129722712165)))) (node (node (node (node (lf 1597603) (lf 139104396091627) (lf 1597603) (lf 1597603)) (node (lf 1035927981531660455) (lf 3440961) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11732417495893935505438) (lf 2064508) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 52232641372183)) (node (node (lf 47832446984211) (lf 132507057856689) (lf 47832446984211) (lf 47832446984211)) (node (lf 11611234469) (lf 3309923) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 68725718556701)) (node (node (lf 837756402579759250) (lf 141304224555201) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094107699) (lf 116558433779736) (lf 4094107699) (lf 4094107699)) (lf 114912455614601) (lf 123709890961617)) (node (node (lf 123705863954585) (lf 3490079) (lf 123705863954585) (lf 123705863954585)) (node (lf 864792845495894168) (lf 1572928) (lf 864792845495894168) (lf 864792845495894168)) (lf 6375989319) (lf 132506789404841))) (node (node (node (lf 1679517) (lf 9298240007368016167084) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 3424585) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260913) (lf 123709622509721)) (node (node (lf 963870386017198226) (lf 811059) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228243499) (lf 3178861) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 139103322218701)) (node (node (lf 12684861595) (lf 3293443) (lf 12684861595) (lf 12684861595)) (node (lf 31339772698647) (lf 117659019165736) (lf 31339772698647) (lf 31339772698647)) (lf 50032947060803) (lf 6778806307)) (node (node (lf 6644129827) (lf 3227943) (lf 6644129827) (lf 6644129827)) (node (lf 105016045559963) (lf 128657088397396) (lf 105016045559963) (lf 105016045559963)) (lf 53331750412365) (lf 8855486620552901755048))) (node (node (node (lf 3422740499) (lf 132507192090831) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 3342673) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 9150562459341049888920)) (node (node (lf 119309428007063) (lf 1153058409375531192) (lf 119309428007063) (lf 119309428007063)) (node (lf 8781505959783715651750) (lf 3391859) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 52232909938767)) (node (node (lf 6375596059) (lf 3260685) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (lf 1053955576194228418) (lf 1603340847750348836)) (node (node (lf 125905424130211) (lf 3178801) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860077) (lf 128657491050586) (lf 68723570860077) (lf 68723570860077)) (lf 123709085556937) (lf 109412288176133265261412394))) (node (node (node (lf 5704458261) (lf 1657386792662171728) (lf 5704458261) (lf 5704458261)) (node (lf 129205167022243) (lf 3490139) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 1810525)) (node (node (lf 50029859659795) (lf 14020088513050138345532) (lf 50029859659795) (lf 50029859659795)) (node (lf 106114751766697) (lf 3219847) (lf 106114751766697) (lf 106114751766697)) (lf 1035945575865442498) (lf 1843297)) (node (node (lf 1318945) (lf 3277077) (lf 1318945) (lf 1318945)) (node (lf 8120639513) (lf 128655343566906) (lf 8120639513) (lf 8120639513)) (lf 15906480331) (lf 1612345298024710182)) (node (node (lf 56628540203047) (lf 3227961) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472861) (lf 138553766936676) (lf 139101174472861) (lf 139101174472861)) (lf 1794195) (lf 68726792478821)))) (node (node (node (node (lf 145138219417609) (lf 130307900350669) (lf 145138219417609) (lf 145138219417609)) (node (lf 22542605918217) (lf 3547567) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 188022327394326)) (node (node (lf 10256777044239291965458) (lf 141303419314385) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12685025453) (lf 3457381) (lf 12685025453) (lf 12685025453)) (lf 46734412161093) (lf 123709890978005)) (node (node (lf 2214830107) (lf 141303419248833) (lf 2214830107) (lf 2214830107)) (node (lf 4094058517) (lf 125354526933016) (lf 4094058517) (lf 4094058517)) (lf 128107132035269) (lf 123709622460577)) (node (node (lf 123708011454621) (lf 3244321) (lf 123708011454621) (lf 123708011454621)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (lf 14027448523) (lf 136905372803301))) (node (node (node (lf 647199) (lf 9298240007367613317292) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 3162443) (lf 128104984289445) (lf 128104984289445)) (lf 96716463925156082222497824) (lf 123709622493385)) (node (node (lf 13745439023113) (lf 25233924152) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449600047) (lf 3162479) (lf 7449600047) (lf 7449600047)) (lf 1026932878649893058) (lf 9298167940976811344076)) (node (node (lf 14832378013) (lf 3449251) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947542) (lf 126455112319016) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12175256455500821782594) (lf 7181459523)) (node (node (lf 11476983971) (lf 3424553) (lf 11476983971) (lf 11476983971)) (node (lf 104466222637210) (lf 1736788) (lf 104466222637210) (lf 104466222637210)) (lf 53331750395977) (lf 1925227))) (node (node (node (lf 1220755) (lf 131407411994831) (lf 1220755) (lf 1220755)) (node (lf 10994520702001000833058) (lf 3473749) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 12765696389844770185242)) (node (node (lf 119309428007061) (lf 8255266907) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446959) (lf 3539315) (lf 62126769446959) (lf 62126769446959)) (lf 12027736550504854511682) (lf 12913148743045081579550)) (node (node (lf 86441664369572614550798358) (lf 3211535) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639543) (lf 131953610063926) (lf 8120639543) (lf 8120639543)) (lf 6241755211) (lf 130307497435301)) (node (node (lf 125355869642914) (lf 3375413) (lf 125355869642914) (lf 125355869642914)) (node (lf 8389140541) (lf 1785946) (lf 8389140541) (lf 8389140541)) (lf 1008921229322191048) (lf 131407546245291))) (node (node (node (lf 117108257235091) (lf 1657386792661942320) (lf 117108257235091) (lf 117108257235091)) (node (lf 1417261) (lf 3162463) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 53332555816989)) (node (node (lf 10404368998033204142098) (lf 141304224522429) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 864788446912544936) (lf 3391869) (lf 864788446912544936) (lf 864788446912544936)) (lf 44535120453641) (lf 53332555735073)) (node (node (lf 53328528793625) (lf 3277079) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524279021593) (lf 1523770) (lf 66524279021593) (lf 66524279021593)) (lf 14832738501) (lf 131407143297191)) (node (node (lf 96218610196643) (lf 3506491) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298023808194401632412) (lf 136354877866086) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 186923151433796) (lf 68726792478765)))) (node (node (node (node (lf 11275534473) (lf 139104396091621) (lf 11275534473) (lf 11275534473)) (node (lf 10920688686960707141640) (lf 3227973) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 105015911309487) (lf 14967038151)) (node (node (lf 100615985504407) (lf 9445818464107210014928) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906349229) (lf 3408231) (lf 15906349229) (lf 15906349229)) (lf 11953868503918762827842) (lf 121510733455565)) (node (node (lf 4093911069) (lf 1157563658807279808) (lf 4093911069) (lf 4093911069)) (node (lf 3825508373) (lf 136349643374616) (lf 3825508373) (lf 3825508373)) (lf 119311039013001) (lf 8302034753247350751392)) (node (node (lf 1008911880453079196) (lf 3359011) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 33539064487963) (lf 131954818023496) (lf 33539064487963) (lf 33539064487963)) (lf 13893198023) (lf 136904835899561))) (node (node (node (lf 1695903) (lf 62129856929839) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 3342667) (lf 101716705222793) (lf 101716705222793)) (lf 11806208975238511067168) (lf 119311307448473)) (node (node (lf 10330428896601853558792) (lf 141303956185305) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819243183) (lf 3375473) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 9298154428528259072156)) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091735) (lf 138549740404776) (lf 105015777091735) (lf 105015777091735)) (lf 129206509478091) (lf 59930162520133)) (node (node (lf 55528088969251) (lf 3162411) (lf 55528088969251) (lf 55528088969251)) (node (lf 1548349) (lf 128657222615126) (lf 1548349) (lf 1548349)) (lf 12396644407632502292552) (lf 59930565173323))) (node (node (node (lf 1220629) (lf 1080995317913600174) (lf 1220629) (lf 1220629)) (node (lf 96218878664867) (lf 3408215) (lf 96218878664867) (lf 96218878664867)) (lf 106115288670369) (lf 122610379350171)) (node (node (lf 7969822190145161576596) (lf 2072701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 62126769446953) (lf 3424633) (lf 62126769446953) (lf 62126769446953)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 14966595743) (lf 3326223) (lf 14966595743) (lf 14966595743)) (node (lf 31339772715033) (lf 105565599039546) (lf 31339772715033) (lf 31339772715033)) (lf 7315529805) (lf 129757741613220)) (node (node (lf 30239321546787) (lf 3506485) (lf 30239321546787) (lf 30239321546787)) (node (lf 8389107741) (lf 131956428636256) (lf 8389107741) (lf 8389107741)) (lf 1761493) (lf 130857723322538))) (node (node (node (lf 116558434312338) (lf 132507192107217) (lf 116558434312338) (lf 116558434312338)) (node (lf 3288703013) (lf 3342687) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 68725718605901)) (node (node (lf 120407194837147) (lf 140754468700348) (lf 120407194837147) (lf 120407194837147)) (node (lf 483379) (lf 3506557) (lf 483379) (lf 483379)) (lf 1477220814650114056) (lf 1585320401457250336)) (node (node (lf 53330676293661) (lf 3473689) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184567) (lf 119859653066816) (lf 136902151184567) (lf 136902151184567)) (lf 1695823) (lf 127558852591782)) (node (node (lf 127005338443943) (lf 3309885) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244535) (lf 136355146301546) (lf 35738356244535) (lf 35738356244535)) (lf 1531274456545656852) (lf 68727060930637))))) (node (node (node (node (node (lf 548899) (lf 110016824881924623630434348) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 3350935) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148527) (lf 1966192) (lf 34638576148527) (lf 34638576148527)) (lf 121510599237829)) (node (node (lf 47832447000599) (lf 132507191877809) (lf 47832447000599) (lf 47832447000599)) (node (lf 7315365933) (lf 3490145) (lf 7315365933) (lf 7315365933)) (lf 1663171) (lf 68725987057741)) (node (node (lf 120407194820755) (lf 141304224751809) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691405331) (lf 102264782405656) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 141302345490649)) (node (node (lf 106113677910173) (lf 3244315) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184553) (lf 131954281152576) (lf 136902151184553) (lf 136902151184553)) (lf 5302214727) (lf 128108608659625))) (node (node (node (lf 630829) (lf 139104127590605) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 3342663) (lf 101716168335525) (lf 101716168335525)) (lf 864796144030826654) (lf 136903762043093)) (node (node (lf 118209782210711) (lf 9445818463007429755056) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228259887) (lf 3359083) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 123709890928845)) (node (node (lf 85837127663781805736280084) (lf 3219847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1387141673934684180) (lf 105564391079976) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 8560262142083443769480) (lf 6913040483)) (node (node (lf 6644080675) (lf 3326245) (lf 6644080675) (lf 6644080675)) (node (lf 94905178124558541550600218) (lf 123159530176596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040845519) (lf 136904835670185))) (node (node (node (lf 1812111379) (lf 13503521126143666798638) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3178833) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 136903761928345)) (node (node (lf 119307817394327) (lf 140754200363192) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819226791) (lf 3506545) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 53332690034719)) (node (node (lf 6375612447) (lf 3178765) (lf 6375612447) (lf 6375612447)) (node (lf 101167352037526) (lf 116560447045686) (lf 101167352037526) (lf 101167352037526)) (lf 129207314800843) (lf 1603340847750594596)) (node (node (lf 6778363941) (lf 3440943) (lf 6778363941) (lf 6778363941)) (node (lf 4094124077) (lf 123159932829786) (lf 4094124077) (lf 4094124077)) (lf 123709085573321) (lf 109412288176133265261609034))) (node (node (node (lf 5704425491) (lf 62129856946225) (lf 5704425491) (lf 5704425491)) (node (lf 102816082649251) (lf 3359067) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 14967070875)) (node (node (lf 32437673631771) (lf 1711436586065690716) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 3162491) (lf 106114751783081) (lf 106114751783081)) (lf 963883583378350274) (lf 1008928926708973726)) (node (node (lf 14966579351) (lf 3178773) (lf 14966579351) (lf 14966579351)) (node (lf 8120705081) (lf 123157785346106) (lf 8120705081) (lf 8120705081)) (lf 14027432139) (lf 61029808136231)) (node (node (lf 30239724199971) (lf 3473719) (lf 30239724199971) (lf 30239724199971)) (node (lf 139100906021037) (lf 128658162139236) (lf 139100906021037) (lf 139100906021037)) (lf 1761475) (lf 68727060930667)))) (node (node (node (node (lf 13020446866) (lf 132507057873101) (lf 13020446866) (lf 13020446866)) (node (lf 1035927981531652258) (lf 3473729) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 11732417495893667069982) (lf 188022797295686)) (node (node (lf 47832447049751) (lf 141303419347153) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992683) (lf 3375461) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 105180088500219139439820828)) (node (node (lf 981871590655615122) (lf 141303956250849) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825623077) (lf 117657945423896) (lf 3825623077) (lf 3825623077)) (lf 119310502125705) (lf 123709890961569)) (node (node (lf 123708011454623) (lf 3522847) (lf 123708011454623) (lf 123708011454623)) (node (lf 1116998273120780456) (lf 116561655005256) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7449731143) (lf 136904835915977))) (node (node (node (lf 1679533) (lf 8855504637150434525356) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 3457353) (lf 97318121824393) (lf 97318121824393)) (lf 35738356260897) (lf 136903762043081)) (node (node (lf 963870386419851410) (lf 203417839222834) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7449468971) (lf 3195245) (lf 7449468971) (lf 7449468971)) (lf 125908377215173) (lf 139103322218653)) (node (node (lf 14832345243) (lf 3326211) (lf 14832345243) (lf 14832345243)) (node (lf 30239992635415) (lf 119858042454056) (lf 30239992635415) (lf 30239992635415)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 87650737709102135901454371) (lf 3309863) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399583387) (lf 131955623329876) (lf 103916399583387) (lf 103916399583387)) (lf 53331750412361) (lf 9150634525732254580904))) (node (node (node (lf 10109040946669330530323) (lf 132507192090799) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 58827831877675) (lf 3375445) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744817) (lf 1794139)) (node (node (lf 88520954912905) (lf 8389615723) (lf 88520954912905) (lf 88520954912905)) (node (lf 1450033) (lf 3424627) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 52232909938719)) (node (node (lf 4228112407) (lf 3293453) (lf 4228112407) (lf 4228112407)) (node (lf 4362543159) (lf 125356540198966) (lf 4362543159) (lf 4362543159)) (lf 1679437) (lf 130307766132933)) (node (node (lf 125905692565667) (lf 3211569) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860061) (lf 131956025983066) (lf 68723570860061) (lf 68723570860061)) (lf 132505178579145) (lf 109412288167125515646877738))) (node (node (node (lf 5704491029) (lf 1657386792662171696) (lf 5704491029) (lf 5704491029)) (node (lf 837765199746654370) (lf 3178845) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 53332555817045)) (node (node (lf 50031738740763) (lf 1711436585126035516) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 3309947) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 53332690051153)) (node (node (lf 35736342749213) (lf 3162391) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953443865) (lf 131953878499386) (lf 35737953443865) (lf 35737953443865)) (lf 14027432133) (lf 1612349146650951718)) (node (node (lf 10846928735012546469922) (lf 3359035) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 864795044787617948) (lf 1867876) (lf 864795044787617948) (lf 864795044787617948)) (lf 981902380739608722) (lf 59930565189709)))) (node (node (node (node (lf 145140366901257) (lf 130307900350637) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786647049) (lf 3391811) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405471) (lf 1540282755446259734)) (node (node (lf 87421443301523) (lf 141303419314353) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906250925) (lf 3506533) (lf 15906250925) (lf 15906250925)) (lf 55530505183301) (lf 123709890977997)) (node (node (lf 1946378261) (lf 1157563659344281824) (lf 1946378261) (lf 1946378261)) (node (lf 3422855189) (lf 126454038577176) (lf 3422855189) (lf 3422855189)) (lf 128107668906181) (lf 141302345441441)) (node (node (lf 123708011454617) (lf 3277089) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638710399019) (lf 125357748158536) (lf 34638710399019) (lf 34638710399019)) (lf 14027448519) (lf 132506789388489))) (node (node (node (lf 647215) (lf 1957999) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 3195211) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238779568176) (lf 136904298930389)) (node (node (lf 18143619768329) (lf 25233924152) (lf 18143619768329) (lf 18143619768329)) (node (lf 91277957943850287122169894) (lf 3285391) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1026937276696404162) (lf 8265136760400524181660)) (node (node (lf 12684861589) (lf 3482023) (lf 12684861589) (lf 12684861589)) (node (lf 11437233557518980268054) (lf 128654135607336) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 12175328513094859710530) (lf 7181459491)) (node (node (lf 93469629776035) (lf 3457321) (lf 93469629776035) (lf 93469629776035)) (node (lf 855787295844155546) (lf 123159664394326) (lf 855787295844155546) (lf 855787295844155546)) (lf 62127843418185) (lf 61030211084387))) (node (node (node (lf 10403111059) (lf 131407411994799) (lf 10403111059) (lf 10403111059)) (node (lf 10994736874783114616866) (lf 3490133) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728441) (lf 12765696388745191309338)) (node (node (lf 101715631349897) (lf 8255266875) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416605737) (lf 3252619) (lf 35737416605737) (lf 35737416605737)) (lf 113812943986883) (lf 123710025195735)) (node (node (lf 10805829787) (lf 3244303) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558569) (lf 136351656640566) (lf 35737953558569) (lf 35737953558569)) (lf 7315497035) (lf 129757943210180)) (node (node (lf 125355869667493) (lf 3391797) (lf 125355869667493) (lf 125355869667493)) (node (lf 68723839311917) (lf 125359358771296) (lf 68723839311917) (lf 68723839311917)) (lf 1080978823360118984) (lf 130307900137643))) (node (node (node (lf 117108525670547) (lf 1657386792527724592) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703019) (lf 3211615) (lf 3288703019) (lf 3288703019)) (lf 6644359235) (lf 51133398294605)) (node (node (lf 10404369013426501156891) (lf 139104127525053) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1080961229026328744) (lf 3416479) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 44535120437257) (lf 1585320401457348688)) (node (node (lf 53330676293663) (lf 3375385) (lf 53330676293663) (lf 53330676293663)) (node (lf 94300641436780481776779288) (lf 109964048269376) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 15906480325) (lf 130857454854342)) (node (node (lf 100616656707747) (lf 3522875) (lf 100616656707747) (lf 100616656707747)) (node (lf 1135011022429847708) (lf 138553901154406) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 186923151433748) (lf 68727060930661)))) (node (node (node (node (lf 13423018121) (lf 132507057823949) (lf 13423018121) (lf 13423018121)) (node (lf 10920724715757726105608) (lf 3342661) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 105015911309471) (lf 14967038103)) (node (node (lf 118208171548823) (lf 9445818464107210014896) (lf 118208171548823) (lf 118208171548823)) (node (lf 8707709976289488486564) (lf 3424615) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940561512800755778) (lf 139103053766869)) (node (node (lf 6241394717) (lf 1157561459784024256) (lf 6241394717) (lf 6241394717)) (node (lf 4093943829) (lf 138548666662936) (lf 4093943829) (lf 4093943829)) (lf 8560262142083443769540) (lf 9445746397716005191840)) (node (node (lf 1335331) (lf 3457315) (lf 1335331) (lf 1335331)) (node (lf 67624059232299) (lf 138551887888456) (lf 67624059232299) (lf 67624059232299)) (lf 14966972619) (lf 128108474212521))) (node (node (node (lf 1695919) (lf 62129856897103) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 3440973) (lf 128105521225897) (lf 128105521225897)) (lf 11806208974138999439392) (lf 136903762026649)) (node (node (lf 10330428900450345598984) (lf 141303956185273) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040468655) (lf 3408241) (lf 16040468655) (lf 16040468655)) (lf 47833655337027) (lf 9298167940976408625308)) (node (node (lf 1302559) (lf 3178761) (lf 1302559) (lf 1302559)) (node (lf 101717107859607) (lf 1376296) (lf 101717107859607) (lf 101717107859607)) (lf 120410282221763) (lf 59930162520101)) (node (node (lf 6778298403) (lf 3195179) (lf 6778298403) (lf 6778298403)) (node (lf 4362575931) (lf 131955757547606) (lf 4362575931) (lf 4362575931)) (lf 12396716465226540220488) (lf 59930565173291))) (node (node (node (lf 1677893651) (lf 1080995317645164718) (lf 1677893651) (lf 1677893651)) (node (lf 102816082665643) (lf 3424599) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695649) (lf 14832853195)) (node (node (lf 7969822186296669536392) (lf 68727732019293) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11215908654132681343016) (lf 3449251) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 127008023060679) (lf 123710025162911)) (node (node (lf 10671579287) (lf 3358995) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136297) (lf 109963645616186) (lf 66524279136297) (lf 66524279136297)) (lf 6241755205) (lf 1062977070777794724)) (node (node (lf 56627600613411) (lf 3522869) (lf 56627600613411) (lf 56627600613411)) (node (lf 95509714830349899919622172) (lf 136354475212896) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1794261) (lf 129758144315562))) (node (node (node (lf 116558702747794) (lf 132507192107185) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094042157) (lf 3375457) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 68725718605853)) (node (node (lf 102814874558611) (lf 139104060407996) (lf 102814874558611) (lf 102814874558611)) (node (lf 417827) (lf 3539325) (lf 417827) (lf 417827)) (lf 1477224663142154248) (lf 1585320401323032608)) (node (node (lf 53330676293657) (lf 3490073) (lf 53330676293657) (lf 53330676293657)) (node (lf 101717107875993) (lf 123158187999296) (lf 101717107875993) (lf 101717107875993)) (lf 5436465227) (lf 130857387475110)) (node (node (lf 127005875314855) (lf 3162431) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244527) (lf 138554169589866) (lf 35738356244527) (lf 35738356244527)) (lf 14564368581) (lf 68727060930605))))) (node (node (node (node (node (lf 141841429446674) (lf 110016824868412175078228012) (lf 141841429446674) (lf 141841429446674)) (node (lf 819750800968704162) (lf 3375425) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 34638576148511) (lf 138555109113976) (lf 34638576148511) (lf 34638576148511)) (lf 990910679573102740)) (node (node (lf 30238650327059) (lf 141303419347177) (lf 30238650327059) (lf 30238650327059)) (node (lf 90673421238059478307651620) (lf 3514795) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1613893) (lf 68725987057693)) (node (node (lf 120409073901723) (lf 141304224686305) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959840803) (lf 105563317338136) (lf 3959840803) (lf 3959840803)) (lf 110514274869385) (lf 123710025179297)) (node (node (lf 123705863954589) (lf 3277083) (lf 123705863954589) (lf 123705863954589)) (node (lf 136902151184537) (lf 136352327729216) (lf 136902151184537) (lf 136902151184537)) (lf 6375989323) (lf 136905372803303))) (node (node (node (lf 147339658756124) (lf 139104127590573) (lf 147339658756124) (lf 147339658756124)) (node (lf 92919941079177) (lf 3375433) (lf 92919941079177) (lf 92919941079177)) (lf 860289795624386718) (lf 123709622509769)) (node (node (lf 819742003801809042) (lf 1007715) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7449485359) (lf 3391851) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 139103322218709)) (node (node (lf 10805813403) (lf 3227907) (lf 10805813403) (lf 10805813403)) (node (lf 1387141674337337364) (lf 109962437656616) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 8560262142083443753096) (lf 7181475939)) (node (node (lf 2886000675) (lf 3162407) (lf 2886000675) (lf 2886000675)) (node (lf 94905178115550791936065562) (lf 125358553464916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8781650092566125297862) (lf 9150666052579048063176))) (node (node (node (lf 3422724115) (lf 13503516619794991923246) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3211601) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389089) (lf 9150593986187843240136)) (node (node (lf 101715094462601) (lf 140754200232120) (lf 101715094462601) (lf 101715094462601)) (node (lf 16040452263) (lf 3539313) (lf 16040452263) (lf 16040452263)) (lf 47834057990211) (lf 53332690001999)) (node (node (lf 2080595991) (lf 3195149) (lf 2080595991) (lf 2080595991)) (node (lf 855785096552431766) (lf 117659958689846) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314768067) (lf 1603336999258325028)) (node (node (lf 10773348923201055662114) (lf 3457327) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4094124061) (lf 125358956118106) (lf 4094124061) (lf 4094124061)) (lf 132505178595529) (lf 109412288176133265261609002))) (node (node (node (lf 1946361877) (lf 62129856716849) (lf 1946361877) (lf 1946361877)) (node (lf 129204361715875) (lf 3391835) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 14698504347)) (node (node (lf 50031738724379) (lf 1711436586065690684) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 3187075) (lf 132503030849705) (lf 132503030849705)) (lf 1035941177416278210) (lf 1008928926440472734)) (node (node (lf 14966841503) (lf 3195157) (lf 14966841503) (lf 14966841503)) (node (lf 3825541145) (lf 125356808634426) (lf 3825541145) (lf 3825541145)) (lf 13758980293) (lf 1612349146651181126)) (node (node (lf 56628003266595) (lf 3506487) (lf 56628003266595) (lf 56628003266595)) (node (lf 139100906021021) (lf 131956697071716) (lf 139100906021021) (lf 139100906021021)) (lf 1761427) (lf 62129722712141)))) (node (node (node (node (lf 1122313) (lf 132507057873069) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3506497) (lf 1384489) (lf 1384489)) (lf 11732412989545260630046) (lf 1540282755446259734)) (node (node (lf 10256632915856673923090) (lf 141303419347121) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15906218155) (lf 3391845) (lf 15906218155) (lf 15906218155)) (lf 55530505150531) (lf 105181121531399715726917660)) (node (node (lf 981886983818403986) (lf 141303956250817) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825623061) (lf 119856968712216) (lf 3825623061) (lf 3825623061)) (lf 128106595147913) (lf 123709890896033)) (node (node (lf 106113677893785) (lf 3178785) (lf 106113677893785) (lf 106113677893785)) (node (lf 1116994424628641944) (lf 117661166649416) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 7449862223) (lf 136904835915945))) (node (node (node (lf 13691617436) (lf 9298240007368015970476) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160359) (lf 3490121) (lf 128105521160359) (lf 128105521160359)) (lf 35738356162593) (lf 119311441666201)) (node (node (lf 1253401) (lf 2039929) (lf 1253401) (lf 1253401)) (node (lf 4228243495) (lf 3309933) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 34638307581975) (lf 123156577386536) (lf 34638307581975) (lf 34638307581975)) (lf 58829979639883) (lf 6913024067)) (node (node (lf 11208532131) (lf 3375401) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 136353669906516) (lf 105015911211163) (lf 105015911211163)) (lf 62127843434569) (lf 9150666052579047833768))) (node (node (node (lf 10134659219) (lf 132507192058063) (lf 10134659219) (lf 10134659219)) (node (lf 58827831894059) (lf 3391829) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744801) (lf 12765696389844770185290)) (node (node (lf 101715631349909) (lf 8389615707) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416622121) (lf 3473779) (lf 35737416622121) (lf 35737416622121)) (lf 12027664488512367419458) (lf 12913153249393756454942)) (node (node (lf 6375596055) (lf 3326221) (lf 6375596055) (lf 6375596055)) (node (lf 3825655849) (lf 126456051843126) (lf 3825655849) (lf 3825655849)) (lf 5436448843) (lf 130307766132901)) (node (node (lf 125905692598437) (lf 3244337) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575917) (lf 136354072559706) (lf 4362575917) (lf 4362575917)) (lf 132506252353741) (lf 109412288176132714901618730))) (node (node (node (lf 10182981046451145187346) (lf 13577312605488510795824) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1053937981860438178) (lf 3277149) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 53332555817037)) (node (node (lf 50031738707987) (lf 141304224653533) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 3342715) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453701) (lf 53332690051105)) (node (node (lf 53328528793629) (lf 3211543) (lf 53328528793629) (lf 53328528793629)) (node (lf 66524816023593) (lf 136351925076026) (lf 66524816023593) (lf 66524816023593)) (lf 14832771277) (lf 131407277777063)) (node (node (lf 10847144907794660253730) (lf 3391803) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1135012671898730668) (lf 128658296356966) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1744981) (lf 59930565189677)))) (node (node (node (node (lf 145140367032329) (lf 139104127639757) (lf 145140367032329) (lf 145140367032329)) (node (lf 89462576903014139050622984) (lf 3490115) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691372719) (lf 14564384967)) (node (node (lf 100615582834835) (lf 132506789224625) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992677) (lf 3539301) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 139103322218715)) (node (node (lf 6241361947) (lf 1157563659344281792) (lf 6241361947) (lf 6241361947)) (node (lf 4094107685) (lf 128653061865496) (lf 4094107685) (lf 4094107685)) (lf 128106595131529) (lf 141302345375905)) (node (node (lf 864779649745649816) (lf 3293473) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 34638710399003) (lf 126457259802696) (lf 34638710399003) (lf 34638710399003)) (lf 14966989007) (lf 132506789388457))) (node (node (node (lf 148439304618014) (lf 62129856929895) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160357) (lf 3244363) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779568160) (lf 123709622493337)) (node (node (lf 18143619751945) (lf 25233924152) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702699) (lf 3309935) (lf 11879702699) (lf 11879702699)) (lf 1026937276964839618) (lf 9298167940976811344028)) (node (node (lf 14832345237) (lf 3514795) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835849238) (lf 131952670539816) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12175328519692063703115) (lf 106993846205060452603936802)) (node (node (lf 1351717) (lf 3506473) (lf 1351717) (lf 1351717)) (node (lf 103366643761306) (lf 125358687682646) (lf 103366643761306) (lf 103366643761306)) (lf 62128917192781) (lf 67627415085163))) (node (node (node (lf 1237139) (lf 1080995317913796814) (lf 1237139) (lf 1237139)) (node (lf 10994736881380318609451) (lf 3539285) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728433) (lf 12765696389844702937114)) (node (node (lf 6789122479188201341064) (lf 8255135803) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695672361) (lf 3375481) (lf 62125695672361) (lf 62125695672361)) (lf 127007083520195) (lf 123710025195727)) (node (node (lf 10805829783) (lf 3260687) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (lf 5436448837) (lf 129757943210148)) (node (node (lf 1368103) (lf 3424565) (lf 1368103) (lf 1368103)) (node (lf 68723839311901) (lf 126458870415456) (lf 68723839311901) (lf 68723839311901)) (lf 1080987069898670284) (lf 131407411765419))) (node (node (node (lf 117108525703317) (lf 132507192107241) (lf 117108525703317) (lf 117108525703317)) (node (lf 3020251173) (lf 3277151) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 68725718605909)) (node (node (lf 87421711769747) (lf 140754468831452) (lf 87421711769747) (lf 87421711769747)) (node (lf 1080969475564880044) (lf 3441021) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1477224663142154308) (lf 1585320401457348640)) (node (node (lf 35736342732825) (lf 3408153) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719529) (lf 116561118134336) (lf 106115288719529) (lf 106115288719529)) (lf 15906611405) (lf 130857454854310)) (node (node (lf 127004935774371) (lf 3178813) (lf 127004935774371) (lf 127004935774371)) (node (lf 1135012671898615964) (lf 1884262) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 186922681532436) (lf 62129722662989)))) (node (node (node (node (lf 13423149193) (lf 132507057823917) (lf 13423149193) (lf 13423149193)) (node (lf 10920724719606218145800) (lf 3162439) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 864796144299327662) (lf 14430036119)) (node (node (lf 118209782161559) (lf 8892402629997261095088) (lf 118209782161559) (lf 118209782161559)) (node (lf 1433647) (lf 3457383) (lf 1433647) (lf 1433647)) (lf 11953940565911115702338) (lf 121510733455517)) (node (node (lf 4093878293) (lf 3162371) (lf 4093878293) (lf 4093878293)) (node (lf 1387141674337452068) (lf 1245208) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 7969930299079227113608) (lf 9445746397716005126304)) (node (node (lf 2617548835) (lf 3178789) (lf 2617548835) (lf 2617548835)) (node (lf 94902964506261946789871642) (lf 1638472) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040714443) (lf 136905372803273))) (node (node (node (lf 13825851550) (lf 62129856897071) (lf 13825851550) (lf 13825851550)) (node (lf 6789194545579406164104) (lf 3490125) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 136904298930377)) (node (node (lf 10330428900450345582600) (lf 141303956054201) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11745452199) (lf 3441009) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 1826911)) (node (node (lf 2214846491) (lf 3211529) (lf 2214846491) (lf 2214846491)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (lf 129206375243971) (lf 55531981545509)) (node (node (lf 3020234789) (lf 3244331) (lf 3020234789) (lf 3020234789)) (node (lf 35738222026797) (lf 136353804124246) (lf 35738222026797) (lf 35738222026797)) (lf 12396716473473078771788) (lf 61030076801099))) (node (node (node (lf 46730922074131) (lf 1076488969238724782) (lf 46730922074131) (lf 46730922074131)) (node (lf 102815948431523) (lf 3473751) (lf 102815948431523) (lf 102815948431523)) (lf 141300197630113) (lf 14832853147)) (node (node (lf 7969822190145161576584) (lf 68727732019261) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124826914795126824) (lf 3473785) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127007486173379) (lf 122610245099727)) (node (node (lf 12819095707) (lf 3424531) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136281) (lf 116560715481146) (lf 66524279136281) (lf 66524279136281)) (lf 7315497029) (lf 1892455)) (node (node (lf 30239724216359) (lf 3359031) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557187757) (lf 138553498501216) (lf 106115557187757) (lf 106115557187757)) (lf 1745091) (lf 130857655943338))) (node (node (node (lf 1237015) (lf 141303419363561) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 3408225) (lf 7315267629) (lf 7315267629)) (lf 1614019) (lf 53332555767885)) (node (node (lf 120407060603027) (lf 1153060608667254972) (lf 120407060603027) (lf 120407060603027)) (node (lf 417811) (lf 3383707) (lf 417811) (lf 417811)) (lf 1477224663142137864) (lf 123710025212121)) (node (node (lf 10625612834976808796184) (lf 3522841) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 136901614297257) (lf 125357211287616) (lf 136901614297257) (lf 136901614297257)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 100617059360931) (lf 3211583) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356244511) (lf 1917034) (lf 35738356244511) (lf 35738356244511)) (lf 14564368533) (lf 68726792429645))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bac4914e0f82f6254e4a980369c1b02143094e0b850209ec21e4e09810a0cd2703c2f9066515563e787c70aaa14ca702c175080610ea701c0670641380603585f69bff2a6449d8ad7116137f61de84369bf70d946fcc2fb077a0c7a6fbc1b70fc232426fac66d0be537ce0fe83489be325140134def8d7e1c7a6f6c3d306ca37ae6e988e89843308456d4de980d617d26f3c4970e85379624b8d8d0e85378e1b588b49bc30bfc4904ddf87f20ec261fccd50e8524864908c3e9bbb13143064ddb984229426eccdd515c1375e57d8dd599b217d26e9cd1115ed24c64988af29ba30f4c4744dcf80d60c826e6c74318422a426e5c4970e862a4c2f9424d849a0944329864f01ce03bc6e4c5310a5a30da6e3ccc90e8928ce5738a3287e311f42b384b687df0fc401483ee99ef24246e28cdf104233da6e2c8fb11f21ac469d4d3d8b9e34f26e1c3771b8307f41234cdf87d6337a6dfc5710ada1d526dec5e30bb61aea6ddc85104021dda6dcc377068136de6db86ab104a23da6dbccfd11ee23e43568cde9b6b31cc2a44d8189c636026d9c577005e1ab44184db18ae612c26d7c0a5007d36b66d68b930c522e3a6d6c62d0c7e2ed26d5c573096d36a642888a29b4b368441288271b49369e6d0882310423696628802f1b470fac47d4da191ee23e41f48c509b3f0d9c00880be9b3b2f0c3128bb29b370be45ac4d9982ae058c2334c518d4631426cbc59f0b26228a6cac6410e41364e26d87749adb0ba421349d59ada2752641c8511905347609985771a39364617884629b1f0d9445a4d8d98e222c26c5c8a5057a226a498c9311b132b644584d8783ea0d126c2cd0f116128b65618a2c9b071b6c26c86209b03213c3ba4d7f8fc21d526bec203068935ee36086f69af3332c56c4d77852e00ba6bac1d70eed35ce3b58d7183ae0d126b7c93b14b218326b6caf5136135ae57f8a8c94bb2b7452e4d6983c608726b3cc550c19359657f8a589ac70b6c1104d61992a2a326afc16b01bd28064ab8ab5140135762e185789ab71cb46acc4c50ecd355e4b68ae7131d29ce5738a729aab0b94230495b94f624be01b892f12b5354e1e483a29aa316e437d4d4f95322bfc5134d4d8d82194a693cd270bf5293e5278af514fd352e23d84e69a930be41914d4782120ee26a2c81d005d26e649c89b893672b744d94d439a7223a26a0c4ad0ea934fe41088a49a7b20744524d3b9042347269ccc1f13ad34de60f8a509a6b1c943b34d338e4a1daa698c411068534be0fe87769a5b13743ba4d2b9a4225da694c2c5007d349e52886fd126724cc540493794aa23a449b8afa9a4b1e1c4614d239a4228224fbc9f707b9348657a89d49a3f28a4547caf5151d3476411802e9a370cc468ccc2f135d345e570897d950e25f268ac79f1185344e4ef8aff140d34464598d0f92662b6a4c0cae71301343656d8add1415260e57589829a170f8c1d94d098fea3242683c2f108d1341636b85450cd1340e56f8c6b0ed134061e188e8936b276410e8935926a26d267fc8ad13a62bfc5644cfd904e00ba67dc78f19f30e144624cf78d5e23da67acad919e72bd45794cf18c5233be48888c299db18944644ceb92622a6a64dcc9b043933a6672831e93bb24e44ee4ce7870a0bc41234ce399c6293a672c9d519c724c4670cad91169337e1f4802e99bb2b6457a89d50645336e2fb8cd9926e295266bc905118d33562fb8a9395262b0c5294cd38646334652a8ccf950e276a666ca2919972bd45274cc998c22762663c4a3001933163b38cc3992a2b5a660cc71116d32fe56d8add157d32f633888e89977130c3b34cb9945a2b0c56f49ab95aa26aa65bc905196b0dec46249ed927627b264dcc9b136932ce65689b699631e044614caf95c213ec656c937145d32ae40888f8995318e44614ca7899a18342c78766994b243c4624ca38dba1c82650c95514472b545114c9f8e5a22b264ec6cb099a183264dc93515be22da637cc6f13a9326648688c2992f0bec1e4831e992b2bfc54c4c93892e1d1a648c7250e8931ce2b48c72991f1d643ab8575103e00ba646c7590eae15d42584c8b8b463202644c26b0fbd321e39387e30f8d32160fb878f0ef5320e427803e954b2bfc5524c81859200fa63fc56b051e00ba63ec1d7036931ee41b8bd698f30d3445382db03c6070c3b48c7784322a6463acaff135d31ce2b588f698e32a3c637caf515b131a6046808b18d131b64f28c6b95862a7a634c1e903d63096612800698cf016c2fa4c65836e1d6a631c4150765318649a8a9298bf02141994c5d892e17ca62dc1e30661315662a8a5898b313145c94c57926227541904925924a0194491800698ab24ec5264c538eb61d543cd81d0986b001c0e28c3498a31a840174c4f87ce30aa626c3e707ca00ba625c7db0fbe0a6c2b5802e98930b140da4c4783ae06dc0da495392a631160138947924a251a621c8370ed131064908065187f247c0034c3d8a8e1f7261dc065187301b461bc007186b009c48f8ae7128930ce1988c3195ae30be57f89de985b25445738a449857206440b802e98531fd4613c3d311cd309601b892315d6254a611c953006d30864728c1f92662bda60ecac915fe2b5a60dc47d0fb130661be80de982f179460ac5e70019304e0fb877a982307f43bd4c0f86b222d2606c3651681) (ReplayFast.packedGroup 6 0x3f261b58e649b4f24246d34f098e4a3c22709c3631c253f1e41b8d5a9ecf0e247b344218f0610827e2c79b19f13d561c48f549f870de47834e718f3239c27b1c28b1ec53f064828f689ddb159c7764fbf8f36232248fc7250e5e1cc400381c7123e2b9c4cf4fbd85120bda7ddc17d06c610da7dcc1390d7a3ede01683f69f6b006406f4fb38a8a1f7268ecd1d08d53ec61f18e369f5f138c3be4c9f8e3e1c640ca864a95972bd45658c9e9f5b202c47c4fab831e11aa7d4c5a50b2e228a7d3c89d0b3222927d2c54510a61f627d1c35118bd3e5e7cb88b49f431afc38d4f9f803203827cec1d71f3712ec3bd4f99839e00ba4ebcadd13ad3cfe3aa8f3f0ead2a9e57a8aa69f2f2bcc56c4f9582c20eca68ec8f91a3a23ea7c9c80d101e00ba7c8c263076125464a880368a7714ec3ec4f8f851e09ba24fc4fd09fe11b424f4f8d8d0e3e2e1ed88e89f130acc15883309f0f019c1ed83209f0b04841904f8383620ec24a6c02714f22532081c10300193e064668f7f8fca239a7bec67117453dee38988a49ef322742b888a295832b045618a829eef056c2344f7599e6296a7b9c19308cd280650080369247248c0034f7180fe12ec3104f6f85ba251e01389471399286e56a8a1a9edb0a9415183309ed709a41d84f6987c623e27b3c7a50c8a232a7b2c051025201f27b1c1b103a53d8600c80d69ebf19ac47e4f5d8b0621d27adc4bb0a493d660d983b09eaf1bcc43a4f558032191406f4f53919e3d4633888e49e9f02145854af395ea2bcc4734f4d83d21cc43b44f4b8b961c6a7a4c83d107e00dc500840a985b30b401b4f4784d60ec27a2c155024e06627a1c16b0df53d060c6810702d13cfe0e58cc69e7b1e6c4624f3b8776239a741c7f51e692a667418a98953f2b0c41a8a9f0ed93ce648985d111453cde40687d89e6b21b44738f3399e62af2798c4ab0ea93cbe1dc83b10256312a796c03712a224f26a2c8110fb520ae40f8d44905320a4016882a9e570b7401b89511395287e5738a1e9e531d143a5872909353c9e0fe83409e4b080c1a44f23805600a4416442189b61dea20fc4210072107a790caf715021a1c474811b0ded39361d883b7083a393278fc4e50b2a168c44f4f1d883a322a78dc8a919d13c6635886af005d3c5e35586ad005d3c5636386fb1e2715fc3064f1188aa110c1a04f0f805600b41f64f0d82ce108a785c5b9106e1f944354f099166330c3b54f078832026c1a14f058ae2174a781c7251b953c061aa8eff86023bf61fd83309df72b2c4564ef983961d5a76ec1e31dba1d9a77bc62d1a293bd63c9875c9de70bec17c8b3e9de315bc4504eef83863bbc6b54e598cd212142a54bef8e4a1c9c5f74e1b9c36396452c495195ce2542777ccc9063d3bb623e854a9dd71d9c6b087429dd304d469d4ee7915a39643064ab395ce2aca772c037011e255c55a89729dc70bec18f4ee18be62a4c3a34edf80fe184a76ecc6d0661333624b84f7199a17ca76dc7f90e893b6646687eb11c93b5e16d88749dab1fd424b8ed391ca3b4669b85f294a32b745284e5b91ca307c3a24a9195ba2a424bccadd12f128be72d8a2e94572b7451549e9942627a2767c7250fea379a766c8350fb53b2e02a83b29d931314763c60d0ece3b166358a5e9d873adc5064ec183ee1dda75fc3f906813af63c087769d77393c45c4eb98976183275bcac315813ad62628eb38b7213da758c8b11af217ca667ce8d0c19295652a8ccf06413abe3f18eaa8bdb002400585ec9d5b1e544524eab8e4e1d12754c7850ea90cbe197876c9d4f0ccc634833092ab255401b4ea5898a184a662ccc511613a8e4988e9a9d431dfc3aa4e9f87f2118274ec6fd150b2a1c5424e9b919a1f944724e9999ea23b274bc7f50e853a560be8a591d273a3437b4e918fc21d5a747c8d1079223a2680c8d11a013a366b28a7c98eb22b410e8c751591308645987f518413a2e3928e229d1332545784e8791d2070c742cafd13ba0c7a741caff15753a0661088b29cff33cc53f4e7d91920dec48d4e7b906e1cb43b34933926639a273cc2f9063d39de3f088f89ad7070c64849df9ad6277a73ac7e10e8532866508036926724cc4584e7389ba1e3431685249ce318b44644e6f82fa1bda736c06b064539ae0f187689cd316e437a4ceb83c622b43b48ceb1595278e56e89e2953b2b7454e4e6783860c7c6648c929ccb01ac731cdd9116d39861b888b49cbf12ec6b74e5d94c2396e54389e69cb3296c57a8aca9caf131424b8e558c1a31542f94adb86e205f445a86f7126724cc56d4d679ace17d2729c1c3064d394616d821e9c9f359456b4e4d80b2043252cc0850c2124ee042893b14b21842724ce490641392e16d886c9c9335944e94e478bd6042a722c37f0689390e6c68c929c830eec47e4e3f9b1a1d124a2c0270a6628cc4a24e3d98e21d1260ec8ad183a22da71dc2030ef938e6101877a9c6f1a5c47d4a1199ca0c9a49cc939142138d634085f51a6e23aa719c3010665307e60f8a909c6316e44354e2f8b7221d2716c4c50ed538ae24a87429c530214713c3fb066538963f088fc9c47078c3b54e218e4e1fb424c87429c3f1e1c48088c492eb277c57f89749c3b23343f588e69c37235418088ac9c331c9c70bc7e30e85385630984f10175384e0bb80670171384600389a91247)) (q (ReplayFast.packedGroup 6 0x270c4e38a43138a3b9c53e89d3147a28fc4f089f10dea1bdc56986110ca6193c2bf854f02d605045c580e701de11cc81a824d07420eec1e2846508ce37c41a5837b059a25444908b591f1207644b0503d8e4e40f4358903517fe3c645698c2b13a623e4509828d0c9e14a43ee503985f640fc4e18a8d207140fe335903d181540161b38081200a3b8a81ec727206a2ffc5698361077a348447b8a09101610d481dc2db180929ae31e9024850f0bec80e8a6b1386271c521899d151a29f44e98a3d147e2b4c3088b8b050e40e681c8c0a850f2b4c0e182fb0ca6193c37b8397064a3b8c058834b069e0a1a81cc1c30cd640443a2503785f619cc3378df1078a0c94771804306ce01ba535cc0b0e4e29ac6908ad3206b2ffc8178b8a94d71c9c3958729203a296c53f860d0c22053453586f50afe2ffc8178b8b15a60ff44e98c231426248c0248652a06718e4818c78d118529ae335872717fe406c47b88fb17161f8440583bb06c2301416d8a6aa05f406c35886af185640b666f88f8a047290432990230c9d40ae1b482fb0cda22d456c8ad715c2332c5218d65150a183480c86f4a0530ef4545c2db1515409e24e80071439406623a857f0bea17cc03284ef0aae4062812c387118d40368068b72a0471834308901f028e290c07882fd1aaf249c4c2428781ce03b452d8a7f0dea1bdc0b5854f0afa05fc6ab898f1322183c232846914662544622847307760b3429a824f0fde0a1a810c3811189403680e900ca03f1c94395900ea03b235c5e9500da01a2eca80dc8f711f60fac615500da01a2fb280cc49d1432287c490873109a140365e98b3d1ffa2f0c8068be0a02f1d2c33590118fc223da806c2fb0cda404452d8a7f0c1a184437a86f70afe050480b834f06c20d9c6ab865314d2294480689c49aaf050407380ef02fe355c04750178afe070c80b87290e5640345268a5714262774329864f1dc6039c077854f2009403639587290e4a17cc2fa849700ca403280bc1c305f627144e388ad14d233644ee86530c9e17d45698ee301ce153c03583c5202b05fc809c92d1329404633682fb199634845208a430be617d456986530c9e1c94394872b0e4e125c24c806d00d60194076900f0c1a359453e86f50dee15f451cc17f0a6a28e44ca500f8b0a403626880071449402e17d8ccb1a42290c1918ee30e521cac0368065078a24846f890098cfe401e24c85f2a00b0f1461b50039306308a800c36506d22c927ffc36906a62c82569c3bd15a53ff65f08bc30d822f4a7fdc30106613fe65ee8671179d3fde2cb85a10a493fd61fd83c308693fce1358f2e9fe316dc2d889529fdf2d443f58b4c9fdb0dcc00882209fd72f843388bd29fd3056c0cc4fe785860b1c0da4fe584021df27f1c26b1f261f6a7f0cf930fb13f7e3c487749fbb233c4668bca9faf3f5c7edcbff0fd62fb27eccbff180a2fdc41b87c49faf2ffc7e98bec9fab2fbc3f587429fa71c9c3a14db79b6e2fe43f58be69fa32c7c5f08b3d173e3f3e2dc801109f93a2e5f68b3d17ee3a2c5ac46e580721b9a371c6e500761b8a7e6c87f110e1f627e5c8d116e53ef60b280a89eaf397419a4c7b98f62f6277dcefb16420d5c5804efb86da0d545814db78fca1fd45f24d0b95ca2d32543caf5150e2bfe1e488e695eb233c4688b6295df0bd414a8aed85121f6a575c3c911a21fd45728d3911cd2ba63ec8ac310652b9e5aa800d03660d02556c1b115592b960e18c96950f2a1c5b188cf11c92b7631c8ad58f1a2322569c2fb06c22b460e1831e959f0fec1aa8434959b18e4564c79911912b0e3ec828f0fbd2ad60be836d08792ab614581d095170c041fd835503c60cc4544cd1308692a1e5b2867116c529e60e08c9094d7282455e8f570879299e4858db694cb10446854a05856e3ef2013ca05004d001e5028006933328144cc49a5940a26924a1ca05128500de53c8036925729e4495499794f2265a4a5cab5129524b655a892c92532ad44944a39956a28e239bcad50e6d249e56a892693d72b544f549a195aa26824b8cad512e125a656a896892832b544a048d995d62362530caeb155928d65758a34937b2bac4de496795d6259a50bcae7142d27f657389fc93772b9c4dd49a795ce269a4b6cae712d9271656e89c4809b2b740264a4395ea3bea23ccaf508f1290657a8a6693df2bd44f749c395fe270a4c6caff1319257e57f895e929f2bfc4a74a1395fe29920a9ca1302a52566509895893eb284c4fa497f942625fa2b1ca870ac52626543898892bb2a1c4ae4125950e04924abca8712ad28fe5438a6a947b2a1c5304591958616424b1cac312c50a1e5618286835b2b0c0d648d995d2236250bcae511b1285657788d893932bb446c48ad95a622b24e3cad11159271656688ac93872b24456499d959e22b239bca890e6d266e54587368b23290c2c8498d948216422b1ca3f0ac5262e51e856288f3285423c4989942e11e215ac9c90569258e4e382b492c3271415a428793860a1a0d6c99d0359257e4cd81ac82a726340a9495d9316054a092c989024901364af804c92b3258c026495792c201324a7c95d009900de4ac80369297255c01b4027929e009a4a4c949004d24b64a58026800f24b4003492b9256001a494c929000d249e4938006849b23541264e5b8fea396a775c7251dd5) (ReplayFast.packedGroup 6 0x43260358fbb1a460c82863c2610fb543161de8175086d430e17d83c7218301b419050bf82b6119a85ec011043d42ee40490b4a17320543ad50b7802213fa85ac77f0ead42ce3fb85b710d542c60e18ce51dc542be0e1874aa15b42ac0d64691804e29c434850ab8bba2eca854cc2b11f106b60d68be0a14f1cbc836c73118493dc642487748a9f18c446341ad85f641b40d6901d167a302c5d98bd30cda153c6048369116a2b6456f8ae1199634845208a431d6e2a146f485f50be64284036806508e23dc436186c520162fb484f8dfb1dc60eec6558bff0e6a24a449089951be205fc2ab86fca13f121c0db81b90eb6248449387e11022206c6f8895517fe30142ab883b10d5402e0e1900a9ee311c432786f50aa215f46f88a3312421cd429a454f976619b459e82fb213e2fb48148b1f06ce01ac6698de90a9e06dc5268a5314ae1afc4e18eb7145a25fc4ee832107760ef45c58f710c5a2e7c0088d9f02d61bc485385e51919429e46087810f2613f42358bf7180a1d8416688729ee32c7c59e88c30f321e4c5cf8c0500223f447b880baa05318c446188c70f021e4c1c0838717ee40a4602454f8cda0bec6698de9037206fc5268ccb1426270c53f86530c9e1bd407380ef08ee153c61b509f85f6070c84f8b1f0c62230c463834b07020e1c5ac8b8b07f62b4c1de89d31a42270c5048725086a42965fb82db0f0e3012851c6830cfe3112850c36920eb0bec83a4c15835e305284fc36719a701ac6698de8a13b121c3c08758a13719fc8415099813e036a84bc805004e2ac284ac6251185424e3cf8c04a1232ad45678b1f07022d62277c4ef0de9423e3998a42a11b05fc37e508b83c20774612508992a22862843c1b71bf5421633790838b661bd2840c16b08cd41fe0db8756a0fb1d643aa829903a141ee6df85d2a0f30b6c21a5077813e0d0a83ac3c520e706fc18f50718442087c0cf81f0a0df287c50c506d8bb606b2835c2db156936d64088db520573c6447b502996b240a45c54db5904e23e414b828d0eb61f6c3ee84a70b3e36d215aca331be1093619083bb11fd06b60d682b518161ce47fe901d049a30245f08b3d17862ecc8158bd2a0d3293c2f94e5f9cbe22d2833cd6f15ad397e72f8ad6849b3ff480e8be117862ecc5e9866d05f6417c8308bff049a1cb47738a43138612ec2628a5b14fe29345cf86110dea1bdc2fa85f30b5202c4243851d0c8a2c7a126c2fb17862ecc5f0866d118623141268b1f0c9201ac27685f5149a359450989c30c1a184432787330e6a0204807424d86960bec1c0838716b22e2c1fd83bd049a29444eb85f320c63b8a126c9f114d209341d050658bee0c8c831c487036e1d62830c81111ee23e43aa85731c3704e435a499b925225ca2c8c2070ac7002c0d78c8c856b06b44cd8c0b1ffa40745f08b3d17862f4c17d905f056a2fdc2b18bff0e5a3b9c2628ca9173d158e408875711ee23e414b8f18856b0bec82f859117160d841de88c30c7a18e458f8b9f02fa004470d8bff20c225e44eb8a5d138a02f46cf8ee30c1a1ccc39a80830102019c0db81bf0976130449189210eb21d5c6f8904f0ef6308c24387e10cde14b42d9883503ae0ff4167824f0ac60ad2830c17d077a282c5408fbb156a1bdc37d83fd07fe0b54339866f0b5a254a70dc8110eaa181447b4591885232d481a8b590b222fdc3968e1b163e18f482a4591996a2d641a782fb118629ac31c8b1f173e004452c8e1b010a297c53187330e6a25fc4f480bd01760ccc19a817300ba10140eb8590a0bf1e4c3c08799180a2fdc5cf84c50c1a3b9c6b2872d14fa2ffc73488110cd623da82ec7930ead416e3cc88c2a0b30b6c1b08434a0af1e043cc8b96a0ab0e1c4654591924e1ddc3bd8955106a12ec29785ad0b21414e2d184e4a09f1e043ba499b835a302c39c8ffd203a0bec6048be1167a2f0c5e98369116a2b6456f8ad715c234845208a431d6e3594542860d0c2211d482783bd1bf60c840db81b9008624ac829904d17fe266c40884c50eb612b45cf50538eae1d643f0881b095a3014828cb9f05b638ba827c2fb167a0da45f088b515b2290c56b8d650c1a11d43088ae1150a2b7c75b8a411a422e2c81a902f0e5a1cd48268cf7206f30145fb84bb0bde1dd43bd82c710b615ec2ef8a250082022c006820316b128960038921144a25942688e690ce619bc81b81bf1be1412623a858d0f7e41240a38656a09b1cb45fb84750efe1e0c6028b9f098239a42dc86730cde1bec0a0904910d621cc3f482d112a5412639a87bf1076195c4aa80ef124d06b60d68beca01b0b4443941ad872640340d68c0b203a412417d89c315ae302459e904b86d222d2824c72718122cf481a904795a631bc6c741ad9ffa06b45e1504581621bda0d6c1ad17a5410e0378a3f925225aa143c787118906b680e8be1050e302c17d90431386271c4ce8ee7151a29f44e98a3d147e184459e81c315a640d4822866b1e32193c37b8653049a09cc29784730a5a050407380ef188a25244938c2303b206b2822cad31716070c5358b1f06ce3b8c1dd88ff0fc21d12821cb3d0e4e1cac39482fb07f240d45698361077a274c69089ed14120e8c1d0843501de0b3c16a8927137e0952820c63d207f0e04463503d80fe0d0a81cc0ef186d0a1e59e901d050e40e460582fb207a))) (q (q (ReplayFast.packedGroup 6 0x1bd47f88c050f26425452c8bc29cdf451c7378b8aa28f32d43cc879322872e7c7348c04a22f41045ac83fb14d62e2a51cc5db1ff915f67f58e8f15f62a145788a1315ee29445e98be105f60e4c7e59117069e0da41b08367138a2d646048b1f2286193c32980e701de03b423b86f70dea05fc2be898f14721cd4490514599e63a3a51cc5f30dee1bd42ab8a38a28743cc7fe4f7d8d023df28a0c4ad0eb10ad615a8534a27f0d3c1b4836716b230248208b1ea2334464855513d828e0124079513b829a050c05e44f98b5a130427c513982a21b1c61151378e4a1d1a89ac68d125a29ba899c1bf20ea09fc4ea8220a26328b427b512f9f1a34e47c3512d95f62a1437b50838d0a420a895c0430c2144a63c98cb4a24f0bbc45251258b5a1bea891c37b118d44863de8254a23f3b8c83a911d837230da88dc0490c21339667290a0a233193417d81ad07920e4c7e58be1167a1a047478af715e22bec5288a5d13da2a1488b834f06d20d841b38c0917162c7c2a78bc30be617d488789c508e201b44cb83a3074206ac493898501e61b2409f86f6932f265c0a881430ded265e2fa806d0be611c488782fb132e0aac1d380f3130a26044b88927131e023c395817f0c26406437e4997881a280c4cb803702fe3c5288bc6811d1e2bdc68789d714a20bec1e483931f9622d477190c320ea0c845728c09036e06e40328bed0be6271424384710eb224843cc8df1222b124c5cf511385f62bdc57889d7138a27b41d183a103561f0412a8021037e03cc888c0650649443e03285f4a21b31ac4ce510b8e4a399a884c58d0c19440e4a891031845441e47d88f9104e3142031c9511846428c73185f3093212446f88063124544163c48d2c80bf254461190a31cc601a402f91039be2123449151018e561ca449141ad97c206b460550ffa14637a287dc9db12fa33644ec8a2d00d6004424b8c5d1b3e1bcc27f50f7890e1d62856d04f09c2323281dc1b304d9266e20b803e8427022c49041ada15a0bec0d6821311aa2cf45ff899b163e0d9c03590f713b6348466c8a091bd219ac87888fb11ee2e2c1dd880b20762ad287bc32106460eec0e18cab17d9266e46a8bff167a229c4cd8c0921e22e2c1b090f117160ef405782fb072643dc276864520622fdc87d8bed03862b4c77789d913b61f84630893519b223dc3a3866b18a2126424882730bea01b40328df11292248487ec94103ba005410e50fb995620443cc88f70eae0a5c62850f7a1e217bc5cf8e6717da32ac4088f0f11ee31441468297187a12c43ad50f1a1a630ac6d0499b91aa2ffc59e8369116a2b64690899b17162b4c6fd8bed036e204447b875b0cd640a62438eb093372cf41b488b515b2348483a90c315c22a1456f8935151e2b5c05788d5114e0bec6d28bed038642c43a28c930e8e0c8c1dd839d093217c424880651be2009c4a48921156225044af8805002a076c1108b59059a21a41bc86fd02d611aa109c2fb167a084c1b090f71715084e59e82fb21e2084c58f806b21f62e2c3b1c3bd2191084e8788b3d133630242f782fb0c9a43dc5c583bd20522f0c1098b590ec63b8c0db90fd15a62fb287ecb59213e417c852c5e91919427e3c98781180a2a2c5fb505f8c8a416a3b1c3bd05f6274c4ed8d21185e27b466c8a0906660cc41d190c5086e10d404581db02260b5487680f2842740a45e183bd05f60e0446288c70c8a2e7c3b181c3037e2fb43c9905f0f02301436486c717ee0b6c2dc84c5086a084c5058a0d0e5e275c5158eb721860c8427b8065213d40a61de82fb205218c487988c317da231c5ac8ad313a634846178a09066242440f190a4a1f32e2c1fd8b58a1e32cf44cd8c0905f643c45e190f9163e01ac87d8b8b077a0ff41ff817d0642274c4ed8d211aca33645428a090bea3c5455a86830cfe254416a8df0a1f736948698da117da30ac0e18bff06461c9c67f50f9967a266c60490f117860bec87b8b8b077a0fec1fe83ff16b20e0446388c50c8a2e7c3b181c3037206fc5f6879320be1e0460286c717ee16e44aa8c23098a428c109872f124e019480bca550be9084e5218a29153613f4109876a8ec70ef417d8ee313b2274c4ed8c611d6e24d44e18cd90ec62fb424b901718b91d8e3c98781180a2fdc16d85b904321d8c43950f7967a36948698da117da1f8461581c317fe1c9c87ac9c3151a1d12878c2fb21e22e2c1de83fb16b243cc58f806b02fa0c844ed8d2112fa28246cf8ab5173e0b6c77b8c04a1e718c481f50f19b4a434c2a78da117da2c7c3f08c2b038601ac5ff83230e4e371a877cc610e89266e17d864d06d222d456c8ae3199634844f7900b1272430c83a8bed1b4a2e2c1de8dfb064206e403290ed1336431407983a293370da445a8ad91a420bec8058bed1b4a2e2c1de832100d601946fd81b920ea430c56b8d6507f60ff41ff85e321c22f0c36386110c1a023c263899aa1db26144c38927125a19fc24650eb89c600fa874c6ed09ed439e15382b10431438645a8ad919964382872c4711485438e4a88c231be2428c24c85faa1c325444aa8c231be2428c246892721bf0194731448d891a17ca86ec5f321b7121c3ad50d9892e1d2a86bc62d206143561c3837b1605434e3518da28a9f0e1c2a750d18c8a40c2867c86d10d60b447f850cd8e662712865ceb714a5) (ReplayFast.packedGroup 6 0xf1c2ee901d1aca17bc2ed89c317861ca4395912b20850e6659e8369180a22cc56c8ae1150a2b5c6b2842917c2177480e8bd3073229044a7916522e618421cccb3d0bba0da44598ad91a4242845708a8515be3adc5208ad717a640742148b3d17c2253c6b28c0505f645944e186110c1a11d4809866f073245541dd83212256447a1ccc47517fe1cd4396904d206d07c659e8c0906d230144598ad91a422b845428ad70bde2f8417d81f117da070c19185dd203a2f4c4a7805d1aca0bec30689c30c221ca43958725144907c65f08c09167a0da460288b315be28b456c8d2118160bec0d6839903e20eec4788c65063d07c65f08b3d180a30241b488b3015e006c56c8d2103e242845708c0b22be1a44076817312ba020c4a746918bde2b7c5168ae1150a2b646908e030e721eec5cf839905f61a4433586f50b6216dc0138a3b0f86253e2ed8bc28f872b8454286f50b52235c56b8d6515be3adc56c8a410c1a270c308864f097611d4290904d0a691a4656f8a2d11ae0e6456b8d651d6e2b645208d2105f645545ff908f0bb62f0c3068691138618440db8735200a41243f390ce8f7716e484280111292286c24f469191ae2b845428ad71aca2b7c75b8ad9148218344e18611209a1d621ccc487095a45e45cf41f1981206b448e8c05234607c21cac72517ed07c659e836911662b845428adf126a2b646908c0b17c20bec0d681f121620c7c1908bed036e016c1ca8933173e12b41cc8b1f0c76181c477875a873342841b48e030dee1bd40b980b71fe20abc1cbc2a5043d0e5659e836911662b6469082fb03e20c7c0dc90b117da0c848508ad71aca2b7c5168eb7148227bc2f78be122a60e541cb88d70cde25244a68969138201bc02289c3074e195c15587c304a90e5e2f78c0b22da1a442a6855919be46cc43543959a422cf41b4915305f60c8418f81b718162f84057805d22be235c337911f211e270c5ff872f08ea20443ab8bf70f063f420f8cb3d06d222cc56c8a4107320e5c0f885dd0ca62f4a0f8d13b078e0eec59e836911662b6469090a115be24d475b8a8f15ae17bc6058be10cd646d40f88bff22aa23f45f687e1038642cc8b4886b0e8a25242dc87291436126a0f8c395072e0e641e38aa705f646dc33791b1211e25244a089ab13861cd439687bb124e433c4358031080e05342dc81f1129e005418e821ca36f45b434885530f9546d689d839707320f1c1dd8b3d06d222cc56c8d2121422b5c6b28a41151e17bc5f082fb23662fb40e18323236a19bc4a4802712d228ec03780031386195c39385890a6946d68b686910aba42ba8d9c2b30cd6302c5f0915517fe20e48af866f188a308c0a685db235f18445e1513b878e2cf41b488b315b234848508ae1150a2b7c49a8eb717c244ec37b89330dea05cc5cf8ff105660abc15290cf04321f840db81c317da12b43ad513b97c20e5c1cc83c707762cf41b488b315b234848508ae1150a25f456b8adf1d6e29045478c0b0bde0bec335915f0cde25248c88a1b235e2fb40e1913b11fa1f8443585b91e5144ee2f78b3d17c20acc8d98c23028644ec37d801110c63ca28d9c5890cad46be3378949144619ac6b2915517fe423c8d791b113861cd43dd8927219e01740a6894ea363290432b51af906a0acc41b883917ee308c0a6913b00222e7c26891570c2a2f0a8afc5dd17a544868af8180835706ac89051118386444488051ad8c8a2b22889ccf313c10ab617d8af113da0e841568037129627044c39112a3571d5c3ad8799096146a669c8e8ea34f0d9c6e751a59a720c828d1c5db0bba3ff28d0c2d70ffa21b28cfc4770a6946767478e7f0de9466e6b28a26a2970d8c8a551998f1a34b28cbc09f0c62037a56ac64515a9465623a84d0a32716e437d916f02fd357e03f8d5ea3230d9c7019075188941661de9058a31f1bec842918d82e6254a8c5c5950bad462600f80e0a30f20243aa51858d02460e45a8cf51d1d46063ad917f955a1f728bed0a3202545ee27685b9003e191c6af86faa2f316e485b5177937609528bac77f10361d5a8b2c67322c945ce3358f1904e6404e37b86f5028205fc2db9012944b02c478a8a24a2e30ef47dd516f8b7239a408e86faa2db1584348516b8b6a1f9c435516986d242c48579167877638928b2c0e70ca5458e00884faa2c305fc8afc94b13294576102877ca2b707fc1a040518252014403c4c3183c622cc6188ffaa2b330ac47e515385f6454a8abc7831a59455640888fca2a70f1c7c25151a146308a8a7c1b906454536408875a9c070bec1e38e02a2970bec3b1405f80d60d9c17d8de319ca2b646658d21064606e402f5149802613f28a3cadf18d61db289fc24b0fb544be1b488b518de430a672c36919c942367f8908ca2330f2c47382790741445e2d684c109f939be4008a789473078c61988b28afb15942e9452b878605f421b41ad835a446459e857d176644fc59e83c91fd63a3c57889ed07263f2c17d911717a60e8c07380ef0afa2ecc57d8a8514262bdc68789e313ae2f84771907506422b940dc8bed116a302451c852b1cde2d6482283328a5701bc4b2896b124224b4295864ea22f2cf42be8bb3227e2cf42be8bb31fd63a3c57d8a8515ee343c52e89d717c20bec1c98fcb20ea2b945f688b5181228e488b8b1f225e39bc5ac8405080e)) (q (ReplayFast.packedGroup 6 0x13c48994215967a24145c58361077a3b8c0dc81b705f60c8402d907517c2024c4808c0523462ecc86191a700ca2c7c3488a0b1412281c5288a2b13de257410a8bff10221d5c45e909f0f322d6400f809f0c62037210aca5105f60c8403290c31dc606dc83a88d5219a08544e1911f0be61cb4243849320ae1d624aecbe121da3ff45e1864d0d921b1c079895d17fe20443ab875b0f321e042438b9f1d6a2fda4aec8d5042a0e8c1fe91028d232cf416d843d086a0e740a286ef0de20ff43228631173e2f0c3639139220631144918a53092612f48984093967a24145c58901180a0b6c1b083bd01262fb40e18ad313b2348449a8a0904322b3c848843503ae3afc5ac461592822522049cb3d120a2e2c4808c0505b60d841de809313b2274c6908eb71aca28245678ab5087a42445ac8b1f02d646b400f8b9f0b7221cc41a91971786183425d84c5209e2fda049cb3d120a2e2c1b083bd1dc606dc17d832100b6024c5d991a7163e240460282db0c2a2ffc4088757117622f43cc839d003e2e7c50780e10b722a147a14615967a0d8486183bd05f60c8477191a7163e06e40db806500b641d416d88d50c2a1a4453e8a071cd20e743228b9e8d2325744e18a810e5a29445fb909d0be5185646a8b3d06c20ef477181b905f60c84032805b234e2c7c86190750cfe08546f8911f140e1ccc1ce8a430c8a18c452d8b9f0d222f0a1cecb3d156a10f48488b1f02d603848d6801e81272cf44828b8b1202301416d8361077a024c4e98d211aca28245678ab5087a42445ac8b1f02d618f48d688c9003e2e7c3c080df17ee01fc04f8bc3098a1852049cb3d120a2e2c4808c0506c20ef477181b70126176c5e187570eb61e643c08487173e2fdc2dc84c50c1a07668cd84f6812724145c583bd05f62cf41b0832100b617bc4808c0505b61f844128811104e176c5ff802f178604440498a07156a10f48488b1f02d646b431e918881270ef417d83610642359489588d51dc606e416d89c30c1a1ccc39684bb223e24a45fb85b712d6413c0378835156a3b0c438405f98162cf45f082fb035a30241b480931766412c56c8adf15ae2b84672912f151e348449a8a8500be2fb40e190b120162b4c191839d114e2e2c035806519261d143a389090abe12442f88c05129224b44a08927132a00544af822103b221a484681f18dea051437e405f98162f8459e8c090126412c571893915b234846658bb319ca0da40d6805f03e224245c583bd1bf6319c5d981b710364372633c66d0dde428c5e9843707fa44e480241f19816024c02f873917c22cf4604904b15c22a1456b8adf145a3adc56c89ef1a42332c5d9912f19ca0bec0d6891d180a07c433588ef18ce235480e85f317fe314424390b9155a1f6c41a8c1b129a2abc40390cf0d9240162f18bc298cf443c6028c670e722ffc4e185f308e2121c3ad8aad0fb620d460d8949129a286c557849d100e38c260dc5b70abe21aa512c1b721b507c659e8c050d7e1ce48978ce518160bec0f888d5203a2ffc40891550776337c2a68541129a1f743ec8669155e092c41a80e3100e0e7c0a890ce83e32cf48978ce506d20bec0f88a2517fe306c032821518cf270c2f987350e661cb4243892717ee1d544a487832229306e7208320944b0da417d91550776337c18f83210a9a06dc032911f0eb6270c23a8487095617cc8748b9e83e310a46028b3d05f61f844088bff03e201ac032821513861cd43998923124e26444a485b70dfa05140bf4215944a1cd44e141f197fe301439c83230bee17d433f86ed2146252443588751442270c50d858f107620dc10a8733093a308c27e86c909a5017e5f08b3d1812412c56c8d2119962b5c5d981ad00be242440d8b8b03e219ac6fd81b721b907c64848b8b1bf606dc40d83931836235447e8bff1e1e07c260dcbb305f60da44848b8b077a0c84032912f19ca37ec0dc81b710360e4c47e8f0f03e22ffc51290dc83e31d6c3ab887f0f2a306c258405f97c22cf46048bb320962b5c56c8ccb1a422b7c75b8ae112fa2a1402f8c2f225e33941b482fb123a30140f88c670cda3f462f18bd298cf10a458f8e6920261bdc37a8b9f02d616dc317892d132a05fc0a1833316b20de404f8c6701b5257651286f50b6e257256dc7331385289633f895d9292270c3e1c733124d07c648e8429180a2f8459e8c091766412c56b8ad91996348456f8eb715c225f4542805f163e1ce46b2912f19ca0da417d8bc30c2201fc809917d0cd619fc4c8894903e22ffc40891550776337c22a831f22f606dc5cf84ab0eb507c650d8d650c220bec46a89c30e661cd44938065011217dc8c9849c80bf1ce48978ce505f601ac8d383bb077a17dc5c58909180a3f24335867f22aa25245ff8a1b11aa23f44e187e10e6612742dc8d9f10d605cc41c883b00bd024e8d18be1167a302460581ad03e224245c585ef012617742ed901d17a62f0c1de836905f6363c56c8ad7138634845208d651bf60c848b2860d037244ac23a90428f7705ec09086f68d2324841ccc4bd0c19024e1b483bd05f6378c56d817d15b22b5c5708ae31a4235944be8a85127237ec19086fb086e2ad402e855907f60ff41ff8215232202f44b78c231e2a024a0f8d1a318122cf41b488b315b2348456b81ad123a302c17d81f107322fb40e190b10646) (ReplayFast.packedGroup 6 0x17da928c5f10645493e42491048e77332c521873b0be5493619187410bf5492e0bc86fca493050c4a95247838638f671e88b2a48b1ca43958920a1f7070c87d8322a0eb125c83a8322a48718c4920c389118d48fe16d8218a47b1ca43958c36a4771314008806b13b2274c4ed8a2d1aca33644be84fd1bba17d46cf85a90d7e19ac0b592398e3e22ec38d4acf85b62b3a91bc9c7147a3832724c06b1c92296291ac1c305b6477c5058434a46737747468e68a463202c3ec522f8a46462c293522d82fa37a4915ca4f0ded48a624b81c31dc1489e3c684e4a44b1e944645223a21e07140de922180da487e24c8491186d48764e18af098ab296462a8de8a437056c0cd521990020f544765217838a3aaa90ac815102600ba909c1e30e5e0cd40458926a42300ac01488309d8b184c6a7cec50ed510be6a784fc866f078c04284c50022383452f8a63126a25fc4f4821f017a10bc19b520f8f3e149a906c4830b2a13aa905c4cb099a3092904c8f911ee1d5c09c8d76a40b0f941f39204a40f27a445652059e3200bc2ba88f6a40719b46f451f9852e47e2900c071001947fe0358a550bed47f623d84eaa3f7174439151f982560fda8fbc085163d315e62b89e0a3eb070c59e51f387660a341dc51f185f21c946b58eef03c62a341e98c95185e1da419a91ef866205347a44a8b87862a2a8f6c86b23d732fc45942a98552069c12951e985b621ca8f3c3d306c2070c8ef51e59c96478e5478abca19f1c9c8678eaea3c30ccc8e1840312a1477e54889d723bb1d148edc8ab063d165e35388f711f60a6c2cb802f0ae21c64391845323b3056c0cb4597826204d42cb51d78aa2126a8eac49723a7433c3a151d1826a00ba8e7c72b05fa271261ac1bd186947361ec880111cd472e39582fd1485471662291c4a3930f2433b9016a38f057405351c58b16054461151c386660abc19a51c1897a184a8dfc1fd06fe09128dec05d23770bfc19051b987a60d8c4eb8a91064e0c7c033805d11560bf43a287470ffe20042458c36a253243c89451b78f3a00642914c438e5a310a8dac74f0ea215e28d9c19501c142c61b490b0a36321243bb4d4b8b46352a8d0c6352245465e2578ea0a327173c391518d832a0de4070518985de119a8c2c2ef1141460e48388faa2fb01ac6f1917b98de0c8213bc1a104ee09528bcc1a5038d45ce75d86109d2306dc748516d922229aa8b4c97f14c543364889122924b433439a8924a2cb1fd4435514195e2284c327513b93ea2bf289cc0ef01ce01ba84cc379213144ce66c89c6a25f0b4c21a512d832a1c726e7c3631b9d165e48186a70c0e1c8c38e85970ada230c28985d4a22b1cbc5215111826243b614d83eca1d30eec77150dd8e3a1c8c2cb85d49d5f070c757507599a217da533ca670d5a368a80dd01b0d5a41d286dc6dd0db600fa867cc611339427e75b886aa13b070c10e4cfd904a33f2848c1410305423624984f6a0eb406c854905787d23c5a826c93d00294126110821d05460b82822c6970daa1c72821c5bb206f009c525500b89321fdc8574f438cea17ca761c5410ba935d634383cd11d133962dc8e6921061bec343918c98cf0b5c43a4a0f8796266e3fe88e6932f294452e8a850bea41143084971854e0ac410f495d8506239a2d9c66b1c810e761b6817d08750ab620c899a84371cc40ee8768842b11f42b384b2835b1e0c6a0405f835a0e4c17d8b3d00be3f2c1e4821518120e741a5836106ce2e2c4878c05055a2fb40e187f511ce2bdc57c8afb152226cc4eb8eb7150a35ac8578745064a2fdc394872b0b662ecc24b8499222201b40328b9f127e249c3c680151292468416b88351aea086a2d9cbe115ba024c5cf91a31cd10ab659e821518120e741b08b8b121e30141a78367163e0d2c8d6801f173e0ab42d98bb2855b2f842dc8b59163e085460483c907263f2c17d86811d1e467457b8af915e22bec5288a5d1d6e27b454286fd02d605148cb8ffd1786193436385f5138a01b44cb9161055a40322d9c3611716243c602834b06ce2c7c8d68b9f17c216e404991a323390e7659e8be1073a2fb42d98ae4873b2f841ce85b393ba2bf47478feb0d0242aa1cecb3d042a30245f0839d17661a047478af707922cf464b81b707263f2c52882fb0642019486185f3138a121c2388759223e1e6488a439da3462cf446d895d1716246c4308b3d042a302464b81b707920bec1908691173e17bc83a873907263f2c5f0839d0c7a367458f8f8700ba05f42d98685129a447c55784bd0c1a3b9c52d873319e6200c47345b3a25a3a3a1cec05b07922cf45f080931d1e467457d8afd0b6616b454289390f761bdc1ce8c4502ea0b3c611495d842a30244878c05042a302464b81b70d222e7c5f085b901264672348c799228108561b4918317c20da48c28bb3012717747f5405f967a2f840d68c0b00be24144808b8b180a0ef41b082db012608545f681c315a627646908eb7126a28241108219159e2ad421e9091086a003c1578b59163e05ac0bd86f1232e21d45e187f70ff2311489c421597c2024c59e89051716240460282db06c20ef410a89d913a6276c6908eb71aca33645048acf156a10f4848843516b22c7c0b5817b028a1bbc1fe91ad003e2e7c8cb8e2f17861b1c89c895512e2468c5d9910f0be6023c2498613188a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ff63fc8df0a7f7092412381af03a54fe624084e6a7ef202c47b4947928e0b7a9fac3d305f20c829f9c2b118454fc61eb93ef8d1623a29f6c689092617ca9f5c0e101be013c03e53e9870223229b1c2d326c54f9e3fe82d910d94f963aa875b046e1eba9f1c64f11ca14a43f087d8a7c31e0446253df884a06cc1dc53dd87aa1ff47cb53db80d60c9a9ecc3771e4d44262c79108a7af256c3674d6380220db46b153d5890e1d529e9c8e51aff121c6bf53d19a6e4ad29e7c1b704394f3646883c311cd4f2e2c0858f10d5494e9298e6c98231e1460853c986ce47fa9e3c72d1d9108be3be8775045e1ec29e2c7e11c954f0e3f18e3e90d321a437d53c184fe10d29dfc7e110ca23f41dd8434a77b0d241178342a77722c463887469bff37fc7e353b982120eda3f5c7eb0e8940de81b85bc9b9b1fd46e64ed38fca3b4a9dbc6811d353c2e7858681157a33cc74d53b58b72125c43591e30e854ece6b28ddca7630d3c77753af951e296a9d6ca4313c2317a9d5cf59040d453e17e914ea753038406f804f01594e9e29291fd0a4d4e96178889ca6fb1e149be53a38f424e861bf88c48f8b1f8c3e25375919a33cc66586810be6443c036937511d94b5e1a292d706854e7e13587dc957324bc55c4c498fa20a646248f2ea73b239447487fb079a37c29cdc3e1020204ea9ccc649272f006c290539585b622cc65f886ca7271f8c6f353918bd64e3e2f4800ca71b15dc09c802ea717049c0865389a70a1ab478b8d3b270f0f9447c538591f623dc1f38d3aa7072a444eb91db0e8d4e063c5908383f61dda715c7ff1c5516b684186f50dee16b408d8952a6ff242417888a4a6fb1e2c419537b8ba2244c39153798eee1dd426b820300194dde6908cf319960d946e883d3267e443c45488cd1e3623748609375850630d42af9373804e2ac440153718e7a476a9b7c8b318e238629b6c06d26d2293c2fa4fbd80ae3ef29b5c2f9069a0cc29b4c17b0d061bda906c341068a058c054407b8a4e4834291405380a601ea9b3c5151b614d9646b8a42a6c70b644a9531b838a4c6a9b0c46d0c1943fe035817d262202fc87f893f002d4d7e50c849ca6bb04e409683b4a3e30d3c8f85223a44617d284fd09f15bd4d6e93988b0a6b3241481753578ace15229aac29305ed4d4e1b8935182fa34329a7c12b02154d36353934b920e23da9a4c28b04d94d1e0978466a68b04cc0cc5343825a04329a0c35305f233a299fc3d311d930d624c849118694cf642487789313329c265853713114ce6392933303764cdc99c533b8c26162c30841bb992229e40dd5339a116308c10c827f18894cde0f090e70ed14cd60418611028a02e26f7c6111bde02e280dc90b20354cce0e081bb837630da998c5f703864cb42488323064e22ac17f92650e8a249c1428948a65f0ddc2088f26a65b06f417e8322a657021405c53298c7e230a993c63f20614c9645b8d799af217da991c06b19a94c863d088caa34324448d051a9a352325a98fc85524ad4c764538744a63747341ec8f1aa6330574054531782ba043298ac87b0e3d4c4e3c58d2e99ab125c66a9074a6230f3c0e28326a61f1314986c6c10c192806500840ea613020c984530b81da0ffc0a953098d9a1842983c2d503820862982c5d1241d4c0e1de82fb1ddd4c061ed8067064d4a7e94f8208a5ff0ae4234529f858e4a7a97ec46508c2225448a5075838641d44558c92a5f7122c3948746a5f316a429052f780fe35c297ac1d704894bce2e4889aa5e305f405c48dd91ba3ac2977c921002612fc27d52ed8d0237a2975c6c10c214ba634085f2a5cf241446251bf8f1e46fa972c72f25c71cc449352e18b4a1f6296fc2bb05ed4b7603592b4a5b70de404f8d30a5b30de405452d7858a082296ac2db07a63cd2969ccf314114b461bc819508c14b3e46688e8a59b063438d52cb935207b2963c2af258d4b260d4819f063d4b1e1518434a58b397430952c3860a290a4e7c9ab139d4b0637e85810b794afe24b85f6a57b1bf4434c869087937be0b58deea57719ac38c52b9919a2b2a95bc677119e23a295ac6770be94ace4868d24a5630b6c957c5b910e541ce1e79072a55b38440f752ab879e0c7c954c27b086925660328958a54f1a0474752a58c2a004a951c9a1038d4a865048cf31ba14a7e15f87daa53b0b24212529b85f20d34201808d066544760df911ca1830f448604d0d916a343421b4dfd869a0fec6fe52998f1e232294bc8d30e5a271a94ac3d300d61a0480b51258d8e4492949c2c30771385603591ff0642274c4ed8d6512fa385252ac06b14aa37a287dc06b21f54a46487879f119541d60e19074a51f4694473528d840e1df2945ca19127a0054035849aa5131ffc857855d11c94a1e02280f093370f644cd5285916a4a0e7278612a5030f7449689f89b2324246c8527f95c622d293ec68911c946ce32191b2a4f711bc299527993d20cd293bc08d0c2149d603591c8a4e7270c56b4d0383c60d7468188b299d720dc3968ceaa4e30af417a50c587fe43128bec36b22f949be21d811b086949b627a85faa4d7155c2ac85f2a4d3499421b811d24cf04642fa52658246047c2fa526385a63e2443652618d8239a292fc90b11f549761e48f96a4b707e420b8346a4b307141e7831ea4af09a43ed525599e61cec47252538e7e) (ReplayFast.packedGroup 6 0xbac099802ea11b49ac846554186f234c2a9fc78b26fd4a0e94188b0aa7b07f41a2553b8cee1952753c9e3138a1cbc753534387ca23e4147934300b20eda561c7df158640eaa9cc5eb0019348e21a8d23063d54de4878ef6aa6b0e041bf801a9f230f947c855338f4a18e41bf88c8aa6354c45838359160554c61b8835f1681476639191d90e3154be46a88d316c554b690681f5001941a6336849720d2522aa95c78d25cd54a62ef85e1095a0034a93c1cb0eb154964098781209e1ddca6781b30fbd0e7616d839caa472b4c3928cfea0a71ddc829877aa2ef0fec8bb552184ce00faa8fc72d183954763be87770f061392a8dc72d29f5546610181f50f5d545e449871caa2b0f841ef802eaa271e0c6c946018eb612bc3009511989a23f2a87c8fb11ee0f9c67e550d8a5a254aa85cc890fb6313c14d856b1065311e6238330a713241c9c4550988220d02a83c4c51dcd4f0614293c0a5530a049545505821a00bc0af83e52a07097c1d84cbd9096213401f4af58c9a2bd465e5343876e0ec40af9342aa030ec41d98263020200baa7fc1c519220a1418f54fd8f12213c26d87788d371a7c34d802ea9f70bec1b28c1c8fd71c9c3f554f9852e074aa7bc12b021953d61b191bca9e7248c62282fd20e553c664a8c2f1c4622ac19a54ef9696078c5eb517786b245daa76c71d0e4215bc2ea5177a2ee22caa75c5e7014d53a696993cc92cf259c4c854e78dea1eec81b54e58f1a148428e86450035538e61587daa9c30f9c1f283ab005e31442a08668a62b21e498a5461868a1deca3087769e673ccc4354f9582ce3e524fbc34f03c61c940e18747151a2a5c64a8c2f13722774a01876b06620cd499b8219063e0c8c2c6814d04fa10ac08f895113ed537e163820683b3076430954dd8d4a1aa401754dba722536660588cf17a5535e4538e3ca9ab1f743ec82c304d9534e0558168a9a324148785321870a243c99054cf8b3612042a454cd8f1e1ddaa65c0a3069153260e58fe6a8ff0574a3f54c78e3a223438d54c58efe1ddaa61c49709ed53063c18776a97f04041db54bd84c61f6aa5dc2c902ce00faa5cc7a328b552de0b39492a96b244c9d254b38b6a125427b54b19be2254417c9262a95f0654390517795c624e456b8c2f15b227bc67988d107860c0468093cd141e3fec1d183a10ac2045c3f28df1258e069c8bb52878caa193c0a59286a95b1e8c45254ab8e4e3072a54c2ef08d5529e66f88fea94b1f842d4889aa817502c11dc23b0035528e1c48f9e8afb164c2be54a18baa1c62a4fc28905e552760ba8ff0a93707dc1225499840a1ddaa4bc5a11a51525614b83b09893151c2a08101021200bc624800ca9271b5c01f549186f60d02a47c79f0ba218fc9488719070e0e1400d920f0a4a11ec6d5548d892e3bae2628eeaa9171b0437a4e27869a389aa44d21d11c9521e5b381c31645342e6858b20a90b0d341b08b20a90700a435e548196da1fd45b3547f80aa042a295c35707f614aa759c4971d6551f639287429efb3df45d286771789142e283850b0af151ee2c985650bad51e64699477a21a39eaa3ac1f906814bc6035836325e151ce00c80dca8e304d41fb546f86fe51b61dc81b3041151ae77388ad099a132c4f48ea6a8d3131424b85b928cf07646ee5465869a0be4042806b02fa317c4ba80b89bdf0be4042806b06a2317c4f089e7199625f451e85f50cd637ba62bcc5718bd518e29185250ada12daa30c1631915517e0e18cd2a8bb0064124545b8032091a9bac2c7007d485e7be88e4a3e30c749ba50fb8fea47c2856c36721f5392617c8e489fab1e0485648598f663f5242bc7ef242d04a6094802e8d6f215c01e88588d671acc01586b6a46b0d8491a4ed3919a3b4a92ec8d124b90cde1aa8336a3930bec8e4511991a244629e3c837278d49d617d9274a6070da49234e4986a23922856d15721591f1639387c4a52b0d84981519786c64a52839c36120e535d64688d74a01f20748cb4a0f91a2283a239c473201d407e23b901ea8b3234c8474aff91a22bfa9c9c72727254e064289380a4b70ddc92d51d788de475a0d5c279035540ee15f903aa7f3166c9fc534983624d228e3c055238d515e29185950a4d364e6c9803ea633015498c545587660d240ae8ecb0151514e3408ce2a8a307443ad544f85b634845048ab4a89b02e4a25c97f14ad51261c091aca88f0f8c47d54458d02334aa21cd211dc5338e67185f2a8830f4c73cc34d1cf150fe23f85db0961383e0ba8e0ea87b241447b543b8fe2254aa1cc36507a63c6c6e8543780220db41104079801201e24dac011136a39b28a8c83f22a1265e57b899715f550d646883c9251d50ce0358351064150c61e18acea85f13dc3768ddca85b0f4c7425279a4f22a8aa15c781119150a648790549e5b3cb4009542784d61f6aa12c8352805508e66585f2a84307d41a0541f801201f2719c3fb1c65507621b843d054a0b7aa0dc0691cc550660f6876aa82f0be419a5415892e1a046e64ab99572211aa09ce1103d94f0e39393c2a823157c940540f8c0e177c2594d19866a346410e4fa385f23e8aa06c01106da05f416d85b90df62a0454189b314563adc11090b70e8238baa05d20f23fa1492a04c4991d61501e13f82850879501649f8014a8071c943b4540183aa06d29ffc3810151)) (q (ReplayFast.packedGroup 6 0x121c25b83f12c3e578c016803f05921f647f296110f4a0752b12cfcb1815588e48988a0ac232f94b085621801612d425887510ace578eaf1961f82ce057c33455e3807e34a416081b4875f17741d755198f36354a716cbc317ee38b45cf4d5380be2dca227c2fb1aa50ebe1d7803d0076002c24395e30ea2546429c85450b2616748d584b10a2a1e5421196072bfe1c64227871aac3b35e4458561b81ba037c097807cac331cb43b4517197ae2da45c09171162958565d5872d1751340e41b872d1a0553bea778b2eac132eb47008b18aa33578c3a883af007a00ec0058009084e108cb0a9519235600ac08586690d7e1b7c36b943d0f321e4c6058c052c0b58245e15519875e578c01d803d084e108c3a884872c0a586436b85a50fb2546425595ff2c0f337c47e5519801612c4a8c9606ac3300ec0058009090e19a4085802b0256049c25885150a261c6c47e95b8ac2b1d4401e800b1f4a1e0c10184b12c0f06d40168270ac0b00ec1d7803d0846578c0058009090e1e546d384b10056042c33486d72b71578e1d7803d0076002c0048487096e0fc425a802b0a2a042c21384232bc619a436b85a50fb2448c4829606abdf57bc5d355e3875e00f401d83f10012002c25b802b0216108c24395e30cd21b5c2d287d92bfe23f422188f6abc70fc401e803b090e108c33486d71b4e56e21d7c5dd075d4d465f2874710b2070c59a4bef9ffe22ca1d7cbef00160ebc3cf879309690ebe5f7803d0076002c00483f9090e58543ca87510f2e12c401583af0dbe1b5cadc8da711fa23dc03e842507760ea40da833f06721c549a855dfa00222e29a8cc0917162f8458f900126a156e6604960518150ebe5f7961500161e5425885670ada1dfc3cb8751007a0fe424395e30bc619a4aef83af10fe06d410584112b721c7c0b596179812302c5c5900107a63432adccc09181656e45d9561597de002c24383f1096a4e7c3c496138f462f94b06560bac16302ab08c1b71812583e9dd8becac1b302459e8bed03864eeab05cc09167a2fb47ed930297df17745f750fba1f63012afccbeb17ea2cec5ab89f785f227daaeccc05181643ee59e8bed17ee43ec5ac4befabb2002c5f787990f0212c4afc85670d7e1b7c9cf93c7a78e2f0ab04cbe1173e2ecc5fb86812465568e5f884c517354f1e5cf8c0517fe4f1c5fb4befabb2002c1fc8487096e0fc425a856d273e145428b85050f1a1e9435b95fd0dae579c6058fc111fa0eec25a8c05167a2fb4ad1923517152f965f78be50e5a2f8ab03cc0b2bcf579cb015601919a2ffaaecc5dd090e57642ce86d7273e57ccaff55dbac023002aecd5db090e578cafc85150a0a144c3c195fd0a8a5764affcc0b2bfe5804b02c8b115b2332cb01cbe125d22ecab00cbfb175e57945ee55ff975a30045ed86811d6157f69cf95fb8d6e169aafcc5e30ea2002c25895df0ace4e7c33486b7075e1dbc0da55d98e321c6c22795d8abef2fe459b8be718021c9c98155db8bba576aafacad9151e3f5aaedc48707e24e7caed86d72bda57ce47e88f707c62472af6cc0b2bda3f5aaf8c1f50369576e1f8800b096a12dc016939f0cd2576c1d786b70f221dbca0055ef8d022f52af6cc6115be57ae4588c08abd31c9c9dd55e794a631847eb55e58d023b4aaf1d5e30a725442af1c669075623f2751c6811d45578617c8a38abbf1d4400584b10ace15b433485a7075e13a4aeec7710369576e2ee84b7096a15b428285a6abb314e400595d78bba12dc3cc9511122d57561f3802eaba71b640ac871aaba31444ae7c56d096138260f18e08ab9b15dc3ec4fe1805e15047f055cb82c605741dc55c9858a1092ae3c15d00aa02b2ae2c7e32b871c9c8e955c1898a13dc65689c687eb00ac01683f4ab7f03847df801eab7b070c1b0821ca95f244ca5755bba806330c45955b997c256e45ac81f5167a514e1b49452ab731a041a98ce2ab6f1e546a055b5880a101c61155b383c256c64218768a327244c8c954778e5a51daad7c7f51c7d56b617295ab882e11a2ad4c2f10f16091aad3c4972845569662883e90d461a5c5328411020e118c23383790331568e3f08bed07e212dc3ec856d17fe14943f19092ab4318dc58f4d958ba23652acfc309138555f60fb957cab3b1e14acdc1cb1919566675b8a2d10d635fc27b52a582f605f495255978bb62d12a4ed49d087547ae8f58e2ea0731e143bb40e781ce40e2acac36f20f1564e0a19120ab231f9496a558f9d5e1f8c8f2513b87922bfc89d83a2ab1b37c4ac5c98101e156261bc8346ab0f06dc8d4558581360d1a8e4c06b16b647245c4558387a610daac0c4e32aff106c20e803eaafb1e143bd557b814a10641a455798fea2392abbc7230db61752abac3772a7955ce20883b2aae307f41bb878b2adf51849ec556d85762282a5dc5a5297555ae42a8853007d55a6428803eaacf228c44d829505e555964d08948aac70b6c79a55618262065aaafc951127a005aaaec01b0a49556e123824505220bdaaacc02b025e175438d4d1786e6004445c8d170175555e3bb82051b25555614882f4aaa71654272555185e63c7aaa7c01f0c8e0372aa6c01f01bd1c5600f80dd01ae1c54323554b86a622daaa4c2b905e9551e2bb89052a8e119c099802f051e0ec2aa3c577052a00bcaa2c12d0765550e1c2846308ca) (ReplayFast.packedGroup 6 0x3ec01756fd8ac2447ab63c8d12d8d5bee1e98b5aadf353cc61156f7824e119ab7acadf18d6388ab79c4c51c45042e085802b024e12c428a85130e355bbe0ff8348adc73f9c9c85347826a4d1a07fc0ff001957b6035961c9e23597cb6f803e9b1b57b4b7196bb0bba17ac47b88fd096e12d425c83f1077600ac28a85172dde00ec01c800d2dca36343ec87dd0366247442e845508b23c443c8807d01c23bcc02f962aade358740908eb0addf177425b802d00560fc42f596e32d7636343ec87dd2dc25352b76c03f1fca0032b75c08b241545ee8bd88b2add32f0cb73cb5914b22c7ab71c4871b1a17742f58dab096e12d425c83f1005600b428a87d90fba5354b7096e32dcb1b64b6756e38bba56e2b70c10b2a42169433456df8fb20b0c3ee4e9786a60dac581439597da0e5474b56dd9762380458e56db839206d2b6cc34b08d15b5e01c885cadab3a3c5b64d8dabda121c6c656cf8cd21c6c0aa810a9c2f36dc70b5675922e1c7c0aa81969c2f576cb3a88b115b22a3c70b87432bdd524e36c9492abdb57b4b6796bb2da15b4e5b98c0917162d64458830107f62b644f7839eada317749fb83f11f995b3eaf684870bba36ac25b84b507e200b43ec87dd1f9a535442595212b721b64b5e56cd831a4deab65cad913de5b265b98c0b1f965b1e1e483a6ad8b54843ed56c384c21f72082c15d020a0d240d9800cabdb121c2ee8dab096e57b46d396c19e1e23f2b5fc341001a07fc01f4fd797da2ffc6058fd7183e3b62b5ec5150a261c627f7cb4d16a23fbc7e956bb8d3a36aab4ec6931b5530c65b88c0716762d5c5c4835d07f630c2b1bc3fb16fd0ebe2f483aeabff39a45ba44b38dae169a1d7d69d2bfe0ebc2b984b32c6e5aec3a8878123565ab434d56bb875e15ccb5cc5dd096d5a6620d803eac6f0ebc2b9969d2c6e1d44b4c4edd97ee2e7c6028b5917862ffc59e872d098a20dc17c8edcac6f0ebc2b9969d096619ac2439637096d12ce3c9879f09655ade2f1966cad6b1f945c256378d3a58dab59c2630fb95ac66718bb29d2f2fb46028e9718155a762ee969cac6f578cb1b56af8822589e5ac82f92c4d5a761d7866b090e5a72b56d62904c65aae3ed87dd0a8a2172b54ceb117655a9e9cf800cad4b105401f56a382c600fab50c26b00195a7e62883e5220d2fce5fd8b3917e630045c39687919a1f9441b92d4abff0ebc2b996870ea217a4aff96998bba46aaaffd5ff2d0e0ebc2b984870bba19746d887dd0f3a4e44130802f0d325a62b4ecbb31d6230229b3c60526cd5a6e7478c0aad3319acb304a3986ba28e2affc3af0cb257fab4bc9051b495a5659e91a7163d5a4e5f08bb3171648b458f56918d3200baaffc5e92bfd5a3e4748c0aad1b343caf555ff8bba57fab44ce9b16d557feb438751075e15cc33584871b624d9c8d585050a261e0c3ce87952bfe1a5cb30cc0900be3ac45af55ffabfe5982223c44708921c82b30c3f92cc159160da800cabff1adc2b984872bfe1a640179645082e106432e9688ad17596c47256898b4e00fab22c9170e42056421182c1057659127d9c2611f6600fa77dd0011df62e1a618cb7116ae2fd46038c3116755a1e2ee9686aadb0b24ab65185921e4612b3ad6891b1236dcb3a568997d2301c6e68c00ad0f59ec1d75685920a448ab41c9050a9d5a065d38eb117d159fe54a8c6119b22b7c45885f3175d59f618091d2acf717a46d5567986023072b1bd637181559de5d88eb1180d58de6db963711c959d65478cf311ca385ab38d65f2ce212c2b39cb7311660bec8bd5671805a5352b37cc092caa22cab36cc092cd72ffc5cf8c0517ee37fc5e1525d98122dcc6058b3d2cb60da492e4caf98122e7c59e8bf717862c7c2628de3002232bab34cbff18162ecc5cf8c0517ee3c2c5f04edd869e3b72b33cb7317fe301459e8bf716b20bec675513b85f644eab32cbef1811598e5b98c0b2cb62bfa751cc0b17fe2ecc6048c051d462f82b30cb7316b20c04b13565f8ace11f4258565da26617cab2dcbff0fca3012b2cc2fb077a0e8ab2bc3bd22f9347e68f90b6acab0d4c5ac5653809e0032b28c90f2245593e282964aac9b50d45b6564b88f61392b24c0550151591e1e99234ac8b0fbc14e564397da2ffc393960ca51b1e3c946564182120032b1fc1e3188530366068b55069a2e1a606c353181958f65ff8c051fae2f0c5fb8b9f151a32547e3563b97da2ecc5ff8b9f181630145f08727282936366048d8d1c3158e65b988d517fd38665f68bff1c3230121d7c3af2721576eaed8c06ac6f2bdc5488fd69c2f2fac5fe8e17180558d660f93cc9faf3f5c60544b98a2615b425c5633805600b41f9562d8a0a11ec25a561197da2d6459e8bf717163f6c17c834f07a63bbaae9c3d31f2d0ebe2ee83ae9b6f36dcb168bea875f0ebc00595d32c221d44b18803f020e059c3348eed0a8209ac25887db0f061e5442e5631858a58be13281b4ac5b2ff43f18c02aa6354c445955f59812302cafa95deac432cf46058bf717fe30145ac8fd703c62a3464a8c42abc7580460555d3875e58842898515090e58443a884ab0f321e54af18eed2c5200fcae99629007e58b420f96072b7158b620c891d11ee56e2b15cb6f16be45f4582562985920b043ed5627967a30241b48b3d17ee302451c8b58ac230ebcb1085050016))) (q (q (ReplayFast.packedGroup 6 0x36c4015802d287a0fb447e4fe98bba3fa296ccc0b15172dcc5fb8c05167a2e2c5458b589fd304143cc87810f261d441d791ab1b624b647f45367a4760f248d350c7917a0e048ec4fe98ada1e64b2f8db100561e4c3c086b72c4a1e643cd85e30bd6546427484b3218e4d9cb6796e51fd14d9e45d88c1047a5afa7f4d6bf2dde0e047de4fa1838646a26c6cb8107f62d3a34fc7f525291a4e5478abd10d90616601868117b504166c68105030a1a746d8879d0d2e354a0c2cd8d030a04143c185dd1b6106160828d8d030a1e543cb8db10d26354a34dcfcb11d10616604810526ce19ac6c683af090e58ac6d887af0d3e1a6c34989151f42553c17581850776302c7e58d99926223a20c2c18508c60e0c0cc8fe9007636642738620aa9f553c4584fa191622b6456f8cf3145a3ad47e588e92daa3e84b4d8b60ac5719ac24384ad2d51553e56c8cf31816514e7e5942e9e03078c780542f91d20f246e88b5a9f430f24b834eb597ea2f046018bdf1d6a2e72688c3c92df529b604d803e82172bdc8008d10820b363408287851aa63634082810b11ee23f47d088db121617743c2877f0776121c258854d18121bac3af864d16e630145d98b3d173e2e2c1b782db11623ac4b788adf15c61a3c49a893914da29c4aca8acf087a269c4cc83ff07fa41c40088180820b30246c6810b11ee23f4082942f095e337c48e87971aa550be7d0848717ee2e7c5f08f118bc62ecc4588ad71aca2b7c5168bc31d621314a174105820a363408588f711fa3e8448385e32cd50416a298fa51b1a1e143bf810b11ee23f47d083bb075e59d448e960707d20fac22a8567095e53540828f1100be002477983f300fa178caa7962aaceb23f41dd88f7121617747d2965f020a3c443ee86d9049619a407196d2a8a7363408588f711fa3e84b3a879728a559d647b88fd1f421ebc4838d529f430eec24385150a2612b43c1879d09561e5466f891d0bc6302480088b315c624e456b8d6515b234845d98b73180a2fdc59e8bc317164164b0e8ee305b60ffc1fe8065037210f4905816b1f421832b38cc0917fe2fdc59e8b9f16b22f0c396835d098a5bd445b50c796e62ffc5fb8b3d16b20c040f1872d218e2672b32c89708d1598636b871881830d040608348ac8b047421e4aef97fa2f649748baa82173634577877f0f2e042cb19cb7318122ffc6058bf7167a0bec1b492b919c132e64588cb9216d4b863f2886ca59b245c36a86690e3218acb3a4d03980a30245ff8bf7167a340c5ac525d8bd65bba02ac055001945de87c8b72a28f30245ff8bf711621cb456f90c798d638b27e6cb7116ca1a045af4aef82162bbc6c643f382ca0fca577d25d0f0a117e3ce96b687e70574334410b8bba042a1f7cc0917ee2e7c5e188b1098a451a085cd8d02161e54243965f096259c43ec87dd1f9a15b4425845f2a41042e6c683af07de0fcc08587830f0a3e942ee8aee9a0b215401f4aef890e597c25896711e221f643ee96c30ada49c41258aef1a0a2454233815b02aa19a2682c6d90cd2038c77996cb2cc92bbe48b845fab7208f636c866902aa1c7a085c10b28a5061697e823d08cd042e1f78d8d0ea20ebc3ce84ab08be042c48a818515dd30c6171829c95df17aca9c8c31007a15146828fb30fb21f74b70866905ea5bda0c2c03b007221745778467030a00bc86395388217117c2898515259a363425687510bd654e461885450dae042c3344c31aa42591222fcd8d07e61e74618917718110fce22f83f3075e1774082cfa52cbe59c478887dd1e4a04140b286689a0b1514970471586ca2e2a22fd45307e70fbc6c684870a2a144c25687830f3a1c545d98c0b18120fcc02f8b650d0259821f9c79d095a2ecc3c185130a2a0ebc24392cd08be1afc36a86d7178622c47588ad915ae5874b7886891a423594895860d0c2201fc1f9834b068e00fc0ff929e88bf144c28a84ab0ea25af438d819308be00bc14e826127211c56adc89170e321b545d98c0b17863024758868920021afc4588ad915ae34846b286110c1a5874b78804307e72dcc1e48b7317ee2cf4265911e87df36341f783f31a0a1e0c3c287151aa54d3e24395b88e2b3e9438a85ef2cca302c6048ad91ffe33cc7e583bb11d23bcc375864d269e27ce090917a8e2b0eec243965f09623c443ee802b0ada1b640c692cd049619a42f1871f0c96038ca3f84550e2a016cb198b6f180e2ebc5aa88d106020e9c2fb8cd913e558ce458961d15b22d7c5d88b4513de234418083a69a0b3414a29c5dd25b14d3e7e588e711d2158489a87fd05064d045a952d9acbe12c4b3887d90fba5b7c01580092dc200ec42e4d0587e6363428a851328a64b343a885eb269e3414b86517796e645dc60243f3ac660fccb855177971645dc5ac43f3922e363424384ad2b72144c28a96bd0e4604c41f9828d0cc61f721f7cd8d07de4b64a29c487095a1e745d9805f1812302c591945316c90fbe1f792d987ea5c2a6dcc7dd29aa06cc6dc43ef87de178c28a8513259a0ebc96c570dac8a548400656458fb64dd4b2252d98bd64d3c68296bf25b25bba966c6d925995c2e2ee84b0ae130e840a480f2ae0f2d745b28eb516d15c166758b00addf00fcb77800caa372354a8d427f90e609fc435570396162ca48358b76ae030e9c1d182ab04a95bfe3eb82610cd2) (ReplayFast.packedGroup 6 0x3a241d9810715dd3a261dd83f711ce448c57b8a911d12271260fc4870bba1c1457384b50f3e307c60595e30bd625140068db7096e00b43d281d5005601f428b85152c5a0fc425c8105075e22f448d8ea307e60d0cb104ea38bc62f942f58aef0776116447380e115ee02a454889c506863a2617c8fee983f17ac57385dd0e0a251425a879f001a1adc25b802d0f4a0754015962d07e212e408283af2d3612cc577803f07ee099448883b90cca5af2573c5dd0e0a17ac08287992cbe5a9c38285dd0ea246ac01585e3128a1e64b2f879b0bd604141d78ae71f8223dc45d88bd120601f400f8e8907e6586c60f4e89833656fc0548c1f86860cde5fb8b3d173e2f0c5ac8b8b066e2c7a573c7050bba1d448d5856d005a00ac2f189450f3213a4b2f879b0f2604141d7848715ce54e259ccc05167a2d6417c8cea95cf1adcaf185dd15ce59a2577c3b31eb21994afe962e95cf1774b4d84b3007e58bcb5d826503ae3d641dc83bb07ee1994488871f032a2b9c5d58b3516a22c5c1a78aee95cf3a2417c8ae7138e271466c8af72c123dfcb6e4ae785f258543968b33162a0d3c8ff49458f021e3425a47058bba121c38284b5128a2b9c59c96d12c252ce608285dd0e0a0fc42f596a7128a1c143d4810515ce1774b1683f1097217ac1d7800d2be61adcb4d84b32cfa00fc7b1823304520b2a577c2f923fd2b9e2ee870507e217ac08296a7075e0414382894515ce177425b802d096a1e8c0ea8515005658b41f884b9090e578ca9c8aef2d362ce2577cbe52d0259fc5df9351151a2a544e18cd915de0c4460f4bbf83862cea59cd62b07ee244cb3096ca95cf25142ee87052c5a0fc425c85eb020a0ebc24387a9001a5a9c35b8bbf2d3612cc01f967d04ca07cc11982ca928b177438284b7005a58b41f884b9096a04143c4879103aa251447e95f32d3617ac006921b2ce9251638285dd096e00b425a879103aa1e2428a962d07e212e42f58105075e121cb5385eb0bba36dcaf195f7001a5b84b3a8bbf0dae1c6c38c95db122e11741d8894516722fa45fd8ae71c2f0be486749458bba25145dfce172d0125162ee86d709661c6c38c876f122e11740ca83412dee2fba382c5eb001a1c14a81877f020a17745df85152cbe178c323969b09621534ae887510bd60ebc9cf964f0dae576c1d8824b1812578c5ff88b10af61934751894518153a8e2bd86eb0bc6193441a84b309762f0c56b8d650c2618340a78c050d9e20ec4ad494591622b7c75b8ad9154e33cc4a24caf8f8625524a2c94518091c162f5800d020a1d445df85150bba5744b2f85e30c8e32bc274969b096200b401583af273e3a8c3cb8705235e4b364898c9ea35f178c2ee86472d36192c1fb8f592c5e12cc43f871f018a0d24b384ea38bba597caeb8104995f178c274969b0bd64e248d74bbf8bd6003465795030bba1e0c258856d0056597c3c2877f0ea217ac2f18105075e121c9cf8ea32d364b34b2786d70e361c64aed816b032a11741d8970716722ebc5df8b1b15ce0d3c700806b289b0214a26570791625bde56c8ccb176657767008b1e928b3dfc74d87e5024621b43e387cb04fa1ccc4a24185830a2eb2aedd5db0cd2169c1d695dcabb71dbc2d281b5075a19a2751c5dd1d45540e2f5800d020a23f42ee8783096215b4b2f877f0ea217acaf9969b2c9e486e36b8669075a06d43b8876f096532be3a885eb2a0632bc90d800d020a1774b2f969b096215b4016802b0bc613a41d795db2c560fdc4898c9f0dae5b2ab15d69b07663d64332962f0e3221fc25955db8bba597c082969b096215b4aebc5e309d21ebcb3e86d72bf94d3e1e98f7ea43717749a78caf8bba540c258856d0bc613a4b2f87510bd6041465793892bb546be3d796a70d6e12ccb3e800c995f17ac00685e30bba041447e83e311ee17aca8184b1005601f42b6965f0ea2121caeb879710fe007cb15921b195e036403f91af15ae5bd6aef8c08a35f1afc6b291aeac57007c2f185dd0bd601f427486690b4e041cb5d819b015a03642f18caeabaf57cc08255038bba04142559511269e17ac0068795095604141d795030dae1b64b1555038a2604141d7871b0e32575c22c81932a055b9612f802ead7309ac1dc5503aa0600ba382c6d70e0a5b2aaedc7af2d4e0034b4d96b89c2f578caed8e1711621c9c56c8ccb15dd5b8601d8039020e216c1dc96d383661df2b67d31f007d307e42c8c1f1c395b2e01f962f1fce0ae445056bb807e07fcb17567fad021d1c9dd967f175e301c3408bdcad032facaf79680ad731adc259967cad37041c36c8668acfb58bc0f9803e9d132d3c5a98b5718863a247bf5563abc6302c5fb8c05167a2e2c5ff965b106e558ab27c5e30ea2593a966c751216a245c2f592cd0e3208f436b964fac9e59d2b17d62f007d59d6b7696e3007d59ae2f596a6ac5700fc132954f8cca0ee2a1ec7d92dbe2172082c1051fd250f4b5d88f711fa241478796b8a8ff0fcc05446e5807a1b92a1ec5dd2879081610283408d3f2cf434f8b8aa87b3fa408284b50f4a354c0828fe9096a1e343cf8515090e51fc866943ca8ff04147f484b50f1a1e7c28a84b700560fc425c8dab075e121ca1e90c706860fcca3f86690dae17acb5f543d97da2dcc6058bf7180a2d6439287f51f9659f27f4c5dd1fd204143cc87512356)) (q (ReplayFast.packedGroup 6 0x59de33487d5076d59ae08087e1181a22cc56c8adf15ae33cc6358d6529062fdc6058b9f1716309c63e86bf0bc61b7a63ec8a70cd2178ca6d87d518fa38b2a41c8b315b233cc335914798164cfc5c54c9f91ce302a2a9cc091816578c2d683930aa516b606588090f2e1e5440f8887111259ac64f85dd0b59327e2ee8c9f2ce2520a64fc5e3193e451ab35c7e12bc6302480088b315b2302c5c58cf3184d16b6af18bff0b5a2e7a44acbb308bf1a045f0425d973a2e343408b9281970414065825d0eb6117c44a85e91efe31448aa83e7005e1504b354f7f852e5ab4b7b9154912b1e5c43f8893955a1f6a22fd69f11ed0976449845f1812032c082875b17fe2fdc4498c05106e1cb459e8aad1a060da42f188b317862b6456f8d21154e3adc6358c430ece1334265825d2be6314414b91070762104448e425d86d206dc46d83930e72193434b85dd11ee23f45d9890b07760f9c1f28b8b1e360c9c01782db00da153443687e904b9224e0658797020a1d6c0db8aad181259dc0e681af18a223dc47e889310fe22541dd83e7268200bc5ac85790a7255fc7bf56778f2e04143ad8aad03a20a5c9dc938e9eff0ee416596768197032c7bf9391273e09ac7ec85410a8a1f6c0e6802f10ba0404b1496b89fb34e7c13581b50a8a1f6c163885c9eff0e4c06595e31812302c2a9cbff17ee301441b872d2cb636246798aa71d363dfc9a7899b1fb21f1c0918553129a27044e882a9188631ac54e8adf157e22cc436836905420b72b57c3df1eb212e2b3dc71f0a321c72065c1050f2e59ec0655691898a419ab3dd63724ae00fc083967b2d7230c43ad567b87f21074b134c31955a30c40e846bda6ba1af292bc84d24ad3daeb148f6aace31a54b4856498c5652baa4ad49503a158de2a2884b0fb1032e3ca8b9f0f2e2ffc06595e30bba16b2afec4c52b13419c45852fd882256222d6cc0917ee1afc4588ad71aca16b436fcddd178516b65fb8b3d0e5a2ecc60488b115be31acad98ae1150a2b646798c0b0d7e1b5436f86e117c200fc34088e911ca1bdc1dd87f302d616b40a1817502e62e2c58f841325fa0de4b134bf3882657f2065c5dd0f2a1e5c0658bf32907178c8a3cc0b17ee2ecc604967117c22cf48a38b9f17861a04208836903ae13149428fc900fe562458f495f85fa07744af45438a8600fa7f4c02d29052fce065886118162ecc6048be1171622c4340970e81972fcc3ca87970196178c96685cf0b9239640808fe9005d585e1a782f903c626d2a8bc62b032a545a065cbf30f2a1e5c2f1961707f2032ab0bd5e3181224c480095df15b22b7c56b8ae3199631ac6b2893917662fdc5ff8b3d228e2e7c6058bc31716585c9f8872d194e078461393ed1bba05144a893c11be1032eb38914703ae0d041a483910196030ca8b45059eb21412af0cbf51676301c5c48b5706de5782968c29707ed2fce34a8699005e1e5c5f985e31fd33fa41fc96ae9fd30bbc48995152e22119c968818d23e60ec4b24825f051614141a44bf398161e5c33595e32dea2bdc5f94c31852e0ed25f9cdd1171519665cf8be1255e3012082c5dd020a177408587832e310416b3d8104821704142b985dd021617a425b45138076055ca76450598620822085c10b0bd23fa21d7c65f23e509764a6802713822abc51d82a9100e14cc3e7410b8ea217740828573021617a48d5410bae2e1d442ee8659020a15cc1d7810b18a21a8c34b83e5220e247412e97150a0a144cb7b86b72c6e128c2f58bf2acef041c01f410b820a15cc1d7810b005e0404b65410bae2e196408283af2e36141428996f70d6e042cb1bc65d0b4d042e1d781052e2e5c6c25196f72bc61e7401485dd0ea215cc33584870bd659dc085825d17e700fc08396370019042e5f9810b2d695c6e2ee9719820a15ccb8a470f8e1e119ab5ac8e911ca2ffc1e996b4ae2f177408285730f2a5c562f484b0ae272ca40f18b44ae23244c177951508ce118c0ca838eae1f4ddc56c570d8b9212cab85c7251ab15c1e396876aadef5bdcb5956f59a1e5bd2b7bc66123e55b868ff8b10ada30a343ee56cb82720ecab5ecc0518db2fdc59e8bff17162d645b9963f18da3c02b5dd51507695ac65948bab174e563c5bb5681920a3682b3fc467117a1182b3acb5d164e2e5c5a18f0116e9598616182bf0ef930c615f8c30ac9f05d461151e7a3ce2bdab1dd6b11811196632c8104ac6f097c1dc41058bd20412b16c38128fd58ae486823cac43169442d5615abc658eab09cfd3215e2cd2b04c3b1056e118a12ed51504ba00baafec2e908cd541e5ca8bb72a0e2f8aafbc2f91ddd545ea8b871aabb758dc5b355d785d200fa49dcb5912762c7aa81c1c316514d461e98e66a4370214a0b4c3185720a7212ec25d186146be1d687dc9fdf0bcc4504ea383ea0d0411b81b49d1300fc68cc1070771307e36c803e95cf0d3c00880851a311c162d085a50ef9145eb178515840200fa25cc25f0369041608285dd0bd62b9c1f896a715ce177425b8705096a1e9428b851500560fc44a285eb0bc604141c983af090e12e446d8fc111ee22f44818e8907e6307a744c07d033603840548c1f86862fdc577cbed167a27dc5ac44b98bba1c144a28ae717ca12dc01684b50f4a07543cf8515005658b41f884b90bd604141d784871b6e0034af18c0b183e) (ReplayFast.packedGroup 6 0xbfc493447998122ffc4598ad9151e2fb4710885715c22a1456f8c6b126a3484665872510c2569c88784788df3241c71b453797fe2e2c0658bed17ee1c9460488610cd61a746288697176609cc5f088b115b22b7c5708a8f1a4224d46358a851c421c5486f95a708f32e7c3d18b3d2c86070cad9849108f2340c3928df1188a4ce450f8921148e1be436496aa88f321043b3858b2e390f560658bed2d1a2bdc1ea84790bba302c1dd8e1d17fe2e2c6048bb30a6e3f5c3f0888711120a6c7c988ed2e4a117a7ebcc0b077638745ff85e90bd600341358bb318125b143ed810710fe22041dc8159083a1c7c5ac8be1268256e43408741267d14de60583bb0cd623a4454871511662b646658d2118ba0c7c5cf81c30f462cf21eac3d508f317740658bed18162e2cb468af716e64f3440087ff078638747e58bf70e4a30245d993f11be211e45cf84971c8622c456c8ad719965cc223cca3317662e2c392864d0f462cf4aef836f15b22b7c56b8c6b1aca178c5e18c1d194e0c24183853712421244265847887ab5d640658fd72d1a2bdc6058fdb2c02239c0918b8b07aa2aa45fb85dd1fae302c1c98bed0e4a19345d986891be226ec519975b17fe2fb43928c09167a577cafa8adf18d656cabadcbb318163f6c5f68c091bcb1e8c6f28b9eabeb302c3448bff1fb658045f687251812577cafa8ad909224ae471f81a304a61f1c3e688410a655d662f585e9001a09ac7a383b702be04047c996c49faf30248558c0b17da58047ed8fd711ca125c57b8b9f1a1e1e8caef57578d2e4e12b91c8892e4634eabaac747199239e285fc167217d5d4e16083b2aea30bec4e1574f8a725d3c2bc4e479c8e19a2ba7c8770b4d2a4e5498d6aae9b070c1b48cff063d5d2e2d495c0ae9354542098466ae8f0bec5215745927e5ca2b9dcc5d1bce324c341973aae870c54b0e5741877a0d9421a573f85f62d92b9ec697120e4fdab9dc283212d5ce612583a6ae6f131427e573588225ccea8a95008b1b16342c194c2ae63270cb97c3150bed5c3e2e7970e9f9b239457f8fccae5b47346f856c5ac6e5b1401f572b892e2ddab62c84d2d8907260e4826105395ca600984feae4f0e0c0ca846aae4b0404b3896772e4704c438f57218a824e7ab8fc65d2d655bd62e796f4ae3b4da437a8c450afe291c37c571ba73e3d1c2a095148df3308c2de81750df15c6600a822080e701cc006571780be2d9ab8ac57f0ecd575640585410b9a1a842bc4f91aa023e44aea57118e823ac2b87c80d020a5bd2b65cae312722b6454796caadef15843a156f5901a150434a8578a7df15042bc4e7587b64fba085c4871cea042ab65d3c114f15ade345926511d15aae00281dd099e1daa9f2c4990ffe1d0a97bc17b0df949ee2c3927a9b4b244c0ca8d94955f0f8c47f480586d220145558aaf129a01b48a78de10645340e03683d1064d257e0aa8553824e065a1f7c5d10c4e1c621e3ca1d0935095e1b486811f1a437c4a689491382249c12b895e81cb070c3f540cb87de31f42a98da51216039440880cb0eb6354c0e781cb18a253542a0960681cb0fbc2a98da7180a2fdc5ff88371b4a242c5f084291812340c5b996391aa60bec107879d173e16e44588ad915be2b844f78eb718d62a148b5865904fe39ec62184c305460b744e589cd12a231141e380e502de0e8c0a886fa9a0730241f785531b4e30145fb8bff106e36944858be101961f8467e810114ca340cb2a879d23da16e45cf455398120fbc63e8b8b0aa62044065875b16e606dc6c78c6f1bf5154e97b879d0aa65ada97bcb8b0aa6301459e82db18122fdc5ff872d106e363c56f8eb710da1f840658b732c7253ea2a9c3ef0f2e206c2a980cb1aa524c662888fc8b5b00ec36c8e588aa7206c34b934a87df5b2c3ce96ab1816154c5b988d10b5a30146048bf718fa24c417d85e311622b6456b8cf313de283c57f8e8f0fc21fec9f283ef106a20fc41e87db04965b249248149022e254a1f7cd65173e2fdc5e183ef25ee3a92b65c5530b5a2fdc59e8c0b16e623446028c0905f60da41e4917b0bba22cc5d98ad900da01946798d2111ce1fec88a911ead57302c2a98b7318fa3024b2a966f2c662b62498c9312cc559ae34586891be1520e04b800ca53f1cbc3b341ffa53e520c0ff96aaac6734846798aff192e1f84632514992824522197c4c5065e3a922d6c5530b5a302c5b98797101231f417d83c90eb6302459e8369036e33a22dfc92f149616fa8a3c14f228d520e0d9929ea4930f2417d83a0a4271cc4909439783c20e5a8a3c145017916fe27d84fd0aae16fa63ec74d021516b62a987972c65154e06587e10e9e16b42a98813242a044408091472c4e31f43ce969f0776302480095df15b22b7c5718cf31a423adc49c8bf718162cf45c58c0511da239c76b82db2b2a1564454886d087a41cc159883d249131f608096270bc61f84a418c0902021f845fb8c0b173e2e2c38a8bc307a622cc7cb8adf15ae31ac6b28c7d0d7e3772b13d5152ae5520e08081392ae6302438a9482a28f032c2a99215102616b43a7966b0f3a302408081110fc22fbc56c8adf19e6348475b96cb228e302c59e8b8b2c4e2d6460282db07a639e476b8403080221b40df85830ab2254ab35cc09020259acb65d5152d3d5ad6209803ead3f17ac2f496a1076d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ac82290df2c862dca347c0cb17da2fdc0858c051812013c46d87a70f521934375868f1fae2c7c2f18bc306d622cc56c8adf15ae2b846658d211d6e31ac6b2897d0bba2ecc0358de9266a4cb44708bff0fc620dc73d8c4324a621b409182a3237a482a470c6eb11b6193447087e118560444929468f81962fb45fb810b180a30243d387a9041e1a3c5ff88370fc62e2c375872509da17745d987151b1e38f49b795bb23da2b7c56b81bd0932124475b8c6b185e21b473d82d30afe16ec52289a7143e25440f6929b099d1a3e5c580cb17da2fdc392810b1812013c46d87a70c9a1ecc34787e11856044438a8d8f1c7a2b640e28a8f28fa17745d992ef0932019417f802722f6290c1de8a148d1f30145c58bf71b1e2b646908a8f0e2a17745d986eb17da236c326958916e60bec1de8dfb218653fcb39806525de30d43fb802714e21a3c75854a782820602470c90b0d2e041447094a6ab131a5c08288e12a2154b66658de8a5df1c94977551798561a8c9bbcc4f11f54bbe6488c350e85494e1b588b315b23484665806b25de22ac92952ef91662b646658a8f1c7a1d0c0e292ee9287250c50e52ef89320f3661a8027079a443a8a3d47b0bae16643ec509b84c64ee2822c6a1189a23e27ebc38300321a5c48581950c8259ec82286d70db24ea4ad6803e9e230a5c149823e9a07178c1e5453d8a7214f427548e18b964fba027c0cb021630245fb8bed180a302c392804f17c214dc8554859882a5ad229bc7f50d0222c4ad78ad9199633cc2fa831d11d9013e60488b10dd6042c60280cb17da302c3fa8bf70e4a30243d487a70c9a2b645478ccb19e60e546848aff038a2dcc29b8859009e2c7c68190aa809f302c1c181950c82006407080df009e42ac02d88a90bde17d47b2807d11c200ac8bd96272ca93b666f88c4514e624fc3678017228d340e454917d11c23f2242cccf3100b239c3d6c311148514de5c58715184e0f4c99f88a922f6157409085f1226911e618a874687ab009c1e6ca710d1d0f2e2f485eb2a59095e1a98e06837709ac0da410b8376369c2ee8b8b02161e8c5cf820f07aa1afc0658bed17ee1c946048bb3092e095c5f08e4311622b6456f8ae1151e28b45428de726d2426c1418df1129225040de961d00ca01ac97742578d7e1b5438a8bc32d2222da085c1bb1b4e17740658c090376095c6a98b8b019630241ea81bb0f5a095c5f08b3d06de22cc5708a850d7e2ecc9b48bed17ee1c9456c8a8f0216348446d88612c1a070c981855f09220f343d983cb100a0fe4b6543cd98122fb459e8725260658342af836f11662b646908a8f17fe11e442b8d0312910f2eaea8f9084af2cf45f68369116e2b6412b8da71715095e4838d2115a65d5c5b941bb81962fb40dd87a3173e095c2ee8bb3092e56e212bc1bb07aa1e8c5cf8bf70daa2f0c2628c090d7e56220ddcc0b07aa032c60487ad167a095c7e58b730a6e06ec2ee8be116e63f2c60483cb176506ee5f686d50dae1b6448985d1007e0ba476c83cd0bba2f0c5fb864d176606ec45b43cd86e60d7458f8b59032a105cb6c41bb8e4a2b6456f8ad715c22a3c6798a4318d6359473793e528fa0c2442c849111d60f340dd4257967a302c7888be10bba0e4c0658bf718122ecc340836904ad3c4629b80cb0f5a302c1ea8c090dae1b642e8803f1db22cf45f68bf706d233046b54ed985d21f847ed884d2c4526266358e8a8a6f032c5fb8c092bbe2b645c58c0b0bba2fb4392886117662fb454793e51a42332c59e8c0906de58349bb85f126610f561ea8da70bba14dc5b98c0b1f96032c6048bb313122f841e5c6810795262676c8bb30a6e2dcc6058fcb07aa032c5f68bf70e4a302432689890f462e7c24b82fb1e22545c5e1974b25993c465b982fb07922ecc8be8b1e9313244c5d98bed17ee1c9460487ad167a59ec2e881950e322c7c3138373178622dc56c8adf15ae2b845478ccb148631ac6b293e51cde0c1c42c963b0bea124403488df91be37c242cc72514860c1c1848a8f27ca1a2c6f88a331fae248442c89889db32ecc29b8b7318163f2c0658bed17ee1c94604866b07920becba68b3d0f462e7c24b965d17650f2e4588ad919e61a6c5f08bb3181222c456c8cf31aea2fb45fb8725151e4f941e58df111ca2b5cb88960f0922237c183925491bf567c490453787aa032c5f68bf70e4a237c29b90aa9bcb0dac58f48df8bd65d642f49515001a2034b90453798162fb46048fdb1bca582a12bcbed181222c456c8cf31db21c9454793e515be31ac49a8ad72636569c5cf87a3167a583498181c309224cdc12b88df1e350f560658bed17ee1c941ea85371e222dcc1dd8c0921622cf42ee871511662b643d18b9f19962a3c46d886117665cc43d9973d17c25aac33f973aae632dcc17d971dac72290a7ebc49114860c2418389209e2314dc1ea80cb17ee177462688210bd217ac006972118121c545c58f1127122f8229bc3d50a6e5c747eb88faae3b032c5f68c090cd61a74b55cbb311622b646908ccb16e62e2c38a910f2c8737ec8618c350be557d624b8eb08a6f0f5437c8be1171630245fb80cb2eb214dc38a8f111b8a3f5e44388fc9e232fb45ff8c0911662b6454788571a422ecc71084790d06252468187a3173e125c7884d0397da2cf4b2181c3092217c48a783231113) (ReplayFast.packedGroup 6 0x178c2ee8c0b009e06143cd8799003e5cc46a98c7d2172357c96c50b99de62dcc5d997591785357e4888643032a0e1ca76803b275131f6b98804f030a1e6c6a98c7d21721e6c6a98bb3180a2f0c0318b730f361e6400f83c92eb22e7c59e8b8b0c860e04262836105b658cc5048a5b087a357c30950b9809e1e643cd89112e964d9c1bd8fcb18fa2ecc5e180632eb22c8c5ae8b05098a01ac91d8367234e51dc19183bb16d606dca0a90b9242a064c232846b082e0bd2bacc3c92d2a2e7c59e923b163d4d9e5b68bbd175a2cdc5cd9367163150563ad81ff155a1f743ed854510ba105c1a04eeba21a35620c2c5dd0309097657b933e830b0974027975d0f4a3bac0c2425d84ba5d7275ad75f16e50616b98804f0bc606146058ef31f963e8475a97629f433f2c5f687250fea2ecc8ea8b9e9d6b2ef45d68be717361c9424b8a212b8206542d4923884bb013c3d297310bc606147d0976318150616bac8eb504ba06147e595ef17662f843929414aebb5cc4bae8c0b16e63014bafcbed167a2d641a78aeaaebb5cc434f87ab009e354c31f90cc8d3f30146058b730d3e2fb2775ceeb2eb9568ead18becaebb19acb988db717ca58946058b7305f652227d0c37f2ec13bae7d0975d2ebe5cc402787a50bc63baabb1cb7322a22fb2b6bc03b2dad3baeb3886eb0cd619342f585e915d2197400688352d861f84bb18c0317d62ec45ce8eeb17815d8e7798fcb29121c945f6575d809e3e843d297312eba59c42f585e9001a07d413096daaebb19acbae576192220f2a924d24916395d7e02787a50cd65cc4baec5e32eb15d6e2bb8832aeb35d6475acbeb1d6a2ec2baccfcb180a2eccba8cbed1daa2e7a7d0d75106963e8284dc7f521353e863358fa0aeaf2ecc52a8b1e9f43302c5b98bed1f422cf2ba8d7310f56013c6a9863f2ce2231c48885eb0bd21974ba8800d05325b0aba8c66b0bd617a4574800d106a09840da81d71816514c57b8a9d28062fb2ba6c83717fd10be2178766ad57164c2b285d4ac7b2eccb1ac497173d3bae24b970b1dd62a6c3fc87f72d55568e5d98b9f092e58f2510cb6d177a568c58c8b5311a238345108a5aa2a330143fa8bb3173e58d45c543cbae960f2a799cf3311c93ad65ef8bc10e4a300c5ce8497098a16e4a348eb5199a1b1c3648a29144e2a3c64a8c930e865c2c1419150ac6b58d4767573197ee1774027879317da1c946058fcb16e61e7c5cf87a1167a5cc45d9536785f64d9a8d3d23b234d5d2e321903ea46f0c0491b573d947a271a573cb29168a5c4ca818ae716155996486879f0f42007c1c381950c86037c39093a902c65992b9dc3671ccd5cc617d81c313862a3464957118d3201f2b7bc1950c86037c9d4816308c95b660d7800cabcf2ecc5cf8bed092e579ab55cccb2d555b560eb8340ad5717ccb5585f6ad970a4414b8466ad6b209435088f6ad5704841ea5691a21a388ab44c08506b60cd2b39cc510cba2064b614a7180da29c29e6c9bb04ed2ba632e93cd15d1590e34094889d070b4c41f8e82ac77209c0e6875aac1f167c2a5560d99fa23f43ad960b852e0fb25ddcbbb18be2c5aaeac55d2ded57364c88180ab4f48543e886992b4d56e63fd8c36ab4f03ec334559f8e5a29e2ac4c1cf2171506674796892da94fbe39289c2a7d705640b180de944328845a953cd8a8257329d8c2eb08c144ee468913aa4a700ac2bb8e46a49337a45d8513f91a2492284dc30107924ec2720c3c311a233cc4f793cd07421f8489f4a7991aa5d42510c301148528561b48ae4939b1fbc53c47a98f522e52196c76b065a270a3d4cbe31bba2eda3d3c5f10e8d1a3e0c9871e82170e0c234409981320032065c3bb07c60c84031c2fb16e5013e08580cb17ee1ea4107868f17c2018c214804f215630145ff883717da1f8c60488b115b22b7c9e18a8f19963adc6358fd71c3221b4621849104f60b740cf89cb139a2484851910e809f018c214868f17c2032c5f68bf702163014604804f11b61e9c27687a9041e19343d98e410fc230ac08890ab0e4a22c456c8adf15c638fc5478eb718d606f40e2947d25de126424882ff188a009c52189a9139a288450a8fd705ba21b443a883d1fe203a44ac8089010e133ca0c4fd798d63adc41f9403054621b2720c5dd0d1e042c604804f17663f5c58f806b06d6426caf98e40a1372c7c5d9866b1f913f5e031868f01963024027810b0f4e1ea48788fd707060064082960711fa00ac9f784590a324faa720ce412ce53f5e6028bf718a209cc5f08bb311622b64665866b221e02bc5708a8515ae359456f8c6b151e10a45f687250be617d4248806d0bc62f0c6538c3d20124bbc6228df10d9207c44908c2303ce500a61ed0130c2107c641f886303e2308a470c263213630f400640638d1e2f840658bed17ee1c940858c051812013c3d384ed0f52083c5c5891d11c22ffc3f188370e2a363c9b78e3d2b7647b456c8adf15ae2b8424381b7037a07140eb85a90b6e16c46658d211d6e31ac617897d10da39ec16682d3097611b40318bb30936176c50c8bc3134e254494d81ec80c713b4107806321fe2c7c00c823f0a3e0df43178b5925362f0a470cb8b17da2fdc39287151b1e2b6454788e10fc230aca8b8e3d28fa04445b983bd2ce642ac538c065186923868558bed11ee363c56c8d211996)) (q (ReplayFast.packedGroup 6 0x2c7abb8cb730d3e5dc46ca5775870e2312bb8c05f2edb243c7e24d959b2a302aa6ad4d52ed15d963219764a46f2fdc5ff872d246d36566ca8b72a2a301ac52889d71c02418c1934d9597160f240c2869f22a2365482a93e985f62ecc6bf8b1ea0ab190c9f44d959b2a454434f8b7320aa2e2abb5c7572eb306dc73c5055830a3bcc5d983c91afe2a2e5458b1f0c865d722a9c71f0aa619a26cad1510d3e061448697591b2a40849d1976917ee2e2c5b9905517655da640487550eae45feb2f917ea0ab0f247e58b1f05f6373c4e99055138536560c297591b2a2f0abb2c38911953656779890d118a230c1a586432eca2d6c5bb8b0716ea36545a057659de62dcc1e48bb316b22c7c71489e11a42373abacc90d265145468a88c0aa007405c21a806520055a761de82fb02fa01ac1b1914b1b9e405c1ff83fd13a6276c6908d65150a282478a843d18460b64851500381e60b4c801515197ee5a7448d8b7300be06145d993e522a15a765b9869f030a2ecc5f0868128a62bc457b8a5125d2121c3aa88092ceb567c5ff54d5901252963aa87572cbe073c0e594d49aff01ac1b191ff1afe50d2a05d65f26935b7c9a487dca7cb0e244625351890e580a982c6452eb9483e57b8bff0e5a27128c8cbb322a35d645f050558e5a2ffa7d0cff10df93ad61c491ac994b344c714469f8d3e302a5b0c7252ed51a7e2f18bed16e61a7c5fb4b379222190c82a4a2186020f241a891fe8d3f329434f8911030a32d43928ca50d3e24445b08185166e5dc446583871de63e845104b378e4a2344652869f12222d840c2863f11960d2c1c28ef3115a3ad44ee8ae5166d1a7e5f68b7317ee1a7c5b091508d3f1a7c5fb4e2986020d5c714469f994a18fc5b08185232223241bf869ea3231c945b088d11de6399e4e28af71a172bfc3fa8c0496c332940c2890d2ed20d2c5d98b6106f6523c1c2838719e23bcc6858b67169a2edc5898b951b2b02141e48e149a173bcc6ca8d0b16462c149918b5c9a171c946858b8f1cce2caa685c72511a2270c521976d151a274c52d8a9b2eea4f946858ca7294a56d48c88b269b2b2ccc58a9323172d2d86652890d030a2d845b4c62911852d866529769176606145b0837f07022da45b38b23160a4c8ca054b69aed22d84a9a838106fe32945d983c916d22f8c5998b1505f64c8c9e48b97090e18fc9824b6997da5da45b0838117660d2cbb24b61994a5da45d9834b030a483c5b48b6716b62cfc3928b610c860e246ca8ef316464d445ae4b6196c22da40c28b052cea502e5ae863f281559d624b84c51c1a296c6658e00a41f2fdc5f68ca52ed25ddc5e1872511a22ecc48681852ef20e247798a4313c22a6c6ca94a52ce9365648685d11b2a1c6406a920f0a4a11ecb4e57798e4a23440c29237281724342e887210e3204ccb388197007600e4a0588a51146203c42f57778e4a2344652863f0c8648dabb8c8d10c865dc2bbac7251486278454d8c5f294a2d0a991c36726455dceb9d8b2aa9f301ac1e482fb11a2270c5268af113a6380457f874106493dee1788247049206bca7c81d308d60a647bd57718e4a48dabb7c2f1048e09240d7820d058e0b14451871308d148de5cf8bc3163e2d642629236aedb1c945848b0d2ed74434a52576587921c9417d9764a3732a748dc8d3325eb06dc97a5769994a061448688c4aecf0d341a88b06aecb234458f806b19fe0c82bb1cb970c8a2c52b91c6c9184532965f08bf718163294b9157618c622322b91cb731f962ecc6028bed0fea1c9417d9642ab8319144644ca5994a2f82878d723171532965fb8c0b194a3f2c5b98bb317162fb417d86811ba21c9490e4ca5994a0d2c1c2837b070e2f848788c0b0d024442a52c725133a318424b970b2b821d0c41a94a4994b0614652575f98161a045d9575d87122322baccc0b17165cc658f82fb232d5c8e8cb8b1eacf70d9c58f547797662e2c8bb914b163d50561bf8d52a77f1c9424b965ca6cf15dc2b788a49ccf0f2473351119de643c402f948719a62c12878c05f16bd42b67b280d6830b17740c24b7996c22e845da8b7922962c32666c4c50b7233320ccc8c708d619140cc4d6f918e035c32443cb853223e20c2c04f030a0f2c6b789030d2e38dcb5a88f7102233f4849c12b0262396433485930e3d35be02795190795028e05192d6957735bc55d88728797013c0c283cb12061a5c71b88f72e460a6c6b88f0f07da20b409581310cd21c7c2a2967b0ba935c671b869721a6337c6398571047a391a1e5c5e307951be65cf8b3d215a2c7a1e5c3cb030a013c6a987a50f422fdc195cc0517da43c419543cb809e0614849837f0796178c37c4d278b7201ac0be8d268df32fb402790930f4a0dfc37c8bf70e4a2f0c5cf8bb317c2131424b85b91d660764513807f192a35c471650f18e4a241487896392e9a2dcc5e18b9f05f63baa849c6f910c2013c0c287ab1aa6240c34b863f1c6e59ec891911111ed1be602786f90f4230121e5c9030bc60f2a37cc04f2126061402787ab1202354c37c86972e4623da91dcb9f24522cf28d3c4971dc10cae3928bc3173e2ecc5c58be116b245dc24b84c50b723acc66681d91452289c518866b151e325449c87431c5a1d9c19593bea1730b6c6914185830a2fda6afc065247931f61a7836716052a26544936a830b) (ReplayFast.packedGroup 6 0x4f9a88dd78d0d12446abc6c8d1077a0bec6e88af715e2294452e89ed221e249c4c289bf2e0244f4079814b0c21446e46883bd05f65e444968df113a6275c4c389bb124227b46b28af72e0244f488d933b2f195e466f88949124226840328321064a0d840e3578d877a23444738d010ac20becbc6814b2f1f0ffcb2c578d8d9e29d453d8c45125e0ff488c4d3f8b9a34fab92d009273a3114851966580da17d29cec7f9038a32420c2c1851811431e507939c91832304863410f8012043a9cac36f2729165e481859698af0be462b40a38012028a47ac8f51f8154a63ce952892b30bfc4ac4db58bba36d2533c90b14cd43fe1b190fea73b23449ce4f7b92263deaa3cc72d28f143261b190c895130d34544550580525c92863c37b218d043ea82810e936b0d9c4da45978c6a165ab04d665166d4d3e466934eab7f104cb04550b84d6542aaacc1372ab1551e8d695be91eb23d4aa34c498faa3122a47c90f291d53c60f194f0a6db1a0c9b654a58e625292ad3c6d92b4d5e2e3519384a4bb17a492e559d80165672ad9c72d2b6554ee467953aa91719b4a45543585f650d2713c2f91c4d41866da9060ad8f0becb63444f91a2113aad6c3772b59453e1b4914ea71710a4bb3527b8aa249ea7dec1552715187630e8fbca6af11f49ab538d85364e32bc4cc451be2308ca528920a43b0bec34088d1243a3a3aa2ec38328b95e1e6f486f50dfa1b240bf578598361272bc1c06d0d0617d2b4ec8110ead599e0368683202d58de364961982ea1bdaa52c83f03ce1da2a35c83f258e1da2a05c83d18454c16396900929fe329c6f889512007210c0f596188d3f206c47b457599e637448f8943884772024b1b41d9808a5c020c2c1850d3e08ec2ba90030bc60762801d4d112061a5c71b88f71e1e30ac0958131118619a438f863f0a8a1752796c8110eaa35cea05875693eb0ef473c41d98d3e15d4a68823b030a354cb4e930503b22044a5241d997c208ec60281850d3e15d4a688d532d3a4c145cf85b917862fdc262838917662fb41958725092e3acc0ec8a2700fe32546b945758d3e06142ba89032f0627d4b33976093eb5e0c057869f0aea240c482823b030a27d41c088c90c8a10ba503c5eb0bd242940e5800c885f2f0c5fb8bff17162f846028b9f106e1cb42628fc70b724f1c2178a9d0d8e1b2455f865905b60b4c79649f58d3e15d4481890504761934779963917862ecc5fb8b7317fe2e2c5f08c0522ee2d64396834d077a51ac53c88ad0d8e1b245268a0713ea49a46fe83a30dde400abc1c5e32f054be625d92f8af071a7c2ba8903120a08ecb4e577dac725df2bc0cba116ee2c2c7148b44aefb2f0c5b98b1f17162d6418092071c515b865be8b832efe2dd2b4ecb73176650565e18b1f17162f84b4e8c04a733073c3ab45758d3e06148498575282a2312849c6971c6e23dc14d8d711e1e424c1f645758d3e0614bbe88fb077623142ba96972722599c779834b07162dcc0e5917717661d6424396e1163e452c5c545758d3e061446188c511ee23ec14d85e90bc608ec791882d18e615d42b88e47007613ac7878387070a4e62bbec69f030a1a84351977d19fa4822bbec1852efa4f946a94ccd980a2ecc5f68bc317ee2f846668b9eaefb19acbbe46f98df22fb2bbecbe52c725df2bbfc7e327695df67798bb313862934bbbc5f52ee301ac58f423b8d3e0614480823b27ee1a5c28d93a31aa5146e48093f70d2e5dfc28d86451185146e48093f7101623e46288ef30d2e5dfc1498297077619ac5b9805f114a5dc4465851b049108ee34f8da7120208ec34b8e3711ee3c3c69d813102561c7c2e48e5884771a7c0c297770bc608eabbbc9012e6108ee34f8901030a5ddc810823b0d46314469d88f9052622747d3885f0bd600e416482c701520d22bbbc69f12020614bbb97812efe5df45b957819b4e240447b88fb1a7620842f4812b118a19a472c83892c1e00f42c99566aeff1a843518c511a7623e4149977aaefb3d9c02f57778bc65ddabbdc8a51f4e174abbbc69f1de624040c28b732e62240411d977700bd08ee48088f711f634ec41085e90256231446184b70cd239643248d970b36164c11d8520aeef19ac3518c511a760bb447c889d1f4e0eec14b885f058e0904bb8c34b2ead5cde24b8b5cae635ad440d92088ec72d145a5876316053d3e7a78ba0accf0e246a9469f8bc61a7a8fecbb31716302c5b9973117c136562b587548d3f302c5e18b731b2a061434f91fd196a3f2c488912905f648dc5d9555d9d1e4aee69b8de8a46f2fdcb9b9778a3fb365434f977118162f0c8fe8b73030a2ecc77983c9166e24445ac9777163e121c0358351010a1d5480b8e15242a19ac5cf81930c7e1c728fecb731f9647f40c28b371222599c91b83850c7e232a8fec18525762cdc40494d52c6e1d5431f85d123fa1444aae52bb830a2cdc48892ba98af01ac1a88c56a5773f2c7798b7317662d6491b8b1f079218fc2e8835125762952bb8cc0b16e62f0c5fb869f2ee25dec7e58ef31b2a0614b9bc05f041e2f845d98c050d023a3c57b8a5114562714b018de90bea443c3978731090e2c7c02d89210eaa24f490a8013031e528c5cf85b92e6d528e32294a2aef73f2c7798bf717665de65f0965b17fe1cb4b214511921e4c84178851111495dde5d98b591442))) (q (q (ReplayFast.packedGroup 6 0xe566058b0d17c22fdc5d98b8b17da301434083d30fea23b457b8a9114a20e549118d08a54f3fa4bad4b0d915e0614586921d92024e1435086a3189a34ec47c51f1868651bc1a44b0d981621845fb8bb317862f845c58bed0d021c9490e88a9232e2c7c8f88b5907022c345cf84c5092e3174770923b149a294c0db87a1192a28b471684fb03ae003c12251f197662f8445483d30d022f0c1a690172cce4a545408af72c6e23b490c92a70ffe37c4363895103d610049b589e11a4247c418f52a78e4a395c37a855b29ce160c2bf8ec6a52b2ecc5f08681202e29444eb9603246f29c418f521d97662f843408dd115ee29444e2960325da0be424b8b1f16b22e7c1c08b0ca41f578c5d98be118162d647ed868123f70be4a44519d8a8e5a828c8c63f0f32232a89ec08d2dd51c1e1a0870725fe00fa898c643275140fe31f8ac89ef71a046658cf327a64ba27abcb59167a2c7cb7381e306b602147ab493b92762932733d5e71815362e3228b129aff52447794c5994b239747144b0d8f3e57023b0d3d517d910be52f848722610616604815b830a056c5868b730dae1b6435f8761085e2fda61cc3850f4a232a217c42f17661cc4397872d0e4a24444558bc3181600fc5f68bff0792316467f8b9f1bba296c6658d2127da30e46bf8813242a17540c987230c862c7cb4a8e492b5a2d626bfc91119fe22acb6f85e90a82597c8d58755036e1e6c8ed801f2d2a0d2c0ca8643207e4ea267fc63f20b5316667f8c588ec31d8434b890311ee2fdc392872d15172fb44088bfe8ec32fdc32686bf0dd61c943968a8b18b22ecc4538bc3180a2e2c6058b9f1bba1d8452d8cf327e131665f68bff0f265352545c725176622ac36b86d918b22e2c6058bed077a1e649f48d7f28922a2a62cc72d0e4a00fc5f68bff10123162586cbf716e606140ad86d70d7e0bec5868697120623dc47d8d8b29a2337cb1c85711cce18fc3918453118d362e481869711ee23ec14d83bb05f63c3c1f68131026a362c5d98f7b0baa1c8c3218bc3173e4ecc7824f7b920618fc7bd87e12c722e2c4088bed252a2cf488dc7a511853dee5d982fb138622b44e989e91ef60bec5c58f05167a5d2c7808b589ef70beca518f049b17240c34b88fb11ee0a6c1f6813105f6202cb1c8d8b1ccf3dec5e14d8b8c7e47ea586c18502b62c346054cff882e1e7c5b04b0d91a21b6436b86bf1b162ecc5868e6719fe44f488d8bc2a27b1e645f64cff92222cdc67f838511961c1c31f801d007e0b942348d29048d446e17d8f7a99ff23441e482fb19fe5a52733c8d105f6399a586c8d11b162ecc17d8417161a2f0c4e38a3d1bba446c3c9879f1729446e5b08f7b9dce3dd62628b9e96c318fc2e8932100364e9a20bc911166e06541c386432efa1e8400f93a901c2037c04b803f00fa0ba420b9346961b0f2417d8b610f421e7c7ba8b0d16565cec5c74f7591a20bec77394f9098a2c225b0c73907920bec5b0803f161a3dd45c7801d1eee5dca7bac63f18b24c8494887e11eea2caa5b0c8d112220bec5b089c315e23a3c57f866b0fc22e7c488863f0ba24dec88d92909eef0e147bd93209b172ecc6c58bc29eeb0d2c7774f059716373c58f4d8b85f6302c1e488d1138e270c51e8af113a6377457f803f0fc22e7c62c8c0517161fd46e78bed163e51243cc976b16b13166486879f0ba2362a28dcb7f1b9e2c4a213c2e72279056e0c2815b17ee109c2178b731786229c213872518b2017c5d988ab0d7e146cbd18f751e09146e02f851b1eeb1e6c91b8c0a98b33dd43cf8c589eeb369c35f8f050f26316662c805e9e0b2facaf787a907923dd434d4c59921e0e141788fa90dce059c7bb451b97d657bcaae8b12884f2dcc5e1851b00be2ecc3968725084e5054bd18bed0f363cb45ff442797661afc5f08725084e302a28dc72d0e4a22ac4538c592e6224045f2971727461e8428d4c599766017c3d091912f462fb4a6a920f17fa4a9c5ec442fad2e53445f24427914e1a04a17919d15ee294452e90190c190cae4518f051139056e5fb8185085e2f0c5b98bb30dca1afc17d815b06563164a6896391486296c6ee805f2f462e7a195c2fb243a534448296391486296c308807f2f1a109cbcd8d5282b72ecc37295190d7e059c0b2815b2f1a0e1c62c96972d022414234829505ea5e8c7e1832a98b31afc02f97a318b15e3617d921d29a258e45218a5b2dce0dec1a15519aa322dca62ccc5918155df61c38645252154666d38bb3243b2f8490e8c0a885f2dcc0c2977d17665e3435f8c0b00be5054bd18bc3282a02bc5f08c05173e10bca348bed2a323cb2bd1c64500321e947fb86e702ca056c7aa57a1906e5dfabcfc36316055e761c48f3caf370dfc9d08649118d4e863d293a0aefb2dccbc6805f2efa5e669f28c0aaefb302c02f890127461e8428d977ca7674ecc4e9573192021e4cb9853e592021e849f25797a21e4bbabcac5710bad5e4e7f886faaf1b2dcc5d9921d17c1316646882fb243a3164773513d8f42227288dc45b114930e633596710bea443c1398c389b430bac0e7945c9ae335c46d04a7b8c82062c38e4983895600ba3b0c7310e5e1cb439288d122361ff416c8a0f15ee2be45788a5d1d6e27b43b086130c1a260c2c7858110e1260e0a786cf14ea29ec4c1892f227a0ff4b2c47618ec2) (ReplayFast.packedGroup 6 0x1a041e98a8115ee58dc503933f18460be41a687fd0ff6599c6224869ae623014b9888350e7220dcba68a8b10d21f643ed965f04c609ac629404d809a2e2a434c8110f325a743aa84ab1efe3134498404d809a2f82109d1f304dd013615488d91766013457b8abf150222bc0c2821309da13144348c0b167a281c1e98681267e0d840f182f911d258dc3f0876d2cce229c54d8ec9199625cc36393ed0f2625da503cc0b16b20f4c340933f259e23a43f08bff29b64e7c2a286672afe5ae2434d3e90b7221cc378c2db1679084e5d9804d15ee0aa410986f118161a0499f8b9f0fc21e644b946f195ee087c282cc0b163e0f4c3409197115223a2109c8d9009a2ecc15488af030a4fa42828b3d05b62e7c1a682f906522afc5408a0b1c9621cc1098b1f1eae05f437689a5280e4112109cabf05b621cc72587e114160d347028799015e1d5424384ab189a23f4628821304e61bc44d2843d07a23fc2109cabf05b621cc2db8e4b03c60d349b688690be629345298c95185e24d48458f4d282e084c74e48698fc22a04505866b0de623f41dd88688a0b2afc505821f167a2d6458f839d1c960b6c55a83f90fc20eec1d983b111fa4c645568c510a0a0d224d2c40105a610ea4b9c3d30eae1d5424381b725d2334473c48d9855225cc46c4977980a4d8c32c497389da250e3cd8a0691b30aa45d9804d157e52441078b1f00d60d8c0be88d9149a295c64a897f13ba422c97880bf0102005c49e89210e620bf43b4819f1cd9236658f817d06c601ac10787391286297c5318c6b12fe422c46c4943a20e083c39c8b1f00d60d8c0be8de91c0219fc6208973154225f405f8017128624fc9b090a30dda09fc602497382fa0d8c035820f0e72422c4a1849d017e28744bb89a51a4225cc6814c41ae62302a4b9c36305f23d346e78e6d079e071a026c04d171523666f48e01017e19fc4a1421f973e51245ac404d97c22a748458bb324f629741548739115e06141c9864d1c8a513458f804d098a3774752876d0d8e01fc0eb8c6911b22d62026c739289a2c7c5289783153a422c4d9804d27e6087c1b082db043619fc4b98e9d188217da845c4cb253d3a7649e8df1002a06fc1104973953a275c39c9331093a501450e82ff20e6009a10fca9d27e6086c16d836114ba29444d987390be6443c9988e9d124224a40ba893d12e60054047821f2676422a026ca512f06278c39c82f92536528c33f804d0bee01949f854a394a2443c9f8d3f1167951365288a9d12f201ac1b1817d1bd24bc470080bf0cfe0204998944d1b3e2cf2a26c9430436409a722ca9d14ba51342628ddd1ab23a943b686c70e5e01fc0eb8c691c8a2d62a26c2a917665134a48ceb5173d013654e8f4d266217c424e90271432022c026898101e951be7b38b9ea89b25e458f806b06c605f49958d039a062d624a1c017128612727e7c4c51f9d3a764908a19204e5e142db8e9d158950be0459416a80b1ce4813821b1e9a4fce593944916414cc626584710ecd49ee5f08bb324f60aa4a0293f314a21a04974910f090e4cc460294158f26461a998ca9d2662512459e93f116b150165d98a510552441c9f9d3e918154fc654e821b13c6078c94d876d26d6100490553d582020ee293dc2a9176649ec5f093d527d35cc460253d598161e6c54e8a5125d2121c75a9331230e3012998cb9f1ab62ffa93dcbb305523014b988be114a2302c883d2ed163d38b617c89c49bc333cc99f4d0386fe340a6b0d107161b5ad462642a997da0aa45c5439582f21bda154cbc317ee2f845868bb3072a22bc0c28d611c5a13b415448d987020d12154c8db0726193459e836105b649ec5058a81157e0aa43d98de10d8e1b24998883f184623649ea87f70ff2218c85192f7a5ee31129eac2db06c21c946b58ed7151a2a5437686f11386336421e93d3862617d2998c2db06c2479443987e10de210f421d83bb07f223f47a388e118a137861b082db24f62a040e1936d1bc220fc41e93311ad6402c9ce8863188a593c37d5331951a2a5c6b289b90c1a1d9410c4de1a6da0d8416d927b157e070c39291e5216621cc76387f90b62132c6228df1127e285c6f089b114b62a6c99b82210c22308c04180149bc3290c8e58de0a4f7070c5488a511366275c80593312e4a088403594049ac32ecc5868d611c5b1c945cf946924f61b1c3648a29144e2a3c6658c952e4a38b49f9970aa4f713147594d6197662c34276927b14162a0455f93b3041e2c7c035836302fa4f4c36386c91ac220fc6118951127a005c05f8977257b2a3c66597249ac31b1c0be8363216635843fc93d50d060f4495e53d58d921b1c0be836300d637c46228951127e0b4c00b8873017e1bb4a9689769ac30d8c435886d0dda0b4c6b053d3963e45a403f808516b239142f481f52a7145a697891690c210aa655f974d21662aa43928bff0fc60aa293dc4ed041e4ecc51aca35163d2c365868c04a3cb47946b5504582fa58dc7f88069289a17d26b0c17d00d654b437b897725e202fc0a7955e946b29444bc89d721fd26f6169886c8a67411447b42a990da21ac16c82d30b6226f4364936d1d8e253401384cb138228ec29987c904a60aa400087691ac24bba4dec5b1106e1c946118ff1137a28d4036936d2f0630fc93d8a4d0f9232541548c42a767191497fc7a52eb9)) (q (ReplayFast.packedGroup 6 0xedc6c391aaaab300bc41787550eb648e40d88131076d54b62f484e90bd6545c35b8ae9009a14cc006952d0202199caac83b104be0994017803f0b8612caaacc5e907ee4b446c3802d235554b633491f30772597c13281b1007e1d6c29c882e818717a427485eb009a030c0808667271e546425985c3005e12c412f81cd07620a6c3ad5519ad7e5bbc1c09318818717ac026866907724e4413281b1036600fc8f890a50682164c05480c32471545e02695170d3259c490a971eaa2f17ac2f495170202199c90a96a6aa2f013482285e9096217ac57486690a8a1754a7995172b9210941349629272251340da9215039604c438d8643066d545eb5c91f307721f5462954f3aafe53caa5ec75905321d52574c04d0a6652f4ad194bd007600e442e804d0a6653e457485e9020e17acb0f9539233a542c1db4ec382b200ecb0f8ec30e35540617c834d033152f602685331c6e52f44a18336a9f317a408385eb29e75ae400654e7820e5a6c2d6965f1b2952f601d804d0c86062ca5e94d5003e539c0b180d92ab217ac03e54e7809a190c1f9c18b020e05a48f9967107e61c6c2b285aca9ab0e247df54bd807600e442e90450baa1c6c34c9671242a52f271bc107007210748f883b923e617ac1d9809b2ce251fc8ce85ad00560fda299c9030d2e38dc299944707ce31342b88c730e3e1c64b4d8643032d52fe0358324a9470e4caec510d96b23a2c17c910ca92315dc417547786a239b2912c62d244923d648288f5288d51d617381f9048d517e3d093b8a89b5d4c1db5407914a226c15e82f2a80b2ec45f58b9d092e57e29f9c901274515b629285230ada175a9f8cb65174a2df458883bd1b9d4fa63d293b987125d82998cbe128ee2dca974c37f24494a7e1bf8f3ca1e30be4878527bad622eb28d2cbf717162fb46028b3d17fe5d34ac751498f4a3dd67ba8bb2a267106ca3a50d391fa15e46264f7f970a5b845bf4e07869a381a7bacbe517ee2fb45f08c05173e5e845ff4d2b9a564bc27abc75511fa12946264f0b8d46314467e9398809b178c0264ecb852e0752722c26b03fe4e7c3ed83410a8a0b2442e4e09853207526d3c62d2235361e14d83f69a6f027c6c34cf98df22f82288d5170a6508ee43496b2809b01345e14199a34a23a20c2d1331bd101365fb8511009a06646d3823b030a2ecc5f095e317ca302c3408bed16b23f6c17c8f0313862e7c526977d2eed06164578185009a10441bd834300fe0d040eb81990a2208ec5f2890f196a1e7c7ba8ec48a232fdc5d98be10332144411d804d1b4e302c3408ccd17da1c9459e8b5903860d3c17c923b19a65df458f4cd19b363d5a666c90f0f4233e2288c8af030a01342089733101a5c841bd8343121e32d489185e90f3e003404b8648833308ec6688be5033236dc5f08bb31816578cb2185110d02239457b8a9117da0c543a24199976601344578185120a511cb408c51052a5694335823b17da2d6466682f903320d2c1c283871a072cf4a2f8b1e83332414a23968118a20a541f190d308c610540cc4cd184760134a688be11766302c34088af030a0e4c6688bf717da43ec6028ccd16b20be439287f5070a340c58f806b06a231546f48c3f202e1b1c3648a5309320f6c1ec8fd712a5340e3d295c099a32f84340841106f634c41a085e92e6601fc0eb854d17ee2fb460287250fea3b1426584cd19a22cf46b58a8d152a318464a8d6519b22be43089783221e23b436483d92f11334669884112842003404b8ecb163e0eec6f48d3711d9144634085f514a22bdcb45423b809a3344b4b88af030a08ec6818bb317c22fdc60595e30a221e4c722977d05f23dec4f08b3d163e0d3c7044ea7870e1922722cf7b15362ffc59e8b9f0e5a5bca681d76d009914468948b5884771e4c11d94151012495c3ab85112ed22ab450384a32a2a4ee401f800d082a5c6a288c90f0f260bc4288907b114933465fb8bb3009a5a5c6688be12bc630145ff8c0b2cb63c2cbbc868105f2239410f8af7163e29446f44cd197662fdc02688af030a4114a8a95011efe3914681804d115e061466883f9082a104c5f08c0516b22cf401f868105f20d3c0f1857b06623a9c4f08af71996290c4728e751336443c39787312b71411682293909fb3040490a4f7f915e0614026939104d6072c8228f7f1fb1391645781851c8a0132883c38723593916722826b208a5454a8083b702024854b56802ea08b204cb904f7fa42a5454a5f4e45ad2e536a681c04d2d2e302a668c41106f617a42f58341001a3d64b8d83e1242931067ed8c0a92632ecc4988be0940f20747984977805600a4417497397ee2e2c6058c0517fe2d6459e965b2e9a58fc54c8e4a92631a0460548d98eb604143ab404d809a2f0a434c661076901365fb8be1009a2e2a154ca2d22922552026cbb3115e0614154804d10d223644988c0507a61e4c4bb897315ee29444eb92e920c639e24b9c681267e1f844b949778d02281c57b8afb14a2297454292e925da443c8849637090e2c7ca0a821f17fe13144218ee50c2524c64578185055201344348c0a91b3218441f883d1236302c1e9868111b229444eb89e32f064ba48878487126239e494d81b718461d643cc879b173e2cf49f6848929e524c69768b1f0d02443c9749783043e48cc9f684892f3a1b24b7c8b3c91b3) (ReplayFast.packedGroup 6 0x207441596712a2a064c080910b80a604ea767c90d070a5dbc9904701a7da254a19bc2690fb64f547c94231866e08c4061804d27123b3c1c987010836442a380c231018601349c48ecf0726442c061804d0bd60cdc01c803d121a5d2c3804f8f9fe64e3a2a9c1011b0d0cde02680c329260cdc7c79567110221dc2a984250076056442f92392e3e59c22a9c04d01864e24767823129260cdcab38881121a5d2c71b803f0b3e212c2a98be50cd62ecc91d8becaacf013406193891d9e08c4a4983370726442c0269389121a5d2c71b803f0b92570445082f3052600a41449566ab8317249c48e37121a5d2cad1921118fe361cab3c197076e197c91c4f8f809a030ca498337121a559c44084272a5a3e3aab3c04d01864e24767823129260e4cab3910ba80a2fdc5d98b9f17162fb45ac8b3d07a60d3417c910a9f1f587c321871898ff3e3c63f800b007e56e6274970cab4754147c95567809a4e242f5890d2e9638dc381803f015217241a4961f114208249c68f58866f08c4ad18337018601349c48ecf0462568cad6890d1c6e00fc2e49567106a212ca798bb2ab5b2ec45f58b9d16764c8c58e55a38186568c026470385e60a2414983b0884f00eca7c885e8463030c026890d27461e84bb282310dae1b6401f82e7003a109c94e88a30e06230aa9cc3bb2261109e17387a1271224344618703051e228a118c0c304620b9c01c804d121a1e84bb2801d27463b3c9c49539253a57242138f79048606dc14c9671005e20c4080967707762fdc5d98b9f17162fb45ac84970e4a5d52a9cc0c30462013476793890e1a0404a9c8d872bf20ec2a9cc04d121a109c41a884d1766302ca79cfdb2b591c36afc83b8851f00e401e82c326ea0ee41d8824302024b42118c04d018624343d0976527464e241188425007e1724b0f86992ce20bb47d3828f1b0e0ec2118c0c30f420134486803b020e1c340ac823110be4114a79871f1136228c14a9670a9e7173c38585aca08b1e8464c4231809a030c38683f9020e24343d09765274608c44079671208a59da118c04d01861c342f4804d018624343d0976527463b3c46188c529e60bb4118822b2ce217acb4d9539233a06d2a79c04d0bd212d4b7a83f9020e243444e88a50e1654e4b7f83b7208b0eec5d98713978653cc5ac470d820e00ec48687a12eca4e8c2f594f90156217c0b488c30e1a1c4cb1585ad0ad6226a767c04d01863b3c82295e7009a56e406154e7801641f2822c04d208a1b6436b80c30f262434bb2801d007e0b9c69e94e7020257041dd944cab83030c0268ecf208a24343c997650d7e44c65d98bc316b2392458f50459d9e030c3c9804d121a4114898803d084a590cadc95c0ac8717243c9890d2eca587c34c967110560bb47d3561f8e3e57be4af819702620eca898c04d0186411476791312bdd57e62f58265271d57beadc95e78f262434ae0c38b118956e63c995a3921a190c4615131809a44c43c9890d2eca007401f82e71a7a539c34c81011cb1539e1738793105600bc21381cf26ea090a898c90d282a597c2f48db10962173c38c86430aa541163c9804d121a00ec01c88c3208a539c42f86990e1620ac44d5045a82a17a4a7c965f1b62587a767c0c3009a2434ba58ecf0dae1b6401f841b0c3a4972767c04d0186243494f974b0f264e2471b8ecf007a1724ab3859f0aa61a64b38882b114a3b761488c8e9d9f013406193891c6e2434ba596990e0f17ac380c0a924b9030e457815b009a030c36b86d91dba244438387010d2a59c401f82e385c65d22383c04d01863b7448886bf288e3b3c06186bf0e0e4f1a668c387032a44c2383cedd208a545402680c30dae1b6438389110d7e3f1400f8bf71786334448883872ded1c1e48890cd08220dec383551784c648543ee4edd81861afc76e93c6a75f190c92087ab11853b3e5d98c0b17ee2f0c5cf8c0517da37749d78ecea9e7315c58f4b0d92062c3447d4edd809a030c36c8edd0bd217ac3328663001a322494e96b89dbb013406186d70bd617a433294f28187013429995170186568a574c01d0491030ea8b804d15d224447e280c307f2104476e40c3809a54b40268ae912223f14a8b853301861044adc40c3809a2ba44888fc52a2e1adc29980c32b73578cad2cbf716732ce45ff40c38bd60dec06183411a6217a400681b32b95545ea8b8bb315d217ac2f4800d2b4a1054209803f0a8a5a9cadc8c88ab4b17ac2f4800d04d62eccb8d95b91e5d50ce17c9432aa2f013457495171fb2151482288592e653f662f485eb2d4e3f643345517a08a1a64b38921504c65ab4b5986612d752ba6574804d0a66545cad295a3176617a42f5800d04d6570494e84250fbe542c333944cab8317ac2f496b91fe6199c41a96a70fc256b2ad2c04d0a66545cad295a2a7ff0ee413281b323e24ffc1a055a5809a14cca8b8bb30bd217ac006826b2b4a55fc2a296a70fbe56e63f088352b5b2fdc5e18b9f291a2fb2ad2c5eb001a5ae47a381010cce361cb5355598a8a55faa8bc04d2a2e59c434a85e90cbe4e4412f81cd076e4e348d5552d875e59c2a8bd51715d254b41fc93912ab21094b1881cb1db955660268533272217a427486b72afe556408086670966170c258802f297a1e6caafcb8b2ac60f4c60555598a6619a4b2f85930a725564014825f039a)))) (q (q (q (ReplayFast.packedGroup 6 0x544c2cc886929ca12ac9c88c4d1eb121a60fb9390909b167c2cd8774903b17ac2f496d921491d4e3bb85a30ef51ade04b87810d6e20743a987810e22154c0808cfd0eaa1c5c47e47538a222044b4e875311e62ab443487dc903b3c2c3a983378aa6041c19b4753902245543aa87178956313235bc0970f02250c38885430d6d1c461d78c508d6f17ac2a9810119fa1d5c3aa8f572c9616b6b6c877a8aa719a472c85671b29150e408969d22fe1d52213d38b2f3d106e3d2838928b508c6a8a846483ff5844a02415b921a1e84bb2410986fe44ca061caf71851025e2f188af02b60134061809703fe5df43cf8b610dae0424a4741ff809a025c4888fb1018618fc8668c39072607fcaec8413122218fc8c894b70826105422385c5007d07fe02680c3012e18fc8668911187223d4a51804d012e244467f80c2821318fc488905a812f0134061863f012e243468a41058e5a1f1a04bc3930186013404b8105083608c408495d912061a5c47d81ff07ca0754b1893908463041404b83f90186013411884168837041404b83f9009a109c20d84d5981612ce5fb8c0517162d6459e83d305b6078c544441b809a109c0618105012e0fe4084841798160fce5d98bc317162d6458f83d318ad0cde9c881cb2cf9042631f801907124fac212803d07e5041604b804d018618fc9748109234a107420d803f0bd2151408285eb27220ce4b53826b1c1206d2084c04d01860424118863f25d2006c04b841b083a1e6481f83392abe17a42f5807b007e00342a2826b036a1d4c9cf41098186013431f92e9012e106c20e94492e960e04481803f020a36dcaf18bf7180a2e2c6058b3d2e9a4b52082c5452722322472288350fc22fdc6028b8b17da479459e40978726030c0268105012e042411895d9012e041402680c3021208c45ac8bb309da1bac326820f17ee2f0c6028b8b17da302c58f938b0fea0f4c17c91ff14aa50cc72484990d1627644ed8c611d6e25f49ce93cb1db104260848039007a025c08283930186013419b95d907e718fc3d280192eca0e249d3871727510cde04b8105009a030c481869711f623dc7b383bb0fc22fdc5c58bed16b22cf41a695f68213025c0828393018601340848231066e1e94aec4337809a030c0848231012e041431f83370d6e0fcc01f86d70b8a17ac20b800d09660ecc1d8895f04be59c438d44b3abc636dc5f28b592ac21c6c33591fb1815105e2e284d50a8612ca1f9c63f00761b6408385eb015605a446187110e2e19a42d68eed082d0cde02680c3021208c4a7c803f0a8a17ac2f4800d1e8e5ae42a9939e8213025c0828393018601340ff95d9009a18fc97f4097820a0134061863f25d2025c8d28039007a09a42f483b902125462118c63f12061a5c47d83e7189a172c8ec40978c7e4ba404b81ff1c6e00fc36b85c50bd602a48f883490202257c1048f5907ee0ebc38d41ffa92614ca04bc63f25d25d2c1c0890306820d0c71b82091eb2025c9ff83bb0202361c0ff9562820b01340618799084e207419b881d020a013421380c30f3208c4426820b0bd60fca426c5eb084e38dc31f80a923e249744af865f0cca171438d42318462013240ec81d0bd600e401e85e9001a07cc0e5962e906353247f9481d81860134213879904624e4440e81cb12ee14f43ac8f59095612e4017481d9df24e4229ec9771b0d105e29e851c846353e401f86d7082d0416026842701861e640828231066f0cdc084870c866f207413283b107720cdc0808d870ead2076663907c846308c482f44278d2e2c32118d44904161e6431f8903046200fc36b85eb07e6105e2a28fd90d32545cb3843f3882e109c40e84a309561d4c1f9800c903b4d1c3ac4427a68e1d5a20bc4170eb21d544bb92d0882f128c255800d066e1d5c1f9c4b9105d0cde55693d525a108c636c94f907e50416a248799009a18fc00c8389020a00e42f580ad2c350416aad820d03963d649aa8248818722bc0ad8231018601349c4890d066e10542088413084e3ddc01f94930b922b9c42595a3020a105a213c04d121a1e4c01f85c90dae105c22d8fa7103e20acb3881932629105e2e486d711460bbc22596710e3d0cde061804d271208c4213803d0072105c40e8f7710620cdc4268ae6866f030c1188427103a01347bb803d0072105c9c48831066e2b9e5f295e317ee2f0c5cf84c5221920c61bd8d310bd602a240ec2e9009a24343c9881d1a7a0b0c8c24427818601349c4823107262434418883518fe3ddc00f9239280a56e4213803f109653cc5a282f915cd31fe026890d22521e4c59b801d1d9e5da442f85c90dae116c69e8fa72a2a3dcc415445b921a0bbcb38871f08b62312418c0c3009a4e24118890d103a3ddc00f8831247251b4adc94930bd602ac7a0803f020a484463f9567230b54541d84ae797422ea45c68ae7174d04162e4890d230a0414b3885e90e3e13a40c9974f005d56e6b0486d919a151b6b879732a4730decba58d3106824c64a364831809a20749c4890d166e32d4a4985eb247202ac7a0803f0b92228c44d82ef1062559e2f485392b7148e6a4994f9007e1724ad1889a9eef24343d08f772eca007240ec04d121a44a43c98b37003a3b3c40e85cf2a2a48e482e9347955a0ec291cc5cf2a2a207c41588912ce2064c080934702752076451889b05de) (ReplayFast.packedGroup 6 0x20763b786688ee3167c2cd8e3a8edf1a846288c4d0a17097c1db407d80fa025c28587810f1a585404b850b0f1a1e043c793910016002413585e319f2041c1db950b0ede3b2c0da450b84764e44005807d07f2025c2ec8415020e246c2f188c3118a0d2c28595e30d7a38dc3bb84e50a0607dc0d781b30eb20edc6db8c0b0776239c6028afd12721c4e5c590791679142e04b85d9020e1054abf83f904d60edc1dd891b012e230c2f1800b0a16139432284168a171dec64281d70a151c0e46288c3001600242d6905f071632140fb81cb0a1a090a2ecc7071a52322c3bb407d84760fe404b85eb2722002cabf85e3066e1af42ec878f0f1a007c27296ed0efa041c0b1815903660edc5d983bb07ce313403e86a10cd231cc45d80d90e25176611d809727220cdc35e87771a52105408385d88d7b0b2442d45d9812e08ec9c8957f07f2075c0fb81b3076e0eec285cc0517162d643b88b3c866f5384b39826b11fa0edc0808c2a8477178c11d921d0bd6025c3c38337007600f442787531b261dd426f8595001a3fcc0fb81b31eb20ee4080850b121e228c22888c48a171e1c3818f1f1056399a1fbc497171d0cde2f580970f0e0cdc48793911b7600fc08383b3196a23141c3845329a50cde90e80970f0e4e446dd8cc7007e212408391f307660fdc01581391cb108ee2f18097066e23d42f5850b0bb21af411d9391103a2c343a9481d801636ac47a8f5903ee54542b796150e1b136ca7246bd807a3fa43c087530e1a52443ab8755035e15cc13786bc8e1b214c7f9904f09be00322ecc50b012e0cdc47a8fe90bd61764a48870d103a2c346ca4e098586216a6cace89012d20762ec8097066e23d42f5850b1fd25244386800d103a2c363c69614903b38dc26b96148e1b1e043ab87551c6e11ec2b9800d2a2a3e0a2ecc50b012e0cdc47a85d9254e39122ecce4510265cca285c337012e17ac20d850b1c1217a400685d910521c3440e878d0e222a262438b0c903b106cb0a47118ea63d64a8a85790b3216543ba470d807a167c42685390b3638ec3c7951527561df22ecc5e90bd6025c3c087532db23d6440e875909565452285c337083617ac04b85e91b2a003438888290bb21e3471b8cc70ee6216c15e96e305861c341d886672a2a0f7c28581d5070a091a2ecc3370836365438888290bd217ac2ec84e51aed1c4604b85e90bd6365400683370836578c3c085ad0aa6331c883810110b65b8c16181cd076200bc1dd84ab0eaa1f845d98be118162c7c0358e3488372414a2343378bc6106c04b803d00761c443c68d9310a620d426d83370bd617a40068c8515112c365d98be1180a2ffcaf28c0a951330147248b8a8ee30b6c544471188360cdc04b877104761c44b0a423b9f4a08ec95347718bd21dc419b809708363824b0a4ae7a1b22e623b8c097083638242f58337001a12d457395530b36434c334803b1e46066c7b28b0d0f1e1dc400f8f4111f622ec45e80e10682366c4184f3f85f22d32586c75303ee3d6410183bb17662e2c5cf8b5917fe2cf45f684970e4e070cbaa4ae7883600ec2f580971c12003476780ad161a321400f8337096a3cfc41a876f0b3e166433490d302023d943f0819b1e8223ec45d80d91062301417c8ae69e830f941d694009e7f106c01d85eb012e003476780ad161a321400f83370efa3d6462683e70a72066c03e85a70ae223dc45d80d91ddb2ecc76ccb9f167a2c7c9918bec9d9f080c71d8f250682167cb164b0d812e17ac20d800d190a0cdc7048775106a49ec5868c051c932ffc59e958f17d938262f588531f1d106e20d85eb066e025c70492a71c921e347228e3709ae0034744ccc70cbe4a4c42d4e49866e106c70492a72c2a025c722d4f92d9d382620d85eb012e3654704878d1c6e135c0068cc710b65b8c38695f902024b441d84e378ef61dd4163885a9c1338242f484e49c13176420d83371b2a20a42f585e91aef025c00684b5146a216c38695f92dc6040433383b10af235da6cac5eb012e53e42f4800d1b0f34147f94cf989ca31fe68296ec88371c4420d4b618e4e48ea20dc41b066e025c2f58c7f16c21e342f4800d198e216cafc96e307620f940ea4cc78eee08040d98e8896c3025c63f85eb08360cdc2ec85e909ca12d40068a3510b61c34b7186671c12434a51ac77d2dda06cc68c483199f22eca20dc711083508ee3508c4d18a21a8c61582630475106e04b8b61106213b43c7820f066e17ac63f85e9001a32140fb877710b61c34afc82bd02020ec4b6d841b005e0eec2a68cc7069630145c58a3516b20be4bab4a3597da2ecc5f08bc30d0644c436486c70dde28d49b18a0b0879331e464850d048d31fe7c888170a8223f48d7866896c30dfc79348319062025a586cb7f17061c9c7bf4ae7968a2d2c5a18b51169a1c9c9da4943980a2fb43f18bfe906317ac2f486b68e0f1dec9ba87748d6f1394642800c866f178c04b87810d6e246c46283370ea61c1c26d905f27223214101838a8e0f025c3c0881c866f025c3c086b7123623142f5894320be0cdc1c585eb0f021c1c9bc803929f2216a19bc6b7012e17ac4a18781066e3fa47dc883129223cfa418c5eb1e8e4e3a19bc0970f020cdc2f594f90bd200fc418800c9287025c3c085e90b5b13942d68c8c8d6f025c3c086b7007600f43a9881d09b6)) (q (ReplayFast.packedGroup 6 0x1f7a373cabd1dad1b86393977e8ccb2e94b818bac8837243c65a42b99a8e003206ac07d0d7e025c06a841b0f0e243c15c86e1196a23147ca83872a71197601c82128cb73a9c46242b9812e01f420d87870a660ae429ccdbb007d0ae606a809708361e1c487807d0a661c1c32d86e709c2176415c85390019196e2998c1f10a20ba46d48f790e125d2220dc07d0836041c0b3865b2d724e4232dc07d0836059c08386e10072035404b8213007200ec42d800b0cba489c663445b851209ba20dc07d012e106c2f485eb0bc6116c00683ab0dcd116e33285e30bd2025c36b845b2721106e06a807d012e1c4447a841b0822104c32d803f2c421dbc2d0928d0a651c4603e80970e221e043c685e90bd6178c332800d08b61b5cb0a471180fa025c299803f0bb208d4aa740d580fa1afc04b80d50f0e487429993911b7600fc36c86e1020e059c0b283b92d723c940d9877b0976578c5d98bc317c2302c19b8f7b14b6183229cc2351a8d14ce2d085a50ee9035603e809701aa17ac9c8800b0bc6199422d803902ce5ae442d8cc7244e28d222dc03f04ca0ee42ec82c90f1a0fce2728fe4875f309c5c542b98dce43ac383421384260ee212ec2bd05721dda11ac2bf05861dda06ac07d012e1c1401e803b2722199410193de80fb01f404b823501aa1e1c486884f0b922134451889b052a59c438f87190cd2190c22d895e81ab025c03e823504ba00ec29993910016178c06a891119f60fcc3c0878d128a20a400f83af0822334477644b5976e2d347d18b12887f2f0c5ac8fa3163d0ebea9683af2a2a31fa1f9c9110016025c3a988c5118606bc0d9863f214a12d441483f3087e111414e83b72ce22b9a1f9c753035e2134b5796710e210ebe29c8d5c81ab025c03e8235007600f49c883af01aa1e043c785e304ba14cc1f987710cd2040446083f918162fb46db8c051716591c59e48c1840600241a08ecf0b2a23021f9c09700fa08d401d803d27220ebc299825d01aa1e04414800b128a1e343c7842507e631fc76581b5075a19a42cd859f0ef931fe1d883b304be2b9e08086671aba00ba1f9c3f31eb10ebeb38865f04be0ebc1db8425052e080c25c40d5a722002c04b807d046a097401e803b0a661d4c0fb8203035e06cc21283b91eb2197c06a853d0ead035606a83f3877636dcaf18c0b07e6239a06ac63f09b6171446494630e36035400d4a89892e070c593451b971630147258b3c8a2f5ddc5d9428f974e3cfc28d425d87564e4211ac07d012e08d43c3890d272200240058dbb007e041c2f188c5118618fc32186b709ca1dec71c81b3076e0ee421f838a8477098c40787da846b01f404b825d2722002c2f18235122233ec11d87810f1a139432e85171d960a3a32ec00b001200e420a885b146908ee71b88c30c7e139211ac5e32722002c12e8097046a1e34272823b051e145c01c810710b65b4c1db428f835e06c4147877c8477178c9c8800b012e08d43c684e504ba01f429987810f1e00241dd865d0a2e00e442d8a3507f208ec605465d8776178c9c8800b012e08d43c684e500fa14cc12e8781105236dc00495e3035e0a5c3be9671106a1af46bb85a91816239c57c8eb710d6301211ad39104ba025c11a865d0a2e00e4083885b076e06cc3bb465d835e06c43bb828f8d7a0ec211ac09700fa178c9c8800b04ba38dc272863f119214cc32e83bb0696002c71b84e5001208d476585170072216c663937907f2361a11ac1f7299a216c15e8fe70d7a08d4147465d80fa18fc299853d0eae1d540e692d10a0259c4098871a882f1fac57343f395ee2a445f6963d2c25097604b93910012002c20b878d0bc6139463f809700fa4e4420b85e30f1a1e04299825d2afe002c004841507e5105e04b807d0a664e4412e826b0bc6176420e8415020e0edc1dd8a890cba025c2ec815902c60fe4005800907e618fc464834b082e361e11d8c0316ae2cec5f58b89177e0be485c44179eaa105a1f9c15902c60fe404b86b7003e0fcc3218ec32e2203621f9c3f32b59197604b825d0bb205642f1800b001216b4ad3863f273e1d5c3aa865d035e1c6c280877a951309ac12e85d9020e0edc0ac85e3001632243ba87772a16197427281af0eb218fc225c5010e350976a7c8d86847730145c58b3d17da1fd491a407d812e01f43c3823b272200240058dbb04ba00ec4278d810ea6364c3ba81f7040606ccaa9801f084a02b448788a30896111422088cb076e42b432447038ee6227a12ed391047655fc03e921d012e1e1c2ec84150bc6041c12e8dbb00162a241db825f036206cc3bd877709ca3654179833700161e1c50391ab10f21c0a6cac3370f0e1ddc3bd8a070eb246ac283887d04852a267dc8e59103b00ac7db425da72201f490e80970f0e08ec424826b1fc60eac3ed81010bb255fc3f08809076e10541dd8bb317c22e2c5ac8c0b17da0d3417c8681252a097219bcbff17da1c9c907407d80fa025c9c88337075620743c08b0c903b025c1d5803d00761d4c0fb81af103a585426d8d930b322a24a724cf9870e2b5240eca890eb10eae2a2885319110cde9c883370836197c3b7433784764e4404b83370bc6002403e803d0076109410187530f1e1e043c6801f0ee2207408083ab0cbe066c47d88fd117622f43f0920d01c2016c5d98b9f17fe2fb424b8727187d) (ReplayFast.packedGroup 6 0x2fdc0f19416ab5b289c6b2930eab5324d4a1b55a38c6a2512ac8c1af20a5559e9d98b1e9107149c2ed85e111064de403d5563895a18e4303805b0eb206dc19351df83861fd48ef555f8f1a1e645fb8bed03863422a9cc9d714a20d8c5d994331b9e01ac5ac82fb064e2dcc0db80d517a6480c5f0863f2a722cf40e18bed0f32251460586772a9f43dc2fc55398c7e4ba2705c3cf06c6382c193806b176654cc73c8b58aa5b12fc2618c24aa57070c7578d09206a302a68ac90f1a290e5633983949efb11b42674bb19efa2f445ef866d17612f1e5e38bd50cda48b2287c50f003d549e47c88f707ca3c5a85ccd211486472c19382ff1f4724841e88df09007491439988029e83472c17e880312eb1cd452143579f4625d41ab4ec38f1e2312573c78f15cd032694c81fd2a7a1e3c064955a8a9721342a549839b42260a446c5f717651c0e85c8bfe8b9b091c12282eb03a50a666978c110832322a04ac02f19fa3cc2038c019070607ec17895a91b86517401f818900e20a641458297039e3b0c23593eb1212244c31d80950ee614247a040959ee20cda038c01905e20e0cad4945d03ee17340c4802f03a601c4b6c84d70946148404a810b08d6058c09a80d6812b2234a694071870601c404a45cd805600b42e681d3095620ac3818520aa331c9471f525d8706006492e8246aa1715dc35a42e5831e3e7a0fdc1fb05ca091a97cc66d0d824be202bc0570019540601e803905ca091c6948460a9e730249418bc2812b02540c48f60a9c30dac17f805d06450ebe31a88c312220eba3d6ca8f0fd633cc39387ad1c39534e3c18754a96f2fb45d9938b187d4be656c8ad715c2332c6b28a850be64c3437a848725f1528e47b85710e4552762cc85a50e4152462ef85e100194cc617982b705760ec263bc35503c631dc73552a58dd62f0c7fe9232a32f294c6658a2d14fe13fc95286fca193070c7708cd500ca01b491e500587124a627d0ce1f2532025a70fc37f070a387c06a917717162d645d98389163e2dcc1de8c572009387e5d9837f16b20be41c48b1f070a2e2c1a58bd31f422f844a28c0b29b20f4c6e789d31c3e270a7d0cd2b1185387e1bf8b5907120e141a588c3114e0be45d98b1f00d62e2c6958be11206302c1e98677033134ae17c8b8b163e2ecc375817d232e19b49018c0b2d26334c52b8ccb12021b144ee893914fe301486089a51c163e8237ccd2b00fe2dcc37c8b8b077a0bec58f86eb012e2ecc7828d211412387c9988b8b06c605f460290c9087a0fe416d834703fa2cf2695cb730df22e2c1de82fb21562e2c58f8d2b1e091be65b982fb120a5a5c2ee8097176654ac67d86f8a91f1bac3048bd31ffa19c474a546d97a6518e2ee80d4939f067c151827b03de273c16e545b986a17daa02c7810ea65472950c3d305b64a8421a540186c60f4c33b8a54a7ff2bfc59f53dfa4ca0c829ead13317854ed60a1814106654eae18092349c2307bc0458e10a74f4d8c43a538b976658d45f64aed901e2bb444e5355860a2482849c9c104a53f4e3f28e2121263f4a999c7f10fe62522995c2d112a14c8e9e58f1310d549f63fd927ca60b06dca1b512185b6077c890843a99871d9c6618c0ea58b0d4caa58ad915ae2a3c6658d211aca53fcbc19009234a44cc4a9410b8312042a953c9d71cf14a56180872729114a4e24084e49e9f2e845af8b451e9e4b14bc0528d947a184a54cca991cd549ee40f889ea46f1dfc3ba439f85f60ef41cf5171890e17ea6c6cd8d22e1431e6658d21246e17ca507ca0f2cd6431a8fdc83f23f549e60db89f4a4bb5174106c1af041948e61ec88eca46b1c9c9ad522786a648128d7c9491be2249c8d7808b238515d63408574a43b49bca4e5211851609ba8d2c4cd2349483e16c87e910d94836436886b24d64d8a902c2f9183947ee0f59402a01b20ec80651f183fa40e28f1c7e905ae21b28d7c9511242022c99d51a58d8e18328c8c1f70ea5461624b961ca2ff124c4a94f999f32323a899c6c924ed44b617c97832609443626584cd18d21842876d363188a0efc21a50d3877e311285cc8d50e4e3b9a856c2db2e3142963c08706a13f1e3c63f508187764202849c49126661faa841d1e31c5d41e61dd8e789e7f23ec79f88f6a0b7223c15b87da9fd34d142334fe5905656da7ecc37d003251d27dcc79d2a4d166e2e2859b0e36033428f4fb78f0652f27dac3831f691f2e66e88b286af05f41ab932a8f931f243e54fb18a0e090a7d2c55d0aae1bd27cacbfd0e4e2faa25acb4d2bb612d27c8c1d71a653e3e31b912c9f07007c06b4f7f839a1d5a7b9ccfd005e23f414b87569eaf22c4638947c9e830bb41248299113d3cfe79190ec9d9f481447d47c9914e1f22761c2eb08c2089414e4ea78fc6427c4584e8987a645ea733cad319923aba72cc4d70a3939260bd84369c8b12043ba4e3589ca1dd26d5c1fd2ab536561b08b009b0f0f4ca804d778c7a5352652ca911a112bce57989e08a5732942954d5d9d1a1bea6a3c2150fbd2a6654c92b099531e646544cc7898a38321adc4c503c60d6c04292791c4531fe42a9082983f13943834b6d991a41f40e8802d09612b9e0fe837f146b518479349459206230a460c903212521465ad8b6d16462dacac88b708edf213424087068e232d7c5ae8b6716d6125cae1470990aa))) (q (q (ReplayFast.packedGroup 6 0x379c5d994dd00ea5a6c09d94d91e7509b6424878b113a3e4c45185c90fc217444048bed1016302c9c0803f030e2e7c4078f792efe2d64005979b04da2e2c07c8c0f06b22b6456b8a8f19e630bc24181d7267a379cb3bd49117654cf645388ab11ce0cc41dd96768907120c99e579b80725e341365799a722533abc6d515082a119abc0c1950c823ed2bbfc1fd2ef31e2c8d84cc980d6070c1a782f91cda332483a420d8f4218f49d1801d041a091abbac7e10fea3f0460557738e4a1ce45e9866d0bde2e7c9c58f032cba1f847e094d8aedf176c5d9576d8f0e5dd2bb5c643256524ee5e1893b0a2d5da65d9975d8cee2f4abadc71f0e3a1744325575389b63f7ab79c64100325bcaba7c1af040d5cee491846d0bed322e8f894c903fa3044645816306895cc635388fa9a0f0e0c683440d93fe308c206883d1c955c963ce8d40aa4f549c67e86ad07ce23ea7cec935145a39447ce84faae432444465571990224afe47b8755241315cc904511b90ca10f26d6d11b2036240cb8883bb2bca3bccb8d89db19b2274c617806b0dd64afc5ae8b7516865c647148dad12895c7e3148944ae37373ca198b40ae3330bc05785ef257e2d0c7148dad118e0e2c3c7809717222e5c46b93eea237240c31f901b223602bc1c588c6ae2323ec35690a8ae1f00f4212570d94a217d2b81cff70ad95bfe33696fb9cd2293c62e56f9a0a6120c3bd54378fea3d4a512d437144a42dab7bc17d0df95046191831f023e0a149405181914e22a478d874527760c8c08f82852821413600885be9597234c565439790224602197cad7185e078c1ae8adf18d61da4455833506620534397876d0436359449a832f010a022c9058921209a0e5a75dcebb1d490bde14a82f6abcb5794a9356f58cda334a6bcc06b1af15bce2e887a30a4931a664e8ddd098a3a943668c68addb0bc43d18f38a67b1e2c99e55e5989e57924abc2fb01de020402e91bd12ae276aa91c2fb2a455bae5408a5124055b8e70682f92e79339e3d08ce6adc31e1c7b84e5d83c60d3c0428cc71cba505ab6dc6391a295b4e35393f6ada301dc0c880d8ad7f00a413194e29f5b24247d656b5918e23243d0891a841b0834124506d8c4e13743104c69811631a43b6876b107e41b27a5c6a51e95319e3f48c669a3f125c2dc8d1f272553a6a748ff4ad63413ca6fd4df0ef55abe00d8526a993304427081fd0f0a1d4c8f894cb001a3c94a648daead5b1c643908133032d5a9e74c88b09abb2f4c5f08bc31ffa35749874f4186fe3efa61cc9110c7e30e2638d38d02721d6c2b9847d2da200ba3f5c8b718e21faa401ccf31996233c95b88e50be60a1408f855f1be2009c50e8ab12d4e5ab41898f411006290ab56c003008e495424e56a7999617cc46784891e83332c2f9855f221e3d04490553b919e000c022953b0ca6161e2c38534ab2f19b4acb55adab5a3f3ab50c2db0b7200440be86fd15022a0c4d98a2b1d6e394427e8765255d089682784e122ae1e047ea81af044a2db2b4cc24f0741434e1e090d2ad1b03545e9568b9ee22124a6787d8a9fb53f401f567787f20eca71ace45109a38d2b35cfeb1815599e2f493910406414ab27c5e90bd600340fb9052ac8f002c82942f384ba0bcab21cbb32c7b19b45e95635909258b63ed826b182d466e8cd84fa96a31c9c5a8562b876e0ec40af929cac3f2e7424b8bea987f125c61f4c5997162d645e18b1f18b22dcab08d0951dee3232afcc6f717c13fee87c8ffaaad31ddc3a99568abef48dc42790a496d324345b455e7a89602fa261c1e3098620f43b655dba86a5bec9475471a3e651c41d94ecf8d4e3b3a9facb8b16b24fd4605552b989a0eca91ec7a1120242526b4c08525d5125658f835105f20ca44eb89b315222cf41c5838f038610a4736831f06462ecc1dd805d023e35a46028eaf17fe1254482844918162b949fe8b72892b3abc0e1952b206a2fdc605903107b21fd45cf90af0e8a125491e4d699a2a243c5cf8d25002235a45fb55d9a9b227129fecf472921357e6af968c9c4b49146fac7f727f9357e276938b17662fb45288d5f1bea2f8471281c32bb138965288bed176613b49c58d5f1bea2f847128a911925576659e95c98bee17cc03586812f322c7a712c7270be62ffc3358681181624049fb4df59abe13b49c58bed2b9257645c58bf71eee1e1c59b8eec9abf13b49c58bb317da29445488c051abe2f847128c0b27da1fd43a1874b0e561ca40e28c3b0bed357e5488bb3145629442dc8df509fe2fdcaed90d919261fdc3fc97831abe17daaedc00f14a22a440db81c3038a2cf48df8b592bb61d0cbc185f72012357aaedc9d714a21f843fa8c0b0be619ac85188fd127e0eeca1980129beb2ecc528875f012e37d2712ca9117662fb49c98bff09da4e2c4eb8a511206406c5c58e252bb65d2c3218b59118639e40e185f3167a19ac3c788f717ee1f84a3e4e2597da2ecc276938b07a6389460555e591f6206478b4e258776294454885f70be60c743358e2521b137d66fa8bd2ab935724276938b17662fb44eb8a912bb6056c59e83610386476c64955db94a25772aeccbb314a22a443928c9303862cf40ad95dcab930f4c1de8c0b27122dcaae1d30f17a547be04f961a9e672fdc5ac81e3069e0be44728f3315ee278c8f795b8ab83075ca0b55b996b2) (ReplayFast.packedGroup 6 0x2d2c5da93a106fe4a7c5c98ec317aa395c5eb4bb997362ecc7b88dd30cd62f9c5dc878f1d86230c1c4864897cf3d9c9d08bbd960648b45a04bb997362ecc7b880d50cd62ef45e48bf117722e5c5a785b920d24a7c5f34bbd97362ecc7b8866b173e2ef472b923317ce4a7c5a94bbd968e2ef4540929f14a231745db4b9b97663dc406a86b30cd63fd45cd8f6724862fe47bccf79173d2ef67348bbc97cf2edc5f3923317c53de65fb92a518092fe65e28bd717b62ed45c982f9098a395ca3c8bd520c22f625cdcff517663dc46e980d50d6619ac8fb8da717c20ca47bc832905f237a452b8cd913ba5c6c1dd88f90fc249fc5cd8bf117f23c0c6558be6a4ff37a46658a7f245a57fa7bccb1116322c247348a81150a29447bc8c5d162641863cd9060a3ef0ca47b8919d8cd624ea882ca8f19965e5a7facec307123dc46e9866b2d253dc67b88bb29ef32c3c5818b151ef22c5a7f0c72d05f2234c0c24bf9979a2d4c5f88bf91ef30be494b4f719ba603543598ffd17a62f849218b1f1e77480c720cccb14fe295c4ee8da7173e19ac58f801d1dfa4fcc5ac8c91286606dc1dd8e4111f13bf65f08b8b180a397e2dc96f69c831f846d38b9f0f42206c5f68f0317ee39040fb8c169c83090c43e87769ba703545e98be101aa1acc5d9890519f63f042bb83e32a8610441c28bf71ba63ff45ac922505f239026e9cbb31ba602bc06a866b0d66241467d8fc10aee0f8caa18411070a2fdc5ac82f912764894720d7731e7a2fb26e9cb1f1766035433586b3120a33ec7e0857707c60e1435a813308d60bc45fb8f670a9e3ff45e18dd314be31ac5cf8e5715163f1c6024dd3a61e2e7a6cbc3e30761324617c9476928f025c5fb8b8b17a62c7c5f68c050e4a0f4c33b92b71b9a2bdca9c938a913300ac40e9317076520367b294708fab2fdc5c58b59167a3c045b94707974e32445d4468f84d60eda2bac67122823d4a2b2c9130d1d0b2e01f82012a422154165453f84023f9c3bb44818a661c1a1afc78f2c9d0b9e20a83b0846708cc23542b98eee1d4c42d426d8e4e2fb2115c8e5181501d6604977f04561f844058c0b00ea2dccb2a82e7045b2b646798afe80eb08ac1168075181209b4458878b10920bc4451880d2a2a202c6058f930fc22f84bbf8ad915ae33cc6178f5317a6040415c8d970faa15f403883b5220a0bb61fc843e8573302c7a98bd319120ae42ee975e8573302ca6d88e484db08ac03a977f16b2083c5c5826d1016302c3f08be110122fb4604835905ce2b646798ad7185e3e4c088886105f24cfc98d8f6d0d0a251a136c22b1016302c3f0807517c22124bbf8b5918122e2c1ac82e715b233cc7a98bd30f1609b4644939084db212440582e715c624e4605880d0faa09b42a383d3086a0fe47f982b885cf22d4604426da99e3dc2115c22d2efe2d643c5884918124e9444d889d17160b341ac826d18160bb411582e685db2e2c5ac8b7322ee0c047fa8e4114110b9e424878b045a2274176802f04da302cbbf8b5918124e945c5835905ce0b3444d807517c221843ed87d90b2615f401f80f9181e2b645718d2112720d7c1d983bb026a04e421e93f502fa15d458f8bb30c761784303919d26ad0d7e1fc83d3086909b6424878b045a2274176889b0fb61f642b2802f23621dd481d978b299d08b603a977f16b21e2c4248c0906be24244058b8b0fb20d648d88775109a07dc24088991ba600b4136822d182e14fc2724dd38f160d7c40588490fb246c43ba81f71132075cbbf8b59181224245c58359005e5afc5b983011dfa27a493f489980565e6229fcbc310161f64604802f1fc2159c2b28ffd1cbe14821afcc0b00ea24641af87e10f162f8460491b103ee22c456c8cf31ea614ee9c88bd289074e2cb01435f8f160bc413680752efe2d644248c09113e1dd425d85950ba601c48828b1f17860d7c042928484db2124406889f045715943ec40758f1621246048075045609b440685cf113d09b66048075120e5dfc5ac891317160d643c591b103ee09b43f08c0b2722536ca488bd3176619dc740426da7225a2a115c913120e226444782e705da2124115802f04da14ec01f426d90921e2c3bb82ed109208ac017977f16b22e2c1ac878b03ee08b43ec85670a7e1dd401d8c1709762f0c27285270c8247dc942422baefe2d645c5835918161e2c424802b04561f6c3ec826b04d908ae1668b8b2efe2d645b9848303ae5de203ad77f16b21e2c4248c0900ea0b3417882ed05ce2e2c1ac880f005e08ac01f84250b92226c3f0880b181653a45b98dd3116a2b646798f3b0e3e1b5ca6c8c269e770644af74dd39816374c689422b90921e2c11587769a2719acb3894d911c9203e40685cf113508aebbf807505e20b9c176878b109207dc115822d101e202c78b87db0fb2226c47f903b0aca3132407cc0916b22e2c1ac81d71816303c56c8ad719e63484617880f0fc23e4c44881871a264cfc5e1866b21b61c7a689cb5927ea505c02d807f010a035c58f480f90921f6444d856504d9120e7fa8d131ff501d63c5884918123de403a977903ee21243ef826daf323dc203ac78b1092228c2e4889d0fc23e4c2e8880917da202c9c0803f173e203c7bc977f16b21f541368777030e302c0eb81f720765e6c00680f91716303c1ac8ad915ae2a3c6798c2f267a)) (q (ReplayFast.packedGroup 6 0x744648b8b17c236741e9817d27d22fb470e8bf7098a51c48dc8a0b15022bdc7dd843d224a58dc90c82a512a2272ca0e4e1daefe37045ff82cd1c3a4b4c21e53e9a7461e841bf80af2a6600749f4947783965242a38d3a3121a4fcc049c09318154fa6124888f0ead4de61b5835106c630245ac8b8b121e4e8a6bbcc0b17c22f4cb358f531cfe498264fc05b00ee59ec190440d921a24446028d6317150ebe5b985dd0bb6524480e8bc3075e35dc0e58b1f2d3a1d5c3ac8c0b0fc217f41e48c9f11923d0457b838516b2278c7148b8a875f2dcc2ee901d05f62cf49f48c0b07924d5c3f083af0eb206dc64f8af713ae0c7c1a58367119218f458f43afa42a04444048c050fc20f2459e85dd203a524417d84ad0bfa2e7c46188c926f20d2c48883af17162bdc57c8afd05b64b544eb8eb7127253a443a883520e610f438985b52a4a050c1fe8c45081a2fda9abc7550eae4d2455693570b3e1f6a9f4c8112d3a1d549a48aad26ae167c6a24af38f662fb457985dd29224f6c74a8a8b18153a562ee949127b6202460288130fc209ac5e98b3d07260d2c46d88cf274210a41bd95151d2a3d1c17386350c7217f4209803f17c259ac5cf87592e9e1d4c799c5b91e654f6e13587551f5e4d5c9cf53a197160f4c3f08809242a30146138afd12721c4c1fc8f4702565ae2579c34b17da35dc1bf8385163e2e2c5ac85dd0bb652445e1826b03960214b4e8757036a302ca6c87e103ae0f4c5799416a6f3218446188db12360e146a98e9529214cf63a9877b20a6592ca7353178e8e318456f85ef1dc222dc604809717a619b433b8be1252e302a952d31106464cb419382ff07a2487a87ec94921fa487a85cc36103861c945478d211ad61d1c98883230abe124445490b8a52f240cba5527fa4fe299c5f0527f8c1217bcb4b8bd3120a19b4360927f173e4a5c1f18b7305f65a5c80e8bd30d8219b437586090bde24147e2865b17ee4c3c52d8ccb14822b2c2f9864f17fe121c2948396a52f5a5c5e986c10dd618242f7890519562ffc94b8b9f1f8a2cf432d8bf70e5a4c3c2628a5f278e31ac8948e2316b1196e3c0865b19614a5eb4b8bd30d8219b430485ef120a49fe3cc9107196a24ea921c0091c724de42d1885aa457378c56c8d2100d61fe4b0e806b06d64cb43a094e1064e048c90f51f7920623da0abc15902ae0d228a0d14111c946763c8837f118a232431f891aa32f20f4b8a886aa2d31c9439581eea28700ecb8749df97da2fdc5ac8b3d069e277a830c923091e31124efc2f91ad6277c62d4ff58d6604ea7d7c7db0b3e1f727bcc8531f5d3dc62f285e30fb61f7c2b585489eab0f4c9ed4e959186232422484551e8d382e1bb8d309ba7313448086af2709357631e8387119134ae318886117ee2e7c37587b3106e58fcb348a9d157e2fe4667c38719ad2fe69588b8a97cf00ec01e842297ab4e2ca1146f9980a2f841ab8b9f17ee1be45d98bc7812e2ee6b1e92a48df32f0c1ab8b9f17ee13146028be10b7218f4a6a8bed0e4a17745e98ffd1aba4c3c0ba817b1d8e296c52f883f107a2a3c5168c23273a52cc62243578f4a0d5c5d9863911920d5c5d9953316b21e9431c88c3120a2e2c4808c050bb62ef41c48b1f0bba2f840be8bc3010a0d3417c8bd31ffa35a474a8a5b14c629743398d2113d224e454091c32536382cbc943578f4a2ef45f085ef0df20dfc1c483851c3e2d6458f8b8b0c5a01ac5e18357010a45dc8b480d51ff91be62f787a5177a2f845dc809701aa2b5437c4bb9a44a1e945de8ffd17724b9c5c54bb98bde10a45dc80970f4a2ef49d98bd317c219b42f79692977b240c9944bb98bde3b0c56a890317c25a4c3368bd301aa1be245fc8bf1c3d2e6e6028bed17fe1f8ca5b4b8597c22ecc06480d50d662e144808dd30cd62e6c5dacb8b17a6301458f8363240634ac6658b5914fe0dfc72f9225173d2e6e5d980c901aa1acc5c289011ba619ac107838927d218c47df929917da2e2c6028b9f17ee4e2c3b0cc5d0b721c947708f03038a1fdc8cb40c981aa374c3358ffd2d260e240648b9b15aa2ecc3c780d50d662e147fe88ef120219ac5f08c05173e39a45408a9114a24e4c3b085f2973703543598b85120219ac5f093b31ef104261db83b102be1092064c0d50d662e144808dd30cd62e6c08493b301922ed406a86b3170a240460240c9871203225dacffd17ee2f0c5f09233173d2e6e5d98b5901aa2f4c06a866b170a1acc4808be11ffa2e6c52d8a7f1786184437b807f02d63d548a14b9b9786374c5c5839301aa19ac5c286b312022f8466585f3090e5e0c8878a411ffa23cc4778c0517fe2e6c1e78bb50ca2038c3478bb901e2261c496854d20121ad45f6802918a52ee69ea8e8d2c6d2ed62a8846f1be228cc29a85b10b0a333ca454b9b869a332c2fa8d2105f2431c73c8bed036e1e6cb4e4b8581aa19ac3598dd31ee22e145cd93f3233a2ecc06a866b0d66374c7b88b8517361e849f983891ece3b0c5ac8bd3173e2f0c5fb82f91bba395c52d8bed15965c645ff4b9ba4865a4a5c2cf711ba619ac5d98b9b176a490c5f08b8506fe2ef25c2cbe101aa2ed49218bb31b4e3dc46e9866b1e7a2ee45c28b9e97732c4c5e38b7e970b125c5ea8bb916f65bfc5c24bd5adf62c625dcc06b02fa48ac2fd4bb597362ecc7b8866b1772) (ReplayFast.packedGroup 6 0x186625a8901224601343cf85ef0c9234ec0c7804d111612d41bd85ef0f3e1e8400f89011ade3ba42354441896a17bc138890111f223dc70d84411de113c625a8901224601343cf85ef0c920dec3d092bf10ee23dc335861909e2212c5b0461985920b1cad580c5068d13c6783803e896b0a4c2f7804d0f3e1e1c3d092bf17da2e2c59e8bf71dda4e2c0e183610e4a4c5a222c66b07762b4219ccbe516d6290a149d2bf17da01343c38bf7009a1e843cf8b9f11b60a4c19c8b251682078c1a78ffb16b627dc056972a86730a4c5ac804d0f421e1c3cf92bf11b62cf43ea8f01015a4e2c577429393c22a3c392804d0f421e7c5cf8339088a0a4c5908ef3038602b46498b4486732794635893513c22a3c3928b251682078c71181c3069e0ce410e429393c234845478901257e01343d0879f173e52142228b21052635ac1dd8e76888b01343d08b3d067b2794635893513c22a3c39281e31c46070cade833989e244da179cbed16e62e2c59e8bf7203a548a147cb9516ba2c9c5ba9523172d09c60268787030b177404b40ad9202374c6e240ab807600e442f404d8156240405688c5009a0d2c40587e1257e2fb40c28b3d11f60eec9c281c316e6371c77141858e4e2ffa055c04d1a76240405688fb07d64e149d19177101658e446188c506964f9477983bb257e02ac3148635030a274c61789c304e22d4425a4185ac7245dc779828f030902ae1ab80aa84e33bcc61789c3177612d2055c04d1a76240405688fb07d64e149d19177083e202cb1c88c3118a0d2c9f28ef3041e04c409583bb0fc24afc0558649050e09c45f28d81270200fc14789d3185e0ccc198807f03ae05a430c877a851f0a3c3938b83162e373c5d542719de622b44ee8271051d0a1e7798b410ec62cfa138cef3115a271c4bf89dd19b24fc45d991d5161243fc5ba40ab809a34ec48080ad11f60fac9c293a322ee107c405963927ca3bcc098812b257e177491e86e30bbe178400680ab02d209c45f2818484e3464460f4185915a27a421f40ad84e201344118f1918a24afc4058db3120220c40568b8505e24e8c9f28702815b4afc026880b104636cc62888311e3209c469d8137026604b49c687e112020a1c179866b015a230c5f28ffd17a62ffc4698a4314b60ce45d387a9030a362a19cc99d18c20ce4a8187068673271c66c899d18c237a4b2e8497067235acbb143399602191459340ad9de64cc4a2683b3076e111420a826f1196002405683390e150bce19e8287a57e013440588231b663c64138866b12020a1c179834b06f611141c388f5222120c6026827110463c6495f880b1b66240477b88c5118618c4418837b199a111447a9406906324044618631009a208c78c8c51257e202c6d989011dee4afc5f08bb317a62c7c79d8eec84e301344118f1918a24afc4058db312022314461827127ca2e141bf8ccd0e0618b45f08bb327163904ae447039ffa3162138c04d10164afc13888231e3219ac5b092bf1202230c4118f190cd61f8419cc64506710cf602692bf1202208c78c866b0fc2408419ccb3d17da2fdc549851684e309c4026938d1a7604b448088c5179648ec0314271809a202c411938d1a7604b448088c5179648ec81088c302663c6462892bf1b6620c432481d51ffa1b8cb8b8339067a135c28488a31b52320c3b9827102d206d4050c0a100190cf67ef8c8302d20cf43bd433986723e6c5b98703178520c64118f19257e202c6d98830a4770ecc20e83392ad120c631688309797240446288c3009a34ec09988231e32314495f880b1b664e343358bcb0716119c7c1862d2476320c20a94079de620c291dcd8106553e0e7fe893a97771c9c5dd4bcba1a22d865f68bb316c22ffa5b5d52f16d6235c5e54ad197da2ecc5fb91310e4a5df491d470b9f061922149cb4d15a22c82026c90111ee23e409c88c51186501c0178cdf05262294385977b0c8a18e42848e1b009a4e446428e390715501e48088c5027200b49b386ab0d5e15bc2289407170a0fb295fc81b0f26240495f5209a41223daaffcc2f087d5286a76802b02665282af7c195122611aa503c795140d0a2623095cf05120ec2ae7c2f5056e0ec2a54d4a91e2d55360ca937b2a9952a61f494a8ab570ba4ad5431b863617daac2c1950c821c8a7d1d32d26223e8c1934f0d9e1a108c38d803b0ba9537ea6f87749583498456092b0aa87242c47f550b8036539aa0ec8fb2a1623e2969d2d32839549646488c50c52246aa75cff3182d539eb81856d0c4200eca754e738c5a1e6473984dd22ae16642b653c79ffa4f1a70dc8f71c3623e2a67c5012b9d52de83e88c507164344b588b6d09be592aa59c1d7267951e64828fc4a0bb202482e547188ca11ac15d82f4a83b204465588f7027200bc14b8c7123554fce9f980d5189a15248aa859f170a224a9f9c7dd26922ab46268b8522a94fa63c793b8a5a7205c47b8a3598e615cc1cb49f18f1607f451a834b06fe27c41a4807f18121dec3bb84bb190602949428bc2a51b4a344e349f1946a0ddc1bf8c0906fa2fb4bbf8bff0e4e07f43c583f90ef61ddc78e8b732c722e2c1de82fb138a270c4f889d3074237ec782824b036e2ecc0da9490946b07f43c58a34a4330df4ac251b98c6a326270ec7a126f22184057820f0bde4fcc9d1953306fe302c487890d173e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c2f2884b182d21de2ed8bb31716178c428d4d92eba20c2425c26b273e1f6c7d793f90a92217416488990c4120c60358dd71ba11ea66058bb3163e5d7495d94528e071c0c6ca8b068e070d9c1b18b248b2747e41dc41978bb618a4463837f118617943858621014a1c0c2c981970ec71e4c7764197a9da52840cb45938c52231c1a588c30bb6178c2f287a90e321c742d485c90b26170c2cc895f2ac2065c3d584b111f60ecca6c8c0b0d565da43b147a98c52231c1a588c30bb6178c2f28db10f52065c39085c90ade1eac14986ba8f5319ac3568133025a04e4a6c8721293a0ecc2d485c90b261eac35587639816514c57c8eb70ec61f643f08c051dae2cf23b1cc0b28a62bdc4d989770eb606dc3b18b1517e22e5c6b18b328ec73014ba691a910a11c2e273859500765ab2381c6210676231a36fc8d317a11aae5bb8b0723922dea332cc172a423dc230cc1f72999165e27180a70c41111617c96f487f72c3c5e48ba317222d24b0b8b2c852701342228825104e33f42cb85e3096a1f843c085db06b60a4c48283fb2c862f82149c445104e33f441285970fc2176c2f18781096a0d6c02688c7052619ac1fd837b17c218645fb43fb8bb6178c1fd8665173e2c7c602974d0b7221ac5628a852dee2e2a332cbdb16222df45d28c7b165e01ac72590cb0be90a4e222882719fa20942cb87e10bb6178c3c084b506b60134a8788fb0776337c1fd8c052e9a2f845cf85b910d62afc5638a5113ae24e4149866505f63c122cbc04d12063c5c47d81312aee1c72222c5db0bca111448191f711f21aac78b8297235511162ed85e30bca1e0425a835b009a1b7c47b88c70cd636c41a5875b036e165c1bd8fc11de62dac3818707088a334c86a8b172e0a2c52383cbad16522eac5d48ceb16891c0e5888ba517262cbca7789b48b2f1e0402683fb0b2e2f6c5888b7d174a2e4c597806b1ac617d466c89b68dbf176c2f18781096a0d6c026890507f62f842cbcb9f163e2e2c2cb85a7809a30122cbd74d167a16e416d92b1157e26cc5158a24896b0d6c0268811096a1e042ed809725a6241460b85e50bce13c4b2f914d155a3ebc3ed854910ba00ac2b4803905920434b5c960c89e3179460b8811072e4e7ca1f8db11e1e4552274c81127f20e5c6a587d8896b0d6c2ed854286b717941ad43fb97022c545e48bf117522f5c5cb84b50cda169a1adc5db009a0d6c04b94790f364ee4b8f859707f613c45c08b1517922fc45d484b50cda332c2748a7f1b4e397c5cb43fb87f61e6c60a969c89e30d6c27885970bb6025c3cd93b90c332d645d98bd3163e2ffc3368fe089e30fec0fa8c1687f7176c1ad809728f21e6c9dc971f09e218641fd8ef317ae2d949f88bc513a6235c4e183570e5a3cb45ec4619a77201341bf9225003a091caad82bb22b6532c00643fb8bb601341ad809728f21e6c9dc976f06ae0fec5a98b4116922c0c5a195972406169e5278e5e87f71e6c9dc947906b65d9c278976f0bb6025cb8f83571e5a2ffc1fd81b719190fee77983fb160e5bd45bd4445979a5bd458c43fb96d63bcc1fd8a0b088a274c4ed8cd90526363439689c2888b3bcc736844487f729444eb8293088a0fec8a544f18bb60d6ca3c879b27725c7c5c2950f0b2e13c45d945978f365c7c5f044f18bb6025c5e985db012e13a633685db009a2ed225acb151792480c5eb435b86b6321460b4445960627d458243f78d86440a1adc4dd0bb60b06ace8c1685272d8c5af9203160909c6297950c818b0b048ae92930e1102b602686350b2e231a026c04d0f0e2fdc138829312020d6c89183f70c4a18d47fe804d015a40bc5b592bf0f3e2e7c3c38be516e6110451e86de815b0314056435b818a0d6c056c0ad1765110617d89c686b74afc02687a10f0e0d6a19cc4c51a9e3772149c33905250d6e13882f2867311041ad80c504e201343cf87870f424afcb418cf7174e2e345d18b29168a2e8439284c51c462a6c5508a3d261e2e949c4901b1de60ce2220c04d0f0e2fda1fbc0c517650d6e026879f0f424afc1ad80ad1dd90d6e026878717ee3bcc1fb80c504e201343cf87a10e4a0d6c5c68ba316522c2c5af95032e260d9c00888d718e90d6e1fb87251de609c4026879f0f0e1e8495f85db06b62d0c5a48b3f168e235c262898913390d6e026879f0bb60fdc3928ef304e21e841ad8b2d164e2cac5808b23098a021446b928c86b701343cf85db07ee1c94779827103c60d6c5c88b8f16ba2c2404288d7069e481c19a435b8bb60fdc3928ef3163e0d6c5e143f7818a01343cf87870f424afc5988b9517c62e9c5a68b130bb639745db40c5809a1e7c3d092bf0bde3bb41fb80c5096a01343cf87a1003e2404b418195070e3344321960929520594aa643f7809a1e1c06284b50bde09c43d092bf12021104b4183871ffa0fdc47c844511ed110695f804d0f421e7c76c40c5896a0dec026890107ee23e447b9057257e01343cf8901018a43cc3d08ed887ef20844458cdf1a39031613885ef096a0dec4809123009a1e7c7fe86e30c9213c430c80c5013656ac01f83f7088220844458cdf08d50fde48084b506f656ac026878704e21e7c3d092bf11ea11942348cdf112e222c63988f70fb2169c3358be516d612ec274800b041235fca83965d1dce0fda30cc4f1096a0dec30c84410685) (ReplayFast.packedGroup 6 0x30c37585db0c62179c60b801f0f56586c04e819704ca082c01f966904d607fa0cbc6eb1aa5030e0bc8197018507fe0da874f1f5d030e0bc80c303fe517c60241ff8186169c1fd850501862f84602848102f218c45b4890d0f26231c59e85e329b2176c0ff8b7716ea2dfc17c84970e4a070c4e18a8d226d07fe2f194d90bb60be40ff828f197a22040c58ca2851f176c3af85e329b20be40ff85e5051e139c332809d0dba1882147c5db0ebe178ca6c82f903fe305c36d9143067a3fcc14741ff8ebe2f9452189e11e0207fa19ec75f0bb6178c2f2833d0c42139c2ca803d0b461c8438c81910d7600b42bb8fee867b078c1a5807f282e0cf45f6450596b212060bc8c170702120469b801e818705e40618505003e12045ac4505982e0e2469b8b58818705e431880c30a0a49044818be08a0b030c19485db10c20fec3af81790c622f8448193af0a0a549c636450591864b4c3d540c387f62f842f18c170bca176c0bc863101861d7c2f194d90652218460b8b3d18162e2c4b992d9069e114c1358bed2742212c7d786dd0b25030e22294d918162e7c5c58d5f01862fb21fdc17907f64fa45fb43fb87f62f84282804d180a05e400f848116b22cf45c581790c62240c463834b2e3e007c24085db0bc6240c289878117ed144e16d82f927162fb40e185131a465d548bb87272bca2ffa289c3bb077a23ec5b993431e2d14165f083fb167a05e400f84810bb6178c2f385e5182e14146028513168a2d045a48b57169e19dc1b088cf08a64a845a683f922ee1e042cb8c8d25a206c409583b88a2705e428285131809165e3c08c8d2db206c4b158ebc8a27176c2f185e517ee53645d98bd31716302c33b83d308a637445f68af70f0232344eb97588a0b5dac5fb44818c62176c2f3838123dd114e1b08c2907a6477c57b43fb82f2065e2a7891117c105e60cb817917c1096e58f8cfb167a3bb41b38781196a141464641798bb62ecc60b85e50bc6096c5e98b1f2406294457b8ccb14fe2e7c60285b92c860fec0cb86f50dfa1b0c362848102f22fdc2298bff1d361b846058bed120a51e43c08b3d196a32341b38505836e0a4a0bcc1791766480c5298a2d1d6e295c5cf8c050b720674957886b04fe12d459e844517da4e2cbba90b31d6637d427f8b73097e248405a80e712b112d6168917f216d120658f85e30bb6590c5d9825b17a6480c6658a7f173e30142dc86fd02f21bd436286c314a22bdc41a848117ee5d3441f8c2312a214145f684b529b2302c93e899b188914166fa8f028903176c5d985e304b62f4c58f920314a22bdc5298c612c8630145cf83fb08a62ffc74d939318162fb44828cb10c2e413a229c5db1766305c2f1825b17a62c7c9019643173e30145288af708a65364605822b1daa3a3c3f08bed16e61e049ed445387f6176c48284b5088f33ec77644458f36566a1fdc25b032e176c2f183fb173e2ecc5e98b1f2c865bac77e43fb832e2f8212dc1970bb6178c02694d91762096c1fd8b7d16222e945e28bdf1ba201ac9e843fb976601345d883cb963e2e2c95d850484b7178c2ed819704b644a448785e50f2658440db88c506960a4e5f08bb317a62c7c2228b5884b7176c6668eec832f176c314819719e2244446383850ec6065c3148911118e0e148668cf10bce0a4c53387ab0796096c36d859684b70fec60b803f040206d4b30825b0c363c5ca76845324bd0f2e0ea8ecb07950a4e314819712220fec463838519e2433414987810d550fee01d818d0dba53b2149c7ab0bc653641a585db0bce179405382930c424fe42738595088e1c8438c845303263ef43358db10d760ecc2bb8ef30eb64d240db87071816506458f848115ed0a4e3d585e329b2176c2f38c170d7e1b6c01f82651de60a4c3328fe7036e0fec6058bb3163e19dc289874f0c9e14a49a4451394d212064eb8e6c85275364ad2426584ca104c1dc94f70761065e31485db0bc6179c2f281970c36187436e86db05262da4b8f84811192144c38587a88a27176c2f28c172b3622b2149c1970db61b7401f8629182e0a4c3c7879b0f4207cc4568903118e08dc0da967d2a42096c78b8f3e8527176c3b181970db61b7431488770f560a4c2894877832e1b6c36e861b214a1aaa289c03f0c3a176c2f185e70bca305c3d587a90b26144c385c38b2afe5bba2c9c5e30bce305c33294bb2d7253dc7a345138f52099428981b50a7a58c47ac4513adb20d144b941978c52176c2f185e70bca305c0cb8877112e144c1c588c7121a240c3d587a90e1618849fc84e70b2a00ec01e85a32286082c6448899036a164c0844899955a14f41d98fbd021a551438d453d903a14f2385c0a7238e058cae583b32d722264556853d8a7a46aa289c89710ee065c31485e70bca1e6c3d088ad12061c2c3108513014d22b62ed85e329b22ecc4a38c0a912f065c31485db112d21de0cb86290bb621dc44bc8c3119222fc1c548778bb61e043c78eec8d57176c77645978076165a0cbc5db032e2b9c35587811dd91aae0cb8ae70e06305c10186290bb6178c2f28b692e3e38e43a9877729b2187c79283f90bb2560416486bd02b21aac605887716322c2c5878b010cee4a8243bc7030d563bb46058c8d26ae06dc0e687e110263c343358d1315ee275c7aa91a916bd065e0cb8903163e21dc605484b8bc6)) (q (ReplayFast.packedGroup 6 0x6bc01f8759030e112a480c6d90dae198c460c03f2a421c22456c00b0402501203ec07d242a04043318519a7225ae4a5d8c888a132044605407da42a040440887e10bba01f49c896b90d1e0eec09c86690a8a55fc456921502024e44b5c868f027219a42a2957f0fa2204440485dd00fa204ca8a891702620eec1fc85e90fc2541438e85d50a12574428c86411f721dd43ac8efb2bc206dc4608f1b181123067cb8b8716aa0be41af48ad98163024b2a8be1116a5d7c74c48998946396244bc1950c821c6a440c03f10a6364a43bc6271b050a5620883e3288e23e42bb846508c604cc14a802e85770aecaaa484b86ba2b7c56b832f18d630bc6b294f11c460234455921322123e244aa47a98236048c37b476f904a12bc35785788147027c1c0801f0146586a3b1c5df0d5e3c6440c96c304c23ebc2a4474f83c60d3c84e461b86aa186a388d221064d1c2e6fb81b48e0f0d8483989d5260d0f1e00383c68dcb1b941f28c4f20551b9647d86b121511b7e0d684ad11de33f435bc0770c0d066e1a180df01ba4fac03b819a8d570be40e190f48ccb1e04810856399625e743c0905f0c7a52dc2b1933c8c370f4c17c8e868c33350c18f44e180161384b584617a85a37422f3c381013e35f460b45cd82ce17622d6c66d1b950cae3d083852642243c1788639041a00f419545a782f61bea2b5c385123514fe0958c0a884f591c2e643f399061de219bcb8b1882309a0acc5dd02b1074e31e900482b3025c3c7815903a619147d041d382b2025c09581d302b62b9c19b41d382b2025c3c783f30c863e820acc159199a035404b81d302b21e3c0958b6923f9074e04b878f01aa04ac213801d0a7e0dfc0fe91bf1b82591c14881d28a7f2ecc5b98b1f18164e2c5108b58884f04ac04b878f01aa3e8431f91fc82b317ac0ac435f984e0f4c2138e8482b317a404b812b0f1e0354274800d232207dc642877710b61af401c835f07e613740548f2502b10fce095961486bf178c04b878f001a464435b863f1f4105666db8bff17c22dcc5f68b5918165d7c94a412b82b204ac62885dd012e1e044138f7f272105660ac835f02561a5c33585dd07e601346028bb317162f8458f8357173e4e2c69343f382561a5c2cb415986be04ac350869718a201342ee809701aa13a4b4b9681120a337c14a8cfb02b20dec779828682b311ac231815926890d7e095869707e601342ee809701aa13a41af85e30a7e1e04b33453f97fe018c289435f82561a5c1f9804d0bba025c06a84e91aa61e3c785853e825701342ee809701aa04ac1af89030c8632c446383871e7d0d7e2f1835e8aa72e2c5f09051167914fe5ff8b7316b20c04289435f8256177404b859707e60d7a289cc0517da4e2cae243f38bba03549d98d5284bb0dfc94c423d980a2ecc5ff8be1163e2e7c5f68d1f167904ae2f585dd012e0354274812b2d2e5a044828cfb0fc223ec76585e30bd2003411e878d04ba19248918ef300be1c4212ec5e90bc635c4a4986d71fce0fca11ec5dd012e144c06a812b2d2e5a042f4800d120a23ec66f857119f63b2c29f825d007e08f46a9428797fe30145f690cf1679097601d853324a504ae2ee809701aa04ac3c0825d19fa5b047b9425d8bba025c095878101aa097414385331182354a143c5e3009a1774289812b012e4e44005856b0f0238dc25d825d01aa51fc2d3855301f6176479291771e9e1c0c02f8b79050e2c145b2946516b5169e02685dd012e04ac9c8800b0ad61e042d680d50d7e1b949218c588ad7025c3c085e312064c9c2d6425d809a177404b93910f02002cacd81cb232207dc6428fb9299a141c42d825d048504ae02685dd012e144c06a8f3f120615ac79188fd025619a42f185e90dca0034b1086191aa515ae2ee80d5009a3cfc48185131aa601342ee80970f1e03542f1856b272246440fb885b299915ae01c86e51c8d144e02685dd012e169c289856b11fa0354b408f0e8b4f15ac2ee80970f1e47dc2cb456b809a177404b856b0a261e3c3c0882d053623ec48185978bba164e06a8d528a27144c722854a8a27167c42d960f00721dba278c1352c1513a614794632c71139e1c48ec2888b1bec7468a5887f70b6c3f190831d5d0fde7ee86df17f90cf6a878f19104e4e1a064c35b2a4e0324a87428f97fe234c5e942659206549a105cb9f0bc6176c06196430bc6030c0bc9683182e17942f385db0c62120443082651716082c375828f114e2f4c5ac88d3167a2fdc6a98bff05b613c4135965f1a8a453441a81b718ed0a3e2f18bd30186120460b85e50bce178c2ed81790c622184b4182650e721bac5ac828f0d7e2cf45fb8d531a562ce454584f109d209ac7d785490c423514015809d253a0434b5c428f90c2176c7348a7f1482193c2948bf709e22ce2132c6eb033a246c1058781285632342a1834b2db23af43a9877b106a216c25d829f180a590c59e8b5917662f4c5cf8b8b05f20b6c2dc959914a627645068a832f06443c8398e0507ee39a2105cc052c862cf45ac8bb3173e2e2c9c58bed1abe0d3c16d81c3157e33547708e2f00da0194712419781861bac0bc85db0bc65a0c1c38bb12ec253640cb8bf70f02082a0cbc5e302f25a0ca6c80c30dd6176c5d885e5182e065c222820b976607fe60297511815065e0bc84810ebe0e1cbb085e32d06) (ReplayFast.packedGroup 6 0x1b3493b4127830e4854088881110121f84029837508ba0adc60594d90f36049c59b905509de06dc3ac848717a62ecc5c586771da2309a277d4d905772f4c5ac8bb3171619dc17c834d0c2d049e093863f18723d045d98bd316b22c7c5c582f92801049ea6c879b05764a7c4888bb3163e13bc33b812689df2dec1e98c2706c6454457b42bb97662fdc5e98bc30cee2d645cf8b1f0a2e13145268d651c190ade15b8bb129b23ff448d929f180a302c4728af715f6297454282bb17c239a4a3742b797621ce421494d9181623945e18bb31ffa2f8457d8a8515ee29745288bb10be618343088583056e4d847d284ef028212740bf89991439160ea6c8bb11816239495d8bb288bb20446058811030e0dd422e80530fc22ec43cd93b929b2239457b8a5117662f4c58f920317c11176029879b06ea20444048cf10c52387ca92437580a61e6c2f085df001a072c3ac85fd1f7e1ce4116caf3075d014e0298811030e536490a811110121f846028c0b17a61acc22e8bb30cee0dd44728af714a24ad40358b1f0c62190c116437597a6302c33b8b9f17ee3014a6c837517c212045dc43759816239457e893915f23adc6028bf7167a1bac8668b8b06ea0f4c96a836105b64a842c1883f1062564c21e445d8d662e7c4088c0b167a2024602818729b248543f0845d0e9a2054240949117862304891904117161c0c6bb8c2707a64e843548af700c6181c4eb8c9e918348543f088091022061c605881529222cf460294d91aee24443548b8b0c0e0f4c1b0805b251e4e8403148158bde2054602445d8bde1acc5cf8811101230140c387e108ba232440ac6351aee367222ec81108ba302a359c18717a6204460594d90fc21e640948acd08bb3a541d7412998162ecc33b812885eb54e457b4129a892049e6ed851680a720440c394d90fc213540298127181627ac094412780a613544088187242a204c40487e1024e2784a6c8c0b02532fdc5e98b3d16b22ecc33b82f9069e23948898c5a824f204440484d50852061c3f0812880a713542148811030e20243f08053024e04a602f8128856f2bec54295f88253271c6054127824e04a402989d507f2135490a88110fc224440c988c1102a204c40495151e8e119c83e82f524e20adcb2f87de824f04a44ea83f909aa205490a8813102220243f088c12a2a573cb3f8127076504a64048053003e0fe426a8815242a204c0c7838708ba04a43598465026a46cc6a946b39222354a094c3872a2a1184a3882f5056e22ec1da81292a8d117626a8387242a063c029801f13aa0fe44088187102a204c4048b372ec21acc6a99515120211847b282f5056e5aea029c79913aa0fe426a8187242a20443f0910700a618b47388c17118611547a388c080a7441c02987990bda41f4251800d00b2117431f8bb11f0511763cc8ac91186117422a89111fe9275626a89d513d71e6431c84ad220e176c00d807a93ab135490a8813101227846a988091026485426a89e10852061c40887e113a9278648886a90c6a064c86e49d598160e4c4e3d4d9180a2cf45cf966b1e662f8226ac811030e536440487e1136a13548bb8c0b167a2e2c1b093a1292126d6a6c8c05136a302ca6c8bf717a62cf45ac8b8b176619dc17c8d8708064b54200948900ca20f485349b598162f4c59e8b5917162ecc33b834d254126265b6847f20f9257e57e805b1272551c0b5843c928f03e4b5c49018276571c06b43759dae2e2a15dcffd2dd108b67fe9604840311ac15d8464830f1774408818700fa08b41ba8201180e2dbc5ee8baf16361a04aae48c1981614365b98bb3163e2cf41b3806b286908064088187040201f43f083750a1a1754605456ba53215ac65845d596e65d7c5d9955d163d14365b28bdf2e7e2c445d28aff079201ac57b943513ae0d2c1b38351297e50ac5978b4b036e322c60891bf0a1a1922287cc0909cf434467c891a86eb0dd40c3807d1aa50dd611682011022302c409881510224df410780af1012061c03e96250c9a485408887e11f9a2bdc57d8a5113ae2a146028c0916e62f84baf8bb30bc6139c9d98bc32c06246c5cf910f090e10a42dc8e690eb25e1c37e86c90d8e06dc4c7899322c2325c4c089eb06ea03cc202913a8a0331fc440422d902208b4605444b90a615b2116c811030e1f8403e822c840320440c3807d040217743f08c0b045b2dcc5f0975f07925a9a100c5dd012e30220c3c44b1812204403e87e116e6302c11688b081f740046888f9681a74e4428785450fa2034c2f1803f0402251a069c50f0fa215142ee93910016112c40a967100fa4854409881110121f8407d81870db2178ca8e81d703ee06bcaa4820301a632343ac87750a02140c38d40d38f06175438f871b122e192c6058c091de63f2c4588fff15b22b5c7cb8cf3185e0eec9ff813b0662034c74f450f8bba4e44408880908962054b38807d242a204c2f188c112021f7c125903b128e00ec36b866901c604a4093877d0eee40e4a8984bb0b2a143c604871f0e3622c45e189170c962b6494189ef00fe035c1bc8ef32d91251e005951c9203214cad3803e9183099c38448ad9ffe30222f5d0671169112e2f5938f089601f490a80fb0bba025c3c086671182214c561875288972054b3892150bba178c04b8781120219a42a287d11c6a3af482788ad0c7e))) (q (q (ReplayFast.packedGroup 6 0x18a470f8d6e9b53302c48d90d7212a24c474d8e7f1a4d365641a8d451a9e360c696971f17fe0d2c6028b8b163e2f846ca8da797da1f8c3938b9f0bb62ecc61fc06b187d36561ad9157209e2cf43bb8b9f0976075c00885b9196713f46598e509b07353c6a28835180a46641c486311b06082c4614d838c620e2441a8d4f233213a422980c3123632c228acc170eea1ddc2718514819f18d448188c70d4e3b3cb9880ad0c0e033c6264d7d81064c2a6a2cd45180a352c3c787810f1a360c6be92971dda4a5c6c6c903015935f66c18bff180a352c3c08bed0e4e1f8c3c68b9f0f1e2cf46a2812b17a62f842d68bb31b1a2c7c6be894e9b1b18f4b428d8b87f62e2a6becc050b722cf441d883900223abc0e18367152a2a5c54289b904420b5c6be4d7f96b22ffc3938c050fc635fa6c1cb5917fe30146a5878117da1c9c3f1878f167a35fe27486aa9a8b35145ff4d7d8d8245bc8c74ca1802216e43388e9b15ee2bec5158a8509fa42dc9308e6908da32842694d459a9e1e046db878f1a8a2cf45f6872709d235c63558b589adf13a42294ca18d8a32826a7cc051a975d345fb4d459a8a2ffc602974d17ee1e043c68b9f18161f94b0a85dd1aee253a6a2cc052e9a2fdc3c0878d0f1e13a46a2974b1222114a6a2ceed09d246842294d438d0a1a1c2dc8a95151e2a1455e8c67188a5c8c6724815813e41dc96b826b2afe2054a5d859d0fbd34be48195e489c31e042704d2b8f021d52693cefd173d225631286291129347e42487da9a271f8c39383d106ca38f461a90df0cd6236c24c8861085222bc1dd864d11f6247437588b115b24f0c665828124ca0f320f9c03d03e658ba4aec3d912ba476a0fcc2ad007e4ec40fc8f109a231e446e04d079596338213dc86b10ea09ec1538f6e83b301bc00081d899f312f423891c1016613ea5b1c6cb0d9a25520b9c4ad0f3218e429385230b2a2d8a033c0bb017a019c0b9827099df1e446974ceb894e1d6a2d5c6c30cde16ac37a4cdb805a2094a284cd581aa2dca229cc0b17162fb460284531679334ea6c8c0b17da2fdc9c58bd30e4a19dc6e640c38dd6030a668c0790c0d333e41f940a995f0b24b5140cf819e528a220c725092e336c22045918b224cf2651c6292199327e3c78d2e99334c7ca48939f04d61dc4abf803f2b963c92572c6710aea1efca44441b999a2fb459e8bff16b2106c3c38be52ca218941bd8c992db62fdc58f8bc3173e13140728367151a2a5c64a89dd0ed62b940eb950916e532665ac88038c7a0e04b2888c90f422e2c7ed8bed09d22d2459e47a98cee200a1cdc76b05621d9a06ec07301b9012e360867115b22b5c5708cf31aca2a144748285148218443d486f71486194c0a0804b1be20e6cac54c8592260bc42e894ac990319f47c54c7ba9ba3e3a442c18d122622142e7978c8cbb107432e4c7582823432636cc831a521de242fc89d1f4e217a62dc987250d316617794dc98a3244c64192f3190600fc174889c92eb0c0c4ba4c139826305a2e9c56f0ba53066320937a982b0bbc0174bf18dea1bdc2ad8e0e83e320f443192f703e12f8e6f88df5038a1d2a5edc9072da52f66a30834097af00942b08559159242bcba24bcd916233d473a4bcb85f20d4c1ed8f851bd52f2631b8606978b1c945478cf31486342418888e6977706544898d06976f0f4c95b4bb58e7e49425d7c5f50be6443c9104bad92064c9a5d5c38115a92ea63c68e7d20612e9e1bd972088971e342f3862d09ba466400d844a974b3e2455c4ba38c5a435c26e891129ce006c1c292989743190c4a2465b921e196a5cac63525652e4e7db94dc9723397c5bc8a82971f1e0431c84ad0a46149c26d8b62971b18d46774b878c322e160db86908dbf40cc31e86de9703058c0544b7f835e07425bdc7811e592de61b68011126a3e748318d6296eb17dca2580ba96d7190c4889024814718c40514b698f3235025b2c79319312d8ebca8d4096c318f4a144b5b8ce22d6a5afce8d261d2d6e3608e93261d2d463928a8f1c564bec5a84b53898a28a452d8613193a020c2df4b51951e34847379301237a30da4cbc6c10cee265ca1b4b4f8c8a333a5a6c63d11912d268f38c26968f06541bc84689667229c598d5d528112cbe454806d27bd163e2c782a712a12cb624b87f905b2508c55e8e2e9657233c329864f2a7603c4019853496530bc42e887a32dda2294405881b104634ec6d985650326169485f8c8108cd2c9e0e78f1696471b7404e906c96371a2ca0d4b1984060282589c7f9079e07148ee4b0986ca22cc67a8c28960b1e1414c93d89007332c40192b4960301fc9754ad185fe01941914ac9a2021d143a181bd20c12b1e3e487cd107620e46574ac38602249c49189552b6a5a62549c20329212a2eaf385f4949f0d5489046f9809a1be2051c5e7014528964559212931352444c44a218e4a465a4fbc361254127d634096a693d70ca47fd49e18016566a4eac3631ea9271e2f196669333178cb274763857a416a32ec1030cb904363b19673272103f6a68812a801b03f400640f781ee003202cc05900190106020800c8013002408640a78012029a054c009015124061b6923e91830db4b504831a7a24ada40ac4d90c5e1882240ce710901185e33696188bc319d42498eb08b0701dc35484ad0c0d117600c8c18856f) (ReplayFast.packedGroup 6 0x236c9a783d305f20d3457b928f13c64a6c61183030bba576439987350eee248c0eb942e86072ecc49289c4827f089409f823d06522ffc6a78d45106a13a45c6891105f20c0c61c8cff050d0c0e289904f1f8a1ddc6508591007a592a11ec13f1a8a2d6411e837b1222231211ec13f01922ffc6a78c051a8a20d42748b8b16b2236c9a783d315ee2be411e84ed233a114c10f83052a722c7a11ecb8b173e08f431a897b04ba2c7c2298b79167908f65cf8d5f23e2415459e8b79163d0326112813f1786353c6a2883518162e8448195a3175a081c0648b59193e3bb4827933d1942080c23d8b6c840f2ecc93f8446819304fc5c58225178635146a78c0b17422c7c0428329120623141a58bad173e568c5d98bff09d20e2c17c8e150a260ef40648b72827f08945e1823d1a9e351441a820711b604fc5f0842f16b20c0c48d90331ece43c45d94303906a35146a7823d040e236c09f842f16b2596c5ff8be109da1d7c274838515ba0c0c5e980d502b2441c2ea442fa33a07f49ec877909b60ab209fc2072cb62f846028d4f044a08f4103856b167a13a42cb8bff11b620ec41c87b9171624c41158bb315ee2bc457d8ed31522294452e8a13150a121c2fa813f01aa10bc364894b132a15d42d486fd023205fc057850c8aeb0deca72870d09ae0ab4102834106862c6401f442f86f61bd42d494e50e1a12ec156903d0c1d04fe7698839107613b45e98ffd0aea3e9432986f70a62011408a813f085d1ee646d86391751165e2cb8207047a353c2748bd316b22ffc276875f06050c1618294c08ad710a410388db047a353c6a2856b123640cc46180d50c8a47f22b5c2070852236c11e82251a9e35147fe8feb123640cc46186452d25081e29f8207047a08946a78d4517c2302c7fe8cb717562e2c58f856b1766590c916456b9a8a353c65b8b8b047a0d5c59e8bab163e0db460282db00362f845ff822502e62fb475781c31cce2a5c5b989b9127248fc55a839d03ae0eec1fc9454840f302c103823d180a13a45ff8b5906ae2fb470b8b3c840f08f41128d4f1a8a20d482794c109ae0c141ab8d53194217b42558059040e3134a264305895a52440d7875886071b047a98ae50aea2bdc182830314ba11cc306442f92a23f4c9af43fb8fca3d4211ec23d1a8a2e2c5cf8be10ad61ee459e842f12f62c7c008836d180a2e7c59e82250b722ffc6a78d45106a0fec5f6904f267a12ec0eb8cb292f70e045a6442f980a2e7c3dc8b3d0ad62f841128bc30b7208f45c58bff1a9e351441a8b5912f62c7c31e88c312360fec0958bed1ffa413c99e84bb194210bc306497b86aa301416d8be1044a2f0c2dc817d0022021433280bd025625ec6058eb72cb638ba3dcc56b173e2f841128c050b7208f45c58d4f106a074c58f817d193e2d64332812b145d19965e18ffd088915ae5cf8be1044a2f0c60285b91a9e20d45d9856b02562f4c7fe964324c241a45408bed14ba3ae4827456b8f7208f41128d4f2c2a15ac48d86650c911ee65f08b9f047a2ffc1128d4f180a35142748b3d0f7204ac66496148f732e7c5e18bd31ffa590c9308a7f1506290475b864f0f72154a664cb8b2ebe246c5c88665163d08f61128d4f180a351441a84e9085208f46648bff17c22ecc59e8bc3107620e46728b9f0b7249fc827975f18163dec25d8e9b145229fc57b84fd1cd21bf452880110d92499c8b04ce59992351411e8b3d2c2a2fb465b8d7e999308f46a2838525ce58546a78d45070a4b9c112823d0852301441a84e923e250ac5ac8bff173e2f844988bb31816192441d88390b723a6c7bd80af15ee296c53f8a5127aa1bf4bc19160847b351411e8385173e4b9c517cc0b2cb630141128bc3145717746bb423d9a8a353c6ae8225180a20d411e904f0eee12ec0eb8a2b06960dec5174ca18eb206bc83e4a2f973e2f8458f8b3d17862d642dc8011010a505c51784fc945735146a788351aba08f482784bb180a4b9c6058bff173e2f8458f8b3d107620e42dc801109fa28b45158a83157e319c8d18ce4847b2c7c5cf823d167929de5e1968916b108f65f68d4514ee32dc11e8be094ef13a45ac86d385f20a1a11ec225180a302c0e184e917fe2f0c41d88390e4e3abc6a18e5a844b353c3af8c051a8a35bc369837b070e0e145d18a77044a42544828bff173e2f846058b1f167a20ec41c8ca11fa1089653b8d4f1ade1b4c1c38d4506f62e8c1128385047929de6a78d6f0da60e1c6a2837b17460e141128b8d17da2e7c58f8bb316b2332459e46d39ade353c6a288351a5a1b4c488862911951b4e6a28ced1ade4b9cb0a82259ade351411283872ec1089641a8d451a9e35bc112904f097633c48ab875f180a1b4c676838517fe2e7c5f08c0b163e2cf441d88390b72004465084fd17a628a467994632cc51b4e41a8d451a9e35bc1128cf122ae18246028bff173e2f846058931163e2ecc41d88390b723a6c57b8afb14a22a1473486fd028a252c53b92030da508963bb890525ce42541124d6f9a9e30146a288351ade33b46ca915728565d843148da702560d6c5e98b8b17662e7c5f08b1f167a19b45c84da79a9e35bc6ca942b0c52246c9f04d959ade3514464862d0c6230145ff8da7163d35be2ed8d451a9e20d46b78fd50eee360e0d78c169adf30146a28d4f17fe36546c18b1f1b52)) (q (ReplayFast.packedGroup 6 0x301460587e5015a2be475b80c9034e033c5cf41a7815a2bc45ff84e9034e2cf411e953302e62d645f682f90e4e270a11ec1a7167a2f840568af714a22ecc498820102b22f4c9019566840f38b45ac42019d6a145a0d3cbff180a02b457b8a5115223abc5f6817312622ecc5f08c0b034e246c976905f163d069e883851682e732a40b991071235033e6028e3117c1032e6028e4b1715031e0638066815b02b40678c0b17fe2fb43938c050fc6032c5d981a70c6a13a49a78b8b2342244446383851ae22cf2067cbff180a02b45f680cb1766069c31a8903019e36345b9916d24822e2c7338b3c815b032c5d981a70402240c10392970159081e0658bb3034e18d4100890311861e6c59e826519622fdc6548b9f17fe30145ac96bd2c7e2a848b68a3d163e331c09f420181962ecc0d3863517fe30142748c0b269e2e2c8d08911118632c43cd95a4834f032c5d9806717fe301460587e509d2024c472417399522b3448d8385003605ca033cbb317fe0324095806717ee1cb410081a7040e2cf20d3cbff17ee1cb409580c90bb62f0c7fe81a71d922e7a0d3c20f0c7a2ffc06481a709da30143968b8b05b608f45f6821f170a31da11ec7e323c908065ff806717ee1cb40958bb30192081c59e8201129e0324602812b17fe1cb458f820700362cf45e98be12b5a2e7c6028b3d17fe03240b98bed0fc61a4c6b5420786ae176c5cf8bc31ffa3b22100cb1f00ce2fdc0958bd317c22ecc602820f05b62e2c09f95ad173e18e40d3d68506b504fe4a78bb280cf04ac5e98be117662ffc60280c909d204fc3c7878d0f022cf45cf8bed0b721f8c100890514d62c7c008820715522afc64387c510de14c429782d105ae0d9c75781c3152a2a5c4be89b900ce08740d3894f010602046124207967a30145488eae84032f84602813f0f1a2e7c3c08bed0f1e2cf46c58bfe827f04ac5ff80c9027e2e2c5f08c0504020d5c2ed81d3173e00745e18ffd163e16e40be844516b20dfc64f8dc1057a36aa100cb8b180a2cf4100897b0036176c2ef94910406414cac78b8f17d9080660285db16b22cf45c58bd317c23ff4ac78bed04022b7436f838a84030be45e18b8b167a0d5416d8b9f267a2fe456081d7157e19cc33789b313c6297410c929b073206e40df91ae827f04ac2748905196a357467d9033212a2d6458f8b3d17863ff417c96e7050e298c4f4933d03ae29da065cbff027e032c100823d018f031c5fb820706ae0e745f6825b17fe30143f18bf7167a03248f28b8a873b081c1ab80c70bde2f84b21839d17863ff493f842f28925a4a1cec357167a2fdc5f08c0504b62e2c16d842f28922c7c6f48a57182e25fc49c92f1156a0e7403f83bb077a0fe45b98f59069110be5fb835b89d22ce2103cbff018e2fdc39685ef17c230140648b9f1eea2ee41ad8b3d04b62e2c1038a9916b1096e2748cb71671031e2f78be12c862ffc60280c9085e2fb40638b9f0a360d6c2898b3d163e2e445c58905196e138412d451b97c217bcb218bd3178649845408a8314a23adc2f984871a561f847184513a7d218c41058cb0888f121c69540c7819230145ff85ef17c2590c2178bed06ae111c289864528922b5428d91571ce613740638e370b4a188228dc5ef17c2590c5e18ffd0bda41f4a6f848709763952289cbe12c86006cb498e731ff9111e93f8b4f196e2e8c5e1442f97c21b845cf8357167a3abcac78a95171633645a79776847b2f8460293b71815080609f8be117fe30149db853e819704fc2f780cb040204ac586809684032ffc09f80cb17da30143f18be10bde03242749217181608042f780cb0f1e4522100c5ef17c2590c5e98bed0e4e30143f185ad173e1e345fb8b3d17da35ac54a8a8f19b22af46f48b1f169e146a065cbe10bde301427487810f361e645fb9669012e2cf45cf9643278e16e459c8207120a153c1bd8b1f00220d9c6f4806b14a6295c5458a2d13ba05ac27f80cb040251c424388270eb5081e5f09643173e2cf46028b8b0146230458f413f97fe301406484e9027e14fc6058bd31206081c5c58225047a09943c0879b0f322fdcb5e8b9f0e5a4a5c59e8b1f00220db416d8b7300c60ef40358eeb2d2a2f0c4ec89db0c523adc66c897d10e617d405f85a90cd605ac391423d8bde2ffc60284e917da1f8c393823d173e30fc58f929716b20be4289423d819230141038bff0fc62e2c274878d0f4a2fdc59e8b391ad60d840e19297151a2a5c58f8aa513ba01ac3e28ad10a6214b47d1422597a62ef4112826516e6081c5de971f17862e7c5c5890317fe301427488c517420d2c58f8063047a2d648bb8e29010a4eb44f3872d147a2fdc30984bb0eea38dc2cc8dee847b2c7c94f8b3d077a29544ab93c905b65a5433c86750912276488e95a8844b2ffc5f687270bde2e6c5d09770840f240c2f78bff180a0324274823d166e33c45e1927f17da1f8c1128b9f040e52345fb423d920617bc5ff8c05019208f45f687e3085e2f0c223878f0f4a2fdca468b9e888f2fb459e8d7f252e433431f8eec885f13a43148ca3118e2d641c286d2847b49fc3c0879b17862fdc2748ca3167108963938c390c7e2cf4465837b1ae104fe5ff8c050fca236c2f784e911ca19dc5e980d52cc503266a784e9106a3514602822517fe20ec41c80c9047a04fc5c58bc30fca) (ReplayFast.packedGroup 6 0xd6c58f8b3d10c2019c0898bed04aa302c15f8cb50f022fdc04b84c517a60e7e33b837b06ce49d46f48b73149a34c46b28ede857f0bcc5cf835b163e2184033811317da2cf41ce8bf70f024cf42c88ca1057e597c384439d97862d6404284c503c638347628a63115627a453b435b90c2019c0898bed04aa0bcc32180c32e9632c48128b59167a2e2c1aa88611766302c04b8bd30cee53645fb8bc3136a361c6e887fb0ffa01b457b894913c628941034255920636d4969411390c2019c3d982f3173e2cf400f86eb06b6302c4818d2f20365c445b98b8b07760b6c0e1836115a627644e98d2118c224d461789ed14124bec6b18219163e4a5c32180c316b245dc5e18e2703b6077c219807f011605ac06c8921125604d44c789c107da529c139811304aa0e7a1adc7f506b613bc28688610e72236c1ce8b6b08a5141617980c289df21841ce88db0e72114c31a835b16e62cf4866916d18fa2baa1adc2f310c22e7c1ce873900ce141c277835b10aa14121adc06711b61ce42ee835b2922177c015802904d620cc16b450f8d1e5242283c39311b60bcc4308bf70f56141c31a90fb174e1012282c2f3173e1fd41ce88db0e7220d42828bf70a0e176c5e1970b178a2a6a283cbb301aa334a282c2f310c22e7c1ce806710a600fc2778861073a18d446d873900ce0bcc2298911082a0634a7681612d725242277cbb301aa2f4c33b8ed4892b0634bc6439d91b613ba17ad70b17ed0bce1ce8bf705ea0bcc4868903122210121add4911fe60d6c0af800886b752441358c4b0d1d0bce994879f00ce0bd41ce8bf706b610140c28d2f05e5101659e8b8b06c230145f68c0b08a61fd41e988a91ddd0d6e994879f00ce18fc80d90cd16b2301417a8bed073a2fdc59e8c0b21360d6a17ac79926521e641ce8bf7167a240c488890d18162e2c602806705b6014c3aa8b690eae121c04b8bb3036e53645e9867705ea2d641aa81e30432508c4d842f5a8922c7c1e982f51ba10e7631f839d092a32c21cec39d0c7e1e344a28c0b080a2e9c22984ef9f961116a3194d8880b2cf45f681c3073a18fc3c6894518161bac5ac844505f20d3c2178b73171a2cdc5d183c9192e2ecc58f8bc32eae44c462b89d3010a19dc0a884051aca4cec9eb449592222e2c1ce80670c7e1e344a28c0b092a51243598b1f29a62da43ab8487176606dc4ea89db19b2380224ac63f0f1a2514605891117160f4ca15834b167a0e7460282db16b2111417c8b7322ee53a47488d22888b0e74033863f0f1a25146058b3d16b20d3c9938911171610bc39c942b15e60e2c5d980d529b22f4c15d8677036e361c3ab875900b64e8490a84a32d620644283805701b110be5c58c0518162cf45f6845303861fd44538dc728810e7631f92b286b7302c03390fb00a61e6467f8d410eae244404b81b709dd0c0e0268d2f00cd0b5e3ed87dd0b3e1522162d01d29b22dcc48186e4857b207411e42879fce2172136c77b0366537a132c3b12c5604241628776847b55fc1d84225807a00e437441298c8a2d94bbe8b8b17c201341a683d30252505482e84ad036e5d7c8d4861916e6080606a94d882530f4c1a68be1009a1e642748bff01965d7c967861915ee06dc52893510eb1032e04983d3069a2e1a064c2f91385031e457850f012d02b630684730c9d019e6028bff015a2bdc54880c90256019c5cf8357167a3abc5f68799177a031a033c0c9025602b457b8a9117fe30140338b3d1d5e2fb40948781019504a65ff80ad15ee30140338b3d09da2a745fb8fc72c7e14145e14067825203240568af715222ffc6028bed1abe4e4c03389031b1a18d49204129819204ac3cd80cb818e032409582252b462eca064c0ad15f23adc57b8a9d13ae29445ff8c050192302c3f281a702522f0c1008bb3047a357c7e38bf70f02032c12d8b8b07a6099445f942b0c862c7c1b1915084cb4a7cbb28b5905f23c1212dc9111f89032e3c084ed167a4cf40658ca1166e121caee423d834e02b457b8a9117fe30145cf823d1872244459e8cff1d5e2fb211ecb9f040204a45e181a70dd6302c0568afd12722bdc4f189d717fe30142748b8b07a654e458f823d167a114c16d8361043e512421e93f505f24a6c08c83032b9908f610080ad15ee2e2c60583d32a72559a100c1a718162ffc60280ad15ee275c54884e90c6a08045cf823d17160f4c12d92e916b20be473c81b70bba1a4413695d884b7302c6028635047a2e2c1e98b3d08a6557cb438361095a558c5c98bf6847b30e44888b3d2abe230a100c1a70c6a04a45e180ad15ee2a745ff8c051f8e2fdc100891122da43344638cb119f62d6424a8bec840304a45e18c0517fe02b457b8a9d1f8e2fdc0d3863518161f9457c8eb714ba278c4eb80c91716032c59e825d16b20be41008bed02b21c9caec420187a62d6473c82f9167a2fdc5e1942b0696535458f843f237a021419a84012382067c95641298bb6069c3148bff180a302c3f280ad15fa24e457b8a9109d2178c5e9823d173e080412d8bed0f3253540949107043e2cf44b982bb171650c48cc84dd0bca2c8c0db8c1716e64a743bd853d1eb1096e3148c051d5e4bfc59e4201980a302c3f28a5115222c7c1008bed1d5e2cf461c8b8b07a654e2100cbb3181619dc67f903f02520804488838a847b13b406141a797fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2f0c5cf8041121e5a146028c0b032e1e04105cbed03331fd45154197a082243c602863d2d0a01045f08b9f01462f0c089cbf70bba468cb35923281475dbc0bc8b9f00822cf42f78113181624c40cc8739032e2e2c0518b5904160354a6c825517ee0d546c38dd107a60be430c806d15ee06e40df8a5113ae27149f6872f2f21095608985ef04160354a6c819717162cf40bc804101462d641aa81991262302c3c084e1191a06dc1e982f90c31082e0cb8b8b167a05e402085ef01462d641aa8113033224c46058b731a022bdc4f187d50f021384ac38c8c832f05e42a7890f032d066659e8bed0bde01040898931173e06645fb87252451066659e85ef0082044c498938b17da302c5cf81790bce2d642f194d918ba294c5288c6115ee4a248e6834f2191058e6af8af6822717bc0208be10226178cb2141138bde013460280670226082c96941138bde4e2c2f9804d180a01045f081792d062e2c5cf8bed165a17bc9c58b3d01462d641aa8a531d6e154c3fb90c881c32dccb1283c90331034e5f08d511809030e0be836d017901061798b9f167a010460280c3172a2fdc0268c0b121a46e43c98bed038614145e184c501a62c7cba58b5909de3a2c5c58a9b1a425102069cc05172a2fdc5e184c523721e4c5f687250386013460586eb00220e741b391a117160f4c2ee8bd301c20c7c17e8b511536034a070c4c513b2348463580d387362d4a061c041180a24340618d25012e0104602804d29b22fdc061890d05e62cf45b28bed27163bb40e18725226e2a34ba580c981922d62061cbb300820bcc5cf86eb167a18a43218bc3163e030c5fb8097073a2f4c602804d181619dc2628011073e37a45c58a4d1996500464a8b5311560e6a061cb3d05e62e7c3218b1f002218a45e18bb3008230143c38eed00d60d9c99e8ca1090e2dd40428b5904062622039c7e111d501061798b9f167a2184033811317da09540208911171601cc31486350c8622ec5d98b1f08660382039c04112222e2c430806702262fb412a8c0b05e62cf4039800b02c6030c3f080531026034c3c084b129b2328496a88351d79030e0b1807300160104488886100ce044c5f6825505e6030c06a826b273e1f6c16b965f0b3e20746958f6b10b9030e0b1886100ce044c5f682f301861e04133cd731a55030e031886100ce044c5f682552c4a2dcc0b18bb3181601044888b8b07a62cf41b08073033a0bcc5fb809717a619dc95b89f7033246a457b80c307fa0ffc032806d037e294452e8bc3193a440a0b1c86100ce044c5f68255181601044888b8b07a62cf41b0807305b609840298163036e2ab40d7826700c64b641d78d23117a3afa133d39f0fb6167c42e82c91ed647e4b5c426197da1e04116942a82c701cc005886100ce044c5f688d90eb612bc0b1826b05ad058e0898bed10c2019c3ad84af00821d5c45e878111b201cc005891104aa4b6416b826703660d041a28163084503861f68b8a80e72cf4020891117160b6c430806702262fb412a8c0b05e60f4c03987e100a6034c3c0949129b22db483e8f3508f620d43ba4073808224445c58b3d06c20b6c430806702262fb412a8c0b04c20d6c206807308fa51b2039c86100ce044c5f6825500822cf44888b8b05b60d84130835b081a0bcc0618c0b003e038402d807329b227dc6c383f916b20af4406407381aa17a403940e1888a0f4c1b082db13ee37441fc8afd127210f40b580e101b222f41c095c718621d5a206cc0b12222e2c1e9962500c610343ab88d9117a2f4c23e8dd112be066223ec6772ced10360db87511a4641548bb435b90c20bcc0898bed04c2030c5e180af00ce0954605804112222e2c1e98b3d06c20b6c5cf86eb20fa34ac629875b117a2fdc14b828b036e13141ad8b7300c64b64b198d2313620fe4b6a821886b700a45fb8b8b18162cf447087db29b22f4c726883516b212cc63b81e3080614343b6426190c2019c0898bed04aa302c020891117160f4c59e836105b60bcc5cf8b1f04c2314c3ad8297051606dc20689b1126a58cc5068b731bbe10d2130cb1f10c2019c0898bed04aa302c020891117160f4c1309491057f2ecc06a806b10622f4a130c48710c2019c0898bed04aa302c020891117160f4c59e836100c609848ff8bb284c3121c59e82f3173e0044020891110c2019c0898bed04aa0ebc3c088bd17ee4b642ed92d7178601fc262919b0c25010615f949110c2019c0898bed04aa302c15f863500825d2c8668703163e2e2c1e9835b178617745e98cb100a60af45b9895729b20bcc5cf8b3d00222fdc262800b08fa0b5c0318b8b07a62cf455682610eb600bc243811109f628a46798d21222a514cb7e8c2688fb18d401584af0d4a334215ec5df292209ac16b8faf057901061798b9f02262fb415f863519622fdc1ad8bc3098a2184033805304aa302c59e86eb16b2078c1ce82f90bba53645e996910e5e1cc42778b8b25b20b6c25983f90806100428684c30eda308c41a89230fb21f6c7f9804104c611f4629450d87a60d3c54d8aa319e627a449c8dd1144a10f433e850793260602277cb59173e29ac72e8b1e86b7176c15fc50505e60d6c430806702262fb412a82bf17162e7c5d98b1f167a0fb43c08433a67a2de46508a53090e38021f6cb1f1766302c04b8850857f2f0c1798b9f1766) (ReplayFast.packedGroup 6 0xfe4840408383fe019c02684e9167a044c58f8367173e00440208be101462f0c3c9808304161f8441580c3121e44a44618b59043a397404289e717ee25f451e933d017a02ec6b48ca102d6016c5e986052736354a061cc0b167a0d9c0088be1171605f41e98c2715ee2bec57e8979150a24e48929583156a0a9402f8196810707fc0338793009a302c5ff84e9167a044c58f8367173e00440208be101462f0c4d889af136e24d46798c2f12fa2a14506821d22522e2c0be83d3184e030c7c691252b062ad43f887f301060a944a9420b83fe019c3c9804d18162ffc2748b3d02262c7c1b38b9f002201045f080a31786082c57e8aa3146209545fb900f1a564cf485a8487094e075c0d781b709f2074410b827305225dec78f890f2bee3e345c5813d184e0b3ca1d425580ce1e4c5ff8011178613146ad839d09fa13ec41a91290b52121c5c5889f1dea0b34982420b83fe019c3c9804d18162cf40898b1f06ce2e7c008804117c2028c5e1897f13d224e410e9129171605f41e9820b2b062ad4152805f222e065a10ecb3d02262c7c1b380a317862e7c5ac8e5d010a0be45fb94b30669082e5138c9503fe019c3c980a304164cf485a81af1311082e49c897f00ce01346058bff167a2e7c0898b1f002201045f080a317862fdc1ce8d5b2b66017c8948841032e2e2a0ffcb3d02262c7c1b38b9f002201045f081ff0416302c0269359102230145c5821d02fa28c44bf89b9127202fc6b1831d20d5082e0ff8b3d02262c7c1b38b9f0022028c5e1804117c2082c3f0821d144e28c46b289b904aa2fdc170d30f22bd09563c0933d0eae075c9e7421d82262c7c0208be1173e028c5e18b3d04aa30142dc8fcf043a42da12acb3d173e044c58f8011014609545e1420b91b607fc59e8b9f02262c7c008804101462f0c1058cad05c2095612a9415090e13ea1a7cd1f17ed0b865f08c050b7235dc7e790b7030e08762238bf68417236c0ff80a317862e7c0208be1158a082c6028d771c62061c41a889311b1082e0ff880920ba505455684a7095e177416b41ff967a044c58f8367173e00440518bc300822fb40e181ff1816082c430834f152a26dc4ed92fb0442087498081d705c235ac5fb878723610b8615187ff100225244a689d105c20f4c8de92c9124d0d3e51e8b9f01462f0c59e804102262c7c5f681ff041609542ee8ffd0c19095625d84c52dc22fda105cc0b06ce30143fa8aeb1aee518c5b941ff97c201349ac8c051716468ca06419787a6030c7dd8083010a2802089c041167a065c5ac81ff02260134605820b04aa2e2c049861b06731774a6c42558c7a0e1c48788c6841701040cb8b5903fe2cf41a780a30226013460582f9173e2fb43c98b6117160f4c10584e917fe09545ac82f9069e2f845e187e11056309c08885dd15ee2bec5e98ffd13ae278c52e8207150a0e64839929b0e6a42148d7425598161d5c0db80930c31082e0ff811317da1e4c5b08b8b032e2d6459e80a3009a302c31e8bc3173e0984404905d17ee06dc55681e3098a0954a2041138082065c5ac81ff167a0d3c0518be1173e2f0c60280670b72044c1058bf703c6131419c8bed09aa0d543ad88d9090e3ff4a334355967a2e2c16d81b7155a08643ed89b3106a2afc5fc433983c61c948d183388417044c5c58067180a01040cb8b5903fe2cf431e80a317862e7c5f082610e72070c217805f16e617745e9820b292209ac1aa8d470d6e538a1aacb8b16b220d4b158bf907764a9c55f420b8cd63c6456088352d7d044e0338c05008207fc0518bc3173e4d64605820b03fe301403393590082028c1c38b9f0c7a2f845e1942b022509563ed8a9f13b107fe5d980a3032e01045f08b9f17860d545c58255180a019c2dc82bd03fe0d6c5f690690b262f4a0ffcbe1173e301415e8bb3181624c448d82010ac607fa1aac0a3173e01045f08267121e5db40cd426797662f0c5cf8be1180a019c2dc83af181624c410081ff057a1e047bd8a7f1cd23ff406a818704cd0af61aa8bb2832f028c5cf804117c2065c5d982bd073e30141f68354873f243c1cf43ed97662f0c5cf8be1180a16e41d78c0b126208040ff87811ef629fc73489c71ff908061008fca875f49fc07e8bed20d22f4a1cfcbc3173e2f8402691291816120c5268d652eda0db65fb80972b850af65c581971766028c5cf804117c2095460282bd06ab2f1c5fb42bd80822f840cb8b8b04aa019c1c08b3d057a302c1ad83550b26590a1adc7810a850d560cb8b8b04aa2cf40208be1173e028c5e18c050b722ecc5f6938b20d217cc5e98a5701aa27745698b72857b2f845cf8c050b722e2c5d988db0d02246c9f08bed27161fd4a1186e684ab2ecc0518b9f00822f840268c0b1262066c3c383d304aa2bdc34d92b72d1909560518b9f008229446af9603090e328499e419b809a302c4308bb317862fdc04b8bd3261e1ea452d41978702007c020863d208225ec0cb8255009a1e4c4438c0b1006354c2ef819b2906026cb6282bc84ab01040cb8b8b12f641045f08b9f01462f0c59e8c0500ce246c2dc82db11b609545fb87ab0a1213142ee8bd31ffa4c3c55d8a5f106a28b43ed84f7155a0bce243914c84ab01040cb8067003e18f41c080a32922177c549819b0682026cab58e3b09ca1dc46448be6832f41044bd863d0146)) (q (ReplayFast.packedGroup 6 0x13460580930106010459e80ad17163454894977d2a6e18e45ac8c7d163e2f0c5d9893105f201ac62a90171ffa0f2466a40ad809a302c049808309da01041e980ad126208046e88af72a722c7c10f82f9025102b60268c0b0f3212b48c384e9015a2d6417c80ca815b2b342568ca90c721e640ed40938106010459e8bed015a2fdc064863901fa2e2c0b0804d0f3e302c0ff897b00361e7c5c5804d18160f4c31c88c306c2070c4418487226e4e0c54b8af713ba0c7c454809311d107fe1e98bed17ee1c9459e81c316b25104baa89d9090e24d4635874f1d16003c25d852282c303f40648bed015a2fdc3928b3d00ce10142ee8161152e2a8c6b587e104162dcc0ff8b591cd620d410bd427292107fe0ff88fd1d960f9ca48826b18963ebc14341ff8d623c641f281fe8417010402f4161967a2fb40568bf70192020c07e8b8b00ce101460285dd06c2070c4dc89dd247e2b4c0eb81e316e62d6437281610d623c6447981ff84c639320b0c63902c20eec62683270952016c303416191fa20640ea81bb292103f604180c90c72345403380fd26b2302a07ec083019218e468a8c05015a2fdc59e8bed038601045f080c322bd0326056809700822f84b218bd317662fb45fb8725167a070c04184ed01fa302c0268c0500ce04ac06488a9203a354c68196f50c8a05845c581ff06520e0440a8bc31ffa3b849b68499041635ac7779105152a0f3c4d88cd9221e43f2105c2db03861fe46fa8c4512da24fc00a8221136226bc4db8ccb1aca2a1488792eb2c6e023a0ffcb3d05b622a45f681c316b22bbc0f18c790932086438389b1136e2a3c54281f11ad505860268c05015a2fb4b4288f52eea0fe44ef412b86c20d9c5c58b4f163d032659e804101062fb405680fd18160134602809717c2590c5d98bf7019204ac03182ff05fa05844d881ff1716104447a41ff97661c940e184ed05b608847708499092207fc49089db251637520ffc491254a2484945416183862a3c6908d6b226e402c9ce97750922487c5c5806d1f4504ae59e8bed015a2ecc04b8041010603f4605804d180a03240338be12c86340c1c08b4f17162f84b218bb31a062cf40648bf70e4a070c6a989c3148620545468a7d135e296c54d8bc31ffa35ac9ce9337194e2fc2064cbf70e4a070c5ac80c905f2078c52186ab135e086454d88651cd503f65f080972c862f4c5d98bf70386236c10080fd1716030c602812b2efa0d2c1bd82928187030ca1b412b97ee2ecc5f080972c86236c10080fd17162f4c39281c32efa4a4458f862d06ce511403592031dc22f0c7fe82ff1ace29345298a5714a212642488f21099a32546b28c61126a25fc99a933881fb070c1b083d31ba22d2430c8af710020bfc17e89d70e224e0a056cb3d17da070c04184ed00822f843af80fd17160d84095804d18160f4c0b08bb31262080430d86191ba2354c5ac82ff05fa2bdc57880d5079629745098bd30bce2f0c7fe80ac82c303f45c5812b009a302c59e80830f1a2fb40e1863915ba40cc0b084e917fe310419b872715ee2a444eb87492882121c5ac81dbaa6a220a0b0c04101fa04ac0268c0b1716020c3c68bed167a46c42ee94912cd65364101861b16b104ae0b0812b00ce03f40208c051716020c3c68bed17c22cf4a4881db1756080c58f875303fe2dcc1de944f15a507fe1358c99189e08f20edc1612922020c0338b3d008203f4602812b03fe1e3402f8b7304d609944788c4d1d964e7c3ed84a9036a51ec3b994e482c3019c6028b3d01fa2e2c1b080830f1a2fb40e1804103b61374316844b1a5a178c3bd94df10a60a4c0eb9375247e02744d886211a4217340b08ad32d722dca0edcbb301fa01046028b3d17160d845f681c3010613b45f08bc3032e02bc5d58b5905f2354c06a8bd31ffa590c9b6820b14a226cc4eb910f0be648fc83981db243d082e5c5936d05f22cf416d83610386282c5408e050dee522c2db85b104160f3c216921d03be346c91f420b85f22cf45c582db06c2405c38990c7080226c44a88e9c832f30145c5819717c107fe5c58be121ae40cc8688197963e065c06a8b73077a54e4505906a832f2f847fe96432d2504ae07e80830082302c48d84532066080207ec0830f1a010407e90d709ba18b4487890509ce2ea4a8540fd81061e3459e8bed038601045f080fd2efa2d3c6ae8c0500ce302c5d9893104021ecc3fa88e515ee2bc45488a511426402c3a29783221e17d402f8d53239e1ca406a892717a63ff44c28a37165503f65e18b3d17da070c041804117c22c7c1b380fd009a5b6c6058bb3288a4bb403182f9149a03545ac8d6517a60dec5808d3081fb2cf458f836701061e345f681c30082019c095935901fa32dc149412b80ce301459e836717da020c0208be118162bac5b9812b15ba40cc224845527f904ae5d980d5132e2f4a089c0972c85030e6528af6817b2d6c8af40a3809a019c6028b9f16f60af2041cb3d173e044c58f801100822f84051836701062ecc776806b017a2e2c0be8a8b2c8624c406a809716f604aa05ecbb317862e7c5f0927f18164bb45268d6506da196c1334083967a044c58f8367173e004402080a3178607fc274806717fe0134605808317da3f6c0e180e5151a2a5454b8c2f12fa26e44ee8221059a030c487841b010a0be462f80bd063e) (ReplayFast.packedGroup 6 0x2cf410ec237046507c6a6c90ab028a10a42fa8119125a2654035817e819f2fb46058c09180a2f84129821f043a2ecc0f88b9f0b7224cc45889f504e22b6456f8ae104fa332c75b8a85019e4f2c37e82a7028a046c38041f1981630244588ad919e607c2138c8b1197e21d212ac755297a20ba129c253043f087cb354253890e3024b54821d9816082e6048d8515ee2f847a9915e83e33d4c4728bd32c02013c0c38754824b04940f88c0b171630245f088b115b233cc7a98bd3043e4cfa0ffc66b0c0d07c60ff8125180a302c3fa8bed0ffa1fec3f08b9f171630240f88931041622c456c8cf311b206dca1c404f8f06013a105c9311766302c5c58bd329b222c46cc8eb115b20f0c1eb8ccb148237c44a492b51302286c943846f093907c660587f517da1ff43fd87e118122f8425681ad2e4a35043ad8bf7167a013c0db88b106de0b6c5e9966b29b22b7c5708deb1d6e24d454283d7043207c40f091e90b623fc43628bf083ff04945c581ff17da082c3f08c0911622b646798c0b07a6032410e81b72872087e2ee8930843b30244588ad919e6302c1e988d90191082e0ff8bed18122f840928c0511622b646798c0b17163d4c5e9871507a64d3c6138f1b17fe06dc0c388d883ff2f846048125180a22c456c8cf3181650dc5e984ed0e722e2c0ff85dd271507fe3fa88b115b233cc5478743114e309a0b9c4d120de126a095c6c50c2d04960928b73171624746048c0517c2354c38a8063077a04ac5d98d8f15b22b5c5708a8f1a4229045428dfb064206dc0b98db517da07fc2768d6517c217744a791a317a6407498687bb2256270c80f92450e7e193c3378be283ff04945b98b8b18122f846028715123a354c031812b1766363c56c8d211bf606dc0b98db517da06f40e283bd06422b845428ad71aca2e7c2ee894f23462f4c8b7912b0732421461b417397fe0494b1c8be1123a354c604871500c604ac5d98b73171630140b98197a9562fb20b9cbff0bba2f4c0b987850eb21d5c24384ad0fc233f45cf81110b7247ac45991ed05a60b645718d0f107224e4862827126c619bc4c5417397fe546c5fb412b96e62e2c1de8c09180a17bc45a917d15b22c7c6908dfb064206dc032812b17da05cc5fb81972a362ffa0cbc81119565c648a688f718e21e746d8417396e62e2c1de8ad91a420c8403281b715c624e48628ad715be3adc3c297190eae58e45ff87e103b605cc39a8a7882e730bc0cb817283b72b8c49c8d0f05a64b1c1fe883b049e25820cbcadb124505ce3af820f1352308c0f785b1107227ac4388b59059a0df40fe824082572e2c5b98c09116a2b6469090c31bf62a3c6028b13186a508c335867f1be249148088742824b30240b98bed024a2ffc5f0891d02561b945d98eb111622b6466587150bea065c45490c714e20eec73b94d6832f24740928bff0dca2ecc5f0812b181205cc60288b115b2332c2fa81db0e2a2e2c032819683b71b940368bb2832f14443728bed17662f847588bd3072622cc56c8a8f1996348452090091cc62c4c8e5812882e704945ff8be1123a04ac1c98b8b18123014a878d61102236d4655971917a62ecc1dd8c4d0e2a22d42a68c730ae63ac486f8e6315b22b7c3ec8397229a01b46908a411d6e20d43ce81b70cb23c6c18f82d905fa04a2092cbe1123a04ac1c98b8b181230143d9812517da358419e8bd3051e2ecc38a88b521be398c56c8ad700da332c52085f302e60c4c1e7945913861cd409489290aa2316a0b9c33d17662f846b08b8b0e2a22d456c8ccb0be6121c571893915be3adc5208e6300da437c3d9828f17a6543c1c98173189a4e342a6819702521cd417e935a832f1ecc16c920f0fd238bc6a594d3173d05ce5538d61067a1ecc1478bd32a1e2e2c5f088f9283a1f84413812d0f660ecca2683b707f209bc1258435086e067416982d902ea09c456341259716301439387e30f660d94459936f1c7a2b6456f8ae115c634845538eb7127204940cb828f02e60c842ee8a71176505ce1dd8d1302e62eca0cbc365295505ce34e88fa824b06f40e287270fc60e4c45482f905fe0c541888125032e306c2478551107624ac84987cc824b1c9c3f1839302f610dc21e812507f20b4c07181490772103c1258a03158e1f1c2c4803682570e4c6048c050cd6543c5f6812b11ee23ec5ff87e107763134393854d0e2a38f4459936f038a06f456c8ad71a422a9c0b08bb302e622a417f81970ce6457a0cbc727129a25244e0892708de1f143e6883b04a505ce2ee828f1385058634185f1237630d2095d37711ed04a64968949130e249c237928681fb070c1b480fd1db609f49228e9c81fb25344a489fb128242b41ee40cb8dea16c415a864e81935364b35968e818f027c7928c16815b0814536834281270a5c8e84083a9b20354b1240538b9612ac2934041967a02b4602808301261e6403380c72e3224145c582db00a61d5c0db8755094612ac02080c927e604ac5b9806326ae0ef4691809722ee2eac2f18196818f024c0418799015a019c0298757036e1d5425184ab0082032459e8c0b12622ab40638b1f06ce46a45b980d505ad031e03380c90f321d5425184ab018e0b5a029c0410106024c056806701922ecc5f087e100a620440c384e71816536458f921715ee294497640c98f3205cc4088d40815b))) (q (q (ReplayFast.packedGroup 6 0xa3e0d08c0484ef52440e583552be106860ac89ef1a4233cc46883c905f62bfc4748f811336158415a85ef034219f413b8ee3064a24b44a6896b138207641b58c0884ef06844f78cf3079205647c088d1133623a457f85610cfa25344e0827701de268c496896b036e0ad42f787f51a420bec521828f041e302402f820b17da447c19088b308ea439402d81d915be01cc5169163173d068615a85ef19e623441e488e915fe15844cd8d2107020684107836900be454c375913483430e041bd8cf315fe1fd446883c911d2266c7c089ef03410e060ac8c08856b056460482b507022eca0d0c395022e5b1c13b81a1254626fa1caccf315fe23441e488e90ac20bec1c3c1a714850e061bd8cf315fe1fd446883c911d215844cd8f8113de348417d8e75141e25344c089bb134609dc16b832106d2071c00081a12e110b5e67988d11cea2bfc4f782fb00ca290c079814905ad0dee67988d1079223a457f856113363e044f78d2105f63b8c192834b06d20dac0908b3d125a25344a4898712d627040ec806514860b5c1fc96551e4e4b945fb42d7a27e113c16b81aa856b33cc1e482b484ef23441e482fb07465b1c1558276866f33cc46883c915fe0cdc47443678f86290a19bc56111a20f2417d8a4311a21cd43f9833686b71e5c9d2433793de51643de80e7074d069e1419565051d056619b8159034e33cc1e488db17da010457f80c90fea30143d091b8866f056467983c917a60ad695b8bb284b71e840c2ce1f119505660d38cf3008206143c7815904b621a48d8425b9a162fb20d3cd2111b60cdc1ad8041228a22545e1825b012e18d431e8be1163e0d9c0d38e1d26f22d6464b852b036e0ad45c54367812e01041b0c79b024e17f43aa425b86b60cdc8a28895178601043cd8d2119e60f2446d82fb0726096c31a863d17c22c7c1b08b590a560d445c58c97199a06dcb3181870ead0d86573804084b701045d989310c86096c782435b866e0f246798ccb11b62f4c06486350c862ecc33b851686ab092c0d98ebf07410cde6908cf3066e23241a58aff1d22325a19bc79b00810b5e01880f2856b4c843d0838505e218f431c8ae8854b1e2c9d2428f8e7a45e2039c4ad0c66181c33580730eb507fe0ff8dd0850f242c817427b85d2244c0ca95ef08d24e34ab6425388e2193c3068551203e161424e906f09a108ce2438ce2843b333402040e1981602dc06a80e08417010459e8369181105ce3358eb082df23f433585f282a7041c631411b882a53e2074c5b10d861bd2067c34b2caa0da459e8791019707f4ab74081872a0204bc44023981230144588ad9151e04945f087450e86032c06785b90b6203a460488b115b2332c9118bb322be176c326802311622b845428ad71aca2b7c5f08bc31ffa4c349b086f702e6126c0b78fd72111033e6048c05019e03a6339868321562f4a067c8b115be3adc4358271054e00845708a8508521bf437a816f2796033a065cc05181222c456c8a8f0e862b845428adf1d6e04942148be1019600942ae855721663e9437e82712796051415380cf806e274498182dc8197302460288b115b22a3c3a184870e8a2b844be8ad71aca2b7c75b8ccb15c602dc46d812508522f840e181bd038a2cf413d8df1129231142d485b90b62287c4a08b9f002e032c5d9849114e230d42fa82ff0cda1bb43798a43019e2f0c26780e917ee1e4426e852100322c7c1b580be81d3269c6358fd71cf61dac4a88a1703da03a4ada808702a5033e3068611011213447eb90e2819716e44a48a1b11622b5c6b285ef093611b42ee8bd3261a253a05bcc09180a2f84605804f0fea57ac56c8cf3016e2ecc498822b114e14da05bcc0b180a013c3fa820a809f30246028bed019e02dc08d8d850fc2350402781ad17ee176ca6c966b17a6302c6048be117863ff479088b114d22a043fe87e50ff6012c39780ca823702dc5f68c0b019e30143fe87fb0fc230245f08bb31262361455f8af7023622c456c8adf199631ac1198783009e2fdc5e980c9256a1b142f9811f1292311450d8ccf043908ce5d987e120521d5210fc4dd1825046e6028c09019e24c46c48125181602dc3fe87fb023508762768bed090e5e14a69847108da1d9c5fb411b97c22ecc6658fc9163e046c21488b115ae2b842fa8c2f1aca2a1402d8c3d0dee404c5e1816b202a18bc84c814304ae2d620f8c4132dbe1504b99411b9b1203fe6659782816f30245f08b9f180a22c456f8a2d0b72049448a80cf1816087424384ff15c22a1456c8ccb0ffa1fec21480ff11c624cc37e8145023624b44ca817f016e17ec8d18bb281ff30140928915019e302c10e8487181222c456c8cf317da1f8406488d901fe2ecc49888dd11d103fe0db8c0b019e596c5f08c0518122e7c4588ad919e603245f68125122a087456f8a2d0b72121c27f8ae1150a348466587fd0ff6129c25780ff043e24fc62286871f1a24cc0f886fc81ff06dc0088b3d039e072c017836b192e4d0407f8b732c4e2d6210fc1251812004c1078d5326825cd45ac421d98161ff43fd87e1043e2f846048b9f11622b845428adf145a24d456c8cf3199616e45f68c0b085224cc37e816b028a07c447483bb023625244968a1b132a05fc1198bb30eaa1d6c0db821d167a00447f684fd0b1612d2119cbed0bde127c3aa875b0022) (ReplayFast.packedGroup 6 0x2f69cf9390814701045f080a3017a301406980c303a61e3c12e929911862c7c2ed8b59070a2e2c48d817d06ae2e7c2dc81168187034c05e80670082030c5f6879b06ea0326a3b8756818703845fb80d3017a019c020820f0e4a030c1ab9359173e17745e184c5180a2f842dc8b8b17a63ff4064930f1d8e05d40be8a5f107e20f415440c3817a30145fb872501c22f0c06985ef17c2010460587f502262f4cb3594d91aee3ff40619141291237345cf846f23ae068ca998a1926aa2d62089c5dd01a503862ed80d3817a30140518be10082083c5d980d52c86034c1c4811317ee53545f680e106ae335c5cf938b0ec22e2a070c0bd180a044c051804101a60384a6a838901aa2ecc9128cd281c3044c5fb804101a62f8405180d52c862f4c5d980bd00ce30145e18ffd01c20af45cf801906ae302c041815917da1c94a1b80c31b9a2bdc538970c82b3049c7bd875514b612ac98691471eb5044e02080d30712028c94c40d381a62c7a070c0bd180a2f84020879b0f4a1e3c5f68b9f28d22fda06ac0970f1e3e82069cbe1008203543c7811301a5035605180411c3e2322069c0bd180a028c5f080410f361e943c78bed173e025c6af8bd315022bdc6939437070a335c60540bd81462f84020804d264202f45d9893101a60f2a05ec04101464c8402680bd0bba010458f8e1d16b2013460580a326422e2c5f0948f129d034e026804101464c8405ec3892d69028e5f08041014617bc31e8d9d163e034c5c580bd009a387460580e116b102f65f080a30c7a2c7c0698b8b02fa18e45cf8625008230142dc80bd06fe035205ec0bd0082019c84f80a30c722e7c5f08c050b7218f458f80d3171605f43c7801d0c4a36ac06ac11716b1034e06982cd017a01041c2878f25ce302c051821d180a18e45cf863d003a2c7c2f78d9d0c4a2f8406a8bed084e1fd471781d703fa2afc5ac89e3010a0be41a8833481ab034c05e80a3043a019c0208c05070a1e3c9738639173e17bc6ce862501aa34ac3ab84a70446414a06ac7e1030e35da069c0bd014601041c2878f0c7218f400e8249048e06bca4840bd814618e431e801d008202f41c280d3121e0bc4673832b058e0832069c0a300ce0104069836117d9034e05e80a300ce4d646058639173e30142f781991b3903260698be0817b2f84051863d163e2e2c0be8bf70c722e7c2f78d9d0c4a02f402680c901a72f4c7fe930f1d1a034a064c5dd014502f65f080a30c7a2c7c5c5817d17ee18e45cf85ef1b3a02f460540a397c201045d980a30c8a0d5c49883cb0082028c1ab89310106302c3228b1f17662f840648bed25da294457b821d2af23012064c04101460d5c0648c0a8147028c0bc863102b1028e5c581790c62028c5408af701aa302c04189311ba103565e18b8b173e2ecc5f08041009a1be4602878f0b72522c4cc8bd281472f0c5cf8bb317c201045288a5d1abe0db40648c0b009a028c03380d51022590c22385f282f305e432441178bba1992070c5dd291d032606488db0f362ecc1008931022e2d6417c80e102b22e2c1e98dd1069a2bdc30c8a51036e43dc2f94159843a099a070cb5905f2236c498820117662f843cd93b9163e43c40358351199a03845e98293256a06dc528875715ee1f84115411791b603241bf8481253e2e7c5f0811712362b9c0cd4117a252099a064cbe111b618e43168645176608044988bc3163e55741e5851716e6293452880d51aca284c57b8bd31ffa194c06496e701c60eecab940f391a20f2417d8cf31a4227bc0ac81a101e606dc6048c05022e2cf4105805f142a06e41908bed00b60a3c13c811122a6380c861811500c220ac4758b1f17660e8cb6381950c6e01cc1558b9f003e42d406c918d17ee01fc5ac91152b72078c203892713ca54b44df8c6b03561daa13cc1591812045c02f86eb1a420f2417d820b064203cc59e81b9214228540d08cf311a22bfc4748561125a4dcc53783370d1a019413c428f82b2302408b805f0dd634841e482fb04160c840798b3d0372428450a81a119e623445c58aff11d21584090892d26e629bc19b82b50d1a1cccbc84117822e083c14743258d52323a08bc1a1180a056460489ef1a4233cc46883c905f623a46ba811722a62f841d1836b0e2a59541fc8355163d0ad64689746851f234417d80f319e60f244748aff0ac20e1a13cc68906ce252213bc0d701b6190400f41d9832a57bc0a4c5c91f4e228c7d4938d262903ce69082fb07920c9477181a113de33cc4688aff11d2158409081d90e7209dc4969373130e25ac1c0836b14861ef41d083a70292011415a80f284ef05646048d2105f60f2467988d111d227bc88c8277297e1a041fc828f1dc60da46fd8b3d04f22c7c1fc845f06aa2e2a13cc369167a0d4c1bd42779a420bec1e4832511a227bc6798aff04f20e9c022911902920fe40ec88e902420a3c771834b11b60e4c1c083691bf60d4c1b58b3d00de25944c080f30c9a2bd413b837b96962d045dd8e9684ef09dc5858b7717620d561788913168d076669082fb07920c9467988d111d2048457f85611dc6056452181d906d601745f482d7a48a5cb20ecc2fb19e62bfc7ed87b31a420f2419281d917d90ad695b806e83b333cc46883c911d2048457f856113de0bec8e691cb125a25344c3896b13820764b80867705ad)) (q (ReplayFast.packedGroup 6 0xa44123436789521704293436386fa3e7a1b0d6230b92173c24a803e86bf3db47b74357a97a1d5429383571b7e20ba1abc7550a4e148c409918a86ab2ab4a4a435392aa26ac0f64279915232546b2827886a356443ab433999be550a19bcb0f0d822c420b3c167292d0cb65af926080f712b403d432b85463dba188c7e10fba36da182c8530fbd0c0e01e8039183d0bee482838a85ef181c78c963b29210b16a4885db04065be215fd49103ee591a15ec0291dba49ea06cc09901b10aee6c08c83293200fa15ac07702750aae01e8377055a3552154d5d317150a4e6048bed2b762fda147ce9719d109ee3f987f11be109e6196861284cf0f4472442619fb6239212ec641272d096e1a28b810681008e5fb8bed0e4a008a124c7910a0108b67bc8d04843f0654317821f26f5088e3368e62843f1744a57827b21b508760ca8c18841b0ddc64542079f86320caab42018f22087a0f8c37d1a6d074e3c184dd0ef6360c3ac40c597ce108c16480c483a300e401d823d021101360268c08835b1e8c9d241ab8eb211ec64641a38d12401a00bc615002d06861f18fac833720dc8f64199982e06bc3ab41878d4a464a0bcc2f102f106166428b291042337a0bcc3832971058e6398c4c826f06541bb86410f3a5e0400c8f9f1b42026c029802f026a04dca80803f0b8a3fdc44b415b8f2e34f20acc06b1b3d054eb6581d0824f1e0c819830510f206b208dc8091a3d045e66f8fac82270a3478b40c3814a55aa041c08316e603cc56c80c281c321b4991932a81ab03cc1b48ce081a74b0437b40c3808257aa05ed3ef17ed028e0798d888107028c0c38bed0fc202f4061826908260ec479783bb10aa239c5fb8af70e4a2a44041874481874e44051818717da09ac0618c8901a600fc65e83ab180a2fdc39280a3030e2fb43f080bd0082302404195ae81a7105468c40c38fa21514b528ff2817b236c7e5960129b2030c05e88db1f96580406194d90236229c0208c090fc2061c5f680d304d622c471f8adf036e31ac0da81d701aa312c41a937510a6500c5fb40d583ae3d1c3478d290cce0eac644942517ed034e46d94da8187536408083e10d1e536a05ec0bd0a82545401781f102a63ecc47040a383e202f42a085452a2a054c01f4097812e19f433d894c812f23a447283d70ffe2532041c0411812020c57b88e706220c5c60e40839a1e2714033c30d1169010605180670c7e020c0208c3917160d5c60583d3176603545e992b715ee54e497f8b1e81070104051806718722e2c1ab8c0b07a618fc10780d32a6630145ac952905f20d345f687f525fe2c7c0418c27251e2bdc02e89e30bba176c5e1843f010a57642008335220226a48b440838082019c1ab833880cf03840518117121a019c48880c300821e6c45f81130106302c04b8b1f0c86415406a92990576049c83f40978146045c4888b8b01c2044c60583d301862ecc0358363057e2dcc0319275286a47fc5e987e1090e34ac04b411781c2010479e80e100824a7c5ac80a30f365d9458f80c302b218a45e180850226302c5d98b9f06960e145c582f907a63852089c0410f36028c481804d2e32019a070c0c31766028c020938b01c20d2c1c4838506fe2c7c5c58b5905f247fc1e983bd18160c0c5b940e1808203843c780c327162ecc05181171816044c602815b13e22c7c7bb8b5905f20d445c583d323fd045e48188c48227030c5d98b9f1816020c5f687f502262c7c00e80a3008203845738b590f1e4e2c6af835100d62bdc2fb8c29149a294c5c58c2f18c224443a58159036e18a41228bc303ae486a089c04101c21e3c0618b9f01462cdc5c58163184d03865f680c301462fdc39280e1178618a408b8c0500ce044c46380c317662e7c051804107120dfc58f8c3f1b5a1fd46054159830a010208bc0a30082243412d40e18186025c5e98bed17ee1c945cf938b1766028c02084c5022e01340ad87a11816020c58f801d0cee03847008ee1149a06dc64a8f910489045e5fb8b9f01862ecc04b8bd317da028c60280670226045c6058d2f275e2dcc58f901d00d6110208bc6770fea3c0a089c0c3012e2ecc051890319a5030e051811712222e2c4818c0b0bba034c03382c5180a18d408988c9018630a41168bec818701040518635022623241bf8b59022e24445c589031816034c03380c315ee275ca2081b70eae028c08b89031816010431a811311920e2458f834b06fe2d6417c8af713ae3e1c4888b8b07a646f4a208af91d6e278c54885dd01a6019c1628c05041e2fb42ed87f5038a2b245e19263135202141039169282d044e05181171206302c2ee80d300ce0b146028b9f00821e6c3c78bed0bb62fdc3fa81131785045e2ee80a301a6019c1628635173e010446388c30f361e3c5f685db17ee1c945e184c501c1034e0518635208a0102061c5dd01460b140698b9f0bba30142ed8bc301862fdc39284c50fc2028c31a80e1118e044e39284c50146010410789031222302c5c58bc5184e0f4c54d8af71d0634cc54895d9239e1d0c17c82ff0916504a070c04107120dfc58f96e316b1034e05185db1786177416287e10c6a01040e9878f04ba4a6463f8b8d2b462c7c00e8b5906962e2c17b8c0b010a0be4613835f15ee06dc4f195c10485030e051863517da030c0338261024d030e051863516c9) (ReplayFast.packedGroup 6 0x2fc2202d20b05fe290a023c0470809133639484d289871cfcb0e44b582ea054421b443198ba034c00a84310441126e7d2849a896722c456f8c6b23f64b12250c7d90afa227a24fc6850fe23a0224acc1704d63eba247c07f1e49043e358810e80430d944598ae312722b64690802107a243040368a1105fa0bfcb0e8e63092e122408e8921087a267c16d81c689070d944598adf145a2b646908a8f1626125caf6961d1d6201945eb83d487af1a2c1eb88ec88c31d146f392a9208510be243961c82a305340a88610884317c498883d4883f0be493943fb8f0a0b121fbc81729220b149cf826b0f621dc4abf8ea280ef00ac31b8077281d02c656b8c2f1c0e0be4571893915b234841dd8c4d086e0c84238854d0162046422940ad86f202b20adc2f102b50e9e2e5958481bb18ec1728367074e006406e85df0bb615b406584ea874f18ec3d1842e86cf06241b34357862e239a19bc2f12bdd0bee2018c228597422c48f87690ece067c905892325364b2a112c87310da0a0c2ad8c4482bf1a241b28ce3116a157c6f08ad8825f0d64a5882f901f5049e56b8d6515be3adc88493cb1e2647b207dc08d066605448b94003809e1e0c2768bb30006178c5ac8b1f17860214035804118120be474b875f074e30bc6b2843f088e5b9c99d861302a2255451184d108da5872001c04f17662c7c035804118122d6417c8e970f061d7c2768bd301f6049c1d38d65025e2f0c04296e72612111c99d86131ffa2d8c6118a2309a2000c0028a672e762e2c6658ad91cc104be3c1804f1766010460482f900d603ec8ab84dd0ef6075c163833500fe39943368be121b641b2093c04f176601046048b1f1d2e01ac5d980411812302cbb48e6281f730bc1d340d18706480406b40cd9de62d545a28b031682595c59f409399065312027c4ad1f6e1e0c3ac8d412a5217745568093009e0bdc30394dd0aee033435c404f8c72302431c86330f0612b43ac95291f6e2dfc3bd804f115a18ec25d8b590bba253c45a8ad71aca18343098085066d0336a6e938d025a017c1db8b72809f024ca9484ad1f6e1e0c3ac8b7f2982108455685dd292206dc6a087e10906013c40d8849201e049c29c887910f621f41fb8157019a181c29394dd271a006c02f823d06f22dbc07d8b70819b0d2c319863b00be0e44156978d01a22dc2027c4830696024c3c19529095a3edc3ac8b7f0ef612ec2108aad0bb61774a4881b71a821f84027801b019a18e43198391055a0d2405495cb007204bc4089242825f58940688c0717822f445ef88b51c9e4c32068c48f1ff246a45b740cd895a3edc3c182f70c0e53741ab404f812612b47db87830e7225ec31d82f70c0e53740274093aa5212b47db87830eb22dfca6084211a8217fc066809301a201dc06092150d7903463c18d412a5212b47db875916fe53042ff80cd0126120c3bd84bb0842176c020834b072230241568bc3069201fc94240cd895a20ac43d80772d5d024e2ff9529095a1e0c3ac8aad036e35040498441104a0bec00d8051245e22b40af83b914ce3bcc02d8c09064631bcaef40938bfe016ca948783095a1d6455685dd036e35043f0809306ae006c06891ad00ee057c90a83fa812701042568fb72a521e0c3ac8b7f298249c402d84210bba52446a087e1115a057ca6c80cd10264854165809300ee04bc4a3838f1de6302c23095da819b17fca9484ad1f6e1e0c3ac8b7f298210842ed85dd2922350442d897704aa089403c8053019a3d2a1fdc3f7115a107c2478b5518022f3c5ee8bfb07f60be469c8322891f22d47cb8ad9077633cc1d88a86883f22b45ab8c0716760be466e904a82bf17fc3019529095a3edc3c1875916fe53042108d410bb20b240af8527003601dc7f2921510b5057e0af805b106a22b455687e10b5236fc43d85d701260edc779841f24be302c60491ed2c99120e3c18a9317b10cfe19f94608903072c3c2949a88fb442441d8c2288eb1c94699839b06a50bee56e82fb206507ae0f58401066111c6571893915ae30bc20193b5086d11be4328ccf028710d40a1843c88bf424468b437392a20abc1b985ba88ab0f5cb224453988a5732227c18108790dce1b990bc889738e460b444985de5e32223c2f92385111601285ab21661fdc2db866f04e21bd437e82a70d8a05f4795444199fa01dc17b44338f2a12b431985d12a525aba217c0dd1fb200fa216cc4d22aa2c9cb4e44278a5a19d4327442387063eaa0f8c1f1182d106e1789726881f11844478464881b4f049549518880f01ac58b440580860cca1f6c7db293e22821f2c18b0136037a1e5c03f0b921b6cb2443c9838632421e3c535250d0f0e306901929150116022811501e10ebe6ab80f0875719b49df43a7949a274c832439f83ea06ea1cec5b51dad0e56801920a87170cbc45b4389ae16131441a8d330fb6075c3854387850e4d642ed8c09070b2f845cf8bf7178622c456b8d6505c10b9603b82e481970ddc065438197da2ffc9b78c0486ff0bdc02d86030eb623f40db83bb14210dee45582fd05fe0f1c3a3410f8d5e3c6434e8c4d021e142a0aec36902b90b961c182e486eb136c2e3852482bb070c3e5415582aa057406f41ff87a60c9c8ed831f00b61d1c454848703fd0d9e04d845c81bb00641be8367005e515c250836d03ea520c06e436d848a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x592431585cf0e3a036c66f8dbc812b0fac04a42c782f21e8c17882c724ba213c038466192163c5c39145ab8032128c06885aa81031b04040436986d22cf203dc79d009e006403d45c3ac9638dc3a8853b040638ec70481b4875b080c38287710bda17a42b588fd075a31340da85c32369197e3c282b88cb719ac2fa4205840a36bc1a146598f3a193677c8c168c971dfc6419313246e52646c9964b09be55422cac5e70bfa00ba0adc91302b515462f385fd182a244c7d388a510b21c3a27ec9130c0a06347e88550889b1724301871e88270e3c232435b8e660d6a1f9cbf3007d0ee62e88eac876b1e5c48982f1031a34f4bc6435b8e6a30ea161c72d098a4a32121c91308361e5c178835b003a217c1638242846b00fc29c8235077103460c780d0857307f415c42bb8f2e217c44e82c905860ec2081d50f11f2183c62640bd817a040c15d4303a16a1dfc7bf81b10a7200bc07c83b4817b537c05e81038072040c27e83b4817b320c05e90ea801b013c807877f094e0034a8a90b5060610542098c832e9e0fccaa98f1f089a226a181d34721690036a8a90b50efe1044181835109fa0ed4081800d1906307c01792370b2a0af2253c4a70ea919263c293988a33189432443a3a922180400581af03960e441d1433d867a14643bf82c4877318a41dc44638fd21f9c6f8445b88220ec4a8495bf08c63d6422d46498c1e00ba2e9c909155d0e9648483e3074a54fc47f884f0ba5112e47c88f70c1e337a1d2c90905490e8e12d8057068909d6469923484a31374225416d87fe03b446983a5074610d421b827504a20c240b681451b92195a323c72d258e56c2322c72d108232ea219c4330b063f92321c67719e629049f1463f8eaa1d6c3ce8aac81b70e0c235813501b5024e69480928ab721b42ad88728c7b06442fe871a86a71dac1cd835300023b921e1c6c10785025e467809684f322ac13c45b191562ed22cec4c510950a2620882888b3716742cd442782e216c219fc8d3084d0cee19d833e805300a4a8b46398c9a1ba231ac64d0d7518c632686b48013193400445ed8c9a17b22a4c64d0a9118b632686e28c5359045e946258d462f4a30dc66117a504060808bd2820f041c5e946198cc62f4a30bc65f17a5185634e8bd28c1f1a845e946058db22f4a301c6d717a517fe36a8bd28bfb1a645e945e98d2e2f4a2f3c69517a515162a28bd28a8f151c5e945418a822f4a2f1c8db00fa3e322eec8db00fa23a22ecc8db00fa30822ebc8db00fa3742188c8ab06210f0e33683c28bab19dc595404b919e012a2e6c8d51585171e46687ac8717431c80b435180160d421aec35d071516de453895c85130de4144459b8c82166a24fc8cd093d16c63668d7c83b3244c0ec42078f12081a0fcc37703f114761b28b12827304e4aa2422b80fa08aa173c7971f31074617381d084bb097428e45ad921652a22d5c79d130501c63c880708b4f0d94744451191621442056c2ad01590b9631d82e4857f176c15f43758f120dd2065c791019507ce01c81f28b0718ec2c145a58f0622620c2c90b0309167e42797528b3318cc7a545978f3a36822c9c6372da116263368c5c85331e1414c42e3805a0b8a086c10d292115deb2a80e68aeb1c54073457388f6533a2b1c4a3236d0f9600c864107ca158a2b6cc832625158e0fe80190ac5155e00c87910aad15ae3348bd28ac71e442ab947529f9155e0fe8d1106da4b7c79345538a220d945c44513813e0df41a240bd913e226c17485128083010405e40cd808203321fbc04107ed0a4e0208292824b010409240b7808202da011c04100451546020975a80eb010403a454f808253ca2a1c041259914fe020966e8a7b0104b364537808257ca117c041045d14ae0208646872301041c8451b8082245a28cc04112390e36020838c871f01041c7451380822462288c041180d11fe020864a884b01043d743d78996422c1cd884486231ca439591ae825f11fc3ad407d80fa578a041c8a906b230cc607407da9b2589428881070bd25904135807d0fbe3cbca138c490a8a2164abf842480fb589428885e92c82020c03e8667273d020eb128511020e32f407385e92c8209ac333831117da58942888107197a30142f185dd106a17a4b2088a71816020c5d98bc3171622c49ca95af15b22b7c56b8b3d036e2a3c6798eb7185e59f41cf8b3307ae4f9c2bd812f16b11446b12969f2c4a1444605808307764e44b5c851907f2144a28ccc892ab25ae2289d62504d6144a288d6250a2215143eb87d107720edcb1483f910b20eec01f841d0a274e440208c0d11522d640738b8b181e2b5c78d8c2f188d1446b1285110cd24e4413587dd271a1a3a288c5192c4901a62f985f500d2487a03dc63b00f514361b28de3160d1426abf83488a0b22d407345018422273a27ec1b1242113e65bb866d16f913be2d285990e350d36b9e861081df4d8c1a6843d134a0f3c4a940e78082302205ec8b515c624e45708a8515b227bc0e281bd03862cf405e84ef22ee2dcc03a8b8b16b20ef4b2c8bff218a03bca2c8ac30b56039a05ec0bd15ad13be39c89f089d706dc8a644e99ed61f743ed81090b3e08f2273c36524b1138645397832012379c24b8e4318ba0a0caf681c32146425c49f85b92e51135641d89bc89a71bd42d395d51be1133e37a860d0afe) (ReplayFast.packedGroup 6 0x143c5c58bff16b22f0c45882f915b22b5c4f78c2f2536197cb1c917722be2dcc60e908f1c0e1aac1de87350116173232fcbc311622b5c617929b15b214f417c8bff22be524402c94590d5606749b58e0703ae022cb7c89230f0a308c0ef8b3c8a1f02a45ff402b8d4e1af4319802b120e17448ec87230262460a015c0e70bb600ac3d986bd0c6615dc353953115ae30bc602861d05db0bb4303848703ed0bb6028850f026a01e4a48402b8d7a18cc353915f0d7612b4a9494910c0e01e4028802b17de2b5c617865f05da54aa369c8d3244d1af635e93890bb61ad607391770aee1ad445a46bd81ce176c35e915f0aee1a9c45a8ad915ae34846178d650da645541dd8b8b163e2e7c5ac8bc3087e46f404282f90d560cd48e082fb2592248a369c577116a2b844be8ad71aca30bc56c8d21151e457c3698b8b17da2c7c6028b591786187421f851d26121aac0428401189a2544709854d1be11b4e35e87b322be1a9c8ac88fd02221f842bb88b515ae35946178adf1d6e2b646908a8f17162fb458f8b9f180a2d645e1843f0a3a331c98486ab080252c455c85b523d91af68af86bd0bb615dc45a8ad7185e2e2c5e1861d00b210fa35ed15f0d7715dc35ccbed17fe2d6439388d324091ad6aff8ad68d67089c06b46b1ac722fb45ac8b7327562ffa357cb8b02ef10d421b817102ed1aae45c8ad71aca2e7c5e184c10d96183232fcc2f0c3b2e2c5ac8b1f16e638a45e1459999821d2a182c7710609097e12f850b03a20022279c4a90de912f6abf8f2489531b045e143a997da3d5c5fb433b9e4e54f43c8833a845f07d412d41f386b22d620abc1950c6e061a054c157171615d4054415797da1c9c8af88d30f66039ca4881571882302c9818b3d00ce2bdc57f85c716e62b64459853f069607d4a8440679522343c4e280670e89055e5f680e722be055c0318274805b00b466f415797da1c9c0738cf7180a1f8c9818b3d22be234ca48810f07c6497c0119235265e366a054cbed0e4e039c8af88d311662b6452182ff00c62a3c42b8ae1150a25f456b8d6515be3adc5538d2119e61ecca48819d129e12f408780a9167a4c0c75781c30fc21fb4602874711fa23dc48383bb17c2468c19393610f7630da054c0632922043c17c8b5905fe2fb4393894f22be17bc05481b70e8a1d1c3f087e30fda23dc602890713e22f848d18bf726c24c3c1bd40a9a92207d45f688570e4e457c46987b3033a176c4a781f3036a092c2548c4d075250841a4837d00fe2c7c30e80a925d6384c01d815717c2184c6e493890b3212ec3e7885b045e353a25ecc41184e302a254c72722be234c3d99491033a253c08788fd0fc21f1c3e688350a62372449381111a7630146a784d51c762d8c75c41f790c218cc353949101ce2ffc030901b17da22cc56c8a8f073e23f43f0947d0e9642bc5fb81b7167a07dc3c881b50fa61dda1cfcd211716039ca48915f07760d9402d8607095231345b9806311ae37ec5698a43036e2cf43928bf703ee1e440da877b140a3ec21b2c0e722f60c9c729806305f206dc59e839f16b101865ff901b0aea039c4088061173e18cc256837e80c32ffc08691550776204480d857501ce22cc571893915ae359456f8a2d171652444a7915f00c213dc27d860d0c2616a435f807f06ca10dc21e83f905b62cf40e58ef9277a18048bb436582d602d4ad0871a80c31ce42ba80e711662b8c49c8adf126a2b645c58bff033a12ec26284c1097a2fdcabe8b3d05b656540a1806109e6394411081d7055e06dc0dd895516e6018c39b936480c32fdc073836511662b7c75b842910e620d41598e3b157243e4030439d967a2ab476691e88427039c1b288610f6620e429e8ea723da47a45f687e11d522cf202ccc0501ce2e7c4588ad71aca2b7c49a8eb70c1214f45ff8365072601640a88061107214bc36584c10b5e263202cc3f917fe301414f84d505a6100415787e116b2197c59e8219036e180409785ed00b2084a030c8d301ce22c456b8d65185e2b7c75b8ad91a4237fc1b289551846254450089ab05f225d4a2c892301160cd4308861303de41cc1ce83d100c245ea1cec463073a47121fdc3fb29220e44101825a82ef05dc9b146619d5219242578f192c0d15c6023806e85f7100417d4407962e101c1b59324805b00b42b88be08b83337ca48837906860d1422182ad040640bc63985c12bf515c6357863712160654330857111ed1a962a087dc8d4704040ec8fe30c5107662a387d881b71e2c1788195066e244c5dd94b503b2320c65786dd01b50d86a4e83608d433ebc30d46918c520eda341c90b0d22415cac285cb19bd186e13196b310b2186cb5d417f932605fa33fc6830cfe4a0234ec67f183617ea34dc1cb03ee06ea1efc1950d2e216434d83df27611a6e34a85412a2a1a66343802e8d2f151434ad39f0a751a4e08381688cc7214c331468f8d1e1f622b1c1950c82158a348c90b2e4e23fc1758f168d1f150401742c7858e06b21f5c2f11a7624241f54357951e33cc1ab874a86372a3c665831b21b10a6e0ca882912160a6c41685710cc11a36458866d1bb11a1e08086698d1e14ea2b1c0191f3e3ed4240965309ae158a207c82b031e0f84207429b85d60a6cb93466789c6304a332c8b1197e38c2211c9e10a750fae1f584228cc715143ec40db85e2)) (q (ReplayFast.packedGroup 6 0x38ea024c5e111a622c456b8c2f15be3adc56c8aa71482348466580210e72182437582f912ea3074565945917ee01249078c3b12925e4432d8d4913420eec0e393c511f9012617c88d3106a20e441d87bf0f821ed40d786570092505c8f081d71be240e48398b3c809301240a38ac683a300ac0e842138682027c1c840ef89c6187c25e405981ce085c375802b171615d45ff8bb3180a14f45cf8bc3116a008456f8ae31d6e28b449c821301de01642f0824116b2096c36691730bd6050425d843b18221bc212dc8b515c624e456b8d6515be3adc56c8ccb26c610ec21a83bb079e31144c8847d030248347e487e11ebd090646988b515c624e456b8d65185e2b6469082f9056e25d4a2c92ab235d03be5ff8c05173e22d456f8eb7145a084c29e8bc317661bac46d85e9048203bc5ac822f0a7623f41a883ad0776170c6328f1a81df22a445a8ae312722b5c6b28c2f15be28b475b8ad91996008407d825b22d6483c0778c4507aa26447e4818084b720ec3db894b12aa4f5c4ca894114b20604077849324d63b5cb94421397862e7c26085af09ee121c10942418bd222d4571893917862e7c29e8c0517662ffc1c986eb04822d64117853b11fa002cace835104060eb41dd8b3d2a3a0b6caca885b02860a7c5004241916a2b5c6b28c2f15be3adc56c802105f203ec4ba908f048245ac90791ae848320ec23e93d71246022c8b9422f8a7617a4a938cfd11e204041d9957f0c061dc42b542178056039c0e8c71527160e02015c02b01cd0146ae583488083204410b402b8082014440d95b722be074438a802b0bb622d456b8d6517ee2e7c9878bc283ef0bf4444402b80562f820e8c02b0082013c028877f03a22dcc15f805e83a301043bf881b094e45d4807804f00560cf462688fd1e32043c32482910516305c1aa81d11e3e450c63640ed91ae03b4bc741db87fa44ba003c1a5123e001c49182db1562333c436855b100d06d6339924a835f01dc201814f04ad01de4ad86d0808300ac03b80e7171615d40318b7317da04945f0850515b234846fd915f11ae010203bc07709da00ac2f7839322be176ca4891a3033a043c0738b8b0aea2fb40928be11786363c56c8ad715c22b8c6908d65150a24e498681af17fe202c47e9427077620d44248cbd06ca0a4c5fb813d22564b1c90541af81ce18449868a41151e21845f6872711a6472c52182ff035e2fdc64e84cb10ae248c4908a471432134c24d85bd0fda0ea20d7c8d317da1d7c239864f0cae215c3378673028e563203bc02b22be06bc0738b8b0aea018c5b98bed00ee04920d7c02b0bb6468ca4880e7171604945cf8bc31b1e2b5c2878d6504d6202c6ee834e81830abc14940798876099c6f8858f12a20a8c149407797c2363c1de88d715b20104a2140618d46041c65e4051824a00ae015805110364d32028c02b17b6143a015c5db00561a9c0308633292201dc25686072c7601442c184412c1a00bc30085cb035e1dbc060859b2afd014603086330d4e01dc25686072a52013ca48802b0e060e44028807904b604d40d99155076e039cb1c816d80c602a65fb951f17fd01de073915f00c201dc5c58575180a2fb40318b7311660ef446b8ad90152290c69081f70e7e476a03bc0610c661a9c03b8575073e3012062c37d0aad01dea4886a7005601843198077180a143c05482ec80ef0d2c117900080c3039c12080c50c6e02bca48915f00ee00ac2f78b8b0aea30140318b7311620ef446b86ab15b22b8c8bd8a431a4227bc520893900b6476c17b81b7090e01843d9816d03b614f44a88a9312ca06d489c97388483031431b949100ee00ac353824120020bd4162853d102245549cf837f0ace313217ac2f50c021d441bf42f58e9a1102120d49106fa07d40e583410c0212e496f84410e9a0902062d491033a253c8af80770056031456f8ad715c628b46b28939060a2e2c2ba8c05173e2c7c0318b730d56109c1de88d712ae45ec17a8c1c860b0fec1d188110a790bd667c892318460b4c1fe9740818b143445a407780560e248af949111622b6456f8a8f18d601dc2878b8b17da018c5b983bd11ae42c49ad8b3d0e4a0df40fa8bf728420d1404d80c480ef253ca4886a70a1e09ac1828077189a312c5cf8bed07ee20d417a438991622b6456b8d211aca0e248af894f171615d46028b9f17da2c7c0318b7309ce1aac9848e03077a235c6fd94f5183a491439e91011be2308c2da82d304e10e2628788b115be31ac56c8a8f00560ca41c9915f2922253c18283bb189a15341fb85cc860b09ac11e8305173e2fb41c48bf68b9b22c4571893915ae359456f8c6b171615d46028bc317da2c7c5fb86ab26121c94a358a01180a1abc58f421591ae2dca015c6a7005618dc10a85cd120e174439181911a7623da2e6c0e7042a00ac31b85770d4e30142e6839f97da143c45987b315b20e7c0fb9159090e1ada2e6c637095a160c67e837e842b039c10a938917b61a9c358881b2695085607385db005618dc2bb86a70b9a1ecc10a91550776197c7798c0522f6016c17b848700c1197e40891550aee3134257837e842b173401580af0aee1bac2f788b315ae2b8c617893917162d6417c821522ee2dcc70383bd1bfa45ec08c94a712ce15c210ac6370d4e01dc8ac8c2b077645ec02d8607292208549cf45cd8aee) (ReplayFast.packedGroup 6 0x453475481b720022cf435582db0432088415784f5157221ca0cfc02b11622b8c49c8b8b033e3cb45b98785035d067e5e1802b17662e7c4588ae312722b7c49a8eb7171601242f080a51d625bc43359155077615d468684350d5607449b140a590222e2c243914d1d5206dc8008b3d05b6088427a839c806300c40cf8b7300564e2c5f68bb3180a2e7c4588ad919962a3c37580a51fa2085c46b91852de215d40318be300ca491460e40a596e62e2c1fe83ff00564e2c5f68bb3180a22c456c8ccb151e5bc405282170e2a2f8c3558950833f00c45b9802b27162fb45d98c0511622b8c49c8ad913de34846658a8f1716002c3d986eb033e3f4410b88d72de2018cba083bd1bf62f8c16993cd0741067e5b9802b27162fb45d98c0511622b8c49c8ad913de332c5c596f1014a085c38a974101da05de3559362814b2fb46028b9f11b6120a023c35906023e2407d8ab8806300ac9c58bed176630145cf88b115b2332c005803104ce1d7c02383f902ee081410b819f014a53aa0cfc02b17665bc48c2860911622b5c6178ad9151e2e2c5ac83590802100c17c8be32bda01944b689a7248a02447218335033e070c0f74177808e00ac9c58bed17662e7c4588ae312722b5c6b28ad91a42332c5478b8b0dd62f0c44695f52de2054433580c7042e15d428e8e0117c60194355892d248a4d8c4ca8e4303020c7421e404780564e2c5f68b9f008e05da133cbed180a2e7c4588adf18d62fdc1d487251a6a500c3fc87f71c8612fc0cf8c3b2309011e0158bb311622b646658a8f040a085c8c296f1008e2f8caf68065248a2c7c72181f123e9011e0158bb32de2461430488b115ae30bc56c8a8f17162d641ac80471c0e0be45f195ed12da49140488e43063a11c2102c5ff057105de018802b27162fb45d98b9f11622b7c6358ad91a42332c5478b8b0dd62f0c44695f52de25c2c3358bf7018e085c2ba851d1c022f8c032892d248a2654721831d1a1a07440c040c7853e031a018c02b27162fb45d98b9f11622b5c6b28adf145a2b6454787b3106a163401883f91fe6305c077c2b317662f0cb788151157225446fa947c80632e7c0158bed106a4e2c01880ef07521f84b1640ef8c1200ac5d988b115be28b42c6883515c624e456c8ccb151e2e2c3af80ef042e4614b78857517c6019450f924504ce390c18e8434806300ac9c58bed17662e7c4588adf145a2f0c0bb8b9f17da00ac5d988b115b2332c9c596f115be28b42c6883515c624e46908a8f17161ecc375875f018e085c102803105a615d428e8e0108a610ea102c84715662f8a0bbcbf70752131443194c2818f5afc15c81770c0a180c1f38101289a00fa052c85510a6081401f80c7072202946f9429f90aa214c14f82f78c0a00fa17ad20d26c61fe4176d04310e50ae62f480ef053f2154429803f020e15ac2a087d12a21099e4338865298613346f3425b9bea084a10bc4991e85084e2dd93a682ef30ac34740efad7e03bc2a08c4d0d3103be644853a8093204412f86950a823132005cbff009258e40158217180a039c5c58b7317662e7c4588adf15ae2b8c75b8c6b1272002c109920f22d603bc12d8bf70e5a191466284bf02ee0ffc1fe8c23004231120bbc0e7171605dc8008b3d05b6086c93788de82ef039c0f88b1f06e20ef40bb425b8056012410b8c050016084c0778329173e039c5d988b115be3adc8b58b8b241e2b8c49c893515b2332c5b9875f028e400459e82db23d216bc13383ff07fa255461189ab21a63114838843d0232047493640ef973e039c4588adf1d6e45ac5c58ae312722b5c6178ad91a422dccb1c917716b20d64180825b167a03bca8f8bf684b70d6477f830105b647a456781df087616bc86993b5184503be073908701dd084e0058b9f01ce1bac0248217180a00ac5d988b115c624e456b8c2f15be24d45b98b8b106a352cba688391076084c194814720022cf416d826707fe096a133c26701cd084e0738b73171645dc5ac83591dfe075c81c81afa0b22cf2005cb9f01ce012410b8c0500562ecc4588ae312722b5c6b28c2f15be24d475b8ad91a422dcc5c596390a7a2f0c3af800b241e45ac0d783290426400459e82db23d216bc133815107fa255461189ab188a41c427a96f084cf22c4571893920b1097e2f488fc8427039c6088785210e06aa0d7cccb01ce2dcc5c5917716b20d64180897501f649a484791ae80171d7c5e1802b01ce2ecc4588ae312722b5c6b28c2f15be24d456c8b73171658e43758835221220ec0d7832923e2002c8008b3d05b6084c0a8825b929625544ca89ab20e2004401083bd089d084e16d80e711622b8c49c8ad71aca565421d853b0bc2434c23e81d18d9a05048b941af9786332c0738b73171645dc30e8b59015e0d64180897524d23bfc07d8e33211e293c70841478f0a47c4a6482c9057103be3c28667035638da005c00b040638eca8e84bb17ce123c94140498092039a02ccc172992080c1098f2480932ffc6028059005607445c5857517662e7c01088b115b22b7c75b8c6b1fa217840248b5901de483c6f88c4512922644523814717ee39ec56584bf03ed051e5cf8bb30bc222c4571893915be24d475b86eb182e567459e82db1c9647a43f085af028e0eec21a8143087a0dcc0c0414791fa3c5c356825e81df20d46a58c1701de))) (q (q (ReplayFast.packedGroup 6 0x236c04c83ff24d210340318c1d077a03b459983d507150266375808917ee20fc0738bc3176622c456b8d6522122b8c49c8adf1d6e2b646908ccb151e1ecc2768ccf12a2096c0778499218600c2044c83519de2cf482380e6808f2dcc0738b8b22ee2d649348301008e03ec7c4840d0449002e2ba839301ce00ac5f68c0517862ecc4588ae312722b5c6b28adf18d63adc56c8ccb151e2e2c06387b3000e13b43758089053e2d640058bf705261c94653939d01662cf416d81e10452026415840b381ce2f0c5d988b115be3adc56c8a8f273a2b5c6b28c6b0e4a329c5ac839315c624e46908ccb09da1bac46d820f057202cc1588b33165e31146f889a9142e07b43669309265a45cc58f805b00fe19041be947285730b4c96383d104510ac650092690449002e073802b180a2ecc4588ae312722b5c6b28adf1d6e2b646658b8b000e13b4375800b0562085c15c82f50af61b2c093933b0bd61f8403f857f263e47a401f8b3d083a37ca15cc0e7027a074412486f0853f00ac00380c7171630145f6808901ce2f0c5d988b115ae35946178adf18d62b646908ccb151e0ae45fb872521163d349ce829f11522ccc07d8b2f235d0ae61c980e7005630145d988b115ae35946178adf1d6e2b645208d2119962a3c5c5800709da1bac00582b7042e0ac417a86cb024e4cec2f587f91bea022c2c284c70622260449080f1037a4cb43d386508563002c0158bb304eb19e4b3240898726039c5e18bb311622b8c49c8ad71aca2b7c49a8eb715b21ecc27688db221209d45ac82b117ee20fc39280e717862ecc4588ad71aca4424571893915b234846658a8f0a3a02cc5978b33044a37c450b86cd03a245cc432808925dd02ce0738bc3176622c4571893915ae359456c8ccb151e30748e580b308f22232158c83501ce1ecc3af800b19de2cf416d81d11572070c87341d182a2074421d42759aca30bc6908ccb151e039c375827517ee1c9441f829f11522ccc07d8951165e00c214fd22701cd09d63d9875f00160adc55c840105624daa133c2d3134a49bca53425ba4d237d487684990e8617dc0329100846f1fe4114c55b05d908966118951188a37d424c947c840b157c2b085f2839715042bc4173835207b2063c00709da1bac01580c70c12039c5ff8bb3180a2fb43f187270aea4c0c4598381167a2b7c24c82011d6e31ac6a58bf710d61d9c5108172833f48ac7e441778e5230ea0b9cf7d0b76288c52440c78dd600ac46d894301ce2e2c5ff8bb3180a2fb45e185750e4e0e044598e3d093229c456c8adf15ae2b8c09381c5037a398c6658d211d6e359449c84d5016609d486084208167124417f81f7243e255404cc15124d1016635f8eb88063291412d4007800e039a010ca8f1996290cb978c92802730ec1ea9016801717a40634007801600ac5c58bb311622b6469080310026001c01080b300b202647969177084a07c40aad5ed163d02661dd881117663134af68b1f013245343aa81b7084a39e4052c1f116b10266315965f094a1f64b6f943d273e026486d85a30c4101661fc80a500b245da052c02b1766204498f95ed163e18ac60b849500b20b04b5c803f071a007c0aa40078026002c018873900562ecc6028b9f11622b8c49c8adf1d6e2b644f78d2117161ecc46d8021014a2fdc0b98b731fa2235cb0e857500c637ec07694fb00ca4454955800682e72e2c0158bb311622b8c49c80b30776565459e8ad7185e1bac02496f10bc215d4af68435086e2c7c16c81f1125a2d644ca94a71c0d02ce0b99154814b2ecc4588ae312723ac43359155077656541608b3c8043004c0058031102230145cf8487229a1d5401084250396305a010c8b115be24d475b80a4802700c40158bb3180a2e7c4588ae312722b5c6b28adf145a2b646658b8b00161bac5e1819f17ee377475284c5029e42340108177111a3ac4b7884f709f6010c059866b0b5e45549b183bb035e24f44c7801303020dbc21e41af92da2544200808e82ef00841fc802b17662f0c5cf8c0511622b5c6b2800b0062067c5fb8ea500fe204456f8c6b090e12248a68755084a08dc114834722ee2d64634804880432f0c0158bb3180a2e7c4588ad919962b7c516800b0062067c5fb84c5211a2b5c6b28ea51bba053c4088ae3127231ac5c586eb0042121cb2f888d1d625bc427b84fb0fb2010c059866b0b5e20d48aa93631ab2422c1dd87310872249c2834021978600ac5d98c05173e22c456c8ccb15be28b40058031033e2fdc262908d15ae35947528ddd029e204457189391a422e2c8a68755036e1094ac485751e2e00846fd915516e60eec02481770869067e5e1802b17662e7c4588ae312722b5c6b28adf126a3adc56c8d2117161ecc375875f033e05440d78f2d16e61e141fe9001167a0b6c1028eb12de219ac8aa83bb087a099c14f86ab12a2308c55c898f044a358c0c0429f80563cb43c28b3d16e61bac46d90a107a9099e2da856110e908160d78b7311622b646908b8b090e421c8a641af978600ac5d98b9f11622b5c6b2819f02a22b8c49c8adf1d6e2b646908ccb17161bac02485e1035e223475896f10cd645541dd85751c0201943559363087a06044c78991132625b44a884010566023c11291c103ee0c7a0d7cbc3173e22c456b8d6502a21d7c4088adf126a3adc5c587b3090e) (ReplayFast.packedGroup 6 0x1bac46d801300ae1ecc03b8bf70106327441a908b01662cf416d8e4b23d2156c2dd8a47149229840fb9073100d02ce408879d1e6210b202bcbb31786004c45a8ad71aca2b7c6358eb715b2301427686eb17fe015c6a78bf71596422c6218c9d241e02cc05f405797fe2ecc5e188b515be3adc56c8ccb09da1bac3c185ed018620d402b8b3d20fa47a48f1848702325bc4063405798223c7402b40c3a9321dd46c984d70cb9004e45a8ad71aca2b7c6358eb715b234846658c0509da1bac024801317fe353c5fb872d211639ec6218ca7241e02fc16982db0166547c59780c703361f843f3825f26c60eec0a880c318ea45ca063d26b2085030e59e88b515c624e456b8c2f15be31ac56c8d210dd6182c9eb814b028a256421b82cb07760c8c736825f00b62c7c67e864103220d8a05fc8b515c624e456b8d6515be3adc56c8ccb0ab621cc11485bb24d229140a882af12a102ce0d4832905a60b6c0b989a905fe248a058c8110f06534cb4e84ab09464d244268548810f17a4408808704be1e0ca69969d1ee64d24098853b0c3238e428185730e35015e6088df30bda135c02b4013845e004a00bc577002e039a043c5cb0956072a00bc00b000e005c0438b8b16b222d456c8ad71a4230bc05887830f3a1f52058cb7324f25a72043c00b002e1ecc39c800709da1bac01588db009201dc5fb8b8b176630145e18b5911660be456c8adf15ae332c6908eb7185e359486080fb03d632744a88a451556020c41a920d040a201c2dd827e81072044b5f87db1e2e18fc38b915480ef002c40880070f06534cb4e84ab189a10b455684e8802f2e2c00384ed0dd600ac00b963922ee2ffc5d98c0517862d645b988b506022b6456f8ad715c6547c4e1908f199625d475b8c2f1aca24e49348e331dfe38a407d808b0106249c4918921132626a423182671c9607ba00bcbff180a2f0c5ac88b515b22b7c56b8c6b185e359400b8d4b17ee1cb473d8769194e400c7a6910d00ee234c15b92c3241501de5ac86eb25364f5a00bc02b17662f0c45a8ad71aca2b645208d2119962d646028bff0726001c276875f002e234c15b897505f2489c86094590106021c03b852f0d964cec32b808b075d01de200807705f5021e45a8ad91a420be486088d312ea2b5c6b282b715c624e46178adf1d6e2a9c5208ccb04ae0904955808b0fce14b419f867524d61f243659103054221c2041c83b221211f403bc9551246288c04591950c25005e00580070f062d640158bb32a4e17a40098cfd11e2000c08081910276016c6a490630bed004e12f871729a5002e0738b8b0026002c1b880172002011e0f88b1e802f07cc009cb8b000e031c00588b3002e2fb403b801317ee3f4456c872516e6235c0318a428027004c043804680ef005c5b98bed000e031c00588b315ae30bc56f8c6b15b2189c5ac83011c663bfc03f81d7010601dc5fb87251a6a12ec31093650bfd01de8368077010f215486d407789ba1df2023c013018641b200bc007001600ac4598ae312722b7c6358eb715b234846658a8f180a1bac7e88bb317da011c5fb8725010e005c14981d700622c7c0cf8fc90162085c510886b10da19e4a7a842b08c100c604f88770a11005e5fb8bed17663f441c988b315c624e4570897d15be24d475b8ad91a42332c54784ed0dd6236c41e883f0a3a01dc45490c10062005c59e82db2172402c0a1806500d603f200bc20f03e22c7c0b8806b017e085c00b4077907e1c944598ae312722b6430486eb1486472c17f807701622c7c0f88b3d05b642e4189814281632a3c0cf8fc90cf24bba043cbed008e2fdc39280c7001600ac5d9800711662b5c6178adf18d63adc56c8d21151e301427686eb16b247ec0418f4d273a02cc45490c101de08a401882cd027a100c19980b100fe021c43b921f25de00fc3a387e104d206dc14e8f1711f903be4598adf18d634d47a68eb715b234846658a2109921f843fb8c3b1a920c843a083bb1ebe17e2041cbed000e00ac4598adf18d630140238bf716b247ec5d98ae312722b5c6178eb715b2348454784ed0dd620f407788a9022a00c420193b508e2020c199843b04fa07a40438865243e51f208ac8a9005643045d940ef916602ce392841e80ef20f456f8eb715b229046658a8f199e01dc01889230cf2124432981150bf1011e5f6802b1766001c063800b11662b7c49a8eb7180a13741008b3d038648fc0eb877d106a08b47258b230165004e26e8e3b182d002e2ba800b01ce00ac5f68c0517862ecc4588ae312722b5c6b28c2f15be31ac75b8ad919962e2c06380070dd6011c009812726761fe43fb8089023247a459e80ef17ee1c9465341198afe16042f540ef81ce301406280b3833e2c7a044cb73171645dc5ac92691c5231144c894a71bf9004e0638bed0016011c5b980e7005630145e18bb311622b8c49c8adf18d63adc56c89ef1a42332c5478b8b000e13b437588db011204f41ff926901662cf41248bf705261c94845840d00c630741de80ed25922ccc00940b3a72a0b6c11b408989da1bac86182f50fee4832023c0e7005630145e18bb311622b8c49c8ad71aca30bc56c8ccb151e2e2c3d98007221202240234099878210f408c811d1cc500c64a88225004a00c2044c6eb16e602245fb872501ce2ecc4588ae312722b644f78ccb151e)) (q (ReplayFast.packedGroup 6 0x2c7c0548bc303e22d6480182df1c0a2544420858b198502a656c8a8f19965e0c024898110ae38844a48adf18d62b8c39386c9015203d4421839b2b76422c30581e712b2249a054cae1150a2b5c6b286c9234a24bc6118e0f1496428c069407994860bfc90f85f7062a57a2034cbff00ae3f4456c8a8f00562ecc5f68bf71c422b8c49c8ad71aca332c0038be10e4e2e2c5e186c9234a02fc0348715239602a442b8baf0dde01e2034c727017e2b5c6b291a515b2290c56f8c6b154e332c5478309060e0304941839b08ea3b9461189cd214601a2060c4cb2416249c1278843146e155205fcad914862b7c6358ad704f24b0c4ba839480af2b645478bed17fe001c5f0802b17662e2c0188861017e03044f89001167a015c062cad9199640244548ae1150a2b7c49a978302ba070c013894900d657a478d8a4b12820312060cfd1018103162f8843081872b7c5168ad91996125c62e95ed0dda5ca2060cb8b16b20d640158bb3000e2f845f68ad9199602fc80488a915c624e456b8d65185e34845e193d50d8e5e0c2738df1188a254417d8f6d26d610ec0f286ef175d015e39387ef00ad02fe5ff8031000e00ac05989f1167a2b646658a8f17662f845f6872714865e0c8e582ff016b215c0e1921f2bd102ce5f68bff0e4e489c5ac4045948217d4022865280af07043a240499c420122018c0070249009640887db0fb22ab4b2f914c8017543c081862519f9001e0738025000e015c5f6857500562ecc5c5880b0f66002c483886111b622dc56c8ccb1a4200c45b9806321862b4c2738b3d13e22fdc0598205212d02ce3928d21151e1d143a192ef220a29c417f866b049902a60a88a0105660302041c06b29ea516c50840579016241c02b4025800e241c054881b01064e245ff857500c60094058cd0717ed0096003802501532ffc5f680312c721c9c053c57500c63072044c2ff243e5cbc3a340878386234c39388b729562b6417e82ff151e332c42b874704ea487a041c5e911ed01de45b8ce315b219ac69090e911fd012642b8df080271f8469d87450e86044461a400b81ce001c009800b0aee020c7e8804916b22fdc5f682f90e4a4e245b988d7183901264058907271232ac47b80771e1e012478b4083800e002c40588490fb601de48393f702265c42009c007120e002c405801300af4e2465588f71e1e3c5c2f4828d00930a5c7d787dd18e21522009c5770dd600ac00988b515b22b5c5718a8f199634846178939006245dc7798b8b17662fb45e18b5917ee4aac703872516620222018d389000d004e003800b0aee004c45a8ad91a422e2c03a8bed16e62b4c59e40139092202c483931f04763c5c47f8c4d0b9e203c3c583ec8017001c2bb801327122d645ff8bf70e5a002a009c0070026009640d8907002f1dfc9048ea08027001c5c58bed16b22ffc39383592712002eb1c967916e5001e07380130016001c0158017004a00c402b8fd1176640046028b8b17ee2cf45b980631b1e0b6c1de88d722f653ec56c8adf00da0194398872f1a4227bc75b911f124603b4667855a8063009400b80130016001c01888110cb100c638a9639028e05b2012c0170026002c003917700620124779802516b22fdc51c8b3c804b005c003800b002600c4408862700561e7477c80252d3a5c643aa83bb1e1e23cc27881b709463dcc09880772682033203bc01901b1012640891570f06074c429969d0bca3f442558549269100c600b80130016001cb1c80311de615dc05440318c4e455c3c184dd0ef638dc60b8199007621dc053882719fa3c5c0c884ee802f004c0058007002e204403b80832dae00c4b14849510b900c6059804900623d1c60b4031989a0f9c2558cdb00125ae200bc0872002021c0058013000e005c7e8805709da1bac0158b8b176630145ff8bf7167a353c45982db15be3adc635920f23d239ec621857f03ae08a4018867901333f2458f40878016004c00380171fa2015c39c84ed005607c438a8bb317fe2fdc6a78b1f0e5a234caf68fc92a3e331433a82fd05fe11b481340578f06094200bc577002e004c5ac8bff17ee22cc17c8ad915963f42012c8fd164e1d5a00bc0070026002c0e984ab189a1e0c26e820104da0992009c57501ce005c005800709da1bac0158b8b176630145e188b515b22b7c56b8ae31a423adc6b2893900262dcc02b808717ee02c464e80b5167a0b6c012809903a2392c8f4855b04524f042dd83fd185902d63ce969d036e37e2012c83f116a2b5c6b28c9d15c624e456f89351d6e2b6466582db013207444a8898f148a02fc01283bf042610f414181810442240405a8765250502fe6f880c7040a3b5a058c81116e622d456f8eb715b2348466586eb11b6097c1dd806321820c7c0db969d229a1e742438b3d0be642841ea820524d63b5a043c0b1010d015e0098b7300562ecc5e188b515ae359456f8c6b1d6e30145c580170652001c27686eb17fe58e402b8d4f17ee1cb4621951f194e422c9078307061202fc49182d305b64b2a02bc01300562ecc00b80070ebe58e45ff8b73116a2b8c49c8adf126a2b646908c0517160ca42768063183a423c1de87351b9e0c8478281db00ca03144908923167a24f44d482db002a41c2009c02b17662f0c45a8ad71aca2b7c6358eb715b234846028b8b002e002c39c800709da) (ReplayFast.packedGroup 6 0xadc56c8ccb04ea085c6178a411a422a3c17c8a4323961ca418881c50ff20c7c1918ad10e960f142f88927000e261451b86cb078d02966028577005a1bac46d8bb317fe2d645f687270fc60be445b8ad9151e332c6908a431c323aac710885711a6027e59783cc805b001453386a7000a0a1c48586eb013e082c1b58b1f005a18dc14d88fe813f0014143890b0d4e511cb1c8429206a018c0cb409194ce001203ccccb0bea17cc8878a4111a601e42468128811f31144a682fb1846268c19881df038d01e64698ccb1482443c2fa89271b9226149434057924600c2022c031006b1b149da86f6806325bc6118091088d00ae88a92e31485009661d84c30645001600280e6800f332c8878044800b001c38a8057006a00c4002880b0056236c45a8ad919962ecc5f0866d0be6121c03c8755229a1e543cb8aad1aa60e5c0128faf10fe058c11e40798e2a22d456c8ccb17662f849018b1f0cda17cc111806504ea2b845428b8b02562b7c63589351a422a3c3d9886117da085c53884911bf62dcc03c8045114e22a471f84e7212d011666585f30922472c6ab804480f32ecc5f087150446019425486c32c6a07c45fb9339167901a60f892f91785015e0738577000a01a401a8031000e00ac5c58bb317c22d6445a866d15b2332c69085f3090e45348c381b70f2a1e5c73c80250776015a034c03500620014003802b11b6039c2bb87b310c22e2c5d98be117da2d6428282230cda0be456c806d00ca0e2c7588c35079e126484b8df1248a38fa01ac0050062001c01a80511aa6202c034405790fe32aa01ac0e7171600c4002803500a21ecc43080070056236c5d98be117da2dcc02b88b117ee2b645478ccb1a421c5403184e721820ef4190806525de402484b4057aefe017a028c80b00c201442a0869480a331343344035800a1ecc0188861000e00ac46d8b8b17662f845f68b5906b2303c56c8ae3151e348449c803517ee1c94028917716e610341808057083e0ef46fd8b330716058484b8f5680af05ec1e0843680a31c946078ad91a42332c54783590f66236c1c982f92f0653fc9ad89c91666253201ac0050062001c03a8d53000a00c44058849284e14ea002c0e7006a00c4002881b000e00ac0288bb317fe2f84458866d16e62b6456b8ccb0be6121c750959f17ed0146028807917ee00d40158bb3000e2f843368bff1716015c1c98031000a206c56c8adf15c22b8c6658acb18d62a1449c85f50be604ac02d848727a60bf404f87150d86480c58f83292f06023c3238a00811f10dc21a816b011d027e52088d30c9e011429881f71309023e25486c3011e2cf416a82cf21c1023e04f87970a260df4359875c80f300d40158bb3000e2f843368031000a206c75084870e2a338a022cccb0089015e5ff805115b23484665803500562ecc5ac805717ee0be456540578062001440d8007005645d475081b7090e17cc335866d09f223f483c8b4a80a31c5445a403597fe01443968035000a2fdc018881b22ea3a840db84870e2a22d456c8ccb1a4217cc33588fd0776476a028cfd1011e00d402b805117ee2f0c0038be117160ca4018800510361c5445a8ad915be2b5c5708ae3199634846358d65150a24e4bc191a5014a17ac2658079167a56cc0538c2312aa07dc83990a3188a3e9467140a7ac6e16cc25a40a5916a2b5c6b291a515b23484665978315be31ac1c986c900f22cf4ad98a01184625544a080a5115241cc8518c4521c2338c7e4849303ba06e400a8c9a814b307417e82ff080a438494183cf26a63b92028c031000a206c8ba8051011f58e405340519d421dfc29d82031efe06c471c87770c963c740284057806a00140188b8b00ae3f445fb8b59181e2b5c617835905f207ac6b28adf18d62f0c04786110bd644f40ce853a811f2fdc5ac8079167a078cadc860b2e0d01e640d80698f2e3be429d405797162d646078ad91a42332c0188005103645d475081b7090e39e41dd816e806b00ac5d9400581ce22c40158bb3000e2f845f68bff15b2332c00288d32f060122002cae1150a2b64547802b1766001c5f08bed17fe1c9c5c5803110c2015c9b48715000a2fdc7108857129a31144e880350092031459e8069163e029459e8ae312722b7c635886120060b7c7028c23108219146628f4d173e12ec26487a30c5e006461d842f0a4501a6570897d15b23484665806b230a43fa024ca8f10ae332c39391cb00f100d65d98ad9151e2b845429369009225b4710885712922b5c6b28adf18d63484665872710c22f0c8b985eb1bba46942658b9f206e07dc37d8a4302ea05f470780c5225a2c7c4218b3d16b2023c00c95bb0f460df497a8ad0800b3f44003871500562e2c5f0805717fe00c45d98bed15b2332c8048ae1150a4da46908bc300d222a42738df1143e17ac8b9875f15ae3594547872710c2031459e89f116b24f5452c80a9000a06f499695e9192638fc2f884d1006a133a054cbc301162b6469084e7188a37c4571893915ae35946178ccb176646bc90f84c7111a57a461181af063a4b1c9b54069951e2fb439391cb1486489c17f8b5913e202d459e405795c624e4570897d15be31ac56c8d2119962a3c0158bb3000e2f845f68bff0e4e2e2c018886100ae2fdc710806911aa1c54bc188570092253462280c513a224fc59e80c321fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2f840028429019a0e0c5d988b515b22b7c6908a2d0062003c2cb80b50219003e4088005089600a401680cd17c230145cf8f2d0b72003c0774031916a2b845428ad7185e2b7c6358ad919960be46028275044619b42f9806501d200d42438ea90eaa2fdc3ce8b9f0b72122419686fd00ae52948b04023800e2d640168be1163e378c56c8ad7199634846b280d31766040c6b4894e800f00b4602800517da001c458808117da00b45f08049176622c456c8a411a422a3c0188007000a10a446d8023167a017c1b48d530386031453292db230219b40718d4d1785008e6028bed005a2f840248bb311622b845428ad71aca2b646658a8f000a001c0188379015e10a404f80c500c6011c5cf801903e20cec5e18bf700461f84053866b018a00141bc844b01da23f2053c8b115ae35948d28ad9151e4e743928ccb20125e0c5708a8515be31ac8878eb1187a12443649788808f1ecc4588adf145a2b646658a8f11b65e0c023409f86f202bc214858904ea19b45cf81f106762f0c2548bf7273a30f2024c007180a2fb40168005013e2ffc3f180491161027e8af802d000a00c42ed88b115c22a1456b8d651786001c5f0862d261a4bac25d807f013e55046a9409f805a2f840029575070e0b9431d85c122b21174335816b1af500c60038bed005a30140028b1f1bc600c4040cbff0fc6012605f8022806300b45f08b1f1bc62b6466580311766480c690836b000e30145f68005018a354c0318377025e04ac19d80228063143c0168be1000e2fb460280c31aa6018c8af8b1f1bc62b845428ad71aca2b7c6358eb715b23484547836b000a083c2ed844517864c2498692eb00fe55d45fb872529fe329c2658080800f30145f6802d17c22d642bb853f05f22b645478ccb000e2ffc1c087e31d56143c5d99783151e388442b8d21009224b461a88d513f2027a003cc0517da00b429f8adf126a2b646908a8f16b20be42bb80050852236c09880af00622ecc0038b3d00be070c0ae900b23020c7c568806d0181001e0168bed026200c45d98007015e1ecc602853f15c22a1456b8d65185e2b7c5168ad91a42332c5478b5905f215dc5f080050852236c1c180a716e6430c0238b9f00323f445e193d5096640245fb879103f6047c0a287e10ff237d4331901501fa00fc78a805b031225447b0807f2385051656b8c2f15be3adc0938ba510d9047e10782cd1eda4fec1398f6e81fb35243a0961c808f13849ad9009008d00c68af8007815e3014016853f15be24d456c8d2119962a3c5ac82f90aee2f8446d8007167a017c0e1815d063e047c0188bb30b12085c56880fc806300b45ac82f9000e2cf40ae85770a7e2b6469081c3063e047c02f80af15ae35945478be1000a10a446d85ef0bb62f0c254918122564d6c8e5806f0e5228fa003c7b3180a00b429f8ae1150a2b5c6178ad91a42332c5478b5905f215dc5f080050852236c0a28bb30b1209d4346866d173e0194758803501d230d40188bc3000e235c8c04031815e18241008031257a2fda0a2c005070602bc3d9802d0a7e2b845428ad71aca30bc56f8eb716b20be42bb8be1180a10a481a85db178612a4975807f02860b9431d801901be05ac22c86f70cd645620a1cbc3226612a45cf86ab0b724c3c8b78d51210a2e9413f9014826304940168be1163e30145f6853f15ae35946178ad91a42332c5478b5905f215dc0538b731c0604a45d9943300d639b41e2932d098604bc3a18fd1092212645e193d5235d04be035922b249904ae5d9938b2bd904a68af8125963e00b429f8ad71aca2b646658b5917c235a4901813e82330014408844b022a146447982eb039214ea08ac0051022112c014915519be0fa422185411b71044e3c28422816b00141dd8cdf063e12ac27540299022001405a85190c1e00a2086c51922a9003e007823905e613fa081c615000a03348aa8cdf095e15041cb40f5800a29940808cfd0c2e14da04ac0c5000a0ddc07a879d2d3a073c28c809481eb2044002844b003a03be07691550a32183cac481cf025e12c2076c00519be0fa422b86a50a8240ec9a4823e81b300148a684af19be04348aa40d380d650cc64883bb01a500a630d85450051034e8aa81b70cd645c48a64095812a4552066c811000a5c943308386818f00142088d96818b00141f184111e8e14ea061c00508220f8c9fe40c1a6b6011c07e40a7814e02d600283e30d0e4562053c0050c4a183c615802f04c61a82016c00514ce00b2052c3830ac500b6002901b0059011e24b918517c60194922402d97da2ffc39380a5005a00144858047018222da023c20b06d6011a04fc0050852236c0328ad106420a041ee402d800a406c053802d000a242c37588db17ca2ecc6028bc317da2fdc6a78bff0fc652345cf809f018222dc105836b016a2c7a060cc05000a2b6456b8a8f14f23abc5b98b3d06ee0a5204fcbed180a2ffc3f18b590aee0be4aa58ad9151e332c6908acb148638647108eab273a027a05ac64105361a0a053c005014e406c6028bed005a2ecc002890b17fe1c9c3f180bf116e0d2c105836b052a07f458f8b7300c658e453c91d3151a29349c58eab016a19ac91140bf8e4e2b6456b8a8f14f23abc5b9932f167902d6002890b0f220e9c00c868306da20b2054c02115b1029e002901b0149001e45b8ad71aca) (ReplayFast.packedGroup 6 0x2ffc3938b5905f2039cb1c8c1c8083003c5e1800f0016011c0248be1095201045f2804d801600c4b1c804717ee039c00282f11212018c521834d1dce2b6403f84c5116e496c5cf836b0f462c7c1f5885e808300141788909009a33dc0208bb317c232f4336841902160262024c0350015011e002837705e21e2c0028909008e337c410936711ed011e00289091a390106014880b000a0bc448488a1035a15f49184031800a0ddc1f184111b21004e002890910365dec2b7869e801f002c007879710361932007c00b000a33dc020800f00160014484801307d600c45f2804717c22fb45cf8bb327162fdc02492db2c72018c1d5844a8093039c002857716b222dc17c8ad9199617cc33585d32e39011e0f882c68063004c020800f00160014026804700622f845f68b9f17662fdc33685890e4a469c6658ad9116e15dc18692db042a4efa018c00507d6242422540138082003c00580050852236c018804717ca01243f08d3b02222ffc5f080e717da2ecc58f8bf706d601ac45b8ad915ae2a3c69091050026215c1908a790cfd012600282f10f46242469f8cdf035a217c47f80ab05923fa2009c2ff0025011e00282f10f46242469f8116806300c40734041800a002c0238cf70081011e002819507d60e0c31585ad23260ce2022c00507c6116a020c00b000a0614026803197664e2c0aa4029a0360012011c18d083211a2007c005001633dc1008bb30062039c002800b05e21e2c011800f00520fac1d286b080530014178878b0046003c01a8bed17fe2d6401486d2806b0014484844b104634ec28c8da28063176c5d9800b000a061401880e705e21e2c011857727162c7c6bc88b6806300141f5838301b500b642c846680531c9c5cc8497080d008e1bb81f1003a3702007c0051212212440582a48017039c003c02d000e002c0078d5301ea003c005802d1aa6031c556836911662b64665800507c6001c5f08023176619b49018eb1163e121c144875b031e33f2011c00f001600b46a980c7155a092c602836911662b5c6b28adf18d62b64553800514ca10441f1800717c203645ff88d300462fdc6a7810518861f840eb88fd19d6043c02a83488047253ca48848f25d5003e0058007005a00145828bf7001e457c4588ad915be2b5c6658eb718d6008c07a8b730052165c28c81152ce900a601680070016003c0028b0517ee457c07a8063163e02541b58bff2c72547a011cbb317ee083c5f08c05000a10a45cf81190b722ffc6a7887318860a8c020400f805a2f84003800b001e2e7c3ce9529176619b44588fc9163e0064034400f980a00140168be1000e002c5828bf7085222c42dc8ad915be2b5c5708ccb1d6e31ac6b28a85261e2f0c0078b1f25b62dcc03188d70bb62ecc3368275221e39a437e802b0d8a05fa007cc050b722fdc10780050852480c0da8bb3019a2ffc6a78c4304fe21cc8b5832a8017001c0168be1180a00145ac8577001e2ffc011802900622cf402f8d5311660f8c56c8adf19963484635963f17ee457c5d980350f06011402d800b29a623f43ab84a30a322ab40e686908017002c00283e319fa23bc0c781010275011617c80050852236c6a4917b036e06fc33f954e806b00b4003800f004600a40188d53180a2ffc59e8b590aee22cc56f915f17662b845428ad7185e28b475b8ad91a42332c00283e3015e0be45f08429173e16e48068c67006a23f43358e690dfa4ed4022848709261d6c80a81b700da3522022c4f70bf6162c0369160806b22cc56f8eb70b72319c8068ad7185e2b64690800b000a0f8c17c87e119fa23bc33282710222063c08088390276016c6a4914f04224384198814d282d00c60148023001e2ffc2bb8b59000e00b45f08c05000a10a4107838300622ecc45a8ad915be332c75b8c6b006a2fdc6a790031886075c0208b9f0b2e1e7400c8519048a091c0db82cd2682459c43640418b724abc8b5827f2f063dba01ac00500460e0c0148007006a0064240853a806b00a40188113000d00c68af8029804602bc0078bff16b20be42bb80070e7200b45f08c05000a10a4469803100522cf445985db15b22b7c56b8ae1178612a4a2c8eb718d6359454292eb011644ccb1f897517ee248c027847d173e478c8b58d5122de4052018c8d305f22f845d982230cda22d40328ad915ae2b84665945912ea290c6178d65150a248c1e180e9008900a60078bff16b20be44588ad900522b2c5fb4029805a2f84602800f000e54a45ac8bff004602bc2bb8b9f11622b845428ad71aca001421485db0cc22f0c25486ab0fc235448b78665226620ec8b04023801e2ffc5ac8007005a2f8460280050852236c58f8de315b22b7c6658d211d6e31ac0928023167a017cb1f8bf700062e7c2dc8c6722be2ecca19867f1bd1008e092802d17c22c7c6f18adf18d63adc56c8d211996003c5ac80070e7230141078129176650cc0358c910502008c5fb8d4f1e9a1a740e389a32f062532011c0030225003e2bb8007005a0014408800f1aa622cc014853715b219ac6658023176617cc243914d072e2ab42b48faf0c6221649ae4023980a00b42bb800f167a22cc5708a8515ae35946178adf1d6e001c6a98029004602bc3d98b5905f22f8400284290bb601045e18143106a013c1ae8bf6801f008c057800710222d6417c8577005a)) (q (ReplayFast.packedGroup 6 0x1c542bb8369019601445f08bf700ae1c949ad4057800e1a04187830b126e17d202acbb3008f2fb4012c8b515b2332c6798d21008e014498d804d0e560092026c0071839009639481a30049011e00288b515b222ac0238c0a80130024073404987b61a2c0369016808f001c5478ccb19e6472c52191cd1cea0222004c0091765011600383db13e637aa004c00917d9002e0808f9300c100260058009006901062bb81f106d100d602080450e4a001c01a88b0808b001c5cb849711622f34afa918515b21a240328cf305ae0082020c005173a587c5fa872500422b642884021800e0082004c009008a002c0208050808b1c541b48da52de605e40b38bba8083001c5fb8725116e00d656c91cb00690026005800518162c7c1b5800711622b6467991cd239600d4455872524aa002458a4035800e22c456c8cf3239a2f349ad82ff243e5d0c9dd402d80aa22c2005c0e717660134023800b10c200b40248035116e2b6402f8005000e34846658a8f17d62e74b0f91cb008100d642480348083001459d8bbf20ea42bc6498c5d25f6476c2b08285187500b65f68007005a014402688b515b22b5c6658cf3185e35948e68e7517862d640d182f9244e03ec188402d80a20134023884910c25dfc45b8ad901e601045b3823b0f5200b429d404180a201340208047116e2b6407980072efe22dc56c8a8f109221843d480710fc23e4c7cb83bb0d0e2d74a4390d880830144023800b00d201140208bec808b174400586410f12212400c96f30a4e135c03b4041800e013443088b500ae2b6456b8041151e33cc6178d65239a39d45e18b8b16b22cf4944929b008901a6430977f00d2081c02a95de80ef0fc479b84b680e3198c0ec84e51c7614ea034c7892362018e101853a808f0134023405f9fa2015e45a80558f522b62028c005181501360268714808f2fb4023800b00a201540038fdb1f2e0eec1e98b8b07060cda02acfdb116e2b6454784171512584a028c0071fb6002c02896f309b601c41544051800e3f6c45a8f9715b20f4c5478cf304c219ac10e8b8301ca2c92023c00500162ff47ca8005008e154c026c57700620da2023c005000e2fac375804d008e587c5ce80a9116d011e0038005244e2d5c1be8046809b00140038beb16762efc45b8087248e52ac56c87ed0fde0bf45478ccb1a422ebc3a383d50be2048c729404996461e246418514808f032c1f240358f163b0460b402d83aa080c0dd400b8016039a007c3e10059002e5d98bed0016003c2bb8b1f00ea2cf45ac80351165011618892268083244c42487890ba23ce44078aed05d200bc2ca81930aca113417b403598de0f22007c0070165002645a8ad91a42332c03585f70b620022005c00f01ce2ecc003800b2efe1c5445a8ad91a4233cc66580351cea2e2c5f68b1f07a6020a01ac005006a2faa005c71513e2002a01ac005163a2efc5c496dd00d64a92007c00f01cd00c648982f106ee008c2b64017820e13f48f98594801f003cbbf8eed2efe006c42489130f1217442cf8fdf2362203ca4c88a311360ab426b820311023e4c25b80f701420634293816906861bfc228910a801f003c00e8eed00270bc43c58dc2801f032c1b4800b800a302c5f68b3d17fe070c3f54009800e307458d82fd05fe487a003c07d000b00140488008800b039c003800b000a003c80d8008801f039c01a800f17da2cf400783691766021c5ff4007800a33dc003400981ce001c00b8007000a33dc0038031001e004c0048577001e001421488db17da2d6459e8bb317fe0be40e188b30e4e2b6456b8a8f1a4229e471094110e8900c65f08045000a001c48480090aee003c21488db09522fb45e18b59167a2ecc01888b305f2070c336880b15b22b5c671838b1cc601045478ccb1a42359424c9361092e4994895839328224c748114045808a2f8400380090aee003c5d98031116619b49278bd515b101160048577000e01143d9800f10c2236c45b8ad9151e332c6908bed16b22cf45d98bf705f209d410b8d6b29fe425a022c00f00632fb45ff8b3d010e2eca004c0e70016002400bc047000a242440d8031006a003c00b8044808f0014484800f19564fdc51a8cde808b0da45ff80630161005e40d80051212005a018cf6900090026002800b1212003c0738031008e01141f1841114ca031c96d80351e8a3d8c1b48bf308ce0bbc1378f592af658bc00481390ba61f844458d81116e2b645478bed167a35ac5fb4047801600140d08045801e354a018c00500162424018804707c6104453280c7008a0de498c8f4506922fcc23381b305de09ba023c03101ce003cb1c8bed17fe082c03194aa8063039c002800b121233dc4058031034201060078bed17862f841058bb3167a2dcc03186c1038619b4459807711ae398c56c8ad7092e01b40328a4114861cec6b2910504a500c6005800f002701446a9400f801e0244002800b001e206c3cb937f12120bc40098d3f205900a62bb86b901cd003e0078577001601045f6802927120152007c00b000a01040c2804700522f945cf8035001e2f0c005804717ee13140738bff006258e4194820f00c62b2c60e8eeb009a0b0c54d836b10821b341a94041801e2f0c07380410aee002c02486b9000a24240078cf700ea202c5d98bed17c22fdc33684a91276395c1638b9e80ab) (ReplayFast.packedGroup 6 0x12fc0fb92b881af1044489819506f24bf4ad580d708ca082409a941e819b244c6d28195043a180c302859505c600fa005c80900161a5c42c80c5ad7214ea007c15b0f2e003ca8a85fd10561542030c5ff12260654b24862b0e3a173c2e485952a2a21648c4405f80a2042c0734055922617fc1f780550bfa20aa02ac9130bfe0fbc1dc82ef0b29003e178815b1226545415d882b03261134007404b90120182002c0e717c2012c0028051171619c405b404b800a457c0668050800b2f8402881050096017c03a8005116a2b646798bb3018a2ffc73185dd00aa1fc4189828506b60202002c05f020a012c3bf900f009e22d456c8cf300ea03fca8a915f1ea61f8400684a7216a360442c907b0606001207fc05f1aa501d608d8aad2175017e0258861022622d456c8ad7199633cc6178d651766031403a8e8f0bba015407f83d927a62ffc5b987f1265e2d6402f8bc327aa030e07780c3235d044e082804b021f1dfc02782be819b031405b8b8a8097039c02581050e722fdc5d9805117c2031445a8ad9199633cc07f80cd0bba0a149e9810f25722ffa087c8610f664dcc2af85f28097039c08285db116a2fdc0288be11786043c5ff872d093e457c56c8cf300963d4a087cad71aca2024adb82e1173d03263cb88090191043620883770f2e103c064410b96e603cc67041058046039a081d4dd032a055ca8a802f0b26571c15a40bd882206540ab83790461022620883b080cf43bc0444007800e019a002c005017903f60038c8081ef001c32140f5800a18d2077c00712e903b60038e8081d3001c8724073800e01ca072c0072d6d038e002825481b7001c5e640d9800e2c22069c0071795033e0028930819b001411540cb800e4d6a063c0071bd50316002975e8187001c84740c1800e49f205fc007244d02de0038dec816b001440e40b3800a4922058c00525a102ae0038e74815300141fa40a7800e547a050c007250d027e00393dc812f001c4cd4095800e3e5a048c007184d0226003899c810f001c4e24083800e270a040c007148501f6002851a80ef001c32a406d800e195a02ac00711c9009600388e680472fb40028023016e001400380230012014402a872511662b645478cf300da2f842f180250bb62f0c03b8c41100a1d1203bc94d156e25244598ad71aca2b7c6358ad90e4a21843d98071800e290c65383d703ed019696d8b1e804b001c3ff86851d01008e00a805100462fdc602800711662b643fa8bc4804701440128009004601545c5915f000e22cc56c8cf3184e1ffc3928a8f00da083c6408097129226b44a7800711662b7c6358ad90e4a472c52182f903ee132c784839b03d9008e004915f00aa01940128051001233840798b7300d22c7c4a788b7000e2b5c6b28adf18d61c941788913041e270c8e58ca726120be45ac847506ee13140118b9f197a5bb2036c0071002239c140874480d3244c20d81572a29019602888b315b2171c5ff4055802a2fda012c05500a2005400488b315b22fdc59e8ad71aca2b7c63589350f6617bc8af894f000e2a3c0e18d090e4a4cdc6799289239a32045218df1004a2acc64e884480c3244c65e889b113a1724aeb405580a200547ed8be511664c0c56c85c7166900963928d5921160dea00ac005000e1d7c004801518162fb458487f50bb222cc5c58ad915be2b5c5478cf301e63adc617899b11ce2dcc1ed80250ab2157494495d522ca21d43a58b3d11560a9c280932f05ba2d644e58331282e27f40a6840a804b001c0028c0b11662b640798b7319e6266c56b8c2f15be3adc6908a8f10c202dc2e385d90cd62c245c587f50ebe37c40128b3d265e2d6417c805506be21b202ac94d156e3e247b78f5d108d00960e190af2606121c455924502ba53840124029800e1fec33d8e80802b005401440478cc65b3a014d15f0011008642487db0f121744010889f0ec6527a00ac015180a01d44f88028802b2fb40028007001217bc6058b3d038622cc56c8adf151e33cc49a8c81239a4a244a6894913a2286c00a8b4926063a042cc8f531e524124455866b090e2f84008815d004b2c7c02d8bc8802b001c0028c0b167a22cc56c8cf3239a2a3c9448c81129234840e1801517160f4c0ff85d726e20c7c338874703ee2f842458633173d0056003800518162cf44598ad9151e03945ff8c0510921f843ec852919e64a248e68c81188a24fc4a689d11be22b7c49a8d21038610a48248047173e0054927802529c22f0c5f092450095011e00388b315b22a3c6799289239a320449689871292290469080d503864bec0fb815d063e238c943402592261e2401285d1224e537201ac12102460c9a015c193001d00963c48633043a5b3400d8c8306ea575c79c40218ba21e2444d40098012039a00ec0070055004e00280b68013001400480b717662fb40048013000e01446028b091715004e5f6801d002600d200ec0470aee0da41b58b1f0c8206540f883672f0200641b1807f00b6153cb0e84bb090e147c2e285cb007e07e401781350555004e5f68013001200942bb8369265e001c4588ad9003a03cca40973706ad0076002800711622b645ce961f18060c6c8c2802123961fdc3fc81768027033c023400981ce2ecc5f680470e2a15dc0048369006a004c00e81fd0ada106490c400997662fb4003800900aa))) (q (q (ReplayFast.packedGroup 6 0x1cd401087f300f1008633b8cf301de48e403c401f8cee399200dc01b001a002c028805901cd006e006803d020a004400280370042244c00d801f0832063401d80310efe4cf41018153216a323c0d5802b10fa1dd201bc105000a004401e800d1226006c00f818d00421064503978d2a2a0bbc01780f90765008600281050022006c006800b0042014200fc77f1906555ca4c923708fe00fc26f85a12aa61c64390889b026620aa00dc031122606541bc95ab003600ec056401b8efe320c01f8777246e172410184df1136520c415920104ed003601e810500221dfc0058005201e013c006801b0096018403a838d003e014c0888c8f005e02c401b828b00720422029c05101ce2e2c5e18b9f16b22cf458f8bff116a02dc1e9808505f2345c56c867b28b20a3c02e911c806f320c027900f0efe20ac647802f094e3dfc14882bd1e3e17246368354803f013c00f80368097006c00681050022013c01e800500c2007c1c686b5006f012c0c580368097403c3bf863727520644415802f1efe524200dc10500360042006c011020a403c01e8005122600340c6804b0036017c1da84152a2a104a025c18d009e1dfc00d82bf006f00e4027877f003e00dcba796f8806f18dc3bf8c8f006e05942c9401b8efe01a2006c00512260414008900f007a1dfc005804b00a601840389515001a20ac354819317e6006c01f88910a661592038c061020a004401e80050016014c3bf8069071e004400281050a0a244c3bf8ad919e6014462887e1105600940c983bb08ca35b42354069809e0b12030c105021e0042029cc830efe1dd402985a10c71014e31b8195122652bc63d80370b92024cb65403d81ce002c2ed8861116a2b6402887a9176500de3bf90b5064a531a008c0e7001604140088053007a014439c886117ee2e2c5e18b9f07a6131445880c7012a2b6456f8ad715c619ec33e8cf31a4231ac6b28939193a3774366806112aa308c01b8951188a2adc13d85b700e101861e98647073616dc9b9403d802200f202cc0171715014e3048011001601445c583d3018e19dc09f403d80a22e2c0058005020a10cc00bcbb30cee02da008c05f00160014375810510c2244c5fb8017178600f409e83b5167a014c5cf801f098a22dc56f8ad70b3a24d45168c6b1aca2d6464e8ea500fe004458f80bd01ad014e02885d10f2a10cc5d9867719c63f2445b8487163e2b5c12e8da51aca016201ecbc300a22fdc01e8b9f116e2b6456f8ad7199624d45168c6b1aca32747528ddd00fe1b340298bb30cee398c28b805b032a022413b8b3d06f216745ac405397ee2f0c5cf84c50dd621840308069163e2cf4008d04d002207844b8876c807b01442198bb30cee02640288433176619dc3ca85d11b4a022431c85a10466097200bc05100be002c0028017082a00f40298bb3163e19dc7e44017820a0014005805f002e2e7c02889130bb62ecc33b88b71f922b6458f8ccb1a424b6c0ca8089079609d49f6910f0be62d6459e8bf309120be41dd911d063d01a6489815b01920bc4a8a809d0d52064cba48068813b056c415802f039e090a034c2f10f2e056c489803f05ce17247d4856480c3244c31b80bd00d206540ab801f2a2a040c5f9881f05de0d8401f40538dba0634489862b013a592438e81690b9e04b407a403d8dba06344898623030e1c7462c978c803711ac2338411071d005e01e87951226005c03080530036087c059951508a24d9a029c0170c4e10cc3ca85d11226149402984d901ea00fc174802a8167244c6d2819517e6436a030c0170c4e10cc489815b05e25bb407a8193293a00aa01ec18d1226174436e86270e4100865b98b1f24ea2eca00bc6270ba2244c9bd87190326436c41582e90771002e07381050016001402a8fd1007a018405d8107020a005c02788b515b2332c67980210cd6165405985dd0776142c29d4021820e18143bf856b0a761214503854b10121a6c01040619fa2018405dc77f0a76457c6dd80ba80c31dfc2cf80fe807b3f443bf915f007a00e403080bb88460332030c18b0c0a1dfc2e886410c7a1c6c41585951efe14ea01ed15f0efe018405d803d01ff14e429d403d9fa21dfc01e80cd8a765be4101859081771dfc21140618ba219042d2859f00c1005e8af80cd0176105400b40bb92261dfc64180bb032603fa066c9131fa21dfc0ca80cd017604042f384490b29040608386050a8615ac4428e348177244c3bf8c83017603fe415889b113a173c60a40bb922617f41f0844d07e50226489815b2a2a106a030c77f012608d202ac10b00a1002e00580e6801f12ac25195152c4e022408096e50c51002e02f915f000a1bac0828bf7176601440058b8b07a63f445e1815f116a02dc04a8ad915be2b5c571868b18d6359449c800f17fe1cb4999827b257229cc0fb84cb0bd64a140a78ca70d9d003e3f0873910c21ecc34b869524ae4dcc2a0803f04e64f0401783f9128e14ea005c05117ee1bac39c800b17fe003c3968b3d00aa2f0c45b8ad915be2b5c5708ccb257231ac6b2897d05fa0bfcad98ca700c22e7c6ee93d7029e3a92030cbc300a22ecc37584ed019a2c7c28b806b1c021a2499a902727ae4d8202ac00b17fe01445d986eb10c201540308b9f163e22dc035801115b22b7c5708a2d18d625f4ad9864502b202ec0a085bf12aa) (ReplayFast.packedGroup 6 0x17418a911d19f20132008c011001e002c0028c0517862cf445980d515b200a46658cf31482025c07e8027125a28ec4c3801b176619dc95a92b71d36338c050831301d214d436585d480370014602800f167a22cc56c8cf3012e004401480fd125a261c4a48969188a37c456b8d65185e2b7c49a8eb7148203545b9800b178602bc00080150bde013c355801b16b20be404082b718463e248e18f6d03be0384045821901e24474037847722f6238c03b401b86f22a4ca844011801206540078001001600143758c0517862cf445980d515b22b7c56b8b73199633cc6908935185e359400d8b5905f2034c0178b9f22be2ecc01293ed005603ec6118a7523863db40ef86cf002100be0028c05001e2cf44598ad91a42034c17c8cf3012e2b5c6178adf1d6e03545b9800b1786000400a80090dd613b40278bb3005603ec0128c231f1200f2012c00b1786001460288b315ae359400480010af64cec093885900fe1f84b2d80470c0a1a4a00dc37900c65422007c00f000200540058005180a2c7c5e188b515b22b5c6658cf31a4203cc6178d65012e2dcc997800316b210fc5cf82f9010a3e1c223801b22be4c2401486ab12a5006e5e18bb327da054499d8952801f00040058015001206540528025041e00146028b5917860be4458804515b22b7c56b8cf3148203cc75b8c2f1aca025c5b9801b00521aac026800f188a009c6f88a3b13020adc6118f8923863db4045886d25c203c4471919f00ed006e66580a5173e2f0c017801b17662ffc9f680fb018500be0528785057d00963c28005265e07f48f8829918224864829875308f655ac01f80e301520aaa005c0250aee0da4000820d001500b63fd85b501da157465c40259fa200640168b5905f222cc014804515b233cc52080f3012e009c4968a3b130e176c5d986771d623a6c73180e90142161c2ea400780d6117c0ac400180a22fdc00c80010aee00241b4836b001a019458f8bc3000e2fb4458813715ae2e7c6b28ea500fe382a003c7250fea001c57b802506160c5c033400180022fda008c3990432022c88e400fa682069c0124001801e042c1c980230e720064004842911662b6456f8ad719e634845208c6b185e359404b802f005203f401c8df1129200dc5198bc3211607dc00e80a7010200cc0208001144a2d62000c001129207dc496896b129a268c62289ff1642071c0188011011600ec6a44041800225240fb892d12d625344d18c4513fe0e4c39c8429041e071c018801106462ecc0218ea500762d0c03d8b02807715c48e1840a806f00bc004810b001e00645e1803911662b6467980fd0052025c56b8c2f188a333c01b8b59167a0234adc4037803222cc56c8037004500e621486eb072622cc56c8cf301fa00a404b8ad71aca2b7c6358eb714820ca42088bc3188a37c44a489ff137628cc01c8b3d0076422c10d81f7124e029c12c8033081201043658c2305a207844b14041abfa327401ecc2305a208a2019c0330d9a03ac29a806c807720d4ba68ccf1fe61b3407b9676807322cc56c8cf301fa025c0148023129a268c4a48c4515ae359456f8c6b1a421ce41078037211607dc00e8001038e00441918b1f008604dc7528b9e806f20d4ba68ccf0d9a57f407b8b9f2a522eca017c01911662b5c617800f02160e4c2148037167a2f0c0178b592b720be4197808d1e9228e2017c00f178600dc59e801911662b64679809715ae359456f8c6b1d6e332c08580230e7210448af8bb3015603046f8802712922874017821b211607dc4938c3b21be22348bd849d11c63774752814f01c100de00c88b315b233cc04b8d2100461ce4107803716b2034c8af8bb3018202fc3978030806f0064011810b001e2f0c10788b315b233cc04b8adf18d6348466587390822457c5d980c1005e422c0728031929a25244d181f7009a1cc461d81c7064500be41a974d1fe614ea007cbf71fa200b400c88b315b233cc07e809700522d644a482f90bb6003c5d9402d82164b6c4598ad919963f4458f85db25ba2eca015c097018202ac622401b87060f7c90a83e10d0d00660028c04802325344a489a3038e5384493400f8cee437c00e400980260016002857501ce001400485772ae20da2004c0e7001e00141b583690e2a2c7c48982f1000a15dc5dd841b032a0ab40a485c90f2e002431b949d0e464e34b11400f81ce00141b58b1f003600141b487150aee00ac007805117ee2f845d98bff00ae1cb4065400f802200142bb871506d2006c015800f0a560d2c01088090f2e0bc420884a1197a026c0c4921901be089c3ab400f800a15dc008871506d2006c015800f00a22fdc5f08bb3019e2ffc02b872d010e020c57b8a4d0bba0c642fa400f86d205e40fa879705e2517400c859700562184404805117c22ecc0678bc3005a003c3d484a914b629fc308860d09e601fc25d85a90b561482016c05103ea40ec016802e801f003c8c3402f8d4a4d24017854729060342015c10d00430034028401b800a0da41b580110e2a15dc0048385163e1e8c06e401181ce00146f28041000900360518b728017176c00440058016003400d800500a2039c5c58bb316b22edc67a8c0e800b002c006805101ce2ecc33b809900a2002c006801b16b20be45d980e7009219dc02f8393020a0044002808900ea2ffc45b804d15b2)) (q (ReplayFast.packedGroup 4 0x22c417c80c7008a4d0456b8471013e025461787fb226a013435581a5011d00260038009002e0024001800707a6000438a8005001a02543f0965b0bbe5244135939f0ee213a405a85488013001c0008715000600144598ad919e602443f080212cb6011c083841d0189001e0008b8a8007039c0048005000201442ba8bf7180a2e2c06c8d8f07a62b6456f8ae3018e33cc6908c6b1272025c04887fb0006001c5d986770d1625247e88bc3211600c40fb821b2f21001e0008575000a30145c5805107a6031c6c78ae312722b64679809701221fec0018ad7185e2b7c6358d210bb62f0c003804508aa00d417f82db05a60b2a003c001171600146028d8f15be31ac2ba805107a6031c571893915b233cc04b80910ff6000c8458d21004625240fb85a7063e007402d81b7008601cc75d8b9e8007446c237811d1889000607380510002000c2bb8369265e0032001c00b000a00243758001085200540078011180a2c7c5e18b3d116a035456c8ad715c22dcc6798d6512fa006c5d9801f005601ac06d8991266a001c0c18b9f0172000c03f84111e4a14ea00dc005180a002c5e18011163e22d456c8cf3012e2b844be8ad71aca2b7c5168935001e2cf4000801500121bac214804f173e00b48af86ab01fa4c2462289911846060c1688d9f1fda) (ReplayFast.packedGroup 2 0x738051000e0014000871511662b6467980910fc234841e980c70cd6002c004800300fa004c02a8bb3002e2d64b2d82f9008e3c14302818b0d2a29ecb55871e801700642ed80010e2a008c001804f0bde002400383d30e7200140098b590dd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  intro h44 h52 h58 h59 h63 h64 h90 h105 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u26 := (R (R (R Z4062 u63 63) u90 90) u127 127)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2771,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3610,Z937,Z937⟩,⟨Z1539,Z4162,Z1539,Z1539⟩,(R u105 Z2148 105)⟩,⟨⟨Z478,Z2891,Z478,Z478⟩,⟨(R u6 Z1074 6),Z3760,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2341⟩,⟨⟨Z616,Z3301,Z616,Z616⟩,⟨(R u57 Z1229 57),Z4015,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1826,Z2465⟩,⟨⟨(R Z761 u8 8),Z3441,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1411,Z4096,Z1411,Z1411⟩,(R u7 Z1967 7),Z2675⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2793,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z3644,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1583 u127 127),(R Z2221 u123 123)⟩,⟨⟨Z512,Z2909,Z512,Z512⟩,⟨(R u7 Z1113 7),Z3791,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2363⟩,⟨⟨(R u6 Z651 6),Z3318,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u26 Z1292 26) u58 58),Z4033,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,Z1848,Z2486⟩,⟨⟨(R u1 Z798 1),Z3491,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1450,Z4113,Z1450,Z1450⟩,(R u71 Z2002 71),Z2691⟩⟩,⟨⟨⟨Z368,Z2818,Z368,Z368⟩,⟨Z999,Z3680,Z999,Z999⟩,Z1615,Z2267⟩,⟨⟨Z556,Z3098,Z556,Z556⟩,⟨(R u71 Z1150 71),Z3829,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,Z2383⟩,⟨⟨(R u7 Z691 7),Z3353,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4064,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1886,Z2560⟩,⟨⟨Z858,Z3524,Z858,Z858⟩,⟨Z1484,Z4130,Z1484,Z1484⟩,Z2038,Z2713⟩⟩,⟨⟨⟨(R u26 Z427 26),Z2859,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨Z1037,Z3722,Z1037,Z1037⟩,Z1634,Z2311⟩,⟨⟨Z579,Z3168,Z579,Z579⟩,⟨(R Z1187 u8 8),Z3863,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1786,Z2421⟩,⟨⟨(R u71 Z727 71),Z3408,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u26 Z1386 26),Z4080,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u6 Z1925 6),Z2606⟩,⟨⟨Z905,Z3574,Z905,Z905⟩,⟨Z1510,(R (R Z4146 u63 63) u127 127),Z1510,Z1510⟩,(R u121 (R u105 Z2100 105) 121),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z947 u67 67),Z3615,(R Z947 u67 67),(R Z947 u67 67)⟩,⟨(R Z1557 u63 63),(R (R Z4166 u63 63) u127 127),(R Z1557 u63 63),(R Z1557 u63 63)⟩,Z2170⟩,⟨⟨Z487,Z2897,Z487,Z487⟩,⟨(R u70 Z1086 70),Z3769,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,Z2346⟩,⟨⟨Z625,Z3305,Z625,Z625⟩,⟨(R u57 Z1235 57),Z4020,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,Z2470⟩,⟨⟨Z771,Z3456,Z771,Z771⟩,⟨Z1421,Z4100,Z1421,Z1421⟩,(R u7 Z1974 7),Z2679⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2800,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3653,Z981,Z981⟩,Z1587,Z2255⟩,⟨⟨(R Z522 u67 67),(R u57 Z2925 57),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1122 7),Z3805,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,Z2368⟩,⟨⟨(R u70 Z664 70),Z3323,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1322,Z4037,Z1322,Z1322⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z806 1),Z3500,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1456,Z4117,Z1456,Z1456⟩,Z2011,Z2695⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2833,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z3691,Z1003,Z1003⟩,Z1620,Z2271⟩,⟨⟨Z562,(R (R Z3102 u122 122) u123 123),Z562,Z562⟩,⟨(R u71 Z1156 71),Z3833,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1758,Z2389⟩,⟨⟨(R u7 Z700 7),Z3375,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4068,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨Z872,Z3542,Z872,Z872⟩,⟨(R u26 Z1488 26),Z4134,(R u26 Z1488 26),(R u26 Z1488 26)⟩,Z2045,Z2723⟩⟩,⟨⟨⟨Z434,Z2875,Z434,Z434⟩,⟨Z1045,Z3737,Z1045,Z1045⟩,Z1638,(R Z2326 u125 125)⟩,⟨⟨Z592,(R (R Z3181 u58 58) u64 64),Z592,Z592⟩,⟨Z1198,Z3867,Z1198,Z1198⟩,(R Z1796 u67 67),(R Z2434 u127 127)⟩,⟨⟨Z735,Z3415,Z735,Z735⟩,⟨(R u26 Z1390 26),Z4084,(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u70 Z1940 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z913,Z3579,Z913,Z913⟩,⟨Z1522,Z4150,Z1522,Z1522⟩,(R u121 (R u105 Z2107 105) 121),Z2757⟩⟩⟩,⟨⟨⟨⟨Z161,Z2784,Z161,Z161⟩,⟨Z952,Z3619,Z952,Z952⟩,Z1561,(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,⟨⟨(R Z496 u3 3),Z2901,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1095 70),Z3778,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,Z2354⟩,⟨⟨Z633,Z3309,Z633,Z633⟩,⟨(R u26 Z1274 26),Z4024,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1836,Z2477⟩,⟨⟨Z778,Z3470,Z778,Z778⟩,⟨(R Z1427 u90 90),Z4104,(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z1979,Z2683⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2804,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z3660,Z988,Z988⟩,Z1601,Z2259⟩,⟨⟨Z528,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z528,Z528⟩,⟨(R u7 Z1129 7),Z3817,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1741 u66 66),Z2374⟩,⟨⟨(R u70 Z673 70),Z3331,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1344 u59 59),Z4041,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1869,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z824 65),Z3509,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4121,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2019,Z2699⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2839,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1022,Z3710,Z1022,Z1022⟩,Z1624,(R Z2298 u41 41)⟩,⟨⟨Z567,(R u57 Z3112 57),Z567,Z567⟩,⟨Z1170,Z3840,Z1170,Z1170⟩,(R Z1769 u3 3),(R Z2407 u63 63)⟩,⟨⟨(R u7 Z706 7),Z3382,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u26 Z1378 26),Z4072,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3550,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,⟨(R u26 Z1493 26),Z4138,(R u26 Z1493 26),(R u26 Z1493 26)⟩,Z2054,Z2729⟩⟩,⟨⟨⟨Z448,(R Z2883 u64 64),Z448,Z448⟩,⟨(R Z1054 u69 69),Z3749,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),Z2332⟩,⟨⟨(R Z601 u5 5),Z3199,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z3873,Z1207,Z1207⟩,Z1803,Z2444⟩,⟨⟨Z745,Z3425,Z745,Z745⟩,⟨Z1394,Z4088,Z1394,Z1394⟩,(R u70 Z1947 70),Z2630⟩,⟨⟨(R Z924 u3 3),Z3593,(R Z924 u3 3),(R Z924 u3 3)⟩,⟨(R Z1530 u90 90),Z4154,(R Z1530 u90 90),(R Z1530 u90 90)⟩,Z2135,Z2761⟩⟩⟩,⟨⟨⟨⟨Z187,Z2788,Z187,Z187⟩,⟨(R Z973 u52 52),Z3632,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1566,Z2201⟩,⟨⟨Z504,Z2905,Z504,Z504⟩,⟨(R u70 Z1102 70),Z3784,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,Z2359⟩,⟨⟨(R u6 Z644 6),(R Z3313 u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u26 Z1281 26),Z4028,(R u26 Z1281 26),(R u26 Z1281 26)⟩,Z1842,Z2482⟩,⟨⟨(R Z787 u72 72),Z3475,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1432,Z4108,Z1432,Z1432⟩,(R u71 Z1994 71),Z2687⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2809,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z3666,Z993,Z993⟩,(R Z1611 u64 64),Z2263⟩,⟨⟨(R Z550 u44 44),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1142 71),Z3825,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1745 u66 66),Z2379⟩,⟨⟨(R u70 Z679 70),Z3339,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1353,Z4045,Z1353,Z1353⟩,Z1880,Z2541⟩,⟨⟨(R u26 Z847 26),Z3515,(R u26 Z847 26),(R u26 Z847 26)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4126,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2028,Z2703⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R Z2854 u127 127),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R Z1029 u5 5),Z3716,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1629,(R u105 Z2303 105)⟩,⟨⟨Z575,(R Z3129 u63 63),Z575,Z575⟩,⟨Z1178,Z3859,Z1178,Z1178⟩,Z1777,Z2412⟩,⟨⟨(R u71 Z720 71),Z3388,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1382,(R (R Z4076 u63 63) u127 127),Z1382,Z1382⟩,(R u6 Z1920 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z899,Z3568,Z899,Z899⟩,⟨(R u26 Z1499 26),Z4142,(R u26 Z1499 26),(R u26 Z1499 26)⟩,(R Z2062 u72 72),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z2887,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R u6 Z1067 6),Z3756,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1661 u41 41),Z2336⟩,⟨⟨Z609,(R (R Z3206 u122 122) u125 125),Z609,Z609⟩,⟨(R u57 (R u26 Z1220 26) 57),Z3877,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R Z1821 u44 44),(R Z2459 u64 64)⟩,⟨⟨Z752,Z3434,Z752,Z752⟩,⟨Z1407,Z4092,Z1407,Z1407⟩,Z1952,(R Z2643 u113 113)⟩,⟨⟨Z929,Z3602,Z929,Z929⟩,⟨Z1534,Z4158,Z1534,Z1534⟩,(R (R Z2142 u41 41) u58 58),Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z939,Z3611,Z939,Z939⟩,⟨Z1540,Z4163,Z1540,Z1540⟩,(R u105 Z2150 105)⟩,⟨⟨Z481,Z2893,Z481,Z481⟩,⟨(R u6 Z1076 6),Z3761,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u105 (R u65 Z1681 65) 105),Z2342⟩,⟨⟨Z618,Z3302,Z618,Z618⟩,⟨(R u57 Z1231 57),Z4017,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1827,Z2466⟩,⟨⟨(R Z763 u8 8),Z3443,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1418,Z4097,Z1418,Z1418⟩,(R u7 Z1968 7),Z2676⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2794,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3645,Z978,Z978⟩,(R Z1584 u127 127),Z2250⟩,⟨⟨Z516,Z2910,Z516,Z516⟩,⟨(R u7 Z1116 7),Z3792,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,Z2365⟩,⟨⟨(R u6 Z653 6),Z3319,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u26 Z1293 26) u58 58),Z4034,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z1849,Z2487⟩,⟨⟨(R u1 Z800 1),Z3495,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1451,Z4114,Z1451,Z1451⟩,(R u71 Z2003 71),Z2692⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2819,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3684,Z1000,Z1000⟩,Z1617,Z2268⟩,⟨⟨Z559,(R (R Z3099 u122 122) u123 123),Z559,Z559⟩,⟨(R u71 Z1152 71),Z3830,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2384⟩,⟨⟨(R u7 Z694 7),Z3359,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4065,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1889,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u26 Z860 26),Z3531,(R u26 Z860 26),(R u26 Z860 26)⟩,⟨Z1485,(R (R Z4131 u63 63) u127 127),Z1485,Z1485⟩,Z2039,Z2719⟩⟩,⟨⟨⟨Z428,Z2862,Z428,Z428⟩,⟨Z1039,Z3724,Z1039,Z1039⟩,Z1635,(R u105 Z2313 105)⟩,⟨⟨Z580,Z3178,Z580,Z580⟩,⟨Z1191,Z3864,Z1191,Z1191⟩,Z1789,(R Z2429 u127 127)⟩,⟨⟨(R u71 Z729 71),Z3410,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u26 Z1387 26),Z4081,(R u26 Z1387 26),(R u26 Z1387 26)⟩,Z1926,Z2607⟩,⟨⟨Z907,Z3575,Z907,Z907⟩,⟨Z1511,Z4147,Z1511,Z1511⟩,(R u121 (R u105 Z2102 105) 121),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z949 u67 67),Z3616,(R Z949 u67 67),(R Z949 u67 67)⟩,⟨(R Z1558 u63 63),(R (R Z4167 u63 63) u127 127),(R Z1558 u63 63),(R Z1558 u63 63)⟩,Z2188⟩,⟨⟨Z490,Z2898,Z490,Z490⟩,⟨(R u70 Z1089 70),Z3773,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,Z2348⟩,⟨⟨(R Z627 u69 69),Z3306,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u26 Z1270 26),Z4021,(R u26 Z1270 26),(R u26 Z1270 26)⟩,Z1832,Z2472⟩,⟨⟨Z772,Z3465,Z772,Z772⟩,⟨(R Z1422 u90 90),(R (R Z4101 u63 63) u127 127),(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u7 Z1976 7),Z2680⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2801,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3654,Z982,Z982⟩,Z1589,Z2256⟩,⟨⟨(R Z524 u67 67),(R u57 Z2927 57),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u7 Z1124 7),Z3810,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,Z2369⟩,⟨⟨(R u70 Z667 70),Z3325,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1330,Z4038,Z1330,Z1330⟩,Z1857,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z811 1),Z3501,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1457,Z4118,Z1457,Z1457⟩,Z2013,Z2696⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2835,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,Z3696,Z1004,Z1004⟩,Z1621,Z2273⟩,⟨⟨Z563,(R Z3104 u122 122),Z563,Z563⟩,⟨Z1158,Z3835,Z1158,Z1158⟩,Z1760,Z2393⟩,⟨⟨(R u7 Z701 7),Z3376,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,Z4069,Z1375,Z1375⟩,(R Z1901 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z875,Z3545,Z875,Z875⟩,⟨Z1490,Z4135,Z1490,Z1490⟩,Z2048,Z2724⟩⟩,⟨⟨⟨(R u26 Z437 26),(R (R Z2880 u52 52) u64 64),(R u26 Z437 26),(R u26 Z437 26)⟩,⟨Z1048,Z3739,Z1048,Z1048⟩,Z1639,Z2329⟩,⟨⟨Z593,(R Z3183 u58 58),Z593,Z593⟩,⟨Z1200,Z3868,Z1200,Z1200⟩,(R Z1798 u67 67),Z2435⟩,⟨⟨Z739,Z3417,Z739,Z739⟩,⟨(R u26 Z1391 26),Z4085,(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u70 Z1941 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z916,Z3583,Z916,Z916⟩,⟨Z1523,Z4151,Z1523,Z1523⟩,(R u121 (R u105 Z2109 105) 121),Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2785,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z954,Z3620,Z954,Z954⟩,Z1562,(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,⟨⟨(R Z500 u3 3),Z2902,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u70 Z1097 70),Z3780,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1704,Z2356⟩,⟨⟨(R u6 Z635 6),Z3310,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u26 Z1275 26),Z4025,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1837,Z2479⟩,⟨⟨Z781,Z3471,Z781,Z781⟩,⟨Z1428,Z4105,Z1428,Z1428⟩,(R u71 Z1988 71),Z2684⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2805,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3661,Z990,Z990⟩,Z1608,Z2260⟩,⟨⟨Z529,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z529,Z529⟩,⟨(R u7 Z1130 7),Z3818,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1742 u66 66),Z2376⟩,⟨⟨(R u70 Z674 70),Z3333,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1345 u59 59),Z4042,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1874 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z830 65),Z3510,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z4122 u63 63) u127 127),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2022,Z2700⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z2844,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R Z1025 u5 5),Z3712,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,(R Z2299 u41 41)⟩,⟨⟨Z569,(R u57 Z3122 57),Z569,Z569⟩,⟨Z1172,Z3841,Z1172,Z1172⟩,(R Z1772 u3 3),(R Z2408 u63 63)⟩,⟨⟨Z709,Z3384,Z709,Z709⟩,⟨(R u26 Z1379 26),Z4073,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u6 Z1914 6),Z2586⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3563,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,⟨(R u26 Z1494 26),(R (R Z4139 u63 63) u127 127),(R u26 Z1494 26),(R u26 Z1494 26)⟩,(R Z2059 u72 72),Z2730⟩⟩,⟨⟨⟨Z451,(R (R Z2884 u52 52) u64 64),Z451,Z451⟩,⟨Z1057,Z3750,Z1057,Z1057⟩,(R u1 Z1653 1),Z2333⟩,⟨⟨(R Z602 u5 5),Z3200,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1210 u72 72),Z3874,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1806,Z2450⟩,⟨⟨Z746,Z3427,Z746,Z746⟩,⟨Z1395,(R (R Z4089 u63 63) u127 127),Z1395,Z1395⟩,(R u70 Z1949 70),Z2639⟩,⟨⟨Z925,Z3595,Z925,Z925⟩,⟨Z1531,Z4155,Z1531,Z1531⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2762⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2790,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z974 u52 52),Z3635,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1571,(R u105 Z2207 105)⟩,⟨⟨Z506,Z2906,Z506,Z506⟩,⟨(R u70 Z1103 70),Z3786,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1715 u2 2),Z2360⟩,⟨⟨(R u6 Z647 6),(R Z3314 u127 127),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u26 Z1283 26),Z4029,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z1843,Z2483⟩,⟨⟨(R Z789 u72 72),Z3477,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1434,Z4109,Z1434,Z1434⟩,(R u71 Z1997 71),Z2688⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2810,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3670,Z994,Z994⟩,(R Z1612 u64 64),Z2264⟩,⟨⟨(R Z551 u44 44),Z3095,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1144 71),Z3826,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2380⟩,⟨⟨Z682,Z3341,Z682,Z682⟩,⟨Z1354,Z4046,Z1354,Z1354⟩,Z1881,Z2547⟩,⟨⟨Z849,Z3517,Z849,Z849⟩,⟨Z1481,Z4127,Z1481,Z1481⟩,(R Z2033 u8 8),Z2706⟩⟩,⟨⟨⟨Z421,(R Z2856 u127 127),Z421,Z421⟩,⟨Z1031,Z3718,Z1031,Z1031⟩,Z1630,Z2306⟩,⟨⟨Z576,Z3158,Z576,Z576⟩,⟨Z1181,Z3860,Z1181,Z1181⟩,Z1778,Z2413⟩,⟨⟨(R u71 Z721 71),Z3390,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1383,Z4077,Z1383,Z1383⟩,(R u6 Z1921 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z900,Z3569,Z900,Z900⟩,⟨(R u26 Z1500 26),Z4143,(R u26 Z1500 26),(R u26 Z1500 26)⟩,(R u121 (R u105 Z2093 105) 121),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z2888,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,⟨(R u6 Z1069 6),Z3757,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2337⟩,⟨⟨Z610,(R (R Z3207 u122 122) u125 125),Z610,Z610⟩,⟨(R u57 (R u26 Z1223 26) 57),Z3878,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z755,Z3436,Z755,Z755⟩,⟨Z1408,Z4093,Z1408,Z1408⟩,Z1958,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z931,Z3603,Z931,Z931⟩,⟨Z1535,Z4159,Z1535,Z1535⟩,(R (R Z2143 u44 44) u58 58),Z2767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2777,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z3613,Z942,Z942⟩,⟨Z1545,(R (R Z4164 u63 63) u127 127),Z1545,Z1545⟩,Z2154⟩,⟨⟨Z484,Z2895,Z484,Z484⟩,⟨(R u6 Z1077 6),Z3762,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u105 (R u65 Z1684 65) 105),Z2343⟩,⟨⟨Z619,Z3303,Z619,Z619⟩,⟨(R u57 Z1232 57),Z4018,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,Z2467⟩,⟨⟨Z768,Z3445,Z768,Z768⟩,⟨Z1419,Z4098,Z1419,Z1419⟩,(R u7 Z1971 7),Z2677⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2796,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3651,Z979,Z979⟩,(R Z1585 u127 127),Z2252⟩,⟨⟨Z519,Z2911,Z519,Z519⟩,⟨(R u7 Z1118 7),Z3801,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,Z2366⟩,⟨⟨Z656,Z3320,Z656,Z656⟩,⟨(R (R u26 Z1294 26) u58 58),Z4035,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z1850,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z802 1),Z3496,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1452,Z4115,Z1452,Z1452⟩,(R u71 Z2004 71),Z2693⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z2830 u63 63),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3689,Z1001,Z1001⟩,Z1618,Z2269⟩,⟨⟨Z560,(R (R Z3100 u122 122) u123 123),Z560,Z560⟩,⟨(R u71 Z1153 71),Z3831,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2386⟩,⟨⟨(R u7 Z695 7),Z3372,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4066,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1892,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u26 Z863 26),Z3539,(R u26 Z863 26),(R u26 Z863 26)⟩,⟨(R u26 Z1486 26),Z4132,(R u26 Z1486 26),(R u26 Z1486 26)⟩,Z2042,Z2721⟩⟩,⟨⟨⟨(R u26 Z431 26),Z2863,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨Z1041,Z3733,Z1041,Z1041⟩,Z1636,(R u105 Z2315 105)⟩,⟨⟨Z583,(R (R Z3179 u58 58) u64 64),Z583,Z583⟩,⟨Z1194,Z3865,Z1194,Z1194⟩,(R Z1794 u67 67),(R Z2431 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3412,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u26 Z1388 26),Z4082,(R u26 Z1388 26),(R u26 Z1388 26)⟩,(R u70 Z1935 70),Z2613⟩,⟨⟨Z909,Z3577,Z909,Z909⟩,⟨Z1516,Z4148,Z1516,Z1516⟩,(R u121 (R u105 Z2104 105) 121),Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2782,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z950 u67 67),Z3617,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1559 u63 63),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,⟨⟨Z493,Z2899,Z493,Z493⟩,⟨(R u70 Z1091 70),Z3775,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,Z2351⟩,⟨⟨(R Z628 u69 69),Z3307,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u26 Z1271 26),Z4022,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1834,Z2474⟩,⟨⟨Z775,Z3467,Z775,Z775⟩,⟨(R Z1423 u90 90),Z4102,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u7 Z1977 7),Z2681⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2802,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3656,Z983,Z983⟩,Z1590,Z2257⟩,⟨⟨(R Z526 u67 67),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u7 Z1126 7),Z3811,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1733,Z2371⟩,⟨⟨(R u70 Z668 70),Z3327,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1336,Z4039,Z1336,Z1336⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨Z814,Z3505,Z814,Z814⟩,⟨Z1462,Z4119,Z1462,Z1462⟩,Z2016,Z2697⟩⟩,⟨⟨⟨(R Z391 u41 41),Z2836,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1013,Z3707,Z1013,Z1013⟩,Z1622,Z2276⟩,⟨⟨Z564,(R u57 Z3110 57),Z564,Z564⟩,⟨Z1163,Z3837,Z1163,Z1163⟩,Z1763,Z2395⟩,⟨⟨(R u7 Z703 7),Z3378,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u26 Z1376 26),Z4070,(R u26 Z1376 26),(R u26 Z1376 26)⟩,Z1905,Z2579⟩,⟨⟨Z878,Z3546,Z878,Z878⟩,⟨Z1491,Z4136,Z1491,Z1491⟩,Z2049,Z2725⟩⟩,⟨⟨⟨(R u26 Z440 26),(R (R Z2881 u52 52) u64 64),(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R Z1051 u69 69),Z3742,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2330⟩,⟨⟨Z596,(R (R Z3184 u58 58) u64 64),Z596,Z596⟩,⟨Z1202,Z3871,Z1202,Z1202⟩,Z1799,Z2437⟩,⟨⟨Z742,Z3422,Z742,Z742⟩,⟨Z1392,Z4086,Z1392,Z1392⟩,(R u70 Z1944 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z919 u3 3),Z3589,(R Z919 u3 3),(R Z919 u3 3)⟩,⟨(R Z1528 u90 90),(R (R Z4152 u63 63) u127 127),(R Z1528 u90 90),(R Z1528 u90 90)⟩,(R u105 Z2112 105),Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2786,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z963,Z3623,Z963,Z963⟩,Z1563,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z501,Z2903,Z501,Z501⟩,⟨(R u70 Z1099 70),Z3782,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1705,Z2357⟩,⟨⟨(R u6 Z638 6),(R Z3311 u127 127),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u26 Z1277 26),Z4026,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1839,Z2480⟩,⟨⟨Z784,Z3472,Z784,Z784⟩,⟨Z1430,Z4106,Z1430,Z1430⟩,(R u71 Z1991 71),Z2685⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2806,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3663,Z991,Z991⟩,(R Z1609 u64 64),Z2261⟩,⟨⟨Z532,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z532,Z532⟩,⟨Z1132,Z3823,Z1132,Z1132⟩,(R Z1743 u66 66),Z2377⟩,⟨⟨(R u70 Z676 70),Z3335,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1346 u59 59),Z4043,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1875 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3512,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1478 u125 125),Z4124,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2023,Z2701⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2845,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1027 u5 5),Z3713,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1626,(R Z2301 u41 41)⟩,⟨⟨Z570,(R u57 Z3123 57),Z570,Z570⟩,⟨Z1174,Z3854,Z1174,Z1174⟩,Z1773,Z2409⟩,⟨⟨(R u71 Z714 71),Z3385,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1380,Z4074,Z1380,Z1380⟩,(R u6 Z1915 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3564,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,⟨Z1496,Z4140,Z1496,Z1496⟩,(R Z2060 u72 72),Z2736⟩⟩,⟨⟨⟨Z454,(R (R Z2885 u52 52) u64 64),Z454,Z454⟩,⟨(R u6 Z1060 6),Z3752,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1656 1),Z2334⟩,⟨⟨(R Z604 u5 5),Z3204,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1212 u72 72),Z3875,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1812,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z749,Z3432,Z749,Z749⟩,⟨Z1400,Z4090,Z1400,Z1400⟩,(R u70 Z1950 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z926,Z3596,Z926,Z926⟩,⟨(R Z1532 u90 90),Z4156,(R Z1532 u90 90),(R Z1532 u90 90)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2791,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z975 u52 52),Z3641,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1572,(R u105 Z2209 105)⟩,⟨⟨Z507,Z2907,Z507,Z507⟩,⟨Z1105,Z3787,Z1105,Z1105⟩,(R Z1716 u2 2),Z2361⟩,⟨⟨(R u6 Z648 6),(R Z3315 u127 127),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u26 Z1286 26),Z4030,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z1846,Z2484⟩,⟨⟨Z792,Z3483,Z792,Z792⟩,⟨Z1437,Z4111,Z1437,Z1437⟩,(R u71 Z1999 71),Z2689⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2812,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3674,Z995,Z995⟩,(R Z1613 u64 64),Z2265⟩,⟨⟨(R Z552 u44 44),Z3096,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1146 71),Z3827,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1748,Z2381⟩,⟨⟨Z686,Z3351,Z686,Z686⟩,⟨Z1356,(R (R Z4047 u63 63) u127 127),Z1356,Z1356⟩,Z1883,Z2548⟩,⟨⟨(R u26 Z854 26),Z3519,(R u26 Z854 26),(R u26 Z854 26)⟩,⟨(R u26 Z1482 26),Z4128,(R u26 Z1482 26),(R u26 Z1482 26)⟩,(R Z2034 u8 8),Z2707⟩⟩,⟨⟨⟨(R u26 Z424 26),(R Z2857 u127 127),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨Z1032,Z3719,Z1032,Z1032⟩,Z1632,(R u105 Z2307 105)⟩,⟨⟨Z577,Z3166,Z577,Z577⟩,⟨(R Z1184 u8 8),Z3861,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1780,Z2415⟩,⟨⟨(R u71 Z723 71),Z3401,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1384,Z4078,Z1384,Z1384⟩,(R u6 Z1923 6),(R Z2593 u122 122)⟩,⟨⟨Z902,Z3570,Z902,Z902⟩,⟨Z1505,Z4144,Z1505,Z1505⟩,(R u121 (R u105 Z2096 105) 121),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z2889,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨(R u6 Z1071 6),Z3758,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),Z2339⟩,⟨⟨Z612,(R (R Z3209 u122 122) u125 125),Z612,Z612⟩,⟨(R u57 (R u26 Z1225 26) 57),Z3879,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z758,Z3437,Z758,Z758⟩,⟨Z1409,Z4094,Z1409,Z1409⟩,(R u7 Z1962 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z933,Z3606,Z933,Z933⟩,⟨Z1536,Z4160,Z1536,Z1536⟩,(R u105 Z2145 105),Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2778,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z945 u67 67),Z3614,(R Z945 u67 67),(R Z945 u67 67)⟩,⟨Z1546,Z4165,Z1546,Z1546⟩,(R Z2169 u122 122)⟩,⟨⟨Z486,Z2896,Z486,Z486⟩,⟨Z1079,Z3763,Z1079,Z1079⟩,Z1693,Z2345⟩,⟨⟨Z622,Z3304,Z622,Z622⟩,⟨(R u57 Z1234 57),Z4019,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1829,Z2468⟩,⟨⟨Z769,Z3446,Z769,Z769⟩,⟨Z1420,Z4099,Z1420,Z1420⟩,(R u7 Z1973 7),Z2678⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2797,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z980,Z3652,Z980,Z980⟩,(R Z1586 u127 127),Z2254⟩,⟨⟨(R Z521 u67 67),(R u57 Z2923 57),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1120 7),Z3803,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,Z2367⟩,⟨⟨(R u70 Z661 70),Z3321,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u26 Z1295 26) u58 58),Z4036,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z1851,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z804 1),Z3498,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1453,Z4116,Z1453,Z1453⟩,Z2005,Z2694⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z2832 u63 63),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3690,Z1002,Z1002⟩,Z1619,Z2270⟩,⟨⟨Z561,(R (R Z3101 u122 122) u123 123),Z561,Z561⟩,⟨(R u71 Z1155 71),Z3832,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1757,Z2387⟩,⟨⟨(R u7 Z697 7),Z3373,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1373 u123 123),Z4067,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1895,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z868 u2 2),Z3540,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨(R u26 Z1487 26),Z4133,(R u26 Z1487 26),(R u26 Z1487 26)⟩,Z2043,Z2722⟩⟩,⟨⟨⟨(R u26 Z433 26),Z2869,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1043,Z3735,Z1043,Z1043⟩,Z1637,(R u105 Z2320 105)⟩,⟨⟨Z590,(R (R Z3180 u58 58) u64 64),Z590,Z590⟩,⟨Z1196,Z3866,Z1196,Z1196⟩,(R Z1795 u67 67),(R Z2433 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3413,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u26 Z1389 26),Z4083,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u70 Z1938 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z911,Z3578,Z911,Z911⟩,⟨Z1517,Z4149,Z1517,Z1517⟩,(R u121 (R u105 Z2106 105) 121),Z2756⟩⟩⟩,⟨⟨⟨⟨Z141,Z2783,Z141,Z141⟩,⟨Z951,Z3618,Z951,Z951⟩,(R Z1560 u63 63),(R (R Z2192 u41 41) u44 44)⟩,⟨⟨(R Z495 u3 3),Z2900,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1093 70),Z3776,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1699,Z2353⟩,⟨⟨(R Z631 u69 69),Z3308,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u26 Z1272 26),Z4023,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1835,Z2476⟩,⟨⟨Z777,Z3469,Z777,Z777⟩,⟨(R Z1425 u90 90),Z4103,(R Z1425 u90 90),(R Z1425 u90 90)⟩,(R u7 Z1978 7),Z2682⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2803,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z986,Z3658,Z986,Z986⟩,Z1595,Z2258⟩,⟨⟨Z527,Z3052,Z527,Z527⟩,⟨(R u7 Z1127 7),Z3816,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,Z2372⟩,⟨⟨(R u70 Z670 70),Z3328,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1339,Z4040,Z1339,Z1339⟩,Z1866,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z821 65),Z3508,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1468,Z4120,Z1468,Z1468⟩,Z2017,Z2698⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2838,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1019,Z3708,Z1019,Z1019⟩,Z1623,(R Z2297 u41 41)⟩,⟨⟨Z565,(R u57 Z3111 57),Z565,Z565⟩,⟨Z1168,Z3839,Z1168,Z1168⟩,(R Z1768 u3 3),(R Z2406 u63 63)⟩,⟨⟨(R u7 Z704 7),Z3380,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u26 Z1377 26),Z4071,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u6 Z1909 6),Z2580⟩,⟨⟨Z884,Z3547,Z884,Z884⟩,⟨(R u26 Z1492 26),Z4137,(R u26 Z1492 26),(R u26 Z1492 26)⟩,Z2051,Z2726⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z2882 u52 52),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1053 u69 69),Z3746,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2331⟩,⟨⟨Z599,Z3198,Z599,Z599⟩,⟨Z1204,Z3872,Z1204,Z1204⟩,Z1800,Z2439⟩,⟨⟨Z743,Z3424,Z743,Z743⟩,⟨Z1393,Z4087,Z1393,Z1393⟩,(R u70 Z1946 70),Z2627⟩,⟨⟨(R Z921 u3 3),Z3591,(R Z921 u3 3),(R Z921 u3 3)⟩,⟨(R Z1529 u90 90),Z4153,(R Z1529 u90 90),(R Z1529 u90 90)⟩,Z2117,Z2760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2787,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z972,Z3629,Z972,Z972⟩,Z1565,(R u105 Z2198 105)⟩,⟨⟨Z503,Z2904,Z503,Z503⟩,⟨(R u70 Z1100 70),Z3783,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,Z2358⟩,⟨⟨(R u6 Z642 6),(R Z3312 u127 127),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u26 Z1280 26),Z4027,(R u26 Z1280 26),(R u26 Z1280 26)⟩,Z1841,Z2481⟩,⟨⟨(R Z786 u72 72),Z3473,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1431,Z4107,Z1431,Z1431⟩,(R u71 Z1993 71),Z2686⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2807,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z992,Z3665,Z992,Z992⟩,(R Z1610 u64 64),Z2262⟩,⟨⟨Z538,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z538,Z538⟩,⟨(R u71 Z1139 71),Z3824,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1744 u66 66),Z2378⟩,⟨⟨(R u70 Z677 70),Z3337,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1347 u59 59),Z4044,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1876 u5 5),Z2511⟩,⟨⟨Z845,Z3514,Z845,Z845⟩,⟨(R (R Z1479 u89 89) u125 125),Z4125,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2025,Z2702⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R Z2853 u127 127),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R Z1028 u5 5),Z3715,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1628,(R Z2302 u41 41)⟩,⟨⟨Z574,(R u57 Z3124 57),Z574,Z574⟩,⟨Z1176,Z3858,Z1176,Z1176⟩,Z1775,Z2410⟩,⟨⟨(R u71 Z717 71),Z3386,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1381,Z4075,Z1381,Z1381⟩,(R u6 Z1918 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z898,Z3566,Z898,Z898⟩,⟨Z1497,Z4141,Z1497,Z1497⟩,(R Z2061 u72 72),Z2742⟩⟩,⟨⟨⟨Z460,Z2886,Z460,Z460⟩,⟨(R u6 Z1063 6),Z3754,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),Z2335⟩,⟨⟨Z607,(R (R Z3205 u122 122) u125 125),Z607,Z607⟩,⟨(R Z1213 u72 72),Z3876,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z751,Z3433,Z751,Z751⟩,⟨Z1406,Z4091,Z1406,Z1406⟩,(R u70 Z1951 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z928,Z3598,Z928,Z928⟩,⟨(R Z1533 u90 90),(R (R Z4157 u63 63) u127 127),(R Z1533 u90 90),(R Z1533 u90 90)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2765⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2792,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u52 52),Z3642,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1582 u127 127),(R u105 Z2211 105)⟩,⟨⟨Z510,Z2908,Z510,Z510⟩,⟨Z1110,Z3789,Z1110,Z1110⟩,(R Z1718 u2 2),Z2362⟩,⟨⟨(R u6 Z650 6),Z3317,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u26 Z1291 26) u58 58),(R (R Z4031 u63 63) u127 127),(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z1847,Z2485⟩,⟨⟨(R u1 Z795 1),Z3488,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1449,(R (R Z4112 u63 63) u127 127),Z1449,Z1449⟩,(R u71 Z2000 71),Z2690⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2813,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z998,Z3677,Z998,Z998⟩,Z1614,Z2266⟩,⟨⟨(R Z553 u44 44),Z3097,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1148 71),Z3828,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2382⟩,⟨⟨(R u7 Z688 7),Z3352,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1365,Z4063,Z1365,Z1365⟩,Z1884,Z2551⟩,⟨⟨(R u26 Z856 26),Z3521,(R u26 Z856 26),(R u26 Z856 26)⟩,⟨Z1483,Z4129,Z1483,Z1483⟩,(R Z2035 u8 8),Z2712⟩⟩,⟨⟨⟨Z425,(R Z2858 u127 127),Z425,Z425⟩,⟨Z1035,Z3721,Z1035,Z1035⟩,Z1633,(R u105 Z2309 105)⟩,⟨⟨Z578,Z3167,Z578,Z578⟩,⟨(R Z1186 u8 8),Z3862,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1784,Z2419⟩,⟨⟨(R u71 Z726 71),Z3405,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1385,Z4079,Z1385,Z1385⟩,(R u6 Z1924 6),Z2594⟩,⟨⟨Z903,Z3572,Z903,Z903⟩,⟨Z1509,Z4145,Z1509,Z1509⟩,(R u121 (R u105 Z2098 105) 121),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z474,Z2890,Z474,Z474⟩,⟨(R u6 Z1073 6),Z3759,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u105 (R u65 Z1675 65) 105),Z2340⟩,⟨⟨Z613,(R Z3210 u122 122),Z613,Z613⟩,⟨(R u57 (R u26 Z1226 26) 57),Z3881,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R (R Z1825 u44 44) u52 52),Z2462⟩,⟨⟨(R Z760 u8 8),Z3439,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1410,Z4095,Z1410,Z1410⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨Z935,Z3608,Z935,Z935⟩,⟨Z1537,(R (R Z4161 u63 63) u127 127),Z1537,Z1537⟩,(R u105 Z2147 105),Z2770⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
