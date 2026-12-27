import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1821197 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 11879686315) (lf 7449862223) (lf 1859763)) (node (lf 100615582834835) (lf 99517816152213) (lf 104576584825608357357895706) (lf 3195163)) (node (lf 2214846491) (lf 102816351084699) (lf 15504007363) (lf 3408225)) (node (lf 1026919682631073957) (lf 1459221259950268482) (lf 130307900334251) (lf 125355600674856))) (node (node (lf 1695903) (lf 11879702695) (lf 6107603027) (lf 15571026104)) (node (lf 84628054252200188107194376) (lf 101717107957911) (lf 6241820701) (lf 3326251)) (node (lf 1318945) (lf 12685107373) (lf 130307497681061) (lf 3441003)) (node (lf 127005875314855) (lf 118211393151171) (lf 130307900350669) (lf 119858981978166))) (node (node (lf 801725406134829203) (lf 11879694508) (lf 120960776315028) (lf 14093861976347205419070)) (node (lf 50031738707987) (lf 3825655849) (lf 6376054815) (lf 3350935)) (node (lf 87650737709102135901454371) (lf 4228341791) (lf 108203214755541699262988326) (lf 3539315)) (node (lf 128104984289417) (lf 129207314784459) (lf 7449960551) (lf 1917034))) (node (node (lf 954848893111279762) (lf 12148170899) (lf 118761685827734) (lf 3211529)) (node (lf 1946378261) (lf 833265998702641304) (lf 1585318752055590944) (lf 3375445)) (node (lf 55528894341157) (lf 6644342851) (lf 7047274597) (lf 100065759117336)) (node (lf 129204361732267) (lf 7315497029) (lf 1657384043480219696) (lf 129204361732267)))) (node (node (node (lf 13020446866) (lf 11879686309) (lf 14966972619) (lf 7852433461)) (node (lf 118209782161559) (lf 846777897163571348) (lf 121510733373595) (lf 3522851)) (node (lf 86441664369572614550798358) (lf 846779546229620890) (lf 8634112179769926238370) (lf 3539297)) (node (lf 30239724216359) (lf 125908377247941) (lf 129207851638955) (lf 102266661453876))) (node (node (lf 1543675923) (lf 12819226795) (lf 5839151171) (lf 8255266907)) (node (lf 119309428007063) (lf 105015642841239) (lf 14832853197) (lf 3506485)) (node (lf 270361) (lf 851282596235411612) (lf 130307497435301) (lf 3285391)) (node (lf 819750800968704162) (lf 117661570228418) (lf 15906676941) (lf 1523770))) (node (node (lf 46732801187861) (lf 3691421747) (lf 1761367) (lf 3219847)) (node (lf 102814874558611) (lf 3825639449) (lf 6376087583) (lf 3522881)) (node (lf 15235063971) (lf 105015844192430) (lf 131407277777095) (lf 3187075)) (node (lf 8560118005452542083208) (lf 129207314768067) (lf 7449927727) (lf 126458065109076))) (node (node (lf 1237015) (lf 12550824099) (lf 48934106603545) (lf 3244301)) (node (lf 10805813403) (lf 94905178124558541550665754) (lf 6913040483) (lf 3539285)) (node (lf 125905424130211) (lf 13356277955) (lf 15638257893) (lf 117657945423896)) (node (lf 102816082649251) (lf 14027432133) (lf 958547) (lf 102816082649251)))) (node (node (node (lf 1376393) (lf 15906218149) (lf 16040845519) (lf 974903)) (node (lf 118209782210711) (lf 1499191) (lf 999920078253801626) (lf 3211559)) (node (lf 14966595743) (lf 4094124077) (lf 107598382910851810972958756) (lf 3457381)) (node (lf 56628540137507) (lf 1026937276964839618) (lf 1062978719843958954) (lf 119858847760436))) (node (node (lf 3422773267) (lf 16040583343) (lf 102762974726248130400632900) (lf 1941693)) (node (lf 7969714099905612644488) (lf 855785096552530070) (lf 995415378645057692) (lf 3473719)) (node (lf 1335331) (lf 516155) (lf 1062975421309026468) (lf 3457393)) (node (lf 1384489) (lf 58829979623499) (lf 7449960551) (lf 125356808634426))) (node (node (lf 99516339626131) (lf 3959873587) (lf 103367511405016791359471638) (lf 3326211)) (node (lf 120407194820755) (lf 12416639157) (lf 122610177982670) (lf 3342661)) (node (lf 12013887651) (lf 1441185969646010416) (lf 127008828350631) (lf 3383707)) (node (lf 32438747504683) (lf 1053962173263995074) (lf 131407344877742) (lf 126458199326806))) (node (node (lf 47830836387863) (lf 93089501971846011145191444) (lf 119311441764505) (lf 3244303)) (node (lf 10805813397) (lf 105016045559979) (lf 7181492323) (lf 3473751)) (node (lf 99517413531813) (lf 15235342531) (lf 128108541542568) (lf 128653061865496)) (node (lf 1053937981860438178) (lf 15906611405) (lf 974931) (lf 1053937981860438178)))) (node (node (node (lf 1679533) (lf 3288719399) (lf 663629) (lf 1908953)) (node (lf 963870386419851410) (lf 93696104703966975552176150) (lf 6241869909) (lf 3195179)) (node (lf 12819095703) (lf 4094074909) (lf 130307766132963) (lf 3457383)) (node (lf 100616656707747) (lf 56630687883331) (lf 7315742765) (lf 102266795671606))) (node (node (lf 12013707411) (lf 3288703017) (lf 121510599237829) (lf 1720442135784570942)) (node (lf 7969822190145161560200) (lf 1515577) (lf 778331) (lf 3391803)) (node (lf 3422871587) (lf 516143) (lf 57731273252903) (lf 3391859)) (node (lf 92919941079177) (lf 12175328513094859710530) (lf 7449927759) (lf 1753174))) (node (node (lf 117108525703317) (lf 3959840787) (lf 119311441649815) (lf 3514795)) (node (lf 981871590655615122) (lf 101716973658265) (lf 6241853521) (lf 3195211)) (node (lf 29139809902627) (lf 1441184869865881632) (lf 1044962122311188646) (lf 3506559)) (node (lf 10994520702001000833058) (lf 7315497035) (lf 7047094321) (lf 128657491050586))) (node (node (lf 47832447049751) (lf 93091568025198314593222676) (lf 1794139) (lf 3211543)) (node (lf 14832345237) (lf 103916399583387) (lf 15772459235) (lf 3440987)) (node (lf 810742502202319010) (lf 46734412128323) (lf 109412288176132714901618730) (lf 1376296)) (node (lf 3020251173) (lf 5436465223) (lf 811091) (lf 3020251173))))) (node (node (node (node (lf 1335443) (lf 11611234469) (lf 14027448519) (lf 1851570)) (node (lf 118207768879251) (lf 103916265447573) (lf 104576584825607806998102042) (lf 3244315)) (node (lf 2214846487) (lf 855787295844221098) (lf 15504007331) (lf 3440993)) (node (lf 1368103) (lf 117111747289283) (lf 130307900137643) (lf 126455112319016))) (node (node (lf 1695919) (lf 12819243183) (lf 5704933443) (lf 1007723)) (node (lf 101715094462613) (lf 105015777091751) (lf 121510733455565) (lf 3375413)) (node (lf 270367) (lf 12685107357) (lf 125909316706469) (lf 3457387)) (node (lf 100617059360931) (lf 127007486173379) (lf 130307900350637) (lf 125356540198966))) (node (node (lf 1220629) (lf 11879694504) (lf 118761551593620) (lf 3162371)) (node (lf 10404224882845128286226) (lf 3825655833) (lf 778271) (lf 3375425)) (node (lf 11208532131) (lf 4228309023) (lf 108203214782563847118569510) (lf 3228021)) (node (lf 6789194545579406164104) (lf 120410416439491) (lf 61030076833871) (lf 117661971955796))) (node (node (lf 954862087250813074) (lf 12550856883) (lf 122060220711062) (lf 3326217)) (node (lf 4093911069) (lf 1531963) (lf 1585318751787155488) (lf 3391829)) (node (lf 10773132750418941878306) (lf 5033746499) (lf 57731273498665) (lf 102264782405656)) (node (lf 102815948431523) (lf 13758980293) (lf 974965) (lf 102815948431523)))) (node (node (node (lf 17716936713) (lf 12685025453) (lf 16040714443) (lf 1675403389523623988)) (node (lf 100615985488019) (lf 828761849185206420) (lf 122610245001371) (lf 3178789)) (node (lf 10805829787) (lf 855786745484361882) (lf 1876069) (lf 3375461)) (node (lf 56628003282983) (lf 116561924366530) (lf 1071986469458690250) (lf 1474612))) (node (node (lf 1812111379) (lf 16040452267) (lf 5839151123) (lf 8255266875)) (node (lf 119307817394325) (lf 100617327796375) (lf 14832853149) (lf 3522869)) (node (lf 10805821596) (lf 1564735) (lf 1062977070778040516) (lf 3375473)) (node (lf 1035923583082487970) (lf 126457663250626) (lf 15906676909) (lf 116560715481146))) (node (node (lf 10182981046451145187346) (lf 3959857203) (lf 48934106488855) (lf 3227907)) (node (lf 120407060603027) (lf 3825541145) (lf 6376054815) (lf 3547567)) (node (lf 11476983971) (lf 105015844192414) (lf 128108608413863) (lf 3219847)) (node (lf 8560118009301034123400) (lf 981897982156300482) (lf 131407411994831) (lf 128657088397396))) (node (node (lf 30238247673875) (lf 12550824083) (lf 5973401625) (lf 3326221)) (node (lf 10537361557) (lf 94905178115550791936065562) (lf 7181475939) (lf 3359063)) (node (lf 99517413499043) (lf 13624713411) (lf 128108608659625) (lf 119856968712216)) (node (lf 129205167055019) (lf 15906513101) (lf 958515) (lf 129205167055019)))) (node (node (node (lf 147339658756124) (lf 15906349229) (lf 8781650092566125297862) (lf 7986798679)) (node (lf 819742003801809042) (lf 30239992635415) (lf 120960977551514) (lf 3309863)) (node (lf 10671579287) (lf 4094124061) (lf 107598678058756990325784612) (lf 3359079)) (node (lf 56628540203047) (lf 125358554316997) (lf 1071985919098699946) (lf 125356405981236))) (node (node (lf 82814444134824463330082835) (lf 8781505959783715651750) (lf 102762974726248130400632852) (lf 1810621)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 1826911) (lf 3506487)) (node (lf 2617548835) (lf 4228309039) (lf 1062977070777794724) (lf 3482023)) (node (lf 89464347826477860678582280) (lf 58829979639883) (lf 909419) (lf 126456320278586))) (node (node (lf 117108525670547) (lf 3691405347) (lf 103367511432038389123694614) (lf 3416479)) (node (lf 120409073901723) (lf 101717107875993) (lf 122610177982622) (lf 3162439)) (node (lf 15235113123) (lf 1441185969646010400) (lf 131407143297191) (lf 3408255)) (node (lf 58827831877675) (lf 1679437) (lf 131407344681134) (lf 128657222615126))) (node (node (lf 47832447000599) (lf 93091568025198314593337380) (lf 14564384921) (lf 3293455)) (node (lf 12684894365) (lf 105016045559963) (lf 6913024067) (lf 3490135)) (node (lf 125905692598437) (lf 15235375299) (lf 1925227) (lf 98967321215016)) (node (lf 1053944579064422562) (lf 8707854109071898132676) (lf 1007715) (lf 1053944579064422562)))) (node (node (node (lf 13691617436) (lf 3154468903) (lf 1712334) (lf 1908921)) (node (lf 1253401) (lf 93696104730989123407757334) (lf 6241869853) (lf 3244331)) (node (lf 14966579351) (lf 103916399665325) (lf 128108474425541) (lf 3539303)) (node (lf 127004935774371) (lf 56630687948871) (lf 7315693645) (lf 1490998))) (node (node (lf 10403111059) (lf 401453) (lf 119311307415701) (lf 1720442135784439870)) (node (lf 1269787) (lf 3825655861) (lf 6376087583) (lf 3440955)) (node (lf 6644097059) (lf 516127) (lf 61029808365607) (lf 3424627)) (node (lf 128104447402149) (lf 129206509478091) (lf 7449927727) (lf 1785946))) (node (node (lf 117110136316053) (lf 12282405043) (lf 122609976533143) (lf 3547567)) (node (lf 981886983818403986) (lf 12416622761) (lf 6241853473) (lf 3244363)) (node (lf 55528894275619) (lf 1597507) (lf 1071984270166769830) (lf 3539327)) (node (lf 10994736874783114616866) (lf 5436448837) (lf 1657385143260479568) (lf 126459138850916))) (node (node (lf 10256632915856673923090) (lf 101716973740197) (lf 51133398212635) (lf 3277079)) (node (lf 14832607389) (lf 105015911276715) (lf 15369789635) (lf 3490139)) (node (lf 1026915284316102818) (lf 55531042021443) (lf 131407546245323) (lf 116559507521576)) (node (lf 3288703013) (lf 6376005711) (lf 811059) (lf 3288703013))))) (node (node (node (node (lf 1597587) (lf 12684992683) (lf 14966989007) (lf 7852564565)) (node (lf 100615985504407) (lf 103915996881045) (lf 122610379350219) (lf 3277083)) (node (lf 2080595991) (lf 855787295844221082) (lf 15772442819) (lf 3490145)) (node (lf 30239321546787) (lf 125907840311491) (lf 131407411962027) (lf 128654135607336))) (node (node (lf 13825851550) (lf 16040468655) (lf 5704933395) (lf 1007707)) (node (lf 119307280507029) (lf 105015777091735) (lf 14832853205) (lf 3391797)) (node (lf 2214830105) (lf 12685058221) (lf 130307766132933) (lf 3506539)) (node (lf 127005875298467) (lf 127008023044291) (lf 15906726093) (lf 126456051843126))) (node (node (lf 46732801122323) (lf 11879678120) (lf 120960574849172) (lf 3187075)) (node (lf 10404368998033204142098) (lf 31339772715033) (lf 6376087639) (lf 3408193)) (node (lf 11476967587) (lf 105015911309487) (lf 128108608643271) (lf 3252619)) (node (lf 8560118009301034123428) (lf 129206509461699) (lf 61030076833839) (lf 119860995244116))) (node (node (lf 954862087519248530) (lf 12282388643) (lf 1777753) (lf 3178765)) (node (lf 4093878293) (lf 34638710399003) (lf 1585317652275527712) (lf 3424597)) (node (lf 10773348923201055662114) (lf 6644359235) (lf 7047274537) (lf 1245208)) (node (lf 129204227498147) (lf 14832738507) (lf 1007733) (lf 129204227498147)))) (node (node (node (lf 17717067785) (lf 15906250925) (lf 14966972615) (lf 974951)) (node (lf 118208171532435) (lf 846776247694688404) (lf 122060556427466) (lf 3309861)) (node (lf 10805829783) (lf 1548349) (lf 107598678076773038304280644) (lf 3391845)) (node (lf 56628540153895) (lf 125358017388738) (lf 1071986469458690218) (lf 116560312827956))) (node (node (lf 3422724115) (lf 12819226791) (lf 6107586579) (lf 8255135803)) (node (lf 119307280490633) (lf 105015642742935) (lf 14832804045) (lf 3359031)) (node (lf 10805821592) (lf 4228341815) (lf 1062977070778040484) (lf 3408241)) (node (lf 1035927981531660455) (lf 126458200121538) (lf 1067481769849749676) (lf 117660227125306))) (node (node (lf 99516071190675) (lf 3557187619) (lf 103367511432038939215151174) (lf 3260675)) (node (lf 120409073885339) (lf 101717107974313) (lf 122610245099727) (lf 3178821)) (node (lf 12013854883) (lf 105015844126878) (lf 131407143526599) (lf 3416479)) (node (lf 8560118009301034107016) (lf 1053955576194228418) (lf 131407411994799) (lf 119861129461846))) (node (node (lf 47830433718291) (lf 6863008549520194945170) (lf 5973385241) (lf 3162383)) (node (lf 12684861595) (lf 94905178124557991190806554) (lf 6778806339) (lf 3408215)) (node (lf 125905692565667) (lf 15235326147) (lf 15638257833) (lf 125354526933016)) (node (lf 129205167022243) (lf 14832738501) (lf 1007735) (lf 129205167022243)))) (node (node (node (lf 1417373) (lf 8707709976289488486564) (lf 1712209) (lf 7986798647)) (node (lf 963857191877664914) (lf 93696104730989123407855654) (lf 122060489179290) (lf 3424553)) (node (lf 12819095707) (lf 33539064504365) (lf 107598678076771388835266596) (lf 3408231)) (node (lf 10847144907794660253730) (lf 1630279) (lf 1941613) (lf 126455917625396))) (node (node (lf 10134659219) (lf 1450033) (lf 102762974708232082422267924) (lf 15839494332)) (node (lf 7969822186296669536392) (lf 855785096552431766) (lf 6376087639) (lf 3522871)) (node (lf 6644080675) (lf 4228309023) (lf 1892455) (lf 3506545)) (node (lf 89464347826477860678565896) (lf 58829979607107) (lf 7449960495) (lf 128655343566906))) (node (node (lf 117110136283283) (lf 3691405331) (lf 122610110881991) (lf 3449251)) (node (lf 120409073868947) (lf 12416639145) (lf 122610177917086) (lf 3227975)) (node (lf 8338730055520019054755) (lf 1441185969645944864) (lf 1071984270166999238) (lf 3441023)) (node (lf 58827831894059) (lf 5436448843) (lf 131407076245678) (lf 125358956118106))) (node (node (lf 47830836371475) (lf 93091568025198314593337364) (lf 14564368537) (lf 3490067)) (node (lf 14832378013) (lf 103916399648939) (lf 6913024035) (lf 3359067)) (node (lf 125906229469349) (lf 1017924579749298371) (lf 109412288176133265261609034) (lf 100066832859176)) (node (lf 1417261) (lf 1695823) (lf 1007699) (lf 1417261)))) (node (node (node (lf 148439304618014) (lf 4228243495) (lf 1712332) (lf 1777849)) (node (lf 18143619768341) (lf 93696104730988573316399126) (lf 51133398294557) (lf 3260715)) (node (lf 14966841503) (lf 103916399665309) (lf 128108474425509) (lf 3359083)) (node (lf 100617059377319) (lf 1468220762757849154) (lf 7315693613) (lf 116560447045686))) (node (node (lf 12013723795) (lf 401449) (lf 121510330671253) (lf 1720442135247568958)) (node (lf 50031738724379) (lf 31339772813353) (lf 6376054863) (lf 3506491)) (node (lf 3422904355) (lf 4228341815) (lf 108203214782563847118798918) (lf 3473779)) (node (lf 128104447402121) (lf 120410282221763) (lf 909391) (lf 1867876))) (node (node (lf 117110136348821) (lf 12550840499) (lf 122060287959238) (lf 3383707)) (node (lf 1286173) (lf 12416622745) (lf 1585318752055656528) (lf 3260747)) (node (lf 29140078370853) (lf 4765294659) (lf 1071983720075411622) (lf 92369177608216)) (node (lf 10994736881380318609451) (lf 6241787981) (lf 1657385143260479536) (lf 128658162139236))) (node (node (lf 10256777031044749778962) (lf 101716973740181) (lf 104576584825608357357961290) (lf 3424537)) (node (lf 8117414157133615939732) (lf 105015911276699) (lf 15369789603) (lf 3318163)) (node (lf 1026919682362613922) (lf 55531042086981) (lf 131407546245291) (lf 117659019165736)) (node (lf 4094009381) (lf 5302214727) (lf 679987) (lf 4094009381))))) (node (node (node (node (lf 1597603) (lf 15906218155) (lf 13893198023) (lf 7852564533)) (node (lf 118208171548823) (lf 846777897163571364) (lf 122610379350171) (lf 3522847)) (node (lf 6375596059) (lf 855787295844155546) (lf 15772442787) (lf 3514795)) (node (lf 56627600613411) (lf 125908377182403) (lf 131407411765419) (lf 100067638165556))) (node (node (lf 1204243) (lf 11745452199) (lf 6107619411) (lf 1007675)) (node (lf 119307280507017) (lf 101717107859607) (lf 121510733455517) (lf 3424565)) (node (lf 270365) (lf 12685058205) (lf 128108474179749) (lf 3539307)) (node (lf 127005875364007) (lf 127008023109831) (lf 15906726061) (lf 128655075131446))) (node (node (lf 46732801155093) (lf 1466419) (lf 990910679573102740) (lf 3195139)) (node (lf 120407194837147) (lf 3825639465) (lf 52232909938719) (lf 3440961)) (node (lf 12013838499) (lf 105015911309471) (lf 128108608643239) (lf 3449251)) (node (lf 8560081976655523119240) (lf 129207314800843) (lf 7449927759) (lf 125358553464916))) (node (node (lf 954862087519273109) (lf 12282388627) (lf 5973401685) (lf 3195149)) (node (lf 6241624093) (lf 94905178124558541550665770) (lf 1859683) (lf 3490133)) (node (lf 99517145063587) (lf 6644392003) (lf 7047258153) (lf 116558433779736)) (node (lf 129205167038635) (lf 15906480331) (lf 958563) (lf 129205167038635)))) (node (node (node (lf 1245321) (lf 12684992677) (lf 16040714439) (lf 974935)) (node (lf 118209782145171) (lf 846777897163456660) (lf 122060556427418) (lf 3162407)) (node (lf 12819112095) (lf 4094124085) (lf 107598678076773038304280612) (lf 3424613)) (node (lf 56628003266595) (lf 125358554259650) (lf 1071986469458493610) (lf 117659824472116))) (node (node (lf 1812127763) (lf 16040452263) (lf 1744981) (lf 1941725)) (node (lf 6789122479188201341064) (lf 855785096552530086) (lf 14832803997) (lf 3424567)) (node (lf 10805805208) (lf 4228341791) (lf 1044961022799544484) (lf 3441009)) (node (lf 1035927981531652258) (lf 1663051) (lf 1957999) (lf 119859250413626))) (node (node (lf 117108257235091) (lf 3557187603) (lf 103367511432038939215151126) (lf 3293443)) (node (lf 102815008776339) (lf 101717107974297) (lf 122610245099679) (lf 3227973)) (node (lf 15235080355) (lf 105015575691422) (lf 131407143526567) (lf 3359103)) (node (lf 1400875) (lf 1053962173398221003) (lf 131407344877774) (lf 125358687682646))) (node (node (lf 30238650343447) (lf 1482805) (lf 14564384981) (lf 3211535)) (node (lf 14832345243) (lf 105016045559987) (lf 6778806307) (lf 3424599)) (node (lf 125906229436579) (lf 13624729795) (lf 15638241449) (lf 126454038577176)) (node (lf 837765199746654370) (lf 15906480325) (lf 974947) (lf 837765199746654370)))) (node (node (node (lf 1679517) (lf 3288719403) (lf 663631) (lf 7986667575)) (node (lf 963870386017198226) (lf 93696104730989123407855638) (lf 1810525) (lf 3162411)) (node (lf 14966579355) (lf 4094074925) (lf 107598678076773038304034852) (lf 3424615)) (node (lf 96218610196643) (lf 47834057990211) (lf 7315742821) (lf 128654940913716))) (node (node (lf 10403094675) (lf 401455) (lf 102762974726246480931749908) (lf 1720442135784570974)) (node (lf 7969822190145161576584) (lf 855784546461073558) (lf 6376087631) (lf 3359035)) (node (lf 2886000675) (lf 516151) (lf 57731273482279) (lf 3359091)) (node (lf 101716168335525) (lf 12175256455500821782594) (lf 909415) (lf 1736788))) (node (node (lf 99516339658901) (lf 3959840803) (lf 122610110881943) (lf 3482023)) (node (lf 837756402579759250) (lf 12416639129) (lf 122609909481630) (lf 3342663)) (node (lf 1351717) (lf 1441185969377509408) (lf 1071984270166999206) (lf 3473791)) (node (lf 58827831861283) (lf 5167996997) (lf 7315529777) (lf 126458467762266))) (node (node (lf 47832446984211) (lf 93091568007182266614972436) (lf 119311374647448) (lf 3277077)) (node (lf 12684861589) (lf 103916399648923) (lf 15504023779) (lf 3391835)) (node (lf 125906229502117) (lf 1613893) (lf 109412288176133265261609002) (lf 102265856147496)) (node (lf 3288703019) (lf 5436465227) (lf 1007667) (lf 3288703019)))) (node (node (node (lf 1433759) (lf 11879702699) (lf 5839167571) (lf 15638143161)) (node (lf 84628054252200188107210772) (lf 101717107957927) (lf 6241820749) (lf 3309867)) (node (lf 8191210140627843104918) (lf 12685107381) (lf 130307497681093) (lf 3391851)) (node (lf 127005338443943) (lf 1468229558850871362) (lf 15906726117) (lf 117659958689846))) (node (node (lf 12013756563) (lf 97318524526761) (lf 120960776315076) (lf 1720439936224313406)) (node (lf 50031738740763) (lf 31339772813337) (lf 778327) (lf 3522875)) (node (lf 6644129827) (lf 4228341807) (lf 108203214782563847118798886) (lf 3506547)) (node (lf 128104447385737) (lf 129206375243971) (lf 909359) (lf 1884262))) (node (node (lf 810733705035423890) (lf 12148170915) (lf 122060287959190) (lf 3178761)) (node (lf 2214830107) (lf 12416524441) (lf 1585318752055656480) (lf 3342667)) (node (lf 55528894308389) (lf 5033730115) (lf 1908841) (lf 98966247473176)) (node (lf 102816082665643) (lf 6241755205) (lf 1657385142991847472) (lf 128658296356966))) (node (node (lf 87421443301523) (lf 103915996995733) (lf 104576584825608357357961242) (lf 3162395)) (node (lf 1302559) (lf 105015911211163) (lf 15772475619) (lf 3375457)) (node (lf 1026919682631049378) (lf 1459212463857246274) (lf 130307900334283) (lf 119858042454056)) (node (lf 7315365933) (lf 6375989319) (lf 111830139851395718072385586) (lf 7315365933))))))
set_option maxRecDepth 524288 in
private def p1821197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cce1b485588e471ccc39149898b06124a353c7470d4d1c7e3a6871e930f16842c583e30a55261608b83049307079c181466d8cda00724c0c20703e1130e261863a92ff1314213844c92fb17e428646478c8e000243ac87506051b3e3a286ce92f7010c13a49798bfa232a4bbc5970f9525d601b80eb00c925ce0a2817e92e305340a5830292df07c4181496d8e9e17724b5c49709bd25a6039876692cf060c0e249658e26232a4b1c2030605258630a819109ea14fa4afc5c10c6d2466135891892bb0f141ba495b884e1f12403c30b060603b440346d38e921b4a4acc4e90c1a16dc29f495783420aba4aac5671191254e1288951867a0ba24a7c6110c1e1e7a4a6c60f0fa1252e0d282b690bb005c00a85ac8697046408e865486930d2c00f83488dd70b0c09488cb06a62174375409f8252027a4a4c4af095a006a4a3c4bd09c60fe42264945802e00641944943823a0d324a0c467118d24fe145828701ee018249ec2c104a20cb414a47398e7217fa49dc24b04921e6249cc6090c0e1f1a49bc46f088124d608c8462926700140038912926313a427587de8cdb1d24336492f86d60f32468c5ff11a21132496c24b04e5245e30989168bc308f42f0492b8ac21432372c7470dc924a613186028e1f1d1c387467d8e8e19f2493c58909291ad636586b49173001401d88b8924b188c31c49238b120c2a490c03f01ad247e27b891a923b00141d2809308c5246e12d8602923300ec1824917889a14f438c86f0922b0dc4489c26d0c0524462b0860d0a2e235c31d490f91ae18da486c5690aad1cc6399873092170974301483d84c2180a373c6e7107a09d2484c3310c7124162cb8904920f01cc16188cb066e1acc14b490589d6143a481c297103a0a52338c6710039240643184de89cb1394382c7070e0923fe00280d5117123f61e488010602125247cc129119623e426f48fb85ea164247cc87b0dfd1d3e3a787510e5523de12e830491eb016c05c48f385ae02da478c5b109e214f2477c069108123b6124827291d70154146488f8112223a474c8d30c05239e2c2830a9187188c46148e58b2a1432471c12909bd2386023827691bf063429f4653831a17fc29f86530e71237619b888111b70a5446cc7550d5f1d1c35748d78eaa1c5e3a3871691ab1d6432c84308d671bcc38386b291a7000c002850891a31bb43a6873890fb21f445d48cf82be09c2465c6171195233630488a4919701cc22748c9847a1772463c41f0861231616a8898918716cc31b48c190da143a45fc2d5056522f618686349177107c21948b9879a125245bc5090c051b263ad83530cb7196c36448b585a2096c14348b3865a0a5a458c5950c6922be21184250ffd22b627585970a19191e3a586468ccf199c00e48ab84920a5a454c123066a0d5a453c30f06a519963328012914b107c322c0470865190e32286429147011c13a48a183a6075c23f847d017a030444fc3b507621ffa44ec3310c790e461b583e30721226e01e8092913306840e543eb87d60fa4295489787da0e2a44ac7790ace1ef2449c7cf0ac21f42448c7bf0ac61de2405c4ab1015223e2388460911b1894440488b867a219a444c4ff0aa9221e2398620910b14ac317843e910712fc440c611066e18ea43fc71308991bbe3a386ee90fb204c226487b8ea21baa43cc2dd0c4121de27c860290eb18042c646e38dc61d34380487386d20eaa2a8c5510c0521c6168862090df035418546958e8e1a52436c6b70e1521ae116834c8a2f16dc274853c8a2314442f3851690d306842ab4867897e183c31d48658c6e218e35b86fe90c308b4012480f901e1d3a42fc6c50d4b1d34352470d8e9a1c32356c6ad10bb1d44361467f8e9219fa42dc63b080218e2340c74b0d0121661e4849290af0c7c18248558712006a429c25b05a20ac2428c4cd078e1252427c5ab0035213627b85690aa9212e35b86a2909311bc31048478ad21882329c6530e29211626784628d57196c355484384b60b3415946598cb21b9a420c39508c120fe373883d8e0e1aa241dc74d0dc520e616d8620906f05d40e246b78ea21d3a13cc601050d09c613885eb04f1197632e86b6906b0e6c22684010a791c4e37787470ea91b563a286d48d3b096c16882b28a831a14394869c857b092415e818d04ee150435187510e2520ce274850e8cab11bc22f409d84921d3c3aa865d0caa1a8c36186af04ea0d4c04e82969063085c0ec482f8a5e14b41f7838a9053103c414482d89d6165c2bb482b833615b42ac471d8ea21c72414c2310049209e17b848e904b077c18348238a06180a410c4fd0c05207603c80771039207e35887198e661c6240ec19103261fbe3f7800090370c1440cc11d091d1c4606a848e8caf195c388481780e60a5a40ac18d0529204e40786ea902313fc301480f8cba1b82406c5310a5615bc0bc47fd800205843fe480b8952006a404c3230ff1201e2c68593042619be1f3801a8ccf19bc324c0130c92199a402c5b10a7d200e32280450c87190c00048018a0a0f242c847ff80021ff600986430e9219923fdc7510d591fe62d385a500351fde30087e68feb184419e86388fe7184c29e47f187860dd23f7c01d0c8e1d2c33747ed8cde00723f5c36d06d6162a3f4c08908c11f9e0d085588fcb016c22147e382ea14ba3f0c0eb0035) (q (ReplayFast.packedGroup 6 0x22546c1a105aa072242ac441088603ec42a480589e220124dbc601136d2a2e230840d10e52a262078872950f108423f4a85806a017a541c6590ce92a06275867291470b244514a7f883e1dea53ec369071924162b3890494030b1c500490582be241253dc637118616dc3ef46578cae19a2427c5a9109d29e627886f494270df42cd8a129403189c1988a0113de18ea500c30f140129de0238434834709940d14a75820e1e2a539c2cb02520d5a538c59d0bb9061e27a81870a7d29be1b58a6d87c60e32535ca43088928ee1988a3a94d3129421f43e188320f842ed4a67805201f2532c4710881298e252844094c30f8c2494a1d8852113242dc2c914390c5605a80b701e204aa083c1070ef10bae526800882b3107c22641078c4e092c198830f058e08f41a886c70d8a1b0c35386b90d6e09d4496831505d218ec31c885b01c2056408384b90b7e16cc17587ec91e7022423988f2935f189c4d746cb8d961bfa52fc33114bb0c3c4f64a5b8eb6196c5294a45948a123252cc53114af1b042c84a5584ce180a524c49b1491294e1988a51861e263a527c40d09a929361328a4b8a0e180a524c0bd08fd291e5218492948b045c24943dd89c60f7426f41a383460aba521c0eb006e017a520c0eb088928fe2cf8634943b092c50e4a3d84a222ca51dc12906a528e607a80b8818b041401780c4885700a4215844e946f1e743b38a310f8528d6215802f089d28ce1c3843e946311cc5034045884a01142194a2f8e3219a21bcc66d06f21fb2516c5b70f2928ae2d9879686f319941bc8646945312fc50b4423941e191421184250c8d289e27c852c944b0e2c2984a1d861e2872511c66b0e16143a510c0bb091d0de62118379086115062d987d283b703142a081da943f16cc3ee4315862a05744964a1d808e263c50dc85f04e9286628381e50b19285e20f844e8d330c3c09183528d03107c33942eb8d021a640ed82eb0056031250ac59b0832176a509c15f0a212846204892e8d7f1afc3ad4a0f8942127c3244a0d88461094321464588da1912505c4b300d21952504c471140f022422f4a058316061c3f74a038a5e14ac1088178940308f41a849ff81120ac24fec23d0ded27ee0c689b28da7119c20f87550eb21b9437786d30ce527e638284dc8df31aec37c82bf05cd27de326867a93eb119c3db49f38e2618da4f8c867131e27be32d875a93db08f4163835093d715a43df49e989e2170437a89e78ea618da4f2c40f075119de1c38374868313dc295433f86820cfc333404b8096193433b49e384a2274a4f0c0c10ffd277e379847f13a211f2369c705089a1b4c26e46ad847a1ab2000c38100021b42369c36507f210cc218804507b61b4a4eec24b0de92746226844f13a2041437a80c3049a276e32586828207040c01780df0185276630787c293a313a427789d08da70e0436686d30c8613d41cf49d784ca06aa4eac9a313a71bd43a949cf89de13b427488bb008a273a4e8c3fd139f0e7c36bc0010dad273624f837d0861272e4e489a68e730c3c39c49c98c4e18943d749c78c4e269a4e2c4b9097e1f324e1c2510529269e4d789a683c307842c749c180120dc4230480783da201a4dfc419082e199a4dec11701b126ee115822f02a926e60118409136f164c37d81ee936b10342048374880b101420d49b389e2183440249b1934e26bc4d1860d0f4926be198863a935b268c46187a6935716c42ba49a9822e035a4d3c8810f31269600f84d49347184419e863a93431ecc3d28251067a0b9a4cfc4d10822135400f811b0baa1524230499d882217544cdc01f09ad134e283825f0c051346269802109a1266628286029327046c04c49038a0215523a8c25f0c060524143474d85120a3c12f817a8e971d2c3ba82c30eb91d2e16582c10ec11d2602c84408e8f1dac03987a08e8b110c07c843e8e87023c158473d8006098439e4741802e035a360c1450d811cfe3af82d70f0d1cf602a873b85160a24107817a8e73092c163815f04e51cde19682c106a11ca63cd870784ca099c00446fd87920dd237dc58b040e164a356c6150d591bde09482cb06b11b0610181788d5b094419682c1031a0a5435683508a2f158428b421f843e264a009c6c10025000636080008d431b0435046638d82198a00ec6fd0039193e37e864e8c9b1ca432646dd8e521b72305c7450c15192e3a2864a8db31d2c36c46998e961a6234bc7490d2d1a3e3a4868e8ce71d1c33946f58e9a1ce2379c74d0ded1ae63a686b88cd71d4433546cb8ea21bd20a0c6cb0281042636581088d7f1b2c35f40338e0e00ca344c7070df51a1e38386f28c171d0c30545ff8e8217fa33ac73f0bfd19ce39d85fe8cd71cdc2ff46698e7a17fa0a0c689028104263438108806719d4019401d8ce60072009c66b00251946334801280031944000464f8c9e0002326c64d0001192e32580009143185448142bf8c56228215ec6150579027615f809c920f185c48348dd8c22237241ac6131069261e01f88e892e713e44c345178c1a145a44ec6271139222e313888a92b315844ac494b84ca252a42bc25d10ad1fd631387f49057140c4154831840625ca0fbc1f7106124be1f1892e932f15bc310499582ce05c40f84993840209024c8c26312ad263e09482c906a526363a7863893170f1c27f85cb0b15) (ReplayFast.packedGroup 6 0x1fe03f80089747048c4df4ba1839e15da5cfc5c10e352e763c482510f0d2e6e1f283cc896b119c25a84dc91670aec4594a2f85760b1c3ba492b892a123407780d691e300ec06b46ed89d21aaa35ac4e912551aae2b0853c8d3f18a451788f08d3311b40948ab70c890cd60ce82ae813f011c164809e82830aec1248467083e158427486990bfe19a437a86b507360e6435587190dda0cb41998335142e19c400e8077103a192c34f8b6902b616c40a082728d6b107c23388d10bfe0e6c1cc86b511412e6611181ca972f04644144b95845e00924efc60713bd194e2b28652972706c453a4a9f8b2e2a7a4f4c60d13d1205e1618816920b181c48247438c1a23c22e8c2670e85173e2e780230ba1274651a89d093bf109c4ef49cf8bce273a329c6150ca51bae23586ea914b182445247f38c1e1fca4f4c62313d126b631389ac92fb18144be48178c1e205a373c6090dcd2a661318a9890b7182442d49c785c6271a5c4c60f17112cee2758b3a8803183c20048e18c122382563c611158d2b9e1638ae69427159c5094a978c0e2a5a322c6090c8929263168a48937310444dc4b398b822ce2579c60f15e52e463078af0808b182402249a38c4e268a39cc6070e71254e3138952966f141c59b437f86be0dfa33bc4fb0ced2d1e2038b5e8a3f147c5a34acb82a22b2a581c14516052a4e01d8a9295f300ec57c4b8f82f214c25c6c00302de24fa476c2bb11d92e2e134860290f311cc43c4b89897e230a5c3c25b01120b3c1594b858006017a5c1c25b127e2d54001842497030dbc2464b7f866e02744404b7d80b60b641454b7b926e00d432a4b79866e2c6a5bbc14d03512dd60a2817a96e70c7c31a497d90761c344be4b7183320aba4bec97d08612dbe27781330a1d16f62de85de96db001402f4b6b91ae18fa330c66100152da6274853e96cf096c54a4a2988ce28a25b2c59d0cc91c6e1608611066e13a42b1818d0a7e1c6c38c86b50eae2b1c2fb863896c71d543778a16931b16cc4c6895496c307340e5814302fd223625c888c96bf0dbc1d54b5d8dde1d544414a1d849209d221bc377086d275e11b8a1c89970ac44eb82b4880301c4265844e87f70fec20085da96b7055c4194817866e205a5acc3c909191f9e2b587e696af08f41ac4b55851600d449f4b5386e20eaa5a8c0d506112d3e26a845e969b04a44804b4b81aa124a5a4c36d07192d1e1b68b0e968b109c4e98af292e325c40d44b43807a180a5a0c0b9016e00d404c4b3f80b6110259ec31f04ba0c0a59dc5970ae929b63f58a6c884b0acc21282b0967318344924b3783da1642598c28b050e03dc5984b3584ba0a1c18ec31b063a006a599c25f09fa0a2c143852d0a5e03dc1f78b318426006a597c269165b09ac0044b2b8ada20e2466c0cd01f911a623488cc96531a243ac4b2789fa14c2592c46f087d2c8e1f880fb00352c8612e8aac963f067c2ab4b1d8236024a559c05500ba0362371cab3091d1b76233860900922c5c37188ba8d0b0ee436e86848d33092430b86070d312c6e12482bb05292c6620c849f0ff92c5e09384a109bd2c5608c8094962703dc02f46ad8ee61e543c386ad0f112bee0e3861f0385287611d866688470d7450e432f808e04a457d832f0142108c330800c962303ec0778306961f0fbc1c64b0d8c4a131431b4b0b87ce0f32584c3e307952b2e1028aca960f082c1204b0581da035a581c20303dd2c0607780d895ff0a2414682db02f52bf6265833b0c7d1ff625f84dc88a30df41bd87fc84ef11441ff844e81cb107c21a815f15f60dec13b82710bf6093c072850f0c9607fc3284afb82b6093413b4ac989fe17345644af98226025257bc4c511850cbe18b816104e1042605f832f02112bd611a835095e71894262863a95e3109c25a844e9453183c5144a8d8ada2a32577c48d0822162a576c2230481109611681aa843b087410c835084ab095421286f495d70c7c1464ae988d2232a573c31702ba09ca0fdc31704e607760fd83508283050418b81dc95cb02c4557845e95c711c42214ae183d60c2a56fc231069d2b760f8830895b7185c12482bb066a01e414b48a785760cb44534ad98b66249256bc10d01312b562b6862095a706a42ae43438c220d0c037829695a312942224acf8972189431d847f065602ec182469989d22342329c5b109e2194a073c32f0d31038e1ab80e306a1039607380e5117522f62ca88bc959b16bc31f4acb85ea07ba564c1eb0b192b1e19b82949213189c4844ac5823a045c1834a0d941a1a2c0b14ac3810e04aa560c4ed09de190a55fc1c9039a08841204737847a1cda2d1c4f10b452af623489069577185c40b4ab9817202d4086812a914b119c09488a5156f1b8c26f4ab58256042c557848e936f172c4db4ab38812124a558c993015e2abe088812a8fe712fc4e345a38b621fca2d0c5a30b42006a556c05b05112aae1cc839b0fdd2aa61928327003529de20f846914ed2a9e06684928dcf107c23480470dce10d2552c305040a0c2a0ecc21b026e0762551c8f7061208a44c04aa182ea14b254fc56709d616cc2868a9d92aa1c343964a9b913a1d3c4aa4a9985a21a741578035068e02521bfc3d706fd195e32b850c8ffb056c3fe4a9789de093437a4a9585a20aba41fc275107e10ca549c11301252a462808a8f8a06))) (q (ReplayFast.packedGroup 6 0x2864004493b92762e72645c7d31762219a642c33d0f39045e08b8c4e8c83235c3204ad7899a133c2e880250346002239ec0b90e7a2b5c05a4c6b94de0e341f6848c97630cc43da41e183c22ec4647836d1916321463585271252202c659834e996b16dc2d987de9967088c6508602994f09746534cb18452088c10a4add868a098c56e4c8b86da0dac2c88c590fd60bfc24a811d191532be0f38590995b12fc3e94cab869e321608e8c8499532cbc3014ca784d205f2652c6010a0e32221c8c25d0721328e08c802499430bec1778214993f12142c584110ba9321e143828f04c20182536c005079229b25d8cc6b0a3607846438c8f06d20e1c5d8811d09ae008c1a64bb18ade15a4259849717620d24239891b1933326464ec7b70f5229d464dc6090f1532662f8860d0f921dbc34c8794992f04742668861004a08c42ae4c8783c2321c6474c958f56041c3c64c9381f203ec1464c8f83c212946474c91859a31c2647c89703c132361288652991710440124c8980820022635c1e1094a31aa643c00506d629b65368494990b008408a892f092931ae0f08c3b87da0e4a5d8c4610c060aa41a449139552244a54fc783153e1f6a536c0ef022a035a530ca3f06420c8c178801b07c616421c8c31d051907860f0863506420c8c1798a61003507861c881e10a3631645d4834c83c307841c88ba918d62ec40028025082229b25d8cc3b07222ea4537849301ae005c00a8b4903dd29b65368bb1071907861c8823114da07825d8c019176130e600c81ee83c308c40f08bb0872330e41c84c8391ae2ce2640c71118e6123263fc02508122d2a475c26111d531f6231845d08e62a4a63dc41d082531e61f1836b0715314e2db87b28723314c1c8851b06920d34011892f0c6a124c0768a5501ad2d5612d8b550565314e010892f18a531de125830f05d10e4661c839098eb05c461b4c7386d600221c8c39117523064627861914c531c612d828a98df0da41d44c6d85b20a22635ca6f091931a635b863b18cf188c3e04c6589262b4e06a80088e8315b456943918e820e441c7836d09260bf43014c63831a20123a0c39118a61d041c8849298c3189c31187b4989f00dc6274c518076025462780b8989718343df4741871e0e4c0028740987730ec5d4802518c6312c61ccc391831312e61d8ba9004a08a41188c6109fa16344978c1918963142630cc6118c7141c62c4c61803e001c0018c1901ae005c1c64c5f8f021f6c3ee87a31672235c4fd4a9f953e1f7a62ec7cb0f3a1f1c3e48b9f0ef5316e31d86390b6e30ca62cc2310452163262bc60d0c221e9262acbdf0ec131466288c53823a04542484c518006035c2494c4f81d6035a626c4fd04ca180a625c0ed0c6931263c187b314ba1e52623c0b5016e03c40324c4589e214fa621c7b30f2a29443b74c3b987631060118c3f80420d3261ec7ad083e1eaa61dc6e318730bcc31a4bdd85b62f7261bc2db050d30d625f87ce986712fc3e84c318fa21e0c3ef876f171230be4f78bde835b06b40aa494d8c1a2532498c9310fba13c43ed4c2d89fa2e2a615c86d0a1930a6614846708d61d9a614c7c308da1da2613cc270c2e18543e84c278f3e184c3d24c2584ba290a347c31d0d1d308e089803b01312e963088ba4984302e44cb8010983f09ac1854c1d89ee306e230845f081a2d4a575c25d15d53066371892f0925305e3018c1584be09840044c138c020a2a608c08d08c5303e27b856b181b05a44174c0b84c2097c5fd447188e22b8c02d844107da25245548c0982e20a3a571c05b15c52e8e5d18356980f13dc2b5855693c302f44f04a9d920a165c54e4205822e098c1858985040a07c2602c4990c89300e1b6843e9803110c3a2805e97ff067415a498182a626025fec85b0edd2fee1d2800897f30b4c00880b08fcf13dc3f349b5874a15721e7c375136a0f3a5fbc08f15212ade55b843297eb023c2314bf38b9a172c0124bf1879207ba5d0cba106052fbe12d82cd12ad2fb612d82cd17c922c624b88b097d703e40304be9839607241048240927f0e2421f4865927e018400a817a83f305bc1454165802202da099c133043607e40b244e190ca13825f3c14d028e071a468c41f0c1e23425f2c1a105652f8e49b8b2501ee0fbc00d468b891e123406683c1003505960ca868b02c909ce1a8885f04e52f86237845c93070c844c149b3859a096c598462b8c5618a43d7490f8b82243c4d94bdf847a29ca5eec167050d27962ab89e50ab12f6e184811501b12f6631a8bd78646094e190801a83fb0ec433341dd83fa07720c2c2c104a606145634bd581b2006c08a832103c60c0a5e9c30906062c0608a8b008947129c251801a97a3016c5e7c0f508812f36107817e979708441464bc982ea2a8429783ef16612f1e2f585e3178b0cdc14b4bc3842608441474bc18ff216325dfc01b10160ef42464b97856615645cb8556977b03bc4784bbb806a024a4c2c11d13092ee6300855912062ede11781a8976b099c001869d05a200d439d4b6b8c1a16dc5b5895897670cdc31f45f78bee17d425f890683df16442c5822b03dd29c611d8a709763162c2c78507175f08a40f74bad880e0dbc1e54bab811e0ada4ddc169137523c608988f09753047408a848e8d1f0334184468b8d1e1a2a5d3c4f10ae92e9619e82510539) (q (ReplayFast.packedGroup 6 0x22ea6aac1df0605210604488409aa7234c67f4d518f7e1f044afc62312bd353e4058485090e353619081e7195e18041844d4b897e1ee25b8c26516e135260ce80249a8f0c6c0b8825d050d2fc6003850517e11a3e12e868f0035351626781eb0049201e2838269100d171e2e3839b0a791a2e251868a9a870fe429e4d41955218d237ec5050df934fe0c585c916d134f6405868a91cb0f041f940d18abe0ddc47280d096eb080c5ba4d3b80aa111269ccd3902ee202c51f4d39841e167c27c816f15520f040f74d3792121e2269ac7230ead34ce0368aaa9a63020400446ad84b614c414584fb09fa1ab2697c057051d0ffe279853c87f70fec1ff872f0e2e1d0a695cd2b094629aa292c52501a134b631d86370b6e33da695c4a3091d31fe63f8710995b0bf41e1849493f70d1c512481f831a27ec124881f158d31a635b8c6918662ce46564b5184d62d42694cb7302ee202a693c3c906ea162c2078ce69a4b123c24680cd077a006a293c6c10a4e05e259bcb4708c528961a2802493d705dc1c84993954a128a373c3c30049187e47b8309045207c2293c20f060d132e27d84fd001106b60d683ed01a2129464c41f3804a034c24a41e1986a2cda068c9eb035a0fb41c981ad13d62894068899306d212ac1b5849511e2118c1f6856f000a035c00f8243000e06ac08580211016149c28d849703c20ddc67381f3042a0c345548065129a1e2c67489130996091c30f82b905ae1b9c30484bf0f851b9e53a8c950f5a1b9c3b14cf18efa1f443e9879f031a3112512c5270a3627ac4c981ad07da157c2b78a25002231e41b48929092a03bc069801b195e04ac30c861b18fa2d0461887b918ce315c67884bf0eaa33e2691c31d04ba3372690c77b031a1e7268fcc450f8134161c8825d0406341268ec4951a2a2a941358c72993315a41c9499393d6264c26784cd035a121c24284b307da125c0f083930a3615a42b7802519ce004440584ab104a2abc68e891b11e6326268ecc6118ae33e4670c75517f31abc68c49eb894a06b2463c77b0f961f1c54e878c8c3f187c409cd1d0f15187e3dc89eb0c26204c03482b50c3e2fe43db878b114a1d92409c9f50f6e204c4634993835a0fb425289930725337e66f893992721e343028792932706b44058ce106da001c4cd84a507da149c2b4856f129a327c4c981f3048608545548c9c9a3b18243db4d1b94ea1ea24c9c1ad094a15a4259855f101633841b6899b193e15bc008894d000a12ac24381e1154a215c13180651326186430d80b5186233c43aa88c30f8133860d6848703c2338468a8b2d154934663d487790f7e24f43cd4d178456089c2ae48258642209268ac26903c60c2a0d6c1ad000a0dac1b68d12989f035c6278b05002a2bfa689c6350926291430182f71609344626684cf0049343e20885d29a1b253453d4bb1976218da129c6350706094a685c7970f96027c3b84d05863a0c0a67cc8c312c52cde44087a295df077c67c821492c722043d348ad948a2bbc65f8024835b338459b8635115a12342478c811a0a209c49782f91046083c0118c6b0a3615bc0d648ad8c6a2cdc670896303c212cc5088b4b09260bdc30d860319d20024411814f055e157c62b83770f161f043de86070c4632d431b87550e1e22b43de41ad925206b2680c1530c052cde680863519c2078459b83230642006c1f18c649a1317542b48a6e9a0f0c042c84b37966e122c67a49238c02122c4914cf584d233d20cbc19704653416246848f07c6033400d4d03866e1e9a680cce10d160c8431a4cff84d6180a4b6c8c30b6625b267ec40d0822157267dc5031715241612489050ee930c667b8c3099f306ec1194cf7866e1e925abcb570f0933d60f6830a92c733840f0825d19ea33dc1f6843d09460c744b1839099ef2dcc6704c5f8f460cdc62f4cf599ea0e3a288c1570a212e7e3e8877d0fa62e7c3cf4cf599c209746744ce78b1632fc2ea4ce181a2339c6704cdf94ea333c3d887770f1216cc54e499b8046266a50cc11708811ab65ce842481a3146c2b4856f0022337c25286350712180c30c861b061a2aa4123844119da03dc01c8aef00362ad4004805f01a202dc1328a19091e01a462b86ad0b5e12cc67987770f661e640c68bb3066e236458d4cf3866224243aa875b0d5e196c4598a5d0ee933c638b8c630f3533be3b988df0f0d33b608b8c19125e00846274ceb8ee624f43c34ce98a36180a673ca6f071a0fb408b86190881339612d82d118e2180c0a4873a98c71f04631877899c70cb43d24ce199be0e3a4fac9f50f71337e28d889718f2149c51280171242180a66ec28d050e0b740304921892629144904cdb883e112c2184cd98b6e242249ec18d1279335e383860299ab0cc43d44bb18c762ec42e08cca99a7117c668c40d075526b64d688c30f69333e3da81070f2d333601d800899970cc43d940e981d22482577c3c715dd332625f87ac81a3034462742cd84b60b34143495181da24822fac5f512a1331e3e888cb0edd3316329875c9027204c50b4cc3847a1e02660c19300ee2aaa65fc58b0456164265ec5b70f66268c3d240d1803e17540684cbb803e175265cc171050d32de19b8798996711845cec0350011079628381e50b21034606380d1173a006a647c4610c06023c2838008822f123408b8492973b) (ReplayFast.packedGroup 6 0x504148862f1016125c1c78805089237940b98cb50f52228c51b8a750c121d7c69b8773066230ba402cc61129a30a465a88051b8a30a44028dd30c12092c53a81730a5a139c3404777828224c449c8777146225343c58cb51ade1eda3bbcded02820a4424b838f05aa1884232877708921ea465a881f114718346dc481f927228dc3c5824b061e24243aa86a711461d923bbc7770f561eb445287888eef25346308dd3196a1ddc402c78f0ebe34dc25f8b4c8eef24e4498824b0d030cc448486811b850506405862f09520e3c62b8805028237a465a8c49199e29d46d687890f321ddc5178565103d312662487ab0c121e22624cc57066224243aa875b0d5e196c6248d750c1233aa6bac78d145e35d26f4c1731bcf14b429984fb0715050662b8cdf05be221c49c8c5718c2378c3d987ab0f621eb43c48799097e05026f1ccb518ae24e4498893b18c224243aa86731bce1eda402c62f10160e3c6f18de502e620143d987890f321ddc3da8de10e96207a402cc57196a0cc453a89090bce1d543ad86af0e2e196c6c68c431bc2201467786091a4137966f4852c9bc7318449889391bc6365463089311272378c6f28dba9bdb312c66f4deb83aa2aaa6f4c53309f6225a6f3c41f0fa2321e3e78561190d36c66d8878095371ec42b08a9a9bcb11943d48cb518ae318419889090eaa1d4c3ad867d0e2e1c7c32d8c430a2e0e5463e8463092a01a41d78b3b1a15378e49d8c57157a374c1988dc3083e1bd43a98c5a957b1eac3d68c3d0ec61e6425f8abc9b87370c3c7496992d21f0a364c1290d9137862b28778966705bc5994ddf8f6a12fc4f44ddd85760b0c3af4ddb809a0a226ecc16f105d375e63c8dd5997e2c0c2c84dd38f861e343b383311ba3294c4f788669b9f13ec2954dcd865a1d820edc2510586076a340c6810ea9372e4d789dd0ea53726107801a81d700dc0758060987f0b4461f4dc7947a1dd261fc25b051203e4030800517ea023c2e883ab0d3a08b461f4dc58f5a1eac452c763097e22921c7c38f094a1864220848f087e03ac0d687f919d9370e3d687c310b61da26e0c7cf0f1e1df454e87d29b7f1e4c2cb87969b3f1e4c4aa8772871f0e3c6cf8cc89a4f023c2124cc98ade253464e856f0a4a36bc6938bf9996a31844a68bf90eaa33e44848cc89a4f167c6934daf8a4a36ba5fec7c917fa1e526dec7ab0f1a32143b38909061e02721c7cd9f071d36ee3d887930f8e1db4198885a9b731f246dbc7950ede36d6665885a946f1eac3c68a3714b624221c7c7bd071e1efc4a68a95952a16dc3c587b709d235be3d487b91a9635ba6d6ca750f652a5630386050f190e3e2af838f0ae22a546bd87be871f0e3c3df4d7b8f7a321e62b87a916b716dc27489f512121d5437787170f6e14f429f8d4b0f721e6c6bd8a16952b0b6c6d58d95095212ac40584731552321a1c7c5710362157c6cf838f136732d44988c61129a09bc3de87c11b4601a43d4859713ea24243aa87530e1e1bbc38b871f0f6e14fc416860516de074c4198d4b0f722834227438f8ae2367c6c08b59071e1ef42af89b30f51085e10b8aa8936713a46c0894d04b616dc48487550e1e1c5c3db853f0c0a060c34e8a9502320d34011841b11ca16542d28b5b136523964728d40978708445e18dad050d36ce3e58a290fa52a6e3d687b10eee1ed425f823d0b2e25b253fc5b7097e2a6a4f1c78114fe1dd431385b7121213a44f14db1986a1e8c3138251031a0b0446e4daf8ade0b44356891a9b5b00e40304dab891e12345a38c7c9b532d642468603168e141c5fa80089b4f08b40d74cbb804232ea6d2c7530e3e26aa105c25f0ea2180c0a7820a8d5b147428c86ac9b471a7442981830656320c4024b8d84be2e32693c4f90a62349c0b7883d0011368627c891a97070b445c14d9f8c3236526cec4731b291cf602d82dd08ea1cf2343c6870ce9366e0a1800894ff29fc3be4d959b2a117a6ccc2d109a6096c6728603084a14145ce4b8394622e0a6cbc0050125365622e8b47058917062e087d29b2717043e04bbd8b821f2a162c48d177a125214cc2c5053117fe32d85fe9b2316ac0b685309b1f102c1e64d8d8fbe1e9c49e878495771f4c55d87709b1704a43b84c9182ea32426c4c85d0c690f0e01080050786035c24a4d87947e123c10780ed0035085e1e0848c83b70cb455d410186a20d4c10b810103b536166a083c10b15360e3c984e90f293606405863302e20b326bfc40f08160dd400448b9807622e424a83e5091d35f61018800935713c44d54d7b873635e61cc881c9aef043c08c80b69aeb1eac69089c30f3935ce3b9818d0f29264e24389929ae300141e648ad8a0a0f24456492781aa249c5a8427d84fa266236bc0830011086638c87310b762da410c85dc873b1b5c1ce46c98d922ce2228c4e9106611442864d6f883e279a331c6630da135b60f38b509ad7165c3118a7b121e25b43aa8183046a1c3c5ad81c29ad3089c0a581ae93cf189c4ee89e691af235c28b49dd8c4e27726b3c339137d082e107820b038535961e08bd69ac7169c10f823f1782164420585d4931303344c4868e990f05c46434d618c6a31b402b87f89abf096c5038b8713fe133426788609abb2f0c251415583da0552079c0f101e60a2266cccd90ec5356e13483089ab308a41824d578086)))) (q (q (ReplayFast.packedGroup 6 0x257e306895e934329b45ac493d8c2a24f24b3c25f17b925461098be291e3108460248af89fa26ea452c61114791ff627e8d9083f3097c0fc42f785ee2542074c10b01d11dde1b58b088b93084c591438f8c9219943f6838f0c850f861f083808b77167c51344c18982048c26f438f8b76063e0c7853e81af0ce42e4863e814b1ea406b838f0ffa050405288a51b56202c62b8d9508e61efc1c785b70eed229612d8d991b0236a23fec7a9014a36542398db90ffa0a440528d9508e6112430685b7146e207e66a878b100b216c3b247fd814a36542398c5706622ff42db890905431d6c32d82178f16294c3b240a58f7e035c1c783550ffa1ea4150881f014a096c6cc82171ac10c4e4a687bd0ac22d6a150c0d7071e0d543fe82a106251ff64a687bf06bf2a543de435589f2167c2958dd70a590c4e614894d0c4e0cc40ff8c5b0f921f4461987a50eaa107c3778cc685430e3c06b814105a2096c6cc8d81091e123407583c115520a220ffc5b70c4e30a44a6890906621d543ab875b0d5e1c5c398865b06be07fc3cf88930f9e22941288961142a18142748311062622bc33941ff8b6e24243ad865b0eb21c143aa87570ffa1bbc20f87170d5e16dc31384bf14522c64250844d07360e64402812903b6100403687a30c0a13a42b0867304ae2aac3258237043219440ff835484f30c3c476414189f2167c69c852c81af035c6ce80d702820e3c13c82d711e20a843df89670f510a8612d8b33054205d4212808112fb132c48d4967929a318419887c10f7a15842cb898d136523c63c58cb5129a050463087a914421afe19889090d7e31da13cc94d0282318465a82790f661f243e88ccb18661f7c3d2890908ce107c12887550ea61d6437786b90e0a28a42268b19162e01e403b848f01760ba4176831103aa075c375c6510cce0e5c3254279903e0e3c06b827905ba0504150817517f10a862468c790a5e14cc30085a9166109e649d82790f561e24304897c84f332d44a68c611bc60cc4484850b0eaa1d4c35386af0d7209e43e487950f4a18241878b93163623b409989a084f332d44a689090ea61ae4198814118c209e43c78a2118ed09e64a68cb512121d5449d87b718c2107c3e084f1193619ca06bc14118c20e3c06b82790892123c2468dab075e0a4459b806911e200ec07684cb0c6a180c48d8595054218842328cb50dd6259c3d9860d13cd259e4b3860d1b6d259e65a896713ce36d43ca49e799aa18e43aa87530cfa1c7c4d58d0a92cf1dbc3b88da519b11bae3e4860d146d09e61c78279117a1bac3d448bd85a222f2375c6eb12cb0cc46e146eb98c2374c13c8c29129a05041c786eb0bce29d416a88bd88ee1882375c94d196a1bac630833118b61d4c3ad865b0eaa310c38f86b9083e1bbc2008c6112ca17ac3048797091e123405d83af05d222f44d549658e3e1bbc20f8c610ce6277412b82590f2e123425f83af089a37ac2bc46eb883e1dbc3af8771097e182427889e684f31bac4a680d7028231841988c5b0eb6196c4b287691b8622945ef830d0efa05d416d827892cb31844a6833118b61d54357835f0f361bbc3b28073145109e614780eb091d035e0a080d704f2123c24680eb1b560b4412d8ce518e2180c0b3868186e6142213cc0d7028209e4168825b091e123430180eb06e614240a4828a84f330a44a680d712620504630838f196a1bac48482790eaa00643578d4106be084410686810f461db40ed87ce8d0324243aa87170eae1a043e88b9f12b20b6c4b346818dde107c34046eb98521eb461e87630f321ed425f8965171109e66308931129a32d4614833112121d543ab875b0d5e1bbc32d8279061a0d7c452841f0dd61a063408c33198e1e92375c7a30eda30d437548a58f3e1da41618a3a8d031c5c28b85610c0a1bbc20f839b073219cc128825704b21d843d386470802165c10c87ec86bf1f0c3b381db0f3909e606b81410c6a217413c8921092203ac57f8bdd103e30c206bc14106be123c2468987114a005447880d708c600845af435f927224c40a08c61129a337c65a868105aa123c2468987114a005447880d7022a0ac4123835f12fb1ecc3d68c3d1bbd0d7e4a6835e914b09e431a80ed06511a0649d8abd06bf1a046e9427987ce16b20a0c38f101618cc317814106be0b740528887114a05dc13c852c914b315c16e88a50f661eac3d887ad187a1ed454d8605097e27a40b88247050d029616e86331016360412d8621050e0a240b580a50849229665a894d1262318448487550f6e207c3ed87d10f4a181420f82510ce5228e30288ba903f35ec2b087bc86bf0504317880b09520e3c1af81771bcd0d7e0a0863310160e3c1af8c3f0f5232d462b87bf0eef24243aa87170d5e1ef44ac851703060e5422e861d001e34640b881c886bf18cc40584ab092e253440f835f0f662af454d824718e90d7e65a8c2906be1dda40fc2d104b6180c14488d300c10d7e4a68c61066224243aa87530d5e1c5c38f87fd0fa2224c3e9879f0ed21f3c5b485170b2e2cec12882c303220a5c037806b032625f41fe835f0fdd1ff648487590e0a1d5438b86ef083e12fc51487fd09be113420b8129100b1dbc3b0876d0ac235e45b4477798521f0c3b387cb097e2d345c441418c5e202c254838f02821ddc4028a311bd2253464e48058eee) (q (ReplayFast.packedGroup 6 0x2e3dc800b0f7d06ce02286d30846061e1268000801716dc00540d7954a07c2050c26310ed002e06b800b0eaa0284309800c8143184c06284bf0f36098c43b8d5080f7098c157400d897e2eca005c78b001615943bc87b7083e184c37784670dca182400580d70a16031400682df00f612fc514844d00d20e643cd826313aa0ac40ce819906560d1c4948877168a13ec3e086ff001227a454a802718fe093424b8001086100363db846700161594377867d0dca184c06b850b018a01ec0c38047059204a42348a770142127c00684bf0845061e3b08a2904c60b544948069056213ec27e8345068e002463f80d50956019c020407b883e119c12482bb0dde1abc30984bf158e14e4226400b8f6e035c1ac850b0ac6107c30984670dca1824024871702ba1a54272877900f60b1c11e8187093e06cc005880308690576309839907fd002e32f8665001605740da41b38e2e1a9c309850b07360e0427186d1049e2b9c009407b8e2e184c3bc8187047a0b1c20f86ef08ce1b9430486950a1610c4022839b07c2190c32681230cbe19ec005807b036609dc50245638c26119c37287170cfa011c164812908d2027c53b80a1093e01b41cd800d030e00021acc0c501ae1edc38b86ef0ac6098c43b8a29155601a41ac45638f6e1e6c272c41f0c26119c38b824912c212fc19b893c801b0034331838087c3190c366800107c21064272873489c7142c00081870ef10e6e309839906c214f21acc18313a90cbe164812909c617641ac8357062e0c6419d8d6681cb1dec163879d1a42092456340d7818a253407287950f1e1e343c98d830ac2107c2338a2d097e245c1978703162e035a197c3990736119c20f85610dde1c5c514895900d2060c40e878704c6275415987730e7e158c0c384011a65039607287bc824b049426f40e58f721efc3db80c5106a12fc2db86dd01ae1c5c4ac81830dde28a403486af0ac2119c274841f097e16dc48b839907362284072832f0eea1d7413182d705650396163823d02be107c2b084670e1e1b9434a86a7142603944e681b5008e198241ac7b7018a20d425f85b70dba035a41ac4670ac213a420f86ef0e2e20d4514851712b201a41cc8183103a1e6c4eac263117d2286124833705762282197c6e50cfa1a9c19749c3846e17724ddc3c903e526761e4859281af13a4233841f0ac2245c1cd87030e5e1d5454a80d7137619b4538866483570ac415b82d5035524f615d86af0dde2b6c58d829719821132375c63b0c6e0cac2d788068bdf15bc55044ef8c4e09444ea435f82ea2ccc0ff43138102132c30141ff839a072411081ae830b202c3198171050e07340e4825f047e06ba062c0a509660d7c23c83130bde17e40ff87c90fa21ecc3ca84671336250c4d787550ea61d643ad86af0dde1ae4382865b1452113454a8b1700d20d9442987a500ee03143ed8a350f06061439b864b06221942062c4ef1582192c3328683062203144a94313814a12cc1af81ff0f921f443d9879508ce107c4cd894d1286189c19889af0eaa1d4c3ac875b0d5e1bbc382865b1452113454a8b1700d2214c3d2825100f201dc37a86050fb628d43c182c1030a1cdc4e1831103121baa0ffc7a906be1edc0ff87b9014a266c4a1878b10a601a420f894d0966119c22786ef0eaa26ba0ffc35f129a029425981ff0f1e1e7c3138d2d0eaa1abc49e877d146a321a0ffc31306be02943c5894d096607fc664814118c2338469641ff86260d7c05287b70f160cc44ce894d133636c430289e3177207fc16e8a7f0b2a2f5430085070a0a1cec5eec04d00112f5664f8d849773364c4c6871b0f4d0c4e1af878b062628d616d80a5133633240ba8b33035e07145838241050e08343008aa091971db43d186b391961acc0ed49db9b423662169c2d317fd0d7e05284b308f22ee42f985ef0bf217ec1af87c90fa21ecc233830f199626bc36e87550ea61bbc35c8a29089a0ba41738365146a031409f89da86bf1ea413785e70bde29d4278835f0ade0d543e04bb9929a1ea405287b709661ee4304841f1b952c66164876080970aec476827502b6012a507c85f0e711286002800704d901263048049094210ca4e6c609139a16743248a0f009210ca2cec59d02c220ca197c609065d039630480e4931b165c4c64ad795ae1172530c59f14c12bf60018b18957b189457e46ad80062af228dc51b0d59081608e8204921f188c4874bab8b4e35322b1c60d0ac528de1d28a36972714146524a778c1229da238c2d908e125462e4895096bf099c5d549d18c0e2742197c2c9065d2d6e1258cf28da7182436946f98c521be22fec6091add17d62fe85f488a3181c228491397ae244a5a6c60d1b4526264c4801a968b25346344b37929a316a34fc4f10d3d2636311898c9647309c6784b1997aa036a584c25f10452bf63078b448d7f189c35f4abd84ce349a356c4f70d5908662b082189557184c68f4aa38816342230fc25d0c3d2a6e0898c50840b007c102490f8c1a243a36ec4a10db92a562338b1894db097455140d78c1a035a2e3c60f0b8d237e30a88de8ac7158c69f49cd8c0a273251ec0191a0928ee21e8cec946f140464b4a27800e303a04fc46d013d28860038bb8896b126425a49e78c222eca2fbc46b0bed22ce12488b29377183c57e47f385c61fca4d9c2cf1abd) (ReplayFast.packedGroup 6 0x1e9a11fc45d08be203c1d580870c66008c1a78302813f32d400582df110e197c498860304d2002404f84b3099e344442587530e3e08fc2ca885d0c5e07a43e08065156a0ebc31185770172124c0e781c1037a0bf4119423f85be2334255880b090e01940958825047e32840df80b883d332d442587530e3e1f043118574813f09a4004845d08be203c1b783a1010e0094254880b122618bc24a823f05fa2bba031c661001607a4031860109f613f436480091182027c06a87c90f1a1f2c5de83e10c1a188c25984cd099e18dc01287550eb61abc32d851910f6039228cc0d507c2133426780250f1a1d9c28c879d106a0cdc5a5898f079a0c342d486348d93018c27e84fb0c0207a4330800b08e6002436484a90956202c44b8bd7109e2d4430c82030a651b2606a87111696133422b83cd0082005c033467d82e614ca28cc0d505aa023c2e88041068a0d1c03384ab18fd027e03184fd09f618040f486610016002406a83e10966133426780250d9221ec62b88c105c2188441a8c1d0a3201a431a830d10961d543ad867d0d5e196c04f83370e960d4c14b812904921d7a460c4fb09fa22e60048083183921ee06a8735011e0d14020830501ee019a364c00b0cc2018c27d84fd001203541f084cd099e0094259860103d215bc4cb82b905aa0b7c41a8b4b16161b2241ac80b0c66077c5a846c998ae03545a58635125e0c34191853300ce055c020806910961d5433e8835013e09243ca87970ebe0cdc364409f8f0e027c3b0483590f620d2425c5d9109633da43dc6af1789212e2ec895f1a0520d63c387a70f4a1d844af884b11c10f8622e845f1172101c24a40638f6e002c301826b04d2091c49481e90cc221ec1f0847300c62304267812d165e344441a84b318ae233430c880b090e14b441281570656236c469cde10f7d23066d584a90c32280c639838b092a0da463e43e190f6002c4948c570c0609ac134824703d2198446084b3099a34441f084ab1016121c427882511a60cac1118ca105c2055c310855f11b717643aa86a70e2e236c493cc630f7d236e3c38761145e2382469c00b0cc221ec0f489290c0609a413588c10966133446983e18c0609ac13480091252315c12381e9119a165442780cd092624bc1b78a0308c2157c0348cb507c2279c19b87550eae1abc398829711920aec3b943e18f4e0f843ba48d390f60044005860304d609a40f489291182344425982470cc212a4255880b1226121c0328aaf03be0c1c61080b106560ae40348c570bb21d5435782970f3523366898635077a2f5a460c00908ba117c40e836906de021c501848d092a12ac4ba812b0c36308243dc00b0c0609ac49481e90ade21ec2398063165e224c6d584cf025a22ec4278323119922ee2958635070a2f5a449c4ab1016213c43ec1730a5921ee2b7860304d609a4494899700120b7c031881d099e04b4049846106d214ac41ac84f0c6218bc466481d88ba117c1b78a93092920661078180901f11745a3848c900708940e5473f87de0e4a330c66100151cd61318a3105ae27fc340c4cd13f5198633086010e6a035434088510612351449347358a0e141400446818c662f5c1e08b4a8cf718645f446618cc2180a331c86105651986134826b00120f2433087f90c5e2a9a330c8ad1a9e23f232fc4731462022449484cd16a611820dac1b5195d191646d86388b832a0c32244e5901e22ea21acb6312bd03160ba8c36801710d43e884e50fa613c42e0894d0f860314005825d063e07a43e788930b2e181432f879f173e0cdc61b8b3902ae230232fc597063e188c278825d05a22d34143806902ae143c385871d0cf620b419581cf1679158e6c58b5688d30be424986810c0510d621a80c50016097418f8469000612ac405816b19b911a623484350016031418f89670ac6139462e864d00062534498825d16e6165442e8cdd02ae051459e832b0e7e1d54387865e8ac710d400580c5063e0b443a84435929a139423480c50016097418f843511a619842b180cd19ba2dd40bd8b3d04220cac5b984970d1e119c331864d0c0a1cd439d804311761b8435b873f897e176239ac64d05ba30c43cd8cb50d2b1c6c3bc466388d213944a68661018a002c12e843511a60c7c2b180cd19ba2dd459e832b0d1e05ec1088b73090e125c069850906e20dcc2e782d1084a33941a28069004a010c20984150cc51a3e3e387cb131a1dea331c94d08ce198c347860518691a3e4a688bb0dc219ee43d86b7196a24946d94663942e1bbc38184dc8cc3139423484350a120314005831f1262097461b815702e2202c5b98d250b2a266c4ca8b3d06562d1438587bd0f6e197e302850f0ac21efa326c7db0f02159462f45d9996a18fa2b1c25d0c3e0c2400c801516ea348a29cc41f10f91396062800b086a1414283849e89c72dd40bd820f16a1127e18f849f1ada002224fc80b16e616944c44469818a07a40054435818a242c00543ff863a006c066861e87c308f44b6439b85ba0d6612e831d166a0a240bb8057003507a612e831f06b20e6c0f4862f095212ac4058d2919ba2cd406a8b510c36215c0ef8cab0a6507a618f8b73109e16a42d580cd0d1e215c53681e910320d3a1cdc359063e09741688daf16660a1c694884f019a29b21acc4f90b3e34a413bc531035a14b20dac489060d))) (q (q (ReplayFast.packedGroup 6 0x1e6c4d887550ea61d6412a87be830b018c05284b302ce0344005819d001e101415384d305b618640c281ff02ae315c3de87b70f7e18142b082a90e161adc4e387a8855313a441985130b2a0ddc472419d801e06740cb82a885a71d9c161879c832f15bc16d835e801703440b3800b00c6029426784b3032e0b4c1db839508c2024c44d88e885a7265c16d82a998ae26b43ad865b03ba1d9c3ce878d0f5604a4453419780c6067406880a5080a059c62b800b099e12cc15388390f6e1efc3b2846d0f7a04a43d48627138e0cc44888759072a1c1423084df1526226c24b84930c0615fc0cb42a79272315c0ee87c90f3a16dc6de41dd903e1ea20cec56f06a9034603180a50362059c62b84b3001611cc16f8887132e157c068884b0f3632d43aa87bf0e2e0a9c1ca846100d20f8413787b7196a315c42587550e2e2584498870f0ea631843d482510f821ef438f8597105a181441981d3141a1bd2080c5190f1903462af8c5708f215cc08084d301a1065e0d688e481a31efc3db87a90c4e271c19887550e1e1ef42748911072a118404180090c0a034437e410198ae24e43df893b0f52271c3aa87530eb61a9c35787170d72196c3c583310c4e16dc18786bf05ce1e6c45388b311da258415d8127005e07740804167832e002c03180a5099e1334259816708e6115c16982a90d39059e0b38011032e018c05284b30016067416982d108b215c4310445985a236bc31042d38f6e318416982458c1a29ec3ad865b042f085c3d4419d9366022416b86ad188d059e16a81970016018c05284cf099a12cc0b3847308ae003c0ce855f0ade091442182a990c2214a0cec025033a2e6415a416785aa018c0cb8c610016029426784b31a22265c310819d1262157c65a87bf0c1a29ec3aa87170a7a0e54230808f011209146c0825b16aa180c0b38509189e0dcc2494245801e1efc30689391b7635ac3e0419780c6002c0cb82451b3224e46258d1a848b002c03180a5099e133416a824508ae352415982b50c020994133834d045208c44ce8008848b0b540058063032e029426684b31a2218840ce82450552134c12d8843133211460478008855324e46dd84510f921eac313860d05511146169860d053a0aa2169cccb0ede1e5442d87b28553157c2db84e90c6e1d54387871701a214f41ca86fd08c2323c1548ad6853b189c3d4424581120b4c230822904622d1c5a98592832f02942668da109f2167c1aa860319ce149413284850a6220341078a3e813f12545cd848e80c719840318d53013e32d43df82450f36065c34a864c832f002c3cd87bf0c1a11cc23281970966212c3aa87530eb20956387870504a9091633080630016354c04f8cb50f7e183423985cf04c6091444a8451053a12cc22b87c1121e060c34082b6853b22543df829d0f791146131868f118e0cac18f8ce501d60c1214eccb500161f043028597053a1de43978a9d0e1e1e2c419815717050a762cb89550ef1095600789310f7a1f043db86230c0a095458b86050ac2165c6b5845105b61e2a0cbc00b08e6354c6d584a90956202c0cb8bd700c20e5414e41978f361ef43df85610f820cdc0cb429d88e6003c63e84630126007c08c83071a2a28f4418821f035e2bea122c92905aa0cd414e8d1104890a7622c837113aa0664004424585aa0cd44948473001e118c048802502a60dcc00481990cf5054e24684130952107204fc66100c6002c04f815318ae091425984cf012611841ca83b70c9a32d442587550eae1c5c39886ed053a1f7a1dbcc57196a212c3aa87590eb61c5c382865b054e20e41db845f8f92145c3e343b7996a24c41db86ab0f7d0ede3ed87930eda14f4236832e854f24c42af82a58a7a1efa122c45f103a2a4c0498495091e00845cd415380c619842e7800b076e054c15242338fb6243c3ee4153996a002c6888345099a12cc4948263126215c45a9862108c207041538c4b0f82188c31b87530e3e0ffc31a8321048a08cc0a9846887ff16543188ba0854b24a422e83710012054c22f82630ae2203c3108633054a0c0a1dbc00b1252198416a86210abe0cd468883b6866b098c1a28334876f11741ca837100122dc419587c10f7e065e6418742813f1984031800b013e1cd40cb429d8f06165c4aa429b8fbe1c6c3c241e985760b043b941d98f0e1e9c54e8774832f315c3268931112a15c43108cb505720b743cd8337032e12cc42587550d5e1c5c3df8cef0a7a23bc28c4197866e117422f839500d2065c28c8d730535065e65a86b10d5e1c643aa86ed027b24943ef409f8cc2018c49882e3001611e416f88870abe197c62b8cb5013e097418f875118da180c61b80091382015c0b8835b00d2202c1ff8bbf16e60f4c2598595109607a43aa87530eae1abc38f87310f82188c2bb879b066e17742ed823b07ee0edc36f86a103b207dc09e829c813f1984031800b05be221c32f8c570b9e027c0cb800706e2270422e806909660f8642587550d5e08fe3cd83370d91070640584870c66077c18441978c02315c2e785090292054c11f84b3099a133c425802516a61d5423086af00d20f840cb880b090e18cc3178cb11549065e2498975019a04ac05c81c1032e0cac3cd86c98a321e2a1f0c4b310961d543578931075e122c0f4830b07c236fc1958519857622aa1f0c7a30b2e) (ReplayFast.packedGroup 6 0x2c02081b509ee2a4406a856d09fe140c300800d0382266c12a81d9063e1b9a0ecc00b036a13dc2a2856d09fe0034259831f04560cac30c846100d221bc3de81d90c7e1d543c582838d5e1462115c00b036a13dc548866f039e03543008aa50ada13fc273880b16960ebc3de886f03b21f0419b8623124a34d42bc41c1869e035a020c00b036a13dc27f85030a021804273800d096608ac2068009004a135c06a845b08aa09540208621061a010c14180f703820ae40338b4b054e0b7c1d786e71272319c67c8755090e28ac1518a1e890f319c67c87550f821d4c38f89390aea1ef46df82a38e1e1a9c13a89050f8108ae00581b509ee13fc28185010c0200341158023099a1044004855b01aa31fc06b8497069e06842718633054508ae11588610912156a115c22b004a156c00482270cdd08ae687822b0cf5101e00f800904d6035a0f0c40d082215520dac00b19f6002c67f8407001a12cc48586031252091c243801f099e034c08e8009129e06d42e9848b0e8215a41b781e1148906d60da8858891724a40068407090e133c4a7800b19fe002400f8603048e242c25985d3045e155c1b781a9148a224c0f0c49709522f5c56281cf18ce33e40f087530e3e1f042d9882c890f002c0068cff0dc2002401284d717f628dc68b8487104a0c1c40587f117ad121e0058cff090e122c4668375103f0fbc64c47f1877a124a373c6110f4e08b43d146e189ae2fec37640d781ae0c2a2a0c2250442155a203c00d0016008c67e840d082215542b6860312522dda032c3a90aa9003603286e70016140c280800901aa1254203840b075e13dc38883e5092e13fc30084e700460084006832b10162f5c5a88203069e2fd4151856d0a8e186c5da82b301021b8430785408dc327d40a9868f0dc228ac50f80470ee226343ae46e18f7a1f042cb81f285470cac2ad82ad0546068402082870c42010c23281538d1e054c20f85418a8237020a9c9390d1e10cc37086b702a51d0e27585b303e51b9e5c586e68d1f2764347472f83c60c22373c00d00ca33fc3018cad0011077e37688611052155a032c00b00ca00340058cfb03bd122611885d283e7188c0f9422d8b6607620f9c5751a6a24920efccff03e6180c49482fd091e1254255848900120dbc0ef8231045a1572244c743001107ce004860303e60bf425584950e860dbc11741f3891a123c06986ed06de00220b3c3a30fe1054e3dc8b890f810036005800d0e5e059c2548bd703e60e9c23189191522054a0f9c4a9091213fc0f94489901612a40da89290c0623fc1348b2f0dce2fec68e8489045d1cbe388848f15221b9e301892904d22fec63e400d8016003430085010a06002406a8711154a202a0f0c7c70f9e30d43c986d303c1003600681670e5e054e0058023004212a41c9860304d209ac5978d7f07461b9c0a9472f801a32a401180210dce1232364c79304921e8a117c5590aaa08bc2e946618ada067c2ac400d80160034032c4ff00ca12a40f9c8ff1521019600587111521003639781b50016180c5978269048e12ac25488ff02ce1b245eb866100ca24a40088393001a12241b781f3092a007c611812b0c3202c441a4489901606d41ba8489104a077e2e98740801b1cbc0da800b1016180c59781670d92329c49484a917ae198440f8a2103e60e540ef85570b5e00320efc1df044218bc10a4827866e1912006c8c713ea253c6e0879b083e0032397c8270d92059c0088711001624a4301848f0e5e091c12e8619019a308c30d8065016a20d641a886f8b661f0241ac8c70f8224e44a789f50c4637043cd841f110620d45408754836b12a45eb880b09561fe40f381b4801b12fc00648358f9e30d43d189070ed91cbe301848d091e1cbc59748278c0634f441388338b4e18d240ec2d513211b2600586c909fe2a4447f84a90e211b26005856d02ce1b2424b84ab09520e4c4948603048e09a4135825d00121d0c40e881f90160dbc2448555104a174a40ec00b0ada07cc1ba819f072a155c2d78939129e1e6c40e87b70f8227d427587b91a96188c468481d903a1e4a006c87f001920763e387cf186a1f7400686230da5203e2cb87c08e871fe447e46c98ada1c44364848d091e1cbe1b780d30ddb15645ca85548d930ea4415800882cf002c27b85690d9224a4616860304d600245fd85590aaa059c510819f08160f242e946c9801615a427b86ed0e361cd401184f70d921cbc24647358816101c2aa472f89522f5c49489708e37155c20785588ddb002c2b486ed0e36002c2b484f70952202c494860308b20e2c6378a208e3713dc388848f019a213c296852b117631bc6cd85588ddb002c2b486c989ee289c4498711001234942d588ba8d57377458c433585aa0cd2350c0eb06111a5627885768d0309244e9467b801219be135886e8cc722443de466184ba23dc18180cd01aa2dd466e465f842205fa2bfc0071405149622c866f0a55144e00c83e7101911a665a863888b314bc108852a880b007c01089ba876f0b7c4cb42a98e2e237a153c08905ae198c4ff42559ab20c220cec7bd0f7e364c3bc871b0f350616048802482cf31f424a40a584d2292a031c7b708da1d92005c16718ae018c00580a50966338465e89c7196e18fa068c2df110d002e0b38c5700c6029425980d1001611940ce818518c2)) (q (ReplayFast.packedGroup 6 0x282c5e24169827a020c068846f0c420b54046800f10722c9449b8a6f143e05a42388369074e0e3400b801900be2dec01c84d5003e09042a881c68e6724ec34787550eb61abc32d8ac704151a3e67c89630c221e642d9889c88e3118422e811b140905a60db8169071a2d243994169802e006402f800302fd04f604180d108de188416a808d001e20e423884f707120e1c3478937027a1954230840d10e605cc0b4801b10fb014c0044873870e13dc2dd852d1422213c2d58a1f00a6233426a800917ce007c120468f929218bc43e413d973a2eec0b488e50336007c2dd85d3180d023623780830c420b5415c883901a204f42388387142e023449b823f941a2eea046ca9300d22524319862f02e605b429685bb00121804046823f04aa070211fcc5718c232d412287550eb61abc32d823e88e3020c59289490c5e19f21f0ca1b114d04f604180d108de20e431082d5027908fe49d823e848b242465b8638847f2f14105c7870ec2294c3cc413d88de279c5098a16810711bc2b7861b0ada082c2388083011228244478a17081a1d145348aaf09aa23cc1a581bd0569020e2af808312922c9449b8a1700b2013c034801b07de0e0c004813d014a230209ecc57126208fc65a86b10d5e1c643aa884b09662f841ca853d19ee04f211fcc57047d020e62b846f0d1e118422e80690106021c25983e1002a1fe412281ad14d1091600a87f9137a13542048bab04891a3e00c855f08de0e545a38a7d0cde2c94534862f0d1e21cc0f28caf06e20022439cc57126232d41528873122b188c31287d890e718e419b879a8e5f09a4397468f803229f4592862f08de29a45a3839518ae157c4e48245196a1a3c00383ab081a1954034893110e61d5435787170a7a33dc3ca85190f4921ce31b8909130d1a3e48a8008848b1a3c0f28008841715b430d856f0abe11bc1228b2513ce29a44a486330c5e122c0b88cb9059a180462b820b0caa1184259899f072a2d1c2c5893118c232d4439420b848a2c944a4856d08de279c30d8633197218040b882cd001e082c2458a690e8a15bc2af889b003e046c0d78be103860e546b1893118c2315c65a8873130e24243aa87170a7a250e25c87d690e726c4152c7550e2e0a92122c56d0c3615bc50b8a13048a096c43989490c6632e2439c46f0ade186c2b68a17011e0244439845d04b624dc02e8943155232e400d494387de0e0c0d68b73001213545b88023128521ce53e836910e6002425683ef00462dc45b9834c848b15b450b856f1426023c1228be114fa005c256805f126d0916237856f14de287c2b68a17142602441bb861b0abe12cc4cf84d5004628bc22084ad0c5e0e345a487eb12523184122875f0ede1db43b8860d0c0e230a122ccb5048a28aa518c60704e928be047800f00be005c00a838d16920904003817f03860aac3014a2b99961e543d9863d144b27bc5284a1f94c612945234a1788de2a2c32a4a1388de2814506c021023621cc5f04a059776024c2208005095a0e324f3c443180200d400289e38caa334423049cd80e6185c2358af08cdf11d4337459b8b362d924ddc177003509c60ab8270824b126c09249b38f8e12643ea499d84b60b5c02d847516fa18840dd81bf055e267405c49ad89fe15b411549a995aa06845f2856d014e2fa24cecd770081265639a83cc8dc3046c26b469387da12c2348c60106e9191e210841f0f9912f602e82dd08ea2f4405c4397891a2914370419584ba0a2459a805d0422006a00ec1950d221a4c323801d085212f41cb844c931313e42cf83551312103c2a485d5168e32fa4c4c4f90b1616341b78b4718f215ac2988c170d81168627c85a10a6205dc0b781ef07ca006a4c3c4a509721eba4bacd7d17e1230e27585971856230a4b8c1770a59259e2b58aa092af13dc60b493999263372497c36f07512466069809e820304043ce4911990a2442489cce31885052e0a581a892231e34528876691bf1c6446f490b8a061cea483c0e3174524160268c1291ff08ec2cc85dc9167096c45948fd8342301a459c085116508e62cc82390bb923be094876491d3275c1ab48e58a06066c38d41658c3205921c5c4ff0ada0e2a46dc76d0f02330c37b48d180720022466c4f70c050f7e6a08aa917950f6e1ef83db09b923064a28634917729ac24748b3859e0ac2455c011015d05b627e816d0a59224e427801b0c6a083c2964891930e2c146c489a890ff1e6c39b877890f713dc2adc387185a2cb4301419f833e156a432c12706a50c6e12e83910636080c184485986de240a41ac5010c05207e1328822900706845f447f1858e1d723f2c475076d1b9e09580f1179d1a3e002800704da266233dc025172a200a337c04f088515e623a8b3f00b60b746ae847505ba1f940d6862089c729bc2c78a6f0a3e164a245c2db1a8d121e28f81ac8717173458f42a3905e280c0bc8019071508ae0d082d5172e255a0ecc73506de1bb20dac00b103e06b20a9c8650e7503ce3d687ab187a1e645748762808303cc095400d801600340da85010a0613fc02080d3023a101a020c00b036a00340208547152207640a984cd144a2d7a0a9c00b036a010454881d9001a266c63f81b50c02002c27f84f715220354281800d1336035c19584970ada151c5da861b0566020434789f502a61d94023878a83b3) (ReplayFast.packedGroup 6 0x1c445a58d3b093e28420cac0610006097418f8857006e28f457f4149938a009c12e82e303c605241688289032a2a620a4cc290c8e05243b587c514521e820f1c0050006097402a88eb05122bfc16d82d10c3a00641088203063611043cc80bb019e125c1a780230796163c0f186230c1e2e243a9875b0de6196c1ac877f084e11fa1acc98d17be1db20f1c7710fb21e9c235842711f10656614864704ba0b8c0a4876b0f8a1f5c51487a105a20ab45f6828705122dd435041498c1e189457987550ea61d643ad86ef0de61c1432d844d089e01a40a2876712d21f245ef879d17da1dea0a2cb17093212d4260847f08fa0fe406183630d061b541cf4061837e097418f81e316e605140ca814905120184075885d06121604301431d89a231ea149c17b138a30a414987c50f3a25a431285b713e50a4e14987a10f461264579860509c90a4e514876d0ed618145b584e90c4a2af42db829313e505ee0bd876e829306540a2800d03c62dcc12e831f05b60b440a48cdd002e005418e860282f71f443e48a290f49052612e831f04222dd40bd8b3d06121e641ac80070292045400b885d069e164c01183ca832b06540f18b730b56167c18f8145037e03ac30f800709fa2e340b7861b105d065612e81e316e62bac2908602828b078c5b9831f028a213c2d4805d032a2bac30e8529088d051624581e316e617640a28b73043e16b43f0c3ef087d087e43987f8828b087c0df825d063e187430c8287032a003c0a28b750b4a07c411381ca8bb3122c0f18b73037e097418f8b3d06120cac08a87e10512065455985a507ce0fbc2468b2514d212cc4cd84d70c320d3c687840d0ea2180c0048a991206139c0c1894d196a17643aa87170f7e1ef42b0853e8fc30974184861d0c7b10fc22083ef0fc1122e0f18b7304ba0c7c00c8015040e16ac0ca83590c3a29a45a4860283c706fc12e831f0c5e18fc5e9863d1292122c0f3820303c60a1c4fc800905a2186c29986030a02067231ec939028a080c00488a30c7a13ec30148a38012018400d828915fe0fb430d8dce8c7f1294006463d802a03e457f41bf84ba0c7c16e8289009a0a1c590800d00ae0d640a280090406006c0df863d138a253c31f801f03e21fe41df85050b1616bc45186370bda189444748a38eaa1b9412e831f05ba0a2402b8b21001a01341ac8287028a080c0df863f003e07c43fc80090a0a006c5b983ed00420efc2c585d5108e186429584970c7a191c4e280431145211e56a884716e918fe12e80d904aa0d3c47b463d84ba0b74144804d00ae2c8400684730012097430189c10a0a021c06c861e86b3097418f8a6c837f097418f82dd0512015c1438b21001a013453c82030036051400481bf138a29c41ac8b75066a07c428287f91ac20efc2c585af116623dc19585ed8c7e17b431e48b3960222cc06c4a7984ba0c7c59e8309068e03621acc25d063e0b74144804d00ae2c84006828706b203140b78177109e00245b984fb070a0f942958569129a109404280d911ee2b741958acd0b1529c616e831f1642003412e8287051201340df8647138a015c3aa86ef14e20d64062816f109e27d400484fb070a14ac2b4894d084a01a422787b894e31d5437282dd063e2c84006825d050e0a240df8647138a010c53c88a39146189453848a38f8a1f543e68467114529e618f82dd164200343dd82dd063e2c8453bc4990f6d06fe43c8041037e0042538c7530de61d54372825d063e0b741448043050e11fc05d830904aa23dc5ba8a710f6e1ef4302843294e30b7423289f510f206ec0df8b871aee0d3a536cbdb167906f643c8041170e06f40084a6b897226ba52cc80f0f7925de4bb87c6949718a453c4a478b3e13e452c456b8ad613dc2ac4a37841a09024b7c84f0b56167c191896e840308040e34a358ff218d2154c18d0c7219143aa85fb055127ce3078b91098a27ca514c0730bee2d7451448d5884223544464a2f802a079c5e04a2b88860fb449b4a1b84b62f22509c45b02361bb2502c78b085e1d940ee800d0f7627fe210849909721a6205cc46f05ba12f402d80b5158602e2020c2dd04b623cc4ff810f008126062b6825b17da2fdc11548af89ee21341c8cbb70ab10c76300831d07221f8418482550b0226020c2c7e7074a06842b584f70e3623f45af800904ca252c457818493f30fb41468c93087a12c24dec2d5132d170e1d985c30ae917261c384450b9214c24c3c9f90eb125e63d28c570b6e12e4312863692c727343b64901865623da032c859151e1cd4032473b8e7600d40a9445797ca123c249845708121b820edc88311b2076a40bc7550d5e1bbc4bc88168fe71f3c30287c28d671acc3ce81290d661e843f984991201256e25f88670e260562472c4c502b11e661848303022a2b7a323c7990c8e1f0a471c331196d1d1e3a387cc911f0cdc3d0487380ba11023ccc64712b50f86471876885070b7402088aa842f11dc423416984920c3c1f0413d91020cdc046c2830ea9020e049811b08b900e623780830c42034441c82b905aa023409e8169095a129431980390c0214042818b4908862e746598655074e13544c2893b0f32085a01cc46f0c0621cc0f084d5023611841d2838d088600e4600487388de2f8432a83a5007a0e34600479993921e6c2a8c6c30d6e1b1c3578611134e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c2cf85bb028214ac36dcdd50e6a1dda161c2c3025217ac2f185e50b662b64322875b0306196c5ef83570efa08d416d88368dab13dc0ba8967109e18c469746cf907a2fec45745998bce17942cc81d30aed1a6e02b869a8d7b013434dc2cf05111a162d589708b73060c1a744cb89721f12056c4cb015a0a3a265c17505b6003c55485a90bde2414265457f93760a1a292c4f90b2237543608bd7008a28fa28bc4ff0ad20d542dd859f006a2f5c295863518f2011452b44c18ada034221ac0691085108e2b4852487ef17ac2f485e505d2120c34486bc87b7178c2f381f287af001c28189e4873b13e4295852d1baa1b041c0c777081616321bec87b14050d3e38d855913ca31bc2bf43458ac216e46a185da80a3008402842938b1a164c1f383ca849f1a04440419f868a2b820c3c47505ba016c05a4145874e07845f04139899a133c22a867b033e009203ec7f717c900c6274837b06fa1c5c21086250c1a25642db85170ce618dc09c87530de61c7c543847d00620ff4325869b0db60ee42cb896d105a0afc0fb4049806a1e2a022c0350f1600d43db8a050f6e0114006849705be11cc4cb8ad5091600343dd84490c4a01243df860d052629ec696832b0dd6098c36a40499896108431287530de611f43aa87170c121ef43df84e90a2e2a5c33983fd06c6093c1ce4045801a18cc01a8497138a191c03e8c2907ae01143e287c313b21d9c47c8129069e1e72022c9c50fe6011434c8768808b189430482e30c1e0fdc3aa87530eb21b9437786f30e0a01140248941089a2a1c23e842307b605144e88381030e27a21fbc60f161a2bcc19583370d321b3c16a89910b6e1dba1ebcc290c8e1e343af87910f1e28a4094860f0f0e0d3e26f82630e021bfc37986b7159d01f601a878b00fa003424b82e30f6e27144fa87b90f7620d43cd424d86120c0c08a834e80fb01f416f800d0c8e125c131833507ee27d43db894d138a1ee43df860904c61eec57b843513d21d543ac8069049e093437286ef0e0a27541588941152a060c195842316d6000203ec00d0c8e125c03e8263066a1edc1eb83f785be26a21ebc9c505c625343df87b90f760e040bdc5b7161901f63db800d129e191c4e2862f092e0b8c03e87a10f3e1e9c1c0897902f615b427f85af0b1615541f28bac8703189423386dd0c121d543a987590dca1bbc379870512820114211809b950e11f454a83f680fb00343dd809b00fa0d863a9888c80fb0924304800d129e191c4e284970de60d8415d8625027a1bd4543847d11ba00bc082807d06ce04ec4fb436185c6003424b8647129e2714312883b08ce0124022860912821bcc12486f5150e11f41b083d707ee1c0c3578adb07010fde26084dd01860fdc34248358492182430b8625111a235436e813d0eaa1d4c369837b00ee1bbc4ef46cf8f421e1c3b084210d310e0637986090dea2a1c1b080c30d061b3c3258a9707011fce3c886990ed51e962208a3310f91e665ac871100111b562e886a19332002231fc51b0c0507b60f68d5a8c3f2fa400f867a8bb31184509845c8107020c230455783c21bb2290c5551afe08ba272cbfb0aba11b443044b58aae1c6c2e9449f939218da236c11d12690e7e27f802503b226da18fc8350011031e063849281df21441e384cd091a03bc3fc898a84071db42b3875c837f045c61284928377050c0d4419595e61c4c5c8418591fa06140d087e71052046415983a50e0d041e2b6810682f71e7c4a78b0c818b1dfc39c87d480c31f3c46587b0806b0c7c12e806100060014062803500aa0a2457f861d003205261c6844280a3008c1a74035818a065419581490a6a078c0308003037e097418f839f008603ac01a825502f6180c1018051069e00844c28b531821014618f81bf00c2078c0a480c5032a0cac1cf8035000603ac0bd80510ff22dcc24b825d0a6a0b4434e8d99050e06ec41c846508da122e25c87ba88db0a4c1fcc7590e0a0d6647784de852716dc2f6420384ba14d4101829305a21a746cc8287037611dc41c40c583c60184001825d06b2031443b817a818b078c1fc81490a6a25344e2831f04ba0314030803705120b4443b88d310961d5438b89270f350fe618f825d06b2078c03080030c0621dc0bd803b006e0a241efc61d183905ee12e831f0612187c00a83de8293078c0df825d063e180c0a4835909ee21dc3b787c90fae32d4094846d093212e431284df0e021bfc37986b7150e17b405d89008293052412e80610c06078c00181bf063e05ec1cf804301d6014418483df0c3e1fe427f8b730ede1f243ed87d7092e04a423684210c0a12e455b43df8032081c2588b72873f078c030800304ba0c7c57f8019002a12c41ef417b832a01840f1825d063e0154475846f00720d2c6728b75069e0c24011803b169d05260f18061037e097418f81490fa205ec0ca87cf0656080c02a883d051213fc16d82d10fa61df44a7898c84071f3431289c51852191c3e187f309320f8438186ff0dca1adc219863b0086253c168828882f7080c0304149829205ec1acc06104ba0c7c02a88eb051205dc30e831b929211020bdc31f04ba06fc0308149000605ec143828902ee03ac43b861e82f706fc0308149000a0b444ab817a840713dc41e414983c601840df831f032a0cac0a441e380c20014001800d0c7e) (q (ReplayFast.packedGroup 6 0x71e0e387f10ebd071e16482cb0ee506de02687c90c1a32520d1ca5114ba1d720cbcddd0d561e1a0a8c771198a1dba093ca050f6d024e01384f90b3e023c2b480930016049c30c815102d3167c27c8b47148e2a242c5415188ba118408d899f09aa10242c541278126023c27c80350c32262443b891b08ba11841308b1c8127023c2b4859f08de21dc0498b2513ce1d1401a85a0812715a427c8387142e00f4004826502a2024c2c8858d003e2a8a047c59f004e16ec047812708de188443b827b028e23445978a630739049e27c859f0a5616ec1aa8c79006a295a047c4f90b3e14ac2dd8387070a0dac1aa80350a49009e01c80270f6d01be3c5806f06f21daa037c8f10f75009e093802709f615bc068800f140a15bc0cb82db1435009e0b48027024e15bc01c806f1b4e15bc068812702d209e40138039001606bc0048023003e089c1d584d518fa307c0ee808e82d3049c62580270332002413388770072049c005891505aa009c0cc80090ba20cac1338877024e32d431c87590e0a00e4093800b0f7626f4232856f01a200e425c80e7815a1eda013c56f004e034416a800f03962fa411181a316be0022013c0e70012009c3cd40e7807215bc037c4fd1819009e2b780d1024e09e46ee806f011e24ec01c800b004e003c1aa87c101ce055c41781c709ce08d43c5862b009a05a43ec87630ede373418786150bfe0d420b4c129008e06dc0b487ae836f04a43158421093223c42e086e90c2a196c45387b281cf09cc07386a90be2185432c81b681cf18ac031893b009a08dc36382730d461aa432c8789065a244c07384f10f4219aa139c93b009a09ca11bc04d0dca1a9c3c48237065a216c3c542798ade03440078196811f00e43db406f8072049c005856f01a20134022803504f213f427c8009011e315c16687c905a61e343b3879d0f961f141248337111a027431484b911ba1d4c1868317063204f40c9871f0c6a01bc0fe85951355023e04789d486f323c43b242cd806a281213cc0390ade33fc6068008836f1dbc3eb8c050f29049e01c84f7024e33fc0db8a27001106de0938035007215bc02284f701a2001c1d28903125219840db84f70a2e167c1c283eb0a260fca0dbcd0f0ba6008448e412789ee15bc0688039024e213433087e71056003c1aa80831a1e118c4998b430011049e01c856f01a213dc1d2882f02ae05d40db83a7121a003c30f82b905aa0b3449d804d024e09ce11b88e10f1508de3b0875f04f21d8a093c7a90b5e1152073c62b0d4a1b1418780e70d521964351865d0d4e0134528827306a60b9c3b587d90ee208dc11d812703ae126437c84b706f1115635286c50d461adc3fa820a859b01343c687ab061e244442f892c836f00e427b856f074a20bc0ba8a2700120e9c06881830342154c0db899708aa0b343018cff007e318404f81dd05a6132c39947898f5e1eac3b188f10f1120ee12d826117f60e4241bc619072107f61d981fc906b1f5c21087c890271eec3fbc4210f6d1fce3bf84210ef51f663b384210ed511c622e846108e2046c5dd84428f5b238c3d687690f1e1e7c51288808f9b126446a47398f1a1dec3d587670e72217c52947a18f2210843c6477786621eba36ec79115e61e3a1e6c00b0926123c20483cd0a0224ca045c08b001118ae31587b50c5a1f62367c2db05111ace45584768d2715b43fb46678b2e159c464872b0d6e12e42f6463f953a1e2a302c33b0ccd14765b38b150d390e461c885548a370cc453589ef14e5100616c8d2e86bf32bc517840b0eed01363db8605009a1ef219ec987135d0b364b98516858708f41988a7281e712fc3c7404d809a204a041c4f705b605d44b381cd041a0d7a026c035009a0b0c2b4856f0106002c00882dd08e6010407982cd147e0cf434985a0867b015c51c42cd89f2167c471830d15520b341df8c1510ed0b362f585e30bca162c2c885af039e09143a986b905ce1ea2161c04d10f2003c16182d1067a05d4166832506bd0cf619e82c305a20134356897c867b247c161c04d050621e400782c3067a13dc34286cf06bf05d455f433d809a21e4007803506aa065c07942c3809a020c141803506aa0b6c07984f70d9d0a0e00384fd1bb1020e041861b1719020e30d804d010613ec28e8c13173a186460e40f391c603ca041c04d0ad215bc01a891b0c06098430c88e301e6262404140f38bc617946708468815b12641ac404d815a0b4412d804d0ade18fa026c0ad117a02b416880f316660a0c02b804d109e002427d86850a560e1400d428385a2096c64880110626214c057810f050503ce05682d10ade146c48d40ad806a238c2f185e505862cdc3aa86af015a15bc68c40ad8bca00d44718b370eaa1abc07982dd067a05d41db80ad06bd0cf62f18d18858703cc16e803509ee15a43428b3313ea1b544578395058612cc4e2880b1702255a161c5e90bc617944d382178eaa1bbc22687b881e700d43db85eb0bd2178c2f28c290586238c25f88670eaa1d643ad86ef0e0a196c2268a95162e0e5407984f70ad215640c1821711ba1d842008129128e23a210bc2b9042d03ce1618035185212fc2f485e511c6219c3aa86ef01e6002c359876485871e7c01a87ad067a1da461487b70bca0b0c0058b37138a1f343ac84990e0a0f82161c0350f5a0cf427b85690586) (ReplayFast.packedGroup 6 0x342b484f70b5614ac0b68603007e07841178369112d00fe01f8369078608ba01fc995001200fc24a4081824e017e074803b1016014c0058081064a017c3008ddb1521017e01d880b01020c94029800b01d21d44301883d182a03b461d805f08e62fec22e84850d21017e029800b0076202c04080ed064a032c006805f03c503b62b4868480bf014c01d880b01020c9400684ab0016180c60a849701d2032c02f828f01da0f0c4a789f511c6319c2b6822f072a1edc4ad87b881db253c4fa8043009a12cc4cd8d0f022e15b42aa839501da1eda08bc99b1a1e12cc4a789f5008601345bb87b70aba0e54076c5390f71017e029800b010200ec4058325107a180c06580e9095605c41408011157211cc55880e9007612a4029800b001a186402f892b058a125408586b28197096c45a86bd02d60c7a040c03b0956202c029800b001a020410880cb0ad213dc2d5852b112e0da411781e10785032e3db87c103b21ef42d984eb0bfa1e2a040c053001614d40068c67010206c426087c112761e2c3d488e3129e1e6c56c87550d5e2c6c3a986b90d4e01343db830f027223b417380cb026503a6029800d05be0b5c16e808184d6327201dc03b00a6002c00680ed103e03a4040801114aa180c2b681a100121a4c38d836f072d03a6076803b00a6002c00680810c06096c074408185ae180454880810562077415940e981da014c005881f001a29540748117033a017a074c0ed00a6002c40f8a550012180c01d821105ae00340da81670c32311c370848f01d22a6a108c2d7001611cc26080890fd206f44438011188e151452a40ed8076014c005800d01da1304108856909ee233443c84a1105e051c151421180a6003401d80ed001613040f140ed80a603b43db8139883e1ee2076c05301da319c00687c102721ef4065c8e3129e013427589d3019504e63cd82510f5103b601d8053001603b416f800d0daa13dc513860304da00fc249819d079903b64a780530016003402681e30ad213dc3d48a7505060e4441e895706de0e8c1cb40cb95b2322a01dc0530016049c1088b2b05b615b400680cb01da001460a803b001e11dc09c848f017600dc367830d11c608b43e08ad904d718443cd422d8ea61ae43d489530f350846029800b019603b40938005182a00ec106c05303e300340f1c8e30f7a1f043cd87790c22263201dc003001a0b440f1873b007615b422b883883c7214c34e81dd975221aa0edc2d515a9049e029812683b3183c3dc41bf832e1cca0cec3e7118103b606580530016003427b8a55107a180c01f8493091e0f3450880170845032e029800b019603b40ce8007152215a43018147105d06762b48a91022f0024522848d0aae07841d284d681db032c08b885d0c6a03b424941178196014c005800d12420c7c029800b0196003449088228197014c00580cb00be0ef400481170c6a00340ce89448197045c029800b0ad215b40658d41077a00240cecc151045045e029800b07ce017c2b685690b5a2174109861b1786032e029800d1b76077439c405f80be2164547899480cb0e94481405f8816174c6c7801f15220762029cc67094a017c0658a69164a2b4423a8619022e0ebc0ce86350b2a06fc42785ab00ba014c69584b31336343c0328cb51a1a1d4c38f87c1174e1efa0dfc4a500be032c5688117033a18d41f38a6908ea06fc52181db04e506fe0658a6908ea003c02f8619094a067431a8ad1022e0f9c2d682110c3a08340e68595075e2c9469d8b310ea222d40df894f11c619343a187c0833b032c5348475001e129402f8ad1022e187430c8b250c62035429981e31a76350413f83bd0c0600240a78823039214740ce41e3894a045c5218273128a076e3718d7081ab03dc10782850651032e02f84a51476306453189370176186430e80d50712032c4a681e31552076a0f1c4a51832032c4a680bb147618d4294828f03b71e2c3d48cb50d7d035602f84a5183229bc522848d1122129402f8a3b14c629bc2468937148a135c62084b3183211d457c861d0c3202ec1bb8c6703c2139c300851f16920ac431a830d128a304c0ab80d50f6a1f4c3b881db0f4d0356471846518ce1a3c3a986b901aa01843d885f50f4503563a986b90eaa1c3c2cb85150bd60ba43d440cb894a0e1c1c484f713ca224c301814d0196002202fc7c103c61294116846f08ea035456888bb1486266c37184d7175209ac02f8b1304e600541838c2d03e109ae252800304d509ce02f8b131b110356116861908de12940f18c6706ee306406680d501a609cc537848d0966266c26b8d0f081a09ec68687550e1e09e213dccfb1206002213cc2a90f1508b625281e318ce10fc531837718320334521827304f21e2c13d822d007229bc24684b31a1a1d5438782a98f7a181c2cb86b50f7d08b662b864d0c0e165c1168a9f066e1ad4436846884f70b5c49484870c4109e6252843f1832033413980d30256298c0f18a4301aa16cc6338cfb19020024259850104a60da449485950aae157c30d856d002202dc03482790ee618fc3c9427984f21dd409ec611027909e62d9823d153a25b430887a284e70e244278bd8837f00242808ad10a420dbc0df426b81aa09ac38886e31336135c5d480d6846f063430a85b7104d088e30a85350ee628b419b82a883971e5c3c886670f25))) (q (ReplayFast.packedGroup 6 0x63431b87550d5e1bbc38b853f0a8617e42fd87b9031a06743b2844b053113960bd875e857b05ec3b2403188ce00c20afc15f057902561598095055d135e1ce8460899f05cc4a444cd89321f0a253c01f0042129c12644c78dbe0ee2122c17f001a0912166c8310cbe1632148c263135906ee0088080822311d450488f302221b9a0a0c1bb09fe167c29585bb006a050436d41bb8b3e16ec27f83810d82163440085cd059a0a440dd42cd89fe0b32140c4ff074a157422e828108c10aa62b782a8896f0f24522826a882f0f2459743c786ee111a1c7c4e90f9d078643e844481d30784074428b8c42110415c897a82e305c412d828b1332002213bc417096e1372036c12500da0e3a07dca4509ae1232063c0fb01ee031c1e48c888417013c221417989f209dc4ba81790c06051c4688a6282f311bc27c8475001e1ea413b8dd507820f1c4ba861d0c32129469c8d870c06224c31a84b31336091c3838147159600542c681790b5e187c0c1819711c617b4313875b04ce196c10544c595a6124c6b2842282ff18dc31c817f111d0e0627c85bb0b3e1b0429583810b2106ce3ac87050eaa1bbc372894108ce2a540d944c392920c8413181e7133224a41848507006e110a25ec4ff123512ee27b85b889570e1c0864253888210fc02c87f904a50a2602d8288829311bc5f0846102360522254c04f0881000e08a8002894f27ec18141dd83ba2c8a112c2091132089440144958f9e181c3c743eb83b60fac0d0820908ee180405388be890f0b5c0934209951a0fac0d082d511321804157820915d9050e29781431405121630085030a02002448543ab88de24dc1d5844288b7296c53544578a8a32a208bc7bb0f821de43de87b914b21e6c3c58427022d02c623a86e7009e02c208bc4eb0c2e045a084c0710211020616e8475097a02021a2c34519c911561318999125229343cc8ad300aa124c37180251752248a1a0c569068110c60da8153074a1bf21cbc4ff0c06305406583c9074a06d43484185830a0e5a211c42304aa123c24984090049108e069881a864b188c2d98b3a85130c940bb885508860a241c38c14864b0a2c14786010b923052146c949064a0a32142c05d064e1114294838705090a9e27e82a6851b12bc4a4884f02ee108c1468601182a0e1c2984423929205dc257884f087a14c43fe82a6803300642d48b8e881b184453a440b8c4a088e3ca87730aca088a0a4cbbb1b2e0522203c0f7060d088e3ca878703d2088a11bc7950ee61e1c0f48236846308c465143eb8ada21a21f3c4ff12510f3621384c700e2113a1e1c6d715c90ef619d84c287570fb45a442d188de0b5c16889e6874f183c4bf439f91b2222a1cec39d0226000a1cecccd022603621cbc98100a5061616a818482a713fc0a9409980be02621bcc2d100be11d402d8011016a12f447a808502550ca6168825b034a0ca21a2c25b103e180c280800886530abc34e80958232025218fc4d300110bae23a8b6c859b023c1a7404188e60102165c9e7070e0b162288a16841b16dc2b2820c8553286c6488b33054f13ec004417b8bee220c23584bf102d00c625c8499084215840bd87550dca00c421841ad9baa09da093c4750c41035623a80b90076049c2528a6914c628643fc80d5035a16ec53742a38af2002a148c70710ed08361638249066e063410682670d6217cc46f4285982a0a32141c567047a22a407189070cda166c2f0428182362fca13dc6151279012e303804a84f30a442a8404181d6010208bc607022d09ce30485c0833b11240ce427188ce256a136c4e9068909ae003839e84cf184432242618e0e323a12fc61518c5093e3088bc4845b1844277417b8c1a05ea108c4f10b85083630a881483ef183c47240cf819e101a0f8c5610b39067e12d869a81b7183c586405584c6067a004c055001103260648008819f033c004404f809e002201ec03d001100de01b8008800b001406d40d9800a0362001c00301b10256001809483c71d7452e876283bf18dc4d78c5283bb1f442b2877c812f2d0c04b419d984e1e6c227807380e61d920c3c83d0d4105fe26283370f3d05ae3d987d70f061dbc11e851a82a72954175410d965e21da044c6350a660c34138404181120b5c00886ad0082311a05cc059094e110204cc05b05ba11d400884bd11ea061c08681530172026439e826107122ab46e4828a82a7061c16e847511ea04343378ae3013104e6312824e82670c9c3a6412788ea00ec2528a6300b228d208bc24902be288a076c08f007503ae16b8473140e1fa41d380eb023a03b430082a681d7174407540ed88e61fa41d38a07023a0a9c414826504ce1392075cbfb08b6252a074c11d03bd027e36686d10d2e19b4321801303ee12ec2168a488103016c55c403f8ada0b5401f405f88ea0b7c56a40538ada0b5440f800f007f2a3444c820902fd00ee029803b1016017c0408325007e05c416d8c37051e09845f5403f80a600fc040805f0016003404f81e305a2096c40f81530c06151c5da409f80be014c040809f117a00fc10640cb84be20ea04fc053013e00fc0f8409f8196014c01f808100be002c00682d104b6339440f81530ba203ac0028c41013d032e029803f0102017c005800d099e133401281e305a2069c5da825b103e054a01fc03b095212ac40580530016) (q (ReplayFast.packedGroup 6 0x13401e806102e60ebc23a8127057206bc0e080a3095a12944a481ef097201fc30181450bb20e941c6820b015205340f280ec8147013423a8b25088218d40518461074a013c1c6882304d225120e0c04d08ea18bc5928441161e028c1d28460835f013423a81270572017c01e806102e6023c1d78495097e01fc0d781e10382082431787490ff10826047803d02e6018402681270572125425f807f0c06017c0d783af03c207040f784d10bd2178c2f2858b197e16442d78b77004a2b2c0bf85590c6a1d543a987570eb60e5424b89490dde1bcc398865b08fe32bc22980c50176238c1a48069023e048427085d706ad0706026805f0bca045a062cd9f0bba181c661407f809a017c23a80fd0bd2178c2f286010a06140427f804f02fa00ec67c84410eaa1d4c24b89490c6618bc35386af0de603143d4832f03de11fc05d81c100fe32220f7c7910c0e1f52062c5e90bca22940348c89017611fc062879080c3013403082dd024d0186030803d03de180c06581730407145c3cd41ef809a140c2808485001207bc256838d0c3a110a0f7c04d0c3a11020d7c0230c062ddc38d411d806a0134252803b091a078427f84d31371018601a83af009a00e408e81ef00c2129401d848d09fe26e2030c2db009a003c0f7802317d20fd401a817311c620e423280390f5200f42f485e30bca27140d789cb00c216bc2e5854f0ea6180c35c86f30e3e30543dd87c106b61ee4524882d00ea06520f7c04d001e20e423282db007200d40b9803d011e0ebc2f485e303c227140d789cb00c2187c3aa854f0aa61c3c3018c150d220ddc1c1843b08722aa46a0828f0b2a14420f0c4a501f506be47184650f5217a42f185e5138a272c03087550ea61bbc35c86f30e3e1eec52487b9032a11341ca83fd06c6155427f886f0f8201d44164173807a01342438173006a0d145f78bed001e3104118820882e700f410940fd8f46181c3c340b18faa258c3d1403d809a13dc07e838719ae0e24301817308ea00f43a48892807b01343f2801108ea0e1c27b84af129210f4317816d007a0e440588ae5004231ba0b9c04d09ee03f41c38cd7075e01740d784af129210e442786210a5a05cc17041af809a13dc07e838719ae0ebc02e81af037f00e41708848835f0ebc02e804d09ee03f41c38cd710f6180c15389e5030605340df859f0bca06ba0dfc04d0712224c00a82a700ba17940f781af938a06fa07ec3af054e13dc02685e90bc617942958459109e167c4a4886f164a180c3a280fd08ca19dc1ca89c5042e18da0a3c7310de103f6026852b08b214bc4278949028e078202ec05d0099023e10183af009a023c02ec28d01fa01720ccc4f7118a1504401408f83321ea40268203011e1f9401c83af0bc60a9c4e282a1135d0666026855f0406023c3f2800f00720ebc2f185e5054e271417b886f035e18dc19a82d504c626f43aa8be90d4e1e2c0cc860309f608040a080898c6a2f5c1c484450086022416487648403098c42785ab0c6225bc0648adc835f0ebc2af8203009a023c15387e5001e0a140268c2d035e213c31787a4835f30b402682ed035e10fc2678532835f13dc30083890a462f5c31a8949065e06bc100824c865f32c46aa42ed85da013217bc04d09f2167c176c55b0a550a9e02684a500762914249887705ee28fa142c55f0406023c0268039138a0a9c3ad865b0eb21c143f28285053d0a9e02685e30bca34b467c84f70b3e21ec295429f8f0e13943c74285809a00e44e28203009a11943f2832f0ec905064a484390cf9023e026855f0406178c2f2808f11a61e2c27b814110de00ec1428849069e27140a186370eb6196c43d81e38f520cc452981e2850b13dc02682e1050a11bc1a7829f0c050a1627b804d044b22141c38cd6811f01342af82030bd6179424381270572023c22488d309ee12fc1a7818311ba1e6a047c78b009a023c2af84870f3503b625a89a50ca9023e3dc8779047a157c0268337024e0ae410185eb0bc6179404780ed10de1f043dd892504ce1d6c0c4865b0a2a22a41a8831703f9080e10182138f7a181c3c54203809a080c01c88948407157c02687bd040611d42b08895001e0b6c3b287b90f7e05ec112879a84071ef42af8621107221c416e82850426080a142c5670ef9084e2b3817b0ee9066e36c87ec82ef223446c8ac6823b066c1eb40fd809a0a3407e4075876217a42cc82bf08f601d207ec84f050a013206bc05901f901d62f585e50cca0cfc17681d503ae19b403a864280bb01346a08389009a0a34222805d054e14c40bb816f003600241f986770806106a069c4f10c4616dc30683fb0c6e1d543a987170e3e14f41fe89aa819f098c0678024818f00ec06384050792141452284a303ce32bc1098ac4819f0d1c06b40a98152028c22140c781a6031c252848e818f033c597811d0236264c0638a44819f2cbc0108919023a034c1858d01019d031e0698305154a0f0467a80c700350ace30682b30562060c22540138026131a13bc9c51a5a1d5437786470f72013433987590e0a27d43db844d0f76126413b878b0eaa1b944e786d28a37113c23383370201145e15e87b88a2b0c6443245138f1e109c3c8438f871e1f42225c32b08950a660d888d30b6e0a62205c40b0f2108363ed8781041a1e4a277c4e91579112e3208b688533) (ReplayFast.packedGroup 6 0x1d422883de824b15a427b822b10d21f9c0d08263081e0ad41aa8488823b1a44597411b988a2aac3e940fd94921b2c09240c583aa074c0fe40bd896612444e24095847e285a047c9a31416229203fc265012901ee237817b137a01d427d83871236279a03ac70708a21092036c3ed00c329f40a4405d88ea0b74144401380ba004c109805b809a00f623a81bb0067016c59f40138026018402e804d00660cac2b9803d19aa0cec19c833701fa098c4c1894908aa07bc25c87bd011e179c2f185e50c0e1e5451686370eaa1d5c38b87310a7a28541fe836303360ee2030c03519a9004e2f1803300c20ebc01e87bf0b6e023c2f385e50c721d5438b853d072a14fc0c1875b0cb61bbc357805d00f6004c01a804d0bd2129403f81e1091a119462084b30f722d9c0ce4013807a017401980610bc617943df85b70c721d54357875b0cb6023c2f387170a7a0e5403d836307fa1d5c39887530de600d43d485730bd22714036876b0eda01d45248a150622004a036c03300c200f402e85e30bca1efc2db86390eaa1abc3ad865b011e179c38b853d072a01ec4e2853f03061bbc01a87a90bd201b43dc846b017a1eec21a89f2817b11ac0ce406d8bc617942db86390eb6196c5ef8129011e179c3aa87170a7a0d8c1fe87590e0a1d5c39887810efe1df450a807508d60424188806d13e501ee02680350f5217ac2f1803908de11846cc80690e96093c62a8dc680eb023c2f585e70bc617943aa87530e2e1ae429f853d05ce0ba41fe8363043604dc06080bf0fdd018602e821280670134019803900c206ec02e804d0066018401a8039007600f4047886f0bc6179403a87190eae18dc31c84b90eed01d62f1816b0f520134237886f0bce14f429f83950306117423084b3023601a44d784d50eaa31043578b671b1a238c3a58c5f131a371a030c04d00ba00cc01c803b10de00f404785e30bca04740f783b3076212e453d87550eae1c5c3988061023a05342f185e514f61d5c39882390eb6196c0628dbf0b2e1f6c119876d11b6062c5ef83190c09018608e804d08de00e443785e70bc603142cb87db18be210429e4033807621bc02e803d0f7a181c3c580350f52203c04785e5138a34343aa87bd0eae1cc450a87530e3e1bcc35c86ef0eb217ac2f485e70bc61eec3e085dd0bb60ed41d98a4911fe15dc33289d7057e1ee40eb8643017e136403a842b0065017601e808f075e179402e82a702d22714030818f10de01ec68687550eae1abc39880bd0b2a1e2c3dd87c1076a0ecc46487b90f7e1de445089bd0f3502f62f2806102d200f41d782a7009a27140c78d0d0eb6196c3ab87310eaa1c5c02e8635092e12b44a481f5031a05b42f2803d138a34343a986f30eaa1c5c35785cf10de134404783af009a17a42f3878b083a1ee43dd87bf0f82171c2d1815d08fe22841ca80bb017a1e6c33b84130f521c1c0d6c255019d06362b7861b0f1600f4437808f075e01342f385e30f7e14f429f8779072a060c0c682c7047a062c33b879b0bbe1ca4157832b120d063e153804d138a01742f185e509f2167c51f8ce70b1616440d684af129200842d7840f03ce15bc30c861b025618dc33b87a900221d6c66b83310cb6088c5a081a280c305a41d782a700c2186403d859f035901ee026847508ca271401e808f0bce178c2f2886f1a1a1d543ab87590dde1c5c39887050f761efc3dc87c1076a0ecc1d88b9111fe1d941e6806c80c30ebc3188061031e05a41d782a7138a017401e808f0f1621bc2b7830d0bce178c2f2861b1a1a1d543ad87170cb61efc29f8779030606341638a5f047a1e6c3d48351065601ea0c7c63102d20ebc153804d138a017401e85e50c6606b4686878b031e1d6c4de84870cb6078c49f8bd6831f17940b483af054e271401e85e31a5a1d5438b805d011e063c10141ad89f232fc2c885bb05ee2c0a0c7c3b707021e6c12f87be82d3013401e83af00ba063c0d6846f00720a9c04785e70bc617940b48a47164a110c3a2886f1292213c3fe804f09f619dc1d086030a620e5425086c1041e06bc32a8087073a0094412832b054a11a20d7cac509a905a6026803d075e01740c781ad08de00e42f185e5070e285c03486d7104209a43d4816908ba12cc0ef87550d5e1e6c0f48bc682d3179411185e302d221bc5ad41ad88de279c0df8ce9142e283444d418f809a3134237803900220444165417b82f60e1c168417b85a23134162406189f232fc0308590817b0ec41da808f0bce178c05f89e1017a07f42e2818e80b7016c4a4863301d905ce28f8444828f167c0d640619596180a01ec061007a15a4109411d8f2e181c3ee4061807a186403040ed85b23022040c009088101fe02684a51431018601e856d0022013407680810ad212140a38345075e047401a88e30f3617ac2f1874b0bca27144d387550d5e0a5c3a387a90ea61bcc03083d90b2a09bc21785e90c06305403f85490d220e0c5548d41092e252421e847f03ea0a3c05e86511baa182c2cb8aba80ff16542c58a5880c300440268081075e01fc03085af0df6162c4a4821e80c301843cd4147809a0d143018c0b08e103b630d803c80ff1e6c43780618eca1ee43dd87bd0ef227340a38954807b013401e817300c201fc076414d8f02181c3b940ed837e02a624a80fd053e181c0bd876c80ff)))) (q (q (ReplayFast.packedGroup 6 0x1d543a987170de6046c0c187b9084e034c24b8633095a11fc1e8841d0176104c0d6409f84c6208404f40d390de1e2c68687550e2e1d6c32d87570e62234c08d87bf01a61de416b82c7047a062c15787c10bbe0cac11c890681a706ec3bc8595047a18d43b2830d0ded027e67d814700de098c08987bb013e00e416a84d100fe121c2af8a4d00de2964001409f828e01bc1318113006a1eec09884b9013e1f6c06987828263055440c88330301034e437863f0fbd027e0a380350f76189430681ed029e20640aa820b0ea61c343ab87310e3e1bcc331813100de10bc0e58773029a1e042db81f10f0a165c59d80d304be027c46141558a0e05520a7c7530e3e01bc1318113006a18d40a785a70a0e06040aa420b84c60c8c179839d056d07b63758a7a8397051c01a81cb0a0e07b440c8154839700d43dd862504c621bc53d87530eb61c7c32d814f061a082c185832b13da072a105c2631a01053e498806f04c6044c31a885d0415051e131814f0c05046e4a688d302361efa050c7bb0c4a0982037c7b700de02844378c67006a00343dd804d0932085c4e2894d0c6e1efc3dc8031028d033e010801f019d085e050800d0511028603780a107ce0034108c7bb02bb01343dc87bd0f6e00c43df40d1842e2bca037c06f01a20a144948c2d02b907de21084b90f161a643b240758a0a1604064830880df01d40688041006a00343dd8c6703ee312c25c8a7b0eaa1b9403787b683ef21bc01a80d1001a07da03ac92901a2098c40882190c3a01d20fbc289118d01d6052850500e9034600682d5066a00d4022821103ee0a4430c823b004e03440078295146a18d400a8a3716c10a561908b0716c108ee0228211001a27140fb82910c3200d419a82d504c611dc14a82b10476167c27c8a610a550a5613180a717d20ab44c1824106262d82148c211001a07dc16a8263132e08644e289f5047601a43dd87bf051b18942db826193e61ee211dc2d5117e0ac40c1832b0f7a2dac3df421992520294282845119a60982108c2d5001a1eec131829103de076c40e8be508ca0cac034819505121f0a0fbc04d0f76189401a81f70a16009c4e2894d1a1a1edc3dd86250932051a000c399000107de02687bb0c4a12e40fb87c70f961f244bb856112be1834487896d11861d543a98757043208ec38786f30e3e1cc45b7821083ef1eec25c886f006a18943df860d0c6e1d5437281f700de1ef42398168851300d43dd81f701d61e2c3b284b90f76108424c869883ef21bc01a82e3085e01343dd84210c4a27144fa87b913e6183c06d87550ea6078c37286ef0de607dc24c814719b611fc23e837b13a21e2a142c2631199048e091833b06a5082e4378c670076098c31a85950416073c2bb87c08417082c18142658c060db4107c43f05d611120c6c03b138a25346338a7b0ea61c7c37984d10b9e21bc13184970c6612bc25681130c0614241b88373031a095463d80ce831b1eec05d80d908fe129c21381cf0fa620b43e740038c4a11e401a80030c6a0c8c0c6820f0511063631a832317ae0c844378263006a1d4c3ab82690e3e1cc401c83350f82176c4e28b07082a063402f8931129a1ef43c585750c0e230c1d7837707e5063616a800f00a62d844a682650f7a1e2c30c8607078e230a001c86f04c6189423c803510ba0a344e282890ea609a438f87c10006014c4a687bd0f16181c46183770509000e14689c50c6221744378263006a017c23a8931129a1ef43c5857707fe181c46181cf068e0ddc184844700060632144c479138a21bc31280db1a1a370402f8288851b2c944948b4907062c3a144c86f138a34340298dc0850b21bc134805304ca1112134c7570e6206ea132cb8516da22da12fc5b51385093e18c8274805b275c2ee4029805a00a20cfc2cf04b62aa40cf857e849b13cc29d86430bb6106433242338c5e08ca11fc635046721d4118c1e71291044e257811282ab09a40aa40cd894a033459784c484572f7c17289fc819b12940668631115900ce23a8032844f28cc220843f009e01641c484fd112508464d58211013f0ed404f417595421f8c1f78175109e2aa4200419383260ccc14a4221929a05ac62b421f80161d9c3ce84cb16fd085e38983a6841f24dc5048a850ca907e639a892e805300a414b41cd859a162c51b81cc82df05bc0fc8b27008610da105c003061108263cd87bf0ef232343e040b181621f3a0f7c0eb0309051e3dc81b30f15038600584f7001a051a015c02b01c2030a0a3c59f028e31e41a041d38e3a19ac2ba857704ae0ed41d881d30ffd07962d7888910dd078e3a986f30eaa1b9424e843301c211fa0c4c5bf0312099a0f0c39f114905a650387e909660e5446b863682870d3c0a1838702d1075e1e5858e83ab18542b084e90dea19a434f86750cae1c54396872304320d74344896104da23fc04f414b844e052a0e4ccfb09ee15a41be41c180260f6a0bcc59f02f106ee4648778819b129451a80cd154e105c211419d8b6e250a0cdc3a112b9063e257820b022712b44a484a517ae2bf4397410b8216044c05b418d81b200da04fc6290b6226ac34a8a150bba027c1bf417b8c220ef44f788a8807f207c01f4095964a025449b416b88e626f40088111008105a627b8cd6810705d42b782db039207341108083160e22d40ff415d89f6) (q (ReplayFast.packedGroup 6 0x2e4043841109a9025604a80a500a2013c04f801b00aa031c06680cf965e239c65440cd813e006c1c189491649031e01b89990a0a0efc68340bd8c022cbc1b58cae813f013c23780950642079c18183070c022cbc657880106de135a04ac46f00a2013c2be8951060e1fe402cc015162218f2028c00300a2079c04a8601165e027c23780bd018e006c3a2838706d2052402c894914c9031e1f887e0817b162c3f583bf0e8a006a04fc051012a0bd4027823f00a2025418082f5165e1804027880700f607ac001809f004a02f41b482330ff2134422280c701e2025c08f40bd812a2cbc02885830cee03340f386910706006c1bb81eb013e00942ca830105ea0974300804f100e01ec3dd80030f3608cc05e894f09a218940638097001e047c078844108ca187430c81cd144208343318d2d0eaa1c3c377850d0d6a17e466340cd80a2025417a8b2f04ba013c00182330152031e23a8252813f027c04a8b2f00a2079c063836912921112063c0510b060254597804f100e01ec34883830639027e0288583012a0c0417a8b2f04ba1804027880700f61eec0f581e70006010c119859f0ff2169412080bd09a2253c1668059015231ec312879b072a0da41d1800f087e35a469684650c3a1d540e186ef0cc60e9c3c787d10f9e1df41c7815e812b013c403860309fe000c0638999011201440668095075a11045ce887d10ee10fc5a483e9013e162403d81eb09a204bc209811f0049033602788071332031c044809f060a0144001860309fe35a42c484e710ee01ec3dd81eb0f3611bc613800f006a02a45838831017a187431281c31a5a102c3aa82490ce6109c3dc40c784620142050c4270d0e113a04fc05103ce2524301805105f2160431a407b83d6079c063868b0946009420486e318ca0c044cc4051809e201c028807b133200dc185407b80f60144027860104ba2cbc2c9836b087e11d45b68a43080d01ee0278b11013e1fe45eb887480a301ec028809f87e20f942c74051809e01ec588805080f7111425584e280a32f04027801b0c02260a027c003009e0bf417f8115133202945698037019221dc56f806f0ff212b402881d680df138c222404f814a013c001806f1332141417d807b06962b7c2c9836f078a13545f0407b80de266417d82ef048e141401a804f0f760cac001879b05c62714028894f0c4a18ec3a987570eb61bcc398865b00f6027c24b862f129231642c6859106be00942d785d5075e0dbc07f834108fa1204213842d0a261f3c15d81770a2a060c06185590cfe157c2b6859b0375027e001879b146a035c28b407b821e1b9c23a812c80df00d4027832b165e32a40378589061201ec1868ca909fe04343dd80030f362f5c31983e30112189459b8445032e02a43aa8043053e1a9c50e407b965e32a4037858906122f5c31983e3164901be0378ca9165e000c0288bab129201ec0128119172621f43fc8a3505e2163a03dc22904aa20242c7406f995213fc0018cbb15bd01562378a2a809f0294066400380de000c02784a508a9013e01d80038f7601bc1318625006a027c301807b00aa0f9c280886f01a6014c6e0804f011202844f98069019e290c001863506120c141038adc800701ec01a806f00aa014c027809f04c6180c28087bb07ce21bc0698dc10112071c06d875b0cb61344186856311b622542cb8002819f01bc131860308821114644851f0c3a18d417982b0811311d4254405380be014a027c06f095e125c06989c500f601541f3886f04c6027c3018501006a1eec3128dc1084e036c3a986f308fe02ec067812b01120b5c698804f08ea02ca044c03500f601bc02a83e710de034c6e0894903ea125c3dd82e301420222069c06f04c6027c30180550a020f9c23780d2814300d403d806f00aa0f9c43780530142098c04f86030a0211942358dc101a7114432a8461040a293a050c75d0ee218fc3b640898972109c31280db0eb21a2423e847f0e0a27cc26f84dd01be040c1ea867f0cc9015603d809f0f7618940378263011211942378475138a034c02a84970c6625240f3898306120cac05d8b370ea61d64379870508fe109c1f0405580de098c04f807b011211bc06989990c06015451a863510fa05ca02ac06f011211bc04f807b04c6034c4cc83ad0c32187423a800f09a211945eb8113084a01a457c808b173a028402a8025088a16bc1dd83e90825044e01a83350529034e03782630c0600d4284818d04ca0c8c6c4408980f601bc131809f0c06022401c80d30a12063460140d380de022401c894d013e01ec13186030f7618944cc81130882013c0694113895a2d2426140d380de098c4cc82d50c42157c19a80390c06139c01a8441087e21f45ce8a3503562754186832b05e2060c59b84e30eaa16bc38b853f0f161f444f8876e8113027c03d806f006a1eec312826302fa15c424381c701a626640448219129211040218a4310fa2e7402a8a3503560c341958b370eaa1d6c353865b0f16236c467877d13e21d72069c06f04c6180c01a850906da279c0c6843e81130c842d381e7042a0cbc121407b84c601bc04f88770c0613ec27b80350f76189403d89c50f16034c68682d5066a1f944cb856f0eaa08040a086a7011101ee0b5807a81a701bc131809f0c0613dc43b85cf10de13ec01a87bb0c4a271426883ad1a1a) (ReplayFast.packedGroup 6 0x18d44378dbf0f76125c25c86110c6e1d4c37980511b82109c01540518046013c01285950c6a12b42578037000611bc67d80510886016430d806d00222ae202cc46f08860eac1c68369072101460118cfb08de009402785950c6a12b400f803b006a000c21e8051165e063c02c81be80a314041d283cf08b900960118bd7095a009430c8051164a015467d838300b3115c6594051806e009400f80510abe000c633803b006a045a012c01f009e01442ca802317ae12b4001879b0c22319c437803b0f7600dc01a84b90c6e1d6c32d87550d4e36fc1868059004a049c15c833706a2330c11e85970f0901663cd824908de21240df80a305150146027859500460d041c48bd6809f013c0118035006e0722015c47d002600aa027c04f0f76007c01d404f80061e6c308801f10de00dc6338895097209a431b4037806a00da022c46f00aa018422140378046017c00181970ada007c633879b007600e4437894f02fe1d54357829f04922b1c0c1802509ee301c2b5871b001e31bc30f861d11090096001879b032e007c437803b129e319c0bf87550d5e0a7c1248ac70eb6196c3a9871f0dde1a9c3dd80a90162009421389cd0ce613ac3b8402584921f4c3b4882d064a0cdc0fd85150686086c0fe40238f6e000c3cd8611006a00343dd8421009a0b8c24c84b9009d007e01b800d0f76008c31280030f36184401280a5003e00d402c80670c6a011403a875500f632a40438ac900a1021e00680350d5e1eec31280030f360b8c11186110f7601340158b790842348441a407b8d5e1eec3128611009a139c27f8223049219cc21080e51069019e02c8037001a1eec011862500061e6c3088025014a007c01a830d064601ec65484ff010e019c69640878dae021a033c7530de600343dd862500061e6c308804d00ce02ec543821f0f19021e2398c1a80cf2cbc0338c8900d200343dd862500061e6c09e804880f72f5c28283bf11f6180a03acd2d0c6e13fc56485af195206a44da4059806e0034245405183520e9441b8280804b008c224801f006a00dc00687bb00061e6c24b8635061a0c8c5eb83d30c22189419b80250c7618e42d7819d09fe180c17a8bc0804b1d6c32d87550d5e1a9c19b8611009a126c24c878d0202092415d81fb013a09d409186490cf2299a011c01f006a00dc00687bb00061e6c0118025092e18d41868625066e22043ad865b004207a41a8823d09321dea010c1b10f7613343cd86470c2e189444087550dde1abc28d807700f21d6c32d86a7009a12643c6824911da0aec09c8b79004204d410e89f50039013e015878a804b00940118037001a191c3dd804d00061e6c171894f0057189412482bb110204f409c88dd0eaa1d4c09d86a70de611fc23e802f020a0d9c32586830056093c0614025804600dc0068647006a1eec026857300061e6c171878d0f1e119c19b86250dba03440ca87cd0ea61d640f1807706ba1bcc382809a804700dc00689c4804314d4028401f814a20243fc80250b3e00d401b800d000601645978021003e008c03d873f0335008602c8b2f048e00dc00687bb0c4a000c3cd86110ff203742cf88090b2a00d42d7857b0afa00840d7809500ea32ec044804f09920e5431b87550ea61d5c3ad87170de61cc432d808708bd01d61d28074812b000c01b800d00b22cbc2bd85af0f7618943cd86110b3e09143aa86ef00ea0e544fa83a70f7101d639f86908043091c0108411081e172c027805080b3029440487f90c0600963008074803f1fe406e859f0b2a029401b801f03d6009407f8ca9006a0034001807b0c06091c04483a500b102263dd84b90f7618943cd8611009a34b43aa87530eae1d6c38786af0de61cc432d80870f1a1f1c3e482bb032615840f885b7137e176a043c6a70f761894308804d084219cc6c187bf0f76189402684f509d226cc19b813d0576237423f81fb005e14dc126407b8f7601343cd807b00a20924364878d0f1e00c43ca407b8f3601641ca89f50f720cdc06840518f7618943cd861104ed007e01b800d0f761894001879b1012029401a8293035e164c1d7836f0c06007c18380bb18fa191c4e284830de61d4c440401f848e00343dd862500061e6c3088051003e11b413b80598e821552028c2470f7618943cd861110c2157413b804f88ba118c239889a806f01440278059165e32a42c28303006e12b45eb4037806a029402c8089012a00dc6548441001e021c5698051138a1eec312804f165e1614181800309fe309c086879b179a187430c87bf03fe0a643bc4059812a013c4cc8505060201642c8836b00f62c44520407b812a2664180850500b216441b583af014a01ec12e80bb041e1eec04380510b5e000c24b894f138a18942408b290c6d01664cc87f9012a0c04043804f00061e6c02c84750a2d0256028804f012a15f44048306812b013c02880cf1332025404f80b9012e111205cc383017a006a04fc04f00a2033c04a899904ba2db423a809e80f701ec400409f84a6025e319894903ce0c1a04ac09501ee03e431a4095809e0144067809506d6161c5888444812b021c001804f00a2033c282809508ea025c052859100f6266417a8cbf09a218d421c80f5023a047c2078024812b005418d408780a2013c00180a5012a021c06480ce810f11bc3a28017070e0da40a4846108ba))) (q (q (ReplayFast.packedGroup 6 0x2cda006c00d000b000c002801b0b5e21bc27f801f0ada00dc2b482dd005603ac01a879b11c61eec4e486110972272c3a986b900922f0400a80570265012600187a90f3609440e7814b16ea0b9c4da830d182a0a1a01bc0050036007c2d7886f09fe024c01b856d0c32186c01a87bb00c6013400187a90c4e12e43db849908420d6438187010dfe1b9437986b7086611f44d18043075e1e6c63888470b25007e2d7886f09fe019460b401b800a007c013856909ee006a01bc46f00722c241a2804508e20e940044035872e00ea00fc00500061ea400f804d006a21e426080eb0abe1e6c3fa87530eae1bcc39881bb14b20e5c3dd87b7093212e43138421150e08b452487bd01822b042cd4035806a00dc01d87bb00061ea4011c331097217b43a78022806f00d401d87bb000a007c03180030f5206143cd87f509721d6438280e6806b0014007801f00c6000c3d484ff006a0b6c2b681850716180c3cd88e317d2091c60a87f50c4e060c1d2826b0eaa1d6413386af0e0a0b4c5d2806908c6211425980ad0f7500d6002801f00c6000c3d483970f7612e43db849906b21bfc35b889c803f001401c846f005600d400f84ff097a180c238854b019500d600187a90c4e001401c803b0f7612e4011872b0d6e0d143474023912a29640dd40198aee03142ba40058f72112401180051852000c3d480190f7618b425f847716561edc24c83590e021c24379865b150e1d941158778800b183c011844913ea0b7400c86470f76013425f80030f5200d43cd88e3138e08b406881950ea61d64273839500d21ae4382804f024200dc002822f07ea1cd4011844913ea00643dd8003006a238c06883950c8e1ea402684bf0f3608b4273819500f201dc1b2860309ce000c3d4879b04a200643dd862d00463054510837502ea0e4c61d873f07a618d4186895305ce04fc32589e103a219c2002c0190f76008c22489f5000600d4471819500d212fc3d489c70eb21c14027812101a20e54323804d0f3608b4273834909a22c240028602806f15b40b2400585ba000c60a8037165615b41c5855904d60124057811f03720014193828e809f29dc26f404980ae02ac002811e806f0b7400883910c3202d405b805704fe04844b58a34806b096c4088023089227d416e80030f5200643dd862d10de036c4f9875500d21bbc34e885317da0e9c0d281a718820d340088395091235dc0878619015e240c5ee4019806e12fc30780030f52271c3aa86ef0dca008c01a803b09fe11244fa860f009a2c243018c150092013c1c58019092e202c31987b71aae03b2027c44913ea0e441ca81590f6d012601d83c909fe06d437e81670a9203ec37d880a806f12f401d4023804600ac01ac449007612f4101402380461e6c01582bc8047008c27f802b0892096c1948186804700ac307802280570de404c402380460096235876480470094034802b17da008a015c02500e61e6a012c7bb15e21bbc3aa886f01b5008e12d88cd0689007e23784ff0502305a00dc0cb1199006600184b6802f1d9400182c30f5100362b88878800f000c3d4862704a21b0c13c86b7001622343dd40038036000c01580190a16005a001c02b001a1eec0038647009a00642858023003e319c001879b0f961f2401a886f0f1a25dc012402b800e1ee401a80190a16007c01d87bb084e00ac437801b085e319c001879b04261f04012878a8057006400f880e804b09240ea40198046000c0038c27003e319c01d8035003209dc01a80030f3609243c54019800e008c00f8c6700061e6c19b8b370eb6196c3aa87170d5e00ec4e287bb10de309c02482491636146415d80190fa21f3c3e981dd0326064427885150fca1da44c78343025201ac1868317113e26fc0f988b109c10066001879b00920aec00c801b80461efa00cc0030f36007c633803b0f76008c0038c27066e2cdc3a984270092092443780190f8207045254019806a1e2c2ca801f00761eec21380070046319c001879b066e2cdc3ad865b0ea61bcc3aa86af138a309c1718249163600ac0c8849704f618d418684db06a5001e00d8007003e21bc00c803b0f76008c33180030f360a6c446859704d1006e003801f0032008c001864c803300e43db80230f7e001c00bc0030f36185400f8035001a1eec210802318ce013449883370f161a042344007804e005c003800d0f76008c00f8c6700061e6c01a87bf0c2a1e2c124804d0f6e10840a8849904e600942788784802f005c239801b070a2cbc61688b90c05005e00c801700370e6c23980070036008c00f800d0f76319c001879b0f7e00963fb804d0f16092432987c08037007c1cd83b7001a1eec026802318ce000c3cd87850f061fcc3b984f10c2a092437a8360803311cc1db8007185a006427d88b88033213c01a800d101a006419084b10c69001e011801f000611bc00d800709f60e1c3a2802500ba1f9450180110076213c301861b0a62091c62b803702160d2c29340378046000c00f8c67046e001c3cd80d9062a149c034832b011a11a2012c46f00360e1c2218745006a2db200dc01b165e208200dc46f004a2e7422084af004a2e7402a801b13d600945ce846f08861b5c597800319d206fa012c46f13c6008e0278595004a13dc011855b06810096012804f0b2a00d401b801f18ce000c3cd82e30076) (ReplayFast.packedGroup 6 0x34003800f13461eb43ad80130cb62bd2008c0050f36184400a82bb00061ea4187832d001a06c400380011276003c25f888b03c21d543a9875b00f201dc46e86a70d72196c0c1821d05ce0d4409b82350026005c00d87bb084e00943778010802f222c3ad865b05760c3c10e87550dde078403b80790c220cb400b8c29083e0042009c56f00061ea416f87e5038a01340ab892c801f000c14e400d800e0004001800512761e6c3d488e3129e003c313800d092a053425f888b058208f40c48a010eae1d6c0bd87930e62196c2b3873701c60c444df85bd0505003600187a90c4e001c000800512761e6c0f4800d01e6088c46e856909750036006801b00261eea00dc00302f200ea009c0030f520c3c00080050f3607a400780130bd2189c003894f11c624ec25c8a6b02ee04f450083f70eaa1d4c3ad802f0efa02fc37786b90de6196c173847d114e087409b84db002309ec00e400d809a003a003c0050f36000400187a9000e0134006861514ea009c00187a9000e003429a800b0f7618b4002879b0c2a0134000893b097226c43aa801b102619ca006c7bf000e0134006800f800a1e6c0008003081a1ea2006c0010f16000c3d48005000e238c26088050f6d001e01c80030f5200143cd800d0a6a189c00081e90446001c187887e801b1efc006846f000a00042b484f7028a17641d28039037e22141138011087a2524257862f02da0f0a006c0150002000c002893b0f361ea418782bb001a00e43c0801f1462010c007401f800a1e6c00187a90d461adc3fd808e801f11bc002800100060eac02a844312660e32006c0050f360aec00187a9065a297436386c30d5e1adc0474005801a10bc007800b0f7612640028001003e01040fb401f800a0034217800f00161eec00187a90c5a009c00f84730f7e18342db81690f79007e002801f001f00043c5800501d61d9400187a904960014000800d085e03ac0f781c700c60134023800f00461eec2108499061e20fa011c4310075003e002800f0f7600ec27f815301de0e9437680911089003e4ff800d8f6e003c3df800501d6003423780030f5200ac016886f004615a427b82248047008c3dd402d88de13fc4088cd7074a0a04155846080570004001803b143e29a40bc8a6e801f003c00280010a6a000c3d480390c4e18343c6800b0b6e1eec22d876702d611cc0b487c6801f0014000853500061ea4008860d036e04442db83310f1624244f781a2800b00143db800f129a003c3df87b9000a003c00587bb00061ea400a804d097e126431689af006206ca007c00513ea0134000800300560b5c016856d0342076c1f58033007e029c00782b5072a153420783a9065603a424489a10f7603443dc403383b606842b682d709ee049438d80a7010a19ea016c00100061ea40ec8a748057001423b81db009a000400187a914ea183c4b240178f861d9c1878008802b00043c5400f85aa15b403e4005800200143c540098c4e0cc44f8400580061ea41258009000a000400787e501aa1eec3dc8cd5042613bc3de400f80061ea431387650f7233546e84009800a003400080090f29003602f800f002900260028009001e003400ac2d5000215b40cc8052801b000c3d486270fa21dbc6658dd08013017c3df4005800a000400187a90c4e0cc459b875b0cb61e2c52e8778800b0004002856909ee050a002c0030f520004002860f042629d2002c78f0efa1f3c5078a5e8003001400b800b0f7629dc002801700161eec026800910de003463380030f52005443c87b713ea191c10889c5129a127c3df8331067a0a3428587550ea61f0420c87b90dca292c1388cdb04ae09640004015800a00542af801700161eec0268009001a319c00187a90f7e1f044098209008227d45a68069051900562b78005002e002c409800912621eec026800d00061ea400a84b9045a1e6a00bc03d001b00340028017003f00e400f4017801200144a6800318ce003400c8bb10eae1cc43aa871710de00ec3dd802b0f7e1d943de87b914b21584136846b002d00ae00682db001e15bc5998082803300ec4e24017926206c4633826f00061ea425f84270c26245c1cc87650f821ef409480fd002e004c59d87250e4e1c7c38281090e5a0f740164017884e005c12b82590c9e074c346870b0e56143c47f8162802f109c050867300e21c8400c400d800a1efc004803b0f7612e400187a90c1a26bc3ad865b002e1de2004c0050012003400fc00b0f76000c3d4801f0972018c31684990f921d9c198860d0252013c431863a803f002c3dd84b900c6000c3d4862d0f7e18341fc81de80130034002801f0072024c26985711b320114424827d0011007e00287bf000a007c006820300061ea4313894d05b60aa412d89990056077c3ac8705001e16dc3b28cd50f721ef42358b6b0ac20acc1ac8183092e01fc5b3808102e200240458c41175e186433d806e805712cc4e28c6b063e2b4200fc00d000a276c101400d801a01743db80030f520014006805d09f2167c2f780e11026189c11087bb0972077c3a986f30eaa1abc372804d05ba12640b7847d1a320ebc61c819e801b000c3d48005001a0a8c3dd84b9002a1e6c02d80330036204c116401b8f7e13a43de4015800a0a8c3dd81bd133a0572006c0051b32000c4718005001a25343d4862719c2)) (q (ReplayFast.packedGroup 3 0x73c08385af10de079427f81f90b25002600387b9002a0044002879b0576181c00187a9061e1a9c496815b065a1abc3088001127628c40148ac7001a06c400384bf0012222c3a9875b0cb614540058017085e012c21484ed13b9002e002879b002a0aec00187a9065a0c3c445875b0cb60d4411a88a702421a9c0088607125a05843578adb000224ec563821d0a2a26fc25f8183114a01a40ab8a3100861844006800705be02cc0e2846508ea15b419e800b004100463de80050f36000c3d48013134600443aa4013800e271400c801b01c10046002879b002a0aec000800312761abc56381830d4e00443d4830f065a) (ReplayFast.packedGroup 1 0x143cd801500061ea4187832d000e000449d800f0c22004430380090d761d541738b371212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821197 : (runProg 6 (evenMask 217) (s1821197,get4 s1821197 0) p1821197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h36 h48 h56 h60 h62 h100 h105 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u126 := (R (R (R Z4111 u36 36) u62 62) u100 100)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u32 := (R (R (R Z4090 u36 36) u96 96) u100 100)
  have u63 := (R (R (R Z4112 u36 36) u100 100) u127 127)
  have good : Claims4 f s1821197 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u70 Z1086 70),(R u7 Z1978 7),(R u121 Z2943 121)⟩,⟨Z503,Z1303,Z2300,Z3443⟩,⟨(R u7 Z688 7),Z1471,(R u121 Z2528 121),Z3759⟩,⟨(R Z897 u66 66),(R (R Z1716 u2 2) u36 36),Z2733,Z4041⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1142 71),(R u57 Z2070 57),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z553,Z1351,(R u48 Z2342 48),Z3525⟩,⟨Z739,(R u126 Z1516 126),Z2574,Z3805⟩,⟨Z933,Z1783,Z2785,Z4068⟩⟩,⟨⟨(R Z417 u105 105),(R (R (R Z1213 u72 72) u96 96) u120 120),(R (R Z2166 u105 105) u122 122),(R u63 Z3237 63)⟩,⟨Z599,(R u32 Z1380 32),(R u48 Z2389 48),Z3613⟩,⟨Z814,(R u63 Z1550 63),Z2618,Z3841⟩,⟨Z996,Z1886,(R u63 Z2817 63),(R (R Z4108 u36 36) u100 100)⟩⟩,⟨⟨(R Z469 u66 66),(R u121 Z1252 121),(R (R Z2220 u105 105) u123 123),Z3352⟩,⟨(R u6 Z638 6),(R Z1422 u96 96),(R (R u48 Z2459 48) u64 64),Z3707⟩,⟨Z863,(R u1 Z1650 1),(R u56 Z2648 56),Z4017⟩,⟨Z1034,(R u6 Z1924 6),(R (R u56 Z2885 56) u64 64),Z1034⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1095 70),(R u71 Z1999 71),(R u57 Z2956 57)⟩,⟨Z510,(R Z1318 u122 122),Z2311,Z3486⟩,⟨Z709,(R Z1479 u125 125),Z2537,Z3764⟩,⟨Z903,Z1736,Z2745,Z4049⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1150 71),(R u57 Z2078 57),(R u57 Z3122 57)⟩,⟨Z563,Z1360,(R u126 Z2363 126),Z3569⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1528 u96 96),Z2586,Z3823⟩,⟨(R Z945 u67 67),(R (R Z1794 u67 67) u100 100),(R u126 Z2796 126),(R (R Z4078 u36 36) u100 100)⟩⟩,⟨⟨Z440,(R u57 Z1220 57),Z2170,Z3320⟩,⟨Z612,(R u32 Z1387 32),(R u63 Z2398 63),Z3619⟩,⟨(R u65 Z828 65),(R (R Z1582 u96 96) u127 127),Z2626,Z3866⟩,⟨Z1001,Z1895,(R u63 Z2824 63),Z4117⟩⟩,⟨⟨Z474,(R u121 Z1260 121),Z2227,Z3375⟩,⟨(R u70 Z661 70),Z1451,(R u57 Z2490 57),Z3715⟩,⟨Z875,(R u65 Z1670 65),(R u124 Z2675 124),Z4022⟩,⟨Z1041,(R u70 Z1944 70),(R u57 Z2917 57),Z1041⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u70 Z1102 70),(R u71 Z2004 71),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z519,Z1322,(R Z2326 u125 125),Z3500⟩,⟨(R u71 Z721 71),(R u32 Z1483 32),Z2564,Z3780⟩,⟨Z913,(R Z1744 u66 66),(R Z2751 u125 125),Z4054⟩⟩,⟨⟨(R u1 Z385 1),(R u71 Z1156 71),Z2138,(R u128 (R u126 Z3199 126) 128)⟩,⟨Z575,(R Z1371 u123 123),(R Z2377 u112 112),Z3577⟩,⟨Z792,(R u63 (R u32 Z1538 32) 63),(R Z2592 u122 122),Z3829⟩,⟨Z951,Z1860,(R u56 Z2807 56),Z4083⟩⟩,⟨⟨Z453,(R u57 Z1229 57),Z2194,Z3327⟩,⟨Z619,(R u124 Z1405 124),(R (R Z2429 u112 112) u127 127),Z3641⟩,⟨(R u65 Z835 65),(R (R u32 Z1609 32) u64 64),Z2636,Z3881⟩,⟨Z1006,(R Z1903 u69 69),(R (R Z2854 u120 120) u127 127),Z4126⟩⟩,⟨⟨Z481,Z1290,Z2253,Z3385⟩,⟨(R u70 Z670 70),Z1456,(R u57 Z2499 57),Z3721⟩,⟨Z882,(R u65 Z1682 65),(R (R Z2696 u100 100) u120 120),Z4027⟩,⟨(R Z1053 u69 69),(R u70 Z1951 70),(R u57 Z2921 57),(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u7 Z1116 7),(R u56 (R u48 Z2025 48) 56),(R u128 (R u124 Z3095 124) 128)⟩,⟨(R Z526 u67 67),Z1346,(R u48 Z2330 48),Z3519⟩,⟨(R u71 Z729 71),(R u32 Z1493 32),Z2568,Z3789⟩,⟨Z926,Z1760,(R u56 Z2757 56),Z4063⟩⟩,⟨⟨(R u65 Z402 65),(R u56 Z1176 56),Z2154,(R (R u63 Z3233 63) u64 64)⟩,⟨Z579,Z1375,(R u63 (R u48 Z2385 48) 63),Z3591⟩,⟨(R u1 Z806 1),(R u63 (R u32 Z1543 32) 63),Z2604,Z3835⟩,⟨Z980,(R Z1875 u5 5),(R u56 Z2812 56),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z460,(R u57 Z1235 57),Z2205,Z3337⟩,⟨(R Z628 u69 69),Z1415,(R u48 Z2446 48),Z3663⟩,⟨Z847,(R (R u32 Z1613 32) u64 64),(R Z2644 u123 123),Z3885⟩,⟨(R Z1025 u5 5),(R u6 Z1915 6),(R u56 Z2878 56),Z4135⟩⟩,⟨⟨Z493,Z1295,Z2276,Z3424⟩,⟨(R u70 Z677 70),Z1462,(R u121 Z2519 121),Z3737⟩,⟨(R Z892 u66 66),Z1698,Z2726,(R (R Z4036 u36 36) u100 100)⟩,⟨(R u6 Z1063 6),(R u7 Z1965 7),(R u57 Z2926 57),(R u6 Z1063 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u70 Z1089 70),(R u71 Z1991 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z504,Z1307,Z2302,Z3445⟩,⟨(R u7 Z691 7),(R Z1476 u125 125),(R u121 Z2529 121),Z3760⟩,⟨Z898,Z1724,Z2736,Z4042⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1144 71),(R u57 Z2072 57),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z556,Z1353,Z2360,Z3563⟩,⟨(R u48 (R u32 Z749 32) 48),(R u126 Z1517 126),Z2577,Z3806⟩,⟨Z935,Z1784,Z2786,Z4070⟩⟩,⟨⟨Z421,(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R Z2167 u105 105) u122 122),Z3317⟩,⟨(R Z601 u5 5),(R u32 Z1381 32),(R u63 (R u48 Z2392 48) 63),Z3614⟩,⟨(R u65 Z821 65),(R u63 Z1553 63),Z2619,Z3845⟩,⟨Z998,Z1889,Z2818,Z4113⟩⟩,⟨⟨(R Z471 u66 66),(R u121 Z1255 121),(R (R Z2222 u105 105) u123 123),Z3359⟩,⟨(R u6 Z647 6),Z1428,(R (R u48 Z2460 48) u64 64),Z3708⟩,⟨(R Z866 u2 2),(R u1 Z1653 1),Z2651,Z4018⟩,⟨Z1035,(R u70 Z1938 70),(R u57 Z2914 57),Z1035⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u70 Z1097 70),(R u71 Z2000 71),(R (R Z2972 u60 60) u62 62)⟩,⟨Z512,(R Z1319 u122 122),Z2317,Z3488⟩,⟨(R u71 Z714 71),(R Z1480 u125 125),Z2541,Z3775⟩,⟨Z905,(R (R Z1741 u66 66) u100 100),(R Z2747 u125 125),(R (R Z4051 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1152 71),(R u57 Z2080 57),(R u57 Z3123 57)⟩,⟨Z566,Z1362,(R u126 Z2365 126),Z3570⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1534,(R Z2588 u122 122),Z3826⟩,⟨(R Z947 u67 67),(R (R Z1795 u67 67) u100 100),(R u126 Z2797 126),Z4079⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1223 57),Z2179,Z3321⟩,⟨Z613,(R u32 Z1392 32),(R u63 Z2401 63),Z3620⟩,⟨(R u65 Z830 65),(R (R Z1583 u96 96) u127 127),Z2630,Z3868⟩,⟨Z1002,(R Z1900 u69 69),Z2844,Z4118⟩⟩,⟨⟨Z477,(R u121 Z1261 121),(R u48 Z2230 48),Z3380⟩,⟨(R u70 Z664 70),Z1453,(R u57 Z2493 57),Z3716⟩,⟨Z876,(R u65 Z1673 65),Z2677,Z4023⟩,⟨Z1045,(R u70 Z1947 70),(R u57 Z2918 57),Z1045⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1103 70),Z2005,(R u57 Z3013 57)⟩,⟨(R Z521 u67 67),Z1336,(R (R Z2327 u105 105) u125 125),Z3505⟩,⟨(R u71 Z723 71),(R u32 Z1484 32),Z2565,Z3784⟩,⟨Z916,(R (R Z1745 u66 66) u100 100),(R Z2752 u125 125),Z4056⟩⟩,⟨⟨Z391,Z1158,Z2140,(R u128 (R u126 Z3200 126) 128)⟩,⟨Z576,(R Z1372 u123 123),Z2382,Z3578⟩,⟨(R u1 Z795 1),(R u32 Z1539 32),(R Z2593 u122 122),Z3830⟩,⟨Z976,Z1866,(R u63 (R u56 Z2808 56) 63),Z4084⟩⟩,⟨⟨Z454,(R u57 Z1231 57),Z2196,Z3331⟩,⟨Z622,Z1409,(R (R Z2431 u112 112) u127 127),Z3642⟩,⟨(R u65 Z837 65),(R (R u32 Z1610 32) u64 64),Z2639,Z3882⟩,⟨Z1013,Z1905,(R (R Z2856 u120 120) u127 127),Z4127⟩⟩,⟨⟨Z484,Z1291,(R u124 Z2259 124),Z3388⟩,⟨(R u70 Z673 70),Z1457,(R u57 Z2502 57),Z3722⟩,⟨Z884,(R u65 Z1685 65),Z2700,Z4032⟩,⟨(R Z1056 u69 69),Z1952,(R u57 Z2923 57),(R Z1056 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1122 7),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z527,Z1347,(R u48 Z2333 48),Z3521⟩,⟨(R u71 Z730 71),Z1512,Z2570,Z3792⟩,⟨Z928,Z1763,(R u56 Z2765 56),(R (R Z4065 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z405 65),(R u56 (R u32 Z1178 32) 56),Z2158,(R (R u63 Z3234 63) u64 64)⟩,⟨Z580,(R u32 Z1376 32),(R u48 Z2386 48),Z3593⟩,⟨(R u1 Z808 1),(R u63 (R u32 Z1544 32) 63),Z2607,Z3837⟩,⟨Z981,Z1881,(R u56 Z2813 56),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨Z463,(R u121 Z1246 121),Z2214,Z3339⟩,⟨(R Z631 u69 69),(R u124 Z1416 124),(R u48 Z2448 48),Z3665⟩,⟨Z854,Z1640,(R Z2645 u123 123),Z3886⟩,⟨(R Z1027 u5 5),(R u6 Z1918 6),(R (R u56 Z2880 56) u64 64),Z4147⟩⟩,⟨⟨(R Z495 u3 3),Z1297,Z2285,Z3427⟩,⟨(R u70 Z679 70),Z1465,(R u121 Z2522 121),Z3739⟩,⟨(R Z894 u66 66),Z1701,Z2729,Z4037⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),(R u57 Z2927 57),(R u6 Z1069 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u70 Z1091 70),(R u71 Z1993 71),(R u57 Z2954 57)⟩,⟨Z506,Z1312,Z2304,Z3446⟩,⟨(R u7 Z697 7),(R Z1477 u125 125),(R u121 Z2531 121),Z3762⟩,⟨Z900,Z1725,Z2739,Z4043⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1146 71),(R u57 Z2074 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z557,Z1354,(R u126 Z2361 126),Z3564⟩,⟨(R u48 Z752 48),(R u126 Z1525 126),Z2579,Z3808⟩,⟨Z939,Z1786,(R u126 Z2787 126),Z4071⟩⟩,⟨⟨Z431,(R (R (R Z1215 u72 72) u96 96) u120 120),(R (R Z2168 u105 105) u122 122),Z3318⟩,⟨(R Z602 u5 5),Z1383,(R u63 Z2394 63),Z3615⟩,⟨(R u65 Z824 65),Z1571,Z2623,Z3854⟩,⟨Z999,Z1890,Z2819,Z4114⟩⟩,⟨⟨(R Z472 u66 66),(R u121 Z1257 121),Z2223,Z3372⟩,⟨(R u6 Z650 6),Z1431,(R (R u48 Z2461 48) u64 64),Z3710⟩,⟨(R Z868 u2 2),(R u1 Z1656 1),(R u56 Z2654 56),(R (R Z4020 u36 36) u100 100)⟩,⟨Z1037,(R u70 Z1940 70),(R u57 Z2915 57),Z1037⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u70 Z1099 70),(R u71 Z2002 71),(R u63 (R u57 Z3010 57) 63)⟩,⟨Z513,(R Z1320 u122 122),(R (R Z2323 u105 105) u125 125),Z3495⟩,⟨(R u71 Z717 71),Z1481,Z2562,Z3776⟩,⟨Z907,(R (R Z1742 u66 66) u100 100),(R Z2748 u125 125),Z4052⟩⟩,⟨⟨(R u1 Z376 1),(R u71 Z1153 71),(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨Z568,Z1365,(R u126 Z2372 126),Z3572⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u32 Z1535 32),(R Z2589 u122 122),Z3827⟩,⟨(R Z949 u67 67),(R (R Z1796 u67 67) u100 100),(R Z2802 u120 120),Z4080⟩⟩,⟨⟨Z450,(R u57 Z1225 57),Z2191,Z3323⟩,⟨Z616,Z1403,Z2419,Z3632⟩,⟨(R u65 Z832 65),(R (R Z1584 u96 96) u127 127),Z2632,Z3875⟩,⟨Z1003,(R Z1901 u69 69),Z2845,Z4123⟩⟩,⟨⟨Z478,Z1263,(R u48 Z2236 48),Z3382⟩,⟨(R u70 Z667 70),Z1454,(R u57 Z2496 57),Z3718⟩,⟨Z878,(R u65 Z1676 65),(R u124 Z2682 124),Z4025⟩,⟨Z1048,(R u70 Z1949 70),(R u57 Z2919 57),Z1048⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1105,Z2011,(R u57 Z3014 57)⟩,⟨(R Z522 u67 67),Z1344,(R (R Z2328 u105 105) u125 125),Z3510⟩,⟨(R u71 Z726 71),Z1486,Z2566,Z3786⟩,⟨(R Z921 u3 3),Z1746,Z2753,Z4057⟩⟩,⟨⟨(R u65 Z396 65),Z1163,Z2141,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z577,(R Z1373 u123 123),(R u48 Z2383 48),Z3579⟩,⟨(R u1 Z802 1),(R u32 Z1540 32),Z2594,Z3831⟩,⟨Z977,Z1869,(R u56 Z2810 56),Z4085⟩⟩,⟨⟨Z457,(R u57 Z1232 57),Z2201,Z3333⟩,⟨Z625,(R u124 Z1410 124),(R (R Z2432 u112 112) u127 127),Z3645⟩,⟨Z840,(R (R u32 Z1611 32) u64 64),(R Z2641 u123 123),Z3883⟩,⟨Z1019,(R u6 Z1909 6),(R (R Z2857 u120 120) u127 127),Z4133⟩⟩,⟨⟨Z487,Z1292,(R u124 Z2265 124),Z3408⟩,⟨(R u70 Z674 70),Z1459,(R u57 Z2503 57),Z3733⟩,⟨Z886,(R Z1687 u105 105),Z2721,Z4033⟩,⟨Z1057,Z1958,(R u57 Z2924 57),Z1057⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1127 7),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),(R u128 (R u124 Z3097 124) 128)⟩,⟨Z528,Z1348,Z2336,Z3522⟩,⟨(R u71 Z732 71),Z1513,Z2571,Z3801⟩,⟨Z929,(R (R Z1768 u3 3) u36 36),(R u56 Z2766 56),Z4066⟩⟩,⟨⟨(R u65 Z408 65),(R u56 (R u32 Z1181 32) 56),Z2161,(R (R u63 Z3235 63) u64 64)⟩,⟨Z590,Z1377,(R u48 Z2387 48),Z3595⟩,⟨(R u1 Z809 1),(R u63 Z1547 63),Z2615,Z3839⟩,⟨Z987,Z1883,(R u63 (R u56 Z2814 56) 63),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨Z466,(R u121 Z1249 121),(R (R Z2217 u105 105) u123 123),Z3341⟩,⟨Z633,(R u124 Z1417 124),(R (R u48 Z2456 48) u64 64),Z3666⟩,⟨Z856,(R u1 Z1644 1),(R Z2646 u123 123),Z4015⟩,⟨(R Z1028 u5 5),(R u6 Z1920 6),(R (R u56 Z2881 56) u64 64),Z4148⟩⟩,⟨⟨(R Z496 u3 3),Z1298,Z2297,Z3434⟩,⟨Z682,Z1466,(R u121 Z2523 121),Z3756⟩,⟨(R Z895 u66 66),Z1710,Z2730,Z4038⟩,⟨(R u6 Z1074 6),(R u7 Z1971 7),(R u57 Z2928 57),(R u6 Z1074 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u70 Z1093 70),(R u71 Z1997 71),(R u57 Z2955 57)⟩,⟨Z507,(R Z1317 u122 122),Z2306,Z3467⟩,⟨(R u7 Z701 7),(R Z1478 u125 125),(R u121 Z2532 121),Z3763⟩,⟨Z902,Z1727,Z2742,Z4048⟩⟩,⟨⟨Z368,(R u71 Z1148 71),(R u57 Z2076 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z562,Z1356,Z2362,Z3566⟩,⟨(R u48 (R u32 Z755 32) 48),(R u126 Z1526 126),Z2583,Z3809⟩,⟨Z942,Z1789,(R u126 Z2788 126),Z4072⟩⟩,⟨⟨Z437,Z1216,(R Z2169 u122 122),Z3319⟩,⟨Z610,(R u32 Z1386 32),Z2395,Z3616⟩,⟨(R u65 Z826 65),Z1572,Z2624,Z3861⟩,⟨Z1000,Z1892,(R u63 Z2823 63),Z4116⟩⟩,⟨⟨(R Z473 u66 66),(R u121 Z1258 121),(R u48 Z2224 48),Z3373⟩,⟨(R u6 Z653 6),Z1450,Z2488,Z3713⟩,⟨Z873,(R u1 Z1659 1),(R u56 Z2660 56),Z4021⟩,⟨Z1039,(R u70 Z1941 70),(R u57 Z2916 57),Z1039⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u70 Z1100 70),(R u71 Z2003 71),(R u63 (R u57 Z3011 57) 63)⟩,⟨Z516,(R Z1321 u122 122),(R (R Z2325 u105 105) u125 125),Z3498⟩,⟨(R u71 Z720 71),(R u32 Z1482 32),Z2563,Z3778⟩,⟨Z911,(R (R Z1743 u66 66) u100 100),(R Z2750 u125 125),Z4053⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z1155 71),Z2117,(R u128 (R u126 Z3198 126) 128)⟩,⟨Z574,(R Z1370 u123 123),(R u126 Z2374 126),Z3575⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u32 Z1537 32),(R Z2591 u122 122),Z3828⟩,⟨(R Z950 u67 67),Z1852,Z2806,Z4081⟩⟩,⟨⟨Z451,(R u57 Z1226 57),Z2193,Z3325⟩,⟨Z618,Z1404,Z2421,Z3635⟩,⟨(R u65 Z834 65),(R (R Z1585 u96 96) u127 127),Z2633,Z3880⟩,⟨Z1004,(R Z1902 u69 69),(R (R Z2853 u120 120) u127 127),Z4125⟩⟩,⟨⟨Z480,Z1269,(R u124 Z2252 124),Z3384⟩,⟨(R u70 Z668 70),Z1455,(R u57 Z2497 57),Z3719⟩,⟨Z880,(R u65 Z1679 65),(R u124 Z2688 124),Z4026⟩,⟨(R Z1051 u69 69),(R u70 Z1950 70),(R u57 Z2920 57),(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u7 Z1113 7),(R u56 (R u48 Z2019 48) 56),(R u57 Z3015 57)⟩,⟨(R Z524 u67 67),Z1345,Z2329,Z3517⟩,⟨(R u71 Z727 71),(R u32 Z1492 32),Z2567,Z3787⟩,⟨Z925,Z1757,(R u56 Z2754 56),Z4058⟩⟩,⟨⟨(R u65 Z399 65),(R u56 (R u32 Z1172 32) 56),Z2142,(R (R u63 Z3232 63) u64 64)⟩,⟨Z578,(R Z1374 u123 123),(R u48 Z2384 48),Z3589⟩,⟨(R u1 Z804 1),(R u63 (R u32 Z1541 32) 63),Z2598,Z3833⟩,⟨Z979,(R Z1874 u5 5),(R u63 (R u56 Z2811 56) 63),(R (R Z4102 u36 36) u100 100)⟩⟩,⟨⟨Z459,(R u57 Z1234 57),Z2203,Z3335⟩,⟨(R Z627 u69 69),(R u124 Z1411 124),(R (R Z2433 u112 112) u127 127),Z3651⟩,⟨Z845,(R (R u32 Z1612 32) u64 64),(R Z2642 u123 123),Z3884⟩,⟨Z1022,(R u6 Z1912 6),(R u56 Z2875 56),Z4134⟩⟩,⟨⟨Z490,Z1293,(R (R Z2271 u100 100) u112 112),Z3417⟩,⟨(R u70 Z676 70),Z1460,(R u121 Z2516 121),Z3735⟩,⟨Z889,Z1693,Z2722,Z4034⟩,⟨(R u6 Z1060 6),(R u7 Z1962 7),(R u57 Z2925 57),(R u6 Z1060 6)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u71 Z1139 71),(R u57 Z2067 57),(R u124 Z3098 124)⟩,⟨Z550,Z1350,(R u48 Z2340 48),Z3524⟩,⟨Z735,(R u126 Z1514 126),Z2573,Z3803⟩,⟨Z931,(R (R Z1769 u3 3) u36 36),(R u126 Z2784 126),Z4067⟩⟩,⟨⟨(R u65 Z411 65),Z1190,(R (R Z2164 u105 105) u122 122),(R (R u63 Z3236 63) u64 64)⟩,⟨Z596,Z1378,(R u63 (R u48 Z2388 48) 63),Z3596⟩,⟨(R u1 Z811 1),(R u63 Z1549 63),Z2616,Z3840⟩,⟨Z993,Z1884,(R u63 (R u56 Z2815 56) 63),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R Z468 u66 66),(R u121 Z1251 121),(R (R Z2219 u105 105) u123 123),Z3351⟩,⟨(R u6 Z635 6),(R u124 Z1421 124),(R (R u48 Z2458 48) u64 64),Z3670⟩,⟨Z860,(R u1 Z1647 1),Z2647,Z4016⟩,⟨Z1032,(R u6 Z1923 6),(R (R u56 Z2884 56) u64 64),Z4153⟩⟩,⟨⟨Z501,Z1301,Z2299,Z3441⟩,⟨Z686,Z1468,(R u121 Z2525 121),Z3758⟩,⟨(R Z896 u66 66),(R (R Z1715 u2 2) u36 36),Z2732,Z4039⟩,⟨(R u6 Z1077 6),(R u7 Z1976 7),(R u57 Z2929 57),(R u6 Z1077 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821197 ok1821197)
