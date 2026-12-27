import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2302540 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293453) (lf 286739) (lf 286739)) (node (lf 129204361732267) (lf 125358687682646) (lf 129204361732267) (lf 129204361732267)) (lf 954875284611965122) (lf 141302345490593)) (node (node (lf 47830836387863) (lf 3424567) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849709) (lf 7315497035) (lf 61030076801067)) (node (node (lf 1946378261) (lf 3375461) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 6107586579) (lf 69826438324303)) (node (node (lf 15235113123) (lf 138548666662936) (lf 15235113123) (lf 15235113123)) (lf 34638576148511) (lf 16980336845) (lf 1153058409375531192))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (node (lf 4094042157) (lf 1835104) (lf 4094042157) (lf 4094042157)) (lf 117661570236615) (lf 15369789603)) (node (node (lf 118209782210711) (lf 3178821) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 5436465227) (lf 1071986469458690218)) (node (node (lf 4228128799) (lf 3408241) (lf 4228128799) (lf 4228128799)) (lf 105016045559987) (lf 12617996332616565440534) (lf 1974385)) (node (node (lf 125355601207458) (lf 102266795671606) (lf 125355601207458) (lf 125355601207458)) (lf 1144019321196298398) (lf 53332690034767) (lf 1720444884026638398))) (node (node (node (lf 1812111379) (lf 3293473) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 2080894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455598217) (lf 130307497681093)) (node (node (lf 119307280507017) (lf 3342667) (lf 119307280507017) (lf 119307280507017)) (lf 11437260579666835947558) (lf 14966972615) (lf 68727060930605)) (node (node (lf 14966579351) (lf 3473785) (lf 14966579351) (lf 14966579351)) (lf 499771) (lf 119311441666201) (lf 132507057856721)) (node (node (lf 1384489) (lf 119859250413626) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 123710025195735) (lf 141304358969569))) (node (node (node (lf 5704425491) (lf 3244331) (lf 5704425491) (lf 5704425491)) (lf 12819226795) (lf 12175256455500821782594) (lf 128108474212521)) (node (node (lf 10404224882845128286226) (lf 3490135) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655833) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 1335331) (lf 3473791) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 1558297154224275530) (lf 1851570)) (node (node (lf 128104984289417) (lf 131954818023496) (lf 128104984289417) (lf 128104984289417)) (lf 55531042021443) (lf 9371954918371161194702) (lf 3293443)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 136353804124246) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276964864197) (lf 17248821457)) (node (node (lf 47832446984211) (lf 3391803) (lf 47832446984211) (lf 47832446984211)) (lf 131953275027628) (lf 12249124497688531386436) (lf 13355938164155175485482)) (node (node (lf 10805813403) (lf 3506533) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 186922681647124) (lf 140203907735787)) (node (node (lf 55528088969251) (lf 109962437656616) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 15101239453) (lf 25502392380))) (node (node (node (lf 1679517) (lf 3424537) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 138553498501216) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154308) (lf 1876069)) (node (node (lf 963870386419859607) (lf 3211591) (lf 963870386419859607) (lf 963870386419859607)) (lf 12550824099) (lf 5302214727) (lf 1941613)) (node (node (lf 6375596059) (lf 3506545) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 122060287959238) (lf 1657386792662171696)) (node (node (lf 30239724216359) (lf 119858981978166) (lf 30239724216359) (lf 30239724216359)) (lf 4228259873) (lf 69825498701911) (lf 141304358887615))) (node (node (node (lf 3422740499) (lf 3162407) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 128107132035209) (lf 128108474179749)) (node (node (lf 119309428072601) (lf 3178833) (lf 119309428072601) (lf 119309428072601)) (lf 105015777091763) (lf 1712209) (lf 132507057873125)) (node (node (lf 2214846489) (lf 3219847) (lf 2214846489) (lf 2214846489)) (lf 4094124077) (lf 119311307448473) (lf 132506789224625)) (node (node (lf 10920724715757726105608) (lf 128655343566906) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644392003) (lf 123710025162959) (lf 141304224686305))) (node (node (node (lf 5704491029) (lf 3522861) (lf 5704491029) (lf 5704491029)) (lf 16040583343) (lf 129206375243971) (lf 136904835670185)) (node (node (lf 120407060603027) (lf 3440987) (lf 120407060603027) (lf 120407060603027)) (lf 8120639543) (lf 1008921229322191048) (lf 9298240007368016167116)) (node (node (lf 2886000675) (lf 100065759117336) (lf 2886000675) (lf 2886000675)) (lf 138551150084252) (lf 14967070923) (lf 25233924152)) (node (node (lf 8560081976655523119240) (lf 117661971955796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 9371954918370892693662) (lf 3449251)))) (node (node (node (node (lf 145138219417609) (lf 3490067) (lf 145138219417609) (lf 145138219417609)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834057990211) (lf 1859683)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (lf 450611) (lf 15906480331) (lf 130307900334283)) (node (node (lf 10805813397) (lf 3441003) (lf 10805813397) (lf 10805813397)) (lf 136351858360472) (lf 14564368581) (lf 140203907735727)) (node (node (lf 6778331173) (lf 123156577386536) (lf 6778331173) (lf 6778331173)) (lf 105015911309471) (lf 16980287645) (lf 17249050813))) (node (node (node (lf 647215) (lf 3195163) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 131956697071716) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 18143619768329) (lf 3408201) (lf 18143619768329) (lf 18143619768329)) (lf 3422855189) (lf 100949364644900102929465414) (lf 62129722712109)) (node (node (lf 86441664369572614550798358) (lf 3473779) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 122060220711062) (lf 132507192107241)) (node (node (lf 96218610196643) (lf 128655075131446) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010416) (lf 52232909938767) (lf 140754603065534))) (node (node (node (lf 12013707411) (lf 3375401) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 138555109113976) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 1044961022799544484)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552530086) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 6509830173) (lf 3441021) (lf 6509830173) (lf 6509830173)) (lf 499757) (lf 136903761928345) (lf 9445818464107209818288)) (node (node (lf 128104447402149) (lf 139650460008506) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 140202833862815) (lf 1157564758855909600))) (node (node (node (lf 117108525703317) (lf 3375413) (lf 117108525703317) (lf 117108525703317)) (lf 3288719405) (lf 129207314800843) (lf 1117020815994978472)) (node (node (lf 120409073901723) (lf 3342687) (lf 120409073901723) (lf 120409073901723)) (lf 466969) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 122060489179290) (lf 141303956185273)) (node (node (lf 1400875) (lf 1736788) (lf 1400875) (lf 1400875)) (lf 125907571876035) (lf 193520556818464) (lf 3383707)))) (node (node (node (node (lf 11275534473) (lf 3277077) (lf 11275534473) (lf 11275534473)) (node (lf 3288703019) (lf 136354072559706) (lf 3288703019) (lf 3288703019)) (lf 118211393167559) (lf 7181459523)) (node (node (lf 118209782161559) (lf 3473729) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 1679557) (lf 131407411962027)) (node (node (lf 1548445) (lf 3285391) (lf 1548445) (lf 1548445)) (lf 11584834534455804051498) (lf 1761367) (lf 1144046262788374702)) (node (node (lf 125905424130211) (lf 131952670539816) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 1135030266031079580) (lf 69826438225983))) (node (node (node (lf 1695919) (lf 3522847) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 1917034) (lf 15906250925) (lf 15906250925)) (lf 119310502125705) (lf 13134568224772871192612)) (node (node (lf 10330428900450345582600) (lf 3162443) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1387139474911428628) (lf 16040730831) (lf 68727060930661)) (node (node (lf 10671579287) (lf 3375481) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 123709622509769) (lf 132507192074449)) (node (node (lf 95668787273890) (lf 139650191573046) (lf 95668787273890) (lf 95668787273890)) (lf 1441184869865881632) (lf 69825364451359) (lf 141304359002361))) (node (node (node (lf 801725406134829203) (lf 3506473) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702695) (lf 43435877294147) (lf 132506789388489)) (node (node (lf 50029859676187) (lf 3539285) (lf 50029859676187) (lf 50029859676187)) (lf 855784546461073558) (lf 12396644407632502292552) (lf 139104127639725)) (node (node (lf 123705863938201) (lf 3359103) (lf 123705863938201) (lf 123705863938201)) (lf 8389107741) (lf 1794139) (lf 811059)) (node (node (lf 101716168319113) (lf 123158724870216) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 140202699612367) (lf 3195139))) (node (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (lf 7583703085) (lf 1053962173398221003) (lf 61030211084363)) (node (node (lf 981886983952629915) (lf 3473761) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639513) (lf 6107619411) (lf 62129856929871)) (node (node (lf 11476983971) (lf 1245208) (lf 11476983971) (lf 11476983971)) (lf 8523341879) (lf 15101288605) (lf 140754200363192)) (node (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 15101321433) (lf 3178765))))) (node (node (node (node (node (lf 141841429446674) (lf 3326221) (lf 141841429446674) (lf 141841429446674)) (node (lf 102815948431523) (lf 1753174) (lf 102815948431523) (lf 102815948431523)) (lf 1026932878649893058) (lf 15101272273)) (node (node (lf 47832447000599) (lf 3506487) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 5436448837) (lf 13355938164705535475786)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 1744981) (lf 69826438324271)) (node (node (lf 8338730055520019054755) (lf 139648178307096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705591) (lf 16980336797) (lf 2072701))) (node (node (node (lf 630829) (lf 3326231) (lf 630829) (lf 630829)) (node (lf 7315267629) (lf 128657893703776) (lf 7315267629) (lf 7315267629)) (lf 117661570228418) (lf 15772442819)) (node (node (lf 819742003801809042) (lf 3227973) (lf 819742003801809042) (lf 819742003801809042)) (lf 12550856883) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 3441009) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 122610110881943) (lf 62129856946257)) (node (node (lf 125355869642914) (lf 109963377180726) (lf 125355869642914) (lf 125355869642914)) (lf 1144019321196232862) (lf 69825498701915) (lf 1720444884026638398))) (node (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 131957099724906) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 125909316706469)) (node (node (lf 119309428007063) (lf 3375437) (lf 119309428007063) (lf 119309428007063)) (lf 11437260579666835947542) (lf 16040714439) (lf 68726792429645)) (node (node (lf 14966841503) (lf 3506553) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 136903762043033) (lf 141303419347153)) (node (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (lf 6644342851) (lf 123710025195727) (lf 141304358904033))) (node (node (node (lf 1946361877) (lf 3260715) (lf 1946361877) (lf 1946361877)) (lf 16040452267) (lf 12175328513094859710530) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 3539287) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639543) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 2617548835) (lf 3506559) (lf 2617548835) (lf 2617548835)) (lf 103916332482716) (lf 1558297154224275482) (lf 2039929)) (node (node (lf 128105521160329) (lf 136352864600136) (lf 128105521160329) (lf 128105521160329)) (lf 46734412161093) (lf 8265145767599913156766) (lf 3326211)))) (node (node (node (node (lf 13020446866) (lf 3260687) (lf 13020446866) (lf 13020446866)) (node (lf 129204361715875) (lf 138552827412566) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 17248821409)) (node (node (lf 47832447049751) (lf 3440955) (lf 47832447049751) (lf 47832447049751)) (lf 131953275027624) (lf 14027432139) (lf 131407546245347)) (node (node (lf 10537361557) (lf 3539301) (lf 10537361557) (lf 10537361557)) (lf 101717040758936) (lf 1531270608053633044) (lf 132507192090831)) (node (node (lf 6778298403) (lf 116559507521576) (lf 6778298403) (lf 6778298403)) (lf 69823216672799) (lf 16980385997) (lf 208915598770236))) (node (node (node (lf 1679533) (lf 3490073) (lf 1679533) (lf 1679533)) (node (lf 90673421238059478307651620) (lf 139653010145376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142137864) (lf 59930162520133)) (node (node (lf 963870386419851410) (lf 3227975) (lf 963870386419851410) (lf 963870386419851410)) (lf 12550824083) (lf 7449731147) (lf 62129722712165)) (node (node (lf 4228112407) (lf 3359091) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 999917878962077846) (lf 13577312605488510795824)) (node (node (lf 30239724199971) (lf 123157516910646) (lf 30239724199971) (lf 30239724199971)) (lf 4094042145) (lf 53332690001951) (lf 141304358756543))) (node (node (node (lf 82814444134824463330082835) (lf 3211559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 136355548954736) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 53331750412365) (lf 139104396091627)) (node (node (lf 6509830175) (lf 3375485) (lf 6509830175) (lf 6509830175)) (lf 4094124061) (lf 136903762026649) (lf 9445818464107210014928)) (node (node (lf 10920724719606218145800) (lf 131953878499386) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13356277955) (lf 140202833862871) (lf 141303956250849))) (node (node (node (lf 10182981046451145187346) (lf 3178801) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 8781505959783715651750) (lf 129207314784459) (lf 1117024664621449416)) (node (node (lf 120409073885339) (lf 3490139) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 1080978823360118984) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 102264782405656) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 14967070875) (lf 25233924152)) (node (node (lf 8560118005452542083208) (lf 119860995244116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953868503918762827842) (lf 1843297) (lf 3482023)))) (node (node (node (node (lf 145140366901257) (lf 3178773) (lf 145140366901257) (lf 145140366901257)) (node (lf 1053937981860438178) (lf 1785946) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1468216364308684866) (lf 7181475939)) (node (node (lf 100615582834835) (lf 3375425) (lf 100615582834835) (lf 100615582834835)) (lf 483379) (lf 14027432133) (lf 130307900334251)) (node (node (lf 1319069) (lf 3457387) (lf 1319069) (lf 1319069)) (lf 1531963) (lf 14564368533) (lf 140203773485263)) (node (node (lf 6778363941) (lf 125355600674856) (lf 6778363941) (lf 6778363941)) (lf 140200551866551) (lf 1135030266031145164) (lf 16980484285))) (node (node (node (lf 148439304618014) (lf 3244315) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 119311039013063) (lf 1603340847750594628)) (node (node (lf 18143619751945) (lf 3424585) (lf 18143619751945) (lf 18143619751945)) (lf 4093943829) (lf 14027448523) (lf 68726792478821)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 119311441764553) (lf 141303419363565)) (node (node (lf 100616656707747) (lf 131953610063926) (lf 100616656707747) (lf 100616656707747)) (lf 1441185969646010400) (lf 69825364451415) (lf 140754602934462))) (node (node (node (lf 10403111059) (lf 3408169) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 139654620758136) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 1062975421309026468)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530070) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 6509830169) (lf 3473789) (lf 6509830169) (lf 6509830169)) (lf 499741) (lf 9150593986187843240136) (lf 9445818464106941382832)) (node (node (lf 128105521160359) (lf 116561655005256) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 122610245099727) (lf 1157563659344281824))) (node (node (node (lf 85772108734610) (lf 3391797) (lf 85772108734610) (lf 85772108734610)) (lf 3288719401) (lf 129207314768067) (lf 1117024664621220008)) (node (node (lf 120409073868947) (lf 3375457) (lf 120409073868947) (lf 120409073868947)) (lf 991289) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 15101288661) (lf 141303956054201)) (node (node (lf 58827026571307) (lf 128657088397396) (lf 58827026571307) (lf 58827026571307)) (lf 117111747289283) (lf 1585320401457250336) (lf 3178761)))) (node (node (node (node (lf 13423018121) (lf 3293461) (lf 13423018121) (lf 13423018121)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 100615985488019) (lf 3506497) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 15906480325) (lf 131407411765419)) (node (node (lf 1302559) (lf 3309935) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 1540282755446358086) (lf 1080995317913600174)) (node (node (lf 125905692565667) (lf 136350717116456) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833759) (lf 1135030265628426396) (lf 210015244632158))) (node (node (node (lf 13825851550) (lf 3178785) (lf 13825851550) (lf 13825851550)) (node (lf 12684992677) (lf 1966192) (lf 12684992677) (lf 12684992677)) (lf 128106595147913) (lf 1603340847750348836)) (node (node (lf 101715094462613) (lf 3195211) (lf 101715094462613) (lf 101715094462613)) (lf 1387141673934684180) (lf 13893198023) (lf 62129722662989)) (node (node (lf 12819095707) (lf 3408249) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 136904298930391) (lf 132507192074417)) (node (node (lf 100066833784994) (lf 109963645616186) (lf 100066833784994) (lf 100066833784994)) (lf 1597507) (lf 69825364418639) (lf 141304359002353))) (node (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 58829979623499) (lf 132506789388457)) (node (node (lf 50031738724379) (lf 3359063) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 12396716465226540220488) (lf 139104396091621)) (node (node (lf 88521290514584) (lf 3383707) (lf 88521290514584) (lf 88521290514584)) (lf 8389107757) (lf 52232909905947) (lf 679987)) (node (node (lf 128105521160357) (lf 125357748158536) (lf 128105521160357) (lf 128105521160357)) (lf 46734143692867) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 30238247673875) (lf 3522869) (lf 30238247673875) (lf 30238247673875)) (lf 7583703081) (lf 1679437) (lf 61030211084331)) (node (node (lf 981886983818403986) (lf 3490145) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825541145) (lf 5839151171) (lf 62129856929839)) (node (node (lf 12013854883) (lf 128653061865496) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 14698586317) (lf 140754200232120)) (node (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 15101321425) (lf 3195149))))) (node (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 128657222615126) (lf 129204227498147) (lf 129204227498147)) (lf 1026937276696404162) (lf 17248821465)) (node (node (lf 30238650327059) (lf 3522871) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833321) (lf 7315529805) (lf 13355938164705535475754)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 46734814781461) (lf 13503521126143666798638)) (node (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 15101239501) (lf 25502392428))) (node (node (node (lf 147339658756124) (lf 3375385) (lf 147339658756124) (lf 147339658756124)) (node (lf 4094009381) (lf 131956428636256) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 15772442787)) (node (node (lf 963857191877664914) (lf 3342661) (lf 963857191877664914) (lf 963857191877664914)) (lf 12282388643) (lf 6376005711) (lf 1062978719843958954)) (node (node (lf 2080595991) (lf 3457393) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 119311441649815) (lf 62129856716849)) (node (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (lf 1144019320927797406) (lf 53332690034719) (lf 1720444884026638398))) (node (node (node (lf 5570207763) (lf 3227941) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 136355146301546) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 130307766132933)) (node (node (lf 101715094446217) (lf 3391821) (lf 101715094446217) (lf 101715094446217)) (lf 11437233557518980268054) (lf 16040845519) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 136904298930389) (lf 141303419314385)) (node (node (lf 22542605918217) (lf 125356808634426) (lf 22542605918217) (lf 22542605918217)) (lf 5033746499) (lf 140202833862875) (lf 141304224751857))) (node (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 120407194837147) (lf 3359067) (lf 120407194837147) (lf 120407194837147)) (lf 3825655849) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 2885984291) (lf 3539327) (lf 2885984291) (lf 2885984291)) (lf 138551150198956) (lf 1558297154224209946) (lf 3080313)) (node (node (lf 6789194545579406164104) (lf 138551887888456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 9371954918371161194654) (lf 3350935)))) (node (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 139652339056726) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 141302345375905)) (node (node (lf 10256632915856673923090) (lf 3522875) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 131953275011240) (lf 13758980293) (lf 131407546245323)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (lf 136351858475176) (lf 1531270608053633044) (lf 132507192090799)) (node (node (lf 3020234789) (lf 117659019165736) (lf 3020234789) (lf 3020234789)) (lf 96114251522628260181950494) (lf 16980385949) (lf 208915598770236))) (node (node (node (lf 13691617436) (lf 3522841) (lf 13691617436) (lf 13691617436)) (node (lf 11879686315) (lf 1867876) (lf 11879686315) (lf 11879686315)) (lf 119310502125765) (lf 59930162520101)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (lf 837769598262853778) (lf 7449731143) (lf 68727060930667)) (node (node (lf 6375596055) (lf 3391859) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 122060287959190) (lf 1657386792661942320)) (node (node (lf 1324083581899038754) (lf 125356540198966) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 3825606689) (lf 69825498701903) (lf 140203773386943))) (node (node (node (lf 10134659219) (lf 3227943) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 138554572243056) (lf 4228243499) (lf 4228243499)) (lf 7969930299079227113608) (lf 1062977070778040516)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 62127843434569) (lf 132507057873101)) (node (node (lf 2214830105) (lf 3391869) (lf 2214830105) (lf 2214830105)) (lf 8389107771) (lf 136904298930377) (lf 9445818464107210014896)) (node (node (lf 10920724719606218129416) (lf 136351925076026) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13624713411) (lf 123710025162911) (lf 1157564759124410592))) (node (node (node (lf 117108257235091) (lf 3244337) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 120410416439491) (lf 1117024664621449384)) (node (node (lf 102815008776339) (lf 3211615) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 1080987069898670284) (lf 8855504637150434525356)) (node (node (lf 6644097059) (lf 109961363914776) (lf 6644097059) (lf 6644097059)) (lf 4228341815) (lf 14698504347) (lf 25233924152)) (node (node (lf 8560118009301034123400) (lf 123159530176596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953940561512800755778) (lf 53332689952801) (lf 3514795)))) (node (node (node (node (lf 145140367032329) (lf 3195157) (lf 145140367032329) (lf 145140367032329)) (node (lf 1053944579064422562) (lf 128657491050586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 113812943986883) (lf 6778806339)) (node (node (lf 118207768879251) (lf 3408193) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 1712333) (lf 130307900137643)) (node (node (lf 12684861589) (lf 3309933) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 14295802005) (lf 140203773485231)) (node (node (lf 10773348923201055662114) (lf 1376296) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200551866543) (lf 1008926177527169180) (lf 140754468831420))) (node (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 114912455614601) (lf 1603340847750594596)) (node (node (lf 10330428900450345598996) (lf 3457353) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1387141674337452068) (lf 14027448519) (lf 59930565189709)) (node (node (lf 12819112095) (lf 3539315) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 136903762043093) (lf 132507192107185)) (node (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (lf 1441185969645944864) (lf 52232909938719) (lf 1153061708313116862))) (node (node (node (lf 12013723795) (lf 3424553) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828762948696850582) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 10625756950164884652056) (lf 3506557) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1024061) (lf 8265118743802991411352) (lf 9445818463007429755056)) (node (node (lf 128104447402121) (lf 117661166649416) (lf 128104447402121) (lf 128104447402121)) (lf 15235375299) (lf 140202699612375) (lf 3162371))) (node (node (node (lf 116558702747794) (lf 3424565) (lf 116558702747794) (lf 116558702747794)) (lf 7583703087) (lf 981897982156300482) (lf 1925227)) (node (node (lf 837756402579759250) (lf 3408225) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 5704933443) (lf 1957999)) (node (node (lf 12013838499) (lf 123155503644696) (lf 12013838499) (lf 12013838499)) (lf 4228309039) (lf 15101288653) (lf 136904835801273)) (node (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 1585320401457250336) (lf 3211529)))) (node (node (node (node (lf 13423149193) (lf 3211543) (lf 13423149193) (lf 13423149193)) (node (lf 7315234859) (lf 139652607492186) (lf 7315234859) (lf 7315234859)) (lf 113263121064130) (lf 15772459235)) (node (node (lf 118208171532435) (lf 3522881) (lf 118208171532435) (lf 118208171532435)) (lf 3691405331) (lf 1941709) (lf 129207851638955)) (node (node (lf 2214846491) (lf 3342703) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 1540282755446358038) (lf 1144046262788145326)) (node (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (lf 860289795624386718) (lf 1826911) (lf 210015244632126))) (node (node (node (lf 1204243) (lf 3211553) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 2031736) (lf 15906218149) (lf 15906218149)) (lf 119311039013061) (lf 128108474425541)) (node (node (lf 101715631349911) (lf 3244363) (lf 101715631349911) (lf 101715631349911)) (lf 1387141674337337364) (lf 14966972619) (lf 62129722662957)) (node (node (lf 14966579355) (lf 3424633) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 123709622509721) (lf 141303419363505)) (node (node (lf 100067236446375) (lf 116560715481146) (lf 100067236446375) (lf 100067236446375)) (lf 4765294659) (lf 69825364418591) (lf 141304359002337))) (node (node (node (lf 1677893651) (lf 3162411) (lf 1677893651) (lf 1677893651)) (lf 16040468655) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 50031738740763) (lf 3408215) (lf 50031738740763) (lf 50031738740763)) (lf 466999) (lf 123709085573321) (lf 132507057823949)) (node (node (lf 123156108132508) (lf 3408255) (lf 123156108132508) (lf 123156108132508)) (lf 8389107741) (lf 52232909840411) (lf 203416228479026)) (node (node (lf 128104447385737) (lf 1638472) (lf 128104447385737) (lf 128104447385737)) (lf 46734412128323) (lf 140202699579599) (lf 3227907))) (node (node (node (lf 47830433718291) (lf 3359031) (lf 47830433718291) (lf 47830433718291)) (lf 11216124826914795126824) (lf 5436448843) (lf 59930565173323)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 5839151123) (lf 69826572574799)) (node (node (lf 15235080355) (lf 131951596797976) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 16980336853) (lf 136904768684216)) (node (node (lf 10994736874783114616866) (lf 119861129461846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 17248821471) (lf 3244301))))) (node (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 131955757547606) (lf 129205167038635) (lf 129205167038635)) (lf 1026937276964839618) (lf 15101272225)) (node (node (lf 47830836371475) (lf 3359035) (lf 47830836371475) (lf 47830836371475)) (lf 97318457409704) (lf 7315497029) (lf 13355938164705535279146)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 186922681647172) (lf 13503584176538449985582)) (node (node (lf 2751766563) (lf 102265856147496) (lf 2751766563) (lf 2751766563)) (lf 69823216705567) (lf 16980386005) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3408153) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 136354475212896) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 1053967672365564066)) (node (node (lf 963870386017198226) (lf 3162439) (lf 963870386017198226) (lf 963870386017198226)) (lf 12282388627) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 4228112411) (lf 3482023) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 122609976533143) (lf 1657386792662171728)) (node (node (lf 30239321546787) (lf 117659958689846) (lf 30239321546787) (lf 30239321546787)) (lf 4228325409) (lf 53332690001999) (lf 141304358887647))) (node (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 119311039013001) (lf 130307766132901)) (node (node (lf 101715631349897) (lf 3539279) (lf 101715631349897) (lf 101715631349897)) (lf 11437260579666835849238) (lf 8781650092566125297862) (lf 110016824868412175078228012)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 136903762026697) (lf 141303419314353)) (node (node (lf 10920724719606218145828) (lf 1523770) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6644359235) (lf 123710025195679) (lf 141304224751841))) (node (node (node (lf 5704458261) (lf 3440941) (lf 5704458261) (lf 5704458261)) (lf 16040452263) (lf 129206509478091) (lf 132506789159081)) (node (node (lf 102814874558611) (lf 3391835) (lf 102814874558611) (lf 102814874558611)) (lf 3825655833) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 6644080675) (lf 92369177608216) (lf 6644080675) (lf 6644080675)) (lf 138551150198940) (lf 1558295504352788506) (lf 25233924152)) (node (node (lf 8560118009301034123428) (lf 139651399532616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 9371954918371161129118) (lf 3416479)))) (node (node (node (node (lf 40134926082057) (lf 3326223) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 123159932829786) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 9445746397715736690848)) (node (node (lf 10256777031044749778962) (lf 3277119) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1466419) (lf 1679563) (lf 131407546245291)) (node (node (lf 1286299) (lf 3391851) (lf 1286299) (lf 1286299)) (lf 136351858475160) (lf 186922681532436) (lf 140203907735759)) (node (node (lf 55528357437477) (lf 119858042454056) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 16980287693) (lf 17249050861))) (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 128658162139236) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (lf 4094058517) (lf 7449862223) (lf 62129722712141)) (node (node (lf 6375858207) (lf 3424627) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 118761685827734) (lf 1657386792527724592)) (node (node (lf 1324087980348203042) (lf 1490998) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 11806195463340117327904) (lf 69825498701855) (lf 140754603065566))) (node (node (node (lf 10403094675) (lf 3309863) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 139654083887216) (lf 7449468971) (lf 7449468971)) (lf 8560226109437932765320) (lf 1062977070778040484)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642841239) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 53328528777241) (lf 3416479) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 136904298930329) (lf 8892402629997261095088)) (node (node (lf 97318121824421) (lf 138550948364346) (lf 97318121824421) (lf 97318121824421)) (lf 15235326147) (lf 140202833862863) (lf 1157564759124345056))) (node (node (node (lf 117108525670547) (lf 3260721) (lf 117108525670547) (lf 117108525670547)) (lf 26941189365801) (lf 129206509461699) (lf 1080992018976014504)) (node (node (lf 120407194820755) (lf 3318163) (lf 120407194820755) (lf 120407194820755)) (lf 466985) (lf 1080987069898653896) (lf 9298240007368015970476)) (node (node (lf 6644129827) (lf 116558433779736) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 122610245001371) (lf 141303956185305)) (node (node (lf 8560118009301034107016) (lf 125358553464916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111478853827) (lf 193520556818512) (lf 3547567)))) (node (node (node (node (lf 110512261243017) (lf 3227925) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 6778806307)) (node (node (lf 118208171548823) (lf 3440961) (lf 118208171548823) (lf 118208171548823)) (lf 417811) (lf 15906513101) (lf 131407411962059)) (node (node (lf 1286293) (lf 3211631) (lf 1286293) (lf 1286293)) (lf 94902964506261946789871642) (lf 118761551593620) (lf 1144046262788374734)) (node (node (lf 95119098552483) (lf 128654135607336) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 1135030266031145116) (lf 2089087))) (node (node (node (lf 1695903) (lf 3408159) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 128107668906183) (lf 1603336999258325028)) (node (node (lf 10330428900450345598984) (lf 3490121) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1387141674337452052) (lf 14966989007) (lf 59930565189677)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 119311441764505) (lf 141303419363561)) (node (node (lf 100617059360931) (lf 138550679928886) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969377509408) (lf 69825364451407) (lf 140203706269886))) (node (node (node (lf 12013756563) (lf 3457321) (lf 12013756563) (lf 12013756563)) (lf 11879702699) (lf 1663051) (lf 136905372803301)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 62128917192777) (lf 139104127639757)) (node (node (lf 123705863954585) (lf 3539325) (lf 123705863954585) (lf 123705863954585)) (lf 8389107757) (lf 9150593986187708924056) (lf 811091)) (node (node (lf 101716705222821) (lf 119860189937736) (lf 101716705222821) (lf 101716705222821)) (lf 1017924579749298371) (lf 122610245099679) (lf 3187075))) (node (node (node (lf 116558702772373) (lf 3473717) (lf 116558702772373) (lf 116558702772373)) (lf 3288703017) (lf 1053955576194228418) (lf 61030211084387)) (node (node (lf 981871590655615122) (lf 3440993) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639529) (lf 5704933395) (lf 69826572574827)) (node (node (lf 15235063971) (lf 125354526933016) (lf 15235063971) (lf 15235063971)) (lf 4228309023) (lf 16980386011) (lf 140754200363224)) (node (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 193520556703776) (lf 3227913)))) (node (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (lf 117661167575234) (lf 15369789635)) (node (node (lf 118209782145171) (lf 3547567) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 2214846487) (lf 3375473) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 1540278906820018198) (lf 1144045712696787118)) (node (node (lf 94569275629730) (lf 139649252048936) (lf 94569275629730) (lf 94569275629730)) (lf 1144019321196298414) (lf 53332690034775) (lf 210015244501054))) (node (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 2064508) (lf 15906349229) (lf 15906349229)) (lf 128107132035269) (lf 128108474425509)) (node (node (lf 101715094462601) (lf 3260747) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 16040714443) (lf 68727060930637)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 136903762043081) (lf 141303419347177)) (node (node (lf 100067236438178) (lf 117660227125306) (lf 100067236438178) (lf 100067236438178)) (lf 5033730115) (lf 105784551419033653416149022) (lf 141304358969585))) (node (node (node (lf 46731190509587) (lf 3195179) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 50031738707987) (lf 3424599) (lf 50031738707987) (lf 50031738707987)) (lf 3825655849) (lf 132505178595529) (lf 132507057823917)) (node (node (lf 123156108116120) (lf 3441023) (lf 123156108116120) (lf 123156108116120)) (lf 139100906021037) (lf 50033349713947) (lf 1859763)) (node (node (lf 101716705222793) (lf 128656283091016) (lf 101716705222793) (lf 101716705222793)) (lf 55530505150531) (lf 140202699579551) (lf 3260675))) (node (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 5167996997) (lf 61030076801099)) (node (node (lf 2214830107) (lf 3539297) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 6107586627) (lf 69826572574767)) (node (node (lf 12013887651) (lf 136349643374616) (lf 12013887651) (lf 12013887651)) (lf 34638576148527) (lf 14698586269) (lf 1153058409375531192)) (node (node (lf 102816082665643) (lf 123159664394326) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 15101321377) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p2302540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e2c49c4c4f810614723f6c51d0fda2382621cc43056d313613d872898970f9c2834c4989e2141a623c4d7188b167c2f74c43971621c2620c6f70f3530fe18282d4987b2edc5704c3b89e2142261ccbb70c6930de3b68abd0c6930d62788a5e9867054c5c24c318c2618d2617c4770ae130b61b98b2298571eec3ca4c298fd6241c31a489d97da0f9c58547ef8fde2272613c9010c69309637b8c20984725443f489050c6930862d4879a983f13c42848b6b0f1530765308c0a98370a641614a6194c2241260cc4d70e4d305e26b872e982b0f943194c1389f61f52608c083181f0db41614c0d89ea13dc53f487d8c261ad41f48632904b21f44ad882498171acc3c34c098c26301e35586329547000c42587d992921f623edc7db07c22a8a602c15115172a2c0194c03844a087c1dc4c0185220b0a5ffc14b06ee0eda5fec063056d2cee0338b3a97f70d041d94bf985e62fde149834105691fe63fc802497eb0d545d8878897e72cbc3b44a6394c624f25f8c4f117df019c2844bed87ce18ca5f5c2f90ed11f5e58586328fab1f5c3ea4be98d661e125f3c76500ce2f964a18b0d0a112f8e1aa878897c3019c15b4bdf8c662f76531890497b71ab45ecc78517632ec44a6491b80661c1440688ef123507d60fa81f90ac6158406d80df17af117c22d8a7e97ab2bfc31a48b9928e22e21b3c3cd091a101a1b2c367004e0d925e9c7950b222d4a5b7c4e516dd2f4602a80a2979f123c23a4bcd893a00b42c686f0979712642004bc9943e14ec5004bc78a7e15344ff4bc58932101a5e1c6e715352f063718a9a977f0bd400780b8977b15c429880530b0603d2219c52d086614c254dc58315352eee29b852e97730bcc3b44bb7957a1d925dac7e711ea17c25d9c50b11a22ec63f38baf92761d925d6cb4d0ec922d649388b497571aa43264ba98c02034a5d3c59f0be12e961c18b6697472c0449d4ba1847600b25cfc3790f392e7616d877a97371fc446d851a97331e145cbcafb12952e562a1877c97271c245644b918b522e3e1bc879e971b2bbc28d48df927e237a5c5c95b11b52e2613d81cc911f202c48c888e91e318743b044a7894a129a407c8f10fcb00cc3f2880e970f0d3418d4b8589ae17d25c1c4f90b3e158a5c0c75f0d412dfe079857096bb2d742874b7d91a2253c47a4b7b8b3a1e7a5bcc3cb08392dde079833c8dbb1b74016485b8fde216a42ac93f10a92dd657d890096e716b43d14b7187fa19325b7c6dd0ea92d4e3708b5296db298443a4b6b94c2234a5b4c2a307260cda5b3c5a90f3d2d963ce8a7994f225625b1c79b16c32bec4794b178f622c5c3d94b5f84ca00ea5aec8d30bee2d6e3f488f696b321cc44a47ed8fda250c3b444a7894e1e6a439c94f10e52d5e588879a96ab17042964903929e240a5a9c6e30059214653d8850905723f44154b518cc61dda5a7c87d12b6224a5a6c7e9127920be4a3882e969724f449f88969693225c3f4893d0ecd2d1e3cf84af0f392d162ee803a900f00cc0718807106325244184b3f967e21c25a1cafd0f3d2d0628d84ad0f352cfe3f889590f3d2cf64ac87f1123e1ca259dc4f10a152ce61a3878890af1fac42b4b3790e2256c4954b358ba62cce238857096631b9c0164b2f92762cb64a7894c96571f9c4a68788965314d43be4b278a6a1dea58fc53b163d2c9629f87769647168c3cf4b218b3a14b258fc5cb0a592c762eb853096372ba415a4b1988e615c243dc7ef10f52c5e2ef8b158e2200ea589c8d10fce24ec3b44b1195fa1da2587c76b1276253c43982b8961b1fb446b4b0b8a162c26483892711a92c1e15c8b0591ae2c0e47e88789603253c4684aff955a21da57ec93915f7256c4ac4af98e5a2bde49e893f12452bd62ea8530909b24dc42648878fe2221a579c6d10f292bc62a3877695df237c49f895e915724dc4554aed89e6142a575c5330a5d2ba63b58abb957621ca573c7cb0eed2b9641a88639232218a571c293069a0ad2570c3e70c6d2b7e08c8599091e12743524add89e61d7256dc5350a592b66148895912be1fc43f488711126220415b83b3015e0b0a56bc6510c9e126c36f802c95ab130c5654ad3841e1a9a568c6130d561a12567c6130d661a0a566c94b121b256c4864acb84d200ea564c7bf0f5d2b1e248823300592b160ff833895870e5c1ca803a958318843b04abf8e1e1eec3d74abd92062aee4a7893a9573019c4ba4ab7856a2ad60c2865295670e5c2ef87b69563046419b4aaf8c662ab63f589069557020c1614a9f953e236a554c5db154f176401d4aa58fce21cc15b4aa38fb2000a550c7e711a2142254fc7f1119d2a76329864d0cbe067a53ec003032629f254dc58100592a661548a978556002a54ac6a10d4e08fc549c49100592a463dc87b2951f1c54546c71300752a2e40387fb804a1f6c3fd47d58faa000a544c62308e61a92543c623150b18940054a8380c22a060348a7f800629f601287d5128e1fe253dc95b10f929de01984d914ee201253cc7f112721d9253bc94711911b5e36c86d7005929d61c1879c94e71ae4538c3550f0d29be1f389d894db1054535c46d07ad29a600180330fb225244034a67900e00ca532c05b00b1298e3c28a618fd2254252fc75d0ece24ac4ad893894bb0f3c1e6869e94b702642974a5987ee145a52bc2e90ed1) (q (ReplayFast.packedGroup 6 0x15e02b8c749a970c246a54d41861235026c2c65d18d535161178d4499df12346774d838cbe1df26c0c15305e20eca6bfc1190b3635f601583689af711c4352491f923e1e726bcc4c5096e1d4a6bbc74d09721d526bac471098d35ce1708aaa924f2d842fa4913924e244a6b8cafb188121d649f8874921f253c4874d6f83fe09aa6b6c13d066d35ae3868d698e1600ea6b3c6cd0d9e00b26b2c6d70f29358e1038334900b20140194d618466084a6afc5cb0f650d761ae87889abb095412982c09ab716bc3cf406380c60d7415b4801804a23bc4004d598b6613e428d4d578eae18ca6aac6ad0f0d347e68f87269aa72e5c64c488f911e00ca6a8c7f50fb31f640014b8197020cd2451c9371145353e10683349a9b1d6c6274d4b8cd215443c04d498d5627ca6a3c04f021601d26a2c1730345350e0bd81790669350600b855101a534fe041896e9a7b2e5c3c34d3b8aa21df269cc3390552084a69bc4910ddd1dfe334853f0efd34d610783349a67105c2974d318d5a27ca661c2ab198534be2ea87b69a5b03c40a24d2b8cbe1de2694c66918d5349e334877c9a4b11bc1eb4d2389f227aa690c7291a3f1e1c68ecb2d1241346e1fd864c8dd70cf419a810d15291b7636f86dc8dd31ba401586ea914f251c45346ed8052009c3764d19891e00b21d0c13f02862b6a1cfc3a1006a0e7a669c95111ee334c3c44d178b7a1e7a688c39115a934162c8858f0059340e2c5858d005907660ed81d908a933fe014802b06c533ee21d852e99770d1c4e44b37892e13a258bc29915bb0db4160492d925a1d72483c1990c9d1b8659b87bf1a261b842ea87b30f5e2b0c388803b073604fc65d46e1966e1efc58b86e1120e2cdc5618d1118561b6c51646e1966e1efc365870918561ec456186e0920f2cdc3df89070a6a33ec6824907966e1efc48386a9185633ec68848d789e6141c46b8add11fa24ca483cb370f7e241c67dccf719e31c441ca87b0920f1efc6898d0519f6150c332877905b60c144834b378bba2afa483c9f119e6341c48383e71376275c4b684f30682019c59b8cf0920f18cc483892711aa141c28784f300ce25ca67dcd050a6a1efc6898d1118561b6c36586a91a06345455f8cfb19fd340e3888d030f6134562ef8b449a0b1efc6898d1118561b6c36586a90eee199439887af0f6217542ee85df17a600ec681c3991a0e341467fccf319fe340c0c88635120e249c46a8341137a26ec4e08c4b89e6312a682c9c506820a4c6824d138a7e2d42688c6e10e221c3c38487bf1a2217542c087b3007604ec09f85710a620f4423b4d1182321efc370870f0e223444015803b0bbe1ecc09f8b1f15b61652688c11906c5343e0c883e71611343632b86549a130e6c3d94cfb85260a4467d4b37966e0ada67ec23706c51b863df87af0f62172c2ee85df19fa1de43bb85430a7e3424182839d04b61d343a986e109d13426685830a99fb1efc3d887af0bba177c2e5866319fa3424685c399007534261ce825b0f261d42683c29305222682682ca2d1a0733cc67f82ef13e2340662f89dc99ff33cc4c4898f13162abe1f38aaf15b933f624a84e899f733ec67bc03b158633da67dc9a119f300ec1cd8cf78bbe1eca67ac13f0a6132ee65d853099e7184c51c4805928e2012557caaf126133c64dd82930eb933be1e68476976b1d745da851a99db1f4c3d74ceb806602344058919104133a614982b49613141c584863699cf02bc61d4ce58f721eba671c7bf0eed3386354878499bf09ec3974cdd8d720f9c66dc78518472dac28348d3927e234a482cc230f0922de49f8904905324fc4144883910622da66cc37919a9335e34e857099ab0a445f182dd19a122ce49f88b299a704142f84cd192a222041614885913e2212667c95f0f3933360038053185d332e34e833c9993015c07a4cc785461d82662c36b0f39330e02983369983135c65fc1530bed32f657e879a99771074003800919730f4c65bc2ad0ec132d6492889899671ae45ec4bf397e62ce2658c2cf0ec132be3968925924e2492656c4d708512e8e3b28ba30a0d32ae32c8b709953168c6384b0391ae2c0c15b4ca787b2141a652c3730f39328e3558c30971b2e343cd4ca181060b9c627837912560b0a64fca7b119d20264048032993b1b6c6154c9b96c217c249ec93d0ed923ee47e88fa99331ab43c24c97800e03cc61747e98fd2016c43a82b6959b2b343424c9587de19aa4a6c47315120ccc2b847e78fce25345f14c938eca1aa45314c918fce25343c24c8f86aa322a646c789032225664ab887b0569247e4ac895b123d322e5cb878899131e14643cb970f3532165318766990717c43c48c81965a23d263fc30701a531b66368c668fd724943f588f90bdd31f614882b498ef016c63b4c7b86d61ca463cc6f50f612eee04c8bba98ef0f6428b4c7598ae1d82639c699067931c653c879a98df1aa43194c6d927a1d92635c53f0ef931a603382b898cf135c2f74c6586f22e3c631c2c118c3257c440c93f1101317e0c882b515fe2b8262ec963161a141a62dc06717cb2f943b54c5986820c6a495c8e1110723f444147f18fe224ac3ae4c57800a001c3134bb591ba253c49648d1976a23425adc2ff02a61da42f8893d96b624f262ac33f0f11236e04181530a3a236c3f888f30be1314e0a985f098a3) (ReplayFast.packedGroup 6 0x39665208e578b46284a72ac61909fe231271cce391481394e1a082b69c9306145fc4e399c723922728c4d10bdd393e328864d047a067a724c3731c921e7a726c99b1c42292a725c27b076139264af8b4d147a380c4ca4e4781320b4a722c3491c87063415a4e399c720c52720c27b11c138e671c8a411c7f284c71ec5a31441384e7098d049c7338e45204e3b84f61cb271cc5350eee36ac4b188fb144237dc2f74e379486135c4ef4e138dce18743ca823b0462194c35086a507ee12fc5e74df78cae387c26b8a3a862b0c547098df69bf313c44af896311a6237c6fc88369c6b2df42834b9b973624e2719c8fb0bdd38c630e86d11c5f1a7c3ca848f1c5537de5208a03142637dc5104e2d8c3a1b443ca864d093238ae08c85949bef37246fb4e298fbe20826fbcdf710ce258c6d54df789f218a428d829313e237dc6d54e2795de1e6a6fbc95f12c6234c41b88fb1bed38965b38d811c471fbc4b24e139482384c5104e2184f60bbc1d84e1f8cba2772709cdc91406384c5094e1d92be25744b2887511121fbc70dc2b7063636041d980ff0082047470cc0e300d6205c4194e1787060b0a709ce13132938564ae879a9c2713e4149850306e60bbc1a08b6712be25744b2887511be20dc44487ef19d20adc28d851d063636040c3803f078e036c6fe4e1185ee383e3b4893915f636aa706c3f707ad382e35887fa9c1323145d74e0789f2284a6eac4b509d10c565168313062a3752702c63514ce1ad43fd4e0385ee1d9a18acdc9062a280a700c0af0be10c565098315144137fe2a58de5860e1dea1f2c0df14fd0c564ca829309f2064418a8de514aa2d9c4af83e5106d379614984f91bca064427c86110c2616441f2879f1492341449686d710e21e5444f82311bb3158422b86a487cb184c30b861509f2257c4ae88b711be230c28d85630ac2037c6ec83e49be320740464315852613e46f286170c2a064414984f90a0637c443988c30ac6036c06f8315057633a417a8dfd80d61f544094df18c2e185427c88dd11ea146c28e812b0bde128c496836f10e2299c44f87d9008e158a6eacdd5138d375e46185631be215826eacdd71ba937ee510859f142537e647d851b1bef37d42f74ddd931e28640c882f70ed2377449d4dd59baa28b2001c3ed000622926fac3c70946141c2138483114d37564f88a03142628846ea89949be70a4c462490d913e24340fa86849be3146c28e8de7024a231407082951bdf1f744194ded823e011c07f80e09bd70f842094de9860e1de26f3c6171bc10f962548de108c60f94240863a914f0fb445088a70825207e40f88089bc70a940dc4dd589e6378c46e88f50a3617bc17784a3032213cc6f386150c2e377c46788d9113e21ec2b1856119d2036c06f847d1ba9377e30b86150a0e30ec1f380611bbd379e27982931bcb1d7443d892c9bc721cc4964de18952377e2098003115937761498b0110e6231415c8ce90c2a185c034806106921f543fc8ddb87d2141a6ecc7dd1179375e5098a030b3e28826eac34914fd2cfe1b98b3f1259374e4188a669ba313e428e4dcf92be2d346e6c7671b970bdc1718984925b0d044964dc99b92372c50785b313fd372e2d185a913f937265158a0d0b3e28726e3c2990581371610086a29b8712dc26084529b83002c1e9852e9b7f0db41a383b08dd7083c3754dbd89aa133c5454dbb93621acc4d64db9827a03da6dbc20f1ace1a826dac039097a36ce35388e5042136c626084bd07ad36be0a080a89b5b13042114da39b4636ae1b9879e9b4f369c6d4ca490d6628da6d3ca491b4228da6d2ccf30d6618ca6d1cb8f1341368630986329b1b363452186b31461367e30e892e9b3b0e0c3cf4d9b898a179c6ccc0350e39365e262871d0bcb00d42f445e18bca00dc2f04d958c461d826c9c141014936460a080aa9b1f363c4c282e712cd363e17d82e512d1363635686b9145d362e4b9808313513626004817f08ea1a9a6c3c94f0b31256e1fb800a929f045c28b492f8af624ba4a4c09f05a5251e1e683f3126924fe1a686b9126624de5b68786926b1a7c47286f2918f05cc463493383222b8a498c9ad060e25da497c5690afe2394016492d85260bbc0c882b492330db417283b091fb0a94153800a91df11cc1eb48eb8a8e239e32e877c91cb1a7c11986a691c3054c17d83b8918f08bc0cf4891969e0ec2012c8910049000e448800290472244411403391de00ca3f0c8ef0fc121064778840903723bc40d47ff92321ffa3f1c9190fc51f7e48c87de917f246445f486f923221ba3eec9370fb9211649b8844903f24dc40f4817926e205a3fbc9370fed22ee4a488ba90bf252442f48159292205242ec94710b921264a38848906f24fc41b48c5929e24b2406c94f1019230e4a788e69113253c444489f92b62392115c89f045504c644f8130911b227c446482d913e20b2025c8fd009521a647e88ea90cf23f4470475d926a1d7241cc9330eb920de497875c902324c43ae44b1918e12c2244c8c3091120364628488845721a4115480b90ce08aa098c8390261200e41b8130809720440254033901a00ca3ffc80b0065009640180248ffb1ff401247e38ffe0092001c7e300051f863f080028fbf1f7c00147dd8fba000a63ac49d00592b4e3128ad2955f184c5574ad985c22b62482c6b91209))) (q (ReplayFast.packedGroup 6 0x16bc2d685a906e639fc3ce8e97030a1674189879519fe160c67e8e4c9d2f0a4c1a08e831d270a4c749887114f6221c161881f008e0c6a749c2931cf60adc030881f1d2621fa40fc2c31aba207c0474e4d85260dcc1a08e831d2e21ec4a2876912fe39344da4e9785260dcc1a08e830ab239ec15b80611d32393474b89b49d3325fc74bc76912763a4e4448e929c9b064437a834106e60a4c74b887110f621cc4438945112a0c6c3b480d7146639343a687510ae2196425984e89d2f0d041b982930ab239ec15b80610cfe222c749c31b100e0c6233fc19111a622cc5a687691466282404c85310a5a102c2a089e30cfe20dc283861107b2194a33fc67f0a0a13442144e8b8ab239fc6d54e89894e17ba73fc95f10ea391473d829312ca1fbc4ae888906e60d0440683b106360c6467482b704e605947444ddd9d0e07f21a4c2930ab2266c1b9834106921da43ce879f127616bc2d68873111239ec15b831b063201844034bf7932a0bbc4ca8ddd1d163a4c2ce85a90f323a5c5fb88970dea0c4c2c0858306822d4c73f8a9a9d2f0c4c37a82930f2a0cfc67f858319d20d8c4388873046e221c44a831b01ae3a5c37a8e7f9b020ec413d8e7e9d2f1d343a8866309d212cc2b84e93932a3a2c5fb895f1b553a2e74581911b5616bc7498e959786160c5a98e949d270c4c3ca8cff0b060d8c3ca82370b060cfc3cc85a90b3a064437a83131d3221cc44a8d8107623a4c13d8e971cfd3a663ca82370b060cfc0c6818703221bd41498559062639ec15b806100ce3a4c74b8e7f04f61bdc37f83b1112a222418d831915cb038c57281fc9cff25f473f8a069d2f195c3a64e93940239fc4bb4e8b9d160e1c7494e958dae28c437b8a2e9d1715647454e918cba1dda5fbc87517ed37766528e910b5a16bc4af88751cf615646ee4e918f3625943f78e91070e2032749c9650fde2032748c559132a1e6c745c95f12ba22244b287ef1d153a3e47d85f09d1b14fc22a4e8b90ea39ec149837306820ec467482b706360c641398277030e3a2603080e310c720cc41a886303fa1f74743c4f51d0b186441b4e8380ce3604740cb59056d39fe2a1852d0a52025c04a80f50ae212ec1e8847700161b5c22cc625040a1a821a4c9650fde2574444895f10ea0d041b9855919d220341a4845890df13c428e480d8682052c1d9434986920a4c10d8373063111664af88751cf625943f7895d11120a4c1b983411bba0ec418d831919d20adc018804102ca038c4198835108a1f7443787e3032a0f8413e84590d7613544064e7d89e220da73dc293069639e603482b69bbb25943f7895d1112257c43a829306e60d0418d8319056e0ec402080e3048a374a6eac22b1baa377451f4e77856e040418d46898d0a12043444e759062217c0fe831d0082038a739c85f14cd39c630e86d50ca53866007842a9bbb38642be8ddd13ed39ae35d84d50e4d381630987031c0937764c582f71bba16bc2d68e398ece24ec4a2887311121fbc1498373068238e270ec19115d233a231dc1910c7537561158dd5147d386e4b287ef12ba22244af887505260dcc1a08e1a9bab375470cc57d13f5375614985590afa262c6ee859d0b5e16b42d489e90b022a6c70e8e1913de1b9c1b983411cd637543ce8897112a21d444482b706360c640208101100f093c4034e6b86820a4c4af895d12ca21d444487ef1c730adc18d83b11b020ecc02080ff04e601ac40b88089c3b0b6c17a877b0a8625ba70ccddd0b3a16a44f48a9b0b06160470c88971246257c6ea86a90dae2d4c4f989f50dee31326eac795067e08dc1b983b11b021e7413d896f0dea27d42a18d130ea237542944e19832222dc43a8ce9067e1e5435485830dae30c44f94ddd852615641b9834105de38743cf4b0780823862115c22b14410c564468964845729041498e39062a265411582f71cd6168c2d785ad13d6286c6ee8a110ed224ec49c8b0110e62bec58388091ce223142838509078601843ee816717f139161498e449ce327ac27a84f70fba061c5fc4e6b9c2226526eec2f70ed224ec43989030ec60a4c0c88ddd1c630ae43ab85050c6d08ae11589f9143629442d18dab0b4613cc4af896511a61fbc5f789810a862cfc51a87770ef6195c16d837306820ec413d8a4c845708ac72b8daa960f0e143ce86f50e0638c450a467f830e0634606467d906e230c33f856084df019c5838bee84572574461895f05260c4c73589f7143213cc2d188370ac6158430880db01be037422b8b3f146608ac5228e310da21e5435281190462098c2ca8211093205cc329422b87922574461896503ea186c22d845d0cfa1f643ea87f914ce0d240c6826f045539ae72b8e6b142539be27a84f70fa939ae59f8e6b12ca1fbc4ae88c31112257c43a829306e60d041778d81063633a415b83190762036c06f8187031a09cc0fe886510c2206c03584f30ac220dc1e487dc9cdb319c4be4e6b92ca1fbc4ae88c31112257c440887505260dcc1a082ef1b020c641d88ce904f6070c1608e6b0a8625bc27981f49cd71ddc3bd89310cae28ea734c8c51ccf13cc4f84e399c722882732c59d00f22b6a731c5010fb9397e3ca85910dad38e671c899495fb1d9c57e8d9c9c73290471c8e571cbd398629a87769cbf2cfc5164e399c72288272ec5371cb702642964e399c72) (q (ReplayFast.packedGroup 6 0x218e43a829313ea0dcc1a082ef101a0ec415b8ce906360c6472282730082061c4318ec69e6715641498f331b5616bc1b9834105de09ec3ce83b10dfe1bdc44b889510ea222472282b719d20c6c18c80410202061c5724f338ab20a4c4fa897d06e60d04177879f16ce1e745a3859d140e3b242a189b3164221cc4448e7b06913cbe26b872c9e0f0bd41b98efb13e1201e4038f07147d3cb644f88f29e0f140c18f822b0f8a3c1c796895f12ba259443a87ef1e5e3cc61b98e2186823882797c8890526285c1b9834105de0ecc1d882b719d20c6c18c8e4502a209cc020818700d6204c42e87d51caa07f2796cf0704560c7c3e282931e560dcc1a082ef04f61e7c1d8859d0b46372444b897315b6220472e8079058626a2795cc2d142d3c1e115831f1e0e3ca64b287ef1e393c1e17a87c506e60a4c3cf879d168e168c2d78a1706823c7478386ff112e1ffc43a883506960adc02e80e29e4f1b243264817902e01aa18fca3d063e0bdc4ca431f97e60c7a792c6531e47231c3524f2180d230ea78fc2a70ec13c761b98f1b8682360278cce0314a10c7e18f8f1794f228f218fc31f14413c5626986af0e4d3c4e1528f118c4a1d82560c2a515813c3e06d8562863f0c7c6d54f0d8ffe20fa785c1b705a13c26085804f00e53c1e14983411b020c6c782c88911290c7e51f85a3063e3c0e2be8a129e0303a400548078afa28fa18fc31f14410d2614982b706360c640308129100d0c7e18f8dab0b46263c4f5834914313bfe6de85f69dfb36f42fa4e3994ce372e42f81fc8cff0f4425d841c863f0c7c6d582930b5e16b42d4867f1336262c4c28dcb0ed20e0c53a8cfd127624e4580887314f6207c6e38d5d00ce2fbc53382b902c63aaa33fc5ad0b5e38e42ac8a3d06930dcc17b8e03127621cc1a4431f8cfe0c7c4ca4bfd8da2194a18fc31f13e10d2e149834b17f90c7e1b9831e9df70a4c751431f8ab228f403382f505262fac49d8873063e0ae233fc9950cfe36aa77cc1f10d4119fe2d785ad0cfe38e64fb82f71c7119fe11583731df221d433f82ef1cf519fe77c8b4d1c0625fc52888750b521674149834105de24b43e88ce9056e28cc0c286db0cfd3be62d4859d0526222c77d834b1df20c6c4bf8a0901ae02642b8852d0a620f4425d854108393bee44b888b0b5a16bc2ac829306820bbc1d8831b04e6299c41880e31d8e2c147624ef985ee1da455d8e7a9def0e1c1c28a669c2f0a6470b4ef5891613a2779c34702a60eca115c22b14810aee4f38c67149d08ae51082bb04560dcc7778a129de321ec4ab8b389ddf168c7754ee5972e1e7a771c4ab079229a2760c125008e038a15dca410576288270dcae9056d0aee15d822b06e6265470d8ec105b60b7c17b82f51dd616a47728ee30ef53b964da8ee512fd3b067608e7785260d3473b4ec18ab20a4c1a68b3912a2252c43a888715f60adc18d879f008216bc0718833102e3ba40354e1b9d820bbc149834d1c3626947768e7786ba25444a58875110e39da776ceeb0ab20a4c2d48b391dd227a4596896f0a862c8270dc5590526386c0318ee91dd73b443cf406386ba2db40314ee98b5a16bc149834d167225444a58875110e2bec15b831b06321e7402e88069c37386c7688b669c370afc2ac8ee10b3a386c3cf4ec19d8227da747ce8f12a9369633a8da49dcf00fc27e851c9dcb16742d48e5d14113b8e29a854b12e13b864d2896f1d9227a276fcb4d1db53b761fe86549db71da451e4ed991fa1d8276bcce91c8a3b560c38a7e9d9b13f4023851c8577290411583731d9a288200fc29312a2252c43a8837110e0c6c18c816f0d0207f400f818d01c6018415d4ed3968e3b4675e895c9d9f20bc3fc4ecd9672252c57d879f0b5a16bc3ce834d0526221c18c824f0636254443a88d30ab23b143ff8a67106a038c03482bb0a1205947554ecb80d20aea764c5431cb53b1e1498e7b056e01840714ec589ee01842844b418b762d02761c4ad0a353b0617b8bf29d7f24ec75ecb2d16713a262d68e889d7736f42f74eb980ca02e275bcbc30f29017e4028a671d562f9428383e907c21fe402f87d89d6b3aac5d14eb38c2e18543ec4eb18b5221ba115c22b14413abe51286f7144508ae1158a3e9d5b2fbc755c4f509ee1f62754c879161a21dc5568e969d4f0f643284ea58c3a193a6eac80510121f741ee87f8964321fc4ae82c30f3e01e45904349863e2fe2115cdd504560d245204ea386823a0a748c5511d213a862788a0c9d3f0db44dc4e9b960630ea613c7f1184d2fde2a18de486932fdc1a48e9b05e6266a74eca790f3d3a6e1a48bf705ee28f274cc3e70a153a5e1f385070eae2b8274ac24b04a6071a73fc76912762c0473f431f8ed224e457d879f0b5a16bc3ce893b10e639ec4448b01030e0a4c67e831f09ea141c749c3c311890c7e3ef87dd106a2024071824f063d3a2e40287f907d2143a73fc80510121fe41ee87dd19fb13dc0308be487bb13d41ee850686932fdc1a485591cfe0dcc1a0879d19fa3a5470e8a3c9c9b2d344454cfd85260dcc1a08e830ab22fdc1a48e7f0f3a1bd474585a90b5a16bc2ce8cfd19d221c443d8873110e251444a831b06320ecc1d880d701fe093c136827b04ee1da4525897f14123a4c3a88805136a1fe42b8809908f612cc21984e899fb15645fb83491d16) (ReplayFast.packedGroup 6 0xefc2304d5b89e6356a7c1c08b0a39356e0338f82901b0dc44064387870e356a800c2f915753ffe279850896e71bf45b94ffd876e04141d84ffb8f7a1eba7fcc48318913fde7fa83b3020630ea7fac10718753fce2a0852c9fe31bf42d6879a9fdf09d46ae8728971b16ec5c64fed8b8a1eca7f5c19306a20ad27f4c3891aba1e727f3c37905813f960c88c369fc7050c09e83389fc3173c55f4fdf80f2051c0654fdd969a2faa7edc8b308553f6630a86170fa93aa60c88ea905713d960c883e715c20ae43ab8f649faf2c0c2874fd58a863f4e184877a9fa32f4401b841c9f9f185430b8a7e926f24dc15b4fcd84f62462621c4f100ce310c6274fcb85e20d047d64fc982a623445f84fc782a60d542fb8c810f193f1609d85709f873b140c9818b00d23f061f483e114fd3efe3f8894a9f7b13c46278a9f17dd3eee09b815c98eb08f463a4c31832630c27dcc6d50da600b27dbc029004e1bc27dac66308a92e863ca864f02322e827d9c8c511b93ec62798bee9f5f25443c34fad89e2019c581850a9f570f2c2114fa9821e0cea7d3c2c3154b2a9443f4fa5866e08c419e4cd1810633427d1c72715ef2bdc3b34fa186aa0bbc0c88f949f3f0de41488cd114e13e7630986f70c663e6e6268f99920624827adc6131eb6328a1acc359029a0ee27cbc2c3058a0ddc4024f95916e21d47c9c6351f231d6415a4f8f87260cd27c6cf5b0c653e2e08a802c9f13185c14a883694fb062c53e4f8786b61b143c34f858c2e0a544624f83869a3e0615b8b05960a14227bfc13901450b16161825105893df602e8297056d36ce3af8db29c3b0bdc70e4f7b8b1216140164f798a5e13045bc4f7789862de27acc45b15153b4e27985629d0b01340394ddd80c6265210dc21b06312aee0338beb15760ada10dc165043607f25c6c6fd081e2e323f6cf5912a508ae27887ec80c708ac6e58f3d1bba0dcc177834d05263b4c59c8951129621d44438afb15c6391418c831b070a1e740c380629bbb3cf41b98e8505de0d341498b3912a2252c43a888715f62b8c15b8e4506320c6c3ce8b47030e0184094824f101200cc3ee88651bb93d4e445895f1ea53a1617789f5069a0a4c59c8951129621d44438afb15c60adc722831906361e745a38187008204a4127880900661f742b98865142e07f42ad8e849eeb1ae43934f53863219ec3ce4f4f882e002a76dc94b113e15825cdc76709e22e6a73ac88d12ad38e606f80db00d508ae115899497c32c3441c4b9d84ea0ec2340c2f117c108ae76d82931b963d3c3408a4d06e60d04177822a8d030a4c51d86810a9e151429d8e7513d225c41a082ef1ea62d64774468194761f1c2bb8b9d0d0221cc44a8f528d03284c2dc85b71c8a0a4c2c389f109e60dcc1a08f4b19d2225c44a8893030e20dc4448afb06320e143ce86811c7139d614985bd0b7616cc1b9834105de3d2c44b8895112621d44448afb19d20adc722831b070a1e740c381011ce93dce28b85851ee310bc7b7c3cb08053db643b8aad19453a660338e989ed7203c2df4f69867e33a27b3c58d1ac93d3e51d82ef1e9d328e0c88ca29ecb2c142854f638d5628e27b0cc4114713b6e76d89949ebf17342e4803a9ebb30245ba8c40845708ac7a54f5b955a20427acc9250e4d0e161c28f4d8dfe1e727a4c58d16631b945984f1987ce302276dcdcb05de3b6c5268f1906e63d3276dc2ef1db63d227abc6f70f393d561f486bb0c753d4e1b98f4a9ea30f8c28340638252018a7a4c2ef1e923d3e1b98f4b1c461e7a7a4ce1114953b6e7a483731db63d364a287ef1e9508ae44b8895112621d44448afb1c8a33a418d822b06313d2e1a08e4a9e930a4c2f58a4b05ee0dcc1a08f490ece24ec49c894510e6222457d87ef056e0c6c18c8b470f3a0ecc0818129049e2c1a7a4ca4b05ee0d041498767127621cc774858713e93d1e35f87849e170a94785434f869e1b043c34ce791be234c673886e9e8b32043c24f4385f6054c1db4f418a82396a786c3cd091a100a747ce8f16713bbe3fb87fc9ddb054c0354eeb81ae15c2243c4d5090e1c9a206c40d1e713b2e0a885f09cef00fc0474dcb803e2902583cf0d02a90c7e2a888e6803f007c510422b968e1e740c38129049e018e53386f71b95007e4ca822b063e2c1c1b98eef069a3bac2d785ad00c62ce44a58afb0f3a0a4c4a588870632093c18d895110ea00cc3ff8a6710ca20d400f84f71d56038c0c38eca80c7018c77585a90b3a3bbc4f58ee105be39dc7764ed18c9e194c32e840080c73b44031879e9dd30bd45f04b0784560d3414985031e7a168c2d7837300c60bbc73b8b3912a2252c43a8887056e2c1c18d406385260bd403185a31dd13cfe02d85169e7b0dcc7754f3b87fa145a79cc4fb0a353cde4398b209e6b2cb45904f33967232042f74efb927e28b2431c2f11df5201e06880d302220572115c995063e08ac4038863147d3cae1838b949e0f13c428d4ec781360b4a431c2930f8a218c763837306820bbc13d83b1112e2254449887511122bec15b8ce91c8a0c6c3cf879d168e04040c381290b461bfc73ac6f71cea299a763c29313ea285c79585a309e60dcc1a0895d167e231444488c31462184418c81f50ac207c452184570da21a92431c5591e0e3ccc4af895d12ca22243f78f3110c531fe04c854318fd)))) (q (q (ReplayFast.packedGroup 6 0x356e1498d5a95770bfc55d4f9f85ba3e7a7f2c2f71fc9310e1708c42928f0f3c4a34d898ebe3622869c61321a94076178901c9c870bbc7214de1878a37826f3c3c91bcd36d62628db4a14b18948694f8f85463e3a706c61f1c19190632090e282e705cc8524f7f80a63dfa8b2c451096a115266eccdd1345458e177893ea11f014c8475161833e194a8afc82d11b14576183831ea2b7027c84b51598b4617c28abc35518fb0b7463e50e7a1ce258a8aac2a90ec130160a58c04a2a7168c2f75053a0a61c9a8a8c00f05f607328a7c2a307260b428a6c00500e53b5e7a883db1dad452e1a68936a293019c17082b6a28f0d1c7e6514586f22b645c74fdd9fba25428a1c35512b145061bc82c0a27f0a8c478513d89e2337289dc92519bd44e616f81910c762bfc674513782f606fa89ac20f0d413ebe1aa8fa11f5d44ce0d982d0a263001403a4c1b86da306a897c01100c2354213ec3b30772092413e4d578d72355c283491d87ce2f7a383c91d0e0d44b630986ab187135ce1488d72a257001c039512999161e7270cc00f05f6054c13d84d70bea23dc47c8855116624940e68e190c62305a0d7c84b035d449e1f48ba28447088c11483b8a24b088413e51238b5e44861be879ea0f30bc483c511f860e029288ec6bd0ff1247e37b891f1899446e0f781ed02e2068a88cc5a3171d413646f904c956b1aa455a494787ee251a095c12b0a39445e183877ca16309d485846c18d8209e43944de385a6378c16b511589e22e8a889c17906794446173806706aa0a445529104a21f019c15e4ec3895e3b0a5a0cb8b15f62d025c4c00f05f62e2228fc3bd0a3d44363c28bab87b22eaa885cb6b1ffd44261a38786a20f0d5c1d844a5894a12bc393510586f22aaa63dcc7b0761440e13d83b8a2030eb460b50ff87a61072211c3d3084543f611183b083a70b640e982d2a1f71d9455e8636a1f303cc19d50f78d6618d287ac355056d2f7e35c8bde99b71ab466d50f38ee607b2878d055076543be0a98c9aa1db0f3c20350eb965a3262874c4d707ce1c9c7cc8632a1cf23ec63350e5879e100a871c3cf2159438602a876087130e2437f87a2a1bf0354069804d015543762298fab08a9436e36983f50d3e130c1eb4bd583222f5449650d98cca435e1828778a1ab1aac3415097a12e0b5248cc36d05322464782cf050631434e10786a4923b1f9448e50d18b521e6c28d84ad0825433e1ca87150f6d3d361248f4ca19b006422750cb90d2258a864c6210ca5431e24e81190059398e27f8e62824f230c2b08ed30f3e12ac0938041020209543ff880914ce20d43ee8eb301c20a7c46250c58b1a340c5a990c386be1e52860c4f314bd3e4645b88751f2218da85fc61f0c42002a85ec79d168e418c1258a668c5b18b47c850bb8ece2af460450b980d23b2c5be8c3a917f118c45f883485830a4416e82c0a143135485050b78f66364c16c50b594060b0c0418978a167110c5e550b184f22a2a79cc3bd1e713ab60338153213a02e475687f5002942be08c810f06713f0e7e18c3aa15b126c20150ab8b661e6a854c48d08e9429e11b8288a14b08bc1084b1b85c60a4458d50a38b7a0df43d150a18b5217ba53ec3e907c229f2091c0810a3a048c05a509f89e2142c0c8909d07c20ae415e8759052e3fd431a87dd04521ff284ec18b052a0ae284dc08301694266331908ca12f416c169509580ce2c2a849c66515cd3bc67788ae2a1231eec3d8508f827202927b2c5b318812c2e1f38b0b1ec942362a68776a1170d440c982bc911f13e42cf851a871b223c1c6413181ba0dc40984fb589ce3ed2844c36b0f6540ee0dc82672075421e2798ba2a10713e48414f6583223d943ac8ae0a10b09b41d850838b661472840c153016941fe37a86a0a0fb0d4483dc2751b7941e680e875b17dd41de2f88c8199022f8a83ac36b05a541ce1c987b0a0e316cc3cf506f86aa41b66c08bad112d41ae3dd87b2a0d313e42cf851ca0cf131434f50658e2617643db50638242048c3cf506184b60a2282fc7b70e6e1eca82ec7ef11b1416e13281b890b32efc4158858a0b3099c0dc505784f60d546905055965a2252829cbad1245091e128824682d705ac0b182b4848f091c1d84bfd8c3a2ff227bc29d09ee2312828c5f7094a136a827c3db14fd41364af8b909e5f09ec797502380f2408a721c3511c85412e2088aa3954606b2824c351056a411e10f83b0a08b1c243e950438a6e145a820c20d06793bbe7778010a07f1fec40e503d8fce225281dc25f0d4140e642681aca06f08343534ccf9102333a81ac269074940ce1068395067940c61aa837905220b744af8965205f21d444087ef056a0b040e1902aa05b16cc7728be2a0570d541d8502984260cea813c29105ba0ddc04582c29dab063476a4e7986a639e25a5c76916960eca812c5bb081e146a811c14701992fee16e836d17f540863cf8b471ed52aee1aa8aba965f2cbc52b501f8b3e313a80ec3552037019c80a50198cca0c2a581c06716062fc280bc77b0eee197c1855015856e404e43a901192a22f8a807c6b90f193aa60338ea8a01b29ec479500b9d56299a804c70110090e2e1c582c3025a1e7a803c6c30f09401602080e080ff0e2c03f82c2a007134c5454c5198a2147a771c5a30f3e158c1b580d7066d118603d8ee2877f) (q (ReplayFast.packedGroup 6 0x4b445dc89cd144e218c4bf52d1928a4b3e3f792cd9442271c78d8978a597272c512886312f94b264fa84f1140d4b1e59d897ca58b372c4e352c3937e13c44de52c188864afe2178528a57b24ec5809182a577167494e52b9916e4ade9598a2ca56b22dc5168a3f25674a2c958c6371b4a06444cb529da53a2af2957c6b31fc94ab651e92ab97722d348088a3ea55324e4953cafb254b4a543cf4abd94a629543b28abd1b4d4a8e9458a2d21f628f2950ca53174627ea94fcb4d24fd4a765a1927ea537294c87d8a36a51328fc9458d8d147629049448f60a533295450585a914514a5e94a8a40a5034a045005295944216a45015293949e281c2d48a24a52329045108a03132a28e44bc8c251c464832947c1bd03054a3651d8a2d132a377451c4b75949a29545058a47146a28a4355863316ea3092945ccf314594a264af9287916e18cc51652859496291466d89f6a50728242d48a26a50316a450f527f8eca28f293ec61321f549ee5008a071812281293cc87f12761d944da897f1ae6282293bc361005949d621e8493080149ce2eb803aa4e304fc09c833ca4df04e402980aaa4db03546c1801c8393064417781c887030aac19e437f86fe0e04533526b869a2742934c52f0a5a130487f526787ce240c580887d09eb2b84762850f09ea141a932c7510e96095c116865b050d498e624850709e627f2930c035006e1c6a92fcbb11671476626b91d89ddf05440a98eee95ef2bdc60b43e581b60f9292ec2fd1c95496e04a8058a4b3019c4b4525781260c4292ac6ad20ad494e78f800a9f37328c3558f9aa4a304f4151833d1ada08c4109524fa0aa3882926c0f10075492e1b592499c42271a848c7112121491e1a68d54909314cc4245245873600ea039c517129e01ca921c0991cba0c0c920cd15247f06d416b523d8b9e3fea5a2d22f0bbe2d1291dc86312f12d165a2922ea09f0f8c827523986aa0eca91bc8ab0ff948d647d85f4a467096c3a85231898a050c5654eb9829a3ae2917c09f0a6148b63a9874b04720a1a108c473042148ae13d8d20a4530d146de52278fe600525a4cb492419482e388920a83d707b40f58235051148961c987b696c72d8c2f950098e064022628c4f118a21d92911ccf124161ec239fc7470e7e0902910c4f317c9210e1aa824707620ad482481c3035a210c0ca521f87622d6415a521d860e0c1400c521b8a6a14a26b1c35f1ac548663de8d5ea42f19a42a383050ef9485617f82e912d1484e0d9800aa423151c3318ce2a41f0cfc1a08b69138d38d61f38e35188924ce6518aff1265483613d8f42a4171c3c01d420b841600ea904c5e30f6d2ba61798ae917f139361b987671c9a0c62903c5d10075481638d87b6a1fb0d841af802c9b3300dc6cc50c58f76411e5e98f9786be3412042c0851f2d302e3e490c4959b184c60586b31599246e3ce8b47123508a611490fc844b089482341a785ca0a6c0d38fe6a40703dc016813b06be080c19a5201898a00ea8ffc331239147f636586a2a3f709d4127872aa3f315fc2bd802ca1ef184c87b51f78476068a8fac3031c8d47ce1788f7ca3e3176c01d51ef8fb21fec14a8e42a3db1ec487182d8a3d70de452744eb8c1e125427551e98b96357c3d7839715aa14a28f3c7cb1a25479630f800aa3c70dac3db4ebf9d7e295a8f0c6d70d41477e29485310a82028a8eec35f1535476e2ce8c66a3b31ab43f68c98a3af12fc8eac57115ea474e0879188a3a301340514d6d828635b28e7c3790f450846352869f04c608428e5c69f23961a8a8e6c8151039472e31291c984c2084268dc6db1a362e8263ac3fd0c9a19444a78c74a38f193432a84550c42005c0cf51c589760f4423a51c38af200b28e0c09f05b146fe154800aa37b001c0525189827246228ddc1850481212620c85289087212442151b98736342a1abc357236f09e41d84fef8ff220141488feea00b159c2b08129200946d638787aea36707c412051b185021d428d7c13f00b13d163a9874d09921aa47a285ee83bf077c00c51ad89663bd28d5c69b0ae10246048800aa3531e145cb8b8ea34f14fc33f51a5994a2e5c88451a38a7614a28d0cc8717d1467e11d8334a33b170c01d44ab95f6227c3cf879b0ac20954255891aa337123c23b519985ba303a8cbc9c50322261a8cac2dd05de26128c9c13f073946462b8810f01e9463e013859aa31b272c35c89c4a317019c8a5518980a603d2882c7b3220a1eba8c3c2e706da3bca8c2c9dd195b0f9c656518393e22a0683c897889eb13d40c58a80a303122c2b8810f092a166a245c4b3091613b28bfc3670ae2043c24c859aa2fb054c4688beea2f706d4168508180ce0bc48405179822a0da28bbc305067a05e40dc4f4b925a2d647a55171873245c28bac5dd22e71c4c3d751718e2a1ec28b7c2690e3545b616e82910106019c0a98aab104a02d28b5c29109e2019c1708aab154221fa552caa5155545a622884530926101a8b3c25b03d9441609f8ad4a1c7099c01d50db814214b286acfa113293e7680e89789beb1d5c6fa4ddf89e2377a031c1c100c53aa617a8ea89bbb1aac7ce4c438f2e3772232c62308c930c6173910492930a4462147198d6e30c238bc2a71291165e38b80390e31164e2c980290b2d375e27c8dd680c71e5c031401f8f2e007a232c46521b5) (ReplayFast.packedGroup 6 0x301c94dc269074535ee102803b0c4a35ea603c36b1aea116497c8b5f04b64b9499f800b0c221d7c2b6866d00b20b340f2818525364bdc60347cd8afa15cc331839f0f9a3c4c94ec13f0276002c1538058a0df0b3c9aa935707de145421f84450886101424c8f71253a4c44837866926da09a43d4839d23261dec09a932aa6db47e42be857f0ae60dac22c87af0ee24db409f813b001601643af828f0d4207c451f89c726df0d3459c8e7506314db60ae839d01aa4b9499f800b01524dae3af856d00b141be2be857306d61f4c3d78269073a464c09a80cd20db41bc4e78a2914a226041a0906ca0df4dac4e1896b20de27329b5c3470f122cb493c536980b2002a988c39b07322a3497ccd7500754a761679355087e111422184991ee21c2452e84070ae614542be91f91aea1c24564866706d646e494e839d232604d40668d8f1dbe225c966529d8e12098412d92e50ea218949884abd96722712202c2cf080a050c2b485d30e8f4cfc01d440589323dc420284430a51101624c84091e1a15fc288852a859f10142b98747157a050c9b0929d157a050c3a384050afa14442b984991ee2174c297803b059e4be41cf42cf89323dc42028511253a14bc3a3866321ca0b3a94ecabd0b3a1d1c202857d25391f361d187cd246709a49194abd8e8e10142be857307b22af49aa866925c54d5624c8f0d26aa100a9b3c77b26cb0c1433752e39b9627244e289cf0d664b8a55ec74709323dc420285110a520f642be857306d62af2295c52b25ff46242b84747880a15f42b9849907b21d1c0a187ab0f5a1764989928b25fe00ec945825b07321d449b2800700120f3c65b536587b2100c3348a3f25d61e1497e8951112a22dc31989c5135a28c48a38992a6bb1d849ae805526554d76055932b819a0c2a97fc5d90f5a1eac0a1803b04b61d4497f47478e8e4c0600383cd26a51d1e202936323f215f428885150afe15cc24c83d9080611149ae93650e8e198c334839d051623f43b08627030205dc98752ffa5fe301a3a3c36b073a057476c932b0e8e33b425f8c5726a51d1e38786270f5e06040bb874704820cfc9b38a33139a291452886b326022ab46d253678eca24ec5968789145241b44c0536580764d8e01b813b19de15c29aec4050afe00e401a8cef0ae2015c07a4c07946629445ef8a4a880b12641b38405178a43b4204800708864d2c603935d0ae14d862f4803907450b3e3b082cf073d4d769ae8143074615dc1cf8143007217a49afc761059e14ba9aec009000e4d6e2ec91b9196d4d464f7911514654d364848aad161a2504772c76513ee31245044c0789321024222844321da2f1497a836706d60f64603935702863b9401d92bb0b86174c3318b75a69a2dd2772d351147e096c1348039028616741b5935b0bd217f43a892eb0f0a3b945db535b84b609a42e092e31b1a4d663e68750a6af0d9c5e29355800e4d4e9a58570a6a3198c9a7ca3f269b4bac971d28b25c54c0e4fc8a0b222a2942971c785250e2542603c00726960dac2b881430f561eb42ea85d90b8a00ec8dc859b04b602ac08b811325161d4406692eb180e19a498189cf146a29344fc8a0b09e24b8a603d2eb250a485449d8903165a1e14603534b821e04ec07a5349865a1d829a3c3f100154d164d9903113314d0e331871c9b6b050c6da803a85db22dc5a686370ece26b41768976a68328cc31b890324f14cfe1348dc52395210e0b58842a63f294c98f87669ea7271c149834d1ea6442299ed32914814cee520879f12ba2cb43c48a3ea67314c429485431efd491e49d8939165a2bec3cf89d1248e2952998d33114a9373e5208a3d1b9e1e7a998ca4914a62f6c527526b89de131a6b8ca3d0eca49ac49c8a4714aa35c4526526b8eca4cc449c8afb0f3e49aa99bc9cd14a6018c4cd5331a6621d92246c48d079a1002923ca49248e293a99ac9cf18862952999cc43137d4cc649d8939165a2bec3c3879f265f29243568a4ea65b4b0c4df8c4f12d531661498c58a657033416680d4a653310c4e353279b962742992c03907394a761b583d925394c8e1e6800aa643002c0269096a63f0b8c4dc4b878526221c5c3531d89c200ea98dc04d00154c662e9803a957b2af497b8a3ca62f027c005531580a60292989c43f092613a2988c7470cce0684987c36504814c36079800aa61725743cf530985e60b744da4b75946a291c3098b74a60f28dc4fd8a4913ce2954527861312394c161ec92ba976f294c5db8a3714923024527410b809e042a981c761051e28b43198f8d155a4b0c980c95322114bfe3b2893b25fb240c97e528593ee294450484f125094bf65968c071b1a1e12603ca35148e301c52652fb9b1a1e1a97cc03500724bcc29185e89b5329546d48da714c2442297bca792549369e6d38a54a5eb10fc2498408880b10bc1e58404a5e70b343e7877aa5d736349758a34a5e308240c152ef872e00ea976c59d25162904516879f12be22dc3198d8d25d7291c3558a4ca42b48543b352e9a51a2902973c9cd137a40044b552e584d2098435052a3830a4a8a971c6331f1a242c14c87ef1356261490689688217042c07a52e18cbe4b1296fc65b25894b766e589cea5b70a4c5c352d982f61d8296bc2a50ec14b569248994a5a7044496989f725a34b445dc411181a2034c0888074a5a7))) (q (ReplayFast.packedGroup 6 0x4c1495d42ed800e0dac1ca83931dbe4e0c01d815d01561d2425b85710ce24a2c1988325048206140ee80cd2682301c17690109ad30b241e783cd03c635a454d92a32713081c35252a39ad2078c54d92f505920f3c1e583cd07b24d8c1af938325464e1e66383a4a547098412d92a3048135a60f182c9079a0f3c6b492bba57615c29c2c73f048248cc39d9278a5770cbc3b04d6983c60b241e683cb25ea4e0c1e783d902864aec9728d6914b94aee1b592baa7070e541cb803b0bb21c3c26353818cb6199c201536382864d8a929ca3d24a63732164c2c926ff15f4956537d855206829bdc75f0c4a4da29bac63d26d72a643b0535b80764d262ec87131ae94ade986833aa4a724ec48192b69dbf175429442c983c62f145e5863d0cc219641648edf24a54cde972820726671a8435284710e393b7e2bb8cc71dbd4b4e0338978a4a7494c5e250a5a14a002a95ec13f00754a76107800aa4a7331c76f8a9b21670d7c3e88eb69dbf3b7c51f506d93621ab44d94edf947a41b46e64db595360d7c75b42c9978a2f2c32c8661088a192431e8edf03c612641ca828b059e0b246da8579005a35c44784db5872a0a2c4cd8db51536477410382409b6b0e5c1ca859b01d64b4a164c395051612641648579005a35ee3b08d71865a0c8412042c9872a0a2c1cb839309320f641648a9b06be4d2412042c9861a166c164811321bd0b3e2ea8d70859328fc94292bd0ec9078e24c82cf0c7a192416492e503c636d46bd865f1da215cc9624db5801236d47a94d7b83c60b24167863d25ca42cc2b98d7b028624bc26293190bd142ce76f81e305920b3c31e92e507b22f2c21786610cb241bc294930f266e44549998a0ca0df15a434f84c50e393b7e28890b29af7078c16482cf0c7a3b7c28a857d23f20e7c972906f0cb64a746bd9252a16b30844df506f9b96273c4e6898705ee1d9c836cb4d20213b7e1ec8bcb216610bc33086590a524daa0f1c2c9059e18f497286490932266c8378f5303c6195c32f865d1da200742b985150a2215f48fc8761051e23f41b5839d23260d941458135048203340f88cc926de28fa664c9c31342272c4c3896b05be42d45a7920c933715a43d6869e83c70b24167863d07b241bc7a981e30af215cc2bb8bcb216611143308ed9133604fc09a830d01a628fc6c78edf12a24dec59c931093374b9466441e385923d4c83782cf0c7a4b944cd83fd0a2a14442be8ed903c64d6a664c76119924b4a0f1c36b073a464c8368135019a078c067535b85920b3c31e92e506d60074836830d232603424cdd06f05920b3c31e8bcb21661114330865925ca3b644cd52d38ae24afe238803a93370dac1ec830d073a464c09a80d31b1e3b7c44b899b137a262c71089f49337363c76f889725964b4c6e689cd1c42266a837c2c9059e18f497287611ea635c428891f90a5a04fc02a8d7b00153d4e003847326a535c65e590b3257d0b26167836b07b241bc16483f726b635c432b865f26ea4b842bb8f52a6eb1704970537393a627b463389f4a6c3372c9afc9c318ce26ea9aeca2b13f645f44c14d71a6b60b3c16483f720de050c1ec8d71080a15dc9b052478b8617f42fd92469ae34d6c16782c907e241bc0a1859d0c920dac2e985c100764c4c130825b1ae22a6c120879124664d74873ca5313c6292c51390e70f3d4d763b2893915f61e7c4f38a2b18da293a6b8d06f0b824d6c167859d06d64b1432d8d70a6b70b3c1648009000e41bc31e935aa60327c451f8a031892234c4a88a390f0a1ab451d52d392762c043e6cc4914050b2616787cd0ae60b2497087cd0afa4dd2164c7cd0afa144428a857f059e0ff42b9906f0c7a17543d585d926264b4c32f877b003a1d8416481431f764d72969c7ab26e6050c923d23300751f3683782cf0c9218f424c83d9179642cc7688445085e198432c87cd248e15dc1cf935f26d5491e2ce836b248e1d9499b47cd82860dac1ec85d50b8a17643b087cd0b063eec96982a700aa014418680cb26014b4e1b591b901560c349695301a5a228f23e6c5d50f9941be980906e9ea74cd4987937d26663124469895116723d4c4e4537d9492283452784f119b510162028a3ca6f727341a68fd69dcb234c5a68ee49faf27dc4e6899b12fe019c17a82931fad4de64fc911514154dde62a8a3ea6eb4be451e5373947a1d9449d8b2d26e328fc9b6ca3b167232644e450fb937e020c4b5506f859e18f48378ed90c9247e42be90faa0df0b3c324863d179642cc222842f0cb241ba9b5d33726af372c988c9bd25862e8a987c9bd188627ea97cca3f0eca4bce49d8b2d25cf2ce44e35279898e00ea837c4991da214a48378a9b0aee160c76c92f326c60dac0ae839d0072098412d8cef048215c419f80d72312033468392e70636222493c4b13962631225a4c2ff169141be24c8ed120dd4bce9b1810b0ae24c94677506f8a5241ba94dc9f9141626dc8b58980a1f74d8c1ce826104b64c3a837c3d90f9b4a14202ca3f0eca24ec5808b2d080a1e2222cd3230ae110165018c49069a26f2167c2cf080a15a499f81430746050c5534405880a0b3c24c8f7107b24d542218445087e4d5c2b985150afa47e41f7906f0f9a11641cf4c07a1f628d222cd29d180e4a6c6ba845900764b9499f800b25e64daa94ec037006a4a7438e8458980f) (q (ReplayFast.packedGroup 6 0xccc3b04ccb8ebe15bc6654d35855234d2a0bca99066d4fde15493f6a82b2a6419a5413947a2ee449d8903251628b431b941183222652a07ca2d0d6628e265ed33b1979503699d879a9aab0cfca068d549ec31d9c51d893915f63d845204d559aaa26d2a06d3090ece24e457d8a4126764ffaa05c379136135565228a4b1aaa294259ecc410dee2cf2a04c2030305501e14889b319462612a02d33b190d4a465208a3b27fa4a425a1d3fd168507460e8826aa80706444ce51eba3d626caa00c76512722bec9ffc79d27fb0de44d753fb82a625e29fcca432206265a9fbc20f06794bee94592eb145a18cc556895325f628fa6d2ca3f183b30746d24cdb947627c466d8a38a5e34bc401d53f58d3e4e6438e4d559aaa25445a68a5714794fce7588a029b77372c9dd93bd138a261c37b8f9a8bcb00e42f242cf9fda4c14167866922c64b147f6832094eb25444a588b715f629d46dd53f184d600ea7f6c2cf22c63fb42b992e0a7df480452053ed93e24f962788a02a2c7458c16787b90afa1e5424c8bc5153608ec31e8ed0a2c74f949828a3f059e078c9f29162a7d721d49f4ca2d125a26528b1c66927d2271c51d8a2d22c626529f4c7bf20be4f9e3d885db0bb22c529f2c2cf0c7a1d8432f8657138e28fc51d88fd1672255c3f793e3a7be4b529f0c9c727bf0db44d753dd832213c45844fed859e19745e54cbb8f823fb2167ccbb255a15f45e58661059e4f6e2bb92c4859f4ab42be83d9059e28f42be93d9940644544f853d79dbe34bc261841ca7ab2ec49b64b7fa4fe24ec5808b7ea7a7281462489f2a7a328f49e7c76512722bec9e6d2010f3d4f2e29693c9898210729e3c6ad0e514e1665293850f394f1699d8765278724e49e0cafb277f48043ce53bd9886272a9ddcc4313914ee6029800aa76f372c4e153b5a4023a7e74f89d0a5433a849504a7594ea271a941d28314a53a8675089faa16b329485a89c2a0cf11c483352f7a4024bda9d9c63d0ec14ec65018c4f12f14ebe5028c4f12f54eb64b78e4113154eae8818994a7530c7418d824d03f94e9e4c69103140d4e8e3d993a30f614e960338bb2a7471c5455453a18e2a00ea9cfc36d13654e761b689a4a68709ec4c94cbb99764d0a996d32d13412ede5db939ba6763c5a9ccc69f04c61a929cbd1f90ad200ec9cac7151b894e4e105800aa6874d0c51f8a3d0eca24ec5969391167232cc4e253919672272a9c7c71504021a829c6c0ef00154c5601d81b505a20b641819314a71712fc67753878b8e46729c2c37913414e0e1a6831ca7034c6c297420b8c4a082c3505343a6861264190938125894d4631282050d49495e16c82d124ae002a542c52f0ec2027c5425343a68612647b88403087e4d243848bc523f24d440f1905ea6a3176c2b48dc500754d36028800a80df01bc00553439976491a78bcf170f353c2e785800a9b4f28dc5248a551b4e29845f44dbb935a26c46dd8da0a48f0f6451e87651276240c51f924714714d064e289c9232e184c31b53058932100a976c373139d491e6d28a2ca4030dcc4e34cbb8afa2f12190c57317890b2655e878917d232ea0f1c49903c60c841e683cf24024d8c1648649198e491c976930507494cee51d86f714714c161b592a3067e0c941af85710b3a4cea976c36b153600b40758571148216743cf8d7b92ba2cb45f18a3e96ff1f344f842c983c60c8490083d916fe15f49a781e305920c841e78b7f198e47e4900936307960f346bd83a50cca096c3b0937d1ae135ee1ca9383180e2b2425c803a96ff078c190920126c60f3c1e682c909320f6420486630cd2491c5bf8d7b269d439e2e184c69af7331c1af83a525464df43b04b7f86d62a6c01680eb25da15c2190c2c903c61264176832116fe18f4324865f1da247e46bd933696ff0c8424c82c905da078c1b58f71080e100c2b9857d23f210fc10390e7266e1d7c3128b7f0ad215b490d833b067e4c12998c39126330e3c01d5305947e290464592a496ff1a8c1349343098a2dfc00550e7872a0e5c9ad432183c64dd41904dcfa632486a6bdc395051635ea190c49905920bb41ec84070afa4d3a176c6570cc6100a164c1e309320b241e683cb24024d8c176864907e20c8454d857706be3adc951803b1b9e13bc3e88c070f52131a6e7c2c903c648049b182ed0c920c8454d835f25460f3c615938686430b2417683f707e219240f1920126c60f3c1e684991b9e439c2bc802d0ec20cbc1908571233a4a8e130825b0481491e60392baa1cf0dac2cd80eb0ae2167460393311d3a439a6e7c2ed0c92078c164920126c60f2c1e684991b9e15e401692470ae20cc419282410e924e126e7c2ed0932078c16483cd079648049b183f72546196c004836b0b36009c07581190ae216746e79029871e0a8c81452a3872a4e0c01d84b709c232562b8810f0b350bb60f182c924020bb464a92a2a4030f3c1e686a525ca2974198857102864802951c4990812110c17682c90796078c1ec92a3260a2a6c1af85770fa21e52982cedf24f74d3493d89ef13ea30244f9527ba69a49ec9a89115148a302452552a385da0f649a74d698c662ab4481895312421ca45268be91485301e1ca8aa685db0b241e783cd03c635a48fc9389059235a41f791f90afa144428a857f0ae60f3c1e583cd03c60dac1ec936305da) (ReplayFast.packedGroup 6 0x199487282ed0ae615f48fc8a5d27121bd496e932717c62e5c85a4bb7976e4e22833c1ff24f13c5e5fa8a3c997b15c4a228fa505564c8a638d1f9040e31c43af8625261a3e92638d1f90d4a2ede2b6944693c7195c33184088bcb08c4352430d861a15a424c83d913c617942ea85d3176e31c432e866921da4fd49744c71976e17942eb85d30baa170418689e30ad615a42ce849903c6102431e865f00764fd46388a9b158a4c9ca06896311f64d849de4c71948235eca064bb78ad6078c8fc8c7107de2eda638c57d061a17942ea89e30ad212641ec8cbd1ee24394a21939918e136a626b89e49b2f26645268a31139625f40c882f51de131c6520928b0b3a31c265ed1f90ad6078c9d983f728960b3a2f2c9e3061a167424c81e307b2179465d8cbd153615f43dc87950f620d7c11886f522c62a241e78761051e365c204866914064a2c6d48dbb189213c45f04dbb931627cc7cd89ee9b5326644fa93dd1461365e32e865f1b2e28ec70f8a2113e2319c5be8c489b2f281c4ff89d5131a319c657c4d704f632bc47c4cbd8bca176c2ec89e30ad212641ec8cbd1b2e43b401d9399269d365e2f28cbd0bb617644f1856907b218f401d9399260132f64f185e516fe47e418685db0bb2078c65d856b0ad20f6465e916307de00ec9ca92eb2516167497e88f526e2254445b863313b6287c6338a30997b3e943af938907b200ec0ff8339067e4bea5bfd3b307ee2a6416745e593c60c342b5849903c62dfc54d85830aee15f478b85e5000e0f3c6cb840908861114334906f197a36466dd9326997b0d7c7d282a30f2a01d46c88cbc9b2f2dfc2bb8a9b1e2e0f3c2f289e3061a167432f865d20de290499d8d970f36258c47d93611475365e5bf857d13c60c3432e857715363c5c1e785e520de197c00e80070b0615ac0f1835f1f4a0a8c75b80751b221dbc65ec771283d2dfe4f1830d0b3a12645bf8cbd0bca365c876906f287d365e65e91f916fe278c2ce8d971b5228fc5208a39267646845164f178ad6078c5db4da98ad229743518207059d32f65bf89e30ad216741ec8321079e4e1c9cc928898e3503497e895c96ff278c18685690b3a18f45bf8d970d3e50fa5dbd447059d2dfe186865d0c7a278c2b4859d0932078c2b985790b86171c20093f500762904a06895d165a4dc432f942493c70c342b585690b3a12640f183d90cae198c3328f7121ca10248fc857d0ae62dfc4f185d71b9e4e645db93411b4d2ede66381ff147e0ce419f8a2d0f1230744a8899713620b7c0c88f9096ff1efc9f349e3861a195c24c8663081215f433290e50b3a0f644f18da90b3a331c6d28da693c70c3432b84990cc610242b9857d23f214542888665003a4394176859d14ba2a2483386f5040e17a40a08137019a290485a896311f6278c525d3fb0be1278e5148f3d13850c366388b7f0baa3c5c9ba830d0aee16741ec89e30b3a2eda4f1c3f1197a289c52589e314a6319c5b0940c997b32f43b2893915f650345158c6d13cd32f665e8a4ea363097ca174fa1947a27c488a8a0713fe31b44ea430d947a3c5c0f1856b15360c349398ac50b3a4f3c8d88a40958b0d7c562430da3623c5c2bb858315363e8463893750ad612640f1830ca3633c5c2bb8a9b0bb2176c3dd931300761c448d8430d87b20c34204866728250c36003859d07e2196c2a98fbb27a200747d282a300ea0c3406a8a411b1e50d451e4f179f4231c42ce83d91e2e3d842ea939a9ec34a149bc94290eca24ec5808b2d19324f4a78bc4991f423c5c2cd811918e215ac0f183d916fe17547b084090cce4b1419b82a3248f494c51f4f619e2e2dfc2e993130baa49cc24c8fa10b3604642b5859d03c6196c7b0943d264d3d862ea833904ae098c9ac4b7f9f420f645bf4f1787b217042e28fa11e2e4c0c638859d250a3d849888f3d14813d861ec8f1718e217047d092850b8a12642bc802d0ad616740f18fa505464c247b04f17893215e40169387050217f42fd87510dea17142ce8f1714813e86638857d26ea0fdc9234ee59f422542638d375079e15a41ec8a5d20ce4e6437a9273007631c42ed859d25421e6c772895e98e34dd42b483cf2732419c01d85db0afa297437a859d289a29446388a54a89b2f8c4a8894b169a2bec3b2879b14a54dd60f19375059d512ea228a96a6eb1264a259375080d512e2b59449a3f2511ea228a971f495116154820306794a1e9459286a4e7174c93954438bae373aa20c9e513f2267451a8ea9130150fe520940d12ba258c59688fb147e50fc9758784a87f288451d8c671c3d50961e7800907ea331c2cb8a41037600b4a15933b03fe2584135892504da28fc9a2872928471ab451c5341a79a372c4af88b7268136a66d48a3f2572257c9e6537d86524df41204da5945a28fc95c895f284650946d2539ba73629026d4cda913a150f69e789cd1e7a29429e8d3d1148150ee0c8898a997b32f43b25439a10225e2a1bc9f3144642044bd543596861d9aa19cafb28634ff43cf542da85a1cfaa17c259048150b69be8334a8571e7ca118c4123d550a64fa9115140d509e1bc89b4a84b0d5451f41d183fe074412044b7896e13143a85423971e26c2a10c9b323d60b741d8541f81a24a4295ad2b512a150763df8cf0929326c4502894912f54a3e663928ea8370ccc35254198d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x47e2324c46d001518f607990be8a571d7c85f80f3066d110e015918e887f0984109442f87ae002a203d0bf0ec1101611d8368863b15c4079820303fe002c20d82ce861b08ec19c42cf807603c42b841e3861a078c202842f15221014217830d059e126418e8409080e19a44f183670ae215dc2c1800721da10fc07a803727ea364221fc30d059e126418e8409085e4b044f184050aee19a41b385710b062a6c222844321da0d7c9c480f1198e1e540ae926f0ee2034c948442f859e0c741b38499080e0c3420285711536160c0038409088a110c8768f7107b210bc76f843f231203d40998761051e01d406693d913ee28244bf8fcb139910fe1af9389185649ea217c2cf063a0d9c24c8407061a10142b88583000e102422190ed1ee20f64217852b01ea00dc21f93f524f510fe167831d06ce126418684050b0610bc2bb8f710812110c29584090cce3552217c2cf063a0d9c24c830d080a15c454d92f521da3dc40f1835f271203c4217866d0b2e131c01d827f03a110be167831d06ce126418684050ae203c454d835f08124bd47b881e30cce1e5439b906728591016167831d061a078c202842f197645fa217c42f059e126418e8409080a19a44f184070012001c22192f521da0d9c18681e307b245fc2b88579231203d401b803502664fd40dc860f0ee2369c16b8a3f267629d4164442f859e126418e8409080a19a44f190ed06ce0c341ec917f0af200b49c4928d1b4d101624c82cf063a0c348bf857906ce10242218f7107b210bc2958404885f1264167831d21da0d9c186917f0af200b49c4928b08120f64663842f147a4bf449d93090ecd10be3339246863b0c340f1831d087e2a4421f8577059e10bc7f6830d07960c742c183cd0ae24624298849913c6197c00380f5006a0a2c00480371536192431e81e307b24fd410a8241067e4ecc65b8de3051e0b6c1838dcb261e26fc7d6896a887f0c742178fed079a0b3c186849903c610fc65d8c948aa746c40dc443f89320c34167842f1fda0f3418e89e3000e18f42b8810f01ea00dc9fa8a41147e4db499d93c112950c762178fed07960f3400382cf061a078c1ec843f0b0615dc2b880d7231203d401b8035026634848ea85530f6e4ecc38d828f151207c451e93110eca24ec44483410639154e1f88553000e0f6432d8c2b003a0cfc03a80cd27b23f5a690c42f1fda10fc2bb83f1059e0f646908d691f424a0c6b7d2f7148135a6167843f0aee10bc690865b1aab0f649ab8a3c9a4310bc7f683cd087e160c186857123120f2c2984af986e63a7a22cd29f12a110fe2178fed079a0c3416783cb0ae20f64202810f231214c2217c2cf061a12640f18459085e197465d87b3091a1ee464a442f83c610bc54d830d197a15b421f83f1061a42d42b8443f885e2a6c1af84590aee10fc324863d059e0c340f1848d0ae21d843db83330dea09041368a3b13ba288493f84d715f11cfe4f684d713a510be22c843f0c7a0b3c186849903c60f6439f8443085e0fc476f8f611a42166c07590af23561eda690c579176e00b239fc459087e18f4167830d0932078c1ec848d08020f2c2b8810f005a166c9c48f611abe181476f4459887e192431e82cf061a12640f184590cbe1974768801d091a0f2c6638571021e03c401693890e7e15dc1af815d1d6e1dbc3b8933921be4a4239fc10f0e7e00b25bfcb2d101f326451c473f8b2e00240dd880f098e00ec0ff826b04da28fc5f189570fde46541aa8a4128420ec499d873f1a41203e2648a3b147e2f8c4a9894b124a2bec520933b0f3a1c9c39fc3790d5a26c222cc43f08b22a6c2bb90b288b30c3424c81e30e7e00b40758119066e0aa415584588e7f1cfc167830d07b24b0478b93028e7f0b3c21f863d07b212349c48f6103c60c341678499004e166c2468401087e18f49c48cbd01e20f2c2f585590a32331c3398a3f17c61cfc4a8933b169a4c7a39fc59717c625444a9894b169a249457d931f28561e748f5873f007609fc6aa81d08e7f1e74097849f098e132439685bf1e9a203a21fc30d03c6195c82f8649059e0c3424c8659091a10041e58571021e03c4016843f06be3adc3a2873720ce1cfa21fc2cf09321964246830d080215c4087859b0c7a00b41e580090cb6078c66381bb087e1bd451f8be312a2252c5a68afb17724c7ca13879c887f15c4078843f16ea35bc01d4b7589c2439a21fc749050249e2167c30d03c615fc2be82cf20be1edc5bf843f22c6001c1e683cf0ae21d8406b80f5051e00dc01a871b151207c451f8d691476271c1aa8b75201d35a64e28abd16eb39d49c1443fa6fe0c3424c8b7f1ee20b3c0f187b70dea417c2be91f907b22dd421f83ef0cd2511c0798d6925d646fc3b0862704060cd419f8a3f256a1e326b4c0f1219e4d6a5bac3d91e1a43942b894190ec2331c194833316ea09b41208185147e4bac3c28951135e21d48ab4b75a5d64a2c6b48a2c859f0c345bf8da50afa15fc1ec8b75059e001c1e683cf0ae203d401b93f5269d31c65ef8a2c96eb4dfc186849916fe3dc490d85731b4a15f40f183d916ea47e46388207151142d6079800b05524eca6d2d37f061a126432b8f712436198c33290e50ae615f41ec90b525c6331c5208a2d140628fc95c8da512a216a45f48a22a16b4dfc32b86631e1a0c3424c8f712436) (q (ReplayFast.packedGroup 6 0x2392094c1291ed51ad659c89ba8b7f1d9449d8b2d19c228fa2dec2ab1ad246bc01d405f80be28f2129c8cb04a516ee07982ab1ad22cd419e838b8bae083401d43018c4a0aa437542f7855635a2129ca6709b604160a585f280bf14ac02f8a2c8163188c2398da680bf02c42be805f01620944082805f016215cc4ca8a3f1b96271c17b876716ae24ec49c86f5165a2bec3cf836b04a50bae00981cc84a747e43c48207067e2e02082c05f01620414128c6cf23f1041651f899505fa04140c7cbf3138d04160588a3f0eca24ec5968f8712722bec2b98a21020a0dec8039284820b017c058879d0dea47e410386a10ebe4ddc8fc8207031e1a8a059c06d001502c602f852b0ce202c44ca8a2d016616042bb876512722bec3cf836b1b96271c08282a327f902ce2128721147e02cc23d857514421d9449d893912862d346698b2d15f623ec3c2879b0f3e3a2412840b3816628fa128c6c504aa2332059ce031c2224ec49c89c7165a2bec3cf836b27fa0a8c62a80b28397372c4e2418f8ada0cea082c0b31ac649da059c337066a03ac88340b18a56017c33884250e423f940588577132a27c4510876505fa250449c894510ae2bec3f78189138e16bc33a80b3194a041448d818f1d2906263658a9b040e0d7c5448d4f0016189415489f71a42493419d40b386d6480405993fc820b16bc48d879d04e63a541298ffd1e8606240e580130fe61fd473791270ff502ce1518d63153502c67f2859d0a56017c33884250e4226544f88a3f0eca24ec4a08939128602c45808b2d10ae2bec47d8a21252a1e142d685af0f121b0c36280b3020a09441758301135e3d044bc42519d2a1e741248251038d04160c486310a1e2e8c0838c0c816720140828a8a81630bf449c8a7b15f624ec59689030bd627c42ce8675084a1c842ac835d1f0e02c428c9289135e4ff43ce8b47071600bc6ae85bf0eb202cc476438b927229ec57d893b12063dac382838b122e1d64059c6b50ff502c649d8b2d1f0e27c41ae89450fde24e457d894110ae2c0450185bb0b7a13c494887fb1c0a20f4454827306f60edc3ce815504a6072c05980b1176637ac628529193e20fa49ec52898a722d540508d6b25124a363678c94820b232408284db0bed23be31188eea51314a42968419082e027c9c952858b5a16bc533835d0ff5441e103802c9feb24ec596835c9fcb14ac516427784ee441a466c0250ff6233453384db20c617d2637c3d918de078a702c5bd14ce1fec7fa87888d6b0fa4361863280bf28e42959285251626545168fe50d6e1ad42be89f1132a0bdc51681910ece24e457d893b10e6240c946870100be1e7c1be8e0500d20d4c15e405f8e021c0c3b3893b10e62c0402f85af25114a363b3893915f624ec4398b0116ae1e74097837b25190426099810902b54a3602f85ad251315dc510405f9516017c14a8e78a50b28fc2958a39251626549578a2ca1ef064487b50b5965a2fa27d0cbe914593d3e04f8f4e9787135c4ee452b948228f432290b517861b4430e86531f4214aa937c2f324a71d9c49d8873248f2fe44e3452b8c8a42d45e186d10c3a194c29586d10c3a231c3508bb90dea4f0a5e1cbc3147948be4ee8a3b183228828e1ca43144638dc3934bc3975a257c29591c32402433a295d0b5178614aa915c91312c1470e85a85770db614ac96f51bf8ae2043c7dc51b1868e48aa85ad0b51479463e049800a94c728eca118a62a07740ec8c781b7266546ae29884370a5946860878570956b21cc5969109156a2b8a8cfc6a920ff222c4af83190f3a07c483f50b5a16a4be28c7c1792075458e056808e829b053454546458c8a078a8abd0090ff143e66a791bea19f4cec3ce50b5947a28fc649852aa1671274377506792ba3fb65968fd78f0a28fa7e5d42714a53d8608c8368998b03ac1b44bb78bb246d23a2c42107ad14ae0f192ad0a5618743298db50e8a39d454d861d266e2eda3a2c61d0cb61cdc46386a08a57290451e8f610e8a4cec9568a9b06be1d9449c8afb198a14aa7b0d2ad03c6194c7b08fa1833a2a6a7b0d2ad03c6194c3a28f610ca6067c11d8eb70aee1f423a2ca41147a1d1431f86210c3e1d7c9568c0b0cb23e847e58a9b0ad60d7c7d28d6d254600ea7e5c00b0ba603cc54d8fa517720dac9544fa18c42187c3af8fa10b02325c85f4fa1806e00e400580f30ae22a6c33f8fa506d60e945dc922f25511d165208a3d03c64ab432987451ec3066c54d4db185520cf4135924c8e8b196c0f1865305e6231c0cf823b1a9e1d14005859d1fc615ac6d8803b061a0e3ca1a4d4f855643e23a2c1e3255a194c605865b033e08ec75b857d0e8a1cdc0058bb91272067c11d82f3118e06147b08d4f06d627c495d856d06760a3c1518bb9127229ec57d893b10e62c0417994350f3a2d1c7628c69252a26bc28c838b103d353e0cf823b046a231c19a830d054603c46a74f6188da131c20d8f6105460cd41b592a69ec34a54a1a4f4d8ad24fd278bc6a125ca1c7273ac47307ae1a7c26193f49bc72e643ce4da7882e0f5a6a9cd530f3936960ce91f89ad303cc7d283370ae247e464a81191aab123c2cd4d4f83764fc2536ca6d00150c36463830d033d34869728d4e992b15d48e14a91a33e067a53ac67f0a6127de238870b0d3d0d6e1ad8788939b48bc85f497f9f4a) (ReplayFast.packedGroup 6 0x4c9601b9324a7270d043b389392516386c6d385058a0a27c2666d1ab185e150466680a2a7070e643db537987361eda7e1c9c5139626f44e489bf1f8644b207ac037000e11b407a8570a6e34aac4e3805f15361d9449d894510e622243f79370802b4aac29580150cda187436886450ca64dd60c2926e802b4aac00a864526262a6a97fd351001500569558a9b042e160c02f93750e2619d42ac80151aca1d9419f893b128a21cc44487ef25fe341c98489c727c20c6c18c82b51c360594020810115cb0ec41d98245023a2b9297fd1b90f6500569558a9b0db24dd43c8801526121d9c49d894510e622243f789c727c246ca00ad2ab0afa1d944a1882b127621cc580805f0f52160c38a87130a5619ac0e092ff0ec20a9c03a803b15361b640f1842511fa11cc4778571086e10ec09c8133019a005451652ff8ebe1a5c97f81d2a6ef26945f78968a6eb017c9558765128a1fbc49d888910e6271c54d86d926e31ebc3db879106d646ce1498bf9068230f40c2831904da46ca9b0c08b14cd495e3af861f0c42495a5c3cb8712954d6e596936ca6b3130c25f842ea6af15e47dc534f8ae24d449c653418c0a2d52999d3131929475e26191d694c7298c51f531f80a64b8c66642118c3a1d8447e8443042146fe10886d51ce208bc544421188e646fc1085313833a39c2531ca630ec94c4620c8edea60715fc8fc8fb91ce208bc35048e588e2239210ace710ca6085412053018f6609a48d78ad523ae00ea97ec135027e034a8c6c7850f120d1c8c652fb965a4ba651d8a73145930be8d58edf2312105c6174fc593f22fc4505452b947a14ac02f92e91f894bde1cb8cd6a5d34ab43dd8db4a417081c8fc49f78c3a27da7e2c52b0cb2017c7e285d90bb6171497c86db0f7630ac54d8581046e13a490587509f8b14ac32c864500be4be436d85770f764b046158abf1536160411b823b09d2194c3a8861f0e22417c01d84771f894a264e389af068e4a22971c48f0ae108563108214a5772a6c37190c2a34311c48d092ba9f0f11c47c352df84c215a48fe52c18f76473a295c52b14794aee6b389f6a56b0d1c596888922120c643548ef88ccf0e4c911452b80be199c29592a195361b8c1af8c2aa4b715ac4bf452b8a561c12338c6711471493620c818923bd19c67d08a3e8ccf49342bb86710cce1d9449d91ff90e62c569f489c68ce3017c92d924d0ce24a842ec85db162a47fa957c4f11b4d4aa67e18bf8a3ff2a6c37191fea543017c92d924d0a562edc3d7905f0e22160401d813b073615c423b929f800e4a4600483d5196d4a2614c831aa50b0e643d852778baa449c5db905f0e2200ec8d7c5d5027e04ec8d78570a4b7017c3dd924d8eca24ec5968a3f0a560b228d7d1ab14e916fe1ca8301001514ae29586cb0b7d14ae02f852b249a017c8d791cea49b176c2ec9396a3ff2a6c2c0828509d21d428e7c7090f5d46be02f87bb2555335e17b800a999703cc66b8d4e8a5714ac54d92aa8e8f1a843af833c8a57017c3848ccb0a561eec5db87af0f62176c2b487468a57017c29584429997017c38482070d421a8c2388ac31996417a899c6230015449e2ea87ae831f063c51f507fa0ca47c235ac6b513c93bde04a800a97cf1eac8ff85708a571c242e287c30f5d017e02f8a40870f018453e405f8a5628b402f8a3c85f31d6c73c40b989e2385202fc3871dee14ac02f866b084a19b40e0897905f21d9c49d8943160221cc415801592f20be42be8a9b0aee27c410b8a2100ce2f9c84e850f1d5639bc1f487f50ff200540a780b8a017097c0bc81be9c2b37cc70a4fe58b061b5a1c3ca3d00be0e1c99d852b0cd63f94179876716ae24e42ce929515f6150472d93fe870f0e1c51e4e4d8b52473a1c3cef700be15f454d85830aee449c19f835f14f24efc51d86ff0dfa41fc1798a2113e2271c3088767052639341c3893b09ea23140b2900aa24f017c77b85770fa2160c6b25107897e1c7283fc6f523c2271c17981f106820a4c726500786e60d04149907e9fcb15dc77b4f8791ca47e2465c0f30556232a7a1c2b10c6d3d061718c009def017c2958a3d196728ec5168cb3147d3bd64b58b3913013ad6022806a9c631d4477a86a280bf017c5204e1190e631f2702c2a9281135562b881171aa9380e154833a95ff18dc57f8c7c9bd7098419b4da785261fc26b4c293160534860ff833499a7359c3868dc489eb240c4398e311189017e02f8a3c8313315c155876080bf14ac02f8667255a06249458a9b0afa085c3b28a2d1276240c4ee8a3913e221f427a4189831228f262aca9b0ad215ac159c35f040e4e243af833a83130acc956876512722bec0c493cc85670acc51e43b5868231641da815101c50ace29592ad00be0acc5164c5181ae316261ec34105e60ec2159c6670565303614989c297e727542d489d8856715f44ee89f107ce15dc51082b30eae2e8a159c5af0b5a0f9c0c489c70eca24e457d893b11122c043908c3d05661e7477b818b1d690ace33a87991236093c5d1850f0eb60acc18c4705947e1c145164bed854a44ca48bcd95001523b60da803a919b0ac428548cb80da496a27ac3e712062c0427a48a98a1e141c0348c0c8e0b1d9449d90b514711bae5f689dc842300243118210840b2ce44e14197832e081412046c597e225e2361c62308e6))) (q (ReplayFast.packedGroup 6 0x280c4ee916d05ba3a6c1f384d712f2016c62483091d52235400688b50855483e00a801f0f721ecc1cd866519ca1604907916f25c212fc9a9520f84d22a32880ca2d13ba0f9c55a4cc9803e00541c18ce50f721ecc1b591010cde4c049078d07272a28ec2c18d65067e4f642a88cc91b1e4f6c13d921f032228b29edc98b1322218c4b353d9802a007c1c187b90ef60b6c880920f14761ecc9ca8d0706d6160c6b2833f27b2261c8cb93dca7b328ec9cdd2d516b32d649f4534b9332272c1a082ef05264e6a907c383003e00543dc87b3220233943378d57235e1604970934b06d61bd496593db241e4f629edc9c5130e3e6c4e453d9803e00541c18ce50dea1ee4880866f1aae46bc3d9836b259636ec4ca8a2112f20bbc1498e82a65728044c68f9b14094b8602b87e8a5974b2c4fa523b8e2646e207ac0f51789440600f8015070633943dc87b304d2198c37092c1157e00742c0858323720e748c9813502761fa403a8ea90eea4caa754c77b019615523f4c007175a15c21c1c01f0aee0054970801f0aee1fa400a8383258a19a43328d0b0a86343c9648f2927fa387e4e389f124762882687c9f523d64b2a316c9e7133e3aa44c143838fd2341c00a92c50cd2199451d89c713e2290451689af1442280c4ee838309e22e945c6895f12c225944698875110220dc49287ef06820b746ed8ff72092409c3168fee8fd3007c2bb80151c3e19a468787e91d924404964c9c5146e27bc50f8977237f0dcc43151019e52401e4e38fdf93e228844bc920110c53ca64f389fb1456260c770c3e709ae3b5e033815316b92fce4de89ed1dc23ca465247e9945a005470f8669060a343c4e389f114822884501929513ba13c41f384d7240236ac431895f12c625e446988b311be23ec28587e9085502e64dd89d517e602e270fd3db003d355e2a88de49a1f005468786651475343e00a801f138e28ec4f88a41145a2654149866313ba4fa41a082ef10ea317c3088cf30d96401a55acbe10a0d247e4f3899f1d42343a3f4ceb10bea016c0068fde869b1aac48f401f802a4b244e38a3b147e355c00f87e90c8a197c4ca91bf132a0bbc4e3834d0c3a2ad444a8ed91f9a26ba3f4c01f002a355c51f92c91476271c51685730d722884149910912a2254c4aa8875124a23ec9f4866913ba135c39386f50fd244042fb401f802a355c4e38a411c3e197c2b9801e9c3f4b2451f8a411aae28ec4e38015145a1ae42b98a2118864424334895513ba23ec92b929518cd355e4e392c9002a355c9ec865d0cbe387c565899514060bbc76b53dd84f6487a76bc9f109e228fc1a6829316723a6c4a8806100d2234c43a8ed718914f665168d57147e271c9648a3b002a2ce44a8887527d219a44ee8acb140637364f8913d147d355e4f88d57259229044e380151b9a28b49b8c65f1885373651f89c7259228ec00a8c430cd227746e6913d1405355e4e38a3f259227c451d80151672254445b88d31aae28b432f8dca9aaf355c6e551b1a36226526abc66913ba0f9c6ab535ba27a27729aac51723f20144738819b055946fe1a68293002a46fc1b587b30ede145c02d8be312a221d417782b6a37f4d6c44a8e209db318748df8ed8a01f263492a8a049a6334c49b8489191220b023f4c3550f5e1edc3b79355201e145c3f4895095972b2c00a53bda77a293a9e9c419082e11dc31f53d184ca06fa9e7c9cf13f229549e1ca2913024bb44314fc59f8a2602379c49d0de54f064fd8a0d1606260a9cdca0713ea2c0c4be533f8aa64cfc16c539791de03d421053958f661ebc992916ea35f1ecc3d791710e264912565cd0b0ede1ecc66687af235e45d456547ed8fda1e129b8d1b113154b2651f80150cae1994809c9c720264fa2959c2f51f5949766248b6b25cd495e29a8d0aa48f153c6f251d382e2002a685cd0b0a59298635983e717d229846d051ab85260d0462f518987ce4aca7d3c0070145373629d8b551a1714a433f863e999b1ebc3d991d722dd30be9a0863fa3a615c2282c2931c421fbc3ae4015802a28f21c3c069070d10de04480611f4d085668587b683a71b9c0cd8652802b14ac0e98015138e37344a287ef27c628ea00ad2ab0aee14143228a9b0dce2ee449d8873002a194c0c29246802b074c02f92ab0a5600542bb85050c8a4dc42be86730b02160c54d86e7086e2ee44a287ef127218fc4e3821504d2099c92b42158c2230bc310828b0372085492b833f06d649749644c2f93164abc4c64437a4c219148eb91ab185e333403c8099086e27343298bb9030a24ec4a1887310562fe47e1c9c3137a42044b541d3a55600542bb85050c8a4dc454d85810b061b9c0ce86530ebe187c5d6857101ae074c7e14bad897e11da0e9c0d723122eb41b581d2a7272814555897aa4f7288c0a9897a9f87271c4d7836d175b2eb44e3888b18b119ae004861f196d1416282852b002a4dc4930866b2556017c2be85810b0633343b2893b160249ec9c98fc2999b475c6664505a6e214ac33580152556017c2be939524f6271c3b2893925160a4c6d382f30682141470d52c9a592369a9caca9b0afa4c048d591d701321e3c3c880790e36098c12e82410eca06144a1882b286e4e5489689f1143e42044bb5395944a27d4840897ca727341c9c95371a556017c9b8878f0f5d4e4e93d93092725) (q (ReplayFast.packedGroup 6 0x1e409480150eee1f2c3be8385182618743b08055055a05d49ab864e9827341c16d8c130612290499a93bd277633343568f9f1341304e51f8d07182633344e589a113921ab47cf4ccda67632948d2895f27ce41b2609c9fb13a2260c997918a94eb304c31f42118f5e33343d991750e2a29d20bdc21102e605ec51f8ea70ee6342a753c173002a507c3bb4dd3977e50644e793c313f135a63d787b3176e1c4453a417b82e604a400a853f0eee14b42948419082e35a43e7863f182618743b08055001605d40bd86510c9e10c436a868d0f6e0dac83081e9147e28ec973905525a9304e98f8cef08ee42fc6094d6982e614fc00a877704221efc6b489cf13f228a452a92dd25da50226b4c21102e614b403c8d691d9250626b4d41906124c9c6e58cd913412efe5df89fa9a6f193469b83d69a634cec5108a3b147247644ee421182e600543be854313e208445df94192786273a5dfca5513a2464c4c1421193e205cc09480150ef21df42a18d8500361efc69889cf145229344c089e506820a4c431806702a6135c340836b06da21dc43c87b7136e249441586f523ae08443968bbf27b209b44ce90e303d934c60b98015283e1df2108c2110251304e248864c89fb13f46094c5192f22a9603382e1154905ce0b98a3e9757153c565417382e6271a1d6c06711a621d459d8ea7057905ce1a38173002a04a41d68d69201e374c6288d310c3a403c5d58c43060a1df4302877897570a4c4fd8bab1305403e2a791169ad331440b983ad025235a44e38015068e187468389f1148226bc8c98c4305ba25e49f890110a9e0c2403c887518fa0adc0c2805b0c9e033c0ac8fb89ad3271c62881731a63290451c8a3b26761ab48d24173875a1f0409480150ef231440b983050eee32ec3d782690736153c16d86f51ad234c4503803b0e26403a6b4c7af0dea272c8d789c924aa261a698c7af24760d1c37a8d311ad2406e4be897b24aa259a698cd3113e905ce00a87c10eee153465d87af04d24e5430e93570c9a193c246817298a30eb400a87cb18a237a4a0c4dd393d226fc8c9897098a300543e58d07138e27c41a3901b12f2308e2a7877695970c243c0493fa32625a21d6c3ad147d0ed61a0829300ce0bc474d43ad825200542ac89f11442280c973895511f64f8c4ee893f1476319c26b85a70b56288450192e712aa23ec2fb815312f225444698c3b00b6255c3f7894b110e254c492925d07b213c44e382931d8a2b2c1838c510c9a308c35483a7075a4dbc1da91fb1ba531463af861f0c42002c04982d300b20dac6284acb938e0a4c9738951140613c44d7883705ba50ba49fc93f159550be3088c22a7c74b9c4ab87ef159604a449f8a3b138e506418f915d06124f8a5d5c06705e23eb45d5914aa85b1234a14d39902e705cc352542786121de2a12c9ed13d227ec4b7837328273c747118b6698473bc46118ea7830a3a9a611cc2317c54f6601b92610f6e04ec9b185710886123c37784770c3e1932944c11302892b3e0ba864e95570c2418f493f8f7e1ecc564870f23721efc3d9812915921c3c3888b93073a04ec335c571091e11dc3f4866a825328fc4e3812914590e1629d852d23461f048824129959e24fc28c8aab0bd600542ac8a3b13e21ae4884894b15f6221c63587c102523b249ec41299482480451d943125120e145a38128a7e30a649f84acf945a271c4f88aab159e2aac49f80150a9a504c51d91170d7244244ab87ef0a9a26bc8a389950612005c3c083218c120c8422a4c1185320b9c608519f8f821dda7daca03132a25e4a1089dc955724fc3e58015155631ae29d8776955724fc63589f10f9600545558305060e3ed44e292c3130e25ac9ad908d13753ed66358aab243a0c1c182893f13e20d1c5168a03132a25e4278829326b64acc4ee83d90a9a3ed2555c9c718d627c416d8a2d135e280c1b6829909e2467c55589790612404a8cfc34710fe220459688c50c2233cc5c98a41233e1e1a190c45307960c82a10c4f126b70bd484a4c6b945a24fc00a87cb0f02153429d89f1140627741f3925c927f24fc51f4acf94764d6c501493f959e24fc6354dcda03a25aa49fc2db138e28ec5169419127e0c244ca4c6b802a37346358d0b283f150ca0cc9c7282727c49ecd19312f137365678015138e28ec4f88a2d14060a4c80e8dcd12f234ec4ee4acf947e4f643df87b3176e2b24388801519c629d437a8b9325162b3c1644a758a7e00ec09d813f14ea15c2567d1b91a0e0e74567813b08ae15c2567c95112a620dc489941309e228045678a04a82727bc56789f29cfb39f44af540990c60c244c053fb906e40429f8d01127cf22048cc501b85e2406a9eec2dd16414f6e6d58df312b92e1e5c38b38a7b3005451f92e712a2234c56589f1258a2a049a9c543241f0c243be519385264072864d01d13053aa65b590789ce3372c9938e1f937e26f44e1896b0b523f22565c9c7147e290494a8f3c8707127424a8754803f372c4de4015803e15f400f8577002a2b2c32b8383003e1ee475b865f0c8a1ecc1b58ce515361e4c11d8e712192194c8b793950ebe12fc31f9097060e387a664c9bf13d227fc43189709597007c2bb801f002a0e0c67287b90f6609a41b58cc90cd21994565920f1a0e4e541ce9193026a160c6b2833f147627c451689af1442) (ReplayFast.packedGroup 6 0x3ea552c29115493d3e0028f4e9e53050c7944d1b8cb2346a159c6d905653efe311937a9d5b0a9c8e04e138afa384a257c2f11d590d2625783489a6f187c69b4cb7a1fa32da741c797285516f607985bc9c6b13c471a4d3f85e23a0a448c2dd112103ee90180fa8c0b15dc69f43218c0a0c827a7c2a722b53ca601a92509dd70c7c9364ea78c3a4c0a752c5d9234139c615492f09c5b17548ea4db78526452a69dc2912331342e7098e2c99a7009c66945bf8e2a16fa603c143180d2d2e3128db6967317041c241d38c42074a1dfc47f077d29d61e690a893ef08fc863436785263efc59c4227890e0fb210fc21f044e300c2f6872e84230dc40a58b4a83bf1b4475241b397da06cc1cc81ea832f16ac0b9c14b0be104a655f91b920d503d636489f68173271c73880150252084405c857701ea05cc68585431fbd05ce2bb853f0a5a14a43be87770c7e105c245846b02e60d9c746921d017e0c2c0ef81d915361e443c781970482002c34e90e082e718743688ed10ec201541658175055903d607a81290172084400a8e7114ea2be40b980ad1476280c4e389f11442480494a89dd145a13c403192a509ae0f9c4af88d31166237c7c4850b085610348974af98c3a1b44326942d0c9d05ce2aa817321d21df253ac0f5002a29d469d92c494eb271c4f88a03076a25e20b9cd0702e62be453a4e7da316272a738c0f5148134ee1848d3a9c3f4a2c51689f11c2b2884687ca3b14723eb44ee431586e6329418a8c5897e74a2c4624ba18a5a469c2984a759ce24a9242cd3b1135d111e4f4896f1822269205ccba102521e3c54d85810f8e03d400a80b91dd602e42238ba102521e3c54d87c7042203d400a8bf314ea06140cd819d1b9626f44e189cb12d6261c0a9806704f633244dd885922a1332629f852d1e9e14a25f9cbf32676387c5f994250526372c0ce864f0c2233225f9c9fb1a1e274205cc44702522e843e380f5042200549458bf31d920c1c3be855114824cec4f880b9140613c44e382931c2a2ad41f3928097e704a45d087c7042203d46c880f502522e843e392c92516111c15f8a9b042e084400a83050efa39f428c853f1e524cec5f989bd138641744e54bf3a6764a2c5f98293068232944af895d10ea1a044bd926712d939f675394251a1e4cec945829319930dcc6528e7d1991462e1b992ca9a1f28341da8982888f04a454d8ba10f1e16043e3821101ea00542238d0f1dd74b14184819d0c9e195430f831f0801343e6c88309172a29044e3933b2516341c652895f27da20da223c0f5174204a43c78a9b0f8e0054687844714ea06749624a758c9e195430f8bcb0a7e14b4294841914e9111e68381731b9606743278611088d343e094858117421f1c07a928b088e343c296852927a6342a687c0f5042204a45d087c72516111c9648eeb1a1d2e8607a8129002a15dc5d0877921d30c149624f299e52293a830c86313052e8607a8129002a16042c18a9b20c23adc598823b17421954308861f0eee2f2c29f8551088d418610880f5002a4184a138d908c5b18b451b5061a51603d410880151a1e4b2422387771dd714fc794933b1dd626f44e1905d939226ec7d6c6ab21d13bae108933b01ea2be46528e71a59e2592223cd0702e6509457c8cc909e223143f8895d119e4a9428480671305084607a8129002a1f1410885771a7e344c22390d91bd239c2753c9bd138626fc96189d112d616a48be44478f8a15dc69f84470aa21dda223c7c50d961e5454d85771a7e08dc3a6870d0eaa08ec3bc87770616111c0f481bf0c4a4b62108c1290aee04a43e280150eee1e4c1088d131a7d1e4e3e28eb70db6333430f8a9b047608dc68692750ea9084607a81290f8a0054108877905b637a486c85810b062a6c5a98795067e08dc3a68d770e3e4b8401a826904ce029416c828f1b9626f44df8b0312d5084609487c501ea00541088d3f0f26271a69fc5810b062a6c5a98795194308dc33547939a96372a108c1290f8a00541088d130ef20c2c2c0858315360a145a9866b8eaa35dc27442118252341c07a87c5002a05cc57c82111d6e1b6c54d8777046e08ec2aa8755087a3432108c7c51b965094945858315362d4c14287950e9a35dc19f823b0dea1c7c13381e705b64f043ce895f10ea20dc15b84f100ce25c20b9c9c3137e4b0c4e8896b134216a465040f582521ee433591af02521ee43d98ce50cd60e6c56a80150ef248741828de90eee05cc108836b0aee45bc2aa84b9089e0f6407a8eb70b020cfc3c98ba1269618446648d3f137a270c961896b17de41746c04d3f8f721de416d87b306d634fc27882931f5a14144b340f58b0603d269fcce50f721ecc8b784bf06d627b44b78f1b112a22247758c588cd704a400a87b90eee05cc108877905b633943d9826906d634fc1ce85810b062a6c2bb8f531aca1b5c19f934f0d2e2e84335830918a328ec9cd89c68cd7341c3358cc9137a31444d0466b9a0e33247538c510cd53a9e4d289ed13d225bc751cf1b169e35ca69fc1290f724e540b9c1290f721ecc5db91b902521ee467287b304d20e7409d8172999b160436d8ba0982721c49f4466b934a26ac751896882f734fc4f44173976e4b042b8866b0b024b849488476825305cc094801502f614ec3be852d18260b2c04f8406982705cc0bd853b0a5a)))) (q (q (ReplayFast.packedGroup 6 0x2e5e5208a211c9a2e5c51f4e4d94821e4c51d92910b5242e42788e4d06f20a4416e895f12c6259446988751102237c47d87ef204e0b04161851b2142412404487fd1d7606ac3ee83bd18914a462d48629135e0a8c4788a39184a257c4b188d311be23ec8508c491d8a319c6fc8f3900070a54001528fa2ba2772936c5a917c63f244a8894b12aa234c46f8afb11f63b147588b8f032e33aa5f3c03b0bb61eca472c61d24a22b0c2ec871311ca11c43d78ad317ce1a9a928c5bf20ca497401d51dd9f4a084a8e3c3551c8145b61a98dbc83a7471c3268655047608bc0e9861f1a9e002a84fc37504ea0eda74bc4d71d2d3c9e15182d09d2f42c439647f38fe61fe4009818d039936d632b8f2698f703ac19e47f58bb60e5c3d947238e5232d41dc42538f7236d20a7cd1d14e100460088a2c824742c43f783b6820b053c2f84011940627c463d876306ce094c5108a410b5242e4008899504f6048c20688f71246427c8508c170dfe1bf4082440d832222dc4698e968247265413d819105de29042d490b909e2103444b88f712be428484f86ff0dfa45b40828635120224244858b8b161a20ac42d887b039a1c8c00980670246422c7454723932a0bbc3f987f5100a1fec0a583512755041635e8723020a2a2a8b6ca410c22331ca18509f92be248c13d85a921461e8c3968c4d06f61af46de440d84f6064417784f1116e234c42a887511be3d5484f81cd0a36018403380130fe61fd47ec91ef077a18da008ca21148216a485c81c122da135c00888f71246257c85085f50296103437f86fd15162b8613c86bd182d10363d183a90e5900461f384f1116e234c45988df1676142c215840d00c200443f98fd90faa062c570516d944229042d489dd24763f244bc4c3f854630fa129c253147531ee51692510ec60d9c3dc8c211fca1aa41298c7a9f5b315c78f4c7b9442280c4f8928b0f72477444b88f7124628ec51c8fad132a0bbc13d8f9b19be31ec37d86f909aa0d441a9819715153eb63dc916d13ba3eb49368c66a2db13c486b8d4b135e25e48b688daa4eb09d4394526d8b3a1bd4672516da2da167484451dd8f7222dc469882910ea28ec51c8ca31e3226544ee84af1a9625e2610d1dd0f292e5e5f18b97184149469288a3ea4cf0e5c92e5251a4a228b2819cac324ba00ec2dfc5bf055603cc819525d81e24fdc91f525184a627c45018a3b06aa1ae43c6895111a621d46248a8118760f9c1c389dd18fa15444d783070efa19a486a523f806a176c16792f6a4771544907c669241d0b3e23982ce8b7f1c5410685bf0c46480e23986a6a3f7176483284710e2615c422186f323b30cc435151d588861bca129c76306ce094c8e0c7c5257546be238870b1b2a2b4c005517785460b4c8bb82d8a18f0b4c16c83050371094e51f8a0313e2431c5208a2d09e21c845108be312a2252c4698f8915f62d046248ec516ce0f9c1bd8252a34f1e7c3cd836b0dea0c02886c29127f5431e3b183670fb750743df8bb723e2431a129c5a909e22f8c4a8895511a623ec6ed8c490fb6094a874c03501e215c42478d7f0886166c19d81170b7a43a423b8009042543a6239929ca18f1efca0e92ef0f65266e4e3899b01721714520859d1e79426e5808b2d221a3122412c15305ce3044412909a9e4f18747934e9b8d5a37dc3f64ddf8bb2176c6ef4e4592ee26b4495cc4f125630426efc03b1a030e648cc436786ce28f25dac303247d2b2e96f909086cf431c1b389c70aee17142ce8a411e7a28fa4cdc577147d22c63328aca91071a044bb4505850643a21b3d0c70b3a15641b387570eb228844f88a03138e22c41a08505148248046d590b912be257446f88891d62146c18d8319078e3b34760816f1bdd14164e389f114421d64308859d0bb2176c3dc8505007628ec1da8979110628b44cd918b1d2228e44ca89dd0c32186c17783411d36319c03088f711fe1f6446f87ef103a21bc7e6880d0119220e4e383b512f2090c1a087590c52185c679871522e21ec44d7836b05ba10dc9cd8eb30382352c3fa884b13ba00440d684d707ce0b04441842a9163280c4f8859d147e28844e3875717c6254479988b111a6237c28d84a31bbd2cde4958d7293371b4438a92e50f6122c63ab8be31e66254446988df1bea146a457c753166e1d32282c7bf0c221e4c94587090d96266c3d84367a18e280c4f884f1138e16741b393db14810d9e50185db0bb200ec12189c706820a4c4f884f1144216741b38a3f1a021ee451d83b512f222bc748918b13ba265417790b9052613c46d38bb50a0a23cc438840f06e239447228a8a915f271c1da8979217213c41b38a3f0f7200ec1a08293145a469c51c91710e2a26bc3d8836d05ba10dc5af825b27360c246a589dd09ae0f9c57f81850316064c0f2800d085622c44578b011716376c2068a7ea34f0a4c6d38f5b1202265478c8d4b13b9340651f89f123320dac1cc89af22da0b744bc8793229644bc5168d01132946965f88982a343260c62789b8a3331efc38887b0a3270bc44b4518b861234aa6fec2dd18fa0adc0c58dfca1af19a486b515b86820a4c340892d12cd1e4e3e286570f261dda8a5c7c50cca509a897c6630aa2338a24bc49709d943a6332874ca18f02e451e50a986e2316282ec0690a11049e27981269fbf0aa494740fb800a) (q (ReplayFast.packedGroup 6 0x17bc6d48a4ca1930a8c00881d30a86331c30f8621001603cc04f8059199f045c03b428d860a34aa0e9c177071600440e9828d25d6432451f92df199d484e7bf919ba33615c2667cccf145943261c58177051a38543e78fe49c6f0a44864428d83a60e2c0bb87cf14820a342ce8d7b1d050a3600887770c8a1974294867f088615c407580f3005a42fc24e876105522a720e9c38b02ee1f3c2cb801103a638543bf828d0b3a2904975933b145a3224523ca47149a3e6c4ce428d854614a42968cc908320284998803b041206dc19a828d04d51dfe182877e9c2b27c49459307145a4cec70a41d38eee331c32e861f0c424c5c9344177871600440e9818902ee14fc6874c3f944649ec71b85f68a4b14941e99213187d3936263858109dd05de1c581d3002205dc72693350b3a4d2c5168a4126763a0c4b08eb7924a3adc51c534b94820704741895f11a620a443a89f126764a2c5168e15084a12be51084af12f14cd62968cdb1efe028c2b88037233539360e9838b1c9a4cd45204dbb9b7627d28b4c451079e45a299aca2d26764c8e51c8a3b22f73e6c4ca428d846e0a32726c1d307160c143be86691a1f343c4f84dc185460e3c8bd417793e20e2c0e9801102ee31545168ccf1482167462a933b145a370416e8e4c9d6f28ec4ca86ab18993936516933b1b824a2c741895d147213dc4af8875116e28ec35586351b420a4473c8a7c999f290499d8ccf1b8326c44d98f9b1309343e5108a2d2516290499d8d0e999f0de4296807903a3300499d8cce82ef0e2c0e9801106122e543348a410ec63f4c2cb81d102ee00241e98dc10a5201e42ce8e831ae3257c44089af03bb0de460041778ebe189c0bb818103ba174c2eb803b153615ac3c8878f25463e92600c2dd180132de4d689b10d5626ca0eec5290a5a107404b879100720e9419a41d180220c245ca86690ec63f4c3b081d10bae49cc3c783090b062a6c2b5807502ba2b1413f8d7103ba03520e8c2a9001614a429683d10836025c01d8581153632dc3c7857104fe0cbc0e841d39c9a074c310861f002214fc00585810b062a6c5e590fd16623adc6a7876f045e1952978c19d0ca939360e986210c3e1d7c1c58011001603cc72685d30bae00ec98f932325e2405a991c61f0c42002c0798e4d0ba6175c01d809524d24bc4748531f81e6315404f838f00b20cdc08ac11500ed4bc654d879103fe353a976c9ab210225a2726c5290a5a4c7c25d857083a700443b082ab0552331c1c592ed03a614fc97892730b3a2a6c2b58ac506d63932978c53f0b0232dc75b876f1c9e4c8c200857107964ce20e9d2ed0022331c3b082ab05520e2c978859d24e62a6c2b58ac503a60dac18588e71c9b2904726932f92c64c0e47d8a2125ef28ec743cc6713b9074e00892ed198e1d8415482ab25e2174c2c18b310b0213b40058e870cba0fc40e94e87a5da0074008876105560aa466392f124e61674147838b0b02160c54d8cb70ad601d47dd81ff06723bac066836b05b601e45108e8712be258c44088fb058626cc63389a2a5e3002c294852d19b60f2c1e880971c9e15c42c08583196e351c0ae8eb70ee23baa976c65f25b3160c54d8b31033a193a66dc5290a5a0f44293cf7f0ae10e2e008838b0f06149c3118625001616ec0798b352662290496c80f3166a16742eb8cdb00760cfc1068d4ea5cf455400552df9482167496552d99afe332a66dcc8b2861149e1c5852719b64daa96ac25d03d947561c8803a99b71e0c8ea8cdaa59f08fc1b452cb8f0a50cc4a54a87950e3b221c5c011071628fa62ac2a31d920c1c543ce470ba64cc21c5cc5518421d7c54380f30f222cd419d838b1995315662a8c20a58714fc7f2c6690eed30867f28c2098ab31543b052bb8546331c1828d950c4a002c38b80f3013e0e4459a8e7596be0b5262ac2a90556002c3c78c5512991d8e2a18ec90132331c2e990ff0a5d149e4f892bb0ec61f3c00888f1051e4b0c7ce88f105560aa430e8e910a8600743bb800b0c8a11cc1eb8e751f72044c07581170ae2149c06652c3a5761d8c3e788f1051e462c7ce52bb947e1d8e540861d0da243f43b140c981924e22631cc630f392f865f08beea53b234c5f8459b8ae203ac2cd5291a47e00ea8edc7f5007542965168a41147226bc51f92950d6646a2837d27b27f13aee1c98bec9d0f2904726d33b0f4534b619f8c8a99b711cc73a939920de45fa60fc5db25ed2e5e01480270ddd2d9e5bf895c95031874369846b27324fd483784650ae203cc85240118022280a3b1ca9b040e4e2499b80c98ada0ce2008c0110ec60d9c4f884f114422d9c1298a3f06aa239451c878912a22554469887511f62a047628197019228ec5cb86f50df61be45338c1f135e0a4463e88371d0e059c3ec4c1fa2ba48948ed89dc8193195c671941d0f7e1de45db80c3019200ec2ed83971a592e5e3b18367002227c45b38253147e28841aa88e514721e244a888d318920f644a9892510ea13c45cb86ad135e0a4463e8837030a18443288df70e4d2e5e3908253147e0d5451084f10726494451c8cdb19321ab44a8895312aa307c469892511f601a4540915d13ba065c63384d707c6169c858872a96cf2884278876306ce29045cb8e4d147e2f8c4a58afb16822d9c12a926c9c9b1bd43c9933b0c3a1b4435082071535) (ReplayFast.packedGroup 6 0x94c2ea8393198e0bdc8f24605a80a1e122cdcc8b0f3514966f5819f0c9e191454e440d99b6002a0e9c56b067105de4db8291136e26041708c68816302641838e751c8d007e00880b1017216740bb801f03a61f1468986050cca4b120e9c1d307464b749938dcb130e26848188da2874719949a941d3977e4f3c05fcc8f1b45007e05881770022149400f840d03a64b741d182c919f602fa0e9c66503a5103629280b1017216740bb80110f8a2e846898bf7264e4b249e68dcb12be26f44dd840d130d007e00880b10172175c2e981770b361e4c96e83a319f6007c6e58a8712d51e4e2eb85d30cca0c14476877c8b372a6c2b48cd30075149600880b102ee195c3c981d325ba0e8c8ae9418874702c496e8011003a50642a18d3883a74d4c6e940bf92a2234c8c140b19a8e0e8c0bb80110a7e198c3be91c103a60c2c0588dcd147e2904292853f0cc61df48e0917f0a5a14a405f8419082e3a3427184770b3537368e086630a7e1e042e985d71b9a37ac005861f07e2393a6f5c62122a9373615580f3007636a66bf8d559bd60cea3c0c52d0a52025420b90bf25cd02c600883a30a7e05dc331877d1a8e074c18591c10f02336c058859d0ba6175c6d4800b1482355451f4da98c4611cc939870d206d34b63cf8d2d1a9d02c68bf852d01623bda6a3c011074614fc0bb86630efa47041518cc7243a36a46a391690312106420b800b266206046bf83349a8f0a8c30f86211a8d36a6151801119b636546a3ccc900164c7c9394c558eaa1d2c12e828696570f541e98522874729041d18177238227c45958a3e874727c40bb91c10022315451f83a30a4b167464794308747074c0bb91c10022315451f8543003a14a429684430cfe025404b857101d6351c0ae802d01aa127424c82db1b5214941d14da98cae42fc3264b2b950e25e2570c9f91302510451a899d13ca1d6c9ad43a3935a268c4c283a307ce06441aa8f9112a1074e0bb801103a62cac4fd86650a7e4d4c689838b0f8a2b82595c01102ee19940e9853f26a6344c1c587c5147e27c42928b2a9b23028401d4d558b760aac079803b06d6098419d8d2d0f3d34ce00580a31a652cae54389688a474ce42b841d383a6148c0bb452585220d541bc82dd16562c82291c6650a4a00449a9852299b70aa47884a879d522f8a292c7c50c09074e0088cc702ee1994182877d2576074c62b852519b614c403c8ba1150e27c45108979147e41e48af908099b70c146e0927297431f1486c4a87860a0a8c5434ae194aa38dc4dc49278a5214b466d841924251e066da88f107e22a620e9c01102ee19949a9879303a6148e4f889af12f2148c51f45278a5214b433f85268a470a4480e43a397c626da0e9c2a3060a331c30f8621001603cc04f871700b24cc42e98d54836f114c228849309d905de0bb92c502ee06dc00881d3087e148c05c859d07451dfe1bc82c28a47274474f89fb20c228aa1d1cd071b46257c43a83a3138627b44ba83410d010e8e1d18da2887f19a49a943a392ca1fbc21f896f134a26f40a98bfa83a728840bb81d3017206dc2ce8a411b4628ec4ee897902a6135c49341d382ee02e40db859d0022150c1848d8303a5088e50f8a2513b23c6451141d38382290451089f1145a368c51d89dd12be25844b183e709ae22cc49288fb0bea10ac7288ae11ddd06de0bb8011036e1f3c0e9822325ba506429f8099060e34e4297843b0f01088e0e981770172167400883a30a8636a400883a30a86074c0db8177017216741118ba08747074c00e81b702ee02e42ce80111a722e846d48223a5ba18743b0828f261e372c6e641d3836e1f3c00881770172175c2e98305051a1dfc01d8e15036a0e8c291877a836f05dc05c859d002206dc0e98f2b0a7e49cc1218cfb264e4edc11182db11ce3642111ce7d267650344b0896312ca249447d87ef1b96261c4b5827b189a48340a981050e5a088c1be8dbc99f714fc04c8307172a33ec69c4f2b83a606dc00881770172167479585431b513cae0e9801d036e05dc05c859d002234e46d4ca41276e39f499d940d12c224946e589bb1e5e261a69cc099060e343e7a7811083a700440e9853f0715074e18281b7002205dc05c85d70ba6074c2a18523003634e432f8d0e9a7300ec0da916705ad074e18281b71b06343a0dbc01103a614fc1c581770172175c93981b7200e29020dbc53f01320c1c29783a31e9e105c0db800a87170c1469341d382ee02e42ce801103a60e2c3378f2b17432e844e889fb052618b25d0d2c91cfa372c4e189bb130e38644b5438b802205dc05c85d70ba60c141c588ed8a4623b41d1c2d505ae1d7c15282a707460984134920300150e2e00881770172174c2ce92730716401c4e889fb1456293c4c189e705260d040a984d70d0217d447d8878887f48044bc8863138d0e2e04c8bb50a5e0984134867f21fe1a9a0e9c0b90ba618743688f4c82ef00441c5817703a6150c520843f13e24cec51f8be31d52406a21fc38b02ee00440e9853f1c2a4324520843f0b3a50c44ae8b2d1b5228945148c99144510fe0bb80110716074c29f8e152192150c2218d7f1742001417b843f1a9d2e8632f8d39174215c4075802d093a126432a864d0332479269ccf7f217e028c3b08035027e34e296fc213067136a6520943112ba258c59688fb17c6))) (q (ReplayFast.packedGroup 6 0x44605938716de0bdc3e580f1148227744f881570616029c0a286070ef5055e0088c0b15c203c451f87cb0a9e055c0a28c9500f23e943bd828f05b64ff44d782c3145a21fc481918896df004460582f70f960a8c92380b116de00ec05284e105b21d440dc89f71a850da6282825300221f2c6118e7504a6004460582350a0a308c6bb87cb01620da41b5803b09c248b437a8355225229026bbca0b13f228d44f2899d284226021b4c0b105461f2c17b80a505b245dc0dc803b01d6350c27092cf06d208dc3aa4c2384a6308c0084b6f850e08b411b8334847b00dc570871e834708f40d1450584a62dbc1418035007200443e586651756006c3bb85051aee438c0f4823d192935de30187528a0b0a0c00886650a092dbe00882530f9619945d5801b21b2302c5b783a5007615e464a82851aee08cc11e92cf03d244dc19a4b6f84a6199400887cb006e2dbc38f90930c0638de3a58753047232525b7c01104a64a3400882530f9619943bb8b6f050a32525b7c0110a0b1f2c3018754846b004412982350a0a3a340088e3704a514160088b6f0b8e170c28282529b6b0a444d74b6f846a094c32b80110f962dbc6da8e371ce936d632b87cb0af2325436e82851aed2dbe00882531b6a08d45b78e371d1b195c3e58e7586161de271bc65718471f2c6114b6f8022141632b87cb1756006c01d828316de15e414186570dba00b4282819d21c607a26dac65700221f2c01b80350eee36d438f85790c061b743a54db59b6a0b3c5e5423584a6195c00887cb0eee17e400882530f96195c71b84e10aea15e464a86dd0eaa08d46868ad7079e100271bc01104a6302c058931905ee33ea129c0111336004412985c30b3a15ac2bb8c951cea28fc5208e3705464cc47d24e75802215dc64a82530bfa15e42b4856b0bf239d46698e7d8c3a081c7dc86a49ceb0a8c6f2877b1f4a01dc166805919f5391e2a78fd30cde1dda71bd43125f6257270acfb51459374e3e38c209b9b21c463e4a93959a2a4c3264d8d9bc629025dfc291229124d62398c9513ee4e22129c0110aee2efc4f88253126a4bac52093fd219e257c4ee8a2d07ce4a1a49ac9af147e336c49a82ab01e60bdc3b0836b19960cfc1d6805b00b201e43c489511af7220460049358016188c2398575081224d44779359084134e6151833d041205e48bb911f1e4d094e6bd80110aee2efc520933b25d628fc129836b1bc5094e6638d7b177e062400885771482165c1518a3f04a63634005818102fa0cf416c8d391e4d363699d92eb00220f4c1ea857114761e144a989251b1a31344ca4d8d860a4c5416990e7211e18249234d7b802215dc66bc2a31b2a336c00580f305ee15c42389330977f35ec1b580110aee335c5df4d7b8022335c2bb82f71ad333ec669ca4127fa28fc6a3906d19a62f8a6a3d33b20ce1e7269cc307211d33ee6f591e5198d335e00885770c3a15e464a8fb927124cdc6f5847319ad2b36328823d0c99094e00885770162094c4d78a3f159a3634520878519a7252c57d8b9fa6762e7a645ccdb001601dc2de4acd802215dc1678a3f016226bc01b8035192a336c103800b1a9e16f4540c33f00b60eb614882dd2029094e008857701622b3412983ad150231a61b58bbf94824cec5df4a8181e20bdc053860702890eb6008857701622b3401b80350e3a03c408d85eb15020b3c2009333037a2b841b583ad0c8f002c15588f0875b363c520861d0ab20aa410786a10676060c354833f030a191c51f878712a2252c4ab887515f61fbca18879d168e0ec41258c7d1ed626941d6896895c30b3c07882f727ee002a167c035006e0b3a129c0110aee2b341298a4126762b841b58bbf9af61e72570c577016203c417b80a7028a182c80b4acd806e00442a7815704a6149400e8acd027e033408b80750aea325a566c0110a9e00dc0ab84eb01e215dc17b90bf0a9e149400e85711bd615e424680751c9e1dc406a45258612360a129c037006a1c74078861d0af232547dc8207266e1d1a058c0f105460e4400fcfa519290046008801f0baa02e4129853f1dbe14b420c8417220a1ee43df91810f2600ec1ca85bf1a5e0bdc37a90e300160aa46f5917f25d602c4051843f0a4728b451d8995147e28e462690b5124102c629f80b10716453c00c87711d19094e008801f0baa094c3df92771ad21dda129c011003e175405c85250a46094c4d78a3f159a150c1488f9d13e12b362ea8edf0a5a106c03c93d706d6335451f4ab399aa27e2129c011003e175405c85230f26094c01d83950b7e23b669786f51c3d1e4e01b8ab3072e497493045258022007c2ea80b90a46094c1519225198e1d8c37a852515c21e4c47691fb145a35fc51c83551f1e07c456648ed8baa0e4c3d9922521c643fc8a787731dbd1e4e01b90e88a4b004400f85d50172489437a82532576387a291c5d50f72339461087b30fea0e4c8b78ad5097e148a129c011003e175405c82531bd6110c3c988ed0a4a2a1c94845258022007c2ea80b904a6110c47690b30426149485f8d7f1a9d2a1e4789065065e2cd2476c2530baa0e542df82f7216642fc29247938022007c2ea80b90f2637ac129865f26a6149c00d88ed150e00e40df81eb0ee6449c25f84c30a452a1e2ea803b072a34bc3d990e304ba43ca476cdeb006e48fc9ec47939bd6) (q (ReplayFast.packedGroup 6 0xdac8ae92470f8e029601d85c319ae024e52092eb1a8d007e008801f012602940bc8577135e02c451f8a4112f24ff450181eb0b3a06ec867895f110235ca058c093003e26bc4f88a41140613c4058928b04690a069fe8253991e433a11ac111173d02c604981790022055c2bb89f1135e29040c1833f140613c433480a5041a02c42ce8d351a9e50c4005895f12ba2a2446f8b2d0d52313c5388980816300440ab81790aee0bdc052820d012626bc2a68a0303060cfc69a833500160a3c4a6877d0d520b6c05889811f8a327c6184183940626bc4f8897927fa2a920bcc0a5006a00e4049801f02ae00440c189f1135e06c451f8a4127fa280c27881eb0b3a06ec0bc41eb947e4ff4a189345145a1ae40dec35504ad06ee10682f7037634d419a800b0ebe11cc4a686a70d521bd46f141bb85ee08344fb8a89081906c62a68669002e2eac18490dd0c1a437a0c1c577002102960498011014a15dc4f889af147e29044bc9111140502c64d78a0312f24ff46688784814b024c00f8157002215dc4f889af014a06f451f8a4127fa280c27880b102f34a2c867811192be0a4441b40b18516044401d85c305ee02c41548d35041e189411a8182816313742e1800b034210543118d75126a325437a820704821e743548b98814b0044334801706422eaa049c01f0022055c0498577014a290499d80a525d600442a6838b0a450296151820d1b2a0cf4079840c812715341c582a3012615dc058803b0b860bdc05282d9037205c40bc817d1fbd06663138cc6812715341c582a3248e0c1c3e382d105a602c40dc8d43012634e40be833f01d64b3c81d92eb145a290499d8a47022b1e1c75b8952803f00440ab854d0cba007c08a80190eee066401c860921b9066608a801f002215dc0ab865d033206c40de82530076170c17b81ba836315dc0588cfb233a0bda0ccc0110aee07aa08ac01f0022055c32e854d07160a0401a80a903320aac0798059022a35520ccd0bf006a00e4204800b03620664738440987e22b3464a428182ae00442a6838b003e15dc32e81eb04a600ec2e182f7217e0a042048199172e0e043288d4307f638140164409920e0a021c0cb97259d0a069a38a6c84a715dc32e854d0b8e03c417b80a7028a182c3bb41eb8222094c01d41118b8e2b8200fc0110aee055c32e811103d60a0415580f3003d0a0685f82810552082419a833d046a03ac967864e86d30aac5bb4281a68e393a0f5ce9122ba06f432e87c703d600ec2e182f70376094e23885791cfa32520ddd0bf05020da40dd83f107f6192c129800a8377194472788c703750da6326864f07e2231ca0a4281850219443268b9708090a061f883fb1532002c11a864f04a738143774235918e31ec20241eb8b8e03c417b90bf192a32f45664111a2ba1974008854d002e2eac18487c7037e00d486f860105ee02ac08841bf83d606fc0cc8d43214e07ba0abc01102ae266a116c1f104d5082e570803a83770aa419a415782ae14141298011181608d43e581bb0dea1c34131826904ce181c51f8a4113ba27c42b6895f27fd06ee0ab850504a60044605823503761674116836b04c228fc520879f12be25745968ce113e2082c2b689dc841700d401c820b151234b400542579a7a1e7a116c1bb002217ec0dd859d02ae00e4210850504a6004460582350f96095c140822d147e29044ee89f1286215b44af422d98161f2c15192470312364c16c825f04b20cd419e822d0ea10a0610685750702278c3a380f306d1095e3a9874b04ae0a041c08fb70de24b3c248849b066a353c3af82a9085d0e063668d67081203ac1c083688c0f0a8c92384e585b208f6847833c8377055c28282530022302c11a87cb047a06ec1c78261147e290427292f50e8226bc5b78039084200d410588ef0d42002c3af80f31a9e0cfc1d6805b00b201e466c44e5a4661aa494689dd13e215b427241bb847a055c01c84210a0a094c0088c0b046a0bdc0dd92f506d22dbc51f456d916e462451641bb8f9632540ff82810ea209ac4fb8d43066a0a8c0dd423d82ae08f412944e592a229c211ec011047a1f2c301877686d30c04477800a847b1f2c3a98281192908b607592ce82af00441298c0b270e0da43e58157045a1ce411e83a5006e04d438f860f059e15e42a78c8a847b00441298c0b046a14149c38369045a1cc439d87390dea055c1b587cb0546491c0588d7700761c2c94585750af23254970815b014a183c3ba82d5212e05c40bc8241067e44a44fd891f146d08b60ab801104a608d42829387045a0e9409a823d0a0a08d4129801118164e1c1b4822d02ae0e9409a813f01e200dc00e84e50e8215e464a86030ada325c4f88a2d00ea03347da456d947e081c350875f1f7e0cec02d833f075a26ba11ec0110f96183c2a78e1513e108b600887cb054602c401d84e10ada1d441438237045a08f22b6cc0b01620a8c9468fb70c0e4b3c11ec33b0ada2dd466383d3083d055e0088253181608d4282938702ae08f451f803b0e1627744f88a2d07ce46244848b0d0f99055e0088253181608d42828a3f02ae2b1c1438239046e08b45c08b6f93ba27c451683e725724042563c011263a00443e587510d524a344ee89f11f6e4b3c3038335051e4a2c51683e727ca3e32303cd61158e002401d841f16e9055e282823504a6) (ReplayFast.packedGroup 6 0x1bbc00a825103a60dac3d6864b0d9e3142377c7770ef2152c185464b8dde152c32587768ddf0c2c3bc864b8cde191475346419cc2175498087ae8c1b3c3430386a284a31f6c0e98b931bbe074c5c985c524221c243d88bb70c1a098412d82511c61181e78686410d4d074e0e980390bb22edc3d987af0afa0dac25f857123f2181c1c98179064a0cc497586e90c961bbc385c54b1fa51bbe51f8355063a29c44a8895710ea1fbc4d783b118fa09b48dd464b8afa1ba41458241030a28fc9458a3b120a28b2303c1d30bb215f45db87af097e15c406b87b30dea0dac9ca80150ef20c143038b87147d074e0e9864b0e3647c43d7464b83a6192c9228ddf0f65192e0e991db03a618345f3839d0f5a04ec2b8929f2335183656487b10bb60e720e9c57303a6484467887112332096c45786570cca4a2c2bd84e924661aa44ca89c717aa28b2305c875162915be32081e283a7074c3d88395073215f4305854b0ef615bc16d8d0700b628fc1aa90148c170e541cc860c83a71bd413482630f6617540e9857d0a9615bc036877b018a016c16d8dff0eee3f4c3058761051e192c74892eb0dd228fc0f1857b0ad613b42268dad00120ab419c833f126d192e210866f0c8a15a4706800b055205d43298607147e1aa46db460b884642fc374866f03c647e4226802b09d915be3bb857d0a2e1c3432541d384c6097401a90e304d21bd4385857d03a6151c36787770dd2078c03941d38e621d8401a86f504d2438c12e82630e1615f43d985d51b2610840e982a325ae0b5c0058365060a15bc37481a1048247e22b7c3f71c9e1dd403941d380361d842be87b30c161834154800b0dde1ba40e981e300e60f5c3ba856f03ca47dc19c41d3803607a48fb81d28ddf197c1fb8acd1a6d18362be871c8c171bbc154860d0c16002a398c0350dea09a4871825d04c61c2c2be87b30baa1d7c85b925b0e391c2e1b4857d0e163c7c38e47238a8e3f9238ec9c7147e0d1c5f189570fde26bc5fd83ad06da335405789788e17315c367801b0e16197c6d281e88e1715f451f870b14751c363bb86450a2d1c2e4ca86f1a4aa28e2377c9c7147e28ec1a38d8f14721ab44bc8995144209ec0a987228d9f1974578464b8dd2078a323c5d91665183651d8a2d25d626544ee8a391442135c6518f990e4d182e2b48e0c8c131f1c3bb46079396261c4e49255139d18060788397006a35fc22192de8bf727b49d689f48b8f2a6c6bf45c3874a15e22dec25f06d116ee1bc89b68af3477419e45758a9e14922b6ca0d137235cc4c1452387ce27545f8896c8a0b22dc31c82b1106d126e4fd91a51419124610386cf0d4110560798414885f00a46be44078c261bdc203420384060cea20ad2e3192d1036725899e881335542de44078d0648ac3ce415f82be0512129c9d513b2278461289de846b0a444d6417b93f6279c4cf898326b628da064ceaf145502e62c090fd1536160c36b82070191007e00f80110b8a02e465d83970f821ebc56a857702f615343bb877b0cba198c56184dd0e26183c374857903c6056c063844c82f7004400f85c501721f6c008801f0b8a02e42bb82350f8232ec59c8e47072617143d7836b15861c4c25f92eb0dd228fc64a835514e225444ab88750fde0c740bd82530ae10c86969850884a70dac198832504a505ee4d2817b15650c7616e919284a70ec41368241030a31f492c82bc846b004400f85c5017232ec3e087af158612fc0bcc57101e60cbc2034109896a183a058c3051b81024e25d844a803f004400f85c10172024c2e0853b0a5a468c3e591e70eee1dec33f86570cca32542b8831d0162149c05e860f09c21d043a490ff26fa1d82058c5c12346479c33f85710f9614ec663876321fe0424270860e8127004400f85c1017215dc29d852d234602c44f881790832105c11a85970312002c1548761030205f4129836b0125094e1548db1066a0cf411b8cc4846b01e466d8cd700164c6c4d785bb055603cc04a85bd05ba0a441b58d5505860cfc43f887303772efc4bc4179802215dc0bc8c69003e00442e080b90aee468c058817919a64bac33f857101e606ec5168a3f03d71e1486a89508377331c1828bed03070f4c00541798022007c2e080b9234619fc2b880f3192a0c742bb8cdb19ae002c5958a890d4e1aa437a8a3f02af29049fe8de2816317048d1853b1bd602c43c084171992191c49340b18b8215dc8d1867f0af2325473e857101e635a200fc011133600440ab854d003e1f2c5a840a5826a183a00fc011003e0dac0bc80a50aee024a052c01102ae007c0528183016205e46e989af13e228fc50184f1037607ac538835512a221d463e9411145907ae35492e50c2244320ddc3a5006e03c409f871d192a081c0dd878512a20a4416e835511a621d449b82b518920e1c51641bb8d521a843af8fbf15020cea0c1c0a5003e0dac0088577253606ec1aa818282f3007c1b580110aee28fc52082530c3a05e20ddc9fb141a26e44c18355154906c687c8d5482f34d5c99b8c948163153400b830925fa0e9401c81b0814b007c1b5801107220e3c2bb80a50022055c05885770a9a0e2c00f838f07220dac32e913f147e290400c90cf12ba2cb43c2895f11a600ec26e845507b205e435689f5258e281a0bcc9f3140a2cec4bd40b182ae004400f838f0722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367a0d9c1d30c3a1d8404987b903123b641fb88fc80af024c08a8f1303a61ee40c4805705b60c143b981a106ca06cc2ec85db0f4e15a48fc857b125e1d7c31190e50016145c01d805b009a4cfc3548db714e2271477289868367074c3dc80931e260c140d0877305b608040c4810b260a365414783550f12254443a82b527d2465a085d1f903a61ee4049818906ca1efc28b80731e123c7c2b886970d221a743db824107320a2a02bc1150402024c78981d30f7206243df87c104721df402b859d0bb21eac08584210a220d940d088ef00160a9c16891f91b2e154c354878512a2255447d93eb26bd015e0e987bf01261ee408a8189040208e43be8f130f82144402b91f90056009c2779397083e4d2400582a71e3e425c31f809b0d2e085202bc1d30f7e024c3dc8189040208e43be85110126074c3df87b90312080411c801b03661f048fc802b004e13bc9cb841f269246e402b88fd1d8e002a11cc66f02160052100c1d30f72024c0c487bf0a960c1c3be866f002a17642ed87ab0f4e00ec0da820123f106261c99250822b074c3df8189022a1f0417b859d26da4c0c4aa420985de259a08ac1d30f821efc1aa809303122b0417b82090036005439d87730e9247e411c802b159a18443af861f212e002c847863f0fd2115c3db936d06d625544ab88fb0fde30fc08a8a251b0225f208ac6ad02291d260e987c10f7e024c0c4820905ee144439d4239a3f206740f782390ca90456538895312ae2cb448987ef022a1a0c37a91e325991cee00a83550efa0b6c182936d12a6255c49287ef20de28ec3568a210c8f277426b850487af0a4c4e342f78126074c3dc8393054633ec92d82f68413024c0e9854b060e1df4322851700da33ec00a85d90bb61eac2b4842100763834785418983a61f043df80930f724bac37481890a960c1c3be866f03c6145c0368a7112a624941048015244a1bd491742098bb2176c3d58569084200ec5f681b500160b44102c75f07ad06260e987c10f721efc9758a71165a28ec51089dd12f2054c0f541159446277c93d81ea821717642ed87ab007606d416b82d1054e364a049c1d30f7228fc08581d30f7e1ee404985d50a6a486c3c986470312249c4248781082e483c465803b25d6002c516839504120aa469783350dea0cfc08a41898216024c2ea8adb03a61ee43df87930c8e14d429388cb031237ac00583f72086016c05d873b147226bc35682048e770eb44d94189a4360624821873180b6122a323c5bf19b6191c01d448b935e0eb61aa83ac83130f2c98240938216074c3df87c103121cc42a3865d07fa31d412885d9217e03cc2b8848b01251cc6085818903a61ee4472818903a61efc3e08a3b144228e44ee8be30d5a135c4a989250a0a13f47e389788a0b28ec66f899489fb152c292426b80b6408a102c29105ba0d543be86450e610626102810b03a61efc3dc87c104d6151c9758189241e07120c4c1890dd24bac9458547084a01cc1ec83ef03c61df416d830b038225e45108a03135e28b45f1800b02a6020c1aa829112a2058449b88290a0a02dc27e92268c8f176438984711f0e15c4311930c840b074c3dc810b040a1efc323826b99b61cec2df826b0076188c3898f868e8f044c0ae473b806e48fa323c54b25d60d5451c89af0c8e28b2398c51700b624da323c2dd0522307463b893684d716fc60f800b007603cc323420583a61efc3e08979147628844ee81530fce07ae26b88f50bed07160f58a2c8217074c3df826b002a08142a5877d0612042c56d92570176410c1fe87308217271c102826b002a152c3be830903a61f043df87b9147e0d54510873102160b6c6838a3b0e7618743b0935507b226544ee89af04f6451c26b836d243e224444b81c51fb51cee51c8c9912ae1fbc4d791471329192e30e8c748217151c135801503a61efc3e083fd04a231d42bd8517006e4c9430e90bf02161fa43db42ada3f200ac93092e123224e2c03940e58c3a03940778fb9159e0ab213fc00700120ab46ca40578f6e005413f9065097e15c402b919084ff00ec87192d484d7074c3df87b90f8217542ec87a7040a192c51f4201840209fc135464b8a962884325920f0e62197412847319476271c4d7836d2735192e3258d9f0a9615ec49786250c46439438ec00b0e1b01b428b464b8b3a28ec51c8c9912aa190647d8e868c0f461c44b88811822280a128c54707fa31d42bd842309da112a102c1d30f721c720e9c1d30c9609441029171060a1de4554801484a3074c61092510e1a074a102c64b0e161c8c12881d30afa190430387b30f5e00541b587150eee1de41ce854505b604ec2b891f90e761a3434d86970afe144454982048d6b1ae468f420586ca08141368241030a46346839142840b40ac44a8899165a249455e93910d6a081435c8c168c0f074c2ec85db0e62192c38581d30f5a367c32587230c0d1cee4e78a29136e26047518a0a8c0f074c3d685db073a19046d782610e761714303856b125e144c3af862326d1181e2be877b0ad20b6c35186a90c0e145c02d8747139e28a44db8981104a282a3a3ca711a0e254443a90f48e7718944974731a7421ec2325c1d30c9645c4398907f0f651cc68b8839b0e622a343d7473187362a9a325c1d30c963084928870d8dde301c3d746ef8e262b0a325c1d32746) (q (ReplayFast.packedGroup 6 0x4e0c3b2893b128a1fbc49c8b8b14f621cc1798d0709e228844e389af06da2b7481383411cf610dc01187e90a35087e02b8519104a08641b3928b09e21d943f18938843328f410f839504221d4c1318369217e1bd441285bf0eca24ec4a08b01124a0ab41218a39144228ec2d585a71e420f1c4ee8219132a313471d86b11b790f1e78a8e96855b2094278876512722e2c10f839504221d4c1318369217e00e401a90e30dea16fc28e851b00f20ab43b2893914f6288451d89af1172409c3b2894311f63b2c51c893b128224944398243078e08644ca8e431b7a38ea10fc8250b7e015c12185590eca24ec4818b01062e087a3a6c7651276240c5808317947228b443e8a39144228b42d585a70e323c84545421f8a321f6a071c7bb01c6096c5e0874c8433198496c40e38e221eec3da40238b4e16ac27882e90ed224ec49c89451602222453d87ef1fee1ffc5338805106a038c10f82991b8e086401187f884330d0c1d88219062d008e3b4893b10e62c040118dd502c62fe22ecd0b10ff60d0c1d8421f8ed225143f78941124a24ec58089cb138a376c75987fb043e1af461c45d586861fea256c3d123210bae13d82ea8423176c2ec803b00ae175410885bf06ce12b49554705965e26ba256c2110e0a209446582110fce015c2ce85bf0baa0d9c3f28a03073228843b28939171621bc03c82bf128a1fbc4a08925048628ec179834105260ed44068e1b12f23b9c5da8ceb132a133c2568e3a919708442df89c68fcf1f9c51d85d51406015c2ea82110b7e0d9c4e38a210eca250c47d859d1d9624e45c5886f127625143f78a7b10e6090c4d782e906da0a646e3808901161fa61a090491c4205ac8258e7e8fcf015c2ce85d5042216fc1b387e58eca24e45c58f0714051c1638a8aca8423015c00f85d51406175402b870506ce4be42ea80570e0a0d9c179876900ae084429587050f7627c4278878d927224ec4e382931b4e2fcc3088ccc8e0b28f43c685d50e0a1f9c5d747059772084438287e500ae1e344f8852b0fd224ea3f2c7e5217d1f9e3f38a0a8fd3426c51f4705947a1c143c6c3950f191f9602b839501e60aac8488da88423015c00f82108b7b36f466f43c79d962774728840f078e1ac454543c789ae103c60b82510be9084651e821114750ab615185bd0ec108462ea8a03055a015c4f88a210b3a1d9449d8939160222245c58f071e4228e42ce8b8b10de156427882f3138e0d0410882931b4e0ed470d83c70c3601843ec87dd103a20cc0468ec106da0bda2ded0bf0b7a0b62156c5d51406015c2ea85590b3a0ab43f4882514421d9449d8b0112722e2c2ce886f128623ec21287e5099e17ba3f2c0791e0e13c41218deb0fca104c1dd8f390016142c07982ab14c91f9645681970fc922e6147829105b226ba412c05713e11fa63ed8a3b14721d9449c928b13e21fa450092af13891fa63b2893b10e6240c49c912d18121fa44df838705260bcc72947e989e21f8e6d389c68fb7090c51d84a9947227c45168a03010f44b40c587651276240c355887d0e32302418989391716243c5808f0710de0e1c7908a7d0ff2021c42e88b91d1607ec37c84a88f9b1be471d4793867e31f2343ca23143e328c4c842ad80ae17542ce8687055a0d9a343c3950f1a4ab2254c687095236823c6ca9b0ad62b12111c22313d9085649d8945165a1fbc77a82c904291cee39d85708f03084c7c74763872e1eda3a9c3950f6d0b461688a308e9300dc23891908e7712ec1e8919a8d2f498409d87b68d230e54690466d8ca606145874431886207a2254c4a9077d120e24185ee8aa719b486644e58c3a2b32222d0ff16f2193211cc9c7047226ba1abc34f20aa0d5a02bc05726fd0d967d08a3885ef31644e3419b8c42066c32742ad93ba28846368a3a84a3052c85842399d7e28fa10aca291e36273a0f5ccb51f99078e88489c283a71aac82941b7948a28cc3598a50822b0d443f1410b9eda24b204fc1e30afa1ba2049c151076501b659681ea80af074c3dc87bf0126015c2ea8ec90a6a2b6c04f80a100da21246649217237200ec5608f131a5e098c94592eb055a01cc7c78a3f07b20cfc516878d12a222dc958406d80ae175490d85350126495c1c98cc707a64f5a02bc09303a61efc3dc87c100ae151c90b8239042a062403682db060e1dc490e810b022a4194238836b1b2e09442ec857101ae06da128c99d146a3d2c4e741b786aa1e244a58957110e1fbc96d83b31386054c4b541159f5606da085c09300da48740e98771060e1f043df80570472485c10a8f130342151c039810b08a2001c6d6406d83a61ee43e087bf0126015c11c9217042a3c4c0c485470efa04542ed87ab0f4e1d1c036825107de002c78f86111b2e28fc0f186a906aa29c44a88957116e1fbc63782d1943e4d0c4bb88e11325094628b8073054e0134169406d84a20fbc222800b00da0352128c517125e01b489942398a8e239c32e83fd243a459412842158126015c90b81d30f7e1ee410a830704720f641f782d11b2e28fc9458c7085a30e4c66382a30c4e06040be84e4842b074c3dc809300ae485c2a3877d022a1eac0d98215147d08e60498fad00ae151c0394215a42e0b24100c9c727d625420d9c2a324b5045600a9225198e453c0be905880af074c3dc8a3f00ae04540e981b30f4e) (ReplayFast.packedGroup 6 0x2bd4205805701de1d9210cca3b230a28b20c7c0870422015c0128023017200ec0c78b1d00f2025c90a8943128a20ac3f782191f85063e0438211004a008c05c803b031e0d9c216d215128a0eae3f7821e86cf025c7f9421f938e08669ef92cc831f021c3b2805704224b0420580ef928227c445a8a3b13ba28846568a2c81c712b44e540878422008c012803b010e0d9c69787b3002a1c6c39983ab01422bd429680e3088a105c216919b11fa195407791d305b1038e0128211004600ec1d580a115ea0d9c02b821f010e038c20b88fd05a60b6c0c740e38432038c92f8a3e87570844012802300760d9c10f808704710d9e09f813b0e762bd2156c9ab082a0b0a043c0230422015c9778087043f00940118211043e34ba012c057055a0d9c156802504220eac21c871320ca1ebc3e984a988e21c4c02b87490ae2110c0748d67239510e61088023004a10e41d5924508b31edc82287b288730eac15682388757280c0128211055a0eac02b861d002a077c0c284390da219341ec911488732ba44de43ab8eca24ec580882510e60ab44e38a2d25523122105c39320ca082a156c2ad004a08441d5871308e233b475285710ebe03cc8d743ab95860ab49288024861f1c4c18787ae855b0ab4012430f88e22a6c3c782c9840e1a8a156c02304220ab438980b9958600ec16780f127ee30840058791199602e2156c21100461d8c3db87af007611c42b8878f23b1089e875893a804b009451e421993f22ec41644087807618040788009233500969558a3d004a021c10c421fa0d61c6a10cc211025228ea043ca03010e009410887210046288410c849f00ae27c427889c7002a1d9449d89411272251449287ef111221cc51c82f3052611645f9836f043d086638d93790075021e5018087004906ae3b0863d0ae1021e39080230422489438d849f0dea0afc02b89f1144228e417980870ed224ec5808f2112722e2c4a0892509e200bc0b583c7061e1abc3fd87fd103a228c67e8bf1222a023428f8226810f1da44a188fb032d009651e8a03004a021c4d78211002a20942788a3b0f760ba43c68768810f0094018d2a11475009651c8057004a280c4f88a210eca24ec4a287ef1272222427889c7135e0ab49ef82e900621162012c025140500be13c86b10e51009617982110ed2250449c802f104a28845c5893b160218a449280230e0a127c04382190ed224ec58089450fde2504492849f12722e2c53d8873135e3fdc278831705220b041e3816b20921abc3fd90b1004a299c39683b7114a06ac2f688a91e72089a10cc4f1135e4174278831706ea299c0b586af1c1505ae39487271ff242c2043c21100460bcc3b4893b16022504492893914f620945108705093e25143f7894311f621cc37a86fb135e0a448138f211012213404382190f6e0dac1609049035a36f40b585f707561cba10cce430b79021e33b8c34805f015c4f8805705e61564510802f010e28b4179876912822494355872904ea1d34254408784aa0862017ca2d087200bc2d580868e0b1c8438d8763007516fe1a0829306de07dc7828e2088b30a4c1a0880d18b230f46d38e1b008209d430c861b14d110e63b489450fde44b4112893b120621f449c8b8b1282249458084f11fee0c3c3fd86fb1d86299a187c6ab03a641ec39441ed82a625b2042c9ed14de287a011c057003e28f41088085004607b438a87cc83db021401182110fb61162071c9cf139226ec53089c4804708440718a3b061e084401c808501c6116438a9383004634bc1b5826504b63d4c10880150eca24e453d8a21135e0ba414c82c300f22bd4296841d03da15044ca8b4912f10c3e04289c683db150421c830f03d912b64de89c3138a32b44dd445994761d9451c8039006a0844042802308b20e649c190e31d5a464467784570dea005449d890f10e6271c8698a2d217e392432844598eca0214011821127c2271c49c8a7b1276222401a8039135e0a6417482c300f22bd422c919b01ae0bda22cc007095910564e1836d1355008e0118a02810b0e5404285bf0046280c697871108b10216412821101c60e542df8023006a00e45018a2105e634bc3b486f521c6098c12e893b128224e44a1890310e6249453d882b010a0a8c16c8079013250e2042c039082a28e451d8243006a26bc1488e79010a37ac005870513ba135c39386a915363cbc1af8241033a2652382c41723bd02161488a3b145a44b4604871903a639ac53e87f9099e02146de4023947a008c10887050fb6015c10880230e0a27c43f18015147e116430e909b127649fa22cc4590ea51f8e108870500461f6c0118cb28fb71c443e6d38304711c1610883950f9a1c443db46718e0a19c23e6c0230b7e298a3a9ca3b101e28fa1b4cad7033a00b218bc5ab1f05008e10880e3004508663b2893b1602240c51c8a2d062e021a071c7110a56038a011c02306d2086451d43698c3a1b449c78a9a8433015c28c882504320d9c0118a21042200544e38a3909e2090c3b2893b128224e44a28873124a1fbc10f42ad927229ec4a0892512760ba41b6829915ba0b0c46280890116186430d87d91096299c0d684cf0f99087e1798293068220346d38bf91c36184430c861b030a01843ec864f14ce1aa426786f90e4d008e51d85590486015c28c8825043208441b3821f0e2a))) (q (ReplayFast.packedGroup 6 0x25f47ae897a8b8f4cec9008a21138e1e842e2ce231e35154e29a85528b7b14d43918e610ef61c2c32f83050aaf147c29585539ef22b6a295c52b0a8300dc0a08b79243514ae05180070b1e100a293c6650f8a398228fc51700e601340038adb279214ba27dc54b0e1912ee35d911c895f1b6468144ad8a8a1822206c3411e36103491d89828953064435c8f9488db1eac92044599422287c222c4f322f9110e21d801c88731f1c216c79506be340a208c61b1189102e0a0835c870b1274351436789e6284a1aec5e3002a17a21abc49d0b29017e00a805e869f13cc27889fc861f254446992628157001c05542e189721314307423983222c24585806100d23f3a113c291130627ec2f58153203a3ec452a935d04de236458087c50b4a21ec3f788f5149e39e484f8c031dfd06b60d6884b109e1f6401984fb0b4e104428d42238cfe1a7a10cc503003d08562e58384837f0d5413d903d0761063e1aa837917c640448178956831322048084179a2122702090c4f9203d047e00a86a702fe36cc8e48039006a482208dc5290a5e17742ef8055001600ec38a8d8881eb1c4c20e40e98afa161c4e085a313850306090811f0585015e520801580ae007c51e80f5002a1714074917301ea03a406080150b8a473c51d40c181ea03a42ac811b02f2063c8b880c0823705e481940e981ea046c238818901d200542e28c2e81d303d408d818901d2271c501829300ae27c407a811b0312271c389906506d60bcc3b48c351276184495a418988e21c4c00a85c515a632542b886c32619046e00a87c3147603d410a811b002a171410c8d91037d046e00a80f5042a1ef40c489c701d200542e282190bd6015c4f8803b140613c45dc829302360d1c49d8945165a23143f79109069e3d1c1ae86b90ff61ff441e884524de0bcc55d8167032a055488142198e2a4e0a10ac0150f8603d451d80150f7a40cc2ac818e837f4d0400a418f8cea28fc4d7818f0532271a0c7c2e90ece25143f7893914f624ec44489c7068e0db41ab8add181e3fd418c831b02d2011c572415f823a03fc58340f5947a057c0df80f5031e2edc9ea4211977e25aa105c19d15ad03d60c7815f037e03d410580c1818200ea105c9af25e6295a0afca3901ea063c0df815f0fea00ec51d80150a5613843878e3682bf00542e2815f03f30e4c3d941cf85d226ba0dfca39002a1f0c51d8bdb031d06ae13d81a9160e0eda07ac0150b8a03d40df81ab147906fe1cc87b28357063c3c1823901ea00542e283950f65063e51f81798aee00520afc15f135d03d607a8a3c82bf089c52b40f585e61da449d8b2d17c603a600a87bd147d03960fc83188183176c68440b98e224a1200ac057003e0052043c2e1202900c64448c58802b005451e402581e2466a00ac0250422021c01880b923ae34bc0608ced01ca005457a89cd1961008e36f874e802b08448eb8015006e008c02b84190976106c25a91910ae218fc47e8443179603a436e874f0caa0a1c0eb81cf05a9039605c8211004a021c8eb8d2f018200c467684a906d6039457a8099042a1d92072d1d71a5e33b425480370976057a071cf41136d03061088025010e030405cc031010e008c10880b90416039491240b98062021c10880e301721c4c07a8cec81cb1c3c53140b9804a08440718031010e02e469787b30e1e1f4a05cc21102f237ac23680b881c700c4043802500ae038c3898471166a41948fd8ad301d603cc198800b1ace2a22071c0310ce102e601180570016110c10985c71a9d00c61088025010e02e401880e3158200dc01180e5177a2d1432440e58422009404380b90062038c00a91d70f5e015c20c841b0f1e2f2c9ba865481c7489415184bf035500c605c8087004a08440608a87006103068eb93251a5d00c605c8087004a084401b802300ae37ac0718af50a5201e401885411efe2f442bc836b242a24e44a18a7b105602847a092ec8063009410880870172038c2948af5004637ac55f80e50182030c04a90bf001611b45358e4d02f2191437a81bf144200c4179876912822494077c9dd1e5e2652071c4c3097605e469740b9810e00941088abf00ae02e4238917520ca0c3c7168a9b0f221e3c1b5840b08321d9449d8941128a21cc44488b50fde46cc07140b9810e00941088037017203bc8eb8d2f06d6057c25d8af501324b420afcfad232103be10880b9010e009455f8057244a130c25c8af50a52160404c8557198e1d9421290ed1276250c2a98b0110e620ac0e0843913e102e60438025042200dc01180b923ae0e7469740b9810e00dc012821101724934072c0570aae149a05cc087004a02e42a093108173021c0128057135e1d9449d89411272240c45a8a7b13e202e41b580e515ea01e47a040e580ae084455f82230816086205cc087004a084455f805711d9028660089a4810f008c108803b010e028405c839b08b102e604380230076028493382388143084401280230076021c05c80a11ea604fc57a841d06ce0e6c21640a18422008c01280870172005401d80570f661e3c050861d03be2be4326876106ce0fc40ba88fd001603942c1809d02bd02860128211004600ec02b818f01422bd43b2893b12862c04439882b13e203bc212841706ce23f41698311038210e62578a2c81df08440118025010e4b0401d818f0142) (q (ReplayFast.packedGroup 6 0x2d40968d810bee0edc1a9907c8bb716749618fd504421d6c2798531141e275c4d48a1712e601e418e8cc1201a0b0a110c32111b22c0441687ef11ea28ec4bc8a21063a42040a98cc1025a268c1db8d810bee427c110916c89a3290400f85931c7a048a1cfc5090a0e019c042918b12e9048e6e492c3141e275c09190d917ee0a3450b89731dc2273a091ca0f2586275c2d785ad012a16f416e82910246285c8a5897300ce054c69f833f06a60d443ca86cb0db628542ed83e716ba0e7c2689156824716f496189d709ae28cc184897300ce054c69f8cbf16ba0d4c47f83e3024528ce4eb877b1a56150c2ed897307ce3b5a48bc57f003d1c5e38b89169423442c3c249e7841e380a4f1cedb0f09112e1f7844a93a3168c4f649cf946e287c2d18a108937050c67a44818aae283424d8a9f2341087644588e912a20c6c18c85610f1605bc1e48481043a0f924cdc9c7135e30444bc498192e226344ea89e926b628024a6ca0b12e2263449acbe320aa471a497ca17140e25f45128a4d0b3e054c83b492da0e22bbc841491f893204642cc43bd8fb23aac1de850a920f1e6c12a879e920b19845b847ed89ae1fb2477c03b0b9e45ca476c5cd0145239e7a4842c91c3265c18289b09197232c3e38f67067e01f4683868110f22c3447048e58a761822470c503003e27741f3806706ce142a465c7c70a9a3f9405688b586161dea441c341056a220c8ad943a91531d7443d8b149107220c4f744e18d462a543a883d509c211d2452c6a10d46162c3118474909f280472289c4909b4c943d884c50f65212e01c83a48fcb25e450189f1135e1f94510484592f228ec5108c3313b920f630f8760905715f400f482591ea23cc4618afb1dc5203e6338b7d1895200e4dd89d512da24ac4d147f59a9227ba3f4c4830a0d12be368861d1e4901f6257842c806303740a483710b6a0204018880280bb0a4c27c80df00fa01747be804b10f11f9e84185b31c4d1f96041904d1d61177e2d485de8fc7167c46d47db85223eca3e9c4f318ba44623c9c2910eba2ad443d83d90caa06143c987948f9b009c10391e08f431e843bd47c386123f4c3d0c77d0cca1f3a3c6c4990a2d17a62f48a0a8eff25b43a680150f72275c4f287639f622dac5f1474d93ce140c4b6801f13ae13cc3a4c5a322f91cce3768356824f049c3cd4723937228344c1892b13a11c3630787058226056a33bc3051b0517964fb81190c461792338c9f70232188c32985e589320f342f2802c8c9316a42cf89b9002a26a231fc51707fe166231ece3312c5180601385988bb725dc50885db135917560fb8318868b0d142ea45e9930217a44db45df8bbe2e422f4ca5525322e3c2efc95f1102237c6a68c308bb7054c2d18c9b2231155e7508015069f155c1a789e88b87362c4fe45bd86f226a22abc34f1a4514ae4b88c5313fd149e01c828689f71f2c635440d8b9a14ec296439f8f3a257c4b188d311f6143c4f5896f0553054c8ac40e98aa62de401b91d0817f3e948bc8336813b2e3c1bc8d7b12bd01ce05f859d15b601e40398be2812b26ac2d189a880e72544039895680a3224c57d88971102368c732877e809b14d404a877d060a0b6c9a985bd0f8e1ee4293804d00a20ff41fb85531efe01e468287910f1e06740cd864f03be002c3af809d01d235542e140e981d228ac4c189b913a2054c5fd8b4f1a7503a699d938512be2594039c8810fde0aa2028c0950b7a34143c792f0809b14d404a877d060a0b6c9a985bd0f8e1ee407485170afa01cc2c78d0500b63c240028007009a01449c08adb0ec247142ce86270566341c16b8a2b130626e44e8815306823a045fd40e9812a4d4c29a877d060a060c2de87b90f8e0fbc1fc80e915d62b6c20c859d0afa179c1d0813d073e0eae87e9416873f290416bcda307562592154cd07055107766aa83a481d315f404a93530a6a1df418282db0b7a149c2c8818307f20b5c90d91c510923dfc1f787b9005a03a404e8055007610343c88d55073d03a67bf807903061ee43e3800b0f221e3c9a8820303ba4cec074440d909201e43dc87c7000a027402a803b0f1e3e943b081dd0c4e371437a80e885af01e43dc87c70b3a050405185e700721e441d28cc31a0e07746d1895f12ca22043f782a98bc61dfc4b48f1d134107765278a2b1372274474f8d3b169e10320c1c5350aad02562de87c70f72149c29a865f0cd21dc42958095013239745dd85530982253c2be8fbb0bce31fc1d081d505ad025668287b90f8e14d40c1852f0a5201e404a80970b3a0aa4520933b1d06257c4b08881124a176c2ef85e309f607744d645e383ba26aa2efd1eb180226ca27dc4fb1831176e0ee89a289f71aac65b940b18010aa62be80270dae36e42f384bd0566176a0c1c02b0f721f1c33f8f7109f615f43c785df03060aa45204183a6a2060c9c442a9a67628b42f182a90f39178e4b08925147628844ee8a3909ae1aac39342a986f247aca0589a9134632dc4d585a309ae2cf41d48b6284070aa410145df8f1e19fc3dc8a410bb64cec2ef8009083a130456d807901d335c43cd8ca501d1177e65c800a8bb709fc97f452b8a5614d4334851e8a57197c295921b0b8f163c7b8452b8cbe19a42be85530a560f642de87c70f72149c2ce8d9b0b1e1e3c20190e514ba331c52085c712ee) (ReplayFast.packedGroup 6 0x37a40bd853f1b9227c451089791f92280a0bdc17b0eb61164222875504de27723aac2a3066e0cec6638181205111165118a0f13b22abc4f6417b82f611643aa899113b211144ba47559426168c316c36713e111664e7845913dd180e0a187b08137026c005426f8c061d54137862c8eab261c4b391bf131509be3ab861304de27ca316c1910c6a24244858b0d10f6220c4e08c4b137909be137899712ce184c5f0426f832209bc4b9897b155e25b2301c62d13f510f688c8a128707341c4544115822a280a008c7c50f2a04643bb8383005a08dc3aa86030cd6151c008882487071f1408c802b0b16163c24a8c55016a0d8a0ebc7c50cae1b6c1c187790f2a046411b802d0932125468681d718a90e0e36d86570f8a1d543bb87950c060e0c08c866b005a10f411d8d0c91a3044c275425f84be06e245fc90719d50dc61b78371068648a2451ccaf188d0d5e1ab87948c7b18f46d54671a2ea45c467c46418c8219c2433c7b91d21212e29d919e905b1df43bc853b0f9d20a64af92a4904b38ac3ca47938c42067a3bfcf490f291d362e792068e2f13141ae46718c3a1b445798119005a08ec3388ed08c9718743529429016a231a320c48f093212ba0d8c1b11aaa05fc54b45db8a8e192a271c61d0c9a193ca1488c709a329d425f86a08557187466d88f11c9e0aac4ad44a18efa1dec33187ce857b422c15c909d057a0a5c1a98fc08903105c52d447f806e212a1efc7d907be1fea230c6a1097e1a92222c01f13da283c279935a822304445c743ed86aa443a15dc38f208104562d98a12816b28844f88115003e164c05a87b90f8a0aec1138e5707da13cc222917d12f90fb64b981530be223dc479882915f642041f6879f00f20a8c1829074888b007c2c980b50f8a1e3c08a89f105761ee41138e570f2213cc2228bef08c225b463385db0a0e23d4479865f07b2230c57d864d0caa158c1f6875f0c3a18840ce80d720520cda230c4f317de146429f8d2907160b6c9bb83ed052202744af895d18ca20dc461816d0ac2158c1e48125008e38a40474445919e2c0457d88f518ce1dfc29f838b28610fb65c78444844f2874527898309e60bc47d88227160226e447a8305198234a43bf42bb93e2045400f8593016a1ee43e28309087e150c6c18e59003e290450982bb0f3e5034a18836b234e0a8c38b43c3947627744078a2c8577257c46982bb073f27846258a30857719044b14115803e164c05a87910f7237241a7811526ba0e7c4f689eb13d225bc46d8153057626921cfcdc914420d9e8be8978857717c41518824832f0cec19a813b0749045608a801f0b2602d43dc87c524760aec0cb8a3a857719d46e489ff141a2754a068b6109a1065e5108a1313ba29046238b611ec9045600f834f0b2602d43dc8791032e0a8c91d89f1022a007c2c980b50f8a28ea08acdc9062628845098a0313ba2904623811511ea230c7714197803e164c05a87b91b921f140cb89ed13d627d44d289fb2232258c47d8c672476274a0cbc197135d045685c895f12ba258c46988df118623ec6248ec51e723b4c2b090a10229065e00f80b50b261f143dc834f144237241488197142e27f450e82dd21720de49858b0110e631245c7895f12c6259446f88fb0fde146c79c8c67214217bc82484a3246e104a0cbc01f016a164c3e287b9069e28840568dc9032e237447a895d06ce14742f88079028e350488c82ba86cf446450641978522007c2c980b50f720d3c6e488c3032e283416e809d118a3b4c2b08c65008e049404783c902da38a20cbc313003e02d42c987b9069e28846e48b0120ba3b1462488c3052223147698561078611fc08a88f71102237c813851b01c20fb420788be822b065c2f780e1094222fa05aca2113e2007c2c980b506ce04b43328ba1073e111400f834f022a0e1e8be8970822b007c2c982dd069e0c4c1488fbd12e6118424087770aaa138c4bd838712ee184c41c8b0d10ce3b1418b8114870f346c36d86110f2504563098839156a1fc4586886907d221c4284905d1da60e1c07082b5022a20d2271c6cb0e121e543a584e321f9118614891190fa642e404e895f12ba37e41f0808911be0f9c6eb439f803e164c8a58366825b2e847ea86e1025a27b44f589a512de27ec8779118825b19943bc82db0dc23f549618519174204b450789ab12ea28ac279829106f20e7c4678afb14f6227c3f887a50bc63f9c03f856102da3574230412d888a1d340968379171e257c4b1896511a621d444088fb0fde3b2c72885f102a6052c1488c011d8a412481f808e888b26a422289688bb711642ed874c88b311644bb45db87ce176c4be880f12e5176e033815311a2143a1b3c9f1016a007c1b38d4b1faa288418489dd1a5628b41f39263160223d42688a13188e28ea268cc67140d0d9e4f880b5003e28844bc836722f90fb646188c51da60f0c070883311461f747c283ec8443283c8be8972825b2874279935c816b007c2c9859d016a27b44f585a10b4616942cf89fb13d21ebc3d98ac325863f5437091750dea0dac4e9896f13ea27cc66088f911fe24943f783c706a6360205ac59d003e164c26887af03f21ecc37a826906d60e5c01d8ad5157e1c4c2ed8a21069e02d44bc8d4b2316387a05ac0ad044219a43bc82db00ce2fbc46c8b0102a620b43f788f51476)))) (q (q (ReplayFast.packedGroup 6 0x19340ef848d1e450bd630e86d10c9a077c1fb83cd0c950b2e00480071a5214fc20b83050a5214bc0a08d3284e725e451d89f1144218ec4ee82cb0641089e0268011003e197c9a9827312f2284c51d89f10c760c84580822711ea4b0c66089dc85972df466042738cbe2394510422789e61d2402680110f72089a137d2c30f7229020ebc95f0393234c19089f0835f11747ac41838afa284c4bc80310022161c4bc82f1068228ec2128a2109ae211447b88f911fe21d445989250fde33a41a58f1b06d61ec437a817b8e4e39ac3188e97081e10a2008c7c5030606bc5fb86e102f6004433281d7039227c44bc89c727d2290443988951e3a08e62c38a20839305ec22c41af82f611644e3817b13e220ac509826f0f8a060c6ff82bf0596004433281d7140628b44ca897927d2003c0c882f510ee21ec1a0829310ae1d7402e81c922a2185c7598273035d060e0bd89f1088a060c11c82f68307171c0c142399056045411c418382f6060c22cc44513e1060e0bd882b0022198c0eb89f1030608e408a82f785ee2902127ce9912cd05ee127817b0dc20044331866503ae3852127c17b0dc200443e284591816093c11c859d20be2afc1cb88da88b309bc0bd8503002219940eb87c505ee491c37184588e471e5467f88248dc720ac0eb87c50c224a2c36587091c5d11665168995138e0bbc8d542f78596004433281d70472341c2ce8b930ea909be008866313b9093e0fc830705460e4c1698141244505ee008866302f627720e5cc2d138d05ee28182cb10560044331866503ae1f1412781cb17ee0bdc4c9845912ee0bbc605806702f62c1413742f78f8a093c0e58bf705960044332899526b625e20e5c82b14262904008824f057e0b2c41586630cca075c0e58c0b1b9228b450182f7015a3ed217bc3e70a0e233c44f8ed317162bec81290831d9a049445f41cb8022093c331866503ae1f1450185b31c2a491c0e582f7132909be14982f11105093e41582391426093c52085b31405093e0eb80110cca20ac50982390f8a28b44d7899514824ff414883e7049e06442dc85a3138e182c58a8341111621c457f831b14f6185406f826e859720ac165863a8d0727444f5463b9cce284a2e2c96f09e625ca165c63b0b8a14d43e281d70022198c6ff851f088a1dec2a982cb17a61d8467f90e48c7720ac31d85c30b8f152c00881d70f8a1dec11c859d15b614a405d85c70a2d18ee008866303ae20ac70381831405171641585c39c0e280a2aec1a9132908e60eb8a2d0022199433182390dc227744d789951482093c17bcb3f138d09be1bc8519034e3004510853b0ef61f7c185882122c5093e4158a131816111451089f107ce1f4a11cca03047211146838011105619940eb89c714262c549ef84f9068221c4443889f0fe20c64308928b03e21b2c6ec423993e2004433189dd03ae28b41278c0b10560d3c1f3926311aa2364556887b135e00441f3882b0cca1f144ca82910c76390c16e86a9047211ec412424f8022198c33281d7049e271c4f889dd145a0f9c68389af132a2c549ef82dd068221c462f9139110e184494586a906321c2477c424f83ae28b40eb80110cca20ac1a78a41276a182c4af87a51116280c33189dd13e2341c2ae87c504de153c3bd82db138e284c4ca8b1505ee0d0443880dd01be0c6462f8b8b1d66093c8128a6684df29044f883e7138e09bc50987d314411576008866506161f143bd80110cc619940eb855d0aaa0d3c605884f0b8626044bc8c4f23fe23722e1c985134a25a49ad89a28abb111450989af138e280c27c892b12f111163e2904684df261459f89b884234ed44df89ff12e2269c2e28b8e82f726f44e28987212a26ea091cfe1024602e4922412d8526261a091d0910e9a41aa042c9a1042226f2008c0110dc61b2c0eb87c5179a34140918735010a1b843d887af115e096c1ae8287016a4364426408580221b8c6828a9b03ae1b2c5e687c5010a09bc05a90d92296170a042c7c50ef2344c00886e31a0a2a6c0eb86cb179a29040bd8085025905ee3e287770a861de40bd830a810b02d41828d070109048e00886e31a0a2a6c0eb86cb179a1f143bc8777088a452c05a83051a0e15742e1853f025a2904042c1d7139e1f1409185a3144627b4042861311ad048e09189ea8b870d3c6e487e50e45157600886cb0dc62a6c68281d7179a111405a87c50ef20c14683914b05b61aa43cb86e11152155c46d88af0dea4a2c462875d102220dc41c887f11ba223448988e9161a4ddc479859d0f660dac16193930b8643ec341855d18b123ce99693af18361a140fa85c2915f1ec40a187ae888b1f143bc81d700221b2c3718bcd04de1b844548445225e22bc46dc03b06ba1c4456448af8dc634143cb85570d962d4c0878a9b13ee1aa41858b69073641ac3d8859d0dea4a2c5098a39138e2c544868870888b1f1413788a90dc21ddc3bc80110dc634140eb86cb179a27dc5a98555060e22bc388803b135e1b840eb8d050f8a0a443cb8557088a1ecc1cb8754888b050c2228754915335e455f4755a51622a2222c10f215e0cdc0bf821284df004436581d70f8a1ddc3718d05153605ec1378e750a860d3c4f889af05224a2c880426f8f8a1ddc3bc8551061505ee00886cb03ae1f143bb877905b61b8c6828b53021e2a6c5e689f70d52) (q (ReplayFast.packedGroup 6 0x95c3c3859d12a22cb4296887511022c8403c8085127e02820bbc0550cbe14ec036884b0da21b244168a4105b619dc9a986d30d5218740bc8651030a05dc0f188f082ef26dc4fc830f02ee0a4479b41e38cee0a3c44141798a76100400383cb234623b4297406d80aa197c0798fb90da61b2430e815900da4d4c29a851f0cee0fdc2a981790b1223520bcc7611fa2046a036c05509fa3ee42c480550daa187466381590cbe03cc36886c90d5224bc5608761054e002c1fb8651030a01b451489751386078c1788b6d15c501b64a6806d02f2311c4f2896d13760bc477841799fda23d2036ca1b13ae25cc0bc815300d91b5602a815901e61b4436486a9125e28844a686d51425253650589d512e21f8e26b8fc68dab13e42cf885911be23dc62389be8bb713e43f141598cbe176a02acfb902b2162402a868d0c3a331c96241598da228fc34680f30d5205648ae815d93e2284c4bc8067142105664f886c9003a1b5434686d101e601547dc86a9129a256c509878512a2237c4bc83070a9e056463f80d302ba280a4adc6a901e6019c5088a12929b1e144a888d3129a019c7ff8a12929b1e144aa88fb129a0b8e4b6897505c639b24a6c94d0f9e37924a6c95511f6252c57d8543254a3724510879b04aa280c744926c8dab0154520468d8da20154364818e8b7728fc52089af1f3e0d5403c8257054b167456d8114831f28ec1528a3f031e267c4dc82df037d063e51f818f130a46540df418f85ba0a440c78994861f16ec52a42a5a7fa2902115cdf714e23474282417f861e29c20a7cd150a51047e68e8c1680ab1b44079822b0b263ee430e8055023e1d8429a82a502fd047e4a68055029e08ac36a861d198e1d8478982a700160fdc727876f023e1c4c34684211c19047e08f87b108de46e24a6c0551f7218743b08f1302ff253c153895a80ab01540a7c65d0bb501560798fb90da618740a787610a6a253c2a983f700aa002c08d817f238a03d4353414f84561b4436486a91476253450589ff131a275426b814f19bd253636486d11f7203cc115894d003a1aa44e088ef00f2273c4a88fd6939f237c5109069142527060898fb8929b1aa44e0894c938b4384053494d940e25344ff49c1947e37ec7038859192223724dfc9d913ae25b43f189a291df01c42a580cc84571f04238822b11a345c41cd88ee8457266c23887c101e63ee436986c90c3a213411581590a9e3a4400e88d10b961d342e887ad022e098435380cd015611d2115c99b0f821b4435490170a7608ac7eb499b8f8211c41cb839511dd08ae115895088e31f043d987b10e2a1d32232c0ef144110262d98379134d0e2651f89af022a46a2171c9750b4625ca115c88102c7266c50140f39f72245c3688a3f0d522f6451e40598daa01648fc801e80b31b5464a8a3d19261b4436480f31f721b5430e8a4d1452294402c91f913f1016600a8a550b3a03f40b18059136e0b8c3b4893912862bec53d88fb07120a442f885ef01820d446de405981d6058c19f89e70b3a01620b1c59d01d610240b189b700b30a8c2328b3505e6282c08b822b162631b403c83d913ca01645364163802a295407e816288cb03ac15182bb007604646b6416385e61da44a287ef127229ec57d893b10e60de41488c7d07120b045b983b32092058c0a58e7e88134fdc107923102861a9c25e82f30ed24cc45af8e71127626dc0c28e1081e73ee407580f30232279a079cfb901d62c6454c86d50da203cc00589f7022e1022079c4710ae2043c079802d08ca002a4d4c4f1168126862d1940c930f14642f5859f130e4a4a4c9c75f05aa05f484b498b81320c1c00e8d0e930f005450b49819e1a251c856869e8313062416048d985ca2362221d14f07261f043d987b10ba2173c87140d181320c1c1518a5b01a2110c5ca49599f2e397a0aec0792105034616980d301a24bf4038815c921b0a440c887f11b9924261488191184d23ce2a5877a91b30d541488c8c91af450c5f148d5809a2232467c0151482007c3be8573144228e432b933b1056195c51f8e9b147522fe302866e8943151c25048a98bbe25e2445c1510be9181600f86050cd20054415857314424bac445878512a6249452092eb2676277460c8a3a8c0b007c448882b002a223400a882b140628849758a3f148216a430248918ae6007a446c7cf1cc1222e4158a3e8c9326ac32489a6910729c41aa831d12b121de0088a3a90e3258c47d8844909f3e6c5164821a476391a109c33b1aaa084a38dcd050dce430a029c2a3072607e43d884c524c21c6c8f682631f1e0cf41b0805301ed1f9619f88908fa71f1c47347358e6a29023e2c65719c51e962e587ae8eab0a443a4c2ef031d12a61778a7306aa12a44a847358b460f0a382ca1712fa356c4e546e382b61b8638282e08c97056c2e3c13509d5138e44a8f3088b33ae4550882684130bc4104415b89d623440ad44459e3638844b344298eee40643bd434b8bba46d217bc35517c62544469887518fa4dda17ac7330e45028e11380110c3a1b4417a80a3003e19043dc876f0f8e0bdc368861d0cfe12bc7bb869e85ef14a429781411b36179c25e869e81471b4400885351c2623c43dc851f0c3a0fdc2a9805500160a940bf80a30d4a1a8401a910685eb1b4411388e505ea0bdc4788a990afa138a17bc61d0da2) (ReplayFast.packedGroup 6 0x31c3a6871525161c446d38135047a271a09ac8b7106e501c14889b0818f08742fc82690886085417387c10f2e467c3bd909912d616d4063816f114a0e7418581350c1e16342c384490aae03340039131269a1d84308838282df0b9c3e0916f24c24c94923816e818f17e410e85b505ce25ac3e090990ef60854516879713360e4c1cb84390b0e45bc945830b15aa1aa42ab84dd05c2031c2c5844d21da0f643b0828f1f1916d617387c121321dec2fc821d145a16d44cd8ac3072e4a2c26e82e109861c340638a3b089a0f645ef8a3e8b6b1f04173877b05b625ac84c821d0bf209a437a8a2d0b6a22941ce81350c1e132451f8a3b06aa1ad22dac5b5138d17e63e087b2888708743e084430f6609a495e4443843a0b9c3e0803709ba0b8438680bd0ef50e6e00a834f0b0e282c27c8a1a8733339451f421d8f8208743d28a02843b110c1cc89af002a284c173919f0f820ed44e384f9043a199441085cf12f21674495421d802a284c27c8399135e1f041da89c706824f7c516844305ce467c1cd866f132a182c008890d147e4a2c5c9859d0439173e3da93250c95110e3e0839b076a271c3cb896b08861ebc2e585cf2516161c2ab87f11825173e3e084431ece27dc3c3444392d60b9c8cf8663145a28ec4ca84a9147d0e663e083b5145a0b9c452839908861dea2daca3b147228fc499899488870c1494589c7147e2654a078bd487371f041da839b1a0d0ed63d887af072a1d321cdc23d07ad0e6691e88af250a00ea1a3d24f193108f63e08393088607e43d88d5f060e17443a685cf04c608f2173c53b14060b9c4e387970a7615142ab854d0a9e1f042da88a5068e00441cc828d13e20e6c9458a39147628b435587d687370ed44b643998a8a0b9c4e389f10a9e08244bc829306822c0a1a3c5f90b6a0e641cd803b0e9a1f0445282e706d615142a6854f0dd646d44e38a3f068e2cb43a94347912a0d1c51d8979132a0bec72546eb938e0a34945888325d628fc51689f12212254445b86ea8b6b26bc17389c70bf20dac2a2854f13e225e41a08aa485cf266c4b9928b05ce17e41c9836b0f2e14ec2a285570a9a153c00a85b5145a28fc21c86a913e21f5c4b6916b13451f5e1f392d30fad25ce17387d3147d16d629d854d0a8a17ac4ea89fd13d228144d38a0b08721f4c3548bc905222aba173c5f9072e0e5401d87c10e9a1ebc3878a3b0a7615144f88a030a7617e41cb839500761f043a687af0e1e266c00a85450a9e1e5c2ab836b07261bd44b9849f14721ab464c8a1312f226bc4a8895312ae16d417388d3124a1fbc7fb816a92e728ec50182bb16fe237211ec2a3047a47b22fcc7c10bf21eca4b5c54d0cd2467a4adc3091f5e26124a6c9af038b152c183877d0cca503c0e2444b882e112a49fc5cd21b524be24c90e4923b43c43c448ed8a6a0c1c28f441198c22e9214dc29b0821235e46b81390009235e9dc813901ed23462f785f1090a3012022c0451dd914f629e8a5a918316e489048bf8a86262a452c8d108e11e4e32b8ae68cab051c63f44eda62e154a24bc3fd092e13b45b8865500561e4a441c7bf21b121662a9851690970c143d040738746199418e84fb00e521063e08e46905b152c3be44f5831613d47c247879ece00546818231247a2292382c19d1a051b569458a5e8da740243ce46978d7a0d440c98f928ca30df468b45d58dfe0dec3ce45c58b5e418c2f8450f820e143a2d5c29700c20ae227ac7570eb613d22d3c7bd11a245c43a687b288b33acc31a863303160f7a21bc53318e90dfe14c87dd0fb220241bf85d4884f21d434044018a7a396a1f6c4270a0d0e2651689dd147e24744f843498f721ec217bcdf7144106ae17281aa85c739ec1a44051857e0142108c7970421014e00a805280cb019422c411b802a046a15dc51910b109e647e8a84837f0bbc0df4221827a1a5a0fec291086d05fe45f805e82f30bc41f640ed85460aea073c0151425002e073800a80eb03b4005404f809e002a01ec03d0015001e003807481ef001c07b40a7800e029a002c00501ed05de4ca897913ba2e2451d416f8f7a1b847fd415d92fa259c710896a81fb13cc1f18ba281e703cc7dc80fd0da21b24354861d0cea0154036817702f2021451f865f02ba403c0b781850ca20f641c4817f13f505be1c489b905220b7446b40858c3a1aa436486d11f7203f4079805500da19d40bb81790bd60d3c32f919f0f8211c44cd854f051a0c741b58d0725360d543c389511296255c43a8881106e221c3f78085088e0c6c18c83b307621c140b7811d04ea09e40fe886510821a040aa417993e228ec1a7817904421e144a8895311a624941718aab080228842d5859f0b4e0bdc4eb440193fa27fc4ea85a50b420bde7a890b1182d0b8e1a7850915722fbc4b88bef0b3e25ca110ca1b1452167c50541799fae28fc51d817914420d3c15f895511f617bc63384cf251e2544469850712aa23ec24185f10a12252c44f88df044214ac4f1856320d23b9c79c8ce708c604940468823118105e65108a3b12aa23ec63389dd155605e20bbc06d01e61b440bb8592854f0b8c4c141798cbe1e144a888d320f2171417b8185194e19420bbc6d1147e015429d86770cbe4d4c0bb82cb03c6341c036884b0da21b244168a4105b61aa40bc41e3953223c20bcd3b506aa))) (q (ReplayFast.packedGroup 6 0x4c410e86690a7e22d210ec2150dea29043dc80e90cde013410e422b966e0482098c6f5148208543dc8ce5250a34540988d57147637fc2ab8183842a1bd4672859d002620ac4ee8a2109ae28e45098a030306311451688f511f2197c46189250ac219e4282418389ae284c5018e3513e104c610a87b904560a3486b8182810302040984183945a1bd41a48393043a1bd41a48393138e33943dc92851a2a16744ee8183140508ae10a86f506920e4c4e38ce506d61674009822b04ba28ec4ee8a2109ae25e42228153246a226a12ec65d145908ae10a86f506920e4c4e3836b04120a4c1158a43132e08f60c8827b0682487a115ca3b0217042c4ca421d8f72004c41582f4823f047c64c4215a67628fc51d82150cbe29040098a2114721ab41154215842a28ec337817f267628fc4ee92eb043a4a2c5208a2d142625e4009830914420e243c288f312aa2f7c47d83d9188e280c821805b075a26bc04c846d1cb9087652080130fc6288210aca3b1472197451f8669145a26545398951116e43da0ffc8d9135d07f63e3807c83eb14ec8d1852f0b9a3e9a0edc7830b25073637b90d2831f3c2405f417787fa19742a3845508a212d424b416f8dfa16dc5ab415b87ee194a09ac59f1c0241a2096c5a1099617ba084c02b0dca4582074c7af0f620e5468a40a5806614ec05285fd0b0a162456d921b1d0a3dbc28b40bd89522652052c033017a03a42c280a481d314ec9b38e6081b344ac8a69380817b14ec3bd8e6101b24d9405e40d98a763dca05ec03301d214ec019851e814b14ec8d1852f0b9a02168e88fa70806145a025ca4127fa4ceca118de28067001c01987c71c8d00ce51f80070026012c29d8fd3006626bc2fe8400806728ec52082dd00660192025c04b000e19ba025c8e5147e004c29d80ad000e23943be900f1476012c04282db1482256c025806585220192042c2db146e24c451a823500cb0de479a8a70809728fc019c6b91459001e29d8525000e403c472804a800f14ec292801d000e1f1c3b880330132012a02ec2330671012e009818e80672ea429640078a76149400e803316aa14b4206852f24d216742e4867f083a00ec2ff92470026033408b80f7000e161c7bd933d03fe012c354868d070216ec1b5833880974e2451f8a41191e3a0a019c53b0ef602f4019859d09d6183c25a91a28067004c29d924700f21dec16d89af05222904a18895f11024ff41614031a67a004e3e082e700261e4c8cf877b0cba00c40198b1f017a012a019c0130f8200c492382e70f2628ec3bd919f0cba197c00e82db002a280c02e8065138e341c50989dd132a26bc9ef84f904f60d1c1a08a3f0b0e27c40fe808511c61d7430c861b0fb20364019859d0e9a1474121936080670b9c00987c1233e197c01887931476491c019805d00ca271c4ca93df068e28fc052839881b3133437c840f08ba16c42584085868221ec44287ef056e306c13583ae80cb1f041da86f500261f4c02e82e70f2628ec8cf865f132a495451f405d947200ce00987c10062491c173919f0cba1e4c4cd8471010a187442692e50065012e2e58529021213aa018c01305ce467c32e87c10f2600c44cd8471114a021430e932525ca1d34325403180260b9c8cf865d0f821e4c01885cb009601742e792610dc501762e5801305ce467c32e87c10f2624fc8d1815b096a1c32025c2e70f8247a2018c7c105ce004c5018a39202e004c173919f0cbe1f044ca8793147609ec4bc865d13ba0054509877b05b608f44e3803101b2214c44a892102ee06340c3805d0b0e28fc356804b19be16fc1ac86f9200501761a08293001e13e44f8805d2566019482740d9847a271c173801306820a4c8cf865f132a25e43c98a3b165a21cc64c8ee9147e031e2c389f0814b05bc3d9404ba36228ea019c74d007600dc2e34013843a0b9c3e0919f00661ecc13480130e1e1ce4052803a80271f041738013043a210432580370dc100ce009821d0e9a1c4442082150ba21f04173877b233e19bc18280a903b61c54945826304ba099c3d6859d05b628b401992eb0dd228fc0258f7b04820cfc3c58951116e21d431983d911723cfc15b404ba51627c451d8a7317be254446985228067087438a82630e22004c10a8a2d002a1e0c2c3858d1a060e6c01989c706be2b1419a80f7153100ce4f8928b0626341c51d8811155a0d044018f191291004e10a80150b8600545098033043a031c3a687150e2228b400989c714760a4c7ad8a38802700cc09689110f820b9c3bd82db12d60874063874d0e2a4a2c38884250dea28b411e830b015a28ec00986a9085a4baa009c191121218d44d8890b04f63d6c869885b039a0a5c14a845f1aa2004a019c12d122223a41708a2d12d60874063874d0e2a4a2c38882430b3a085437a8015131a263c4cb899909f232648698ad10d56267422e845f08b604d4189823d0b0e26141488811107230a414884f90316064c0fd943b10ca20043f0803300d20364044804a826b07d44e3412d945a1f04173877b05b625ac10e80c70e9a1c549458711042a00541c18191131a263c27c8135106e08f409642e18f820b9c3bd82db12d60874063874d0e2a4a2c3888215145a00544a88383032226344c784f905c10e0e43a88b70c6a1aa4975842d0f2a3da44e342e192962544516896b043a) (q (ReplayFast.packedGroup 6 0x284c2ed89ae819f0ff424e849503b23b72066c6591db9030e1fe861d120a12ba02fc93d18cd016615180c3007500962be81b7004a002402c857301e200d400a805f01c60c3c2ce8143026e05047948579051e110c167895d165a0d942f481bd07de145406680cf06120072221c025001206dc0788035061e050c2bc875f00be038c01b85470ad214443a2430f806a03c40db805f01c600542b98059004a15c41ea8cc721490b3e00a823fa86229020deca41253217a418789b7146a1e7c16e854b12be145c43a805b05721f0ca0140e3a4e61cec90d405f836e016401280f1006a017c93985710e760f546638015163a01e404b81bd242a24ec49c8b2d14f60d9418780e2837b26d45288fcb19a906de01282cf08e6188c8fc8207271208fc7f1405f804a0024078803500be0a8c061c3910af1017e00a857300b2017c98480c308864a62061c05f036e503c06141b7861e3a7452a40c380be4c24642405f94a612fc52881b71f9606f202ec0c30176145a012c0f100ba15cc54c91f91f4a00540128391027e336c9b48513016614b4520844d135d017654c805c804b2a6401b802500bb050c92d405981e2017402c805f2891133e9058a8880bf0fdc30f805d23f2017c566405da3f203c402e83f71532078c9b18fa480bb37ac07884cf1f4a1d7c566865f061a194c11f805c899f0054520857306d60e842be8a3f03374a9c4a58be280b3050c8fc84d1099e03c48fc813f0c8a4d8c1fb80591532066c9b444d1828647e428a84cf80be00dc56684e50c3e0092265c61f0c424ada25fca2714124a0c2cf80151431024e1a980928963342c32f8640892f44f451641ff83fe28b2238d3fd132a284c8189070889b28844548a02889326345058755134d07fe4ca81ff147d11163bc877b0a7e19ba221d40f190910b646b852e817302e468a440f9dba0674682440d8c42187c38e440991863b4a0cbc035006e0b9c0cb43f187e226da0d1cd4503461a821f8ccdd13590f0629983fd129d0ed672e8c7f026e1d1a1d7d0510be10e763e387788737193432783ff033a1624016435987823a4a1a3c76512762c047628ba320ba3f02190d1f924b63e947bf8ada85d70fbc8958516841747e42bf820a853f133c2d085ee82e716940b941d39bce15820d4c617053e1fc20c6c4cf0df2074a0bcc75f051e2ada0a4c7fd0fee0baa098c23b1f15015602a81a9035e290499d801f147e082451d8a39142627c464c89570fde252c44f8afb12a624944a888750d5a13cc1aa899512f209ec0df8f3102f247cc09883590e560dec0c684a702910aa620485bc835f06a40d780558c3a197402a801f0c9e193446383fb07e20d1a0d4c65d1482007c1c183990552265451d842513e206a451c42a993e20e0c51082a911a618ec19042a991ee25e41548a12873318740ef86d1118e193426886a48007258c47d895f11be234c62490a11e723b140018df88713197459243838cba1f1c84643818546145c22a8f0909be02fc07691d485f734141af82a3040e3654663833b0c4a013c28b40b782a60bec05b40858a6a486c297814101090d1e35086a5097e11d2018c2df00610b9e998833485bf1f2c84c425386f2354a0d7ca41147e457414041a99056284c51081c10a0618a452084f30b4606a48ae88bf04a627544af895d1bf2237c4618297052a3c1c6f085608353288452081830b4613cc741895f12ba259443a88c30fde15844d793fd05220b7c631827b03522ffc8248e79035d0b863e786ce84d719741fe8b29018a410a08fc6ad023d0976183882c845714d44978516843b019c44e41878f721dda0c1d33b1476290437a8183147e33942ce810b0f721ddc0098a21002a28e450981871bd2152c2a889af0c7627741488c6711ee19f447a418792f24cec520801514261bd40c18a3f06920dac3dc80131442061c02980e9135e08ac5014187a676290400986f5021628840c18a3f0f7225e43bb834906d633942ce89c7259a218c44d89f111f6151c4224183a67629040098a21002a284c0c389790306054c501859f20ed061e5f1818712aa0c2447d821d2476277210ed33b1476290408580151426004c5108c47172a280a0c3c995147628e435686f90df64cec520801314421bd41aa8be3095206fc177895112a6252c4ab8a2d06d621d4492889f0fde4eac0a8814b1012061c8ae8646830f265400a8a13135e0a4463e8e43030e1edc0d78e630b3a15820c1d33b147629040098a2112f2060c49a89948307042c9a989792676290400981831441085693d85f0830728ec5f182f112aa255c47d87ef0dea0d540a9923907720dac39287b70b3a17ca0a4c7ff035e20d4070856682630df40a4923882174cec10a882b0dea290400987b919ca0d24457836b0262042c1ae8a3b1472284c50189af09f24c94148821d10fe35cc4bc82e1030619a4135825c85c328e451d871b0e1628b4135cf5b1329087609889af042a1bd4520834900261ee44578ce502160d749928291140620ac50984f9043a1c6c5f9421d826226bc10a8a4102160a44501882b142613e451d8183118a1974945410b821608541138a410dea0d243dc80e9138e04c41b58013147628e417b89af132a09ec1a08e211232226433d913a8217290410a86f50f7203a44e38a2d043a28ec7ea810b1471087652082150f72) (ReplayFast.packedGroup 6 0xa040858055029a07dc29d87930066012c18e865f0c3a03cc0dd864f138e0614778404b83ee01540a6853b00262904085879300664ca40dd804b14750866a068b67147506ee29d879300261874079936b0ace07d20a6c10b0432284c0dd814d140506ee0fb8013148215d4213414d821608640fb8013148211c44d7410b83ee004c0dd810b0cbe195c10c8a131482192c0a689790a9e0c1c1aa8be312a2252c4ab88d315f61fbc46084f30a123b1402d80691dd611740a3898d05de4e9a0a6c2bf015a116a085c1bb0cbe195c10c8a1300aa07dc01982090cae13cc5f1895111a6042c5f7897c82172f8c4ab87ef12a624944a888d306aa197c32b805503ee004c5208489054623c408586c1095206fc13d905706f60df49e3872d07721afc4ef897b099a0532254c76312cd122627981f7002629044e38bef1e62259a0ddc219142606ec0fb84fb002614ec33b900f1482310c4e382a311e24cec3b1901a837707dc80782bf0432284c02a81ba88bb16cc57d889f1682183c2b1883101c1116e509805503ee06ee0098a4109e62f8c4a8894b11a6237c57d88c117de13cc4b8896d205a40948418ec506f633aa02acbe303ee004c2a681bb0f26140c02a923b0716254443a89af12f20d545df4427884e25c44b483792059109e0338be3075a254494e89a6837707dc2a681bb084e2f8c4a888d3241e1b14501442783ee0b7c2134447940212a44c641bb83ee479c0fb854d084e2f8c1aa895110ea06ea21cc29106f24f720ddc38b087e06ec4d74427947602f4516440788c640121cec7bf109a180c46d43158f7e0a9e678834b19ed093e7838df51889031e3df80c68007258c47d8c670006275210eca131f620a9a0fec041020203820fcc183190e0d920fbc50303b7007c0ed415f803e284a063c59303f101fe2bb8a12806301fc51f80310022031c51d8013148220ac4e3834105260dcc30487c70bd600440fe821d069e192c57c839d03060b6c65283151886257c4ae8965051a21d444088890fde111c3408319076625b44bd897103ee2e340af421d802629044e38011044e310a0fec013148200449b884ac818f01fc51f8031018e161c51689c70026290400881fd030620ac509928b0526329418a895f12ba20dc48784f30abe07344f941fd938e07f44f883410526004c52083730c1220ac5098a0320e2257c213897883fb27c43048341052607f4340897883fb1f1c29d877b05b618240098a4105260dcc43c8873161a22545908f310aee284c27981fd060a232c4b441fd849e2622063c877147d01fe51f80310c12004c520801103fa10e441587d30b0e060c3548a13018e134c18e8a3b06f21e744af88d300fe28bc4ef897b13e60f9c0338aec80ff0de44af888118020a444b287ef10ea41244b0892515f6257410e89ef12de101c56c807f08ba116c1a98fee843b0a4472a84f31cf22314309861b12ee276c03d848914fd031e51f803113ba031c51f80310fa6182451680130f8e20ac50984f308721aa40fe87d3148200441f3821d12f625f46d08ddd1202259c57d83051eca1dec29d8970843b4a2c10e44d3936226b44b489a3134a184c323448987c6134c22d84888c974dc4520464789e60872304c6090f8e153c00980111fa6290447393288c131f1c0088e46806328fc2a686090cd2265451f8011147600c43238a3880631534304866903fa00c2323c01314821bdc2a686090cba213a093c8dd11be2c044af8c490a120f84093464180ea0cda307c8c1120e299a2a8cd67040e4c3435180ed257d10462088e16863f151c69340c5863e15441fe8423018a145a2ffc4750d4505c62a89116816f05c40dc400f801e02da275c53525d617fc3898715007613ac28f45ffa5d6004c00a85ff0a6a183a300c5350c02183e24c851e8c03004c0c186f5002a17fe2e190e5130117e62fc822b0c46189405945f98bf226042758a8e8bf3004c00a85c30056123c379869f27321c4c68a803b012e2b6a2f6c61f079a19322eec75f0bb917a639685ed07710c3e1878a248bc7043446b45dd8c3e4c344bf45a98b52167c2edc0e71481174694b8a21002a284c20dc59f1405080e8e2841d09861a7a09cc41b1a4903ee2c78d050afa43f407d820282670ff42068caa81a704cc09c80d28b9f355c3378de88b9b1e5437683568b17151c1518d9504f23c4c20c8cc9262e179c01a83910b15172637e8a668b8f0c2441645c38a6a361a2b3c3d10acd16fe8ae85430cee00741da88be8b7b487421145bb918e2a422dac153190516c61138011070601522c9c3931a02199c0a0858b827a45da2b3c41b27e912c670984b08a83081454c4527a0b21a8a082cf0f1e5a0412167ca3b1442284c51c859f0d5a0b3a291cd9d1cca385a282c4c30841115629a84d10cee11441fb851e88a323f498b909688470ff42288455096a108c63a44eb8a82154a272c801122a1b1a26ecfe30bcd0e0e0268011070605dc0de801889a313441fb88ec89a323b456084ec878f05440a583c6897f163c68287911941103e3308591081d0f0633083c1081f2cc420744af8bba2122226c02b0c01110e1858b28861f261c50342cf89ae1fac60c426ba54634820ecc3f71531020e4ba89ff1356020c2f1415d938e0dcc78e815c837b09ac0bb41b798aa19ac29384e8828715143c9413792f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec221cc2970fb910d649c8a7b1e8201e429840fb8b2203ea213c2f30ece24ec4398e7900d21d6c5f242bd974601a431882bc87e33d0c5d943e381fe42c20cec66103390e6e059831085cf0a8c17385e3067906261aa81890522210a1cac4e70cb21d2a1acc37714cd0c8e81c8808863b0cd419e836111ad098e151826304ce03b419a85e305b10bde3de85a700a50b7e7658efc838f0e4c151870f0e2e102c09e81c6859725444a5888115f61e7c2b641319e1204c419d42c38df6299a0ecc1d902f10a9629a851e851b0c2c47542838cca171a099c54902650a0625b8abe83d70e5c1ca803b0e1e1b2c55f84bd0d460c8c3ca41c79e52444c16c41bd928a1fbc49c8a7b06ee03041d9419185d20a4449d8873056e25143f7893914f641247a08d810ffa00fc40b4163802228fa08fc0ad018a28b451d80131442005450989f102c6012c2e88a3f07861ee42128d4b1aae26544d7827b05ba0a440c8811f112e23dc4918bff053e06f462686a90d7a23443ca855d06ea1f920dec797030619d43838d5d10a23a520b1c9f1009628fc3dc80ad018a28b451d8fd517ee150c2228995135e061c16d866f084a047c44b892302c61bd463c80e92495058e13d89f1009628fc3dc8013002a3e6c51c8c4d0d521e54412833f19fe0ec4074908902931c5468a411f852226545168191116e215443a8f551c8639e40a440c59476004c5108015142603144f8863b009628fc3dc84b10306047c4bc918b10ce26544ee827b1e5e228c49189291406234c42a887511f616fc284850702e60a7c4d7806100d20f8c1ed82dd23de3b54533855d038d047e0258015002628fc3dc84b10306288451d811f0712089c4ee8995195e330208fc013144217448be40c59476004c51080c512f20a043dc871b1c261b3c0c189dd198223dc47c8881124a3cbc4ca8227051a058a062ca3b0026288400a8a130f2e13f44ca827b037a28fc0628be3037e27744a98955023e135c49288fb0bde3cbc14f85a504aa1c1a0dec4fd132a28ec0098a2110ce1ee438d8e131bfe271c0c189af068207ac07740c5802613f432e81bd01890a061408a3e833f067c76e4281802628840a98a3b009627c464085f10bee33042ce85d109920bdc4ee853515b6112c79d8c750c424c6a132ca2d009627c4385894d11b2265212bc2910589094e26a8cbe847f18843af88c7033e132c226420b947e3f743c241df8e0a077a101c94311f624e457d85c483772c043ab89f10a0e14241ac83e31506186c51c4001807a28846d581bb0002284a0ddc03d286250345c781bb03ef007c4a6854b060e233a0ddca21012b0d542da8978800329043cd83550096057c000815119050006307881517c6255447d895110ea0d5404a8001052a0adc629806a82bf1c0451c409597c6252c44f879f06fa241c1aa860f101220c4731856303fa025208ac18f02be145a04ad015052e0382039ca41007a1e0c1aa804b109606ec03981f70b3a1744294852d0a3e0f2c03c849919b2100c04a865f022a22320fbcc8f047d06ee00f896f134a1a0c8a240738f0600f44258a4100e617445f18951129625544408afb11f6020c5c78c5312d101ce3c1803d0cd21ddc3e7884b14820d54039815914821e0c42586690eee1f3c03982cb153206ec1b5847f0742078c8fc89270b3a095c354940f033b067476e41e38076179c29691d11efe145c48f8d5482b30b2c54c86690eee1f3c425815919b606ec9e8847f074200ec6b58283041a078c33491f713ee07a43a7843508824e0428b41e3a56e355426e93b90a5906ee0c785170642057e24c8599021e2ac20a6c2a3004a336c6b58d95122e15448fc411587ee19942e3801b148201cc2a98a9903c6082c8fc8f7f0642190c14280e304ca07a2036c3ff07ee0ff400a806d0c3a1d84101811a817b29640f1403d821615140098a410f060534516803d03fe26bc8498a3b0d7215cc7cf92cb00f20a9201ec14d145a042c2a2803d071602f416f8a3a807b05340098a41021615cc509803d138e480475e895d20e2280c05287cb21b2404a01ec10b029a057c2b98a13145a0d540098a410a8a0a8c6ca81bb21260c1451d80a50d7229cc08a8a0312a2252c12b84f911be3e2457d889f06d6469c3cd82d3007a1bf403c85610c1e14841e287d88377042c0a6815f145a02f451d82a30ae61f2c9238545198e16142c48f7b21ca359c10385171e120cf419d8391046e35ac270415f829a503c5388951145a43540a6810b0a8a424c4488a131472004c520940f14e2252c57d933b147642ac1298a03135e485c052414d86aa004c520810b0a8a050c0a681c109fa19dc6c181bb2676057c51d8253135d06ee32f806d0c3a0e6a0afc8e1281625ec56c90ce829b053408581430026290451d89950376271c89f815e83773af4271415fa6761bc20a6c10b0286004c5208a3b132a4ff40df410b809627c202ac03f0585012e0258503003e284c3b189788097042c025805503ee491c3e58a3b0066277424b8a028217140c0fb8013148205343e5810b03ee05343e5804b0f06153c45881fe829b012c02a850303ee004c520814d0066007c5f1894b15f60454a18414d8a0628ec00f80550f0607dc0098a4114262f8c2798427165a14ec21c83f0821710a429d842702bd012e0fb80131482042c0a6853b0f26) (q (ReplayFast.packedGroup 6 0x47400140d1836e000451f80030342013408e8003000228fc0188171036e034415187610b1e439417d41a1800228fc0188171036e0344001801105460684337825d03ae072468241d780060a8c3b08627079e147c08e40d180060a8c3b08011242e151c0d08d05004e072431382eb01a204720e4c35f0db2081c120826b051506de0008a3f000606dc1c188eb0a8e19742de41b7800228fc00882a3000605c44788031148207246e481b7281a13f443841c98b7e11520dbc001147e0a8c00888f1030600c45208dc904f250320b8c0030546000407d8a3e824f3d8c51640958546365466d9316800300f43c18a410006000471f8a210f9e37fc04a4001800200f45208a1300060afc093894d1442168ca078c9111ea28b410a8be912aa23ec5254127800200f43c1800305463654663862502e210bc09383f91e1a124c27685e1083e06dc19a8337041a4ee486341b787220e3c0db412782e2000c3c18cc70c4a0a8c6ca803d0412049c38e81150a3e12542478391071e178420f81b6824f1e0c01e820902e2000c0938cc70c4a0a8c6ca80010a6a152c2f0841f0036000c2a5853500560a8c6ca8495091e144c0e4936903ae0c143ba877318a9075e151909705a64364332911b06621cf435141c9a11e026c07681b79ad649e20b8c0030f06049c66386250546365401e8a41142607242e881d70412361c0db854b003608742cc810f02324da419b807906d624b43cf817113fd087600182a31b2a01bc98d802d212e081c1428665026207ba0dbc0031b0e0c143ba8773089a06da104c0030942151c3318307243a0e020ebc0030f06049c1518d95000200f420182ed0942485c2a3825d243a04541c8838f1ad600ec26f84530e9e471416482868393000c1518d95007a1e0c2c584ed0b85049e0008003054636543c1803d0d521b346b3878512962bec093858b215a170a093c2a31b2a29042e891a70f3e1d84005836b0d260cf2000d13f0f0600f4520800300020b846984001807a28845208a130b46195c01e8003024e0c145948be306aa252c6418afb254e0e9c000417192be258c46f88fb20d214aa093ca411426168c001865704ba08246478000807325444aa88df11f6420c2954035943e3ebc4c8400387aa27c401a801f1426014c0018a40806b007c01a834f0f0600c489f81271e26087401c817103920d246e4862d144107263c18031003e0d3c0eb40398f0600c400880b5003e284c151803906d60e4c5208dc9039224b403c8233212d00e600887830062007c01c82331e4d00e605a801f054606e401c820d05ce0b4c119c30704e5087600f80351e2602d415186f504c606e411982d1043a0b62168c7830062004405a801f06d60e4c5208dc90f4609e64b0892508ca28ea119c01f04c60a8c119876084c70e3c13142338c4602d4093817100323c4c89f81b904660e44688803b09722f14227423385460b6400f82a3043b0c7434c87608393281c4ff8a0113d2203c4ea4127803e00d41a78783006202d45098cc70c4a188c09387b90ee229046e48993043a01e48c7836b125a07244ff4127998e188c3128011227e02d433787830062007c15185cf199e08cc9dc8279066e0d84093427980f200d43c18031003e0d3c509836b07260b345208dc90ef624b45e381c9870e27a2093c7830062007c6b2833f016a331c3128623227e00442e78ccf046601e401a834f14260a8c18e86990f6229046e481c9112e23dc16885fb0a56049c28e423385464da408786d71aca1654192832b091e0b6435182630371075e1b5839303ae290210ec0b5003e0a8c18e8f27041a06e203bca2127e627c201ac783006202d400f80350b7e01dc1cc865d014501de0298783006200d42df8011003e16c41394035802202d400f8a13006a060c0298a41000636ea01ac0770a7e007c6638cdb0c46332498b82790832087401a839100ea45da10ec783006200ec2f387b922e101de10e835700ed087605a8783006222fc008801f1426060c0298a410466168ca06895f12c6234c47d8a411426168c10e937280ef331c05a8783006222fc00f82a307c6336c311849f0ee64c5c3ca882506c2123c03b9369064a0cac29382d886af331c3c180310022007c151878f13ee17341ab86931f51127e66d862308a102d61ea8783006202d20ebc1d725490f8e6638cdb0c464c5c9e5827887ab042c51f4233944a287c5118f9b1321000e0258a3f0022060c01884f3144228ec51c85a322fa25e40cb862922ba16fc001879a832f012c0188a2109e645f44bc8a3f002228ec51683c31f3648ec4ca411d90561e0c01880531b9200445208233281a258c47d8961124a257448788c312be22dc2f085971426060c15187910b22163c07d87610c4e0f4c1ea81971aaa016424f84c7099213bc2a3838b14761cb49958687268613e42f98e6b0ac604741f141979426035c07b8563032e13e40f88a07140a2b44500423380a620ac1518d050b2203ec1af87610f2a189c119833b032e03da029c0110f72014a24bc76912722bec0e58a4089130bcc7f544838df649d2238c353056d1176364861d0d4232ac34f91ad24c9015631291348087010c02a445b8a663cea225c7570c5e2eca1b8c153169239041b885f687d7120c1f5415b8c3e056a222c9590f1e11065c082071a0907ae38487bb03d6) (ReplayFast.packedGroup 6 0x26047bd85110226174405f89c5085205143df85e0817f26bc141801d11de05043db8091a3522902043c03901620c9c001844481071aa40588207000600044d7808309821edc6828f7b148228fc2e891a8810702c434a803915321d7c001920b040e0004706820507de0fcc043878313023dec04187bf0f61020e5208a130d521784263878509921d0c3a0895112aa1ddc44088fb0a96454c0414087947e00c400883490bc249aa029cd87093a123c34f4039800602fc19b833f06023654058920b1426083410381191a0a3dec0168a3f00a600ec0439369006a01e4048840b0ba21edc52080390f11021e05880030602081c6828a3f017e0cdc19f8d950002021c4d7405380060c0405882071a0a28fc05f8337023200b419f8d95000226bc01b8053010f016c05989790522021a029c05326d102fe058800100060c043b0900b0d3a18444788d952416284c1068207135e002c0278075005a00ec01a8d451a0a3dec24c8495147e174428b85470a96006c20f84c70bc21ec43df8773051228ec0f2844709f21f6c15d40b180060c0405880bb0ebe480c54c40bb9b2a4c3419e40b18162000c85780bb017e1b5c04f40bf86022e0435090fd0ebe188c02780be816302c405dc49d091e1a8a058c003215e00b4058936b23c212444a385170a8a1662058c003005a1d7c6b1809f812a1662001c00100060cbc198813b1b2a336c986800b004a027c05486d70b1e11fc2ff409f80060cc466d832f1b2a000409d802500164c3404f847f002616642338384813f00040018331065e365466d930d0276009451f8ac314822f3c35186a9012a38fc965400399b6000c000809f1b2a188c19680b10a6a0e8401286a7079a0f44237894f0a2e486c29780d91586179c2fe80bb0ef502c604f8d95065a188c00080b100222564054847f0f1e3c5a058c09f1b2a0cb4311836b000228fc05886a70d4a1bd401286a9072e3632058ca3f013e365419686230006284c1b58469079a11bc56180b1007a361a058c001148228fc18985450a9617443cf82cb12be258c3c2888111f61aa404186a10dea14ac1ad80d0813f0dac0008a9926d6027c34e833b01621e444ac40b1816228fa063c05b0759027e04f80a9147e2a641b58001016326bc058936900f23352058c731147d02a63dc8958813f027c1598d04813f000423f8a9900060dac51f8095013e02a429a83a103c502a62e882cb17c5027e54c800101664da4226813f1ec2077204ac03d147d014e01a80a90a961e3201ac5350f19009654790348007009400a836b00020e9481a80151482336c2be8a3f000215cc8fc86c303620cfc4fb87891b8a252c2b48afb0f3e174429a8adb0a523bdc33f815906161282000c2a30006000400a8025148200d46ca8f130afa15cc8fc814d261a081c3e78a211f4a03b419d8dff06d600ec19f8979166a389450140358002000c151809512fe00044158a3f0546000c3b0809f018e02c41838095031e08ac2b985d1002a503c0298a41211e0b640be930d079e06e428b803504b2099c3b987751e8a07e204ac0b1000220ac51f80c7013e0c1c15180030ec20054520836b071e03ec78485730456025207dc82b147e005452080e30ae60252063c09f016200044158a3f0546000c3b08015148215cc26880c706d6066a063c6210bb9027e058921d060e000441582a300061d842a391f9004e0bac04f86211e761974986818f08460e3c071409f800600042a391f9004e02c418380c7229a145c07f80fb0cc6027a07fc001105628fc00a80b100060c1c8fc80c70ae60a8c3b0836512a6244c0c0817d02c2503c10b861114820094189833d24b60b6419a908f067e08dc4248a211b6200ec37a82430b3616bc2d68a6710be07ec3428a3881f700044158a3f002a02c400185470ae60d944a58afb243a29041b59331059a370c29692a4818f02c418380030a8e00048fc802705d60662058c0011056000c00a80b10ae61282058c053054600040018761016214d4594856f0a2e253c06383d321fe13042288ec92299031e0018001004a373c90d838f036502c600180010ae602c446780c70ef2144400082a300061d84029882b002a15fc3e786dd1a1a101411f40c7802a20ac51f85730ba2290432b82188163014c000882b147e0a8c0018761004a264c058836b1e4e05f431391bd04ba07140bf40b1800220ac51f801514820256953894b06c9014e000882b147e00545208003242e0c14029836b012a1df459485450335025632f866502fd014e0588305000220ac51f82a300061d8401282bf17da0b4c2bc930d0c3e0f4c3028dcf03ee423a000c2a300020e4c063830501623aec16980530af2235c013810d0f01014e0298a3f00020e4c15180c7060a0b4c03c8ebb0026365404a93b9231e17445b4833f14261e244a8895511be23ec6e8852a80a700040298002818f000400180c700a71ee44ac8052818f031c0008013089a3d841c982a31f1e2da408788d704be0b62063c001018e0e4c0098003054603ec22680ff1ec22da4110810f000903fe69a8625041e2b7a068c5a309f242ac4b188690ac2158c47d87e70be217bc07f8ded08fa3b3a000c1b7000228fc0188a131482000c15180d10a6a152c6e4811d12b21e4468282071ac60cec1b580d7254a25744b188c311f6158c27c852a823b))) (q (ReplayFast.packedGroup 6 0x29044f88a2d0096058c0624009800e280c00089af001228fc018800710561e5c6e48a13062613e401c4009800226bc1bc800912be259443a87ef05ba0622004c04b0002001c00190cf13e250c451681430ba1001e0038a2d0012000c00d83151482014c4ca8001135e0b9451c87010e064ff40088007147e013c29a940f2516324443f889512ba2c840d3827728620a742ce8adb00f20b1c5ee86350c66070c1db8ffd20c6015a029c01b002228fc0018007281e000418a8156809f006c019c01107a9006e00d800303060024991401b800e28b2004c0b5009a28fc29a800905060c540394009800e000c3028183016a013451f8001135e0a44004940f0a6a4a2c3c282dd06aa254c0278937124a244c02d80350a2e1664089801b00ba100c9a9870b06120f2c06a91c30a52053c0ea81e10d0a1e9c3d5822c803702d4004804d0a6a12bc91d83ef15862a6408a4009809a0252003c0070012042c01840098036002400380330022076c51f4033803e09ca00dc0070036089c1ea401b9b0a0024000830a8013001c00485430a4a004c3c981af0065002600480070022007c5098001135e0c4c510811f1482168c029400987aa001e29a801b0012187c1fb894f0a2e016c03784fd1c9e197432b801d000e0194415871b16621ee43b886531482021c06983a10619021e0008003001226bc07b8807061a01e41b581d080cb019451f406f8a6a006c1fb8517129e44aa00dcdeb00350196000848a809f0004520853500ca26ba00dc04f1532000c00d80270232084a00dc06f2636006c29a85171dee2a6400080872766110a043c535009a28fc01e863e803701bc77b931b08b6006c29a8517009e2a6400180010c8a233c19080e30ec24f4412d864303d20c2a037c04f153214d40008adb0a5e4da4260806f0166107436788eb0cba0e0c2fe8087002a47e4170828d0dbe0672043c44d0b32033c24e819e809f14d46f5804f2772116c42c4085852237f203ac9670242263202ec535006a145c20183cb010900a62f785f109ae07b2001c029000600c2014c029147e000e025800313e1015e1ef8a66808f0b7405080930086360403591cd011d00ae0608377123900a6001802b008e00a400f8a41000226bc1898053942618ec01c40478f7203a437781490f6500a62ce804700522902023c003003e38fa015c02b0022000c00089af001600ac001801f069e284c00089af0626290401cc29105ba2e3c04e811118ca257c4ae816d10ea230c2b18561008e04941e487dd106607f423880e08057000c00f859d1b9200a667287b90dde1eca005c9f11406047c7de8978800700a401c86f50006336c015805315324dac005930d00ea1a64547833500ae161c04a4057867e29046e480570b1e166c51f4057a1fa1662029c02b0006365419990af00563654199862300a61a942348457099e035c01b8a13005200e437a8599015229046e4856521961e6a029c02b1b2a0ccc01480390dea000c00086a9215e127436b8a3f00a6004c2b98a4119120aa46f14053947e17442cc8c8900ad00ae01c800300561a3c4fb83388057000c01c80a51b2a00ac043805d0a2e014c2a2809680bb0fcc02e802c812f151c26780291b2a00e4288859908d214142a04087800600044d7805b00a60eb451f405392b21e446828207067100de01e80308057045c001803900561a6c857402b800600e40528d95005200ac2a380370e2610842888204806f00a4000800300720294311802b0a9627142a286a5241636549cc85e10a22044c2a08145098600ea015c0030072029431186a52416009c01486f5129e02f41f78d051ef6044c2e8802b006e29042f081451ad64cbc3cd4037947e284c37a8052805728fc5098623005200e437a800100f202ac05380370056014e3848a3b14424ba44a98955124a23ec0298bc31ee9014e5008c4713b500ae37a802b0ef61df439b93f48057290418487e7089100a601c80030002336c029802b0052002c05240298a6a253c01380290c460fbc1fb83cd079602149cc852f0a5215fc7bd814f012e13142f3402b80a6336c01c8003005600b401a809f010e029654c8c7326d5021e66d8053005600b401a80390002188c1f9846902722a749cc857b225634147bd803b012e2b6c0a480871b35027e0278d950c4611a4a0d405d8ebe2a641e693888057000c29a805301060d7c103802b0002027c7d2875f15324e2454485e507a21664297852903ea01742fe877a813f000c29a805301060d7c103802b19b60ca405d809e8107081c19a83390ebe2a649c48a8907a210b2029c5350072000c00089af0d16127434789f726d60ce4857802d0dae359c7dc8a3f00a6031c28b40538a6a0fbc1e580a50a5215ac2264039800202c410380390ebe2a64029853501061274016894f07de0fdc1e580851a0a2604043c3a303fd020e34f8a5d08d2253c0164053816200e4199832715321d7c001830124160834103800100a61a7c52e8a9d08d211bc0d1802d0076253c2a285470a96271422080830bc24a22041ca3f003600043d887bf0ee61dbc1448a3b03de111c09b8a2080a702c401c83270006111401c8a99010e0f2c05880830ebe482c1038f7b00a6151c210408781620834041803b0d2a1aa401c833315321d7c001920b040e0004706820507de0fcc0168087147e) (q (ReplayFast.packedGroup 6 0x26bc01e82dd0002271c1a0836d000e070468385a900332e944ae8c6511120c640b48013974a25943f782dd0682091c4af88df0822022404581ac801f197c00089c70612079c0c28ce8800f001c0018001138e004451d93df001e2652005c009002226bc00180370ba2002a004c0190026000c01e8037003e27c400482731426150c292811f0e69006600889af0002271c1b68535002600740048525003100760098009007a00444d782dd0002271c1a0836d0a6a140c0098d07009a28fc75e889516423bcc0498a41002a284c3c483ad12a2252c02d8875110e00d428b92db0806037c1dd8dfd1459004e00080111a0e26bc00189c7003a0db416e8013071228ec516823d1329004e00e8011135e004c00089c706da000c3dc8a3f147606fc4ca401d8002271c00987970a32004468389af007a09bc51f804b06aa1e244a8895710ea22043f7801d273a0b7415b802b008d007600080130f2e09bc51f83550f12255c3f78951110221d4334853f0022341c4d789c7063e0b6c57182b7030a0db41608d3b1b7e016c0d2807904da145c2188aea802700dc00089c71b96004c00180370cd22352009c001006e271c6e5843f000200dc0088a41007a007c50985a305ad004601b8001138e0074009853f0716372c00980110a06007c0258a3f003a000c01b80010f720e2433882f480270074004801d002200f4281801f1426012c51f8003044e004c2a18e5b0b3a0f0a009c011009628fc00e8227060a140c00f8003006e00a43dc8012802327c40278057000600f400089c7018a0d04018897902a60bc4008921700a62772008c011275500c600e800304ba00c401c866e809f0074001803700022904900801904ba16fc1838031009e19ba00cc003006e00044e392cd112e225443a8ebd147e013400c800902ee2c5202bc0031475014e00e84250072000c01e8535009a19dc51f84eb0c021fb2009c01300a61cca01cc3050132150c72d846d0ef500c600e803704ba0ed421d8bba803b007401e8003006228ec01b8001138e174408f8a411b9618f491d8bc28063007400f834f0002271c01c897113d20bc40184039803a00f42d489f1003a007c1a78367007900c6149897100ce0d047c0401d800628ec00089c70526007490b8003007a00dc01985d1140627744bc884500720d0426b82f102a623dc47c88ff1482176c0408875116624943f780c5006213e408292cd145a0dac63c817b056900e600089c7007a280c4bc9201282500ce01e80370002271c38585d113ba135c018863d148100c600089c70f723ccc51f401d800600044e3801d1bfe28ec00387b9147e265406282ef1df5001e01b8006803b00f450185a9006200744ca4031800600f400089c7148236ac711815c803b00640018031007225e451d803d0002271c1a08e410023182c44b4003802228fc01980031482007414180570a6a01ca02bc0370ba2000479e89c6803b00dc001800780024b12001c033002228fc01e8001138e48443df80030a6a152c01890d900ae26ba001c011147e1efc019921100020d543e28ce30cca001c00e8003281e08043c5401d807a37fc00e4029809e00a202ec0370ba1015e303897880a71dec3388554805300f400f8a131482168c01b8001138e014c9e6895f12c6234c47d8029073d014e4fa873f0c7901460a88250809f00dc02685350f4100f601b8a20806300dc510801d806e00044e385d1132a27744bc8153003a28ec0088e8f147d00763908e19018a28b2009c03700021c8a004c007003a28ec0048013006e26545108001138e0d041778e41275619544bc4013801200dc0038a3b144200044e38897112a226443a892501de060c58a8ebd0b7e028c51f4009800e28ec4ca8001138e4f7c0048a41001f03145ac8001249100264ca89af05ca00044e38007147600dc5108f310002271c14c889300a22bec00f843c800f00044e38011147e012c00389f1132a14d43e28a41240200244d782990e91002601b8001138e16fc9668ebd1129001e0088a3f009627c401b8001138e001c59387bf1b95001e00089c7002228fc75e895d10fe0b6c00489af0616148c52087bf000e0992004c001138e004451f8ebd104e00dc18388ed0aa601e4510899512f2003c4ee40078a6a000c00380090026017428a851e802714d403682a48013013427e85f8800f000429a80070c3a03cc03687610a2e194c0ba827f2699001e29a80030cde061c59485f90615000e009800117261efc384839d22ea11743d885351a2a098412d860d1c62253c6b34001800600f40258a3f0022060c0188001003e284c0048629000e28e42e88196807b00044f8401b9ce607ea000c009000628e400d8183147645ec0038a03007a176c27c8a41006e00240018a39003628ec355804f007a290400a80371442001c50180010a8e483c09b404f802a288400385d11476000c0c18a03000227741678c19147e248c3dc88df0e160aea01ec0371442001c2e88009000628e400d8a3b0d56060c5018001135e0de4a0685df069a25844bc8995124a48ec60c89dc8037004451f803d000628e40048011147e1acc0038001135e17445108091002228fc0038a03001218a40018001002a1efc13281368013001c000800914820054009801b145a280c51080c50f8a152c09b40398a8e1974211401b8012) (ReplayFast.packedGroup 6 0x222414d8e5514f623ec09682b7180200fc1bf405189fe1404896818d21761aac0c584831cc61f5440488a10b4a02741f5403398b2037c04240098016009c06580330b1e14cc25790fd158601444ac80a519b61e9c5478529082e0022028c58f21fa12bc86280e71a0a02040678a9907de105c2a04033945a161c17980cb004e4314071803300a22772019c53712b2336c3c78d050b22163c3c88207010603dc56180330e3901463b3893b1206250c47d928b144228ec0858a390d56063402840e3804e43142c382f301c5032e0058a03145a009c2c382f30ed224ec08680e901d628840738939171641a427c851b1186109408781110546032a088c0e709f2230c2128db5118a26bc04481d2821f009c07384f905e61da449d8f85120624e45c5906900f2250c47d8503251623141478291052e26bc1c9876105b205f431383bb0faa22841f5863301e612ea086c027218a28ea074c0e90015042e35d8c1481d3161c01390c505e603ac0748a2081e705445d340eb804e039c20d8238804f290400582f31622161c0138f0301e6072c179810c81af156c62c40d19012043c4558412804f009c52040cb92b234143c88563040e035c19d4027801629e478182390b46042c065858f21fa2c8c3cd836b0dea11142c790fd0a6650c41518cc7066a060468280270c4e120417540cb9e06161c179810b084a1da449c8afb01a203ac5108769127224ec50182550f322e2c57d88c309f235640658b41101222ac868810f878a1582085ca410016161c0858f0305e603cc24b810c81e70bcc2d18c0d143e270c07983410ece24ec49c894511122bec3f7831b187a0ecc06f855b217a3acc6f9410d9c1e270a085ca41001604162c382f30216256400886cb0ed224e457d81050f3e1e6c1b586f50f221102085c00b0b0e0414179876912722bec3cd8a211286241c47d815f13ba394468285f1042e3012082c5871c7a3c0a07fc2171515014e784912b0755010e02180531ad503ee5208a7927de433a07cc0df154503de78690e50d49006e00d8ad081e728ac1b989c281e34e7c4e540ef92fa0c3c5ad40ed947628844e3899506e225e2075d0ab0f36168c4ff40d993fe0364295405780ae2902074c767128623ec97b40e38eda250c47d8a211476277426b8cbf12f103662cf85a3141903563b680d392722bec71e93cc8193270c0648ca481a32c8c83889fe819f12bc3488ac31a2a4812065c12f0255031e78180c58b462d5a060c5a514cd02d61ba835880db0bcc4a287ef0126064202bcb231e05010e02b8043169601b2021c0430c461a7a02cc75f0c4601b419d403d841a1c5435040298dfe172200bc69f092200f40164007881e28fc0058059000e28e40148a3a800f198400b800680b3002c1e08661086e14cc1fe840d147628fc51c802992f21ab4105400191fa000499040238cb600a402e804f0bda11dc5d6802d09660a1401140478546331c6f580b51aaa016402389cd0052106433f40bf8f2a013c87e401b849a006a05ec47b0d1207c487e833481771ac435787f881731eec09481c720e502d641e806c81631e7438180b08167013c01640b1a2462d1c533404da2461b4a023c04d008e00ea055c13d00e102a60938a3a811b128c27c8413115a208c0468ecd0ac5028e35886af02a20f1c3fd82c280a3135c0288af6813b135c5c2809d1116052c05140a78b1e14cc87e852902921102052c4af0b1e2b0c87e84448147201425d8c1681431eec05c8128813f19343298661118d014602885f6813b135c2fa8e5100a1025e39484850e5902567af84008123167c127408b804e39f2043c5590b2900162ac80048103156423c40738ab211d2038c55901f101be9c68a1280db4c3450940659e02284a02ec5831425015e0758a1280a703c4509404f8b02284a026c5d71425012e2e08a12808f174c509404388e6284a01ec46b142500e61798696806f196c1b4403598160bda019c623027100c63dd812280570bcc00540298ae2284a00cc099080214f47af81b5176a006413082690ebe23f41e886a6803f130c871871f04d20b6200ec531096a10cc20e401981320c0c16a40158c3e188498b400180020e6a009c0010621004600087d0801f0004339400d801a0004956400d8d9630ac3dd86cb03d61c2400a811906c608dc118828123c2188c5e791fc8017000451e400995321902003c5490845000e02d807116621454206866c800300245018011135e00044e3800f11020db46b98979001a290400180091476001c184800b063e00ca007c001002200dc44b821f001a290400089c7068225443c48a3f0f72001c385800a801b00444d78001138e0db400480371052002401b85d10012000c0098a07002226bc16e80011a0e22047f389c71c2e01e4007834110ea33a40c5819306da0adc021805b116600f400380371b3a08444b28ad906121fbc406809317f6091c73b8dbd028e48ec40e80cb13aa0f7c006842a8027003c00889af05ba00044e3834110ea33a40c588811a0e3f9c01e80070382004a007c00f002226bc01e82dd0002271c1a0836d000e07040048d07006e28049408018801f00444d78001138e00746ce800f12bd0076004805c801f00444d782dd0002341c4408fe7034a21d400e89c706820db40038009006e36741088965001e1fbc842401d8022)))) (q (q (ReplayFast.packedGroup 6 0x28b43b2893915f61bfc37e8a03005613c43b2865100a624ec40284bb10e60af202bc2e31949000e5208003278a002a001ca41015200040038313084a28ec0058003147228b42f58a7926761e742ea837d05e63e8c85d84a707d229da001c00313e5014e3b2893b120621cc01c893915f62c043288029187601a40308458805f2324017404595f629ec5a385d511820c8c8a040078016001c520400f8f9a340a003c00f06e6001c4e3836b27fa0a8c6b18d02803712ec0b54013800227c2007c0070002003c5b2861d0da21bd434f86a1091a2ff41178d02801f2d9451d800113e2006c516876512722bec009893915f6003a01fc4f30ece25143f7893b160200ec1a285d90766040c5f2402f897600ba01dc4f31bb500be26c90b10e5d004e37f85190bd6004c4ee401b945a28ec00089f1005e1d9449c8afb003500be37f876512722bec2f5802f00262752017d07100fd006e3288a0280270f9c8439020801f230403f4007801617ac0008a3b000e29244ef89f30eca24e44a28afb0fde01fc27980fd11821754179842702de1ffc40490b1151620fc1a883b902aa4e9480083db0081001e5208a3b000227c44ee807f0eca24e457d8c410b6e1bdc4a089251e2a001a001c7f513de184c1798767186e24ec4a089390326062c487892515f6000a004c76704f605bc5ab8941127216e44928afb012e38ec2ea8a76800f31047ab812f0dee1754213802f1515000e6208f570dee1294097801a8003002c1798009000600041fe800717fa061492940078012161c179801300060004007800707fa1da449d8943128a21cc47d87ef138e0a4c1a082b700b6145c2a480ec801f327436d8d0504760332000c0030026161c179800900021b4430e8239001e1d9c49d894510e61fbc01d8761138e0d040bc83f707fe23f401f811b01ea088a01fc537043d003e0008013001a28ea000c0030026039c2c382f30012140c51080010e421d9c49d88730076271c149834117f2386c0c2805b007e039c560800f02b623f498b936904421644038403f852628e401e89ae80771c84501803f13b900062c38013001200040228a3b0f7632741a58d050b1e08ec11b84e902b61d4420e87111a2a00ec24d906a808b0024007c6e71a0900062c380130006288407382f30012003c02287bb193a1b6c0948d050b2212fc11d823702b602ac25b835d0cb623f4560800101364da2022c9e1007e281a007c0130b0e0bcc0018769128623ec51080e70012140c683800f193a0cfc4ee8a030b3e03cc4d78e51138e4f7c0c8403d86da0d043b480811276250c0de806d0a0213fc44488fb025a03941bf400f9396290c4f080f113660d0404087691276250c036888911f6035c72840038026161c1798009001e000c86286d10c3a24141fe8bfd030a1d9c4a0809f0e36015c54787a9007a02dc0228a2112722e2c492893b10e61bd4061867501ce18a43c188f126d6341414781d907a2085c15c8353014e016c79d8549135e03bc03a8e3b189a13542724045854649c416c40038472002400990c5001e001c212871b0626039c1798d050b22163c3c88003147626540228a028007431422d8533095e033c561828f0006014a022c767128623ec49c8b8b1282215c49d88c304f6167c83480f3174e2e0c2f78b5b1bda135441787f2801f0024009800f0089015e30e87cd1a0901164ee82f3002608e4862803f14061da44a188fb127229ec4a0892501ce28ec51c84d718da330414f85f70b3a16944bc80a30a6e396c57b852d135e0ea403c8c00807f039c2cf805f1475003e862803f001e0aaa01fc61d0da2039c682858f040e022c989846107ee01ca009c0131e0629042c382f301a9004e004803f0db6161c179871b1e0601146558133019a1d7c30f862100ae1da449c894315f629ec47d8d05081e1e4406c822f002616ec19d836b20b64ee483882d50ad9015e22d858f0782231c0984045820a2902020c295087100fe2c382f3001218a42818a410022384c38d803f06e60a4c1a08063008a015c4af895d12ca21d45a688890fde2fe415b904917d6316418c809302ca06540208847103601aa022cb11019100fe4e189c913961bdc06340098012002a019c0dd2151009e1b78b9c801328b4019858705e6002401380e70a06027433a800d0ece24ec49c894310e622245c588fb144202941498341008a122415b861714762c5404280df23e600fc62c897920d20dac9218a02814b00244e3409da51628843b3893b138e01161a08e1d0526039c2818873118a12245fc82b70a0213fc0c58e630fbe2064022876710da0d044a1894511f61fbc406827d07660dbc40485a105bd00ce0048d070b0e0bcc01380e70a06029433a87671276251443988890fde12245108033118a140427f809d138d00ce30a89c7135e087c9ef8341015a024c01940a58012341c2c382f3004e039c281928b014a1b543b3893b10e6039c27f85010a0625143f789c706822fe415b818b0fbe20640228bfb135d01160a88044814b270c51189ab082a0d0470d8b1b0ece062c49d8939128a22244628e5514f61fbc62c85010faa0ab45fd80db102602bc75a40858c2a3f643f0881310ca02149d4409d86822fe470d818b1cc61f5443088132752156c5ad8e38810b0f941298e3881030d043b4893b1272250c0de806d10e6) (q (ReplayFast.packedGroup 6 0x28843b487210cea27c42d184f31272080c2554007801629040088005000e0024900801300220014003800905e61da449d893910e6222457d89c70682015c6d540098d96010c02782a321fa0cec103805d0059001e52080050cea0044390800300124ed40038a208013001400882f30ed224e457d93fd0d961e7437a805500ba013c016801721fa081c02c4007935e271c3b282e905322bf449c85af15f629ec0044005801629043b28003000e034c0024007800e290200ec8c309e6158400a845f008220ca003c313000a004c0148007147100562798b010049001e53c85a30f36241c38088c10056299c3b49221106224ec0fe8408800b28e40018007000a007452089c71b96480453c8b7b0029007600280031add001600380050c22331a003ca410006004c00282f30ed225143f7893914f62bec49d88730c361d645109431135e4ff489185ad1fd2024c8248e7e800b29040108005000600bc179876912722bec00393cd0b3a4b1400ac011000a1b6c32d80150ebe23f432683f500ba00da00ac011000a1b6c011865b15821d8430f8015139a0074032806f003e1d3c14280b2800f001c3c88046805f008415f801300060004179876912762c0449c8b8b15f64a5451089070f36448c50180770e0230d45cd804919d6299c14a806707790086520876512722beca1887650006288400980210a32004439089af128a1fbc49c8a7b127616bc2d6837905d213dc3ce804d01621c0c435802f0eb63aac40f81a702a6014a017c703127613dc17489450fde250c47d8b010b5e16b414d87d900ba013c5f2850707ba00b41ed802f01fd008694a8020800b0014005402f82a2041c1d783b90766232412488048037240c00d87191602184c27a8e6f118a0a5c7e0850b056249f2002c005148100ae279879b0f3e23046d58701074e183c2f8883111ee23d44698025918614240fe8ed2800b1d945168003000a00044f88a211472250c47d8ecb12722bec49d89030f36448c804801a80432d0c3b24005945a0004008872100520bcc2d685af13e20094945802114721da449c8afb0f3a0dec404836b0ed224ec487887316024804151803f017a0014545402185e64a2c2d785ad0f3228e4381900900410096516928b004a5002010c0210ed1009651c87990b5e16b43819009135e0ba452b80219276250c4a28903160223ec3f78020803721f400d400589121adc3ad804107c20012010c8c910fa00843fc802f180a136c1d983e70a1d008635b82250c69004600580030022009401080450dea0bcc3b3893915f6290451080c5194a00aa022c6d115e6046430e86a10d3e08c468c403f85f24172010c001000629041798a210ece24ec49c8afb13e228ec0108a2c805f30142fb402580161d9449c8afb004a000c520933b0022329401489a10057001c4e3402980062882012c7650006290499d893b1476288449c8afb002632a40128a2f05e60082012c93915f624ec89185d51fe2299c45d8a2d121e240c60483bf03990086481887300722c042ea91231fe213d45338e7f1d564172003c0bf00ba2cc2001c003001500164818b01118a233431c40039482000c0028c0b0cea1c843b28939128a2bec3f7807f1182001a007c2930682086c5fc4007a402271c48d879d049630f2002ca4100061f2400286db00fe302c000801309e61d9449d8939128a21cc57d87ef138e0dcc652800705e60a4c6f9904903750016002807f000227c451c802b145a480400789c680371c643fc401989e64172007c4f30ed624e457d88c10ed624e40d48afb168e1e7430987031c12202415087dd07c22e8a004cfe91235001e37a839513b9001660580038016001499e80050006001c33081df01f5001600c8003000e002430e800f1b3200146638024800b006c03f86d10a720014681858d0105001630e90fd06c20fec084800527ed0026179802f000600640038539004200a421285eb14824cec51d8009132900be0018019000e14e40108029000200bc17989f112f213cc62d402f854647d41c780948053012c66380150a590086520933b2801006600582f300160064520401b8cc2077a00cc007002628ec03f84250031003e30e800e8033280c27987690b6624ec49c8b9b11862bec4d486510baa0342001c00b0042006c00182fd05fe00a400c89788053073c010ca41004228ec516876712722bec9df80010ece24e457d86fd138e27c4900807f118200a200cc019132900a601f802880432904001801b00fe001c0008a3b0cea17ac0228a2d0ece24e457d85d502de23044048a6700421e6c02d89f080431d9c49d816f12722bec2ea88c11012299c45d8313128224944618b01084a17ac4f884f300b600bc01085630ac2040423183e10a19016e2798767127621cc2ce805b1d6616ac200862f274a25e2022ca2d00021d9c49c8afb28624ffc3b3893b02de24e457d85d51182202453389450fde29ec43989f10f3226bc14884f500b639e46009141008a3acc03d81aa80a70edc89283b28037290400d800a805f1bfc37e8029100a20c401783e90ac607f4286401b945a004c0298a3b0eca24ec4a08939124a006c501405b89e62c0448188c500820f8446686368037001c21285eb15f6428c2788b011352175440288091192006c0108ba309b20f84393862b00822312029ca3b0026) (ReplayFast.packedGroup 5 0x1ef43bf833f11ce341c1798769200224ec5808873118a006415b8061000a000c3de877f067e239c68382f30ed224ec43982b502ce039c4e389af06da001a00dc81d14ce023c12b40159cfe0e348db400f852205cc5808fb109e6395414d88c50fb21f74048881d1066023c69d82c5003e0052003c8890636037418c88730ed225143f783b307620554122883b10ba1f5472a800e800b002c5168013000e0bcc3b4893b0046000c07380050006039c279800d014233cc05c83d7118900163b4893b16020064279894311f621cc4818027244205cc67e850714fa2fe400d800509120092002cb0109e6141c1f0803b0032230c0208005106622f42d0840680372c0400c801a804f13cc5128039004b1da449d8b010032240c0128f851c120a5c7e083f08047000c0008023001a0bcc0738a2d13e213cc013402b853e141c2cf888f188e3ce43f488a68053357438340278ed224ec43989031f0a00944628291136600e41a340258eb21da449d8873160200ec2448f850c2a2a0c22582b88047000c07380010f2e001c011802509e61464179876912764a2c46280270042341a011c2f30aae008c179876912764a2c46282f3046a0a444d589b1134e19245dc90b9003624ea013c2f30ed224ec5808019004e1da44a188fb127229ec49d8b0109e600a450f8a2f135a28c49108fb102e6395414d829f19fa1f743ec8809103a39dc12b40298ed224ec27988c510e62c0430b8615007612245419220804f1da449d82350522006c4d84025800e0bcc00180e7000227cc4f689a513de008c1488769007a25044a189bd124a23ec010805113e9008e4f989a513de184c1488a5e800f002c179876b0006001c2d38035138e0a4c94580e7000239a449d400780060bcc0738001004600343b5893b127225144448a7b0fde00946838e69145a28ec30b8615135e271c1a0836d000e2c5a012c7bd00f9008e00182f301ce000494580231a0e43044f840238006008c90c836b0f7a1e942e5928b05e6039c0008ac309861dac49d802509e636d44624025886a2692011c0030f2e00042ab928b05e61dac49c8db50fe100863dd82a6803f16840604017928623ec49c8b8b1276230c5808a0302e6141c284859f111e41a462281351e720fb4046401185d21da44a287ef128623ec49c8b8b1276230c5a6855713d20a6c2cf8317111e41a40798b830bde158404484a308be2f5c3ec87df14ce02d4114822503e620d4138880b06860382004c48302e62022003c299004e3f3407c831a8007000c005400596023b14002400380062902002cb0109e6141c1f08f851bde0052001c0050002000c008800705e6))) (q (ReplayFast.packedGroup 4 0xc64e8119001a039c00080310142021c05c8cfe800f000c1798769127621cc0028b0101ce004c279850707b2001c5fe818517f2187400b8cc7138d001e00182f3000e1da44a188fb01ce004c49d801509e628ec14f922100c22c04439803f1282249451c8e55118a186c3ee87d50176002200bc00305e6001c3b4893b1602039c00984f30a0e0f644a188fb02e621cc01f8015000a18a43cb80170cea2ff40c282b506a228ec3b4894311f60a7c49d8b0109e6141c91080611f6224e45c58a7b128224944d7802b0052006c24387fa802f1da449d922100c2250c47d8939171629ec007ca39001e26ba00ac00305e6001c3b489450fde250c47d893b10e62c0400280e70f2e0a3c3ad829105260a54009803f24423ec40b982af0a0e0f6400c89af003a0a7c00a824304ea0ec41b58a3912f2005c5fe809923ea02dc45c401d800a23c452140198006001c07382f30ed224ec4a08925128623ec0099221055e05cc5808873007e0a541498291128a1fbc3cb801d0b4228ec00a82750df617a2003ca210006007c15f85a70026000c07384f30f7a001447389c705261dfc19f82f30ed2400449d8939160221cc44488c51716006415a82b70066059c030800706d648643d9859d1472186450187d91be221ba00fca210026000c07384f3000a) (q (ReplayFast.packedGroup 1 0x240028003193a046400682f30c52039c3cb8001003e17ac043876919fe24ec49c8943004229ec5c588fb002233f4007401193e600444d24009800a) (ReplayFast.packedGroup 0 0x162fd451f800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2302540 : (runProg 6 (evenMask 217) (s2302540,get4 s2302540 0) p2302540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h90 h96 h105 h110 h115 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u26 := (R (R (R Z4057 u51 51) u90 90) u115 115)
  have u32 := (R (R (R Z4096 u51 51) u96 96) u115 115)
  have good : Claims4 f s2302540 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1034,Z4125,Z1034,Z1034⟩,(R Z1741 u66 66),Z2471⟩,⟨⟨Z481,Z3575,Z481,Z481⟩,Z1193,(R u6 Z1915 6),Z2713⟩,⟨⟨(R u6 Z638 6),Z3775,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,(R u57 Z2083 57),Z2820⟩,⟨⟨(R u65 Z837 65),Z4030,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1546,(R u110 Z2363 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1071 6),(R (R Z4141 u51 51) u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1797 u67 67) u115 115),(R u121 Z2523 121)⟩,⟨⟨Z519,Z3632,Z519,Z519⟩,(R u57 Z1235 57),(R u7 Z1962 7),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3827,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1455,(R Z2196 u59 59),Z2859⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z4063,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,(R Z1583 u96 96),Z2384,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3473,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,(R (R Z4157 u51 51) u115 115),Z1105,Z1105⟩,Z1838,Z2573⟩,⟨⟨Z562,Z3670,Z562,Z562⟩,(R Z1344 u59 59),(R u71 Z2002 71),Z2768⟩,⟨⟨(R u71 Z730 71),Z3862,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u26 Z1482 26) 32),Z2258,Z2897⟩,⟨⟨Z951,Z4081,Z951,Z951⟩,(R u1 Z1649 1),Z2409,Z3296⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3521,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u71 Z1150 71),(R Z1874 u5 5),Z2689⟩,⟨⟨(R Z601 u5 5),Z3722,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1378 26),Z2045,Z2793⟩,⟨⟨Z792,Z3884,Z792,Z792⟩,Z1517,(R (R Z2297 u46 46) u61 61),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z996,Z4109,Z996,Z996⟩,Z1701,Z2429,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z4129,Z1041,Z1041⟩,(R Z1745 u66 66),(R u110 Z2475 110)⟩,⟨⟨Z490,Z3591,Z490,Z490⟩,(R (R Z1213 u72 72) u96 96),(R Z1926 u46 46),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3782,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2834⟩,⟨⟨Z849,Z4036,Z849,Z849⟩,Z1552,(R u110 Z2368 110),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3434,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4145,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1820 u44 44) u52 52),Z2541⟩,⟨⟨(R Z525 u67 67),Z3644,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u121 Z1260 121),(R u7 Z1971 7),Z2753⟩,⟨⟨(R u7 Z701 7),Z3831,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R (R Z2217 u105 105) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z903,Z4068,Z903,Z903⟩,(R u32 Z1595 32),Z2388,Z3246⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3498,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1844,Z2583⟩,⟨⟨Z572,Z3689,Z572,Z572⟩,Z1349,Z2011,Z2780⟩,⟨⟨(R u32 Z745 32),Z3868,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u26 Z1486 26),Z2264,Z2904⟩,⟨⟨(R Z975 u52 52),Z4085,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1659 1),Z2413,Z3304⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3534,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u71 Z1156 71),Z1884,Z2693⟩,⟨⟨Z613,Z3737,Z613,Z613⟩,(R u32 Z1382 32),(R Z2059 u72 72),Z2800⟩,⟨⟨(R u1 Z804 1),Z4017,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1533 u90 90) u96 96),(R u110 Z2304 110),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1000,Z4113,Z1000,Z1000⟩,Z1710,Z2433,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3408,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z1051 u69 69),Z4133,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1757,Z2488⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,(R u57 (R u26 Z1220 26) 57),(R u70 Z1941 70),Z2732⟩,⟨⟨(R u70 Z670 70),Z3805,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1427 u90 90) u96 96),(R u110 Z2154 110),Z2841⟩,⟨⟨(R u26 Z860 26),Z4040,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1572,(R u110 Z2374 110),(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3443,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4149,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,Z2560⟩,⟨⟨Z532,Z3653,Z532,Z532⟩,(R u26 Z1277 26),Z1979,Z2757⟩,⟨⟨Z709,Z3839,Z709,Z709⟩,Z1468,(R (R Z2222 u105 105) u123 123),Z2886⟩,⟨⟨Z925,Z4072,Z925,Z925⟩,(R (R u32 Z1609 32) u64 64),Z2393,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3508,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z4165,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,(R Z2591 u122 122)⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,(R Z1370 u123 123),Z2022,Z2784⟩,⟨⟨(R u32 Z755 32),Z3876,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 (R u26 Z1492 26) 32),Z2269,Z2909⟩,⟨⟨Z981,Z4089,Z981,Z981⟩,(R u65 Z1679 65),Z2418,(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z460,Z3563,Z460,Z460⟩,(R u32 Z1165 32),Z1892,(R Z2697 u115 115)⟩,⟨⟨Z622,Z3757,Z622,Z622⟩,(R u32 (R u26 Z1387 26) 32),(R u57 Z2067 57),Z2804⟩,⟨⟨(R u65 Z821 65),Z4022,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),(R (R Z2328 u105 105) u125 125),Z3096⟩,⟨⟨Z1004,(R (R Z4117 u51 51) u115 115),Z1004,Z1004⟩,Z1722,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3417,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1060 6),Z4137,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1777,(R u57 Z2505 57)⟩,⟨⟨Z510,Z3617,Z510,Z510⟩,(R u57 Z1229 57),(R u110 (R u70 Z1949 70) 110),Z2739⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3823,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1450 u61 61),Z2170,(R Z2854 u115 115)⟩,⟨⟨Z875,Z4044,Z875,Z875⟩,Z1578,(R u110 Z2379 110),Z3231⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3467,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),(R (R Z4153 u51 51) u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1834,(R Z2566 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3661,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u26 Z1293 26) u58 58),(R u71 Z1994 71),Z2764⟩,⟨⟨(R u71 Z723 71),Z3858,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),Z2254,Z2891⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4076,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R (R u32 Z1613 32) u64 64),Z2398,Z3291⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3514,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1142 71),Z1853,Z2685⟩,⟨⟨Z584,Z3715,Z584,Z584⟩,(R Z1374 u123 123),(R Z2033 u8 8),Z2788⟩,⟨⟨Z778,Z3880,Z778,Z778⟩,(R u32 Z1497 32),Z2276,(R u57 Z2927 57)⟩,⟨⟨Z991,Z4105,Z991,Z991⟩,Z1693,Z2422,Z3319⟩⟩,⟨⟨⟨Z474,Z3569,Z474,Z474⟩,(R u32 Z1178 32),(R Z1902 u69 69),Z2703⟩,⟨⟨(R Z630 u69 69),Z3761,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u26 Z1391 26),(R u57 Z2076 57),Z2809⟩,⟨⟨(R u65 Z830 65),(R (R Z4026 u51 51) u115 115),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1541 32),(R u110 Z2359 110),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z1022,Z4121,Z1022,Z1022⟩,Z1730,(R u110 Z2462 110),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3380,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1035,(R (R Z4126 u51 51) u115 115),Z1035,Z1035⟩,(R Z1742 u66 66),(R u110 Z2472 110)⟩,⟨⟨Z484,Z3578,Z484,Z484⟩,Z1196,(R u6 Z1918 6),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,Z2117,Z2821⟩,⟨⟨Z840,Z4031,Z840,Z840⟩,Z1547,(R u110 Z2365 110),Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3430,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1073 6),Z4142,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1798 u67 67) u115 115),(R u121 Z2531 121)⟩,⟨⟨(R Z521 u67 67),Z3635,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1255 121),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3828,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,Z2203,Z2862⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z4065,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,(R Z1584 u96 96),Z2385,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z4158,Z1110,Z1110⟩,Z1839,Z2577⟩,⟨⟨Z563,Z3671,Z563,Z563⟩,(R Z1345 u59 59),(R u71 Z2003 71),Z2770⟩,⟨⟨(R u71 Z732 71),Z3863,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1483 32),Z2259,Z2899⟩,⟨⟨Z952,Z4082,Z952,Z952⟩,(R u1 Z1650 1),Z2410,Z3298⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3522,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1152 71),(R Z1875 u5 5),Z2690⟩,⟨⟨(R Z602 u5 5),Z3724,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1379 26),Z2049,Z2794⟩,⟨⟨(R u1 Z795 1),Z3885,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1528 u90 90) u96 96),(R (R Z2299 u46 46) u61 61),Z3052⟩,⟨⟨Z997,Z4110,Z997,Z997⟩,Z1704,Z2430,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3386,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1043,Z4130,Z1043,Z1043⟩,Z1746,(R u110 Z2477 110)⟩,⟨⟨Z493,Z3593,Z493,Z493⟩,(R (R Z1214 u72 72) u96 96),(R u70 Z1935 70),Z2727⟩,⟨⟨(R u70 Z664 70),Z3783,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1422 u90 90) u96 96),(R (R Z2141 u44 44) u58 58),Z2835⟩,⟨⟨(R u26 Z854 26),Z4037,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1553,(R u110 Z2369 110),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3437,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1079,Z4146,Z1079,Z1079⟩,(R (R Z1825 u44 44) u52 52),Z2547⟩,⟨⟨(R Z526 u67 67),Z3645,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 Z1261 121),(R u7 Z1974 7),Z2754⟩,⟨⟨(R u7 Z703 7),Z3833,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R Z2218 u105 105),(R Z2883 u64 64)⟩,⟨⟨Z909,Z4069,Z909,Z909⟩,(R u32 Z1601 32),Z2389,Z3247⟩⟩,⟨⟨⟨Z391,Z3500,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4162,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1846,Z2586⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,Z1351,Z2013,Z2781⟩,⟨⟨(R u32 Z749 32),Z3873,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u26 Z1487 26),Z2265,Z2906⟩,⟨⟨(R Z976 u52 52),Z4086,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1670 65),Z2414,Z3307⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3545,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1158,Z1886,(R Z2694 u115 115)⟩,⟨⟨Z616,Z3739,Z616,Z616⟩,Z1384,(R Z2060 u72 72),Z2801⟩,⟨⟨(R u1 Z806 1),Z4018,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,(R u110 Z2306 110),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z1001,Z4114,Z1001,Z1001⟩,(R Z1715 u2 2),Z2435,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3412,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z1053 u69 69),(R (R Z4134 u51 51) u115 115),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1769 u3 3) u51 51),(R u57 Z2493 57)⟩,⟨⟨Z503,Z3614,Z503,Z503⟩,(R u57 (R u26 Z1223 26) 57),(R u70 Z1944 70),Z2733⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3806,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1428,(R u110 Z2156 110),Z2846⟩,⟨⟨(R u26 Z863 26),Z4041,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1573,(R u110 Z2376 110),(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3445,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1830,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z538,Z3654,Z538,Z538⟩,(R u26 Z1286 26),(R u71 Z1988 71),Z2758⟩,⟨⟨(R u71 Z714 71),Z3840,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,Z2251,Z2887⟩,⟨⟨Z926,Z4073,Z926,Z926⟩,(R (R u32 Z1610 32) u64 64),Z2394,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3509,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4166,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,(R Z2592 u122 122)⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,(R Z1371 u123 123),Z2023,Z2785⟩,⟨⟨(R u32 Z758 32),Z3877,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 (R u26 Z1493 26) 32),Z2270,Z2910⟩,⟨⟨Z986,Z4102,Z986,Z986⟩,(R u65 Z1682 65),Z2419,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3564,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u32 Z1168 32),Z1895,(R Z2698 u115 115)⟩,⟨⟨Z625,Z3758,Z625,Z625⟩,(R u32 (R u26 Z1388 26) 32),(R u57 Z2070 57),Z2805⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),(R u110 Z2356 110),Z3097⟩,⟨⟨Z1008,Z4118,Z1008,Z1008⟩,Z1724,(R (R Z2459 u46 46) u64 64),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3418,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨Z512,Z3618,Z512,Z512⟩,(R u57 Z1231 57),(R u70 Z1950 70),Z2742⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,(R Z1451 u61 61),(R (R Z2191 u44 44) u59 59),(R Z2855 u115 115)⟩,⟨⟨Z878,Z4045,Z878,Z878⟩,Z1579,(R u110 Z2381 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3469,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1100 70),(R (R Z4154 u51 51) u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1835,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z556,Z3663,Z556,Z556⟩,(R (R u26 Z1294 26) u58 58),(R u71 Z1997 71),Z2765⟩,⟨⟨(R u71 Z726 71),Z3859,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),Z2255,Z2892⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4078,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1640,Z2399,Z3292⟩⟩,⟨⟨⟨Z421,Z3515,Z421,Z421⟩,(R u71 Z1144 71),Z1860,Z2686⟩,⟨⟨Z590,Z3716,Z590,Z590⟩,Z1375,(R Z2034 u8 8),Z2790⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3881,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u26 Z1499 26),Z2289,(R u57 Z2928 57)⟩,⟨⟨Z992,Z4106,Z992,Z992⟩,Z1695,Z2424,Z3320⟩⟩,⟨⟨⟨Z477,Z3570,Z477,Z477⟩,(R u32 Z1181 32),Z1905,Z2704⟩,⟨⟨(R Z631 u69 69),Z3762,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1392 32),(R u57 Z2078 57),Z2810⟩,⟨⟨(R u65 Z832 65),Z4027,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1543 32),(R u110 Z2360 110),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z1025 u5 5),Z4122,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,(R u110 Z2463 110),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z4127,Z1037,Z1037⟩,(R Z1743 u66 66),(R u110 Z2473 110)⟩,⟨⟨Z486,Z3579,Z486,Z486⟩,Z1202,(R u6 Z1921 6),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,Z2126,(R Z2829 u51 51)⟩,⟨⟨Z845,Z4033,Z845,Z845⟩,Z1549,(R u110 Z2366 110),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3432,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1074 6),Z4143,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,(R u121 Z2532 121)⟩,⟨⟨(R Z522 u67 67),Z3641,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1257 121),(R u7 Z1967 7),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3829,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,Z2205,Z2869⟩,⟨⟨Z898,Z4066,Z898,Z898⟩,(R Z1585 u96 96),Z2386,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3491,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z4159,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,Z2579⟩,⟨⟨Z567,Z3672,Z567,Z567⟩,(R Z1346 u59 59),(R u71 Z2004 71),Z2771⟩,⟨⟨Z735,Z3864,Z735,Z735⟩,(R u32 Z1484 32),Z2261,Z2902⟩,⟨⟨Z954,Z4083,Z954,Z954⟩,(R u1 Z1653 1),Z2411,Z3301⟩⟩,⟨⟨⟨Z434,Z3524,Z434,Z434⟩,(R u71 Z1153 71),Z1879,Z2691⟩,⟨⟨Z610,Z3733,Z610,Z610⟩,(R u32 Z1380 32),Z2051,Z2796⟩,⟨⟨(R u1 Z798 1),Z3886,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1529 u90 90) u96 96),(R (R Z2300 u46 46) u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z998,Z4111,Z998,Z998⟩,Z1705,Z2431,Z3328⟩⟩⟩,⟨⟨⟨⟨Z141,Z3388,Z141,Z141⟩,⟨Z1045,Z4131,Z1045,Z1045⟩,Z1748,Z2481⟩,⟨⟨(R Z495 u3 3),Z3596,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1215 u72 72) u96 96),(R u70 Z1938 70),Z2729⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1423 u90 90) u96 96),(R (R Z2142 u46 46) u58 58),Z2836⟩,⟨⟨(R u26 Z856 26),Z4038,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1560,(R u110 Z2371 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3439,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1086 70),(R (R Z4147 u51 51) u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1827,Z2548⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,(R Z1263 u90 90),(R u7 Z1977 7),Z2755⟩,⟨⟨(R u7 Z704 7),Z3835,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,(R (R Z2219 u105 105) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4070,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,(R u32 Z1604 32),Z2390,Z3257⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3501,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z4163,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1847,(R Z2588 u122 122)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,Z1354,Z2017,Z2782⟩,⟨⟨(R u32 Z751 32),Z3874,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u26 Z1488 26),Z2266,Z2907⟩,⟨⟨(R Z977 u52 52),Z4087,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1673 65),Z2415,(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z451,Z3547,Z451,Z451⟩,Z1163,Z1889,(R Z2695 u115 115)⟩,⟨⟨Z618,Z3752,Z618,Z618⟩,Z1385,(R Z2061 u72 72),Z2802⟩,⟨⟨(R u1 Z808 1),Z4020,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1535 32),(R u110 Z2311 110),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z1002,Z4115,Z1002,Z1002⟩,(R Z1716 u2 2),Z2444,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3413,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z1056 u69 69),Z4135,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1773,(R u57 Z2496 57)⟩,⟨⟨Z504,Z3615,Z504,Z504⟩,(R u57 (R u26 Z1225 26) 57),(R u110 (R u70 Z1946 70) 110),Z2736⟩,⟨⟨(R u70 Z676 70),Z3816,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,(R u110 Z2161 110),Z2847⟩,⟨⟨(R Z868 u2 2),(R (R Z4042 u51 51) u115 115),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1575,(R u110 Z2377 110),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1832,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3656,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u26 Z1291 26) u58 58),(R u71 Z1991 71),Z2759⟩,⟨⟨(R u71 Z720 71),Z3841,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),Z2252,Z2889⟩,⟨⟨Z929,Z4074,Z929,Z929⟩,(R (R u32 Z1611 32) u64 64),Z2395,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3510,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4167,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,(R Z2593 u122 122)⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,(R Z1372 u123 123),Z2025,Z2786⟩,⟨⟨(R Z761 u8 8),Z3878,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u32 (R u26 Z1494 26) 32),Z2271,Z2911⟩,⟨⟨Z987,Z4103,Z987,Z987⟩,(R u65 Z1685 65),Z2420,Z3317⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3566,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u32 Z1172 32),(R Z1900 u69 69),Z2700⟩,⟨⟨(R Z627 u69 69),Z3759,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1389 26),(R u57 Z2072 57),Z2806⟩,⟨⟨(R u65 Z826 65),Z4024,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1539 32),(R u110 Z2357 110),Z3098⟩,⟨⟨Z1013,Z4119,Z1013,Z1013⟩,Z1725,(R (R Z2460 u44 44) u64 64),Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3424,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1067 6),Z4139,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1795 u67 67) u115 115),(R u121 Z2519 121)⟩,⟨⟨Z513,Z3619,Z513,Z513⟩,(R u57 Z1232 57),(R u110 (R u70 Z1951 70) 110),Z2745⟩,⟨⟨(R u7 Z688 7),Z3825,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59),(R Z2857 u115 115)⟩,⟨⟨Z884,Z4046,Z884,Z884⟩,(R Z1581 u96 96),Z2382,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z368,Z3470,Z368,Z368⟩,⟨(R u70 Z1102 70),(R (R Z4155 u51 51) u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1836,Z2570⟩,⟨⟨Z559,Z3665,Z559,Z559⟩,(R (R u26 Z1295 26) u58 58),(R u71 Z1999 71),Z2766⟩,⟨⟨(R u71 Z727 71),Z3860,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),Z2256,Z2894⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4079,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R u1 Z1644 1),Z2401,Z3293⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3517,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1146 71),Z1866,Z2687⟩,⟨⟨Z596,Z3718,Z596,Z596⟩,(R u32 (R u26 Z1376 26) 32),Z2042,Z2791⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3882,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u26 Z1500 26),Z2291,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z993,(R (R Z4107 u51 51) u115 115),Z993,Z993⟩,Z1698,Z2425,Z3321⟩⟩,⟨⟨⟨Z478,Z3572,Z478,Z478⟩,(R Z1186 u8 8),(R u6 Z1909 6),Z2706⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,(R u32 Z1393 32),(R u57 Z2080 57),Z2814⟩,⟨⟨(R u65 Z834 65),Z4028,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1544 32),(R u110 Z2361 110),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z1027 u5 5),Z4123,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,(R u110 Z2464 110),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z4128,Z1039,Z1039⟩,(R Z1744 u66 66),(R u110 Z2474 110)⟩,⟨⟨Z487,Z3589,Z487,Z487⟩,(R (R Z1210 u72 72) u96 96),(R u6 Z1924 6),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2832 u51 51)⟩,⟨⟨(R u26 Z847 26),Z4034,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1550,(R u110 Z2367 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3433,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4144,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,(R Z2537 u115 115)⟩,⟨⟨(R Z524 u67 67),Z3642,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u121 Z1258 121),(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3830,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,Z2214,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z900,Z4067,Z900,Z900⟩,(R u32 Z1593 32),Z2387,Z3245⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3495,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1843,Z2580⟩,⟨⟨Z570,Z3688,Z570,Z570⟩,(R Z1347 u59 59),Z2005,Z2778⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,(R u32 Z1485 32),Z2263,Z2903⟩,⟨⟨(R Z973 u52 52),(R (R Z4084 u51 51) u115 115),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1656 1),Z2412,Z3302⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3530,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u71 Z1155 71),Z1881,Z2692⟩,⟨⟨Z612,Z3735,Z612,Z612⟩,(R u32 Z1381 32),Z2054,Z2797⟩,⟨⟨(R u1 Z802 1),Z4015,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1530 u90 90) u96 96),(R (R Z2301 u46 46) u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z999,Z4112,Z999,Z999⟩,Z1707,Z2432,Z3331⟩⟩⟩,⟨⟨⟨⟨Z161,Z3390,Z161,Z161⟩,⟨Z1048,Z4132,Z1048,Z1048⟩,Z1751,Z2486⟩,⟨⟨(R Z496 u3 3),Z3610,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1216,(R u110 (R u70 Z1940 70) 110),Z2730⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3803,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R Z1424 u90 90) u96 96),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2840⟩,⟨⟨Z858,Z4039,Z858,Z858⟩,Z1571,(R u110 Z2372 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z4148,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2551⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,(R u26 Z1275 26),(R u7 Z1978 7),Z2756⟩,⟨⟨(R u7 Z706 7),Z3837,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R (R Z2220 u105 105) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z924 u3 3) u51 51),(R (R Z4071 u51 51) u115 115),(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,(R u32 Z1608 32),Z2392,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3505,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4164,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1848,(R Z2589 u122 122)⟩,⟨⟨Z576,Z3707,Z576,Z576⟩,Z1360,Z2019,Z2783⟩,⟨⟨Z752,Z3875,Z752,Z752⟩,Z1490,Z2268,Z2908⟩,⟨⟨Z978,Z4088,Z978,Z978⟩,(R u65 Z1676 65),Z2416,(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z454,Z3548,Z454,Z454⟩,Z1164,Z1890,(R Z2696 u115 115)⟩,⟨⟨Z619,Z3756,Z619,Z619⟩,(R u32 (R u26 Z1386 26) 32),(R Z2063 u72 72),Z2803⟩,⟨⟨(R u1 Z811 1),Z4021,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),Z2317,Z3095⟩,⟨⟨Z1003,Z4116,Z1003,Z1003⟩,Z1721,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3339⟩⟩⟩,⟨⟨⟨⟨Z187,Z3415,Z187,Z187⟩,⟨Z1057,Z4136,Z1057,Z1057⟩,Z1774,(R u57 Z2497 57)⟩,⟨⟨Z507,Z3616,Z507,Z507⟩,(R u57 (R u26 Z1226 26) 57),(R u70 Z1947 70),Z2738⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3820,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1449,(R (R Z2167 u105 105) u122 122),(R Z2853 u115 115)⟩,⟨⟨Z872,Z4043,Z872,Z872⟩,Z1576,(R u110 Z2378 110),Z3211⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3462,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4152,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1833,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3658,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u26 Z1292 26) u58 58),(R u71 Z1993 71),Z2760⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),Z2253,Z2890⟩,⟨⟨Z935,Z4075,Z935,Z935⟩,(R (R u32 Z1612 32) u64 64),Z2396,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3512,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1139 71),Z1852,Z2684⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,(R Z1373 u123 123),Z2028,Z2787⟩,⟨⟨Z772,Z3879,Z772,Z772⟩,(R u32 Z1496 32),Z2275,(R u57 Z2926 57)⟩,⟨⟨Z988,Z4104,Z988,Z988⟩,(R Z1687 u105 105),Z2421,Z3318⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3568,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u32 Z1174 32),(R Z1901 u69 69),Z2701⟩,⟨⟨(R Z628 u69 69),Z3760,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1390 26),(R u57 Z2074 57),Z2808⟩,⟨⟨(R u65 Z828 65),Z4025,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1540 32),(R u110 Z2358 110),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z1019,Z4120,Z1019,Z1019⟩,Z1727,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1069 6),Z4140,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1796 u67 67) u115 115),(R u121 Z2522 121)⟩,⟨⟨Z516,Z3620,Z516,Z516⟩,(R u57 Z1234 57),Z1958,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3826,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),(R (R Z2194 u44 44) u59 59),(R Z2858 u115 115)⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z4047,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,(R Z1582 u96 96),Z2383,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),(R (R Z4156 u51 51) u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1837,Z2571⟩,⟨⟨Z561,Z3666,Z561,Z561⟩,Z1322,(R u71 Z2000 71),Z2767⟩,⟨⟨(R u71 Z729 71),Z3861,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2257,Z2896⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4080,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R u1 Z1647 1),Z2404,Z3295⟩⟩,⟨⟨⟨Z428,Z3519,Z428,Z428⟩,(R u71 Z1148 71),Z1869,Z2688⟩,⟨⟨Z599,Z3719,Z599,Z599⟩,(R u26 Z1377 26),Z2043,Z2792⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3883,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1516,Z2294,(R u121 Z2943 121)⟩,⟨⟨Z994,Z4108,Z994,Z994⟩,Z1699,Z2427,Z3323⟩⟩,⟨⟨⟨Z480,Z3574,Z480,Z480⟩,Z1190,(R u6 Z1912 6),Z2712⟩,⟨⟨(R u6 Z635 6),Z3764,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1394 32),(R u57 Z2081 57),Z2815⟩,⟨⟨(R u65 Z835 65),Z4029,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1545,(R u110 Z2362 110),(R Z3103 u123 123)⟩,⟨⟨Z1032,Z4124,Z1032,Z1032⟩,Z1736,(R u110 Z2465 110),Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2302540 ok2302540)
