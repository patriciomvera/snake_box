import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 9445818464107210014896) (lf 548883) (lf 548883)) (node (lf 101716168335497) (lf 3375481) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309487) (lf 12765570287955624935450)) (node (node (lf 83418980732527781374738436) (lf 141303956119745) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 11275477032) (lf 12819243183) (lf 12819243183)) (lf 125358554316997) (lf 123710025195727)) (node (node (lf 50029859659795) (lf 3309861) (lf 50029859659795) (lf 50029859659795)) (node (lf 101717107957911) (lf 139649252048936) (lf 101717107957911) (lf 101717107957911)) (lf 7315628109) (lf 130307766132933)) (node (node (lf 106113677893785) (lf 3162443) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648923) (lf 13422788680) (lf 103916399648923) (lf 103916399648923)) (lf 186923151433748) (lf 132507057873101))) (node (node (node (lf 92369178460297) (lf 141303956185273) (lf 92369178460297) (lf 92369178460297)) (node (lf 8560118009301034107016) (lf 3473789) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568160) (lf 1810525)) (node (node (lf 47830836371475) (lf 3449251) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446953) (lf 14630920282) (lf 62126769446953) (lf 62126769446953)) (lf 14362984647) (lf 9371954918371161129118)) (node (node (lf 4093878293) (lf 3440943) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558553) (lf 102266795671606) (lf 35737953558553) (lf 35737953558553)) (lf 5302214727) (lf 132506789388457)) (node (node (lf 1466539) (lf 3490135) (lf 1466539) (lf 1466539)) (node (lf 68723570860085) (lf 128657222615126) (lf 68723570860085) (lf 68723570860085)) (lf 972894631594852500) (lf 62129856897103))) (node (node (node (lf 9961593105864873607174) (lf 876635) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 12885426181) (lf 3288703019) (lf 3288703019)) (lf 141300197728417) (lf 105181121531399715726917660)) (node (node (lf 13745439023113) (lf 3211535) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827497320592) (lf 92369177608216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 141302345490649)) (node (node (lf 4228128799) (lf 3522871) (lf 4228128799) (lf 4228128799)) (node (lf 101717107974313) (lf 116560715481146) (lf 101717107974313) (lf 101717107974313)) (lf 1712209) (lf 13355938164705535279146)) (node (node (lf 99517413531813) (lf 3514795) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138605) (lf 131956428636256) (lf 106115557138605) (lf 106115557138605)) (lf 999917878962176150) (lf 140203773485263))) (node (node (node (lf 1712273) (lf 141304358887615) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 12214255623) (lf 12684992677) (lf 12684992677)) (lf 55530505150531) (lf 69825498701915)) (node (node (lf 88520954912905) (lf 3375385) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973740181) (lf 139648178307096) (lf 101716973740181) (lf 101716973740181)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 8191210140627843104918) (lf 3457347) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184553) (lf 125357211287616) (lf 136902151184553) (lf 136902151184553)) (lf 123709085556937) (lf 62129722712141)) (node (node (lf 100067236446375) (lf 3178861) (lf 100067236446375) (lf 100067236446375)) (node (lf 69823350956063) (lf 136355146301546) (lf 69823350956063) (lf 69823350956063)) (lf 123709622493337) (lf 132507192107241)))) (node (node (node (node (lf 303109) (lf 9445818463007429755056) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 3473785) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866527) (lf 121510733439179)) (node (node (lf 117110136348821) (lf 1157564758855778496) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 12215001142) (lf 16040452267) (lf 16040452267)) (lf 56629748359235) (lf 140202833862871)) (node (node (lf 102815008792731) (lf 3227943) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 109963242962996) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 1062977070778040516)) (node (node (lf 7084274890716363292816) (lf 3211601) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 123159530176596) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237843) (lf 132507057823949))) (node (node (node (lf 368645) (lf 140754200363192) (lf 368645) (lf 368645)) (node (lf 11745468587) (lf 3383707) (lf 11745468587) (lf 11745468587)) (lf 106115691421881) (lf 53332555816989)) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 15302008932) (lf 97318524526761) (lf 97318524526761)) (lf 44535120437257) (lf 53332690051105)) (node (node (lf 10537361557) (lf 3326257) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136281) (lf 117659958689846) (lf 66524279136281) (lf 66524279136281)) (lf 7449862223) (lf 136905372803273)) (node (node (lf 29140078370853) (lf 3277149) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311917) (lf 139652339056726) (lf 68723839311917) (lf 68723839311917)) (lf 52232641372183) (lf 69826438324327))) (node (node (node (lf 1433759) (lf 8389501021) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 14630469637) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545776) (lf 121510733455565)) (node (node (lf 10330428896601853558792) (lf 3326223) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482931) (lf 105563317338136) (lf 1482931) (lf 1482931)) (lf 128107668906181) (lf 141302345490593)) (node (node (lf 6375596055) (lf 3211583) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719513) (lf 125356808634426) (lf 106115288719513) (lf 106115288719513)) (lf 53331750395977) (lf 130307900137643)) (node (node (lf 1026919682631073957) (lf 3424613) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 864795044787617948) (lf 15301656676) (lf 864795044787617948) (lf 864795044787617948)) (lf 123709622509781) (lf 1080995317913600174))) (node (node (node (lf 1234000593027235859) (lf 140754603065534) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1433647) (lf 14227767303) (lf 1433647) (lf 1433647)) (lf 55531042054213) (lf 53332690001951)) (node (node (lf 119309428007061) (lf 3490073) (lf 119309428007061) (lf 119309428007061)) (node (lf 828761849185206420) (lf 105564391079976) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314784459) (lf 1876195)) (node (node (lf 53330676293663) (lf 3227973) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405433594024) (lf 136352327729216) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8265082710607389065360) (lf 59930565189677)) (node (node (lf 26940786663433) (lf 3211631) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672815) (lf 16107143280) (lf 69823216672815) (lf 69823216672815)) (lf 136904298930377) (lf 141303419363537)))) (node (node (node (node (lf 319495) (lf 15168323762) (lf 319495) (lf 319495)) (node (lf 128105521225897) (lf 3195259) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751483038) (lf 122610245066907)) (node (node (lf 116560313417877) (lf 3187075) (lf 116560313417877) (lf 116560313417877)) (node (lf 8781505959783715651750) (lf 12886089792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151012419) (lf 122610245099727)) (node (node (lf 102265185861787) (lf 3424553) (lf 102265185861787) (lf 102265185861787)) (node (lf 855785096552431766) (lf 123157382692916) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 1062977070777794724)) (node (node (lf 8265006124671490523280) (lf 3424597) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 846779546229620890) (lf 131955623329876) (lf 846779546229620890) (lf 846779546229620890)) (lf 117112149942421) (lf 1080994218401956012))) (node (node (node (lf 1286289) (lf 1153058409375531192) (lf 1286289) (lf 1286289)) (node (lf 15772000427) (lf 57349) (lf 15772000427) (lf 15772000427)) (lf 106115691389089) (lf 53332555767885)) (node (node (lf 118209782210711) (lf 3326217) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849705) (lf 15704662122) (lf 132503030849705) (lf 132503030849705)) (lf 1477224663142154248) (lf 1585320401457348640)) (node (node (lf 12684894365) (lf 3473717) (lf 12684894365) (lf 12684894365)) (node (lf 31339638497305) (lf 12214648886) (lf 31339638497305) (lf 31339638497305)) (lf 16040730831) (lf 1117024664621449416)) (node (node (lf 10773132750418941878276) (lf 3277151) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 95507501207548606221221916) (lf 128657491050586) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1540282755446259734) (lf 69826438291503))) (node (node (node (lf 1187857) (lf 1711436585126035516) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651620) (lf 15704342533) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602263833815416992) (lf 1008927827197329612)) (node (node (lf 84122774184073) (lf 3178773) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 119856968712216) (lf 1482805) (lf 1482805)) (lf 128107668906121) (lf 141302345474257)) (node (node (lf 12819112095) (lf 3375425) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297241) (lf 136351925076026) (lf 136901614297241) (lf 136901614297241)) (lf 101553310987325458780586000) (lf 1071986469458690250)) (node (node (lf 56628540153895) (lf 3359079) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244535) (lf 15301836900) (lf 35738356244535) (lf 35738356244535)) (lf 123709622509769) (lf 62129856946257))) (node (node (node (lf 29139004465171) (lf 141304358969585) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 835591) (lf 7449485359) (lf 7449485359)) (lf 97926681115943859833552900) (lf 69825364451415)) (node (node (lf 7969714099905612644488) (lf 3277083) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772698647) (lf 119858042454056) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 195720318328900)) (node (node (lf 53330676293657) (lf 3227975) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150449853405299277976) (lf 117661166649416) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8855446076609772716176) (lf 68727060930637)) (node (node (lf 10920724719606218145828) (lf 3375473) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691405487) (lf 17046683772) (lf 106115691405487) (lf 106115691405487)) (lf 9150593986187843240136) (lf 132507057856721)))) (node (node (node (node (lf 79790579942186610048679940) (lf 25233924152) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123428) (lf 3375485) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260913) (lf 999920078253867162)) (node (node (lf 30238650343447) (lf 3260675) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 14228267092) (lf 62126769446959) (lf 62126769446959)) (lf 98531217785703672605851654) (lf 140202699612319)) (node (node (lf 1286173) (lf 3162411) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 131953475846196) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 196819494158374)) (node (node (lf 1859749) (lf 3359063) (lf 1859749) (lf 1859749)) (node (lf 35738222026797) (lf 119861129461846) (lf 35738222026797) (lf 35738222026797)) (lf 121510330671253) (lf 62129856929895))) (node (node (node (lf 1679517) (lf 1024059) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 11274616837) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 68725987057693)) (node (node (lf 963870386419859607) (lf 3260685) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 132504104607917) (lf 1015825) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013063) (lf 123710025212121)) (node (node (lf 14832607389) (lf 3408183) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023593) (lf 12214829110) (lf 66524816023593) (lf 66524816023593)) (lf 14966972615) (lf 1117024664621220008)) (node (node (lf 15369314469) (lf 3408225) (lf 15369314469) (lf 15369314469)) (node (lf 106115557187757) (lf 139652607492186) (lf 106115557187757) (lf 106115557187757)) (lf 118211661586583) (lf 132507192090831))) (node (node (node (lf 663569) (lf 8523604031) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 17046683653) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 1008927826794610844)) (node (node (lf 101715631349911) (lf 3162391) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387141674337476628) (lf 128653061865496) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 8560262138234951729288) (lf 141302345375905)) (node (node (lf 14966579355) (lf 3506497) (lf 14966579355) (lf 14966579355)) (node (lf 101716973658265) (lf 116561118134336) (lf 101716973658265) (lf 101716973658265)) (lf 132505178595533) (lf 1071985919098699946)) (node (node (lf 11745435815) (lf 3506535) (lf 11745435815) (lf 11745435815)) (node (lf 35738356211759) (lf 16643981414) (lf 35738356211759) (lf 35738356211759)) (lf 119311441666201) (lf 1657386792662171696))) (node (node (node (lf 46731190542357) (lf 141304358904001) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161560200) (lf 3277089) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396146674501730326) (lf 128654135607336) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6241787981) (lf 130307766132963)) (node (node (lf 123705863954589) (lf 3424585) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559987) (lf 13422608456) (lf 105016045559987) (lf 105016045559987)) (lf 119861130461395) (lf 110016382146554406048989228)) (node (node (lf 10920724719606218129416) (lf 3482023) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691372703) (lf 9150593986187843141784) (lf 141303419314385))))) (node (node (node (node (node (lf 1161964988953313284) (lf 8892402629997261095088) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 128105521160359) (lf 3408249) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309471) (lf 122610379350227)) (node (node (lf 99516339658901) (lf 141303419248833) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 12080021521) (lf 16040468655) (lf 16040468655)) (lf 1026937276964864197) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3326245) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091751) (lf 100067638165556) (lf 105015777091751) (lf 105015777091751)) (lf 14027432139) (lf 130307766132901)) (node (node (lf 123705863938201) (lf 3195211) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399583387) (lf 139651399532616) (lf 103916399583387) (lf 103916399583387)) (lf 186922681532436) (lf 132507057873069))) (node (node (node (lf 109961364504713) (lf 141303956054201) (lf 109961364504713) (lf 109961364504713)) (node (lf 1400875) (lf 3506557) (lf 1400875) (lf 1400875)) (lf 11806208975238779502624) (lf 53332555817045)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 15033171985) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1646665) (lf 9371954918370892693662)) (node (node (lf 6241361941) (lf 3178801) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (lf 6375989323) (lf 136904835899593)) (node (node (lf 1859755) (lf 3539287) (lf 1859755) (lf 1859755)) (node (lf 35738221977645) (lf 131955757547606) (lf 35738221977645) (lf 35738221977645)) (lf 990909030104334484) (lf 62129856897071))) (node (node (node (lf 1302673) (lf 876603) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 13422362629) (lf 4094009387) (lf 4094009387)) (lf 141300197695665) (lf 123709890978005)) (node (node (lf 18143619751945) (lf 3244303) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497287824) (lf 98966247473176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013061) (lf 123710025179297)) (node (node (lf 6375612447) (lf 3391803) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974297) (lf 117660227125306) (lf 101717107974297) (lf 101717107974297)) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 125905692598437) (lf 3539297) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138589) (lf 136354475212896) (lf 106115557138589) (lf 106115557138589)) (lf 972895731106496662) (lf 140203773485231))) (node (node (node (lf 1543675923) (lf 141304358756543) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 12482723847) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 119307817394325) (lf 3408153) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916265447573) (lf 98967321215016) (lf 103916265447573) (lf 103916265447573)) (lf 12175328519692063703115) (lf 9445746397715736690848)) (node (node (lf 1318945) (lf 3490115) (lf 1318945) (lf 1318945)) (node (lf 136902151184537) (lf 12885737536) (lf 136902151184537) (lf 136902151184537)) (lf 132505178579145) (lf 62129722712109)) (node (node (lf 1384489) (lf 3309933) (lf 1384489) (lf 1384489)) (node (lf 34638576148527) (lf 15704490090) (lf 34638576148527) (lf 34638576148527)) (lf 136903762026697) (lf 141303419363561)))) (node (node (node (node (lf 565253) (lf 1859795) (lf 565253) (lf 565253)) (node (lf 128105521160357) (lf 3506553) (lf 128105521160357) (lf 128105521160357)) (lf 140200551833775) (lf 121510733439131)) (node (node (lf 98966516727957) (lf 1157564758318907584) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819226791) (lf 12482723857) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 120407194837147) (lf 3309863) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530086) (lf 116560312827956) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432133) (lf 1062977070778040484)) (node (node (lf 8264866511433774596240) (lf 3342673) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844221098) (lf 125358553464916) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311307530437) (lf 132507057823917))) (node (node (node (lf 368669) (lf 140754200232120) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 3441023) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 51133398294605)) (node (node (lf 100615985504407) (lf 3178761) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783085) (lf 835601) (lf 106114751783085) (lf 106114751783085)) (lf 1477224663142154308) (lf 53332689952801)) (node (node (lf 12684861595) (lf 3375413) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542185) (lf 119858981978166) (lf 35737953542185) (lf 35737953542185)) (lf 14027448523) (lf 136905372803241)) (node (node (lf 55528357437477) (lf 3342685) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311901) (lf 123159932829786) (lf 68723839311901) (lf 68723839311901)) (lf 188022797295686) (lf 61030076833871))) (node (node (node (lf 1695903) (lf 8389500989) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 15033171973) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 10330428900450345598984) (lf 3358995) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550856883) (lf 109961363914776) (lf 12550856883) (lf 12550856883)) (lf 119310502109321) (lf 123709890961617)) (node (node (lf 6375858207) (lf 3277119) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184567) (lf 12483084346) (lf 136902151184567) (lf 136902151184567)) (lf 62127843418185) (lf 131407411962059)) (node (node (lf 1368103) (lf 3457381) (lf 1368103) (lf 1368103)) (node (lf 851282596235411612) (lf 128658162139236) (lf 851282596235411612) (lf 851282596235411612)) (lf 119311441764553) (lf 1144046262788145326))) (node (node (node (lf 1220629) (lf 140754602934462) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 14362001415) (lf 3288719403) (lf 3288719403)) (lf 55531042086981) (lf 69825498701903)) (node (node (lf 101715631349897) (lf 3522841) (lf 101715631349897) (lf 101715631349897)) (node (lf 846776247694688404) (lf 109962437656616) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314800843) (lf 1925347)) (node (node (lf 35736342732825) (lf 3342661) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150449853405433594008) (lf 12885917760) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 26940786647049) (lf 3285391) (lf 26940786647049) (lf 26940786647049)) (node (lf 96114251527134608856825886) (lf 139654083887216) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 123709622395033) (lf 141303419363505)))) (node (node (node (node (lf 581639) (lf 2039929) (lf 581639) (lf 581639)) (node (lf 128104984289417) (lf 3219847) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588483047582) (lf 122610245001371)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 13422362641) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 119857371906203) (lf 3457321) (lf 119857371906203) (lf 119857371906203)) (node (lf 855784546461073558) (lf 125356405981236) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480325) (lf 61029808136231)) (node (node (lf 1368229) (lf 3473749) (lf 1368229) (lf 1368229)) (node (lf 855786745484361882) (lf 136353669906516) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510599237829) (lf 1067481769849749676))) (node (node (node (lf 1417361) (lf 1040509) (lf 1417361) (lf 1417361)) (node (lf 129205167038635) (lf 139269) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 68725987057749)) (node (node (lf 100066162573463) (lf 3178765) (lf 100066162573463) (lf 100066162573463)) (node (lf 132504104607919) (lf 16107044881) (lf 132504104607919) (lf 132504104607919)) (lf 1477224663142137864) (lf 12986944728738600452128)) (node (node (lf 14832378013) (lf 3506485) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119913) (lf 128655075131446) (lf 66524279119913) (lf 66524279119913)) (lf 13893198023) (lf 1117024664621449384)) (node (node (lf 10773348923201055662084) (lf 3318163) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 95509714830349899919622172) (lf 131956025983066) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122610110882003) (lf 110621361578709332567638062))) (node (node (node (lf 139273) (lf 2089087) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 16107044869) (lf 11879686315) (lf 11879686315)) (lf 4765294659) (lf 1008927827197329564)) (node (node (lf 101715094462613) (lf 3195157) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638464533) (lf 123155503644696) (lf 31339638464533) (lf 31339638464533)) (lf 8560262142083443769540) (lf 141302345474209)) (node (node (lf 14966595743) (lf 3408193) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703145) (lf 12483264570) (lf 106115288703145) (lf 106115288703145)) (lf 101553901283135817486237712) (lf 1071986469458690218)) (node (node (lf 56628540203047) (lf 3408231) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244527) (lf 139653278580836) (lf 35738356244527) (lf 35738356244527)) (lf 136904298930391) (lf 62129856946225))) (node (node (node (lf 46731190509587) (lf 141304358969569) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 15704342535) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 7969822190145161576596) (lf 3178785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638307581975) (lf 123156577386536) (lf 34638307581975) (lf 34638307581975)) (lf 5436448843) (lf 195720318328868)) (node (node (lf 87045020344130017658339344) (lf 3342663) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (lf 14430150867) (lf 68727060930605)) (node (node (lf 10920688686960707141640) (lf 3408241) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691405471) (lf 8265118743802991411352) (lf 132507057856689)))) (node (node (node (node (lf 79791760533807327459983364) (lf 25233924152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 3391869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356162593) (lf 999920078253801626)) (node (node (lf 47830836387863) (lf 3326211) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 14362001425) (lf 35737416605737) (lf 35737416605737)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 2214830101) (lf 3195179) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813337) (lf 136351522422836) (lf 31339772813337) (lf 31339772813337)) (lf 5436465223) (lf 1612349146650951718)) (node (node (lf 1400999) (lf 3408215) (lf 1400999) (lf 1400999)) (node (lf 68723839311931) (lf 123159664394326) (lf 68723839311931) (lf 68723839311931)) (lf 990910679573217476) (lf 69826572574827))) (node (node (node (lf 1679533) (lf 1040491) (lf 1679533) (lf 1679533)) (node (lf 15772115115) (lf 12080021509) (lf 15772115115) (lf 15772115115)) (lf 141300197728441) (lf 68725718556749)) (node (node (lf 117659959279767) (lf 3293453) (lf 117659959279767) (lf 117659959279767)) (node (lf 132504104607913) (lf 1187964) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 141302345490653)) (node (node (lf 8117414157133615939732) (lf 3424567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023577) (lf 139650191573046) (lf 66524816023577) (lf 66524816023577)) (lf 16040714439) (lf 1925227)) (node (node (lf 12148121765) (lf 3440993) (lf 12148121765) (lf 12148121765)) (node (lf 106115557187741) (lf 125359358771296) (lf 106115557187741) (lf 106115557187741)) (lf 122609976533143) (lf 132507192090799))) (node (node (node (lf 1187977) (lf 69826438225983) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 1187847) (lf 11879686309) (lf 11879686309)) (lf 46734143692867) (lf 1826911)) (node (node (lf 119307817394327) (lf 3211543) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387139475112755220) (lf 131951596797976) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8560262142083443769480) (lf 9445746397716005191888)) (node (node (lf 12819095703) (lf 3522881) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280873) (lf 117660629778496) (lf 136901614280873) (lf 136901614280873)) (lf 123709085573321) (lf 1941613)) (node (node (lf 12282306727) (lf 3539303) (lf 12282306727) (lf 12282306727)) (node (lf 35738356211743) (lf 1015910) (lf 35738356211743) (lf 35738356211743)) (lf 136903762043033) (lf 13577312605488510795824))) (node (node (node (lf 46732801155093) (lf 141304358772929) (lf 46732801155093) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 10200743953) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 116561924391109) (lf 105785658228184424395685918)) (node (node (lf 1269787) (lf 3178789) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835849238) (lf 131952670539816) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 128108474425541)) (node (node (lf 106113677910169) (lf 3457353) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559979) (lf 128656283091016) (lf 105016045559979) (lf 105016045559979)) (lf 1744981) (lf 110016824881924623630434348)) (node (node (lf 128104447402149) (lf 3506545) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 9150593986187708924056) (lf 141303419314353))))) (node (node (node (node (node (lf 73733) (lf 9445818464107209818288) (lf 73733) (lf 73733)) (node (lf 128104447402121) (lf 3424633) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866551) (lf 122610379350219)) (node (node (lf 117108525703317) (lf 1157564758855909600) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 12080783412) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3162407) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091735) (lf 102266661453876) (lf 105015777091735) (lf 105015777091735)) (lf 13758980293) (lf 128108474179749)) (node (node (lf 123708011454621) (lf 3342667) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911276715) (lf 117661971955796) (lf 105015911276715) (lf 105015911276715)) (lf 1531274456545656852) (lf 130307900350669))) (node (node (node (lf 109962438246537) (lf 136904835801273) (lf 109962438246537) (lf 109962438246537)) (node (lf 58827831877675) (lf 3539325) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238511067168) (lf 53332555817037)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 15033573472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120453701) (lf 1843297)) (node (node (lf 6241624093) (lf 3211569) (lf 6241624093) (lf 6241624093)) (node (lf 31339772715033) (lf 109963377180726) (lf 31339772715033) (lf 31339772715033)) (lf 6375989319) (lf 136904835899561)) (node (node (lf 1017911383730471076) (lf 3391835) (lf 1017911383730471076) (lf 1017911383730471076)) (node (lf 35738221977629) (lf 136353804124246) (lf 35738221977629) (lf 35738221977629)) (lf 990910679573102740) (lf 69826572574799))) (node (node (node (lf 1433745) (lf 745531) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 14227767301) (lf 3288703013) (lf 3288703013)) (lf 141300197630113) (lf 123709890977997)) (node (node (lf 31338296188937) (lf 3260687) (lf 31338296188937) (lf 31338296188937)) (node (lf 12282405043) (lf 100065759117336) (lf 12282405043) (lf 12282405043)) (lf 128107132035269) (lf 141302345490641)) (node (node (lf 2080595991) (lf 3178813) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 119859250413626) (lf 136901614297269) (lf 136901614297269)) (lf 62127843434569) (lf 131407546245291)) (node (node (lf 125906229469349) (lf 3375461) (lf 125906229469349) (lf 125906229469349)) (node (lf 864795044787683500) (lf 15033401440) (lf 864795044787683500) (lf 864795044787683500)) (lf 999917878962077846) (lf 1144046262788374734))) (node (node (node (lf 1812111379) (lf 140203773386943) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 12885426183) (lf 15906349229) (lf 15906349229)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 101715094446217) (lf 3424537) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571364) (lf 100066832859176) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 35736342749209) (lf 3178821) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614182553) (lf 128655746220096) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353741) (lf 68726792478821)) (node (node (lf 26940786663461) (lf 3342701) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148511) (lf 139653681234026) (lf 34638576148511) (lf 34638576148511)) (lf 119311307448473) (lf 132507192074449)))) (node (node (node (node (lf 73735) (lf 1859763) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 3539321) (lf 128104447385737) (lf 128104447385737)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 116558702772373) (lf 1157561459784024256) (lf 116558702772373) (lf 116558702772373)) (node (lf 16040452263) (lf 12483436602) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 140202833862863)) (node (node (lf 120409073885339) (lf 3375401) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552530070) (lf 117659824472116) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832771277) (lf 1044961022799544484)) (node (node (lf 8265006124671624773776) (lf 3375445) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844221082) (lf 14227914836) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311307530389) (lf 1080994218402152652))) (node (node (node (lf 630829) (lf 136904768684216) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 3473791) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 68725718605909)) (node (node (lf 118208171548823) (lf 3211529) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 1187942) (lf 132503030849709) (lf 132503030849709)) (lf 12101424440460528091144) (lf 53332555735073)) (node (node (lf 14832345243) (lf 3391797) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542169) (lf 123157516910646) (lf 35737953542169) (lf 35737953542169)) (lf 14027448519) (lf 132506789159081)) (node (node (lf 55528894308389) (lf 3162463) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 125358956118106) (lf 68723570810925) (lf 68723570810925)) (lf 188022797295638) (lf 61030076833839))) (node (node (node (lf 1695919) (lf 8389369917) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 15301640197) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595480224) (lf 123709890928845)) (node (node (lf 10330428900450345582600) (lf 3424531) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1499315) (lf 116558433779736) (lf 1499315) (lf 1499315)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 10805829787) (lf 3309887) (lf 10805829787) (lf 10805829787)) (node (lf 101717107875993) (lf 128655343566906) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192781) (lf 131407411765419)) (node (node (lf 30239724216359) (lf 3506533) (lf 30239724216359) (lf 30239724216359)) (node (lf 864795044384964764) (lf 131956697071716) (lf 864795044384964764) (lf 864795044384964764)) (lf 136903762043093) (lf 1144045712696787118))) (node (node (node (lf 29138736029715) (lf 1153061708313116862) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 14630469639) (lf 3288719399) (lf 3288719399)) (lf 97926090784102505085681668) (lf 69825498701855)) (node (node (lf 119309428072601) (lf 3162395) (lf 119309428072601) (lf 119309428072601)) (node (lf 846777897163456660) (lf 116559507521576) (lf 846777897163456660) (lf 846777897163456660)) (lf 119860593524939) (lf 1876069)) (node (node (lf 53328528777241) (lf 3162439) (lf 53328528777241) (lf 53328528777241)) (node (lf 9150418326558640242840) (lf 139650862661696) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 31339370061833) (lf 3309935) (lf 31339370061833) (lf 31339370061833)) (node (lf 96114251522628260181950494) (lf 16644014200) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136904298930329) (lf 132507191877809)))) (node (node (node (node (lf 1122313) (lf 3080313) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 3309947) (lf 128105521160329) (lf 128105521160329)) (lf 9371806279240076607646) (lf 120410684874907)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416622121) (lf 13422960712) (lf 35737416622121) (lf 35737416622121)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 119859250954395) (lf 3506473) (lf 119859250954395) (lf 119859250954395)) (node (lf 1515577) (lf 12080431156) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 196819964190790)) (node (node (lf 1400997) (lf 3490133) (lf 1400997) (lf 1400997)) (node (lf 1548349) (lf 14228095060) (lf 1548349) (lf 1548349)) (lf 121510599237781) (lf 1080994217999302828))) (node (node (node (lf 1679505) (lf 1024107) (lf 1679505) (lf 1679505)) (node (lf 12550791339) (lf 1187845) (lf 12550791339) (lf 12550791339)) (lf 106115691323553) (lf 53332555767837)) (node (node (lf 117658348617879) (lf 3195149) (lf 117658348617879) (lf 117658348617879)) (node (lf 106114751766697) (lf 16107315312) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 1585320401457250336)) (node (node (lf 12684861589) (lf 3522869) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119897) (lf 131953610063926) (lf 66524279119897) (lf 66524279119897)) (lf 14966972619) (lf 1080992018976014504)) (node (node (lf 11611218085) (lf 3342687) (lf 11611218085) (lf 11611218085)) (node (lf 95509714816837451367415836) (lf 136354072559706) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 122609976631495) (lf 110621361574202983892762670))) (node (node (node (lf 270353) (lf 8523735135) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 16643981317) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 1008927827197264028)) (node (node (lf 119307280507029) (lf 3227925) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661720085) (lf 125354526933016) (lf 33538661720085) (lf 33538661720085)) (lf 7969930299079227113608) (lf 123709622460577)) (node (node (lf 10671579287) (lf 3440961) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703129) (lf 139650460008506) (lf 106115288703129) (lf 106115288703129)) (lf 101553901350691461298487312) (lf 1071986469458493610)) (node (node (lf 10846928735012546469894) (lf 3424615) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 35738356244511) (lf 15704342630) (lf 35738356244511) (lf 35738356244511)) (lf 123709622509721) (lf 62129856716849))) (node (node (node (lf 46732801122323) (lf 141304358969537) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 16107044871) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 69825364418639)) (node (node (lf 7969822186296669536392) (lf 3211553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973103861798) (lf 125355600674856) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5167996997) (lf 195719848296484)) (node (node (lf 87046200935750735069642768) (lf 3375433) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228358203) (lf 123158724870216) (lf 4228358203) (lf 4228358203)) (lf 14698586323) (lf 68726792429645)) (node (node (lf 10920724715757726105608) (lf 3441009) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200686117051) (lf 9150593986187843240088) (lf 141303419347121)))) (node (node (node (node (lf 79791760605864921497911300) (lf 25233924152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 3416479) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221944865) (lf 990912328639266970)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 14362484822) (lf 62125695672361) (lf 62125695672361)) (lf 13826064583) (lf 140202699579551)) (node (node (lf 4093911069) (lf 3309867) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136309) (lf 12080611380) (lf 66524279136309) (lf 66524279136309)) (lf 6376005711) (lf 136905372803301)) (node (node (lf 1466535) (lf 3424599) (lf 1466535) (lf 1466535)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (lf 8117540287063797563540) (lf 62129856929871))) (node (node (node (lf 112161730035856) (lf 1040475) (lf 112161730035856) (lf 112161730035856)) (node (lf 1053944579064430763) (lf 12214255621) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557105825) (lf 68725718556701)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 17046683665) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906183) (lf 123710025212065)) (node (node (lf 1302559) (lf 3473719) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 105565599039546) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 7449976939)) (node (node (lf 15369347237) (lf 3473761) (lf 15369347237) (lf 15369347237)) (node (lf 103916399665325) (lf 15033221216) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962176198) (lf 140203907735759))) (node (node (node (lf 1319057) (lf 1720444884026638398) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 10200743943) (lf 12685025453) (lf 12685025453)) (lf 55530236715075) (lf 53332690034775)) (node (node (lf 119307280507017) (lf 3227927) (lf 119307280507017) (lf 119307280507017)) (node (lf 1387141674136010772) (lf 136349643374616) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8560262142083443753096) (lf 8302034753247350751392)) (node (node (lf 14966579351) (lf 3547567) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280857) (lf 119859653066816) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595529) (lf 62129722712165)) (node (node (lf 100617059377319) (lf 3391851) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956087) (lf 17046683750) (lf 69823350956087) (lf 69823350956087)) (lf 123709622493385) (lf 1657386792661942320))) (node (node (node (lf 46732801187861) (lf 141303956250849) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 10201735192) (lf 11879702699) (lf 11879702699)) (lf 125358017413317) (lf 105785658223678075989245982)) (node (node (lf 32437539397651) (lf 3195173) (lf 32437539397651) (lf 32437539397651)) (node (lf 1396149973036613654) (lf 136350717116456) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6241755205) (lf 128108474425509)) (node (node (lf 123705863954585) (lf 3490121) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559963) (lf 131954818023496) (lf 105016045559963) (lf 105016045559963)) (lf 51132995510293) (lf 110016824868412175078228012)) (node (node (lf 101716705222823) (lf 3539313) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117039) (lf 1794139) (lf 132506789224625))))) (node (node (node (node (node (lf 172037) (lf 9445818464106941382832) (lf 172037) (lf 172037)) (node (lf 101716705222821) (lf 3449251) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866543) (lf 122610379350171)) (node (node (lf 117110136316053) (lf 1157564758855909568) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 12214255633) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 10404369013426501156891) (lf 3211559) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101717107859607) (lf 105565196386356) (lf 101717107859607) (lf 101717107859607)) (lf 14832738507) (lf 130307497435301)) (node (node (lf 123708011454617) (lf 3178833) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276699) (lf 119860995244116) (lf 105015911276699) (lf 105015911276699)) (lf 1531274456545656852) (lf 130307900350637))) (node (node (node (lf 630801) (lf 140754200363224) (lf 630801) (lf 630801)) (node (lf 1342104577880981547) (lf 3359103) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 11806208974138999439392) (lf 68725987057755)) (node (node (lf 84022336846697872777953286) (lf 3547567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 15301640209) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 40136939708425) (lf 53332690051153)) (node (node (lf 10805813403) (lf 3309873) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136297) (lf 116560447045686) (lf 66524279136297) (lf 66524279136297)) (lf 7449731143) (lf 128108474212521)) (node (node (lf 1351717) (lf 3195229) (lf 1351717) (lf 1351717)) (node (lf 68723839311925) (lf 14362312790) (lf 68723839311925) (lf 68723839311925)) (lf 1761367) (lf 69826572574767))) (node (node (node (lf 1695889) (lf 13946306041454304903226) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 14362001413) (lf 4094042157) (lf 4094042157)) (lf 7121298999747529801888) (lf 123709890977949)) (node (node (lf 10330428900450345598996) (lf 3293455) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550840499) (lf 102264782405656) (lf 12550840499) (lf 12550840499)) (lf 114912455598217) (lf 123710025113761)) (node (node (lf 4228112407) (lf 3277117) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719529) (lf 123157785346106) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 130307900334251)) (node (node (lf 125906229502117) (lf 3391845) (lf 125906229502117) (lf 125906229502117)) (node (lf 864795044787683484) (lf 139653010145376) (lf 864795044787683484) (lf 864795044787683484)) (lf 999917328870719638) (lf 1144046262788374702))) (node (node (node (lf 1812127763) (lf 140754603065566) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 13422362631) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 119307280490633) (lf 3473689) (lf 119307280490633) (lf 119307280490633)) (node (lf 846777897163571348) (lf 102265856147496) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509478091) (lf 15772459235)) (node (node (lf 53328528793625) (lf 3195205) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084382990303170461848) (lf 131954281152576) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132506252353737) (lf 59930565189709)) (node (node (lf 22542605918217) (lf 3162479) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705591) (lf 136355548954736) (lf 69823216705591) (lf 69823216705591)) (lf 136903762026649) (lf 132507192074417)))) (node (node (node (node (lf 188423) (lf 1728691) (lf 188423) (lf 188423)) (node (lf 101716705222793) (lf 3187075) (lf 101716705222793) (lf 101716705222793)) (lf 7084410014100092207262) (lf 122610245066955)) (node (node (lf 116560313385109) (lf 3162371) (lf 116560313385109) (lf 116560313385109)) (node (lf 16040583343) (lf 12885426193) (lf 16040583343) (lf 16040583343)) (lf 56630687899719) (lf 140202833862815)) (node (node (lf 120409073901723) (lf 3408169) (lf 120409073901723) (lf 120409073901723)) (node (lf 828762948696850582) (lf 119858847760436) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906513101) (lf 1062975421309026468)) (node (node (lf 8265006124671624741008) (lf 3391829) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844155546) (lf 128657088397396) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330785989) (lf 1080994218402152620))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12550774955) (lf 3506559) (lf 12550774955) (lf 12550774955)) (lf 106115691389105) (lf 68725718605901)) (node (node (lf 118209782161559) (lf 3227913) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783081) (lf 15704342545) (lf 106114751783081) (lf 106114751783081)) (lf 1477220814650114056) (lf 1585320401457348688)) (node (node (lf 10805813397) (lf 3424565) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023605) (lf 125356540198966) (lf 66524816023605) (lf 66524816023605)) (lf 14966989007) (lf 136904835670185)) (node (node (lf 55528894341157) (lf 3211615) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810909) (lf 14630568026) (lf 68723570810909) (lf 68723570810909)) (lf 188022327394326) (lf 69826438291535))) (node (node (node (lf 113261375897744) (lf 68726792364093) (lf 113261375897744) (lf 113261375897744)) (node (lf 7315365933) (lf 835589) (lf 7315365933) (lf 7315365933)) (lf 9445602264933327044768) (lf 123709890928797)) (node (node (lf 88520954929301) (lf 3522835) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532083) (lf 117657945423896) (lf 1532083) (lf 1532083)) (lf 128107668971721) (lf 123709890961569)) (node (node (lf 10805829783) (lf 3350935) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297257) (lf 131953878499386) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192777) (lf 129207851638955)) (node (node (lf 56628003282983) (lf 3539301) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 136354743648356) (lf 1564735) (lf 1564735)) (lf 119311441764505) (lf 1974385))) (node (node (node (lf 46730922074131) (lf 140203706269886) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 15301640199) (lf 4228259887) (lf 4228259887)) (lf 97926681079912863791333380) (lf 52232909938767)) (node (node (lf 6789122479188201341064) (lf 3195163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499191) (lf 117659019165736) (lf 1499191) (lf 1499191)) (lf 128656686547147) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 3211591) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433495704) (lf 116561655005256) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855446076609906933904) (lf 62129722662957)) (node (node (lf 89462576903014139050622984) (lf 3342703) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691405495) (lf 139654620758136) (lf 106115691405495) (lf 106115691405495)) (lf 136903761928345) (lf 141303419347177)))) (node (node (node (node (lf 40134926082057) (lf 25233924152) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 3342715) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 999920078253867210)) (node (node (lf 47830433718291) (lf 3227907) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688745) (lf 14227767313) (lf 62125695688745) (lf 62125695688745)) (lf 98530627489893313900199942) (lf 140202699612367)) (node (node (lf 119859250970779) (lf 3522857) (lf 119859250970779) (lf 119859250970779)) (node (lf 35737953558581) (lf 128654940913716) (lf 35737953558581) (lf 35737953558581)) (lf 8707854109071898132676) (lf 196819964190758)) (node (node (lf 1466533) (lf 3539285) (lf 1466533) (lf 1466533)) (node (lf 35738222026805) (lf 139652204838996) (lf 35738222026805) (lf 35738222026805)) (lf 119311307415701) (lf 1957999))) (node (node (node (lf 1417373) (lf 1024091) (lf 1417373) (lf 1417373)) (node (lf 15772016811) (lf 10200743941) (lf 15772016811) (lf 15772016811)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 117659959230615) (lf 3244301) (lf 117659959230615) (lf 117659959230615)) (node (lf 132503030833321) (lf 16644186232) (lf 132503030833321) (lf 132503030833321)) (lf 110514274869385) (lf 1585320401323032608)) (node (node (lf 14832345237) (lf 3359031) (lf 14832345237) (lf 14832345237)) (node (lf 35737953443865) (lf 136351656640566) (lf 35737953443865) (lf 35737953443865)) (lf 16040714443) (lf 1117020815994978472)) (node (node (lf 12148088997) (lf 3375457) (lf 12148088997) (lf 12148088997)) (node (lf 106115557187765) (lf 14630748250) (lf 106115557187765) (lf 106115557187765)) (lf 122609976631447) (lf 140203907735787))) (node (node (node (lf 401425) (lf 8523735103) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 1015813) (lf 12684992683) (lf 12684992683)) (lf 1450199766641705027) (lf 995415378645057692)) (node (node (lf 88520954929289) (lf 3277077) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387141674337476644) (lf 10201382936) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 8560226109437932765320) (lf 141302345441441)) (node (node (lf 12819095707) (lf 3473729) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184565) (lf 109964048269376) (lf 136902151184565) (lf 136902151184565)) (lf 114912858317001) (lf 1062978719843958954)) (node (node (lf 10847144912193109417990) (lf 3457383) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 69823350956091) (lf 16107044966) (lf 69823350956091) (lf 69823350956091)) (lf 136903762043081) (lf 1657386792662171728))) (node (node (node (lf 29139004497941) (lf 141304358904033) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 1015815) (lf 7449468967) (lf 7449468967)) (lf 125908377215173) (lf 69825364418591)) (node (node (lf 7969822190145161576584) (lf 3244321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396149973103861782) (lf 11275124776) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5436448837) (lf 1603340847750348836)) (node (node (lf 88521357631641) (lf 3408201) (lf 88521357631641) (lf 88521357631641)) (node (lf 11584834534455803985946) (lf 125357748158536) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14698602707) (lf 68726792429613)) (node (node (lf 10920724719606218145800) (lf 3457393) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691372719) (lf 9150562459341049888920) (lf 132507057660081)))) (node (node (node (node (lf 110512261243017) (lf 141303956185305) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 3441021) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568176) (lf 999919527894007962)) (node (node (lf 30238650327059) (lf 3416479) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446957) (lf 14630469649) (lf 62126769446957) (lf 62126769446957)) (lf 14362935495) (lf 8265145767599913156766)) (node (node (lf 6241394717) (lf 3391789) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558569) (lf 139650057355316) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 132506789388489)) (node (node (lf 1859751) (lf 3473751) (lf 1859751) (lf 1859751)) (node (lf 33539064504349) (lf 14362132566) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573217428) (lf 69826572574823))) (node (node (node (lf 647215) (lf 1040443) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 12482723845) (lf 1417261) (lf 1417261)) (lf 141300197728433) (lf 105180088500219139439820828)) (node (node (lf 18143619768341) (lf 3162383) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855234388183685070992) (lf 17046839422) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125705) (lf 123710025179345)) (node (node (lf 2214846487) (lf 3506487) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719541) (lf 109963645616186) (lf 106115288719541) (lf 106115288719541)) (lf 8781650092566125297862) (lf 7315742763)) (node (node (lf 15369412773) (lf 3490145) (lf 15369412773) (lf 15369412773)) (node (lf 103916399665309) (lf 128657893703776) (lf 103916399665309) (lf 103916399665309)) (lf 8191327264458147414166) (lf 140203907735727))) (node (node (node (lf 1450129) (lf 141304358887647) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 12080021511) (lf 15906250925) (lf 15906250925)) (lf 46734412128323) (lf 53332690034767)) (node (node (lf 119309428007063) (lf 3277079) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608667668) (lf 10201563160) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829040083011) (lf 9445746397716005191840)) (node (node (lf 14966841503) (lf 3359043) (lf 14966841503) (lf 14966841503)) (node (lf 106115288604825) (lf 123158187999296) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353743) (lf 68727060930667)) (node (node (lf 12282355879) (lf 3441003) (lf 12282355879) (lf 12282355879)) (node (lf 69823350956079) (lf 131957099724906) (lf 69823350956079) (lf 69823350956079)) (lf 136904298930389) (lf 1657386792527724592))) (node (node (node (lf 83417800140907063963435012) (lf 141303956250817) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 11274616849) (lf 11879702695) (lf 11879702695)) (lf 125358554284229) (lf 123710025195735)) (node (node (lf 32437673615379) (lf 3227941) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015777091763) (lf 11275305000) (lf 105015777091763) (lf 105015777091763)) (lf 7315497029) (lf 130307497681093)) (node (node (lf 123708011454623) (lf 3539273) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648939) (lf 136352864600136) (lf 103916399648939) (lf 103916399648939)) (lf 186923151433796) (lf 132507057873125)) (node (node (lf 128104984289447) (lf 3252619) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117023) (lf 6376104027) (lf 9445818464107210014928))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a42e685d70e4a29145218a4d1b7733fc6504db98cd621726dbc00b00121bd26dac789101136ce0e581f49b630fec68f4da9981a24ba660cda9091e33044ec4daf981a26426d6c48f1b571e7c38a4da983961cbc5278a431b4f123c38c4d53801600143978d529b4b1e7c38b4da387de35626d0c2cb080a0e326cfc00b001200144158827069e0d2c3948723147229045298a4d054207e437a8d9d9b0a243a513cc1f144d366e145804e9b33264435b8d97914226ea6cac3451055364e6c689529b2322945058818928b25141d94d57801200143978d569b1f0d5c4154ccf8012001c6674d8d943a24b2668c009000e33426b8c00b000a35c42598d8b8a9e294a6c4c67f0b81333e667882a9ae7175c6b988269b0f25dc6c2ca1d138d360e17a8c23121936065058d7f938223a26becca3136d35ee39488269af324dc51489509aef228450248ed941e23b26baca05140e25526b8c72b1ae2293a6b9ca4f0e5e35c60e88a389adf25546b6c8a1140a205a6b5c72f19dd35a634d804e91df284c4774d67907e28fa6b2c00b000a34b44158a450bc6354e6a98a429ac71dac3794d618e56294a6afc2cb061a10ec1c64d5d8576113a6adc839106628fc2028a589ab30b2c1864d5783ea28e26aacc710e31354e2578d51891e293a6a7c7bd0abe20126a6ca091a9731c438b4d498b0629126a3c2c5068a0c326a2c8a31225346e1a08d1a9a871a44275861e9a830fd469fca3f1072295a69ec6330b0d34ee5018d39943a286a69bc5cd105934d61a582c5195e347c0c982e505d20f0c216808d1a6717344154d31925a227c48781f49a5f174c43986890dc61714296882709761272696c00b000e160a695c357105134a62b985c29a4f175c4134d258012001c16d82f51a47308c4954d2187ea305268fc2c5067e0c3268ec5730b921a242e04d1b947234660048005199333240fa4d178d2a171a68ac2bb08a134462ba8d109a2732c416b4d118c86186249ac8a712693436686898e9a1f342451d4d0d913e342e50188189a13206c5018a1d125a0b6a683c2c506820c3a682c5831a0722944ca4d01913e271c37a4cff8b0633f64e589f9132533ee43a8a3099f30b6c67bc99519eb27044994cf392ee33c650e898e99df0d6c4164ced8dea33ae632893099d320fc52c4ce78ae617242e086890cfe296441e8a4899cb2804671ca29144d338638a8cdf9946280266ec00b00121bd463c881a99b7281466cca0713e9335e34985c699ab25ec4fc8a08946721cc518ca591066295a0ebca33146201040eb88c3121327fc4844cd3869620a2668c829199f0d5c16d8a3a999b28ec004800705b5332e1a5882a9993244c4518cc4998f11dc26e4cc59412206a661ca0b198312bc4bec8a512f932fe2f18826997b12542d585290e2932ee1ab887f105132e6461897193fe25c265bc48f095d19be33784950b5532d62428714996715cc2e585c29963206c63bcc77125932a60058005195132be1628345061d32b643e8826995707445274ca9895e146c2594ca787420b5a652c31903a20b6c38c892b194728a44e84ca188d21bd264fc8730bda20aa64ec7710ee600ba64dc5730b9a1702135c26b044d3266386870b0a261e2c01e4c978e1a1c2c289847a992714ec6494c9584761d62649c28f009d32464388866991f142412c803c987f30fc646cbbf106a2f12645c1cb0349322611a8392990f142430e4c85862e0a840e881ad0e2e320e0f889d114522432640c80f0702186263fc22b071d31f62048407009d31ee374881098f3271c63bca1d140531d605280a3182531ce49e8c7193f2275a637c06b0b0131b60d3870e98d7102434e886e98d30e340af861898cf0fcc1c64c3f847630fa632c8a31395318e04e82f698c311a42bf4c5f83a20bd262ec09d00f616b42c08c5198a2266262dc5150ea11d1e3a3881098b31a6434b804e98af227c49682d898ab227c4c7858098a701d42c04c519152263260cc8a9183130ae00181af185530fe6248c53187e3144406839310162a942048407009e2f1441b8bab0d2e187a629cc3f18a220341c98aa518822f1c2048407009e13ac6234c51954a31045e38c51187a1d6461f8bc5106e2eac275804f080e312a628cc41178e30fc2048c4b859e0e4a61fcaa5189604ac623810f0dd630fc627c7530eb20994284803c98970b3c6254c3f978a20cc61f4c4b8dd62a941c5815718961d4c3ac8509188e0434275803d009e098c626c28b0349312e0ab8aa5051e013c3e08c4998822f1a623cbab188b20dc5e24c438396069c0d24c4190662f1261fcbc7187b1f0c3e0804e9877230461cc02f112b225445a4c378f322ef261acbbd18671e6438b4c31912201d4447c88f000530be03e8c2d800630ae017888f1853283c4594c2790360bd4612ca01184728a449b4c1d983a22fa610c999183f22a45008814983b283c4c34c1b9152123c60cc9d10e29305e27586970c2d305616383b70719304e0e98c11800601044498a131181303e4608040981b228450f4c0b83ba013c02d805d14fa30261a680f6980f203c0438c05836e0ba2601c0870b413006191881897ff021c1744bfd838a1c325fccbf917e92fee1978b2297f32fdc5fc81c516460ce45724bf997ee0c9c19181c515d12fde18a82e517eb2fcc591832f16052fce18e8323160d) (ReplayFast.packedGroup 6 0x1bd42a78dce85e329540f78315095907ce52a8a3319f629040f7831503ae28dc0498a351aa2207c0f98ce7148e0bc451e8d47195e32a46e04ce7812629540f78cfb14820c546a8881f03e6290c5198a4b0016001c0028ce7148a35c42c141f3801200146b587291b9228e452989c7063e0a8444f8a3d121e32bc0e581f283df29540eb8a3703de00240038d0f1baa352451d82db125a227c415890f06a20d9451e8d25147135261ae882a9a1f002c0048007146228ec16d8933114a209c4ca8d4894630d7441441ef94aa33ec520800b0012001c0f78a3114760b6c4968d0f126128c652a8cfb148207bc6ab8821103e28cc52581d7146e024c51a800b000e28c42c18a45010e03d40128d61040a35ca6abc00b0012263c4c98d0f913e228c48789cb1a1e1bd45298a4d0e4a355c51c4ce794aa075c51b8093146a339c2b98d6514b107be0f78d509a93179c6a44d5194aa12b60eb8a370016001c41685e70bde17b42ed8a451486292c5238583131a22a44cc84ad14b2199c6a885aa895b002c00381d7146e29542f38a450b06263c44f89770bb6291c2f68a4b0bde290c002887114ae294c6c4854f0b5212b20f7ca5519f629040eb8a370012001c1ae835106ca28ec51e81ef1471375600580050bce17bc2f68a451486292c6b88d2c9ba722a44cc85aa9ba3176c41642f185e20c7c51c87251ad629345278a43091e36dc68d87189b931c8c6e84dc1804a03dc07a812f02a206326c5c8a913a21c626b8c98f1326227c45189771396362c2594d358f6e3242692c009000a35c2655ca1d121d07be16d892d113e243c4a981ef14b20f746558d2483df0024002887114a60a840f782f31a6a107a6c5cd0f1b1536f667582de933b281c4ce4d9f945226626c4c5e70bde29145218d2d0c66153c4c88d970d5d35863928d6b149a290c6db8d851ac128c66b58a311472293c0e581d11ae732bc51e4d71995607d26abc009000a354e15081f89a37328c4e24a318e4628c46ab4d0f8e3a3742673c35d193e176c0438573193603cc2cf869d02660632518cdc11499075e04981d714aa339c04e8a3d1a1e0cd419d8a3b148236c45184d0f99ce027451e81d714aa024c00480071a1e354c68d4d41918a27ac4a54d3f8a821b8268fc48f0e29346e1628d1a99d31b9c4084ce783ae29540498ce7062a0cd4194833b147628f45208da31a3e28fc6a08ce899cf075c52a8819148e024c0eb8a5519ce29046b88a591a8200240038a03113e24b416d8a3b1a3e34fc51e4d718012001c41e8a49103215dc501889f125a0b6c6b28a3a9a7f20645238ce7148200240038a03113e24b416d8a3b149e333c66e8a39149a0d4c0e28d011a7d359641f883b147e29441638d5d8dd62042673c8190016001c0028a031416227c452898f11d2160c0668a4502e2339c5254d5b8012001c6844d1b86260c340e58d1a9a7b0d4c6ae4d1586a634524d6ca0f1359346600580071a79340616383b705c9333e0e88d18919326d444ec041113a23220ebc093199e027404d8a3d1ae2356c51d81d7062a0cc46808a3883af28f46ad8a3b1ae20024003800505b6075c4968933113e22944718977132a03346968a450bbe292c0b88a41069635926b8c009000e001467d8a411ab628ec19682db125a227c47180cd02e237526adcd471aa7356c52b4d01801600244148d530e4a25dc6808a4c9983153c35a4ca9801600146b58a431982293a20ec9d1145225d20ebca3d03ae32a46ca8a3b0012001c002882b104e0d3c51c841d03f2243c44f892d05be34d61d38a56883b0024003841d05420b7c52989310e3a228c52689cb1b6d075e51e81d71953332c52041d7800a001c06688e7114625ec4898a3d001600244158d9f069e290c51c8ca9095e07d40fc8295091e075a697c80d0ea5333e0498a47199e34d46678dbd147a33ec520832d066e3722667cdd3199e292c2e98d2f14b220f45248cd18aee3622667cdd3001600240038005199e17342eb8a451486160c4c78995113e22944718933019a0b6c0b88a3b14820d5c6b88cd11a8228f452c8d679b46359a667cdd3000e00146b980cd02e2333c5204d738016001c47188e7113e228c4c78d731a91374e67d8a411ba637565198a4a9ba7002c0048007000a05c406688e3113e24b44c789c705b6160c51d8a450ae60b2440886e91ba336dc5264d359b9a175c52185d314960c540058005105234d451d83311ba228e269ac3151052374c5208dcd0bae290c2e68a450ba6292c05e800b000e00146ea8587131e227c4bb84b30a9e294c3958a391a6a0c9451e4dd58c66295a6e9cdcd0bae290c2e98a4b062a002c0028337147220a46e8c72b0e4a294c526854f1b6e373e6c384b29b9b0c544154d999b32161a6e5c98f143a26e26e4ca3b1472076c6574d719a5a263c4ca889f114a24cc6688a3d1a8e3332668ccd11ac325dc487800b001200146b881f5096628e42a78d609a0b1ab42594ccf9b1e28ec0058009000e333c52282db1a0a24ca667cd73114624c46674d2f946a1a242e2886b10ce324c0a88d2e9ae7209c2b985c3090a002c002891312f612bc5218d9f1aae35cc51e4dc78a9e12ca6e2c65b0d69370e1a2882c9b8336746db4dbf8f1200f248bc8a7122d244650389109b7b002c0048007062a0c9418d8321147228ec5208cfb1b1e)) (q (ReplayFast.packedGroup 6 0x301a776c369010e0dba775c4590b413ba60d686f29147275c451893d05e93b9e3498031006a1a2432a4ee590822ac2771c5db1a913b863e587509dbf1d6c3784edd8e2a328c4c64cb99972010276dced11b2f365c40a4ed98bae20b276bc07b05b53b563978a811da7074438b4ed18a9e1aba49dca0712753b3e38b8a2b13ab281c4ea4ecd835a0b5c6758ca09d93017402d8315066a3b22765c06b0b093b2653e80af01ed3b1e75a80350062196434186569d8b123c761c54f0b56266445489b70d5d229672c88a513f53b064d089c1127d35ce6b9898e98a3123c23485ab18a215fa75fc05d00b60c5419d80f714f93af65468ebb90722aea6dac05f00ba0c541948db49d730cec0b888190d62365e6cb8a049d6f20cc55f4eb5957e3ace4198aba9d631c745568ab503a23abe15081f69d5b121426a4eab813a05c42d68ea9933222a44db86b09d4f05c43584ea5867a206a751c05d00b6010c05a80bb068603e2750cd9f14013a7e6318a889d3b206c55b4e9b9a1a160274cc09d0b593a5e02180b49d2b16b46c8cd9113413a4e45489990b593a4604e807b0b5a3a0e74182d89d1f0a843ec4e8d8d061b82739c7291ce62a52745c54f1d1319743574e8783322042742c7970e293a0e6cf892a9d03196c73fc79710cd39f61a7830e9cf7373c6504e7986b620a273bc799155939d60b386b49ce700d401986ed0f26018402f88051ce31e5c737cd1f155939b66e786f29cd7207463c86f29cd305c46604e6789de187a4adc33b1035229e453895a9ccb128426b4e63943e398645089c90de5303660689c89cbf0d1416282e49cbb2a9472dc54f0fad39662a787de9caf017c02d834f044139563d487169ca70cfc2284e518f2e1c5a727c7970e2e2ab2726c4670de1392e0f380c89c930274723c3d105ed391631084590b45390e0e887189c830f4471fc81b184a0bda71ec76708d61bc271dc031011a0bb271cc9371452238271bc5af091e2ab271aca5b146a01440378079185938ce45489371c630be40e88aac99b333644724e2f8bae173454a8469153138b63ae86f09c5716bc25380c89c5305ac03b80c69127284c4494e278f2e1f546e2886e9c4b05bc61dcc3b008130a60178c291209388e04e85ae9c43092c12284269c3f027417c4e1d883a12aa70dc48f0a9e38663eb8c1913e1385e1ed80a505ed38560b483db0849384e1ad82209c13072c7044e1180be0174197831d1b6a2a42707c07705b138362bf8a989c1701ec2c14e098e2e307e60f89d09c0f0e5c2104e058f2e380e0e587169c030cbc1cb82d69bff069c3ad86f29bfb16b454e4dfb90762ac26fcc75d1bc522ce459802e9bef0c5440d4df58cb61b826f9c1ad194137c63498a9c9bdf2ac441a8aba9bdb017c02e8315063a111c1f78a889bd70fd42264de99bc62a526f3ca7d1bcb01ec2c04de388d21bc26f0cdcf0de1377e19a88189bbb33fc378489188b2135a447c891111d376e40a8a01115226645568dd9891e16aa6dacdb51511372640a807b1b92282a6ebca231b93340c2c04dc1906a2ac26dac3fb089d36ce03d82d89a4b349450d4d8988d21bc467e857e9a8715dc6a14d6799d61bca4c0ca0f13010f1e2828480878b0f1c01b83c4860f064c18382e89acb15d430c4d5b8aca36d2694c50f0a161c22684c3470615333e288847a996f14442404c0b806600d40308793101129561988017019928e63de855d100d244e1fd886a85e30d7c0c380f683df024c52a8a4103de0bc451c8913066628ec1938a3d1b62296418a8d66948717ac3714a33995624b2489c1d7146e293c5218a33147a28ec1a18912980f173c6944a5583de29546e08a3a94ab29540f782f114720ce4527891385e228e40f78093001200145218817147a282416288a3061e244c6d94a5583ae28dc0f78343147a0bc451c8339149e290e0f782f1199e28e2178cd89148607bc17881ef03ae28dc52a85cf1ab529560f781d7012628d465b8c071476342452a832f063a290451e8d650b86170429c868b1816013a52ac1ef180e2952684cc071a1228ea603c093196e33445248d891486002c0028c07148a34b44c7889f12ee12bc24285c50d123722603c1d7146e0d6465b8093010e301c079859f0d7a170265bcd89148607bc0498dd71bb228ec6ed831d147a359465b85c29bb737645198a3a9bb307bc00580071bb2355c5224dd99bae075c51b8093146a021c60380f30b3e16842e081330a22054c01e818d03820f041764dd783de075c51b831506b229526eac32f1031373e63c88149b13024c6c48a3b1a1207bc519831d147a0b346b04d099a1207ba6e4c83d14b137061978a329a13002400383151a1136260f781d7146e36242f28d5a9b1307bc0eb8a3706b2007c04980f5010e356a6b9c89f13721ac26b8c1d9043935964078d6183b60c3a6adca450016001c6abc5831aa3263c692c89f1a1f280c40a4cb7890a32da67dcd7710290bc61788a46996f002c0028ce692f727e44bd42f1949e32dc1784ce7895e32de4bd88a31953282440a4c0b87ee302c1884a559ab628ea525c75b0e1128ce6ad81ee895b197435842f18016001465b41f399e2280a0f7c1d7146e29540f7831503e620a46ea882a83e729545198a4b19f629040f7800b001200140f98a3b065628e417887250e5e1cac5268a4314a6) (ReplayFast.packedGroup 6 0x1ae42c48aba91432284035892f05b13aee3ae86f28e8f20dc55d46b98d720dfc021803110de0b3c1c681130c161d1a69dcd3b10a122a604982f68d730b3c1bf8035006600c435c83cd10f221ec32c86550aea22a235cc6b910ee0dfc4378e330e8e00d40188657008e0114305839304761f22719cef9157532ae3b586f08d730dfc01a80310cb219542ba86b910e222a643787479022011c02286eb0f911ae61db8abb111a0dfc2c4cf1310dd0dfe0218ec71dce3ad435c8ab70e8e2a241bf8ea30b12218c05a8d468b131d1c544837f058a1ae455b83451d8e36542ca8589113f3a1c174437f8e8e2a241bf8eb5008600cc01883cd1d762a346d0860702251d1e1bf8ec70d722adc3a38ab51d6a3b9c54e865b0c42011c0218e330d76218c42f8aa50d3e18143038a91113e32ac4db88a913323c8c751c05d00b60d742f38f049957017402d86af0d62153c0b88a9514fa178c1ae8f04913f2a4455d806100ba016c0198031150a0f341d3831719563c0c50c8a1b143e22a444f88a1133226e449786af0d620b642a7817100d62a5453e85e309b603c424280930b6138ce7738a9d06fe2a4435c8ab71d8e196c3108ea31c66209a751c6210cb63b1c7738a9d15761ae455b8eb506fe2a443a38ab519562a14751839507362a341638837154215d4303881103460e42792c1a70de53c8e74c8a7c9d4732ac5428f2315020c7c1508f251436227c4a989f3083e0f3c43487971d461f62792c8511d471dac7518aa899570e9c18b8f2315020a846554f238e4a1cbc5548aad152a1dac24788511ba62862655ccab152a2ab478ec1d11e33123c2d58d559aaa267a655c723155a2aa40e8876b035a21440f88cab14353a8e7198827105635243918725062a29f454a8a811d32005c4d189171d6138ce2f385df14fa3aac552437f9d6a2aec78e8ee7153a3ad435c8ab71abe2a2443a805f00ba00cc018844f089a0c541ab836106c60f2c5408a7d013a0dfc7198a1886ff0e547638747156a2aec3108851106a20dc3ad876b15622a8455486e70c0a3c8c1bf87569abf21d402f805d07f60d2c22746b99d6a3b9c0218ea31522357c35c8f19151202d46d84f199dce2a7435c8a7d102a280445489991e23196c74c46b99abe3a8c5488747156a3b1c32d862100ba016c043835501f21ae42f28f109abf357c55d8ec71df3190c75fc8371541357e7518a911d6a188440a8a03113e3afc50288a1137624b450088a913323b9c54e8747156a196c0238043154a1a7c76d86b10c0e2a546af8a891dce2a74763865b00c2017402d85ad0b563a64049848514fa179477c80f09abf2aec5428839151a357c1a48a7d1b420e542d680bf05b1357e1fd805f00ba00cc018844f1abe111a75fca85102a280445489991d462a447738a9d1d6a196c02f805d008e010c0198031062a0c747088a890d76218c34f84470c0e357e1e58d7d1abd3a8e78c8a1b113e280c7518dd515093a8e78c8a1b113e280c7738747156a3ad4763865b0c423afc3418aa51db63ae440c8a9514fa17947514ebf9e32286c44f8a031dce3b1c01a80310caa1ae440b8ea386763afc53e80871d453c8e2ba88109e333ad43108abb10722a343a38ab51d8e196c41a883715622a8434186050c0e2a9475c8a7d1e3221441ca83a7150a021c16382eb1e3f06541c84f198eb61dac55486e71ce708ec3ab474795763ad47738ec70c42011c02187470d76218c42f887110f21a7c55b8a910aea18143038e7315120c8c40c8a03113e286c78c8839151a0b1c1c981a310213c6655d8a91006600c454283cd074e3c0e428883510721d6c5588a8d0ea220341c64e738cb63ad43a38871156e21e454886210d762a947738eb914fa010c023869f0c0e218c7398abb006600c41a18f029ce72aec54e80330062205450088a9133239cc781c3cd1b423c52739c2c5061a35f604985ac8e8f2aec75a8ee7153a3b1c32d862100c2017c01980311e062a443a38a891e3e2adc6be871d0e562aa45408f231e32286450f88a9114227444e48e730f6e21a440284050eb60f2477486f3150a069c72f4f239d8e2aec1ca83a7150a0d146ca82c50b2a0b9a6bec06100be209c40385e70bc6177c3cb8a7d152a2a945568171091e1ac46be87149e3f2aec78988151406227c50d8f1907362a3420288688e8f18847638ee7153a3ad47818a911576018402f8f1f156e3c8c40288151406227c50d8f19072a0e9c1cd8835106e2a145468ab115420b1c2ba86070e8e0e42791cf1315753c7e55d8f131e3d3c866cf89b69e3f018402f88070e561ca45568a81152a074418f848f10d21c641e788a29e072aec7818f1d87ea3c5641c8a8c9e073c545448abb00be0174227844d062a0e5478c8a191e0622a455b893706c20d8c5408a7d013a38c278dc1d105f13c66030805f10a220d43ad8f1795621edc4024f03862a3c0a78acabb07f621a4789c7b71b813c465528edb15293c3e02180d301653c3651489f09e170b1c1c64f09879e0e542234f0780ba016c18a831d06522a1453e85cf1e0b021c07c4f039ada287a780c39b15193b9e7738eb49dff34e44dc4efd80ba016c0578efb86a203da77cc59909a93bde3cc87149deb0f3c17a4c958dd63252778cef108493bce1e788689dd701ac77548a5914a26fa778c3cf1ddf1e5c4344c07815e))) (q (q (ReplayFast.packedGroup 6 0x6bc1638b0aa0b7007c26e40b9a0122c9c05c902f16161c9c04990210b4e02dc00f905f17260c7440b8a01145224dc17c81cb03720872109c8751fc902e610990210b4e402405b801f05762e445c580b920be416c5cb90451719416e82d8b8c8427084c7f3505f8bde20b282ec2550715084e5c580b901264024593887510f22e4c5c88b950ed620545018a01143a28a44e389370de6069c10c8d0103962c2c18e82f8817340842d3872f0e5a2e345c880b90426411482d8b96a08b2e4c3cf8815208a409282dcb9320122e5405d876b102a057481289238f2e21ba05cc72f17262e343968b910126402459390210b4e105c1b981e3152e29a47fb8b9710f62e545c4876b102a280c5048a01143a27e451489c713ee24dc37981a71a022c2c18e82f905ee072c0e98217003e02e409e904d124541665c98b890cce415e7498814a0ab072c17c50538eb61c42828c83b171d413e38b904d8f421e8c825c0411a820faa824c86910d614f434e868918fa0abc224844f0776062a810d0211709411e2a98c1d983a0102822c76b1729410e6358d6910dd4106407903f84760e2a81ec53d009d40861679021172940ee163838aa0731cbc416503785762e4281ac8b511fa32740d9807705b540ce0d382d6a0630b3c1c6502d872a10fc816502f838a3402816c2d7034e0862815c86910d61a743498c3d170e21045c75029972a31ac81450259406282450e89f9138e27dc4eb86f30fb21c5c0d39024a0532a6441a8837171e2e1c61e90278d2621ba812c2932047072c10b5021906a20dc5c78b870dd63dca80fc837170d403e242900ea03b0534093818aa03705fc80cc10f02c1405e00f81870bd603da80acb8f106a2e52809c835171d404622c900f8a821352806c72510513c363eb89d19e1a2742805c3b707760242804c3470596401e0ed830aa00b21a4435853d02ba013a801c9f90f2e275c38d50019ca221ba7ffc65b0b593ff633385ac9d273a4c5004ffb9a7227ca7fcc4750e113fde4198b949feb0e4c1c5812b189d3fce18a831d16163fc61db84469b7f2e3440e8a0913f2275c0e58dbf1b4a2e5a6dfcb8d103a281450389bb141227e44eb81cb1b7e369c5c24fef808222fc4554dbf851a0a2c437868917121a4c5c3865b1da2189c5ca478f8f1636fa3c6c78d00761e3a7f6ca9910a220dc41c88350c422e1c5a08b8f1fda043c61e4fed8c32203c7f5c23b0725248e3b587d70fb21bcc2a382450546010445f892292db283c4b64fe990ea3f9e5ca8fe590662e5a7f1c48f102a3a842d84fe18cca1ad47efc51b0b553f7621d842d06153f6e0af84109fb321c44134fd78a9e1e643af87d69fab205c66f87189fa70ba4172813501193f461fc80ab06193f3e5a6839b16c93f3628785689f970c7c7e4c3d105e93f1e3958e789f8b21145d84fc3894a1aba7e0c6f108d22dca7dfc1b90e153ef658b88431609361e6c384ae9f771efc7dcc40710d13ede15887bf100d3ed62eb8d7a9f6706b42348f949f631c743884faf881a21aa7d6c5770c313eae4ca857e9f4f15cc2e6859e98fb013c63e8fa69f5310347d3c69d10d53e964218ba09f4306b47d08ee89f4713bc30d48bf941e22fa7d0cceb05ad3e7e2478d1a9f3b2ed42f18b729a371c5468d86f09f37210c5a44f9990de219c1fa888c93cf283c4f34f978082029c46289eb11bd3e562bf8cfd0de93e4e7ae85aa9147074418c88a30e353e4623484ab19e615fa7c5c76f0de53dfe30588109eb71ca47ad4ef985421f7a773c06100b612142478ee6931f2aec798898f0aea272e41c8a8d1df21ae24c7cabb1eda2ab41bf806100ba00c401a8621153219647bf86e30bda17a453e8a95091e272c5548f8b156a263c38a87970f3e219c55f498f93a6275c50e89f9131e267c2c085af00d601ec04e8a8515123e3e16283451f1b06fc1744f8b955a123c4e58aa900c2017c38e88091b831dfc6e049cb80c2017c234857f131a263c4c98a29143a27e44e8897713961c542578f6f0f2e005c55a8a810e56201a4e4ca0708b227243784f898c1220427c3c2cb0625306e60d898c998f178c6634991940e26427c2ca071391239650388e49edb2aec7b68f83859e3c527c0c87510553db67988abb153a15dc7b64f7f90e63ada7becd5f1d6d25e65038978928325744a04f7b8dce1c227bcc32305ed1d3e3a783929eef010c01881109eeb205466accd509553dce2bb88109ee30b144084f6f8ed6378a7b6c8351aba2ac27b5c2cb10213da63cb87529ecf3a143a94f65859220427b1c3cf05ed3d861e784249ebf1e645584f5d98e2267a7adc06100b6011c7acc4a109b53d5e7a989569e0f2ab43d48ab09d933c1c7648a88998f1c8c6634d919b2216aa663c06100b6331a7aac7dd1ea727e44fb4f51891e153c2554f4f858e20427a6c8151e9707cc2bf4f498cba3b127a3c047006a06547a2c4ed0ead3d0e38e880899eb15cc2de4995932a33d416c4f419a1a15fa79fc09d06423a641ee8ec105ed3cf61cb82d89e770bdc63a82f49187230c0204f39813a3cde24785ae99c3338440a4f359b6a2a42799c09301dd3cc63a38aa09e5f20942274f2d891e3cae2d5899f13f2275c38a4f29813a2a72793c6b7137f27044df4f238d723c0e55d8ef98dd63702773c4d515293b1e167838a8d730b3c408458986fe) (ReplayFast.packedGroup 6 0x2e4c05c8b6f171220545028a07137628244fc89f714062874496854f03c62a5c5228a991a8221bc3cb87d70fba1d7c3b587730ee20a4c5c78b8b187a40bc585831d1e220e5416b82d9036624044d988bb005e18e408d86b69e234104223817b029e17ec2e04d418cb61a4c76d8a1b8c4e2e1a474c8010a1e201a221cfe9172a110c5c280b916de2e347f2886910d61e5c32d8f2c9183027418d82f91d8216c2221cb951fca3fa454c902a87d7024c17c40b983c6105c8048b27094602e418a836117260d7c566835316160fac7f38373152e291453488531dde110c04e881b1412280450589f9145227044eb893711d20be417b8275171a1c5424a84931182050482549499a820102460c0cb018e00740368893915a216e449800288872a648158b8487d73f9c05c831520122c9c1b08b9306a62c2c40b8a01145224dc1af8acd0886027417b82f910b6266420b837310f221ec5c88b9517123c4440b8a01145224dc04e82f705f209d44cc8a0913f227dc5018a1d125a286c0f18e9910a62a5c522865b0cd221bc1f58fed1292284c81a444381720d845c9835f159a402459383531616110c18a885b170a40b40f18b8d11823f9a833d0350546284c4925063940228a449b8a0913f2275c17c871b0126410e24285c49183105c43c887b17222e545c48817141227e44fb8a03143a24b450d8a97148a29a454c8d4d0396074c821885f1fda1dcc3af8b8f187a04f481a8a131182249402082a30a8e1f7281ac77320693fb654b8a451fd9410e54c904320b30a4411c90129a9b353440b502d9fce40a63cb90289e23105c54b8a6910a621e45c890631719216e05c831506c22e4c8048b2706a62c2c40b8a011452266449b8a0913f227dc5018a1d14360d7c56681e320b2027417c82f704ea216c7f38417152e291443c887b1e222e445ca8b8910be1dac7f6c7d90fae3fb42a683af075a2256151802f112a249242dc09d0f2e3c445cb885b205a16c2788cf1110dd416682c9065972221e47f34d2f9a5e0e2a830c02f08da22dc4b4c9ff12d141665c280b91fce413e18a83611726402459383531616205c5008a29126e28244fc89f71406287450d841703c62a5c522887b172a2e243b590290f2e217c7f687d90fae0ebc1d6854d207b00bc45a8a13124a0a8c812c26f04da0bd2811c239071540863cb87d8a02f0e541c55005a00a2e32805c98912cf284c4b3500590a62a5c534879710da196c2d685ab014a1c4c82682f4817302e4810900505260aec1578b91202e2e348048b271532402c7fb8b9710d221ac347903ca02f02e480b5005a0122c9c8109005159a027405c8449089e0e541db816316160c6c80b8b931036280c5008a0b143a28a44e0892d126e23a416b82f9204a069c81150178e5e20a2802c0b920122c9c810904f05260aec1578b91105e401480b8b8d20172e4c5c48815140228a44cc8a0913f2275c4fb8a97148a29a48058b971b4a36ac24a849318ea4162805ca97148a29a4434886b0f2e196c3ee87170e2a151c2498c750b59401605c882f003e408454c8093200a2e5c82c85eb030e03e4805844a905f1cbc2f7882ea09f007c05c9009164e408420b8373152e29a42248395076e2c2c4e38b93063a20545018a09140228744fc8a29125a275c49b82d7034e088410b872d03962e345c882f91b4a0bd4052904e938f1cbc82f444582520242109c01f01dd02e67f39009164e408405c8213138e2e2c21f8fe91726169c40a8a0b138223a45008a29133224dc50489f913ae27dc5018a1d125a40bc585831d05762e442228293082e0dcc54b8a4514d2214c43d8b951712418456685f5013a0be417b827520ca40940b6816707d625244a68a13136622d44638c9d00821f6428f87dea0cb214c3938373152e29a45c690630fba1c542a0848509b5418e8268713029616c2830cb0b0e4e007c077806b05b6069c10e9045833a066c1c549c784260aec5c882af05263fa45c98815138e3f9a713c01f0bde03da4e3ca0913f227dc54c8b950ed61f643cb886f18b2407a109d009164e40844e38727205e2c2c71383950882084a816c7131719389e8048b27138e40bc585872720422a5c5228a99088e058c7f48b93063a20545018a011416287451489c1125a24dc47490250442087c0d381c303960b5c16d82f9024202740518acd0102060446a803d13fe13c445b802f075a2e524e3d009164e40845c589c71c4e0e541db84411616084e5ca821317263fcc40a8a0314022874514892d126e0b5c81681a70396088417c801f013a2b32713cb8b20122c9c81084a3088e058c7f48b93102a282c4e088e9204a3f9c43c8b911c4e2e324e3d009164e40842518a97148a2a64397872d171a2e4c5c888151406280450e8a29138e286c4968999208a0e541db83bb08820ee45858b951fe600f43b582d905ae13c43788851035e048c01788b9116e27ac4ff88d712d211b400084931c460202822d009164e40843978b93102a282c4e088e90e5a2e445c684a3088e058c8128e27208a2e5a713c44702c621ec5ca8e271711409600a801f159a027419480ca9c4f280c50e89c70ed61bcc0d386f1140a281c4dd8a0913f2275c4fb8a97148a2a6410b902503961e5c713871910de1f7c249865b0a9a1ac423686390c4e25a45c389ff18b222dc142802f0716)) (q (ReplayFast.packedGroup 6 0x2b941908ac0a0d30cdc18f8ac4a0cf1d7c3b58bcaa0cb2b4404e8b2aa0c7068482cc4ed0eb128a62d081370b35287602380430d3d283e1bf8649141d285e41b8a1590722d12509c751134a1e52508c1950e1d283e302864b134a00f2503c8b3027e110a4ffc57509d2181423e859a93f30cac4f5c1ad05ad27061e8831f083d26ce2f189a78e4620b24d2c75104b21d624d0c171066e109a4c1c3d1063e074417a89639af2107a4b0c31f03a207dc74c801a929f06ac379401b80a6006a00cc05300310076029801c8037003400d4019801a006200ec00d003900be4a7802e8007253c0014929929e24a2481c94f120522c64a788b0808326cc02048b993d622e244dc9eb113522664f58898912f27fc44b48ff93fe23fa46ec9ff11b923564ff88d4915f27fc45748479426211a4afca13134d257650989829237284c48d48fd942623f2469ca1311a524665078918920b283c48248d9941e2362034ca0700d1094650e8250928728744d24921943a250a463ca29118d22f651488bc918b257446248eb92ba23aa465c9c11195247e4e089a088af27e422b48479422211a467ca17108d233650a884688af258422b48cb92c6115a463c95f08ad09ee490827a84a3247c1284069919a01a2462c8cf00d122f646580688083231c02048b9918a0102017c8bd005d22de45b802e913722e401740039136000a44cc8990005225e44b8002a09b1e7c8264eb1863e3ac263ac00f18e9304e0088c12925b1b9c4964f4783323d1a7adc5e31eb538a61968e28860f0b341834c0b80be302a827c7991a3d20be1b2882ea0971c944ee4e2786ca389a7e8c3491fa1384618a8e108153003c05442a780ae0a9a152c057054905ce02a817282eb01540ba4081800e0202151c057054506c600481b0836700240d940a7801e029a0eac01103a9125e00984968933004c24c446f801611ba236c00b08d9154602c85508037001400d4019800a00622aac0590aa9154e02c8552803b001400e407f800e01fa824c7231db140de1ab8d00a05f0d4c8174fcd80c23f3277ec5db1df915be030856e8ae301842b8456980c215a22b6c0610ad915ae030856a857f017c15f42bd80be0af2161c05f0585062602e8188831f01740c7419180ba0642135c24104d5062e02e818a8583017c160418d80ba063280ec05d203940d628284eea05b1c94416500982e20cb42105005827219647f6c03b07993fa600f80f69e2313ac3ab4dc58dc21b6c0c385f69a8313ac3a84c9d900214c44044c7d803e136a61ec4eb0a7d28162bb85bc817302e41fa8fe693ef0c6c63149dd86c220a24ebc01f01f124be503892e933328744ee4937824e112a496c7850ea2141438448bf82b20e3245ac7810f0600f2221c8bf008102e67fb8b971a82110c5c980b916de26641af8353159a2c2c6ef8a091dde27e44eb88b5171235a461e48b588862e4c05c8b6f172e26641af8acd06a62c2c8048b271bbe28045148937141227e44eb89f71406287449683151a823bbc54c81e3116a2e445028c3d9fd22e12502c86b1f761a6c63e48b5959a105c54b8a450a9e1f5c3ee8249204a0a8c4928a13116a2e546df8c9c933335048048b2708862e4c05c903516160c7440b8a031412280450e89f9145224b44fb8937133228145c48d69170a371414982af056a40dc6b48b85082e3c443ee87d90a822e543ad8a990ed61d7c5c58b8f1fda05fc0278c3d0d1a21b27f6c6e708960e541dd82d7007a069c8258c3d0d1e1b84288870e9e230dcc8024dc5953211242278395030e0b5c5668023034e027482a82169ad31a244354a0588862e4c8048b27206a2c2c18e8817140a281c4dd8a0913f2275c6a080b916de2a645ca8dc50eb63c445c882bb089e058c6b48b851fda21b4402865b0a821ad26b4c2bb089e41240bd886b1f7635a2788c0b916de110c5c99009164e35048168b951b8a1d6c81a8b0b063a205c5018a1d125a0e5416b81a707722a641dd803d0d4a28244fc89d71e221dac3af8b8517162e3c7f6904b8dce1d44282870ea05b112422582930576058c8168b909b8b02e45b7844317264024593903516160c7440b8a05140e26ec50489f913ee35046e28b91106a2e3c820c7b710d137162a78e590fae0a4c3cb844f10da058c6e2503588862e4c6a080b916de2a641db8c150892112c0a6829305760abc0b18b91009e40b45c4868d10d540b62a78815141228144fc8a0713ee26ec3ee86b520571e5c32d886c9a8335048324471896212cc2298470a05309e413b82f49a833fdc6a04dbf80ee0ebc16c4d4188862e4c05c8b6f1b7e0d7c5669009164e0d4c5858ddf140228a44cc8937140a281c4dd8315082e0dcc54b8a69172e21ec5c4854f1a822e1404e82f705f209d481486690cca412a814c6b50b62059c245904a9a8302e45b7887b1712153c6df835f088617ec5ca8b93159a402459383531616377c50489f913ee280c50e892d062a105c0f18a97148a413c8148d410fba1f5c1248b8d20c6074c8334dbf9b7e2e5245dc02f136622ea6dfcdbf1fc93fce407838c9b7f110c5c980b916de21ec5ca8b89102a28244fc89d71e222e146df8fed8f2e3fa668f8b8c9b7f40245938443172602e45b78815140a281c4dd854f153221bc32d8edb0d6a189c0b18b8718b20abc7f98dbf20b13c468048b270886) (q (ReplayFast.packedGroup 6 0x21d4891524990f635a2923c6331d3549160aa80b2a4871494920c14b181d48fe17b827505f1121e24385aea47b01b416c518590fe461291dc7272473007c26c5237902e2fb291ac5c3246714e424e52318bbe332a917c4590b3548b60358cb0a4570ae44024c7780f6377c63b82d8a45301d444b52278196489647589a2a447220466552218ed61f5a88cc349223136ce1968db2a43f12d423e521d8aea190c2cf521b8dbe1b94297856a9d7706b475d52199102450e2f49142a42f3d4c3eb5215835a07d28e5c0592395484e8a881ad154d483e23284aa86ff483c02e806106fe1b92908c5730b3d483e02e80610dc54836009800f0b5d482e22192099156006a903c02f1315481616d8c311165480e1cb9100a4031774321857522f9468616691a0a3ff09c413b81f6a3fb11dc38451fb866e47e60b88424a3ef15dc2ec9108a3eb1dbc3ec51b9a3721d4a8f9c50508f947c686e85a2a3df123c25551ed915e22da8f5c42723d3229c4e151c9a39212aa8f3c6af02861ada8f2c54d09fe1f5a8f1c1a7228d478624385aaa3bf05bc09186b0a3bb01ac2d151db8ae6172c2cd51d98bde269a8ebc92705461f728eac70b0e1e1c8c23d51d3866236ca8e8cda905b1473e2b985750ce147363b887d6a397015c3ee50b980b242e28e4cd9f12e9443e527910ea2b30cb48ac4efb815e176c77d51c78a9e1f72877c39721dd4716296856ca387423430e51c18bc645f28dfcfa721ba35928d3d1a70c2d46f63bf8708a37706543ab51b9832a1c2a8dbc635236b01f42c051b3872e40228d8c54f1da2047c35a51af8a961d843eb51ad859a35728d5c1d1177946a600b84aea34f056430e51a582e622e447c51a38d6a13e435851a183be0c2a86ec1290115299e009800d21ba299a8cfd121181d383e299849c873f0e7c707519d83d21c6a8cdc019096146662bb9108a32f1ddc4a74c2783a2309a8cac5030ad1464e1cd817108414646542804e943718cc50d41458ae61682033c14500ce04128c7c48f17b946360a381410195462e0a58665181d26a631f889b135132c665882d8a31324c44bd84aaa20718dc88148d991b2029a8c3c0630b59461638e8cd2a307150c35a5181815e45fe166830c83af001c00281d7019145f623b859aa2f724c46a281f0a2f3458c1b99078a2ef0504358517582e63f828b9c5770bb644228b8c5270b55459e2219167181d45be24284aaa2db110c60791211d3615fc2358463116601cc42d516b88d23d328b4c443181e448474d807900de459e459845f10b5459661b8bc0a2c720fc5f85161a2423792682c9331afe340c498897b00f6005c2348c611a0a29528afc443181e230c44b88b32242117a8aec62122b711647a65159872e44f28abc5ef228545564ca858083cf079c38c515389d61d628a8c05300ae07e28a7c27104ee07c28a5c819140633c48a5514d8886303c459912108d6161a8a5c4431186303c459912108be225c8a4c0751d35117e22f857e81530bdc81488dd0151451e22c870e9dfb2a2453e8efd153945162348586a2871c8c413512386c6448a8a0c5d709b944fe3ec87d7052e42e289ec07b2012364c16c513b8dd608c43a95139872e44de0b48420a26b01f416c513382a61132898c01703ed44be37387870e1d44b600b84b2a2571ea45ed51298eda15343eb51278102235446151258a6a40d2891c5db1055448631a86311871348e69189f8a23f33dc2c3511d80f633e46f2511b8c62440a88cc0af01e5445e0498c9aa22b1dec01789e4a227431440b51118b9a209a887caab14e230ea886c1ad1dd736146c686f51dd60b6a885c5730b9e442605785c0a20f073c60851058c4a440e2a486aea2030a8420f50ff815e0c3287ec1a905ad43ee15089a0a1f30a843ee50f797be153c5bd50ed8e3a43b42a78bd6a1eb372c2bf50f38a8630ea878c71d0e1543be150832b083d43b63918b78a1d70d8c41850e991a20202873cb8321cb0a8472c50e38666205a870c5e721bf0d4441550d58bce435286ec54f0961436e02c80550d692a86550804ea1b30a844c150d788de000e001896aa1ab0d8c41550d386a220a2868c769129d237646e88c2a19f18c4866c46b0afd432e50490c983a2352a863cb870cba2e12862d0c506720cbc57150c595d20ccc58350c3902e4306860832706662c0a860cae3063a2b924fcc39713f119c686090c3175619c45cd50c38cc2199c5cc50c1978e2ea432e8bb8a17f08b43aa50bd8a5e14e426d50bb84763fd285cc54d0a8e30ea85bc835174142d626184c9100542ce04483c305cd42c604e85b0a15f42bc572833d158942be1948327158142b65998765165d42ae19e801703f142a65e386271771429e0a9818aa14b1e3c01e84790e1d428e144828d0349428611d88b50ea5427e45a8750a13b20e441a8b4ca1372b6c56b8fd715954266297856ea12f2b6c77c8ac0a12b14e42505093906e424641a8bb0a117422c847cbe50eca2f4a846c1590221422e3788bd2a1131d943785067a0ce2f7c3b28bcca10f153c00b84b0a10b2c045ee8e431675420e02487caa10314f43e5907f80921a8a83ec6eb1ec941ee3f187ef0ea141e641c907790662d5283ac15d016941ce2d690719d820be2837c15d017530de61b8bbea0db0b24408819905c941ae16482e6804b016c0125069a0d2) (ReplayFast.packedGroup 6 0x367c5048c711a8a280c6c285a702e202f42bd86a51026296c0288045008628d402385a30b3601ac2fc80c7019a128c04d809727ee2a8432e85ab1fc23ae49fc84fd0c5211b44b2896b12da22c424c93c300394fde22c859b0b4605c440c8a0b1afe01ac06380970b4e204c05e86a50bf2128c5008d9f0af6296c51a93f70cb63ae427e93f9000611b29fcc4530b554fde6b280bd0b4637bc83e90dca7eb011402180470aea16ac32e8aa0a75f01ec0b893af019a4584456801ca7e7018402e8e8ca7e304e4096838ea7df203c2d190d5011549be18c926ea5434a842c053ed863a02746df8e9905ee48fc98882f924861c4c8f24c1f983e413a9f5c51308f94fa63cc8f2c9c3b123c70e8ef6a7cf179404553e59b0a1bc29f1d12911654f862f280f0a7bf141427653dd84ba0b02963c33b258d4f6e0958110a7b304bc22653d78266062a9eac31d1a25490628e92409e7f199c79f53d38cee0f8442e53d18cce1aba9e7c3a710a130ae235846318554f360c486e0a79332f424984e311954f0e9e093c3229e4f229e5c5af0a4a16b29e4d107181e07c41248c38a29f073c8a78716a78f026c2d68143018d37d62d68df5018d4f160f580c8a7871bcc9e0c1ab18594efe0d682daa77b0d1c18853bb813a031a9dcc729276f17a44134cff80f633fa9dac72b106148c64409230a7671b1c26a53b1875a344a6f9c155016933fe2348cff1be54ebe1d181af05bd4eb624793ab8cba16aa9d4c7e510cd4e9e1d38d12929325241f653a5813619cc2d653a38d064cc29d0c29b035607c29cfcf531d1d4e2600b9388a73b0f3c435539b99d63ba29ccc0b106254e5e1d7807705bd4e562479310a727112c22387fb11094e463198f94a71f117437a538d82e2031a9c5c8491e994e2624484aea70f177c439882aa70b0e9c8048cfb12a94e0e32e85aca70318cc2bf537f89d61ee43a8537d8c2e14f43a8537b8f821a5c437537985020b029bbc86f0fc621aa9bac0af1b454dce05785d519a14dc6202886ea6df0c4c1a480b4a6db27443ee536b891e35529b4cd3912a54d9e43c93669e673ccc2d7536787f621a29b2c90703a94d8e13a9362985330a40ea536384da107a9b0c34106154d7e6118c5ea6bb146c2aa535b99e231829acc1711d721adc28e8552a6af36147b7535588b630b29a9c48f0aa537d60b18df4a6a30f3c210534f8c5a16029a6c2a1238d43f61d190fca697101c1c5534987460b5c9a3c245083d4d1603a88c4a6870e940b7932ea6831edc44641458b9e051299fc23907254cf68f68018a67722dc99cc8ff03654cde1478412a66b0e9c20f4e17862e385a999c1a9185944d61d29134a66321dc433532f903235d4210532d82c603c2995c81b26533a846ec4e07862e0f4470353278cb6219a63bc3a718ed4c9632e8e98a6470e9c03d863322a9460e33291829c5701ec93d82d9125624cc6cf8d7f1c554c863958366932b01ec4ca8de4a63f20ac413872506cd4c763b588509a0b01ec682531b83a2123c4605319984626da98bc87f0e5220c298ac57d09554c4e04c82f6a6232064987cea10b5d4c362ba85a287670ecc985c89b128d4c2663a85ac88ab1154270530792820be2982c4310dbd4c0e24a8714a2ef19a48bb5301814a16b297fcc2305f14bf644d894707614bee34c8616a5f30ffc43d868f10d54bde03d924e887f10fc10b52f583a20c9c6a652f38b9e02ca978c283057d4bbe1e792ed8cb621ba6dcc33518ed1e963d28db8a5d7109408e841ea5d30a6481487dca5cf13dc27c857ea5cb4b8c210811f02361602971c12502421602970c5d90b814b7e14c90290fb14b761fa887b25b71a0c43552d983ba0fdc18852d780ea0b6296ac2390ea54b4e1ee82f4a5a315f416d52cf85b61bbc2c352cd828230ea965c1ad1cd54b260af8159071d3ffe6cf8ffea58f05c421089551aee256a962c8811b1d4b0e4be89589a0b06b468282daa4a30a840e892510e2d4b061b2882aa57f0a840f852bd83a207c295dc0b32573012c24e52b7874e3b324f5c3a713d54ad6370881f0db94ace2478e4293830a844e04e61835a0a847308955083d4ac63ad8fa0a55f03e407a92ad829e063287ac46921ea3b42955c1711ae63792954c171254f0e9c35b8eff10a14a961fa887510d54a8e67b857ea543314c0d7807d253f11ac2318c2ca53b14d430e529ba3d2108294cc19103121b0c0a8886aa52f054c0c652958eee4a4e1d48850a42317249085291835e1bca947c7870f0a00f2946c08705cd4a2e01c80370f2535566aa85aea5131074258528783a2027424780171c46267c4d18d4511d625040fb80cb08360bea942c72909b94a0e29684a09823124c24a8c10a503188c6f2527f99e2160a93ac26124e949f641a8be4a4f701ec4ca8582a4f31994858527799da0b5a93ac12b079949ce17b8c5798ae24e2938c38d04ae0e4a937cee91f4207444e283a71946308c38b82f905ea051c826526d87364362935c7d724d3336c40b427384e6089a933c1c50e1549960d68e60a45f202c91786f0a4c73a3c930cd8513e505ae1d5816b084d497e17b923f07b6110a92ec1530311496e202838aa4b307143c3878505ca0ba409a803ca4af20e461f8b46a4ab103405a5253868a0c2a921c0131872490a928c9d10fb1493e1d0862d22a949361aa8d00a497))))) (q (q (q (ReplayFast.packedGroup 6 0xe541cd903f15191d1e2e785c086ff3ad455d805d1c6601843a38a9906fe2a542ee94770db90dfe55d837f1e293c1e08f84209cef01ac16c8087150939be0228043008e15d4a37437f86fe3acc55f8873156e3db440a8a0918e239bc7918ab106fe3c1c55f88771cee2ad2783cf231e0d52e64f388b29e471d1c54c87971e46011c01a857509da3252a5bcf031021376e0a58c1286ff1d1c54c837f0b922a74030805d1c661b842ef8ab70bba2a5432d8dda9c671d1c7198a98a96b0fbc7f8474795761d1c75b54b3914e109aa57c63b08ca15faa39d34918754fce02e805b0062024407c4f3586a220b23a3c74715593cc619182fa9b830a649fd48c98ee60a7c3ec474791922aec3a38f6d10e62adc43b8ab500ba3704310806128e61b742f58a95102a28046cf8a0918e218b442986a5091e37642d781490e2a296c02891710f4652b2780c3cf1e0135662028d589b833cc46e08aac9e6323244398f4d156d37064648873156e1d1c22c8dc11eda20545008d9f140633c402e805b1dce16042d7806b012603c26e0c8c910e62adc3a38a5b00ba016c0288a350baa17ac40a8a9d152a280c5048a01091e116c6788c711b3e16ac2d7858101260524031806b01de32f438c910718262a041a68a8891931d1c05e8abb14b6017402d8051146a0dfc7b685ed0bd62adc54a8f3111922ad47a6881508b211a422d8a03141228045548cf11ea625ec6388c231b3e16040358aad091e37642d7865b0126052403194b101de2a246e087970e360744609888f0a8a22ac8cd4dc1862a2ad432d94b115122ab47818a5b00a228d443683cf1b821d6c28e8f3a9b831c24387820b0e7123265568f310e8e0dfc2f58a95157623246e04f319576018402e862128e61b826e0c05f00c220143ad8d891b822aa2464c74706fe17ac54a8f6d091e17b455b806100ba016c3cb8f2b0e2a196c4e989d918e21b84678891f141218842d7881b0b02024c18a806b01dd1d1e7598abf0e8e29f44648f31156e256c79a88189e633acc55f8747157601140218047131e4fcca3748c98e8e018402e94af0cb61b844c78abb0e8e3acc55f94af0cb63cc4a588a891eda29f45008d9f0bfa308c3528ab706522322a57ca011b3e3acc55f87471eda29f455d8e99151252bca58c86b080a3c52a57ceb3157e51dc55d4dd3891e374c4ba54ad913a26d433c4f01883e101478054ab813619dc2d651718a5245c274fc08d18ef06fc17548c994b6014446447479eda29f455d86a514b601440228043008e1d1c550883310722afc546868310f621cc5488ab70676256c63b8a0914022a146388c231b3e0b1c74f94ab1512232604e8e99247e318c9e5814b10b3232442c54ab8b4e010c4378797155a1c5c0e580b506253a7e1e784051d3d354e00b83371aa552a622c87089497116452554a78c5a15fa7bbcf030c3220441638f76a94b0e9c6dc54a3859e3ddaa50c2c71e29527e04682ea8a3b147429487d6a93b0074066549b8542109aa4cc07b14f9525e6118c62a92b3dcc55054938fa6108aa48c249083d523e18982030619523640a8c790de9522e3568426a91331c4504895a9c1b116423b8e0ca90f205455b4d519aa21602a42c7650de5520e1d082d8a9031dac55a547f875e344aa3ecc79245d4ca69948814a8f73c4c4025479874e0b62a3bc0450086011c341946ea8eb046c903d2070aa551ce0228043008e18cc3168aa50d062a82a38c0450086011c34986891542189c552546f906e2a82a36c76b1bc151ae45390faa8d3208c40f8220a8cf153c23487d724c21bc2a32c6331b113c5e030805f0eb61d9478b54638f6e2ac2a30c9bf1da1517e1d382d69bd7017c02e8dea9dab2ab43e7835706b60d145488a810e6a2a2474789d11da9517618c8fa0a8b736144cd5459889e0fd41e5545780ba016c02194528f4f0fa43d3885ca8ab0d7c07b5453817603daa28cd9f1bb1513e043859e9fe3017c02e8ff0a89b0fbca2581291829512e19f82e69acf06b46b389f8a8931caca23c34f105151165008c2305f2028c17a8147141231c438b90291821216642c86788ef320d469c8cf10c6615fc629807d0ef22142a1ec2e905ca04d4a1e5443858e0b94a20c3bd077e00f2a1fc2c90dd20ba4172870b0e1a04d4289943d84ca00f2a1dc89d13dd3136375874304c631347fa543986b60d740104cdb8542205c66d87d8a86b15cca1a54378dd21c3aa1ac5cd0b3550ce4198b3aa863145409c803ca85f0b1c946542d824e044aa15c5670bba1b6a726c7751c995086a1094298d3a509e1ff886aa84b0ff44345423924e0a8aa10ca89009d48463219210a83f2dac5a98fc9167150762b388830dc91bde00580090ded27966c68d3919e20cbc1d393cf18a620d4689938b226a1de61268c2b09fe00bc4f28778a837205c63c8e2ca8330224089529d8aea4a746b2541780fa503c6e58580a82b29f40275413862e0bd2a08c54d0c624f42a07c16f0c6a1ac2a06c80f06160c3c0ad80b4a507137494184d8a81704d404554098f322c5aa03c86b20ea0c4aa01d40305ea0bdc0e8809d15ad50165718b1516062c6458390d91609500e62f8b9ea80313246674e5d93a627546c289f50de211a454c93871cb94ffe02f805b04364ff64128216a7f70a7c61d53b1835e4ec29fbc4591032282c4df8d7f1402) (ReplayFast.packedGroup 6 0x201c3db8c0a87632a641bf8aa50c66162455a8eb3157e014451a8ab7102a280c5058cf1137e0ec43bb87751e2e21e45488947187226246309358928f0cec2c6c0791d350ec61bf8aa5102a282c4df8a031a7233c4319858900a228d4a3286f30de22144235824b107216046f280791872226c4c4894726b20ec22c4caad15761dac37884591ac6069c1bf8aa50f9e3c0c030805b1b5e1624548888d131e16344088983150236d42cd8a9928ca2a5439784dc9b6b017c02d9468930706b41508a85058a0b1c5448a8d0736260a2c6cabb06fe1dac6b186f11b5e1f3c2c4888d1b6a011c250837f155a2aec3b58d630de236bc3e78589111a36d454e898f152211640d380bd00c2016c0228043008e16348c88ee915024ffc0e58e2f1cae135c5448a95013a4daa717c459103e1cbc7738a950e3211a44ec8e2f1531163640780bd00be016c2c68a8106b6088410b881f03963b9c38c8fd313b238be48f93f48b1b0dfc5528171017a018402d82a1066e1634410834509ae2a249438a948b1b203c17282e9072a109c7e989550b1a267477393f49b6b263c22c81a7017a0dfc552806100b638bca1a8a9928ca2a5426e88210e5e2a040d68a8505923f4a2c4cdaf15761dac3788d631d662afc78180450086011c43a8ab7102a280c69c8db510a220dc41c839504962a8454683f50b12397434985770c32528c4084e5d80ba017c7598abf07ea111c5568ab7102a28046cf8c2314123d4c5018d8d08b21f3c376806100b62a74a788e5d15021ccc0d684d7150a2a54a5a848f1c462a2272ec37f154a01440228043146a011c1a994e523224fb45444db59b5e3acc55f8875156e2aec3b586f108b20dfc55280bd008a010c02386210c6618dc3138a99154215d42cd85a300d636d42fc84a322c22a149fb80b5065236c45444db580621a4c7bb808a9b5f2aec3b586f108b20dfc5528eb3157e011402180471b5e2adc40a8a031a7239749f78a911b6a490c31086330c4e2a6455085750b4601ac9fb86931eed4fde1bf8aa5102a282c6bf8a011b3e02f40218a9d016a36c4544809d018e1aa474c52438ed63acc9218abea7df36bc55b837f154a2aec40a8a0d114e282c4df8a01184628247a98a031a721dac3788d631d662afc52d8051146a05c419d8e2127de2a549fb8eb9263a1adc32d851d075652c454492df21721534459814924bd4fde19d845906fe2a940228043008e1884319862715322a848ed857527ee2a729f7c37f154a205450589bf0ed63acc55f854f264e49aa72ec37f154a2aec40a8a031b1a34e43b586f1008a010c0239191066a4ec472e93cf0c6e458422e8e349cbb011c022804323222aec5568815140634e46c683351b7e1dac77493b114123d4c3788eb3157e2a4472e916109fa490e41c8851151a0e546f5516195762ab440a8a031b1a0cd46df93b1141231c43b586f100a228d4017896b22c2527438a845308d9458655d876b155a3ba41bf8aa5102a280c6c683351b7e28d402893b1187222b400e802f12d622cc4828a0b1afe282463886f114b61e8c3d0844322c2059c23680cb08a6026476ac1d50e3139763b5837f154a014451a8e4d0a9e396461c926b124a38ee3d182a29b5f2ab455d876b0de211646b181a706fe02f47818045008600c4023898f1b5e464477481af15024ffc0e594e1105220ac3978e2f152a17cc54e8e4d08ba123c38c89d313b2363448f93f51c6a20449f78a909c6b296c0288a35065a0e9c91e8dbf185936be7598abf155a2aec3b586f108b2358c0d3837f154a1bb4030805b29e62a440b88e5d15020a848cb8daf068a2a240e89243152a38d426e84d51daa12143cb871910d2276c1e788a723f538d622c8aad00c2016c7178825153a135c04e84851aa936be3e780bd0dda0dfc552882910561cd42f18a991c7611ac2318633072a38d42c08daf263939767598abf06fe2a9402f805b06b6085c414882b03961cbc7178a95153a153c247871913b239744df93278f2e4c9c35a54f3834e40dc78a54e1869e53ca9ffc6ed00be016c018803504364ffc3978a9508d22a6404594e0a9e72a2422c8aad00c2016c02381cb0406209c7178a9d0942027426b8d55091e2a52a4ecaad06fe2a9440a8a0918e21c5c7a98de30fae1f642a3826d22c30dfc5528815140601ec5058d7f19e2296c0288a351dd21bcc0d7916122d222b40b3949ca9e3011c25054ef879e0bea921c37f154a05c42a78051146a0cdc00b82a129ae07dc48a8d45122235fc4be895713ea033489684b1134247ec3ef87dd0242119c1278279248553b671086f2a7eb0dfc552857327ea2a72a75d43b0f6934261fd8d08a9d31d743ec54e78eba39b2a72c05f00ba0d1c1f784469e13017c02e805b01ee03e40498e771e120bdaa5ac33f2969538e0d38e6ca9c311f42d254dfa1aa363c04554dd9996448c05954dba8ca2a52a6cc8230619535e00b833702e20a842a786b5137626f448889791ea607e489686ef1cb153566c682dea6a7296c028889d13164d4c2d554d388d63d32a68c4a90199533e124824f084d533628084fb0d6d532e0d6948ca9930cb499154c786a202d2a62cf03008a010c023883d1022530e2ba8aa0a9830b1492954bf85963dcaa5ec6f3072a069c17254bb8672205aa3bc76f11653c8e18f81d10e2e276c4a092d29c67)) (q (ReplayFast.packedGroup 6 0xc541b283a715024e6c73b4f7795760ec47848047008a010c7ad91911b6a0a9453e837f154a2a649f9863306c60d945488a811cc74f3c0d68e629e1336d41d882a514fa0dfc55285e71e113d6e55d8db507620a9453e837f154a3a8c6a48f09953217bca6d4ec98bde1cd26dacec91b6a2aea764c3b11d662afc4389481157539762ed80ba9c9f3e0c55d4e3383361d4a1dad30b0769124624887149a17017402d80430b3e397407843b19a160a9453e837f14b601440228043008e2aec1d887cf0ed6223471991911c9e0d7c1a48a81151220e49378aac9c9f011c02280431c664644685837f07621f3c4468abb0ed62adc1528a7d1d662afc3768aa500c2017c02e805b1d7a0fd42238395290e280c5008d851a72363461188510de618cc0d381ad0de22a6454084590442393c39894f10bca1352727c2a514fa46042e78a891d923c22719cd0b06fe0ec43e7888d15760a9453e8eb3157e0d5478a83f51fe138be2f2859e9be301ac17643b1956a2aec6858839151a0ec43f187ef1e0620d4558858984761d4a1d8c3b11d662afc030805f0eb61d94a31880287632adc7598abf1a1621e45488815140634e441c8a8d07622a2416584051e2e20d44288e3315610ec655b8eb3157e342c43c8a91102a280c6c68d391b0a0a9453e837f154a0c8c6f888510c4218cc1d886f1153211642c44e1181460be26f8ceb3157e342c43c8a91156e0c8c40a8a03074e2a146f88e4f150137c66c282a514fa017c02d83591e4a0882685cab71d662afc55d8d0b1c5e2a447088a81067220747088a8106720a9453e8df106862a24727ce4f15593c5e7818ea187622042727c1d11faa12140e88a0118463acc55f8a5b00a201140218a35008e20dca2282f915422a740498e378aee335a6f8c839151a0b1c7598abf1402308c5048c711c222a0419c8a5b00a201140218a35008e20dc5508e3715122ab40e887171faa0bd43cb83cf10da51146f84e379d662afc202830b10d2072c7274e119b6a0a9453e83591c6e0c8c5448815141231c441c8a8d29c6384271bc81d140628245008d8518e2308c41c8a8d054a29f41ac837f154a36d402f805d00b61bcc0d382170396384454482f9012603bc0358087248e2a62708c05b00be085c0e58eb3157e10145568e5110d1342e1bf8aa5157636d41528a7d1d662afc0288045008628d402391911c22342c54883a7102a280c5008d851a7236346cf86f3279e06bc31086330c6e18e41d8802f11361bc416c8a9912d6235c22c806b0102167400080630b9e11b471b8a9c9a173acc55f8047008a010c8c88e1115760a9453e8ebf06be2a047508d0a9d7f017c02e8033006251642284ea19b0a36d47744e5d8ae602ea72bccf10afd233645d88cc9c6b20547509382943b0d642f2808713ad162673b85a2854b28741ca858915763acc55f837f154a0a946328a09102a2adc4c789cd137e1bb47818045008600cc0238035106a20dc41c884d15622a845468deb152205c41d386b1150a196ca508d351eee1e5411d8e730c2a0e4250ec589157636d41528c6514423c0c0228043008e21441d88839151a204416382cb23222a2418d8a1c9b6b3acc55f876b1e2e2ad250ec047008a010c8c88a1d1d662afc1bf8aa5155a0a946328a091576205455b898f0b12273c4538935138a296c0288a351bd62a440b883a726464024213923d05b22a641e7826f07b601ac7d38869153a1e5c6088c18943b011c022804323223acc55f8aad054a31945048abb102a2adc2c48a5b00be0174028803300620f341e588351abe0dcc1fa8ab11512113c43487b706c22ad454089838ed649ba2c4c2a518ca288450489cf126a3acc55f86ed06fe2a9402280430066011c01a8abb102a2adc4c7887110ea2ad43ca8a910ed616248c8832d074e4f3c7d0932307620b5c16c8a811532069c0358db50b3d162643a8a9110722a3478194a110220ec441a8851156208ec71988610ea50ec61bf8aa5008a010c02386330c4e530c54c42a59d662afc2c48ab507622aec152898310e221e455b8a911cda1d945588a1d1c6a41f45424e3595220cec9d38aba93072aec7598abf1e2e1bca152cabb0b122ad47598abf14b601440228043146a011c1528a9110f23c5c4c186f11c6a46440d681af15021cac3968ab7152a205419a8e4d08ba280c6c68dbf107222cc546888f1bd60e5491e4e3595763acc55f82a51522162455a88791c5f3c541db8dea9bdf110c6b6c49524f10a967598abf0b122ad41d88abb1bde28741bf8aa502e23c0c0288045008628d40238e2f102252848c881ad035e0cb41d38ebf1cae188431b8639187224941528955125e38d4a51861928e2196c4ce8a9d1ada2adc8f08f5b1529395e1d3837f154a1edc9e78a23144a26fc4538421079e21bc32d86b0943b0dfc55280450086011c2b98575153a2874550865d1a6a189c75c8ab69c5f162455a8eb3157e37bc3db83b11e06011c01a875b0ea238bc54284ed1e0615d47b24e2f8b122ad47598abf15763c5c4388ab706fe2a9440a8a0d114e280c6c6833b0eea1ddc0b88051146a06b41d38dbf1c5d0a96210842704de0a92717c421084e30e41378925054937a63db88791b5f0fd44344c0b894213521d8ca990b122ad47598abf15760ec44388f1713061ca46f449839d662afc376806100be) (q (ReplayFast.packedGroup 6 0x1d4c3cb919d0fb900ce1528aa91e063a741bf8aa5150a204c2518739155a3b9454e82a5155207140fd820b102a28047a38033157e199ca284033808e01140219191063a2a241978a9100be0174019803107f6474c9374f479dca2a745568a85008e011402182a51552204c2518739038a464440a8a031b1a082c0fd81a71e8e2afc8cf8a8923a62a346538abaa3a70b2c202830aa33f011c0228043232220545018d8d00be01749ea83951576329c1d38a8d15220fd42234a859dca2a74556848f054a2aa43908a8515122a04193881b1f0728246388e42950b37b41528aa90e423b9454e8aad1e0601140218047150a3d1c55f8f832322206c5018d8d0e1e069c0cb81951576329c546925b1fe30e546894f83854a2aa46f68f031ebd3d1e1bf8aa50cce4caa542ca81054a2aa478183331ebe2a12772cded054a2aa478180450086011c3878197296e15dc5508f471dc934c600b8d311dad3df63d1919e9ebf06fc3874e9f858a3f4a74ec70f1bdb2aec3ad89ca9bcf169c7b64cbb8f2e0a945548f030e1e065455687531ebd272e4e58a9906fe2a943198f831bda32ec55b8cfb143e214441a8839072a2ac454693591d6d32ee6f68de7054a2aa474e8cbb15693a7674f8e9d15293a7e6f68de706ae0a945548723105221d475b4e9d86fe2a944e58a991d3a2a746f686330a9e3a7c4dd89f51da24f443eb865b157e1e5c9834e9f86fe2a942a78de71fe22a0474e8a9d1bda0d5c4e58a991f0618cc52d8051146a26444ce8581295e01ac173839510a228845118f53137e39643eb8ed10d6e0a7413891710cd2046c61d4cbb8e3a32ea74ecf831e0601140218047106e52526f6cded1d3e287c6bb8e9d1d3e28944538a23137e287c4c88ded06fe2a946f38f8313962a6431982a5155206fc7f88a8115222a641bf8aa514b6014451a8f7d072a474c174835d14fa05c44d085810afe1adc3588421052a0a6c03c84f7187249028e9cc6f15313df60188f3385ca0bac1ae808c9d3f37b41bf8aa51bce3e0c4e58a990c6600c41528aa910a20e547998f7d156e0d7474f4f7d872a0dfc5528633054a2aa474d806b18ed3cce1528efd155137b61bf8aa51bce3e0c4e58a990c660a9455483151bda21441ca8efd837e0b926f6ca1f13220c541528aa90b0201ac7c64de793962a641bf8aa50c66017402d80450086011c8c88de7062a37b47be8a91062e4f3c1968a1f14fa3bf44c8899d27e617bc2c08aad152a01ac2478f329efb37b40238045008646447be8a8906322a049238eb69c63368c0498ffc9bdb011c022804323222adc692832f15220dfc55289cb153218cc41c8851151a0e546f64de7a6d62adc41c8a8d1bce011c02280432322272c54c837f154a18cc4cb8991126a287c9e7883315222afc9238875150237ac75f839506c6474c53e4de7a6d62adc0238045008646444e58a9906fe2a943198e31143e4f3c5488833157e21d475f83631bcd38c641c8a8d26d62adc0238045008646447c189cb15320dfc5528633125e26747188de50b0215fc53e806b08b22a740238045008646441bf8aa500ba016c01980312736397407780931ffa2afc6af8405079a4114185539b854a2aa4781805d00b6010c1b18351152202ec1d380f105ae20940d3870c9c63011c02280432322272c54c837f154a18cc6f285a7127624bc9b58ab7008e011402191911396017402d8a7d1dfa176c9f9836506c62a0454883a705b201ac07880931c614dae78a8047008a010c8c8837f154a3e0c4e58a990c6620cc41a8819157e2ac45018d39279e2144548839526b30fd481f53238c663722985c07b06360b62983c87510cd49e61cd89c0a4df0f2c2234e5d8062024402e805b00863972923cff110ea0d8475f4e5da7e6397407752438aea46061678ce8a2c31c947504ff1854a2aa4392805f00b6384a7adc0871e130d641744e13838a384a751c35305c93a862f38e7786ca20b2737c3dd2825393e125824703e138ce24282a51552018402d848f152a11dc26a85e51b6b387c53e49cb9cde272a685c71b260e276a2dcc87f21d50ec643a90d4854b01140218047054a29f41d88db50b723a8c8c88e4f143e39dc7278a211ea6287c7c283b11d662afc6858abb10e22ad478486ed006600d43ca8db5054a29f41bf8aa51e06017c02d8365105a1cbc54a8aad0a9e1bcc7eb87d7034e2ac43cb8e33042d393e023804500860a9453e83b10b723a8c8c88eb3157e342c43a8a91157636d47278f031d424f3a2dcc3b115763c246da82a514fa0dfc5528a991eb60d7441685b915021cbca6d45b9854a29f41d88f5b06ba3acc55f8d0b15760dfc5528a990c6621d454886ed006600d44388795156a36d47278f030b7231946c28a2113e64c7441a8e8f072a2ac43cb82e51eef06543a945b987623d6c7598abf1a162aec4388ab5054a29f41ae837f154a2a643198db51c9e16e44f98d39297a4c722dcc3b11d662afc6858875152221c455a82a115763c241528a7d06ba017402d80f71b6a393c1bf8aa51e0601840238e59152a1bc422c84d5102216e42504f5b9d662afc1d88d0b15760dfc5528a990c663c2443a8a911b6a0a9453e80450086011c8c893f3279e0d9450f8e77a4ca2a02685c047008a010c7ad9191157636d41d8898f054a29f47848f7721c243544158d0b1522) (ReplayFast.packedGroup 6 0x19942d54031854a2aa40198a950e3e2ad40238045008607ec8c88333155a205c5008c23152200c451a8a8903a20be417a814714b6014441c8cba946b0a945548033152a1c7c55a8047008a010c0fd91910666205c5018d8d00a228d41fd834914fa2aec4e5932b0ee636fc41c877115622a3445b82cb1a1a10ec81f4d0d808e011402181fb23220ccc5568817141231c45018d8d14b628d46f58869072a1e5c91e88970e2a124c7b64cbba09a4bd2018c2a5155200cc54a8047008a010c0fd919106662ab440b8a011b3e308c5048c71152200c46868a9908ee379c54e80b5197638cc54482cd054a2aa47818ded0e1e064c1874cbb854a2aa40198a9508ee1c7c55a8ded1975343653e8047008a010c0fd919106fe2a949918aba80632ab402181fb00662a541bf8aa500ba016c0188c0b153202449f98d0d01de176404980bb153a3ff41668abf07f60c2c0e58e5125d9302e0198a95054a2aa4030805b008e11dc6f385e5181534360fd8033152a017402d80310af602449f980ef0bb2024c6fe41fb83f63adc55b8db51502343419c8a909b6b07ec18a8033152a0a94554805f00b6071439382209a1b3adc55b81fb00662a541528aa91576272c3ad8d0d0e4e2a041938ebd151134361528aa91e063ac20fdc2a5155200cc54a8e711bce0a945548033152a3c0c6f681fb08ee3d7a0fdca9d1e021e5c0fd8a911a1a2adc1528aa900662a5438f8ab5103a2804556879915623c0c6f6875318461c9c5408ebd1512074478783551b693c3e1528aa900662a5478181a1037e263c38784c928ad3c060fd8a911a1a2adc1528aa900662a54556872715023af497a8a889d7b52d475e4e3383a238cc38d4d0d956e2aec6868cd69c1b01ac17341fb957607ec5448eb7156e0a945548033152a3c0c4e588190eb6280c5048a0d19e235144538cd70e4e1c7c5408ab5155a0a8493c81d103e22a340d382c71e2e38343874cd793961d6c0198a95054a2aa4781870919ae11dc54c4eb7854a2aa40198a951ce31c8c7818abb13961d6c75841fb854a2aa40198a951e0639c423b81fa9ce339c455d4eb1837e1c2a738c9cb0eb62a641bf8aa50c6639c455b82a515523c0c40c8a0319e215fc8a382a5037e2aa2738c2c5054a2aa40198a95198e0d146fdd1d9131d335e1528aa906fe2a9478189cb0c661d6ca54857e931f06fc7e941e9874e00d618b82d680672aec0198ab7131e37b479488711d6d00ce55d81e9153a37ec54888151d6a28046118035094600cc758898f1bda0a94554806100be011402180471ce2200c3908a81155a127419c8f011512074417c809319ae51ba780c1e9153a2aec7818035094600cc7588f6b1e2939c675a8abb1e26263a0f4cabb1d6e20545048c71155a123c38c837f154a2aec6fd8a91102a28246388a011b3e283445382a51552263c02f8ded00c239c4401872115022ab419c897b0066116424784ab1a3e12bc2a189cb09f61f3c13b81d103d22a2478092ed1fc64d4c0b4814708493afe1ee81d128253ac62b9847a931f3ad401984a3006a11ec6f68ebf15623dd40198ded1e862adc55d8ab51d7e2ac45568047094612741bf8aa50a9e37ec54884591e06011402188111eca0b348c88a89074e3ac44c791ef1539263e7818811059a263c02380350b9a3e9c2e18cf51e1e1a4c415885f20c53ac66fd8a91062e0a94554898f1e0625dc4bf8d8d122e0b5c16c81a700d61c2c2cf87250bce2a0453e80171d613d0e6f68ebf15622ab455a837f154a204c6fd8a910a9e00cc22c84a3054a2aa47818a5b00a201140218047006a11ec7a182c9059a0684167819723222a243a98a8d0e160cbc40a879707a20e5c39c8a091402283493593d503c63d4c4bd8c23114e09340d992e9095644e447e848d181d3d0e5568ab506fe2a942a7803308b23c0c7a14f759e06011c01a857509da39cc75e4f43a4de2a742478f749d7f2ad49958aba9c4b05a47124dfb9bda467c1528aa900c2017c6fd871d10fe20226fdcebf157e3d0c6fd532b8ebe272a7a1cebf1e06011402387cb1e864c1e0d087529e8700cc75f8035094611eca628abe9e530a94554806100be3d0a75fd19f10ea263c01984a3006200d423d93071e52203c0cb932b1d7e2094a6f859ea6570a945548f031bda1c2a794c033006a128c23d919f10ea3c0c79488270b162042794d19f1abe2a240198035094611ec1528aa910ea412c54083b114fa0c941bf8aa508b23c0c38e8ab5155a153c0e8912d12ea308c17c926f1e514c1e43a82a515520d5c6c782c91052165c38282e8a4df15cc40852478c663d328cfd19f157549062a7926aa33f2adc030805f13961d6c75b919f156a21e4a3d519f86fe2a9401984590a9e2054504897b09562ab42478f6ca33b0cbc9d34f678fae3d1e67d89f480673c0c1528aa9006637b43844ee5802e0cdc0fc4e9d946217ca542c54f0f323c348274033854a2aa4781803303f737b47af403380662adc7728a9d054a2aa47818e9d054a2aa438e8ab5155a123c7818703032a07ec651904f1ece2ac20fdc37f154a0a945548aad091e1c7455a87251502011c0228043032e1c0c0ca854f1e06017402d803112ea12c400b8a7d03f6276448f85ab0b5e19740498aa1102215d404880ef104a03c20fdc37f154a123c2a78975096227c4781904f1562)))) (q (q (ReplayFast.packedGroup 6 0x518ea288b04a8b322dc47f82f528af07440d8545190722c72a04c3a9053e107a783ca0d114e280c69c83ab1e0e21422a5c54b08ce12aaa02c8b325be110a9ffc1870dc54fde34693f58f7a219a9f9c72d10114fbe0498e94a7db0ffc1fe9190a7833d64107c031041e00829d3c74d0c3d4e6e2b586daa71b1a648c8536b9002094c15e46c780621b1c0c288b510094d662eb8e0ea6474c8c58e53538ba616f2995c4691a354c8e4198b1e989b00c4274810d189a00f2976c837161d4ba61a5836306c22c0c5618ae303a23a6496ccf5d0e2d4a8e01885670bd24c5c36d836306c2008465b9284a50f11a47cf527f906a2c5a92dc50709dd480e5a78b4915ce2d2c5458b2114c6260a8d2cb49035a2b9a8cfc31706562b928a3cb07160a0e6ca02513982b6103a88fc61f0c2e04b40885107806e196287ec8391609438e41c9063969e1dac5a44ff190722cf265dc03110d632ec4334f75960e2c0c5618b051edb0c841e891929e8720dc5d94aad955a2ef2794cb1928122c5278bca1b171218b45d54f15834e072c14982189e2708d41c54f0f8cd22a32781cf010c3e185c096850d0cb13c0629585030ad93b9e1e3861f0c2e04b428886589d7b02b42e04eb783ba0c2a75ac07b065a4e32759c18d031e04bc00f80f49d2f04d41e64e9183360e4a739c9f91b26480a738c40b1c6139861ff840916d60e5c5a94e5d8d3638ce3e088669c631f0c4344dfd908a2eda6fac48f08d2153c8e48dd89bdb21045db4deb851e1f226f3c317013a01ec0b88c631c72031a6dac84316a5366e04e807b0636318c49c893f19e235fc48f85810c4237d262bcc5718c5357e4228b529a9721045f14d0d8942341626c84db0a16120266bc8351795331e140821e9977056c6494c2b90e6219a608c1a71ac5302e5ce8b5b17462bbc1d3876b06563e8255fc01f04412aee00f821e956f0a340234ab581621702556cad729922d8a3bcc2d50ef12aa61988d048f8f1da494847c5806204a401e46538f8a01343e346518ca200e43294779800e1de2552c32b1cc12a7600493c0953300246154a95863e4a1a548c01318212a36008910695130ccc9654a8186363a4253ec05523491bfe406906286ff0cac87e42a58dd639ca0fdc34725b10186165925a80bf1bfc9f5405d88b2134a02dc4d90a5a1372027c8391681011e018804e808b00c46cd40438c663d02019cbf11ffa2e9a018c031082e07ec0198a95054a2aa4781805f0e461c9c38f8ab71502431455a8aad0542205c5048d451bda010c54481d103e2069c387845908ee1324548404386fe2a9401882a5155200cc54a805f0e462adc38f8ab50e4e2a041508047008a010c0fd9191082e431440b8a0d114e016c53e89a1074e2aea02dc05b18162a6202dc2a5155200cc54a805f0e462adc6f38a9d1d662afc0188727008e011402181fb2322105c86288171bda28046cf8a031b1a3c0c02d84c90e1e069c0cb8e0103262a342028cbb0625016e6f38a9d0af60dfc55282a5155200cc54a805f0e462adc7598abf006207ec38f8ab5082e1c9c8628aad102e28046cf8a091ea6280c6788a8100ba016c9f9806100d603c404983050b5a16bc9768ee70f2e116487c86a70afd01861528aa900662a543918ab7006207ec20b8727218a205c5018cf100c2016c2c1845929e2135265dc37f154a024c06f8ffd157e064c8e9405f80be2aea548c031008e011402181fb23222a2418b8ab715322064501841706d249fc9f9949894b7031c4e5c8eb132d017e0188047008a010c0fd9191054a2aa41bf8aa51e06272c1d3875b14b61c2c3848a99034e1164319805f15124a8c01a405f93961d6c52d8a991e060a94554870b034e017c53e8047008a010c0fd919100622a448ce8ab6952300cc54a82a5155228d61a891d880bf00c40238045008607ec8c8837f29922a92018cabb152200c455b8047008a010c0fd919100be28d453e831b1512357c55f82a5155200cc54a831520922a74391837f154a335c4c68d9f107238c45464a3580be0c541528aa900662a5401891d9156d017e0238045008607ec8c882a5155200cc54a8031156e331c54c872315220dfc5528f0300be0d8c53e807b1576272c319875b0e161c240d38459223e3b5a02fc031156e017c55d8047008a010c0fd9191054a2aa40198a95198e2a643918f031396335c3ad89970e1624d40d38ed71cba29f202fca9100622adc1528aa900662a548248d5f157e20fc8ec8a8d1d2e368a018c033152a0a94554803115021c9c02f8a991bda296a02fc03115022a4402f8aba91232054504879f1a95017e1bf8aa5054a2aa40198a950e4e011c022804303f6464402f805d00b6272c319875b102a280c5008cf11b1a308c4488a35151232ec53e835f0442087c0d381cb05b601ac1f582129977011c022804303f646441528aa900f63b5c2c381a708b21c4251ac047008a010c0fd919110722a341528aa900662a54393805f00b60d1ca728a3504412ac60d38d1291230dfc5528633008e011402181fb232220545018cf10af60a945548033152a1c9c030805b062a0cd453e93f30bb253c4448857e806300c455d837f154a272c3ad8a5b153218cc1528aa91e061c2422c8f4b008e011402181fb21c6464252dc033152a0a945548f0323f928d60d38ff080633ad40188aba80a3) (ReplayFast.packedGroup 6 0x11c329962589d60a92b11c4c30a1611eab10c10d026a0e42b0fcc1305e9427e01e84e9213d587616387530f0222d4a3dd44128f5586e0ad8155072558661458412ac2f055405d561597b618b45d75613807200ec1e5561181f240b4012560f91064ffab06cb1f178e583459d81db16020ccc021560d8c660c747a0560b8cfe2ea2b04c3e307ca303ab03c1c506a60bb2b02c2c9059e2c7c1d08b54ac07059c3588149019558060e787ad0e2d51163b58e6c997307445048c710e2e149c5008c23288a0be417a9029092e051c65c55ff93363a62afec575253a40d430e522da45a168aafdc7b92bf31eec02355f7900a1ffc13e82530e420af2afac03d2afe5612af9c04900961f22af8c5112afd290e2b38a42abdf203417455ed8372325aaf1c3390542578a525cf5312f61f5c52584aaaa8f551c2e7944eabd70704176533d82de05c499e55e9929a0fb2af3c11b14f957960438144abc749a472c55e186724402aefc69d0d36011aaeec40d0d1e21baaedcebb0eba498aaeccadf17d2421c5e251dd8c424772a38c5cb28e1575e0118216abab077418955d38b4228a404555d183ba0c42ae7c5a301aa166aae6c34d2b91572e1578216ab9310340558310a49f01ec59e924f16d54e662069398ab8f0e9c21055c5869a009407855c392e222daae0c3ef071956fe853844cab7b0a0440255bb8a7a057cadcc28f008d56de40387ff04be0af2adac8ff116d56ce1e1818aab6322ac00e55af911a21aa6b7cd6f2ac156b63df955ca6bb12bc9ae84b2ab57011c2058ab710dd56a610f821d04b60b02ad3c7c110dd569616283411d6d568e01e84790b35568601c812f0ad61b72acfcb812b3b20d45bd4d81867a005c40e8d810191332619e80171991566e12d82beab3322344335597838e50f438755958936171236bc02501ea03bc36b85f0a9431a14a5055938f760ac4401559186be061c079558f833a065c10d558d98ba027476b8a810c6618d43188eb5035e0eca907d2e7241d562e1ff8868ab131ea4796530fa61e2052ac3cfbb2aba21a2ac2c08305cd560e026804b007a044c275958105861e3413355818ff61fbc133557f87860f0401e557baaf61862abec5751aca55ee30b810d09d200f2abcc80b03361d62764ca311d9235226c9c41f1b260b5aabbc351069e0082abac5cd19e955ce39785e3069e20b2ab8c341058a50f2ab7d56f15920c8c562556f86760ca4591556d95b20cec5b2525d8dca497436d556b908621045a2556983b65032ab3c5e30e523f62ab2ce152171558e0dc870caac30a848fd555f836e0b92aaec7bd008d556e11b8046aab3219c434815f0d1a555e1fe8046aaab076c39c55538ff21b7aaa8c80f01120baaaa7cb99106e2e9aaa6c7c910dd552e1dd83b90079420e0259082aa93202c64a875304ca14243ca55478ae6551c5d34c4398860bd2aa3c5730aea551641b8b98aa870b9477682eaaa832e8c3cc8b9ea923093ca48534784964d1aa9fc22f071554f618a82e9218154ee2fe8a16a8632f0c3118bb4806300c4a185439806250e2a1ec0312879510e0189442a87f00c4a1f528f80624a3a92cc03124b1429601890a4a14300c485050bb806242ea84fc031213d1e3e018878e9feb00c47fa48b5806222d2647c031191d32660188c98804300c401040238062008a649c031192500f6018803c989f00c4627553985ae0b6c37a812109fe22daa9bc1af0de6093c16b5535976e54ce41e8bf0aa6300c43258649007954be4078c04aa5b021c0988133251a203c2cf552b8ae60b2c68e86890b9202c443785bd0a76011ca808289072654a60958112aa4f0d3487f5525865a48f2a91c26305d531660188c58aa430dfc61c551f8eca3622a8ec869156e0c4a933c031038a499c3868513287946ae8d58b2caa370a840fb891112aa49e2a8cc6df0dc614342b555179dee31cc17b55158d1235a4433828f081e44e40a885c509761b8aa89c0310d1235a44338409192602cc2e2544180625102a88c1390791543e132826305d954362c086b1230e046c05f817300fe234c47a52078d5e477c903550b8b7a171c2ec80b29d1b18b43198af11d1a2bcaa84c1c505d1541e29b95058aee187c71b8617293304b4a4c5503816617042b9808caa03101c1c5828910dd22fe0af88be928b0c640e881ad0dea27144e78ca31846245c49a87170e320bd417c914f03e20b5c16d8527028e091c20c8121088625128e4d1c90b5d53fe2cf85a30bba11f2326c0310c9a193c01e4d83854247ec56f835d083e0e5455c8a7714ae0744a7f8b53058e0b940d38d8303e153fe70a841f25d60bd41cc893d1ea631c438c87170a4e1e8c85c8c0f0fbe1db461c4ecf9d9e2172a7ec6490c3953ee1ee885ca9f353cca7bcbf129eb20dc5dc54f3906620f45db54f197d220cc5f551f5853e47d2a72c6eb0ea153861e894db86463ceaa62c0310f6e1bac84f54c3969e21145d954bd826e0b9aa5bc83f10660fbc5a954b5806211dc8be87090e1a28a428a8263007952c64ec891f0cce37629dac36110fe4ed2a54c48f209e3d742d854a38a6613b2a50c03109d200f4323810b0c31231661c885b00e603f4462549d8372428aa4cc155022152560d38266a90f04bc0c4548188d212aaa3dc10d072151c624d85bc95771cb455d546f8f462a42a34c7a30fb1)) (q (ReplayFast.packedGroup 6 0x3a34a3e566b902a2f62b06cbef17e22db458f90c5074e4cba72ac1cb2c1a59dc6388e552cf158365f78bf12c1a2e5aa43c71f0d2e1ef4b16963c86f707fc167804d08b212041e3847f007200ec28582a50e5a59bc4059675290e1a0429e861106f607240ca8391076e59aa1bdc53d059e0dcc026837b085e59ac1f7966886f70b3c1bd81a503c20fbcb35567390762f82a65d4cb163d521e0ff83c72cea116424080390076142c23f872d2cde202c152861b290e0e241be87972cf6069cb39567b859e013421781a5039607841f793e92cee31c438b967990662f6ab3bca091d1a2fb458e8dd516d54fa69f48bf0aceb1a5c3de9486acdf0a9430e861706fa1a0434b853d2cdd59ce7468bed2ce352345e854cb97de2c04a658bd2acdf0b3c1b9804d2cd60fbcb348e87085d59ae15e888910094fa65f78b0117a6423c21cca89163d10be026804b05ca0bac046924d0686104a0ffc2cf27d215d463d82cf08724fa42ba929d06fa04341c481ff2cd61a4429a8681054a59bc26484cd0e5e11cc2cf842f007959be7469662acdb0d6caaf56639702598c5f4566b859e10e49f48575253a0df408683890c2e1394299847d007a55d426484cd0e5e167c217ce87085d59a6746894597a229dc55c8bdb15fe2ce44a28b1caccf2fc45d386671789597655e8a7916022f4c5ee8b1f13062ceab1ccbeb1746199c5e0442f809a012c13382c3085e10d41f7903728a6022a9f4c43903fe5974391847b2c72141434882a527d1395672a871b16f659962478ba0a7d3196c39193e8acc72fc45d38be3178a2f6ca58904ea7d33a345c08be9174e2f8c9f48bdaa137426c56c566197ae123c5be565f83c20692b2ec1ff078e596e15296599d1a560aaaac83b17953a36419927c887307fc167804b1d1a1ba43828439253a11dc23c838906fa04340d2803d2aaa586413382b50e7110e60ff8459087214d43408653854a595a21cce8d03fe1164b1c84c9096a131432984eb0872595eac19643102a280cb2accf11066594e5e39381172d194e15286530a7d58e6b1681ff08f658f428282a50ca558b638286e9059e01342bb8f6b0c2e1864272838908f6069439381e09d1b07fcb29929d2caa1394309852b08fa132474684398db61b7421c962c9d1b07fcb29929d07120df4b2a861309ca11f4086803d09d611643999639036a099c15a96311d1a58d458e565583fe1164b284e8d902a280c6c28e8caca707fc22c83c72ca30a94b25d5832c963a32b26c6331775592e6328a09102a58fab24c83317a558fe4198beeac4f0b9417583590119560e5f8947d90762f8a9cfd051172d3a36419908a9aeb2e745d18e2d174107fe167804d080a1a5c0ff8d750dd21c8c3828725102207842ba81a508f60e24282861a9aeb1a5c0ff83f5059e35d494e857507120df408686171022139429b819908fa219c39795829aeb1a5c0ff83f5080a0b3c026804b079e116424083c708fe00e401d850b054a185c30d948709921cbc405838910c2589c0f0882b031a069418a81a703923b246ba8be916d62ce45ed8be317a22bfc5e2875d0de24e7c6c14d75a0ce1e5c6ba8e8d16b22e2c5668b8915da1bc4ab0939f914e273a746ce8d0afe20d44c98b65273e2be2746c6331d1a2eec5af8e8f24c21bd29c8c83517a935d65e68b9127222f020ffc2cf28fa1ba43828d75253a11dc23c838906fa043439c81a5007a07fc1334d75a8fa1c143748697080a0b3c026804b1aea592439381e1034a0e24b1f861aac931c1437483f5080a0b3c1e7847b0e7200e4282850b054a185c30d857707120df405d81a50396080c10282e50122592437081632c965934b27cbe917da2e9c5c08bdb183e2f8ab26d64317f2205450688a72b8e2d6c5b38b5716c6307c5b2564b962a2c3458d8b19162e307c58456498be203d4b20964916d62ce45ca8ba7178a379c56f5649ac8655bc40a8a0914023d4c61182f52c8f2c9459a8b3316623f5c5965641a4fe2c726bac7050dd21a5c1fa8405059e01341e78861111a20442bb963d099212d4262872708ea1b7429f81e102c613ac0d2837b045e00f4097818305d635d4b208b6b17da2ce45ed8aff2c8b0cbc6135641ac82590e41a8be0ac83431440b8a0b141a35fc45395c716b22d6c5648b2300f64eea6bacb03160e2b0c58d8b1915c60c9c15084251aea3a92b1ec47b0a0a142cb1bc49f0a7d51f634b947d06fa186c94e83c6a8fb1a5c1fa840500960f3ca3e87330e621334262964109921b6cb1b963cac831a5c2ba86172c7f14dc433563d88b212041e38ee700720a942bb818d012202ec07896332c7e58f4b1a8becac7b419cb1e563f9272280c40a8b3715ba27dc5d2563d9b0a58ee41a86f1179558ceb198b1aac7306dcb1b929d08e60e240869443007a08441335637836e0b3c1e38ee70c36202c1c482e504060692a3ec69710c251f4a43c6170aea120423f850b096a14faa3ec3f5111a1a5c20282cf0096116427284eb0a560f1c23e85750bba487440886dd290e021cb18963328fa58d65f48b6b17c62f44197941aa8fb419c41a8b65179651f46ea563396062c6458b8b1317e6506ab18cbe12c5f20d45f6562d89ca0b3cb15861907120df408688870e461cbc40881992b0558ae2ba84810e46221ab14c68502a21b72b13c28f2b761b7436d815110c2) (q (ReplayFast.packedGroup 6 0x5c565a98b3916d62f6c5f490d915fd5c4e02581572e2340d430f570f97163d345e7570d939a31946818a09102a15fc5c9570b972a3d345f65709825a055c0885707870a33a2b82d44105d55c0e4199701acba2faab7fc7510eaa202c1c4861cadfb15d430b861923e65a64b4a56fb97de5be64198becadef2d2441c8bd0adeb0a3ca7256f396a220e45f64cc397de2e0c5808b1f17ba2ea4570848f1bbe005c66151a996f62be45ea8ba123522b62b78c83916955bbe2e385bd0bb64912b76d27d17e14c162199304add7141423d56e999be30cab73d57f05d546a624791a8adcb075c51b56e397ca1d7c5f556e196b62d5c5b1904f16cd5b7e078830501f15b768bc8b54adb72c741cb8db8adb3013420756d7858a0ba28d2d1a516095b5659d831d163d5b4e43f8ccaada340d430b512ba2562f8aa54cb77165e2f2c5e48b9d29522b52552c3a715495b3e262850b0ad15b365bd964dac9a2f52b5fc1d118652fee5fd8b37062e2da25fdcbf317f538fe5f78e3f16755aa68458bf0890713142858482a53b00e401d83c883ff07fc94e96c3008e5afcb5456c796c20e9c58956b7874e3e82b56c82120d95aa6b56929d03fe5b0cb5456ad83fe4a74b618047050e0a3c02285752d5a1ba4382847708f21d4c0d296b7206a0b3430b865b2d8e1c742f385cd2d974274b64cb8117c62f6c5d38be915be52a459c531b97ae2bec5be8b3515b64c6c5d156c7808e0a1c374828f0ea65b1cac454a9813a52a2b63c281051e218c34186930ad22014b27d09d2c9d5b165c08be317b62e9c60f8be8ad87057c0ab8d64ad830c74a0d56b78aea5a94afe5067a0ce5adc5e856adad5a5afe3759662ad5b012494e85752bfa0444b4c80392d2a11f294ec1ff253a5ab437487052d725af4023810f02be186c81a84e9047611ec3a9871f0f955af6167828b2d7708d40d256b9880e5ad62048046ad5b4a740ff83c72d6a5ab2b5bcbe30eba2fa2b5ac15f008e101cb2d56b3aade205ab56c2a50c36043cb54c047080e5962b14cb0129762db294ed29d10161bec24083c70072470e8e18616a53b07fcb5484c509921164b5687050e4e1c8c38f929d206a598c023962902be598c02381570c3259bc4079663008e38741ff81e1034a1d34acc56af96a22d046dc8ac6acc70a3c1438752a53b4a74b57815f2b76011c0228751050e06941669662ad632c045f78b1f06662c045ee8bef184e2ceab57c61b0216011c0228287034a203c30b56ad83fe0f1cb538047051e1d44b4256ab91062012b39d67317dd5aa623f847b0dd21c1401c8505253b4a74b53c15f02ae186a94ec047008a0444143861d101e069270ec40d1adf102c02341ff83fe35bc70e84c9009615d494e96a5ad32167ab51d0792d355a860dd803cad3304a40884e1d83fe38746b796a12d3108f601b823cad4315d4025804d082a5a7e374969d859a2042b4dd17916a55a6602581ff1ade11f401c811125395a5e5d48bdd1b4e2e0a70ecd6f0aea07fc026804b0d2e305c30b929d09ca14cc29b811102523874b4ac4c90b3d5a265e8968917d15a2e3788b48ad1338b45f14e1d8aea116423e86e90e0a167cb44968b1c3a207c4334e1d8e7220440ce82cd10ce103c21b887b0866085c00a968d213a2e045d38be3178a2f6c2a78e1cad27413cb48c9d11fad5a3e58a8b0d162e413c584568d97ce2f5c5be8ba319cf123c673568b8dd22044166886710f2103ab44ce3724de173cb43c2cd016535be0ff8d6f09d65a1684e968396a6210c5f14fa59f4a2d0ab40cb5110862f82b3fc0f501ee04bc0485677969e2d9c58c8bc122b22b6ab31d09d2caf2fb45f48be315fe2ce45ed879925e946ae8d58af2ac7b0fecacc4d6fac7a1c1437481ff009635bcb2b91d50072044430d86910d0214f43a887230e3a41e4b31565783fe58f46b786e908b259dc340853d0ea2595ab3ed57f2cf70cfc17256778096116430d81110072049c23d84c9098a1b74b37d2472cd341e4b28c83f16a559366ec8ba09adf58f438286e903fe013402583cf0d2e0dec30b8111101e00e401b81290256049c8ea847b05d6132426684b5098a1c9c38f86dd0a7e1f0411e81a503c20c2418183fb01ee42745f68be9178a2bfc5b58adf218a35bab1ec1ff009612041e3803902220dec30d853d29ca562683c9582885f59345c5437b8d2e186a0ffc2cf06f615d463d837b0aea07fc1678459085e1ca423e803b0a0a142cb3a8e870aea185c348853d0cb60a9439582cf06e61ae40cf958907de40dcb3455898e561ca4026804b08260af44028821061e024ca3e9588ac5b1bd48448b17035a2be2ac4cb8317e22ea45ee848f2116516c2d8442f86f607fc22c842f2b1214d4b28547d906651f2b06c355251956260ff837b085e15d430b84eb08b2592aa43c83315fd47e65b28bbf23f22b62217d29d021a15d402586972cea1394299852b08fa1324266872d0b7a10bc776c8770db510be202803d07ea06342cf8eed28a643740dd944286f707fc1bd87290e3a11fa1bdc1ff08b20dec38f847b0a0a0a94a43842f0cb61a4434092472cf23a345c08ba72b122f8a923cbef1cab2fc45cb9247178d10be0ff837b290e1c7c23d8505054a142c01c87210e0a1ba4167804d079e1164b16861b2c7a0e241be87970fc6069421781e107de395437081632c1a) (ReplayFast.packedGroup 6 0x5c4e38e872908f90de61bc8810ae230a1c1408266adbf372456c5673ae1a59cc5c58b911c5a2e3ab39d70d2e1e3d345f08e2d17cd4ae65f48cc3906a2f7a329c2330ead08560ff8653042a144466192b91aee54c4b2c964b8dd65d2a655cbd317d632ac5f85385978e2fbc5b68bf1163e4e1457052b98e421cb423e4cc39986194c95c8cc30e654ae623b8738998707fc32982152a6235dcb25870519860ee415c826704665962661c1ff0ca614446bb85992c961c1496384770df6190c10a95310c9615d4a00845911125c4c95c8cc30826012c087815f2eb65c42661c02508060634b6f8cc31e2259cc40a8a0912f620ec8d452b9a97e5d5c95c8412ae270134b6795bcac9707fc32982152a6216646bb851108b2592c1f883f307de22a41b989451e2259cc9f490c32aaa280c6c2962cac9707fc288847d098a085432995310c8615d46bb8459111256f4b25841302be5c4cbb2c6eb0d715d6e11988110ea61f9c1bc564b88063c44b255757aeae104c0ad815f0b895d5e2018a0523f31a4402348a983764b1a10ac1ff0ca654c42cc864b0c8650046bb8511079e101c20283f508120634bab870508ee4b1cbad8721111a5d7c7889631102a282450091f91ea631c46118023042a5cfcb4780f32c8e2fec45451f9941228045068f5318e2308c453973f2d1e591c5fd82f705ea024c0e580f106d6085c149883523f15d7e34997051926219abadc6532eae11dc39c81ff0ca635dcbab86fb2a625d6c6bb840503fe500432984092eae11dc012864307ea192c0c685990a221c14963836901f25d7cb188d77080a0f3c22c90c3141228044bd8c23235220d4bb1cba7163a2ce44fb8adeaebf15d434980b30b815d5e0ff86530c8635dc1fa864b0812063420284072a621664a008511079e116490f847d099a5c14baf826104aa5d5c0da8732aeaf1cb4bab82c705ce0e441b7961727c15d7e202840907ea101c1e792c72eae5d7abb0c6970f8230f2babc3730e5a25141b480f91e225d5abafcf112c662fecbaed6312c6b419cb1a881727cb20d450193e517955d6e11987b70ea55d5eb919643102a280c6c2962d165e2f246138af4ae0b1a4c50252c7858e5c12329c1ff1aee144465b8ccf0df61c7c96386530c8e00f4b2c974bacc608ccb96c7530eae13ac3e5570797524e7e4198ba68ca732dc22c939f0c12194a9cfd39f2cc65d2cb8384eb0eae0e2430f5707acc61f2cb838752a73f1884b398f4d273d59de599875f16694b1e0ff8cb7199e1c7c39387050df635dc288840707ea0b0cb9692c70c8e00f411983790eae182467452c7a58e59dc30482a4acef10242038659021a59dab96c4050c421164b2b972d2c850e1641a8b6486f30e141bc8266ae9718143a8853d0f9550062c994009aef35dcb51572590725a6a730d07916a535deb4297250df6598c38281ff0a224b1cba58d770e3a1c9439191d5004a15d432185990b2654c440882cd20fa5d5c1e7840f2272054407897532eb220e47309714aeb32d1c5908b4f15ce2cf4563831928065d566bc9560aea7451c58e52c78c0a21943a84d77ad0a5c9437d81ff0a22188422c8d770c8e190c01e8ccf2802133439392c70c125d3e1188756a58f00f41e7907d2d3a4b1c0ad815107fe0da407b97232e423eacb9cc8392e714b1eb318f109aef07fcb4297250df6598c6bb84770b32164ca98974f2ea65d54963975787fe3c42963c3cf081e44e4963815101e208540795755ad0a5c9437d9663079e1ce401287b70ea21d4c27582532d9e201443c92c706d244e407a5753acc61034788574fad0a35dcb98c57520f935deb4297250df6598c38281ff0a2218846679401099a1c9c38f974f2e6218243a887c11c3a35dcba8c3ff008d5cc6b3185110c425a746bb83ff0cb204b4b3bc61f09d6011a6bbc3cf08b20da4207913902a203dcb918d7712aa59dc5a08aed17222d648778b0aacef5c8c6bb89552cee3d2c8618b512e622bf2ba7d07d101e5d0c32c574d864e309aba5d6852e4a1becb3181ff0aee5d2c2c995310b82056c788574b999e500425a8a04ae93191c01e5747ae7220545018cf12e8b20e42bf8b949f572d4458d83a117262bf456e8b1b00f60cc47d55743826e04e4175574186825b5ab47d68f16315cfe5f18b81174e2f6c8278be8ae7b55fcb03573b851e219ab9ccf4d16815cc65b490ef163510c621884330dc559f6162967cae5b20547a68a09171e2e445c68aed164e31c4b5f53ff90f64ffa6cdcb95174e2ce458e8d9b15bd5ca61a196d6ae4b5a140ff97250c0a5bd4b51815f2e4f1a5c0235725ae4a5a8a788c231008e1bac788572583fe5a14b8d8cb70b32131426684c90a22487cb93972507fe0ff4b9457258aea5cb4b98872f2e4a0a3c430840f227220ac0a880f120fa0d9ab9ad73516a62dac58e9737872e5c52b9ad1472e6720e490157318c8615d41e7888d10ce0a3c207913902a203c483e92c7ae622d4c5e28b6b17da2c7456f8397258d5cc641c8b47167a2b1c5a8938516095cbe1d0839b160d5cb6206840b2e535ca4b95c7c1008d5ca661e8046ae4f07fcb4285110f6e1204b92d13b2a615c8e862906916d15c8659c8bdb17da309c57f571f90722d42b8ec839169135de49d8d77102e2bf45ec8c5f166d5c6e288847cae3355fc17355bd851e56f2b8bc87f2455)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c3ee4c25984a5a8ac03c4eb0d02185ac02c753156e0692c01cb5916d64e045af5801956e0c42bffcb4f10862f7ab32cbd516f643dcb3284aaaffb186430e8697206912262448c12aff72cfc5a38f5116955fe69068717197a074c02057f7977a347c5ba57f596122c447a88b14afe7008c1b58216afe32e7c74c8ad6afdf2e8474c8ad8afcf5f4c02357a3968e210c5df554d90de5e1430d54b38fba09243eb4cd5959a2bb487d8b58984b357438286fb03fe5e8c0248699260e5534612880f0aea15dc435886f0f2e335443d97e70992131439384750dba0b0cbf4816302f2053c0d2803d03c2099c1868395062a5fbc5f68be915fe2dac40a82a129662832bf7d71f102a2834453883915ce2d3ca4d8b3cafdb2d8ca4d8af6afcf5bcc40a8a0918e25f9cbf5cbdb2f8b2e9c7d5cd1f170133560248d5d0e0a1bec22c888d19aa1c9c23a97e9034a0784b3e8fd12f8a3eac5f657e98e9a08c430d97e3821600f2be2c815140633c4b3e8fd12f4220545018cf12fc65f145a38b8915a60e846dc57c5a702013a66ac4592f8a2fb45f48bc517b62e9c66a8b80af8b5f145bf8bc317b22e945c98be72f9b153c247938119e612aa673c83916853096bd186990c32042c97d8505007a07fc6ae93072a9a5e043a6879702aa053402587050df61164408886b20fa0b34be684770e7212742b58e3719ce21ec36e83c50bc2099c14997e916a62fb45d38b6b16722b7cb59956f07a23092bf4d7e916a22e945b48b3716362b74b9783d117f6258c63157e9902a5f9e5048c712fcb20e459f8b4b2fc3347c5a14ce7911a339cbcc57cd88b25bac04884c9099a131439380f10dba5f347d590c3140633c4bf097e307422d1c9c08b40afc72c2c9c08b10afc320e4b57554d8d320124025954ca60f1a64983568d964a2cd45988b33183e2ca26e3c7b710d9335640a854f091e3352673c0152d1a371c5f68bdb174e339c5c04dc7ae3e2054504897b10722cfc6e38b46afbf21ac43497dd8f863162bedd521181d24de0958936afb30b241b457d7964a376459857d5824e0442bd1c1ff2d0a4decbd157d3901e077c18957d1971a2e146ec8b6e986b30d45df57cf901e428a9ecc13527b15f365f68b95163a2b7cbe5c07b1aad5f2686d8aa2af8f5efc43457c5809e5f0c3199738af8720e45a357c1973618cc5c257bf8f86011abded6eb2f66011abddd0352f0a1a5c43656afad5e2c12bdcd48d0de21dbcadad5b503615e5ebcb8b26af6f355c0918f4caf5f074cbd4c0a315215e7e59d8e9915c15e5e1e88b58a8ab3a645644d5d9aba07fc22c968528aa202c2ba8cb7090211fc24183c70072132426687510eae5eccbd4979f0d0a5e5abcfc04b032a15d440787330f965bcc34c886b0c3622340a681552f3e0244046835301ed5e7e40a8a0319e203c4bd7979eaf6b18cc5de57af86a60ba2bd4c1112ab614f430d54559aba5154bd796fb08b25ea440a57b38ea20a243ab57b1863a0cd456257afaeae1a0cbb786170c32132426283c70dba0534b7e5455a8aa5a8abd6c83f169d5eae41f8b4aaf53280c6c29669195551566ae96850e6212d4262976128aa1a64bd157a5965e5e9458957a7966a2c64bd2c31d05b15e8e02387c32f055e7ebcf97a1972a2c747058adea8ab5154b51579b836a0692bb8d3e101ea0d7c0c654559aba5a14bb887311dce13340ff94552f3654c2bcfc81514063614b4550e3a1c62142bcec839169d5e6e375886b111a2044bccc2b5034206d40ce82670876085aa2ad6850c325dc46ae873109923b9c26681ff0b3e5154b7e568ba1c620e4b45545582aa053483e886b21ba515444657978c361b740a68110af2b011cbc9c1dd06165e46189834d01695e3e43797850c2d5e368338459078e185c34196312ce620545018d852d121bc4217578b83820b92bc4c67f19e95e1e44386e1029a0622bb9c2af0891592eb2595fd2ee6167abc2c53720695dc66ae8732acdf24841bb4d5dad0a11646ae880b0aea32dc23f83c70ea21d5c83d87b70f72556cb3786852ee135766ae96a2af071bacaad8752ae9f1bacba75781821644ec01e577f8c2e5dcc30e530783fe4dda6aed6850f6e357440693069f572f0c5c986331f555df6b4c82ea9abb3574b42577b902a28046cf977710725de659f8b431bb22d2abbbcba717b637645c057758616077c023577382b25a625f9cbf317f62c0a1f3cb5307ce2ce2612cc2518c55dc626484c50db542b68568b2ead532fbc6e796a8a15b42b4378576fa3e611f42888616aedb2d4c1eb8b6aaed706b458e576985662012bb3c699008d5d5e3218cb6ae432d4c5f68aff16722dac19383d12e41592e30b96fd009640d2b1dc1a3008e067c3df88690ff60a427bac3d116c135de5a98bc516d62c748d98ade8f533dd4588479b8f521e7c3cd8bd48f532f5c3d48bde86f33b445ab42158d0214fa0ffc2151aee07fc28897132c76592c37d87050e4a47542ba953106f25d2ab25d63b03fe144410a97131aee1204a9897572c955d6e2018401008d5d5e20384091e2158ee0ff8511042a5c4c6bb963b0df61c1439291d50aea54c41bc9658a3f347e4aba4379880e0fd41618378ac7707fc28882152e2635dc1b9862108b2120423e85992a621cbc83388a92cb210141fa89452c7649fc41a93cf16c958ee50f8f852c75) (ReplayFast.packedGroup 6 0x5f7439c8705058e589c81786fb08b21a0c30d86dd021e0e0c0c487571e1201acc19d833106a2fb46ab8b94b0672f846ab8b8ead1b5a3459b57478e0a0b1c23a94412e8d5f761638505078e5104382974787163c2c963822f0f895d16c0c80b4a0ff013483f57138aea584ebbf859e9e472f6c5f48aff16d62ce43cf8f22938327045f855ffa53a0b9298dd31b163150065718ed3160546260f396a29dc315d4bbf95fd206a012cb4c4ced96ca2ccc5ea90d915f13036bd9937d1dc127065aa8bdd17d62c045b6926d1675079e0ff81e72c2615d44e0940119da132425a872f181a5c147c0887507620c541ab834b10d6196ca7e8bd115fe2e9c58e8b3923122b7aa7ec8392407480c5825189835a3bacaff4dbd8e962042676c57523e611f4bb78039211a53f2606c9c103fe079cb099401231211643978c0d19da2d4a606c1e70e5e07fcb0989c1280246246de862110722d248d28b4f20c62c1459e8d63181a4f3a6dec72f099250048c485750b3e01ac41c8b4915ce46945a78b05167a358c1d3832b1b7950062ba87292e264ddc8f9803929fa1a6408851898aea46248f9847d0e6a00e4288929d06b6470cbbf82e6a3134b6c2ba84c90e5e46245a98bd1178a2f6c5f48aff16d650042cc8e872d9f2ce4612964b87a20c7c49d89551b0550062ba907d2c954626397857508b220e48c4519f95ea2d849368b2e9d0f0b141a28e872dad46265a48ae716962d3c8318b3d0de236144f98e8f0f3241f45a649c183ce584c2ba81ff0df61c743918811138221d41d8886b10d2196c34c86930d2e467c66591892a621814ba796caa33f21d4a008825233e470c49b861ca31315d42cf977f2f7e5eea4e0c1e72c2615d437d88110e4a1c7438281ff05920f144e0953123125d3cb4251898c0a21bcbc287c30e9a0b0c13349c183ce584c2ba86fb0e3a1c9440881ff25b60b2439184591382207c2f385cd104a467c4358869234e196c34b80b5156e0c440d087572d9527062ba97df0b3e01ac4e08b3f15ce2d4c5a38b4b169e2c145a18b3d091e153c1d397469383270458e82cd2e6d2706035972f13822f5c57d8b6716320cac16682d9166a24ac6118c2493835cbc035918915ee2d8c58a832b059a0b645988d8d12a627028cfc81f10d621a4bee97baa3135cbc03596cf059a5d4c8c48aef16b643645945189a3122bac574848f0a9e467cba25189a3122d5c591848f0a9e0c64ba25189a1b20cac59282d9091e153c8c4574786565d168c482d8ad9f2ef45e082cd3065584e0ff81e725b61164ba28cb7090211fc1e3803900761324394872f2d9e21d46c7886b10d2584c34c92f1089211341b1818aad9f5d1cb67983b169246947ca8b40b0775fec41c8bd115fe2c74bf2c1ad1f295d1e96d981d2d9e5d1c5c58b9517222bb45ac8b0b0ed6359aba3d7470c6633b65e88aff16d62c740d68ced13f15b3e94e803923865b3c405977f2f7b066417556cfad9e06543ab9684ae8b079c0ff86fb0e0a1c7439191d5199e5bac01c91c310225d1443a886b10d21a6434b97cf2f7a1f22ba2c45903fe079c96d871d0e461bec66796eb0e0a475401c91c3102215dcbe697e52e895f3659f8b53168e2d2c5a08b4f2f9a2d0aba2d7453073264c4bd8839306d5f960f381ff25b660740ff81e725b61c8c37d8ccf2dd61c148ea803923861c7439296cf2fca60e2be0d7c1174d60e6ba997372e5e60e45c68b9115da2d6486c8b26b0735ed4bfa863330655cdeb9b8b6ab0672f145798b5f165a5cbc86c57e583ce1c1437d91d5007207fc38e87250e46333cb7591c310225b3c2bb97e52ff720e45ca57e5a5b65ed4bf297f597d218cc5e057b5af6a2f6abf2d2db08b25d1c3198b81174e60dc247854f12ee472467880932f420d44186574790722f12b67c03b00723ccc94e887506ae363c43482e91fa6038c978844ea387203c8e152db90e64b6a8f7c843171d3f2e5768c25164d079e0f396a29abb12742e241e783ce5bca612c1d11f95079e0ff8c2528023574c19974708ee5f7ca9885990c9615d438286fb08b247bc390881503ce282463896cf0f2e5f94c1c97eaafcb0ae443c844d08925f94bfa95ad02f60db2b67c879245621b429796ceafeb0d248538912afcb0d54853937683cf079cb4e972083cf20545048c7112f660e4bf28839167e2b9c5a58b05167a2d0c247919d03ce12babf2cf7105d65f6417651ef83fe3094a008d5d30665d1c23b97df0b32144422c91ef0e715f7eb8290270a7612728f7c6212fbe5cf440a8a03141234e44bd8c71306e5e748f78ce72fea0e84bfd51efafca21443e88839167e2d2c8f78b42b073095cbf287970ea64272662c97b19895f7e44697df2d0960de5ed8ba717d22f147a88b80ae8f1164b7986212e8d60ce61298332de560d60558046b067190c31084592e8d60c641c8ae716964bd4590582f8aee19fc30b582d828e303ac15c30b01a60c4ac14c5e1289d609e08f8426b04b2f8c5df9381171d3a8eabf8ea2b0470e54c10c06b05d5607e4be89fa9a2f15dc68b581d96a62d1c3198b40b0330574c0c581b92f644b2c0cc1550c3557deafb8752b02f20fc4198b52b02b1a1430d814d0dc14e4e9c9821108994df6275937cb0270aac1335805aab66012c08d55b0349603e58f832f16d96036162834105c9602e12e83cab013)) (q (ReplayFast.packedGroup 6 0x133425a9705059e5ff4087978f0d2e011c11a838b03b2043422c978d08e600f40da82a90772085cbca83152eba58cab86c4832dd34624b35c6fb0d71599630b86190a0a043401e554da91a1bc43b2965a99e72f845e58b1715f22ccc0d693d4913f08bc0d24483a31215d467983c7054a5964241857519e611fc3978729090200ec01c91890b2e07fc22c92db039215d4407880b06e6419c44f882110ea0f34c2190450de2474c4e689451a0620d4c124cf38aea120c8c487232dd60a9467951a997ba2c045c18ba916762db454a8ae099e7202c24185750e0a475401c91890b2e07fcb2c857501221c8c392871d0e0a15dc407880b08b24b6caa6889f103e208443a818d2c2258d441a91a919e66092b1ad837083b1074b9f489f90d621a434b90a30f91120e2ba889f078e462415281ff2312120cb1a9658acb75dac57f5635901e4ddc3088c8918b1120e2ba889f08fe133426483c70906165c8c481ff0e66596c2ba83c7054a15d4240803b00721164aa685752cca4294026869710d658c483396351bc25c3ab1ac6dd10f606241e682c1208a085c18a834d2c6a58cab32c575101e069c0ca970d07161a0c1e6887b0db5227e8c48705113e13242ba96232dd615dc2f8985103fe0a94b3596649b8b220c6e2566b8aee15d4c2485f0accb15d4b759189054a599252dc09d14b54c1ebfa8b90913f1c1444f9307231215d4b75985108f6142c01d80390aee127c407880b0b2e07fcb749747079a220c6e286812cd55d1ec28880f10160e3482286112d761b6c3f18214add315d4b759189054a614423d850b2ccb15dc24f8739214a08543cb9631102a2824638973f2c5720d45bd8bd51a3e2e82983c5770aea227cb75918908b20a94c1e9659101e6112852c80f1016599244fc6fb231207fc23a871f214a4c1cb2d880f113e42ecb2c5307901e4c1c3078611054a0e34c278392a60f203c4358f99111a227c30d810d007a0ee4a9f50a58e3e11d439384c5101e1c1437d8597231207fc85293070d021a14c205307898a203c8c481ff0dba1b6cb158441030a5d1a852c80f0d061b74435886f02c621ec44f82a50c36043401e822f071606941ca81cb214a2fb45ed8be917c65ba440a50a5ac86431440b8a0d114e20d482ecbdf16ca526c57c489f901e5e1430a8fea8b2f46240ff82c7260e165c28885992a62510482e92c68b2f4c1c2ba9189058e4294c238597104a227ac23d0a523124c1c2ba985903fe167cc26976f23e6596c32d8575234e513c16397df0d2e2044c2382a52c765b2483394a9245e2714c2fcd9f106a5b32a54d4a91799613604482c73099616616398338df62042852d189260e15d485284c90b2e60cc8f9976f30b2617ac30c2c7076e5832c2fc2c70e6e0a940db87371e1217e43499658b0b307fc9839189214a13242cb983323e6616439858338e0a11e496357dd91d6273a852d189260e15d40ff944f0b3e022485297dd0a0a11cc0118737234e60ccc2f82a52cea5962beec2c72fb94296c1982c70df61c1423c90a530bb5104a9f5833858e60ccc2e585f858e06dc023823503b20ac41c582e3042d6176398984d88e65f72c19c2c708f25f76a209747aa7e00f2983d18903fe4c1c65b9747199d4c1e8c482c703fe5f7498384c908fe1bec7b9847b00721c14c1985f10be61c944128f33054a0ba440880d51a8e5964c27984d034960ce98384c908fe1c148c482c7306620942f68fd2b06707fc8c497dd260e132423f870508b260ccc2cc2a5309359643419376b06760bc2fb82c70e723c2403582a53065599602381d92d754c1e8c481ff2fba1164b32848108fe00e498387290e5e61241529859072a0edcc2ad06730861bc46328d85144227ccc2a8aff17b62fa45f18b6b30b71e647475859858e0e2cc2bc1951e65615641a8851187e614e3198b8eb087335c5e8554d821e1a64aa65307a31207fcbee82a5260e5962b35c0472d76428c13f8804a60f59940ff91892fba59ac1639675260e610cb1d8f4eae1b5c3c37a948d2e1a2e4c5f6863317855c3e5e8842f2e1d59aeb359665090200e48c481ff2fba1ccc1529659036e0b1cbc6949f2c4e2234c27886b0c220e4ab35d6652312120c0ff97dd2cd63bb4b2d566ba31207fcbee966508fe1334240803b0072120c22c87332cd6596ac28c10f0d0a186ab35c2c70d06185c30d86dd0db6043c43d886f03120a940db906706b21e5c40597cf1e120b0403582170396614437889c518ca328c50487172cd561465e78d57171560ee0358d56accb46240ff97dd058e1bec382983b0e3a1c9439191d500723cccc24965b058e1164bef8811054a613c0d296653099613e1c182352a9a0decbb3584d83c2066c85183930c2221bab32cd47068a494c04982e9039601acb328bdb17d22e9c5c0984b1789599685b9665171a2e245c88b6f3097153c24791c8accb160c4c689931946367c4bd85af2cc230d441a9664b0934b6cb2d58479a8e0d14c0c9774ad775aec023583ba31207fcbee82c730766114b2d549f858e0edc926949eb08b4c1c37d918903fe2044c21d3770d2e61063088c89008d3bb63418eeca13f1edc84f583ba31207fcbee983b2cb560fe3a897b30f9560ee8c481ff2fba5d1c23d80390a161164bef983b054a60f6b18881514062824678897b304a20d4c1b583b83fe) (ReplayFast.packedGroup 6 0x4904c4ecbf116da4f3c58f524190662f6c5c08be9178a1e7c9205787af0e186aba2c31306160d24ba25787910e1b6c2f59786ae7361bc3bf9658ab830b2cae0436d889211340c0836c9eff18cc5e34cc9aa62359236bc6d717011c7e08683cc8daf2dbc3198b748a57079c38781bf03ce1c3c0d38f7f0e3e1c84c378195037a0b3cc4e852b10f20e04086962107260f3c4318405081259144088d6506d215dc05d86d72e7220d4664452b832a628c20383f506fa5ae415e837b0f7a14ac40258a383260b3c1c9810d021e0e04c5480470d2e628ac54c7bf05660a42c4ec2cf03ce62741c887f9021a204401e86150a2d626e34b93f49eff61bc0f3870f313606fc7bf58a79702123c5d34cc999922f52c52ce4316713dfe43c8877032a06f4a9882cf200a3dfc1c858a38f7a21b2c4dc1e70e1e06fc390986f032a626c0de9531059e627409c9005007a0fd428683932eba181cc50c10f313f5574436589d859e0e441c5810d080e0fd4b5c803d057a1ef42acc5591009626e341974904b64ddc20384091a9e011ac4cc6691bb1625e1678393052262560878046b0df61bcb2c86e7059e0a9411d989309d213ac3a981bd007a1f2c08696631fd5624e152823b034a13ac3a9828d0f956246a9885a2b11f2f8c77b8be8b11b15d4a9885a327ce166ac45d749310d62261dc9045113d621e37084cf0dbd61be0f387212cb261bc3738f5f0dce4dfc96a8047021e3fac1e784032d6157d61aa95f4b0df5be4b2c86e703ce3d7cb2c871f03ce61bc37388150e1e0654c42c7530f2e6202c41c80f072562065048c7110665faa96ac7bb25a9408eb319022ae931914ba4586facf220545008c230e42079c373937f30de1c3c86081a7032a20cc3a98aff163a2ce43dd81d127aa011c17a8395021e0f3c1c7587f8b8e02b42fd587d9c1e171ac3dc6430b3561e619e8adeb0ef166c2d180870bf161ce32492c6b0df1ba4a5f5869a4e254c2883c03b220d5ce65ec8b9315fa2dfc58d8b3715ba34c618c81d11a61332657c8b3303a23322b22cbdb15fe2fb45b58b392c8a2c721c0c261079907fe5c18bc7238e2faa0f3c3810a22079c0ff8480a3132da41d38b1a83ff07fc8c453a795de2e7c7698b288e0b5ce4b8541ff8e0a1bec0f383810a2247540ff5031901e182c93846039712153c5b741ffa0621bec0f38603070214440ff845930de61a432c810d02724fc41c6886f101e4e9ac34c64730d200f2c37c6212e1620d4266586b9ad21b34b82570da8820b1c7995031870214440ff970d007a043409c9030ae1b07fc1c086fb30dd5ba657681d1164d13365f08f4d171d08562af821483cf61ac0f398730c060e0428896e9243e55d4c3581ff10de1e5c435887510424ddc32195310b32192c2c9862108b20dcc610847d099a1cbcc1e860d021e063407c974f016a419c167822f07160e54186894510a2287c7c289d52c5a5c32c3ac92f03d15ba62ba96e898434b1c1638255184161ce1c086432a62180c28881ff30d661cc8c482cf045e0e2caa595aeb0e707fcc35860326ed61c60ec979ab0df5964c34d8690ca561ae1c081ff23125964a9882330dd661aac36d54b207d61aea98875730d31834c1e586798e63092c32c54f1701618ebce8be8b0b3552c1c74f559eaa26f2c29cb7b177e3b145ea584f967e2d1c7628b4ab09b2cfc5758b79164a30945ab5849af862f12b35c0f106dd180e1c081ff2312144430198452cd61202c22c6072a6260f61679270b027604c58e581590fa6052c19c5e7289d60ae7478afeafef5f0431997f6b0272e045ca8aff17a22f145548adeadc35b845b257fdb0a62efabbec2c7076e0d5cb26c38b04fa11222cbd54b0b2e00f2a6fd3d929bd58ce9ed977c99932dec57c8cc915b1554eaa986dcab03099cac087fd0dc1575e5938e1f15993dd67ba8b489e2728046cf9776984351041c545978456604a241cb7b184259321c0c48303fe5ff41c0978f2cb11326a588d1e8703462478984832ffa449430e8381021a469c32d83952c660dcc2cb81ff08b260f434b8693008e611cc1988110332067caeb848108fe00ec264872f079a21d46658f81128a0d8c41a8b17308a2e3aaebc4592bae1324397859f281660ac4a28835162e2abc5398bd517962be4599898317bd5c36b8690ad1da62bd2aebc47d0e6a00ec1e683b1055e0d84aeb584790e23eeac22cb3317422a0456c583daffa5962c02cf6b2cbd3c4ebfe8483231207fc7899665059e54fa789d125234e596434b82cf1e26011abfec48323125ff4c1e86170c3255ec640810f04c213ac3759804b07b07fcc1e9188affb46240ff903e9b1707442558d8b12e941064389040ac6758cc8c481ff2ffa60f6c1e82a48e9f2034309874ea07f0b3c81f58418f6e1a64bc1583d8c263fae1678feaaffb58cc8c484832af608cc30c810f0c2e13ac0ff8ec71902098437590bb2146011abc6c1d905215d1e6ec8ba8ae1b2f6cb168bc8ac6758ccb2c567583b60c2c10581a4ac675c34241918903fe5ff408796332e8e1cb48f99675008e1efcbb5c23503b20ac41485747ac664624241970d0b2e07fc39b84c52e8e5ff408682cf06e6116462c87bf046a0e2c1ca975d079a0ab414881df2ed3251441a8cf2aebb1efc43c9768ae8f120c0ff978eac674624241970d0b2e07fc39987310992))) (q (q (ReplayFast.packedGroup 6 0x105c40b8a0918e2639c5018d851b6e159c7298675232e47dcc6c4675902e2804671883f082e282463898f531ce280c6c28db7141a229c6cf8cf10ace394c4199539163a5db442e8c270f5e2ce433a8ba731e616b497283b51872108409f8c0ea3ef5db4a9c8b1ca2db282c4df8a031b0a05c4a6686b722a313dc3784249849259e2729c78103ce63b24f0d8d51871092612494868ceb159c2e88cd1016257ec8b687830fde632a124c8150cea639432d836d2cb21cdc1248327067a20ccb338b3923ee2b7a4a7c5530d6d09265048c7131ea639c5018d851b6e282c6bf8d451b1a33c439d84a30f9e394c4198ab9172a2dac5e2866b0cda4544221802b005a253c0d5824911561bd40fc81f108c6006c0e581d113c24f0c59c8b1d00de0b1419f8581061e1aa4915c093018d45b6502849b2f0545465048c7131ea639c5018d851b6e33c4335916c9ca7282463898f531ce280c6c28db7141a229c6a28cf1094620cc55c8b95178a19acc6b98d922d919d640a836d0e6e159cc72865b2cb2280c5048a0d1b0a351463888a731b663a4c769151106663d40bf8b6b2eda0ce433a417f910655fc91587970fce1ee43dd8ed3008e2ce40bf8e52b1eb073c3d88716aedb0f3cbb69441207d19d65048c7131ce280c6c28db7141a229c67898d931ee2e9c33a98f4b1ef196c2e88a05090a215438a58f5972a2e9cc79867725ca30eac6cca0d114e280c6c298d8b1e72e54235970b31c7140437851518ace0f5c19c833d151e638c53d43d780ae014c8a881f7034e074454383d72cfa2a3a1ebc05700aa0f5c212522b8ace220cc798783245563ce01e8185311563c6abf82c507de51341c598ef846600f2c76c78109d2191428b43d780ae01541e783d7084e2a2cc75c395207d63a65048c7131ce280c6c28db71a8a484c4198b1d24522e52c73c01300221c62909ca830666484ac72c36d31bd638e2f5960eb1c313a428b58df90662f42c6ec8ed111e041c9a2587b8aea1774c3d58db88b23b7c0f3513798720ed489b8c0eb1b352444a758d7867219b433583df22da230c4a781ab0492093c45781f91342006a8b6c66d22d9635623587750de1634e0b786b68a47148c22a477b86661dec4f188bb00fa0b6a914c1ad0666205c5018d850dea118c6c68a892a6e48a24f0c33308862784a9b877aaa7306b419988171406361437a84631b1a2a241bf9229aa7248a416d58d1829a633e0938188b19b190ca1558cbae921b6aa42c1ad290963262e58a04b18f17242cd58c58126032aacbc03b2b2d630e7698ae6b1832a4438a58bf96f22f5c72d8bbcb17b2f7c5df90f70fad62b618a98ad215d62ee02586851f4562e62bb867f0ba216fac5bc6e70eb606e438758b58bca300a92cc1c50dce496438758b38e061e14a1e58ad81060bb2601c57518055cb60cd81df2e5961be2e384bd0b8131b63ad8c6ca33722bc8cd51f1999254c48f8436d86da61bcb6e58a3891e4c3ac4ec83916a962462ba8089312161be1b696688aab22744c58554ae7305240a180ca8aab12bc25884f70aa95ac60a58a8cac1715d43219828a59b15dc90bc6e91ee136b657383271641322e38081e686db61bc3ad86f90e065ce4b2c8785251e1e1c08c810d242e0db416594bf3102322c393960b1b5a0e54b7d90c52226280c5048a0d1a7236347a988a72d622af452c8a7917ba2fc45808b6d163e2fac4288ef90542578427c87d9084e0dfc13c87a125995ac65048f5310662f6c57f8b6b17d20a843cf87d8ac17043431081392e920e341e7960b22265beab05ca031a7262745008ce3106659e45f496670f3e2172645c10d310252fc90b875b2c165bec90b810d2d622f745c1980f1752205c5048a0118e2367c645865b1bb16206aa595c0ad6320cc5ed8b1d16d62fa43cf98811ba9582e08681392b825becc518815301e6204b3c879f29e1485e08682c728825d0c6d6c3910e92582a1b6d86f2cb24a3c3c387852e721c0c38086f91b5a1c9cb7d810d02321d6c8618a031412280469c8d8d1ea6338c1b698b1242e62b455e8a5914f22fc45808b6d2d622c7c59d8beb05420e9c01a8ef907b60f643ec81a90a3e13e461d58b1aa96582c3a498af859e0e42c56c10d110e62ac32d957b248215dc098988b259320ccb33436da186280c69c862102725d24442921725925ac41e7836d27e209f415f52c990662f6c57f8b3917d21e7c97a5217b13a20cc59c964507ba2daa6d6cdad2df538fe2a792169b5b04343ad8dad2a9638fc920960b0e9213acc2c92c931530fc4023560b8c3a203c9c9c23b07214906abd861b101e1d241c84e3f8e72046431081330c965d2405c8885102a4e4c5018a01079e0fcc1f88cf11a72308c9208abd14b229e45ee8bf117062c7c59d96d517d62f1c023885118a638fc17a8edb0a320eb40a481d322cd49064199241163a0c7459c4dad821a1d6c5f98817140628245008d3918e2367cc518dad17ba2fc45c18b6d163e0e9c9e78c8b0cb662a49168b970c663764b058c3eb153196c2bb9746991755ec30d880f0aee1d2464596969b5b1d6c5f998a3102e28046718a0918e2221c0868dad0e9213ac2b598ab0cb662a2c55d4f110662f6c59c8b6b0f3e53eac54c10d2af6203c1c881310dc249026d6c61d0aee53c44198bdb170236b45d358a3902e280c69c86212e92) (ReplayFast.packedGroup 6 0x63941528753021e13a43f187e5072651040a88403163e1b8459d8bc727aa491c31986ef279d645e5f88395106a2f943108139116a645ca2085070549645e58f980f102e280c6788d8d18c20b5c5c181ad0e5a2c02c8ac12517e241e40928bf11d1a644e11d82cf207e0e440ab9911821a643e45a98e4b21b049467d8beea7270b1c9c94ceb8dea33ac01a513382be44cac85c287071964260f38516b20b1394c828516b20f044430d59058fc214fac81c94105f56406115838a98f3113422486c3030e0c54010881b18f2135285fc8b50f7642fac7fd54b07e21132c7ec32f245963ee1cb832f083d5be602c80550d6d0496b2c81252df1401e1669006a5930f3c188412586da0494c6f4a2799ce2e9a092d669144e04946cb8feb0fc2373e08798e4824b20cc96488151402367c092872d1b9e280c6c29777079e21743cb86eb0476325416790a10ea613ac01b875b02fe1bcc34a81a7008a5aeac7cd53131ef1e0c89d4a9b80b2014c54d848f096163d616583ef222b552c9094dcf9b9e5be2729c5651ca5373e39d836d024a1cb43e7883314ae2ae45e88b81172a373c2348e7b102a09345018cf118c25edc2809114a5934b24b7c53038f064c0a964d2c92cb163c61de81c12edb0b1c1724dcf9b9e5db2c76c037058e0ef49aec1c12c4d213e3b28775109e2abc5288b7b171e11a431e8db9187222b44c4801926b94b2696496689f5b5d2436d86e10306049c7d685f6b1cb1bac9bf98e4b1d304dcba1820b05cd37c60d38df0b1cb011c3dd97829a2b220c68a58d9836a08c413358b190722cfa964c65b06da049439692c90eb61e0c0bf881514063614419988597a25db65c08de3172952ee0869749248204c437052c986da637c09292c92cf2196c0bf9303046600ecbb652c9824a1cb432d94bb102a280c6788a0918e26214c58957b0aee4b22c58c23b0cb66364c588658b1b3043409c98aeb1af51ec2748756b197043430f58b189d21d543ab87b90f766254405861ea8f70b1ca3d803cb10b62145bc8b8d2f6a3182c42c2330dd60b3c89d8e052f3552eeb3c81e70cb6049439694bb31625d24abd880b0aee205411d9884b1635a54119976d856e5db437581b5059e44ec0d287970396076c5f98d4cb0f31bac96a8046aedb552cbb6586d90161824329516b970245ac5ca576d836a099aa5dc1e729765a562b298eca97752ec104821128854c0e1de82b7260555f64058588a9770b1ca209303007a04349c953038466070413343b38d5e30e428d8989076539d62be9206824b0494b7c4d978dd60b3c85d46b3854a40fc274954a87af00bc61c898b07ad0f863d7930287af303c2a98e748767303c2a981690d6504961b6812531bd05fea98957c824b0db439b965902fe21543e783e107661d6c3c187ef0fe222d4a9883d70cea049457b8a89162904961b687370cea45e4a98875b2786365c092911318f331e4c6d53c3960a2a245734d97821a62c233ad5310aea6244044969487af1774372812f24390eceb3c965902fe4f0c0f383e106da1cdc42a87cf024a105cb34883f1066295c55c8aff07ae2c74b2d83331512205c5018d851b1a1bd4a9b82db05ae13fc09083b287af62d4c3c8674824b1cec4198c4114ae2ae457f8b6b2976282463898f5024a2c74b2d8d96824b2bfc5b594bb141a229c50589bf06722ae453b8a5705a25db4c5a8adf1d7205c48d18421024a0f5aa15c2c72882484a9e1c1e706da61ec39b43e186da1cdcb2c817f10aa0f84b3c48558f0213a42b184730c92145a1f0d65902fe196c1f087832a6233243e28dcf31b64c321f0c36d0e6e59640bf865b278659a4419885515fe50ac5b583e10f721eec02383f330d950aea5d8a09290e31c465a43e18cb650acaa582cf07c1632602a80570849554e98697812d3154e62129441058e0f3c90954878cb66324b33542ba27655f21f0d53104660f843aa53c38aea17743218d112856554cc0387ef0fc60534bc1417f82fe59e26cbca89067252ec5018d851b1a0b5c1bf86f5074a13fc88a46c78a361c521f0c60d0721092627485630a2d05fe1b698df290e09240bf83e11b2e5f221f0cff707c205fcb2c96691066310440a8b6b140633c486786c7064e0ccc59c8b1d07de47de1db903e8d8f280c6c68d850e761f3c3638675208f1e0442bc4e905491dee65c8e428d8f295c58e965b1dd254dc3bd4675a3ee63c41e78c2716710f860bf824906da596439b94bb1406282c6c289bf31b65f247fb94bb141231c4c7a98e7140636146db8a0b137e33c419c841709461f3c4198c412a722c74a0790cf07ae0f8442b976d0e2a1e0427485630a2e1884357851b208d0f5e5008ce3107e2834453885d31b21ebc89b417f86da596439b85671ca60f5c19c833302fe1a1434086c682ff20545048c711066159c7298b6b02fe2c721ebd65906da1cdc2b38e5307ae1a1434092290cea1b1a8fbd57f058e47dc60a46c7acd220cc5b580471106552c3dd82b307e21b1c226522990662ae233acff7082e205c5048c7131ce280c6c28db72cd220cca9c8047163a08e4a2082c72eda0e2c613840116710f5e1b68817141a229c5048d452cb21cdc12483d70cea3fdc40b8a0918e2639c5018d851b6e159c729883316d605fc9148b1ca4270e348fbc38b021a63ba1ebc5671ca60f5c90946759fee)) (q (ReplayFast.packedGroup 6 0x61c2f5801f01f2135403580910a82160408c94b30c8300bc4d5864092e7196c2e88a048f4b0d4c41f8b53036e34022dfc31d05ed0f8611d81a4801704941b696fb0e621ccc00583e131be59e44198be916d61e7c2df8b1d1baa28245008c7119c636acb28848528fa521cc55885d079e0b2c375823b2ce916fe40a883317d21e7c5b58a03141228046c28c7119c6636c6d58da52ca262d424281cb058e51f42df865b232a21722dfc2c70aea05fc01d98f1077a08cca1583410722055c05998ab2cce172c2df43e186da637c1b681250e661cc4b7d800b0f4a59e47fb8815140628245008d8519e236347a98c7119c620ccb288be91b562f143cf912916d62c741978ab914ee295ca3e91352a6e22cc4b99667273e21741f093d307be110a4b9c4a30b4e25ccc5586eb297d25ce3cf91290cd619b42218973053260223d2d6790f4a196c4198be916d620543cf8a09140231c46718da52ca221740e582c723291e96c6f8ff710662fa45b58815178a1e7c5018a09140233c47a98c7119c6367c6d58da52ca2072c3d280332cce024cc55885d06824b223d2c2c703962fa43cf9129157229dc52b84a30b4e15dc8ca885d0f4a19b4a3e89730c4255ec0e08233240b1bac0d249738b023d34231849712de25cc4b6889d05321f6442d876f00e622ca8cac3cf07ba4d8459c400b824a221c1b696fb0e62002c44498df10662dac58e8dd51b9f280c6c298db30f522262ee86430aea582c90e859b0112131492e44bb84c2408a005c12506da5bec399800b0cb619fc34086852cf212ecc6f8ff7273e20545018a09140236146c68f5318e2338c6db98e707c253c4419879f23962dacc798b1d008e4f4c19782692a6e44d461d44bbadf64e7c40a8a09140231c46718d9f315616b41a0809329e259a46d2804703961004188400bacf20db4c6f966911120494b7d8ff700164e7c40a8a03141236146c68f5318e236dcc7394f128fa20cc3cf91cb1b5636945b598f3163a124c0e5832f059e1bac11d81a52a6e44d40d3920480170db409287310016221c2e886db09762812005d6fb0c425d2411f88151e9a280c504800b08d6118c6788f5318e21604c7394f110661e7c8e58b1d18a630ba444c8892cd131e6097813105cd27ae563883915bd22261b681252df61ccc3988815140633c47fb888913d651041df85612f0e13a4b2c49ebacb20b1c0db823b2c4e58841754889858e188432297490b0251040e0982085f70becb2c44398c8a158436d42fb8aee0becc4386192af6601c0a683bd0382011c37596bd207d0bee16386470c8a5d24a20935c824b373c0928bf105f61cb421c907917de2f745c188151402367c32d974717e21a4434a804707e23a343dd8d96887304945f89079024a0db45e98dcf0cb60bec3968b8308722fbc40a8a0317e22f746c28b6d13d62224c6d8a011b3e31e458f980f2e8e0e9c41a8be50aea1a4434a804705621eec11c8df7116a192c9164df7900a46543aa4c7997a61cb45c18b6d13d615d463c98772a624c0cb764c7997a6196c5c18bef178e205450589bf13d615d46bf95e515c20cec75c81710c421ad4986806b019a12a483e96a893d72e5c234924688730bec0928dcf0e5a2e0c5ee867f17522fbc32d932885f704945f8907906da1cdc251812516022fc46e7865b17a62fbc52c8abd13d610e45e382fb0af631e458f93e9035a0ccc54488170eb61dd43bb8a03140236146cf86f51bee2ea49fc9061a8fe41826fbc69531c931e65e982c7076e22fc40a974f14063614c6d91db0d4614d429e8c951d190bee6e7865b06da04945ee8bef172e18cc40a8a0b137e20d43588be505f62c7c199991885f7205450589bf1402367c6118a0319e20b1c1db88bf32220b1c1db88bf05a2105c32d95c11e162cec1e783f1064e074402382fb0d2204fca868ba8887327ac092836d0e6e2fc46e78bef0d021a144418567008e0acc6fb8b0117a631e421c4df785661d6c84787bb2d5531e63408685008e0fc45e982c7076e593463c8df7067e12145048c71210927ae1b68737094604945808bf11b9e196c5e98bdd17de296455e87cf16da6434b1483391376280c5048d851b1a31c4c6d919725a22f1cc8d94cb15c262d44f58b1ea9973ae40b886370c72532c35a591b8cb6296455e8b9731aa18cca0786af299730e44c485530a3e1b1a968cbef2c52280c5b68bf130f61a0434280470f9e2e5c7468e5325a25104c8d52d197a636345808bef067229e452c8abd163e532c96889e4b2370b1c7298239072251ec309810d217d373e0928bf11b9e41e2c89c5e5289d373e0928bf11b9e3a34c8990472a9564665e98bef102a280c58f935b17061cb45808a89035a212c689574f8c9654c441a8be5116a08ccba78390b22f06640ca98d6b22b363401a494f916630e4221898902d2253a968c1ad25a1373e092836d17a62f745f8990d143e64546e790789eff072c6a64dcf97e20e5441a8be517de3dfc0bf878304c209741de8b1f301e645c6e78d64b22f2fbc40b8a031b1a2fc441a8be502fe1e0c01d85750c86222416b81ad16021cb4ba7861f09d615a440287970e9635340e5889f859e227aba7c60d2e9d3dfe5f88395106a2f945b68bef172e645cc8c875b0fde1fc413288b510a252ec7bf591997e20e5441a8be504761bac6408b9717de) (q (ReplayFast.packedGroup 6 0x22c44b55199a1ba167a8cac32307b63cea80bcb051bca2b1a807cb05066a2b1a749ca2b10b938ee2ba8e2f8bca166a6e7c5751c5d31be130825d042d0db633394fa85f71e7c37989c51b0a328c4f98715201e1f5a092c5772ad1047e27284a080175bec40a800b06da0494b7d8bd317d62fc45ee8733023e0bec5018a09140236146388c231ac620e40d38b5511125962502d311092626ae60982f8925326940bf48898dd608ec16781a50396076c38b8b3b2daa1e5c17a83cf1fe911163b58633102a51145018cf11a72160416a885085f72fac5e98bf12df60d4ca2281a705f5047e005811f178e04945f5836d17a62fc43b58bdd14f2296455e96fb0e62128c5b68445163e603c6ea83a71cd6280c5048a01035e361469c8c711b3e32acc6d93cf0c4218cc31b863919622e5c45b8c3900d615d44b4859d08da17942e58453270a2ea42d5871904ea462a222c00b023e2f1c0928beb06da2f4c5f88bdd2df61cc4251873303c611145708171102a0ceca228a03141228045058a0d034e36146388d9f1afe229cc6d883916aa22245d48929172e32f44d5806b30e64c324d5ca79157a078c06693bb278e007459d88ab301a110c1ca8299084d24a640a8a031b0a34e40b8876b0676283445394ed1402367c6118a0918e23d4c6789445034e29e452c8abd0c66251cc6a8581197a4c7475c806b072a19a4176940506822cea444c8151406361469c81710ed60cec50688a729da282c4df8d7f14123d4c52c8abd094617f42d3857711122e5c2e585a123b601ac31080cd263a45b400e83ab23d9222619d876b0c66251cc6a8eb9116622dc28e89ad115e19f400e9602888b002c08f8bc706da2f4c5f8812517d65bec398873306b22054a228a03034e36146788d3931b662d4222466daa1e54c2222cb970c664c741ca843998de0bb208fd6fb102a1a94092800b17d60db45e98bf10ed62f7452c8abd2df61ccc0f187310bfa280c5048a01141636146788d391b1a3d4c6388d9f1afe32ac6b198db023e2ea421c8b1f107206bc5aa89ab082e111457083351b7e2ac465e8929172e15d432185dd0b3a01ac86e8cb1278e0e5433c95c11d322cea222cbf106be061c2f5801f01f21114c3d8b96888b01ac58f857b0b021114048884d007232c4c4096d48873002c5f8836d17a604945f58a031b0a358c0d387330cda002c08f8ba917e20db45e98bdd024a2fac5018d851ac6069cc6d8a0d114e282c6bf8a011b3e28246388f530d4a1dac53c8a59157a5bec39884a30e66078c5b68887107222245aa8b9731aa32f421c8ae10676251c50285ad0b56026c04b8dcf28de23226e7c8b31872110c4c487a30aa249aa502c6a5094617f432d8973047e38840b1988a928f18f44a34973916630e44d688ad0cf20074b9c443986b217ac00f84390cb616b42d58093090a4ecc07b44398bd60d6421c9442823f0db40058bd314063614c6d8bf1024a2fac6b18cab1402308c69c86a50ed65bec39887330bfa15dc33f85d1023e2c7c41c81af16aa26acb2c8a0515c22ac45cb864312e63442558cdb9109a3722494c9af136a30e449484f70fae38ec3ef4a05963e17441af8187003e4dcc07c80f716765b54035809305ee32c4b02823b079e405a4d5cb1f14b22af45b6980f074e4f3c65884fd024615f44d4411f86da04940058bf117a62fac6c28d63034e1ccc08f866d86a60bee6809078823f0db409287310cfe002c5f88733110e20e444482fb16a9002e1b6800b31bd00ae02090b923ad002e08f800b024a0db4b7d8733005653c440a88331402338c5048c7117b6599c5d3879f1b4a3a4c0fdc9ab10b900ae092811f00160db4b7d87310e6607ec40a802b29e219b45048a0118e2338c41d883317b62b7c58e8be30f3e369419a885d039659a41e786eb207e08ec167839515620692336d6790f3e20cc5e28adf163a0cd46ef8a03141236346388dab090a521c7fb807b1aae3b5c6e486ef0d4e49aa0fdc36d024a1ccc39896fb0016047c01585d910662c743368817063a2ce48cc80af0d221a540fd80468cdb0db409287330e62047ca78883317b61e7c00f85d9140628246c28f5318e2636c6d5848528fa59a426a85411e021f5c3ad82a4805700aca7896790f3e20545008ce310ba51f4b3483cf23ed19ae1648dce80574654502967906a60b442bb85a70946078c3cf883314ae29dc55c8bc515be19ac3368815140628246c28cf11ea631c4c6d91291b5636940e59247167220fc0158b53172a172cc7895310b35491e16294b7061500ae19481d322d2230c01589712f72118c24b51958aee007c1648dcf2cf2176432d8577140a20545018a091b0a31c4c6d8dab1e063ab26e7d5e5322657c4b064a0590662fa208fc36d023e637a4b9d0dd0b39047eb3c800b024a0db4b7d87310e6620cc08f881517d21e7c5048a0118e2338c6cf8dab1b4a21742428973273e16b44d5c3cf0396024c17993bd167125ce2bb867f0ba216f208fc12506da5bec398811f1b9e20523d2c6dd098a61ea08fd6fb023e205233bc1d92b95047e0928ff710662fa43cf8ab914ee295c005836d2df61cc4251873303c617f45018a09141628346c28cf11ea631c46bf98db1b5612143d28b1d12e64e7cc7986770b52124c4d58adf00f60cd46f280c70192047c00e883f31ba22aa4d5c6a506be) (ReplayFast.packedGroup 6 0x572e5ea8ba1197a5702a81c6492a62192c39b800b18d6409c9b883cf080e572caf281c1258e1654a8155cb808e146411f873717e6205c5018a01141a361461188a72b8220d42ba8b6b16722c7417b94130126072c2e085cf036a5fcaae0cbcb17aa2f8c58b8aaf14e629445b28bbf16f62cccae38e4d2826074c7125569aad25b32abdcbc91bb22e72ab4c8432ef1555e3df8046aaa72f245bb8d1f173954f668f8b6e9ccf0444733550f97962e3c6308b7aa98b15dca6252998ace1a0cc438eed0bd6626c94c8039024e3e8aa86c40b10d1532e2ba94c58d2641acc4d93770f7e52fe02394b78d26056c0ab87050c3d521e0bb9684a8df2f545288b65177e2be456c919729954fa65ed8b95197a2f4471e8ab914ee295c5c098852eee123c68f84690ed219a438c82772f6e30ea9e1c35905d94ece5b28bbf15b22ccc7c4c17127751c16c37987c82ef002c3db87050fde3e240bb507b8d06191c0c286e09f13002c12488670d2e5094023417780161c143f781771f761edc62c88669a9f101c6cb41778e0a002c3db87ef20d61d6c0bb989b10ce196c34c977b0e5a3e2441c8d4f2e413e269e18b489e135bf43fc4d4f9ce2011a3fcc5750e9f1864b4c85a28e0b002c83d800b277a002c83d874f0ff21c142ba81e700161edc6a7861931c2554a6a7c70528de54c23a7c7050aea002ca3795312af6305cc20470580161edc382872d0e9e21e415d88051e12353c9de86970ad13c2601c93b29a9f1edc43c82490d06353caab886c8e9f002c3db8f0920d61d3c382872d102a28046cf8a2727924ef432d8f88a77b1edc4334f098e9e1c14396800b102a28046cf93c91e124ddc32d8693144e3e267c4909f9bb22f6a7c4cdd92de13c260bb87050e5a002c43b881514063634678874f078a1fe40f387b71f126384c7286eb22765e040a8840d213e04ec5f9806b1e122e545858b412e5e0b628fbcb390f0320e4590474f80161edc3c08d968e0b002c3a787b70e0941ee34c98e48e9f002c0bb874f31ca1a649bb840d2e4220e48d28b05233a2cf27c4c7b70dd61d4c3a881a11f111d3e0bb946f00161d3ca43810d20f5464e3a9880d072541eec728dcf88123faa3a7c00b0f6e5d24802874f31365ae4434474f90ae002c3a793770f031024c72474f90c61814909880d20f519d63a7937682ef05dc6e788b50f061e0476a867508f9373e0bb81e71b9e3b5601b98909b9f079c2ba800b1b9e00ec2748649290e47da6e7d3e90079368633a803c82ef002c0bb87ef1b421edc12488693136555a6d0c00b0f6e05dc3f7906b0fe2368439682c9036e1bac24f976110d2219c34c8045302136860058dcf0f6e05dc3f7906b102a280c69c8781116a1fc43ad87370946368424093bd2e424e7c1ca8ed5004217d426a909510cd3b5604191931da94ef6434989b1c394e7e98188509dab0bb418a83431da94c0e41c981ca3271bac16481950eb2219c3078810a2d31ac4be1506b8d26219a7e5c40d008d3b5640b8a0918e2280c6c297212de25c746db86f11072639c5458b4115ce2c843bdc4630ef536863c08783116a0b1c1df810d28f636840ca943d05d6020c1b7417780161edc0bb870590f26394124c3ff0d3221b20bbcdcf0016092476a86eb26fe05dc396849d102a283445387050bf65c1416481b731ca1a647e99377062a0d041e78fcb172a2e245ac8b4123262b327e5c8151406289c50688a7141231c46788d851e1201ac1758395296e1b5cbda857d091e5c3c37898030e3252449b191689e1316042c186d708d210be2178bd08e0b020c16481b71e1105de00587b70dd61d4c9bf819502ee0b24c728699277a3f4a0bbc73709463b5400587b70dd61d4c0ca8249007241ac6e787cf01060b24c72869902ee5e0409d8619072a15dcb94953d26ee205c1e78a0118463f2cb90939f2e42205c5018d3919ce28344538a0b137e28046cf8a0918e235146788d850e0a5c7442886ef0eee4c0a7e5cb8d16b23f2c5a04ed5801651bc76a5169902a282c6bf956f2dca28046cf8a0918e225ec5018cf1296e5ed436b97c11536639c79b8d1f1bb24e7c0a4852915be45a45e254b7a7923184b7b539f8c66495a981d20d1a5a5bc4b8e97c3273e32f4c6a98c910724b944a7914f15cd09261248039006e08eca3d4249a0d6002ca4393030491521e0f387b7007a13a4c7096ff0ff221a2124d06b03ce1cdc124803d28df002c9f4c7b7227541ae00587b720d621e437587510c0a21b41ff98e4a6c30fd44368607182941ae6e7800b20d61cdc9b08139059263a29e4d8b117014e8e0db82eca0d7373c00587b70e5a41ac9d1813702721bac9bf87530ea2065430282ed277b0dbc70e9376a76713a4a6253a3a20e3b54005506b8e5a373c835800aa73f2c8c6138ae8a70b309c590506b8f6e4d8409b813920d60d0c3758753032a5f641755361a20e3b56375909e99bb436c66e9197197a481a6e7c00b0f6e4e8a4b7c04f1729233e0428dce81ff20545018a09141a39b46c28f5318e206bc37891d708d6118c61c802f120e24944b788cf26ba0a8c3ec87df0f4242e407f93450142027c24b8ed4a6bb31c47a987a30e2e09b43ec52d1873e22ca964d3c9111d479e3d187d123ce303a482c9050886385c0ea525d80ea2a62923c13f02e947debbf930ca3af1bcc54c86f09163))))) (q (q (q (ReplayFast.packedGroup 6 0x137c427c57531b661dca988649106a07041de98f1258e603418a83590ecf01acb024295801610bc24194c5290e05dc3e78bcb17aa2abc5398a5116ca2efc5d08be3102a280c5048a0b1b0a31c46bf89bf31b61d9c251872d316a2be4a37956d15b2465c334866502e20a5431086370c724c3461c806b181e031c0e785a90e310a560b88a031b0a465c50688a7141626fc8b686b70aa6261c4c4844318720a540b54767974215d439b98772a6219240e083bd31e24b1cc06831506b201ac9d94483801605dc3e784830ece196c341884f0e5a3c4c40a8a0b137e5f248ef8a02909f002c21784830ece1a0c32d94c502ee1f3c83047678906002c217948702ee1f3c3b3872d2226280c42792990c422a9c8b593e9880a4dda427c7670e5a120c0bb884f1e2720d45e89113140636346c290c5106a553452b8a7715722e5458e8aff31e6118c3e393bf00ea30ba427d11314061f3c55791de8ecf120c005842f298a05dc3e785fd0e6e078c3b386a5109e137c789883517013c4e40a8a0326b6361441a8a5715722e5473dd88531e611a43b497b70c81213e5e58bd5162e2abc5288b8f16f62e8440a8e7b08d2123c5018a09035e1334bdb8d8519e225ec6f1920f109e1902537cbcb17aa2efc5c78b7b17425b34247846929021a9c2664767890620545008d9f141231c45018d85001610bca62948702ee1f3c3b393e914dd120e00584830d321a5c21794870e0b3eec023448389061cb4005948702ee1c143de96b926ed120e005842f299615d4a43817709061a0c321861723e63c4c40a8a09106a31c4ae04f1397c62c5c5b283a731f9120e005842f299605dc40a95f10cb63c4c241563b85965472af8c00b085e532c40a8a0918e2521c0bb8767106a57065ed8bd116d62e0458e8ba71a3e0cbc3cb93712be11d9e40a8a0d114e28046118a0918e2280c6c28bcb17aa2f8c58b8b65177e2dec5d08d1f065e1e5c9d8886d26e20f3ca8786652b8110bea43837302ee1f3c0058877085e196c349876705a258ec40a8a03141228045058a0d1b0a31c46cf89bf114e5f24b8784a30e5a337441a8a5714ee2f6c5e88b6b172a2f145d398f315fe503c2d683392c0232f48688c39305a44da66ec815141626fc5008d9f141231c45018cf11b0a2f2c5ea8be316ca2efc5c78af91742540cc6a833919ba1602b87c8151402367c5048c711406361424196752af755ec5bb563b858e002c43186990d2e15d4b1d88109ceb181cc344767801610bc349865b10ee05dc3e78767102a280c5048a01141636146c68c711b3e26fcbe4906109461cb486291df106a295c5ed8bd116d62e545e28b1d174e63cc57f954d277e1f1c65e8e74a3bf2f8c58b8a7314a22d945c7950313c9418640a8a011b3e280c2418a6f0dae5f0441a909e8ecf002c21786930cb621dc0bb857b102a280c5008a0b1b0a36346cf89bf2dfe128c3969061094615ec26f90c50d26196c41a8a5715722dac5e28b1d174e2bfcb2d87c7151259c43b393f908da25ac01783a523be0b7a830d0c51b0a2f2c5f18b17155e294457c8ba12c5a465c96581ad27f21dd483056ffaa1e3c4e41a8f12acf3347c24791e11fc61eacb28cc750e31543e5008d9f2d9910be00587e310ee521c0bb9371085e128c396950f2ca22054b3c96ab00162824638872d09461f8c9b8883514ae29dc55c8bdb16d62e9c59c8aff0646074438c849319715aae5048c7117962f545578a7314a22d945c78af91666540c266877b86461deab3cd3710aee31ac8138407008e126ca855651858e1cb43f193710fde079c43b8575102a62d4505836f215e35fcb3c96512d534c3417481bb2a6159e69b88c6b016661baa87c00b02ee521c3f1842f0e5a1c169b8870522d7444c5048c7109be20d45ed8b1d16722bfc769873d15111c165f18b1708af2d941d38cf2885f002ca4387e30fde079c3fd887702ee1cdc8b5842f08ae2054c768a03141228046c28cf118e2367c382950f09be59d69ad93e9af8220d49f48bc4aa1f540ca8747058aee31ac81386190c2e101c1c4804709ca51ea22bc00b0aea1c14c3b442fa2d61cdc00594870fc64dc43fd887702ee1f3c5f988171406115c53795030e0a57c42174705a6e215dc63590270c32185c1c38e0f0e0a20442de80b301be03740cc819f042d540ebfe8be288af002ca4387e326e22fcc8b581770aea359430b810f1c1e540c22b84df2be357c440b445797962f8c58b8b65065e20549d88456aa071c142de937125e545ae0bb86212a0620545018cf122d6543a9adc835172a2e04234970aa2d7137c41a916a94df29bc9ad8aa797c62c5c5578a7314a22d944f28b8e94df29345538a6f17a22e2c5b089e516254d6e41a8b9526b62e02a81c7370fde079c3fd87e3001621dca4381772a62192411f9503102a282c6bf845703825104c7892c7301a0c541ac965180d658a6b019621906a58165b58bc516722e9c7c48adeac074ecc5d04457941a229c5008d9f184628245018d8508ad57c641a8a5715722f6c5c08b39174e572e5048c71091e1c6468f87ab1402367c5018d850e7a3cdc378845d18e9115e63888770fc64dc49bb8bf3079e101c20495cb08ae137e41a8bd088af20d452b8a7715722f6c5b58bc51702011c59c8b1d174e123c9a185191c2e504c0e98f3b0886117422b84df1165) (ReplayFast.packedGroup 6 0x465c59c402b974e2f1440a8a0918e22f4438a8493092a3d4c894871714022ae453b8a5703a631d4609802b088603f447d8965117a11b403881b12ce1465e1a382cd061545ae8a7886e89a3002c0bb87330e624074446916b09a25bc2704c2b5088d1346868857510de1e5c3e18047232e359497d810b09d21d0c3a6803d03ce06d415a82670876382463784d10b35465e43787c3008e54c415a823f0c4204f43cb841703c620545018a09140234e47a98c711b3e438c1ca919723be1d6c41c8717169e2a2c5a18b2103a61f64bfc9422a3bf18845018d3921c60e54a9882b531b1465e1a38447029e45fa8b5c88d229f0ff4ba850d18aea172cc379705098242bc81387c3008e055430f8cc90dd61d0cbcc926ea15f0ff4a5f501da03a5a1225ec55b009614fc1bd9907097a049c36e4ead803e3ab280ec00b09d61f040bb804b203a40ac3758a12a0c35bc45ed502b80721454c83501d89d6002c3e094e49f732e546f28b1c909f1efc1fe886c8a57123c6128c731c8505de0bb800b109e40ac34b869920c24074374852b0fc23ee402350618efe61e2815c177109e002c8159061203a1ba429587e12d7221b2830c00b02ee213c815989b203b1fbc80e502b8dce1edc3bf8588a03b1ba42954e7b8f161e3c0868cc89b8b1b9c9bf4da18f6e1dfcbc14cdd8c321b8465cc14d2fa92aae0e3953130ed213e0bb8c8b0016213cb424a9382560f22537c149295927a6b7482f5164d24a65c696e92bad213e3db877f0ef51f9e6b2930d02ae5a623bdc6e714221d4a33ac3b730c256fa0bbc17700161dec3f38c592c6219d43f78fba8ceb08e43df840725aa19d43aa47fd98b21efc6a747e780164ddc005877b080e102402387e731351fce27589288fcf002c0bb877b080e10240238bed0fde5894b21477b82ee5bca39bc3a128b9120eb8d96fc885f19a46094295916a4dfa0bbc177308610bc005829510f253140bb87370d06521c1fa84830fce1cb440a8a0918e21dea241c87910da1e5c5ea8ba1102a282463884831a3e2be43968b7a8fcf1a0c43c935b0c424ea46e24737852a002ca4383f5085e21e440a8a0b137e28046cf8a0918e253140bb87e7154e1fcc39b84a30ef6196c34b86992f9220d452b8a7717b62bfc02387bf0b564d9c2498b39064e32e23bdc879106a2f6c3bd8afe8fe72a9c1fa88790e5a02e49ad97b50dae37648158d1e8fcf205450589bf1402367c5048c7112f6280c6788d8510f21f3c5ea8aaf14a22e3c5d08be3177e540cc128a6f31aa1604234872d197a2be48cb84830cb61ac4a3a86ae8907244c43684df166510be14a800b290e0fd4241842f10f220d45ed8aff102a2824638877b0d2e1a64382477b922621b459c84df8f2e3b4a241c42f00160a5443c94c50e5a20545048c71290e0fd441a8bdb17022e9c7778d1e885f002c14a88790aea53140bb8bd5174210bc3418643319a185c5bd91f3102a28246388d1f0f2e092443683f50ff110be0bb800b052a21e45f194c517422f2c2bd87cf10a620545018d8531b610bc39b84a32d0a0fd424183b730c2305480e844d0fe61f9c3fe82b910da4d846d084cd8c26145a241cbd5102a280c6c28af9232e28046cf8a0918e235145288aaf162e58b419981ad151251fc8a78775187200bc4f4896b08da114c65e87b30e2910be005829510f205dca628ba1102a28246388bd50e5a2dec68f87972d0a0fd4436865b2a1d0a5626684df099a002ca4384830d064fa4217829502ee213c39b84a32532188440a8a0918e220d452b8a7715722f6c5b58b9515fe2ce43bd970a909f133400584830d4a10bc14a94c50bfa1cb440a8a0326b628244bd8d850ece20d452b8b951cf62e023b3caab15362a4a266c00b290e120c34193e9085e0a54a6281770f9e214c5e58bd5155e29cc5288b65171e2e8440a8be31666280c5048a01064636146388d9f31aa32f43b38b7b0e5a4a6457c862103a2133438c846319711d9e2478d1f08d2378c38c82770f665edc3bb94b88907002ca43842f052a531440a8a03141228045058d8518e2367c4df87670e5a213c24186991a0e137c32d88352f922a9c52b8a7717b62dac5ca8bc515fe63cc59c85ad281e58048688cbd014a30ea241c84f0ece1cb414a842f09060b44a4384df00164fa4a628373106a205450688a71402367c5048c71140633c46c28aa714ae29dc55c8bdb16d62e545e28aff31e62ce419c960121a23b4c65e879710da0f3c9729136954f20d45d3484f8ece1cb42518295001610bca6281770f9e213c32d8cdc909f1d9c39684a3052a002c40a948702ee4fa4b554767852a002c21788151402367c504897b298a05dc53784df02ee002c21794c5052a2054504897b1402367c5378c7114063614b3a4295890610bca43800b0aea0a5434186431a226334c148617021e043439b81890dc21fc43f2850310da510401e83890382560214ac00b085e521c24182c7298a0a54553865b0d32213c39687671a0f1014ac3484f8e6e20545018a091402282c6c28c711b3e35fc4df884f2f9229345e48b77173a347c2478fe323c21eac38c809318ea072c6838b2e954f0a54005842f290e120c16394c5154e1cb49f487678ece137a789c0a515211d9e40a8a03141636146bf98db316a0dbc85796a9106a1d9a553c737102a280c5058d851afe)) (q (ReplayFast.packedGroup 6 0x204402381550c3e065c3a1870ea70b00ac4d28727087e1b9c3cb8575270a4ece57f8bdb10220b3497a8b38a70b00ac21f89a50e4e15d4373879726ff20441669830a2ef2b9c95e8b20934b002c0158c8b02ee1ce480e8815141231c421f87c30f821e5c8bb97eb191605dc39c879713494c0e09e8046a2ef002c2bb8047296e1274c3f97dea03b15d461e953119924c3430b84e90f8930f60e1912e934b20e492b8b4f167e20542a78a091ea662dc3eb443fad0a00ac6458177134a1ce480e843f001605dc07e8b39134a2bfc1938bdb03a21ce45a98ab914ae205461e8c27141228045d383e507c631c461182f90146427e5488718a03b1b9c97d937f0ff1269621f800b02ee03f459c802b19161c9c7b9856f134a40745c08bdb174e123c5e28ab914ae2e5440a930f1412280405280a312f631c46cf9837213e116c3328c130e31407637392fb1aca40743fc443f887e5a12857c49b2e0936b640686fd05c910fe005802b02ee03f421f90af0e4e30f440a8a0b137e4e149818417306220e492b8dad14c62d2c5a78a8b168645dc826538582ee42bc0158727001603f4446886d079e36b641c8b4b15ce36b49c24c3d8aee269424d8f03187942beb42800b005605dc7b9916b2b312696005857710ce26944464f738dce13ac3ac875103421e142b897611ee6127a21fc00b02ee566421f802b0016322c857886ea7532a2c97e537f8aea4bec8be8d65099e407297dc64b2a624a3c89782550ea542be2ba87e707fe192c32481ef1ccd4076085928f31c25e024d2d0af204d10fe0158c8b00961fe4325843e8e6313ac4d2443fad0a07be947877a81fb58f4437402b8016214c2fe80fd00561a940f78a5714ee2ae45ed88670f2e03fc40a8ba7141228046388d9f197a1c5c38a901d09264e8c59c81d318ea5a142d687c3008e04f4a56402b81fa05dc00581ef17d2295c53b8ab917b62f445a98bc500562e5440a8a09140228347a98c711b3e219c3cb91290e2e1c5480e93a31672074c07f8ba7092a124c63a85ad0cd210fc60740ff81fe21aa015c1ef16a605dc5f480fd0e66078c398800b25f61e5c80e93a3167220542bd8bdb17a22f1455c8a7714ae128c5018a09140236147a98c711846636c89487170e2a12149bf8ba7092a124ca708c7503a600ac1f28f3b0b7e0ca458e98b515bd00ae5e88ab914ee00ac221876f12ca11b437853a390d60a3c7e5537f8b965c1297dc0fd10ce002a62dc4eb142507be00580fd10d6219c07f828f0f2e0f3c80e804707fe103440a8a0918b631c40f796f10e2e20e438a8a8b16862c8424a92cf892631d280ec7c12d0903fe1478577296e324ca83804681fb20549678bdb17a2002c07f887b16d603f45ca8177203a1ccc3988a03141228045068d8519e236346388c231b3e229c97d8ba731e632f45ed887b16d62d4c55c8a7714ae2fa40f185fd26fe1e5c43087150e2e124c0e594e116725a143e180472b9a0b3456f830b06825b6a9bfcab914ee295c352886f079e35bc59c832329b64b942318f4d2f7254dc32052fb9402308c5048c7117b615dc2e897050b82121404987150f2e21bc1e794b7008e102c7bc8b38a59f5bc4b42800b01fe21ec07e901d02ee1cc439992cf10c24bec40a5377808e02ac162948ea5f71e5c35284a3141231c49bb92fb0f861e5c38b81cb008e0b34185948f04161bac0d2874d04625d24c0c5377941231c42e88cb52e094d86627825707914bee5008d9f184628246388f53140634e46c2883931ce2d2451f8b4f15162d0459e906316862c849ae98d50de232f4191846329b60f6c44e898b0aa21f7c14f8419280a18f487152cf801603fc43d80fd203a05dc43792cf25f620529adc15102b603da97dc86f1402367c6118a0918e2280c6c283cf1072639c5a48a3f15162d0459e906316861bc465e846329b62c846b7d5dd1add4b3e1e781770e621ccc00585770ba252dcc379705008a024c02384c10502102c62d8817062a2fcc8efc1b7042d316e5008c2310722cf47bc8b2081ff5a140bb888d01fa407439887330016477c3cb87c310c220545018a09140228346788d8d1ea631c462d8be914ae29dc55c8bdb17a22d4c5ca8bc5008e1c5c894813d0e2a072c8cb8b3901fe074c97d8ba7092a124c6078c75087f23143b78e6d06eb09143ec40ff839612145ca8b531846188407f8ba72e161254249858100d6072c09e8ab914ee295c8cb8b3918260dd40378b1d15be0d4c0db92a1003e10fa07fc621178a2e5455c8a7714ae1cec20b84a303c6214c2fe85772a0a171c8cb84e9015a2ce432c8adf023204dc09c832925422c7407f807b259d4bee2bb861902aa61ba950c35327454a6612592fca3bf05dc446901d22d6002a868c3532e310dd623192a1063a344c1ba8f3a98b705dc44680fd102a280c20b8d8519e234e441c8b49147e2d3c5458b4716826074a22844531aa1604871824b0f4b048497e44d189d2316a07ed68502ee1cc407e85dd1a22190c268814d0f4913463218f0881fb15d42bd901d02ee1cc4251873303c6002c446841721a213445f48bdb16a620545048c71229e03f46b2861709d221bc3cb87c30e2e011c0e5813d0216465c01e8b39047e00aa07ed14f17b6434440a8a0918e22d4c5f484170af6128c0f19531047e45ac3cb87c30e2e011c0e5813d0056) (q (ReplayFast.packedGroup 6 0x3b4aaa6c4691a3e3e7c4e9876f0eda5532815d71d1dea00acb12902b0e5e41e443988672d9f1e5cbce876b009e20e45a19287167d40ae77a962500561cd42f4907910e64b146ca88670f2e20e45a7906315ce2cf49288b209deb58940158ef517a22e547be872f20565a127becbc5174e2fa455c8a7714ae2e04234848f0a9e37d4c1b8f910cca19a44bb89751b0a328c65086f11a3e09347be502b9dea2f145e8962517d22d4c0158aff2d365c2c5b596cf20fa202c929804b0f8213ac2fb902b18b5494e16283451c3a351c9299775032602ac74f4ef5ad0a58940158ef50e5e20e45a08b3f169211a4be6515397462e6c5b88b850ed6519277ac8332c4a00ac41c8a3f169e2b9c5aa8a631692418c5a3981d22a62c840e8970b167a0c7cb87893b13aa3b4c3cb8ef510dd5c3e18f82a112aa27d450f8e151d1e3be498e92950f460eac85c570b90ea21ac43383fd07fe5caa8a9cb4915ce0d1483e96db10162cf48a98f851322358cb6b93c2a2a70b144fa8a1f1d1e4c743cb839510de0b9470e819522a55bf65c88aed164e49b45ac56db90ea244ab6bc1a700d65b5ab6cd07d068a3b24b2156ab90662f72b54d7ab17b9589601596851a6a5894b6e569d9af23092b43c5cd2b7d59d677589d2ace3388c04e83253206268ab37c5ed21bd590eb218e9eacd3061c2f680f728a6056c2254dbb88d20b9c172806b034e36eab21c193281956fe2bb95bf0b81589601596851a6a59a2af8c83917b557360b880ccaa9b33c42bf954d0b0557062e9857719a256fe2de8e0f2931561e02580390c8a1394c83558197aa20d45ed556d92762754ab6452b96a62e0457f8b6b0a562ce2ab6cd1f3099541e433950710d5088e111886caa9b048c320550fabe60922a5cd4b90b41541e4d28deaa933185ca4c861ea9d3027419282f8a9970f448ac54bf8b0249ce03e925c9427240c0d84609814601d4939402b80565bca268c80b0c12134450954b9ad32187aa47cb171c022d92a43c53709dd52065eb8b67166a309457d547f9742318c56c5475977e05c456c546f838a5d02a2ecdeb10d54fa65b2832316653e265a38b3d16422d0c7c48ac6a78716045a053b380965b629c2c40b10dd4dfe5898f2929d22c628bbc261025600f2862cb4b169e2b9c59e82a122ed40762a385250d5d3f3e5938b031bca2b127d6c4fd31c535061a180b499db4a742774c3d9f9e33b2015c02b2d09309e29b87c891eb21ec48947e78baa02ca25ecb4b169e2cfc5a18c1f169910fe36686168447190c3f341ef91ea05d20bcc87b284d00ae015843f03de002c373817704461ce425e87c3187a011c5f98c8b0e1e1e5c6138179276530f600581ef0f861e5c21f802b0dce05dc1118739097a309c6458047187a2fcc3878179837e05e25f9d28f0e86191c5f941798f2e1b9c38781a7032a06f43ab974909d2185401e8179311621ec43090c522260f140b08a03141204ec6c68f5300d6023c06a86dd0a820b6c58c8ae321f22c1a61ec6e726fd07be005843f00561b9c0bb82230e7212f461e81ef10ce21bc6b7887b2e4130f63738c8b00921dec381928f0f0e191c085916b0c36203c3a495dd2cbd07be005843f00561b9c0bb82230e7212f4645886710de21ec1e7877b03de01143818647187a41f440796330c361d240d24c3da22628344538839169e2b9c5828b3d074e578225ec7c109d61cc4ba484bc8bef1f046a0422380561c9c0bb843f184e1b9c645800b0bfa30f4ba48223093a40742fb8be917b62e045d38815091e2824500930f1ea631c46118d9f2eee05247d687970f861c6c02381cb22d6203c0dc81a50e8a1c3a8b5d7492942185a7d6cab914ee1a94429916b10de35bc5b583cf0ef62ce43ad832305ea074c28e94ac8bef002c21f802b0dce322c61e87272e9205dc61382230bee1f0c02381b90e1e4a3c3a18bf38216186a2fbc5f7101e002c21f802b0dce322c61e87272e9205dc6138223093a40748b5886f079e1dec38188151402308c7d695dd2d4e1d240d281cb040662cc41c8bf305ea2c827d6c1ef02321dec3c286e7008a4e14ab8840f050e06922fbc00b087e00ac3738c8b187a1c9cba48177184e088c24e901d0c2e186427494a12d3215ac01e81191f5a049c095887b0dba17dcbdf872710de1dec9c2870327854e1640a8a0912f61d9c50688a71402367c7a98a0319e20f3c3bd875b107228fc5318b4b169e2cfc5a08b43008e5de45828b3d295e3cdc13481490a3a0cbca048c3aa03b5d242bb982f0b8e5c14a5088110baa5a1a111c6e71916012c28c87c1300e13ac3bd880f0aee219c3ac861b320e21bc3ad8703093e21ec11180fb02320f3cb19853f0a8240745a98815163a2dac50183972cdd407640a8a03141228045068cf11ea6367c4538839147e298c5a58b4f15162cfc5a08b432ef22c1459e87df1e6e52bc0a4832f28120a6461d4c279916480480e8738934b14eca83443fad0a10fc3cb946f17b600ac4d2872715fe4e1440a8a0918e22804611800b0f821f0c023813d16a62ae452b8c8b02ee4fa45d3945d16720c9c0e88c2705f21c6c1f197a8a8df4e1401589a50e4e10fc00587c30f821e5c645817727d2011cc18945d8dce1034435888d2846203c7e884a10bea008426a8f010ada1e14286870f03265d12a11c6e72d394fa6373857730de) (ReplayFast.packedGroup 6 0x120e0bc962500562a942418c9b2aea5a8c7e58d2319761cbca5b448380562a942ba81792c4a120c2f1872f098a5a8c2a58b5317d22f4457f8b1d2cb6228459c8f9f06325c2c7758be313a65afa450cbc517a22fa4b6d8b6b13f20cac6b382a1072e364c4988d8d20ce0f3c6a2895326f621ac43781f1134220843e181cb15be5724023454bae3a58940bc802b09061cbca7e802b2c4a05e4241872f2d465e743b596db10722b9c5828b3d06565ada262c64330f6131495a8d11029a3c22241caa502f2589401591a71856120c5a98be917a22e045d38b1d178a153c2a58b3911422dac1cb91dd1a3e274c4ec89d51b1a25f44fa8035306e1bbc3eb51dd82f2120c58e854b167200acb128aa5234e2d4c4508b6b062e0e5c1e88b81174e30ac5e88be9157229dc52b85750f2e1e84433886f103e5b0cb8d85a100d60b64498892b12f6308cb56983691432e9c5c08bd1157229dc52b88752e160ec4435886720ce37acb9f8adf079e146418d96ce8a97120c5c0962517d200ac55291a718562f142a78ba716a605e458e848f17a22ae452b873503c615d4b6d8b6b072e228468f928913a627644ea8d851b1a25f44df89f531b660dc2a587d729661bbc99e82dd23ba1ada450d62509062fa40158aa5234e30ac3cb879910de2f8c205840d2d86011c32484eb0ae258da241d71d2d2600ac55291a702f2120c673876b185620e45908b3f160a2d1c247854f29722cf418b88a10f2e3c32450c3a70aea219c437881f2d861884b8d931d0b42228450f56c3ad863c22b67c9d313b636144a086f12d5b117479d54b990ea0ec4b85886b158e2d341e7809d0636545a639cc7313ed120eb49802b154a469c673876b185620e459f8b470a9e120c786cf0d1a3d120e2ba87970f32219c4378b4d103e102c2068047090613aca5c5693ac4a5e728d3c02b154a589483c8be917a22e045f88ba7091e36ac4e994b11b0a2f14c6d81ec985715d432181ed1e1247cc8d34aa582f2589401596a3154a30ac2bb8d230e5e61bc2eb85bd197652de43a97348dfb1bf45e64f9fae6e2d4a691c577296e00aa615c179154a5a8cb12802b18561cbc7cf8b5317a22bfc59c8b1d06320744b42970b16d6348ca0f4f9f80561cbca7e4c2bad4600acb1285fd1856295c55c8be917a22e545c08ba71efa1a944398e7f2a9930aeb8e96a300565894bce876b10722d0c5a08b3f08d25f347cf879718552a96b51802b02f258942fe96db1f96398c35292db10e60f3c43396930e5e2a945a98bd115fe2c745b593a31ace1f048334aa5ae3a5e743b5883915ce2cf45528b04ad271e5cb5696cf2e393f2e01585771f9661bc2eb80b10b7a126c65d8047104257be20591a09f9700acb4995bf103e21ac7388e5d1f95398eaf784a30e5e398c5a98a7715722fa45e88aff178a2e9c58e965b16d627e419582a1072e24c44958d8d1b2635146388d9f12a60f541e981f9197a26849054e63ae3a1cbcbce876b107260745738b3d1cc62c12af7d5ef2e3a013cbce876b10722d1ca328b3eaf3315dc30c86171c1e5bbabc3d7ad17d55dee5c88bcd1b122df2bbcca5715722fa45e88b81174e5534ba7cbe90f3e2fc2b56ca5715722fa45e88b95170255345d34fb99f722b7aaffc5150f2957be5e88f7d172955b65c88afb179a2cd456d8b19274f06b403d8ca48e6f1dac39b42fb97a22fc4b2d82faa33f2754ab693a699db1ba47b24c6f859241b4408819f18dd1f6e4358867276637aa37ed19f169105e60bc97312d091be63cd879917c90f9e37e86f9286d07b62ba86430bbe166a0bcc02b2c4a33b464587230e4a0f9c0bc8b5317d22e0457f96ad2d262f8c5d3973f0f32123c4ec89db13aa247c4a089f52bfe2ce429581d11c4621d41ab950f1b1e2b7c43588670bda0f3c8a78537178a0bd42a7928903da1f6c3ad8f5f10161bf430f96992bdd57fe1a282c52db606fca1b95ff28795ab63928aff0e462e04645970b0dce2dac1508ef516720744612831f127a3d4c6a281f103ee069c00b870f15be1d6c9478e592d5905e60bc9684ad2700acadf881f2a0d1dee5c7969316dd05e6ba783e7005633b464586e70ef64b6c43988670f861f040bc840f17e63d7a0bcc179008d59c624781d12ce11dee3bd857720f91dee1f3962519da5d3c3bd879700561c94bce87232e1620e45a18b4715ce2c8459f8b3d091e07449b6c54f05424db438d477b8056219c410877aa4db2bcc596926d16bd1dee645877b059262cab7ed6fd16815d3e0158ced068a5d3cb42569397125a4c5c2574f858a322cc5981bf286d56e661e8b4ca5134a2438a43e7ad0a00ac67687250e46322cb128ef52e9e41e4adc8be9174e2e0457f8bf116724a3c3cf848f03a20f9c38d967129622b7cb56d6ad17895d3e37385771ec95d1e05985c6ae8b2d0c5738b21158e123c0e88e231eba1c6ab9cc2c9131d5ab61ae85ed0106060cb0855b98dce3d7a77ac6e719160d1416298b31ebd33b677a95b919da5a6aadccef520f233b62bb802b2c4a33b439794b7ab7e207c435950710ce52dc72e95b899db15dc01596250e6a175cc3785bd0592526424d8cbb102221d43758ced2d5940ae2348b829deb589401585fd1dea1a948158b5314ae2ae45f48bd1172a2e9cb4d887310ce1e5caa68b810e5e17a457f92c51b2a2dac59c9719b0ce)))) (q (q (ReplayFast.packedGroup 6 0xd141628dfaab931b9c7b855119e06202c694856d0a625442ae0c4db094214eca88d3b310dd52de02595f324b621ba9e0c1970e154d4e1b291d8847b21c4435802b19221ef43df8d351f8e078492d880b101e06fc64c823d0349496e0ab90778c32496c30f4a439af238aa37ec6fd14864d4c83b4ca596722bfcb2d8ca4a6a74a14b4d52b79dd65a6a83bca43174e5a6c5218bdb17a22e5455c8a570dfa1a9401585fd10e6219c3cb88270bd22e04aa6956517d1290e37e8a430aee4d4c2e985c1107241da942c5770ba617049429352a0ef41dc942c873197543ae44085ed21d5290eb8e804f14861bf401588391696418c83b8b4310e6219c3cb9287167e17a483b90fd90e6209a724c34510511b46368975709b938ae1908e4894871bf443e90fd062a013c521834b25460d5c1b083632b824a145a48b2f173a2c4c56a8b77013a0e84715528590722c145738ac719fe2cfa521d0fd0dfa21f494285770ba61704ae0856714861b8c36d8133029e0622942c6fd21fa013c43e802b250a0d141a7835110722d245828ae7158e33fc9db8b3ea50b1bf487e804f062a20e45a48b3d16424a142f6835d06ca290c5828ae7256e2cfa942cb3d16862d2c43e802b158e4a1459f85e90ace4f0437192db1922626c0a89556a50b11a42478a951c462b9c4cd835b19e2382c5824a4390fa159c52186db01d65d5c94253c190fa159c37186db02665d240c4804b00924f0440488070f061f3287ec6fd005643f2a4dc09d03a2355287ec87d1051328618b831b15911bf6b518eeb2b921bf45a98bdb172a2f145b58be919423a1c58e834506b60d7459c8aff15be0f44b4e95609d0f2fa45b58bc516a60e5c7438adf06ca0d44b8a4e87872e0c540b8915900f60f4416c8b391b1a0d3c4a9949b15fd328637e8b6b17a22e545a995c9005620b48bb8adf21fa3284b128e8716713286ae486fd16d600ac4168b9517a245dc56f90fd178a05c45f48ed9296e2e0431091070a9e11a4a8886b71b3226ec0358f8505da069c650562586420f445ed8bc502e22fa455c8a57174e3df4631809d094624e449f893b19e235fc4aa90cf0196360c21092e5003a0e648f6517797b6176c2f78f7ca1fb2d4c58e839717d22f145ca802b22b201ec0b8832d079e0f4416c8b39126636346bf89531d6a03342138093002a0a4c150830d2b1e2bfa37ed5c921fa45dc1a2835b2de21bf487e917706b60d14ae49625168e49b69368bc0ac4b572487e9177068a0d6cb12835d287200acb4885771dce3c0c8a08839167e418ca325691ac4a20e45638ddb16415896b7e8b8ca2ef5c7492b802b105a57248bb85db0bde013cb78863322a65e747c898b0a2ef5bc402790fd0056572441c9063158e519459f8ed91bb62c84743c2c52c863a1c8bb94bd8c3e441c2839511297a19626edcb43167a05c45a7906314c62a2c51f8633013a0c84b1290e3252a0eac6ed89bb0d6e1ac42a3854d0cd222cc85c925f26ba24f26edcb43013a2a2c51f8f85132224ec4ce86f127860be417b8e992796376ab12cb43013a2a2c51f8a1f14463e144c8893b133a26fc37893c305f20bdc7f08e991bb7118c0378ddaa1fb5724b129257009e43f41b2835129f943f6319831521fa2cf45838ac92e5e265287ed0fd299258de41c8ac6ac4b495cae4802b10722d045a49063167a2c14a3294c9167e417c56355d98aee175c023815702b661f430f55c9ad46559669a9684a9732d5ca8f8b64a2ef508c17382e9253a45daa5bc02b105a176c2eb85772f323a1e30c8e87284704a404653ed952216aa9d3d2ab15bd4b0e5dd8b8915e62b4c9d38b2ca3bb5aac5ed50dfa4ae2f127e5d6672eed3e46247854f1f213ece5858b131b122c22691c3451d3d228e60c89f10fb9152e2f790de89072c7c5c18fb3160110765f2875d1d1e49843794179aaca3be2015d0612c4a00ac0bc848319161c8c39296a31a46152c0f688a31f962e0457f8ba7163a123c7cf83b12e161074aec4fcb9f965a128a3cb1916222c24b479691162d3f2eb12802b09061c8cb518d23114605e4645854b03da1c947e5970b1ee6207c2f3886b079e20e4bac4f738aea166c7b995309f972c648a3887510d6219c3e08fca9ee706f489748a38906152cb4285752845152eb12802b09061c8cb518d230e4a05e42a592db10e60f3c43387971ee647745c08aff174e2c7459c848f11454776b12802b09065a8c2a58f732d0a00ac3918d2325b621cc433828f0f2e1c943e08839167e011cba281510bda54628d3c31906622b127e5cb0515c62c0c9f6972f21b22c1a7b9c8731e132284b424c2b881a0a3cb95454b82f2589401584832d461c942a58c2b163a3e7c775d70b2d0930aeb12802b09061c8cb518d230a9605e439296852f3a30acb8588392dfa28fc5458b4314c62b9c5908b3f168e5f34c0e8b3d309e0c640e8845b05420e9c8aa807512c60f6442d918a92c7258ca094c2b80565c2c8a3454bad0a589401584830e465a8c69196db18562e043928aff16d62e9c2478179163a2d4c1cb8eeb0a962282775cbe905422f1456f95d925862682615d62500565a8cb6d8179090643f441c8b41168e2cf441a8b4d1142152c552d4c9158d228643588671ce21034b95454b80560d442a587c310c21f04c1a917e8a9700ac391886f1ee63872262d81f0961) (ReplayFast.packedGroup 6 0xec6104ee18b323b82b5dc2cf2d755716ae280f29d13188c74455058d265412a95c4052a554d0e1979342a0f721ec83d48cf8c96233a85fc037217d19ae2b9866aae6f1f0c6a757358b925e22b36c2c92cd95cbe43d9558ae3715cca3855478b4e551aa4ec6e929395136162944ca1431bac8504dfb882e37ea942c67f2509213e43c884e8a4713d42914bfb85a22feab7ec80b2f9d3e361648f8c88ab13d422a542d829a50b22dbc5b720e900c61328030ad9f0d7c55f56c39bca1abc35b866902e54cbe8f2846ea2970f540b4932e892354dc8eb876d229622cc3d08491111d015e02a8057084d5ab603e863522a95aae334936382d21ac29a4c7a326c61c5a964c7a1181d232e48f88cb0b561994271525da692452a3d8c075219e54dc92e802f1166261496443df87be1ec442e56a98f5a5a4e0e98716ace31de48ce55d990722daa6e2c77f1b895626437830d0f7e1ef4c1a556597922e345de8bd717aa1bf45bc53598b824d642e3550796222b0c581809d1ff950febf88b30a56f4b3c38b4d0b972e342c5f5504996be2d9437e8b569a172f4c5d48bdd178e3e445c146fd8eba519a180d1b31af227da11ec23d06024a14b514301847a15dc0159049062a0c041a58361287e5aa437e88270b8216f443f8093090a5e1cb6e91790f3e2c8457381d11a151bf618086fd047a50fc2bb802b0bae4adcac4543f805621d441393792a0d0c06a1f8300aa0f219ca83886b1cba1f0caec4e87972a3a1c58e4301847a1bf401583010aee4adcb42537990ce21acc4d87bf2bb10c068248315047a15dc37e802b0bae209c2e085bd0936559444594992ce21b9c4088301032e0674386870b096e1e1c3a1886f079e4de410d97531f3e5d4cb78969190722cf45a78b2115ce0e9c0e882a112c559c681a84ef0dd236a2ab2c23d0bae00ac41388712d4553be59c8c2515fd50fe11e86fd0aee33b2824d685047a1bf401590490aee4ada9fdcdb315a54ade3738811032e325a775c49d1c6d36a62848708943306fca1f405d943e28644c88c192702121402e4c5790ea20a2320d7a109fa190226fc07b0636315a11ec23d09be4ada3edd89b229d137e83c8eeb047b1bf426f8da916a61f6c11e91628fb736a45b58b9516a6137c0158b1d072e4fec3ed8f0915be36cc4988c712d3621cc45088270bd25cfa3edc6fd0fb65a6a9fdc4df0dfa00ac43e88270bd24fecb4254b78bda3ac26d4c6fd09be36a411e9078a8732d8c5ad8b2315922d5cb388ae8a62b17b41ae8830847b00ac96d887310ce392414787db047a103a6d4cda920f13c262f68f349b53137c43986fd1b523c243ed4bf38dc2633c30d47db805621cc41385e925b6219c14787db081e1b9c5f993149b53137c6d486fca7f71b9c3bf93158e121c2cb7591ba9b5336a483c4eb186ca20c26fdcca106422b0a6d4c87d00564b6c69a8c911fb220a4c4d87bf0bd217b470e840f06ce055c83b88dd901657b226fc4df2d3600ac37e84df11ba36a48ac8be9178a2e9c5b58b531bf62ce47588e1387a205c404e83211c5624fc49d8d7f12aa032cab08425002a2bfc1498e12a2b31ba4a1c4eb1954a2b7a6d4cc9110e21efc3de93a3047a011a46ec4df2d36137c5b58b53163a0e5c5ca8ba717b62f1455c8a7714ae1bf4015956517d23a1c4168eb105de3cec56f85ef1702123c2a796850dce237464b81a71b5225540c982cd03720c2c57f83cf21dd36a64978979262a0b7246ec6e70a9e3cec0158ec50cca19a446e89bb13ea1adc0b78da908b21194384875b0fae39643d193fa91bb123c4c8899d13aa314c2d78d1f014e1e8c46e4f3b872e05c403d832d22b236cc8aa83d507a624ac4998d8d1b3e26fc4a98fe1084e303c14f91209d631bf401584df172a2c745ed8bc516d65594743882d17d22d4c5d38ab914ee295c59c83d11bce2b7c2f78b812d0a2a4c3738ba7172a2d4c58e8b3907a20c5c1cb8ab914ee295c64b81a7006a364c498892b053e0a646388c231b3e448465e8e17181d2a4e1e88317072e4554762807d0cca19a45498955083e0a7c14c8c0f187211946d4d8390afd2a4e4c8893b0afe116c79d44df89be5bc24c7c77f1d61137e83c84df0dfa00ac6d4951129de0d14162882d0be650e440586e7296e263cb4c972905ce071c54954ef80561bf426f8da92a22013c41c8a3f15162d1cc0e8b43167a2c1459f8b4f091e153c41a97cd169a116423286e70e121d6c9e78a1f1442288c4bc8f53137e12c472c86b71df253baa88cfd910e2434c2f94da989be1bf40158da910722d1c59e8b3f16423a745a788350a9e2d34be686e708b21c3438481a7038a1d6c573831f1df2431448b89fc9d3b3f644388e9ca9df0a7c99e4da989be1bf40158839167a2c1459083a72d0a34d437397cd08b21c3438481a70eb600d46d4939ea97b1e8c53e5439837e325a26fc4df20f1263ea5e861889bf1bf4ab2883909be263c552c35d23b1263e01586fd1bf654445908b4316822cf4c0e8ac706420274552880b101e06fc4c7870d06b650e422c8ae72b8215fc0e88823131a21ac61194ee954b33b437e44df90722d0459e8b470dfa2c1426f8a351549137e41c8b3d160a0e9c5a38b412aca2d3c37e802b1642544418b94c9158e47642f783652b822b9c00a82a103a207dc4b1890d079e328c26f886e9bf7)) (q (ReplayFast.packedGroup 6 0x2f1c5b68bd30c66532457096b516760d4482f8b83091e11a46308f95090626344c981a70e56328c4bd9697095e072c00a821ca0bf1ca482f56b5972e2f1c1d38633157a29e452c8ba9062e4554b5696b51376287cb558851252a5c943ba88b30cca110c0e983d9282624e46c6877905ad5c9662886af09f6481c28f851b1e555ad65cb8bc70c66455455e8a79132224bcb29927305ad5896409805d25b3611c438989b2ece4b62af7d6b510d54f0e27598cb05294c5e08786190c3e141c8028391047613ba96cc8712d7221aa95bc4510502112a8dec833167139868de823d0d063982958c5e9134d46f6bf8823ca0ff21e43ed989b18b2453c54947db90f21f6c435405d80ba41fc5f64e3982e20c847158e39277541fe02e971e9bb71b9c8de405d9bb601727edcb3b16022b84bcf81d1064a02748384ddb9bb63984b928ddba56208f2612c51b240d0176830823d00ba30945a18b05168e376c95b8b4f262e41fc5aa8fdb0f3e53046a381cb01264b647fe5317868a08f434b86992fb14ade5a990791e271a5c34c980c9bb72d0c5a38b3d151628fc11e865b16424c5c5a78ddb16aa1e7c1ee885d145626744ea8ffd0b56125495b4ddba62e2d3c5908b3d168608f432d86970d32011c1348ddb15ce3c4c5a4981d2bde2d1a789cb43168e2a2c51f8a6316a66074b878991133a4f0c2d685ab00c63c4a6edcb3d168e2d3c5a18ddb303a57bec278eab154a2b1a6edcb4f16862d045a48df5167e35ac2f78b531bb62b1a98bcb2116862d045a38b3d047a196c5a9981d1d562b1c83c865b0d2e1a6443880471cc61efc140892d262e2cfc6288b48984b0174bfd8c2522f13fbe63a8c329d833a647608e2a984b08f434c8697300a196c6128839163a011c1a295ee984b20e45d38bc5157229dc5b58b1d008e2fa459c8269184a2bfcb1297771702267c4d1899d091e153c4bd894113763cac25886b51c561e8400c81691fdd30961508c25063e24f449f893b1a8a31c448f8955197a258470a8feeac4b2f145d38be90e5e35ac2f78adf1c2658945e85805a2f221c411e86990d2e196ca288fc7301a6012c08c75b1001603602398098816398ac02d805107214ae2958ba6b00b21c4496872910520c5441c8ba715fe2ce456f97fd83a20274839405d80ba5bcabfbcc231b3e385c9f655d1869a5742bc4c3610e5e20c2758c72b1d610176bc4805d0d065fdc73057f98e5e209abfbd78900ba5fc63419178afa717a42b393b500423d62bdbc2b12f6d000e237809700054c5e38e91571f9b201c7e6880080bb4184bc4805d2562398495891789c630ff471852b18d321a5c43a8047229e21a43e19684a2c70d8c2f79316a27b0ff4731c87115271efc434405daf1201745498b52908f211c6074a93af1201748b19789227a4ac402e865b0d2e1a64be98a93174d1bf63cc86fc95272dac7318a9306a25f66af780469d0f2c9486c8aea95270e5c1688bc514ae2ae45f48e8714ee2ce48ec831717025ddc549899b133e36344bd82d90afa60da731c2d12fb20d445e88e6322ee20b2becc39705a22f145f48e8717a25c546fa917720722e02be9d78900ba44f4be992b0afab0cb456257d3978a2dac52b8ab9174e2fa453b8f3b15bd5f3e1b2900c9c331e643ae8e18a88f1cbca23513daf12017489e8b52af9b1b9c3bf9662a27b45e4bc492b100ba1a5c34c88712f9a1c747ec8829174e44f42f7836506a214aabe6d78900ba21c434c86972562196cbe6892d174e011c5e88b810f7e11a46ec886913360a0414396851b0a3b7c6fb57cd90e21a6434b913d978a2dac56f8047072e44f43df8ef2a56301745ca492d8e5217bc7ec405da56220e45a1968520f22d04c0e8b470cb62cf4a0b83a72f9a1b9c5a7984f25562b1c51a8b210e4617bc34b8699008e09a48ab91d910be0c541b28ae7125a0a840e8856d12c60f6c02e939f0eb646e202ecb4f15ce2cf41d3915500ea2a2c51f8a63143e01744c8892f0f420dfc8b357cd9516298c8318b4921c6287c7c2899118a6475a287c50f0ad95ee602382cd1c3a5f4c40852b190722d0c5a08b3d303a41e45a3865b25562b1c1d386970d3221c402387bf10d20a042058b212d0a0c5c9588da116914ac66288b3f0e5220bc40092b115cd5ede3958800985f1884ba4858118a608fc61757ad8bd605f436f4c7d8bd6159c63e57ab911e23cc4b296c309ee153c2375793a19e4a448dacc39224246d2948c76f25215e2611e8b51107208f45f65207800e481a6c1c31f1b055c3e3b5970eaee30b3cc025643803e5dc2a9dc3732a7556ae05895aaa5970cac9655377ab4a4ddaafbc77f2bed336e19c8cda8df715dcb2143e78df60f9a99ec05526791be63e786f8a89b0efca26561f85ee0294051961ea80b1bdca0253af865a4eba89bd8c9226d0f5e86d83d6ab1b0c6cac65207a1b6481abc3c57b2fed44fe8e5913e92c337644b054ed8eee53b2a8ac5d12a294ba61ab92e89b4337146d04aab8aea2aaabb8c5e52ee144f6196913c92c70c5c4b154bb806e52eaafbc6e72bed546e18f951a8da31b3436853a9947e4ea2b26c3f12c995df61679888aeb30124bc9533d800a4cf2aa4c23b2a91568609b95a0ac234764b084c4d8e923132951c87f2545505e31a9416a5f71b9c97d519787f2465ababc3f12ef95d16c5690c09843) (q (ReplayFast.packedGroup 6 0x468ea64883315c124063018273102601744808fe59632611c438989b2322335634c840910d524064ea890126a65f3c43889fdacc21c52480c92f11ca27f41d3890127f527f65f48adf10e201ec19694492c092406392899129924e0456d84591bb620d456c460384e6204c02e8b8d16b22c2c7f2890112aa26ec4fa8a1f145627f43cc87a10f3e2e3c5cb86e72f262e549e78b890c6e18e41d3860319aa2bb419582a129163be266ad35319a9180e5c48a69152e29145b786031cb237040b490518cd21ad266aca69152e29145668125065a05c48048b27084e0f6c6e049fd96b22e247f291a315da0a8474787dd0c0627f451a8b272f260db45cb49fd97122d6457682a10fba15347478b0b0dda2b3466a89fd07460e941d39051172d468e7fb8b972f262e244fe8acd0fae4d4c30149fd82e22c2c1968a69148a2e54bc993cf106a2324ae387d90fae18e45c783cf053242e4b9b937b26052406409805d04e63f945858911125e24ec4bc899d1202204c02e8b8d0f3e2e5cbc98b950f421e8c8d18b5915da0a8419583a717122e34a9e920b16de39644f989fd2fa234e445393cf0d52109a905c0bd15da0cac5348a97094628d459396e91c2e482c0fb553d96b22bb4150832b074e29a45228acd19aa254c4ab8d391ea64f3c6df87df0d4e16b41bf809b2171468e409805d0e4a2e343cf8b970f322e3cb9b86e70f9e2d648d1836526a62dbc301848f096212ac00a84592b52064c38651a38f2e2b341968125164e468c9778c62a3472b3459390b10e26575a480c273102601745c689011fcd3d562a68f55234531867018c60a0a32a5c52288bb13c61df439d905092032d647f28b0b172a5e4ca9e8900af5f18e431b8dc0aa7b2e243348665074e27544978a69152e2914bd78acd2a7a2bb419582a11d1e3d5c4f986a92fe334e49e7553da6a654f2bd7d7af074e0cb40b88f571b7e37027abc7d91eae109a092cf6b069e049277fc54d0c6e1abc77f93ce92035e4c5ac8b95074e27545c48d1f16de24045768e8f13fa229c38b8cd5146a5ba2bc9cb950eb61d7cbf8490193aa2e2468f8b952f2624040b786390d6226e469c93cf106a1d6cbf8cb8f0dce5cdc2fb93aeaf2727544ce8a97148a23244f88c190e2e16b465e84930396024c63a979292030e9c48097d98ee25ebe2a686370fae5e7e7fd93ce9203078c5b788e5152e29143768c39117622b4480801d2f3e2c9c1658405146a0d3c566830d065a05c4c62579f925e06cc01a4fe597222e5496c8fe4af2731845935625b13651ceb5c80470d3221aa517c2a1282e2644497899d0b5651cc5168a2f1ea626fc3ec941106fe22ec4f1883b0ef951ce24a93d307be2a446078c5306fe4482a23c16d0d61498e51589f513761ad442e841b0fb948966968cfd1b6d454ec698c389cfb3614678979299573ad491285ac98c30b2c73e4a5b82e2468c1eb49dfa4c63ba248ec3dd062e587a304c3db2171152e0b896ab217201e452d8580885f02747c288e5133a275437893bb1d324f2c38b846300de10ba291c2990fb11386009800f00223552139c81300ba09cc58e8833163e49fcb9b90a105a748e48c842738c12204c02e82731892222c6308ba717b62e545b58a5714ee2ae4ba78bd117d22fc4b3394171efa3cac6558495092624bc4ce89d5006636940498c75039646f4165854b288e0c3c56f965b062a3b5a139c609102601741b985fd05a62e9c5e28bdb172a2dac52b8a7715722f445f48f7d23ea2f8c83391530f32277c4fa91290fb21f5c14f82990a8e09cc33494171e5622ec0178493123a261427082270e8109ce2a38799181e42e448d895d00fa505c8db8ddd0a4626343a08ca304e630ca9d7c047247310247ca515393aa24bc47289911f0a128c5e88bdb17d22f1455c8a5717c65a2475d8ef708b22bfc9d784850e5e2b7c8bb923885a7204c02e82d323ea335a169c60928e6204c02e96250ed60b4c50f9257106a18cc42893cf072a2d9485096b9207d0b4e3b58f851322358c37882d316be29945478633297d0b4e61f876b1f0a3ba4a6482d322a62bbc56797258bde39de3978e7685a718cc4ce89911f0a16048db8c53241a0b4ab12c83523ea2f7aafcd737008d51ce409805d106a2e3c8fad0a123af5ae4b9b905ea14313ac3e08c94a0bf011c7cac10f1fd5241638a87171d22125448289649d23347c38a9129092611b2655cf2b092a26ec4fa8a2b28220f7c9e9844323ea22ca630c83318922e5c53c8abd16da2f4c5f58633074e1dac4288a1f1f0a264465594bf1ac50b4e1d3876b263a358c8eb8a2505a6229c02b4609ac4a4c8c30496251026017482f8bf128fa13ac3dc8c948c135894991881300ba589430486a302b2057c6308bf11fd651f23d7c2cb1d220c4a304d62526465894409805d20be2e9c5f88bc517b62e545b58bd12cce51f43048b392eb6365c7ca8fea8c13505c55c8a7714ae1f3c1ee83172bf2188431886eb04765ad44aa8a2b07be21743cb87af21421d4c01b810d24820e5430484212fee05a44959472ad6b0c5c49d899d1c2e504c17b97af0b5557e618b83dd18a257e44dd8a2b0d5e5aac1ef885d0f5e110c4c3855325ce263461197f70002587aafcc991127626746298e17282616ac0e98a90a0bf5894630c83318c13e5608795f898c31f3c5ee8b971752) (ReplayFast.packedGroup 6 0x2ce451a8b80912737043ee41d797e2599ca7d40c18e4a4d4c5c086d7279e20d43ad8b7b00a71b9c7df402783c6009c060807b065a05c4029898d132e328c6cf88eb2fee48340eb8eb5019a025c449801c80a703040b8832d00f6078c3768053133e268c63888eb2fee2472060cae10cce20ec42e8ad907ba1b9c0928ac480a7468c69681e30dda2b7c03d832d02e23794705863108b223b406089d91afe0334029801d116222b49fc91210d4e52ccb1c40c182e20cb403d81e30dda5fdc458846f019a25ac47189031b1a0302476d7932b0503061968db31dae0e8c0d940278dda03044cd899f134633c463888eb3052532452e8026818303044c68997194623ac49a97f72bae60a41d386332d561c5c65e8db3146e29ec5628c13062e4b5a060c725018227646bf9829299218cc9c093cf106a11643ad8f7b15b1030696c920d0dda5fdcaeb8027065a53240b88e0b17d260a455c8b391fc24cbc470809d12ca308c92f4027afee34b4a0a8adf2fb218cc9c08c5321ad000e3018273102601744c8893b133a27540018b5f151e29945208b070dda5fdc0138b6d0cce3ff46ec85ab16ae12140608ae911da2b2451a8b23063202940e880a305ea0fa454848ed9bca382c04b930281832d5c0608ac90bde48ec22c98028183024c04e8c611645009ebfb8b5f160e2a3c5328a4116d6600c31984591bca314c564802715d258045b3888f11e62594060848f1bb21c6c3328f0e8183314cbfb91b70dda6034997854d13f626fcb614027a6a6347c5ab40038c0609cc409805d1202000c0138b1f133a2c443338dd9161228ec52f8a830f9e275437688ed15c60304a008ac281830a844ce86670b56124c24a8dd91ffa24444c88171066e025ca558f55151a435c0fb80c10b0523b64ce8b110cce376458487230b5612147fe809313aa23b46309506923b379470580cd0c6222c2476c365003e17bc713923b09b63acc23a804b0ad9237e5c18a351675009e0138069902630fc02e402793aa180c480800304e6204c02e83730bfa23b468f86ed145e24744ce920d132234b48db89d52fee25e44888069300a009c083832b054218c446f8a551862160a52ac8ab1166006c0d481f891bf275449786ed2fee11bc4b5837f005d041e3b38a35150d009e4ea980505420cac4ce920d132234b448886ed0afe314cbfb980d1e4e223c44c802702d222ac46f801b014e07dc9e58a8c80d3267490689911a5a46dc49d86ed062e385c52a863100d2160c03a81072dd207449698abc820f2c0453f810694ab267490689911a5a27542bf8c532fee6034013854d23ca5ba44fd8b01137e4f42517c99d241a264469689d511ca01ec0b88de51d6a382c31880972fee435c6ec8a550cce2c0248ec991234626749068d2d15c229ec5608667145d23b64ea8d1f102601741398603000624744ea899d11da28d45c193fb1ff923b613986030006204c02e891d11da5c9459248ed932234b44bc93530ece2e0c083c66707ba5ad2034c9d52fee15f423790d712ca028c03488ed020d38464198b82923b078c4ea88e513221bb448e807b065a05c46f28e0b019a18c4bfb8d1f11630074458846e923b264469689d5133a24ec5708a7b0cce3ff42d58093092a124c48e8c611589000e480860304e6204c02e800313222c7458893810c66160451d8a5f13aa25e437697f71c222b8cad88ac31f562754a00ca35280156c60b8806f1e4e421e24790869e4f223c4b290d7265e153479389fa9c2327544c88b1d16225fdc31985811c224d4c7d5cd1f161138460f18a3b14be2754561817100de575c5818d1f11ca37ec04e888f2b62032a001c81300ba09cc30197fb178a2ae452b893b0dda60b457f832b00063eac59c96e903a238427d5c9d5146a3eaa001c9d514ee295c472899115be3ee4bd0807b02e23ad431897f714aa000ac16c9d511ca60a49a98faab0532f1456f807b065a3ad4b028093059610141a7830caff72404409805d04e6180cbfd8c3eb03f116425757fb932218cc629899d241a4e0468c86ed2fb25feac06c6ed21ad60165758a3515c95fee4ea97f71a3e435abfbc4930e295f463748f6aabaf0d3c70191d2a82b2b6cc23887131363354a0a520b9ab22cd2480c9012646204c02e8c3f0c0624044c882731a5a482cbe8899d1276575abe8c9912702116474694f12f271c746ed520b8c06240413991a324154c0e31890d6a41726445f497a113fb1c749054901902601747f2881300ba09cc48089d50c064c0cbc989fd17821c7443890d323561c5a4fec9911a3227f2bc9cbe9125a3eaa4fec9d5132218cc9c08c5308b258045598afb2dd22cd451a89fcadd3275449d81d11c2e1c6ca0983d91521580638e887131361ba43868709032a1e3cb5c82cf291704341c95303902601741398901125e26443018d2d291623949818be915be611c438807b065a3ad4c4d96050126011c202953d821e1eba981c9d5132218cca64938118a62b6c53d8ac108b21c74c2388711bb6626c56c94152c0204f4c60490192024c8c48082730c064c0c62489911a5a267449d953d2baf2ae45f896671f9616ac51a84950926247459c553d8e4a26449c084592cb2376ca7853038c062404139892f2606522e5e28ad3074e36ca981d1a326054fee0498c60a6071c944c88be92f42482e22c8ddb2cb1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x483470b9381074e18cc18b915500ea001cb5688c312d20b4c32d886f079e459c3b9940926d24f3a169c6331d8a4fe423784ff1dfd07fe1d387a312aa26ec50f8057279e1f4c3e887730ee2107c3578c3909c2462a083c799102601743cb8107162e049458141078c6607fc4c889791a5a532462982d3020e29ea169c1ff133a48343d087a305a616b42d7866915210b4e1d38f9702d25aac0a389b9138634e44539493279d07fe3d087a30f2e26ec50f96ab279e1f443b987710d6e1abc270805502de196c6079371147a30e2060c79701822fa4c2388711922626cbb340c194ee2ae458e88530f2e0dcc2fe87990f461e845f181251672030449d8e17108d03065f18125167229dc55c885306e617f44dd80c12d56211a0d4c3a3217103064aa8b1d03fe2b7c18b8a771572295c318863506da030457f82a103a23854607912106fe06a48bd40c1943e26ec0f180c10a9e0b4a1b6c65b0cd21aa44378dc11ec10b4e2478dd90d6a267c0b4897b2336230a0ffc09d1bce4bbc6554125880a365a053c603102601741398003014e04944198b1f17d61c740ff82d3143e26444fe938085a718cc9e7875b07be3a320ffcabd14f218cc1b68a1f144626444ce89bf2702532462991712d561164570979311be2f9424787ad1f2e16ba092c27300061e5cba78bf10e3a44ac076c6e70efe46e2053c7cf0f461e843cf86f911165d3c58f8a5914f22af437383a7014e2644497893b236e4e0422c80ed006a385c0d38c0f0e1a1c8c3928b83160252bca9040eda9922b8431991b7157a29e452c88df1d8a52bcbe786692fb62c02053c633074e2af453c8a591376287cb55836d279e303c18b87730ee25ab461c4003902601740018b6b10662db48fa838480d313ac64a4029ae6e009e9bd905e800701a4409805d04e600a4013800313ea029c5718fe5163a3a3c93f875b0dce5cdc2fb82d2814f204c02e82730052009c00189f5137625543018125014e0c5c07683a70c66015cb5696ab22aa001c2708f2d1a3e19944e98cf11b1a52bc01a88930ef103b62478aff152a07449a68adf0e362fa44ec89db0e3a3f64c238871123e2504c4d88291bb20bd402380df01da196c1e79018814f123c0ff86332d56138468f94c913a62764678891f1a5a4e0462985af08b6029c42d88da83ff128c57f8b39269a23745f4412584e600a401380030c0607fc18b8a1f13ea255409283a70c664f3c41a805722aa1d6c27086ab09923b4c4e98d8d12011aae5758af90e460f7a092c2ef0dda295c57f8ab914ee2e04391812517d221c4496827b86ce20a2092c31713ea255474782a11c2a1f74355827b132a049213dc54d054207441d183a5117642e44f183d90efa1cfc13d41258a8e153418b82a11c2a5ab420f83d90886049485c46ab8c6a1ab4a6789fb217107fe1398029004e000c4fa89550c06204c02e81ff29921aac2649415120628d44968b3492072c945be88dd8e3a5442264c633074e5f6446484c88d57601456044c9a396138419582a12d5a45543ee8427000e01d435588b31e56124c44741ff95fe2e0459c88b10e46101456f81ff17d221c443586991a0d07fe1508e8f13421d6c1ca8061032a1ba43854029a64609cc01386030006287c4fa89bb1026017401484a3091e13245f88b0106da0e9c31993cf0656074441a96ab0eb61c6cb568be513a61b9c7968cf111ba1994a57871d03fd0db65f88b3b0c664f3c16588350eb62f9467482a509d618540ebd75b1fd500a63018027000628ac50f82731026017401481d706da18cc9e78b83106a1d6c3918be507bf1b9c46e402994560f7c48180290cce20cc42e947d17d22ce456f83cf0dce1dfc6e292d51956011c049953c87bf237c41988b0805328ac4fa89bb12aa00a41ef8bf116022b8448ec3a721f50f7e4fa91cb145626ec4aa866710664f4c1ef941124c6505c52b8aff14ee2b7c2a38dc121720e8c4d0402991be20cc8e586ed017a601446f832b1d1e0a84333883b27a60f7ca0887dd282e151c27080410886278c3be8029024b0dfc5198a54804f180c00189f51376204c02e80271506297c51d8125161224747f28b1d0a9e18cc3eb86b72d563b443b8816f0cca224a48ecb0909922c7a092c0271476297c3018003143e26ec4aa82731026017448e8fe526a62c74561863324fe05c437386b7024a2c0c6fd89fb0a961dcc94949fb87b20a64212491d804e000c51582731026017458f86671076217458b83dd0dce5c940928b0291bb0e9c385870908b2069c9c08cf70069009e1398603000628ac4fa881300ba009c46e891d1836123c69691b71a3e27646bf897d123e60a454d920f241a3764a6486650cd2224ca0a491d8992240e8d18bf091bb123c409805d06ca2374be788711dba123c69691b71206347c4e989d913b636344be891f12822a6c907920d1bb2385c33288932fea2fa42c083a71201240e8db8d2d091e347c4ec897d123e2a6c907920d1bb216bc33286690126482c449c54f1125237660d91b709922af453c848f0946237459d83171a3e274c4ec89db1b1a25f448f8941241e376470b866503fe1f3c0eb83a70c664554480c779006907fe55e8a7914b22fac6e081fe91bb128c392881300ba0b2c46e8ce92cb1009e409805d04e6180c00189bb13ea287c51580c1004d23b6165830a9163) (ReplayFast.packedGroup 6 0x3a644cd89a31b1a23acac649298e5e3f9c481882c92032fc41f7834b1b4623b404981cb00663d746d244e18006204c02e84e1037e40da270c81300ba138496c800309c2204c02e96590ef71b9c6e2877f25aa1b5e02383f30d651386001881300ba138436b887507ea543c825886b10d21a5c55b89fd12022c9c5c68b0b17222e3c576877b06325afc2a589db128224a2480c4e12b02204c02e8c3f0006138436b8875102601741fa886b0cb621a43cb89010c6620d44f049fd8696474a4f0cb1717be614c391854b19a62b6462e8b329203412c58e8aff1e5a2e04391854b19a62b7c8d397fd16711e9e0e890728daf5964270c81300ba47d42704609821a4a3a270c81300ba000c16784e08a970d8c8ec44e18dce08ec183954b24260e44086928f2e9600f2183c78510ad030618c81d120e61c5c7968f2b013a02944e989d913b631c424a8cf1137e245c51691b728221e9c2218a55053a22ca001c003102601740608306885f2a9c5d04307ae0e000e001881300ba4b644fe400790e23f1a001c901202a152c48080071026017400183072b024ae48338a2b2572610c83382c70c120c541ae84e1085d1826c218609145e1b5c1ca82e505ce069c0358d6319fa160236bd843145e1b5c428806b143e0ba47c28f2489c328bc9128609106a13845b28ad9155e2be459983a907563aac928970f0cca19a43d18f8513c2303a517cb6b17c62ce41b68afe8c1318cc3048b38885f560483398430dae61542be8a2b085e214451288a7106a2d94a3a905c885f2f8c3cc842e8daf560436b8a2b96be30dc596925115e51b5e46d86090b0226344c88ca3143e21445f196bf15fd1826a8186330f322dac9288afe860f2404003881300ba000c4fe878d058e0d1420291d31a8e066c0c9819f060e494c408839328863a7c34b84e50c1603549b8882d0a6264222a5c9fd0006204c02e835b0c1259b42a58405200d182648090148a97204c02e8c3f102601740018901000e27f483383953086182495c958106b61b5c3978d6b0bde152c3cb879916ca2f8c56c9475166621441908eab144a196c453935110dd152e2178851143e28847c289d51ea6358c38b8f150fb110be270922516d62ae459c8adf064205c47ab842f05320a7c4dd854b0d6d1b5e6c4959d11b91826bda97f52a061e6494386d71ad617bc91284e1187e18cc31a8b6b15722ce456f832102e23d5c2178299053e25544fa84210c121f5a4fec9012cb1278e5b5982b17d12406409805d000624044c7c2c70dd608ec4c7961d0f72011c0878391208e51024c7c7bb04725872480c81300ba47d437580071026017400182c70476222c48081a5131e5b640f0828b051a3fd24c7cfe710260174163835b1fa620bc6a48c49120618cc4198d0a920745dc5e849019026017400180071116312411d81a7036e06ecb6c991728f61d6caff8509192a420430d810f266e40fc1ca873f120220cc4288633172d240650f8f8510661bcc5e9473f9e462fc2083c7952bfe321a003c81300ba000c08380070e3a611c4388e9d31361cfc37482c707be1eb401e84ef037e011cba1810d0d32186a3d6c7891ff11cfe438871d1fb25e4c3db96232bed001e374800686db1e641b645138d5e20d487b40078f5a204c02e8003020e47d416382d3037e144c3918c8b286e1d6c3bd8901062a0d744238f33000e2f0461b8b2d15a646ac04e873e800f001c46fc8dd17b5211e01c8846800f18cc1ca944111be21442788007143e28845118a2512f226744ea8f53137e229c3b3920d2dc2426cb2396ab02e2027403c8fe1084e16bc6e09660920306fc1638f8d05ca01ac1ca88df987e560446e86331bae214246ecbe917022a145f148db9672224e41a8b328a271c2c38685132e1a211e01b87908f5b1ba4001881300ba041c2028d4701260d148e981cb23ea0b1c1698f6b0df6064c9298a19146a1a5c6459371286e1e5c3ad87ad0e7d1dee5c68b910ef62e5239fcbbd0e7e2d7a3d6d5810e7e2d9c5b2877d950a2d5a39fc71713b2275448f89f50b5e59842478e8f15d51aae37382c7037e0f82301c3451dea2862264c6331d550f7e01b81c71931041e083965886db5afc4e88e8e820f000c37381070e3a263a083c0031026041c02e427386ba09ca169c72506b6499a139c2c72882510c17381c7010600f20ffd4331671041e37382c7037e08ecc4987870f0a51ea02cc70f03ce1c2a001c81300ba000c02c80c1974e47d485b40a7805242da02cd7070007204c02e800323ba2f6c8fa939080ab00a420490a1008d000e409805d187e204c02e800300aa2dac02c92d923ea2d9c3cc8b6480b320cc5b640559026017413980030f2e180c0538853018201547f283a7020e07fc02c865b0cca19a46488ab314ea22744f788350f6507fe138827904ee258a02cc3a70c660c5c8aa88530f2e07fc497893b133a00d470b920d0b561c4c17a83cf106a21a402c887113722acc3bc41ff90a61e5c4dd96ab0d5e20d42a081ff00b1041e08386970d32011cc239737198507fe5398a7510e257da083cc9126e22cd202cd0db0d5e147c02bd43b0f650156409805d0f2e1bb43cc810700aa2c5cb9b80570d2e4e3202bd73710de1024034919080ab1e843d186330f2e0e9c18b96ad22aa001c0ff899112762674169805900aa015c8f486b685a7)) (q (ReplayFast.packedGroup 6 0x1b9c183856b0dba191cba4928f04665d2c8c940c1821e0b2c201839324e20e34ba4823b033662eca6080390799000e00185771bea1a4c11e92a50182175cb8285c1090a126c65d88711e06138402384072e6e409c3cb8ab7059e3844a808ee720ce0e5410480b31a06560438a89d31a7228bc42888352a0528be5178be88413175c1048c3123a6008441091408183000c6fa8693047a4a940608871298a4de44134a4187ea21aa060c0031bea1a4c11e8577018213845468f6114820b1c6858811016638dc9ac853b0c3e0664813837d28460baa520c0031bea1a4c11e80c109c22a34bcc9107009a0b047aa90a11ec22a3c520984320ce18841b98e0b1eba49fc2ed80b31c6e121429d9027079e37740078f7b155a2e327bdd56d25863dec54b898315d93dee6e894c929713d867aa80031bea1a4c11e8a8d2142610c0608a410aee419c2708f612e0a36ec7ae8e0f06ba41b430f837d2fbd3d862ed881f016641ac29d8e369ebb1a4c2bb97050b82121404997df079e377680a95811bba49fc7ae932b28ca45927aecb7d16ae2dec18b95169bbb2f145f48b810dfa2f8a547c6930aee33f46dd8023016638dc9ac853b0c3e219c8138387104620440cf821e951b000c6fa8693047a138406097991eaa011c2039737204e419c3cb82892aca4fc432c85071bba121438a89d513ea3234c5e88351dea2e52270cc6b08123e54af940c1800637d4349823d1eaa15dc165937101821e5c7ae84e130263d847bd90a120ce610c547883515193dee349840510d64dc455b849d23a6208cb824f6180964c5a7aec0031bea1a4c11e8405069e401a7aac0031bea1a4c791823c9e4f00e401b87949e4b29445398aaf18753c8e2bb8e109e2b358c5e94f0f963a2ce456f831b1dad3bd65e88be928ce2e0276ec5d7207108260578351041243fa767c2b103ba087a75fc63313d605c48b44eb796a653bc5b54df59bea5a8a759c72b19f93a761638f33021a3a4ec8583909c4f2f6c58e8b6b15fe3afc59c4e118dd21ae2270c577058e2044270834503323a7a554cb5715922ba45b08aa9160d382e5ca8bd1170211a44a24df5acb2000c6f3c5772ec937762bb96ef0c3d375e4c585529ba32b2c56c951f15a92a9e2bb85bd0b82126c5534dbb8aee16f42e08e0f1455358626d84d90a1615b2691d481169d342e1ae8dd09a071cbc67ec3651ba133de5ac8acd06422c9a655c72506b62862643cbbb17822dd46fc8bbe98c34cf435a4c51815e0d44b3f4c31869e40e260dc835177d30361a7900c954f491483b4a9b977e51d487b86b4951f2d648248b66948329045934a6593aa3d4c38a8b6314ca2f5220ecbdd16da2f4c5f58b0117ca1be4aed841d163e069c6914a8d962e2f7c4ef8af894ff067c1894695977e2f7c5bd8ad929ae2be2348c6910d2a011a53dc2cb08023ada532cbd715ee1d747474a5d862e0c7c5714a5596062ccc5918b352bb62b92520cb33165e2cc45968b350dfa2c9251bc31705ed28b60e1870a9457491430f49fd84765cb4152875311da13ac14787ca8393098c0e449e18aee16f4707861693bb0a0c10f49c784ca0f32480c0af1ac11386165917306a243fc348975a8413011418740c18bb615dc8b980af0d2212742e140a78dce3034304861c8007204c02e8003018208241fa80a7174d0826b8380c18006204c02e8209058e40dc1db80c107ea240a060cfe70412000c1ab881300ba0b1c1db82e7018240dc27081950722508c8b189012c9236ec708490197a236ec5c042098182204c02e92d92cb247747f3881300ba30fc060820909c2000c409805d06e6240431989292c92271c3338b1f16022cec0d68319090644748b18ae0938f18cc62889291c22458c4198fda925321fc39589dc920321fc58e8bd114ae599c494916317023f2c234899b128a3cb46c282bb0e561e5cc0886f08413204c02e800305960fbc82391148183000c409805d018240dc1db8357120221d41fa8c572eae1124104959a92030304001881300ba0b1c1db903723ba24041f78903832a0e2a480c4e1000603047f38c4906ae204c02e82c7076e0b9c0359037034e2404319858113263194b248d6329e1240600180c109c23f9c1ab881300ba0b1c1db82e7206e2f445f8966716725d3c7be8901138e065457f838b03a20f3c7674901a8462b7c60a8e99079e267474940c189c2000c409805d0182240443a83f510d6543c4348697156e1f244fe828313c2240c64649e186e62e3454b8a6901722c2c5c58b91172a2bb44c18b26920721d41fa886b0cb6560443a83f510d21e5c1b9890306c6610c9749225125218cc449883518ba2b62494cab91672278456f490390ea0fd443487971f02112422783bb03163cb448185ef2b392406b2c80c1902601748fa84e1000631247f380c10c66204c02e8373120220cc58f8bdd17a65c0452c8a79157a2fac6858b3b0ed60d844e38ae100f60c6c62e8de51bba45543328669132611ac1d783ad26ba30ea480cc490c660fbc165834b1b4623b488a8093039613c44198b1f17ba2f4c52c8a79157a2fac3b58d55092624045808ee9139a31946818a21236e314c42883ad185924061f79006818313847f38c490006204c02e837317b62c745e88a5717e2599c55c8a7717d25d3c6fa8b81120246f44f08adf06c603044948afe93c3) (ReplayFast.packedGroup 6 0x12c087860f0d7b263c3e6460f858e56dc2b2944107224dac12c974924821e4a046c003012221f413d9315058e07f405386bf0c1e11fc023855f193a1ee4476928b2e920234610460f858e23a4400944128561e4c94582631e6509ee0fe8091000621f4307827b0122000c05381fd0c1e202443e80c1008e157cadb87970f7220cc35e8b9690132e545e88b81163a2bfc67f8ade8f772d645b18b5b16ae4a1c5b046d5974e2e545ed8bd1250e2e02307c0910c1e000a35fc2bd04a609741c5447f80963e543e641fd8122000c43e872b296e008c0fe86810d0a011c158847f06b620c410f86bf051a201a23fc091000621f4a24872b296e07f43408685008e0ac4011847f266e201c35f882688ff0ac4395887d104e1afc40382cf040d07f6001809110fa1caca5b802303fa0ac423f835b03b2087a23fc09103fa0ac4024800310fa1caca5b80232892029c23f83cf266e5864bdb88e90436069c1319749007a1e4c0869241072a1b545cb8b8316da2f4c59d8b1f08d233aa23fc09103fa000c43e872b296e008c413847f021a1eec45a96588f77000c43e97b70d971eecb2c46bda11e3c2223fc47f0d7a5d240188c7e8d7b08d4c41861888ff0ac4395887d2f6e202414482070d9632041c74207809201341448ab707260e2c10d810d070107f6001809110fa3f1c001809110fa1caca5b8023289207f420980470abe23b43239749056e327412c8263138e086c0ce838a83fb0244395800310fa012c08786bd02a207f43e6820708fe1b843ff880704be5d2223fc5650d9662ea103c72b195907f600180910d7a0f3c087887d0e5652dca2481fd0f065d24681924083fb000c04886bd0006024443e872b296e51240538827105211fc15b820703fa45ac405880f07c111fe001847f2d2a0f3c087887d1002202436586192fd2203c1c88d03872a1b54547cb9717522cec7aa8b1e8dab46f441986cf974e2e5458e84df15bd1af6087804b10fa1caca5b94491f2a02dc3e68161104e1b3c36a9815317614243ff40a78122000c05386850d02011c104965888f72e5c5d48b3b163e2a0457042098efe1b9c96a40a7814e024438e800310fa082423d804d0abe104c54786bd11da191432397491a0609ea547c55f0e3a21f4a5b88ed0c8e5d243c782b7193923b637098d1031218640988ff288f7000c0488209014e11ec35e88ed008e2a3c6adc6450c8e340cba44a8f90fa2a3c0df8e9c951f51041df8565279923b635e871d10fa09ea35ec71d0c1f21f42f6882688f7000c23d871d10fa52dc01180470562356c3078647021a3e8a307c2b10e3a1e3c01e97b703862adc10d447b90fa5e4cb758ccf08f6159436d85ed17e5082638e800310fa012c02488270c1e08243e686470d961e3c3ff460faf263e54b758ccf2d4d029e048800310fa59bc05386810d0a011c2008e110b6f16dcbf340a78006024443e8c0d2cde1c7406080a7009a157cadb853717e6191432397490f1e202412d81d788f63ec2053c0030122030443e966f2eb6384405a97e68123000c730800301221a0434281d71102029c35e86452e92011c15598fe814f000c048865b0d4a17f454780a72cb109fe1b09772814f000c0eb8881060e552c05382c7206e0d5c8179757038e566c173803d025e1142053c00303ae2204183954b01221a04342827f2096009436180a70c1e3842053c3072a961b9c34080a7307e023c308928f030a04ea361c88106c659a213fc88124460fbc1a586c3089e23b413f80469f571b9c119928f0ead3d762f692c10e6a209a0ebc0910cb6075c00185fd0d4a2a3e7f38a8f10662f745d48b8317d62f4c6ec945b1edd3d5626f8ae083af596400180910d0a1b9c0eb97650c22183c64a93371fd5075e00180910d023dac30881d681230244b2c46538a061c24284803c812317f400186a50ca63f9c54780911eaa0fcc1f8804709d60a947ae8c949eab08ec37582cf0bfa000c3528fe7151e1acc7ae8ff48ca7000c04886530c1213ac1838e11101e44546eec3f33151182615286090c35194e18386e70c8e5d2494782332e96194c30698589a07071cb8640918122000c6818ddd2cb217f43528fe7151e5d94405880f04763d5499b84130eb2552430a8e929eab3fac6cb86150f2e0a943ad8f549ef71dac6c44ddd9bba59627b0c2cb0726066c3d794c711d937762fe80030d4a340c7f38a8f2eca202c11d8ddd2eb613ac15287591ebb1d6c3cb8f5590663c265ee8ba917064a1c5e94ddd80063fac81f810d0c2a0a944e394c1068a076c37d87351e11340e68196589a17203cbba97e706a237ca681c0031a06191cba4928f30da3842681ce111a06043430a928f0549340e0018e11101e0c1c37380910c3613ac2b581d71fd60f3cb0c84130472598c74981a5251e06e409886dd0bda340a281c70d04c61c22048c0912cb11346087850330a10246048804b00921f2c268810f0c3208ec4079549072113462689764951f5de45ed4091acb2000c0608091151e3e541e78d03a87246a44198aad974e2f6c5c08adf15fe2a5459c4a8f8dce1c94af64209821e614430c98bb2dd6202c6d440918096000c2f6817d04122a340128a8f26b6056c1ae80f12b420242547c0030bda05f408781611c22203c93897493032140e36e850331752a361b2902c8413012c02487cb021e))) (q (q (ReplayFast.packedGroup 6 0x1a041a282c720fa13ac37d82a504761afc172839105ce064c3058caf019e1b72181c003011a17a41a2882d058e0c2c18680a7288219142b081931fa60ba406792b50d025dd20e4c091000602342f48d6a8123000c046809103920e04181841d06e60f321c0c1c901220f3c00186a50bfa0e04419847a883b072404883cf083a137c4198bdd17d62db459d8b1f16020e9c15081d112c5137e5ed8bf11672389c57f974f219224f220ec41d2cb111ee5cb8ba916da2cec58f8ae1074e137a20ec5fd00061a9404883cf0392023418183810dce1074b318787251e5d2408684830c32196c2688395106611ea268c2cf1d25120e024804d0372429220ec3070dce17f400186a501220f3c0e4808d06060e04209804b0d0a043c3e5841d0f0e5d24920839510662a3a20ec6852e965d2464e4381974e295c5f88ab916d62ce458e8adf090627dc1d283a3127233c43208fb8860717a400f836526b6104c02684d083930244001808d0bd230c436586cf03921b0c20e41c98806100402382cb2eca13ac1c0880b06060a9411d81c903491b3e001808d0d9617a4618802101221004201872325620c0cb2c82cb25061b9c02384eb0476069438382a48d97023400185e9186202442008403146a0d4402383812cb11b0e833879b106609ea1c0d76509d6202c64a89fd0f2e1d6c13d883317d62db45e98b1f13be2c0213dcbd117d22dac58e89df15fd02461b9809104f60f3413d8091000602341c081ff1fce128c35285fd03c61b2ca3e809104f60e04001808d0bfa1a942518fe703fe078c36186cb9752296455e8beb16da2f4c5f88b1f15c237ec3b583a724f626549858a8108d618f4498893318ca3d4c6bf92910a3a25ca361c38104f663ac0ff8833090513462f4872f003e52dc1b28f590db2514a241cb6b07ba1b3a1c0c27b01220dcc0468381079b5c0c39f4381800617a473b427b8006023413d96590092013416582390726342cbb2427b8bd230c4165827b0182011c340855b016a1ebc189810d31a241140c9819b079a1b740cf90312ee109ee1658351061603048228f61033e04344e3972d2cb1075e50f8a6514410246046872304f6120c0488003011a1c8c0eb84d103c20e02268c0c10bd2384405a87af2fce634430586110ab61b720ebc1d70005120e24184d12cb118265ad945516451346167949d1b2d120e04680030e46075c3748fbf0372211c23f870d208a11d444f803c88ff211c4e341d79f2a011c340847e8123000c04687230122075c13dc6e9059e08d41c5839304f604344e3870a83af28d40f087230bd2075c0238681070211fe27586090c8e3eacba443818dd20e0424184d108ea1c1c23f44d18f9a1c32241c7cd0e150e06241870d0e12211c1c0448388ea0b3c13d870b08ff227c3c8427b832a522c1c041d78d0a043c7ca817d09a260f4ba44091946a1c8c00185e9003e0d940488049017659fa048d5a9037241149ee8220811b000c7308003012221f404681d7058e40dc1db835705ce09ec1f7847f28463c7a23fd0eb0d861cac012427b876e305422581872845075e0468091000621f40eb83f307e2011c13d855f2cb21ee463f8789086b157c3408807057210d4ba486e083af02440eb86cb0905075e04881d708fe011c3dc9658842b2e745bb8bc9165e4acc57a41d78122000c04681d7042a59623c4c55f10fa5c5c0f397490dc2127c0c29905007908567299115101a203c13d93c320bd075e00181d710fa43ac669827b0f1202dc80d80470abe201c3ff82b90f26139410a478984f63e54023855f18fe1ffa0ebc00310fa1c7487587890aca552c3c581d70f9b0654763478b8aca552c3c5878f0fee5d240c2810d27b204ea3c4c8070ffe0ae43c4878f2e92552c0c2810d011e04ea046c091011a263cb2c46bfa8820df401885090c351af601b87e0814f0b1c785838b021a615a046c08d01221b2c053460f84723fd20fec3131be60e4a053c08d03fa029c1b98483080233fa241cd972cb10236048800310fa09ec0468483058e183c35f87e50d7a104c47686450c8e5104481970c8d7b012c35e46bf8006024443e81fd0906183c13d808d0d7e15942af87f1008e5104163810f193a0e4432398568d7f0b1c43e87cd08261afc47688050c8a191cba487e184c65c323e6c87d0f9a054495a86450c8e5d240dd970c8f9b043c16386bf1e1649c41c98805077e5d2464798508c1f000cb3783450df63a7c0cc8f6a8907000c048827b011a183c53f87e50fc2120c209804b02a21f3495a974930da5d92241c0030122029c0fe827b011a29fc3f2887d2cde030440480470a6e2fcc3108833172e120c5e94a7f8006024405381fd04f602341b98a7f19fd327608798bb2afa186253fc00310fa0b2cb3780c1008e157c64e8805057a097401b825314fd32762af80c110fa59bc1658c7f251632744e38a7f83120e4495a860d0429183e0018091014e07f413d808d06e621f430787e508fe23b4ba4903119fe0b2cb378f6b016a29fa307c0030122029c0fe827b06e6183c67fce0b10662e5c5c18b6d17a62cec58f8b01074e297476648ed91da17b436d4c9d991e011c10ac49f042931fea5d88b48c1f000c43e82cb2cde030435f8047016a157c18988ed100a00c4822427b8d021a14023408d83fa029c048800310fa09ec724808d0826) (ReplayFast.packedGroup 6 0x3e7c2ba836710521cd464592fb0b4601ac3c58ff08f775cc407240ffa2221a4c07f88668f0747cc1708754840f0394c4d95670f6e34d434c8683040e1cac7e682b1008d1cfe0b8809d0f25081e96c80e51a6a3c4c0728d350d061a64ab38da10f6e21a43dd989b04fe15d41038287050237dc3c1953105c2166c2d1806b0bce1cfc295878b8f161fc641c838996862c845738b3f0d9e2b1a181c839279e2c12170d1f300be1d62072c27f0aea0394025804d0d2e626c4358867079e324c29b91f90c2e187c31095310c865a142028303070e0df41c490670f1a20443f887f705c21ffe2f392c085c3437417085e30e3e1ffc5e288df174d1ffe3be83a707024f3c50f8a21144a24bc7a988a72c8e107c01a829329291fde1ad98f08fe31e34161819904cd1f963f290b68e3f2d9c38f8b648fcb1fc460d8e1b15b61f945ef47f196fa2c949288aea8fcb2a1459a87e18d9e2bea3e6c9d126991eeea62911081cb0394a3996848f270bdc6bc95c6840f32444348699081d039610380e51f765a123c5cad7177a2e7c5a58e3916611cfe5b18ac916b62d5c35fcae90d9e2c8a295c52b17b5081e2ba864303da1a0cb6840e581ca21a4203968481cb0a3c4358693040e179c1708085105603946a48827258215d435f8811059e5a1235fc4a10dd21e3439a81e7311a135401d856c85c3209c2ba85a10e7e1e2a103c575040e204435f85e30d96209c415878d03ce574c17085a08d7f15d41038811051e1afc16596848d7f15d4408886b059e1afa34ac7252b1d15bea05838e840f01241478ab710d61a4c13f880d280e1a543c48049051e2adc14486e90f1a09fc4358693101a501c34a80230ade1afc73a838b0726184c1038e7932125102103c283051e081ca0581e726191afe32d86932d951a56250857500421ba43c686950bc635840f384d50d7e166a34ac65b2d921ba4a5488350d291e262f197f88efb451c58a473f8aea209c64585a08e3f2d8c5af877d16b51b6661e875f0db22b5c57b8bbd16c60a840b88f568db330f4936919f13ea3f5c7438b568d971c8c65f427f8d9621d42ba827f0d2e4a943dd427f8fc21e4c3e686d90d960ec443a873f008e0ff413f886b10d2008432d86930f2e0a0c25086e90e3e178c6b094df0f111c7e39a8d2b0e3d1f8637587928f9b190c2ef868325b64c149c347938d9621d42ba8811059e1e4c02386970f77219c3cdc537223d1e4e43a86cb0f2615d440882cf032e0b2416686d907620ff496d886b10d209fc32d86930f2e0a0c3cd8789104e178c38f870b0e1a211cbdd859323851e6e9ec808a8f2738c402386971c651e262ba878919161e2e3c681e68f13168c2d093d71e5d1d263cb8d1e8e7f1b2c43a96db07f60d2c349886920ea600213fc36110ea0ff413f82af10d6113c09890a68e3f5b2498d94a920ce1c7c5798af715f22bac5428aee8e3f1c7c8a3873f1dd24984b23471f8e3e2de239fced3228e274c6c28ee88e3f2f545de8b150a9e3aec93087d68db31b2c43a989b227a011a36ac3fb069645fa367c48f29351b2e43a8699284d1a5634a8b6481d70d6c07546c398f2063235fc50d0ad91af643f8cd28d6700c4401464196d60f7459c460b963a39bc5b545058b562e8a23fcb13079b2e7459789f715a90bee8028fa3047b00e47f6419196da440458040b7816e06440b0421595522d7a075c82d097e087a046c61b1f4614146d44003811a000c341823d25b61024439886719264a9410a85e9104e20ac39187292d72156c3e086db0dc61e3432381e7031203ac26a421580060234341823d25b2000c0468683047a0bec43988670f2e4b6c2048405254a4a147ae83cd2d721f0429b853120ce2fcc3dd86d50c42191432397492ef65c340d381c108fe3e144ea86f3042911fe4fa8e8f08f720d457c441d880e011a1e6c68310ce1e5c20496b90f8214dc298906717e61eec36a86211f664f3c50f8991202a160403d8dd0870337ecbea42fb80060234341823d25b621cc1c082fb31365ae21c0c08d00061a0c11e92db0812101c952887310ce0c1c02385370a62356c5f9430786ba327a17dc003011a1a0c11e92db08124a94439886705f617b4b5c87c10a6e14c45f997490606203c3058ccf037a08bca1b847f07210c0e30f838718f50bee34192db080a101c4398867104e1c940f096b90a621b6cba48e11101606f444f41c9808e0d3c53d40a78a66134a048c2cf312e0e2c1c9825d0e3d0236b2c8003011a19fc6f3823c811b000c7308003011a024405391630e525f4c34092192545029e0018091110202342f49789014e0b1c81b83b706ae5d5cacd845105ce06540c394230721029e0018091110202342f480a707e60fc402386810ab610c441540c184fa0e2a053c091000602342f488812f12029c0e49067018107260488003110202342f49789014e1acc3ad80c1a4460dcc415836300425c0c5ed8be9128a116417d40a780060244440914301190246001808d0bd2024443e8d7a8123024406080a72cb2000c18181c9060e1af43ca43078c8a13a4c2893371929072637581c886071b9c18381c90f0e5d24a3d82390e92614420941c9ae9608ecc6b40a78182072404880a72882596439f81ff10ae1d6c4198bdd17d62db458092510f2e365a060c091000602342f480c106065d6c2ad96590006)) (q (ReplayFast.packedGroup 6 0x33640654205a0ce03fc10287990fc9081656c8b3317422dec3678af881ff2f5c56d8b3517461f845be40eb81ca21c413f8205005603ac2f3866d105a0d94ba98f9f01fe326cb4380d3028a11dca7e40ff81d6081401585e7105a0d94072887304fe21c433697531f3e53f445180ff16c62d9c5af8b5b16462ba45ab848f0a9e1c7c7b984591b1503fe07582050056179c416836501ca21c413f866d10e65d4c7cf94fd1146495c1d380ff16862d2c5a78b21167e2b9c24782a103a2258c1e7886f0f2e4db207fc0eb040a00ac2f3882d06ca039413f88710cda5d4c41c8f9e81d7081401580e510e221cc13f85750552173464d95752d0e20b404992452932121455383150c32188417080ff16a62f6c5f48b6b178a2ce456f83d102e20bdc49e893b18e2255438c95611c0e10940e58aff163a0a4c07542e18dce52d207fcff124ae173441683151936024c07f8903108e287c3c58f8500d6168422c968a81ff20b418a8367059220443a5886f079e03fc41c8a3f14c62d2c5908b4915ce0bdc49d970e8553081401580e510e221cc13f857505522d4c5ed8be916d62f1459c8adf174e0f440b883211c560274180893f1276384c6bf895517a2032c6c1801515fe0b843cd42a984fe3fc415488a301ca21cc1c492569147178c102802b0aea1b6637494b4871303944398871040a00ac15485e3105a0c544e8838912061b6401d898f079e21bc3f8937b094215b46b084d3002a116441c8b4316422b1c5a4809d02e21bc4bee80ca8fe315d4af9911f2f0a574a36cc575199254c48cc43898bc6081401580e510e221cc13f85750042228cae08f010c2e19242b682ffa7664dea154c27f1fe2039443997c30046081401580e510e209fc2ba87f105fe0aa443783892be61b9c40889fd0c3e33243a18a2c8713081413f80e50056008c3f882ff055221bcb42937b2f7d0aa62ba93b30552055c66481c324b61b9c3c3870a85534ecc2ba840f008a0aa414088230436070c66495312d490bfe36c80e510e621c44768205005609fc2ba906905fe5d4c1c483670dce20b440889df0f861f0402389fd0c3233242c9850293fb1b9c085928f2781277e438827f10de0f3cb4846d98aea33b21c4c8ed05fe41a4adc879907120e6c36c47f181ca21cc43888ed0046081413f89d10fe2277c437879710722d0c5a58e1b167d1e6e437835b0f3641f4af9479b90de00ac3cd89dd808e2adc4ee49df93a200ac2ba83cf05c2277c0ab86190c420c0c51288a70f520e9c804963693bf0f3c1548315131f20e45a18b21158e1cfc58242e1805615d41ad82a902ae31bc66442a9a766103c0228cc6840b0394438887304fe1a4c34b869910c6217c170898f0cda179c58e8bdb17d22f145d380471f3e0d945468e77105a2f445c0854f091e38645f189ff2e26192ca98929705520814a2942a9845a0aa4148498f8cda179c92b898f1cee53f43918972931f179c2ba9685131e1b9c507859f010a4a3cbc1498f8bce196c2ba89ff10722d0c5a58b4f167e123c4c7466d8bce15d4a27808706ba19b42f3835d1806079c416498f9d861884b0947a7966a59dc5428b3285c309fc404857504fe039443988710cb61a4c42f96850f4e1b9c50791c105c22d4c5f48bc516722b7c5d38b8102e238ac2a793190d690b8607288732f86039443988710d2623b42ba827f0cb6217cb4287a70dce283c8e082e08f4f1e9c404d5d916791e9e3d38b5316722b7c7608ba68f4f15d447689d124ae263c2f18839147e298c5458b4316962c845638b49064205c43d38b05074e3bfc40483030c42167c74c806b1d05202650f8a250f1620247c2899d114e01dc0368e210de24fe461647a7813a178c6b587a715cd274647690630ed62eec56a8b9d11be2cba4c7d25705c320e45a18b4b16422cfc1708ac68fe323b43f882fe8e3f2d9c5b2875f0e3d25ce2ba85e3238211dc32484a10ada134a481c5e31ad523b656d8b3517822e8c5a788df94863db2451d09d0f77419c5178bda85ff2b5c57b8b9f16962cc4521927881ff2b6c59a8bc1169e348c6bc8f6c81cb039417f87bb01fe39c41a7882918b200aa3ddc0e50d2b15d4bb242e182e2123c2a790b1040f3c8435a40ff85fe1ffc3c4820701ca09fc2ba80ff0f760b84435886700560f3c3e188271052103c2ef831502ae187c30c8cc906021d0c3a6874b0c42192c2c986531fe20f1434a829304ce069c4048847ae3a5e743b583029013287c512892f114e517c3d446958d2a255c7a9971d2f3a4f24be1876b1cb11a5699a87a885c3039434b86992f8e09fc17f87ff0d321e2401180e50aea103c17082810dce1a5440842e185fe1e24170430196a62dac5e28b3915be2c741808ba685c30394432827f0d32103c17f93b3008a0a1c140802305c11e2e50f8a25125e229ca3c87a885c315d437597831022283c170958f032e4ff42cd42ff81ca1e2c73882ff19aa10149bd804685ff15d4072878b1ce20bfc435937b2ecd0bfe738840d1012219c015882905fe36f488f4809881a5c9a3c5c0e50aea5d943c54805891e153c451478b8f16177c341802b104d1e2e072827f0f76201401586990f161a5cbe3478b84fe1eec402802b040e5d4c7cf80ff01ca21943c586cb2e65201641388290bce0d9a3c5c5750f16179c413873519164bec2cd478baea6) (q (ReplayFast.packedGroup 6 0x20542478fe3080e0cbc5008c191faa367c3d581cb23c20c4463a8b388e3f1c7c5b546078c0e54c434b96b9307913362669684931f0d6493349738896602c227496397c22f9c5f6875f12c513361c084cd01ca1a4cb2744bd902a12f45048c7110725cfa289c39731f9133607286930d06196c2668621134e205461f8a09141631c44df85132e7d133607286930d0625cc26646b9a7ca2052266c6b918b22034072898f0d064264349857530ee4c342cd806b0bf2573c0748085061a419c3c689632d1a20545018a091b1a31c4b9f968f063a0b6c359922d034e1c7c1ca8597099a0e324d3cbe117ce2f3c3ae8962931f1a5cb5c497388b2419c4b18815140628246c28c711aea1bc45e48bcd16ee413c5e5496396fe2e945f08bc317ce2a145ec493d94021e6460c46b98aea1ae2476cbc516a62dac8d98b1c91bb2f4458e8a8915fd228e5d38b6b1c562ce2449c86707fa22322a4ca0b137e4f2484e97c914ae29dc5e28ba716d61ac435796ab02de1524879484790722cf45a48ae725962c123fbcedb17011fc63ae8f66839b20545008c23140636140e6845788ae49fa0e6ca57157229dc5e28b39174e2e045e88b6b163a2bfca09965b0dea4d0c70b81cd08ce30ea3f2ccf3106a2ce45e88b1d2cb64f523f0c3b90556111a3ddcc61096108aea9886490c0e08acc2c888c88af20d422b476597c22f3c3b28bec8f4f2f44b6397a48d670e9c658438faa621924303822b055a15a4359838e8f372f845df8edb16f51df60758b1088f705bc210427f858e4b1c1de825507210516204810f016d03ae1d3879a81cb09fc2ba80e510e203ac0a2869322e6173464d80b108f651c4ab98e1d2b56011cb4f91ad204e530414490670f2e1fc48df95d300c209ec3108459072a610c4288a1f1f0a58b223dc1450d2617340759687080a5f7a0fecb6b15fe2f445a98e731639075e2508d60828b0394439887101d605140fe8575235a075a0fec5e3134e1c8c23b957700b625ca0ebc0eb0aea075c1a89685080a3dac16581a3033e07f20ebc0e510e21e3407581450bc615d441681e70b36075c4319685059639d20ebc02b1ed6067c8e9414581d615d48d680e510e605145e2887117d22e042a78bdb174e123c13f8b6b01d62f8cb9f88dd2c6a1e644ea906708b24a244fa81d7002a4d348e38aff05261c941a782a90442071423d414581d615d48d6814507025a1236cc32b158111ee23d81c30442097c388447b8aea47c21c0c5751c21075e07580e50aea179c1a8882d1c2200ac34b869910c64684023414584fe039443988710e3e03ac2ba90670f1a05142f3866d06a220b43be873503ce166c31093cf143e28844ea8f5303ae00ac9b891d30f2e072c38b98be83af218c803414584fe039443988710e3e03ac0a2877d03ae0d3c154968526e2101416595f3016a0c32154c6970d32218c02381dd20ea0c420ebc3a720ce610c41a8ad915f20cb47d0414581d615d41628811033e03fe1a282c5195e495418540eb81ca21c4439827f0aea03ac07f8b6b178a1a540a286930b9a55d424281d7154e39dc70887ba83af2fa45ed8be30f322e046dd854f1dee27544fa87d7269a419c5468afe828b039407580ff0d2a21c4439827f0aea05142f1847b0bc62e9c5f48bdb17c61e6459c8b6b1572295c8338bd10f76240c73b8b1d0702574c56f84592d12346c4e289cd092612546518c231afe1c5c70b960500da304a0a2c0e510e603fc5e2887117b62e9c46e82a920cd03fe07580e510e209fc2ba80ff0d261734aba84e1090a1a540a28aa728e238443368e77008e419cc218407046a0b3c813838b0f2e0e5411e84ef0c2e18840eb8850828b03ac07f869301ca21c434a85cd04fe15d46dd89e10cda188470885752ede05140359067070a224c93f83a7279e0c5c8e8447b8e461b6207fc57501d6384407f436d97ae3be457b42a98aea384407540ff81d609fc2ba80ff2eca0e1207fc0ff01d60394438887304fe15d4bb285e306e6419c154866d1cee610c9c8836d08f620d45398aaf15f2260c58b447b94ba2f3458c96b715f50db659a8b2f14aa1e6459942a98aea1e342f182a92ba6079c416831520ce574c22c889319ae1bc44e68c651afe288441a8ad9174251d458b93bb279e01ac310859e8553419c2ba82c712062044661939120d2224c1548bcb06da2bd2154c5e308f607449288c370f3229445398ad91742027417c893912763614b878621245d03fe07580e510e221cc13f857501fe5d9438f40ff81d60394438887304fe15d407f9765055104be0c6812f0266167a3c5ce43035a59d2154d3910cda1df466182a9062e32341d3878d20ce179c2ba878b06ca20b40f3859b0b421884035879ba3a24f3a3c5d0671816610c7d08aeb150a2be207fc0eb0aea5d9407f43899c9a501207fc0ff27210c062a789b913e6460c35a86b71cb219a4bd740ff81ca21c48338873055203fc6fd877d19863234ace883515b22e840b8848f150a386c04e83010f2e4bbc3c940ff81ca21cc43882a901fe03ac6618c1b2b3a21c483390b7150a2b643fb887110e6123c5428e1b0f2e0c0432d8cc910de0df4b36430195363c8485842a9965a2c943d38b28840b5cdc62c40ff81d615d4bb280e510e203fc834887320ce081456b8af7177a2e7c5bc8b3102e20a8400b809d1cb2) (ReplayFast.packedGroup 6 0x13861dc827f00be15d41fa8739204e1e5c27087971c220b72270cbc517022f8c5f4854f0fe238445e843b9ad0a038c13f95310c42017c1c4874709c20e045fa88191402308c5048c7112f6280c69c80e502ee017c2ba9391106a2dec5e58b1716ca2ccc22b93cf233a0adc3ad86ef0e7a069c1dc473d8f2e409c40183cf0a82504c38984aa87731c5438b848503960ee2270c05f01c654c413f83890e8e03943108bdb178a2f8c5b58b1d065e206c5018a09140236346a28c7118462ce4270873d034e2f4401a81c32c8a2bfc20c92bc8e8f10144b9473d96d62c741978b8117b6206c50589bf1402308c5048c71140636346c28a771572295c2d3823f10a617f459c84e1034e00d437a8e6d074a119c61c88b3135e1cf438a848d1f86497c0a4867c89c32ce458e8b6b01ca05dc2ba84e1079e5914a0985bf056e072c04987472fe5138659c8bdb01ca15d4813886b0f2e1fac38a87171da612140e58aff0773171c2de97f301be08621c4c0e50aea22347cc84e110d610146f58c932ebe14dc2e385cf145509feb4280e501c61924a98805f04fe0fd41dc873907120b1cc308c15071637cc12a8db11d4620545048c712d8a2744b46438981ca017c071953104fe1ce41fa83b90c420e243c7c22f00c10b76833881514123d4c16e473987ea133643c886a8713105cb4683890dd206f4bbe4389a0ce20545018a091402282c69c8c711b3e26fcb9f968f27222144c738c3f106a0ebc5d08b7b17be43dc79b8cbd091e388c9ae86b7014a29f213fc0e30c9254c432580e50712164c2cc84cd058e5104610827f258e0b9c20484052c2e07040c680252cd5133607180e52a62017c42984cd0f9e05dc3c784050e711e3e07281770f9e017c42989730e731e3c73d81cc899b03942bd8739079e101c204840509991ce6072888d0e710e2607280e30c9254c41c481770fc210144ef9441058e269c40c96b3062a50ba4d3ca0918e228b49c8883517422dec9f48b33091e269c4ff8fd4945b2f6c5d38b8116d62ce424783231c863f5457f89ff83960adcbc581c104360d6401149df81ca05dc3e788530f1e1ba4281478f97ea2064504897b0f1d1f8602f89730fc20b1cc2e497385964dc493887bf0f7a62523f0cbf50fc220623c7c78f12e64e443b3838517ea20645048c7131ce28046cf8c23106a2e8458b8b331c2e32f4814805692e72f6c52b8ab9174e2e045f18b392b962f423f0c86f0f2e1e3e5048c712c565faa1c4c0e501c654c411f86490af6223438f8739079e101c2048405099a0b1ca20838915562fe4963806b010e20745048a0b18e235fcb9f88352c050e2683388152d1a280c5048a01064636147a9897b18e2308c6cf87672e7e3c1c41a82f717aa29cc5d08b7b17be2f2c0528cbd0711133638f8bf5099a5a3440c8011140628245008a0d1b1a31c461188a7191a5cfcb4798c927220e9cae38a37008e074c16c9009023605a40318519224d1ce602f886a81c7017c2ba86170c32383c39c80e313c2171c2e78155248a56b49b896848ca7009407740e790f215d430c8cb90ff24c342cd810b21ba03a44b940e3ad0a039439c817701c615d402f86190c2e0434087865301ce21e41fa989e8ca715d48f996650f1e073637481bd0e15039e2ba805f0c2e186408680e50e7205dc07386e90ca5039e07287390aea61dc02f861701c61864087810d02ee55749b887e1079e0e1c023851909ca00f411f81cd056e06d42ba930d0b36204486e819f01ce086a3f0c05f10dd1ce6b4280e501c615d402f86170c32043c02385371f311336b468819141228046388c2328265a3a071c57500be185c7078619009a012426683fd01c627842e385cf204e21ac9228ab705125a140d7c2cb1fba0182071d6850aea017c30b804d206a0394c3b84cd07fa213c30c810d046a06bc374930d0b36194c86e873901d2038c157844719025274bc642dd906a62f20d7c05f099a213c2ba8617009a40d40729877102a2824638968f2e7e25ec3b38f531406363469c90670c3204341fe841704d20124986859b00d6437407480e30fc200f427887ab072a214461f8835245a0b7431c8a5116f62f7c5e58333035e225472c44cd899a017cb4287058f7e1526203886e899b013402f80e5111a5174433438f902a28244bd8767141626fc7a98a031b0a293c5388b7917aa2ef45eb8bc90a9e1d7476d91b10fe21f7c35a8fad0f3a0c460b48dc080bf0394b1884cd01ca05dc34186970d32017c188804680bf133407281770d06017ca98823f0c421a4c32d8c5904d20e3c2a488148bf3021c176438f8d061a5c3df8407071d017eb4280e500be58c2188c7bf10f20acc7e6405f899a1a6434b805f10f21c1202fc5750622384422c84cd01ca05dc34986990d2e196c2ba89df058e204462c847d00be067c3df84070a16200c15885f92eea0c4c1a190748bf32054504897b0ece28046cf8c71140636142fc8835134e42b24efc6990d2e277c23e43118aea384418845f997b6295c5d38b8117c659e459c43118d061a4c072857530ee13340bb86990d2e196c986859b0bf2573c04280e901ce0c446ac89df007a277c2b4955708ae27f615b822104c6200a4efc23d0f55274641a89a797aa2e845bd92b315f11eae1678047046a5ae41c5431197b6295c55c8ba717022f8c5b58047163a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6434b8693088211642399685059e1eacaa5856f1406205c889979517e915be8338d850de2335cb44444188825a12290c52108a91106115828900be21942ba859b261a179486e856e84571a6434b804708825a140728407045621a227ec4fd09ee1aba3f6c4d309aa007c39943cd965e3dd41e647e194ee223a220c4412d091f6e399802109ad1cf601c8473093d110662c86990d2e110439e8767a8821eaa39ec0e50d2615d402f9913058e419c3c684070d321a5c01c847303164c3483a806b102a28245058f531afe159460a8db1076e184c1c5851704fa1504223831506a61cf45ef8ba117962b645998be315f251143ef809d27891cf641a859d97d22f6c5e887990fe1159640a8a0b1afe2234a8e956f2c5111062b284410d2e1a64aa587aa8883017c239803b0072623221dc43b0882514a2b2c0e50abf101c4468868893f15d42cd93e726190ee65968ac52b9a2c8a073c79918661f64122945681c70ff43e1886c80bf039402f83b92de5017e071805f01ce127c3db9330893f127c02f80e301ce15d42af802b0aca45ac3c381cc8acb017c2ba80e70c86305cbdf80e70aea038c32186170abe3444b4c921d0bc2127c908805f182e13a42b5856520c220545008d9f10722cfc5a18ac72d3e3ce4590456596a62e9c56f88152f0628049478c2320f62dac715969f1671157e07180e700be190c2ba8c171a225cdcc4a449f8aea017c83e80e301ce15d402f8643182e185c274856b1a22127c0a686dd0bc25dbc24344e19b3e3ce224fc0e301ce15d432183b90abd03b642388dc81cf017c07387b701c603b4437410b8c2e1864274810b116a5e02076c05f01ce1edc072817701da127c071815709c1127e073849f00be038c3db98f90ac915c645a913a8acb15d42afd76f0ff11386c7b8cc8897b055c437449f80be038c3db90a12d7221ba246c1c7225d0ee634a805e81cf0ee4073447da04e219c1ff888c87735cc402f4389813a0ca491f8dee844715d48d640e98dce140a073c0e701c6017c111802b01d256fc2e783890f2e1f040239061102a280c5048d8d1ea631c41dc98b100be1e5c071802b107211f2243c5750c324374986447d968e2d3c2a787d70eb611f483143b9827a2c7452b8ab914ee2f145c08be916a62b7c2a78335073e1f5c3ad83b917a211f6373870b032e49ba1dcc54f2966471c6a691290e2a09b4459848d08850e2607482230712039c02f8575204e0ffc0238c172e12350a074c22301d21e5c1dc8815141211f4c588815141231c441c87972fc111f663897c48773088c83040e984460ee4072838901c6039c02f80fd20c2011c1ff847d316220e440a8a0912f61d9c7a98a031a72105c5a38a3f16862d3c5828b21091e153c18e84ab08b203a4310953125f608fc871920320c62d241d781e31cb24d74233889488fb418440a8047141225ec3b38a011b3e31c458e8a57178a2e045d38be9306e2ce42478459063a03a431092fb1db62f44332845d086b1c6463a8f3681d315d430b8619245a4c342cd84e91972042c1ca87c5011603a4bc0825f088d0ee602f8575182e192424f85712ec10e26071805f01ca22341c487c1077210d4435815b093a345a21ac2232792088c1c490610f2e10d441c8815141231c4bf0443584460e248308815141231c43cb8d1f174d0ee6073805f2e560e26072888d01c6219a111c0e700be088c3e093ae8447038c0728f9881cf039c071805f0f860ff443740e781ca038c02f87c32b31038e07280e701c6017a073c22300be196c349838901ce0814c5842238d26196c02f838901ce0814111438997b6017c10296f086e320545018d8504ff1bc4b7b4223a652339a073cb8126522e9a071cc592e6e5bca069c3430619017e02f857501c6190c30b8e0f2e6a0394b1880e301a621ec2ba805f0c86185c68880e504fe05dc1b882232f0a32e466e87f90aca1fb408583ff007a11341e080e6844721ec2ba86430c2e088c436843520690dc6427887b07ea628213fc0e301a64b7425e40d381ca58c4b42805f01c609fc069960b06e2567402f80e304fe034cb0582c701ca15d4321861707122f545d08ad9102a28046cf847d077a3ce41dc968c88fb2f54071960b102a28046cf8ad91742017c688810d021e03942ba86430c2e599401e930d09ca5ae402387ab05c63ce48d0968c87734dc4a808c268713017c071827f01a6582c41a837196d65cfca448ade84ff15d4321861704fe15942af84ee84ff21dc68886431dda1b842f098d081a715d4072805f01c6190c6888617021e034c5fa827f2d1a0dc45ea8a51155e2e845bd8bdf162e2d946ea83a7140628245008cb11b1a31c46118d9f00d6385c90e85e115b2347c04e95250f42121c4d54371906a09fa069c2cb26e2101429b9785156e0c2cbca831306e2034c2f0859c84ff017c0718bdb17022e9cb628877102a282463881c19cfe347a071c0e52c625a141dc80e30c9254c4163944103820fd4a9f41c184fe0ee416380e30c925104a98805f01ca0e243a3838108fa57946dd8595258e0b9c0e0836e877309fc0719531047e188402f83b909c256fc2e7909d17b6295c55c8a77178a2e045f18b1d16a62b7c6ef8335140628245058d8d1ea631c44df839f0e7a1f6c5f4473d8a9e1e6476d91af238e3bdc61986b7187209b42468143181d) (ReplayFast.packedGroup 6 0x1f0c304878c802303f402d8205002215d48508a0e8023039402f80e9040a11cc02d8575079a48e401586eb235a1e3c01b96f303ae022c00885cb0b7a11f49378485096e1e5c0ce81b511ba430a0ebc57500b6017c07483cd235a48e410280e50bca3af40eb401188e61e3c11f802b027a11dc22c8575102a280c5048a011b0a34e46c68f5318e2308c6cf906104fe1e5c38b81cb002228b41c494fd0c4206d4265859e836b06d410d821d056a0daa3c7d7e31991075e015847708b217940eb801f2de6430c5018d852dee1bd48d288392cb509fe89d875b04fd0f36072820500b61fb40234371879a2c4a102c0e500b603a422c805f08ee081434c869718b21f0cbc1875b06e25bca36dc8a316a5041e018952281d303a407ed73100b503a602d81070db654c4460802b01d21b6c2ba805b020e1e3cae9805f0b96230450780e5112654c411f8621008e04f407e879713a2004c8d696f3102a280c5048a011a7236347a98c231b3e41841c4ca2d2f865e748718839239628fc5828b43158e2c845a48389075e4f8a516cbe914ae2ae45e28bd116a62e9c56f8b1d16720e24894833525a103f607286db020e224c460857500b6283c02386490ada00aca98805f01fa12843ed913b036a097c51781cb2de620545008c23145928be10c836b07fe21ba516ca2d10722d0c5638b21201e387a516cba715be2c7459c83351c3d1e3e08386db00b619242ba88c1141e15b43c74a0f809613ac88f49ff8f2e2746b7989af902a23765048c710e2a4182460d1f500b5224e02d80e50fdb1f0c449886e8f1f00ac02f85750bca168426984dd01a2170425046db80b615d483e86da8f1b0124b9b81108db7041c246c21100bd041e24681068a272fec5fa8b1a891b016c116cc590f861bac50741078a261a4c02d805f0aea041cc898ed5261a5dfc2748f01212a00f424686990d2e016c02f80e50fb6011c11686eb059261c2304c039006e1e54bc14107820e31621f2c7272ac5041e02d87c30a2615d4986806b00be166c2f280e50d321a5c349865b020e1b9c408849f2816556cbc1969f033a065c3ad870d0e4e5bcc08c8269102a5d145018a091402282c6c68f53184635fc666848707fa0a441499463245a0b6c4b9824b0fbe27ac8fb83e5002600444608a6a87cb0f9441c97c3168642e49dd814118c50f965e28b53174e42e41f28c62820f016c3e1805f0d321a5c083459788165752083c5750b36179498690dd020e127a243cbf5090e3e24a419604820f00dc08397828a271a6434b95f900b512f625e8bc316a22da459b8ba51c722b7225ec815141635fc5008d9f17ea3e2424385130c11121e5888ac316062c344d78b0680b7017c2ba805b0c861a0c2ee8d112402185c3c68487206a079c025855b0a661b6c36e84db10f6049c0c480e12439121e02d83bdb0f6017a1c0c2cd06250b0e299907680b7016cb424267abe612f2115c35f1fd108462ba8e2f090d016e1c0805a841f0f3ca4b405b8b2e08ac02f805b08e6083ca9885991151083e02f847301ca15d43f6861680b7165c163805f316a1e343c795310c921ae416383bd11ba08bc0dd80470716099ca2192c707ea0b0c10785950422016a46ec40732011e3e072822b0b2e15d430b878f00761fb6a438f988fc308d49a5478f8aea18640878617261a03943e284e52d721eac1db95ae8b2f0e0407285972c611ae6204810f24e1165e4e890672a6208ac07285750b2e11643f086b90f1d1f861658405102221ac0cf888d045e06ba3c7cbe317d22f4458e96c11671165e4e886492a6208ac0728597080a21ac446954b0f1d165e2cb89d120ce54c411f862100be128c2ba857b0fc2574c1b985cb102a1fb45018a0914023ca469c8c711846367cbd89391279e639c41a8aaf17be2ccca3f97ef029641323f0d06717c62fa452b8ab914ee2f145e88b1d15be2f6c59c87992f62377c6a6926b283628245008a0b03a6151c2a68c711b3e35fcc47845308da25944b687e10886125c03693c68fdb20545018a091402282c69c8f53184635fc428927f279e0ebcbd88c3f106a5b945578bdf17962ccc3ec9129151240f22cbc59701ca017c11585e511ba3e6429d85310fd92376072822b0f923e622cbc05f13a2188432586490bca01342b690670f1a20545018a091a7231c446e927f279e20d45ef8bcb16ca51140d3859691bb419c46e8bdb1d5a623a4efcb1d27aa2ce24e8c57504561864086861700be039424f97851f3126be0b88321277508ae072822b2c61181e84e89eb0c0e2f12115c22b2d09181e75c8b6a8457181c11547f9880e6112115d6850ff21a6434b822b076e1eaa115c57504561fe4349805f22fa179423b9075261a01ac34c869701ca223402382c7080e54744d5d56f134f20644d38a0b1afe580a4d3d56f2d66282c6bf962092e72fa458c83a1169d1fe6115857500be11dc986917d0bca437430e869700be1cf4277456582ce42e2220c40b062508ae072822b17c20394b17422b8d321a5c023805f0456219434c86970aea11042b28473224a25cc3fc861c92e70b2440881990ece58ca2b2c441045621942b287f9ad0a19d61638e748acb110434980e500be08ac42f86991daa62d414188650d2e4c3403590752d0a0b1c33a8564888308ac4328441308a5a122b7c71517b51106115805f10ca)) (q (ReplayFast.packedGroup 6 0x124053864b321d029e02d857520fa016cb9b80490aea024430c969900be039405385cb0b3d039602d973701ca5bca053c05f014e0044048805b0f6e4e14427973708ee116402481112d66280c5008d8518460dc476f98e4814f016cb9b80490aea1d3c048c0e5002205dc02d809118b2004443c805f10aa1edc2ba82b307fa03a4403864b27b24c34261859e812315d4048907d00b5024602d801118b20244a988605217d0246008805f01ca05dc02d88550f6e024407488cf0022016c02f80e502ee024473880a7020e11dc34c836b31ca1d6c0768fb705620764263821e81d322d401e82ad100102464318011014e017c08384770d321a5c02d87b701ca03ac07498e52ab65e343ad809081d31a6402f801100b6041c088818f014e03ac43184770d2603940bb87b70aea047c37591ad01d1047e008805b0d32643a088c8cf321d041e02d822d020d03a61b583c5102a280c5058d8d1afe121c035813b0c261d64bd982850eb603a44239720820f016c08380a70d26196c07285750b4601ac8d684bc820f38ec02f40eb8fea6392053c0110ffa016a045c1cb062a353202dc14d01d6016ca9886490116166445496848117041c02f80eb316a016c32495310c96022c072801102ee15d408f80a70f7a399c206886b0fd204440eb84a08223079c26940a78c92192c008805f0aea21bc2068e670c9615d42ae98b52a62447c08882c3014e079e0dd84d70b2a077eba08020823f0394083805f01d662d4045820503ce5a02083c05f01d662d402d86492a62022c072801102ee0b1c3a386b9040a1d9c3de82c728821d9c2ae811f258e041c12d8802823f01ac2ca81df09b9016e075808b0aea185c30c811f206a012c026805b1dc25e3c20793db058a5ef47b8405b81ca15d4075805f3226022c30b811f206a51c4bc28473058e59949b8944103760bac172806b00b5047e2ba808b0c32004408f87bf0f7a6254b42411fad0a022c9b880eb058e4c34035857500be476c76a99130c2e03940088177023e1574272853309ae00f4a2081df80425e2c02dc31500b5047e2ba8619021e10742ba8619021e0b1c02f91db3226185c00880470fc25daca2080210ac6047c26b40eb81d6053683f801081d75a14075808b002215d40a697850f7e1ef4c4a861e829b017c075847708b20394045937103be192c2cc827f04220534102886f079e08a4b184211a6e2017c2ba8211080e011ca3880ba84234dc481380ba83bf022c9b8837300be03ac23b845901ca00440bb85750c2e186481a8533021e04342ae94712c2e077c86e8211079e08a45e18b1b17da2e945b48add166e2fec39f422997ea5acc5018a011b0a308c23f9763215a4224a3f42118aea599411782cf0022017c1c5826504ba42d42cf41df8bca053426d806b003e2514b188bf5102e280c6c28d8d2c5a1e9a0ebc5cb15690516161861e81d75a140458011028a1ce4075414581ca004402f81771cf6084438881bd2a6103ae0ef808b002203ac0eb864b2a621d1c10282290f7a0514023422981ca017c008808b03ae54c43a380eb03be09fc1b595310c9605dc2ba8047056e08a4ae942b7859e08bc15b972316362f3c5f6876523123e8457e42b78fca0e5422b838b079e5912114c55d056e27f440184bf138e096429f860d315d03ae04580e500be00440bb85750bca03ac087840904fe187c43582c30fd2134a075c08b0022017c072817703be179411495310e8e192c310857501d509fe204886e81d717940c680470aba1374269801f090a03aca38836900d602ec07940eb81d62fd440c8a031b1a1e9c22b8b1d194a2f6a114c5750c2e18640878047014f157405341df83be5a12102c05f0b962a9a0a6c18d0bca05320f3d6b31402308c4f5909d0db5077e008808b0e0903ae58d8bed0eca2da45fd80ea83af022c246418b803e086a076c0ed01232c6c5a88bcf16d2359c57e408b8d321a5c023805f031611cc04586990d2e1a4c32d801101ca1efc16487671dc2075c310864b2a620ab40dd8229020e5b9c04881e710064a5c83784c727c208120ebc6970d32017c23987671dc20b2489284770d26004407285752bfa644c83a81b5211a4f6cb89963325160b9c26181b72eba0dba0c5c6990d2e011c0458ed50d32017cc5a818b01ca196c00881d70c4254c415681df040a21e41fe83c108990816303968083bf101c33a41d781163b5434c805f316a062c008930d03ae21e415983fd089e0b8c22641d781164c3402f98b50d2641d4072968500d6101c16381d7061a0c4c17182850715075e4d5963081171a6434b808b008d024620581df0521022e00887bf011621e4a12408b81160244b4241b58816077c1c0409181ca00443df805f08ee116434c8697080e1eac11a83950122077c0ec83732ed1022e34c8697008e022cb42419d869a007c767414dac8603f61b480f281171fe404540e984320654148408b8d2e017c2ba849f0e7a4c3409484ef0c39016e4d396308023016c2ba907d00b600443418d1100be48042ba8643182e022c2ee80e908b2011c0a686dd098e0044341857500b6190c91c805f0bba34440a686df10f60f1436e854101ca4804b79815522d6185c27494ff235a01ac86e8bf501ee205c1b48a03141236146c68f5304fe1e5c3a198d905261f744b997a681d30ef4008408b8092) (q (ReplayFast.packedGroup 6 0x154c09f8c1c81d3004432d9015140633c46968a011b3e16ac50589bf2f9216b40498c2304d22c745b58bdb036a042c59c40e5ac621a4c32d96ff1029029e5008d9f0b56289a02fc0110006017a048c2a115fd017eb188693085e039404886ed05a2004413486990d2e196c02f8b8f102a29cc5578bbf16ca2f545008a0b1b3e26fc2d685ab1bb2503c04984950926029c599840b2fce485a02fc0910dda0394168801104d21a6434b865b00be2e445598a7514a62f045b38bd7102a280c5048a01141628346a28c711b3e26fc4538cbd0b5a16ac6ec940f0126124c0538b35058a102c18681d70626165c18a8343169e072c57d8adb02e2296c1128e4f299e0a6c7108250814f205450589bf1402367c74c80a50146303c469896700fe355c27e846e80bf039432d80eb00be20545008d9f0b5a024c50688a7141626fc5048c711a8a09a4162840b061a0c4c2cb83150686072c6198c3516c62b5c57b940f1d7205c404d82a103e218c47f097ed0496443a02fc69301d6196c40a8a011b3e282c4df97c9140633c46968a0918e23d4c04880e504d2017c07488431642101c16380a718f503a640a8a011b3e16ac2d68a0319e234b45048c71020e128c40a8a0b137e28046cf8a091ea60b445de8b63287e503c07485470f3a43e43ee8af7052607143938359157d03a640a8a011b3e16b405180a51d3248342d58c0f1186234c4b8807f09324fe46ab405fa41a16ac2d696e100be5a3405280e9020f32f49678c3281d3503c5bc911b091603a43b1910e81d70394008865b171a1e6467084950926205454b8a45141228046388d9f1866072c2d6809318ea044459340918d26004432d8815140628245058d851ea631c44df97c901222e7c5238b8517362e845d1954116b62e746ba86fd281e3bdc3f891290eba118c2a387d9092e0a7cae140918022196c3498815141626fcbe48a011b3e280c67880e505a209a434b809101d634b42d585ad090a024c0838bd5029a2ccc162840b061a56941a187330bea00846b041d7880e0b1c446951c829b0294bd44107820e047e41a8be8820f004440a8a011b3e196c07282d101d616b404985ab140633c46968a0b137e5f245048c71020e2f2465e8493186631d40e58b2f02230b14220410780221a4c40a8a011b3e196c07282d101d616b404985ab090a280c6788d2d04d2024450589bf2f9228246388d851c5a1164231810702220b14205830d0b2e0d0c39985f500421362088c8431696044459041078d321a5c203883501262f6c0838111997a3fba075c815141231c47a98a031b0a2e245c78b5917222e345c5875d29ce38b43cc8e911d1e1f644b5829f1425024640a8a0b137e5f245008d9f141231c47a98a031b0a016cb70957b071e5b346db80910b5616b4a078e3d197a5984249875d0f3230cc74787d918ea0a7c61440e98a9e122c72c83110d690396b18869301ca128c008865b0bfa03a40758ba317be2d9c58c8bd71baa28046118d9f108616ac2d68b4f080e029c3498ba314a62acc13497d1166a042e70b97a881d71a4c0758fa501d6004408597a30cb620545018a01141633c46cf89bf1a5a16ac90697c91f7a196c6cf85ad184609a40888b6517aa2d341978397092a124c79d914b1962538403a8f96822320d4b41410ba3de2d02075c0110d2617f432d80e5094603ac0744107911a58ec59c40eb880e029c70840e984d203a4bff8fbd102a282c4df97c91402367c5048c71140636346788d8501d62e3c5288a73177e2e845b28bcb17aa2d34a4791b7065e0e5c076c7b1196103ae40a8a0b137e5f245008c23141231c47a98a031b0a03b47cd8815141231c45018d8d19e23614500875d29ce38b475d87c70dee03ac5358b4316b649cc1978f3c81d7367c90685ad297e5e8c8db884322422a645a589070146075461940e9902a282c4df97c91402367c6118a0918e2280c6c68cf11b0a09a420380e9172229d45298bc117462f7c5b38b19179a2f5c28291b7219e16b465e832f0f8e0ecc1eb8093116603ac56d844315f6574470b8b3481d3205450589bf2f9228046cf8a0918e23d4c0748b0b162e297c51d8b111e522c1c58a8b13161a4dfc89497f71832503c24a85ad053e370445980a1111d03a61b98815141626fcbe48a0319e2361442980e9171e29445df8bcb088a46dc94890cf119903a640a8a0b137e5f245008d9f184628246388f531406361407680e9149a2e745e485ab0b5a30cc24a8493012631d40e58f87165d03a640a8a0b137e28246388a031b0a1d7471687c71c7a1bdc23180e9173e2e6caa08b5b1dee1fc4a078547116625b424b40e9a9ce20545018d850eba1bdc71e87c71c5a0dcc5008d9f133233c490685ab0b5a49cc61f91b7153222cc050891913024534113879d01d103b65348b89170a2d645c58b8d065e1d74774941b0f322412075c1ad277e15f4a4640e580221a4c32d80e500ba20545008d9f2ad1039634c86970d26196c203855f156e59044b1871f01ca5b1419782cb06264fbc85b40e98e82148437840e592c61c7cb4696c51802617c50040a7901e18446444091970a2e445b7904f1719017e5de8b751bb22e6a02dcc871711004602f801100b61a0c43b98cc80b70244a98801100b61edc3258570812315d402d8c17014e024400887b70216011a053c01100b6) (ReplayFast.packedGroup 6 0x39b20d7c04931c903a602f87ed017f015cb4240a7968e2cb41e88b5e80af00b4b9b840700ae1efc813842e80af101cb9b802d0092013402f842f204e21ac55b8289111a06bcb9b92b9187e017c2038011005a5cdc02b842f10d622348138283009a012455b87970aee029c40a8a03141228046788f5318e2308c8e580bf0dd20a145f18f4f166649fc008950300be0c746298a510aee004438a8717090a38dca85809301d22dec17b852502961222142c815141231c42bb88351dee595c242902f1c6e16f405980dd06be036c10b8447034e0e544ef40bf902a282463890670e2a1214a8582dd1de9029e59380b925ea2bb202bd7372b0100b600885a7005a0174b9b9630805b004402f85fd017e00ac02b896f050a1efc427938520c200b492b8839109e1efc9c28b21167a30045018cf12702116441a8ddb169900b62d382691572295c53b8bc516a62ce45b5832307a220645018a01141a33c44908c231b3e229c17b825d25ca028c54880a70cca110c45c802d11e222cc033c06702990aa60d384170606071486241e5864e0c741948aff163a263c56f419da61e1c4c17c405780be02fc2d3801104d2214c2fe81e5050a1f3c3df884f270a5a1439d819d20c2015c151d2572e3a3fc440a8a0319e24e0423584690c6616045008d9f241a19a43328d2d141626fc6118a0918e234e441c929515162c844a7889d064601cc4c282258482281202bcab914ae29dc5e28b5316722dac332866900ae0892142c05f017e1fb4b42424fb1aa358c222824b10724ea20f2c227017f017c20380bf0f7e21ba08fce3d0f8e46d2088c815140633c469692e31166093c1258e6c817f004402f9737080e0a140f286ed04d256041518c3f02222f7c5b29737002220545018cf1155e28046cf920d1a5a28246388f530dda017c2038269197a15243cb97f71a3e08b405f4111ab02047c40a8a011b3e28246388cbd0f32307c77b97f702210a8e02f8407082e56ba088c8151402367c9068a0319e234b45048c711ea6472c11681110b5907961b9826920ce20545018cf11a7234b4ac08c3f0546105c0f28aaf304a540c5f18bdf179611ac4288e6d088a4b8c94c41e5823e20545018cf11a5a28246388799186620d40f28bd08547101cad7429b870a2daa142d73701d509763349300848319a42d480a30e32090460941e5902a28247a991cb140633c46c294e70eba38f43ec81e5048a0a8c44a8925236e094647e81b08483118c46541e7902a28046cf920d140633c46968c23141231c45de8aa3168e079c2d5930f197a29ba117c2c506163504189422d8cd22274607896b265e3d3435394b322410896191881d141228046388c232fee5382108c493092a4c220a6c399083e09041bb402d9032280c678802d0c62459a02fc6990d2e017c02340e5902a28046cf85ad0b56028c24a8493014a304c40a8a0918e205343d1871680bf0044001805f2e6e1a4c513865b00be0044349973700ba0394112881481cb017cb9b8693144e084402f97370d26004402e80e50cb6437c20b8269045218cc41c8a6316962c8440a8a031402282c6788d9f137e16042d585ad1d321ac424a80a52bcd08a655c8bdb14ae2ce440a8a011b3e16ac0a685ac844f00444b740e58d26017cb9b8a2700221a4c02f973700ba2054008865b0d26017cb9b805d01ca0674112ca011b3e16b404981b48423004402f973712dd06764b78a2710121f3c134819d20c2029c0098495092620545018a01141633c461189bf1a5a5f2410840a7814e20520cecb4714c62a2c5a58b53303a2c846008a031416029c67889bf092a123c9c096ab0d5e227427e8dd681cb09a44468e7120c2067440a8a031402282c0538cf11a72308c4df8013144e125424988091a5a5f240728211a9c2081641c8b3881cb34b45a38b4f16a66074a0793812d561abc27e90b901ca1dcc9cf419d970a06745a041e780262ef45968495092653820ebc5f5004234120cecb59152e29145939797064620745008c231b3e0bdc05180a527d9017e00880032c621a4c217801100be0ff4134865b033a1efc43c82b302ee4d9c4748801100e150480a81d9062a206450581d7137e2efca8186ae83b31124227954b2afe099409883ca83af105c5008a0b1b3e26fc2d6920d0b5620d45ed8bc51672125435786b51d32029431a8a7c833b004402f83fd04d2196c07592b9017f105c0ce8a73177e2f54a818815140628045058cf11b3e26fc2c085ad0b561ac405f8495027e579a0cec815140628245008a0b18e2367c4df85ad0b565f24b428111812633c4696883517b630cc08381cb1f0d041e5ed8107167103ae008901481d32f7ca81879a80bf0044001805e81cb18cca0796ab08860ea4459405fad0a58c4349842f0022017c07284a302ee1f3c32d80e901d6205420382c7202a09a45018a091402282c6c28cf11a7235146cf89bf1a5a16ac2d6920d2f92044441a8bbf16ca2f2ca81940f31aa4a541d94111812609a45f18b6b17b62f145e8940f092a38f40a68b390b2e0c341898aff062a0d0c0e593a107ae2b7a075c6990d2e1ba43d6876681d3017c072869302ee1a64074911310320c545fa8d07033a0aa2074c0110cb6017c3e7901501ca128c1348a031402282c6788d9f137e16ac2d6920d2f9230fc074863327021abc35884fd0a36)))) (q (q (ReplayFast.packedGroup 6 0x42c4378797102a280c830896f19e2105c01580a7107220545048c71008e2f442b78f7d0e2e12140e59197059a3f440eb40a7814e2d1a102c05f00e6019c0f3ce1d029b21bc9a0886a80cf004401480730e7600b442985fd00ce453c0148a270022017c03985fd10a600b439d802900ce042c40a8a0319e2089c20b90df014e20e40088029102a280c678906121be029c5008d9f00a234b45048c711ea636145068a0b017e017c039873b0bfa2ae45f48b3917a20974867811104522274607898504824c3c2498923023f23143b783750de504463d19692814f2d4cc0e80a70b01042e43c8dc6814f2d2440a8a031a7236148718b4f0242093a033ca2720c225bc053880912de042c00783230409003e40c8a031402283467889211846367c4538d2d040a003c028825d07a23f24c6492e505ee074c60780a311de019c8af40a7814e2cb2085cb47147e298c5458b53303a2c840238b490646300409e8e9b140628045058f4d1a72367c4df846b252a014408f810b07b2303c2218c390222503c98e82a2823f1114b38410b968e28fc5458b53303a2c845a48c010646280c5008a0d1d3633c461188a7023d03b68db80ed1c010416b19837a814f20545008c23177a2d7c05381e70646042a075c2f70146226407488f1020a0532013c405004d00a603990a1005210240168046805300a4039407d863a03aa039d6312d0a01cc03e805f122621e41fd886f2be608940e58797048720545048c710e2e5602112c2cb07f64dbc8e9407d80fa5a12073c1932d9d01f6217801100be01cc80a83f501ce01f42668cc280fb0044039901501ce0fd461f822500fa305408681bf293d01f63198815140628245008a0b19e234e46388c231b3e26fc41a8d190b02560493f800f00a25be4599807d00ea039418e825d140a16a438a87a322be1dcc1d68850844b18cc3e79067102a59cc5018a09140236146788d391b3e160441a939110a201445998bcb024209749ae8d6308d6092c79240e787ea017c53b8bc517c62f6c07384cd17d103a645b88b3112e03a4051923e834732c416d839d267503ae40c8a0319e246dc50589bf22925eac2bf407380e658c205bc40d01a502360df870c80e75a140398011005a017c9b8840505961e5c435888d0fc61ef4023810f011a0e4c17d83bf094206540cd81a301a632648e985f5202a0c541a088190042280c5048d0519e231c4bf597872b3e15fc234955280e75a14039842e811b043c204838c80e7236c15692b902ee03ac14d80732572214c1918819140628045058cf11b3e26fc007808d187e18cc9c0825d2df220d45ea805106463a6c0358819140633c46968a011846282463889e5162e0a1405b410b83a60bd205bc3230dda303c461889d12ce27bc3d997f7112e028c68f82f908de07442788af9038a4b1a046cbe317b6023419188191402367c5e2825d00a22ae40078a0319e234b450688a7141635fc5048c7113320dcc02f85fd2d52303c48d895d016e0f3c11296050b02355c890845529221ba416782430e82042c58e974d131e2bfa121c26b0486107a112c3231032280c6788a0d114e4b945008d9f00a209745048c712d52303c4698d2d1846536c63180012fee042c03f40b78f7a21ba046c02d00be011c0878409059e1ba41c9838d011a065409c8c9880e70a6c46d95810bfa0c8c40c8a011b3e003c05b83231032280c6788d2d141a229c50589bf1402367c6118a0918e234e465e8c3f0c664e0474d8835155e2f2c4f290cf252a11a49038073023f4b941584073864620645018cf11a7218cc94a90cf155e3a6c5008d9f04ba308c5048c7114160f648c58f2512ba01cc11240b7864620645008d9f001e280c6788d2d141a229c5048c711b0a56041b992b900be2ae45e28be317a2014412e8e3d2d52303c221811f02222c7405b87bd10de0f3c972841f226e09143b48e6c816f0b1c016805f008e043c204838d07260efc0ca819b016e21bc43587970fd63b4cbf5818b15fd0ac669c8cf1219e4a5444d88d705ee318c051807e855b5a142178011102a28344538a0b137e28046cf8c23141231c45018cf10f9e223480a9581017e34b41568aaf177e540c5f18b6516664fa402896ab05620f3c9729409056e1e8c792845f29b50adebfb94da8563017c43542ad987e039e41a80e71671042e40c8a011b3e014412e8a0319e234b450688a7184628246388d8d236e067408582f324b9042e6788d2d02161c62028c49500a10a160e983d905e9039e40a8a091ea61e648e58a011b3e31c465e97f71866307c5018cf11a5a09740e98c75181e16b447e822d0eba539c73e80e68507370420f41afa39634b43ec87d725ce3702069c2c50156034a007c013001e16bc53540e98886223c05193ca817f004c007930f14d5015e2328c3a805b0044001805f005a015c1fe886f0f8658c202bc02d17da017c02b84072e3d015e435886f0f7e2232016c0bf01d21f0c0168057144e409cbe6881500be015c05f80e9005a289c0d788391402308c5018d850f86409c015828105160f3c2bb884f270a013459c8bd116d65c8419182f7012638dc2e0849d097e12e410d8dff2b2506be5008c23140634e46c2805f0f864e144279027079e089c00890610f9e28fc5318a8b16a6607459e8b2116920c8cc6a929513ca06bc3ad8f0728b2) (ReplayFast.packedGroup 6 0x17605f88db102a280c6788d2d1402367c6118a0918e23d4c69c8d8520ce01740339501072a214441a863d0c762abc5ef8bcb16ca4fa45ea88c92fee32f48ca940480cf0b1c5fa8835155e2f2c5b28b171cda1bc41d392731961017640a8a0319e234b45008d9f184628246388d8515722f8c5ed8b6b17d22f442ce856f1bf232f41918e3d020e017202fc00f080e1a0c437405d8aa2497c4c3405b8d323eba02ac7bf2a19003e0088003001d00b6c3a8a1e801f003cb79802d00aa003c5f0800f2c5d004e3e68ed2801f017c009800f00b615dc507968500b70044009800f0aee00b402f805b004e10149b8886b0f7a14dc29d8531111a185c30f8e370b7a188408680af0cb217ec288805d259a00b40138011202a019c93f88352dbd019e56f8dc9163901769b8879705961f6c12181cb1a11016e0078f2300264284009804b001e15dc02f801100ba019c1fa90270f2e1ef4a85805a80cf003c02f857700ba004c02580112a16019c3cb87bd00b5019e007805f0aee01742de8e370026012c05980d501be03748138f99079e05dc16788110332067c10e82e908ae591202ec011002614640078577005a017c42984850a7614cc29690271f32185c30f83cf07ea1f3c0bb9107021a0e1c1be865909e214544018293057a20440cc8bf72c4e20645018a09141a56046c28d8d18e2229c14d8ce131ce1c6421298c925d609dc61f81690082303c4f687b3106a295c5e88b1d2a6e30e2014c2c705cd004e007802d008e00a491c8013016238dc242840d13fe409a009c05f001e00a40168577008e48e4009807d00ce0ffc813802b044e0174a828d170e86055430c8ced0c4220545018cf11b1a405c41c8adf1e1e2c740d3807b0e2211642c3405d801e017c0168577008e00a400892390026019c1ff90270f2e01f411386e7090a3d9440a8a0319e20174c0e901680cf00a400986e700be00b40078577008e48e40a683cf02b6055c71b8619093a3d943108073044e5acc5018a0d19e2229c4f588ed1bca1ea2009c00f005200442bb805f1dce00b4023923900ce0ffc085807d014e409c3cb8f03082e04f440a8a03141228046c28d8d1ea631c4611906112de26bc00984852a0a345c3ed84e90126055430c86210cb2046409c8137254203b4c3188392396295c5e28b3917a22c7418e923f22921242076c815140636145a38b4f16922d4c12796ae814f00442fd95be80fb15dc05680731dd5019e014805f005a003c2bb8047247205340ad8e37090a127403990612d6628246388e850022003c2bb805f005a011c014814d02ae186430f84e90cb2046491c815b1c6e1274039956f044e5acc83084a30c42121423e87cf014e01f403340a7801e017c2bb802d008e00a40a6815b247238dc24e80732d6627ac50688a7079e15dc83e883911d901f65058d7f2dca280c69c89eb137e2d1c5318a8b167a2d245a98ebf22da3f5494a852904ee253a039c0ad25c1019e6708b4a80bb3384af8402980525a1202dd2b920ce20545018a091b0a3d4c02d98bd0fae20d4c3240518aee056c0ab81451c6d00a60078577005a017c023810f20ed003e008802900ba00a4039873b0022017c2fe800f0f824dec433805107f622341668dc5141e202c2fb807d0eb6289c0338839303a2cf4692830280cf2e5455c8a5714ee2f145b58bdb16a62f440338b1c80fb13ac3e0804b0eb20a540ca97430209019e40a8a011b3e28246388a031b1a33c46c28a0b065e0e5c07640518052289c02f80730052003c17f87c110ce21e49bd8437086600ac1e784eb0022014403386e70eb206540cd82191432430440c90610e1a280c500845919e2308cbe1938113d1019e00880730052003c02f82ff082e1f049bd8867086610dc43c8051102a280c67880671072029a033c011009d014602f802b0f824dec1e784eb0a321cec00885fd172a2f6c59c974d15fe01445e886e70eb206540cd821880a32f1459c8bdb17d220545008d9f04ba308c5048c711ea6280c6788d85141a282c5a98a7714ae2ae4867811104522274607898504824c3c17e84930e26047a007c011005201cc016805f00ce003c02883fb021621bc3cb8a2712de00ac830807d2f8618cc41c8047102a280c67881a3158e379458295c9067e1bea0d1c349015645fa03ecbc516a6011c5f48815140628246788d8d00fa2c748db8f53027a29dc52b8ab90dce1bb40eb8631059a3f4456f97a1066a01ec6dc8ed708b2068c1ce81a720a644fa0ebcb1d18e25fdc7a98a7714ae1bb47a68c5323ca435c2a7848f149501f6ae4833f01a61bea028c05f00e6079c007c029144e00b40079751002201cc0148067001e014402f896f20c2495c41c810b0dce00ac20b8b21169e20545048c71124618cc7a6845914c628fc37697f700fa2c1438681c53185014602f801112de453c085805f005641845e288151402367c0288c23141231c459c8a5715721b9c376886f0f2e5fdc0eb961f063a079458e880f20f9075e5f48815141231c4bfb8bc51402367c0288f5316722d4c53b8a5715720f8c68f822d0451003e0398067002200a402f85fd144e25bc015906103ae2f145b58b5316720c8c00741d790721b9c5a3981d167a2c841918c01140628246788d391a8a4e0422c87091bb61c343ad82a880cf00a40398011005a017c033820507f6)) (q (ReplayFast.packedGroup 6 0x2dc41c8011001e1a0c01380b701f62f6c5d38047102a28245008a0d18e2367c453800f2bba1e5c2068a7715721c5c07683d30532073cc7d8aff163a0d0480340ed801e57743cb840d027a1a9442985fd197a1c5ca5681cb0b5a024c1c040b781f60bbc5a08b5316862d2c02380ed2bba1e5c083832f067602da083c815141231c47a98a0d114e28046cf8a0319e2011c09e8a8b14c628fc9728cbd035e1dc4425828281f71f0c9c240ed902a28046cf8a0918e22a2c5318853079e21bc3cb87c3008e04f465e871704ea2522013d737004d03ae007887700a2475cc3191d723ee003c43d91d7101217f4008800f0d0621ec8eb80a701ba024c07588390022003c43d91d70bfa1a0c05380dd012603ac02783231696205c5008c23064615dc00786832932024c17b82f9079e072c0e8902715ce1f0c3a5874d008e52840568ac7294a5e6c1648b0481d70c8c7208b5281bb003c6688e370ba21272053c6a510a6029c3c08ff110720c8c40b8a011b3e308c5048c710d4a214c51f8a6315162d0c5a58cbd01ba0bd417b961f03a6029424994ad0b5503765a58323102e28246388b431402367c5458a63197a1a9442983cf07b60f64a5685ad05e64002053cb3917b62e9c5b58b951572295c53b8b53102a0f441918a03141228045068cf112423d4c6388c231b3e229c972941f05ee074c05280a3152216aca5691710a3a5fdc07584ff0a023d0203acecb05d1017e2a08ef880a358c4028968480bb070c64c405b80b6011a028c05f00ba003c3418cd500ce01442bb8d6910ce011c649975f0a6e38dc2ea8a2a80a3017c007868301da01445208b6480a303b402f805d19aa011c5ea8ba1001e1a0c0338b3300a20c8cc4d8bdf00ea1dcc053407597aa2f7c0088b8f1742300450688a71402308c5048c71140636346788323082e146403a81070ee2212442580dd1d364d241ed811f1e49037697282f503a603ea03acbd517be0c8c83380a680cf1014435405f80a2017403380ed2d0a003c43b8bdf00222e3c03a857710f61a0c087804701ba017c59993e90a7614cc24d8817204e60bc5bd8a0314020f3c3668d85184617047b78093179616fc6768b1681bf003c34190af2b7d0376007868301bd019e0339684816f011c5828ac7016e2c82033c00f10f60144341806701da2f5440a8a0918e2037418a93e923a638149b840dd80222e3c5d0800f10ee2f7c40a8a0d114e28046cf8c23141231c45018d8d10f62d945578a510a321a0c35288530bfa041c833876b0ee61dc4424938b10963a6c9a4811f01f622dc4598b3312d226b49b880dd0f2e5fdc237411f80d62d944a3913502362b6458b905d06b20b1ca844107974220545048c711ea6012c0078683014e2ccc202937105961e5c38b8e8f03962be4bc891d2814f00445c78815141a229c5008d9f184628246388f53140634e46788aaf14e6294428c92df020e18f431d884d01f6029ca04819d07b6028c179909e820f4b7c5578a5110a20eac1d480fb25ce117c3ef84192c3d03ee5578a7314a222cc79280a524bd03766ec80dd1e6d03b641a805081bb052433c4067801e21dc02e86830f9209fc023405180ba003c341806701ba15dc6b4886700a2011c64985372ebe269471b861f0baa101492240ddad0a01740339625001e1a0c52080dc80cf0174007868310ee21ec06e807504ce011cb42800f0d06099c03380df880a4dc429b853b30d660ba033c067090a017a06ecbe31b6a2fa45f18bdb0f32004440a8a0918e21c5c0e58b6b1ea628046cf8c23140633c45d38b9519c2124cb628a7714ae2ae400786830d4a17f406e8b39080a4dc416591d30f9257cc1898531045e02d458e834d0bd603644f186dd0ec230ba06ec71709261254b54821129b60f6c42c40bfae7635a2053d7f711921f5c42892e70c7a32f4a6d83db01d10176b42805d001e1a0c203886a80bb0174b1840758aee003c3418619028a1b342de405dad0a01d402e800f0d064e1414682890f2e21dc03091d3072a0c540538cc3001e21dc008805d00ea1a0c20593850f2e0a240308395051a474c18a80a726e621ec41a8b8f16ca2b6440b8a091ea62ac458b95a5259a2be48338e8e814f003c9b985770d0600445ca8be317d22b7c5ed8817140633846c284850b7a17445c08df917a24b346dc8b1c80eb5a1402e800f10f6012420390270f2e017c242807516662d945ea807d8e2a337c6004075801e21dc43d804900ba017c242883500cf2f8c59c8bdb16d62fa449e8c0080bf15dc00786831c6e1f9c2de405dad0a003c341805d270a0a341448797081621ec43b8049059601848e98313072608bc1ca8315012603ecbac96310022017c85b8011202609a440c9311140628045068cf11b3e229c6969641272216b49a28835155e41740a18a9080bf2e5455c8ba714ae2f6c5b58be9163a2bfc40c8a09140228346708c711b3e229c9a2849509261c5c2d696b12bc10176b189685085e236c008800f0d4a21dc43d901500be1a0c3cb805d0dd201f45fa88191402280c6788d2d184609a40339391106a2abc5b28b171c2e1acc03a8a91183101f67a781bf2df9019e00786830bfa1a9443b887b0022017c3cb901500ba1ba413488531572295c53b8bdb16d6595c40a8ce10906282450084951e9e31c46118d9f163a1c5c70b94ad0421) (q (ReplayFast.packedGroup 6 0x28246ab8cf11ea611642c084d7260e18cc2a0974f0fb9039e1af801f01cd077e00581a3a1be087440a8a03034633c40eb90c6828b03541af801f045605ec0ef814501aa565400f835f01aa03d4043806b044e0bc4114800f1bea002c10f82b5007a155c26e84590491087e06a801f05e20d7c07a8087001e37d400580e781ce087a114c0d5045605ec00f8229186220bc21d966c845303541158163003e0d7c07a808700d60bc411490df043a20545018a01034633c46cf81d7170a2e1c2d493aa843b2e4c5da8ba52862075c32e8d72828b03541158163003e0d7c07a808700d60bc432d8145217a1cbc00590df043a068e5018a0b19e226fc0eb86b11e2e2e520a2c0d5045605ec00f835f03bd047e34f800f0d4503560d1822f028a02b408f872f001603541138113015e0d7c00f8243049e0abc14591de849f10541db939284870ff40238e5d059210b4aaf422f8346047c397800b29f20fd4b42422d8d3616f2113c35f010606044eb41df808e06dc33b41a3828a047c39780ad00160d7c00f81b70cee011ca7c869b2b4e4934b424145823e1cbc06a835f034602ac162822f045a01ac04180cf044e077c0a28459048609267f38d572df5077e2ad8561008e0fdc0ef4145803e035408f81a3044e1cbc04984d5090a0514121d3ff07f61a349bb42278346047c397800b01260d7c11383fb200d08b60d182c5045e047c397800b01aa024c1af801f045a275a120d01f172908be06a835f010e54bc2d090d10a22644a0d1c1a3143a05ec05d41a3823e1cbc00580d501260d7c00f81a328a608b60b181870453437c1148b85172638d45c34229a1be08a45da8ba52862197475493828453553c40a8a0b137e28046cf8a0319e24c3c9c18485176e3c5c9c090110d6d089eb7d97070ce2415a005c00f0015068e08f80d506be007c025817b13ae020c25081a2844b20545f741a380d6056c0ef815d0e5e1c9c39680930346089426a85411e021434c0c90df044e20545018a0119e2367c0eb8b8527062e1a0ebc1d70b01089e5c98bb5174a4e0c7908e88844b056cb0b809308b20f1c65b9819044e0e541db8224844f0b241c6896f1aae079a0d1c56109aa32dc36e411f81aa0d7c00f811f009602b40bd8a19143a343208fc0d506be007c11381a30452011c24d811e84530abc0db96ce844f03541af801f010e06dc50c8d71008e047c24d8d0483bf55fc704803c81b720545f640d581aa4a840ef800f06be081406d85d90bca17ac2f78093072a0edc1138225057621e451c8abb1a7a0ffc0224227801e1cb4112c21d1406280469c8d9f044a2e9c5e29383176d089678b90e2843b20540f3cbb5106e2fb20efc35f01aa17642f585ef0126077c17683b703cd08163938a1883cf3124b7d88151402367c83c803283bf024c2f785eb0bb207940d381c503bd07961af82bb0e5a039c55d41dfae0e3124b7d8815140628046c28d9f0b5a00cc7fe8f152c71075e78b8623176d068e1af801f13ae136c26c81810a1655fcaf5803c828b5bec9879706823f02ec0db81db0439042e298853d0dc5041e1ab90b2820b02241ae85e72a5a03e207dc31f03a2320c76940ed932633c44bd89b909664cf435b40eb800653e2071c6a50b4e2ee433886271d55037e0d08758816f16f434d869d008e1f0c37f40a78f821272046c6f917b9016e0a0813f05ed014600795828057003cb2c4027972e40ac5e9401198023394a7d400f8022000c028800f004e4284b794027801e2fb4b8f91d700a1003e028800f0d06009c7198051004e016c00786830056038c04687b70492011a046c00f0d060234071804724725e72046cbe9229e042a015c051004e016c015800f0d06475c9de979c8057003c3418051004e475c015805b011a1a9442985fd17d22ae453b88a117b62d4c5d38b6b16725c841918819141228042508c711846367c7158e47283e2b7c05281d3197a31f4a56977680b7014401385fd0022003c34191d7011a016c0538e3125f2011a02dce7100b5023600786830aee35a405f804702b6055c6688e370c3e1744707402780a2003c43b80272142618c02880272142003c43d80b71fe2014401380b71072023206ec55b20b5023602880272142003c34180b7005620545018a0d1b0a3634453808d160a0cbc06e408d802242845a0800f10f6013402586830f824dec207958709d621dc046906318b62d24379880b1ede069c30b861f167e5a64368972903bd03760288011001e009c05b887b009a428402586830f824dec20783cf09d62c141d382d705b2571caf0841f2d5e069c035816315ce0a4c1a682210432007c1849579087e571205bc00f214213ac05b80df0d9a60ba05bd0a1001e1a0c01580b7001e21ec5b5804d2142012c34187c126f6103cac384eb10ee0cbc58e808d01b902de008800f10f60134850804b0d064dec2078b6b17b6205450688a7141231c45018d8d174e00ac5a98b95079e02dc58e80eb011b428400787c1059a13ac02586e70bee1cc404687072e920412075c00f0d064284ac384eb0f82012c43b80dd98b6202c88f40b7872e36cc16b90ef31f62b7c0d38aff05260d341108219003e072c6d38b80804f003c43b805101d6009cc31805101d60374007802710f602dc40440dd801e1a0c07d80dd0162011a05bc00f0d06014407580270022) (ReplayFast.packedGroup 6 0x546401c813327351a7e0c3888308a1015602a868284a7002c38440c18596111c06082530715030616580c1057d1a5e00786968d3320dc578469790662c02341c91325f21a0a349c1870bd61b92346c8a507c518160b883210c09159635885650d5d1a0e34680468cf339747388fa9008d19de2e990fc852b10cc6b082950b89073e5988b2b039e2c8a33ac57919d919b60af811e8ccf1c9473c45fb8d1a17ea330c5791c21196643588692be6187e29e811e8c27324c2e2461186ba5612304c6e70efe43c2303c44b08a20a0415f4605a5360f8a2fdc68f008d17de2ef8cac8beb463c25542e18bc60b822cfc6e70e121c2c8dd819527be14dc3a9459d84761b9c384853327be0a922ccd03f02563faa2cbc7a10d8e1f5a230c85b08c230e2299c80b0ea614dc3ab412982520b1c026823907160a3cbb28531901615dc1c6c7530eb214242764129858e04a417282e7032a0e341c8412982520b1c1a2823b07160e442988157248a011c34d87c11cba208c2e085c5101614cc3ac438da84615cc83e4129858e40dc1db8357032a0b9c1c584bd07220fbc1f880470252508c92281130ae617341c685c28b0f358c6ce92be8ae316ac2d7865d20c915a6200933e8abf179c1ae808701e9155e00194f4823b047453e4549a69a2db2207c2a11df21d6c207453f90e653e229ccb0f106e2c72298c3910716055c209452196b62d7c5b38b571d8a2d8a21dc43b175d143677b8bb086f3379467889b925560de2285cb1915862c4458383e3161114165e38b6d17d60f8e2a783e28a0307841f044efa69e15fca57807900de4d52272c23b315d135e43b93f6877306941c581cb07711336ad4804913b9132e405847707c904ee6f980b5029e04ea263c64d2b45130e3858709038e11e401e44bf84c61e5225ec3f3071512e601c80370786020cb038794896f009cb2944ad830e17ac115449f972e18b45dc449989f23be224bc83f108a2ea40078b98892321d466940e781ce2eca246c253057d122e1a190fe891317748be44878fae1f642a290252c124c4c6074483aa62644a23fc00f050e598c3ac8785294511f655c8adf182602641ed82f688af1c9462b4455a5f221cc718844d808e1a347194441906e2caa21fc84516e5063e9d988690a7a21aa08bc117031e04ea21ec34505cd10ee42e883d0f3e2eca21bcad717ae2ef47348b78886b16045c34433a17a3582217c62321e910b643a8e311cba1076a148046881f3b948f1912c87c705c435b40bf8d1202fa12fc25f05810f5e311911c87a719bc2478434879b3e4c38d405f80be13521e5c65d1d550ef649d895508490ee61e79412876702140c180f0835338544fd81a9084d0e761ee82f710ba024c32d904300f90e6624794b11b550e3e2b99764871b14e424d8dba85bb0b745d3438990ce21a43468d6e870f2e5c3198bf0870b0b149334381856215fa15ecfcd057a56da1bec37d001e2dcc41b8b8086fb2e0c5848b570af62b2c0018b730c461984955437b86ba0b1477d90ff02a21b0a1bbc1c50e0e008426e43759a7620521b8c34f20590dbe43f85e706c6448c8b18831276a2ea45c18bdd0e3a2c04247878b17a50c4654f800f15790c26333865d1676003c59541cf964a2b14596854f15ca41a40e78303225a18843118459286a2c9a0e7cac5164a005c0f18b2d1662153c5438a3d14c225fc4bd897911d6245c45389bd141227d47528b3706220c2459182a120d205c475791fb269a1f7c18183b9299e073c8c687a1299a048c61d4311907a2cea184c97913ea1f3c18496471671084e1099086861321d47188e5d28410c0e150854f002e05c435b89bb137a24444bc8f531d5e12c438991c685ff322c0f642fd8ae6179c082866d2bca513c2888654857b15a401d82bc85f700dc32a42dd95be2dac16e8b3885e342a45f842e397362e9c3138b9885bb3cfc5f842c395be2bfc5e28b6b16722edc5c08ba702e24c9400b809d244d0ade8328b9885632e042348bd0855f2cac1ee8b5c855b2dac3168b588553272c06642a38e5633ba14dd2bb04910a5602580b2851307746844283a4e23a5c1c6427fa88211ccaf2426b96da2c7ca3c8bf084cf45bcaba424f968e2cfc7688b4e849317342b992351935090e025815d093a55d2117c5732ba508a62f380f901ea169409992ac844f1db4a3b421f933a3ce210ed3ad1771084e4ba8d9f275907ee2d08573250507ce286880b2381079e43f8d7a83cb18a4a2341df8fae1c542a3854f08a6125a0d1cf17176e2f143118b94828b1a1caca40e7906e2fa206ad6d70b0502e60ae811e809f03541af804f00d6084c0b181450bca17bc2ec85eb0172002ca1690df03ce205450589bf01ce2e545d38bb70c4612b2073cf170d6219c441b8d21142902e6027806b036e03541af821305da10f4b67404f81ce05142f285ef0bb217ac02781e51fce5bec624881523ba280c5048a0119e231c46718d9f0b024c1c31986a917e25d3c01981fb1b49013e0a285e50bd617bc00790df009e2fb45ca881503e6075a027d0df034620545018cf103ae02e402741a3906e2ed2073c1450bb217942f585ef01ce12140d1800f1fce5becb838c49102a280c5008cf11b3e16042d586332ccd039e00f81450bb217942f585ef03be039c0ef82930576068c0078fe72df6312440a91dd1406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56ec64a42038e9e03bc94787850dce2fb458e810d04060b761ca84e4840704347f584e5047656ec0af954b0eb22dac29a832f10325d6c02296bb14062ce40d3991481df1d3c947810d001e1e1c3c2877f0eb61b9c6648003059e3fac272823b072a552c09c81350262186430d857709d65d6c16e836b16722dac5d38bed2cce0c8c74a8093040603ba16ed28f021a3fac27281390c3613acbad800f0efe1e1c66480030f0a552c4438131072a0f3c3a786e729761b7c2b59623099e17ac1f2870d2e4659140d3883317de344c58f40ef86d60b7407980ef0be2007c26f436b90662fbcb6a8bc710320e1c69d4203862a0da41b581b9034a072c100820301e21c1438685eb08b2182c40c96fa8c17280c5008c232caa2ce43058bf08e9f4a3c0868785288213920a2c5d102890fa61f4902910b90dee140959a815f02bc1a8802506f659fa2afc35d0bce0094782855f029e02ec17ec57305fa3b8a3a3c0872e511d068f993eb0ea11cfe18c910c8e7b074418c92148e232fa438894f084ff0b1c13f928c831b0cac1bf8a33274103d618680f701ea4d6c042818c8da70fd422542fd86ba176ca2782fd0da63c1238fc3c3088d1c460078f428dff021c95742a38b9a0a8a37ec5cd222220b41b0888a85bb0b745e246fb8dfa2b14581832d16450c2659683091651184e5b68bc721ce2c0229fc35b180900ae01584cc89af1ad47908e98899b424c6f68be287d70a840e8831707d51276b928f5c87d706b464281f10f2e24344348c23079e317a085c9f51ea624ec1f5810a85170a2c0f0410b932626f42c086b700d64cb206cc23b101e202c06c40bf899a15dc05f924b29f103660d287030a6502fe26685db01b202fc75992c1178221cca7840bf8216036426685db0ae614fc05f8be910662fac3448873193e219c37d8cc2817f13342ed887d0aee53e426b8689017e127402380ad0b8914fe5c48b7516222d7c5e08bc515e60c5c41983a71d9a2f1c5dd871d1fb1042e0858305899a203c1a8861312020092085c577165620dc59c40d98aee311c3e784cd0bb614fc41583050d1221ac43386fb1bd6042c29d80d88df71a2472e80a72a32036606c85c48a7f15dc29f46d98d12219a309c5db0ae631421eec3dd1b25015e14b8057225916ce3928704831306240a8c1512a3114e629c8ac90db22b0a29cc53906620cb45744539960e0cdc5714189aa321a8c0c4450b90662ee2266c20b060b15dca7c420b8ae615dc40586130416142c26685d30d1202fc43385391c3a14ec18245398d12544c89c93b31ab90c162e283051055133640585770ae6184c105850b099a13bc70e96b90a7216cc3724539904e4c8441544ef8d364fd2266c5770ae6202c309820b0a16133420286790d7113362b9857703460f3c27784cd1376397416096b9142d142e438887310c2068c29c89bb143e142c1608a17099a08ec3a9875b279e16de41b8b5c8a7321cc0d189910b6e14e2277c99103463f3c37d8a8314be28ec5838b1915862c3c5888b0b16122c7430283a909dd1bee4c881a30b6f085441b8ad11bca2e1a10acadf1bca2e52105c6130ae615dc40585b70416012c34d80b310d621bcad3887110e614ec2e2881f042a13360d189bb21260b065f48b6b15be2f141f18b80842b1be40d18991042a424c5b58adf163a2e541c086ff1789085637d8bbe841716dc30985730aee203c405849d041621ac437887110e608542e280b3248a57cc7f58a1716d62b7c59c8b1d178a2e54a658b5284bf2d645648b07249e2d7210ac79710e621c40118823103e1c7c3e48215099a064c0cd822104be0b043ab803b09d908560d181e10e222d645648b0715d208541988c97034e4472388c1a320d21c4439e81a7034a08ec50b473d906e1cf239ccb1915c62b0c588830316111c7e40f882310e6068c3cb8871004601243e189dd21262dac834871086f32e445ac8aed159a2dbc67b8302841716dc309880f101616cc34e80471cc60de443488271056428c105836686f31a242b986130aee1a7432d885f034614c48498be915be2c745e28379172914c6aad85308b6f1c7c34e869b0b6d1c7e30985730aee203c405886b10de21c4439879703461c7c1859399062a20841a7871121261cc63e097be8e232fa45b58adf163a2f145ca9813170201ec388471f90d621c42b986130aee21cc37c81a310de076c38f87c121262fa45b58adf163a2f1457f8b81065a0c0a38fc80f093a2adc05894d90b89184e309871f10ea15cc2bb880f10161cc439c85b30d3a1a6c7c08047062a0d8471883fd10d2428c0d3873d10822e3c56c83d7162d1cf65688baf170e2dcc5878b2b1a622bc239cc87510d60ffc1fe80471cba29042bb86b88df71bec5c7461390ea4be492485d30d125cbca6e86128e6315dc623471f90ea332c2d996da8e2305c42a783e31b3226ec4de88e51496129c06646ff82e24a0403d832d17662dcc2c187990a9e1164384875b0fae27d447289d5019a129c77b46f996c62b5c5d78bd7171a2ef45bc86f90c461bfa382c6e92bd91bfe6e583e28dfb37ec6508b068df72b645d89281162d1be656b8baf177a4a0458a46f7a0ea0c32372cd350d711b8e68f8bae8db701ec67c46cd908a2caa363c845175d1b0e023811f0f7e324235cd56b1f8a2d32329c6530be51aa643a8dae8d47) (ReplayFast.packedGroup 6 0x38c40c08363057e181c227813507fe02ec3294117811e049c143827301de1e1c3c2877f0eb61b9c39185ef0bae008408b88751c62315c15f812d2e1604c41ca842910d21f04287813308b23992099c1a30e9e15fc4cb8991126a287c9cf8b1d16724c2c56f41319c6244cc023861f0a6a15e406f8810825b21d495286a92a9644cc30f4117824e175c2f7808f01de0a1c139877f01ce198429c81a30c22097c3b08fce811f03bc093808f025a175c08b412d811e03bc14381270ca209cc94786e7026219e42ed830510ea208c7b583c5025904c604782ef024e0a1c13980ef0f0e1e143bf875b0be60d4409888751c620fec15f81d88263553c38881a30266311c2f981a302622f6c5db8f4911610686aa28711034604cc62381a3026320dc5788b0f02622dca099c52116b9023e0778127011e045e2bc969e811f1afc093828704e603bc94787850efe46b41828a35011e10142cc408f811e203c328875b078a045c025939909da55e43cb8133142e04ee5e28b6b02e22b7a099c539142e2fa458e8aff16d62d4c15083971ead04b60478117081a02c48bf41278dce049c09682cd24dd04b6093828701de4a3c3bf86e7025a04ec2f38229101e162c1278133103e209429d8867281a02d4bdc85352af104ce143827301de1e143bf86e709221c34aa7819502660682127d54f06120682114d1ad024d04ee09391ad0efe0a1c09386bf025a09cc077928f0dce203c11487010b1e164441683512a9e0684184813b080a42ea09dc3c50276093c2068116849f203c43783132af214d49ef4229824e1afc0968025050e4a3c127808506a208a2127c80f024e1dfc143812d01de4a3c2f8824e8d7f21d466545f1901e553c0d083090a7602d42f88405142d17c6434882122fd14ee206886910de208437b43098f861f0470e8047142e04260848fea849f1dfc143827301de1e143738491104e1c34aa78193032a068409987c30f82218402383132c36285a099c75909da14d44379371079e04cc50a86272f8506865f48bdb176e2bfc5e28b8104262b7a099c1331386229c50b8d7682670b0441c8b45168e1974127412d946a1c8c2f1847700424a0a093c28704e603bc94787850efe1b9c0998875024e1c8c4d985e308ee0b841b3870d0ae602140ca85a5006204b427285f109a6528c250853b0eb1049e07787850dce049c93785730b9a02dc0d094a3014e1d62098c54f2f3e3be2093c77f251e03bc1398287026621d41848025024e1c0c21b96170176056c7f541278efe4a3c0778273026621d4098812709ca10deba98a171f3d0c263ad954f0e8a10dc18486bf16ad0c26184874507ca1d7432e8bbd15e61b3c569475d95e22ebc54a8ad08e8b2ab45b54437a6360f94226899f133a3d4c4dd86bf086e123c50b8c3f0eba3b0a35fcb630d7e2b221f2cb7516e62b2c5928b570c4e0f2a099c28701de4a3c36583e5026621ac434865b0f2e1d1430f81590586312c50b4703810a179c07842c397b62ce457f8ba71702123c0e883cc82674a3c1f286cb004a03bc145813305860fd450b8bdb0d472ce457f8ba715be1b3c5c0444da87e5f5c2d68dd9013a2b2a161c6cb004a0a2c099928f07ca0a1c13980ef0a720b0c50b96b90f82219c29a8c9482674a3c37380850762179c41387030e0228a42d2880f006204b409981a509ca03c411b9138850f21cc2c2828706ef39c4206844c850f137c2c2845510e603bc94787850efe1b9c0c783770bda455c35185fb10ca0a1c82c437784e6137c2c283cf08aa21cc077931f0ba617a41bb4273859209ca290cb5f0cba14823b0c675142e2d4c5ed8bc515be3adc1e897548ceb2b9c57f953b15e10de65c683791711134650a8bb685a71b9c0df86ab1b2e5af40f0427384e61e14a20903f04e6134437382d305161aaa26fc8730b0a1024203844c84e7134437382d3099e09ccc59882106ae1e1407786e7031e13b433a886910ce1d640af955a84e71344373881105a603bc947877f14320d5c13981bf22b2137caa8475d8c4e153c77c8af08ceb1b9c3e1874503c2182e0df81a48b0b21cc43588690f8617ea1bbd439142e2ab2139c4cf04e617a487e427394320d5c37382d304e6134426780ef0f0a1dfc2f8860b27660ddc2eb85e30ce90dde0108f5906ee13749378459034618443a7858500d6137c175474f972a2e1ca9d8b408c2326346119061142e3ada305c77f0f0a133c2688a1906ae17c437382d304e6008440880ef0c161d3c41190bd0c211d3e41386cb0bae19d2308c82310be3d6434e85308c171b9c169827309a2133c435886f10461f0c3a283772cbd17c62b6852f2766569a139c4d10dce0b4c0778787251e1e143bf82732bea184426fc395142e5c52268c34531662862267c0ef29f10f962e6857322221c0451443ddac2a2e321bdc45106f6112a1c3c387178d080e3198de481df0114048c00f2d450116022924300050116077874f251e043400786e704061a14340804704720dac3a182cf09a23fd42b48395008a02445f78b1f16765aec16ec1a727a9024607782030d0a1a04947810d008e0dac16782390dce1d0c7fa80450f0a1344aa583950ad21d3c3bf883317d22c7459c8b6b17f65aec0d381b901220f72101c00f040658fc9218203001e4a3c3ad82dd10662f1c1c3837485bb043416e436b9fd6)) (q (ReplayFast.packedGroup 6 0x4a3c3c2875b0142049c09985e10bd6060c59c883d17e205e643d817883072e5440a8ba717b62e0455c8a57140628245008cf118e2367c1e9977708b617fc2bf41338126105c0c18be9157229dc09984ad15fe073c07983150692206c59c8a01014a07448658c2305ea082e422904c839f024c2568aff17d2020c58e8333103628247a98137107a2fc443d86930a82156c3ef914f05264f62099c1830266564409b80a910f654ca099cb81091e2bfc01280f7062a0d2440d8f831671049e5d38bed026617ac09341799ce21a0a099d28f03062e9c5f680ef176e04cc0bc88151402367c41e85ad17e2196c43d93ff0dbe156c018914f08950676042864f08ee16920bcc31506920d7c40d8b3915fe28040e892fe82672e9c5f68127b1462e02050c183174e2f6c08c875b16d60284042864f0bc2169438084771702123c0938093272a0c541978a191639049e04285e10c9e169422c8183076603cc00a8315198a12ba050cb6b0d4a02f45d38be917b62ae453b8a570dda2e5440a8a03141228045068cf11ea6367c453866f107a2fc40938b39026616b46ec97770b56024c2f58493039e2bfc4f18ef90f464b9c2a881791312051c09f80a10339073e00f8c08834318ac7a684f50c0106764b388d3187211bc14f8d57084a0cbc03f41798b5a303c7cb8967230e355c2c0862b08dd04ce59c866f19e229dc32d8673026306bc3cb93711abd049e5d38bdb102a28046cf866f141a229c6118a0918e23d4c5018cf1172a1a9405e8ab914ee295c1918127035e1e8c4618443115e23cc0ba8131033a367c33780a30b521c6417985ff08421094123916682630c8c5ed88151402367c5048d45172a02f45d38ab914ae16b46ec97770b56024c00d85eb090a08447578aff003e48ec07884593075049e3399300821703bca7c80e78eb61dfc947811901de09cc01680bf0212039c392878521fa21cc22a858509be17a42f68c0d079e4ecc2b58a171b35039e0d1810b01ce09040938a49161e2edc5d78bab16ba2e6408b81cf26a6287c5108a2316e626447a989bf02623b12093cc45106e2c740998b6b025a049a098d6f90cd219743328a6d16e652bc6e08e58825b2edc5e2865d174d049e9a993a6821302fc016872504e603bc94781190efe1b9c67e8109025a049c1b885d7060a3dac50b412d8346295c5f48a7715722c745db8b95178a2b7c940899719e223ac45389b929f210b45b5813b05820cb475a92ab0d6e175c61881490cbe153459c8dc10351049e07780bf0212068c016872519fa09cc3ad94f9085a04c497686fb024e04b2098c0ef017e0902093c837022f2d74a648ad0821300b439280ef0cee53e205fc02d0e4a03bc3c2877f0dce02fc084811719fa17341b88249024e1bf414d80b30d1655d2093d26f257602da08bc02d22c200b439280ef022e177c87e94f8822f00b439280ef022e049c24894f8824f00b408b81090dce3dac05f827301de1dfc3ad80e7309205e4268865d0262049c9e441319376267450b9776822f00b405f827301de4a3c08c877f0eb6045c37d80e7188e05e40988a49153e2c3c5db8baf14da2cac5b982b716ba2b442a783a702e2087c953879312aa26ec31b83db084e460c6e04179974e2c341718b71159e2d6c2a792a882631974226899d1376049c1f28b80824f19742a78e8b0d6a189c09d411781de00b4085c36108ae53e2084c02d017e1c94077877f0dce15cc8b081b90e1a11642c58371099e43f4073810917b62ce45c08bc515be2e9c2a7848f013a4722084c0e7106e495c5d78b73056e612c5cc40bf8e4a132c17040bb907e2d12054c185243500b6077802d29f1023e3208bf0805b09cc077877f011e02ec01680a9104e21d421b40a9805a02ec04780ef050e049c13987870efe1b9c391843710ea38c47c0970b085a0afc32d8131085221a43cb8a17058500b605d808f01de0a1c0938273251e04643bf875b005a02fc21685a70e46068c08487110216311c388872301522c545b190ed279e3fec1b640a9817a16dc0e78a1f1442288c5128991125e24ec4bc8f53137e229c533811714ba333405492df16122bac1bf82a102f102a6b7c854f1cb6396477c86af0d6e1e8420d8ae315e22bb43318c530151042e0128b1d17b62e5459c8aff178a2e045b58319021504260d185390df204245f48aff178a2e045b5830315bd042637c853903460de409681090e2104b65888ad316be01ec3be41098a720df42a785b70e724f3ca648a211ea6425a05fc02d024e0a1c13980ef0f0e1e143bf875b025a1c8c0d0402d8176023c09382870dce0b3c01680bf0211073e9e792ec82135cdc28040bf81de4a3c3bf87070cc202fc3e0849b192a3c0426940bfae6e011cb5c8108805b1b9c16788110efe09cc04780bb105a209c43a83670e220c540778287024e068c3ad8661192e02fc0d38241039e2c3c5db8b2b16ba00b49e741cf839e20dc5b541cf804a20dc5ed8b3915fe2e04085c1d10542153c0858e58822f2b948728b248177023c0778287024e09cc3bf86e7022e02ec2ed820b102210b416785392986097c3b081ce8453577caf740bb822e023c093828704e603bc3c3928f0f0a1dfc3ad80bb034204b643a8e31057e04b20d0c7110346068409941d98f2e4bba099cbdb176e2f145d38f49170102ee21b85f310ea) (q (ReplayFast.packedGroup 6 0x26fc6388bb714ee1b9c3eb80db1b822114670871716a612140e580e501be2f1434485bd101e06e41f040e58cc617fc2a884a51e99037e311936281b720545048f530fae146c67040c581de53e43bf8be917da205450589bf14123d4c5b580ef176e2ae453b8a57251e04643ad80c50ba217645e281a3111a2b7c09d8eb90d6e196c331865f0a9a219c6e09020818b1dfc5f48bed172a205450589bf14123d4c5b580ef176e2ae453b8a57251e04643ad8b81016e036c062865b0d122f140d18ed081b71e5c3e187c10fae1f640238545027a3702062cbed01de2edc3bf8be9170202dc40a8a0d114e282c6bf8a091ea62dac55c8a7714ae4a3c08c87850eb6219c437888d079e175456f833b018a04cc93587d90a8a0a7c6e081650842036c58e807b29a25f2a06dca57157230e45008c2314123d4c53b875b05a20714ab883b5090e2ce2062cb6b17da2b7c19d877f079e28344538be901b6059421284210542031206dc77f17d21e843d18adf079e28344538a091a8a2dac55c8a7714ae4a3c08c8c0f1b8230e420f93471aa603160548afe816f18ac2328f4c81530e545008c2316d603bc5db87870f0a1b9c6af840516720b3c0dc84e504761f141dc82eb1639029e0428b6b0efe042c5f6805f17d203bc3ad80a70b9e17242e58adf02762f144468b810676153c40e8a0914163d4c4df8e5b264e53e2053c05f0ae603bc94787850dce28a423b94f924de02dc05380de810b017c077928f0f0a1dfc0428573018a193c2e48489024e02a2062c05f010a15cc2bd877f02162fa45ed80ef176e2ae453b8a57251e04643ad86e70dda2f1409887972e9e1e8c3d080e524de189409b85cf0b962b7c06d8b8114062824505854f1b1a3d4c4bd89bf0fbe0a4c0c1865b0d361ad48a7816302ce303c4b38c3908e20a741228247018a2bfc16b81031639060e3bf974f0f2e248cb1e83ff01be5d1a09bc6e724de15cc077878501be02da098cbc50ae62fb40988a2908ee2e047a38e5a82632f142e580db170238fc50440e58ae61dfc5f4928f0dce1e5cba7926f01ca196c491963d07fe037c67a92f30b8d037e07787850dce528c06f40e5978a15cc5f680e5145211dc3fb40e5978a172c06d8b8128c2282a042c77f02162fb402f84170b4e2fa45ed80ef176e2ae453b928f02321e143ad8b95010a2f1440a81a3140628245058cf11ea631c44df94f902620f3c07289230cb61ac40a0820a81cb3d3420b8ab914ee295c3eb87d90a8e09bc09b86b1028229f485c80e5053a2bfa09bc7d904de1f5c2a38663118625c40ef41318efe2fa45f68815141626fc5008c2314123d4c5018cf1172a2f1407781a3176e29dc52b928f02321e143ad813102c606043588adf0cb6198c0728aff026e1f6414e913e826303bc5db8bed178a1dfc5f48a7714ae4a3c08c87850eb604c46e480e5163a2bfc0c187d9053a0a5c89f86630ac9060e3bf80ef176e1b9c3cb81370d3a1a6c29888451e9e2d4a09bc79717da248cb1e974d167104c62c0806b082e2fa453b81190eb62b7c0988b811da2153c72d85290cc652f435b41318bb2446459c8131163a16fc049974d04562bfa098c4b92e9a2bfa042c05f01de0214093c87b29f1040e1a9871e81cb37242c08b1d00d65cf204bc62b09ee3d32042d4f9249239748a7405f81422e9c0858bed010a2b7c0778bb70efe2fa45ed928f0eb6036c5018a09140233c47a98c23107a2fc46cf866f012e2ce41948e99013a4e5432d86730b5e2e0402f8b6b10f6040c86580e515fe193c265848882071e5c107886c81cb06145048f53140633c43ad87d72196150457f86e10c4200c409b96071f71017e2428adf013a29dc08c805f05f22e5438981ae812f1dfc5f48bdb01de2edc0858ba7251e021406d883d17e228247a98a0319e2028453b81190eb619bc04b85ad1e6e16bc32d86731702121447a8b6b00be04c45ca405f8c9e122423b84cb0bba2bfc010805e812f03bc5db8097039e54d204bc10b17da20545d3808515be025c04d809301de2edc5ed866f01421a943bf8be9157229dc94781190eb6280c50489431ea631c441e8bf102061f5c3ec81271a3e1c542d480e4824f09a414c85fb11ea2daa072cc0f113a23bc4c580e48207248c0da85fa81cb154427984f90c02211408140a1974e042c5f6808515be03bc5db877f17d22f6c55c8a7714ae4a3c08c875b178a04b4050888d16d604ec19d895b1d7228245008a0d0c4a3d4c6cf88a729f219bc9c1809b1b823bc43ec40a181de04b45e2877f02162e9c0428adf176e2fa45ed8ab914ae1d6c06d8a0914023d4c6cf94f927564e0c74c809b012e2ce40508aff15220a5ca3440a187f60d1c8034085974e1dfc5f4810b17da2f6c07780a1025a021455c8a5701c902160858bed014203bc0968bc50efe02f45db8ba717d21bb459c812716d602145ca88150346280c5008a0b1e9a3b6c6788d9f137e13f49fc846f03ae4e0c8c396ab11b22592042c0a102161dfc093888d0eb64a3c077812d29f22edc04281830f2e21a40e7c4051abd060e5b58be917da2f6c099946f163a20541978a0124d6367c60c85412eee12142f284770e4e134a099cb6b15fe278c19c9268824f042c5f680a101de0d245e28ba7176e20545008d9f29f24e0c1fd809322fd02865d380ef176e2f6c0858bed0efe) (ReplayFast.packedGroup 6 0x6d418383898bf61f0c0154307836a017c43983072e1620ac9dc886b0862156c6f54307881a21cc1da81b50f2e003c12e802b057e285c0e0cb6b16722f6cb8c8afe836b21cc36c81b5071221cc02f882b06b63654962841b001e10720dac3b910e6017c1c48d95001e10dc1c488730836017c9628d9521fa20ac18383d3062a06d443383cf0cb60704a01893f123e2e9c74c8ade838321cc02f882b06b6003c0e08af087a721cc20d951487130f4c439805f105643f41c483610e6a0f941dc438987a621cc02f90fd0712106c212872b093a10a432d868904ba003c215843783822caa215d5d9092e003c4228ec115a110a643693b3031110961e9887300be43f41c4841b001e1cd420e86890dc9107650b852a87a70ed402f90fd0e5221cc20d825d07a6003c015871128a219d422a887308360974007841d142e359c5b5441d801e1dac0e08bb6871321cc1c4441b90d2219c20385fa87cb0ff41ff80470bf621cc9fa43d3801e2eb40e0c02b108a137c12e405f881a09742e9849710e6017c15f802a82635c2c015405f881a097402f800f0d99017e206825d001e1b1c098840d04ba0ee41e785d30bbe17a42f68873001e00ac07386e700be1154b318acb16ae07042fd8321127634d44aa8b7d07a6199c1f28b8087a72bac93c8b8080bf123c206825d0ba617b4007805f0b5e211415b405f877204c42e9840d0bda115412e83cf0bd221cc00789a31282017c0e0ce2b13ee50e43338b068263103412e85e90bda003c0988b7717922cbc56a848f1c46268c35c89411c5611545b041318ba6103412e83b9079e177c2f485ed001e0704212813119e210fc1e98b2716562ce423494a687a717b42f4840d0382003c20d841d0d7104c60078939133604c432d8d3507a610a45658b251c562d5c6318929064a2baa214c48f0b5e210415b442584ba003c363441d9a6a196c09841c1881a097400786c7001e17b42f485df081a0974a6188730d4a1074098865b038236146db8a17108a219c54f8b73170e1e5caa641c1881a097400788730bda17a4a61841d0262196c4e981c1087d10762ef85e91336267c6c2897b18e2106c5938b2508d2123c68f84ab0fa21bc220dc9a31282103412e85ed001e1ae4422845515a238ac5ae440d89be00aa1fbd1a715860c9458143e596e62c245b792f715950f4e5bd8ad91e722cca1e2cad100f62e1a1dcc58500550ed62f4872f21f90ece36a96db26ce14f405c43a397522f74a608d470396024c6aa439d8f7a57ba1bfc6872e350df638c82770e290de6438984709de08a21bbc8830576159c9f94375801e3a321b6d13d09de10721afd57f085615621a4c3f707f2011a1a3c03b037659f215cc2b900790c26a26833f07de368c60a815582aa044a182c6af0d6213ec71243038f421f448a991e685e714d433642e3899652d2170c3db02ca1092169c02d0e1502be2ed80ae8587188c7a442bf86ee1612156c71d19590aa628786e923f907ce26e84d90a5a143c2b681f323f90a762f385b884e7189c139429790e25122143ccbb2ae909ce32e8ea92759026e2478977133616bc337809b0aa909be2f3882c84bf1cb47db425d96a6093e0da96a2848f3eb4a69422b8f3e0e72107cd9f04b9082e234876f053e395c4f98e5883bf41f401541d7942e2d4a0a7c2bb10f20fec6d881d71a7a053cad941d787f60d1c22441cf8c7a16320dac00f142d068694784c2830b12942bf4183855216020b3cbc50a9e2fa209bd8e7185904ce2bd81d68263169c22640e39066038a081c63306e90396166890081bf0b2430540dd859214fa06dc57509050316007952a816f0b2c2b440a9858a122a053c337257d025e19b8302810b0ab45ae4065893617642e2405f908a2b42017d28f02162fb40428b6b01b62f6c02f80a7018a03bc5db8b950efe169c5f48ab914ee1d6c40a8a031412282c6788f53137e00bc315845f012e02dc7a685811df21f7c3eb8b8108b22bfc14c87972e9e1e843cf87270152037c433888d0d4a019406e80e5027a22744da867a81cb1b9c023853108fe16f206ec55b0936134a032c815141626fc3158f4d01be0f3c22c80b7170228046118a031286295c0d0884500ca2d4c6359371080e2ce402382f501ba11f206fc65b0d1213f45e240a9ae9e1e5c06f402f8efe2fa40858bed17b6029c5ca8085102a28247a9805f018a03bc3ad94f9005e1f643cb80a9079e037e49188690d122232054c77f17d2042c5f68bdb14123d4c3ad80850fbe15043ec87a10f461e5c50688a71402308c9478b6b01b6017c05380c5157229dc52b8119084a107c06f8b3901522c741d18a07146d02a63cb808501de2edc6af8d9701520b4a06fc77f17da4a3c5b580db084a058c33c888d0d121b749b88b5331f62c7416281bf2e85036e19c833b06460cbc57f8adf16722c74041946e805f1dfc947811901de2fb45b58be9102a282450094f9184625ec5db8ab914ee295c150829f116e22bc01787a10faa370406f865b0cc6248c06d8bc481bf1dfc5f487d516d60a8440a8a0b137e28046118a0912f603bc5db80df178a1a2449180db879e1a2409e8797108a2d4c9b884071672011c19182f705ea024c04c8713028a00642588b80805f295c55c928f02322dac3bf8be9053e00bc4c582a115fe1d6c0778bed102a28247a994f91416)))) (q (q (ReplayFast.packedGroup 6 0x2e0c5e38bf1032e080a0f6c02b03da1b9c58080ab15c22e0c0c88ba901362f1c0fa89751b3e2f749d6847f2dba2ee42ba8f6a83eb02ac570809b178e2e0c0c88ba9160208dc5808b8301562b8400b81911752463cc0f979283db2c040558ae106622e0c00b81911752026c55e8a5914f22f4c0d68bf103da1f3c14789cd122a24cc9c781f903ea4e5c774826d0eea1ddc45b88bb124e0a9c1d3923d112d0a3e48f8b8303222ea404d918f051e19c42d5428f97062c040558ae103222f74111847e83db2fc45e38beb051e25f40f6428f8ed606b44e686f2846f2fac0f6d08717b9066eb69847f17b902ae0c88b0101562cec0cd855f163e07b45f88237035a0a3c5b681e9126231c45ee81d12d2d0a3e2f3836310fe20aa11bc02b033607b45e9871d053a2db40558b3b0abe2c7c580819117e22ea45c186e70efe18245ee81a7032a0744247823703d107b6055819b0abe2fc4b6e83732e02066c5f5802b01360644b6e8b83178e2ea45ee81ed230108de3a99003126108765f88ba917062f1c25b8197931a367c07acbdd00060872055c19b06a2009404d85e721c209bc11b8105032e1fbc01596dd059603d405586eb31ca10fa11bd0e110fe065e5f5826f01362f1c5c1819117522f7439a819703db15d48e782f11d89065e01586e71ed65b720c8c1970bb607b45cb85730322301c919910883232fc4012819703da2e5c17e8b1f16022cec18c85730bb62e0c5ee917903222f4cb2e8711035a1cfc1b7890f13a62db439e9085074e129c675419183da06445cb41ed8af603aa0cbc19701d5066e2ab8bf0832f2c045c18ae1002e026c5e38abd14b229e42e6857301be065c2e195750126196c0f68b6d02e20cdc0cd88e311ce23946c28d8d12f626ec1188bf122061ac45ee862105e218e4a1a8fa708b201ac9c482370e3a370c58f83a705be5494999423788b22fc4111908a84632f1c6608bea83db15cc2e681ec832f037c2b985cd16022e0c570801701362f1c242819708b2092404984af12fe23ac0cd8b6d03db0d2cb698d3700562fc439a9181049d066e0b883370195065e2b985cd045e2fc441a907d17c906462b9802b23025b7206fc5730b9a0a6c06f41898ae6173406fd5750b860574059409b9602117c5c180df17d621f407585df17ba026c6ca855f15c2063c23f409b88be2e0c58080df17d603ac5ee8bf110fa2c7c2fb871d17a606b42418ba9091e026c570966f1676121c8428b6d13a636340f4409b97d62f745d4848f0bee1c745e981ad17e21a9455e8a79002e11fc198923116da0e9c0c4845903da2ee416b848f12623634638837d013506266c386f481bf037c2ef80ea81bf00ac2328bd3005a064406f818911021f3c015846517a61b9cb518003059e08ec152875308aa14dc11e90230f9506463e7802b08ca2f4c0c4888101be1b9c0168191032a5b740cb82a50ea614dc3e5828f204649d47f54191805611945e986e700b21c3c23c8191047611520c8c46517a61f3c01586e70e1e11e40c4870b1042016444089c1059a115411b819b06160c3c0ad841081bf06244408b6d0f9e00ac2328bd30dce117c5c18b01091606fc164870b0e1e20847c682e500d60e5409a84970b22021c8c084c715c227041188017066e037c0e58eaf122a35146bf895703220f3c6a380930191125e373870f23aa5bac152929c891700ac232802d17a510fe7b582cb04761154299843e831311945e980eb0bbe0624413448796762e0c86a86cf15c1120e22f818e88ff2ea43678b3a88cb2fc422f876b0dda00ac5c1907929f2000c2ba8643300e07b40c7845923e62ea43789851138a011c65182390f061e5c68f8bdc88bf117c232888110fa11c6238802b163e53e4b98800288cb119458f847f0bd2363a23fd3b70e52117c2328b1f0bd22fc45808bdd1b2a2cec0e88bd317d62db418f8587034e1dac9288797138200ac16386eb0476365c14581a482af055c089447d8476313c272446588be4edc394846508e32c045b6832b17d62f4c5f8876b2d6d11969db872908ca48c4075446596762fac22f8bd316022fc439b846488bf117c015446597e20b44015970108bf00b4373872323fa03aa22ac7530eae14dc276443f847a10fa226d0a30f9510febad838a886f1b2c21b854b111510f65f58e5b178d10de36589b311160d8401082a888630e5487d442b813a0c8492f88b288533e745688e6916b9109619b801702e2153c6bf897d137e033489683e300d63912137c35104dd10765d494e91675103616386e924dd0f961ab8c5681ab361467880d50de904161ae85e7020a1bfa1e9c50517050ee61dc8e930c32187429a80468773043c63443b580d631521c4c2c905d10bfe3eb87df048a09c444a42a988ee1c8c2f184dd09b214b415442bf858a10f2156c86710d2101caef428190e253e20eec1dd2b4a0a048ef418f8ba6012ca7c867f13c2190c001418985fe53e20a8c0eb0097012c015405f859e044c1c9404b82a221cc0c4966f00be20ac1b190fd0e460ab426f858501ce1b9c0c79663009506260c48455005506260a8805f21fa1c8c43982ad0056137c2c282bf01ce1b9c9d996630bf60622183c7a3259106d63db802a809717ec025804682a306d41c48307036a017c439886b051e0ed402580470f8200aa025c04b02a10ed669a802a860f) (ReplayFast.packedGroup 6 0x9c0008225140620dc5dc8a0b1afe28046118d8517de015c0a4876b106e2ee4a2286f108b262d45708173834e2ea483c83b7058e3404175831506a60cfc0358b011676107404e8e4a829315d45f8876b0b96511437881a708b2166c32495312cfa41e474682c7046650ac37581a51d460a2a02bc027044a28046118a0914062fc45f5876b163e31c45f78e6d035a015c580411b875e18e4428405797e22fac3b58d8517de59643798bf110722d540d3888917b9009e5f88bd3004e5b8c02b811b0dce077a08dcbef1a1e33c40138bf12dc60e1c5e986e70eb6046c22c819b0e11046e2bf8b9681870fc4bd984e92229023667891b680af009c5f8884b17d600040138bf12dc6015c22c8bef17a61b9c3ad94f900b202349c58b96811b069c5f880272dc62f1c5f58bef17062054a7c8bd30002015c6458a0912f6153c22c84b308f2023400b81b9160102360008bef15c2023458f96dd27aa63d459d408d8dce0d5416481a107864a3202bcbd30dce2fc43b987710eb6015c12982f080af2f1c5f78b83102a282c4df8a0912f635145018cf10a9e2f4c76d86b70cb61b9c5f8907929f20b3c02b8b9702fe06f402c40578286105c55e8a5914f21604035811b113623e40b9807b01862c7c25883b72c0e0bac2928b01034e015c855402797e253d45e98081004e5bb43738252810303bcb2c402797de2fac01382f1070e11dc5c1881514123d4c21e80810dce0232040c797011a03bc7bb8058804f11645f780271e9a2e5a013cbf117d62fbc0008cfb143e3a343738bc7106e2ee40778851072a41e44fa847908ee0b3c9098b8320460fcc76d843d008e196c3cb87f280032fbc0138b8300022f4c0a4808108ee3952040cbd301022fc20a4cbd317e21164040c83717723a3400586e701de1c22000cbeb004e2e0c0f38bf116da2fbc5e38815140628245058a0d19e234e47a98d7f137e229c41c883716aa2ee40f680011cda4f3c4288e8d034e2c7c1ca83ab058e02045cb98210b0102061638459157a296453c98b505ca2b84175831502e23ae403586b70cb6147406384f702fe052401d8dc12a71000622c8b6d102a28344538a0b137e35fc5008d9f14123d4c5018d8517062fc45e38abd14b229e431083870c6618e431b81f1163e603c1d38197252222dc35988af11aa25a4035801d08da169400085cb01022ea40b890091fc2109c8c68dc083e315d431b86390c66188422c8b83157a2964c5a8ae123b6168c19d8171175201aca7680cd116e22bc4b4801d08da3be435393f883db37845f741e7804e2fc45f596e317e21dac5e986e70eb62e0c5f781e7172e0e1ca7c800b22b61c220f3cbf10ed62f4c0efc75b23fa066e00594f8804f2fc45b68bef17d6009c5e9819b0eb65b8c37381e7163e077c3738bf10ee61d7c3b88bc7102a282c4df8a0912f635147a9854f16da2af452c8a79034e07140e38b0106720a842a4840f03e209dc57081f503da0e1c76d86b70606050c29494ea83eb2fc43b9875f0ee22f1c40a8a0b137e2af452c8a7917720bc476d83030cc6197ca7541ed810e54c4986954708b217d45d441e797de20545018d8d17e20cbc1d3903303bf0164a7c419b804e2f4c5f78bf116da20dc5dc819b163e603c1d388351a262f940d386e701de01620cdc02717a62fbc5f5881514123d4c251861317e220dc5dc800b03360d6450c419b804e2f4c5f78bc717d620545048f530946184c0e28bf1106e2ee40058e590526282c4df8a0118462db455e8a5914f2008c570821b044205c41e981cb068208c431c8637167614746e0814902963cc2013cbef178e2fac40a8a0b137e28046cf8a0912f63d4c5018d8d1a72128c5f88b6d0dda1dac41c8e59087a184caf18b55053e51b422c802708ba119ca22819b053e1dacaf1854f157a296453c832f074e4f3c35986210c7201ac45988b70b4a223c457923d00c62b8400c85cf09622ea429385ad0cd237020cdc1a709462f1c55e8a59163e0b1c7ad8ae107a618e4ada41978ed64b2a0c8c643021e1a146b2410790662eda07ac10b016b1b9c3858709032a11d422a40ab8e46349a04dc09b015602d407a843701d503d605a80ab01d61c8c23b8ddb005502d60558b0117a602d458f80eb0bc603d45b681070e522fc40c8826f004200acb6e872904de2c7c5b68bf1074e178c19581ad032e116493b4197859607ec26e90dd0aba0a0c05bc0b70806011a0c8c3a717a62f7458081ad167607a4675893108b23514638873d210a005424284d8820f11c407acbf1015602d407585e303ce00ac5f58837177220e4111965c81ab02741929072816b53e40ef800281572c045c1819101562b840cb8b1f03da2f7423f80d512ea328cb4b81cb195e53041fc80b481ab065c58f8b011706026c0c880ab03da07d45708bdd08fe0b145e3835701aa041c5d4848f002e421c25884af17d6150422c887f03360e8c0158349116a1ee41af8347057e00f42ca84e70a2d03565e98b8317522e5c01380f501aa266a0facae117062f1c5d48bdd08fe46145f5802b0426180c5dc41ed832e2c7c0558ae101362f1c5c1819117522c045b6817117e207b45ee827308fe2ee40018575242d07b604d8191032e2c7c10e8bf101562b845b68bc702e22e0c5d48bdd04e62ee40efc57503bd065e0558ae1013606440f68b971752)) (q (ReplayFast.packedGroup 6 0x9f4223422184322ce210ec2c92c19086e4198056843320dc595800f286508262b086450db907ee1aa8efc83bf07ec1938b39286607ec1938b39001e110201bc0370c0d04760c383550dbe077c34986870ac2011cabf92b68103159cb0780810d0e04720fdc04f15fe1a5c027869883eb213c02341f1884a24520f6c86910ce598caef41eb876e0b1c520964d2bbd079e1a680e483bf1a2cbd641cd989e08ec9b041c3838629e40078a6d106e29da0e1c83314ed06e61fe88791525068612e8a171bf9067e41b8715175d066e5e28bb716d62ce456f83cb174d064631d90cc82e704fc00291ed0039003609f8005001a30ea09fc13f24520c420a9c3170f250526265917c827f20dc55c412f836e3d6a08cc5730bce442c77d8153025d032672f81932981030e1a28a1880d3069ca22405d858a512a02bd0791d1a53e408c8057059e030a02bd0791d1a015c08c94f90336000c5f7875b01de2f4c16786eb0476017440a8e6d1412069c63881a5039603240348c4e8193072c2728615192a01a67288bdc80bb000c5f780ef17a622d4064903f07de0fc459d804709d6601c64a8bdd00ba1e5c03440c984761bac3ad8031189e601c55b94e32d7501a697a8b0080af01a45cb917929f23a3483c841700062fbc53c8abd178e00041c387cf00ae04fc0a48bd3102a280c678858102e60b2c1638b3b01922c7a0b9d4f901870a9427486eb2a9600f4061811b1e2105266e282090dad04fe7469079023353e41dd810d09c9032640a8a031b0a1de4379884b27a9015e0018bef14b229e455e875b01de22d45e981191cda3d34081846b0496015c97e4069a9f23a3483c80030aea067c0348001116a192c08683bb029101a60018bef102a41e4a7c81910aea3a343219807008e0fc411c82690d4a05cc58080691706000c5f7819f01de2f4c3ad857b082e296453c8abd140628245058d851a7236347a98d7f0de61bc472681a708b205fc58f813f15c203245f59695116a0434c2c413f8c8615d42f0859a819320dc19a8dbf276226a461c82ff10a2151425482d5181e032409f80cc82ff0d4c680417380062fbca7c8e8d20f2067c0778bd30eb615d45448b1f30c20edc1638ae1067a20747368a031402282c0d38d85184635fc17586f102e6022422c88b50002190cc634069a0f23a34a7c819f0eb6000c5f78069160205fc5e98a89163e6184570833d102e280c6c286f108b261ec76a88b50001067e37582cf01860a9427484eb2a96046c023417f8dce03bc00591fc80d353e4746806917a61c9c37380ef23f901a6a7c8e8d20f2000c0bf800110aa552c0cf83f307e257ec0348046833f2154167921282ff53e42ba8e8d20f2000c5f78643032205fcc038047033e205c5018d850de21164c3d419f80062fbc18a8a7b16765b54194960b15c105fe3ad876b06ee2faa029c725017e014a001c00329ed052616783b8823b1a2c02340b990f638c443d955925f25caa05bc8690daa1f0405c409b85a20fdc572831b158102061598883030e1a7c22780312b7900de01d80370cad015e40a8a0319e2314c02b8f4c80bb003c0018001001e078c5f597490c862fc4007805917a61dac5cb823f00062fbc3108a5914f217f41888815288a280c6c28cf11a72395cc6a858110a249cc09095b48007003c0018bf10aea00acbb2989c80b3003c02c805d0102026c1b8802b0dce03bc3848593000502060078bf100b2020400090791d1a08246e2804708063e52040c00f2d46003c02c96590596191cba48fab0466183427580b707250166007805d00b22fc202ec00f0016052404d4059801e0164373927c80b3017408e8081000600aca9880ef03860162040c00f00025d240e1808100b10476007809b00025d2404081cc80bb003c08e805d17de05fc58f83df2e9254c45e38b9701021c2422c804280bb003c04d805d000505fe007817f10722d543bd837483370fcc7ca417f801e0b443e7811d0bfa0c445b683a703362e5c0018bef02fe2f1c323800f16760b7464c419b801e2cec325805d1932026c0d393d517dd05fe58f8bf116da29e440c8a031b1a59c4135405daa62192c02e41498e4a002a08ec11d0103003c040411d801e052458f817f032e01640e1953100062fbc005811d0e11065e373802a82ff026c580833317dd05260df8315001e0524172880d00b203bcb76414980621ba402c411d9916204c18a800f05a20cccc078b0122ba2e5ca98864b0c86070c15a80010432067c64c411b821e319a04ac80f18ed015e8db929e804f0b14b3d40018002105c5f78beb178e2af452c8bf1004e1dac1128a031b0a33c402b8b97070e040c7368839048e092c2c084450f49015e5f58001004e08945048f53140634e46c28bf10ed62fbc20b8bc7157a296402b8b830a9e025458f811b288a2a2472682fe812b2fc45f580270ed600041128a091ea62fbc02b8b83178e39645018a0b1afe361408e8beb17e21dac41b8bb9288a1bc4726845908ba57945708091034e2af453c83b7058e3404175831506a60cfc0358b01167607ac6c080cd012a05b454e411d97e22fac013876b000208945048f5317de015c5c1843d178e3964138854f140634e441b8bb90aea282c4df8d7f1402308c6c2841714f22ea4a2286f108b261dc3108edb10a21adc0b9851d0cd2047202bcbf117d6) (q (ReplayFast.packedGroup 6 0x95604e90712649094e08f80472e7621aa11fc08706b207141c442058dd61d5a100c341040903ce07980f104020da211bcbef1a9a2f72119c7a30a4508c611d920481c72eac0718b5c844f2ebc6ec8b72844b0e9423d422381b6019209fc13f05fd070e09f81c3060508860e1813f0609087609f81c30855086e0e1813f060d084609f8226841f04fc0e18460841304fc0e1933283f704fc0e194ea8353070c0d441f5827e59420efc13f2b69075e09f821081d3070c09f80e8838f070c09f94ac835f070c0d741bb827e070c18041b9827e587a09bc13f026d06660e1813f1b8106060e1970e82f7070c09f91e682ef04fc97e4161827e070ca024127838604fc54e411d827e070c92f411b827e2a4208ac1c3027e260a089c1c314f903e60e1813f22cd03de0e190b881c3070c42d40db8386223a06bc1c3027e303a068c1c3027e230a067c13f0386110a051c1c3027e2272048c1c3027e22e2020c1c3027e0102041c13f1135020609f88b680e704fc61c4065827e22ca028c833000500e64348393006f056430f4033905220ac2eb873480170d54019803900ca061c2ec866b009e204c01b867f00160824164957f00a2028cc5c82e705ca03441bd84d90da20f1cc17403786aa00cc01c806503420edc01b4065830e1764040941c806f049c0c385d90cd6013c1aa80370239014616481fa8073014401c83b7034100e61aa803905920b9201cc19905922044039803900a200cc335804f06aa203c17282e7037e0654041806502f6036c089849b0722011cb5183fd10de1f0c35c4065832a00ec01c809100ca0ffc05684bd022a0582032c813019e1ccc032914f01ee111a032c5d9093601940688d04819f21e427781f48123065401c80ce8107065440780830122033e06784bd2d45033e08983912d45024634d95df0d3a06e41bd885f0a621332041c5b5101e1764409817b01c2044c68283912d46577c0dc873280e70d54039880f05ca06ecafa4073819e00cc2ec85c30106033c0198051012201cc33585d906aa02b4350852f01f1020e067803300a20244039866b0bb2077c1aa82c901b6171405682e705ca57d404180d1034e095413181c704b6055426c8447072211641e38817082a5bd450196ed1b0a1bd4aaa40cf8066014404880730bb20d54409849b01ae046c0c0803d0b82033c0bb411b90260d54b5185c1015a011c1f8844b088e0acc44240d786aa1a842dd817b02be03cc225844701060ae444240738bb219ac1aa80730d36577c1fe811b030200f4155844910f215b40bb80e101ae13720bbc1bb05d9046eaef83fd0d36176433583550896111c43c82ab0ada00f404180f30b7603e626980d794321202039c5d90cd6013c1aa85bd00e6170424d80471432213c1fe84810ada137406b8447055603de978886e812300cc2ec822103be013c1aa8813012206040bd803d02ee03dc2de811b093607d207bc181007a013c1aa88132bbe0aac1fe844910f2217c40b8a01184603dc25a8733059203e207bc2ab06aa176407b85c304aa024c82a829082ef0144a7c411b8592036c25a873301f336b4acb40f785da033c2e14091806617641aa88130122126c26080f701f202b40418047007a0aac0dd844708a25c441fe87ef1109024602880330bb208840ef804f06aa205c5008c2301220b242e2809305ca57d412d8f63088d02461aa881329f2577c1fe809119da1cca048c44b0ff6111a028c813001600cc2ec800f00a20244abf80a30cd60d541648a190902134cb5185770236088c34880470aba3c0a051c00f00660b24b51811b03ad02460288813001e013c1aa803b0122221430383b72d45024601d80330aee17641aa881302ee158c04883b7058e046c11181d70d22134c288966480a3014401988130146024206dc5d90592171406782e6814705ec0eb80a30d22011c2ae80da81470edc05141d7876e126c02380a387e208d481d405182f600cc2bb800f0cd60d54409888501460b2478180db09360244028804681b717642e2800b01ae136a051c0330d22003c409888506aa02441db82c72c9901461db964c8067077c0198051001e013c1aa80a301b6068403fc879001e0d5469083f500fe24dc0bd811281b7206450589bf001e068c06d820f03ae0edc16383f50716086c22381630d62311a10dc27d0919083e007812d2a8a003c0d1820f1d3601ac014c25d076e00a2107cb870cba2e2206dc3730341028e0078355030e21ec0d0807f876e1b4a028c00f06aa179404382c905d20874abf84730b42169440580310a0e46ec2664033a9f200cc06d83c1043900cea7c80510442077c0278355017a086c01983b7302d00ce7fb81c3027e128c20b8819141626fc5008d9f1846338c5018cf11b0a0b4411297c11a5a20cc62098172cce2bfc01986310c6a083c1f480a3046201fc2c193f90466110c53e8965130e22cc35a846f03563e2c2a94233858e046c28c8fe1008e058c1114231838604fc46888d5088623dc8ba4225b02e3a6c1638e0c8437015c5f84051a9f25a8c0c380510bd6086c0ef960b041255fc11280470ab61b743108355046201ac74d8fe684630b1c17680f3032a585c1c84225aafe5a8c163811a843701441aa81870bd60824abf82232d4501463408685008e086c0288bf1107e2d4c1db83f1047240ea111c3f12076) (ReplayFast.packedGroup 6 0xb4587835b002e2eb405f8b730e5e35ac2f485d717562e64a7c8c57000e2d745d98baf018613247538839165626ec12e8405133a35f46a340c38ed605c45248669018626ec4fa8a1f0d6e08cc98e9295075603da061c6690ed602f45248f85132226744ea86f30b02069c035806f2e822cac2b88111023502fe0168b0f017e2ecc00394f8817f005c7bd8bac8137041c001402d80f6005c5d6809b16e6451405f8b5d176e264450f8017175a00b41d3872b263a2eca05fc017175a01ec04d8b73228a264c632892917663dbc5db409b976e1cbc03d8581005b265c4c88935143e00b44948b5d10660e9c001930b052e2caa016c017175a2ecc3b58833279e000c5ae836118ad005e04d801716ba21d4a7c40178136204ca798003009621c405f8b0f002e2dcc3918aa5005a00840618f9d08ee07ca061c09b29e6000c438802d017e2c3c00b8b73154a0084391804b0186208c0668459032e0322066ca49013653cc0018bb700962eac4388bb3017e2c3c00b8b73154a2b440168af103462e1c0618345165615fc19b82a102e2265c67888a7137243ec0b582e113f61adc1d480f68193140c38484dd019234a43c840c98e12137426c87852389030ea79800300962eac05f8b0f002e2dcc5c381a30e46065c01580c319e204cc2bf81a100d61164163870905ce0efc94740c3802e2dcc3918ed9173253cc001804b175602fc5878aa515a2026c0d1802d15e20cdc4388bb3054205c45db8a4912a626e487d816b2ac21adcb55839507520f3c07b89fb01922caa016c0bf161e005c5b98aa506b6240cb9c4017817e2c3c655809b29e6000c4388bb3175e012c5d580bf161e00b412d8ad102e22bc400b8337018603c459583e704da2e64843897f11d603340358f8e81e30cdc00b82a10d9e07445cc81f70ae607c2061c0bf161e00b412d8ad115e2005c04d94f3000621c45d98baf176e030c59586cf03a22e64a8d840d04b900b6251809b29e6000c4388bb300962eac0d185b315e200b45688097175d00b605f8b0f094616cc5db883517621b9c01680f12dd63d7a078c09b29e6000c43880bf161e128c2d98bb315e22edc0258bab106a2ec40168baf0dce5ecc3a8879710c21f0402380d300262caa05fd4f30006012c5d58bb7082e02fc5c3811701e24d4c2d940f180562bc40f680f101ea2dca078d4f300062edc20b804b175602fc5c38117034203c42ed866081e3026ca798003176e0e9c05f8b870096068c578832b17564554035887117660a842a7811902c6128c01281ed082e045c01586e7105a0d4459580f10126076401a81a705a50766498892b12663d4c61189bf269a0bdc0ec8ed083db0cac04d94f3000621c45d982a1176e105c0258bab017e2e1c08b81a3074e1c8c40f882116e6153c08c81632c2201ac8aa4119a3d61ada05fc02b00a602fc568802b0dce026ca79800310e22ecc0258bab176e2bc4010891d055225544ab8b73122225e47a9854f081d02fe01586e7013653cc00181a105a221c45d9804b1756105c8b08af102321c8c5d780bf03da2dcc59580130f2e162208cd765017e1672057ca350bb60dc40128119015d07b6373802d087d026e5db8051013600aa0a2c25d308e0e744334131864255849af8950823f3c745cc410b9f3a2e1a055c4051a0e05740ac87ae8137012c5d5809b16ba1b9c5d7810b0156303433c8af1173204c408f87970f6e2ecc150859f100a1c8c5b9413180ce34d40a240ab82162ebc0258bab01362d745db86e7165604c40f680ab1cba1f0c3db8b732bbe08a45d9886b04de09741e781a30736181410341319732012c5d5809b16ba2edc5d781311a6a219c4358bb30f82094c204825d0736237c103d0d915a25f3c578413182162ebc5cc804b1756026c5ae8bb70dce196c08f87970f6e2ecc0988b73091e153c4028c1905420a7c4db897522061eea098cb991756026c5ae86cb22ae2e1c2648ad0823f21a417987508137412c57894f90096026c5b98baf026200ac373802d085a2e6424780b716560744103958b0ea214d408f42078cb61e5c1e640b7885a012c1fd80b6826304c4a7c409ba9f2412c365915701561c8c5688b9907ca12445878b2b01362e1c0258bb70346265462e83a10cb6290412e41b98a162eda0a2ce7110ce092443540e7840e376206dc3cf29f2068426683f50812101c20286e716ba011c3e0829110c603645da80e70b110366a7c81a1099a2d743e7804705222cac4098323111a205c3528b2b064653e426685190e762edc0d08af1140628046788c2305ee0bd404981cb175e06e468e814504822dcca5780db090a171c06c870481b728046118baf141a229ca0482f7141231c4524819f03a601cc032821b1302027c27180db08b6231a0e9ca0d114e3c1c3e992ea83732cac19182f503a60bdca798a49173206e40528493051d0a6e0f48b0e85231f0459586e714920ab44338b990cb614d43a8810b175e2ed419188171402308c6cf82f503ae16aa147c1c71b2101260268049023d0a1e2bc907c8507034448481d484e30d8422b4249985609c2121c24304910626288921f031109f67d3806b2456092213bc87119220af429795b684e7074462f92d3079e4104001425b86ba096a138d083082109be1438c9a84db15cc7b8426b80760bea134c75b040a419a12dc0871f19))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec46f4824e80470064587800d15e2008c5688331002e2eb40d68bb729f221c4a4289c5139e328c49a8ca704ba051435480ab175e1e5c7698b2a8047005c5d6916316e653e41d88b8708d2012c0d1800d15e20064bf28b0e80332edca7c801900462b4403f824e804753e400c83e50e522dcc5d7804b001a2bc40118b9907661b3c5954023a9f20064438836c80332d740d080190e522dcc5d794f910e2003457883731f76051432d95df0156047c5954019975e2edca7c887100962eac0068af1102628c4724882715a22cac00c825d028a0de432d8b99023e13240854019ad3a3db2006c00d005a05440d1400d817e026c0068ad11d421cac5d98017175a2ebc1b28111005a18845db876b0032386c72d8b9913ea2724a1a4019801a2b44750872b1766005c5d687ff176e1dac01686390c6e21d45ae83650222153c5d797250c42078c524879700561e8c3d0802301862e6424780770cd2033c0cc88ab1cb2006426240c3a86a1bac3a040778a9e123c35a8dd3096205a400c8051915e0342011c017175a1dac52489bb137a3e144ce8f530de2396422c8199286a62645cc400d817e008c3c48b73175e00341ad8fc71a662ecc5cc854f0186000c03b80510f2e3bbc5db88670cb603245ae817101cd03261fa824e80a3386c5d9400d975e008c3c48b73017e00b45878051069e5124699882b17662e640618003001a3bbc70d8077802e2eb43b58bb6801b123c2a78017175a02f440983cf07f638742028b5d0a32097419691b312aa25647c2892f12f227544df92911f5a0e7c258837d001a10a2028c017161e2eb4011878916e62ebc05f80bd005a078c5248b2b00a22ecc2a780df1732138406489c513e224ac470897525223eb47a8845d01c601b403b822281c70c6c9dd82db02da1bbc09f40c982e2153c595831b017a419427089c5136e254447092911f5a460c35a89fb1c52032c006c669001901465d78b2b0636005c5d680230f122dcc05f80bd005a1cac4948bb722222d7431b863917320adc0b884e102a627144db895111c20f641ed94ed230600340654023817e014458780bd1206008c06480e3176e142c0ed80fe81c7005c5d6835b022200b431082a3286a2edc5d984590a9e1dac41986f103ba000c4e695df12fa099a064c051161e240c05e80c901be2e62064c017175a0144587835b02222ebc59580bf005a29245db86370c72142c43a800716ba2ecc0b8821f0a9e1dac4dd89f523063964828819880a32ebc05f8051173200b400b8bad05022ecc061800310ea2edc5ae86370c721dac064834f022220e470d825d0f2e474c202886f0396196c78c40c9874e0cb40b88b99017a292459582b702a60f641ed80c912aa27d4213829f033203dc3d0922081933e14472899d2522032c6b6800c818702fc1cc8b73022255cc1b08b2b1e7e2d72028c02d0c4250d47d38bb708b201ac0618bb310e20142061c017175a1dac41986f10006273c43a893516ba0cb4a3c40bf817e2eaa016c02d170e032458780f10f121ffc5b98ad101c62ecc5d780c31756012c2ef818f000620ac5cc879f06c20d3c68f8b2b055e31ca061cbaf005a2e1c078878916e6038c352811716ba0d8469980c31731045e0168b8701e21ffc568878916e6045c5d780e3176603245878017065a0f8c0b889bb11ca04e408c8b9882731ffc3c485cd1a6608bc13e834f0311046635280c2822f00b45c380f10f122dcc0718bb30ffe2b44888882710522e642ef8361069e2eac5ae8b2b07c626ec10f8bae81c700b45c380f10ffe2b44395892928922edc888882716ba2cac5cc85df01c62eac46f81450cb63aaa078c0f110e2026a078cbb7175e2ecc00b8bad0ed60324587802d170e204c52488330006012c43a8bab16ba0e9c9e78a1f1442289469c8f85125e27547a988a725221bc4119845901e22dcc7ce81111cee55cc18a8ad1165651e491e900900ee083c1ed859701ad03c65d98017175a20cc001804b17561dac5248fd71cb603c45d88797173250d4066826b2bfe141ca72411190262dcc7ce903881e31dac0dd8e4d1a3e05a40b780dd80e6086a066c5730b9a50d45148654819300b45c38017175a0d6c4818b73019203341518573031e34dc5db8bb3175620cc001887516ba03741f18ad1020a57940439833041a144432a813905d903764dd89b91f0a34e46b1931d142e069c1ca976c819b032414080bf17322ecc5d7802d170e240c5b98bab0a9e032400b8bad1492123c1cc800310ea2edc5ae876b1d863c34334821b019a2b4404380dc819b1dac0b8868d03760a7c6c28d391c9a4c741d58072819300b45c3890316e60d6c699882b1f8e2e645d785df01872edc00b8bad17562ecc1cc8003091e1dac7618e811c3500b600b8bad005a2b4405f8bab019220bc5b980cd161e3f1c7718baf01862eca066c0f116ba041c0018017175a00b456880c9105e2dcc2348bb702222e642bf898d1b3e20e412e80cd148104460788b5d020e000c07ac42d005503c60168ad1019220bc5b98bb7002e2eb407885db1d623dec5d940f1976e0e9c0838003002e2eb40168ad1019220bc5b98469173215fc4c689911b3e287c98e883917660514066c65b044d03260648281176503265db80bf175600b45688017175a1daca32972516e5030e7c88b98817f012c04d402d976e) (ReplayFast.packedGroup 6 0x2f6c3918bd117d2003c006804b00760d741f58b1c80772e9c0968aff16722dac18f81d1178a295c56f813b03364c9426b862909f2267c4d185471a8a25049d0821c8067001c3978aff17b6004c59c81d100962f14007800d10ea10b40968ba700663e046e6836304aa2b7a019c0070e5e2bfc5ed8013167207442f780d515bd004e00387290e5e1c8c0098875069600cc01d80b72e1500ee1fd887500961962009c02b000e003c00988210e461ca401c81a1001e10148e986eb208a3fac21f812b138d00e600782c520fa00ec72f82e9007204d42028d4702aa3faa01dd07d101606540c994c110c21d643a98509097d00e640582c5001e397c1748135253a4d841e4943d0f82095c7a2402d802a04945a9401596d62bfc58e832b17a2596c1508373072e27e40fe89311b1a0f546a28953019e07e487d92088027004c33c802a8027001c394804b00262d4c20282cb00ce196411d80388027003c422800c800f012c00a8ba7001e04b40098871005a00ec0038bdb2eee629c414829713463cac1b289410f2e3bccbb1403b805a00ec00a801310e22f6c41486bd06c61a8a01dc02d00962e0400a8ba7001e04b40098bdb2eee267c638803b0e8a60243a4827680770054009887115fe629c86998a4805b012c5c08015174e003c096801310e21cac57f8bdb314e3c6479581d10f2e2ce464880ab0341005600981b5002621c400782ad0341004e009805317a22f6c5f48b8100962f1456f8167001e003426681a1002a2dac09d803b005a1e5c1568077085e1ad412089bb018624ec13595ff00fe577c431823927e21d54283865480ff1e5c491937119360f3c59c809306420bda03bc02d0f2e003c0258b8102ce004c56f8bdb00a6005409d803b16d60684006865b0bfe248c9b882c1079e2ce44dd8321132224ec1c082f7222e0902016c00f00962e040b38bc500262b7c5ed8be900a62f4400a813b00762dac03b8aff001a01fc32d85ff058200b44dd824113aa32d4aba407f801e0684006842f0d6a09044dd85cd0ae6275438a84852aea08b42e1869d039202ca01dcbc5025a039c5d34015801e0684266804b10ea10b41fa812d174e3bbc796401397b6003c006801316d60ec45ca8b8100962f1443a8be922460b0c5d3401397d22e040258bc5001e295c5ed801503462e54009803b17a20e046c4820b19e21db44dc81c28077004c3cb802b17b62e040258bc517d2003c0068015172a0b0c5d386e702121d4c3a896eb1421004e5ed8b8100962f145f4800f001a00545ca82c3174e068c0b38013005b2e045e883810562362410589930eda3d4c9a680ec80272e0420b804b00262f1200ac0150055004e01680af15fe004c59c4015802a01fc375803b0e82090c398403b8096003c06694350076141caff87512f661f04aef8047015a326a03fc015082e012c01680af04b61b9c58e926f059e3e7a00ac5e717022fa45ed804b178a105c0b3800f001a04b45d398a701ce4eb40b781691336267c4ce8d851ea625ec63889bb1ea212c4745910508b2005431081050b362c74405807f005a02843878aff032a3da49a6407f97b6295c5e8856f25220372029c02d15fe012c56f805316d604ec03bc33700962f145c08be902ce003c0068bdb012e084c31081a3174e09f4a1a88e708b2606a029c04b178a2e0456f802d15fe2fa4007800d17b6084c07a8ba6805b1c940298cfd15be00b45ca804b001e068c1388b6b178a00346558b1d2502265c678893513720b0414b8379167209741cb930a80a7003c0168b8100962f140d1812d2eee266c4ce8cf113763b445f4800710e25f3c7dc402d801e00340298d4a803b0cb40f184a300962f14007800d03462e54955807b250204b432f86630306265c76e801d114e0d3c4558b3913f6033a014c7171192515a011c3550bf100660068bb5176e2e1c0d18815140620e41da8028802f106ca7c400d976e53e4016800d161e008c0d0400d834200aca7c802d2e1621d400c8bb3001a2bc400b8bad06e62ebc05b8115165500b6a7c802b0032012c5d98bab001a2bc45ae82a1034201dc568802d134247ec1ca83cf207d00b60d080191766005c5d6876b29f2012c0068af112aa254c7c2899124ca34e43798b0f034e0b1c0168b8703462144c118580805b00645d9800d15e22d7415094f900962eac00b8bad0ed6255c7a98e5916e63be42a08e8f0f2e25547c286f108b2499458789531a72267403b8021034200ac4098f9d005a135442884850c421a9c2d59435173101de03b8955001a2bc45ae80191766005c5d6876b29f2012c03b89f51df22eac150807f0d5a21347478797034200ac211809b879e365a03bc077034200645d98017175a1dac0068af11f0a49943798b0f034e0b1c1ae8bfe80ef53e402581a300fe264403b407f83422d7400c8bb3002e2eb43b594f900962eac0068af11492287c9e78851161e0e54163835d05ca2ebc0ca818100c22caa03bd4f90096068c0d080191766005c5d6876b001a2bc47c292650de62c3c0d382c706ba0ba40358434806f1bac0e6402d858e0e5437981a705d61bac044847d02ae40fa011c35710ea012c6908a4103d600dc3544019805600345788019161e008c5ae832b002e2eb40d68bb729f221c43db8869107209742028b2b03d224ac5d78c2304e5008e5db94f90046)) (q (ReplayFast.packedGroup 6 0xe650688a71402308c1ed805b084100565c3884929f220e45a281a300a21c440068bb5103228247a98d8d00720f14029887b010a15f46dc8d850de20f740068bb5103228344538a091ea62e1c31e863b1436292411980770f4201d41228e2100f2005203aca49170e18ec31e807480f3107c0a0842680ef232403ad339010101be52487970f861f041ee80470e2a04f43eb87d90a360662029c1a300a21c44a7c90931092188400b87970f861f042fd804702fa34fc3eb4051a9f2424c43b87b7002d012e0068bb5170e01ec67883351b1a160401cc84d05b1001619c881705422834453804b06720a8440b8a0d114e00245048f53000a212474740098756609a002c339102e28247a98009054235140028a0d114e00e40a0884d084d00263b88498800b001400481f8807309e419c8817141a229c5048d451ea60a8450d80510082024405180cf129a23e44c5883900ca1dcc1d48ef9106a20cc213855103f60fb40ba81d1007101463d083dc8097213420f404980e607ba01dc175084d00e619e9130806b061c1a183b707de112c44180c080671f0caef402d80c60bda009c1e105160a346cb4007800e004c075402183b608c200ac01502e90076051898a802b024447c4013800e53e4003969b0d2a00aa003c00f0096001c00a801d002600ac05080b4803b00540038013001e00ac08480b4802b004c003804b001e00ac00a8871125a559c7da8d350f6e21a456f81a3172a04b45d3804902be00cc3618b390aba124414b95b6802b00ac5ed8013000e128c0258bc517d201443cb87a10f46007424880151db20d3c1a2802c802b001c009801d00ea12445ed8be900a21e8c3d087970946012c5e280350bc655cc6e18021002a2d4c9b890bd094210ca01ac04b178a001c009801d00ea2b7c007802b025a12445b581a3172a4aac58e8e49068a00e200ec0070096003c59c803515be00742eb85e3025a01bc5d3401d806a2b7c5f480510056004c003800f001a012c413882d10ea0c545b5813b007633bc58e801d00a60e3c0d0405382762dac56f8b39178a295c0968ba703364c9431484d713461f5445381a88077004c413887516d620b401a8adf17b62ce45e88be90056001c0258bc5001e003457f802100760d9c0e88295014e12140948719072a51ac4ed4035802600d400340518026001c028805315be00d62f79725104e20b443a835d0069014e5f4805100a602f4025802b085a04ec0038bc500ee2dac0098ed906b62c7400e8573167201e4242856f13b6229c703976516a501e62eb80bd19ea32cc34e80b280a72ce45e88bdb00962f14007800d025a2e9c992809d1336267c4d1899d1b0a3d4c63888eb137644a476981e500a601be0d180331729014e57f80bd17a2001c251804b0f12240c43a8b1d0df604ec9488173019501465e88bdb17d200ac00980070096003c2488b6b00a21dbc3b68053025a2e9c03a8adf00de178cab98f2b1b86008429c84851ac210ccad383cf080a07f2037cba7025a2f1452b81a3172a3cac2498ea7137626444ea813300f201bc09b40758bde3cd2029c01317a200ac003804b001e3b6418a8351069e0d1456f8b1d2cb6014c0d18b950db60852029c57323590146009849116d62fa400380530bae0142029c0130922001c6188dc304f501465ed8ba70096003c0968007178a00342f185ef1e56068c5ca8adf092a3a9c4dd89bd132226747a98133274a01e40d740338026012c5e2800f001a0f2c62e8b6b07ca2c72009c02b001e003403a8ba7009604b402980070e5e2bfc0098b3900662dac18f872917d20a845ed81d10e462f445e28a57006a029c163807f0f421e8c02887190926025c4aa89511222267495f8961034e22ac45682e901c2033c035809f020222f204bc00717b61ca45f4804b178a1c8c5e8872f15fe004c59c803316d600d404b80a70136360a028c31f13b2276c48f8917114e258470a805080ff0c7c1508ed313b2276c4ea891f122e229c4fa89611b06385403f4097801e01d45d3804b025a001c3978aff0e522fa40198b6b0542004c59c8bdb0e462f445e287970f861f04769804713b2276c4ea813d123e245c45389f512c2360c03fc7dd11560f642a380ce80eb014c003872f15fe1ca45f4803316d60a840098b3917b61c8c5e8804b178a003c03f8035014e0b1c13f809703462e543cb8ed324a203ec4e986ef034e33c403a40a796722dac18f81d104ba592ca0f4097801e0b1c375823b1b2e32541c687530516139c79396a1034900d657f8b3916d60c7c5f48bdb03a22f4452b8b1d2cb63e7c95f8373031a243c48689451b0a36346518c231dd200d416d871905f21db41d2845300c604da03fc0070bae1cbc57f8013167200cc5b5831f0e522fa41508bdb03a21c8c5e8804b178a003c0068adf027601dc3cb809700fe2c74b2d80a707ae243c5ca85730e7d025e5b58b3904ba507c1e883bc80ff04a401bc3bf006d01de56f8aff16d60a8459c8bdb17a23b4c0e080fb13b62d4cb2d88a7086204a2029c0070e5e2bfc0098b3900662dac18f872917d20a845ed81d10e462f440258bc51042014c03b8ec915be04ec03f87c30262577c9ce407f96d621a415683cf077a507a03bcaff17d22dac1508b3917b62c74b2d8f9f01f61e5c15640539042001c3978aff00262ce40198b6b0e52) (q (ReplayFast.packedGroup 6 0x13e05b8019006a2e1c02a8b5d009e142a02ac00d176a0ce4191833b15e22cac56882c5025d013e43b800d176a015406440358342006405b8315001a2ed41638035009e2eb40e2902f05d22d74035832306762cac56880e504021ba45cc8b73070a1c846ab8bb3175e116460f92591761013e00c800d176a013c568833b065202cc5ae404f816e006401a800d176a02845958323009e01c45ae40a1816e006401a800d176a20545048c710142142a00ac01518ca002a038c187076e2dcc68a846928da2eca01ac00d176a2bc419e8339064e2b445ae80351655006605b8315001a2ed40388af1067a0ce45ae80c1003101c600680b7176a01c45d680a916560c8c5ae902f142d02a605b8071175a00345da80bd170e068ca37806b1aa1013e0068bb506460ca45ae804f15a101c60068bb5175602f45c381a3016e0c5440a8a011b3e01c4191833b10722cac5688b45058a032c3b58bb329f21014ac480a9061a196c6be8b98819720545018cf1020639b41ca81a7087101c65d5800d017a2e1c5da8815140633c40d180b705a22d7406581031cda395c1258070819702dc18a876b17660aec50b94f9076e0fd443c8448817b003405b8bb5017a03265958323065203065ae8ad130c2068205ec0b7001a2ed416280c1176620545018d8501922b4405e8a14819302dc11f8f5b018730445d640c1816e0b140068bb501822d7419d812f15a1030605b80c1029e53e2060c0b730c2285205ec0b7062a00345da833b017a2d7205fca17016e0c540068bb5017b40bc6808069175902de587800d176a0cd4568831d16560cbc5ae8315016e4dd450a40b381662caa05bc4cd001a2ed45cc833515a20c74595833315e20cbc5ae8315142e53e41f782cb0512368c7e888150126011c5008fff2b4d00a61d5841900e613dc3ef400b801a32a45da4009801a2ed43b58c01140636145d786f314123d4c638859726ba28046118d3906460bbc52480091df21f7c14f80291f5a4c749e78419161e06c400582f711f62b4404c80ce80531dac6008a031b0a1bcc504935d18e23d4c69c83230052213401c8053016e0942014c76b263a4f3c1d581de801300345da876b1802280c6c28baf0de628247a98c710b2e1bc49ae8a01184634e41918a4909ee002498e9295279e0eac0ef807318be0f6c06b40098ed600345da8c01140636145d786f109ee1bcc504935d141a229c6388f530646213401c805311fa257c05b802900b61f542bd842700121ab431f40b7980228247a9876b18e2165c5008c231406361419192910d66048c0b0400b834e003441c8b45058e105c1ca800b170e04bcaa1402795a200345da8b5d004e2cac19482c702fe34841758af128324bd43cb8f1b18d60ada038ca49170e068c23588390b0204840bb406d8e4e1b9c171406385420a640068bb51baa28046118a0918e2069c52480b700c601c4036939515a22dcc1508af1003e0a4c5008c23141231c45018d85001a2ed452487170e2a072c24a818b042e1c9c1a68bad165600e408e81990422454493540b7afee1c5c38a811b01c2385c9b240b590722eda028c051142d02ce849817929f102be00688171769027e0068bb51a4a00345da863b013e2c3c19793cf103213fc7a5409f801a2ed441c8b45058e027c19c832306762bc45958ad12a4e1014285409f90722d14a7c800d176a20645018cf10c763a6c035885309e251041638191010a02546749092803718ec1978f41103213fcbf88a02801702f4168824b001a2ed4524876b102a280c5048cf126ae3d4c6a28b73032202bc595800b013e2d741d5806500e6279c456801b01663a3c77c8eaf106a20cc28f91ff03a21ed2059c1910496077a057c00d176a20545018cf1072a069c1a182ed00d621342c040a7801a2ed40538b0f05aa213474d40a796ba092c0068bb5102e280c9ab8b7319e20bbc52482d100162b440e78191107205da04fc2ef1b0a00345da831d06520c8c5878ad116ba002c7e0407f801a2ed45cc8815140633c40c8876b0af62924193807f000a18f45ae8e6b001a2ed419382ef102a282c6bf8a011b3e308c5018d85149206ac0d68b0f1bc61bc45b984630afa002c07493c715a101fe1938815140633c40c88a011b3e308c69c876b0afe1604736885108c604840d5807f01d100560068bb50ed62e6440a8a031a7220e45a28cf1014e06445008d9f14123d4c2bd8015067200147478e9b0afe39b43cb94f908c6049c9b8865b230d00560068bb50ed620545018cf115e200541ca83a7161e0d0442685811be239b200acaf1001a2ed440a8a031a7220e45a28a0918e215ec081885110661bcc5d5849f01422c3c1978014812f00345da809f140633c469c80a70ed636140c88a01184628247a9857b0646028c0558833252a0ea402d809681570c8c03f8160814f18f4971931c814728046cf8a091ea645c428e8fdf24d502861638853080a0d0453d830b0bf6072c8008096813f003440a8bb481370bbc00986aa812f2f740078bae810b2eb40078bd280ff029417b814b1d2901ee16783e080f30104af4407795e2003c580407580ea18bc3168a4500e501d65248b870c7601ca02dc849001a2ed440b8839168a28247a98233141a229c6388b870c7a18ec524909329f201bc01c805300e6026ca0440538436035c3eb851b033d) (ReplayFast.packedGroup 6 0x345da804f176e006440b8a03175e28247a98011013e31c467887d7004a00d45ae800b001a2ed40278bb70032205c5018d39003e20e45a28a0918e23d4c2bd800529f21334426806f26e2016c5954025830a067a00fc63d0756214200bcb45009e1e5c3cc8bb10f0a162200ac00d176a00d45ae804f00162edc00c881710722d14008809f038a282c6bf81e314924b1ca21806b06820d645958ad1128e00540cc8016803715143d087d6802f00345da804f176e006440b8839168a28247a987d90f2e133406d8d96802b059404c80c680232edc008800d176a002c01a8b5d009e15ec3528a49003220645018a01141a33c461188a725ca502400b8b2b002a2c3c51b801b0096571c0129246802f53e4848804f0022006401a8b5d001a2ed40058819141a229ca048a0319e24b942bd80050d4a292441c8b4526e21cc409e8015161e006c02580492b8d0056848800b0af60a1a008c04f001600d45ae8bb700222eb400a800916550046376800d176a002c5cc803516ba013c05088191402367c00b8bb7141231c47a98a0319e21a94008803f053209e413a87dd0fb24b9c4248f41175e5fdc38d818508de402c2a84017828e052c2d64011802e2edc02780110f9e003401a88871072214c0058bb516ba2e640508819141a229c5008d9f0af61a9452488490c76028c06b80cf038e01e44798e990c7a066403a83a90075005e027800d006a2edc0058bb516ba028440c8a0918e23d4c5018d3914923d045d780170eb6214402983a90051005e5db800d006a2ed45ae800b014220645018d391e82116441a8bb10dce005c7af8b0e802f4f3c636919c802302845db800d176a00d45ae8b99103228046cf8a0918e200143528a49106a2ec450b94f91066005c03387970e622cac5d7807d027a0f6438b8cbd038e075a005cbb7002200d45ae8bb7016a2d1441a8bb100be2cac0048bad0016203c8c0400b976e00d45ae8b87106a2ec402f8b2b00122eb4373926f17322ebc0068bb500162dcc01a8b5d00ba2c3c5db83a7170e014440b805f165600e45018d8d28f24f545008c23141231c47a994f30d4a292400f8285038e15143d080630fb9017e5c38051001a2ed40058b73102e282463880b5168a53cc5dc800500bd0186242850c80bb2e1c028800d176a01745d68817141231c45db801100162dcc5c394f31772001401a8b5d176e06840048b2b00bf03149b88b990f2e1b8a02ecb8703421334163805d251e0efc0448c7680bb1b9c1638b8700aa06fc38782eb08f202240384055a88211e47af4051806a2d740068bb5065e0152008c0511765002e5c38baf00160044027c05d1765004601a8b2b0bba00445dc804f09a200345da803516ba0c8c40b8a0118461e5c3cc8bb100be2e643d187a1141a229c2ee80050d4a21bc1e78061014a027406788f3176e00240e98bad02ea01b404d95c7161d01865008c23001a2ed401a8f7916b9017e0068bb5006a2d7419180051a3a0dfc437809302b6391c02384071689013e0068bb5006a2d741918817141231c47698af1006a2d742ee8bb7099a00240368bac802300345da8b5d16560c8c40b8a011846338c157879f002201f417b822b0b522e62005c05d009e13340068bb5175a2ebc5d9803516ba0bbc0028bb700321dac00588331ea631c49ae8bb90b2e20e45a293710f2e1cc466d8d4d027a0a0a027cb87009e017c3c3826504b22edc5d8883b177220e40308b4480bf2e1c02e8bb3009e1d6c23b8baf006a2d742ee864d02921694578805f161e022494784cc80bf00345da80b51baa2d145048f5330b63a3c5d887970f3e04945dc404f88ee00345da85dd006a2d7402f864d029212242d28af1101601ac19c870f034e06fc5878dd51406013c5db405f88ee06f4a1b404f874e5352002c05d000a041c5dc8083176e20e45a28125099900160068bb5006a2d745d980a91732196c5248b2b064600145b9881d141228046388baf003f367c8f0848f183216c43d081f4800b00345da803516ba2cac191810717721a3c2fd8bb301522e6404380830cb62edc0278a09140220e46388d9f168a00245d680051016203c74c841b15a21b14360805f170e3644242801f15e22ebcb5f860f1761017e0ce823500bd001601a8b5d17662cac5db8009175a041c5dc8083010e00142ee917d0d7621a2002c10716562edc0068bb5176600d45ae83231772020c0278839168a28046cf8a0319e202a45cc865b170e3a646c88e9515a2121404985eb08361b14364801f15e2001403f88350b022eb45d8806b0dce3d3c07e401f8bd600d45ae8097003e2eb439384da80ab015458740a98d1206e2043c65b006a2d740068bb5079e02a405980b7177202bc5958323010d02de054840709a102ce05483cf001a2ed40dc886308162cac0598b730ace097c578974d175d02ce0068bb5015206e43448b9908162cac01a8b5d0646196c251881b1402367c11340af880202ea054c5fb29f1028600c8bb6810f205c5008ce30875020ea798bb90bf61f0c2664071b1de115202ec051176d013e00c80ae806b53e45db883501722ec2012c08311f100660068bb5062a02dc00c8035170e01545ae804f15e20cf41938ad11656061c04385e10e8e0b14782805d04c2064c012957f0c9a3f742b08692809f013c5d980b7006a2e1c02a80bf16b9)))) (q (q (ReplayFast.packedGroup 6 0x545f68b1d1672004c40c40158006144c419821900122db458f8c01002728046898c231885004600796a30022186c11d820500621392008c00f06d65a8a006c0030c1a003cb51810f021a2fc45f6823b0dd6325410295fb0a2a2fa401e8263113e072c4488bda8007000c0068004800f1cc499b4003801e000c4198006801b20dc003400b8dd601ea004c00317dd00165db8baf142e002458782c729f2424c00c800d176a00145d5801316ba2924008800b0f2e1edc3988bb3111a102440b886b140628245008a0b141a196c01988bf1a723d4c6388d9f137e229c5cc839510a223249a48026801700445d78a1700122c3c16394f9212600640068bb5000a2eac0098b5d001604f463584091732053443488190cb622fc4468a0114163ae4a2087cf1846367c4df8ad109e237642d586af01a612545958553050a0072008c0050022068a005c00b002a2e1a005c0170016011a00bca1729f2353c849400b8af600245879093050e00640068bb510322ebca7c90930d36002cad34009a126001400b80090345005e0068bb5003200145d5801316ba206450589bf1402308c5048c71140634e41d38d1305a253e441a8a17106629249e7875b049a00a400d802516e600b400b865b26e22cac01c8baf050a024402089b113da19f468f87b30ee2070a00bc02905a2004c5ae800d176a00145d580191032280c69c93cf0eb6006c0128b73005a0e9c689824d141626fc5008d9f184653e450b8a4904422ebc00b828526e22caa016c00d176a00640028bab1032282c4df94f9142e14642a180470d5e31ac3328b988053004c5ae83a7003200345da80051756344c40c8a031a724f3c1268a0d114e282c4df8a0918e253e48498839106629243cb87b70e622ebc5d9813d0ed61dc49a4819f0e2e4074067809111f601944a581b3044a07441f6402580262d741d38019001a2ed40028bab1a2620645018d39279e09343ad8d8d05b228344538a01184633c416894f9142e292400d8025079e101420495c7044a107c8048b2b154205a4812802d0a3203e406790e8804b0b440098b5d001a2ed400280191032280c69c93cf0eb6006ca7c9093004a2e64aef814c804b424c0098b5d001a2ed40028bab003220645018d39279e128c1d38d13049a363416c8a0b137e28046cf802529f1009e35785ab0a360882012c14d10d2196c44686af0b561f3c27d8c24803753e48498a170026006a011c6eb0b11006e0268239080e34bc3aa823d09d9005e251865b2bbe089c5cc4013975e2edc50a94f900262ecc6f484cc802700340028019176a004c58784171756205c5018a09141633c47a989bf002a2e1c0d1808d0036153400b86af0d6e1e843d181430406044a00dc00d176a00145d58013161e00545c38025034620d45d8802315e2006c1ca883317720fd481f401b949200345da80051756009400c8817140602340398cf118a6282c4df8a0918e23634021810305ae006c1048453033d00961d687730205008e0068bb500262c3c00c8005102e280c5d58015170e20d45d8844529f20fd40f1808d1b1a292404088ff036663ac16b401b8f4205ea00bc54d2399005600490928027005c5d981a1175e2edc0068bb50032005440c8a011846280c6c28b2b00262ec420b83b7003600a45d688331ac600945dc81a7170e008c0134029858e33a2012c019001a2ed40028bab0ed6358c053810280370edc1638bb7001a2ed400c8819140636140098bb1000a00245c381a31d3601ac17580950185005ea7c8013176237a40d0401586120682009c73b099900462668009a9f200245d7800d176a2edc00c8819001728046118a031b1a2edc00c800d176a0f3c37581a1080a0fd45958b5d2e9a0bd457881cb00f6069c0db829a801300345da800b175a2ebc5db8019102e28246388a031b0a002437594f910de1e5c3db87171766072c6b181a700f6285a005c1a103721bac0068bb5059e365c11d903f1fd61cc41ca812b2c364a3c038847900aa1c3c58781a703264f541898b2a8013134481f8feb02b254a2002c00d176a00d45ae804f00262c3c05a8b45037200441978817141231c45018d8d000a2ebc00a8b2b00162b442ea8bb7001220d4a3c81e9175a2ec403581a7002e006c4378731015a05f4079807a8037004c5878015165600d45ae800d176a0cbc0278817000a02d45a281b9176e00245d683a7141a229c1e784070812578406c400b80262c3c0068bb5006a2d7400594a5176d00560068bb5006a2d740058013161e0cbc40b8a03016a2d14008857b05962edc00d81e700962b42009c4d1002a00940068bb5006a2d745788339009e205c5048c7116562ebcb5f8bb100262edc00486ab1759009600a82c5176e006e0068bb5006a2d745788339102e20d45d88839168a28246388011000a2ebc4198bb926e21e5c3988e03273100565d7800d176a00d45ae804f000a2edc00c8015175a002441c883316562d145dc834126e2474c3cb8f7e802b00345da800b176e006440b8a0918e22ebc00881c5002a2dcc2e8872710722d1400b8bfd08b211d4c1d92c6802f0044027800510161b9c03085bc802b07140068bb5009e002c5db80150eb61d7c5d886e70e1e11649c54015801a2ed40278bb70032205c5048f53175e20e400d80250f322ec437380170029009601a8b5d0016) (ReplayFast.packedGroup 4 0x3cb518011021e57ec388800d0bfa0b3c41980170026002400080150dd6601c02380692145005e087810d00b2005a006c011001e5a8c167810f021a003400c8017808a0a9430a801680330044006800f2d46043cafd80150dd60b3c08685fd0026002400b875b0e86185c29e94e30899005e375885726fa00f402384bb2145002600796a30022043cafd8015047618541348008802b000cb7d40098bfa004c00796a30022043cafd8711001220cc40a8a091cda31c40d3800b039636945ed40098bfa004c00796a30022043cafd87110aee15d43cb82cf17e2015c5cb8ba916da205466d9445140628245008077034e361469c8f53184642940108247003e232428c80ab03fd001e00180ef001e5a8c008810f2bf61e5c16785fd001a00c4aff8833207e098c0048057000e002c0108b6d039601dc19c823680272f4441980848023003cb5184e50022003cb5180151066006401b800f2d46004400a883300320e541678feb002e0f3c0094019801e015a00ac00f00320044b51803700290066008800f2d46552c2748c94802b004400796a3002a005e64a8feb09d65d6a00ac395001e5a8c167808f0027003cb5186eb0476004a008c00f2d460b3c00884e909d61d2c3a6874307260e44b3183cf1bba0e54a2080470806004e0018513001e)) (q (ReplayFast.packedGroup 3 0x8ecb0d40098002001441b94f9000e2f6c0d0873108122ce40058003000253e4002883716720e540038bdb17da1edc3888731027a1f043cb884529e6057405893a3174e00246a68a09140228340e58c711b3e229c7ee8cbd16d64d240208079121657840ea400b80061e5c5f6830d01160c4a004c003000a20dc91b40078002001441b81a129f2049459c8d97004600bc001800129f206841fa8005106e2fb45b58323079e1d6c5e88c01140628046c28c230de60bd40d381cb0015000600796a30022043c167823b0dd600043ac8ff5004631342758ddd2eb6104a000c00f2d46004411d80010c1a001c10240018006) (q (ReplayFast.packedGroup 2 0x40fc001800d000206841678005106e53e40038bdb0e6210245f6800900162ce4191831d16d60edc58e4009872a00040d082cf0012003c1c180030002001c002883717b61e5c5f6881b25ea35345018aff039636340d281a7036e0b5c58e400f80020684a7c80071b9e1cc2006c00103420b3ca7c80070e62) (ReplayFast.packedGroup 0 0xac375800129f2068400387310812))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h81 h115 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z2907,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z3858,Z985,Z985⟩,Z1571,(R Z2298 u41 41)⟩,⟨⟨Z443,Z3309,Z443,Z443⟩,⟨(R u71 Z1144 71),Z3982,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1744 u66 66) u97 97),Z2410⟩,⟨⟨Z593,Z3495,Z593,Z593⟩,⟨Z1351,Z4047,Z1351,Z1351⟩,(R u6 Z1925 6),Z2579⟩,⟨⟨Z777,Z3661,Z777,Z777⟩,⟨Z1460,(R Z4111 u126 126),Z1460,Z1460⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2782⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3096,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1003,Z3877,Z1003,Z1003⟩,(R Z1610 u64 64),Z2329⟩,⟨⟨Z487,Z3333,Z487,Z487⟩,⟨Z1181,Z3998,Z1181,Z1181⟩,(R (R (R Z1798 u67 67) u97 97) u115 115),Z2432⟩,⟨⟨(R u6 Z650 6),Z3539,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1381,Z4063,Z1381,Z1381⟩,(R u7 Z1971 7),Z2686⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3722,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,⟨Z1488,Z4127,Z1488,Z1488⟩,(R Z2167 u122 122),Z2812⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u61 (R u57 Z3122 57) 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z3913,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1629,Z2353⟩,⟨⟨Z529,Z3384,Z529,Z529⟩,⟨Z1213,Z4015,Z1213,Z1213⟩,Z1835,Z2467⟩,⟨⟨(R u7 Z694 7),Z3579,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1403,Z4079,Z1403,Z1403⟩,Z2011,(R Z2723 u49 49)⟩,⟨⟨Z882,Z3763,Z882,Z882⟩,⟨Z1518,Z4143,Z1518,Z1518⟩,(R Z2219 u123 123),Z2846⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3246,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z3949,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1699,Z2385⟩,⟨⟨Z564,Z3432,Z564,Z564⟩,⟨Z1298,Z4031,Z1298,Z1298⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z735,Z3627,Z735,Z735⟩,⟨Z1419,Z4095,Z1419,Z1419⟩,Z2048,Z2756⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3810,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,⟨Z1544,Z4159,Z1544,Z1544⟩,Z2262,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2911,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z3862,Z990,Z990⟩,Z1576,Z2307⟩,⟨⟨Z466,(R Z3313 u126 126),Z466,Z466⟩,⟨(R u71 Z1152 71),Z3986,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1749,Z2414⟩,⟨⟨Z609,Z3501,Z609,Z609⟩,⟨Z1365,Z4051,Z1365,Z1365⟩,(R u70 Z1941 70),(R Z2588 u122 122)⟩,⟨⟨Z786,Z3690,Z786,Z786⟩,⟨Z1468,Z4115,Z1468,Z1468⟩,Z2144,Z2791⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3100 u122 122) u123 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u81 Z1031 81),Z3881,(R u81 Z1031 81),(R u81 Z1031 81)⟩,Z1614,Z2333⟩,⟨⟨Z496,Z3341,Z496,Z496⟩,⟨Z1190,Z4002,Z1190,Z1190⟩,Z1812,Z2439⟩,⟨⟨(R u70 Z664 70),Z3551,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1385,Z4067,Z1385,Z1385⟩,(R u7 Z1978 7),Z2690⟩,⟨⟨Z856,Z3746,Z856,Z856⟩,⟨Z1496,Z4131,Z1496,Z1496⟩,Z2188,Z2817⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u61 Z3166 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z3921,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1635,Z2360⟩,⟨⟨(R Z551 u44 44),Z3390,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 (R u81 Z1251 81) 121),Z4019,(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,Z1839,Z2471⟩,⟨⟨(R u7 Z704 7),Z3608,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1407,Z4083,Z1407,Z1407⟩,Z2022,Z2736⟩,⟨⟨(R Z897 u66 66),Z3778,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨(R Z1531 u126 126),(R Z4147 u115 115),(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2250,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R (R Z3259 u123 123) u125 125),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1110,Z3957,Z1110,Z1110⟩,Z1707,Z2389⟩,⟨⟨Z569,Z3437,Z569,Z569⟩,⟨(R Z1319 u122 122),Z4035,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1886,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨Z749,Z3635,Z749,Z749⟩,⟨Z1423,Z4099,Z1423,Z1423⟩,Z2059,Z2760⟩,⟨⟨Z957,Z3820,Z957,Z957⟩,⟨Z1552,(R Z4163 u126 126),Z1552,Z1552⟩,Z2266,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z995,Z3867,Z995,Z995⟩,Z1584,Z2315⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3318,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1158,Z3990,Z1158,Z1158⟩,Z1758,Z2419⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3510,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨(R Z1373 u123 123),Z4055,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),(R Z2593 u122 122)⟩,⟨⟨Z791,Z3710,Z791,Z791⟩,⟨(R Z1479 u125 125),Z4119,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2152,(R Z2803 u126 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3104 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u81 Z1037 81),Z3895,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1619,Z2340⟩,⟨⟨Z519,Z3359,Z519,Z519⟩,⟨Z1196,Z4006,Z1196,Z1196⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3568,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1389,(R Z4071 u115 115),Z1389,Z1389⟩,(R u71 Z1994 71),(R Z2694 u115 115)⟩,⟨⟨(R Z866 u17 17),Z3754,(R Z866 u17 17),(R Z866 u17 17)⟩,⟨Z1502,Z4135,Z1502,Z1502⟩,(R (R Z2195 u44 44) u59 59),Z2824⟩⟩,⟨⟨⟨Z315,(R (R Z3184 u58 58) u64 64),Z315,Z315⟩,⟨Z1079,Z3929,Z1079,Z1079⟩,Z1639,(R Z2376 u126 126)⟩,⟨⟨Z555,Z3412,Z555,Z555⟩,⟨Z1269,Z4023,Z1269,Z1269⟩,Z1845,Z2475⟩,⟨⟨(R u71 Z720 71),Z3614,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1411,Z4087,Z1411,Z1411⟩,Z2033,(R Z2747 u125 125)⟩,⟨⟨Z907,Z3784,Z907,Z907⟩,⟨Z1535,(R Z4151 u126 126),Z1535,Z1535⟩,Z2254,Z2862⟩⟩,⟨⟨⟨Z427,Z3295,Z427,Z427⟩,⟨(R u7 Z1120 7),(R Z3967 u115 115),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1718,Z2394⟩,⟨⟨Z575,Z3446,Z575,Z575⟩,⟨Z1330,Z4039,Z1330,Z1330⟩,Z1905,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z758,Z3645,Z758,Z758⟩,⟨Z1427,Z4103,Z1427,Z1427⟩,Z2063,Z2767⟩,⟨⟨(R Z973 u52 52),Z3826,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1562,(R Z4167 u126 126),Z1562,Z1562⟩,Z2270,Z2897⟩⟩⟩,⟨⟨⟨⟨Z162,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z162,Z162⟩,⟨Z999,Z3873,Z999,Z999⟩,Z1589,(R Z2325 u125 125)⟩,⟨⟨Z480,Z3323,Z480,Z480⟩,⟨Z1172,Z3994,Z1172,Z1172⟩,Z1769,Z2424⟩,⟨⟨Z633,Z3517,Z633,Z633⟩,⟨Z1377,Z4059,Z1377,Z1377⟩,Z1958,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3716,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,⟨Z1483,Z4123,Z1483,Z1483⟩,Z2161,Z2807⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u61 (R u57 Z3112 57) 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z3905,Z1045,Z1045⟩,Z1623,Z2345⟩,⟨⟨(R Z525 u67 67),Z3376,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1204,(R Z4011 u126 126),Z1204,Z1204⟩,Z1830,Z2462⟩,⟨⟨(R u70 Z679 70),Z3574,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1393,(R Z4075 u126 126),Z1393,Z1393⟩,(R u71 Z2002 71),(R Z2698 u115 115)⟩,⟨⟨(R u81 Z875 81),Z3759,(R u81 Z875 81),(R u81 Z875 81)⟩,⟨Z1509,Z4139,Z1509,Z1509⟩,Z2211,Z2835⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u61 Z3227 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z3937,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,(R Z2381 u126 126)⟩,⟨⟨Z559,Z3422,Z559,Z559⟩,⟨(R (R Z1292 u25 25) u58 58),Z4027,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1849,Z2481⟩,⟨⟨(R u71 Z727 71),Z3618,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1415,Z4091,Z1415,Z1415⟩,Z2040,(R Z2752 u125 125)⟩,⟨⟨(R u81 Z925 81),Z3791,(R u81 Z925 81),(R u81 Z925 81)⟩,⟨Z1539,(R Z4155 u115 115),Z1539,Z1539⟩,Z2258,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z434,Z3299,Z434,Z434⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,Z2406⟩,⟨⟨Z579,Z3472,Z579,Z579⟩,⟨(R (R Z1346 u25 25) u59 59),Z4043,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2568⟩,⟨⟨Z769,Z3654,Z769,Z769⟩,⟨Z1455,(R Z4107 u115 115),Z1455,Z1455⟩,(R (R Z2112 u73 73) u97 97),Z2776⟩,⟨⟨(R Z977 u52 52),Z3830,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1566,Z2274,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z2908,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z986,Z3859,Z986,Z986⟩,Z1572,Z2303⟩,⟨⟨Z459,Z3310,Z459,Z459⟩,⟨(R u71 Z1146 71),Z3983,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1745 u66 66),Z2411⟩,⟨⟨(R Z601 u5 5),Z3496,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1353,Z4048,Z1353,Z1353⟩,(R u70 Z1935 70),Z2580⟩,⟨⟨Z778,Z3663,Z778,Z778⟩,⟨Z1462,Z4112,Z1462,Z1462⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2783⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3097,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1004,Z3878,Z1004,Z1004⟩,(R Z1611 u64 64),Z2330⟩,⟨⟨Z490,Z3335,Z490,Z490⟩,⟨Z1184,Z3999,Z1184,Z1184⟩,Z1799,Z2433⟩,⟨⟨(R u6 Z651 6),Z3545,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1382,Z4064,Z1382,Z1382⟩,(R u7 Z1973 7),Z2687⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z3724,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,⟨Z1492,Z4128,Z1492,Z1492⟩,(R Z2168 u122 122),Z2813⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u61 (R u57 Z3123 57) 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z3915,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1631,Z2356⟩,⟨⟨Z538,Z3385,Z538,Z538⟩,⟨Z1214,Z4016,Z1214,Z1214⟩,Z1836,Z2468⟩,⟨⟨(R u7 Z695 7),Z3591,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1404,Z4080,Z1404,Z1404⟩,Z2016,Z2729⟩,⟨⟨Z884,Z3764,Z884,Z884⟩,⟨Z1519,Z4144,Z1519,Z1519⟩,(R Z2220 u123 123),Z2847⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3247,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z3951,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2386⟩,⟨⟨Z566,Z3433,Z566,Z566⟩,⟨Z1307,Z4032,Z1307,Z1307⟩,(R Z1876 u5 5),Z2486⟩,⟨⟨Z739,Z3629,Z739,Z739⟩,⟨Z1420,(R Z4096 u115 115),Z1420,Z1420⟩,Z2049,Z2757⟩,⟨⟨Z951,Z3816,Z951,Z951⟩,⟨Z1545,(R Z4160 u126 126),Z1545,Z1545⟩,Z2263,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z992,Z3863,Z992,Z992⟩,Z1578,Z2309⟩,⟨⟨(R (R Z468 u66 66) u73 73),(R Z3314 u126 126),(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R u71 Z1153 71),Z3987,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,Z2415⟩,⟨⟨Z610,Z3505,Z610,Z610⟩,⟨(R Z1370 u123 123),Z4052,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1944 70),(R Z2589 u122 122)⟩,⟨⟨Z787,Z3696,Z787,Z787⟩,⟨(R Z1476 u125 125),Z4116,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2145,Z2792⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3101 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z3883,Z1032,Z1032⟩,Z1615,Z2334⟩,⟨⟨Z506,Z3351,Z506,Z506⟩,⟨Z1191,(R Z4003 u115 115),Z1191,Z1191⟩,(R (R Z1820 u44 44) u52 52),Z2444⟩,⟨⟨(R u70 Z667 70),Z3563,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1386,Z4068,Z1386,Z1386⟩,(R u71 Z1988 71),Z2691⟩,⟨⟨Z858,Z3749,Z858,Z858⟩,⟨Z1497,Z4132,Z1497,Z1497⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2818⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u61 Z3167 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z3923,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1636,Z2362⟩,⟨⟨(R Z552 u44 44),Z3401,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1255 121),Z4020,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1840,Z2472⟩,⟨⟨(R u7 Z706 7),Z3610,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1408,(R Z4084 u115 115),Z1408,Z1408⟩,Z2023,Z2738⟩,⟨⟨Z898,Z3780,Z898,Z898⟩,⟨(R Z1532 u126 126),Z4148,(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2251,(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z421,(R (R Z3260 u123 123) u125 125),Z421,Z421⟩,⟨(R u7 Z1113 7),Z3959,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1710,Z2390⟩,⟨⟨Z570,Z3439,Z570,Z570⟩,⟨(R Z1320 u122 122),Z4036,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1892,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨Z751,Z3641,Z751,Z751⟩,⟨Z1424,(R Z4100 u126 126),Z1424,Z1424⟩,Z2060,Z2764⟩,⟨⟨Z963,Z3823,Z963,Z963⟩,⟨Z1558,Z4164,Z1558,Z1558⟩,Z2267,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z996,Z3868,Z996,Z996⟩,Z1585,Z2317⟩,⟨⟨Z474,Z3319,Z474,Z474⟩,⟨Z1163,Z3991,Z1163,Z1163⟩,Z1760,Z2420⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3512,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨(R Z1374 u123 123),Z4056,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1950 70),Z2613⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3712,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,⟨(R Z1480 u125 125),Z4120,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2154,(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 (R u57 Z3106 57) 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1039,Z3899,Z1039,Z1039⟩,Z1620,Z2341⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3372,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1198,Z4007,Z1198,Z1198⟩,(R (R Z1825 u44 44) u52 52),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z674 70),Z3569,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1390,Z4072,Z1390,Z1390⟩,(R u71 Z1997 71),(R Z2695 u115 115)⟩,⟨⟨(R Z868 u17 17),Z3756,(R Z868 u17 17),(R Z868 u17 17)⟩,⟨Z1505,Z4136,Z1505,Z1505⟩,Z2197,Z2830⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3211,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z3931,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1644 1),(R Z2378 u126 126)⟩,⟨⟨Z556,Z3413,Z556,Z556⟩,⟨Z1283,Z4024,Z1283,Z1283⟩,Z1846,Z2477⟩,⟨⟨(R u71 Z721 71),Z3615,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1412,(R Z4088 u126 126),Z1412,Z1412⟩,Z2034,(R Z2748 u125 125)⟩,⟨⟨Z916,Z3786,Z916,Z916⟩,⟨Z1536,Z4152,Z1536,Z1536⟩,Z2255,Z2863⟩⟩,⟨⟨⟨Z428,Z3296,Z428,Z428⟩,⟨(R u7 Z1122 7),Z3969,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,Z2395⟩,⟨⟨Z576,Z3469,Z576,Z576⟩,⟨Z1339,Z4040,Z1339,Z1339⟩,(R u6 Z1909 6),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z760,Z3651,Z760,Z760⟩,⟨Z1428,Z4104,Z1428,Z1428⟩,(R u121 Z2093 121),Z2768⟩,⟨⟨(R Z974 u52 52),Z3827,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1563,Z2271,Z2898⟩⟩⟩,⟨⟨⟨⟨Z163,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z163,Z163⟩,⟨Z1000,Z3874,Z1000,Z1000⟩,Z1595,(R Z2326 u125 125)⟩,⟨⟨Z481,Z3327,Z481,Z481⟩,⟨Z1174,Z3995,Z1174,Z1174⟩,Z1777,Z2425⟩,⟨⟨(R u6 Z644 6),Z3519,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1378,Z4060,Z1378,Z1378⟩,(R u7 Z1965 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3718,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,⟨Z1485,Z4124,Z1485,Z1485⟩,(R Z2164 u122 122),Z2808⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u61 (R u57 Z3116 57) 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u81 Z1048 81),Z3907,(R u81 Z1048 81),(R u81 Z1048 81)⟩,Z1626,Z2346⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3378,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨Z1207,(R Z4012 u126 126),Z1207,Z1207⟩,Z1831,Z2464⟩,⟨⟨Z682,Z3575,Z682,Z682⟩,⟨Z1394,Z4076,Z1394,Z1394⟩,(R u71 Z2003 71),Z2700⟩,⟨⟨(R u81 Z876 81),Z3760,(R u81 Z876 81),(R u81 Z876 81)⟩,⟨Z1510,Z4140,Z1510,Z1510⟩,Z2214,Z2836⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3231,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z3940,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1695,Z2382⟩,⟨⟨Z560,Z3424,Z560,Z560⟩,⟨(R (R Z1293 u25 25) u58 58),Z4028,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1850,Z2482⟩,⟨⟨(R u71 Z729 71),Z3619,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1416,Z4092,Z1416,Z1416⟩,Z2042,Z2753⟩,⟨⟨(R u81 Z926 81),Z3792,(R u81 Z926 81),(R u81 Z926 81)⟩,⟨Z1540,(R (R Z4156 u115 115) u126 126),Z1540,Z1540⟩,Z2259,(R Z2882 u52 52)⟩⟩,⟨⟨⟨Z437,Z3300,Z437,Z437⟩,⟨Z1132,Z3979,Z1132,Z1132⟩,(R (R Z1741 u66 66) u97 97),Z2407⟩,⟨⟨Z580,Z3488,Z580,Z580⟩,⟨(R Z1347 u59 59),Z4044,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1921 6),Z2570⟩,⟨⟨Z771,Z3656,Z771,Z771⟩,⟨Z1456,Z4108,Z1456,Z1456⟩,Z2117,Z2777⟩,⟨⟨Z981,Z3831,Z981,Z981⟩,Z1567,Z2275,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2909,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z987,Z3860,Z987,Z987⟩,Z1573,Z2304⟩,⟨⟨Z460,(R Z3311 u126 126),Z460,Z460⟩,⟨(R u71 Z1148 71),Z3984,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2412⟩,⟨⟨(R Z602 u5 5),Z3498,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1354,Z4049,Z1354,Z1354⟩,(R u70 Z1938 70),Z2583⟩,⟨⟨Z781,Z3670,Z781,Z781⟩,⟨Z1465,Z4113,Z1465,Z1465⟩,(R (R Z2142 u41 41) u58 58),Z2785⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3098,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1013,Z3879,Z1013,Z1013⟩,(R Z1612 u64 64),Z2331⟩,⟨⟨Z493,Z3337,Z493,Z493⟩,⟨Z1186,Z4000,Z1186,Z1186⟩,Z1800,Z2435⟩,⟨⟨(R u6 Z653 6),Z3546,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1383,Z4065,Z1383,Z1383⟩,(R u7 Z1976 7),Z2688⟩,⟨⟨(R u81 Z840 81),Z3735,(R u81 Z840 81),(R u81 Z840 81)⟩,⟨Z1493,Z4129,Z1493,Z1493⟩,(R Z2169 u122 122),Z2814⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u61 (R u57 Z3124 57) 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z3917,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1633,Z2357⟩,⟨⟨Z544,Z3386,Z544,Z544⟩,⟨(R u121 Z1246 121),Z4017,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1837,Z2469⟩,⟨⟨(R u7 Z697 7),Z3598,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1405,Z4081,Z1405,Z1405⟩,Z2017,Z2730⟩,⟨⟨Z886,Z3775,Z886,Z886⟩,⟨(R Z1529 u126 126),(R Z4145 u126 126),(R Z1529 u126 126),(R Z1529 u126 126)⟩,(R Z2221 u123 123),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3257,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z3953,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1704,Z2387⟩,⟨⟨Z567,Z3434,Z567,Z567⟩,⟨(R Z1317 u122 122),Z4033,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1880,Z2487⟩,⟨⟨Z745,Z3632,Z745,Z745⟩,⟨Z1421,Z4097,Z1421,Z1421⟩,Z2051,Z2758⟩,⟨⟨Z952,Z3817,Z952,Z952⟩,⟨Z1546,Z4161,Z1546,Z1546⟩,Z2264,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z993,Z3864,Z993,Z993⟩,Z1579,Z2311⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R Z3316 u126 126),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R u71 Z1155 71),Z3988,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,Z2416⟩,⟨⟨Z616,Z3508,Z616,Z616⟩,⟨(R Z1371 u123 123),Z4053,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1946 70),(R Z2591 u122 122)⟩,⟨⟨Z789,Z3707,Z789,Z789⟩,⟨(R Z1477 u125 125),(R Z4117 u115 115),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2147,(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3102 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z3884,Z1034,Z1034⟩,Z1617,Z2335⟩,⟨⟨Z507,Z3352,Z507,Z507⟩,⟨Z1193,(R Z4004 u115 115),Z1193,Z1193⟩,(R Z1821 u44 44),Z2450⟩,⟨⟨(R u70 Z668 70),Z3564,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1387,Z4069,Z1387,Z1387⟩,(R u71 Z1991 71),Z2692⟩,⟨⟨Z860,Z3750,Z860,Z860⟩,⟨Z1499,Z4133,Z1499,Z1499⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2819⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u61 Z3168 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z3925,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1637,Z2366⟩,⟨⟨(R Z553 u44 44),Z3405,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u81 Z1257 81) 121),Z4021,(R u121 (R u81 Z1257 81) 121),(R u121 (R u81 Z1257 81) 121)⟩,Z1841,Z2473⟩,⟨⟨(R u71 Z714 71),Z3611,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1409,Z4085,Z1409,Z1409⟩,Z2025,Z2742⟩,⟨⟨Z903,Z3782,Z903,Z903⟩,⟨(R Z1533 u126 126),Z4149,(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2252,(R Z2858 u115 115)⟩⟩,⟨⟨⟨Z424,(R Z3261 u125 125),Z424,Z424⟩,⟨(R u7 Z1116 7),Z3961,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1715,Z2392⟩,⟨⟨Z572,Z3441,Z572,Z572⟩,⟨(R Z1321 u122 122),Z4037,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R Z1900 u69 69) u97 97),Z2541⟩,⟨⟨Z752,Z3642,Z752,Z752⟩,⟨Z1425,Z4101,Z1425,Z1425⟩,Z2061,Z2765⟩,⟨⟨Z968,Z3824,Z968,Z968⟩,⟨Z1560,(R Z4165 u126 126),Z1560,Z1560⟩,Z2268,Z2895⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z141,Z141⟩,⟨Z997,Z3871,Z997,Z997⟩,Z1586,Z2320⟩,⟨⟨Z477,Z3320,Z477,Z477⟩,⟨Z1168,Z3992,Z1168,Z1168⟩,Z1763,Z2421⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3514,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,⟨Z1375,(R Z4057 u115 115),Z1375,Z1375⟩,(R u70 Z1951 70),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3713,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,⟨Z1481,(R Z4121 u126 126),Z1481,Z1481⟩,Z2156,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 (R u57 Z3110 57) 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u81 Z1041 81),Z3900,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1621,Z2342⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3373,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1200,Z4008,Z1200,Z1200⟩,Z1828,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3570,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1391,Z4073,Z1391,Z1391⟩,(R u71 Z1999 71),(R Z2696 u115 115)⟩,⟨⟨(R u81 Z872 81),Z3757,(R u81 Z872 81),(R u81 Z872 81)⟩,⟨Z1506,Z4137,Z1506,Z1506⟩,Z2207,Z2832⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u61 Z3225 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z3933,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),(R Z2379 u126 126)⟩,⟨⟨Z557,Z3415,Z557,Z557⟩,⟨Z1286,Z4025,Z1286,Z1286⟩,Z1847,Z2479⟩,⟨⟨(R u71 Z723 71),Z3616,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1413,Z4089,Z1413,Z1413⟩,Z2035,(R Z2750 u125 125)⟩,⟨⟨(R Z919 u17 17),Z3787,(R Z919 u17 17),(R Z919 u17 17)⟩,⟨Z1537,(R Z4153 u115 115),Z1537,Z1537⟩,Z2256,Z2869⟩⟩,⟨⟨⟨Z431,Z3297,Z431,Z431⟩,⟨(R u7 Z1127 7),Z3971,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1731,Z2399⟩,⟨⟨Z577,Z3470,Z577,Z577⟩,⟨(R (R Z1344 u25 25) u59 59),Z4041,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1912 6),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z761,Z3652,Z761,Z761⟩,⟨(R u61 Z1432 61),Z4105,(R u61 Z1432 61),(R u61 Z1432 61)⟩,(R u121 Z2096 121),Z2770⟩,⟨⟨(R Z975 u52 52),Z3828,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1564,Z2272,Z2900⟩⟩⟩,⟨⟨⟨⟨Z164,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z164,Z164⟩,⟨Z1001,Z3875,Z1001,Z1001⟩,Z1601,(R Z2327 u125 125)⟩,⟨⟨Z484,Z3328,Z484,Z484⟩,⟨Z1176,Z3996,Z1176,Z1176⟩,(R (R (R Z1795 u67 67) u97 97) u115 115),Z2427⟩,⟨⟨(R u6 Z647 6),Z3524,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1379,(R Z4061 u126 126),Z1379,Z1379⟩,(R u7 Z1967 7),Z2684⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3719,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,⟨Z1486,Z4125,Z1486,Z1486⟩,Z2165,Z2809⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u61 (R u57 Z3117 57) 61),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R Z1054 u69 69),Z3909,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1627,Z2348⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨Z1210,Z4013,Z1210,Z1210⟩,Z1833,Z2465⟩,⟨⟨Z686,Z3577,Z686,Z686⟩,⟨Z1395,Z4077,Z1395,Z1395⟩,(R u71 Z2004 71),(R u61 Z2702 61)⟩,⟨⟨(R u81 Z878 81),Z3761,(R u81 Z878 81),(R u81 Z878 81)⟩,⟨Z1512,(R Z4141 u115 115),Z1512,Z1512⟩,(R Z2217 u123 123),Z2840⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z3943,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1696,Z2383⟩,⟨⟨Z562,Z3425,Z562,Z562⟩,⟨(R (R Z1294 u25 25) u58 58),Z4029,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1851,Z2483⟩,⟨⟨(R u71 Z730 71),Z3620,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1417,Z4093,Z1417,Z1417⟩,Z2043,Z2754⟩,⟨⟨Z929,Z3803,Z929,Z929⟩,⟨Z1541,(R Z4157 u115 115),Z1541,Z1541⟩,Z2260,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z440,Z3307,Z440,Z440⟩,⟨(R u71 Z1139 71),Z3980,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1742 u66 66) u97 97),Z2408⟩,⟨⟨Z586,Z3489,Z586,Z586⟩,⟨(R (R Z1348 u25 25) u59 59),Z4045,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1923 6),Z2571⟩,⟨⟨Z772,Z3658,Z772,Z772⟩,⟨Z1457,Z4109,Z1457,Z1457⟩,Z2135,Z2778⟩,⟨⟨Z982,Z3832,Z982,Z982⟩,Z1569,Z2276,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2910,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z988,Z3861,Z988,Z988⟩,Z1575,Z2306⟩,⟨⟨Z463,(R Z3312 u126 126),Z463,Z463⟩,⟨(R u71 Z1150 71),Z3985,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2413⟩,⟨⟨(R Z604 u5 5),Z3500,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1356,Z4050,Z1356,Z1356⟩,(R u70 Z1940 70),Z2586⟩,⟨⟨Z784,Z3689,Z784,Z784⟩,⟨Z1466,Z4114,Z1466,Z1466⟩,(R (R Z2143 u44 44) u58 58),Z2786⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3099 u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1025 u5 5) u17 17),Z3880,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R Z1613 u64 64),Z2332⟩,⟨⟨Z495,Z3339,Z495,Z495⟩,⟨Z1187,Z4001,Z1187,Z1187⟩,Z1803,Z2437⟩,⟨⟨(R u70 Z661 70),Z3550,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1384,Z4066,Z1384,Z1384⟩,(R u7 Z1977 7),Z2689⟩,⟨⟨Z845,Z3743,Z845,Z845⟩,⟨Z1494,(R Z4130 u126 126),Z1494,Z1494⟩,Z2170,Z2815⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u61 Z3129 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z3919,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1634,Z2359⟩,⟨⟨(R Z550 u44 44),Z3388,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1249 121),Z4018,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1838,Z2470⟩,⟨⟨(R u7 Z703 7),Z3602,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1406,Z4082,Z1406,Z1406⟩,Z2019,Z2733⟩,⟨⟨Z889,Z3776,Z889,Z889⟩,⟨(R Z1530 u126 126),Z4146,(R Z1530 u126 126),(R Z1530 u126 126)⟩,(R Z2222 u123 123),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3258 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z3955,Z1105,Z1105⟩,Z1705,Z2388⟩,⟨⟨Z568,Z3436,Z568,Z568⟩,⟨(R Z1318 u122 122),Z4034,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1881,(R u121 Z2519 121)⟩,⟨⟨Z746,Z3633,Z746,Z746⟩,⟨Z1422,Z4098,Z1422,Z1422⟩,Z2054,Z2759⟩,⟨⟨Z954,Z3818,Z954,Z954⟩,⟨Z1547,Z4162,Z1547,Z1547⟩,Z2265,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z994,Z3866,Z994,Z994⟩,Z1581,Z2313⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3317,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨(R u71 Z1156 71),Z3989,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1754,Z2418⟩,⟨⟨Z622,Z3509,Z622,Z622⟩,⟨(R Z1372 u123 123),Z4054,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1947 70),(R Z2592 u122 122)⟩,⟨⟨Z790,Z3708,Z790,Z790⟩,⟨(R Z1478 u125 125),Z4118,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2148,(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3103 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u81 Z1035 81),Z3885,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1618,Z2337⟩,⟨⟨Z510,Z3353,Z510,Z510⟩,⟨Z1194,Z4005,Z1194,Z1194⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3566,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1388,Z4070,Z1388,Z1388⟩,(R u71 Z1993 71),Z2693⟩,⟨⟨Z863,Z3752,Z863,Z863⟩,⟨Z1500,(R Z4134 u115 115),Z1500,Z1500⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3178,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u6 Z1077 6),(R Z3927 u115 115),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1638,Z2368⟩,⟨⟨Z554,Z3410,Z554,Z554⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4022,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,Z1842,Z2474⟩,⟨⟨(R u71 Z717 71),Z3613,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1410,Z4086,Z1410,Z1410⟩,Z2028,Z2745⟩,⟨⟨Z905,Z3783,Z905,Z905⟩,⟨Z1534,Z4150,Z1534,Z1534⟩,Z2253,Z2859⟩⟩,⟨⟨⟨Z425,(R (R Z3263 u123 123) u125 125),Z425,Z425⟩,⟨(R u7 Z1118 7),Z3965,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1716,Z2393⟩,⟨⟨Z574,Z3443,Z574,Z574⟩,⟨Z1322,Z4038,Z1322,Z1322⟩,(R (R Z1901 u69 69) u97 97),Z2560⟩,⟨⟨Z755,Z3644,Z755,Z755⟩,⟨Z1426,Z4102,Z1426,Z1426⟩,Z2062,Z2766⟩,⟨⟨Z972,Z3825,Z972,Z972⟩,⟨Z1561,Z4166,Z1561,Z1561⟩,Z2269,Z2896⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z161,Z161⟩,⟨Z998,Z3872,Z998,Z998⟩,Z1587,(R Z2323 u125 125)⟩,⟨⟨Z478,Z3321,Z478,Z478⟩,⟨Z1170,Z3993,Z1170,Z1170⟩,Z1768,Z2422⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3515,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1376,Z4058,Z1376,Z1376⟩,Z1952,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3715,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,⟨Z1482,Z4122,Z1482,Z1482⟩,Z2158,Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 (R u57 Z3111 57) 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u81 Z1043 81),Z3903,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1622,Z2343⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3375,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1202,Z4010,Z1202,Z1202⟩,Z1829,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3572,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1392,Z4074,Z1392,Z1392⟩,(R u71 Z2000 71),(R Z2697 u115 115)⟩,⟨⟨(R u81 Z873 81),Z3758,(R u81 Z873 81),(R u81 Z873 81)⟩,⟨Z1508,(R Z4138 u126 126),Z1508,Z1508⟩,Z2209,Z2834⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u61 Z3226 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),(R Z3935 u126 126),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1661 u41 41) u49 49),(R Z2380 u126 126)⟩,⟨⟨Z558,Z3417,Z558,Z558⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4026 u115 115),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1848,Z2480⟩,⟨⟨(R u71 Z726 71),Z3617,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1414,Z4090,Z1414,Z1414⟩,Z2038,(R Z2751 u125 125)⟩,⟨⟨(R Z924 u17 17),Z3789,(R Z924 u17 17),(R Z924 u17 17)⟩,⟨Z1538,(R Z4154 u115 115),Z1538,Z1538⟩,Z2257,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z433,Z3298,Z433,Z433⟩,⟨(R u7 Z1129 7),(R Z3975 u126 126),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1733,Z2401⟩,⟨⟨Z578,Z3471,Z578,Z578⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4042 u115 115),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1918 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z766,Z3653,Z766,Z766⟩,⟨(R Z1449 u25 25),Z4106,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R u121 Z2102 121),Z2771⟩,⟨⟨(R Z976 u52 52),Z3829,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1565,Z2273,Z2901⟩⟩⟩,⟨⟨⟨⟨Z187,Z3095,Z187,Z187⟩,⟨Z1002,Z3876,Z1002,Z1002⟩,(R Z1609 u64 64),(R Z2328 u125 125)⟩,⟨⟨Z486,Z3331,Z486,Z486⟩,⟨Z1178,Z3997,Z1178,Z1178⟩,(R (R (R Z1796 u67 67) u97 97) u115 115),Z2430⟩,⟨⟨(R u6 Z648 6),Z3528,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1380,Z4062,Z1380,Z1380⟩,(R u7 Z1968 7),Z2685⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z3721,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,⟨Z1487,(R Z4126 u115 115),Z1487,Z1487⟩,(R Z2166 u122 122),Z2811⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u61 (R u57 Z3118 57) 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z3911,Z1057,Z1057⟩,Z1628,Z2351⟩,⟨⟨Z528,Z3382,Z528,Z528⟩,⟨Z1212,Z4014,Z1212,Z1212⟩,Z1834,Z2466⟩,⟨⟨(R u7 Z691 7),Z3578,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1402,Z4078,Z1402,Z1402⟩,Z2005,(R u61 Z2709 61)⟩,⟨⟨(R u81 Z880 81),Z3762,(R u81 Z880 81),(R u81 Z880 81)⟩,⟨Z1513,Z4142,Z1513,Z1513⟩,Z2218,Z2841⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3245,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z3947,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1698,Z2384⟩,⟨⟨Z563,Z3427,Z563,Z563⟩,⟨(R Z1295 u58 58),(R Z4030 u126 126),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1858,Z2484⟩,⟨⟨(R u71 Z732 71),Z3621,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1418,Z4094,Z1418,Z1418⟩,Z2045,Z2755⟩,⟨⟨(R u81 Z935 81),Z3805,(R u81 Z935 81),(R u81 Z935 81)⟩,⟨Z1543,Z4158,Z1543,Z1543⟩,Z2261,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z442,Z3308,Z442,Z442⟩,⟨(R u71 Z1142 71),Z3981,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1743 u66 66) u97 97),Z2409⟩,⟨⟨Z592,Z3491,Z592,Z592⟩,⟨Z1349,(R Z4046 u126 126),Z1349,Z1349⟩,(R u6 Z1924 6),Z2573⟩,⟨⟨Z775,Z3660,Z775,Z775⟩,⟨Z1459,Z4110,Z1459,Z1459⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2780⟩,⟨⟨Z984,Z3854,Z984,Z984⟩,Z1570,(R u61 Z2279 61),Z2906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
