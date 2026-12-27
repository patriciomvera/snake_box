import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 10201284632) (lf 12148121765) (lf 12148121765)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 13422641224) (lf 15906349229) (lf 15906349229)) (lf 57729796874249) (lf 57731273482279)) (node (node (lf 100615582834835) (lf 3473785) (lf 100615582834835) (lf 100615582834835)) (lf 31339772796951) (lf 16040845519) (lf 132507057823917)) (node (node (lf 2214846487) (lf 1105978) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 119311441764553) (lf 1958111))) (node (node (node (lf 873787397950718084) (lf 3162407) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282355879) (lf 125356405981236) (lf 12282355879) (lf 12282355879)) (lf 55531042086981) (lf 1585320401457250336)) (node (node (lf 1712273) (lf 3424599) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 130857387475110)) (node (node (lf 31337759301653) (lf 1106053) (lf 31337759301653) (lf 31337759301653)) (lf 1515577) (lf 8265082710607389065360) (lf 16040911055)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (lf 103915929829532) (lf 123709622395033) (lf 3187075))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 15637717129) (lf 16107618358) (lf 15637717129) (lf 15637717129)) (lf 8412670172895966150788) (lf 9445746396616225063072)) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 136354475212896) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 136905372803301)) (node (node (lf 7969822190145161576596) (lf 13422862408) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953526455) (lf 46734814781461) (lf 9445818464107209818288)) (node (node (lf 123705863954585) (lf 1187898) (lf 123705863954585) (lf 123705863954585)) (lf 864796144030826654) (lf 12765570287955625001034) (lf 3211529))) (node (node (node (lf 1417361) (lf 3506497) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 59930430971941)) (node (node (lf 117110136348821) (lf 3244399) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 16644014200) (lf 31339638464533) (lf 31339638464533)) (lf 5436465223) (lf 61030076801067)) (node (node (lf 6241394717) (lf 1966213) (lf 6241394717) (lf 6241394717)) (lf 34638710399003) (lf 1540282755446358086) (lf 140754200363192)) (node (node (lf 6644097059) (lf 15436226662) (lf 6644097059) (lf 6644097059)) (lf 106115691323553) (lf 68725987057749) (lf 3391763)))) (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 10201415704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 117661971955796) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077023240) (lf 13208364209916567371846)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 53331750412361) (lf 130307430383788)) (node (node (lf 6375596059) (lf 13422878792) (lf 6375596059) (lf 6375596059)) (lf 35738221977629) (lf 136904298930391) (lf 140753462083774))) (node (node (node (lf 303109) (lf 3162411) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 136351522422836) (lf 127005875298467) (lf 127005875298467)) (lf 112713432342723) (lf 141302345490653)) (node (node (lf 5570207763) (lf 3359067) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 14362312790) (lf 1450033) (lf 1450033)) (lf 58829979623499) (lf 66527500755017)) (node (node (lf 10330428900450345598996) (lf 1187973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953558553) (lf 5839167571) (lf 132507192107217)) (node (node (lf 53330676293663) (lf 1966215) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 8265118743802991411352) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 3506487) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044931881714614408) (lf 13422362682) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 56629748359235) (lf 6778806307)) (node (node (lf 83417800140907063963435012) (lf 3539301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405347) (lf 16107995236) (lf 3691405347) (lf 3691405347)) (lf 100344827939109294114947140) (lf 16712016101)) (node (node (lf 1269787) (lf 14362386518) (lf 1269787) (lf 1269787)) (lf 16711622839) (lf 1531274456545656852) (lf 811059)) (node (node (lf 123708011454621) (lf 13422960712) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779568176) (lf 12765570287405265141786) (lf 3178765))) (node (node (node (lf 1679493) (lf 3195205) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 125357211287616) (lf 4094042157) (lf 4094042157)) (lf 127008023044291) (lf 13134550210374361710628)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 6375989319) (lf 13355938164705535279146)) (node (node (lf 85837127663781805736280084) (lf 1089660) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576115739) (lf 1540282755446259734) (lf 1153058409375531192)) (node (node (lf 1351717) (lf 1966225) (lf 1351717) (lf 1351717)) (lf 141300197728441) (lf 68725718556749) (lf 3227925)))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 100067638165556) (lf 56628540203047) (lf 56628540203047)) (lf 42336097181763) (lf 15101321375)) (node (node (lf 1187857) (lf 3375445) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 128106595147973) (lf 13208364209366475784230)) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (lf 11437233557518980268054) (lf 114912858317001) (lf 61030076833839)) (node (node (lf 10805829783) (lf 14362402902) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 136903762043033) (lf 17248952545))) (node (node (node (lf 1351813) (lf 3244337) (lf 1351813) (lf 1351813)) (node (lf 12416508069) (lf 109963377180726) (lf 12416508069) (lf 12416508069)) (lf 125908377182403) (lf 123709890961617)) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174686383) (lf 868442) (lf 16174686383) (lf 16174686383)) (lf 113813212455107) (lf 128108608659657)) (node (node (lf 88520954929301) (lf 12080685108) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 6107619411) (lf 132507191877809)) (node (node (lf 53330676293657) (lf 1106044) (lf 53330676293657) (lf 53330676293657)) (lf 34638576148511) (lf 52233044189267) (lf 3350935))) (node (node (node (lf 237585) (lf 3391803) (lf 237585) (lf 237585)) (node (lf 25841543503907) (lf 15033172026) (lf 25841543503907) (lf 25841543503907)) (lf 56630687883331) (lf 7181459523)) (node (node (lf 99516071190675) (lf 3457383) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 16108011622) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 16175145161)) (node (node (lf 10404224882845128286226) (lf 15033475168) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184565) (lf 121510330671253) (lf 25233924200)) (node (node (lf 8265006124671624773776) (lf 14362484822) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11806208974138999439392) (lf 68725987057755) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3162439) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 136352327729216) (lf 7315365933) (lf 7315365933)) (lf 8486466157489772093574) (lf 130307497435301)) (node (node (lf 47830836387863) (lf 3473779) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 14027448523) (lf 59930565189709)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 119311441649815) (lf 208915598639164)) (node (node (lf 10773132750418740527108) (lf 1187964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7121298999747529801888) (lf 123709890928797) (lf 3326231)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 116560312827956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55531042021443) (lf 1843297)) (node (node (lf 663569) (lf 3490133) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 14228095060) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 130857454854310)) (node (node (lf 7896026205551489900678) (lf 3383707) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 104465954168982) (lf 123709085556937) (lf 132507192058063)) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 136903762026697) (lf 141303956250817))) (node (node (node (lf 188423) (lf 3391797) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 123157516910646) (lf 11879637129) (lf 11879637129)) (lf 125908377247941) (lf 8302034753247350751392)) (node (node (lf 29138736029715) (lf 3440993) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 125359358771296) (lf 132504104607917) (lf 132504104607917)) (lf 5436448843) (lf 16175145191)) (node (node (lf 119309428007063) (lf 1089594) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719541) (lf 6107586579) (lf 141303419117745)) (node (node (lf 88521357631641) (lf 12080783412) (lf 88521357631641) (lf 88521357631641)) (lf 12953575599) (lf 51133398212635) (lf 3514795))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 1966138) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 113812943986883) (lf 57731139264549)) (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834789) (lf 16643981418) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 1286173) (lf 15436128358) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 120960574849172) (lf 206716307046456)) (node (node (lf 2885984291) (lf 15033573472) (lf 2885984291) (lf 2885984291)) (lf 141300197744829) (lf 51133398294557) (lf 3244303))) (node (node (node (lf 647199) (lf 3408201) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 13422510152) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 129757741613220)) (node (node (lf 84022336846697872777953286) (lf 3375481) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167217803412) (lf 14966972619) (lf 68726792429645)) (node (node (lf 14832345237) (lf 12080701492) (lf 14832345237) (lf 14832345237)) (lf 35738222026781) (lf 118761685827734) (lf 2105583)) (node (node (lf 15369281699) (lf 105563317338136) (lf 15369281699) (lf 15369281699)) (lf 9445602264933327044768) (lf 53332690034775) (lf 3473689))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 123155503644696) (lf 15369347237) (lf 15369347237)) (lf 6644342851) (lf 52232909938767)) (node (node (lf 1302663) (lf 3457357) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 16107765832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101532530700077023300) (lf 61029942616135)) (node (node (lf 118207768879251) (lf 3506553) (lf 118207768879251) (lf 118207768879251)) (lf 34638441930775) (lf 8781650092566125297862) (lf 131957302001868)) (node (node (lf 4228128799) (lf 12885426183) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 136903762043093) (lf 1958079))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 126455917625396) (lf 15503581351) (lf 15503581351)) (lf 97926090784102505085681668) (lf 1585320401323032608)) (node (node (lf 1543675923) (lf 3473751) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 14362165334) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 31338296188951) (lf 139269) (lf 31338296188951) (lf 31338296188951)) (lf 35737953558581) (lf 8855378520966094717072) (lf 16040911023)) (node (node (lf 35736342749213) (lf 868359) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 136904298930329) (lf 3195139))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 12416589961) (lf 136351656640566) (lf 12416589961) (lf 12416589961)) (lf 8412670172896167501956) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 15033401440) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 132506789388489)) (node (node (lf 7969822186296669536392) (lf 14227767301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719513) (lf 1531274456545771588) (lf 9445818464106941382832)) (node (node (lf 123708011454623) (lf 12885426193) (lf 123708011454623) (lf 123708011454623)) (lf 1581121) (lf 12765570287955625000986) (lf 3227913))) (node (node (node (lf 1679505) (lf 3522881) (lf 1679505) (lf 1679505)) (node (lf 3288703019) (lf 117660629778496) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 57731139018789)) (node (node (lf 6641530511650192507012) (lf 3285391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 6376005711) (lf 58830516477995)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 33539064487963) (lf 12617996332616565440534) (lf 140754200232120)) (node (node (lf 87650737709102135901454371) (lf 868369) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 141300197744817) (lf 53332555767837) (lf 3490067)))) (node (node (node (node (lf 548899) (lf 3522847) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 16107372568) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 15101321431)) (node (node (lf 1695903) (lf 3260753) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 14227816532) (lf 4228259887) (lf 4228259887)) (lf 12101532530700077006856) (lf 13208364209916567371814)) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (lf 34638307581975) (lf 53331750395977) (lf 1080994217999302828)) (node (node (lf 6375596055) (lf 14227767303) (lf 6375596055) (lf 6375596055)) (lf 68723839311925) (lf 123709622509721) (lf 17249018097))) (node (node (node (lf 565253) (lf 3195179) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 12080611380) (lf 127005875364007) (lf 127005875364007)) (lf 117111478853827) (lf 123710025212065)) (node (node (lf 1812127763) (lf 3391835) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879504) (lf 15033172058) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 58829979639883) (lf 66527500738633)) (node (node (lf 10330428896601853558792) (lf 10200743941) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524816023607) (lf 6107603027) (lf 132507192074449)) (node (node (lf 35736342732825) (lf 16643981319) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211759) (lf 9150593986187843240088) (lf 3260675))) (node (node (node (lf 9740205138888510980100) (lf 3522871) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 14227767354) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 47834058006599) (lf 7181492323)) (node (node (lf 83418980732527781374738436) (lf 3359079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405331) (lf 136354743648356) (lf 3691405331) (lf 3691405331)) (lf 14027432139) (lf 15638241481)) (node (node (lf 50031738724379) (lf 737285) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 121510599237829) (lf 679987)) (node (node (lf 123708011454617) (lf 14227767313) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238779568160) (lf 1810525) (lf 3195149))) (node (node (node (lf 1417373) (lf 3227973) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 126456722931776) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 13134568224772871192612)) (node (node (lf 30238247673875) (lf 3359091) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 7449731143) (lf 13355929156955920744490)) (node (node (lf 10805813403) (lf 139271) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 68726792364093)) (node (node (lf 29140078338083) (lf 16643981329) (lf 29140078338083) (lf 29140078338083)) (lf 106115557105825) (lf 68725718556701) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 12080070708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 46734143692867) (lf 14967038159)) (node (node (lf 139273) (lf 3391829) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 14227947604) (lf 7449468967) (lf 7449468967)) (lf 119311039013063) (lf 128108608413863)) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579666835849238) (lf 123709085573321) (lf 1648378493627121710)) (node (node (lf 12819112095) (lf 737287) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 123709622493385) (lf 17248952513))) (node (node (node (lf 1613957) (lf 3260721) (lf 1613957) (lf 1613957)) (node (lf 11208532105) (lf 116560447045686) (lf 11208532105) (lf 11208532105)) (lf 117111747322053) (lf 141302345474265)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 1966170) (lf 132504104607919) (lf 132504104607919)) (lf 13826097355) (lf 15638257893)) (node (node (lf 119307280507029) (lf 12214255621) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 5839151171) (lf 132507057856721)) (node (node (lf 87045020344130017658339344) (lf 10200743953) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691372719) (lf 52233044189211) (lf 3416479))) (node (node (node (lf 368657) (lf 3440955) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 15301640250) (lf 58827831877675) (lf 58827831877675)) (lf 56630687948871) (lf 7181459491)) (node (node (lf 117108257235091) (lf 3506535) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538930286643) (lf 136354877866086) (lf 33538930286643) (lf 33538930286643)) (lf 14832771277) (lf 16712016073)) (node (node (lf 10404368998033204142098) (lf 15301640197) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622745) (lf 120960776315076) (lf 206716307046456)) (node (node (lf 8265006124671624741008) (lf 737297) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691421881) (lf 53332555816989) (lf 3326221))) (node (node (node (lf 253969) (lf 3260743) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 12885917760) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 129757943210180)) (node (node (lf 47832447000599) (lf 3506547) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 14027448519) (lf 59930565189677)) (node (node (lf 12684894365) (lf 10200743943) (lf 12684894365) (lf 12684894365)) (lf 11584834533905444192282) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 10773348923200854310916) (lf 98966247473176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9445602264933595545776) (lf 123160135041180) (lf 3375385)))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 117659824472116) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 1585320401457348688)) (node (node (lf 1187977) (lf 3539285) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 14362034262) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 7896026205551422750854) (lf 57349) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167352037526) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 14966579351) (lf 15301640199) (lf 14966579351) (lf 14966579351)) (lf 105565801316524) (lf 119311307448473) (lf 141303956119745))) (node (node (node (lf 319495) (lf 3424565) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 125356540198966) (lf 15637815463) (lf 15637815463)) (lf 7822338331541218279556) (lf 9445746397716005191840)) (node (node (lf 46730922074131) (lf 3490145) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174817457) (lf 126458870415456) (lf 16174817457) (lf 16174817457)) (lf 5167996997) (lf 136904835915977)) (node (node (lf 119307817394325) (lf 12885426181) (lf 119307817394325) (lf 119307817394325)) (lf 12416639157) (lf 102157552558725185994768402) (lf 9445818464107210014928)) (node (node (lf 106113677910173) (lf 12214255633) (lf 106113677910173) (lf 106113677910173)) (lf 12953575583) (lf 52232909905947) (lf 3547567))) (node (node (node (lf 368669) (lf 3375425) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 16643981370) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118210990497987) (lf 59930162520133)) (node (node (lf 99516339658901) (lf 3457387) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661834773) (lf 1015914) (lf 33538661834773) (lf 33538661834773)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 1946378261) (lf 868357) (lf 1946378261) (lf 1946378261)) (lf 16711688377) (lf 990910679573102740) (lf 141303956054201)) (node (node (lf 3422855203) (lf 15301640209) (lf 3422855203) (lf 3422855203)) (lf 106115691389105) (lf 68725718605901) (lf 3260687))) (node (node (node (lf 9961593105864873607174) (lf 3457353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 123158724870216) (lf 15906250925) (lf 15906250925)) (lf 44535120453641) (lf 1062977070777794724)) (node (node (lf 84023517438318590189256710) (lf 3408249) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241058964) (lf 16040714443) (lf 68726792429613)) (node (node (lf 14832607389) (lf 12214255623) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 999917878962077846) (lf 2105567)) (node (node (lf 99517413499043) (lf 109961363914776) (lf 99517413499043) (lf 99517413499043)) (lf 9445602263833815416992) (lf 53332690034767) (lf 3490073))))) (node (node (node (node (node (lf 286727) (lf 3277083) (lf 286727) (lf 286727)) (node (lf 15369412773) (lf 125354526933016) (lf 15369412773) (lf 15369412773)) (lf 6644359235) (lf 52232909938719)) (node (node (lf 1433735) (lf 3359055) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 12101424440460528091144) (lf 57731273252903)) (node (node (lf 100615985504407) (lf 3539321) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 1712209) (lf 131957302001836)) (node (node (lf 6375612447) (lf 12886007872) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 119311441764505) (lf 1827007))) (node (node (node (lf 73733) (lf 3227943) (lf 73733) (lf 73733)) (node (lf 15503646887) (lf 12080463924) (lf 15503646887) (lf 15503646887)) (lf 97926681079912863791333380) (lf 123710025212121)) (node (node (lf 1812111379) (lf 3490135) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 16107880534) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 66527500755045)) (node (node (lf 31337759301641) (lf 1187845) (lf 31337759301641) (lf 31337759301641)) (lf 31339772813337) (lf 8855446076609906966672) (lf 1080995317645164718)) (node (node (lf 35736342749209) (lf 1106026) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244535) (lf 136903761928345) (lf 3219847))) (node (node (node (lf 1630343) (lf 3424567) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 12214829110) (lf 828759099600830600) (lf 828759099600830600)) (lf 1630279) (lf 7181475939)) (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 126459138850916) (lf 3557187603) (lf 3557187603)) (lf 7315497029) (lf 16175145189)) (node (node (lf 7969822190145161576584) (lf 14228168788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184567) (lf 1531274456545771540) (lf 9445818463007429755056)) (node (node (lf 106113677893785) (lf 12886089792) (lf 106113677893785) (lf 106113677893785)) (lf 35738356260897) (lf 12765570287955624935450) (lf 3260681))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 3020251173) (lf 12885639232) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 13134568226422340206660)) (node (node (lf 7822122132367603810436) (lf 3309935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93089501971846011145191444) (lf 5302214727) (lf 13355938164705535475786)) (node (node (lf 6241361941) (lf 16644087928) (lf 6241361941) (lf 6241361941)) (lf 33539064422427) (lf 1540282755446358038) (lf 136904768684216)) (node (node (lf 11208532131) (lf 1187946) (lf 11208532131) (lf 11208532131)) (lf 106115557171377) (lf 68725987057741) (lf 3178773)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 136349643374616) (lf 56628003266595) (lf 56628003266595)) (lf 111063963566275) (lf 123710025162911)) (node (node (lf 1695919) (lf 3342673) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 123159530176596) (lf 3154468903) (lf 3154468903)) (lf 114912455614661) (lf 108202919607636519910162470)) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835947558) (lf 12396576851988690042896) (lf 1957999)) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (lf 68723839311917) (lf 136903762043081) (lf 17249018081))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 12214288438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907571876035) (lf 123710025179345)) (node (node (lf 3422740499) (lf 3440987) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849709) (lf 15301640282) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 132506789404901)) (node (node (lf 10330428900450345598984) (lf 10201636888) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136281) (lf 5704933443) (lf 132507192074417)) (node (node (lf 53328528777241) (lf 16644104312) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211743) (lf 9150562459341049888920) (lf 3285391))) (node (node (node (lf 13490135177) (lf 3211577) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230536) (lf 14362001466) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 56630151028807) (lf 6913024067)) (node (node (lf 83418980840616371454885892) (lf 3408231) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959840803) (lf 15301836900) (lf 3959840803) (lf 3959840803)) (lf 13758980293) (lf 136905372803273)) (node (node (lf 50031738740763) (lf 1089626) (lf 50031738740763) (lf 50031738740763)) (lf 12953526453) (lf 121510599237781) (lf 203416228479026)) (node (node (lf 7084274890716363292816) (lf 14228267092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208975238779502624) (lf 53332555817045) (lf 3244301))) (node (node (node (lf 1679517) (lf 3260741) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 12885770304) (lf 4094009381) (lf 4094009381)) (lf 7896134315035445444742) (lf 13134568226422339960868)) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 7449862223) (lf 1941613)) (node (node (lf 12684861595) (lf 1187847) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 122610110881991) (lf 208915598770268)) (node (node (lf 55528894275619) (lf 16644186232) (lf 55528894275619) (lf 55528894275619)) (lf 141300197728417) (lf 105180088500219139439820828) (lf 3211543)))) (node (node (node (node (lf 1204359) (lf 3359011) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 105565196386356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55530236715075) (lf 14967038111)) (node (node (lf 270353) (lf 3424597) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 16107864148) (lf 7449600047) (lf 7449600047)) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 132505178595529) (lf 1648378493358686254)) (node (node (lf 14966595743) (lf 1106010) (lf 14966595743) (lf 14966595743)) (lf 95507501207548606221221916) (lf 136904298930389) (lf 17248821441))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 15637733541) (lf 117659958689846) (lf 15637733541) (lf 15637733541)) (lf 125907840344261) (lf 123709622460577)) (node (node (lf 84672462880915) (lf 3375457) (lf 84672462880915) (lf 84672462880915)) (node (lf 12953460909) (lf 16643981402) (lf 12953460909) (lf 12953460909)) (lf 13691871426) (lf 136905372803303)) (node (node (lf 101715631349911) (lf 12214902838) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023577) (lf 5839151123) (lf 141303419347153)) (node (node (lf 87046200935750735069642768) (lf 10201735192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372703) (lf 51133398278219) (lf 3449251))) (node (node (node (lf 630801) (lf 3522875) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 15435874362) (lf 58827831894059) (lf 58827831894059)) (lf 98530627489893313900199942) (lf 106993846205060452603936802)) (node (node (lf 99516339626131) (lf 3539303) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579237) (lf 15436054630) (lf 31339638579237) (lf 31339638579237)) (lf 15906513101) (lf 9150666052579048063176)) (node (node (lf 87421711769747) (lf 15301910628) (lf 87421711769747) (lf 87421711769747)) (lf 16711622837) (lf 120960776315028) (lf 25233924152)) (node (node (lf 1335331) (lf 1187930) (lf 1335331) (lf 1335331)) (lf 106115691421873) (lf 51133398294605) (lf 3162383))) (node (node (node (lf 385041) (lf 3342663) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 116561655005256) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 129757943210148)) (node (node (lf 47832446984211) (lf 3539315) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524836) (lf 14966989007) (lf 68726792478797)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 122060287959238) (lf 1711436585126035516)) (node (node (lf 10773348927599370608644) (lf 100065759117336) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 9445602264933595545760) (lf 121510263619740) (lf 3408153)))) (node (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 12080332852) (lf 12282290339) (lf 12282290339)) (lf 55530505183301) (lf 1585320401457348640)) (node (node (lf 1319057) (lf 3359063) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 127558852591782)) (node (node (lf 1253401) (lf 1105925) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 132506252353741) (lf 16175194319)) (node (node (lf 14966841503) (lf 15301927012) (lf 14966841503) (lf 14966841503)) (lf 105565801316508) (lf 136903762026649) (lf 141303419248833))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 126456051843126) (lf 12416508041) (lf 12416508041)) (lf 8412634141899923931268) (lf 9445746397716005126304)) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855301943827497320592) (lf 15033253984) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436448837) (lf 16712016103)) (node (node (lf 6789122479188201341064) (lf 12885991488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 123705863954589) (lf 12215001142) (lf 123705863954589) (lf 123705863954589)) (lf 12819292335) (lf 52232909840411) (lf 3383707))) (node (node (node (lf 9887797121271134814212) (lf 3408193) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11544125602) (lf 1015866) (lf 11544125602) (lf 11544125602)) (lf 127007083520195) (lf 59930162520101)) (node (node (lf 117108525703317) (lf 3342701) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 16644964472) (lf 29140480991253) (lf 29140480991253)) (lf 1695823) (lf 59930565173323)) (node (node (lf 2214830101) (lf 1089642) (lf 2214830101) (lf 2214830101)) (lf 136902151184537) (lf 1761367) (lf 136904835801273)) (node (node (lf 6644080675) (lf 15302008932) (lf 6644080675) (lf 6644080675)) (lf 106115691389089) (lf 68725718605853) (lf 3293455))) (node (node (node (lf 1302673) (lf 3490121) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 125357748158536) (lf 12684992677) (lf 12684992677)) (lf 57729259986953) (lf 1892455)) (node (node (lf 84023517546408279781031942) (lf 3424633) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163456660) (lf 14966972615) (lf 13429720636300764741676)) (node (node (lf 8117414157133615939732) (lf 12214919222) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 122060220711062) (lf 2105535)) (node (node (lf 125905692565667) (lf 116558433779736) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 53332690034719) (lf 3522841))))) (node (node (node (node (node (lf 286739) (lf 3440925) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 126454038577176) (lf 125906229502117) (lf 125906229502117)) (lf 6644392003) (lf 12913153249393756454942)) (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 13422788680) (lf 3288719403) (lf 3288719403)) (lf 12101532526851584983048) (lf 56631493189671)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (lf 34638307680279) (lf 53331750412365) (lf 131957301805228)) (node (node (lf 2080595991) (lf 13422362631) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 123709622509769) (lf 16040845503))) (node (node (node (lf 172037) (lf 3260711) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 16107601972) (lf 127005338427555) (lf 127005338427555)) (lf 97926681115943859833552900) (lf 123710025212113)) (node (node (lf 3422724115) (lf 3539287) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 10330320810210796666888) (lf 1089553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 66524279136309) (lf 8855446076609772716176) (lf 141303419363565)) (node (node (lf 53328528793625) (lf 1966087) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244527) (lf 9150593986187843240136) (lf 3227907))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230564) (lf 12885426234) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 47833655337027) (lf 6778806339)) (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 15301689444) (lf 3959873587) (lf 3959873587)) (lf 7315628109) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 14362001413) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639129) (lf 1531270608053633044) (lf 811091)) (node (node (lf 123705863938201) (lf 13422362641) (lf 123705863938201) (lf 123705863938201)) (lf 35738222010401) (lf 12765561280206010400794) (lf 3326217))) (node (node (node (lf 1417349) (lf 3178821) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 123158187999296) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 13134568226422340206628)) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 7449731147) (lf 13355938164705535475754)) (node (node (lf 6241624093) (lf 1015813) (lf 6241624093) (lf 6241624093)) (lf 34638576115755) (lf 1540278906820018198) (lf 1153058409375531192)) (node (node (lf 93469629776035) (lf 1966097) (lf 93469629776035) (lf 93469629776035)) (lf 106115557171361) (lf 68725987057693) (lf 3195157)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 10201563160) (lf 56628540137507) (lf 56628540137507)) (lf 1613893) (lf 15101321423)) (node (node (lf 927837191354318982) (lf 3162451) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (lf 119310502125765) (lf 13208337187768711561254)) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835947542) (lf 12396644407632502292496) (lf 61030076833871)) (node (node (lf 86441664369572614550798358) (lf 14362001415) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311901) (lf 119311441666201) (lf 17249018049))) (node (node (node (lf 1220741) (lf 3211569) (lf 1220741) (lf 1220741)) (node (lf 11879637157) (lf 105565330604086) (lf 11879637157) (lf 11879637157)) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 3422773267) (lf 3277149) (lf 3422773267) (lf 3422773267)) (node (lf 12953460911) (lf 15435874394) (lf 12953460911) (lf 12953460911)) (lf 12175328513094859710530) (lf 136904835916005)) (node (node (lf 10330428900450345582600) (lf 12080021509) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953542169) (lf 5704933395) (lf 141303419363537)) (node (node (lf 53330676293661) (lf 1015815) (lf 53330676293661) (lf 53330676293661)) (lf 34638576148527) (lf 9150593986187843141784) (lf 3326211))) (node (node (node (lf 7379382255801213173892) (lf 3359035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936280432214152) (lf 737338) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 56630687899719) (lf 6913024035)) (node (node (lf 86321931657363) (lf 3424615) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959840787) (lf 15435907174) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 16712081641)) (node (node (lf 50031738707987) (lf 15033171973) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703129) (lf 119311307415701) (lf 2039929)) (node (node (lf 8264866511433774596240) (lf 14362001425) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238511067168) (lf 53332555817037) (lf 3260685))) (node (node (node (lf 1679533) (lf 3342661) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 16107700288) (lf 7315234853) (lf 7315234853)) (lf 8486430125394151096454) (lf 128108474179749)) (node (node (lf 30238650343447) (lf 3424627) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608667668) (lf 100949364644900102929465414) (lf 68726792478821)) (node (node (lf 14832345243) (lf 1105937) (lf 14832345243) (lf 14832345243)) (lf 11584834534455803985946) (lf 122610110881943) (lf 208915598770236)) (node (node (lf 55528894341157) (lf 1015825) (lf 55528894341157) (lf 55528894341157)) (lf 141300197630113) (lf 123709890928845) (lf 3277079)))) (node (node (node (node (lf 1335431) (lf 3522851) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 109963242962996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 46734412128323) (lf 1008928926440472734)) (node (node (lf 401425) (lf 3473749) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 130857454854342)) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 104465954168998) (lf 132506252353743) (lf 16175194343)) (node (node (lf 12819095707) (lf 15033171975) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 123709622493337) (lf 141303956250849))) (node (node (node (lf 73735) (lf 3375413) (lf 73735) (lf 73735)) (node (lf 12416589991) (lf 12214550582) (lf 12416589991) (lf 12416589991)) (lf 125908377215173) (lf 9445746397716005191888)) (node (node (lf 1220629) (lf 3408225) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 1015898) (lf 16174686381) (lf 16174686381)) (lf 1679437) (lf 132506789404873)) (node (node (lf 119307817394327) (lf 475141) (lf 119307817394327) (lf 119307817394327)) (lf 11511056563710617616408) (lf 6107586627) (lf 141303419347121)) (node (node (lf 87046201075363972919820304) (lf 12080021521) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953575607) (lf 51133398278171) (lf 3482023))) (node (node (node (lf 237573) (lf 3277117) (lf 237573) (lf 237573)) (node (lf 58827831861283) (lf 868410) (lf 58827831861283) (lf 58827831861283)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 117108525670547) (lf 3359083) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579221) (lf 1966186) (lf 31339638579221) (lf 31339638579221)) (lf 14832738501) (lf 61030211084387)) (node (node (lf 10470252690) (lf 15435874309) (lf 10470252690) (lf 10470252690)) (lf 136901614280857) (lf 118761551593620) (lf 206716307046456)) (node (node (lf 2617548835) (lf 15033171985) (lf 2617548835) (lf 2617548835)) (lf 106115691421857) (lf 68725718605909) (lf 3211535))) (node (node (node (lf 647185) (lf 3375433) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 127558718357668)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524820) (lf 16040730831) (lf 68726792478765)) (node (node (lf 12684861589) (lf 12080021511) (lf 12684861589) (lf 12684861589)) (lf 35738222026805) (lf 122060287959190) (lf 1711436585126035516)) (node (node (lf 12148056227) (lf 10201022488) (lf 12148056227) (lf 12148056227)) (lf 9445602264933595480224) (lf 1826911) (lf 3424537)))) (node (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 123157382692916) (lf 15503515811) (lf 15503515811)) (lf 55531042054213) (lf 12986944728738600452128)) (node (node (lf 1450129) (lf 3408215) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 125358687682646) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 18143619768341) (lf 1089543) (lf 18143619768341) (lf 18143619768341)) (lf 104465886920854) (lf 132506252353737) (lf 16175194287)) (node (node (lf 8191210140627843104918) (lf 15435874311) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565801250972) (lf 136904298930377) (lf 3162371))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 15637880999) (lf 12214681654) (lf 15637880999) (lf 15637880999)) (lf 8412670170696942895236) (lf 9445746397715736690848)) (node (node (lf 46732801122323) (lf 3342691) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 16107962464) (lf 3691421747) (lf 3691421747)) (lf 6241787981) (lf 15638257865)) (node (node (lf 7969714099905612644488) (lf 13422362629) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297269) (lf 51132995624981) (lf 8892402629997261095088)) (node (node (lf 106113677910169) (lf 475153) (lf 106113677910169) (lf 106113677910169)) (lf 12819292319) (lf 50033349713947) (lf 3178761))) (node (node (node (lf 1286289) (lf 3440961) (lf 1286289) (lf 1286289)) (node (lf 11678343330) (lf 109964048269376) (lf 11678343330) (lf 11678343330)) (lf 118211393167559) (lf 55531981545509)) (node (node (lf 117110136316053) (lf 3211631) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538930286613) (lf 1966204) (lf 33538930286613) (lf 33538930286613)) (lf 5436465227) (lf 59930565173291)) (node (node (lf 4093911069) (lf 1966085) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 52232641372183) (lf 140754200363224)) (node (node (lf 3422871587) (lf 15435874321) (lf 3422871587) (lf 3422871587)) (lf 141300197744825) (lf 53332555767885) (lf 3326223))) (node (node (node (lf 1433745) (lf 3539273) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 126457259802696) (lf 15906218149) (lf 15906218149)) (lf 44535120437257) (lf 57731273482311)) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 16040714439) (lf 132507057823949)) (node (node (lf 1302559) (lf 475143) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 123709622509781) (lf 17248805055)) (node (node (lf 125906229436579) (lf 117657945423896) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 53332690001999) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c3d486d30d9224fc4a9864317510b962c482e48d03000c091818701d2015c000891b0d0224cc07e87ed0f4a20040a8815310462d644ab4b6b86720c625acc225061624bc1608029004e08941858bba9047251c0d0882312760d041db895f05761e4c1fc4823834206c44a788230d52257c5ac893e904706c44a7875711f2208c3de87470a56232c4a1868f0afe2e62340c681107f0b1c49b48238056009c47d87b31126151c4a187ad8afe0b92340c30d051b2e54420421785760fea02cc925123a01643098615011d0166492891d0afa11ac34a808f07761e22001c123030e03a402c80f3042e24cc10580570006000448d83a30522084c41187a5100205441b48361063a0d244b18029061624bc10ccbb705cd085e074805901e624cc10b820b107d085e074812300b203cc3d686a31266082c0c380e900ae248c01480270006000448d830b125e0bac41b87bd109e22744758681042e255c41088230f421e94406880102a2054c2988b6b0c0617e410c81b7051a0ddc1b546818d021d34298894a8f5b24cc10587ad12c60d2418d47ad9266082c3d6883f861624bc1608936904f1eec41f47ad975e0c2c49740598416048c0c380e900ae000c000891b128e01645de893301fa1fb43f7830b0f4a1eb44978801104e0544109821705820a441468bb1172d2ef602c894702460c245de87a912c52f0e1ad8bc1857609325dfc58916a11ea635187a8977b082c5d889570d461a6438b895e97631a8c1058029004e1a94354895f12a624fc5d8893b0576096c5ddc92f17730bac5dbc839176b1ecc5d9c8fb0ea92ec60d081b1129e2d662c3851f0f222d6202cc20b0246061c07480570006000448d8059126603f43f687ef0f4a1eb4400882702a2084c148828d061624bc1608baf172f258c5c388370f7a213c1b58377172e24ea5d7c029004e1d5c47d890f10720baa185c33b063501664a38123030e03a4184830b00b2258c3d48bad8d9e257a5d5c7b911312ea60158029004a19a44618ba78f6621e42438b99888a15e25b4c547118f231c474889696c30bac5a7c899169b22f441e47a98f5224ec1ad88249057243c449482596f21d823ebc3550ec91ea60d8894f0b121d7c343c79712bd01664a3811d00b206c44a78687127e00ac012875712021edc43d8487088a182c2be4687928e06c44a7858705cb182c2bb425b869a08141234059926e24ec4a3820b0052009c02c825b05ca255c3ab88f911f61ef43d9884f10720dac1758375125e0d34343836512a51a1e3218b9886cb081417a42e5805600945a6893f0eae24043db887b16d2121a12dc02b004a0b944ab875712021edc43d8365127e121c3438b9904b50d96368895e85cb1ae44af425b96c2254a02cc93b128e082c02c89230006246c146836505ca24bc1a68b4f00f61f5c3ec87a50f5220ac412825b042a192c5cc8953040a2d845b18246974b1a245d0cb4911f12e6601580290cd22ccc3ab4b618d8a257a5a7cb6112760b94497834d04162d3c5d0894b1732256a5d1c5d10ee12e8649d820b124a24740118957169a013c1268b638576257a5a7cb63169e255a5cfc44d0d112d3e01580290eae23ec48087b30f6e230c43d8b4f127e1b2c4a98b9d8c8619a25b1cb4d16c52e6e43d88e912012e66387864b119623ac3448445089a24fc5b28b3f12852e5e5aa892f05820d1418e83a306d60e044b34b958f7a2e4e47c87548433248c001891b00f608643ec8b9191ee20925c7c3450ec12df65be8760971b1ef44274b8b8d6e2e2638b869e970f0b045c2c029004e0baa5c1c3450ec52e062318b6496ff10dc2534b7d86a20bac4974b7b8d5e1d7a5bcc79912bd2d76243887d8f7221f25a6c02b0052009c5a6846311f62d943d989431126230c2a387470cd22d725bbc4530ac213b43444b7586a22dce3cc876096af118c34e4b4d969a2d5a5b8c64b0e992dbe49f844f090d2db6298860308a615825b5c56116d3111434e4b678a56151a5b2c5810af12d8e49f8b4f10f61edc480875696c31ef45afc8f90ead2d764a986b10d392d6e3ca858716b3182c31f42e58052009c172875716632cc441c4b4f805600945a74b578eb2258a5aac33f06352d4e35a8b518f2e1d7a5a7c48709c2122a5a6c4630d761a725a5c2c107020b9a5a4c91911952d1e20f8668968b190c3334b438f1a168c3b14b41872e01c259fc52b0e990a1e2c1857684b30a1c12c4b3d8cee19d426c870100e12cee33b867509b210ea152c4ff05492ce639184ff011d2cde10f86bd0d392cd632286ef0dc9235e48c88d6854b0a940474b3391862cc648788fa965f03dc07a8b28965b211c595c8e911a12ca6107821116072c0c0064b27816e1512592c1e90cf12c8e3db88c6964303cc1874b1f883e150a58dcb1b11392c763d9883905d12c6e3de8890962300340f78b109633163c2bc4b178fae1f2e02e87a50f952c563cf800c96270034588c05d0f3e241c3e44b0f861a2c3647c8b0b92322102584c38b0edd2c1e2318574960b107c53d4b0380f61e8c48487d696031f5c03d4aff8eda2bf63da891095f723ac48c88f895f30d1c0a24af7821215e257ac2250d392bce06c855695e307dc17c4aef81be155a576c32b0ea92bae102867695d30cc45174ae795ca28bc1988a1095cb0c9c1958a1495c72b7456486a515a1) (ReplayFast.packedGroup 6 0x946194ba7980a2e9c606893a974f03a44a38c05185e250c5ff893f0ebe1a8c60a802b004a2e9c4494c358056009c01281b1186704bc3fa87b311261524618c5e112cd30be0138025185e1edc3fc812f03621eb44a74c2f8ebe1a8c2bc84450056009443d848717fe24fa614c40908dd30165ac894701d200ac01380250f1a253c4b381b1025e1fd43fb87b30f6a224c45c8c05050e2f7c4a14c058bee18742e8894a973b0cfc3b243038dfe01c202bc38b12cd000e5ed87708003000c074800101e624cc181805712c52de6015802917392dbe21b867296bb1bfc3a24361904624ba181c003000203cc49980e906060e8c5f4892f16ba24ec1a2831d126e2de41b0876118362dbc3de88cb18092f6e57e883a96bb0cbc5ed8c1a860700040798933000603a4181832117c22d7449d83b716de0c743de88cb18512d76190802b004a0cbc4978b55044a1d844ab86a30da624fc602844f16ba234a616cafd112930ae321868898531d84602c6a30416089436986c912ae24fc4a9844f175f190c3474b6f864221dc3b086a3005600945e686d316de255a181c027004a04bc3fb87f90f6a1edc42f887b180a2fc44978c1b06ea0c0c49d8345076e0fcc5d7831c9817089434c4bf1805600945aa833f0ec21a8c3698bf1127d30165ac836987960c0e1b489668003000c07483030002015e02b891b86660cd4497893b10470edc5b5480189fe1d0a3d2c4630d2d015e01380251809000602b81870002246c18182ff01fa1fb43d2880102a2000c074896318160e8c1b08be9125e306c190832f104624ea60dc029004e009409782ef18121fd2605c96300ae061c000891b06060bfc07e87ed0f4a20040a98151128e000c0748c0b18363092613c2a1011d30961908c1298471ed445c4c1b98162de4015802712760cbc4978be90f1a1dfc4b3894f050e0dec2e889430a92303e44c87710f722452605c027004a04bc3fa87f70f661ed441c885f170e24bc5f483b712760f2c1bd8966980f1ad43af4681867e1d8a183cc0910b90c0e0018027004a24cc340893b180e0c0c1838c0b1836303a610c7fb0f72240c3aa4c1b9276009c012812f0fea1ecc41c8c1a983f0d443b14c1d8da61d7a605c027004a302a607cc0512c530264878838980f000c0138025180e303c1828309025e1fd43fd87b30f7220e44818c0918372eb45bec029004e2df260cc6a90ead305e4a18c1596ce252a607cc070006303c190832d12c6304e5d687609823243c4614c0f804e009409787f30f7a210441f830c981b0d6c3b14c0b825e1fec3dc89030f1e30263aa8962980f000c01380250f1e258c1968c058eaa04bc4818c03917a1fea600c6cd0ebd2ffe3af86cd12bd2ff6219855290b7210448c885a97f71ed447e47ff920e1ffa5fcc8fd11fe217a5f6c6d30fad1a0649983290006009c012812f12ce1fdc3da885f06d21a041e54be18f16257a1b4c37b126d000e0748123000603cc1b4893b12660edc5f044b1896210325f0c93b12662fb45f0896297db24cc49d893712ce1d5447d87b3107200a45a58b6b125d2eee49d8933076e24cc5dd893a97cb0aec1fc4369800603cc499812301d20da41e283a317da1d545f24bed874600a401388fb0f6620e417787a9125d0da60d8894f000603cc499812301d200a4013836912c6259c3438bf3125e2fb41c582ee97ef0d243b146878d0e253a5fac02b004e2faa5f9c02b004e00945aa833f0ec61d842ca859f0d46250c49f85290a8e224c3d9887917e3121c227822512ad0da61b481b1129e000c07989330246249448e83bd077e24dc047896706f61d5447d88fd0f661ed4486885f0ede0f2437682a912be1e4438e85170e812fbe21c807086d3000c074812301e60da44994bed8056009c41e87b911320d243b1859512862fae294854697d30cfc18c4be786f61dc21b4c36917cb258c1a4831897c71d3441b891911d50da618c8967126e1d5447d87b3107200a45a5833b125d0b963c8895e829310bc2a9400380060524172836897c30d1418c4bdf8bc215225eec78f179b1af45b1c35b0ec10da61d1893b16f206841ad8b6285cb251c07481b105ca253a0a4c0030746251c091818701d2015c01480270002246c4b18bcd1276052449980fd16d61fb449787a5100205441b48bb88293061c0748148979b048c0748bcc97770d0418c4149860e258c0148027177624ec4b1834d0292252c5e98bdb86c224da5b1cb6307f12f663b88bd791f62f56487890c97a71d544b388fb17a317445e7c7b3121a1dc20a4c93b074606840a48925123a015c49180011236253c0db880d0f421f543ff8151075e01ec305879509ba067c1fc82af011d2f361d18029004e0f143aa88fb0f6620e4177892f0d0224cc3d4c33b06311a061d289368007251c34089630006048c07487a917632ec44994bcb8b061d925e4c5830ec52f1e1a28bc5876e0c625dec22506352d9e015802716cd2ec61a481a105ca253c0d8893b0f1e0edc18e83f9175f08ec3b04ba98b061d7a5ccc6af0ec92e5e3c783510ec120962c6875e8f53209449787a912ae1af41aa87d70ec216244a78b9583622d665bc893a904b00a401382bf05d60c3458588368f531ea44a781b112760d6c411cbad10491ea62c487a9057e24bc5d687d68f5300a4013830d10821ef441b82eb125e)) (q (ReplayFast.packedGroup 6 0x7a404f809b069209244de820b057e0c341d289c0996b32a44f6835b03d232a465889ec99670b1c1874cb1813e026c12786cf13d12bf657e88c4995f0cfc17a4ca981221ecc47d8ca8995b1a943a84cab8d461d42654c1e9013e026c3a886a3049e329e1908754994b10743324ca38a661e82650c0f3193f0e941874c9d93b217843b64c9b8dde1dba64cc52d0a5e2c4a64bc84112321fca64ac0b705f12fae4f08beb13d1324e163874c812302444f44c918ace11e409547a392121e8a647c1af162f2c5c03d409181222784645c6b91915323607985669917195c5f5c0a1013e018c03087170e121cfa4b6c26d04ce0f42048c09113d1230e15f830e81232794048890d0f2227c44ec86ef11271db42e889d48f6f0d541274091912627943db80910ff71bbc4f847b981820ba23dbc1e9013e026c35186a50d4e198c12789ed13920d542cc858d0b4a26e44e689d1136a03145f54091918607a44f286450cae027c04d8665081e322c4e4841f139a1edc4f680910642091410587b90d16232c3de88f90ea11ee6050809f00c601844b6409193ca19140f4840f1916272420f89cd0f6e27b432b80a1013e026c03180610eae23e43de88cb01220914105896d0d1502464f2864503d2103c64589c9083e27343db89ed0eae240c3dc87fb11fa1ed445c88f90f7a232c42084150cae028404f806300c202444b6c70d124b1c243a040918d121a2c222844f08ee11e422689d10afe16144ec89b5012226f41a089c50362188409685f711a303a42be4091812204b446881b113720d344e2409192da249404880eb01de2ca2468c2bf12da2494048830f025a04ac0c180b916511ede050809f0136160c2ce86cf13a226d43a18249049e113c386820b06420d241aa868d137a26e446882bf01e61edc4238310991719f4050809f0136020403f89710da21d0c12484a1049e1c34105844506421a3446587bd11f21d5c4f683490b1a08b400f847299130cc4160837705cd321e112831e8f931f2402e4c858e2e27a2641c5f70c793206199875498ff0e2c1988c7d98d21dc257fcaff11f931ee1268225137931e62948c77818a151263ac6ab083e1992639c79113d12c565b486648f431e8458a4c71889e1582637cc65137931ae635890298db1d144f44c6b97561512634c91118cf1ed447e875498cb0edc1fc4c6387161dc2630c0c505d1317e20f8665118e150a58cc25304ae170c2e0814b029e12b42548b129103042458c439d920e22021cdc39d00d60e6a5aec51d16b931761a08c5b844a093262cc4d509a219ca62bc71b044e1a6262ac341062d30162358c0498a7136c3844c5189ae10ea627cab90b122a7a626c4d70881312e38d874298931c5c4f04c4780c2018c05087090e89311633b895498870afc1608a2c988315dc249857c987f06440cc83f6987b1c7428a874298770d640e581449873168431f4c3788c21a5a61ac5850af130ce30486369863118c2bc4c2f8d6e1a62612c3310ea9306e5998750982f23ec3a84c158436092a609c21d063521ee474887a981b117c2bd4c058e321a5a5ffc029004e2ee615f8bb897e71bb43394bf18bf218725f4c0e917792f864ad86ef12a52f7e41588fa977722643a987b912052ed60268142970f082c34c4b79886e155a5acc3570ec5246e1ab87609143082c18d489d8f7a22742b0484f8b221d9241fc38b174520e647f88a08f532c6c2b043699232227202bc7a912ad0006074836912c6000407989331236015a3d4cb7912a50b9610286c50ce9015e00080f301d22eec00080f312660da44b180e90052009c012875511f6240c3d987b9107224343fd812f034206c44a782e50f52015c49742e5924a24741df83bd126e0b940474361889e1a22172c60f0efa259c1bd87710b9618f428b895e80030da44b1800106662ed441c8059970e24da000c0011266016449d80e906c101661b48963066a251c0748bde800303a41b48963125e0b940008be112760cb44a38027004a3084097883f129e182c42787570d46257c02c8b5912ad2f4e1a68be480b31c5c3c483b900b21a625acc1a1065a213c3ab86a912be24fc28f8b5a909f23ec3d9889316b120fe0128027065a2f8449d8c21025e06843aa88f90f7a213c41f83a3069a0fd41ba8bd3129520fe0d0883f12be085c1ba836d126d085e1a6821697c30cb44a38bdf804e00943aa88fb12061ecc3dc88930ff604bc0d88b59129d0b96172893b0f26257a5d8c2af07e12e56015802717bd2df635186968fbf0d3415d83f085cb0da44b1832d004e00943aa89030f721fec09781b105ca253a3d8c07b0f621f7a5acc7ad182d0da65d883688d0f0e041b6436996fa03cc49980e906d21a1c5ac893b068a304a5acc029004e2d640d8894f0b2a250c5f9892f17ea22643dc883d00af015c1774b59804e009409787f90f6e21ec5f88be88eb714c42fc85c28d0f2fdc49943698d0e24cc5f0875b172a2d640128027025e1fdc3da885f06320e8c1b44be1972a2d640128027025e1fdc3da885f12662f845f4c92f00ae306a5f0cbe916aa0cfc1d1876507960dd411a82f496fb2df45d8cbe118492eb6449890f116d2e9e11782f496fb251c0748c05174e160c4a18589129e30d449d802b004e2ffc618854911321ee441e8bb1175a1d845be8351057e24ba5ffc02b004e) (q (ReplayFast.packedGroup 6 0x4f26d6c4450d2d36ae02685a5028936a62e8876c9b4f03cc4fe490d921e24343b74da58b4a1d926d1c69d04160c426d0c20f0c9e1a2a6cfc6d30b1a1d9a6cec6d30ec9364e6c98a951b371b3c3b04d998d921d826cbc531151536563ce851f0e851c1621a867286071c0418147038e0601bc3824871920e21c26c9c7991529364611283169b1f08a418f4d8d96620b9a6c5c5ff0c4213842b04d8987d20f6418b4d878d4a1d4c5d0868e9b0b0be417a817701c9360e1da81050631360652b837b14d92cee59d80330ced35fe26a852098bf190c62f4d7d858e35ee1d2830c9af31b3c6604d77921e14ac6bac8ed0e9935ce23b861a9ae307e433a4c278086309a6b7c2b10e3e1d0a6b6c02f0066155a6b5c52b163d30062c68c009ad3160c2aa4b3f883e2cfc3328b2311e133463218645159d324e6498cd1198d1f5648387d49acf1d3466885609acb00bc01985589abb11146ae4d6380f603e43ed88e30fdd358616082e69abf150c46386689abb03a42b34d5b8f161d7a6acc6ef0ed9355e105868e9a6f166469b4d55985a150a44ac8ff1129231647f88c48fef23fc3fb4d538f1e1d8a6a8c3cb10b60c3a6a5c2bf18c60c8c6a54d4f8b022c1a6a6c3a31a15352e4888845061d212e432884a9a9308141224d4786b20fc26a2c1b10c45350e2278d418ac21a2469fcb2b114534ee050809b12e2020425284a7085611ca319c681014218cc04e805f00c634ea69ec6ef13c934ee2f98c730c7d34e65eb87529a671a8c3548d329a6f1b1c5bf4d358d8627a2699cb7f139134c63cb89e89a5f14c46384d2d840a26e25bfc0a101362dfa695c4450ac134a63a88d2797be150a692c6c316dd344e36087448c67017c0318d130c6627442bf85f4969b08143598676913322645a682e89a47103c2a146339a2618cc4f6806300be16542fa463380be018c31985f49a2f19143334ba5861e2cbc18647d98fb201ea319cd130c66172c2c98ba513e134263518d16974b2724050809f13d22e946844d2195fe1d4268fc0f31a3b113c2b34ba58e1a1c5c67e89e10d52113c5d287509a371ab43394c6f98de271268cc0e90279345e3a186a9189134561db87889a27017c03185f29a2314c42fc8cc691fb06c430e88fd0eb122ee45e88ba9a1f2f5c3bb4d0b81d20c3a340c68113d13416074856899d314c46634ccd8362331c65ecd010c39232e376867490831e3c04f809d076e1ef61a283f88f670dd43b8478787021dc2340c77b13e233a44e88ccd0b961e1c4e28841137a1ecc4f68cff0d461b044ee86810ee2242c3de88cb19791a0666689f106ea0e2c4dc833f0d02153417b4cff86921d823d9c9f10142027c682870d0e2e33f44f089e519fe1d1462386ed0eda24343d988fb1a162724686c6a90ea1342e050809b086e129c2cd8755066a26d2682c0a1013e3422420c5cb199a33a44e88787138a27c42fb80a1013e21044f68d051a131d0c3a08cab0dda2bfa683c7b3121a1db2682c9f10e1a1c5c67e89e113ca341467fc6a3195623e447d87bd0f66232c48686890eda113c67f4d0593e20cac050809f0e8a1bb4681cc690ed92106420871713c21b3c3af859d0b3216544da89c913b203cc0d8844f0c3a15a4680c36911692106050809f00c601843a187410d821c223c3c9f10142027c04e8d01137a341442083f907f61e1c1ba87430e821bb43b9890d0f6623ec65586cf13d9210604f809d06420d441a789ed136a340c07987710eaa0dd447c83f70f7a0e8c4208cb3138134164f880a1013e0274030805f137234143c3874113820e84376838107f61dd4681835b13d9341604f809d00c2017c1d083f69a070c846344d01813e0274030805f076e0fe41fb8339074133fe37789c90d86277267ec71713c2192c4f24cfb813a026c1908327065a26e44da858501be051a67cc75513d933de1c58cf58c3a1dc4679cbd5116d33c604e809b02120d2c0a24cef8c961a22676c2bf05cd32e62228cb899d702dc6724ce980be018c30585f299cf042461a4ce5881e155a671c205049d33862c6876499bf06c430e4cdd818a0baa422c8ff1089233e47f88ce99b704241a1814499b30314635875699af04240a24cd5866a1d52669c8a5117a2122668c89f121e23b2667c529089e107c2b08b1b0a853336031805f0be931be04f809d06420cb46374c23866a06c43aa861d11fb308c47e47a98f522da2665c36911f1332605b80c505ee26e2663c0f30ac91fee3fd82e8997b1b3465e89c8998b14a42a14cb98e1a1a22636c09f01360d2462d47fb86d220da3dac0b70122195c050809f00c601843fd8709197227b43da86a3198631b2660c3550ec12da629485448f6b2794322809116d227644f88667118223143de87b5119624443b685e1139a16642c189c913a23304661c78b13d1330665e89e8997f069c3104cbd80c6018432b870913ca1914050809f188e1d0435a870d06c2278265dc8fb0ead31ee04f809b06420cb463d4cb993ca191432b8c1b17d71a8c3528bea9837306c3334afb8e9a2bec3ab4cb784521a825b4c58916d227423fdc7fb13c932c65db82ee9953172c3ba48638d46093a3ddc7bb10c52da62cf859513922734294841f16d219aa048c1e9195227b40488cb0996b30b43ba4091996a271465489ed01221ecc4218cb706aa26e265bc75d0642) (ReplayFast.packedGroup 6 0x23e2429c853115a2c641b54e2b818a17342a24e29889e2a0a713c6c11549389627f846c9c471abc34b4e2181ba156a6d6c5610d5a36b270fc64510c9387608f861c9c37032c3d587ea9c331ad43b04e178d46199a70ac59d1c270d2c3b14e11829e2c4a707c59d1c0938362cc8e0b8d761d7a704c099012a1882441c80511061432703cab9153e17e455649d593aa006400a8017111d3806212800d10dd101620284e10a8a150c05f8477097a3802702c35d0ec5380e40b88d716321b9a6fec6430c9237f2700c42510ce21c43d0864f08ad37fe0d987af102537f601e84e508ae003443a45df8bbe37ee21085429bf328742fc8a1a9bef2a3454585f9151137d629885649be70b1c1864df18aae10242bc4def9582174455a4ded8c26185400c4d7589ea13f425249b1874a0dec1e449ad97ae326a4d4c0e107320bda4d2c0f30ad1268651f86ef147526760ca81ce93330a7c15181e6844f089c35049958d6e1a5a27cc4fd09f210324c8c06900ca17cc6b2498d808a01042bc4119833604624c4cabd0ba22ac23dac7b513b9261666886ef0cc9260647188a912fb1914332497995ae1bbc5644975806200bc17c497199a60c424b7cab90ba22ab2494ca0101e628da483c90712521db24b4c55702f2154a4a6c10f063124a63b78381143e174450e4921911e1744475491d808a010c3504907920e1db248cc6bb0ec9243e36387649213216c1e4490794a223fe2e88a4e8043258401048f7929223da47ac94511e923ce49e88f291e324d447848ef92d223ba475c95111d523a64b288e891c7257447148bf928222fa45ec931117922c649688b09157256445548a992aa22a2452c9391149223e4a6888e811f24a4047488b9252222a442c927110900fe016803e806b247c01a485980462162027c02d009d012604980488097024c0254049806e0122025c0370095023e490808e803300640474017802e023a00ac015011d00864d4802091ef264401048f5931a0082479c985004123c64be802091df26c401048eb93320082474c9ad0041238e4d28020917f262401048bd92f20082458c975004122ae4d080209153267401048a593020082447c9950041222e4b88020910b25bc0104085810a0082041c0830041011602280208087010c010403f807e008201ac0350041216648e8020810f021c01040418082008202ec85900b9003642c800c8fe321643f847c790b21f1a03dc8b100f51f3e47187ce8f5f238c3d747ab91c61eaa441c8e3111521ce471887290db238c436483391c620ca3e2c8e30f891e9e47b87a6903b23dc40e47e991ee1fa23e1c8f70f85206e484881a8fcf24243f3453b920e14ea414c907105120864838820900f23fc4034865921e35d2058c90f0161215648788aa90a3243c42847e392321f8a277c91909dd1f7648c87dc902f246445441e390ca078a0c7c865031d205643288548ffb21943fe4169917a05a23e9c8bd0fa5202e45e88a4899323a4264474d91ea1d32404c8f30e99201e477874c8fc723ac3a647e191e21d3232ac8bf0ca914ee447853a89df221427744c9910613220f1c81703c51f7640a81e2831f202c0c74169901205a23edc80702d102c63f080b08fa71f8c058407b8fba01ea3e7c7db00f501763e9805c8f9b1f3402e47af8f9e0172006c7af00191eae3d5800c8f4f1e9c0064deb8d4608143548a831bd310dc33b4de78c8a2cfa62fc6a718bd2cbe01c8b2e965300ec5944cd9866633623cfc0290f3d361e3218d86988f027c6234db386be36ca6f2c6c916c536ae1af8daa9b070d0c6c14bff864e2ffa59cc045167103ee01c80fa8557025c15541b3812a06ca0dbc095036d06d604a81b48197009c06540cd804e03320f8c02903e107d601481f483e700a40f940fd807203f207cc03901f1085601d8214842700ec1094455807a115222bc03d08ad10960158424884700ac2114049804a0122287c0990a1d143604c850c8097009402540c9804e03226bfc0a11afd33c62c88cf0985301146144c5180663142636c6bd18d931360198c4c88e70114239446d808a11b2238c04508e111be022846e887f00cc21f45278142149a290c0a10a41149605085248a47028429140e3805e038a072c02f01c9039e01780e6839b02740e641d3813a074a027c03f009d09661318258839f02740e742a5808a0a92089c0410225045602081148233010408c41178082045a08dc041023510ee019843a857b027c15e41d1813a0742116c043045911060198440887b00cc21e44438066110a104c0310411206636487648f3f190c326864f001a07cc3cf89071031378e0d8832f07952dc6026814491db243c4768b709bc307141fd4ddf8a0213d43a14ddd8e7a13dc3a24ddb809a12926ecc3251641375e3cc8d9891b723a446d4dd59b9a1d526e9c233094137460268146907723fc41d48d9921e23620b5c16b07e9373e21a867a9b9b243447d4dcb8a622a223eac7d500f533be2278cee884f122424583ff084d37262f383930ee1371e060839305d105960b282e88fa3017445887d09b8b14c42b04dc38e8e19926e0c1790c7136fe2e88a8a9b7b18d43a24dbb8e7a13543a14db997aa227a6c9c35b1b2536de3218a8e8f471e8c006486b91ee21aa6dac28b05120c32434c889121221a26d9c6d31b6316943b44daf809a)))) (q (q (ReplayFast.packedGroup 6 0x4e41f3819f01d2045c2b2814710160c841ae89031ef10f9e01780130022003c01881bf11623d4449882f907ce0bea09cc949001e00440098945126a00bc0188139037e22c42d58f511f2104e60338065001e067c08b813912ea0e841fa4f9980ca003c0ab87810ef23e341dd808b126a01a40e1819f1f32045c7cd8f9f8bea3e762cb8d6c9f3718f431d85a10272148c39883f89f3324e4163800f00260044447895d11de1e043bc8065006601a40188f99128a17d431e863b0b12161c47489410a461c5c39488ab0cf2192c35489550dde2cfa7c5c0130022003c44785310a563e2c47b4f998afe35b27cbc79300413e563f188f89f1b3e34009800f00221c7c0104f8b91ea3e2c6b64f9386420c9c4ba89309f2324c47c7c35105f13e3604780110026003c38e80209f1715fc4c84e538752394a7c4c3cf02be0f2225fc4bd097e33127c3cf87079605840ae8b689f0f059c0b18b689f0b163c2bb4f83870237527c0c22107660c727bfc1ef070e0b9a7bec0130022003c2e585e11aca23d27bdcbd50eda20ac432865b0a853de63aa88e89eef00b40188f729eeb068409e4d51805e00b40a38143034203a46a84f738576093a60fc79b183d3dc6032802f005a051c0a1810703a13dbe32386490f413db6033802d00623dae125824f052e0af27b4c35f0ec53a1e017802d1d0d3d9e15d80209d0b3a141754f659eae1d7a7b1c5951ad93d864058c8c9ebf1e5c01047fb8a5203143fd8cc69ebb051c0a1819103a12eb65d6861c9eb7192c6b34f59802600440078f578d9e00827aac42108322c4a7a9c7e312153d462948b1b998e2c6c63b4f4f8afe155268bc1ef1a2d3d361ab8f4b81be0bda7a4c06d00d61c227a3c37505f53d162b38d3f9a7e1a3a7a1c45108a62c0a7a0c3a5061e3cfe425874c9c5714ac7154f3d8a52031444c85469e77147c2524f39881211ca79bc531100d3cd62ff89a49e670c3c58ecb1d10853cc610286749e5f231441d86671e5b1d241734f2b832a0732794cee90cc923ae4ec8017002a23aa588c1ed16213c9e1c886fb0edd3c9632482c310c93c8e1c085d71e430ba45a78544831b06345804f1f861e0a441884f1d8a66111c2b34f1b844a0d241254f1981720b141744f1787160cbc41d88c505de0b9c06080b90e920b0c33386690df21bec20a8b129d1b1e647464bef8aaa155c0bd8bee968326a45a04f158d963c4e02684a29e23005c00c80409e1f072c0a34f0d805e00cc2ad4c338a2e30ca785c5791e1313f46144f07881e154a782c4391a353c0e04c80930916271a780c51d0c813bfe29585c29dfb02cc0714efb85721d0277cc0c519022cc41744ef783ba07ca77acccb0ea9232e0f488ca9de7242c40b85c09de3205448b4eef97562022776c1cb0c7531861978c609dd718343048e489dd32c8c3f04ee7813a0284771c6330c791a06771809d01421a043204ee58396162c66d4ee3813a028431f4ee1807a00e42b34edf80ba223276ec5c90b82053c0a585d5162519561ba83f4801b003432a4b078b0e2c1a76dc5e7070a1dc276cc26f0edd33ce679861e9daf33cc3114ed59d261e1a6f4c6c71bd13b4e3e187cc9da306c40654ecf8a56150a766c6510f4d3b2e2c085529d9316142aa490f8b4a243a763cbdb0f0d3b165ed82e89d8714cc2b04ec18f0e33cc30d4ebf8ba21e1a733c32f1ccd3af60a1814502e2074275dc0e91ca93ae629485609233169448c4eb78b1a2c1a75ac81711693ace2cc8e829d631fa40654e9b8bc23a6a3e7c5d30f9d3abe56c86451595204e1bb8de28f9f052c2e141b383661f3c4094eab9d561d520b2c2c102c93ab635887a49d57240c45d8e0882cb0dfc0b247b985820dfc3dc4e678582399a754c50908961222753c37b03620f2a752c41b09153a8e4dc80150032005c45e4ea197aa1e1a6dfc5e11b7d3a7e0ba81469d3b12e430d4e9b98d21e1a457c18d0bfe2c022f6c5ed0f5e22ba5dbcbb705d13a662ce87629d2f005c4744bff97fe24ca74ac75513553a4e48a88bb0c3938ce2f28e329d231b3454a4e8f814614d42b24e8d8d822e3a745c5090c4100060138025000204aa744c4370cf53a1e08481429d0b20f4601812a9d0710dc2a940ab8a6a02ac2b24e818862154a73fc7ff0f9139f629780bf0a8939ee59587e09cf316943b3c6bb0ecd39de366876689d713ac2b04e6f8faa39bc5804e758c8a2892739c41f090d39c635b87a49cdf1f2420b87a29cdb192432387a29cd714b429787a29cd3388c2348b3a9ccf0ddc1834e658fc623043334c318b1e30c2731c22908d6392220bc52d082e150a678c9bd136a33c44e84e61883e19b2705c58d1c15397e36089609cbb1ad44b04e5b8c8a2a8a72cc41f0a9138164a48e05125936c61ae8db09caf1b043b04307818a378c18382e89cab14a42b24e5386ee06a41e54e518a52201a727c2c106fe393606382e89c9706541fb4e49803200540214e478d5a19d2635cc6b0ea9391617585418e8e150433447f990f61fe25b0c0c516c231da721c4df095d3906296852f0f4138162c88e04963f14ac2e68b1e9c7f14e43d34e3d93be267c58b4ceb982230243348ceb05d538ee2c28e39821215da71bc6511c6b14dc4324e338a16186a718cc590a4138be08483189c5b1d4456e487190e2219a58cc5390a6e0534581489d913a) (q (ReplayFast.packedGroup 6 0xc8c0098011001e23bc49c8f9912ca16441af8f70826b04d40f5c069127a24d40098011001e3d9209ac935057e01a449e8323001e004400988ef0716055c49681eb11ee162c6a8860b097e03a409a830f1a96212c2e589050c761e347bc44bf8716162c017802d00260044007813f0f5a06844a2888f0796175c223c85d17aa318a0f5c157125a07ac2ae85a306be32420f5cf3d128a24d430c8157125a0afc034893d0646004c008800f11d23e4c2d08941097e1d5c47d88f9120a302458587bb1c9a3e5c0f583ab1b6a0f3c0da880f10221f0c2234f97857e0c8c1d680f7061d07ae034893d126a0c8c79e89450026004400788e902ae24b47c985a1097e1d5c47c8369128214a4493891f03d62c0422585610c06223a0f5c069127a24d419182bf1e7a25140098011001e23a40ab892d1f26168425f875711f6302472688f906d2240443d89410a52249c48f8023088e1efc3e187d5089615842b384e301ea120c20d84130f9a1e8c1c381eb05cd39361c48e4c888f1d5c47d882b002600440078447188b0e2c47744bf928200cc01886a30d563112223c75711f62404604887b05d20b9c05f8927123e008c22387a303d6012425f44478826111c02484869d4b0aa4105802d00621a8c1244bf98eaa2fe41e544bf8f9612fc7524f93802600440078f9311d13e2e7c5813e9f2701a449e893506461d5448287bb11f22c2c0ab892d005e00b40098011001e23bc1c58f8b027e06847b283ca9f1724d415f8069127a0c8c0098011001e03a41878f65874a22927afc8f906d2240443d844f18e2120c2fb85050c6d3cf60ab8f9d12593246017802d001e050c0a3819102350c1e35e876482af24d4183800f00260044034893d06460afc0ab88e911de32447c54e8b88321e9a648c38b1df10c1e034893d126a003c009801102ae23a44778c6317ae2bb20abc935057e01a449e832300260044007815712a223bc457830711e922be1c580c50bc20ba441d88619222318a183c93500d224f418383ad0756003c008801311de0e2c0ab8951064635b425a85991292250443089111c0a318a2ffc5ff1d15218607982bf124e247c011883b108a20e478c82e706223c740eb87a3115e2c0422589a4860f01a449e800f0022004c477838b02ae25440d88935057e0c8c18383cb11ea217c25a8845164225223fdcc0310c1055e49a8f5f129203cc15f8069127a0c8c0098011001e23bc1c581570b2a167c4a28941018a14a479e82e9106e20f41b48c031921055e034893d001e004400988ef071624d47af8949057e0c8c019802f0ff6172c0ab8899818a226463c47fb80d224f41c589351ebe252407982bf064600cc017855b128a03143fd82e90bee20f4601812903421e3431d4f5f8b12004c008800f1ebe004c008800f1ec9325e0958c970621397e01980311cbe19da4c0c981004139de3cc8e769f1f3ddc0104f7d9d8a1dba4c0c6cf1eed25764aa80130022003c4ae86ef13013d8e2e587709e1f02940a84e059efa25424c8c359022d25c63aa88539996159a312c03300621892331c8090e9a21945d5882711f6151c17586630ead18c623084a08c4b1b1433d44b58b0635b21f3c6431acd0f960098011001e16242d1859f129222c44a0841f1e790f4e1a682f882af155c47a4117805e00b4787406980d21e1408b4139864e3a6a08bc00f0022004c7cb893500260044007811700d2055c4748f930bee019c01780311272097444782c707a624c417c82fb069e0f9445881390c1e182c308808f12920a9c29880f3198e082c4b84139801e004400988ef12a22644490813912890f4e49c893500260044007806902ae23a47c988ef1f1e019c03282d1074224e40078011002623bc1c08935058e01a40ab88e91f2617dc307860b0c22023c4a483d3128a1fec49681cb07ee0acc01043d3806600bc2ac86251ad9055e0078011002623bc2fb878f07ce22f449c82bf070238140ab860b1cba252445887fb1ec623d20abc00f0026004444783e7117a23bc4c889450b5624b41ae8f570ec101a608b89350026004400788ef0022003c00983d3117a214c4a88069064e0c944b28e5d125901a6429895102ae1e241dc83bb011e24e41d18011001e004c1e988bd00ca01a425a888f0c6224b40e58f9f00260044007863d0a2e0082318c2bf0c6216ac4a24631806600bc2ac8d6d0afe2524318853101e6140c18784451ec33d8442445ab8a5616aa72ec35d1685214e0ab8011001e004c1e988bd1c0a3df44294e0586420c9c4b28f590ec1214e30c81570f1224e41d18011001e004c1e988bd057e3e644b2895d111e26444a2852b0702249c48f80130022008c0078f23018a24b4702835d0bf21d8c3b088530b4a397441c894118e222aa7ccc6191f1f31a47c74f9181ee15927c7c951002600440078e9b0f0e3e2e47a8d658b9635921e9c02f00620be417d8f8b07a61e227c6cccb198d215e47c8b0b06210e563d7885707293e2e017803105f20fa417d4779809604aa0abc0130022003c7cb41179f163e341dd893500ca004c008800f0ef21e04477893902ae223c1638f9912a226444908945022e157409c89651c0a0f9c45e83250b57031479143e7805e00c47c74139805e00c47c987551d3623ec4988bd50f660bea08bc00f0022004c4a28951126a00bc01689490bf2) (ReplayFast.packedGroup 6 0x22f47bb852d8b3a35b2179c2f312222fec29689651f16397c19080130022003c2d38cab0da622ac7ac89409cbf3db472f4f759eea01a27c5c011001e004c19082f312222fec296896512ea22f47bbc8b1065e26044794f758b223a1a72fc32100d20194017802d1cbe019c0168031048a092c367866c9eb304d44aa86a70c8601a418c831701d2042410589490a52113c7a24f3d8f1e1d8278dc5e11989397e18a813d0286064c2d181d085e70bcc4b280130022003c7ac802106423ddc72f893c8b4f0c843b0878b0b4d3b960098011001e3a962fc888e9cbf004c008800f12ea1d8445e879712a23cf44774cab80d200b401889358d7a3c6a179c52d05e623ea296c321026a2554034802d006232b44ac82251956092a179c321005e00c41798e5f12790bce29689511d4a24b449a83210022003c0098031005e0bcc45e882b1eda3b943a582d70a8a17844774f6d876e01a27a3c3b71b213b9609a895500d2004c008800f1b220c6445581090c8625242948864926b0dd40098011001e24d44774ea5864200bc0098011001e00c4199893105e623bc1ba89358bc21dc2296c8f906d21d3c29e8321005e004c008800f0062258449a88ab1d4a23cc29688b106663462752c321005e00c472fc3311a330be449843cd80d200bc01683a3062a3dd41e64935864201a401680310d72089412547c58a52159a296c069005a3b9408b85a10a5919b614c82bc8c4b073431f4135826a397c4b245a78f1e3db2148cbd510b904d60098011001e04d44798291004115062e5876c8a5b25144a0802f005a25242d685a70a52113c0e584bf9a32159a148c06906821b147bb41358022003c0098291117a0cc409a429180d200bc018821586760be209ac013001e00440178031026a0dd417d8c45117904d6009800f002204d43768625004107ae1488289079104d60098011001e07aa034c02f002600440078031026a24c425f87c511d22584034895505f60dd431286ed03d73754477411f99a6159a034c0130022003c3e288e912c207ac49a84bf026a24c4034893d005a00c43aa88f9120a2c2c3dd8f4707920f2c1548215117e047c4a486d10a5a093c10583531d49047e08f8069127a004c008800f0b1e161c45881b112a114be165852f10c914b601680310da2092210ac4bf00d224f40f580130022003c3e288e90eaa24143dd8f47079223ec60886ab0a823e4c1448f8b0a5a1074336866503ae190c10a82ab172220c27c5c0130022003c3e288e91e8e15047c9820b0d5612fc034893d03d61d5448287bb07920aa447d8c1112c200b40188267168a256435c82488a5b12fc034893d03d6004c008800f0f8a23a43aa89050f763d1c1e48f9305120f2c49380230a5a05843e5882f055515060098011001e1f1447486ab00d224f425f81eb126a1d5448287bb1e8e0f2c1e488f9161623ec6088135124e247c011826b0a82058426387cd103a3e2c186874905960b243d384151f2f07c43344f8b924e15042638023097e01a449e81eb0026004400787c511d21d5448287bb1e8e0f2413583cb02c23e2a2a0c4bf00d224f40f580130022003c3e288e90eaa24143dd8f47079209ac29686f911dd14b60098011001e1f144748f471f2601a449e84bf03d61d5448287bb07960f24296854111e93e4e49a80130022003c3e288e9097e1d5447c8b0b03d637cc4524541924e008c2a08f8b8f9620bc14482aa8a83047c034893d035e06ac4a88597125914b60098011001e1f1447486ab00d224f425f81eb126a1d5448287bb1e8e0f2c47c8b0b11f620ac6088927123e008c20f85490a8605743a5852f0a5a15043e6830d03ae1e9a7a3c135126200bc0188f469f0f188c271850c9ecb104c5894ea981e63952641c1a11905047e49a800f0022004c08f82c711493a9645880f30625047e0098011001e047c49a80691eca24f208fc11f097f04d4498832112e9047e09a8931005e00c408f884b120a1d5425f8964823f004c008800f023e217c5fd87c511d204d4498802f00620be4752835312593a960348cd5127936d62eb8770823f047c3e28964823f24d4187830d01d204d44988069127a00bc01680130022003c01882fb06ea0f2c1e481a11d4a04fc3ac88b111f6047c4158d6d128a23bc00780130022223c648c52b0bae15123e2c135126200bc01884bf86aa0be209ac0130022003c09a88a483c30e1c173815784ce0f2209ac935097e252409a895102ae24b415f8069127a0c8c493891f0026004400783a506ee078447a8c910b3a166c47489410eaa2fe447d890111f224140d781a9181221ec58587bb05d237cc18783c901463a946da80cb0fca1fac3ea87c500923aa2648c00f002600440f08d6d11e9078625f8157125a07846488f8706be25927c3c069127a0ddc49a83a502ae24b4191802f005a1d545fc88f903422c2c7c541e1826a25440098011001e07847c9884283c3055c49684bf129201a449e813512a23e5c61289650b4a250449a83a5057e0c8c0098011001e37cc18780f511de14a41bb8927123e008c2f087871222242c48b88951076201c5c687bb1f0e33146b081e106d6106c209826516253e5e09a89510026004400788fb1f272f5447785e10f0d3dc62c285569e7b17846314d518d721a62408ced3009112fe034813512a2055c4968935127a))) (q (ReplayFast.packedGroup 6 0x17e461189510986108c43787c7009525461ff8ec2801f003c5a04945801e3baa49ec00f1e2124e60078bee9263003c731492d801e3922042c00f0109020e00780828083003c0204087801e021a021c00f0085249e007898c808b003c022491d801e2472181c00f0605247e0078d84917b003c59e4071801e01c215ec27905791de615482488eef319c42f469f864e0afc6c6875289c70d346a4418d89c606322d3c35505ed13a61c58776896b108420c8b10870f159c274856485e71594641812880d30edc032c341063900ce079812880631b34018402f97be151a016c6cf0ed1008e3678b5080273b1c5a5400f80d2019400783471259003e0328069001e0cec49840118df60e343b7400f801e004c00884b512b20bcc1c3802d1222003c0098011004623d4019802f127215621e6c7290c790e1e5fd8cab1ef104d635c8c0a805b004c008800f00ca00b4034402380ca01a40098011001e008c016c34111e5008e062813512aa0bcc0118387181223ec01640318b3e1d7a011c4b512b20194179806900260044007834911d200b447d89031806008a016c0130022003c0348065069223a417987548047031409a8955124e00cc01680130022008c007882b18120f341758e4d03da00c4210841f08321f2c45f87790f821afc47b804b08c604bc25181b10b0e2542018c82b182201a4112813512aa00cc01680130022003c018854713221d1c294866518ea23dc35188bf08c6092425089610e621a7a25ac00f002600440348065067622f425a893d069223a41a388b10b4e251409a895505e632b447d882b1206300c60480c5070e0f346228ef8879b031409a8955124e008c3a585470842107c20c83cd0f7e1f2402581ab025d1de6493891f00461f243e587a10f8203b43bc4387870e07bc1774949889e250629885f90ac1169e00780130022019403484b5127a04d44aa834911d232b447d8bd5067622f46b285a69273004c008800f0b96169a447c0f1111d063e0a683a9031d223e3028e54896b01941a08068882f044418f43e58582229208bc39301820bba047c1c307f1019604784170022003c009806500cf1b440104065826a25544a08065128a107c17984b50d46004c008800f127223a43ac88fb182225744774065896a023c0348117076e35b42bf83e512ea01a403283190222073c0348067062d0f961f28068822f023c034811701d22f1208bc08f12ca045c4a880130022003c49c88e912920bcc25a86a30eb223e41b486d5111d045e2cb811692cb003c25a808f00d225944c08115062a06444ba808f00cf019c03283a104760fc24c0c08f178a01a249cc939011d2596034800f062e0c6c1da81149273004c008800f130112d60478417802600440078f8e87cb161474343cd923e008c16282c30f41023e0098011001e023c01042e38a0a1282047c939127a0044007801312ea22f41bb82c107ca23a425a894505e601a417188bf079a105c4b28319062e23ec60482e9018a0884047892c882f24e449e8011001e004c4ba88bd06ee105c1f288e905e600b401883a30eaa24143dd824f05520f221e6c4170026004400783e511d212d44a282f3006600b428a84a1088a117c2308949115614a43aa8ccb1d490b8e20b80130022003c1f288e9096a251449e82f3026a2554034802d00621aac20f875911f6241460887bb0496089412788ab0552190c63a8b4703da07bc4c880c505c624b41e68f589d4b0bcc09a895500d2159c6c380e91141381628b873a9a3306c40944417805e00c420b8d18811f0414047441785e6004c008800f07ca23a43518759120221ec47d882b182204d44aa84b5128a24f448f802312c21b4435c89411156107c3218665168e09bc0f68991017e03140638e050982131c20b848b0f421efc0244e05924e247c01187cb0f921f043d080490892121a4c8cc091056249c48f80230a8e15243a58e41098e39343e443e58026004400788ef05e624f425a894513222544008800f002625d445e838b026a25543c6893905820f947ab876893230044007801312ea22f409a8955096a251430c8e05125a3dd44c885a51292250420f88ef0bc2331444a89111dc93816008800f002625d445e8069096a251449e82f3018a06c4702831901d204a43fa882b11de14b62f0852c9c0b0e8c733893893230194017802d1eb914b6457874b18ed12d6009800f0022264429688b112ea22f449e8e5f11de254425a8949002600440078e051d4a3b963c388a49d4b06c448a88bb1dca187272fc5951aaf1e343b149918026003c008893d11de004c008800f11d20bcc3aa88fb17aa0044007801312ea22f46b28c6292cb04d44aa8069195a36444ac46d58a6217e42b245a798c623ba179c0130022003c19082f311ea169c4748975117a1b54198893c8dab004c008800f12ca1b544554965864201a47b68d908dab004c008800f05e623d42d388e9064225d445e8333125a04d44aa802d00621a943218cad1202240c59588bb12ca166c2c286d51282252415d844f1aae09124b2c00f0026004417988f50b4e23a41908975117a0ccc496896512a201a4017802d028e3a1c78681a11292172c752861c8dab004c008800f11d204d44aa86430d4a19f401680310b3616144a086d51292113c6ab824a92cb165c4c845a78642004c008800f12ea) (q (ReplayFast.packedGroup 6 0x195c5f5409181221a8c645409193da27c40488f9e9f4b0dd46e640919a7a02444da83530ea223ec5ea8091136a018c4ec876f0eda0dd42f08f4b13993e7e4f88d3d00fe01f40408ea31f3e27141c58dcd9b9a1d427cfc091136a0d64030c09f013a018402f83a107f5370e4158c111b853cd610e83169c2f006c0734cb3874a32ca683c3530b36037c6e84c8b988e27a2048c9f11a7a018c4ec80911646244c44940919916278432189e913e20244683878b13da1a9469e8c1a9a0f27c469e8e17188d25562298f348f6b0f2c1e8828b05550246048863313e227943778f9f13d2322c4f086430cae028404d80810f6a27247e28955188e1a8c7d2866492ab27c437789e919162784321878b0f2627b44e286a50ea2199447d89551a0d1ed64f889e50dde195c7cf8c8b13c2190c3538665081e1ed27d2c40f1f4a127a7cfc9cd13d2322c4f0864313e23f043c58d3d188e1a8c3668f9f0cc9311e32b8c469f83273403189d90bc2322c4f089ed195a23ec5ea8fc092ab0cd4207806313b2172c2f089cd1d9625544e84fc78036079448f4dc39b86150a7e2c42b0f693f0e15f83109917322c4f447b58aa61ed42ac4fc19ab227927dfcc850d313ef632481d70ccd3eee1db8c54985f1c5c6174d4d857e027c04e809b0d3e0bac1ba80b707e2353409e4dd9857e37627dcc01d01c53ede2ce86cf0ec93ed641a82aa84d709ac13883d09f33131c260862284d30f3c1e5826905553e3e1a383189eaf190c3454d09865e14b2639c6ef0c8a326c333898d86ea07a417a46818ba235621ecc24f049a0794104416182c20f2a031cc7313d20f644e686810afe274403e807f0102275429880a1013a18cc31e859513da164c4e485f7013e01840318d090ea223e41b48c7113c21c5c3a0898d0e853426050809f1a113b8e1ba83211ba9350604f809b00fe01f404087510eaa1a8c35486ab064227844ee8c5d049e26f410283271d4533f62948d2899930e3c637c5eb0ee126e62f4841b0a85249604e809b00be051c0a280b301cd22ce1a5876487b331cc1ec48418c1618e21ecc9e90142027c030806310820f644f087170d5a24921ecc84118de0f6434085a113923d5c45989b898df3e3c4f849b9813e02843a086ed0a52317c36289dc91670f6434085a113923d5c22788410d46168c4f685290142027404d870d19fa350434485f7119a234c595863d1056202c48085cb0ace1d5c2a280e9064202dc09e48419eae0f6434085a313da16844e485290142027c04e87430e1a1c5c67e89e1089e1aa46a085f71dc50f6663989b511660f644f68cd518de1d521eccc730d020f6429489b513e2028404e807f00fa0204319859f0c7a27242fb8f8f13aa332444f8c71198e27844de8841122222542a18c79083e26e44ee833f1dcf1abc3b0484190823e62664c52910562f542a285431b6a1db4207841f06ea1bb44ee86730eba3322459cc73116617dc7734fb39ef61092459c8f906d223ec1ec8529136a331c2b289bd01d22f5441589b507b227c47c78c791372208c7cc46078f6222cc3034fb1818a0bba7acc3411b2113ae27684ea9a6307fc17d43d993a20f644f68d311eb13eae6168c9087b326d41ec89dd1f560cd44e287951ead3eae4e8860b0c6627444f880a1013a01fc03e80810c72161c4e486ab083e1d6447d882b13aa25362eb8ece87b326d41ec8fab00fa01fc040894d13aa27c429585d70eaa31ac47d80c5105626e42a1840f1f5f081433c43d99eae0dd44e889f10a7a01fc03e808107b21d5447d8bd51b6a27524a6c9b50dda3ebc1ba8fb087b326d41908333066a0cb44dc89c5137a08141ec894d123d3ec64f8809f013601fc03e808113aa36d46ea891106420ccc5fd89b910c71d4410288629f5f1bb44f8807f00fa02047d589d50bae340a7d6c37b0edd3eae4da832106660d944dc4af58d662bd27d4c2f90166247a7d3c26b079108fe18f823f06312cce3a88b330cd13e9676584729f4706941e54fa18dde199a7cfc41f13913e765d0875489c7027c04e809b00fe0c8409e8101137a08b41958327138a138c4dc4f9b9a721db27ccc9c517ce270276fcedf0a193e4e444850c9f1f01fc03e80810bae27527c5c29107953de62f08f77883e19947bacb2312261db27b6c0b7025d3d662c486809eaf27443058ee69e7321944218b209e230e2c6ea4f0d813e026c112834704992dfe3588b7e9dd7103c3394ee5828e0514059811a97e7103c5f9876c9d8f1bb439f4ec381be1552752c21f04913a1e334874905d5398e2528f39094d392619c82f69c7f0dec5164d8d85761cf24c6c6b3131936163678cfe9af700740724d6585f20bd40bb8d649adb0be417a86750cee05dc26c8d65850201c26a4c6bd0fad32ae2c18552994b136c0bd8070990714dc71f4c678a562bea628c51f0b2618da622c57f0ae92fbe35c8bdf84461a625e2c6f919492d06719861b0c3a14240af8b16967b117434e4b15937a005c00a801911e12c4615d8744932329cc52e8d7b1489263635c870a9303147c3ce864092eb017446e86fc92cb197479648b1936a005c00c801511610f9e15f83e692c30afc191830c92bb06bc2f1861c8937126c6284959883e2c524aac40f0eaa240c60188f906d215740d8811d0a7a18643a7807f00fa02042ac8553016e16bc097847513aa) (ReplayFast.packedGroup 6 0x14a407980c5064a2c8442188491056300c40585450b960bca58ecb1d1641322e02f8017003200544774c8588e631b625184a509a21102624c299049930de0cc82a4984f1b3c5204bef809a093a5dcc04d04992dfe151807e969f04442bb49f1945e22bc4fa407f80be01fa202c7470809273635389cc93db1a9c64549c58a5627124f4c3331df126f635789bc93bb1bcc68b49d98a563b724e6c6431eed12d601484b4939300f47a149c585823c8a2d5c2c10b5506ce04a81b2937b3ab473449b592ae38f247ec33511f922be19788ae925b1bfc7824407880e37f248ec71b17dd063604c818c91570d047c044e9894613cc25342ef80be005c00a80191155027e02f8017002a0064479409b986e024602f80150032005c48e408180be309a03fc017125901f65ec875880bf027c4e4809113ba34d402f89f080c71ff444d405f89d2020403f807d01363a8c04889dd00c6276402f838b0dda27a433a89cd03d2178417789bd00061502177c05f0dda27a44e6809113ba19d40f482ef136a018c4ec85e1010201fc03e809b1d4613a44e28c7f13d9271604f89c901222774296c34b121d0bbe274808100fe01f404d8ea30716018c4ec832f018a0bbc5a7852c89d313a44e24b37881e19ea4f4c09f139202445b789dc813702444ee809f139234d404d49e5858e0c424f0c339076e0c5a04dc09113ba026c79849d1858e23b24e0c375016e0bda492c01b03fe247a431c38b0a830c8c676409f813e27b44f4809b0f1615023dbc0b70a91027e04f875111f62f5403189d909d227144f8807f00fa02044ea89c1014317445f3409f93d2026c050809f0d461aa4624873e8ef706a4647454181222774050809f1a2513a64f8809113ba028404f805f0dda27a43c986c50e8912fe084833d0635027600d80e281371bb402f89f080c31b045ba405f80be1edc4888bfb19f21504030405f80c62764030805f139a17843b683210122277404f809b12222fec2a0886313d9018602f89cd00c627642f0809d013601fc03e80811d461dec19089d100c2271419184e9065e26f448889b519e231b444a8839124a16942948b6913c2272405b844f097d018603089d18642020403f807d1d46017c4e6806313b21784050809d013627b41998331136a271449289e516fe244444a883917f635044e4858f13a214a45b48cc5016e103c09e8d5d094127964e6806313b227b42f086a30ea223ec5ea87871381222e44a89110ed91ede02f89cd00c632723bdc9c10ef627b4040807f00fa3a8c02f89cd00c627642f0809d01360e0416087751222225441d82e9016e03144da87b70a5227442c8835f028d1ede5a581e900c627642f0809113ba150c20786c90ced1dee02f89cd00c627642f08d028c670e047be44e3818a0c9417440618a821e3c1ad806080bf02444ee84e313da18cc02f8d6913a22cdc4f08d371392113c040807f00fa1504751806313b201fc03e808113aa270444589e480bf018c4ec809113ba138c4f68d3713921edc040807f00fa150475186c90c662cdc4f0805f01c61dec4e889d513822794227888b8a6217e41608f5a8f6f02444ee874f8d9234f22a0c09113ba1b2404f809b0f6d138e03189d900fe01f4040874f1d46138c4da8c8111f62f5464244e38a822cdc04889dd177207e444580d309c634b404889dd0a822ee40fc888b166e034c27181e9010201fc03e874f1d46278404e809b028e04f42cd81010eaa27244de88fb11f21aa46618c09161635344e24bb997720c84696c359138a330e634808100fe01f43a78cc2977302444ee809f01362ee41274cfb81be224e1a982f88e9f02444ee806313b21d3c59b89e11a661d4447d8bd5112532163b685d113a91d3e04889dd040a1d3c2a782f91dc60bea3a7c0910e9e27722a0c09113ba017c00e84310a8218cc2a985590b0a038c3a7c205177219da2a0c09113ba10c43a780630a82154c2ac8c85040a037c33b86cb0b5d321604889dd086215042ac8553003a2cdc4f0807f00fa017c0408ea301c6166c4e486a90ea223ec5ea8b7e97731b144f44b7f9ef227022a0c09113ba10c459b8b7f0d9619dc69d859b136a34b42a08f9f12212dfe2e58b3713c227243548d20966f02444ee8b7f190a00742188b4d166e33ec319806313da020403f807d012227745a68ea30d6619dc0f485530ab216bc05b8f0d177226f267dc05f0c66154c2ac858501c52cde3198cab166d32165bf809113ba1acc0408cfb08da321267dcea5111602444ee86b30c661dec4f68cfb190b321434b477b9c1e1dec5d44cfb9f7e1a5411289bd012227743598cfb0eaa23ec5ea89e900c62764050809f0e861e4c4e2876d1f5a23fa7dfc09113ba1acc7df4ea581222774359809f013607e47524f9f97f632023dbc2050f6d3de61c0876e97730c9c5dc4b378122277404086331ef21564218888b08da2cda7bcc09113ba017c7bc859d0a9e2d340714f7981222774359805f17321f5c1af80e29c1f35a405982869a7b167463dc35f0ec92dfe04889dd0d6601fc03e80811a6e2dfc21b89ed0b3619dc5a689b503d23a8c63d8c8111f630245a589c099872c247514c478f1e383a048c0911986311a645c6431ef1311e04889e90d9e311a5f5c59b0aa902464f489f11a7a27b45f580910f2627143a888fb17aa3eb44e04beb93da))))) (q (q (q (ReplayFast.packedGroup 6 0x420636d836a899b0b04840440b899a102c21d50eda03a0bea495cfa906350006000892aa1d70b041bb836ca1d302341e050e78aea344c0878465008943963228a56a1c710242364ae986a60bda572cae514860c8c5384ae595ca2ba224cc49909a2110a248c06d00de0e7a21fc491081210fa2b6c56d08d943864bc8ade93d3296c52589e913ed437e3ce8740a1bb0efc1de80168d0f0b0434350db805e1d4286cc143028a05c407350d78c961a2a86ac529153a2a9c51a81391435434e54a852915494346549864b1521433e19c82f4a19b29342948a4aa187430c54750cb869e3d2a803c355200d43262b08e299c522b42863ccd1158e192c56250c58bc22afa861c5e11571430617a82fb06a6039285fc645166542f62f08a66a177134421d50b996520c3285bcad50bae2aba241c44f0a52120c43e8808a16b01b403783a0a1671e7479150b18d4a3d5c5d08752875f0ebc1d88b00a15f08141a682fca15b0ccc60c50ab8e221a2a780c79d1e0142a615783b307f1429e15d86b904992ede2ac80b7176d4296362873aa14733142a1852b1535428621484a1213f132c206509d83ee3a9284dc4d7203930e628f8c38a107164c8415099859e1f8a84bc6b30d2d42560fc8b3aa1271614761509184020bf2847c5750aee11ac0838d12902306bc0d88810a11b037c7b8508b8d661a62708c14b1c21421630a9084a113353c5c086150c26344a843c1311fad4216309807ea1071ac47e750438f12417418f90431261024630a86130f0a1e041138090a0a72afc2e88ab2844f08ac18f90530ae6089a350c3150d4142061c08f7920ff3bc41b6507d8212162c2bb507b8ffe054283cc5811f3d41de110831ea0eb0ef41df801881c7155c4b480e29bdb37b4839c221063941c62ac81330aa541be1a39064a0db1afc7fc506b97ae3eb2834d05b20a60ef43c1903d0d41419e1578244a043006423290209ff31c847fc4b57844a2d5a832c3bf20c7041418e4d518e2e3542830c0c5148e2714539505f88d2011282ec1112049414e82d831f1f9a40948298040a0b70efc20b50598826276282bc38b07954156359869ca0a711a43505051844a0d0435c904f986e3d62826c10f0af9412e689831aa0931c6438d8d12a08f20743e6504597ae36d2821c61502221a542be50418e2e1e4c3c4503f8676364281ec46908d60054022503b82e6073247bc019002a005c47b503986762ef281bc015002e008281ac57d08d60242498c22b126215f2819c71d16fd40c61cc81ce97a30dec7538bd110b924f638f871d12792ed619d8bb4a05f01c421c8552a05b2f546d4502b89e611b2814c5971faa1552813cbd717cd409639087231a25408e1038d650cf140866f6857c90a714a44298750a03f175c2e3501d87320e5c038501b8a56173463550198da616641a48764a02f0cec6b25015a02627e419589f4a0270cd41968a2e9e57282419a8a6c8c8319047958636a02316643668d5aa01f08947dd500d877a08ac18b500b83820efc082819e96270dcc1b782cd059e0e141c18b12a01307e433b500783ee0bd2712c6991c4a1a72802c2bf11d9400e358809aa00312a458b4fa784e23e9a0abc26d02ad2fae0698bea994b2b042e68ab480bf017c6524d6580be35926b6c05f1ad9251602f8944927b017c49e493980be24e2498c05f1261005e02f8016802b017c00a401980be00626f6c05f1bd90c0e02f83029673017c59c48bd80be22f2027c05f009d0a9602f82a480e3017c0384fff9f2a1d527fec6a503de2d1413882e69ff71adc38c8ff988c21a6a7fbc05f00fe005400c8017008a1a6a7fac717185e1a5c23080809fe7190c352866499af0d1c66b4ff185f207dc020400f81be003a7d0c6451f413fbe13e82089fdb0d1c7174feb865e3c6274bc05f00323a5a474c05f11d218543098014939b1bbc4e648e980be185430980171bda23a27f4c05f040a35b27f3c74906213f9631d863f09a6148a7f1c7971801003e02f8f4b05f2003c7f0c27d1fbf05ec1cf429185223eb27eec34f05ed3f6e2f08d588e4f15d42be858f02250f3639383cc986f017c18d869d186e1a627ecc5771faf02cc0894441803a006c220806f04113f5602f85ef0be201c27e9c05f002e005400c88a49fa31f9c3f64fcf80be10dc74186730cee25a426d827f00e100b61ad879900592d5e35f8b569f9b043c18f499983f226627e5c01d02293f260988fc582e207327e0c6ad0d313efe2eb876c9f3f117c2ba4f898da22ee27c0c32d14213dde1548f889eb70dec6da4d77858e35da7a1c20f03e13c8e0e5863e9e1f171c2e081891e1d3c363688744855b0ab43a04f0587760ee47514ef9858e2bea086c10d01053b8e488889519893b7637685050e753ab6291863698ab088462a40af815e0542752c21f049539a62c485749c7b08ac34c4e0f89fa02026fec35b1ced35762948c5e9a9b1b342cf849c9a830b1c69a4d3b94260b1c5084d378bf2186a64fc323193d34d67a9876c9a6706641e04d2d942a28444f98a131a2f0ca41d28ea69a27017c00a893c9a072a445118abb14d634245034cf99b7e2a342eb8aaa99e3040c073814699db1e2c56f4cc3820e15da64ec1b1175a31da5dac221062d074e0e881d302e22ed25d2c5291ace1d34229845110962e92647c3bb14e60ddc52e42f3857e) (q (ReplayFast.packedGroup 6 0xddc8e2883718c1369e6d38a88964f4914102824f04960abc11647b38f662c9a923c2052265328e29a8ca2a48b07fc6b6524389ae19ca58ec0c5064a2c72920c20506aa35b2459c5a3116548fe2d1923d86be1da291dd237065227ca449c2051125243e1af890ea473216c65044838a52190c2414e7b867e1d82650c2c7065232826dec2bb049a093c0f28fef04120fec13f8dbc890739ec241523786460c944fc4edd922e1eec68b4d4b915e27da591c6a722a11f860748d4a890714a432187e11646107c353916f090619943868edca46b164463d4b278e962c9c17b5233a29230b468452318c86107c916522f89b6134c3a25227a44e2b42916ceef0a85242648489608ad318042b4522b97aa1dd2914c90b0ee9489e5528a95159235745415225854208b28fdd1fb141d488e1a88d52a3db00548f65221858e28ba64ac1e91929384e2d18e12a43f202c404521d83ca010a90dc19924330074089521784ee09f41fb4bbb97762da2733c3a51ccd12d606384b49e6703d405f8f32a42b0ee41dd8e96a0ff0b1c1bd8fad074a41fa728ce51154d484e1028214a42329b41958a3ea1d3022c874520f9d46027c6448fd2a41b28cc5088c7713e9468e26191a2a4170cc45375209813e0e9458a520794de0ddc51344fb89fe13ec20680868e4b022c0448724a40b4454082823ea407064c0cc8144a1eb0d3487a520187720eec64551ff856a0fc281bc019206d47f652c8fad14dd43ce48890f2a3f72a645548c79145547e638f91f787721e228fac5350c022ca28f9c2c710c947c638f8d12a3df277c8dd89c6a3db005c00c88a8a3d347a453e51eb8d1e0c243f151e9958a2a3c8af8a9ea3cf29545268a49219a31c28a9c08b011a1c741e08788a18734b489c90c322a61bbc7d68a611fb6299a8f2c1c90c79478e1ac83f8a3c343e43b742a787720a9a8efc8a517ce23ca8eec1030081476e5338be714a112d605f84b4836b06040da4e4d8e9639328ecc643168a12d433251d78e9615128eac27d04f209128e9ca6b0662288a84dd08d2392426c86550678436419a8e8c327118505c60b8817305ed473e4fb89f917ce283a8e6c0a9019531561d98c54a397332c3a851c98b363b0a84cce4121321e828e3c445175d054e00382cd03b20dac1b883a902a5392e0ce8e4aa38b0b043f148eb803223aa722cc111812391443251c3869a080412242dd85ba436a8e0ca4d0582286a8dfca510582287a8dec099012a188a8ddc0990126273c2278488a373113c4d251b785ba151a8dac3a323670aec1a6879d203a0fca57ec9dd15fa3c9a64cc5490a86031c64c51b1944a0e0452b51af8eda3de489c50c183ee43028d6c35903960fea8d5c0d1112546a652a8be714d5469e3ce81c3042d32fe02e87cb111a2c042868cbea34b025404b83ce9f33240c45d88fb182206c47cc8623097a3fca8d1c4c70cc9058648287bb11f62f541c781610ee1468601e803b0d1d31be1c98c6ea33f108437c8664a33b1a8c60b4c7398222f54639519b8f3a072c61c51998a3e161c31b5197857e21928cac0e90259464e22d8044a04701bc8115191a02e12448994b31966232228c7c0d90ab146360808040a317036c17e51898c9a1a22592cc0917aa3de45a586ed1649461e50b83271461461650c8327146546063d8888d2301460e1c082c106d546062438489097a143a8bfcdb918c50a9e38f82b3054d45f6543844f155111c6238840ca2f71c743a051798e3a1e2274bc0151d2d45de2c590b2a2eb154c2ac80df0b5d45ce538838b145145c66c19114a2df190c1b05117a22e29728b6c64b0d1d45ae02280410af50ab638f82aca2d328e42f08a32a2a7454c55e516786760bda8b2c2bb06820fc28b1c0f31f85458675489f8a2bf14a4638515d89ea14043a0515b944e2a9454a90c514823d4450550f78e3e1e4c87b5159857e29028abd12d1469455653486ef14d9454e2f08a92a2a3261457e8c9aa18b2a548628adea29f2f548a3514d8d462f628a5d0270ea145263b890f91426318c523416da1f205b4509514794b22f9c53751458b2e3b0a8a1c577228313f4237513f864e289a89ec0b7025144ee1998a0aa273297452885e1149544de31783f6a26b037481440658082010c032513386760bd2898c279074144be5508cc7140d38a65528a0b148238a4646416d8716291a0b5c16d02d544b65188c71147944ae1638d66a2532a445448c7114e9449e06290da93d327a450941f1a08e07c2892ca6f074a290288ed11d1465448e7ca8750a2430b1c521511f8166010288ec3a514c10bee193833313e909d610082f483f73de450f41e783f6079c13a82faa2370e041b8511995522b546388a86a22f0e945224d3b988634ea88acd130631444e51d8a3f134225f287bc2b30e8134b687b87711ab2360214ecd2d143d0a6614e82990505444651d83271441443e36286d10879396e72d8a9ea21b2aa45158a451bb2283a24dc54b09352f665ec8750a2172a642948aa881cb0bec17a833d01c943fe0bc90fea213293407989f6a20f40748575105a03a0bd21efc3dd07be18fa881c8fb17aa4406513878714b143fe0bd82faa1fb2eec6624f238f2a3c8a179c2f3141d43ee19e82f8a1f30e041bd8a14a1ef294c5f38a68a1eb407417b50f38eda2b7a878c32b0ea543be51d832d1409) (ReplayFast.packedGroup 6 0x7941165359a45a1bb49ac4d21a1c22b8c690535b946a0c9c50d513fa27e29029a8c7cd0f921e9c9a880f51e3d4a5e0689212a0eb0efc83a8015252d4cc6536864b26614d662079357840a19ea945c35325154d5657a822526a641bc59c5353844a422a597c105165d1f1601e80390f8a263a836c22520d94d463ea87a101ea0e1a9a7ca57074a28fa9a6c41f21b54d2e56e934995921aac5415347950a107c5654b05951a2c1455c5341803a4d029a2ca9114c228cc54786a521e14d0e5288a39074a299a9a0c45b0e4d4cfe026928aa67b2f545f38a6d13a228ba99dc32b14d13e4645e820300e118063008f90a6731abc969533786163a8a6b1c0391ac54cd67d68a4aa6670fcc1fc901d050205cc1d05331948e471450a532f95761aa453d532da61a29fc995c6ab15894ca66498a0ca64f19146495325954e44ac52153238c8a471297dc6bf25f5434e5418d7321a546568ca8ad0a2bf2aec5468a7b22be2a72990c6a50492093c10583210d164c7e5d09266a63b04b44d9531b844a3fe2789c59b1e254c661a3804d25694c5e0268e62a2c72aa45078a2b148a0ccc8b1531595ca2b9c51450098d96402283bc3bd20ed3e0617d8f8113e54b2635892c896e30d645b852c3a5862b7a989c4c3097a186a988cadb0c8a2b32938c45d08190fa61f483ed1dc945be3269270965f0cf418c45698d4e0b1c325844f07021dd448888c51072233c4038cef0d1e14cc29a870f165e15a48b74eed8b2e3bb28cac6a9150545be3538fa122de07b4388870f160511ee222847b23294c3e15b8201049d239e473871283fb07f433a530d8d4a1aa453e4b0f8eaa0e94587530b81be0bf2984c2b7049e09fc39f530786a63fa2982cb9b091541ce1de907290272b0c52e8a73102628aa981d0150ea94c0615a83f104620a0a0fdc1fb14a1351e0df8d46a5ff2b6456586ef15c14bf6111908aa5f7088c34d52f9835e0f2a97bc78b1c314bd666f8a0aa58f2904513920987164b1a7e9d2091fa5312687483c101023122979c0d30aad4bbe56f92ef14dd4bc62cc8beca5df282c5208abf154a296491cd2391a2d493652e8a73158629145078a2b249a2aa27b4c59d1ed1216e187885b20ad30762cc8c1c9fef1ad47fb52ed844a0d2461b8d90a2c3458453052eb8dda19cc8704ff78e2e3fda48cc35712314ba60b881d0a5cf1c84233869698af315c00b52e5913e1582971c6ed1c8d4b8627e85010d2d434e55290d30ac10a6e14d82970d314b7e34a873ea5bb4b4c04082a50d314b6e02180450d394b6600c8017257d4b5e51082bf14754b561a48d90a5a71a745bf8696a5a31a6427f869ca59f13cc31f4bb98da60d7c5dc43e7889e0f9a91fc7970d9e48fa8b0ca6322c228ba6dec7970d9e36f491f804ea59b09fc10452cb8b463da2271c2bf09c54b2633b827f0ce54b1e15f83231d894b161af8818a09701fc82552c394b20e04513529585660ecc94a49e392b6268c4f18b16a583254c4cd89db162d4afe02280410af94af61928cdca5770d6c3cc8d9aa57308b412652b78b1a367295ac2b12567088412652a995aa2b3432192a8a5631b3c91a52af86ea2f3a956c6ef14494aae0888d12a5531a9c5a352a79476281451082bf115d4a9618186728a4b129425184d10a494a8e1ab884ea54329844fe832914654a7e364835525154a761a48d9ca5370d246cc5195a32a15f2461c3231185325e0628c96a533163460e4c138212304a221c4d908854a5e020804306354a561fc83f302e6073a762cec50ee13bbe7778c769d172254403854305960b2474552938f1635e23d4c5290f512cde3768b368e0b1bfc382470780da01ac38352918a521784666528f80d6081c45e528d8d9249028c4c451231106b60d6861ca4ff16943698c7aa2b34564403479b8f36167c93f4bf38bc220ac5ea8bf31e354a2e10292452513093c125829704594a1e5028a3b19a7331c6698ca08f6720ac5ea87b310c94a162f0852917ce244448a88951072201c45d8bf51e362da47708951059e0b344ae861d0f4206c4941c7e5019136963668da4a17b3eb485e876ca50308147d45073868e41ca93fc35b0da61da293ec6cf247936f61ad8dbd005949ee3a18d7f9afe1cf273bc35d0b4a39da45fc0150032005c45f527986be366270dc3230a820ba40f68e1a99ff1b4c67f52779812318293ac6cd0b4a356a939ce7d23b149c629984511acd49be15a820317dd376e2d0851f1bb549b61d490eaa4d7031c2f18544a4d3031c2a25205976a481258ec2bf1639204604a8810844f0ef4113516f8d4e45ba80fc52b203d42e618780f701ea42e265fce09197d2d067048b409b7b1e746de4405807a1012484c323121148161a992049023009440842278e46089a69bc5cd1a6d3fd635b8ff48c670b043194c9f857e327a8e1c2b52385446e160911aa017184480550a9868242a2933c6a50ead4996305907ca4c7136c3834d4d8a3e353291dc3c3247547e63c991f895cb0b44572456d89fa15b202fc28100bd498616085e11ea61e1a5f7c35917dd497e04a809707a149760d4861ca4b7190c7ca8caca4b31c4410890d6a4af3d4c8a45255818a31aa929c3770a810b8e22282e2a25f44bc51e5251951229844fe8ca11465493e10186748a431d146ee8520a49b204c42d8dd8a4970ba48e28836a493))) (q (ReplayFast.packedGroup 6 0x4cc0df811b07de011422e80191156068405b8e6325122c9c10080710a363cf408043ef8af6116c8b5413381fe0194606813309e2013435f8461094a144403883e984020ad45f74133811a01945b881bf06b2013409986d3253a36cc1f483ef200e4ae2099c06516e2068402683590286034406f80b718760a640999307020104ce1ac804d057614541268bef094a079422c804282032afc5718101026613fa14cc6a30da213fc55f810102671d4447d88f9026620ac1b48d2115122a2c2af894082032a5c55a8aa7194a34842fc8bac81ff019402683590286037c05b81011aea13f427a86a30da21b4c24f840f01fd04ce47d8903105622ec690861d19f22a62080c06516e206fc02683590286034461d86170236464c026806516e206fc61d8100823707dc8338016820315e430b4065820204cc08d80650d96426c08381030da20d6402687030532010468381f7087e419c68986130ae90a6609984f100ca042484d93a902361b2c026801f08b6126424f8429203a01c410091c3053208b2278c35901b6132e0e28dd08933126420684cb09e212ca080c065020e040c0998359009a0404683845b093e427c09983591dca37440e293949dcb0d6406d81311ff1341e02081f720ce344c22f849f0a224412080c065020e042408193a906b201340808131038a341c6899395085201040fb90669a0f02347f8801f085208b4642d1c300e10406032909b0236103c36986d10d4604cc1ac8dd1016e03fe54a8add21b614ac559406582361b4c36886a306b203fc0828ee5190a02dc06d813100ca341c080840f152a2b7460a90da9a0f144c28c8d1307663fe2080c04d0266046c77286d30da21a8c0749025093d0196642813101b602dc07f8ee50202046c36986d10d4604cc0748359009a341c1db85051e6a01949028ff90852116424f4c859dca046c36986d10d4604cc0748359190a3742772c1331dc903fe09980ff1dcb037c2ab91c909ae43d207fc11b0da61b44351813301d20d6402680ff1dca32160d081cb09ff2afc27f8a89152e2a2c8e586d489ff2afc27f8ab5154e32942fc8cbd0da913fe3a88c8511f103fe08d86d30da21a8c09980e906b2013407f81bf1ba2036c27f9025888a214a642c369204913fe0cc8ff909fe447c214909f093d13fe0cc8ff903361b2c368801f09fe3212683cabf1a0e1d4447d88f910560da46908a890daa2a2a690cc15273a1512683ca97156a2a9c36a8d011a6d321607490c106ea4e8260ac52b0a522a6a27fc519093e313431c411ba75204cc1ac804d0236022c0838105037e2c9c68384ff003e321227fc11b02660d640df8dd1009a4ea406d808b020e398c0829289040201c40cc82f10a321f7c6838b2717da348208dd3a902660d64026811b1ba24e5c60a8d1308be35d422c84ff2726006c080822d049a0fbc1f08788982b04cc9cb93a906b201341578bef049a07dc110938f0206116c2b992be82374ea40998359009a037c06880db0262305488f939b0946116422d8d1302360abc9594c15803e07dc9228c15002e4e4c22f8c6ca737447c214901d00e20ad49cd53a982660d6402686bf1fba4ea46898461272e129406884f718161e9408d53a98d7e0d64026909d026603fc0cc81bf0106374422e80db094a128c2688ff9a03a47fc0384fdd84460abc1264e2d88c22cf628884a0826738b435f858f0b3604cc2d080e906b22cf417e8bef06ea0aec9d04b3d8b1e38b435f8359009a42742cd85a11fba0dd480e8ff9055e08bc59e4ff98d7e03a412682231ff20eec0cd904127432b7c9d08911107240965598abf0daa2a927fccd13204a118428884a1081e136439f8adf19f24e8454a8911112a428a7eec1331fb92cf67fc8d1301fe2cf40414e2d86b204cc71682f69a434e9c67c8d2115b94e9e56a8acd15c22a645548ac3156e32b49d2c5cd05c717e417153a38f26085a716c04d06b204cc9cf81370b1e166c2d085a501d20dd49d18e2d05761e4c61e8f8917a60eec0404e2d95c638b29d1c6a30da238b671688fb11f22f541b493a115522b0c36a8ab6a74333e43b8539fa4261b2c593539d99f2173455b539ba73209341f8831504594e660468089055e093404083f0a72f0d640268dd1094a128c0e284d1272b40748488070a71f08b40468089271d4e4e020811b272307dc10e824a90a72b7454a885315494e3e239801d02354e3607f81bf1b5d428622e90a0a71736441128c36a34730447d081ed13ba2f543228d591936468c16c839310ca1f3464185eca7131ac433942e391f623e4481882b06d222ec66289410c36103c171538789ee140431f538586a226a224bc6731bba1d1424b8e309023225c415887b116e122c4088622a7070cbc1c585d7113118ce52d863314514e06222820b0d214dfe0c18181061d4df61968754a6f71acc9835379a68e2a5a9bbc32914194cde689807f266d4dd63598f30a6e703cc18886850acd4dc64fb84e314254dbe3548a5ea6db1bd437b87cc91c7006400a801711c54dae537832b14812e1e5c3830ca3c706fc8f1536984ae0daa6a5ca511a96284a6d3c6bd1981047e5448a4b1466369c08f9250a6cf202c2b353658e021cfa9b1c6ad0d2d1de61058779079d4d8610f8d509f0b041c7c2535f985219ca96cc01525b1496e163925a96632cc43aa535d97de) (q (ReplayFast.packedGroup 6 0x17e47a84bc38d9e2f0a853c7971b09249e2c18926a0970d248254f3b8b3e1b3479d4bc18eaa2f04853809e97831d4435183210032005c00a803f00fe2f0481b50a78032005c00a875515da23c6198933711e14286299865110c941260bd85f49f9b134426b863c9aff1a8c53586a50d5229a499f8a5e9323264452e82c71489315e35c87170d2e11ac2348577020e040c62b80408537312c14d871b1afd15ce2b9819b25a5363e061854485230a444d84c31986239c4083904893332bd423482250d664b449a98fcd25b6363c4cc92aaa03f18dc31f8fb382ea073240cc34910311cbe255870f0dc900265ea882b0a5636d43b6854304e2058c26287c90f5e01743f5886f11ba407c00480c905b642843978864801300240538fb2a03f20ac2958543098a215420f84130dfa428406480a7014a219436e901ea14320ac2a184c51cfa1a543d0509f8bf228da4dec231137942766888a04a1370d5497b506784aa0daa812cffb1a25401e5338a39140632845284ff9953a2aa42e88a9a9fe345a45224f4d951a2c142a14f0b953a14a45464ee5985a2f9a71fc6b50f2e33026cbca2f1c7e291260acd97182a2a22763c9a11489398e6f99109062539865568ab70dde2ac2494c929153538b6543841f1599365e60a8d969bdb29cc2eb8a6098970a6c6254dbfa6c61c6499c4d8986f61dca0dcc1050372036c09e47d78d9e1f5a683c60b0c6d32961438c2901163f5a64ac19b1fad09d613a8070850f160c785828698db155c07180b3003a0a1c8a08578987716749794c0d8d561d425d6c449089a2c0a0d6c5d303592e8667c8ab71586173454c4b3d8efe37b2593c327057e1aac633472f9ede194437e46959e4a0b0c37e84ff8ca6219224ac6bd0ec111061a585f90c322b7c2e8927f1506090454a8ccf15a21af49c5424186963d3470a80df0b3a33ec3b2823504820c5c6c48441028d124e35e92ec8883480c97444298b4a16745418a95083e173485143e9883e30444158e6104e732542a34101891e10ec236854f1e9d03fe0cd861681cb302c57a83b50549026e21684a080cb01341ac8fdd00860aec8538bef00fe06fc032806b04fe09cc13e820326020fec90181990b3604f4073844101361a54249930881371284397899480cb013402182bb06b2429c5f7821f00ca06fc03882090136487422e842d094203948f183fb033205dc09e40e58e6a4e2204dc359019e4e32032c06d00de146c104843506064b7c250404386b2013403284ff01ca1afc7ee909d01fe01c404d82bb214e2fbc080807f037e04f4068804308ba4872080c51b1c5a1c6426c873e8137039402683590d7e3f7408080d1271a026c02680e50d7e0d647ee810101a24e343908014820303941ac804d0d7e427401084ff01fe01c402680e50d7e428207fc0e50d7e0fa2072c0ff0b4a163c2cd85a100ca0d6407280b71b5e068424a8429057604047c444999eae2d143868ec68853039405b835900ca03fc2d285a10b36163c026939f1b5e068424a93a7009a0d6407280b7273e03fc2d28ae30b4201942cd858f1b5e068455f8add0ea2240c45d8428892b1a8c3688abf15ba1d4448188bb08522a645548ab70b9a2fc2214ccf90c3a0fb655985f915490abe7498da88277190c60d41338852006422c8b3c82030bdc07280b7020208bc03283591b5e06fc07f858f0b420f5c1f68b6b0532023415186170f11040603283591b5e0bf41f58bee81cb0d642788065009a0d6407281a1027a034407f859b0b4a163c2d08101088a0abc27f835905761b447c4804317de007c90e410181ca068407f859b0b4a163c2d08065009a208c24a810105762b8c55f93a7026636fc54b8ab502762a9a24ac6a30da22afc0998a97156a2a9c652813b8bf21ea2099c75111f623e441583691a422a244a08a8a820304cc14c40e581fe163c2cd85a10b4a01941ac804d01ca1254249813b273e040415d88230f2635bc14c443f8d4a0fbe6568ba1175d04ee07f80e5091e12542c7859b0b4216941ac804d01a204ec0998aeb093207dc178804508b2006421f83ef049910fe117843f045912662d2858f0b3616845f783ef85760402072c0e502371b2c98340e581fe13fc24c80e5011a163c2cd85a10b4a019408d83ef10460a622afc3d705ed13fe032835901b607146d7449986b21264278c6cb1fd11266032804d06b206fc09e808901fe163c2cd85a10b4a046c1f78bef05320bc421fc3b51a8d0fbe15d82af95c62a5456e8aa50ea214a447d882b218a151214cc359009a4d7412640e581fe163c2cd85a10b4a0d6402680e501a200549cf9395055e046c1268b7f0202146c39f84d9094104ce032804d06b204f4157939905e22fba072c0ff0b1e166c2d085a501ca1b2c08dc6d1020103960268359023603fc2c7859b0b4216940328043020208145938bef115603941ea911480870d64026930f00e20d6402682bb0a363e242508429008503fe0328359009a050c61d84f116e202dc06f80d1034206fc07f813302360fbc14c843f053204cc0328b71037e01341ac814301be1afc9bd8fdd003231b221fc43f1cc6128c29284d1261e01c221fc6cb0da21b4c080429980ca01341ac814301a203fc5b881bf0266046c1f781a101be02dc61d843f0da60a6221fc06516e201341ac814301a230ec27880df01fe) (ReplayFast.packedGroup 6 0x34a4454933d081e29a45a68a6a820740542c58102856329b45328a630a621f8c460889105620be467d80b719222982158c1e9040a3e845344103945e2b9c80a8321148e0b1c0078a610c1629942ba857714da37b429584450206041c3e98a6b1afe192c47688cd14de1a3c3c8893d04161e2469982b11f12297c9188a6910b31b1498347d38c16315c537400f9d86423426b800e8f3f0ef41df931b00291c9e0268e390212335c0ca81d2854b4d4c4cc822515ea0a940cc831a89471b742e044838c2a184c00a43e5846219da177c03900763f0c4bd409f86b22f92033c78d0ebd01164d989eb1b66271a01fc3bf002900d654f8a69250e294a010c4d90aa5006619f82f6802f14c46664015802e006400a804500fe2d7c8f6905505de008439388f100ce027c00c8017002a0f942418e970eaa24143dd88fb1812078442882d113aa00d401f8531114a483c1bb90eb10ca0ba4052879e807f23c42418e9700421d5448287bb002e006400a87d311ea1c9c033809f008a344c47b87ad186a23ac45881b120ae23ba010c07f002e006400a804516be47b482a82ef09063a5c5e0803f0d8a008201fc9050f7623e45859337162a2d7c8f68ea3040a23c400b8019002a1f4c47a872700ce027c442803f10b2344c03f824b04920d4c15488b1079e06c40d288eb0f5a23dc07984a304220c4a478c067013e120c74b8019002e005419588f096bf005c00c80151916019c04f84831d2e2f0447d8bd516be3eb44524b5f99161bbc471492183da320c43248bfa38a1aac5af47d393aa006400b8015222a1f4a454c52b1ef51f4e00b8019002a23bc2418e9700ce006400b8015178223ec5ea91de8e4f275403384831d2e006400b801519162f0447d8bd50e4e23d42eb91de8e4f120c74b8c8b0e4e23dc033809f002e006400a80451a261eb461a88eb12424b6445885f718451c9e00c8017002a23bc4ea85310746019c04f84831d2e006400b8015006a344c03f8bc111f62f5460488a51fa60dec7d6831d06164cdc1908347241e0f94458826f10ca3c64454879f05dd128e1b48b0b164203cc3a582cb059227242b3406983561ed2033cb8911d6120c74b801700320054022803f1a2601fc03489d5162a019c351903705761c9c126824905de0c841a6835903d21aa43528ea3116222fc8f683e50fa623d421b84a31782160447c88f706d234423e9c5cd0a562d82033c4831d2e1d4403f8b89002e006400a804500ce0bbc010872785762e2c3c986b90e2e49ea033c0670fa622fc47c836911f62f544158d1300fe01a458a89d5171223ac00b8019002a011439388b11a2223dc5b288f51c563a8c6458db500420dd49d147279a2601fc0348b1513aa2e2447584831d2e006400b8015007e010c5b88359027a3a8c2c7859b016e0c9c47b88f50b9a2eea033c7d3117e344c03f80691712068439388b10032005c00a87d3117e019c6df4727920622ec47c8369162a27544758017003200540228d131a2223dc3938b650bee23d42e6861c9b7f19f4689807f00d2006400b80151ece0a623e9c8f906d223ec604882b13aa2e244758017003200540228d13129223dc6df88b1186a23d42e6852b0a86107c8f6903705761b143e9504b840a0f4a6dfc8f906d227545c488eb129223dc96c85f7120622ec4808b2b11f62f54689807f00d22c5400c8017002a216401a88e324b2322c2e88da90ee2187413881a7834e2d025c4c019002e00545c488f70c164afa017d0ad018a00ba6cac51f0da212925c4c019002e00545c480209153005c00c8015008a01fc34e88e30d6619144544b8993aa14c4689807f00d22c543ca84831d2e006400b8015007e0aec5c486d10d721b1445f82ef1152113c6ca8ea3069a09146df88b1065a323466592669b7f0d340e591ad05e204f26cacb890d720bbc00c8017002a1b14454864309063a5c35189d50a62344c03f8069162a0f941938afa97130aec4ea85311a2601fc0348b150f2a120c74b801700320054022803f049a09241a683591d4622c40798d95117e33745c482ee9b2b147c25087450ce24b3266ecd1d199642b25dcc2bb0da236523e9c019002e005401f807f049a0924190834d06820d640f48ea3162a22c415f8cdc8e730b04298814f01da02e478c87d31079120e00b80150032008424188bf0d9a005c00c8015008a00fc03f904b11ee36fc45885a51b662ee439c84a4a097120c45f8ff78d9a3cee2c68d5a9b7f005c00c80151b7e23d4022803f090622fc79d88eb20962c5494989d521823a8a6dfc483202222fa63dc59d124f1b3c63d44838032005c00a88ef13aa005400b80190906249c47b8531218a027c8258b151b7e47b43608d5b0b2a16744758921116217e46664dbf93aa3fdc1778015002e0064241892711ee113c298904b0f162c543218f69252622c47518c8d057e487a241c6cf0f16120c6bc8ea28907275400c8017002a36fc45488f5083e45ac177864320962c5429582bf245a120c2e688f7177e23aa8b5c01700320054022807f0d3936fe3608dbf24823a8a6dfc017003200544ea88f51b7e44562eb88ee9b7f005c00c80151b7e23ba775ceeb245936fe00b8019002a23d40228dbf13aa14ac17791150c96238a88ad0c5013e412c58a9105857e1f8c4858c62a18b005c00c8015007e01fc5e150c18b9a)))) (q (q (ReplayFast.packedGroup 6 0x4b7496892e1062a24c249ac19d25b920a60f4893484b32a0c4f389a712be0b4455985d11b5224444898917112a20ec46d87bb15ae4d24190835f06b60d245058a6f14824b1c71581b10716345c2a080c101722a5482b83d103d225b41d683ab055637a4800882d159220a47b781ed04b21baa9a4cab3150636a448888951b3a16942cc8a0b1c562a527aec0df1eb94b362c187d687c7316c1f1903e84134b34104806f0a414cde35e8349266d4cfe91d89f514220cbc517509f9472427c51a533d8b3a0c1e1af83068a0314043d25339805a36f42d45337926a316c13b8208a64f1a6411b8742a19b27dc5099139219a3bba578c35515e14c6e2348696a6030d7c24a4d018c42340466352fb8d82356a979ccf91f56318a976cc63018a3eaa974c08b038618347f252df9566282c51385ab14b122c69c384f711614b6e96d81931fc94b6e7f28ead03994b6623784f30116407a95cc6cf0ebd437695c8abc9ccf29cc5078a4514562b0c54c8e6714b9418653089f9142a41845324fdd9fba244265bd0dd08d632da95fc5cd1fa54ae695c8a92a57b02dc909523ba47648dc50a50098d9248d494f835520114ae65048ab11c562892929c9f513e6494c4fb50018956400269fc44f1a7e31c2959d231142d41d686e9074a52b0e9479f5287955e14ac54852738a5629d2938c9fd0a562802920ca35243b14c451b520fa18e21921f3ca4d0a620f9a01aca9f006a14c455652058a624c9a05ac0b501050f9e5098a4d14a629545288a4f149217e41f351ed9436287c6fc8a1519a627ca8f2ca2d26e2292a73ace751441042e1dd83f68083042c02050d194962a2451990d119253ade15182970e7914062c686bb08c63adc2808cd69d5b3f9403681751d590fee0e5879d07f5477e04492948e0b1b0c38251c389b609fc1818708a34f0acc1dc83f8a32710c433c518f8fc623044488b4705c2151a8c5c64f10ca077c347516b86a6462a7b5c355040a4dd4127827b1ed5457e2c480669d3f036c74f4f6b840a3daa898c6c9198142ee24690ba9003183c40051158a02185a87cc6c11cf543d62fc8cd2a1b31af491a48018c220052236c46d20562002862c4fd03360052860d3671011421e19d938aa0c70d1c831505f8b2a2d42066c12d025e028c066503b8326064418f4f3f858e3cfc6f95037858e29727d8c5310a562aa45d48a988a4b0e2c7d8447381ba05ec2aa41d38b4a013436990d91b5600740e9808b08e61492817c41f0a8622544888d5925262b5a804d2b7009d3f7644a8fd3950635ac5644fb394c628545178f5113f13dce608882b24e52c6e50f8a9d1636280a7b3cd8515653d9662f8c4e81af035c0414f3d857e4af2779c839112a30548af8d2122513a8e2958c910a8626e406180bb1ec93a5e2e88ef31b5138d63ce91e49b7f193471a4d9587760ee400a4d7f87ae40ea699c437201133de2ba860919ad2bce21e8af30105335e2bc85730ae932e67ea902e996b19d43398207087201c262bc0e10be21552406d2e125a51c2e3598fe88e0732442eb8cb4899f01b4035839901b642bc385440d94820cb45054275a1de1d52042c08709b2136c8c78b4d069a021410f81f70e061ae415d8246810b021404384d9169a133c1a6808324e2315c06f82f1009e1c0c35c8f72810b021c26c8b4d069a0bdc17a80d903ee020c13a86b90e05020e041808484eb0d3417a81f705ee03647a5808709b22d3426d84cf24e210342a9804f08ce417c7ee801504ea1c0a0dbc80d036d322e9a4875084eb0d3497b91a70b5d021e1a689a9203a09d2042c087010a005262bc34d05ee43d402f84d90ab12c3e1638b0e9863175c8514beb839616845b84bc186ba16443b44bbb8b462d4a5c5ca970bae2ad238dc71b0e3200522d6c63d0c76147c2d6446188c226525c4c64514112d9652a8a6b147a3284503416b87ea0fe40b5913096c31e3c5c74b5f95662a945138a0b157e2b7c2fc81b10ba233da157cab31e7a29bc0d890e1055e2b7a30ac6130c2a118c97d8014962b29341638a3495eb0cf471746259a0e1eb430585f10222189249ec5530aaa10cc07080708207040c53748ef8b263a0a081ca6514e629b408188ef18d224f2477c8ef14c6172c6f685d114ce25c47a74ae7923a00524b8c57f0f221eb4305863b0322421a49ecd590ee21db453486ed148e0b9487c48f791da23ea47ac7171ce123ce3c8860b0f1123c63c8857f0c1615d465c878891df29944778103145e270c4c1893b0a62291c53682c710ca38dc47686450ca629ac53487170d5a4d8c222875512e223e407a8b0b06d21e8c5c385610c060eba477c103176523ae2d0804d1b29038e2378c29003a038a454c51f115105c60b881cc91633ecc31b48a98c1622a4683863f01123eca454c51f0b0e182c8a985770c7e064400a48a58a5648b2442c0e90f591f4e5eb8c0c856314ac69a4103945e2b9c80a832114ca29cc5238a6d058e221408186a31afe4c1c53486ab0dde297c5378c310e2e4d8453186970a62117469a88f30b962fac6f64103a02a2b9c5178a6d110a291c1638a7306421f4c08182b0910b192c3228a6b26f629a23e9ca6d14ca28bc5739015064229cc1638a670fa6298467d8f4b110a08142c28a690c8a0ac2442c0df1d86155c26b817b0be51f4e2e88a2f15ce0b1c3a8852b11f6) (q (ReplayFast.packedGroup 6 0x16346fe859f14a137f6525861914b21b345b08b751a7643326abcdfd14b1137e5278a4b14ba175c84a84df1aae294474990bd8f162962749ca470ec61d842d2858d0d9a27dc5269147036217e47494d578b3e355a26fca5306aa291c52e8a4f1496175c8a484df14b142de3c692caa12b294c5278a4b14ba175c524852b14aa317c3778a569baf0d746eb8a58a0fb29244a48a4ca06329645248a4f12222fec6068a5b0d7a245445d88950ba235ac525933d13ee06c430e85f9149a3f8e3c58ba89c8b07b47228f249a9b072c1a183f89a571b446b74883897e41f4110894490d31094434850c89bf292c2eb852b1222242c48a88951072205c45d8c910a86103c20f842114923fdc2e185c1014a056c6958a511b72186c0a884df110534ae7f18d4d1a5629327fbc6cd1fee29442cf8d5a9fef17e47fb8a4c9e470aec3c983b71046419c5e981912061157e1db83bb0afe18fc1ef8f231fb2157a833c3b706820fca82bc57f0c75414e45e839922d5370e47d841f1b85413635980e51eb10026415800919211c9e1a3858f0e4d39163a3874b1c8940be8af8a4d14ba0bfc5278d5b0b2a168c52589f72526284c69d93829de33de47789182a04716047e74fdd810a3cc27e9c2c70f4e1e8c3ec83af20cd33de231858719ed335e0458cd7021901060208f33821e02d2772c34127153a062cb85551d02034a74cc52309e618242ba4e5f88ee150a27ecab31a4e0d5472f8763157e160c55284fd0a62324a690c6431a7d2e9e3219320964714f4690485b857e216a48fc55d174d1cbe33e8b228a4b0afc7994155803e4252089c32f0a490366325872e81070364041410f82aa020a073c10f0105033e067808281a7034c04140d181a2020a00ec01d01cd006e00d8112822b006c08a40d59cfe0354309891e81ab39fc06a891f840a08847d490750631035673f80d508be4134102891e81ab39fc94080d4887737b453240d59cfe023404590211046081417a89250106484c06a8491073e10ec8114e7f95ea042425f83bf077a408410e9297010515ee22f858f0af539763258c669c2b23b456b4e1383f2091412386cb009d36e62e6925c883714ac2ea841b1a512be60268af881ef181407b8e5485e728ac54c8aa905e629126d5cab7158617e45544d599b7236a2693c241141531de05b8c90988f2b0c53981b1141d2e0e3c78b8296bf2d7c5374c3b82da1dca5d3d12f225a159463880f313f52d661d28bd096872b7c59ecabf14b2282c537912517a22aca579ca991516292c4fe8a6117a22a32578c5d715292bbe85b8a90913b44e47d690bd14c120fe2f08c768cb714a444e875489f714a4693875487d7072c2d086388167196c80e831710460fac14b8801207e3cd411787891f9a1c945bf84fb01660be232dc317174e0fca27ec5f91565057e0af81670c39096604293748483090493f8a8309fa168c55f8591154a09645598ad1089e250444f811d0cb513f65778259156649fc5418ad109fa227c5788aa5089e250441f4af195de48d227ec82b04822acc54a8adf0bae14ac08e89e7134e257c27e4aef84822a5493f8a8315de290412c8ad115662b7c2eb852b0d922b2491882bf205e289a577cb5914de1a8c12c824115662a5456f85d70a5649fc5418ad110322b247e98643083e22546af891103d236d46318375195e289a27ec0090a890906559859d048213f441fc067157d13f61208473144e311c537927f1506096456884fd129248d455244fd913e2f5441f8ade8483311c5378241081e11cc51382590d461b245648adf0716454456b44b992922a92120c59d0aa6155c05b85cb15be11cc51382411482311c9048a6e88e7167406f855724fe12e406f83570b3a33ec7a58af10402020c217847300e112e62ce801b003a30ec8d58ec3040a135c57942418b3a090425c8aef144d12e670a834b0b3a49fc12c84b9154a042471c8af709fa2cf423744b99c2a0d2c2ce927f150609645688d5316862acc56f84b914de2afc6318db912912dee06f90fa848349fc12c859d06962dec5528e1515062b4456f8d53168612e45598a6f157e09044a4917f144d2dee084828696b30d746a9476790621ed225cc78d20a511062e88abe885314c4559425995be2acc12c90d9154a14c421485a316b22dec56b90e1144e2b243228e5d14de2c244888e1322b110a612c8ab321b22afc2e8844114de0d746238ee7152a2b2456b8d591222225421487671fa5110612c927906be2afc22082591d322a5473c8ab3157e174429e8fd31dca12e2220cab30ba2096486c8aa50696385454a8dab0b4a3b9c5648fd3088222544308a269b57096470a8a9506962acc2e88b5916f61da451386bb1fba318a25cca4121b22acc56f8abf0ba22a942fc8531023a279c4af8a950cb6227c45b86d50c02257430e861b01d203d40d084b9198a36ac86944b99122225440b89110b82170c6da84b902a20e3473f465b952a2acc56f8abf0ba2279c4d3895f10560024690425995662b7c3c68abf0ba2436455285f90f1e29bc52c82590b4a167454a8be71222245444a88391176434c662425984b24b14564425995662b7c3c78a6f0f1a2afc2e88a5920ae318c488889505820b4486c8aa50a624cf454a8d6b198a096432d9256a0af35245134de98d761402001c00305cd335e2348cd69263) (ReplayFast.packedGroup 6 0xaec4bc4f7792f21bb4786c79d05763862776cfd518a1386628f8f0c921300cc4844c078b9601f20b1ced1006643ec3a888fb17aa20ac8638be11cc236d42eb852b1922448c6948163014e0b6c20f80c9158e276c3f4936c97c73f547764bbb8afe038c2ba4b878a2e3f8a48dc34d05760edc62a8c651bae0c5c0e19032901f14c457d42a9857e2f8c27141b5a19a4bfa0b0c59d180d00ce4bc816125fe1ad43c58e61036a40bc01986dd1d264bdc48d8e8d064225e40b092ff0d6a442476386dd1d262dd45ac9154836b25e40b092ff0d6a1e2c7309109177e38fc8af8f3d1d2634ec7fb80330bae0e045dd8e191d1a0c8444c4161a2123b1c8ac915522f60e948ac915512f246ac38b917b22123b1c163832b02c2217c4228bfb21e21a8c5c341618dda25e48aa902f0f2239840b0917b06562f848b591a51f4e1f2c40782a90d461d4c47d88f917aa2c2c696876b0bae32cc1e58f3d01d206d407987ad1fed0aa64bc87910dda1cf415489b122f505861958161071e177487887710d46245c39e87bb1eed46ae8848ec722b2455457688fb17aa34b42e88e60a2b325e438b9158a17b184485e5159a2b225e437687931b1945fe38d869708d62b9a8bdca570dde294a8b5c6f90dea2b1a8acc6b912f11a6e35c82250d354426884871712f1118638c8460a25b14c42e8917f0ac131366268636a21304d44bc50fba61a4caa7f1c79322f52dae0438c5506822dac79a811101ce0054232842f0961242656286ef159d1b764bc86dd2576455236ece6112f21e2c36783810582242436e8ff6921343647f1832f1d191b767308ba31216205c48885d112f21bb429885f9100e170486386dd0e2e354439e813504160aa4763934f12113f8e4bc86cf21b23a342d58fe31e7943669588978a1a71f8c4488c90a19b4aec4bc4b118d462c42859c5d7001138163ce871b1c0a42ca85ec3bb208142ce38d801505661cf227fc2c909fd42561a390948af315e42ba8107101942560848bbca0bf0aec39f502fa05e2ae2818d031158e1bec4f150318dee1bbc960502f8dde2af27fbcaa30dde2a7a79eca930dde2a3a768ca810dde29f21d9c3b3076a0052749d2ad14413a3650486ef1409375e400878898cb1e546324d578afe11ac2ba410b8386042a637d0b321ee20025b9c2b71e191dee30d861d09821dea5a9c0a91da12d4626b843c8f7f107c3558747166631d40f781ed1c821efc3e484c70982152424580c5009122ce3a88bd718dd20a60e5879d013d0f1606292f2860f0d24152411394b200ce01983c513ee044c18343c5878a291c089803316a6355a1e2c02d0227044c2d289f70b3e355c5a841139492044c2d18591149a0f1452983e78f1649e21e2ca5114ba00cc35a83c51496107c78d889512220f9c1ae8b7287cf29741f3803321364522089ca5d078a292c1f3803313ee013c6eb8e3f0b12284c5268c791136209c4598dbd148e05b4089882923c922ce0198dd71c7e284c1f389f7078a292c2c48a4d18f22254488889b104e29744598a4702da044c3ba8dfd83d24b8a459cdd70f2e22ca6ebc9f71492355c5238dfd12220f1452580330d6a2dd450980c514a229748d786ed1d26226c4138dd714a63f6c52b4dd780661ad45ba8a13078a292c7468dd70ce93a4e1e28a4b07ce152472c840f0ce6294a6fec3c5149600cc35a8b75142603141f388951076152472c840f14a63a3433b8dd79e7a28b26abca5114ba0f1452583e700660f0c84d923314252efe2ca8b52878b00cc6eb86af1bfa291c6ab89f7078a284c1f38a5d177e29440d88c63122a22ec52c8d5b0b06187452685f9149d2efe5df80329baf00cc5df8dfd078a29745098a4707ce00cc5288c631bae404452c4dd794ba40c45294d57a67a00ca5aac33f04520c5c5aa88ff833204521f3c03307ce292c47f8bbf8b2a2d4c52c48ff94a223fc52e4b51a576291a031c54700c604aa459cbcd00650f9e52e85d7149d00ce0198a5924ea3a4c5278a4b14ba175c1f380331fee14ac4fb88b314a22d447468a47193a4a4c5094b5187ce00cc3638f3b145a3a4c52589f7116629445278a5d0bae0f9c0198ff70d8e29347a89291205e284a459c03300c31e5c018403394b200cc0308a471d26293c52583e70d8229742eb8b5114a21e5c5df88b31cf629344fb8a1318f230b46314b5187ce1b040198b510f1639ea5a8ca491d26292c30c8a4f14ba175c1f386c1006601845238a55142645249798911018a20e44fb89490696213c526403380c23a4c5258a4f0a5629540198a510b9a0f1469d8a5d20be495a1e2d29314b100ce01985a316a20f9a019c3e7006616245a8403380c2291c51689f7065229247498a4b009e2954527852b07ce2934884844f0ace227c453929f18121ff44258a1326e2376406283c50065018652a83e714b23a347498a4f149629742eb852b1bae27dc0308d5720bf192c52b4f3d83d23cf25a8ca590d822d42817cb75148d3a4e1f386c91d2629342c18d5b14b13a4e817835f06b629541f386c914b227dc5238a5d20be40445288a4f149206c4749502fa17a36641f34e938ba232f21f3c3e714b2137e3c58d8487cf293c26f8a2d1bfa291c52c878b25264044367902f17520f9a6fed2bb14b132f62fc8cbd1291355e5098d3b1ddd137e84a8a5514a6190c26f8d570b4a))) (q (ReplayFast.packedGroup 6 0x4a148bd42399cc217441b0816322aa02b45f0916b066a06c461187550bf6240c482903111761eec03a862304d63b7a023c979015a3b443688e6102c64554376851f0f2235bc5b988011dda3cf42eb80470b423a340d38cd4808f25e40568ed10da21e4428f8d6f10021bb439d871d002a2dcc7768f3d1cc214ac3868e1902c645544848033218e18fc0d081bd0382064c0c880711d1a190419a8cd5094e127447d89011206011c11c8243088a21945958c03025a0c7434883091d8d0d86730816322aa0e3c2ee877112222fec1b087548b6b0d4c7ae4361921216d43528979015a3b440b19155071e39842ee87710da2245445d832106560cd47638e8d26320d8481781af0c3a17dc7038fed021215ec83a45b582c645541c78e610bba2f621b0c0ad1da2058c8aa897906420cac1988ec71d26034602693910a3e16846ed84a7081203448c681428553182483c41b58c1a2d3a056c1b508ea00cc0c092ff21f6058c8aa8909218e45ac4bc8e61055240bc3c885b51fee1d44227890111f2448c43d8b2b06d246ec1b08b77052634746388d2f0e1a47ac05686050f1240c46b183a3071e06ac19a8bf88b6b0aa481781b508ea00cc0c092ff21f6058c8aa90c70b6a047419a8759224623ec5ea860b12f21e44730816322f634b416385cb0bae3b1c79e857f0f5a155431d81111f8916d6154902f036a11d4019818125fe43ec0b191551d1a499476390f111f645ec277c2c7241d0aa673084750066060497f90fb02c617440d38750836b11d4019818125fe43ec0b191551212431c8b582a9036a1d4447d890112062f545958c03117639842958f3d0afe16148178e8d0ba2351447e85fb066a06c43b885f70bfa0e3c23d903105271a3c149868885533fdc2988e60836b25e415485cb036a398429585d11e7a40bc4b88554836b06d479e852b1cc106d6154876b0b961d2c23a803303024bfc87d816322aa45ac4bc81b50ea623ec47c885122f639842ee85b10ba216d42db902f06da182c3c883a3074e0ea42ba863711e640c422285050e1a13ba154c4750066060497f90fb02c645541548ec71cc214ac79e81b500fa0dec8bd47b3867a3d2a0dac18125fe11d40b1915500660cd41988e8d1d2638e40da908c8cab0d4c7a542a98066060497f847521f6058c8aa90f1034f23ec5ea8d2c830311d44bc81811fee39840d386550f660aa42958f3d0faf160c36ec78b25710aa67638e93057e058c8aa838b1d1a00cc86382a9100e3cf448886dd18c51ece94989788e633e2c3b846dd8066172c2e88d69195640bc6528287192a39a232ac18121b23fda0dacf0915ed069e4bc81a703691906036851d09ae19020d3c6550dba069c74946559cc206047fb816322aa25e42c185910b123cf474683c50ca91b763eb89788303398436e902f0a6206047638909089e00cc8638979247e3a34646889f2526465c74946dd9212113c0b1915512f214248968655a5263a4a284c5f91cc106d6853902e834f1b74089418192f236143c5897882c706d403cc9091eee40bc0c0930d0ea223ec5ea80791d1a39840b185d11e7a1dc48bd83750702432c74940799eee06047688909261a40bc3a889011656240c45d80790dde069c37d88f9161623ec5ea8033218e2f848b589790f2639844c4815f0ee23fdc1ba85090bee17f48bd91b11db619544f1871d0f120e8c1db8ec7065a08446f945099eee40bc4848181261a1d4447d8bd513121dc41ba8979120622ec30e81a1274646c20d3d02f121200cc863844d0a121a2427689890c3501e601990c7121206049868f77205e3b443a889011656468448188bb11f62f545f08ac70dee39842e887710e62069c03c85fb16811cc6563890903024c347bb902f0ea223ec5ea8e610ba21dc41ba89790f26240459592591d8e0aec83341a7958e24240c0930d1eee40bc768875111f62f5473085d10ee21bdc01990c712022cac8d0890311762f8439881a70c391cc67bb902f03022424986916b0ea2398447d8bd50bfa40c476d917a88b7034c0a143db88b610ac78941958b1e013498c8cdb037e38e46ba801483033ddc8178033218e2f848b589790dda1e4c73085d103023fdc2fc815f0ea21d5458883210576141428a861b1b2a22dc95783f282bf17e42e8815e830325e43c986ed032a2c443a886ed12f200cc3c98195162206048bd8f77205e39842e890c711f624045ea8b2b0ee21e1c1ba8e930caa1c747f190790f123cf41ed852b0f6519564bc91f90f26242401990c71b2a00543c4870d0d1211142be81910fbd06564bc818123f23ddc8178e610ba21e4c28a8d95002a1e243988f8518823a340888c3f1d8e0dd41968c7c83033ddc8178e610ba225e43c986ed0302141427a8d95032a3fdc24182b30e3e1b4439e41958bee157430b861b032a22e445b8bfb17aa1d543b883210ca906062fb8f77205e39842e889790f2600cc8638be122d61bb458890f709063fdc3a8815f91f623e44818bd506d222ec3b8827110aa14c42b2815f0c3a46f443285c3030202b43e4836320f53dde37689791e1a3ddc7688909261a1d4447c83691a5f17dc484860b1cc234bc7fb4f7792f21e744848033218e1bb48fc8e611eee3b44986875111f624045ea8b2b1f4e2e1c00a8d950386042c3c483750e1a1dc46da83610b963cf482b8ff69f4f) (q (ReplayFast.packedGroup 6 0x19a0c5c1c3002903d63c6803317ed02b656480230067062c019878d1b4d00ce0c580f500660ef41df80150e4202b2019c0330316044c07a83a30b12165460a85a304861c5c35a92f70d320c8410582a113ea28145c48f3e8543062c12192f706421ad408985950b461e3424e80f50316090c35a87170d320a8434b844525ee0c840198d3b02260e8c2c48595182a168c3c68bcd20c2047c1e082f3063a0ddc58e8308863b0e8c6478b1d15510bce50d8e7501e60c72121c18b0f1a12540198d3b031616242ca8c150b460c843ae8aa51416290456b8ac901e6191418e4033831603d41d185890b2a167c2d1878d1dce1abc5e690e909de090c01982f289df1abc38b8d511c4608c4871867684873164291418b822616242ca85a303162a6c54489ff048628d42778a1b064a16ac55444ef8b12062c121859515122a6c2cf8a77182a1e3430c8aa9162a2a842eb92312262313a121c58903162a842d189ff0b2a2a2454d859f14ee044c07a83a3182a1e3430c83b714c62a8c2778e7b1552175c713824289df263c4a389cf14364704062837718c220dc41e8b8d102e2eac875836b0a8a151c2d985b904a6095c82c441385820ddc197889887d30b04924418b81ea104c1de83bf002a1e341db85890b2a167c30c84dd0226305494d834909be0fa444f818b21910fa68708113241e0b043b086a3152a2a0c56483e9144d062e43c889f119a29bc56f837b031629fc5488aef0fbd062e5418c151dc2431c227856703162b243538a9523de0a4c28486068827044c07a83a30b12165460a859f0b461e34277876b0fea210c44f891f118e0b1c8988de5247644345b292510dde00044bc89b31402180c2eb90b90c9a104c91648c7a2621b246f2933f09391dae2c481130b2a30542cf85a3118e28cc51889f5147a28fc51b897b126626ec3b58a44918f13bc08980f5074616542d1878d118e2a4450391311bca288c53583771639231e277811301ea0e8c2c48595182a167c2d1878d058e219432588c71412229c4258de50ddf32846ec9131142913be2c481130b2a30542cf85a309de29f45628a3b140a113c1638c8d241e227a277c5890226165460a859f0b4618645a08b4f0c861bbc4158b7309de28cc51b8a45083e30c2277c6190b1216542d1859f02262d045a786ef182a13ba5b9d1f314611bbe60a884310f2227c46688c70dde27ec5188ca10f874aec52f46ef9dc2247c321844f0d4e159c14991ef16ee24a40c587d923021f0c5b98a330dde29125b9c44f191a01225a7c113182a29fc5488a3d15de107c16390c724592d062c481130b2a30542cf85a3165f2b445208e290c860b1c90f4b1194462abc57bca910b56281a4bcca79142e29d42d589fa92e338f46eb46ef8bae1bba484c2c71bcd231e5408a091a3e28fa18ec74d2182212c2228da281eb044c2c485950b3e168c3c680f5063a2b4456f8033952a231c55985d7150600cc564841f214622546d3891125861dd2463ca951dce0c846d392de8ddf107c37790a3118e25f218ec59f1566165454a85890cfa0c7456f90e10bae489a18ecad7063a167c54189e712be269c2d18a0b1566165454a8589182a1e34484876b15bd2426541844f113e323494d8a408ed7175c4158bd511da0b3475183830dee1dd207ac113063a167c2d185950f1a1dac07a8adb159e2ac45408a931412175c32086c10ec20c842d592931449190656380311ab903d63b58113063a167c2d185950b121e3407a8aaf0c824a4c51147df958a242420f8ee30ee9190616882c10c8229ac6f293388ed71e3438b8dd70f121ad43168c4a8c832b545489383140d03d618e85890b2a167c2d1878d09be03d2284c0310bae357207ac64b0cfa044c60a83610fc620243a68d9b112220dc3f9880b10962054190875d123e00042fb87890e3e1c7400a817f093a3b8408992bb198249448309295074a32846598211041e44344f989b31402494c07a91831c9e175c5b682651cdd127652289f5146e28cc2d58cc114210d869498d3a863b16242ca8c150b3e168c3c6861914ee2a6c54489ff063a2a841b085d704862a9436087610642044c2d5913114350d862c48aa8863b16245548309822616242ca8a891536167c53b86190bae0c240c08c4f083e428c44a89110eea2a941c08e3f14350c2608985a30b1227fc2ca8a8915361e3477383210b56286c71f8aa4848706047b242398f1a1d8c9658ead1fca0d6c0e641638b3e1b4c03340ad8d7a302a018c04725fe00c474680ad24fe3b42018c04725fe25e40568ed10062404479e40319cc2175c0b1915525da011c97f89790f16398429585d7015a3b44366816322aa3a4c73d8c0100623b1c7fb902f0a1233320d3c5310c0a03c42b24047834e090c0b191551cc2011c81785d118fe3a4c11c8e8d06a602b4768804d12f21b44184931920ea34b428a8911094a20e4222845f12823fda184c16322aa3984023902f0ba231fc74982391d1a0d4c12180ad1da2013490189790da231220d3c24302c645547308047205e174463f8e9304723a340568ed112f20c2476381a715d90c261a9804d0da24c649c88b2f002a0c6428a918d08b21292121c047205e08e41218e8c847339842e8816322aa308c2fe82388487058c8aa8e61008e40bc2e88c7f015a3b4401990c70b36163c79e8ff70a12) (ReplayFast.packedGroup 6 0x3812205c0a9001a30241c0840b03d2358404fc79115b2027c19981cb1411027e56c8327066628fc50483b7013d102e05487910c5a0eec1dc801510022e1c28b871d05720f8439d863d0c7e3f5436186790936102c20485028c5b02a43c8862d23f21e2438e88e30e5b19e433a879103863f34396872b021618f431f854b209118b672380a90f22182c400871f21ee0acc28f86270c5a18bc1fc873d06421a8c33c80a9001a103c56c8ab115462b3c54085311ebe1d5a32ec4370ab114ee3628d8c82a72a9c5cd8ad281970d0c1db91f90f121c748b840a996e600344de8c0917aa0e041608f790ee21bb426385cb174225bc6f781530cba252c5558dc913124db437b8ab30fd220743e489d516960ba40f48e47155e23b405b853d176e02a421b8555019604742d7855d0a76002c0f949d5864e0cc41998a370ad2280436282bb076e36346ee91e30e3e27524c4cab10cbb00345ea83810ee237bc5b9896f05822e8c32e8321064e0cc41998a3914ce280c9aa83b71c5e2aec7fc853111da262232ec38117aa2e8c4a789970ee217747bc84c7137a214460482c1169609bc3e681d90cba21922cfc8511c6e1b7c5f041d98b6e320c0ec911a82a72f541c0877116e625bc7bc84c70dda26f460482c102a62e8c2ee8997129e2fdc5a581e904de1f3455f89751c8e1e4c55d8a6711da167c12b8c8297ef0e045ea815317461dc40068def0662299c3c98abe82a72f541c08771001a37bc555815306622fdc2b4415396e6054c5fbc7931565054e5ea8aab1b92252c1c087711ef2131c4de8c09169609bc3e487ff0fa2207c428856902a607ca5f0ce1106e12dce32b8b72924330241c082c1066232244b28920973b0e044654b9b8a6223b2006c00d16e72f540188f788cbb09bc823865c919700c43ba476588721482006cbd50f0e00344658a370eca00cc5558ba10b0616747fc8a01247229945a7c78f1bc924d69708934801b1d9401988cb05823a845d085d10b0616642ce8997129e28e454e8a0314f614c4432800d1576192c4c4400d8a620b044328c09064a2d2c0ee81e907023c6407987650b32160c32b89bd10a219f43578677086238941058fc31092202c1c381a71e3a3f4c00648cb80662f5426f8abf1d7e2aca3b2cc0917aa1b243b283211ef2232c5a54b43a53628da5a0cd230ce526f65ea89bd13d6274c0198ebf13ad26f64de8bd5008e3de2597c6b91b1926f64e98bd5137a3de2592cb9b23dd26f63768ea10ba2275c4de89e695df240443d8f02937b26f41938331066626ec4e189b30d8a0aec3ce8d4d1bba0eca4dec9bd139630245a58b2503d210e4218910f0ce927361938333137626cc15d83b71a9926f65ea87870bae274a4bcc9db209a277a32ec65d1ded130e26284c30ee921c6037806b0be9100e20185c11d7212ec20384e5084a21c422b49398b963e6a463c75111f620ac73e8d2924d63d52458c37b00f91ede20787b69107102434b48798bfa36e241ec649100b0b343f147af8f5e1f3440287a708023c3a3efc6f91eea467a3c6ca0b14de29046508aa48ee7146421a84a68ed72c6c54646c78d8e20923b1c10d1e651d761818cb48db3037c2144019816e0062078c0f101da2c0a36bc79f25a919364de86988993225487944118822132227ec6151a9d125627e8d2715ae00cc5598abf15be17443268a270dae1b645b08a6f18c6244444a8d09152a12545e546d989fa2b5c32686d715be289c0198d270482290419286071566349c3c78113175216ac54a46d795be2acc0198abf0ba2349c1208aa516be17e4298811325862d845208d111926227c36b922a8c9b2acc0198abf09fa2b5c56f85d11a4e2e5c53781b10c9a2a942fc85310c3a22dc5ea88550b821b646c48a588c9b13f43268b9d067e00cc55f8b9715be2acc2e88bcb0b1a2a542959147122222542a292bd257d193627e8b9715ae2b7c5598033157e1744693864d14b11c9666f8a6e802f17e400b46ef8a5623b2326ca4114de0b1c892837b1a2e21745ea885121021dca303ca4114de0ca45a14273982220ac1398668831f03c40c745b98d8e2b2227ec6bd09f915be2ca8c1e8ad329942e88a7289fb2b7c36986a30482349c56b8a8315a200cc5598abf0ba213f408986c9159215a45379147139a06c41bd8911152a32f48a888c5154a103c7d0858318da32ac4b481e9195e12442f945698c961a8c3868b83076e1e3c3c485f7047e3eec2b7820b154a14c469f44fd948213f46938a4114de0ca40198241168513f656886d3150600cc55f8adf1566174456b864b13ce257c4d386a30f1e044c16386c906b643845648b3f152a13f43b18a270b0615a455245b38bf2324a2d1c38109c5167e4288bd506f62f9c2db83708a470e4476c8f2c8a0f0ecc00a91ff0442475224ec6bf18b51256019824106420d245a1442985f2081c49c82f6863b17e453243098c0618143ec42f38bf2387436a42438bf6173c283861a84734c0c52140ad9826220a033c60b0aea4b3c7f24033815a00cc364806682c701c47ea863709a2154a056c03300ce1b3c121878d00661d8c056878102c642dc392835b116208e2150ccd3141d03d62988f38815b1e34019876306b602b40b1878d0066019c07a82430d9e4b2c150860b05e610a455242f3965e044a150c78921d24b6a121c0330d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d40398055012a01440299039136a499c35288fb1202240c6088b2b180604bc05b868705fa07a4185820b045e08d44f3851f09311a1e06d9267120a1eec1ba89e713021a1a3fcc9b30676036c049807700ea01cc02a809500a2014c3fc81150b262b1c9608aef207226d493386a50c8623ec4818c11180604bc05b82f903d233943344aef80a60154039807500ee014456392c101b6024c04a80e910fe04b44da8c031206499a563c33b09e121fe19d8225207e1afc61b41159366036c049807700ea01cc02a809500a2014c4e3887f207e40e40cc80e91f960454096911f1806484c48192c112cb1aac3ab487f938e036c049807700ea01cc02a809500a2014c4da86a923de21fc43d87fd120204bc93380b72426276a3fcc0db012601dc03a807300aa0254028809900a615fc0da87fb0c120aa42ba85771aae271c22280e9136a1aa424487f902591fee06d8093012a00545da822107460ecc18589c301d246943fd812c81b7036c4e1832b1376279c4b289df13ab08946a8496581b6270c19589bb066226dc19a89b312ca2b1c4e78af5097e0ef48428e3b13de2e844ea4ac793a6036c4e18331136e25944eb8321012a02642fc8621117220e45fd8949195a271c490c4f113b5036e4f389ef01b626dc19389bb066626cc4b2892113ad273604a80991dae1dc2490c2bb012a02643c980cb20ce274c2fb83750ba233cc3b840db92ca275c4e98ac713760cb44d98043138e27bc49089cd0d56036c1cc90af13b524862e889210ea12b1e4e9896513ae01dc03a807300aa014402983b7207e27bc4da85d113ab25944eb8321237a22e445b8bfb17aa32b43b889db06ea0d924e6c6a30d56276c1818f3092cb0c844b289bb064e0cb419589b71366270c0e589e7135b0aec281c8290a06407428e879d234e0eec40080150c7a136c7f1496592ca26cc1998335136e270c4f389818f3a246a4b8c795076e31546eb496593ce0c844aa89b70662270c3ce89cc92ab02b449d896512aa276c7f486a30d662c943a8496592ca1b444f3496581a2279a4aac9cb138e1aac3a8841f15dd24ee06f8cfb040240a2490c903117646f246ec0e926391bf61c5925e8d2b10ac2a94687a4be270a2cfc9ad0ea114fe079812c8a473e1c30e4503869e0fea27bc4f70bba176c3e844f78ee21db41c786f90fa1131e0388fd517f910ee3648fe884130d6c3cc82bb0d9e2f0c6bc824f03ca08221e6c44f01e60c9458583691f86323478e91b912aa47d2137c3030e0244d20eec5f111790766207855a82f73c3402f8593130105ae0e583fb0a2e37743a18ddf00be0f320b2c2bb0f3a3532047cbd5070200140478ab31b6a2a52047cc0905822f54054800502d605ec9058b8507021dc40b289bd1ef2131c5a5826f00ba23743e686190a7a17b44d38a6f011e248437e417b800a003456e416b800a003456e800515ae027e0548795000a0b4404f8321064e0ccc5208a0b076e072c6a6816b07ea42a415a900b0742200400a8dd702f613dc31e409f9812027c5a54153a5fa375a04fc0051566257c4d3808f937a2f541c08f790ee217740ec936c800b02a44de8c0917aa0e041608f790ee21bb42638153013e1bdc018808f170a2d2c174816526da017446e81dd000a10ec4c98db5131510ee16081d9151614fc05f8ecd10c9001637b84c7000a1a540ec853f151507760548bd51ef21bb40a9809f00620774047c79106420aec3628b870e7a1c7c00a83bb011d07765ea8f790a7a1bdc1c08c9b0ee2131c30c89bd18120b045c28b4b02ca17b49b6881d03b200140f941d9898e26f442883810582167c0ec886482a72f547bc86ed01520034160893b03ba00c456c86f70876054c1978523141a1c5c281415397aa0e043b8800d03ba2e2c7bc803115b2172c37680a918120b045a582e903d202dc7238f4f02a5148e1978a0d026a140e9328152887700344de885118120e041608a430a820e940f491830d0e391c12b850283bb24ec21d8bd507021dc47bc84c701521e444de885118120b041988c8910ca2e1417481650a4625940ee87cd12ea23b432886df00620dac1b883a3074a02943d3899f12f61c5c3568970927710ec5ea83810ee23de426389bd058224ec4c18a6510ca29b42cfc6530dee167a21dcbd507021dc42e580a90f22214416089d50876299429885b714c60db4305857f0f5a0e8c683863b11e6145c0c891f093ab2f541c087711ef2131c0548619001a26f44288c09058227545c5833119122e14174816504de14fc2f687cd131607624eacbd507021dc42e580a90f2214f44ea860b0afe1eb431d81911f923d3a4eac0a90c3200344ea8bd507021dc47bc84c7137a214460482c1066232245c2816504de17b43e68531131e0762399c7910e6615fc3948d0693ab2ad42988aa69313145c96e496f8c862a7a399c7910c1623cc2bf87ad18a2341c2ba85530332145c39992dd1851256e2bf81b491c7162c661472d8e3e200438e872d0029054e0a98ab48fd326ac4b18b028c5b182c47983bd077e32dc81a831520d1140e46c88511356258c55a8a4315a638dc0a6814f1c223f4c37a80d888171e443c48d95170e145c15c83e11faa18f204fc0a9001a26f44288c0917aa0e04160840b00622ac44d1895b158e027c3ba8b4b0bb617740f787cd03b2483c35c849ba17a) (ReplayFast.packedGroup 6 0x36c00589eb0f2e279a06dc02d1386002c4f5807300ea014c03b805100aa367c6cc8bc9138e4b044e589d301b6275c2c48769054b1b3c4f340db883e01cc03a805300ee014402a8093136a1a9c04c85cd102235aa016c00b13d600b42c480da805b002c4f589e70d9e00b43cc8bc10b1a3794027820885230c8c42d40db805a279a049c9ef0126270c00589eb0066275c4e985d101b64bdc4f340db801627ac1908355136e111c37e409380162f744f5400b87d6014c02a807300ea01dc02882a52582024c4f386ab138e002c4e180978f3a1fba005c9ef00a60154039807500ee014415292c101261aac4e389e70a3e1a8c00589bb01b6025c1ff87910e7626fc376829087ff014c02a807300ea01dc02882a52582024c4f386a50e2e277a049c0db0ea623ec47c8b0b00a60154039807500ee014415292c113c619145ea80930416002c4dd80db137e0b1c188886513a603a429585311396273c3d689d70d0227ba152c9e7001626ec06d809707fe270c15286ed13de0a444df42a587fe270c1f586c50126082c00589bb01b6025c04a82a507460f3c42f88450c550a963c88eb71bae1c5c152822c87ff0fac362809300161e741ff8d8d1d6e1c5c11681e50e590ffe1f5879d0d3a272c36282bb16ba024c105800b1376036c380826f1faa26cc39989cf07fe03cc3f98b0b1f860c4c8da89b68d3b036c3aa83eb0d8a1a744e1879d05762d7447d8bd51056274c4f78c911b6a02dc1ba9107235a26dc06289b28d3b23e458580930416002c4dd80db0c5735f44df43eb93ae274c06d8755120622ec8de85d113dd0a960f2867481271fec049425b8a2e0052097c5ef1e01019e3ca80668127096c4e3807300ea014c03b805100aa26d4354800b1376279c34e89bf01260e8c1d2812f1385024e00589bb054a275c4df82c707d6273c305825b138e1aa404c809301b61d64480887b0912111447c8b0b11a20c3a097c25b01b61d64480887b1e06103c4e3809901261224222890318060fac4e782a513ae002c4dd809510520aec3ce89b3009e04bc124824d016e07a41a689b70d3e03141ba89cb07ee15fc2ba862b0ab51a76039807500a601dc0288055136a279c12d89c70d52036c3ac890110f6240c60183eb139e0a944eb86c52582182c3fc43eb84b6271c2ae80db012601dc03a807300aa014404c805307d64b043558755120221ec8f78489088a1a7435c89e687d7096c4e380db012602643aa890110f62084222844f20aa277a152c3eb04b6271c06d809301321d54480887b054a1114410c4890d52277c3fdcd5113cd0a9612d89c7054a17dc06d8755120221ec4818c030ff2276c04c80951176188c2e5807700ea01cc02a805100a641544da86a91e06103c3fd89cb0b9a274a3fdc9cf01b6024c04a85750b0a15647b689b28ff3273c12d89c701b6024c04a80990d56251424489cb088a15d42c288dd0af9096e4f3825b185e277a3f7c6d10a3e35bc4008bb91e1a0aec38e80150386042c02f863c84b7096c4e189ef01b61ddc00589bb01b6025c4d889be84b7096c4df453f857614fa12dc9ef13ce1b443fc82bb00ee01d4039805500a2014c47d8c11011e26dc1a6825b048e4b040f486a500f22d123b9c08f176514fe1ac8f88893303a48e844238bae33121ffc00b1376036c04980950a7d0fae22a82a581b63aaa08ac1cb068216843658beb009a374493781050ee601c40bb8179273200542898d7507d5002e00589b713de26fc06d89bd176503f647d92668017024c03b807500e60154028809900a60cec005895513ae03f44e18043138e1fe4480887b022a122c20782a5258225144e58f4b01be15641ba85cb139a27ba152c33b001625544eb820522662dec1ba89cb13de17844e64115801603f44e18043138e1aa4355897881fb0cec005895513ae036c3fc8097012a0264481890511761eec92f83cf06ea0e8c3d98af51396273c69b89d280170cec00589db09e2036c4d980950126002c4ed9213016e04bc6018903067601dc03a807300aa014402989c7022a0a9460c89b4801726cc16882ff01b6024c039809500a2002c4e381150d5625142ae87571206300c097812d019a028c7e880fc801726cc19d82ff01b6024c03b807500e6015404a805100a611d424c8423136a499c352800b11f6240448189cf18222cac601812f025a028c1ff44239366089481f903903321fec7fd89e680170b4406d809300ea015404a805124ce1a9432188fb1202240c6088b2b180604bc06680b70fca1fac17c882110da07a43348423001611441098bae893312644eb89b301b6024c03b807500e6015404a805100a61fe447d8901120630445958c03117604bc09680bb01d240e44da86a507fe273c70484558bf2274a1ffc07300ea014c03b805100aa03a481c89b505a20bfc4b589230aba03f418587ed0fde082c40d8e6d10e62ebc22a800b07fe3e5a3fcc0db0ea912664d9807700ea01cc02a805100a61fe44e58921124a4b044a289c70b0e126408887fb0c123e7a4a2c0db0126026420f86ab260a1d5a492c9210ff226cc19d80db012601dc03a807300aa02540288053040a0a9490989251f5224ac4da80b70442251409785771806161c4818c19138d248619d8115124204544d980db0126025424c80e90d0f3084096449993660cec06d809300ee)) (q (ReplayFast.packedGroup 6 0x1fcc1b48ee0841301544c7898b0a5202644cf80370072107c03180c512ee426c4d3405580aa0c1c4b98099133e036c01d80370072369c35e849312ee2ea44bd933f07de262a02ac099133e036c7058307009e08246d38055134d0fae97b89a6860f02644cf80db0b221af491e4209841202644cf86af134e1e2c38b8ba90c9908264c98099133e2e642c489970d5e213c4b98bcb131600dc01c820911361ff49468977018a04ac192830712f50826715809fa51a25da04cc09f07d602644c7820907fe266c3539299130d0ffe04c898f013e0fac10486a31752262c01d803700721d843af83210b2225cc94d913112f625dc1f7c2bf192d082610483ff23420fbc4cd88d51096234c43e809f07d602644c78037007a157c5e48d9f131639cc4c3455f86420d2417743ffa3420fbc4cd88d310fa02644c7809f07d600dc01e897725320d544c38bc91ce6262a1f7c09f07d60fbc898897687df2354425809f07d60fbc17783211b310fbe04f83eb2535027e4d583eb0132263c01d803d134e027c4b983ef1346192c1ff834306b20aec2af884716561a44347870d0d461aa46c687431b76261c28a8d952665157e4bd843f807600e418882c712fd0d0e1a183b71c5d0ffe04c898f07d6268c32589930cfa0ffc4bd832712ee010c30f897f130e26bc4cd8031261a0b1c59f91a1131623348468c11081e26121ffc10907fe032a1f7c09f12e626ac04c898f13060fbc195897b0212499483b8727090625fc4c38e3b135e1aa45d0914a87df027c4b989ab007600f421f8d8713361d544808b2b07de25ec04c898f0e4e261c354820923410fbe47c8b0b0cfa00ec01c82ff07de1a8c3548fc3130e25dc026928a887f260c04f89730132263c932897b12fe0e942af409f9356269c1f5843f013e260c343862b132d1a1e01b803903621a1a315c099131e0fac4d589a70d3a10fc01d803d11e61c344d1864b0c551a764d5809f13060fac4d3843f023a264c04c898f07461a744bd83bf077a25fc2418015135e2f441bd89970a2e407c2bf8755208a262a34ec9ab07d6269c21f809f0abf00e44d5803b0626212c4828aed1305027e1f589a7087e264c04c898f007600e44d1864b013e182c4bf869d07460edc6ca897b0a2e0c4c79f89af108614ac047898b0abe25da34ec099131e25fc30591f907d6268c325803b007a115447980150e1a26bc0e18691119a023c5e98976813f0fac4d3843f007600e404f897b12fe0b1c42b87548c573e7434844558c2645e204fc3b707d6269c21f811d006e00e47918341057625dc1fc81a1025a268c4d7897f013e1fd221fc11d065a0ccc19a897b12ee260c48d8f2287ff22ac24143ef807600e422a43eb887e036c4d5803b007a0fac1f7899a87d70fac4d383ff12ee187e1a68365088f1b141028399117910fe1f583ff12ee036c4d586a30d521a944d38987133608141a68365203a1bfc6e743eb935e036c4d5803b007a10fc4c183ff12ee036c4d58099131e266c1f58335065625cc73f897a87d7266c1f5898b01b626ac4c184471326175c03e837b12fd115648088f916562c2c7f391a0888f264c2eb852b01b626ac1ff89770d4608143aa88fb10562f542a18b370ed90fae06d898307fe25dc04c898f0072111c1f588f9161611544bd85a7996625fa2b5c58116f1115606d89ab007a00ec6c3899b07d6240c60183ff12ee00dc01c8205242633ec05b812b12e5111e4c189ab066a0cac4b9897b15ea1dfc71d43ff81b626ac4c989a70f221e4c4cb8983135e17441988c6312222fec1f5c0db1d2902661f5809901b71e2c4d34099932614c401c803d07d6074c2b5889f105600cc4cb809901b6266c35389a7130e35e48088db3135e25dc4c5883f12e5036e4c98531007200f41f581d30ad6229c42580db0ec20c8494d8cc105de25da1f5c9930a623b8404c89ab0d4a266c4d389af07fe1bfc44f880b12060fac4d58205194e35921ffc9af01321a944cd86a9130e264c06d83ff16de262a1ffc55d0f8a175c44f882b198a103c33d820507d725dc152c08f12fd02664c98531007600e401e80991356074c2b588a316561a3c104c64b1345074e2fc82088133264c298809881b7264c06d89ab134e1b344c3803d00761a8c0e9899b175e234c4058949041300cc4cb41d381b626ac36089a681b7264c29886a30133472c77040958d6e312a049cdf9143d01de3688d8c80eb49ec039c4f30e8501566de820880a719dc2048b3a80a3120c8474045a5762afa016c5e91bf5009600580251da6012a00cc00b004a00dc58b400b93a601144f7802d139e01cc03a805300ee014402a8093136a002c4f58095013214c406d89d708aa34042e8861f137622e445b8cbd112a2f544e3901913961dc47158b2306ea00644db40db801600cc4f540459366074c4e589ef001627ac04989d30bae0d7c039807500a601dc0288055136a00b44e78095013200cc4eb84551a6e32f445c89c7008a20e42d28bed0f1e1e2c06d41d3801627ac1af8fb713cd036e75d81d2805b27bc00589eb01b60d544db834913760afc1af89b3064200b44e1838b0dfa217c42e883b17aa0ba463080b713963d8c6b440db801627ac06d82a51795036e06d89d7005a270c00589eb1396274c2e691bd117222dc44a8bd513de32446da8c63016e0dd42d389b681b7) (q (ReplayFast.packedGroup 6 0x1e8e0098e008f43004c745479b8026426225ac00b002612d23bfc00b002647621cac00b07291da60098cbe8dfb002c00991808daf002c0098c988d77002c0098b12875f002c00983ae8d5f004c0058e108d3b004c7b746918016004c5d246878026002c70146698026320a0c6c01303191936009800b1e2d18b6009800b13b118ae00589c88bdb004c73545a7802639022c4c00b0bd906ce00981b28ac7004c0058e6e8abf004c3d5455180261e8a2a5c01300162c62242c0130f4d10fe00987a08853004c0058b0087ff004c00587d887df002c00987d487d7004c00587b080f7004c005807a86bb002c3e8405d8016017218ec00b0f990c5e00587ca85df002c3e442a580162ca2113ca67063a298a104c89d0ed9074e7d08acd15324c44716866883771c7c479417b8d6e33da09ccc530c7904c618d88ff062d04367ea85931279027e7ea8f4e813b448452d4099869a3fa203ccd7b223d01560df8107028100f609882f68077163c2ba403998d62a5201bc7950c1618ea009c055135604e44c18013006e00e40e9897b065a010c4b94039806e0c840098139130601544d58099133e25dc193897b0d7e08948274037844e00dc00982ef135e04e44c1805500f226aa01bc9af006e265c01e88fb17aa36a44c94037934e004c01d85930272260c04c899f05761e7428f8bb90e36070c0bd8e4b0c7d004e04c899f002604e44c1803b006e02144bb4037935e00dc01c403d80aa3a5201cc05513561d544d38139130602644cf805513560c9c828897a806f0a9447d4013934e261c00980551356266c3558039007a00dc4c7875111f20da42b38531132500de09c8983130e004c01b89970f3a00ec04c899f0afe027c0e1860d0c7604bc2bb85751faa17c4083819908d20ae41fb843d021a407404e855682fb18246ab409f8132267c4c38013006e265c09c89830d72381201bc99b00aa26ac4d78c0d11f62f544c980471b51004e4c38099133e00dc01e86ad0ce6103c1ae899700261c6c04f85051c6212146028877131e0da4104409f8132267c356813920be260a009c013007602644cf86ad0ce610c4723892d013e04e44c1803b03f2080c03881bb02f9027e04c899f007624b44d78139130601544d5901d12ee25fc04788fb0eaa320404f435d8132267c3568013007619cc2188e47125a26bc09c898300aa26ac70281c3040601c40fc80d702fa40a480e897312ee25fc640808f11f505f606b810f02f9004e01d8099133e1ab433985510a960d742e58e4703d226bc4bf801326ea25da1aec139130600ec02a89ab064210a44bb8333013f027c4b942ef8076263c04c899f0d62408a0e9c139130602644cf81d31dc904e602a89ab027225ec195828d00aa26ac09c897b065600e42d341398132267c01d805513560bbc4b9813906420cc44bb822516f60c2c837900d03ee00548c681d325cd04e609c898f044f264c2988055044e26aa183c79f062d0bbe4c98139131e14c402a89ab066a089e77a8ee0827301544d58139132e089c4b983350d0d089e04c899f0076161471d822700a104e604c899f00761eb482e862d134d03961908fe8813f02644cf86b900aa26ac030897b064e25dc031c20520a5018635c8225026a0394831871a807701844c7898b00aa26ac04c899f007600dc01c809f12ee018c4c38b5701b625ec4b982fb07dd018e1778063132e027c4bb8099133e262c02a89ab134e1c5c355899b26a625ec4d7813912fd0bbe03189971316264c2e680551356027c4bb8061131e14ac04c899f19b225cc84a897b064e1d5c58682ee83a702640e9899e80c702644cf806303a71ae44d34063931601844c7809f12ee02644cf860b160e261c02a89ab03a625cc199806283a7162c028872317bd018e4c9852b0132267c01b8039018a018c095841f0fe6266c58582ef13320efc49840db8d7e118c2c78578813f01844c78099133e027c47a89a6813f262c04f89930a5602644cf8055135600dc01e898701b6150c44b887b090e1a8c355899b134e081438b805326c5027e0e9899280c3264c4c58055135615743e2889f105601844bd809f065a0cac1938973130625dc021898701b633140e9c5d7135d036e04c899f081e107c5a6899a813f15743e288a7109610fa030c55d131601544d587c51016240c3aa898b0132267c030900f130501861908055135602644cf8335066225cc4bb8061207e261c806906d20e901862ae805513561f14451887b0132267c01b803d26aa266c3558e7280ab01844cb809f06d20154104898e813f027c4c380db13061e6c06d8983112202644cf809f130e1aec4cb8b970f1e264c4bb8e0d131638ac4b9835d1cf1036e3f9809f130e01544c78099133e00ec01c80db12f601844cb81d312e624644bb82bf06460c44424880b041300e436a899283a700dc01c81b1065204b206dc099133e027c4c386bb0dad018604f898700c2269a04fc09f00aa263c04c899f006e00e401e89a7177e26bc4cb878b25ee264c0b083210a62074c4b98563113e229c3fe812d0362260c1a88977001a25fa04fc09f12e6036c4cb923f134d036e4c580db1336107c02a898f0a5200e401e89af1e3622441b4856303a6264a06dc09f12e6036c93c409f813e0c8404c83eb133d027e02a898f131608244cd809f0a5200dc01c80c50256) (ReplayFast.packedGroup 6 0x442d581128fbf2afc3c592790a7a2afc9588cf90f1629ec55c889b26022aea0edd28d05a2299c29e88271576004467c8ab914f61a9c32187df0a5614f4582894f1e9a317c6af9231112a1bec0ed8911199207c244dca9d0ebe333a413d09b157d1dae3b58a388d8f27ec4fe8a0524e2280c296c5cd2461138e46b87e30dca1b9c16683e3895a12a4129883e86c32a645d08d6a855f0d6c35e83e3266d0a862cc8d9c802f00cc0088ac30542005c1578a4506c236ac554853109c6243c5a78a0f199a29ca271c5cb1d662e821b0c017054233b436342af95be209c5b08a730542005c2968a0f00662b0c008878b202230044cf8fb117422a646d58c9d1455005e41382a100662b0c1b08a0f09c616342cc8dab15522e8454c8c15002e29145b08a73193a28ac73d833f0f160aba271c8271ab62b7a1b0c2a124ea2b7a00bc82700662b0c00880171ea229cc5cb8a2a8543044c0088361155214c40198dab15be1e2c3678b6309be1d845398a4506be0a821b0cadf0fe62b543c5801100662b6c325882717523ec45d08a9909c6137c71683612459209e3678ade8fe71e2c01986b50e2e4bdc6028699046e49ea271c6c9134e48d450787f3153200cc5a78a73158600449468a2b1c56226c4138adf09be2914089837709c5269e00887f3153214ac0198ba11b5626ac88c889f10562b7c949878b24f247ea3f9c6c91366269c00889b3155214c40198dab0d9234f45a78a732232229c4258ced253644c452287f3221926ce3648ced175126ae36489a789de2b7a233c467212d239e37f92428ebf1d7c95d899a916b0dec089475f802200343c5875f154921f605f80c7107d1fce1d2811287db0fbc47f400d82261fcc6c2909f002235e41f68227074a1d84190835f10fa2a7450f9007001a210a43ec7c517a227fa3f9cabf154a1f162fc801087db1b3c1f686cf157d1e5e1af90068ebf17e455f407585761ae403a8696860b43044668305175d1b0692c862a8bff0eec8f145b591f623e46df8b0b0f8914461a7930a8287034c8ee8142899703741ac84ca89d31c3461544d3809a0d4c74f85b488b70d7441a4433809a0d1c13b8015044209340388433094e134c2a9442b820a2be213bc04d068e144403884e90856093410e918d08b509361258277049914462198511094d0f361a38dd084d70e341358dd481a31b44068429180221d4455a40118022239c0198ba08023004450089ab1a79004643e89a710fa3d9c50e8ab30f2e2abc51b83250d822ab443e8c1d14f21d7c08e88e712961b3c95d8ab7175229942f285e7153624a40d883cd0522242c45a87f307560eb400885ff003204b23cbc87d0ebe1af45e684931752299451b8a9b156e48e4089475f95561e5c2ca89ab0ebd239e55988e7151621f47b48a010d9e4aec6c28ab717521d7c5328a37153616545559239149d26be1c7831691cf21f44738a1d134f35e455948e791ce280443e89a70b2249f455949a7956e1b0455688e7140221f46d98a79083e428c44a89110f0e293a473c8e7143a4a4c55948e7818a1b0455689a714f239644738ab693571b3c55949a7956e03144738c790a8a2a6c3a592b706420d6c762838b14c9239e44a891115664aec6318a648d831b0443ec78b15650af62c88818831b0c5c0c64297840a1b241aa824b049e0a5c7b582bd195e4a223cbc79715651b066f28a6500662aac55986c1156e1d841909279140206c4527837b10fa2a6c5d48a8b17421dc43988911074a225451b8d09133e287243ecde514ca2adc5278033155649e4500923916850fae1f588e687ff0234044861684270ffc5c88212836f1d2c5a4836910f904ae095812d07de05740db48418f9e3ad40d641cd839a21022b9ce711a9e2e0435b87190ae5268e36190228ff3095412987f8933f1e2c87c499b87da2afa4ccca3113f629dc53d923914bd265e7e281931327064418c486f80ba21ba0cec19d1c1d263e309907893170d4c8484987810615524c2caad213a28ea4c1d1ed1421224e06f88928b1310e42c4497f80f63ed2277d2f70f161c5c277936309e64c9a4bdc06b26ca09dc45e49798d8a25de19d8fe892eb1c5c9b1403f877a00fa312c57f0c4925ce10286cb1d1125be602871b1c7a00524b5c6c31d112556554857f1585251650b8f79149119ee046834107662ec22c4c6ff0cf5059e13681670b1124c66568274924b31a40a0492395b228941938a3e828300c43b6413f828208f409f48e9821241cc474421985f60862490c7931a29246604e87e291ff1bdc37a82ee91bb2b0455385f9156923562e485c50cd2174c18e48c795c237bc7628a28913b0eec0b68c8e912f23e41b48901165621f68f5856690e7331c693486d890a0ffa42fcb651541216e1c492f890af286c2988a1c909f36dc548484792de2a8241fc43f05dd13de1f782ee8017002c27b43cd80160f323f4c00b0fd1208600589748027004c00588c69023002c6ff47af8026002c3d747bf8026002c3df43098026002c18447fd8026002c85940f18026002c078477b8026002c3bd47fb8026002c7e947f98016004c80040098026002c00447d98026002c7b947d58026002c5d647d18026002c7aa47cd8016004c8d141f1801607c23e5c01300164d423e4c00b26d91f1600590b88f63002c6b147ab8026328a3d3c0131c35)))) (q (q (ReplayFast.packedGroup 6 0x28c75842fb8f2200cc56983b907760edc17d8a55002a28f40e581c907c21c7428b82c7140e3f8c3a1832d06061a8c86383d707ba4a1c57d43dd80662b4c55787330ad90f5e17d81c907720eec00a851707c23f8c56a80330f221c743a186a3076e28f456981cb140e0cb41ee83d714aa470c17a8a23011e32ea17dca55076e28f416383b90776005428b871d155e20041d1879100662b4c31e863f07aa0bec7ea85f10b2e15fc77d8303140e2a84863832d01e90f561dc83bb002a0f5402f8fe285f71e4456a8a55076e00cc5698217057646b451182fb162104ae23e812a8adb203c550450180f620d2272c2030993164c7ea8e8284ef09dc98c8014896b12a42ea85c0880f0d646f043f5857646b21f3c3f10e6e0fd21e2cf2705dd0d8e0ef821280d30e2c488883b1fd60cbc4628643122e1eec35386650c9a2f1420a81ef03da10fc416806905dd0a7651280c51411076e00a8609203d06a60e081050289054600a85170c1245da00ec01d23b900f6019803d02a206a40ed824114160a742c692230c0d0a7601e836303b6054480481a91365076e0d4815106c600f43af8113002214ac29e8ad1154a29041208a0b25de324c5cb92230c8616e42d441a9a52605461b1803d002214ac0a881a903b6288c1e292fb0b2234ec51288ed10ba2d3c14e43c5944e076e0d48b4f080e06a40a8803d03b6178429e84b525f6310c2c883e7267e41841e28860896b101c01e80110a56076c2f0853d048212d44d383c5857e004429581db112a201c71583c4896b1e64616920c880f06a40a88363007a076c51e8407057e29ac4578a070b224b12203cb4f03510f9e01e81a902a2076c4f8859125f629020d4c1a906c600f48638c43002214ac0ed85e1100e24445ce8112835305441b1803d002214ac0ed85e114462884513878b180234ec959415187ce054401e8363002214ac0ed85e1048206a42038a35153e286c4238a63057e1f8c73b88911ad629da203c1a902a209041f3803d06c61d7c008852b03b6178420384b509922524667889f25ae23b432044c98a56178451e8ac5057e107c668922c896b1e2c6d987c2880f288c5109275199e285a0d4c15104820f9c08e803d06c6004429581db0bc213240d48a23125e49d425a8a168353076c1b1875f002214ac2f08c630716226c89689111216245467a88951072205c45d81a91e3617042e18d371ae64c4c27284070a1a498444387ff104d132651a8a1b108e44121f3c15107ce090225ac9490ffa227a0a8c1db0bc21d7c0a8803d096a284450d853d25223ecc95d915a896b00440a881db1c5622441b4875f0a7a00f42f088951222318c8b08b4f096a261454f44b5802205440ed8e2b11220da43af803d0bc214ac1b1912f0c86310c7774151807a0d8c3af80110a56076c2f0853d13ea281c4f982bf02a2281436386430da62194403889f1222318c8ad91610f162d8a0a8c9f3007a27fc1b18a070ebe00440ed85e10cae2d3c7d9912d18c6113c0a843c58c9628221b1c3630a7a13243af803d002214ac0ed85e10d7a12d432b8b4f251a3ecc3b583c518c627d44ff8911122a0afc44a88391176101440344b58d7a13243af81db0bc212d484d8b970e4a050225ac3630a7a13243af803d002214ac0ed85e117ba3ecc95381411222245444a883b117615142a1920d19be27cc25a88628993076c6f48501006200442f087f30991140635e8501169e1af41b1804f0fe63dac01e933f167911ae23584690ada12ee6ca878886c7267c980403d892600f215ec46b0d4215f201ec1db0bc214f415e875f135600f42d489b706c61e2c39289ab06c61e2c15e803d0a7a16a44db81db0bc2451a0a8c52b0bc214f4488890b112a20e440b8b950a8a150c68190dd0b82170c05284bb08021094325815b0f46219c40387ff05860b344f98a1b111e05421b1c2bd007a14f44d58cff0b5100f64d5834b0b4a00f41b18375116a297c1db878f07ea04dc5e343639356169401e893f057a29dc53f811d0ebe004429581db0bc214f44da8a7d0226190c4dd889f1d721144465891112163bcc4038817107a3a3c16087cf0f364a0a01ec9ab0b4a0af43af81db0bc214f41b1803d136a47a444f89bb97aa232a01ec99f06c60dd41a5811307020dec4da8a6914420edc411803d07e90d8e15e875f002214ac0ed85e10cae35ac4488895102e24442e1811311960d8c86387e2936f1e3c67f49b5869609043c58e56935726ac5c184df116a29ba4d5c4df057a2e0c3af801103b617846da8725922a22ec39244059d722fd42028d368e4b1c946934407908e3ae45fa8d370156101c20242bd89be26ac94e82bd136700440ed85e1006213224d5c2bd0b1a00c426f801103b61784264c4c9257d269e4888c6314dd267e3c58240857b0af44cf84df169e29ba4cfd28d09be004429e8a27078a282a4aec52b1222242c48a8895102e22ec2a285c319be257405280c8929f285c06289fa904f02940ad81508fbf03143fe47999422318c517436586ca2d3421a901c8ed727cc50d8a1117e6227c75441db957e076c3668f3b0f1614f467c80110ebe2a740ed86cd24ea1d84501876b14ce1e6419f8a1f237e4e0a3ccc53d1e1628e49498b1a8ed73c2c3cc8b75171e1daa0edcabf2576299c0ed8a1f0fbe209c501489b8a7a4bcc0084827865e) (q (ReplayFast.packedGroup 6 0x19dc0f48231028a168411c8a2914362864049865a8473227465888c682d30f9409e410f8d2e11141dd8c150746043c019811f02d228ac5548a0f148a323c58e4169a67e34ec0b683d713d21d5447d8bd5011e36d450e410fa67e2bcc0878119807a005a087d33f20c22e8469d8e671a960f5c63f8982804b009435883a31f9e166c21b8b4d16de4b2408792630cba02dc2cc908320461bb43c1879f25fa400c00283bb02324932012c6b116de043c38386b11f9e166c21b8b4d16de4b2408792630cba02dc2cc9083204619dc0f486ed08ea01c477e84b7190e34ec002811915c228ac5548a0f1586297455b8dab1f0232c429880f31d0a21041be8024823304644888906823320e45fd81191f022a9c55a8ac11a22283208cc7550c65043e3588b6f06063f3c2cc8437169a34cc2cd90230dda24740b4823908ba035c08780410cba02d469d85cb01d204640cc87171f820014820820b262a0c44421884b17aa241461d85be84731ac421b867716de4d8c82a87291ba505a638d9002824b0c5461b412383f21acc752412185760fcc10b8d8d03261c6a002c023148628dc002859b0b2616044fa8a3900ba242c47c8c81142229142e88da9028203c6376897280bb28fc5208a45147228d40118a43146e205c84f924113ea24cc2e88c230b8228bc254879309461d4464086a314220aec2ea80870e2e36ea002ca37147e008c5218933146211ac2cb857f13ea28d49208a41000a1c3402e88d7171a0da40d38a4501e21f8c03d8711052a0a3c0918a3d1d8e1bac51684ad09521aec2de8561088a1ae434b407b86d213ac5a4807b11ca1c54354844f02421a3a091c70d0f220a1438888011bae28f449686ad26c634ec9478fd500e203842ac843121c640ac71a90e881e3291451a924109d61c3449987490c8a194c328864b0dc228ec51e86ad0d2e28b4222856701e20a541b591831b2e3f74508412186c61f8a02ed241146a013c4fa8619146228dc0118a43118223e443b846d147a1aa4227864b215a1c443878a11148a08e43ab83210c3e0aec51d8fa103d209141058d211e8a181409286fc800b2904235857f146a165c5188a3f0046290c00288a306d22cac2368497147900162358a410f2215fc9208a350b2e27d45188a3f146e008c5218933034e0174244800502422d245c68817092e28f438b8a2d148a052c2ee83850b8e170c25684ab0bee1e241d1836d0d760b3c166825510d904869208a3513ea28c451b8023148623e42368a3d0d52347424b88d3148a17743ab8123024228b40a5838502d112269208a35146228dc0118a43095212242368a3d0c96125c46688d9148a1bd43724489946e12a449988d7102e28b452285db0dea17042e386e90dca180c0a7825704aa1944436405da48228d45188a370046290c02e8b4911ae2e3424b8a3d0e2e28b452282530dee0e0c37386e90e9219141b88a3b0b7a36b202eca351462008c521846d147a192c24b88cd11b2291437b86e704a628b2002ca3708d6165c4fa8023148615fc51a8a4124821864518893300ba223400288f910ee11b451e86a9089e34745b6850f091204943ab446d91f21e440118a430e2e1ae411c8d8d08da02147c087568473008c11c4005948211ac2bf85970009125e3548cee800b008c5218a45248228d44fa8a31145a190424b90132606375447d86ed134200141728a10892f28b40118a43248228d4518846d0ea2125c47d8005142111b63c88a310046290c35186a9147a1c5c85e82bb123a1a5c2c6846c8c8328b452280231486365c1c08a11092e1aac3548a3b04b228f224bca2d0046290c5a48a3f146e24cc6778751147a23ec32084970dda4dd44d046418c8a096451d449790ca0b3c271446b9482008c32085af147228c451b8a43148a17443268793092e28f438b846b26c628ec3e98140892f28e4522864d0f2628dc2e8802314861aa43a888fb17aa36a40a086ed0d8a0aec24b464d946e17440118a43145e4c0c47d8bd517ce28b2320ca3f0b0a427c9208a351472190447c836922ae28dc47d8bd50c9a28ec3408a448c9b28dc47c8369128211144ba8a40894723ec42a8bd50ba236a4251815e8c83008c5218a31181a28ec4498a11184a1d445178a410d521e4c51e86098e2e01d2303c643175e0a4c10940238c0e27d401180331472182484f8a4121364aec5228a11145e0e2c0d8864d19e918260118de90fe629022cac4150cc9008e3048641147216540118a408c831904522864d8ba20042320c6090c9a181c4fa86a1145e06c43208a450c32182484f8a350c3a22e445b883917aa247c97887988c831904350d2bb1481190652286090c3219043af864d8b06309c6ad8a408c83487451a86090c0e27d451781b1148a33d430e838b116e28445ea9009259a43843b64609946600f452246079482291401e8c7b1465175651e89310c3e29022dfcae1148a4df450745b98b7e1baa2d4c96314520e043ba89111216201c5c685370a720db48c1814d04ae1fea2c6d2e7002915b6262882088fb08441d5830c875b24143dd88f916160eb49bf83ca83070f240c183d087c3145c28e879d2366407410b81930392020464243dd9bbe005201bc58b039600da1ebca43141a296c54b8ab514520c942d541e186560afc47d8c0905d224143dd88f9161607848e88de3063a) (ReplayFast.packedGroup 6 0x112436b887d0bc61efc2a3401f956e007c50e8a4f011e23ec0b441218366188a031d34123b9007e5588011156a049400f8ab700c21d5447d81d709a62acc3518a9b1556018c09f8121004a2fcc545412183ae134c5598011156a049455b80610eaa23ec5ea86a3155a050464d8ba106ea0d3404287930241075e0088ab5024a007c54d82d107862aac4a5837d155a1d4447d88f918222f545858369156e01840a08c9b1f420a9c1488ba10bce0dd40f48511072a433c4948a37058e428418881d71db6097417782c70f56180476d825d0f950a9e37b826d1ba90a462f286f51f35097637b83831ba9007e559861f003e132a03ac7930c11007e00f84b71566004455a804314020cb43ac88fb18222f5430f8ab7024a12240a0840f0b963b2c5d0401f9566007c03a413f8d46004455a8a79009e1aac556834d0576338a031c6a300222ad40218a790d56018c5564075827e1c5c5be813e803f12ec1dc8445156e007c2318aaf09a6192c215890116561a24559870d05661e4c03b834d1a561354999401f89760ee4046829115660a9c3c9807508de007c12e839702cd01d63c981250e4601d225dc445096e004455a856108be118c0218aaf09a62804325832d0eb22404595868915661c34241879309751586559861f099729e41a6801109962ad2148c011156a0a44231869314f20d347f484cb955a1aac60688fb18e62ada148c20b088a2abc269916d1656240414844b789962abc51b84b7041615845598339024a163414889011656435c3868793124216668ef84828b1b042441145618996134e09f8ab2899712dc1128a36827f004409f8ab4896f278451b448fa4ce1a9419088a121ad05a603081688913004455a8aad1562011c4be43d7949e12243c28125156e004455a80610eaa23ec05483d6891308945278ab30e2e24847e08ab714ca2ab4030837b02d223ec5ea8c9b15610496559812500222adc55a8a6500c2293c1bd8dd50dda1224556819705ca2872244c011156a049455b80610eaa23ec5ea865714ca293c236c0311f5911ae13988fa822f147c2c3901e80b70e2c02d81ab022e371c3da82c3105e206c0f944478b2e0cf436c44358d2a261a1ebd03f143904960088ab5024a287455b806107ad10ce28f86c30e7510ae03080110eae2ad21ebc773149d0e1644b875686cb1e7428b851d002a40748fc83b9056644da092cab30f3a0aec0928aaf0e2e42f435c8dbb0e8626248d9412595661e743f78a79156e004455a86190d52187c556864300222ad4030875311f630445568bc517aa252c55880310282326c0928fa0827f2abc30f813e82cf0aec1a683f2824b31d40b3411f869a0d92030cab300c2049408f8a8b070a0f5c53241498292261a178c2f10aa90f960e58597025e4074865438580222ad419a838487af1e440088ab5123628dc19683859276280208fc12500c20c840088ab5023e28dc195832d14ca28040e589ad15650df630f8ab2823f047c092806113022aca08fca4f0a7a0494030832100222ad4532833506f6280408f8c1506fa2ab455980d114f21aac2cf8ab086fb08149099191016e19e47f4840f0d46436a092c01100c22ad41be8a8b174204945568205070a28dc195832d14ca28041eb88fb10562f543b8876d06ea1bb485787b70cf10f5e1028011156a1d44351905315650e160308125155a08140088ab506fa2e848998375070a299419a8a01229a4c1a1c2c2052266111c559412580c20c840088ab5070a1a8c35586a514f22abc1eb8a37207e049481c43d780222ad4195832d14ca010c500438580222ad4555837d15161d4447d8bd51fb62ac21bec01100c22ad41be8a79070a28dc1968a0111262ab460688fb17aa011c06f876f06ea2ba21c2cab300c2004455a837d14f20c844bc8aad181a1aac47d8c7315610df60308011156a0d8c5008335065a299451b8f2315650d8e02181658b36134c8e4406180222ad450e8331064e0ccc5008165146e299450e80610b36132c0ca827715650b262cd84cb032a10ca13bc59b0da209da0cac1bf085501860088a3714ca2ad453c8195155e293c04788fb00c106560088ab514f21aa43a888fb011e293a030c7510d562acc0308aac82cb004455a833314020c9c51b833114ca0594527808f11f6004455a87510d46425455786a91566065453c416580222ad41938a37066229940b282c9201e2aba0b2c011156a0ccc5008327146e0cc453283211566004455a816505761e741d98a4f02d6023c8ce430d85760fea164cc1515362a2c0088ab5064e28dc1988a6517422ac4325828f12221dc4559837505761e4c833428f912a201c16b8b68850b3ef4164830c84731b2c7e7419780222ad4198875511f6023c55b416980221d5455a413f8d4a2ab2056c33d0159047e0088ab506420cac0568a3680731e0c01c410f95322a5c63f8a6080734bf480183bb032606640cb86b10d2e1174222908b043e00943d28c15126a00e45758205023642ec2478d6d016a4a343be8321016e047c993863f15ba2e846354039a5fa400c1dd819303321ac434b845d2116087c01287a5182a24d4087890f009a4c540b484352176123c09f9203016e033c11b85f500e218e49b28ba100722b720b4d08b0d621a5c97e90030332064c1dd80250f4a043c4879315009a34ec2228169016e))) (q (ReplayFast.packedGroup 6 0x299c5398569007901163519355044a29a4355830714bd00f60068ae500220cc453386a914be1c9c0268a63044e05b4006853106621aa452f83210ee233d448881a11072250436a867f01d20a3c0a2859b021d00ce0068ac114e228345148ae1065e2f42011ca471426297463f81d6802f0b1c7a0400d807a11d4019804502324cf40278241001a0a5c1438023052e09041358011002e044c6938aa515ae48145644297a51a00ca143cb55055e2f3208cc11904d62b42120c11904d62b4401980450b06352200bc045001a00cc00b85832445005e0068033008a15bc3af8016823304641358d2682330464135800d006601141a880110f1e14c414b4119823a19f40068033008a15bc01e847502321e3c5cb8287004627841db823b270a090214bcbc91549046600680330f1e0464321913104d62b2208cc03d089e003401980450ade157400b875f18e2228c595889f172e1a8c0088855023217442e0918b0226170c0a68d43225634fc14984e7042504660068033008a15bc2ae80170ebe2e5c351803d04d62d3c55c8643092a350a022c119008900ce0198bdd001909ae95d800c8067046401980459b260032019c045001a005c95d803300222b4401e8113154a252401a8a26808b160c2ae803d08ea00341438b83004500ce0198045001901a644f8c70807b01a41358a75007a2a1a135c26b004626dc006426b80d20a5c366826a852f00343c782a1104a0a5a150cdb100190a5e60a800d172e00cc00b8113007a1d7c54489fd143200d46634241801a0d1418c82a70f7905861d882a480d3003495d835b05422a0a01ac08f113d00360068a6f0482004400b8113006a008c191800d06922d646934035823200d40b0800d052e0d24089833f002229bc6938a27240e257c54a85831032005c8708ac900d22e8a19fc00d067e4064541433f801a2a52120c00d052e289a0c0c44f0a62359a0b0c00d052e00cc1208b5e806b124c568800d801a4bdc01a816106be136a0b0c00d25ee005c1a480110ba20d2c2bd8de90fe500d626f80170066003435a878b17521d7c0b09011069200442e8829702da044c0118d3b133213bc01a81810eea244448b848b0f7627fc68b8a62801b0cfc00b8297069200cc089801120221e2c36e85830b3a361401189990b1a0a1c298844f001a260a19fc017007a00cc14b8a19067e137c26d433f8226005c047889f007a249c2c885a5182a37dc8944297869200cc08983d7052e0d5c1aa8da5002e0cfc01e8ba1152229d45308be70022244441c894925622a221aac241052d0cfe239829787ae0d24089833f06aa10ec9498495052e431c00885bd1796005c87086a314de17441bd8d891222244c48a8917119e236c45d87bb14162b5c37286e71a2e12ac12b8255150606c42e88d4515a22b2430e872f0bfa11dc109868c8b7b4a4c135429786aa0cfc02786c9248a0a5a21dc355069200cc008929314de005c3af85d10876438481688b725e916365358a0724722a8219fc1190b7a0cfc978858c8b7b0f5c019835525e24adc4fe8c151bee434226dc01709b600f4950458d8066005c5d0803d0af63a44670457b806600f40898a6117ce245445d834913fa06c43af861c8ac323542e785c48a231b9c3fc86e487af0f5c288909b1549144635e8017007a0d2408992a309260d545e58a6113fa44749508bd10021136e00b803d0066044c88e8af287af136c00b803d07ad136e99e84932136008c008853106921f14439855d0226229c425878c8693005c0198349007a2a342c186dd0a210d262b0801700662a74089834906aa136c3cb45618a221b3c3c587608a2300cc55f400d802214c401981130f16005c006808f25c90a1e2888583050e0d6c6a942878fae00cc0088a6f157e005c2e880170ac2044c1d280170b060bfc87090090e9e31b451387e1050d15860898d89122e1eec68b8d268a2300cc0088113153a2a9495d929318f6005c5318a1b246e2d644ff44db943e1356047884289a7298c68889f8899733a454e44c181ae1d8a25dc1ed032d122e41c85311a222e2440343d7a1362a52010c4db00410a9e0c881ce850736a43b78a1f0716299a135c017007a2a520ebc11314b5065e25684a9107d05a63228903117623ec46c88e1063a090c37884a90e2a1b92092c3311efd018615b8282803f0c5c7c9401180222ad40928aab003e29944a58197143a0a9c5568ab700c2122c1eb8aaf02d223ec4808903120a2f545958c030f76293c5f38edb1f5a2e842f286ed0976037c07081d7140232d407481b11d4e1a8c13583a3074e0ea455882ef063e0fbc325820b0e1e1a2a25dc197143a0a9c55692130917293c2458a37156e01841538aad032e28740088ab5024a2aac00f8a65096e224c50044b78eee345a245cab700c2004455a8125003e29945d0875511f62f545f38a4e891306c461186230bee11ea243d1dd1869118e57a803f0212184c2bd44498e8e197c86d442b88be00521bec0e919650a9e0088ab5156e018432b82a71cc23752153c01f14ca2adc1bd8a4e83af007c5328125155602dc06f8d191401065e00f8a65032e293a0d9c2c5090904fe47c8b0b11a24742024c6a511f63044480887b181220ac20f813f00920ccc89387b90f7d04fe352864311f630445a381ed03de31d4480887b1056107c24584870982) (q (ReplayFast.packedGroup 6 0x285419a89f302122ef48e986a90b8a11146868901165645b451245c58b3a088408490850af916fe2ce8a15066a0d1c4f9455d942a16742ae8093093a16fc51185c511f230345108a270e364d4a2e2c55d0b3a0c841b4885717d215922dfc55d1a1a23e41b4885718e112962ce8225008d12762ce8331066a27cc1909064851f0134368828f094a022c2228d051d790936112849d049a19b46c84047942a0cd44f9859d0b7e499402345bf802228542d7833513e6474c2ce85c5015223ec6868a170e4e16fc50d45c5942a16bc19a89f323a61674008835f144a02a444f88fb0b8a1c9c6868a168b8b452448588171426287c008864b125e286c42b80931282495c34385c308a20b3437a86f70d5d16fe1af8a1f015205b444f8bd90d062502023c857143600448e98a250c96285419a89f30b3a0bfc0238a270e221c3c5098171142e1aa4686844f2246240447c82cd16560da43478c710c0a084a023ca1b142a16bc8e9859d0022284c0b685bf119a2cac5ea890123c236d45138d0d0dda011c50c8d25142d16fe19a89f3144a125c50b8a2702e31b4498c879102e116f669284370b3625a418145af94560f5c1988a728b5b15f42798c4108dd0d1e0848347063516a652291690ed902d68ee80b4801b00342d445a5801a248a2cec00d2629164600688dc8b1b003448c4583801a23a204ec00d013915ee00687e88adf00347574569801a16b22a3c00d26951436006863289e3003442944ef801a4c92273c00d26f1137e006934689b7003497f44af801a394224ac00d2429124e0069172891700348ba4477801a4352239c00d158110ee0068962884300345384401801a2b621f4c00d14850f5e0068ae0878f003454243ab801a16ba1cec00d154d0e3e0068a9686b700345144357801a2832171c00d15a506260068aca815f00345714009982a2e841e18011015e00245618acd15522b5454c830706b632b4368804d05c502be015895312ae250c4a386a519f900260048a911bee2a34544884f06ae2a3a004c00915722a7455d86a5195a190c5ec8cfd224623ec48088f906f60e3c1c6841908422154595836905de2ddc3ff839d095e02ba004c1891c0e17e42fd82a715421a946568bd91a5223ec481838f071a108400488bb003e35120c4cc7f18461ff445b88fb0c3a186c3aa83c70ee22444485895d112a205c3f290a30b820e7498984011c8502be2e085c7031202ba1c2c35b15510d7e51585d1143d0c1e8be830686270a941d5831286b700442988acd1b56012c5078cad1f1a29121abccad06ae23ec0af902c86af1be48168e97116e3a7214bc451052e46221aac083130e2d442ab43518a7214ac15f869f03da19a441887b5035e06c43d3434b81522eca1a4cabb15aa17448d44345981a28c2182c00d078645cc3b88911107628a4569864312c6290c98a82bf0a82201c0f681ef060a19a40d787668077117c01d40a997aa00440b68ba314a202a450f433f8a6234d2191cfad1b52294218fcaed147632b451e430795862aa454389411016240c6068acc860b003452185370a7214ac3a58963078645cc514931510c61e9c0f681ef055f06c43348766854f1aac20f8d288227044c84942a195aa291492d8acc852f0a4c389428f8da24c5a13bc6430a62203c2278276850f113c1c2427790ca0c12135c00d202a290c9bb8a7084a300345218aa72652296a11ec00d154e2a1454b8d5d159505160a28ac2846f00340088aa70a6223745708def0b8108c600885f7090637d4554420d80620a0a067c00d15b902d606780b4828b1b5455440cd8f2218f203ccccb1959012e0068ae1141e29cc19a8aa912ce004429880791586311c6d58755184623e448189050ba6173c2e68369180622ec3dd81a70aca362c4a0862101da111409c8ad518e2114400f850d12da221c444888d07de10fc3f387c70c9e083412887dd00960b0c06641398e2e1a6a03cc00d00222b8417f8a0f14e60cd43c889d515aa2b6c0a286d10a3e01e409c8d2b0e3a005203cc79113aa2b5404483bf1bae1c343688231001a1e440448171141e2b843f78a73066a147c3688a5d0c2218fc31e85870b26172c438823715522a647ef823d145644cc8b3817903ee01e211ec2c106ee226211bc3bf06320c7c0cf823702de48bc2fa4231801a2b840c881bd20760c641188237047a22f45d38acc83a7291456d8a870d521d5c47d890111f230444158b2b03a60efc47984170e1a082c86b41d3950e1aa4522817515b6192c52e801104820ef401f871d0a2e04e40ed86c50afe2b3454c81d3083e14ac0f48547238a28ac05b8214848323cc22a81a98e3e00520bac60b06820aec1db8c6523f211540c54171809a1b441a3851f0b4220040d4863f0c6e129c0ba84d704ee17d209cca4515b6192c52e801114e6283c19a813911e60ef41df803f0a2e076c39d857f0b0e1bb454c8a870a561aa43ab88fb11f230448e28c7514562b341029190827329cc5078335148a2b6c3258a5d00222aa429881450a3e34ac3a1873b1002375c15b83bf1dda2a6409c83e9145504e619d84f102e204e20a2caa90a62192c543917d0d521d5c48088f916560da424b829300f7069c03d4119801a258c52d8ad9029e052c0cb41138caa3f8467d410f811600fc7c740458b363f3a01ec00d06620c84572804523a6) (ReplayFast.packedGroup 6 0x1c8404882bc8347453c47d41858eaa060e47d8bd515e2451a07fca27008f011c0468a1506b6284c4ea8d510b3a28441058b0e81f31384298845710ea1fc407c80ab0b85011e04680ff008e28820a9c3a9029a0dbc1b683c90796098c12b874b059e068c0c281970b91011e512835b14461a94515804702da34e464d40ff9446023450a835b125e004432b8a27144a284c07f86191456011c0b68153143207d450b86a90ea601f447d8901120a176c2ee8bd510f62cac3dd8fad0dee1f2418b886b105e22240fe850f084e07ac0c1801883d7192c0f590aa83fb192c3878b9e83070aac0c140618d8a0adc0fe873d04be080c030425f853e097a0fac4e509921c044b54153811a28ac0b6835b142a284c512864b0022175c3468db5116234ec48886a917f6285c66a817113e503fe1ad808d007a0d2c51540a58ea2175c57f408d811a289a049c6530ca220ac42a8b69198a12d477f80a50c990236049835b0eaa03fc0fa8793011a0d6c1908f81057601343688c3d17de0f64782827d07e503fe0fa86c3012602341ad80ff0eaa3e040a982bb0e3e0a620a9c6c30f260c8415d853b187a36ec782933281ff07d436187930126054c1ad871711ea1184782875501fe1e220fac7930126054c1ad8a171a1a18245114093811a28440a98a1f125e004447d88f917aa024c5138a25142634ec515835f1b521a045d181411db61bb413887c9103a0f5403a8a230c9623b43348257041e07d43ee43d5944a004447a8d2514461bbc50c409382a600445128093145502360a98a2706b60f541ff87510eaa1a8c07f8321144e02343c983b723f2005418c819117c90ffe1ea8153144e02343c983b706b60d0c3aa83210632477c95543d58022054c5138a25011a1e4c1db8a1f11f624044818bd5165622ec515835f17460dd4049865f1446192c1ee85f707a90f761db91f9124200543868111082e4e042be43d5876e18740d091648127287c4978a1b0126128a0a9ca2702a60edc3ca808d03170d0415d8c5503160fe20a9c79506b60f5451383f507ba025c50b86ab0d522884511871702a50fd64148f8087ab0d6c1ea8f8107ba289c3518f050f2a1c7428b869687ab0ee44008f050f2a072c51385170c7a0f541fa43dd944e28443ca835b0022025c15d8a25142e0f7450d8d3b07fe0e8c78287830a2e2e1c3a186ed0d8a28843ab8de711f228645858d0b0f590ffe3058011144a025c50b879506b624bc12088f3208205fc3868a230c961d5c47d890110ca2cac29c8da10d1249643ea43dd812e285c508835b002214c43ab88f906d20f7441489f3198e03cc2fb8d1d2082288a1eec01105761e541ad8f051a761c7428b880f0e861b1473a40ff86b600f41ff83210f2603fc7c082bb0bfe0f7207fc3b7011a03fc18c408d876e1e4c512835b125e0044046871d0d2a11546eb85f709ea286c50f8a2b09461d44351869785761d0a251c53111f6128c37a902c8d2b1c74490469389060444873468d8a563d4c6da46838582492a109c6ab2699022e50a803d0b3a0ccc4fc808b24ca298a045c03d0b3a285419989f914de022c0b88a5e8117022c53586a90ea21a0c47c40078d1e0a4c10980070f611a0e0088531266119e64858f78880b17e420240b3867202ca312c5870cf106de3a481b6834b4994312418f834a063a233c72108cd0cf649d836283730cf40dc44058b9a101233fc0270f5d09de35382768cf31e444544307860e0f5a150c2a107ad13c605784f08537023414d432986522d620c7c605031d05ae3ce816a8a0f0d0428345098cae1422293ce990a4d003e2c2800e84eb09d40c441018812040233bd345071d19b68b183d68cbf024482144c78b26131a32ec6c51f2112f625e8868896b14ac25a413b8d4a04ea32dc02710f9034619e80d08cab260479140658d7e0192327c02b0fa107c601481f08c9b00ac3d146338ea20f5a01dc613007500e631980388c831afc77240cb8f26032a085c795021518e619d93908c671afc3cf461b8d9649ba308c34d2729179636893188bab1c5c7e045c797fe10ea2e2d36b019d16fe30688e28abb11d487d44a5a65e11ca24ed35b073910b68e982e285bf4844200428fa30e0f1a126d1110311092e8c2838e83f33cac200410382061082087c1931afd026e2168f1481170c842ce8a15066627e404581051779022e2ce8a6f00ff1c6c09a403d849a0cc4537859d049a0cc401e89d514d500f6126833114e60934198803d14be1aa43a888fb011e291a01ec24d066200f43688a6e807b16741268331066627e439383210136088410e803d01d20414689918d08b2013433e8a6f0a2a1284147842d101629a44818cac807b09341988a6f00fe0934198859d066627e43938a63009a0c840458ebd0b3629841138a670a2a16bc2f0803d081e12842228eb90f52227c16f8bce807b09341988a670b5e17845318529066627e401e8d2880ff026c2ce822100fe167412683310666043c4fc409b849a0cc419989f90642167418d8a6f2632013412587270cfa03a40828d130a2a0a3c4058903013632b4534409b809a07e48c6845901350a3e1138a631caa0a3c2cd8a60849b16741908a15066a27cc252849d0aba285c02680470d7e2ef412692b5204915762df8a1b094a15722dfca15066a27cc2ce87270b7e285c2ce820b0642))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb43ce82b30f3a06b2159c3b3031507ce32881f282172d041c7406d80da0e3c1f4803308021bb40eb809d0216033c26d83d700220ca429582e30c961f8c41b82bb0c3e2e1c1ad84950b4620a41ab41ff864a0d5a0f9c6530cb5042e06781f30b3a0d6c0eb842100da0e3c20084db07ae0044295808f10861bdc32b837707d20e9421d896104161754171864b041e47143418837018e042c431406d80da07ce37684db05ca033a036c4010dda00cc1f484db00da033c1eb86f50dee108432b843b06b6124c2ce82bf00221e440eb839b074a023c42181ff10c607a472382e31afa083c362806103e61624038881f02b20d720ffc1d7087620dc5c6836d06d6052c36f82570f9219a42c6410b83e620743e4406d819e136c01981ff021601b40378cb8821707fc26d810b12d219720ffc6ed09b6042c68d81ff078e0fa401984010afe165c1ce835705660ae6171844f191a227c30f900506b508be325844f2181042e26d81ff078e0fa4019843b0dda10e41eb810b0afe165c1ce835701e608bc1ba901d03ae02741ad808f064a210c44f8b2113ca3c741d88011065214c439c82e3070e0a92117c3e90b2e0d5c2bf839d01e6153c21c83c7080208bc72390ed05c60d6c325844f057e4304159c531002108be33782bb0f3a37743a28635092a0fda085c4db087200cc3ce86ed045e0acc5c3810b06be0054337871f0e790ace3ce82b905663f540388801039218ea1afc79d170e042c24a80150e5a0fdc3c4862f21ed0c2e2f8865c845f00cc26d81ff00221e741f486ed045e200438f853a845f10e41eb832905c640741ad81d7011e227c1e3822f06ae0c2c2ba839d0a62347a194c6ad09350c2e614871d081508be3ce8c6f17c6145c13e84950e5a1e220ffc4db006607d406740338066033a0adc5831c7504a6239838f0b9a14ac171843b073a1644257922d22de22b43f181811dfe224423a8545084a056c437403383fe1004094830b045e00cc376818905c6192c361847300220e3c2e680110a563baa019c0330252062437687930d8a0aec339874509a214820c0c591078e06041ce41ff806604a40c487930dda039e69286c505761d943394033880208bc171864b00220c2c239842107ae1744019839d0a621f8c4858be703ad00ce09483c907ae100437a86f7045e1bb401940b5a11a10c42c2908d1d86135c2f990ff02de07fc05a4033831200cc0738d250b0a1b141af8d7123ba450c24340e788e60f5c1f4801108420d5c02dc32903ad00ce008847303120f5c2e884210876075c5f38911122a245c41d88bb0f761b144bc835f1ae20d6c0739077090638ec1ab803303620cbc02d83a71daa0634311442799ce450471d43c987920f5a20bc473071e173429582e3073a1644257922d22de22e46b38d37089e114c25e43c982520c2c11783c903121b141ad8401002208bc1858129031211cc1c785cd0a560b8c325935887ff103c91643c980220e3c210840105c6192c1c5868c845f04a40c486ed019e1ab472385d50e2e19cc9b1822f09e60f22117c22f0e7d0f5637693748793123471843bd841641521b7c6c51ae10d7e2188672862b1acc927430b813a0c2c094818912f2033a185c35b057b0b040eb40639c7215dc7c28062846b464c04141e38c8a095c0f6820f03c5077e2f18d8e83b314c41ce41ad85764572094c65709b503b642a8129095a170200fc031155200c45668031218e1bb4008801f01da2b5456d8ac3035a2a642e6801100622b0c2fc8a5d15b61bcc37889670a621d4467e88fb083204a20d6c0110f662dec06f827d03d206b406589e10f26360c11a91151b1906b67ef8307217e166c0ec412990aa219477f82cd0d5d007e018801f01db1a9456a401f80621d4447d8c1100ae283c5618751120622ec47c836912022cac47d80110daa25040768adb0de21bcc56a85f9035a0bbc298894908a6114447687690e2210fc0ef8f568033438426d813500622b5456686a500321c3438f871d0f06005482d811104160c647ab8321263d006609a803115aa136c07f82ff053e29cc00c905b097e283c19a801f0f2223cc01f83bd0a2e076c2c381d2803f03fc09a803109b60a7c00c8a73097e283c19a8adb159a1bc4379896700222b0c6238cd51206241460187bb003e174c1ae88350f6a0c2c1ba80e9227a459a00fc29f0032416c01884db159a2b6c5398ac3097e311c5078cd51206300c45d8315002a240459588fb10a223e415e833515aa1a9452e90c7002223f4311801f025203a4185401f8bfa137437886f305fe02dc00f8a8708f62ebc344860722ce1b6c41e81df06ea16ec1b8401f89ba259c23a9079003e030c54c4315877a2ed215ec4830f0a2ed214fc34312420ce43c989810b3100660188adb159a1bc437984db0dda00641108482803329cc1058ad515b62b34008829f057a2bd44798a0f1586311c66a8335120642c46c38c0311761c3c38884450aea15f42c080e9153204b409488790186006215ec03f062a117c2be429f84162b54566829f077a1df41df8315204216b439d823b0e810a7e5438a7315b6004457a88f3141e2b0c6238cd5066a361c48190b1088a113460188bb0e2215f423d848901d218842e9812d0bfa0062131c203207d04d607f8135207d097e3c88dd6826b1e0c37680ff26ea04d48704203807e) (q (ReplayFast.packedGroup 6 0x1fac3da81af16a5028e1bb875511f623e448183ad0352302442884ff1c6e2c2c45d824305d2230c05187fa851329649918ad68503173c7cc427f95721aac53d42338aba16520e8c48108fe25f2045c331011504f618c831b077e0744119813c849f21fc057424d8896180c6e2424b945e299c3aa8ccb09a5091e4fb8d11149908ae35b9086844f29f454f89491589088e1428668843f13442934169851223e458588fb182205a433482850de2116c155414986322ed408880151e6a0524041854f0ae212c2108c9fb066a297a098c21d026107fe2c882270656427a0f0c32b068a28ea0e2c42114d2303452f41bf8ef606b62fe842883530cc448287bb10b607820cfcd4f21121c8c30a4179806610ec37283e30dcd051e1c78c5f078d04ee362935680ef091412386d1009d01964288e370bb614e42db831d090a095c1b940558bae0ac201bc011006e16740918065028e0d6c15f8055033e0aec3c985ff01da1b1436886b90ade0b8c0c08b87092a20a201bc59d02460aec032814706b60afc21d8055033e01dc1e380110f2617fc2d281ad01da075c35186c50d720f5c126856f05c6023c1c088cd03fa00dc3ba800d1222242c48b83b1100e2e340f185390a6e1fea01bc0110b96174401b847280ef16740918055033e042c3c98076803b1b4430d85bd00e2071400e4107837e041a097c58f009a33c40bc41199b421a2c34482110fa9026e0e585a10135034e085807680bf04ec00e4055828e16740cf81230642046415d81bd049a1bb4032835b057e0f1c1eb805f025e11cc0d480110ba216942b780d3071e36a40f28911118a0152069c1190ade04bc23983d70022174402f806506b60afc452405592fa19ac35186a703d20b8c1238579043e088c234903d01a601520d4c1190ade1694097847300be067c1eb835b049a1bb40d4838f0b0a07fc2e8801083ff0f5c032835b057e1bb40f28010835317847ed8911118a225433582e10a9104be2ce819f02460c8415d879d07f604841d081191e91017e190819f0232048c2ce82bb037a103c27381a90f3a072c1fd8597024204bc02f8e2100e106a608c8321033e048c2ce82bb037a139c20783d700ca0d6c15f86ed08e600442e8856f1e9207942c281a883cb0cfc1ce41bd809a1b441ec827f049d06a601085f30aa5067e0328f8103fe0d6a091d13f019d02f621d83ef0af602f4177409b809a37445b88123223e117404d4147828e019208cc0650232051e19380fe803b163c0268179020e051c00a801d02ee4e62083c10702f3163c5b841198b3a046424a8321019e0aec37f8793266505be39192fc82430ad414091ac8233046489f81208277013436585130b4237446ba8dc08243033c08cc0650b3a0aec36283030dfe05642d284dd0dda0c8400880ff0f261c741939333187a1d0c21d83d707460f1c282851703ae11cc2e88da91de21334489825704a6095408c814f029a10a42bd8411062d01962ce83c306420fa45088f810666019452082bb0d8a00443c985a50bfe03b437683030dfe4ccc0ac83a3077228b400a84dd0e3a1d0c282812102d628e2090ca450ba236a448a8ef1099a22ec12a814d024103b63c982bb1b1a37740d4406d9b764cca032c24d00ca0a3c1f48c0d11f62844522808f1459007670b801c80cb0fa489f83e91f0201b40268a110b3a0c8415d86d10a7e093c0f280ed02760c0c33881c502de0f9c20392250e6a18c4032416f87d23e0403680ed0b7a2844190859d02761bb42d4891110720c0c0e28a45049605dc6e88daf145a163c0748477093a427c2b2413b8b7a186c08586d10a7e013415d824f03ca28e439f85050a2a146c5228ff100ca01c491281c507e205dc6e88a2d0b1e427c76040ed8b3a0fa47c0810b06421b4402682bb049a03b41ec410b8a7e1b4415d82a305321c6403240ed809a0aec368824f03d24c2428a8065147a0fa45228031027501b61f48a411f0216741fa919b11d6067429f40698d960112019c0cf00da00cc376806901da136c085860b0f2205bc2c3819f007e090408881790af9067e3c885170e3a42920bcc03f185206f20b7c791036a341c1208517007d042e019879101da0e7420086ed006606b426d83d705c6192c210810b03ae0dec008853100c21b1417286730cea0d6c20781e905824714448883705da0b9c05b832f06ae40a4211838e821f00fc08785170199042e172839a81db27540364069806601a428b86ed0f221c7485284da80d300cc376810b0c52189c0348fd5055a2002034c0330216182c085806d006601a4400871709b608ac7e040698066042c31485cb00220b8c1ce84010c960e3c29485f7006610ec376880109b60f5c0eb871f0dee1bd421980ed00d20f1a085c4db02161b14473410b8652067c26d803300da06b44388fdf080200fc159871705c6192c38f801503ae0f5c1c7839d0a52172c210843b0dda01c4259815902de05e447f900b06ae104c1ad8d3100820ff41ae8891198a042c20786c308e10d76402879a833f136c0368033033e06ec00a419f80661bb403683290222067c2fa84d7007e06f611f8672833f06f40b783bf033d0ca601985f10bde197426d43258d5a25ba103c46f1852464c2ab82071f7106ee01f81ba85671e443c441ad806601b415981ad0d2a01b2159c3b30f3a062a0d6c03300da) (ReplayFast.packedGroup 6 0x9c16e419d8e920672063c1ad000e00f416b8a2106661b4415d8a05018e1e4c1ecc5ff01d90b5e00381ad007a00dc190804706661b4415d86410f260edc8338f3506ea3fbc5f78a07141e2824352859e85a7178416b82d3181e475a0d6c1ad153228643aa82eb91f60b6e0478a4a835b001c02381ad159a2ae40dece9b14a506b600381ad008e1d5447d8bd5002214ac1069311037a21920d6c007008e0b6c00890c7035a00c402a82e5837a00420d6c52b15aa2b0c56d86a524ce173447d8c1110563c944ee82e5035a150a16ec3f50ea90b6e35b8007008e004438b87930a5606f416d841117650b6e20980c71b1906f616091bf14ba406c01882db1ba906763a386490c8e00b4175402f85d22f6c3ba4007800e06241ec82e3071e00bc1e383d7002214ac2eb803318bd00be003818907b20b8c321838f06b60f5c00885d700660af4017803703ae0e043818775018a24441ab9265095d00be15e803307ae00442eb852b0a3e0b8c321802f037a03140ce83570d46168402683ff094d06f615e80110a56434c1eb419d802214ac1718643017e3ba43bf40c785760d640de402f872617ac0638f20800f0f640038a8f0c32250c50c8a9915221a942038750800f0f6400880ff0a56431c0038acd0bae00c4017880712221dd41c08a52805f03fc1608a52800f0f640ce80ff002214ac99680070bae336401890c7005e108c93280371a760db2017c01101fe001c2eb8c7f0a564cb466c8031218e00bc16e8c5f14be072c20f8321006e0aec632441f802203fc003852b265a175c66c802f18fe00c486382dd18be297c0e5836d057e0aec1ac8c6514610b762958a7f1542107c4ac8b3f05ae43f2017c9fb13fe14245034007a65a431c008852b150e38b456a8adb164e00bc1218a45141e227c4669265223207f4554917d0c0a001c68e419d87b2004407f82dd0bae0674352809718fe29aa0cec2dd00620f640ce4423884627da0cec0ff002214ac2eb8cd918fe1094215819d0eae23ec41582e50fb110ae04b89f8884b025c53542dd87b22b5435282dd07b2431c008852b01fe1d5c1e2c8f9238a297216ec0970b5d0a9e9968425054e190c9968751116623ec4808c11105621ec02b82dd1e4a14a43df8a76854f2a844ab8a7f0a52107c3a888b3054e084c47d85e9017e2f54121869d078910968858a871c5a2b54321824311f618ca0cec08b233623ac29f819d10510fd647d8e4505bb1d4447d8bd51e4e3044459919f05de169c89182c50c9e0b7459943e387ea1d421ecc3d907c60f5c1ad838f00220ff42eb852b0066075c27383811aaa1dd2211c381238a48a21f1c3d9002203fc38b83e307fa108c53a8a8f15320b0c52586ab0582023c407884315124994305858b11e628cc2bb83a30931108e1ec83fd01fe0f8c008852b08462b349888a5d117e2a1a211c0ff07c61c5c00885d718fe108c5298a69011e42f447d87570d461a6415d8359105205ac040442381fe00442eb8c7f0a560ff41f186b913aa34ec20888fb12ca297c85e82bb06b220a40b592dc8823023c872886487fb1e4438b86b70b42147c04a87430e76200413d8c530c6d0c5e3aa831707eb1ff447d43e381160ff401b43d9802203fc1ec83d7071e0d5c01981d70bae03141c08fab0ee90f6607f83e307b210421f1c0110a561c5c07f84130bae31fc4ea80371a760fd45028a0913ea27e43228bb907c50fd629585ab14a6295c32283f488272b349888a0f14ba0ccc06282c10cc5104654c80311f06292a203c8fb0f9a2a4a1fec79d05760d041f3807e87f70aec35c8c5c87ef14ac77c43f5818a198a0d6ce7d0c9d065e29b85390aa2152c0cb81ad0ac10fc6302800686db431c9968afa809301242f687c083c71a9447d8c1113ba24141b681e30de220fa1f5c52b0a590f9e0e183b507f10f8e29582bf164e253c3314227844e2ae21b6c643057e23ec480890518223024428885511b2219471b8b2b03c63ff406c853924b215442a583af035a15841b6837f032d041e0848881020e22ac21543d993fa0ccc50c43c99472132c50140eb94a6292c63a8a4881630b1c295814f01d602ec058409b86b2026a1dfc52b1b950ece29880f319b909961d282bf0a56302442888551c6e13fc432854106d6121413286e304aa0c2431643ad9c2a2b42193c5fd26fe187207dc2bf10f217344158e2b16ce14ac71b84ff10ca154424284050fda200c07d8c9f1e3e06b419342eb8cb60bac32c8448835b17ec0d643a18c1e200401f8bb485e70cec10280d5097e24aa07cc5cd0a8615142fc89410daa34dc17989511cbe03e21b9c33b0e150d7e55e8a391576274452841b78c9606da1aecad7148219148f9434595721a9455d433f89da0faa198c1af06f20f2a193c52b10560c9a194c9050f7623ec60886f312da2d120dbc8fb10ca240459588f9036e14bc27f86c0864f21542a288271dfd0c6e10591c70af900ae37981570ccd00a6726926a804f00ac01380291d0e24ba18bc5c7125d0bb65fa894685cb14ac2ec926885c30c847f4803685872a4c3228a8e85630cac51886ab14750ab63058b06848730444158865236e2d1a0aec2c106fe057417441a9a0fa2952051c3a506ee1d5405188fb12060eb40d485390a6e214445d824326d21fea0d9c2c303650a8e0a6926c851f07b4334855f1062))) (q (ReplayFast.packedGroup 6 0x108424983050006056c0f781ed055e0d5a07ec0330022100417180d90a620e7429c847307ae10ec07e81d706ae2d2c09281ef03da065c3888178805323140198665081e0f5c1ad80290022174415e8d350a620e7421d81d70a1a0e0405b81431ee216041ab83c7024a23145e286670cca0c740f684150cd206cc403412587020b042f380c11d89027e04f812481ff2b346d48ab881fb160415d804d06b214fc16483db01f9027e013809f002203fc56a8abb0ba2249207fc0ff15be027c07f8abf00221a943a988fb17aa174488041438aa6155c2e580b7005d03fe32186a501fe004404f8027000e14f43a988fb120224146088c0916561eec02b814315862b6c1e289dd0e9605745398175071206bc0f582e707a207b413f82aa82eb004435287530c860f1447d8c1115b6277448287bb12022cac46c8855181229743528377191207ac0f681970cd20364378831c82bb001c29e809f002203fc352875311f6009c60880570286190c1e2853115522b0c6048bfb14ba05d40ac85d306fe1ee40ae814b0fb6283c05b8f711d92135c2f94175800e14f404f801101fe1a943a988fb004e304402b81430c860f142988aa914ba1e4c29b85390e962b6c56189011656078c52283b718aa115424183dc82872f540188da90f9a2af207ec2990436050a04fc02701fe0a2407e8175013e031c07f4175813e2b7a0b0c2c114b9027e01380ff0512058404f803102e908ce01f8517034905d60b6890d01f9027e0b08791000e009c07f82890d4a2b6c53981750c1615fc3d6857501d2297422282c106ee027c42188cd19662ebc522820b036a0d1c08b81d2813f15fc6088c0905d202dc7a78557013e17bc2078409056e25f421e86ed1c3105d63218011155214c41e2926682c31e44003802701fe0a24352801102c200c404b82bb0466182c2bf81750aea310c22282a7119a2ebc615820b0e1a0acc2058d951e921ccc01087090a2e470c09083df00ed0a9e32186a518222f54604808f19d636fc43280571fe63ff452481ed0a72103c5e2843f0aa60bbc2e583930ee908ce14480fd012e00c414486430d4a00446088bd5011e015c5a28ff3046621942988a4c846707b40f7803100220b1416c877509861774177843f046629220b0c007004e03fc14486430d4a499c04b8a8715b6259c3c88011120223e41e28b2b16161d2c29885390a6e07f455487ad02ea03a452e8a4523a20584188428995a22b5401882891e2229aa144c2a711f6025c14442a795aa023c52a426988b609a2136c6fb0ede09b43334289a65a1d4a13fc6691061090e2989311158616cc507410393aa040c112c6b90e2e42f415d8743123a096a0dec20b1aa1009e0138125959a03fc0188acd1f06294a013c125004e06f20fdc5d10281009e09280ff0022001c01381fb0a8e00c41098aa50a62296414486788427182c6a741fb800e049401386ab006231a44a2876f012e05b2013c619004e03fa0decc69002200c46d481fa833b025485e8ff504bd009e29e875311f63044604808f004e1f3452b412581fe00440038adf0e2e4c449b086b9024a06743558a8709fa2aa429881ad878a1d520cec19d15b61d4c47d88f9120a304460487bb0cca199c4ee81ed14ba2b7c38b8967002247142988669155220c427e8075150e29cc20e8377063a05743da419d95862b7c376819514e606743308b3114b9067652e8753120a1eec47d8c0911f22b7c376819514e62b6c379936112ce004416091c506ee38dc2988351155229141129068832b1c5c3c98b2e824b4c440088a5d024614c48e28b928247186438b8aa912aa23cc0be87ad19ae4b7203fc5d118fd004e28f86b70e75001e0038013019d01262b782bd0fc500a61c881ef1e5d004e0038a95000e2b240038029015e0124513807f002214ac2eb8c17015e30445ea8f2500ae3c9c0098abe8053001c54a80070092289c03f8123007a296404788fb0052322a091c07f000e0124513801112be2afc3aa901b0fbe23ea024c007152a0124003801101fe2b7c2eb8c7f14dd041e1908f47006d01260038ac9020e04940248007054e0674091833324ca282a083c007024a0124083819d1591041e0038125015e012401b8333141616840e58107032a2fac02683cd154a03a405b852909e2436c222840f093e144c28c80150a0e01c40bb867a833b02bc0ce4125824a012400385470ea223ec0638ade833b067456f412580520124003875511f601fc063c08f14b101fe0038ade8093001c51340298c8200da003c00707ae0e3c1ad80330ade004415e8054800f031c0038a19151e2a6453a82eb1819001e00380c7005200f401b804912a62b34510833300fe4cb41f18aac8093001c014803d006e031c023804900fe4cb43a888b311f62404608882b011e21ec02b8a510bc20b4c7bd87bf149101fe1fd807f009d01260148007018e00dc01e80470666283c03f8ad50c862a1c3558ac31c5a259c60688fb18224aa40f682d514ba01248c7407f844a01fc1da90628053001c0148acd157206f45104029800e031c02380110a5600a403a82e506d900a63aa88fb17aa00a40ce827f0d5617846318a5e80531d54480887b11f630244158c1112ce2a1c7168ac314e61aac0148e450f7e084c2ef82430e92191c092865a833b1d5447d882b18122f54793819d1822) (q (ReplayFast.packedGroup 6 0x2a492b807d1d8a000c421885d03161aa48e68a5f14621fac4d8847d1066099c155405998fe29b201ac01d0069011621b802e806b042402380110e4e1d5447d8bd5181202a41a48a7315b62974543864b06ee0b0435482e918ce02dc54c85851be2109a00ec04700521e4c0f6801d00b20e741f48035044a00442988401008a0d5c15c8097078d0116362810a806b0e741eb80110b22011438b936303ae111401a404580220f5c23985d1073a14c40198401057a0fa432b82e30c9623b40c08807113e1b0c45689111a2208dc3ba835709520e44022812880b300743c9804700b201b4554812b044a2b5209fcf610cd904ae008816115b6192c0738097150d039e354880e80db01643c9822500da016400e81ed008e004401486c5012e34ec08580e701a62bdc09f410b857620a41ac816b1b2901b602c802903ea186400e81ed0786011c008806d00e634ec0698a55154228f453f8a07011e14c407987f51086227c47d85671e3e0e1c0d3812b0ead034e69d80d30a6229dc52681c113fd034e4768843113e23ec3ab86a914ee28c49b989fa80e72b3c5518a3f15020ecc504406d85761b143c9826f07b1016600e81ed0f26011c00880290cae01cc1df805915522a645228adb15860afc2e685f91ea2283c0368ad50e2e4d8c52e84452256250444f809308ea01d2036caa90bf229144b3864b1ace1a448be83a30d8a0aec1ac80d3021601b201ac0351b8903b62eb9255062d01ce00e8011005201645548ac30bf201cc56a802500e901ce02381ed148a0afc008801d155214c456d80290c9623b41e28d6710861d5c8be86850b7a19b202cc011008e016400ec1ed008e00446218073003a0f5c200803303ae0e3c1c085d7001a05d4076401d80e6011c0088029003a05540ba815115322b6c56a8a870a56192c1e28c1882eb00a485e81b2827f2954325813e82ab147c0ba870516b607242fa4151803a182c8fc815100e607b40238c43002200a436282bb012e0554027822d049207a4073817f15ee29520bfc64b027e023c5a588fb106e1d5c3f186a924e504fe525818b18cd039e52b8a93053a271200ec07303da011c6218793002200a407680e715322b6c5618ad50a561734325922d078a3bbc2078c19141e1b1415d83590ce62a1c61e86ff003903b647a807481cf011c039801103c6011c014879300221b1415d85ff037a03b2039c1ed008e310c3c980110052268c0d7807308e60f5c200803303ae17441c0800d0d5a301414d849509064102006c3d70eea242c5c6891311b6075c1f4843b05c6192c06c858d001a14e429b83af0aa2095c2dc837080e706bc01489a303da1e4c023801101ce259c5228adb150e01d436282bb15aa192c3548757078a14e403986130f0249ea039c90116561aa43c991f902320e8c6ca878300e604fa08cc4550f120054386817f023106be01489a30f26182c0d7857f23f215d40a880e30e3a30cc2f88303081505462df815081cf00a4073804683db0edc3c9802905760d041f983f9216a05cc32e41e38ee644e452589f70a5649520eec7e312161dba0edc01100b31d5447d8c09011e01645288a57149a17e425141a991f623e40478369035229420ecc95b0481039e00880e7037b1bb40de41c1811e23ec85641bd8eaa3e0c47d902d14a1039e3c980e6817b02f450c41a586b606940eb41b38d5a45fa0d7c6ad180a2b9c2bf879d0d5a070c306863b0aee3f540ee8199242d05e60bc80fc834b0e3c1eb85ab06ad062e52a86a9149105e62f7830a81af1dcc52a89371496292460c86a901ae23ea011ca5d1496175c01141758b0e147c3ce8d06828717a437a877481fb09bc1b78e8081af175c2958cd90ff902f616d8a98813f057c6d4404181ae0102024cda90ba20c9c1f6402f8b0a25a49524029813e0d6c1eb80fd0052075c047884303ae10844ea83e9037a35f2014c09f07ae03f424984db08020d6c15e80290f2200440c4843b000e0b8c02486a30d4e0f1c28f85931a56200431b863f1dda172c13082b70e8630f43868015005e07041ab4049813e075c04f83d701fa124c21084db0ade0d6c15e8011031200a4003808f108602f41f48c9f074a03a43d6839d01ea14c41ab80491e521a0c2cb890b081e02dc654855a817b027c1eb835b011e23340c480290ade136c17180fd0926108420082bd0022001c0a183c703fa05741ce8531089e012479486830e9a3994149890b0986105440a81ef03da0a8c05e415d8f2215fc30581a5188a38ec27980e28287136c3c8801107ae1b4428f85931ade0694400839d0c6e14c42e58049245103f604f80290f2203f411282e281fb027c26d802903120d6c1eb8097078e1a9c07e89111ef2075a07ec09f080206241ad83d715fa136c2b782bd0022001c462883b100e03f40ec40b98f220edc0c5871d12e100be3ba802f1222244c05c80c11076236c17384bb1669049612d81da81fb0d6c33381ed0cca103c1eb843b03ae14341c080b702863dc42c08357078e371c05c8bc5082a20fa014c09f019e027c23983d7002217441ad81890876001c29e80330ade0af40a08d351222244c48589170a6214e429b88db102e1eec1ce802901fa10842498f7d000607bc14740fd8ae601d2014c01108e60f5c2e8803306b60af469a8531073a20ec21d82e300521a8c35383c701fa) (ReplayFast.packedGroup 6 0x2a9401e8a950022175c04788fb0eae1a8c02485ab14162714298889f12be2b5c013904d0136290454180f7008e26e461681428093000c448890b198a1dd420792ea808f02fc298808f113e0e0416088d7171a1f8c328865303e61fec37b825309d612ac374403d8022000c0118aa50a6200a40038a59011a023c44f8843004e1e540b7904d1002290401e8a0b01e632344f284450779008e01480070006296404680270022182c5838037152a16ac0118a0a807b2f8c0908314806f1e54305857f02fa15d49748015167247da017c003005d00a60018adf011a00a401b875511f6023c5288029007901066d4876d0bae2a32014c3b71eb2001a00dc1910035001e001800715bd008e00181cb0b16019c0228040800f000c5138029008e00dc1998a0b004604548ca80068047000c0118a26808f000c0178a26808b164c11c404186b2072c365805f025d00a6001802915bd00d692c81fd009100a60468029000644ec0088003006a2afa014c00315be00a40018abf007b004401b8003006b17448818754805f1dcc52c4029802202341a1800315be000c011802f00522afa017c003232a06a43a840298ba2195c0018069182a2a5452c808f0f0e498444f88b7122222542028aa4804702bc003c751018e23ea001c003006e275400180370022011c00380230b5e022c2168421080200cc0eb832f0c960d5c932839d0a6247144858b088047001c00180b9006d001e0018037008e00440038023007a16bc216842109260af4239840103ae0cbc325808f06ae227c01483c712920e740ad868d071d00a632b872700d2105a003c0470022000c01b8007218e008c01e85af0842083415e832f12220d5c0ad8f370739008e001803706421e4c1db82bb20ce0fe485a8173266600744c981ce803b0aec3c98343019617fc8ae8616801b08747094003808e00a400e802307ae108400185d50416075c04788431afa27541f4400380460f5c00e84930066100402382bd00220b8c3258003073a14c40ee400380461004171864b07ae00742498033008e0af40088029005e000c3c8860b006a00348a985d701220e3a01ac0290022011c00e8023057a00cc20082e30c9600bc001806d0349000e1ab83d70926108421d847305061a347be85d10362245448b838f016e0304001873111761eec2b583d112da0f1c1458d450c3a142c0c6402f80460f5c00e8493084200cc2008047057a0044017926503ae0fa4006808f074a175c42188c3110a0e3a017c02308020b8c32583d7003a124c0198047057a004401484730d1a3df42e8838f016e00d42c285570862109c0064023803a0044014802f0046010438b85d526c6082c2228051155214c40228a0f13aa04fc5224045808e00740178023008201445398a5d06ee2b6c5548967005217541058011008a4d5454c8a45222e2644292826510850146014804702da01444ea8d3b1baa37f410c405182da0044022806080731c5c3c8851f007202546eb404587361e4402880288083008c0238041008a1d52039c6a9050d0106020801d002205b4030cbb317aa36d405e4041805e0044023801d004600a40fa804100c201cc0698a5509aa217a030c01105fe05b43aa88fb120223e4482808f16560da43dd8a55148e295c5248a4d13ee062c32581eb092e14c403d4041808200ba028c26f01fa01847ea4023805e00740238029004629cc0b08a5d06ee014438b86ad0baa3014479820b0102080c2df81991322283c3d6884324ee2a62028c047003a008c539802f0f2229741bb816115b6182c008802915aa192c0288a990a560f148e28683183220dc0628a8705ce283c3619199187207a443881c700f9014601787910c16007401481f50afe05742ba915302f2038a011c02f003a011c008802900a21c5c35685d5180a23cc04081990f5a008a028c02f0f22182c00e80470022014403f915300460246305802903ea2eea03fc047002201b4011c773004501b601481f502b901460178791003a05b43058047002200a49328d3b0082035c36191991872172c43881c7000607a403e404182f200a2017c01d002200a4017871726c61114020875511f20da41a58aa912822b0a020c029005e175410586ad0e2e0074023801111ea301498d80510eaa23ec47c882b161602a45618a0f1c562a644968e3112f62644038832504520102028c029005e23d438b93630d5a007402380110cae0d2c5398adb15861d5447d88f9120630245858369117601b452280511532406c05f80fa80db024452e8e3b191207a40294051805216140b78050805f011c017875503b601160088aa915b62b54298864b078900be00e8047005200bc0228c4715aa283c008875515b6192c1e2852b153224143dd8901165623ec604874b158629cc52e881306ee394c64483a705d20f444b680b70ad62a1c35481fd12fd01662e88a8c808b00741a540358d860112017c035003a011c008802f14e6291456d8ac315aa192c02c8a990a5606b202cc2bf15b6259c008853d01462972017c01d008e00440178abb00fe29aa017c035023a00740238011005e0164325806d057e03741c5868d00fe2a3206eca610a5603b203ec3031b9e01c2036ca2f22d231fa02cc317152500be01486c5006a047400e80470a7a16f401784390cba056406e8ec90b9601643258c4302da)))) (q (q (ReplayFast.packedGroup 6 0x1aa44fd8a5f150228c453b864b0a6203cc00b407f804601fc032809300be062c3c886a3016200443059153022e04a437680bd0d5229d45408a310bae14ac3258d40813f175c8138cd481270044058810b00fe03ec01181f5077e11d432b805f013e255c52a8acf140e28f45488aa10eaa175c049409f80221d5447d88f917aa2c2c04f80a31eb64942051c75511f621545ea882b077e28b452b8a4d1496192c27f85d7199213ec2a28db50a5e1db42628120813f23ec4158049077e291c5368ded145e298c4fc809314c101fe03280b1002201fc0c584a50ba21d5447d8bd506922f9c9b7407f8162042c03f80a300ca1a8c04f802281470044125875511f623e45ea80c106d217445f380a4813f0044811875511f620ac5ea80a304121bb408a407f80ca1a8c030802280cb02c401180110216019404f875711f6240447c8903120a214442a8b2b1616300c3dd800100be217c05f80e30c9601fc06381fd11620dec0f5825d0bb617740a984f681c728fc5368aa31942282205fca570c96038a04fc0b10216019404f802300221b0c0fa875711f623e44158b0b0092018442f80bf24a2175c4588a6d0c96031a04fc0110ea623ec48088f9120624145ea8b2b06d2300c3dd834901460004092809f064622c41bd85d10bba01a455e8a9d11fe07ac5b683ee813f1d4c47d8bd514da299c53182910c96027a092c75311f62f545238a5714a2293419182910c96057a076c79104660762032c0b10216019407d860b0f22008c00886c500be454c3ab88fb022e04a437680ed024a2952076cbd501d904a67988002824b1d5c47d885517aa20ac5238a2d14ae29245258cc90c96175c2958545083636d42978f9b09fe150c090c2710cfd045e001857f0aea315c181935e81f7182c3c880f70c49019608580b100461d4c4818c0301f6000402f80648147280c2e891ce80cb00443a988fb17aa0d2448188bb11f22c2c4808b2b022e01948ed8bd911623b6c6cb8d810146297a032cbd50ba217745338abd268628e41af83230dee0b1c03241178ea6240c45d8901165623ec5ea8a47145a295c5288a490646496414886f70ba22e8c0fe89af037d03ee3a98903180623ec5ea882b00221b0c811820900021bb407d811580060044179813b081e04544a68a61146612dc5464115a2723b3c525410b8046041e42c8002814329840508a8c8163000c30f8022812703cc16388fb11f213fc43280b11c6e2c2c04984851e3e0c2207ec3a3023103ee1f189fc817f23ec4158049077e02fc52640c1953a14c41af40a5945a091c52840a3858e00d2011c0310046028c0118031014a2954535906b0ea502960118031018200443ab88fb17aa029207bc1170b0e06d2052c0ed014a292a076cf9b1f5a37b206ec00301a6165c3c8860b211a15d48a98c2881a7000c06f8b7b0f6609f481440c18eae00c486380230182031400888fb120230445ea8b2b00ae034c02780d701ba038c7d680c7818e28ba071ca2d149a2924039c53100e503760018bd5182200c419d80dd01c607a45a28fad14d1038e00183a10f220cec89982f906ea124407089970eea01c42e5930f23aa18f408782210e56097a06ec00314a631cc52b40d78f22182c2bf87ad0aea23c496c819908ca48640dd812481a71e4428f8d2b100224e462840c794c600a44fc40c59276000a060c03100220244051c0a30d4a295405ec09b14d5028e5298a6901370dec6ea409180621d4c7cd88fb0ba22f54533846d14a1008e048932d012e008c04d8bb28123000c01190c7006200440518a551522024429589811df228f2051c031004602f405140bf91f20da45168a57149603dc0db40bd8eae000c054809705760d344c090c7002223ec48088f918222cac1b480bf168a07a403b820b0d161c347e380bd244a47e447985f7077e479c8ab82c70fc502fe5298a3b1aee2a3a05ec0031f8e08b2054c00305760d340e5850280f701ec47d40a3804632ec04dc031002201ee5ea80408047004403d8ac5159e008c9968097157631a4340402380f62b14863802281232aec2e88f9a80472b3c52a8793002201b451e8757058e23ec5ea88650d0214c455d8aa105f6008a047c003069e003a046c0030f260edc4f08823053e044422a8b7e8117004447982b3149a17dc6744005800a3c1c889407f946229dc01489fa80f7000c0368031002201ec99686a5012e010c07f8bd704e901ee001800705760d3403687930786431c01880110ea63e6c47d88f90b9617442ed85dd18222f5458580570ede0dd49d183f303260e8c1dc8d9509ba01ec1c1831d103a01fc045836510022e1c31b8733000a398c16385b51e862d1454f408b9822015c55c835f044628e203fd0cb000501f63688c3c80f7001c529826d072901b60018823076e26043c9865517a600740438137004101a61d48fa280c325dc001405f92f2000a028cfaf000501261768942808f1d74001403d98ee3922017c61f000500a616380f30eae23ec48088f910ca2cac58583690a6a14cc59089e51e3e0ec410782a50c561a244d2870f067d009e00185930869008e00182bb07ca0d342bf91b302ce2f4c28e85ef00420bc40e18c3321be2dfc03b400785a2000e00180cf0006289c0018adf000e022c01740078006033c003810700062b7c00380290006296404683810046) (q (ReplayFast.packedGroup 6 0x2904541852b18320b1c1d688fa8033002c0118011015e00640c187528037000c0e5834f0f2a0edc0598c648033008c057800b0002006401180af001600445648ad114b22a54520864307ed0066001879500220ce41db80b321c20fcc1ba8a950bae343c3ab400b8002008c00d8027232a1d4c47c8b0b003200d4001889300150066001800b0002111c011801b004e46543a988fb17aa2964537803d1f5a172c3768045040a484c00c8234808b000c2bf87ad0222154c62b821f0399009e001800b0046000400d8ad114b229bc6f588b10b9623ba005c02300360004057875311f623e45ea8b0b228e172c00580290069002e013801b000e008c057875312022cac47d8bd5182223e40088ac915a22964537800b1506190c7d682cd01ce01f2014d1450005009e011801b015e1d4c47d8bd511f22c2c0008027005200d652c8a6f0f1a29041be87ac8053000c8a385cb2391009e0008023003602bc3a988fb17aa451c2e5802703aa30444808b2b001623e200cc003067604c2005c0070022451c2ee85db015e015c1b48ac915a22964537864304da0dec7d68c9b00160bbc18e801911ca19a455287e316da0b3c14b843e8037000c000802300362b446f580350eae23ec4808b2b005227841058ad721ae1c344b84035803601140004029800603143ca801114b229041638205069a0eb417c8531154a182c2bf92e91fb1006e0008023015e00d400d80290ead006e001879500222b245688a5914822a0c1638277154a15fc3d6806725d2023c00d921906a900a600180010b26010c01180af11f6304402b890116561e545648ad114b22904505864300522a9430582a90aea365422284e90f1100d600180af0f2a0ce41db89e1104626a405983f9041603a487090c71a9a0fcc0d0839715a22b2450584c715061d5c47d8901120630445958c031fe61a3c23c812c8003008c56f80230022012c2e880010069012e0118abe807b29644588a6e806b068c3aa400180462afc01180a1007a00448ca875311f62f545d183750162012c4818c03000222ec47c8b0b12022cac5688a591506290476d82c7006a2b5a058d247000500f6050804b00460044058875511f623e44818bd506d2300c0208001157e2f544158657002217445d1827114b23b6c01e882b15a22a54520852b0a860b1c476856c807b000c008833913c2208c06a80e9007902c60118abf01421d5447d800300222f540788da88143008c057875311f62afc5ea81fb002101fe001882301d22afc00380111b521b5403ec0191549012e011804b15bd01864af807c807b000c5d186d506ea00f4544404b8046004402591950ea623ec5ea806100e711048a340618006012c030889300462afc0018011004646543a988fb17aa2e8c1ba90af016e406c54a40618046012c8ca811d00220184039808f0ea623ec60880570046004403ec3e3152901ce8ca875311f20da41138a8315a2190c03e8a9d00e628e203ec8f906d212e2030c0030ea623ec5ea835300220edc4118f35231a0184018804080c3000c04387b3085e0dd460390708097000c011801100860d8c08d80af14b21d4c47d8bd5228e175c050402380c2008c03e8a7315aa2b6c3258a5d002202c402586c500be291488b82c700fe2a1c35480bf018e203c55440c78f22182c8a98116817f397454c407f941e004407d80f51551012e507879114e62b6c4b38011159a1a9402580fb03a62a1c16383a50eae23ec48088f911da38dc5958b0b0a7207f403f404b959a1a945078adb0c96259c554804b00522912058c00300462b5456d864b002202c408d889300be2a1c54c8a45206e02fa058c06100fa008c56a8adb0c9629740088acd0162291416380bd150e09dc55480dd153202fe2958f95183102f600183530f22147c36885a111d6013469584a708124c3c4008eed189902c60018acd0d4a0d4c56d864b0022034c93280d115320efc5438e2d08d63062051c361150d01a6231800280c3000c0118ac300fa29cc56a80a3188e01a410286c500c22a1c02786a90eb223e44828b0b0f76017c88b8779132101863628a0f14e62b6c52e801100c2291416380b120462aa429890f481632a6466a852b11ed01a600380030046028c03e8c47141e2b0c5398adb14ba2b540088acd070a1d5435288fb1202241414083291822236459587bb0162006419d8b4501b207a417a837500d207ac28087b4816329744b38a45222e496419882688147000c42c8003004601f456a8a5d00222b34352875311f620ac0498a87060e044c1b0409380062b0c3688363009a2a6429593a505421c9c554407d8046297403e800315aa260452282c70152283c3c98adb0c96259c008861f012e4c3454380e715521d5c30588fb120223e48fc88ed1c6e2cac585853903fa03f403f407d8006008c56a8a5d00fa2a1c30f8ac30d522b6c3258a5d12ce0044566875711f6240447c882b16562c2c1b4836103fa2524554808d011e291450782c711da38dc29c807f074602260018793069a26a45e981cf133a022408c407f858e37cc18780ef054901f6001861f15aa0194566926711f6000c3c98adb00220aec32a807d148a480412182c702ce2f4c55488ed0732073c0c8852b133a15dc2c08a9880cb010c00140238022008c05880650216024c0c5805f00fe028c146885e8147) (ReplayFast.packedGroup 6 0x6c00880750152187c03c8a5d159a2a6456a8a45150e2b0c16383ea80f34cb40088031004301ec3a8400f8006006c000800f1126007630f840c801f006c000800f010a1034001800f010a006c1e1811d008603140478adf0a8e1d4448188bb11f20da447d8bd514b22a0c008895f14822afc552899b0ba23b6c6d48ba30a622fc43008e3304e22042007c01b00020c84863800f0026027c87786a5006200660018dcd131a306a007c0030036004400083210086003c00e8a5d159a2b545548a4500322a1a007c00f00050076001803100864cb4062801b00221d4447d8bd5011e36a4060401b8006000419088230036007494080030036195403f8ade803b000c00d800106420edc79a89e11046021c00e9213158e25dc01080830a9a08ec0a483ab1f961e541f3401d8006021c0378001064226a400d865513c2082c41180e9201e0044057801d00fe2b3456a8aa90c8614c47a2917d098e01e40a2407f8036000c8078655015e0edc03f8795016643847d2906680ff02bc3a888fb11f22f541b4807e803b000c1db8b6a8037000c0008321076e3cd441180e9201e004408e80430212463400e801b232a028c3a888f906d201840a240a38006208c084801b201e010c8ca80e90022224c3a888fb11f22f541b4807f028900760018c551b06005402180b900da187c00e80cb088613e2028c57f1971008621c802100a10166158805881430cb4518409f948a0cb4507409981462b32048ca7306562912045cbfb03c2071203eca05066a29a203bca07066a29aa02ec0031276164c21a8c57043a07dc26382b700ed015e00180010d8a0392022c095182d00e6089800280330b1c13b4013940e0cb451e400594660cb44fe4001800a2b7c001800500262aa400885310002006438b85d50d5a4d8c10584450056291401b89911092202c6469307141d004e0028adf0002006400980030e2e1ab498d936326ea08149b0816f0606014c260903c80570dcc0014013800200140094019800a2b7c0028a5d0002006452282c7159a00449888039150e1aac4078753000600449888a5d148a0b1c47d88650a562a6448287bb11f22c2c6088aa915b61c5c56689670cfa1ae49b080752636048c539899106aa2b0c88b802b0b0a0cc40b48c47079d00e69888fff0e2e00442988e711551006656f800700062b3401c8a870d561d4c47c801111f6304448287bb00322aa4298883d06d2236409a89670cfa2b6c988897d18ea203c333841d082a2a6416781e90aa212145bd88df141e011402b8a7302ae0c741bc81ab0795015e0018339076e208c820900d01d208c2022c3670dce0a5427587148033098c001401391ea2b7a002cc690032015c000801100260014025804518d20172022c00300020014025871726c61ab40338013125a01c407080450f223f542aa85590202183c1b99152808b0044009804480bb01743b64057802647f200cc003000a0f5400040138026028400280010eaa23ec5ea80110032012e1ea8002802700040098004806f000c3568098802709640014005802600c401b80050a8e01f2002c0370062004c02b8005006e004c3a9809511f5001601b80310026015c001800700021c5c01b8011006202443c889d502061d4c7cd88fb11f2172c2ee85db18222f545858369000a45147d6876f13ee294c025838d011607c41d18284806f004c00080370142151c04f80110a8e00c480780a595ae2a0c5648a9512122902050c01300ea000204fc0110062004c5248a4b14a61d5c2eb8dc280eb1e4c1128074806f004c04f85470022000401b900f0eae23ec52c8ac9154a14c41ae40378026027c2a380110062000401b84411f35027e0008085800602140ca409b810e000a04ac03118222f543b78d81012a0dec52f8a6914c2191463a409594a61914075405780ae026c02cca5f0d5629a202bca490d56294a025ca571f42294a012c5d700b1004e00080130096015c01281850021015e009804b0022061400180950062004c025833d00ae4c0a04ac0030026012c018824f00fb1d4c02bc8fb17aa47f2025c0030096047c000404b8006004400980010072012c52c8ad700622b2454a8a410c8a14ac2eb82c710121f8c5d5890b19220d344e087748097000c00080390086012c086806f010d012e0008031033e012c008403990fe000a00ccaf10ed9004e00180010d6e006428f80570e2e1e4401c8095055a004c3a1887f07fa200412f827b1dda0f040c98c530ad1019e947800280bb37b42eb933480af006428f80010f3a1c5c0ce401980060004008801900ba1bb49ba8030803300640088001004a00c402240198022000400c805700bb01ec3aa40578dda065200cc003000200940188019008600442b9804b8eaa23ec47c8bd506d2017407f8da90eda02941638abd079216c470f4019800e000400886b7026a0064022cc6900470c8c6d48a668033000c38b833910462484806819b218a2032005c22b000500060118adf0032008c000800b004e004201ec035002100660118019232a00440058035823a018200cc0230002002c0088019004f29645378a95013e282a00cc00302360062000c02300160064000802715a2296454a8a41058e000c008852b15ae192c3f1889118ee412a013c00306724a0441140018046000400d8065001600445688a59152a))) (q (ReplayFast.packedGroup 6 0x81a010c0470002009c21080070f22075c1bd860b05c61004325803300220624010838f0ede14ac2eb890b0b1a499407b80748043000400381d7004e108417184010c961eb4074801301f60f1c07686a707d209ac06b8b2d1965004e00387910c1615fc0218163004e00642df80dd0076018c01080810481001e000801108e6009c21084010066001c009400f808e3b746c4400780be00040198473004e0044200842100260004023803305c606242398027001e0e3c4f683c70842100432581d7005a01a41ce8591000d00b6000804700e600cc171818908e6009c007838f13da004429584010ba21db448988db01b2245445d8911112a108432583570362077c01688790a461444443871107dd003e0008027001e10040198421000211cc00880138002011c03983e905c617443b6891311b603644858817171a192c0eb809d0b1a0dec1d2907f06d6052c129825704aa065a007c04700e60004019801105c6100423985d10eda244c46d80d91216205c0c4864b03ae003c1ce8591046e14c43ad8687095a20f40a6814f0e2215ea007c001008e009c21081d706f600cc00884730ba21db448a88bb12221fdc462818908020b8c01c800506ae06c400783c7009e1a9c6a28cf51f4207442fb81e9004a004c0bb80b7073e049c01a91d501d2087411f857d0092119401f400f800a16040074027805e011c00082e300660044013803d008a0e3c2eb80970479011601e80530002009c1ce803d01720fa41ab80f3002214c420082e3012e0f1c04e822e807b011c000801108e61744013803305c600f411e8591073a14c4200864b00ca0114128403d8002009c2c88011073a14c417184010c9601b404e825100ca0602013c04700020b8c200864b00660044046809d004e00c602a838e804f1e4c013857f0c16026c021806f02c5009e0008073008e004403b8539057600241718189007a0f1c353808f009e11cc2e8808d07d2100432580330eda00c448888cd118a02247d083bb0f0a07a401382451fae0c6a03bc001008e004423985d1011a027417184010c9600cc69a403d8f26160415d86d1013601bc917803c80eb00040a34073800210ea023c00107ad006e00d804680a315fc021805080070e840014061816a000a02cc3550005015e1f0800280a70f94001404d82ca000a024c0830005011632a80028087315c001403d927a000a01ad30f0005001e0039284806331cc001402787a6000a012d1330005008e10a80028043079c001401fa02e000a00ec2170005006e07080028033037c001401585ee000a009c2f900050036100800280130d3400140058676000a000c00300020c840088005001209ac00a8013040a484c923919102ee0e7c13c800d0032017c0134019846a000a009c013002b0024002800114e60cd4507401380620004002800900fa07e432283210026084435580188027000c0008009000a07e4322826b064221fc03b86a50031003e001898f007e3cd45da8693063100260078adf000a003c00085c50006003c004811b112604740088373232a0182007c057001300040048005001e01640488013000600240078001000a0244018801505be016406f8597205215542ab898b0b96103c1ba877512222314889897d26750056000800501220044011808b1221003e0008005001217140018475000200140048091002202f4018836300460094488890b122a225441c88171176003c33e80db03fe0efc02485c3002a1f8c1618e5b0a8602ac201401580220efc0008005012200940ff85c3162a37d41808187147203e4519400f800a004400080910062008c4888bfb0cee431c18f80552442291a004c003023a002449d800f002a01e456f401580060024056893b001e00441df82ff023a000419089d5218e4cb400a8acd15322a1c5548ad51c5a113c139889f119a446412683f10acd00569968013800a0112007c00902e22b7c001800902e221fc057893b0079002600480130a8e0014007801080270024002801100262754996875111f620ac04a80988027000c004800516f61ecc01c81e906ea12447f0848b087a102409c932d218e007c6e68c1b15990026001800500220024127800f8ea223ec5ea807315bd0026001887f000a00440048a5d159a024c56a86a50c650026001804d00020c84368930f0c7201a443f801f0bca0d8c0028011218600844888895001e324405b801300120d12009c003073e01c417e813d020a04cc8c640098006001c034801106c60efc01280052186244444a887f003e00840078543081e431c69a8c91014e245445d8bfb119e20e402686d10c72179417f811d000205640dc80c9002a1f9c26e8515109a128419b844508b2002443c8941231a10a454f8aa10e22123a007ca910d4a2a3a002c0030002006c01a801d0002006c01a840d00861e540008035003643bc008809f001e00142eb852b044a025c018801318be02844fd40438006000401a801b21de004404f800f000a175c2068793057600c40a0802112221a8c3528895002632440ca8717016e3d246dd8610806b01d456f800f00ea01ec01a8003040a010c351919515d619d40298b3b099e1364233901d00e24b4c15a83bb1a8d00d6008800f00ea00d203dc003008601d42a3800f0036004487080a514b101e62a38061002101d60018043001e) (q (ReplayFast.packedGroup 5 0x137a004c001008e003c002838f0022175c001801302f6139c767889512221dd41ba879d00061ae400482bb061a007402781c300ae1c6c3a14013808e00040078011031200141c7847300260f1c58f889512220102009c8f50005002e0238001000a0e3c00885d7001e002c273888b1d9d003e00084da800f15bc0eb809d1ea611b2002c0010006001c356892d00ce006c03880050842003c0288fd5073a004429887170f224d8c0eb89d507d240a4021855906ae334c08085f722a5003e0238001000a1084001800708e6004438b804b0ba24d8c222802b07d2004c030800e802700040238473073a16446ac8dc4801f0d5c00781d6800f000c9b08001001a0fa42b780030e2e00440038357000a1084135801303ae02741d280f5073a084c2bf87ad11e6486c02c4013808e00040068007000a10841f4801106ae016c239400b8016000a006c9d50005001e003859700060ff438b80190d724d8402c88830aad001e0008047002211cc2e880050ade00cc00187170d7227549b0804d013a07942c2931b00b10016042800380020b8c00884010066009c009839d000a000c1ab81d7008e01cc000838f0bae14c4210864b06f61dbc38189111226242c48b80c30176225441c880711b6138c0c78b6d059a1c442b1857b04a612b43754003820e000a002c001002e017c001c047000201cc0088013073a14c4003802708420b8c200864b00660624001838f0bae08f405e8357000a0fa413580f3001a0b2c00a8911112a211441c87a10a863aa44478b6d0612106418940158002011c7df838e801b00040188046800b000402380070f22000c009803305c600441c785d7047a009c368851f1ade2004210800503ae0dec38180b7004600540068fe1073e05cc06640038002000c00bc3e905c61004325801100260e74298802708420084135835701e6005c0eb4003808e0004019801105c61004013842103ae0dec01287751226236c06c802106ae004c1ce8917031e0624298890b107a244446782ff000e1e440018fd50bde003415b801f1c320f1c353844f0c0d00962e580038002075c17f802106ae004c1ce8007004e1084019840100220b8c002800300ba0f1c027802903d200940118177021e265c1cf82b3019a1cac01a40298002011c22781890d4e14c43258fa11cca230446482cd1692063c0fe860680430004023801100260e742988007004e108417184010c9600cc069858d03ae242c1bd87750b9600a2009c001008e009c21082e30802192c019801103ae0dec0108013071e1dbc295890b00be1632009c021000e1e44305802703ea01442bf801301da01ac380857522a6) (ReplayFast.packedGroup 2 0x30002033a001c0470002000c00286ad000e108402585d50416075c1bd876f1222211400683e905c235f2003c003006e00160238001000a0e3c008852b0016002400384208013000c004879d04490026023800100160024002838f0022175c29580030b221c5c2b781d7013a13bc9168445132a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h56 h58 h59 h63 h64 h84 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z882 84),(R Z4023 u109 109),(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),(R Z4108 u117 117),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1818,Z2598⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,Z1325,(R u71 Z2004 71),Z2792⟩,⟨⟨(R u7 Z691 7),(R Z3952 u93 93),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,Z2251,(R u127 (R u125 Z3251 125) 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3498,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z929 84),Z4056,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1710,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3719,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),Z4126,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z530,Z3898,Z530,Z530⟩,Z1375,Z2059,(R u127 Z2849 127)⟩,⟨⟨Z739,Z3968,Z739,Z739⟩,(R (R Z1532 u93 93) u126 126),Z2267,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z993 84),(R Z4073 u56 56),(R u84 Z993 84),(R u84 Z993 84)⟩,Z1744,Z2487⟩,⟨⟨Z433,Z3775,Z433,Z433⟩,⟨(R u57 Z1223 57),Z4144,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),Z2684⟩,⟨⟨Z576,Z3916,Z576,Z576⟩,(R u84 Z1406 84),Z2126,Z2909⟩,⟨⟨Z772,(R Z3988 u93 93),Z772,Z772⟩,(R Z1581 u93 93),(R Z2297 u61 61),Z3352⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3618,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4091,Z1057,Z1057⟩,Z1778,Z2554⟩,⟨⟨Z466,Z3821,Z466,Z466⟩,⟨Z1283,(R Z4165 u126 126),Z1283,Z1283⟩,(R u7 Z1965 7),Z2713⟩,⟨⟨(R u6 Z648 6),(R Z3932 u56 56),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1431,(R (R Z2191 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z808 1),Z4004,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1621,Z2341,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,(R Z4027 u117 117),Z896,Z896⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨(R u71 Z311 71),Z3690,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4113,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1824 u44 44),(R Z2615 u59 59)⟩,⟨⟨Z510,Z3868,Z510,Z510⟩,Z1336,Z2016,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u7 Z701 7),Z3956,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1493,Z2255,(R u127 (R Z3262 u123 123) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3517,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z4060,Z939,Z939⟩,Z1720,Z2464⟩,⟨⟨(R u1 Z377 1),Z3733,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1163,(R Z4130 u126 126),Z1163,Z1163⟩,Z1860,Z2655⟩,⟨⟨(R Z550 u44 44),Z3902,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1381,(R u57 Z2067 57),Z2888⟩,⟨⟨Z749,(R Z3972 u56 56),Z749,Z749⟩,Z1537,Z2271,Z3322⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3578,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),(R Z4078 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1749,(R u57 Z2497 57)⟩,⟨⟨Z442,Z3783,Z442,Z442⟩,⟨(R u57 Z1231 57),(R Z4149 u56 56),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1926,(R u84 Z2688 84)⟩,⟨⟨Z580,Z3920,Z580,Z580⟩,(R u84 Z1410 84),(R (R Z2143 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨Z781,Z3992,Z781,Z781⟩,(R Z1609 u64 64),(R Z2302 u61 61),Z3372⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3633,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),Z4095,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1786,(R Z2565 u58 58)⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,(R Z1292 u58 58),(R u7 Z1976 7),(R Z2724 u61 61)⟩,⟨⟨Z656,(R Z3936 u126 126),Z656,Z656⟩,Z1440,(R (R Z2195 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨Z845,(R Z4008 u56 56),Z845,Z845⟩,Z1626,Z2346,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z4048,Z916,Z916⟩,Z1694,(R u127 Z2418 127)⟩,⟨⟨Z315,Z3707,Z315,Z315⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1828,(R Z2620 u59 59)⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,(R Z1346 u59 59),Z2038,Z2819⟩,⟨⟨(R u71 Z717 71),Z3960,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,Z2259,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3547,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z979 84),Z4065,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1727,Z2472⟩,⟨⟨Z391,Z3756,Z391,Z391⟩,⟨(R u84 Z1196 84),(R (R Z4135 u109 109) u117 117),(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1879,Z2676⟩,⟨⟨Z554,Z3908,Z554,Z554⟩,Z1388,(R u57 Z2076 57),Z2895⟩,⟨⟨Z758,(R Z3976 u126 126),Z758,Z758⟩,Z1546,Z2277,Z3328⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3591,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1005,(R Z4082 u93 93),Z1005,Z1005⟩,Z1760,(R u57 Z2505 57)⟩,⟨⟨Z450,Z3789,Z450,Z450⟩,⟨Z1269,(R Z4154 u56 56),Z1269,Z1269⟩,(R u70 Z1944 70),(R u84 Z2692 84)⟩,⟨⟨(R Z601 u5 5),Z3924,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1414,Z2161,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z789,Z3996,Z789,Z789⟩,(R Z1613 u64 64),Z2332,Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3642,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),Z4099,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1797,Z2586⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,Z1312,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),Z2205,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z866 u20 20),(R Z4012 u126 126),(R Z866 u20 20),(R Z866 u20 20)⟩,Z1634,Z2368,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4052,Z924,Z924⟩,Z1701,Z2435⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3713,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),(R Z4121 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z525,Z3881,Z525,Z525⟩,(R (R Z1371 u89 89) u123 123),Z2048,Z2838⟩,⟨⟨(R u71 Z729 71),Z3964,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,Z2263,Z3308⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z983 84),Z4069,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1736,Z2483⟩,⟨⟨Z424,Z3760,Z424,Z424⟩,⟨Z1204,Z4140,Z1204,Z1204⟩,(R u6 Z1909 6),(R u84 Z2680 84)⟩,⟨⟨Z563,(R Z3912 u93 93),Z563,Z563⟩,Z1402,(R u57 Z2083 57),Z2905⟩,⟨⟨Z766,Z3984,Z766,Z766⟩,(R u127 Z1569 127),Z2285,Z3337⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3613,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),(R (R Z4086 u56 56) u93 93),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1773,Z2545⟩,⟨⟨Z457,Z3803,Z457,Z457⟩,⟨Z1274,(R Z4159 u117 117),Z1274,Z1274⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨Z633,Z3928,Z633,Z633⟩,(R u84 Z1418 84),(R (R Z2168 u105 105) u122 122),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4000,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1617,Z2336,Z3385⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3653,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),(R Z4104 u109 109),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z495,Z3858,Z495,Z495⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1999 71),Z2770⟩,⟨⟨(R u70 Z677 70),Z3948,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1484,(R (R Z2220 u105 105) u123 123),(R u127 (R u125 Z3239 125) 127)⟩,⟨⟨(R u84 Z875 84),Z4019,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1638,Z2383,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z884 84),Z4024,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u1 Z1650 1),Z2393⟩,⟨⟨(R u71 Z308 71),Z3675,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,(R Z4109 u56 56),Z1105,Z1105⟩,(R Z1820 u44 44),Z2600⟩,⟨⟨Z504,Z3863,Z504,Z504⟩,Z1328,Z2005,(R (R Z2800 u117 117) u126 126)⟩,⟨⟨(R u7 Z694 7),Z3953,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,Z2252,(R u127 (R u125 Z3252 125) 127)⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨(R u84 Z931 84),Z4057,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1715,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3721,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),(R Z4127 u117 117),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,Z2647⟩,⟨⟨Z533,Z3899,Z533,Z533⟩,Z1376,Z2060,(R u127 Z2850 127)⟩,⟨⟨Z742,(R Z3969 u117 117),Z742,Z742⟩,Z1534,Z2268,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z994 84),Z4074,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1745,(R u57 Z2490 57)⟩,⟨⟨Z434,Z3776,Z434,Z434⟩,⟨(R u57 Z1225 57),(R Z4145 u126 126),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),Z2685⟩,⟨⟨Z577,Z3917,Z577,Z577⟩,Z1407,(R (R Z2138 u44 44) u58 58),Z2910⟩,⟨⟨Z775,Z3989,Z775,Z775⟩,Z1587,(R Z2299 u61 61),Z3353⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3619,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1060 6),Z4092,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,Z2557⟩,⟨⟨Z468,Z3823,Z468,Z468⟩,Z1286,(R u7 Z1967 7),Z2719⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1434,(R Z2192 u44 44),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z814,(R Z4005 u117 117),Z814,Z814⟩,Z1622,Z2342,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3467,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,(R Z4028 u56 56),Z898,Z898⟩,(R u65 Z1673 65),(R u127 Z2414 127)⟩,⟨⟨(R u71 Z312 71),Z3692,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),(R Z4114 u109 109),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1825 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,Z1339,Z2022,(R Z2805 u126 126)⟩,⟨⟨(R u7 Z704 7),Z3957,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1494,Z2256,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3519,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,(R Z4061 u126 126),Z942,Z942⟩,Z1721,Z2465⟩,⟨⟨(R u1 Z379 1),Z3735,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1186 u20 20) u56 56),(R Z4132 u109 109),(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1866,Z2661⟩,⟨⟨(R Z551 u44 44),Z3903,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1382,(R u57 Z2070 57),Z2891⟩,⟨⟨Z751,Z3973,Z751,Z751⟩,Z1539,Z2272,Z3323⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3579,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),(R Z4079 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1751,(R u57 Z2499 57)⟩,⟨⟨Z443,Z3784,Z443,Z443⟩,⟨(R u57 Z1232 57),Z4150,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1935 70),(R u84 Z2689 84)⟩,⟨⟨Z590,(R Z3921 u109 109),Z590,Z590⟩,Z1411,Z2154,(R u57 Z2928 57)⟩,⟨⟨Z784,Z3993,Z784,Z784⟩,(R Z1610 u64 64),Z2329,Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3635,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z4096,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,(R Z2566 u58 58)⟩,⟨⟨Z477,Z3833,Z477,Z477⟩,(R Z1293 u58 58),(R u7 Z1977 7),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3939,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1450 u61 61),(R Z2196 u59 59),Z3178⟩,⟨⟨Z850,Z4009,Z850,Z850⟩,Z1627,Z2348,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z919 u20 20),(R Z4049 u93 93),(R Z919 u20 20),(R Z919 u20 20)⟩,Z1695,(R u127 Z2425 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3708,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4118 u117 117),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1830,Z2630⟩,⟨⟨Z521,Z3877,Z521,Z521⟩,(R Z1347 u59 59),Z2042,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u71 Z720 71),(R Z3961 u109 109),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2260,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3548,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z980 84),Z4066,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1730,Z2473⟩,⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1198,(R (R Z4136 u56 56) u109 109),Z1198,Z1198⟩,(R (R (R Z1902 u69 69) u109 109) u117 117),(R u84 Z2677 84)⟩,⟨⟨Z557,Z3909,Z557,Z557⟩,Z1391,(R u57 Z2078 57),Z2897⟩,⟨⟨Z760,Z3979,Z760,Z760⟩,Z1565,Z2280,Z3331⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3593,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,(R Z4083 u93 93),Z1013,Z1013⟩,Z1763,(R u57 Z2506 57)⟩,⟨⟨Z451,Z3791,Z451,Z451⟩,⟨Z1270,Z4155,Z1270,Z1270⟩,(R u70 Z1946 70),(R u84 Z2693 84)⟩,⟨⟨(R Z602 u5 5),Z3925,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1415 84),(R (R Z2164 u105 105) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z790,(R Z3997 u109 109),Z790,Z790⟩,Z1614,Z2333,Z3380⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3647,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),(R Z4100 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z484,Z3840,Z484,Z484⟩,(R Z1316 u89 89),(R u71 Z1991 71),Z2760⟩,⟨⟨(R u70 Z673 70),Z3943,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1454 u61 61),Z2214,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z868 u20 20),Z4016,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1635,(R (R Z2379 u109 109) u126 126),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z4053,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1704,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3715,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),(R Z4123 u109 109),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,(R Z2643 u113 113)⟩,⟨⟨Z526,Z3895,Z526,Z526⟩,(R (R Z1372 u89 89) u123 123),Z2049,Z2839⟩,⟨⟨(R u71 Z730 71),Z3965,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1529 u93 93) u126 126),Z2264,Z3309⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z984 84),Z4070,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1741,Z2484⟩,⟨⟨Z425,Z3762,Z425,Z425⟩,⟨(R u84 Z1207 84),Z4141,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R u6 Z1912 6),Z2681⟩,⟨⟨Z566,Z3913,Z566,Z566⟩,(R u84 Z1403 84),Z2086,Z2906⟩,⟨⟨Z768,Z3985,Z768,Z768⟩,(R u127 Z1570 127),Z2289,Z3339⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3614,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),(R Z4087 u93 93),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1774,Z2547⟩,⟨⟨Z459,Z3806,Z459,Z459⟩,⟨Z1275,(R (R Z4160 u117 117) u126 126),Z1275,Z1275⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨(R u6 Z638 6),(R Z3929 u117 117),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u84 Z1419 84),(R Z2169 u122 122),Z3097⟩,⟨⟨(R u1 Z800 1),Z4001,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1618,Z2337,Z3386⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3656,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z4105,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1806,(R Z2593 u122 122)⟩,⟨⟨Z496,Z3859,Z496,Z496⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2000 71),Z2771⟩,⟨⟨(R u70 Z679 70),Z3949,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,(R Z2221 u123 123),(R u127 (R u125 Z3240 125) 127)⟩,⟨⟨Z876,Z4020,Z876,Z876⟩,Z1639,Z2384,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z886 84),Z4025,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u1 Z1656 1),Z2395⟩,⟨⟨(R u71 Z309 71),Z3680,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,(R Z1821 u44 44),Z2604⟩,⟨⟨Z506,Z3864,Z506,Z506⟩,Z1330,Z2011,(R (R Z2801 u117 117) u126 126)⟩,⟨⟨(R u7 Z695 7),Z3954,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1491,Z2253,(R u127 (R u125 Z3253 125) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3501,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z933 84),(R Z4058 u117 117),(R u84 Z933 84),(R u84 Z933 84)⟩,Z1716,Z2462⟩,⟨⟨(R u1 Z373 1),Z3722,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),(R Z4128 u56 56),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,Z2649⟩,⟨⟨Z535,Z3900,Z535,Z535⟩,Z1378,Z2061,(R Z2855 u117 117)⟩,⟨⟨Z745,(R Z3970 u117 117),Z745,Z745⟩,Z1535,Z2269,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3575,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),(R Z4075 u126 126),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨Z437,Z3778,Z437,Z437⟩,⟨(R u57 Z1226 57),Z4147,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1924 6),(R u84 Z2686 84)⟩,⟨⟨Z578,Z3918,Z578,Z578⟩,Z1408,(R (R Z2140 u44 44) u58 58),Z2911⟩,⟨⟨Z777,Z3990,Z777,Z777⟩,Z1590,(R Z2300 u61 61),Z3355⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3620,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1063 6),(R Z4093 u109 109),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R Z2562 u58 58)⟩,⟨⟨Z469,Z3824,Z469,Z469⟩,Z1290,(R u7 Z1971 7),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3934,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1436,(R (R Z2193 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),(R Z4006 u117 117),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1624,Z2343,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z4029,Z911,Z911⟩,(R (R Z1687 u105 105) u113 113),Z2415⟩,⟨⟨(R u71 Z313 71),Z3696,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4115,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1826,Z2617⟩,⟨⟨Z513,Z3874,Z513,Z513⟩,(R Z1344 u59 59),(R Z2034 u56 56),Z2806⟩,⟨⟨(R u7 Z706 7),Z3958,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1496,Z2257,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,(R Z4063 u93 93),Z950,Z950⟩,Z1722,Z2466⟩,⟨⟨(R u1 Z382 1),Z3737,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1193,(R Z4133 u109 109),Z1193,Z1193⟩,Z1869,Z2674⟩,⟨⟨(R Z552 u44 44),Z3904,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1385,(R u57 Z2072 57),Z2892⟩,⟨⟨Z752,Z3974,Z752,Z752⟩,Z1540,Z2273,Z3324⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3582,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),(R Z4080 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1752,(R u57 Z2502 57)⟩,⟨⟨Z446,Z3786,Z446,Z446⟩,⟨(R u57 Z1234 57),(R Z4151 u126 126),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1938 70),Z2690⟩,⟨⟨Z596,(R Z3922 u109 109),Z596,Z596⟩,(R u84 Z1412 84),Z2156,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z786,Z3994,Z786,Z786⟩,(R Z1611 u64 64),Z2330,Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3637,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),(R Z4097 u117 117),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1794,(R Z2567 u58 58)⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,(R Z1294 u58 58),(R u7 Z1978 7),Z2753⟩,⟨⟨(R u70 Z667 70),Z3940,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),Z2201,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z854,Z4010,Z854,Z854⟩,Z1629,Z2351,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3477,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z921 u20 20),Z4050,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1696,(R u127 Z2427 127)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3710,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),(R Z4119 u56 56),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1833,Z2639⟩,⟨⟨Z522,Z3878,Z522,Z522⟩,Z1365,Z2043,(R (R Z2831 u56 56) u63 63)⟩,⟨⟨(R u71 Z721 71),(R Z3962 u109 109),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1502,Z2261,(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨(R u84 Z981 84),Z4067,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1731,Z2479⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3758,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u84 Z1200 84),(R Z4137 u109 109),(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R (R (R Z1903 u69 69) u109 109) u117 117),Z2678⟩,⟨⟨Z559,Z3910,Z559,Z559⟩,Z1394,(R u57 Z2080 57),Z2899⟩,⟨⟨Z761,Z3980,Z761,Z761⟩,Z1566,Z2281,Z3333⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3596,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,(R Z4084 u93 93),Z1019,Z1019⟩,Z1768,Z2511⟩,⟨⟨Z453,Z3792,Z453,Z453⟩,⟨Z1271,(R Z4156 u126 126),Z1271,Z1271⟩,(R u70 Z1947 70),Z2694⟩,⟨⟨Z607,Z3926,Z607,Z607⟩,(R u84 Z1416 84),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,(R Z3998 u109 109),Z792,Z792⟩,Z1615,Z2334,Z3382⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3651,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z4102,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z490,Z3841,Z490,Z490⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1993 71),Z2761⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,(R (R Z2217 u105 105) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z871 u20 20),Z4017,(R Z871 u20 20),(R Z871 u20 20)⟩,Z1636,(R (R Z2380 u109 109) u126 126),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z926 84),(R Z4054 u109 109),(R u84 Z926 84),(R u84 Z926 84)⟩,Z1705,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3716,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z4124,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z527,Z3896,Z527,Z527⟩,(R Z1373 u123 123),Z2051,(R u127 Z2840 127)⟩,⟨⟨(R u71 Z732 71),Z3966,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1530 u93 93) u126 126),Z2265,Z3310⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z985 84),Z4071,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1742,Z2485⟩,⟨⟨Z427,Z3763,Z427,Z427⟩,⟨Z1213,(R Z4142 u117 117),Z1213,Z1213⟩,(R u6 Z1918 6),(R u84 Z2682 84)⟩,⟨⟨Z574,Z3914,Z574,Z574⟩,Z1404,Z2117,Z2907⟩,⟨⟨Z769,Z3986,Z769,Z769⟩,(R u127 Z1578 127),Z2291,Z3341⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3615,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R (R Z1055 u69 69) u93 93) u117 117),(R (R Z4088 u93 93) u126 126),(R (R (R Z1055 u69 69) u93 93) u117 117),(R (R (R Z1055 u69 69) u93 93) u117 117)⟩,Z1775,Z2548⟩,⟨⟨Z460,Z3817,Z460,Z460⟩,⟨Z1277,(R Z4162 u56 56),Z1277,Z1277⟩,Z1958,Z2706⟩,⟨⟨(R u6 Z644 6),(R Z3930 u117 117),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1420,Z2170,Z3098⟩,⟨⟨(R u1 Z802 1),Z4002,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1619,Z2339,Z3388⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3658,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4106,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1809,Z2594⟩,⟨⟨Z500,Z3860,Z500,Z500⟩,(R Z1321 u122 122),(R u71 Z2002 71),(R Z2776 u56 56)⟩,⟨⟨Z682,Z3950,Z682,Z682⟩,Z1486,(R (R Z2222 u105 105) u123 123),(R u127 (R u125 Z3241 125) 127)⟩,⟨⟨Z878,Z4021,Z878,Z878⟩,Z1640,Z2386,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3454,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z4026,Z889,Z889⟩,(R u1 Z1659 1),(R Z2406 u63 63)⟩,⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),(R Z4111 u126 126),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1823 u44 44),Z2610⟩,⟨⟨Z507,Z3866,Z507,Z507⟩,Z1334,Z2013,(R (R Z2803 u117 117) u126 126)⟩,⟨⟨(R u7 Z697 7),Z3955,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1492,Z2254,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3503,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,(R Z4059 u56 56),Z937,Z937⟩,Z1718,Z2463⟩,⟨⟨(R u1 Z376 1),Z3724,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,Z1851,Z2650⟩,⟨⟨(R Z549 u44 44),Z3901,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1379,Z2063,Z2887⟩,⟨⟨Z746,(R Z3971 u56 56),Z746,Z746⟩,Z1536,Z2270,Z3321⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨(R u84 Z999 84),(R Z4077 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1748,(R u57 Z2496 57)⟩,⟨⟨Z440,Z3780,Z440,Z440⟩,⟨(R u57 Z1229 57),(R Z4148 u117 117),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1925 6),Z2687⟩,⟨⟨Z579,Z3919,Z579,Z579⟩,(R u84 Z1409 84),(R (R Z2141 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z778,Z3991,Z778,Z778⟩,Z1599,(R Z2301 u61 61),Z3359⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3632,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z4094,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,(R Z2563 u58 58)⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,(R Z1291 u58 58),(R u7 Z1974 7),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z653 6),(R Z3935 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1439,(R (R Z2194 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4007 u56 56),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1625,Z2345,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,(R Z4030 u126 126),Z913,Z913⟩,Z1693,(R u127 Z2416 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3697,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1126 7),Z4116,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1827,(R Z2618 u59 59)⟩,⟨⟨Z516,Z3875,Z516,Z516⟩,(R Z1345 u59 59),(R Z2035 u56 56),Z2818⟩,⟨⟨Z709,Z3959,Z709,Z709⟩,Z1497,Z2258,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3546,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z978 84),Z4064,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1724,Z2470⟩,⟨⟨(R u1 Z385 1),Z3746,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u84 Z1194 84),(R Z4134 u109 109),(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R Z1875 u5 5),Z2675⟩,⟨⟨(R Z553 u44 44),Z3907,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1387,(R u57 Z2074 57),Z2893⟩,⟨⟨Z755,(R Z3975 u126 126),Z755,Z755⟩,Z1545,Z2274,Z3327⟩⟩,⟨⟨⟨Z189,Z3589,Z189,Z189⟩,⟨(R u84 Z1003 84),(R (R Z4081 u93 93) u109 109),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1754,(R u57 Z2503 57)⟩,⟨⟨Z448,Z3787,Z448,Z448⟩,⟨(R u57 Z1235 57),(R Z4153 u117 117),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),(R u84 Z2691 84)⟩,⟨⟨Z599,Z3923,Z599,Z599⟩,Z1413,Z2158,Z3052⟩,⟨⟨Z787,Z3995,Z787,Z787⟩,(R Z1612 u64 64),Z2331,Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3641,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),(R Z4098 u56 56),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1795,Z2583⟩,⟨⟨Z480,Z3837,Z480,Z480⟩,(R Z1295 u58 58),Z1979,Z2758⟩,⟨⟨(R u70 Z668 70),Z3941,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1452 u61 61),Z2203,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z863,(R Z4011 u126 126),Z863,Z863⟩,Z1633,Z2366,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3486,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z922 u20 20),Z4051,(R Z922 u20 20),(R Z922 u20 20)⟩,Z1698,(R Z2430 u109 109)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3712,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z524,Z3879,Z524,Z524⟩,(R (R Z1370 u89 89) u123 123),Z2045,(R u127 Z2837 127)⟩,⟨⟨(R u71 Z726 71),Z3963,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,Z2262,Z3307⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3563,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z982 84),(R Z4068 u109 109),(R u84 Z982 84),(R u84 Z982 84)⟩,Z1733,Z2482⟩,⟨⟨Z421,Z3759,Z421,Z421⟩,⟨(R u84 Z1202 84),(R (R Z4138 u109 109) u126 126),(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1905,Z2679⟩,⟨⟨Z560,(R Z3911 u93 93),Z560,Z560⟩,(R Z1396 u20 20),(R u57 Z2081 57),Z2900⟩,⟨⟨Z763,Z3983,Z763,Z763⟩,(R u127 Z1567 127),Z2283,Z3335⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3602,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1022,(R (R Z4085 u93 93) u117 117),Z1022,Z1022⟩,Z1769,Z2541⟩,⟨⟨Z454,Z3801,Z454,Z454⟩,⟨Z1272,(R (R Z4158 u56 56) u117 117),Z1272,Z1272⟩,(R u70 Z1949 70),Z2701⟩,⟨⟨(R (R (R Z631 u69 69) u93 93) u109 109),Z3927,(R (R (R Z631 u69 69) u93 93) u109 109),(R (R (R Z631 u69 69) u93 93) u109 109)⟩,Z1417,(R (R Z2167 u105 105) u122 122),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3999,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1616,Z2335,Z3384⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3652,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1994 71),Z2762⟩,⟨⟨(R u70 Z676 70),Z3947,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1482,(R (R Z2219 u105 105) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u84 Z873 84),(R Z4018 u93 93),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1637,Z2382,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z928 84),Z4055,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1707,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3718,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z4125,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,(R Z2645 u123 123)⟩,⟨⟨Z528,Z3897,Z528,Z528⟩,(R (R Z1374 u89 89) u123 123),Z2054,(R u127 Z2841 127)⟩,⟨⟨Z735,Z3967,Z735,Z735⟩,(R (R Z1531 u93 93) u126 126),Z2266,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z986 84),(R Z4072 u117 117),(R u84 Z986 84),(R u84 Z986 84)⟩,Z1743,Z2486⟩,⟨⟨Z431,Z3774,Z431,Z431⟩,⟨(R u57 Z1220 57),(R Z4143 u56 56),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1920 6),(R u84 Z2683 84)⟩,⟨⟨Z575,Z3915,Z575,Z575⟩,Z1405,Z2124,Z2908⟩,⟨⟨Z771,(R Z3987 u93 93),Z771,Z771⟩,(R u127 Z1579 127),Z2294,Z3351⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3616,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R (R Z1056 u69 69) u93 93) u117 117),Z4090,(R (R (R Z1056 u69 69) u93 93) u117 117),(R (R (R Z1056 u69 69) u93 93) u117 117)⟩,Z1777,Z2551⟩,⟨⟨Z463,Z3820,Z463,Z463⟩,⟨Z1281,(R (R Z4163 u56 56) u126 126),Z1281,Z1281⟩,(R u7 Z1962 7),Z2707⟩,⟨⟨(R u6 Z647 6),(R Z3931 u56 56),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u84 Z1421 84),Z2188,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z4003,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1620,Z2340,Z3390⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3660,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z4107,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1812,Z2597⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,Z1322,(R u71 Z2003 71),Z2791⟩,⟨⟨Z686,(R Z3951 u93 93),Z686,Z686⟩,Z1487,Z2250,(R u127 Z3247 127)⟩,⟨⟨Z880,Z4022,Z880,Z880⟩,(R u1 Z1644 1),Z2387,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
