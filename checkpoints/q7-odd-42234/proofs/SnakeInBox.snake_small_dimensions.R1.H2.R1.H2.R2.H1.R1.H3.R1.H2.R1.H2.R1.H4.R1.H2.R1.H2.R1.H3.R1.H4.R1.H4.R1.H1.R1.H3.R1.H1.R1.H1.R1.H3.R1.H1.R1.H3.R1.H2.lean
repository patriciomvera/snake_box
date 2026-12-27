import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203907735787) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 3408215) (lf 2617548835) (lf 2617548835)) (node (lf 11584834533905444192282) (lf 119860995244116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 999917878962077846)) (node (node (lf 253959) (lf 68726792364093) (lf 253959) (lf 253959)) (node (lf 89464347790445215167578120) (lf 3441023) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12819308721) (lf 139103053766813)) (node (node (lf 30238247673875) (lf 3211535) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 14227767303) (lf 7449485359) (lf 7449485359)) (lf 57729796874311) (lf 123710025179345)) (node (node (lf 837756402579759250) (lf 3473717) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638441930791) (lf 136349643374616) (lf 34638441930791) (lf 34638441930791)) (lf 14966989007) (lf 7047028777))) (node (node (node (lf 1597587) (lf 9372026984762366017710) (lf 1597587) (lf 1597587)) (node (lf 3557072931) (lf 3375457) (lf 3557072931) (lf 3557072931)) (node (lf 68723570810925) (lf 123159932829786) (lf 68723570810925) (lf 68723570810925)) (lf 1794139)) (node (node (lf 139273) (lf 1720445434923434078) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 1187973) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 69825498701903)) (node (node (lf 100615985488019) (lf 3424537) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 16912449543) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 12684861595) (lf 3522875) (lf 12684861595) (lf 12684861595)) (node (lf 104465886920854) (lf 139649252048936) (lf 104465886920854) (lf 104465886920854)) (lf 132506252353741) (lf 59930565173291))) (node (node (node (lf 1122439) (lf 1085498367919587504) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 3539303) (lf 56627600613411) (lf 56627600613411)) (node (lf 16980091053) (lf 138553901154406) (lf 16980091053) (lf 16980091053)) (lf 999920078253801626)) (node (node (lf 3422773267) (lf 1729453183866994808) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 14362386518) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 10330428900450345598984) (lf 3391779) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3557187619) (lf 14227767313) (lf 3557187619) (lf 3557187619)) (lf 7315497035) (lf 1603338648525766692)) (node (node (lf 6375596059) (lf 3342661) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974313) (lf 116560447045686) (lf 101717107974313) (lf 101717107974313)) (lf 1744981) (lf 129758144315562))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 100617059360931) (lf 3506547) (lf 100617059360931) (lf 100617059360931)) (lf 17114325179) (lf 53332555767837)) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234853) (lf 17046741118) (lf 7315234853) (lf 7315234853)) (lf 47834057990211) (lf 1843297)) (node (node (lf 50029859676187) (lf 3522857) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538930286613) (lf 16912449553) (lf 33538930286613) (lf 33538930286613)) (lf 15906480325) (lf 131407143297191)) (node (node (lf 53328528793629) (lf 3490125) (lf 53328528793629) (lf 53328528793629)) (node (lf 9150418326558640242840) (lf 128655343566906) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 52232641470535) (lf 139104396091597)))) (node (node (node (node (lf 286727) (lf 132507192058063) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 3539287) (lf 2886000675) (lf 2886000675)) (node (lf 105015911211163) (lf 16107864148) (lf 105015911211163) (lf 105015911211163)) (lf 119311441764505)) (node (node (lf 9961593105864873607174) (lf 14020102025498287898684) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824421) (lf 3178881) (lf 97318121824421) (lf 97318121824421)) (lf 12685090977) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 3326223) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 14630469639) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 123709890896033)) (node (node (lf 1946378261) (lf 3408183) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 100066832859176) (lf 30239992635415) (lf 30239992635415)) (lf 16040714443) (lf 136904835915945))) (node (node (node (lf 73733) (lf 9372022478413690945710) (lf 73733) (lf 73733)) (node (lf 3557138469) (lf 3514795) (lf 3557138469) (lf 3557138469)) (node (lf 11658900734476825231388) (lf 136354072559706) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 52232909905995)) (node (node (lf 1187977) (lf 1720444884026638398) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 11275378728) (lf 58827831877675) (lf 58827831877675)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 6715326495144419672198) (lf 3162395) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702701) (lf 10200743953) (lf 11879702701) (lf 11879702701)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 14832378013) (lf 3309885) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136309) (lf 116560312827956) (lf 66524279136309) (lf 66524279136309)) (lf 1080987069898670224) (lf 58830516477995))) (node (node (node (lf 1122313) (lf 1085497268139327664) (lf 1122313) (lf 1122313)) (node (lf 30239724199971) (lf 3457387) (lf 30239724199971) (lf 30239724199971)) (node (lf 34638576148527) (lf 138554169589866) (lf 34638576148527) (lf 34638576148527)) (lf 1810525)) (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 15033475168) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926090784102505085681668) (lf 140202699612375)) (node (node (lf 119307817394327) (lf 3178789) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405331) (lf 14630469649) (lf 3691405331) (lf 3691405331)) (lf 6241755205) (lf 57731273482311)) (node (node (lf 10805829787) (lf 3375433) (lf 10805829787) (lf 10805829787)) (node (lf 12416639129) (lf 126456051843126) (lf 12416639129) (lf 12416639129)) (lf 1531274456545771588) (lf 7315742797))) (node (node (node (lf 1417361) (lf 8590925880) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 3187075) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17114325167) (lf 68725718556701)) (node (node (lf 117108257235091) (lf 3547567) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 10200743943) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 70925010329681)) (node (node (lf 50031738707987) (lf 3260715) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 92369177608216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465227) (lf 127558852591782)) (node (node (lf 10625756950164884652048) (lf 3342673) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34638710399003) (lf 139650460008506) (lf 34638710399003) (lf 34638710399003)) (lf 12617996332616565440534) (lf 1135037413930401964)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773485287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 3490139) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103366643761306) (lf 119861129461846) (lf 103366643761306) (lf 103366643761306)) (lf 136904298930389)) (node (node (lf 1302663) (lf 16980353213) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 3309953) (lf 128104984289445) (lf 128104984289445)) (lf 104466222612640) (lf 9298154428528259072156)) (node (node (lf 84022336846697872777953286) (lf 3227925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 15435874311) (lf 11879702695) (lf 11879702695)) (lf 12101532530700077006856) (lf 1013431976714764448)) (node (node (lf 4093911069) (lf 3522871) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835849238) (lf 117659019165736) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8781650092566125297862) (lf 131957033582760))) (node (node (node (lf 1122437) (lf 132507192074449) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3457381) (lf 99517413499043) (lf 99517413499043)) (node (lf 16980091067) (lf 128657893703776) (lf 16980091067) (lf 16980091067)) (lf 12765570287955624935450)) (node (node (lf 1204243) (lf 17114579134) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 12214902838) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 18143619768341) (lf 3440925) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686383) (lf 12080021521) (lf 16174686383) (lf 16174686383)) (lf 129207314800843) (lf 7315677253)) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 126455917625396) (lf 31339638497305) (lf 31339638497305)) (lf 5704933443) (lf 13355938164155175485482))) (node (node (node (lf 756683911430455428) (lf 203416228479026) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811084653856798556166) (lf 3162479) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705567) (lf 17047617662) (lf 69823216705567) (lf 69823216705567)) (lf 53332555816989)) (node (node (lf 29138736029715) (lf 3227907) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 15704563818) (lf 1417261) (lf 1417261)) (lf 954875284410613892) (lf 140202699579599)) (node (node (lf 6789122479188201341064) (lf 3162407) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 15435874321) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 10671579287) (lf 3490121) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297241) (lf 138550679928886) (lf 136901614297241) (lf 136901614297241)) (lf 1531274456545656852) (lf 8389501005))) (node (node (node (lf 1679493) (lf 16712016057) (lf 1679493) (lf 1679493)) (node (lf 8486322024707295297670) (lf 3416479) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 123709890978005)) (node (node (lf 117108525703317) (lf 3227913) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 12080021511) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3211569) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 10201137176) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 8121032807)) (node (node (lf 123705863954585) (lf 3342675) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576115755) (lf 15033172040) (lf 34638576115755) (lf 34638576115755)) (lf 12617996332616565440534) (lf 61030076833871)))) (node (node (node (node (lf 1204359) (lf 140203773485231) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 3277149) (lf 93469629776035) (lf 93469629776035)) (node (lf 33539064504349) (lf 16107880534) (lf 33539064504349) (lf 33539064504349)) (lf 1117015867454570708)) (node (node (lf 1695903) (lf 70927023726687) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 1106053) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 69825498701915)) (node (node (lf 118207768879251) (lf 3227927) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 1966087) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 843875)) (node (node (lf 6241624093) (lf 3359035) (lf 6241624093) (lf 6241624093)) (node (lf 104465954168998) (lf 128654135607336) (lf 104465954168998) (lf 104465954168998)) (lf 12396576851988690042896) (lf 61030211084387))) (node (node (node (lf 73735) (lf 132507057856689) (lf 73735) (lf 73735)) (node (lf 810742502000967812) (lf 3408231) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 139100906021021) (lf 139653010145376) (lf 139100906021021) (lf 139100906021021)) (lf 122610379350171)) (node (node (lf 5570207763) (lf 70927023841401) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 1089608) (lf 129204361732267) (lf 129204361732267)) (lf 4899512387) (lf 140202833862875)) (node (node (lf 31338296188949) (lf 3211553) (lf 31338296188949) (lf 31338296188949)) (node (lf 16174686377) (lf 12482723857) (lf 16174686377) (lf 16174686377)) (lf 1679437) (lf 7046996005)) (node (node (lf 4228128799) (lf 3457347) (lf 4228128799) (lf 4228128799)) (node (lf 11511308765289750364184) (lf 138550545711156) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 5839151123) (lf 131407411765419))) (node (node (node (lf 237573) (lf 2072789) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 3359091) (lf 127004935774371) (lf 127004935774371)) (lf 11732696719070564040734) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 3293443) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 16644087928) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 9371954918371161194654)) (node (node (lf 7969822190145161576584) (lf 3375401) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834789) (lf 1966097) (lf 33538661834789) (lf 33538661834789)) (lf 14027432133) (lf 13208364209366475784230)) (node (node (lf 14966579351) (lf 3244363) (lf 14966579351) (lf 14966579351)) (node (lf 12416524441) (lf 117660227125306) (lf 12416524441) (lf 12416524441)) (lf 14832804037) (lf 132507057873101))) (node (node (node (lf 918828892453732484) (lf 2072701) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174537) (lf 3539325) (lf 31338833174537) (lf 31338833174537)) (lf 140200551833759) (lf 121510733455565)) (node (node (lf 7822122132367603810436) (lf 3260685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707709976289488486564) (lf 12482723847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035945575865442438) (lf 12987084341976316379168)) (node (node (lf 102815008776339) (lf 3309875) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148056213) (lf 123155503644696) (lf 12148056213) (lf 12148056213)) (lf 7449731143) (lf 66527500754985)) (node (node (lf 15100813469) (lf 3473749) (lf 15100813469) (lf 15100813469)) (node (lf 11584834534455804051498) (lf 16643981384) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 122609976533143) (lf 69826438291535))))) (node (node (node (node (node (lf 286725) (lf 132507192090831) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3424599) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559979) (lf 123159530176596) (lf 105016045559979) (lf 105016045559979)) (lf 122060220711062)) (node (node (lf 385055) (lf 1711438235534458972) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3473791) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12819308705) (lf 123709890928845)) (node (node (lf 47830433718291) (lf 3244303) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 14228185172) (lf 3154468903) (lf 3154468903)) (lf 44535120453641) (lf 123710025113761)) (node (node (lf 981871590655615122) (lf 3506485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638441930775) (lf 138548666662936) (lf 34638441930775) (lf 34638441930775)) (lf 16040730831) (lf 66527500509225))) (node (node (node (lf 1597603) (lf 8855513644349823500462) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 3408225) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810909) (lf 126458467762266) (lf 68723570810909) (lf 68723570810909)) (lf 52233044189267)) (node (node (lf 270353) (lf 1720445434923434046) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 10200743941) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 69825498701855)) (node (node (lf 118208171532435) (lf 3473689) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 16912539772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 14832345243) (lf 3178813) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (lf 1008921229322190992) (lf 59930564976683))) (node (node (node (lf 1237127) (lf 8892402629997261095088) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 3359083) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091037) (lf 139653412798566) (lf 16980091037) (lf 16980091037)) (lf 122060556427418)) (node (node (lf 5570256915) (lf 1729453183866994784) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 14630469637) (lf 129204361715875) (lf 129204361715875)) (lf 5167980613) (lf 140202833862863)) (node (node (lf 10330428900450345582600) (lf 3424547) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187603) (lf 14228267092) (lf 3557187603) (lf 3557187603)) (lf 5436448837) (lf 1603340847549022244)) (node (node (lf 4228112407) (lf 3211591) (lf 4228112407) (lf 4228112407)) (node (lf 101717107974297) (lf 117659958689846) (lf 101717107974297) (lf 101717107974297)) (lf 51132995624981) (lf 130857655943338))) (node (node (node (lf 630829) (lf 70926621024313) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 3539315) (lf 127005338427555) (lf 127005338427555)) (lf 12819292335) (lf 68725987057741)) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315365933) (lf 139271) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 53332690051153)) (node (node (lf 32437539397651) (lf 3162411) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339638464533) (lf 16912621692) (lf 31339638464533) (lf 31339638464533)) (lf 15906611405) (lf 130857454854342)) (node (node (lf 53328528793625) (lf 3178833) (lf 53328528793625) (lf 53328528793625)) (node (lf 1531963) (lf 16107651130) (lf 1531963) (lf 1531963)) (lf 52232641470487) (lf 139104396091565)))) (node (node (node (node (lf 548871) (lf 132507192058031) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 3359067) (lf 3422871587) (lf 3422871587)) (node (lf 104466222637226) (lf 136353669906516) (lf 104466222637226) (lf 104466222637226)) (lf 136904298930391)) (node (node (lf 1302673) (lf 1711436585126035516) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 3211649) (lf 128104447402149) (lf 128104447402149)) (lf 12685025441) (lf 139103322218653)) (node (node (lf 47830836371475) (lf 3522835) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468967) (lf 14630838362) (lf 7449468967) (lf 7449468967)) (lf 99135754491495030974873608) (lf 123709622460577)) (node (node (lf 4093878299) (lf 3424567) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947558) (lf 102265856147496) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972615) (lf 136905372803241))) (node (node (node (lf 172037) (lf 132507192107241) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 3375461) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107381) (lf 138553095848026) (lf 12685107381) (lf 12685107381)) (lf 52232909905947)) (node (node (lf 1319057) (lf 140203773386943) (lf 1319057) (lf 1319057)) (node (lf 58827026554915) (lf 12080021509) (lf 58827026554915) (lf 58827026554915)) (lf 97322144410151951708749891) (lf 69825364451407)) (node (node (lf 7895918115861830975622) (lf 3195163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 10201735192) (lf 132503030849709) (lf 132503030849709)) (lf 129207314784459) (lf 7315726435)) (node (node (lf 12684861589) (lf 3162431) (lf 12684861589) (lf 12684861589)) (node (lf 31339772715033) (lf 117659824472116) (lf 31339772715033) (lf 31339772715033)) (lf 1080987069898653840) (lf 13355938164705535475786))) (node (node (node (lf 40134926082057) (lf 811091) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 3539307) (lf 56628540137507) (lf 56628540137507)) (node (lf 34638576148511) (lf 139653681234026) (lf 34638576148511) (lf 34638576148511)) (lf 53332555817045)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 15435874309) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 88520954912905) (lf 3195173) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840803) (lf 14630920282) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 61029942616135)) (node (node (lf 10805829783) (lf 3408201) (lf 10805829783) (lf 10805829783)) (node (lf 16711622839) (lf 128655075131446) (lf 16711622839) (lf 16711622839)) (lf 1531274456545771540) (lf 7315742765))) (node (node (node (lf 1679505) (lf 8121024568) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114325151) (lf 105180088500219139439820828)) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 10201653272) (lf 12684992683) (lf 12684992683)) (lf 98531217821735768159698950) (lf 70925010313297)) (node (node (lf 10404224882845128286226) (lf 3309867) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 98966247473176) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 10805829789) (lf 3162451) (lf 10805829789) (lf 10805829789)) (node (lf 33539064487979) (lf 14227767368) (lf 33539064487979) (lf 33539064487979)) (lf 1540282755446358038) (lf 1135039063399170220)))) (node (node (node (node (lf 1204357) (lf 131407411994831) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3539291) (lf 11208532131) (lf 11208532131)) (node (lf 104466155389082) (lf 123159664394326) (lf 104466155389082) (lf 104466155389082)) (lf 123709622493337)) (node (node (lf 1433735) (lf 139104127525053) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 57349) (lf 128105521160357) (lf 128105521160357)) (lf 104466222547104) (lf 9298167940976408625308)) (node (node (lf 84023517438318590189256710) (lf 3277077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 15436144742) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 1013431976714698912)) (node (node (lf 6241394717) (lf 3178809) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579116744491030) (lf 119858042454056) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1712209) (lf 136355080093864))) (node (node (node (lf 1220741) (lf 132507192074417) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3506533) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665325) (lf 16107962464) (lf 103916399665325) (lf 103916399665325)) (lf 12765561280206010400794)) (node (node (lf 1543675923) (lf 140203706269886) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 12482723845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 111063963566275) (lf 105784551419033653416149022)) (node (node (lf 13745439023113) (lf 3490077) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686313) (lf 12080783412) (lf 11879686313) (lf 11879686313)) (lf 129207314768067) (lf 7315677221)) (node (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 128654940913716) (lf 66524279119913) (lf 66524279119913)) (lf 5704933395) (lf 131407546245323))) (node (node (node (lf 237585) (lf 2072825) (lf 237585) (lf 237585)) (node (lf 88859811120685952352403462) (lf 3285391) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216672815) (lf 138555109113976) (lf 69823216672815) (lf 69823216672815)) (lf 51133398294605)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 1966085) (lf 3288703019) (lf 3288703019)) (lf 116561924366468) (lf 140202699579551)) (node (node (lf 7969714099905612644488) (lf 3211559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286643) (lf 15436226662) (lf 33538930286643) (lf 33538930286643)) (lf 13758980293) (lf 13208364209916567371814)) (node (node (lf 12819095707) (lf 3539273) (lf 12819095707) (lf 12819095707)) (node (lf 12416622761) (lf 139650191573046) (lf 12416622761) (lf 12416622761)) (lf 14832836821) (lf 8389500973))) (node (node (node (lf 1417373) (lf 16711884985) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 3441021) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 123709890977997)) (node (node (lf 117110136316053) (lf 3178765) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 12080701492) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 12987084341976450695200)) (node (node (lf 102814874558611) (lf 3244337) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685090997) (lf 116558433779736) (lf 12685090997) (lf 12685090997)) (lf 6375989323) (lf 7047274569)) (node (node (lf 15100813471) (lf 3375445) (lf 15100813471) (lf 15100813471)) (node (lf 34638576115739) (lf 15435874376) (lf 34638576115739) (lf 34638576115739)) (lf 122610110881991) (lf 61030076833839)))) (node (node (node (node (lf 1335431) (lf 140203773452495) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3342685) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 136353804124246) (lf 68723570860085) (lf 68723570860085)) (lf 1008925627905638552)) (node (node (lf 1695919) (lf 70927023726655) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 139269) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 100615985504407) (lf 3277079) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 1966215) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 876643)) (node (node (lf 85837127663781805736280084) (lf 3391803) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465954168982) (lf 16107503656) (lf 104465954168982) (lf 104465954168982)) (lf 12396644407632502292496) (lf 61030211084363))) (node (node (node (lf 188423) (lf 132507057660081) (lf 188423) (lf 188423)) (node (lf 810742502202318980) (lf 3424615) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12685058221) (lf 128658296356966) (lf 12685058221) (lf 12685058221)) (lf 121510733373595)) (node (node (lf 1812127763) (lf 70927023841377) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 14227767301) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 10330320810210796666888) (lf 3277089) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8855234388183685070992) (lf 12483436602) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448843) (lf 7315431461)) (node (node (lf 6375612447) (lf 3490115) (lf 6375612447) (lf 6375612447)) (node (lf 11511308765289750265880) (lf 139650057355316) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6107586627) (lf 130857723322570))) (node (node (node (lf 368645) (lf 2072757) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 3391859) (lf 100617059377319) (lf 100617059377319)) (lf 12819325111) (lf 68725718605853)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 16912449541) (lf 4094042157) (lf 4094042157)) (lf 47834058006599) (lf 9371954918371161129118)) (node (node (lf 7969822190145161560200) (lf 3408169) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834773) (lf 1966225) (lf 33538661834773) (lf 33538661834773)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 14966841503) (lf 3260747) (lf 14966841503) (lf 14966841503)) (node (lf 16711622825) (lf 119859250413626) (lf 16711622825) (lf 16711622825)) (lf 14295802005) (lf 132507057873069))) (node (node (node (lf 253969) (lf 70926889492573) (lf 253969) (lf 253969)) (node (lf 31338833158153) (lf 3359103) (lf 31338833158153) (lf 31338833158153)) (lf 9371806279240076607646) (lf 139103053766869)) (node (node (lf 7822230220957683957892) (lf 3293453) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 12483354682) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 120407194820755) (lf 3375413) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 126454038577176) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 57731273269289)) (node (node (lf 15100813465) (lf 3490133) (lf 15100813465) (lf 15100813465)) (node (lf 11584834534455804051482) (lf 16912449608) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 122060287959238) (lf 69826438291503))))) (node (node (node (node (node (lf 548869) (lf 132507192090799) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 3473751) (lf 3422855203) (lf 3422855203)) (node (lf 105016045559963) (lf 126458065109076) (lf 105016045559963) (lf 105016045559963)) (lf 123709622509781)) (node (node (lf 647199) (lf 1711438235534458940) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3506559) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12819243169) (lf 139103322218709)) (node (node (lf 30238650343447) (lf 3260687) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 14362001415) (lf 4228243499) (lf 4228243499)) (lf 57729796874309) (lf 123709890961617)) (node (node (lf 1286173) (lf 3522869) (lf 1286173) (lf 1286173)) (node (lf 31339772698647) (lf 139648178307096) (lf 31339772698647) (lf 31339772698647)) (lf 13893198023) (lf 136905372803303))) (node (node (node (lf 873787397950718084) (lf 9372026984762365821102) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020234789) (lf 3440993) (lf 3020234789) (lf 3020234789)) (node (lf 11658617006051033448476) (lf 128657491050586) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 51133398278219)) (node (node (lf 401425) (lf 1720445434923302974) (lf 401425) (lf 401425)) (node (lf 32438747504683) (lf 10201636888) (lf 32438747504683) (lf 32438747504683)) (lf 5570617411) (lf 52232909938767)) (node (node (lf 118209782145171) (lf 3490073) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 17046683655) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 10805813397) (lf 3195197) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813353) (lf 102266661453876) (lf 31339772813353) (lf 31339772813353)) (lf 1080978823360118928) (lf 61030076801099))) (node (node (node (lf 1368199) (lf 1085498367919390896) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 3391851) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298010295745849426076) (lf 16108044394) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 120960977551514)) (node (node (lf 82814444134824463330082835) (lf 1729453183866962016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167055019) (lf 14630821978) (lf 129205167055019) (lf 129205167055019)) (lf 5704851525) (lf 140202833862815)) (node (node (lf 88520954929289) (lf 3457315) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959873587) (lf 14362001425) (lf 3959873587) (lf 3959873587)) (lf 6241787981) (lf 1603340847951675428)) (node (node (lf 6375596055) (lf 3227975) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297269) (lf 119858981978166) (lf 136901614297269) (lf 136901614297269)) (lf 46734814781461) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 8590925928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 3252619) (lf 127005875298467) (lf 127005875298467)) (lf 12819292319) (lf 68725987057693)) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 90673421238059478307651620) (lf 1187847) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687948871) (lf 70925010329693)) (node (node (lf 50031738724379) (lf 3195179) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 17046683665) (lf 33538661720085) (lf 33538661720085)) (lf 8707854109071898132676) (lf 130857454854310)) (node (node (lf 53328528777241) (lf 3211601) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638710399027) (lf 136351925076026) (lf 34638710399027) (lf 34638710399027)) (lf 47834326425623) (lf 1135039063399416012)))) (node (node (node (node (lf 286739) (lf 140203907735759) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 3391835) (lf 3422904355) (lf 3422904355)) (node (lf 104466222637210) (lf 138552693194836) (lf 104466222637210) (lf 104466222637210)) (lf 123709622509721)) (node (node (lf 1433745) (lf 16980484317) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 3244417) (lf 128105521160359) (lf 128105521160359)) (lf 855787295642878112) (lf 8265136760400524181660)) (node (node (lf 47832446984211) (lf 3178773) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 15033171975) (lf 7449600047) (lf 7449600047)) (lf 12101532526851584983048) (lf 1013431976714764496)) (node (node (lf 6241361947) (lf 3473719) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947542) (lf 11274879016) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714439) (lf 136355549880550))) (node (node (node (lf 303109) (lf 132507192107217) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685107373) (lf 139652607492186) (lf 12685107373) (lf 12685107373)) (lf 12765570287955625001034)) (node (node (lf 1450129) (lf 17114710238) (lf 1450129) (lf 1450129)) (node (lf 58827831894059) (lf 12080685108) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 7896026205551422750854) (lf 3244315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702697) (lf 11274616849) (lf 11879702697) (lf 11879702697)) (lf 120410416439491) (lf 7047241797)) (node (node (lf 14832345237) (lf 3277119) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136297) (lf 119858847760436) (lf 66524279136297) (lf 66524279136297)) (lf 5839167571) (lf 13355938164705535475754))) (node (node (node (lf 79790579942186610048679940) (lf 811059) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 3178861) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705591) (lf 16644964472) (lf 69823216705591) (lf 69823216705591)) (lf 53332555817037)) (node (node (lf 84672462880915) (lf 3195139) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944578930204834) (lf 15436128358) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 112163408068740) (lf 140202699612367)) (node (node (lf 119309428007061) (lf 3227941) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840787) (lf 15033171985) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 57731273252903)) (node (node (lf 12819112095) (lf 3424585) (lf 12819112095) (lf 12819112095)) (node (lf 101717107875993) (lf 16107618358) (lf 101717107875993) (lf 101717107875993)) (lf 1531270608053633044) (lf 68726792478797))) (node (node (node (lf 1286277) (lf 70376865202232) (lf 1286277) (lf 1286277)) (node (lf 8486322021408760414342) (lf 3375485) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 105181121531399715726917660)) (node (node (lf 117108525670547) (lf 3178761) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218155) (lf 11274616839) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 53332555735073)) (node (node (lf 10404368998033204142098) (lf 3457325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 100065759117336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 130857387475110)) (node (node (lf 123705863954589) (lf 3227987) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064487963) (lf 14362001480) (lf 33539064487963) (lf 33539064487963)) (lf 1540278906820018198) (lf 1957999)))) (node (node (node (node (lf 1335429) (lf 131407411994799) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3178845) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 126458199326806) (lf 1548349) (lf 1548349)) (lf 136903762026649)) (node (node (lf 1695879) (lf 139104060407996) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 1105925) (lf 128104984289417) (lf 128104984289417)) (lf 104465954111648) (lf 1826911)) (node (node (lf 84023517546408279781031942) (lf 3162391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040468655) (lf 15704342535) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 1013431976446263456)) (node (node (lf 4093878293) (lf 3211577) (lf 4093878293) (lf 4093878293)) (node (lf 101717107859607) (lf 123156577386536) (lf 101717107859607) (lf 101717107859607)) (lf 53331750412361) (lf 136355549880488))) (node (node (node (lf 1351813) (lf 132507191877809) (lf 1351813) (lf 1351813)) (node (lf 774711505958748292) (lf 3539301) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 103916399665309) (lf 136354475212896) (lf 103916399665309) (lf 103916399665309)) (lf 12765570287405265141786)) (node (node (lf 1812111379) (lf 140203706269886) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 12483338298) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 123710025195735)) (node (node (lf 31337759301653) (lf 3522845) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030833321) (lf 12214255633) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 7315726405)) (node (node (lf 2214846491) (lf 3359043) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 16107601972) (lf 66524279119897) (lf 66524279119897)) (lf 6107619411) (lf 131407546245291))) (node (node (node (lf 368657) (lf 2040021) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 3309935) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216672799) (lf 139654620758136) (lf 69823216672799) (lf 69823216672799)) (lf 68725718605909)) (node (node (lf 29139004465171) (lf 3260675) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020251173) (lf 1966213) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 9371954918371161194702)) (node (node (lf 7969822190145161576596) (lf 3227943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638579237) (lf 15704342545) (lf 31339638579237) (lf 31339638579237)) (lf 14832738507) (lf 13208337187768711561254)) (node (node (lf 14966579355) (lf 3162443) (lf 14966579355) (lf 14966579355)) (node (lf 12416622745) (lf 12482838586) (lf 12416622745) (lf 12416622745)) (lf 121510599237781) (lf 13429788191944845393964))) (node (node (node (lf 1679517) (lf 136904835801273) (lf 1679517) (lf 1679517)) (node (lf 31338833174565) (lf 3473789) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866527) (lf 139103322218715)) (node (node (lf 117110136348821) (lf 3195149) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 12214255623) (lf 15906218149) (lf 15906218149)) (lf 963883583311200390) (lf 106390194929471084095471648)) (node (node (lf 120407060603027) (lf 3309873) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 117657945423896) (lf 103915996881045) (lf 103915996881045)) (lf 7449731147) (lf 7047274537)) (node (node (lf 10805813401) (lf 3391829) (lf 10805813401) (lf 10805813401)) (node (lf 34638576050203) (lf 15704342600) (lf 34638576050203) (lf 34638576050203)) (lf 122610110881943) (lf 69826438324303)))) (node (node (node (node (lf 1597575) (lf 140203773452463) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3318163) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860077) (lf 138552827412566) (lf 68723570860077) (lf 68723570860077)) (lf 1117012018962530456)) (node (node (lf 927837191354318982) (lf 70927023595583) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 1187845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 69825498701911)) (node (node (lf 118208171548823) (lf 3375385) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 16643981319) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 811075)) (node (node (lf 10805813403) (lf 3440955) (lf 10805813403) (lf 10805813403)) (node (lf 101167352037526) (lf 136350717116456) (lf 101167352037526) (lf 101167352037526)) (lf 132505178595533) (lf 61030211084331))) (node (node (node (lf 319495) (lf 132506789224625) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 3457383) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 16108011622) (lf 12685058205) (lf 12685058205)) (lf 122610245001371)) (node (node (lf 3422740499) (lf 70927023808609) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 14228168788) (lf 129204227498147) (lf 129204227498147)) (lf 5167947843) (lf 123710025162959)) (node (node (lf 10330428900450345598996) (lf 3293473) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3691421747) (lf 589841) (lf 3691421747) (lf 3691421747)) (lf 5167996997) (lf 1603340847951921220)) (node (node (lf 2080595991) (lf 3195205) (lf 2080595991) (lf 2080595991)) (node (lf 11511308765289616048152) (lf 102266795671606) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6107586579) (lf 130857723322538))) (node (node (node (lf 630789) (lf 1745077) (lf 630789) (lf 630789)) (node (lf 127005338443943) (lf 3424627) (lf 127005338443943) (lf 127005338443943)) (lf 12819325103) (lf 53332555767885)) (node (node (lf 46732801155093) (lf 3326211) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 16912523388) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3457321) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 16643981329) (lf 29140480991253) (lf 29140480991253)) (lf 15906513101) (lf 131407277777063)) (node (node (lf 8191210140627843104918) (lf 3293515) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 123157785346106) (lf 16711622809) (lf 16711622809)) (lf 990910679573102740) (lf 139104127639757))) (node (node (node (lf 385041) (lf 70926889492541) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 3383707) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819341489) (lf 121510733455517)) (node (node (lf 7822230220957885309060) (lf 3326221) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719399) (lf 589831) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 123710025212113)) (node (node (lf 120409073901723) (lf 3391797) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 128653061865496) (lf 1499191) (lf 1499191)) (lf 14027448523) (lf 8121032777)) (node (node (lf 8264866511433774596240) (lf 3539285) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11584834534455803985946) (lf 17046683720) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 122060287959190) (lf 13503516619794991923246))))) (node (node (node (node (node (lf 155655) (lf 140203907735783) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 3490135) (lf 6644080675) (lf 6644080675)) (node (lf 103916399583387) (lf 128657088397396) (lf 103916399583387) (lf 103916399583387)) (lf 136903762043093)) (node (node (lf 647215) (lf 1711438235534327868) (lf 647215) (lf 647215)) (node (lf 89464347826477860678565896) (lf 3539327) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12685090993) (lf 123709890928797)) (node (node (lf 47830836387863) (lf 3293455) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 14362402902) (lf 7449468971) (lf 7449468971)) (lf 12101532530700077023300) (lf 123709890961569)) (node (node (lf 2214830107) (lf 3359031) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 98967321215016) (lf 34638307680279) (lf 34638307680279)) (lf 14966972619) (lf 132506789404841))) (node (node (node (lf 1089541) (lf 9372026984762097385646) (lf 1089541) (lf 1089541)) (node (lf 3557105701) (lf 3490145) (lf 3557105701) (lf 3557105701)) (node (lf 11658900734477227884572) (lf 16107913306) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 51133398278171)) (node (node (lf 663569) (lf 14093889002892771967038) (lf 663569) (lf 663569)) (node (lf 32438613270563) (lf 11274616837) (lf 32438613270563) (lf 32438613270563)) (lf 5570650179) (lf 69825364451415)) (node (node (lf 118209782210711) (lf 3522841) (lf 118209782210711) (lf 118209782210711)) (node (lf 1369121227842879504) (lf 17046757502) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813337) (lf 12080185396) (lf 31339772813337) (lf 31339772813337)) (lf 8855446076609906966672) (lf 61030076801067))) (node (node (node (lf 1630343) (lf 1085498367650955440) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 3441003) (lf 56628540153895) (lf 56628540153895)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (lf 122060489179290)) (node (node (lf 10134659219) (lf 1729453183732744288) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 15033171973) (lf 129205167022243) (lf 129205167022243)) (lf 5704884293) (lf 122610245099727)) (node (node (lf 101715631349911) (lf 3522851) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691405347) (lf 14362484822) (lf 3691405347) (lf 3691405347)) (lf 7315529805) (lf 1892455)) (node (node (lf 6375858207) (lf 3342663) (lf 6375858207) (lf 6375858207)) (node (lf 12416639145) (lf 123157516910646) (lf 12416639145) (lf 12416639145)) (lf 51132995510293) (lf 8389501035))) (node (node (node (lf 1286289) (lf 70376865202232) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 3449251) (lf 127005875364007) (lf 127005875364007)) (lf 17114325175) (lf 68725718556749)) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 1187975) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 53332690051105)) (node (node (lf 50031738740763) (lf 3244331) (lf 50031738740763) (lf 50031738740763)) (node (lf 93089501971846011145191444) (lf 17046839422) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 10625473221738958618640) (lf 3244369) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638710399019) (lf 138550948364346) (lf 34638710399019) (lf 34638710399019)) (lf 1540282755446358086) (lf 1135039063399415980)))) (node (node (node (node (lf 548899) (lf 140203907735727) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 3440987) (lf 6644129827) (lf 6644129827)) (node (lf 855787295844155546) (lf 139652204838996) (lf 855787295844155546) (lf 855787295844155546)) (lf 136903762043033)) (node (node (lf 1695889) (lf 16980484285) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 3277185) (lf 128104447402121) (lf 128104447402121)) (lf 104466222612656) (lf 9298167940976811278492)) (node (node (lf 47832447049751) (lf 3195157) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 15033491552) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077023240) (lf 8302034753247350751392)) (node (node (lf 2214830101) (lf 3506487) (lf 2214830101) (lf 2214830101)) (node (lf 11437233557518980268054) (lf 116559507521576) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040845519) (lf 1117024664621465768))) (node (node (node (lf 565253) (lf 132507192107185) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685107357) (lf 126458870415456) (lf 12685107357) (lf 12685107357)) (lf 12765570287955625000986)) (node (node (lf 1712273) (lf 17114710206) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 12214255621) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 11275477032) (lf 132503030849705) (lf 132503030849705)) (lf 129206509461699) (lf 7047241765)) (node (node (lf 14832607389) (lf 3309887) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136281) (lf 123157382692916) (lf 66524279136281) (lf 66524279136281)) (lf 6107603027) (lf 13355929156955920744490))) (node (node (node (lf 684626317392527492) (lf 679987) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 3342701) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 16913399932) (lf 69823216705583) (lf 69823216705583)) (lf 68725987057755)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 15704342533) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 116561454579844) (lf 140202699612319)) (node (node (lf 119307817394313) (lf 3309861) (lf 119307817394313) (lf 119307817394313)) (node (lf 92484965266054652776169490) (lf 15033573472) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 100344827939109294114947140) (lf 61029808365639)) (node (node (lf 14966595743) (lf 3457353) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297257) (lf 136351656640566) (lf 136901614297257) (lf 136901614297257)) (lf 12544200348022960848916) (lf 68726792478765))) (node (node (node (lf 1417349) (lf 16712016089) (lf 1417349) (lf 1417349)) (node (lf 8486322024707362447494) (lf 3391869) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 105181121531399715324264476)) (node (node (lf 99516339658901) (lf 3211529) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 11275395112) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 12987084341976450695248)) (node (node (lf 102815008792731) (lf 3178801) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 102264782405656) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 1908841)) (node (node (lf 10805829785) (lf 3277139) (lf 10805829785) (lf 10805829785)) (node (lf 33539064422427) (lf 14630469704) (lf 33539064422427) (lf 33539064422427)) (lf 1540282755446259734) (lf 69826438324327)))) (node (node (node (node (lf 1597573) (lf 140203773485263) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 3195229) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504365) (lf 128657222615126) (lf 33539064504365) (lf 33539064504365)) (lf 136904298930329)) (node (node (lf 1433759) (lf 2089087) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 1089543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 103366442483872) (lf 53332690034775)) (node (node (lf 100615582834835) (lf 3211543) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 15704580202) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 1013430876934635680)) (node (node (lf 6241361941) (lf 3277113) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 126455112319016) (lf 105015642742935) (lf 105015642742935)) (lf 53331750395977) (lf 1925227))) (node (node (node (lf 1613957) (lf 132507057856721) (lf 1613957) (lf 1613957)) (node (lf 810740302977712260) (lf 3359079) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 139100906021037) (lf 138553498501216) (lf 139100906021037) (lf 139100906021037)) (lf 122610379350219)) (node (node (lf 3422724115) (lf 140203706269886) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 589829) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 31338296188951) (lf 3178785) (lf 31338296188951) (lf 31338296188951)) (node (lf 16174686381) (lf 12215001142) (lf 16174686381) (lf 16174686381)) (lf 1053955576194228418) (lf 7315726373)) (node (node (lf 2214846487) (lf 3391811) (lf 2214846487) (lf 2214846487)) (node (lf 66524279021593) (lf 136351522422836) (lf 66524279021593) (lf 66524279021593)) (lf 5839151171) (lf 130307900137643))) (node (node (node (lf 630801) (lf 2039989) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 3482023) (lf 100616656707747) (lf 100616656707747)) (node (lf 11732412989545260630046) (lf 139654889193596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 16643981317) (lf 4094009387) (lf 4094009387)) (lf 47833655337027) (lf 8265145767599913156766)) (node (node (lf 7969822186296669536392) (lf 3260711) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638579221) (lf 15704662122) (lf 31339638579221) (lf 31339638579221)) (lf 15906480331) (lf 13208364209916567142438)) (node (node (lf 12819095703) (lf 3195211) (lf 12819095703) (lf 12819095703)) (node (lf 16711622837) (lf 116560715481146) (lf 16711622837) (lf 16711622837)) (lf 14564368581) (lf 139104396091627))) (node (node (node (lf 1679533) (lf 136904768684216) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 3506557) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833775) (lf 123709890977949)) (node (node (lf 6641530511650192507012) (lf 3244301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906349229) (lf 12214919222) (lf 15906349229) (lf 15906349229)) (lf 1035941177349128326) (lf 12987084341976450596896)) (node (node (lf 120409073885339) (lf 3195187) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058213) (lf 119856968712216) (lf 12685058213) (lf 12685058213)) (lf 6375989319) (lf 66527500755017)) (node (node (lf 123705863938201) (lf 3424597) (lf 123705863938201) (lf 123705863938201)) (node (lf 32439015923739) (lf 1966152) (lf 32439015923739) (lf 32439015923739)) (lf 119311441649815) (lf 69826438324271)))) (node (node (node (node (lf 1335443) (lf 9372026984762366017742) (lf 1335443) (lf 1335443)) (node (lf 2751766563) (lf 3342687) (lf 2751766563) (lf 2751766563)) (node (lf 68723570860061) (lf 139652339056726) (lf 68723570860061) (lf 68723570860061)) (lf 1117015867454554264)) (node (node (lf 1187857) (lf 69826438225983) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 1089553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570601027) (lf 53332690001951)) (node (node (lf 118209782161559) (lf 3408153) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 16644104312) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 811043)) (node (node (lf 10537361557) (lf 3473723) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 138549740404776) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353743) (lf 59930565173323))) (node (node (node (lf 581639) (lf 1085498367919587536) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 3506535) (lf 30239321546787) (lf 30239321546787)) (node (lf 16980091061) (lf 136354877866086) (lf 16980091061) (lf 16980091061)) (lf 122060556427466)) (node (node (lf 5570224147) (lf 70926889590881) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 14362001413) (lf 129205167038635) (lf 129205167038635)) (lf 5704818755) (lf 140202833862871)) (node (node (lf 10330428896601853558792) (lf 3359011) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959857203) (lf 1187912) (lf 3959857203) (lf 3959857203)) (lf 6241755211) (lf 1603340847951921188)) (node (node (lf 4228112411) (lf 3227973) (lf 4228112411) (lf 4228112411)) (node (lf 12416639157) (lf 12214403126) (lf 12416639157) (lf 12416639157)) (lf 102157552558725185994768402) (lf 1071986469458493610))) (node (node (node (lf 368669) (lf 138555109834932) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 3473779) (lf 127005875314855) (lf 127005875314855)) (lf 12819325087) (lf 68725987057749)) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 17046683653) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 9371950412022486253726)) (node (node (lf 32437673631771) (lf 3506473) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286629) (lf 16644186232) (lf 33538930286629) (lf 33538930286629)) (lf 14832738501) (lf 128108608413863)) (node (node (lf 1318945) (lf 3342667) (lf 1318945) (lf 1318945)) (node (lf 136901614182553) (lf 126456320278586) (lf 136901614182553) (lf 136901614182553)) (lf 1761367) (lf 139104127639725))) (node (node (node (lf 647185) (lf 70926889361469) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 3408255) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12819341473) (lf 139103053766861)) (node (node (lf 1237015) (lf 3162383) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 1105992) (lf 4228259887) (lf 4228259887)) (lf 57729259987013) (lf 123710025212065)) (node (node (lf 120409073868947) (lf 3424565) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772796951) (lf 16107372568) (lf 31339772796951) (lf 31339772796951)) (lf 14027448519) (lf 8121032745)) (node (node (lf 1335331) (lf 3359063) (lf 1335331) (lf 1335331)) (node (lf 11584825526706189451290) (lf 117661971955796) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 118761685827734) (lf 132507192090855))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ae04e880f15a5353e36385310c8d33ce218840c9917353c2238abf01fe33cc6458aaf1acf0f2c1cd4c8b888e04dc0de815d01fe016454d802d005600041c38c8b15be11340b5885712522aac465836d126e260c0f488e713f6358e017802b10aa214c55d8adb1abb197c2e84c8b83be00b40158c8b1586215c6ae8aaa99e7353c2238137037a016454d800115262b5c6b18acb19e6045448a88cb126e07a44348d67117a2b7a679cad719e62b5c22381df10d2359c56f844d11722acc5698adb086235a619c84929acf2b4c6b2c807115d358e09b8d3b15ad322e54e8a950d92190c323860303ba22dc25885550b0a322c29b4d5f94e229ba6abcd1312f5353e6a78ad704ee04dc0de805900022a4c6ab8115122e233c495816b1abe05b26b0c3cf1ab5357e016802b10ae2aac19f8d5d86da260c47389fb1a1233da6adc25f07393426017802b1a113566233839a9aaf33fc016802b067a0db41c58d5598f225ea6a9c46118dd35464708a389a9f04dc6954d4d8d2a17f26a5c3bf0735352630286bf0bf9351e5698d45867212526a1c8bd10d135063bc886a99e72a9c679886a9a7f0ce424b4d2b9a5621aa69ec7ed0ec934ee3b8886a9a7308f42238d37878e0e7a69ac3cf073934ce299864693a319c4321498591d2261213bc9d104ee2a9c6958ad70ede08f40978a9d152a009c0278ad31a630f6c697c339053d34b640388ac9a571df455b4d0b888201e24e8c23d026e03fc6858aaf10d62742694c3c10739342e13b8aa7047a04dc1c4886b15ae342c693c78b15a534962e68d2391ce27ea690c5cd1a3f28c452b89f89a3b0db468dc9fb1a3328a44c14d1794e227d2685cd1715962adc42b8aab005e00b4015802906da25f447089cb1a15345e017802d0056215c555871906da1d0468accab1301344e53e8a7a9a17342c2864d0d8d92180a683c64f110d341626e875099f31c643a04cf790aa2aea678c46507412556532895484ef33e411e80ff04ee04245578d0513a32b5c1e5839c92af0fe43b5c8eb13311a96403876a84ef09dc11e8137037a03fc02c802d0052000454986a5155e045448b88cf125605ac4358ad719ee2aac4e2897d11c2256c4ab8286938b0cfc4afc02d00560db24abc23d19ee2aac19f89571a1a23ac4af844707960e7a4abc32503be255a4afc32503be26641fc8957882a0f2c24b46a5826e06f454d802f005200145498389048e090c6828ad7156e1a9447089cb13891a96016802b12fa0fde1b68cfe87df14341b3c8e713a109de11e830304ee1a941238775155e06f467883ef07ee04dc07f836691af13942f3857b0ea11a9613b81bd060633c41f783f707ea08f409b80ff00b22a6c001800115262b2c4af8aaf04a6254c4aa8957119e234c46b892b1206246c0b68089022a1a942da83670ede2b4c3b287690fda201c26a8adf0bce22a4680ca0314ce2a021b3c02d005600a4143895b11c225f41b3495f826e04244af8cf98f022ada679c783156d257e54d802f005a00a40028a93050e257c47389d1156e2716679850d011213ac481895194ca271213bc1bd060633c41f783f7047a04dc07f805b00b22a6c0018001152609dc67c816d1a022abc6838abf0b6a254468688eb13fe296468780891202233c4b282b31a231c844284d0f8b6a1a9427285e69a1b00b4015897b06cf0d9c5558cf710d62b5a67ac3bf19f5254618180031526094c67a89509a1713543b44d078606000454985df022a33d448a4d01837a0c0c13b81370212091c6808d0715ad34262d785cc9a0f09dc682c13710d5340e40388469a0333c41f783f7153600bc016802b005200145498ab71a06022448188d3138a13ac680850c9a0700b40158cf31a03272c470897d06ce33fe42b8aaa99e700bc0148cf299fb16bc55d4cfb887e125a67cc303125233d64658cf499ef0f141ce4cf592de016c54d832699e714342b5851099e3016c02c8003000205ac158892f12d3294c4b44cef867e106c1b44ced9172219a675c33d074a091c1b6875519d325ec673ca7d146d3396262874099c71c6439f4ce18b5e2142665c58d1995337e40e858d0139337616387c299b709643c4876899b30c8466bc809013933563ff87c299a722e44514cd18e361f1c3d54ccf94da333653e8a4299970c8404e4cc98e361ec2663c55705da01e2662c5570c89330e15b840e998320344564cbf821e043465a4cbd96f203745d74cbb87161d4c65cc98d196f295c51e4cb584960934633cc67002132ce0b7840c996305fc3214caf88be1032656c4bf0e7932ae4728a30995304241c64ca7898a1722652c2470715328e2f585cb194332544ff4c9f89be2fc264ec8ab0819326e36786cd01393266470897d06d5325e4668010992b23ac4f94c7d802208a463e4c938cfe01e2648c4730825323e3de87c305ee155c03c4c8d863a0862645c819102e0272644c901190f0194642c8cf11e923264648010990714cc3e04c8181be31fe0088c7d80ca232453488f298f700444f18a69119131e653e898698ef23fc53489e298eb23ac26f8a370ea11f7e3ef87dd00f131ce2988c718d9a18fa637c42b081931b622688a298d713145f84c698a5a12ca633c089119a29ac4804c6592020222631c8e314e5318625787ba98bf13543aa4c5d84b21da262dc11f0bfd316662687711879) (ReplayFast.packedGroup 6 0x24a648a8a69126d15b62b6892899ef000456b8aab19ee2b7c6d48abf1a522b1c35f8ad31a5a35845654d6387a635126b0c3af1b6221aa694c3af11b533de0008ad715560ebc6d64a1f87a634fa484c02f00563572470c3d30672123246fca1f00b3022446f8908800303fc000805902122abc47083a312562acc67b88eb1332215c5558853067e0e6c56d844719ff106c1fd4cf9946e29f44e448e180b2042407f88e0952b16d434b862e91c32abc42b8aab079624ac5598855067e2aec1fb8d1b1af5016655f80ff11c201643058ac7156e215c6b18aab13f20e9c1d888e5155e2a9c5188d6115961dcc49140598746368402c8aae92fb27d45388a2291c32afc4be860b158e00b4015802910ae214c4398d6315562b6c4fa89fb11c2239c48f898302860fdc54a837099b30cf45554a9599de077c20a833d1566124422d8aae92fb2afc07f802d0056215c4be8aab155e0cf442a8abb06da260c47389fb1b1a358c5634a93895a13da4e2c7f9114125860bf841291d323a44b0497d879636824aecd13145504de6df888680b30e9c67f4001826e06f407f800102122abc549805915ad248e017802d19f101666da805880b736cc565405982ba00ac0148143123e248c47088e512fa25746948aa7152a2aac4e288d310d22acc20a805b00b222e456f4a95877e2a7454a802d0052352c1ce846308ce119411e8adf013a0a0c13e8d430ede1de41928ac715962b4c2cf8cd9108d34a6014802b0286247c470897d078e34a455589c512562aca6c1c7e11b0534a6694886b04be1dc45654dc188ce352a6dfcc6312fd367632f8d9d1af536f663189f6952703fc09b800102122abc54983a312562acc67b88eb14b2215c55583b1067e2a9c42a839d1576097c2d68acb0e3221426ddc7190ea136e626f8db78e321d5267bc9f319ed36be6bd8aba952700a4015814310ae2aac469891f11c225f401683cb12562acc1f6836c9257116c1cd427784be1d9202cc4710819001634e88a4800304dc0de80ff00b20004549827706fa045448b88cf125605ac0028daf1b6b0edc1da8aa7155634a412f8d4b1596119c56f8db39b5621946d8c777156d36be01580290286247c470897d138a2aac6a5846715be36b64348dab917236a642d8ada9b4f1b446d2c81b1159001602c81bd00022a4c13b837d022a245c467892b02d604dc07f8ad7000a111c1f483c51556234c1d1839a9b472284693cd131441234e016802b0052050c1b8805d9b26247a002cad700b206f40008a9304ee0df408a8917119e24ac0b6816b1232234c48189d7157e04dc07f802f0056349c1d18da10c16181c5638abb0c9616bc2e889f313ea23ac4708a0b14f6288c0028d5915bd001602e8a9b000a2a4c34c862d0de215a4044851d0fee22a26d0ca9d152a17f42ff839d0736076c2c58d9f863a02726cec9fb110e239c53b4c95992a29ea693c02b0052050c48f88e112fa349a6cdc4650735349e4e28cfe84ef2afc09b815d005600a45578d27088e0e0c1c38143123e23844be8d9b04ee2b7a6cdc447089a2acc016802b06da31bc5554d99917a1a846cbc6f7125315bc450405b80b60164000816b1252232c4d1c9a3084d36564348ad69b2729c44be4d27826e00ac0148d27070a0e240a1891f11c225f41fb8d2b9a562b5a6c8c77710d5363e3be886a9b1b34245618d8b8d6a17f21fbc02d00560fda6c4cd13114535b63b888669a4f04dc6b683a7075e349c5554d85939628b65388a2c9adb00a40158143123e23844fa802f123a23ac4c3838b109e173455d833d1ad9360e3f180789aff31e44ac4925945224921f7c3ef150935f63f787589adb21745554d6b94d224a2693c85715ad326e30585fc991722942bd88a295231afc458466f811205b448082ff94d624aa13bca9d152a22bc45886d30da235aa09bc1bd01fe04dc13b8c8b02122abc0ef82ff158e19bc223846715be1a746a18ad710a62b6c45d88a514f623ac4f98d62942f349c553466f955e19bc6b38ad68cdf2b1c557866f15b6236e45f88688cdf05746c28aab0cde0cfc6798ab28cdf2a7454a802d00560db44bd88eb14b221a445e8adf15a622bc4588801100e203c64d8acf15962b0c39085b510a10bfe55781df00b22a6c00086e103d224dc49c893d1196233c46d88ff125226ac50b8a9102d605b42da82ff08ce2b7c353866f15ae35b456d802d1afa215c6778aaa9adb00b4015885b15560cfc6c0466f88ce2b7c3378d8715b519be2338adf088e00b4015885b1b050bfe557802d00560bfc56b83cb078a124455584151afd0bfe557866f15b635b417f8d87917221a26a3c5e70af2228217fcaaf005a00a422c82ff1a962aac677897d11c2256c13e8d468cdf16d43708aaf00ba016454d802d00562a4c43c8d8515560cfc6b6836d12f6260c47588e713fe282c4fd88691af619bc6c386a7089e18b42f385710111361e43c88c29b0b10fc1df84909adb16d46b68adf0d4e36126a3caa7078e351a6c2c02d0056352c6c1caab067e0db44bd88eb13fe296453d85e710a222a443584d50e921fb43b78763159536066be836c9aff0dc46bec98311ce27ec67bccf71af700bc0158d749af320346bbc59f108935d62d685cc878b0f141cd4d7393020a0c6b8c8e512b935be428897b14fa29626b6ca9d152a22c445786c30d8a)) (q (ReplayFast.packedGroup 6 0x2cda750c22706e13a7e4298b5e9d3b0e8c4358e9b967e1e0c1ec8b2e9d2f2d0c32486951d2d3a664738a070bd53a5e07f8b470b5a17ac4ff88eb13e6172474ac4c5167d39c6738886a994716b46514e93994217aa745ce8b16b53a464238b5a9d1f04242f54e8d93e6042447589ff0bd53a16742836a9d1702bc05688010fae2112744c5ad0b913a1e3f687509d0b36b44bd4e838cf618fa740c7ed115939fe2d685ca9cfb34a45a948f380ca146c4ea88f29c7702b405483a3075e38ea73dc2650ed939e629b86469cef1fbc3a84e758d3a2282739c78516b5318e6318a2e9ce31dfc5974e6f8ee22192736c4df0ea939ae3f787529cd30efc24b4e6789861cf2732c4b909ae1432731c5b7119139863e3888a9cbf1f1c4424e5d848e1d5272dc6611cb316c42d98c7e9caf1c6c3e484c70e7939564c38a7d1239325e1a28850919b29ac46648cf919e12fc64b4c8999120222729c1090bd93946084838e99f333e42834e4f8f621eb42a0851a9c9702b405583a91c5938f606c836a9aeb03746ba4e2b867e2cea681c0af015a340a1bbc37710b62ccc4298b5f015e02b4047808d1c7a223c7158e4b10d60ecc5978b5b109221143c388289c9b23cc0324e4b9c96119c70c83a9166d392e05680ab092a39261d1886a9c5702bc056876f1c5538f61bb885316be02b40558e3d092d391e34a87129c7b0e8c720886a9c3302bc056886b0ede1dc470c48e390b62ccc4298b5f015a02a4432876f0efe1dc471e437796c6238c5a78377168621545af88bf10aa39165af8e4390ca39063be8b3e9c7f0ea44344e3d965e2d4c43483a3075238ee14f825f166d0dde05780ad00d601a43f4837716be21bc7154e398b5a38de06e85ca86ef2d8c5ab87c700d601a43f488e3169e197c2e080af015a02ac0548861117e217c4418a6d11d629ec432876f0efe1dc45978b5316b6210c3f6880716ce334c1e9844705420ddc4704e358efa38ce262873c9c2f1df443248e3815a238c70b8b5e9c2b348439e48e39c2a238a70ccb5b1a062d4a471c8e3168621743098b331656232e1da886a9193232c46448e39c3202bc055871316ae2d8c471865516961ae45b38e3191722192471c8e3167d38be26f85e69c332d8c32485d3168638645af8e279c4e2cfa712c0ad0156219443588b907460ebc7124e2d9c462cda715c84916b538563b780ad1c29389e3be8e269c530e8c4344e2791c62d5a712cb3716ce388e23384949c4302b40558883111622e420a841b16ce124c2308b3a9c3f0ecc4354e1d81ba0daa471c0ad01561c6c3e384c50e7a28bc4718a731116105470dc86b0746125a70cc0ad10a6385e4378e159bce2d6a709c4c51c231cf4707cd1f0b91383604487fd120e287452a4e0b85520abc317862d02ca05a428c851518fd275653489d49c1312bc2a984d09c0f1c6438d8c3f0ffe311a702c88714da23ac53d8c6c9c070db41b783a31c03105424b4dff878e37f612f829e9a17110c6854dfb9016098c3b24df9878e0e626fbc1f90d161c426fac8ad116211ac6654c9589e632526f9c56300f21a2c3f44df197e2182c5f64def8abe13426f6c80b108d37ae05580af168e2d3c30587149bd3201c5a94de780d201ac05787e9109137963c08bfc9bc70ec402581429bc32fdc3c08b9a9bbf37745f98781172d37763b987751719376e323863f0c06032c34081809bb3072c0eb849299271a046494a438b1215f44234629911629b44758a4314b21eac31488509baf11a440788b49bab119c4584dd387b237460fd81589b9f1e0c4354dcd8c1217fa6e5c6bd0e19335e4058cd69b5f08f41414d3f83f634fa6d5c7871091368619c848e9b3b0ea443549cf94ae273a6b0c77710c9325640487629463113400248e58f8e2b3a1fbcad711ca0fda50bcd170ba1239664a88551ac22aec51888e513f2285c6bd8abe9ab308f41ce4a1781fe32540008aa31ab20e8c42b8aab1b422abc1d28a169ab318543078abb1b562afa64ac3a310ee215442b885315762aac56d8ad300022a8c30b8ac7121227ec4738983074603fc64a88bb15be36746ac8aae9b3b0e8c016802b067a0e941b78aa7082a106c19c8daf156532560008aa30c1e2afc30b8ac7074603fc6ce841508362acc4958aaf07060e9464a8aa715be0ce46d7c461091d36a64418d819a2629b21fbcad700022a8c42b8aab1b522afc6c080ff1b5e00b44298adb1ac228c447289811b960fda6d7c001154603fc016802b10ee214c6d78adb13f6239c4c1836d1b9733bc19e8ab312562aba6c0c3d1155e0cf46c04daf8c2a36ba6c0c02d005636026e4c801115936a642b8aab00022a8c07f802d0056183c6e48da110ee2abc19e8da906d9372600083dd1545371e6d689589aaf355c4504da99b5226026e2ca7d1455370e0028db59a02179a6d9ca67140536c665085e69b5b29f44ff4dab9af627e46d4c8e51462358264ac6150c2e2aec5638d7b192a00126c6cce7145535865698cf78ede1e1402dc9231595000607f800115ae016c0848aaf1b6a33da4d6c08908ae241452989ac934b29ac4d24d2989be1d4202dcd2900b534ae1da88689a53000456b83b519ef0004695405b80022b5c67b8aaf01fe2aac6a5846715be0efc1ce8d29076e2a9c12f805a9a53000456b8cf7155e03fc5558d4b08ce2b7c6d580011b29) (ReplayFast.packedGroup 6 0x1a3a754c883140729cc5338a030bcd3a7605780ad0f8a1f1c42187ff16ad39f612c87649a333a743a948938df6019c0358ea90dc2224c5a38deb0c0a18345af8691167e2cac67a8d8e93f727ec68c836a9c333ab41c6489391262d7c03580671d521844429869093eb31e44f9489396961bec033806b0c92224c3538b671da627d43484d038e361cfa4fac9f5115928f61c68cbf071527d65a185b5015602a47708b3f1a0638641d18b5b100e39f45a98a39147a137c5388a5713ea281473f8ef30bd9240e48180889dc32cac7708b5a9dcf33d44354ee199ea38944354ed39696224c3538b671d5202bc0568685167e3b4c5ad886b1bd31dbc6f44e7d8fda201c7778e7c9d37137c2f648939d523b845b3889310d222e45b1868510c2177c74d861c91273b845b38ea9015e02b4055864907463b9c3428b43167e2d6c24b8893087e212459983b3165e1e1c7574ef589fe219267ac3af076a2cdc67a8b329dcf0e8c3248b6311723b9a67dc3a31c9633ec5994ef3819e03fc0a84ee19dc238626f4c8470eee37a2776ce2516b53b861d18e4b166633ec769cea900ce01ac34886131c5a2caa45ac46711693aa6033806b0ba61a32712c0af015a1dbc7124e418fda2112681c76f0eee2d4c6818b5a944f28a45134ccf804205fc73c4b3b999e1eb237dc6fb16b523ae47586f293ff02b4055846711130f2c24a47a98836221a37dc7a91d523b4c7208b470df61924444498788e222ba475cdad144122265b180af015a02ac59d8b37130e27fc24a84971156105442388450ede1f144448a6d11d628dc76c8b5f0f0a1e2c5a98b2f167e091c6dc4ed98ede21924ffc3a307ae27fa4c3c0ad015601a4033898708c2111424b8e291dd9261e59d8b3716660cf45b180ad0156125424983a3082a221c5368e2911d62d7c4c383db07ba22bc5978b2b100e04245a98247071d38865ab880110892cee05680ab08ce12541d183cb13ff21a45af47a99d522d8c7698e41168e1bec34a8649015a02ac03480671dc22d7c45f8b4f16b619c45a585b50f52388447589ff141618bc0ae8b3b166e119c24985eb01fe3b641df84449db3023403488af082620041d08e71842e0b2a59dc5b51db22cea710c3a3015e02b45368e71166638843e28999109139c61d183d31ce13bc63bf886a9677282c52c862f10a2057419e83451666354c59d4ed99db23bbe403880116a61c845ab4ed9874602bc056884713331dbc43547a98d2a02bc05680ab092a125c22388ab08c2119c20a884516762cdc3e28345111629b44758999141629641fc862d10a20a8c3d485130f862d5a769ce410df6023c04586dd0ce21b7a720c6fb1da62d9c76c8b631c8222e47764e418df63904776c85516bd397638c8e5c9dd7339c5364ee9930a0da2720c6fb1c822cdc43480f3815602a41d183a9075e2ccc595860901e6056a773c0ad0156125424b8447082a2294772cd81110d3b8e4418eb19b022282720ced31db22d8c7708b5f16ce22e437d85d310ba2ccc7588e4110cd3b8642a86fa9dbf23a41434edd9abe288a76dc0ab0152047c1e881589db31bec047808b0cf61a1436d4ed78e421d4276ac447115d3a1e26a8e869da7019c03586bf0d921a3c754c8590df5371608f8dcc9947089c67148e39b8a261a37dc06b00ce328c37d86bf0d921a3237dcea90df6238c5a74ed1844e1d02471c8e316ce22f474f4ecf815e02b44234ecd8f0a211a765c7ed11413b263e2873c9d8f339c4f94ec581ba0db2761c2470ea51bee75486fb1d3d3b0619e8ebf848e21443a98d519aa2296a75ec38b1d772a044c5ca6713153ae65408a3b94ce28ea759c22706d234546724a7b8fae2d6a473c7ff16b51bee3248b431d522d9c65186b5169616bc7598b330d2a1bec53d8b3707520cf44738e9b16553ade3eb88289d3702bc05680ab10d61dbc5ad884911263a6c24b48e781ba21ac2e589f313f623ac4738a5913062144397836c94f7192405780ad01563ac475b8b2b01ba21ac2e5876f13e623ac53d8b5b1092211c44987ed0926111c4544eb7815602a475ac11f07920562758c0ab01520e8c1da8eb09d67216c7544cfb815a02ac1d18cfa9d632cac08f815899eb02b40558cf49d53328c03580670d261ad43484ca3811e022c7548ca30db93aa603580671d521a4c35c86909d53328c7548e8b9d160dda757ce2b16a53ab65038a29131d3a8e5008a7114b53a761238b2e9d2f288c3794e2b8b5a137c26285e719421722651c6fb1945389642388070ee22d4a651cea916862d1c7518b5f1d2e1a5432480ad015601ac0338e9d1656389435c8e2d0d2221ac7568b3301ba328c73f810913f62cdc47384671306124c20a84311c560daa756c76f015e02b4055843f092622ac7484e25811e022c5b386df0cea2d8c45c8e2510d238ee3b783b7165e38ec755ce6f16a53aa67518b5f1d2e023c045806b00ce1b743498e9d16563aa4716c0ad01560e8c1d78e2c9d5302bc05680ab10d61dbc5ad8847109222ac44984929d3b02ac0548e9d02b13a8e5a38b4301523a5c0558ea302b22cac2d686950c9202b4034806710ae214c59980dd1cfe27cc47589ff1d1e2cdc24b892b08893a8e5a38b430d2a192475183dd16553a9e1b6898311ce27ec73f4ea59b6239fa751c857166616b406e8e7f13e623ac4ff8e8f0796))) (q (q (ReplayFast.packedGroup 6 0x117422f809d148630142308c0f08b62af43f687ef1082301c3ed8cdd047209c414c4f9b8a62204c3dd4f69874e32a279ecf6917d63cf47e88beb1f9a30147e78f3d0ede2c0c5a18abd07b6123c24a8857085a302466b81c903de3e6a693cd270ded292652b8a489fa7114c4514fcf9e7a2fac7e68c051f9e3f463be8c0a9f9f1dbc5a183db10ee1d8c60483391082211c24a870b0afe3cfa7e6c7731e7925fe533897e9f9716d46da4fc98d4e3002522ca7114893ebe0ce8490920315fc3b148f590d2302a3e7cfb30fea02244808a6b11ea3ebc3e787cd00c93f1e0e4840c9f8b07542064fc38b6a2ffa7e0c5a10e253efe068813c9f7b1f643ed80789ebb0afc20548ff91fe022279ecf3d1816392479e8c0b1eba2f046048339091e10ac6ce8ba89f770bb41654fb98d7222c27dbc69511613b5e26f8ed69f6b164c37b4fb38cca3ec621188869f5f221444184230842198c0324fad861a0c2c1c54fab88aa3ea635188a49f4f0364211836a9f4b065c1b548fb80ca287447d4fa38d4e3e762da85e69f07212c39e4f678c9e300279ecf5d17822c0c5a18abd07b63e745ff8853181a3d9c79e8c0f18120ce42478495082a10ac217842d175201e47d188bb180607ec5b9804f02120e9c7c14fa3867215745ff83db16062d0c43b8fa314fe29c453788851cbe1f146038849100a200c385809d03de186a7d1c55d0fda228473a86950d4e300c60087070e1618fc2ab88489f431c2c424455d908215744234f3d9ece0f6c58188af116221dc2c78c0906723cf47cfc1cf09293e761ed8b0316862af4604878b067221dc24784950c16183c42b842d1ede3e6e02784131f1a0a827ccc1f909253e5e35a85fa9f2b3be460148cd919a0042642c065190a25c24dfca65137d3e4e162840a937b29ac4de4f91917e21927c7c0c9033e03ea7c6c21504713e2e10b840a9f131fb47c3c4d50ec53e1632788829f070cf4150829f043608f41b48d55071d3e0610d823d05313dfe12587250ea53df63f788a09ef7166463bcc7701113de6163840a9eef0ea44334f75842608e27b9c6950bf53dc636488b69edf07240ce81fc9edb077c37b4f6b83e605f40ee4f5d878e24ac7ae8c0b16862c0c1cc8257157a3dac604878b067221dc247814910ae10b411c804f05413dae1e384951ed30ce46044f678f1630227b2c52f09653d761e3839904b624ac5818b431eba303c45788b10b1e076404e4f618b6a30027aec3c71ec23d727b1cd2b16e53d8645c8c09181a3d7e19c8431091d3d761e3839904be3d6e7378c049eb308f407f839e8fcf104c20581a1191d1f963f280770fcd3d5e1d4845b17813d5612f83989ea7097c6fc4f51868a11341fd4f4f84ca0e82780ca73144a199478088869e9b115435888a49e973c0c4514f4988de332a7a3c31b05953d16344868b00f13d0e34d86f70ad6179a7a0c46502360e6a79fc55d0b453cf6400880f06ee0272709c7191c2538462d78e109e77296c4284f39898a2fba65dc72119753cde1238cba9b0b36142864d9f808a367a79ac80f1e6711cc4574f3197ae2f545ed8ca78b5e329a797c2271e5b13147834f2b88f222c2794c33f067a2ef2670c4c519c21cf46558a5e9e4f11e4792c6d311613c8e1138f1d19453c8658f809c9e3f075c3014ea38e321c6c61d4c97992e3a8c7474d5189be1dcc4288d510ea123fe53488fe9e3b34541b44f1b895e14da78cc7511b1a1cf278bc8511d46179a78ac461116d29465348a509da313547684f13811204444828a5312353c4619f83689e0f172468f87409da303fc2f64e9188e20e82739c8bd1cdd2b9e65c838a946f1f1c44148e781e6239c5a986fb00ce01ac324885310aa1a4c38c8857166621545a180af015a02ac38a886f0c2e2cac59f80dd09be1dcc73f89f314fa28dc3a887ed1d21239e033806b11ce214c76848e781e63c1c34786751ce6177c05780ad00d22b9c047806b11ce3c424fbca6713ed3c463b184f50a661eec42387ea9e1f20444564f0d9a3e1cf2783c37710a61bec05780ab00ce01ac7834deb98c61cfa517ca67145d03ce0798b5f10a637aa785c5071b0a1cf2490ca6712413c0e7818a829e1312c43234f078e2a3b426f5c0f316be1bec78386e11bd53c1e0798b5f00ce01ac768c8550d253aae38c87751da1389653989cd94ce2732079cb47015a02a47128b671d562d8c45c80f310ca1dbc59f87770f062d4c6ff8b2e81e738945b38b63117221a459b86fb015e02ac033806b01e60ebc3498b2b0c1a1c52782cd8716cd3c060c886f29d6f1c843f78ec29d572d1c5ad8e2516ce1a3c33a8b4f117a1bec75b85fb1e0a3aaa4c8c9b313213ade3478675169e38945b388bd16b63c0475b4f05815e02b444683770ffe211275bced91d6d3c0e65b87509e0302bc056888d108a1d6c4244eff8ffe0dda713c447114538965ad8e271c4a33ee67d886a9c4f2d8c7138b4f117e3bfa713c68f16b61bec3248671168622b44008e269dff3bb44324efd804213c409486029df71fb43de489387b21232347c6fb015e02ac033806b11261a3c38a868c9df322f44324ef789be3bce2f387511dc332dc5024ecf815e02b43f687ef108a1f5c5ab468f90b21a3a75bc0af015a02340478ecf1d6e212268cc76f0f163462769ceb911411a3e44986fb015e02ac033806b0e2a) (ReplayFast.packedGroup 6 0xeb45b44fed8f8e2f2a7f5cc390c9e30b27f4c77f17413f9e0e781fc9fcb0c6c18f82189fc7098c3b64fe1979e2f9458b8c549fbf0b1c7de87bc9fbb3ef43dd4fdb8136161c3e18a7105913f662c5858709653cfe02380430bfd3cee2c085a89cd71c847354f239862193c6124cf399e639d63e38c4a9cbb07540c04cf3963e312a593cea316471f1c39e4b1f8e361cf258dc7c718892c5e22688a496272e846218e5d17a51b6604b86dc8dab1b6404c86d4961f025404886dc961707640954b0781520142108c21113192c0e54c8ba295f72ddc0848bc494d729ac57d888295ff04941cd4afb910a106c5d7864f17592bde19d82f115e70b9c3de4aef9362193c5294aeb80ea0602562c047008a1db22f2c5e5071d2a863dd8a710fd52a661138cee94d729ac4414a7d8a6612ca538c7bb05da1f0a535cbdd0c9e2f6a534c22519c5299e3ba8f2294cb22ec73a402595aa009252fcac114bd297655e8a5c94b32ac452c4a5795ba295a529cac914a528a656c8a28943b2b8450e4a1195a22842506cab91419282e5568a0a940f2a9450349f1959a27c24f7caa913dd27b655a89ec93632b144d84a6388b633ca04ecaa101390106018804094c300d479f405180620142027c031009d013605080390099027654c809c803b007404e401b8036027200cc0190139009658d802494bf2c1c0124a5d9606009252ccaf70049295e591802494a72c3c0124a29963e009250ecb270049284658b8024941b2bfc0124a0b95e60092503caeb004927c6589802493df2bbc01249ed95f600924d8cb0b0049024e0498024812302440124047808e0092022c045004901060208024812b0254012404380860092032c9b100c900464d880108113287404448d9943a23624eeca1d13b924f650e893c91f3294c47c48dd94a6237246aca5311a9276e52989da928b29944a248d194ca23424a6ca651299246653289189223299448848f194ca23c21a7ca6b069d275e53589d692cb29ac4b2494b94d6252a487ca6b121d25b6534896c935729a44d5496394d2258a48aca69122926d653389b49263299c49849eb94e23cea4a1ca71128524ce538893293c329c4506499b94e2266a4bcca7d12f124fe53e893e920f29f448349b394fa282a485c9b31215066e4d9819a818b26cc06249a193662682493c9b3124d153e514854e928328a44a04905945224124ddca29142126e65148a068957295c25542e594ae0b92108ca57042121465318850936f298442849b594ba21424bcca5910a125de52f88508b7f27bc2df496d93d616fa4a3c9f10b7d25164f685be8a9f27842a744ab937212aa4a1c9b7095525064dd84aa927f26d4255434f92ee0d3a49ac979069d0b964b682e484232514108493392820842498c9430421242e4a38210920f24fc108419b926a066a482c933033523f6498819a818b242c0624089920e022247cc9050111019647e806491ef23dc03248dd91f20192008c8dd0021236646c801091ab235400848d191a200427c7c71b19c13ace3c08eb29e331c6478c4e138ee6384a65fc03b197d32d601e8cb49f1b21a461a4efd803a3bf26fac0471be9379e0568de69afb1c846be4f49808e3d227a0c3c91e81328e3ba8ca29c970e8c7254cdf808e337a089c03b02250c9e052832683cf028c0f341e9814607a2071c02b01c508ae016822a822b00ec08a411180760442128c03d04a1093e01e824e84a700f412944e7807e139a275c03f09d513a601f84e8899300bc264404d805201322cdc0a70b351666053859881c300ac0704f3f85d23e3276dc0af1e7d37be3078eda9527011c5494037806e37ba2d4c0af0b5113ee02384fa89eb011c27a44f9808e13e227bc04709ed133e01b84ce80a3010402845ab815e16aa2d1c0af0b45169e05785a68b4b02bc2d240f7806603da07cc03301f103ee01980fa867702b419d404f8082013a0fec0ab03f9332e0238cca8253010c094412b808604aa137c04504dd09a60228268825b010c09640fd806603f211dc035047509b6022826c84e30114138426b808a09aa268c03709a1133601b84cc89a700dc2694239806a08e211ac035046908de01a82369edf02ac7b74f3d80663e3a78dc5531e35382601b8e0899af182c2fd4a6f8a6218fa480cf3d16062d0c22e845f013a29bc604833919ae1e1c48088469eeb13cc3b64d118e261c340fd861c94df301453783a307b634ec6054a5b94e2296c6884a6f94de302419c8c051e7a11846078b031686117422f809d157a3f74601859f1eea3f646058fdb0ee222e460684311b06125c42288951996163c33a870717d630042fd871917fe137c35385b51de53f7645e88bb18163d5e4298c0c94df302479e8b031686117422f809d157a29bc6018f75181621a479e845b17823d5c1d78ba916e610ac0fd8a1e9fb72d0c55e87ed0fde21147de8c069fb310bc0fc84969eeb0ce41ed878b10ee3f3c42b8617009e0a8414f82f51ee929be53783a307b623d2537cc051e7a116c5e08a6f181a214c42d8c0b17523f5e3b88f769f9b14c43dd4a6f980a29bc7e64fd583ea125a7e6ce6f181529be79e8461181e302419c8b031686117422f809d088e1e2c52188571f9a228c53f8a7114de3f3c3e288830c92193c600863f1fa3163c2c088469f9f21042c188489f9b0ce45818b431e7a)) (q (ReplayFast.packedGroup 6 0x42363c08ce4a01b1d042e2836c8a0b0cfc5cf8b8f172616bc325869910a62e742828699114a111c2d78e29201914165408a8513ee289c2e488650dde14145c6508b823e0552844c0dd16d1421e2de88d0a10b1dfc43350838e8231942a58c86949f1f540328a4ea1032d445888c88a0ff162c7a086daa0fb182483dc11f0bf941e639390778b7627aa83ac1e70df141ce122824118cd41c62cb86eea0df0f24836c11f073541ae4328c4ca0d3105c1118368a0cf0a1c142820104a541962de85bb02ce319a831c9d51c9941868008c5292fb25f42e4505f933a283c70583f8a0bb164c283505b9a02228282cc64b0b95415e26f8bf6a0ab11341c650538e421fbc4f5905194fe2282827c58d09e91b562bf85a287ef1b541f183f7209b215442c8bb92097314c8008b9ea09311442278c88a07703fc1cd502582d231fa7ffc41711ed3d5e48888f69a1329543fe472d814e028c37b43f78e5a111c68483f717162e945f3885320022f92494c7190e362f7c4088be087ef0fdc7ab8fff125240ec34b8c1b20022e427abd02720321a5c8124b4b9696007400c801b13610fde7ab83f7171e2ea4822d00118150fde1fb8c1b172240045d543f7a0760fdc81fcb871e63402c5db43f787ee24a65c9900118510fde19f85ad0c960fdc5ce8f3112f226dc51089b913761bcc4348d2b0bd618bc1d489289e630fdc79888ac87ef40041fb503b972a30d48008baea05b276428e4f57888e3d5c5c78c0117fe2ea42da833f115a40b44f5898908ce2f041d2838b048e301481acd2d181140b638c871b180a20446034f57a04e3d5c812501b8e321c6c611881118493d5e80c903f10c20fdc81a4f318e321c6c5cb8811173134267fe8f311eae406c4528a8114fe2a144fb8db3144e40b482290490b6a179c2f58d09171e402c6054d0993c2342432585cb0c5a172437786f3031e02cc251853d098a029c81d5049983640f68058b90a07700fc81e903b170e411e19f89eaa08b2e4c8058c28a05b2e548058c349e633ff47984f579eae3ff481390250b5a40b45dd8b87175e2aac5788b31114a192c5408a7f150a27dc6d989e1144e172473f85e70bd618b437984c5098e12fc0c780b3207940b6430902d114a30e41fb8ba0a05b0cfc2d68a8114fe27dc6d989b513c234242f390190c9618b42b890288e5b1cb4458902ca08326cc6668e0b0f5940b67fe902d1e632f745eb8be917b62f6432590411a2e3cc2807d00f02d5410e468892ca0832f5c5ee8bdb0b5e192c59c8af91402288c53f85e70bd61bbc37988a5114215ac0db830d11f224bc820862f141e27dc7985041836e02ec0c3816aa05b40b481fc853177140f65168571207627ac1a588d12056276447b87750a3a1f2c534503b8e321c7c815502da05a3d5a81cc44f1e2540de48c8902a05b4094816903590a62e7a819cb17206327ac53f502d9ffa218481383f72033214c61b43f78b5e0cfc325902d1402288c2f385eb0dde1bcc2b583f7036e40641d283b1125218bc50789f7205226d2494c1b702ca05a40f3892902214066053856b007e089c2d790310e3a1c7c81489f313fa26cc4c2862f0c5a3c440b281690a764062814c71f0e3a1c6401f85c91cfe131406b9028a063029c11385af067e26d44db8851141e348c4c2862f0c5a39fc78881650a76037420b902f83ce237449d502d8c9616bc19f8d1713c227ac68485c91cfe18bc31687190e3a1c7c38d84c5098e037c06e80d702ce40ac2f38dad14421bbc379856913b7079c28e89db127540ae01f8571205313a400889c6a04f214c60e502590a630aa811c785184d408619f8d171b2627ac1b68f110e3a1c7c06f80d7082e2324726901f8cba407626385c8a0271c644f5472d91621cb27ffcbaf175a1a5c5d54ea79806300434b8bfe8e5b3ff480d872d18162b5c61a8b9d163a30a45f28c5318362edc32585af067e3a9c5408a7f150a27dc4da89e1144e404c73f4ea797ca0cfc325822716ba2c745af8ad915ae3f847ff83a307922e0406e8ea68e5b406c7fe8e290e59402638e9008a03731547f48864a033105c63f472d8e5a302c56b8ad916be30d45ce8b1d16ba30a45f28c5318362edc32585af067e3ffc80bca8114fe2a144fb89b513c2289c80ac5cb20271c7438f862f0de602d40c480dd1192059c49b81e69fff0cfc2d7864b044e22944508451089e3ffc1d89013144a288c4fb8db3136a27842e585e70e3a1c7c31780b50af2319a809c5af0c961bbc379856d11f224ec0f38187031e18bc2e589f7141d3ffe4529013144a288c4bf89e11ffe3c42809c8a5089e114419f86ef0de615b40ef8c650922275c20a8d0b1e2214e44bd89b312f218b438e871b0a391cb63969011a0162e2a807c2ff18c91cb68058b95173e2e3c5c38b9117260cfc2da864b201a2a044fb89b50b921cb4432500d8c962aa459788a10fda21943b78b9b201a28944fb89b50e5a1722806c6ef0de6164c0ef883f0922110c6c1500b8efe2192804c71f18cd401e632890f01c140162da85eaa007400c1d683b31745400e5c383a9171140061d988689fff0fa43174ffd9ffa3ffc61086a718253ffe34c869d18213ff661c8c1f0d2e30b27fdc34507153fe661a864f18513fde36886d300393fd616387e69fe739bc60a4ff1821217ba7f7cfef17120edc5b64fef875e) (q (ReplayFast.packedGroup 6 0x365e228903886c32e7c28283b318a60e945e883a316c62b6c56e8b6116420cfc20a8419082e0d8484b8f41183a1a742d68d97000a2a044fb8db3136a39fc2e685e70bd61c6438e909d098a03fc62089c309d20e74806c2671fc309942b390ae9b2f16b434e844708a2113c248839b03be03fc2f58a01137236b468b8a851442365c8654505973e089c7f085051e213f865cf886918a60f7419f897b1b26344c7f08c1d0b5a43140024fe187ba2d8c3078fe1212e434c5e84505973e21a462983dd16c62b6c5b08b21067e403486290cf183a183c84b8bd10a0a434e4c48a7f071a22946a6c0ff1a99433e002850514fd425e1ee860f212e21da862cadb16c22c84223844d1fc22f4460e839b0d3a03fc2828a010bd540363108b9f10d2314c20c83dd16c62b6c5b08b21067e212c2d685b10b66307430788770ede3f8484b8bd1218a28ac4bd900ca18b31e43b58d13071622944518fab047e1a8486750979e82047c2fe85ff07360e74363875f08c6006c1354fe1888e11348368bd0810f412c1fb80871fc140a62d68c1e9fc33f845d04fff92f228ac39f46e382da0fea043c853010e042e0858b9c8b8b0d8c672410b90ca1df45c640878b8a0e8c42983a507660ec48698bcf1702089c37188a51502021c86b8c1a810f229453f899b150236cc4fb8b8116ba2c745af8ad915ae2f3c19f83e30b5a17ac4da85e701fe1c6c38f87190e3a311c61f8087212e02140de810b20520fec46886610cba3ffa043c5ad05f6021c81486491e820e7413290af10263f6c5375097950226d438e871913ee2d7458e8b5f179e431484b846308ca159c79050d793ee28bc08f906d160e2fe4262878119ca437c3a2884b0c921f142e68895019e11fc0a846e396be2b6434a869d14aa306c2318465023e180c26a8ccb17f21b8c54088a3073a435461f826b0fde006c10b8c470a621f0a86ac26509e642ba371c781098a28bc4fb89cd21be1b8c28350d397022d7c56c8bcf067e0f8c2238a55218a22843f68f4107360e6407f811f022e306c2d685eb140227ac38d8719188e30fc1328267008642bc2998fdb0f76223431f50c5950236cc5e78b8114aa41b460d90a58b5a40ec2f5509780b2240c4e389190222035c2748e93898a173252ac69d20da306a2e2c853218a21a42e2844708a211342278bcf16be2b6411385c121a6435445087ed14aa27143fa8c3f189a311c3eb87bb0a56342c44a86811926429419b80fd0792123a52ac22721a643544508b5d163a0cfc31088ff0112240c52a89191d2626044bd89831956348c51390970b5a436284bc76b16ba2c7463282ff011229544818bcf15ae0cfc60d909721ae017c20b90d90b6216cc0b688d1054e0ffa86cc9790e361c643fe50d791fe278c632909d2196437c37780610b313a4e5e78b5d15ae0cfc850906906da435c86c8e4d01ae037460d84c7022216b47498e88a1ab2f3c5ae8b1d16be2b6456b833f0d2a1a8434e8c1b21b225ec4c1876b1a4624948378b8121c60b4420b8c930c8618fc0ae83ff0552311c2958d0b21aa2252871c0dd12062464632909d2196424c0f285b3022a04f286cc33f06da425e06e90968b8b089c86988a51146001434a86a10d4643642e250e182ba190a2e2c5c5130232ac4c18d2317f2437e26287810b9243764258ce48b8b306c5ae8b1d15ae0cfc850906906da035c06e8b810b8a256c4c489cb206e2f3c08f860309aa2fe426287810a0e165c6438c6521b70c04185827e8b8b2d7458e8ad7145a171428250d996ba2c7456b833f0c92198432e864302ba435c4bd876b07f6100420b83071911435e3248b5d163a2b5c8348f11213a105463288950fee311c86ac7d71899434e5ae8b1d15ae0cfc5408a7f145e25fc282836d0b8b212c2e287410f022fe2868c4a113d5433e46a88d1125e240c0b683070801433644a8643082a05741fd50cb91fe3194726909d098e174225dc5b10976172281bc38d1f5a40dc08950c98ada1bba863d0b7056543164348b9c9bdf2cdc5958def168d430e27e86f6a18313143a250bf87ba0f2c5b650bd898a174285dc1bd071942e6396902f0de542de2d88727136942d615e87bca16716b42f550a78b5a26d2850c33f0832037c1b5504ba142429c82550b1839e124a857c01d00320112856c36b03120fea855cfad1c1942a60258510a14f21648228b8ea107089c38c8ca30ff6420a852c88d19261eec3de863b0a6214cc17382b9057a2b1400c8dd90199428e1138744a143214c84fc855181919be183866ea12b161c78d43f787ee3cc65c38bb910a63cc280cc9e30b310fde1fb9019209b30d48008b94a03b194c80e50218ffe1d8a80cd01907ef0fdc5d08c571fc3214c8008c548a0b089c81043f7a09a0fdc28290951fc14276330865d190d41a619f9068a12b4004282501786da405642585c50e813f867f08c0d1856314c34c9015114a2c5c223909517a22e0c1e5906ca02b1a6432585af15b62c8419f90169fc340547f086992131426e68a836c9fc33f8484cc85318513f86452844707c6214c6058fe1212a425e8378b80a12b192c2d7833f0762037471b89f313fa26cc4c2862f07d20daa849c3b11a3b037468e8e36a02b0cfc5408a7f150a27dc4f08a2710a6302c56b8b1d185216bc3258699202a26d2848c5b10b662322847c65d20e1) (ReplayFast.packedGroup 6 0x233c17d90d9074a0ec45e38b79212e304c2d6910111462a0453f89b51abe266c3d4888507f60fe433386690f8a1e8415182a511ba30c4641892f0f7a05b43e080b10b12294c7a0801aa2030bec5a78ac9067e106c3f687fb060e30cc61783f90f0a1d8c3b289a104ca29e44428f410f8a42bc2bf883ea1b32d34563833f083643fc86c88a2a1ff0cfc20d830707f243ee872899c919f41345ca8b4f169a2b1c5868621067e106c46783a507622f1c5bc9097182616b487d90fd950229fc4da8d5f13361ea444283f90cce19a43d0820f05b223ec4b582b2a1f72c345638b4d0836228c64588f9011223fc497896b21ea1ea444286670cd21f4c72650f5867e29cc536897f136a1dac1fd83f9041e1e9c159805f044605b4877c0d706dd233e19f841b119e322c86cca8114fe25fc6af899b214241a43d483fb0cce43d46b58e4c919f0cfc20d88f911fe24bc46787a9110a199c3348e4d1bdf41a416c895792ae25ea467c33f14e629b44bf876b21ea0fea085c33f0836197c3d48a6d0ed6344c1fd83f911462294183810b0cbe1ea45368d13114a1a8435188a308360cfc3b583f9060e0fec53b8a2714e625fc4fb8d5f0c42242486488cf165a2bb447c8c65125e05b406f836f0b96080c56e48cf93ee432445286a10d461a544518307000a25fc310833f119e0e941d88def16522ba48774def9bde432431090d915ea2cd447c892f02da089c87cc0df06dd4366864862121b2438c5a290ef91f2319449790eea1c7183c83d50d9a12e2c12467c9f721922294351869511460c1c002897f0c420cfc78890a120d20dac87a821d01ba24b449790d921c625a430782b321a617f485b811f15ea2342085c6a10d46042c31088cea1eb0cfc850836b01ae05b2467c65f0f5229cc4bf89f7067e106c48488cf07662c745ae8c6505fe4324877c16d01be0dbc2e5821d15b943262d980d70b95233e32f87a914e627dc4848a77144e29b4689897f067e106c4348f11214241a41b58b1d16ba087406b90c884fb021c2238451089a113c13e88cf169e2e545e390ef07622de484b90f4a1ef32dc4bb50f5982616b45e38b4d158e2c3419f841b044e43d432486670cd243dc539897f1b6626d41b7871f0e3a035c466891718ca044435785eaa1ef2de41e58b4f15922d345638b0d110a397c3e98c311c9a23fc2b3839b07323d0408b86dd0c7e14cc0218261003543d611387a914e628bc4fb90df17e143ce38c8eb2a1df2e5419f841b21de2de406e836b130a29e43d488850cce19a420d833f06d6260c4928b4d158e1f4c643893903d2378c5f850ef972a2d3c5a68ac7161a106c54c897b130a36b46898a790f52221433386690fa6393447f9097182616b46a3c6af1a8d36d63578db51389233e227844d08a2106c32f87a914e629b453b89f712fe344c51388cf21de2bb45538b2d10c20cfc79888ff18ca264c1dd80dd1c6e0dbc878c22115b943be5768aa7165a113c228833f1e2242841b580d71a26088411490c8a1db1f4c3e88c7e919f43ac1d883a30cbe1ea453989f7145e106c48488cf044e437c5b848cf94da344c53b8a271e6229cc6d9897f13ee28bc227844d08a20cfc11390df06de035c467869d0b5a17ac396803b1b2d233e6f78bed14e628bc536860f212e21dc57a8b350ede233c63250eb8cbe43a63d490e794e643964bf8a98a1c72c145a290c8a1b32ca457490c884fb113c2268451088e21e41f1827d172a2cb45768b9d1712197c3d48a6d14ee344c51388691a560e8c5b4856f0d3a29568368b9084fb09f4227844d08a2111c43c83e30cbe1ea45368a771a26289c86c83a307660ec458e8b5d179e2e0452a856f8de6228437781df0ade124424a88ff05de24dc222818503cd29562238a54a1b3197c3d48a77144e29b46898a7312fe27dc2278451067e106c78890a120d2257c1b5821d01ae21a458e8b5d219312ec798c6a1219112ee47f84bb18c9021e0438f30a1af0d3446450cf8e362eca467d015119d43161238ba2a1271314286504b81b6034c25dce4d09762332467d03912f21d041a588cea0731c7c38e88cc86c31a748594087810e0d8461b43f78fde30c21b0cb9510a609f68008c34810f0fdc8258087173e315c1b08b83044e09f256ec5b10b66233213ec0dd067e0ec43108d2b18a609f41b58983124a25ec689876b130235c45b08b2115ba0fec1fc88a51146070418386a118ca0bfc81c8de317f540e60e081e50dce05b42d990929edb02ec08a4add87622d8c56e83e3088e11345e883cb07320e6c11e80ff027a077c2488495064a0bbc188827f088a1dd40d781a118821914321826503b2161c85746ed930624946918981139e32ac06e804b098a437c6f186ed0a2109f611384170832105406e83b115b62d84590833f06da26044bd89831ae2344c6918a271eda229445186a30d42432c180830b04fa012c5fd4f6d95b62d84590844708a211342278bd121960f2c350856d1eda1242806c7650a0b085c1644361973e2d8c56d8b21067e188428283a3074a0ecc5e88c5306c2425c7a08c1d044e1a742d6900d000a2a0453f897f1b6626d44cd836f0bd61c7c38e83fb01be035c46881bd125a05b2806c5ad16c62b6c56e8b6116420cfc2238451089e0e641cd80ff0bd628046c989eb06de1c7c38c871d01ae2334620900d18c9))))) (q (q (q (ReplayFast.packedGroup 6 0x198c3e98e4d11ba23dc6b5891321f6038c0b6836f037a08742f785eb094a2342111c33f0836088c5e08f431eaf3ecc5398a6d12fe1dac8564f4396822aec310833f08363d0c4528a8114fe25fc4c58d5f13360e343d483fb037a198c8264f4396022d0455d8621067e1a746cc866f17fe357c5b98def8c1e434a111cb0116822aec310833f21b2001445282230cde3ecc6df8fa68cdf1a84351833f083636645398a6d12fe1dac689836b07f60fe445180d10cdd366635086a3067e106c3d488850cc6365c6438c6521fe228c5408a7f12fe266c82683fa9b2f0cfc6f749af9eae038a111cb7316864422014c10b010e00a45c78223122b21545ce450194ee289c379427d8cc641c2111c86907460ed45c7844d17122da46ca8aed165a113c228844710f20f8c1118a7314da29dc6d98d13144e2194450856f0cc619948368b9104fa36642bc81e70bde179c49b85b9122a044213ec44f089a114447c8059127627a40f386f70b3214042f785e7017e365a111cb8f17122da46ca8aed154e2cb419f841b0f523ecc442866304fa22845408a8512fe36cc513906d172226bc4878c8705c2088a4d7c917127231940f38f4284fb3ecc5c48b691b2a2bb45538b2d20da2e444d7891704fa31946d985790bde179c05f81109b2b1a5434e907d172100a608580871b2a2154014422386de443c071402980520ec41d1844d16862f045b9909717fe1a745a08abb089a439c2278451088e0cfc20d887907c6442c5398a6d14ee25fc6d98d13144e22842b786630cca1e84111836f221e038c486891511fe04442bc85eea21f02cc2dc85ea8f43321c3d08c64a2171a742268b411576439c227845108361ea47d988850cc61f143e98c87122e24e413e8c6503ce36cc8858a85144e3d0e37b8f430ad616e408885eea2172d0455d88a10f9e443a882c337109140be3f78c3e9b2b021c1f1810b00520ecc605844d179e0ec45c0872b16ba2c7456b83a3089e1144223833f083621e46ca8a2f12fe36cc8178a6d14ee344c513856f0c92198c332910b220a0ecc60583b117020e8c8368c1b044e0dbc06785dd096a0e6c3a180ff109617aa817c3a307660ec46058d951b6625fc2268bcf17021cac2278451088e0cfc20d87a91f662214331910b1442344c81788a0a20b2fe4889890f190e4414111836ea22724e463281e70b2a1bda885c3b307622e045ae8b1d15ae0e8c8368c1b044e1f4c1b78c8711ba24e4632891303ce038c2dc8f42a05f106c44287a90cc63ecc6058d951b6625fc2268bcf17021cac5ae8b1d15ae113c2288447067e41b460d82270fa60dbc64388dd18ca244c2bc80e3016617ba6cac44d179e2e043958b5d163a2b5c2278451083629cc780827d0f52221433189ae8e571a5434e907d183500a63958029123721545a04029a1ca00a23d0c6a11e6215b4331902f0ded11663d082b2805318844ce8a73150236544c1892508b2439c00087a90cc6106c4428fb30c42246c8854001805600a4000813ea217228420d88850f8a113c22887cf2216215488751118a56168a887d10f180d442e227845122163192887c7ed0ace27146028c090f0a443641f87bb1f7f15442d1491b889e1134228833f0d421a7437388f918ca234c497891b190e0b641ff816d1eda3efa22cd0e714e61ea4331841b110a3ecc42a8458a2171ea4331841b110a3ecc4d74459889a18845a18abb17822dcc22c9109a12e2ffa6caca73067e257c6ca90e790aa2c02395d0e70e55441e08f81568e57233c872872aa20b302c0718b81017202cc30485eb1835233e8428b5c8e570cfc467872b005600a4000895f2203260c492813e8e57440c3108d95130235c44bd8a81133a106c44287a90cc619247d9844f08a221a488088a10f9e311c3e98a8111421fb44ce87c5089e11342288621067e237449787bd05460ffc0b6872b018625e2880c44f08a20cfc20d86950d42319464382d921c20ffa6caca81133a1ea43318fb3089e114419f841b1e2241a4826821d190e23ec1ff8c6512d61a8415987cf1141233e6ca88cf210a2e026cad1031b2a4402881c869163944063d48663083622147d9862108b143f610e8c7e88b31a744ce844f08a20cfc22c827d190e41a416c897b07fe36b40b690fb8b7202ec2f548cf919e421460d48cf889a111c87d88cf20de2bd287dd06f155d1cae64388dd12a625c4632892f138a05b4193800d044e1cac129827ea09b0cfc834836b11ba02d449ec92f02d9233e226893d08a2113c7d9841b110a1ea433188cf04fa26be3e98c86927b42145e748f5801a003c2df427d9502289449c827d18c9233e34a907d11e911665408a25125e35ac47c89370d4209f62b681e70ded042e310833f010e106c0858c3915be2c945b28b671742197c3d48a7314da29dc4fb8db30ed6289c87583a507660ec45e98c55170a425c60f85ad1d1239fc86489b50942037c13e83fb07f2083c468892d02da1a7c0da86f284fb09f40e382a583721bca13ece7f01be3a2425090c90b5a0cfc13e830507fe05b4496871f11a109f622c89af127a02240f38f4282170cfc043841b04fa042c5638b4d169e2e5482682a50106233c1d283b1178e2de484b8c130b5a1ac487e88a4919f233c45290d9a1ca2a02467c33f0836070487d83fa854b41345ca8b4f169a2b1c310833f0836) (ReplayFast.packedGroup 6 0x2ed43c288770ec632542fb8d9b16654036871860f17460d148694f8d975e2e1c4348bb700c6197c5988af11556221c4418415083a107c7c6900d114a2a045428a2f13ee262c51386f30dde151c726810b17460d141c68ffb026208fc84885ca82172aac598865f0dde151c64389e50de6077c57883cb0922118c2328b330ace042c2cc4b339666006400e801b141540365d78b8710d22edc0318fea8e572ebc34e8bab0d421a8c3e28b3115e22aac3958c650fa2321a7f5cbaf0d3a2eac35086a30cbe220c3e28887083e10745988af115561f446438c650e56228c5408a2f13ee3d9e5988af115563d9a395c7ed0ff61fdc5d88bb3176a1e143954f8d96d6197c443841f083a220c0318b3115563e345d5869d0b5a00145408a8513ee36cc5138e890bd61bcc2a588dd127606dc0f34f8d910e107c20e888316622bc45998aab170e425c3078ba3068a434c5168d171ecf042c5d340638cbe2cc45788b8710f20f8c2238451089a113c5d187a714e629b453b8a79145e27dc4908d13144e15bc79888ff13c63d9c377895f00c6089486f859892bf197c37981e515e22cc4798895f18c93d9e578844f08a22cc44818919089a197c34e8f4313b63d5e20f80db03ca066c7b6813c9e87197c6ccc2251b2b437c5d349db95e22cc4632865f12bf2aac64387d1122b319464388ff2196131c069904b2072087c3a1456f87962cc45788b3316d6425c5d5869d0add1e9e2268ba30796113c22884470cbe2cc45788aab07c6221c4418415083a107c3e28491091e077c3e88c8718ca1a843798a211a2622844e287ed0fea2ec45d98bb50f0a1ef419b833120191cae3dd883f192a4442394cf3111fe1e8449b854720e9042e86f84c50fa2087c72c85c88017021c005810b17421ca4607872b17423fac87447299fd61ea453b8a2714da26cc53989f7185a2c9456f8c39067e43ac2d783a507660ec44da8bd318aa2e146ca862d0c5e05940b4816709521bcc37781e70ad224dc4ed87291191042e00583e3010e21e408587a7172a2cb45768b930c9e25a43d4844708a2113c5398a6d14ee27dc6898a2712be2e3c48a8b9517261a645768b2d07460ed42b7495f8d320e8c2d78e370add1e9e085800b010e0e941d983b10f4e257c6108bc7186a2de442a8d951806229432a8d9892bf25a45e28c2916ee21546ca894512bd36666c087a88f4f042c1d883b3074a002c19f808708a2113c3d38b0d158e2d346108bc7186a2de442a8d95180619542d787a914e629b44da89b31a2618b431788a10aea05a480447a782160ec41d983a50746002c04387a710aa042c1d183a507660ec4043800b0f4e06d42278451088e0f8c43c8ff9163a2d743d48a6d14ee344c513856e8f4f113c228844707c621e43d389450f5229cc5368a771366344c5138d990d3222847a18b41160215ba7a1c69913ee114419f85af136a18b431785750f4a12a40b289db8b921bcc377854313b536665848b49178a2ddc2b78d958d2a438c7fe49458cbe3d9a3d3c44f08a20cfc6058c291ff22c745ae85af0d321ea45398a6d14ee26d44d98d13144e18b431788a10aea1e94254816500b223e44ef893b0a3a079c29d86f48217002c19f808708361e9c5ca8b2d154e2bb45c9864f0d3225a43d48451089e29cc536897f1366344c788836b114221a45ce810b040f21545c7410b8b5e035c4da862d040e042a3d3c00b010e1e9c6108f8d128a2afe42a8c02928b195487447a78016021c4a288550f4e421461449698c9e1a644afc7a91b0222924a2d0eb18021e9e32790e8821715d42548c668017042c0058ba1181e1e9c395c3b30e55234e0de80bb02d91e9e085800b0f4d233e42a8c0e8f4f303c5d090850e57215462a46e78b2a136c28442238e321dd43a0400b8216002c1118b948cdf25fc4ce4223980619bc1d982228cdf300c842822390aa30d2014c66b11ba2862005c10b067e021c20d802900162e3c5968aa7044619bc4528a8114fe25fc6af899b0f523ecc44283fb07f2198c16c88f7122224541da86e710c91bde00d89ee8dcf1bdc07186e68def02d4373c73706dd19be48a9003076a36545b4422390d22452005c33f0836088c00583a507660ec40da88a5150229fc4bf899b07f60fe46af833f08361ea47d988850cc60b6442a8ad716ba23dc488822706de02d407144a5803628a20dac855022b2f3c3958b808017088c08a88550015045619f841b1ead002e310833f083604540da8a7314da25fc3b58d1312be3c44834836b07f60fe400288a3114a087405a83070d4605b4496892f122225a407182b30f4e26d44a2800b0cde34ac5ae41b58c420cfc20d87a9110a198c6cb88cf036a129456b8e3f155d0456310833f08360df43738a7314da24844bf876b1a26257c788906906d60fec1fc80051146229410e80b5060e1a8c0b6892d125e244448c896901c6045415987a7136a2514005866f014602840a046e78c420cfc20d87a9110a198c6cb88cf0dce06d64528a8114fe2a14490897f1336289c4af836b07f6321c46e80b5209a27944898085037a06d407186f70282012c2cc46e78f52106c34a869d0dce12944698abf20fa2a8a252d1031b31088e310833f08362d0c55d8b411602411411183a507622f045b9909717fe1a740028a8114fe25fc6d98d5f13361ea47d9888507f6)) (q (ReplayFast.packedGroup 6 0xaca085d1230016042c88a421da0123192085c10b16322b4c5ac84a11b2e185c3088b7f18120ec410e4d9796b22b4c58c869508361d3c10e83b116fe07ec388912d0c9217ec3d48c1914da1ac435786a71ecd087620d833f1b2e29cc536897f0ed6344c677836b20d20fe41fd88a31916087406b81c1060e240c04488d112d6431a6cbc41b067e1ea444286670cd2365c6438a9912f61dac68983f907f6228c64581c1060e3192642c99d150244f23a7c855181112865ac8ad31632042c20d833f0dc211442278c850c2e18443058b7f181230645fb8e1d01ba1abc250898311fe29cc49289370f52378c33481e88217042c30b86110c161d3a833c141124e28223a7c41b067e2c645698b5916fe302460c8bf70762387406e85ad0942012c4c0897b130625e45398a811ae236b469188a5162e22842f385cd08a2113c3a7857909fe419a872c20904fd042e20d833f15a62d645ad8c85114a2a0453f8db31abe266c3d4888502160fec0c6854d11ba24bc87283b1074a2dfc5e688551812195461388d3212e42cc60c4c8596b22b4c223844d089e2f341e5887710aa1dbc1cc8c09047a32141d88b7f03f61254248831105de0cea642c22708362a644c089851ae229e413f87a9110a0b7486586690cce32127b3cf671b1144f61fc879d1145389671290a8a11707ec845513b94da26cc3165139934229e2845c3c9211544de2e691359a4626da899c71b136944c60fd8710a25f16b45c7512d83f644ae38887150ab615fc2d250fda1fa319246fc0dd1d251ace46f86b2a1fb40e44bc49218e363aca250c04b0b5a03741d8833f13ee24844bf89b50b9a04fc1b683b920d21304250810321f944a6258858509e9448e8929122a24f346c2e6512590a6313a891d1151735448606785cca23f32ac4bb511d807200f488dc227050503ce05580af01e61c4a88cc1fb07921242888c4c10a0d1bee88c80ab015e1bec38b4eb583f6183475a4df79bee19d4888864303e606040658d8aa23302ac0578714a22f00fc01d85eca22b40046265113850e0a0c17e8326a22319d4885c6b50e21442603289e8a20718d4316816902ca194c63f50f9867e106487c50ff84120aca87ac0dd0b9943be26f90eb8ea2212c2f350e98cca439e20f8886a1b32894780827d1c993b7676e8882a0cf23fc481896f12aa419c865c32705ba42b620e8884a0eb1c941208752a0e312bc2a984cca0ab16bc31645018a021ea2826c4df0a0d412e2f38f439e86141a822c5af0b913db626b8f6ca07f02cc089500d8e32310a22cc20f08b1402611390ef20713d9e19f8a6d0ed60fe418383fb14e625fc7b3808911f231944b5892f21ea16cc56e816d043a43e27f5cdbf0f5138761d88e1c9f4b2f345bf90e318313e366df836a9e071fe426e8f0313893db62db85e69ecf00ac016836e9eaf1ea476e86ee9e8736b44e44e3d8b5a179a6cdc3b1077241a46434d998d32309a6cac5850a6d1e9e3d3863e92bf19444af4a6b8e36311a4edc58b0db5257e0b2862e922b012c28647a783aa19123cfc1e711f224ea395c2670ed915be13083988ad3067c06480f687d30cfc20c8fa487730cfc20c8e3c85cb0a8c3de410b883a221416c83f8810f11442278c6480c3165426d850e8017002c0438bbb00c22ea442a810a854f1f4c534413b868a4152085c00b207d018e452844f08a2221c44186ef1e6210742a38c8880c32cc45558baf07c6197c0308bad0d3216bc0318a8114fe2a146af89e1144e29ac443862f0c5a0b8c2a0841f07da01944da89df09521e7c28e85690ddd018e5d685af175e1a6432f8b3115e22aac1f188a511421144227806314d6221c17187d1083e0fa4643862f18ca26cc5108f3080c729cc53689b30c5e18b40b483f30aea40244da4061975e197c5c380631eae2edc1dc83ab174601845408a7f150a28bc4fb8d5f144e221c44187a71fd6105420e841f021501867ab8bb7170e018c1dc83ab17462ebc32f8b3115e215bc5398a7514ee29e451789f7144e3cc409d8005114622945d586a31b36366447f891513c6018406d81e50ba21be426285988277197c79889f7145e0e8c5988af11556111c228844f18ca04ec4af86f3083a077c09c82250fa612542e5832515ba0a9c172413b95e21144598844f12062464632892113ee28bc1d5865f15561a747a189db083e036c0f285cb0336212c4278add07ea3db409d827b04f224c22b7cb87175e3d5c5db87a71fd622921dccbaf0cbe2e1c1dc8a8114fe28bc4fb8d5f110e220c20e841f0cbe3d9a1dcc063170e2ebc7ab83b9174611341a28b6b176e197c00288a3114a2eac34a860f0bfa03fc2b78a73145e27dc4c5839304ea36522b7c8871106107420f872a87732dac5db865f16622aac1be856f1f1a29fc6af88871106107420f83b90fa2321c4ca4f8d800a22945d5869521c515be32f887907c6111c228844f0f4e29b453b8d13144e15ba7abcb8710ca1e0c5d34063975e197c5988af115562e1c4348bb700c63e345398a6d14f2357c51789f71242262c6898005114622946458bab0d2a1a8c8068b6b1eae2e8c1a2838d1ff63eb4080823f18ca240c56e88d1174e12dc2e44f57975e2eac351865f16622bc45c3837d1b36240c48c8d991eae24565d786a30cbe2e1c3958b3115e22aac48a8d9b87961fb417d87fb1762) (ReplayFast.packedGroup 6 0x13a655884e9002e0054009885b10a6282c8dcc3a9145113a655891bd2392462c5608695153e2a5c00b8015004e004c42d885310b222bc5058a29157a111c230846908d60cf48dc8ab5013a159c36686c31fb626c45648ad10c961c6c4da89eb136e3c5c507905f1312348c4af862d082e0e2c4358e890a3214f447b874d0efa25442744e198212386474751c9a37a22b268dc5af1a35470e2418710854b1a7c15251c1821e17aa8decab1238211ac8e191cb239a2ab400b801500264724514846b15923c9456088b10d9e07546378ab5068a216c42e8a57157a251445f91bd12f227cc53688651d121cd44414f2588d63c928eac8dd134e10928e8c17d23a2191a8e9c6cf0c7d47463dc8412a3972ac48e591c0a39f137c72951cd8d8a22c28e5c017002a004c8e48a290752005c00a801310d62b54403877113e147262358017002a004c45886950d8a1b3c36981d9039e2b048e48a0710a6215c42a8a5714162af45778ca0a39300cc01883dd02a1346e06e8d1aa38747048e191c788d622c28e1c017002a004c36786d3238547068e391c0a373005c00a80130b5e16b48dc51c7802e004c00a880f00494716218840aa38726c42da8ac0a383027400a80170026203401251bf8856102a7d4c4511f5115162a185451d1146f600b801500261c6c38c8a1110222b328ddc3d91fcd46e652f86c9136146de12e91b5865a0c8a8d9c81d013946c612d8463073d46be1148368a35b0b143de51ab9abe469c44151a98efe387a8d3cd1713d61cc42e451a58e7617428d1c4671ac946860fd8494a32f00c401a9196a33f076c0ea840ea33b1b0c660519b915e22c4407880d23331b1404e519786720a828cac80f101a02728c9d091129208aa720c719048e3fec4c4898d145a35c44e78cb70e7a0a1428887530f8a0c942c98e40a323005c00a80130049463e38e871f11911bb611386ed06d9285e50b8a38a24f1314672836d1096449a8c6c017002a004c3c2878b13e23aac4f7518b915e1b4c36884690139441e0198031220d46263e991878e3a1c7c63f5101a2020db28c2ca2b0e793a162d680dd1d0a3a3a8c1c7d70f75460623088b0a2ff1d540839072a2fb005c00a80130f1600928bdc017002a004c3c2878b13e227bc8798ab8a2f3131c25f8c7ea2ef25e45364ca18b5a3a3c6508e36a2eb161c3224d038452340a8b9c07500e61fa28b8c5ed22df3b843aa516d89c61394633516b888e10328b4c5af0c9638da8b3c1770c8927d61c789f50b9945962d680dd13f617328b1c69b1fe145864f58988a2bf0e3464ccc991311457620682eb0825456e181820905614566206841106323eea8abca2f12fe455639f9153909a0da28a8c53d0991453e88f873ca29b2d3c00d801914a5452e3218647035e155403c4c7d844231f28a4c4210fa6221288cc71f068227aa68dc41b0caa0dac68d85caa19707440945061871a0c241c74dcb8b6e135c2f6421d84be0f3c14e405d81a20d0c1b5405180ba106c43c844f089a1144223810b067e002c1f18dcb00a2400456b8ad916be2c745ae8bcf044e4184865860d0c2607ec1e48b0717f2302c24a84c50f020bbc1988445035e06ac0a880ff0236045c88c9147145625ec2b3821d0e81451e00d801d008544666058c1b0b5a2fe46d685eb0bda1a5426a84df1a2230fc41e88350ec5014600583e300ba21e46e5844d088e1bec8008bcf00a2418402e405180a2432a87fc1fb02b5432e8008b80a18f1ffc3b24dcb80ba1134223800b1b96418622783b1218e2a626e5cdcb210a4182863c3b108360cfc4c0897b130a35c43b58a790f5222142a6908515ae2d745fc804b044e397c3c087d305060a1c865896f12e2258c643818d21fe0ffa830cbcf22322e027b3c78319d9372e1d183b3092207ec5c04d578b3e372a02ec44d02160cfc0058d5710a62f4442a8c0d00ba10547b386170c162e0c60e8bfb1fc3037470e85ad1306348c7494f6790aa30341e588770f0a31045838bfb044e131438c82231d6628ac1d88979170616b475a8c1c80bb214c2268bd110aa30341e58447067e431c24881df01ba0ec45fd82271bc601741b64d578216002c6ab8f6720c21054227844d08a2111c19f900115ae2b645af8b1d16ba2f3c68586890b4221646058227228e2e0430681fb07923d045fc8c1b1a2212541cd8399098a16b434a833101fe42cc5008a2d1b2627ac111821d1fc230fa8a3c3b11c3a03744c18d23228e212c7598bf8a28f1734896c4c517f13d9e830844d088e0cfc8008ad916be2f3c88c8b810762216460580dd044e0db44c0897b19563d9c5af8ad9112a1f143eb8d831946311c0fc8c3f0e36124c4bc883b105e20e42d687130ec617cc60d4f678e0e124c19b8f449aaf1134223810b067e002c896900115b22d7c6298f67082a342c34485a10fc21c3438b8695091607ec4228b810fda355c70e4f67979e2d7c56c911917020ec406e8f670cea22347a2822718520cdc1b685af092625ec38489791c0e2112028c1fb079212541778445035601440ad51458b421c5a8a1c1fb0792056a8a0c76f11953d9e37d88951b0607e47b3513f866e124a89ec5af0c5d44b68008c53224721646055115818e03da863cbd122322e0a804c33710893d9e249883b0e2d37de0fd84909b2f1ad46fb410b82162e6a250c20305aa))) (q (q (ReplayFast.packedGroup 6 0x28cc51a8d23130a17442e68649109e16bc2d6836d1362297c11386b50c162aa42fd870d23ce441e2bf84f695a3005c009801510ae282c42a8abd098a4632566c227224e21346724ac19572402c00b801500262b4456c8857141647a44f78781232221dc42a8abd098a441c56483730c16281c56080dd0b5a173468b8acca20f464442a8abd098a004c00a801710a6295c42b8a0b23d227bc11387812016197c55292291e0d2a963c080150026005c42b8a0b109e16b43768a5f220e2a92914c4c50f02402c425884d23561724566c95b139627e46558acca3d3005c00a801323d1489e3f788a2959b089c00b80150026428c3a082230f8a1c6c5668a110ffe40843b284d5047a141c13f8593064a210a912c4b90e3a1d02911c23d0539488635385eaa43f167c41f521791da0132909c4d90a1948462cd8506a31b463401251eb8d4e22928bec5b50d2e17aa805c017002a004c8058a5d10aa28a48be8e6f13e145f61d18017002a004c8058a5d10aa28a442e8a0b07662aa40138031006a4842883d107004d402e1d18017002a004c8058ad910ae282c8be8a07076247aa8bed21315c245f453f8a0120162b641d18027002e00540099217088e0dcc564800514be441e3079106a42f0e8c013839b01fe047c560836106e62b22909d17d14020e8c8058ad9004e119c1cd80ff242e047c9095217804e119c00a8013002e215c5058a070762485c5544e8d802a3a348ff409d8b1e027290ec4c52437197c744517d802a004c00b900b15b2215c505917d13de0ec41138aa5156a0dcc5648d17145a197c86f8ab8a2fb402c56c8017002a004c8be80250746465a90cc53110061eea90bc3a3004e0e6c07f92172427484c5605217804e0e8c1cc825b0736049c04e92158da222c2909cfb7216508763c4821ca0170e8c0138031006a39bc566900b1552484612f8ed90539483e2d689eaa41b16b42f6520b8c7e163c3dd5209902e1b3445b41bb837206ec452519b88ce466a903c3c9023e24aa902c11f0c1a362a901c471116d480618e826aa3ff0c7c13551fd879207ec24651fb81fe24aa8fcc26b07411c3e0f9870ea3ef119c45751f5869216cc4f551f38ad6166a8ccd1991165391e0ef8e46a3e312fc2e451998d8646628f7c655110d47b62d786550b95031606b80c4a3670b1420950ed8aee1d42746c81b2365395618b87bc9bdf18342fe4c91858a1f0a558c2c519212ab635784db0bcd2a7e4528c8b0d652a5e39089b693f71a5c747406d81ba27ec71c4027802e0054009806d15b2009c55a47298b5e38e43538e8c8ddb03743764027802a004c00b806d15b2009c46d406f827e39541c74027802a004c00b806d15b2215c505806f15c22ac419e8a9f152e009c5568a2b146628d46558a2d1a26348c513898514ea43b44f783a5044e0db41b480df01ba10845528ab9098a0dcc56488bb0cbe3eac74488830e52297c2298deea1db005c00a801307b647a2556c0150026005c0368ad910ae282c5588aad154a0f7455c90ed23d72aa48f4cd8700490dce30b8372a1db131419e8a9f152e009c1d282270f02339489390a30e3e1c7406f80d721d92ab655880150026005c0368ad910ae282c19e83a701ba2ab456691e713de2834893c2270f02449a8f3c017002a004c1ed8789232e00928f2cf8d11092ab656a8aad15520f6c6c3c78b232d2ab638c8017002a004c113877519ca2832036c06d00de2b840198017002a004c01a8d87155a216c2158a5706f60e8c1e989ef23c71dfc67651e1862e1d928efc2690ec94776134876ca3b71fd447f51d98b0a1db28ebc455071a071445251c98fa2428c2a48882a37b02d40b551b982fa190a8bdc455020a0e326c3cd871561457e4db88511a4626142e6836d0e7221aa87fc699114a18bc2238aef82ba1032213c427134f23744d3406d9562005c00a801300da295c5778a2910b6282c6c3c3a9002a004c00b886b0efa2832577c013002a005c0368ab590a6295a274c7191e2d0dce1ee84e880db2ad40378ab100da0dcc5568aef10ae2b62577c06f15c222e4568ce1715710dce5708017002a004c1b98ad11b0e28a2568c37308362b842268345002e00540098ad10c16184430b8ac1157a281c08480dd22bd2b461b98ae1089a0d1400b801500262b440128017002a004c1ed89ef07ba281c1b9834510e22a644bd8c79071a0e2c07f8109047a091c52f8acd0bfa32543b286c110160272568c41b002e00540098877232245ec46dc85514b913a6019803121fd0dce019803107460e9c1d48aa515b201c630b90fe80db01bc5708ab51562005c00a801315920dcc5058013002e00542268ac9117625a44d8841b10f201b43d4865f14ba215471f8a2880db2b24226834500da005c00a8071002629b46af8d130ed6001458b83fb14be1a540ae86430d26174c42a91b921a50dce0378ae1117600cc00b8015002600d442b8a2915aa0dcc1bd83a311b50dce00b80150026215c514837310ca1dbc3bf9197155101be5588017002a004c8de91c909d2295c8eb844708c211a4235809d0da21b3436189b115de2b042da85810026005400b8a57156a0d1434a8a9f152e009c7ed8ad100de2b6442b8a0b08361c6c4da905e80df2b240098015002e295c0378071117e2b543f48ed9107d475e8de88aea39b15d48e5c49d0a35) (ReplayFast.packedGroup 6 0x1f1477f8b531c5e280451687190ee638ca77fc0ad015e3bfc4234eaf8d2a49cc5ad8eaf1d9b02bc05688071d99497e3b78e3b16562b9404f8a9d0f161e1459f8b2f16a6484c26f917f13913c162e086fb1c76177c30e4ee7820e1ac42f54d479b5a344c6a34e3b968e38ec92f8b5e9d3f36f48f64e3b96560ddc5b18e9f01e62d9c45c8e3b10c93a7e1bb8b6301e63c12745c5330c7d29ee16487c286ef3a2c37d8a7b06ed3a2e74f8e8b015a02bc5ad88490ede21143f680af015649fc38986950df621641bb8b430ffe2d4c38c8ee70d6a2d1c2d68ef7167d3b9e05780ab24fe1c4c37d808b011e1b7c3068ee716553a2e74586faa503144c31f527f8cea1a3a93ec1e30de549ee1d0828d073549e60bf8410a4ef1f1c39f5109a212166293ac9e50b3149ce046808b011e197c32a8b4f0d722d2a938ccb715062992937c5ad1ded49b60bf8644a4d736b471752698cbe499a710c0af015a1f143e38e20a4cf131439e9265995629d44415263874a299a930c4df098a179c39e8a2d1401497e30586faa4bb0d1487b40f3968e1afc079525b93d626246545259815a02a411e8247165e0f6c3c5829ea06316d481891eaa4af3e2c134525589aa4082929c15b02b2031c09652518e8221341b6524f88b6493c0cf8c6ea49f01cc22d83bf06f60e64205840d042e067411a82890919493619c88408bcb213c2f25201873a48041cd524b858e1f02924c433086a01e2646c7b305ea32343f3517f99ce36b487585e70bde1fe442585b70b7245fa875cce71b5a43aa923c3d7217e38e45d15245864211ec04c8824a487158c0d78078a10f16ec8435241833a060a91fc8090d7a164291ec9e10c5a44f44528575037e02d40c4830d11f2240c632892f11a240e40b5834b13d5403e31a862d037e0634807523b945e25fc8a98740a3d31e1c733c25d0ec926ae3e88e6683d726ac24881eb00f126ae19b848e88af106c2108457135639322cac27d0dde1bcc2ca81911911466e53689b314e618bc31683f30f4a26d28ccc81d232f11a44575195966e006c00c801d14b1462e19c8848a2eb00bc0168744a2971ccc8a95147a2ea190a86acb2b0036007400c8a0689d30cf427450af898a3852009c01322953fd600991469fbf004c86a4fdd802642ba7dec0131fbd3d160098ff48127004c0494b0f80262c3a79fc0131fb9024600980908087004c021409580260252022c0130089391e0098f3e808f004c0234ac580262b126f9c0131e891f9e00987e69b0f004c7de4d83802637ca685c0131b05331e0098d0a9927004c6494c8f8026331a03cc01300f131f60098c8e8fbf004c3ef4ae18ac2133256cc6a711412b560d08180959306942494ac1835207f255ec69d0ddd2ae626384bf18f90b763ff876680671c6401a803306e60b72436c5ed0aee17aa019cce314d200ca16ed07318ca09fc16e8c8686e7091486d8752813b17ac723813c806b0894019c21f18fd00c61e3845b1ea9009e009804500860cf419f8a591d2227b200bc22106820db200ac4671a6d004e55c8017002a004c55e8a290efa392400b801500262af4514809d0efa0dcc42d8a0b004e232c5034027802a004c00b837310b6282c5648ad5006600c40fd8151004e21b44f74027804e00c401a8339052e0e5c24a486d802e00540098abd14521df470f409d90da22f404e4abd90a60dca04ec09d15c12aa62d689b181ba48b21b9c013002a005c52b89b110da009c5548ae1117222ec56c8ac910aa0f2c8f48373157a215c4f78a070b5a282c1d880dd245a2832554c017002a004c0128aa91592466c0134aa9804e119c0098015002e295c43688bf15b22b541e58d8707322b041cd49b190da009c00b80150026297c4d88ac915aa2aa452b88bf11762b6457083cb08ce48ec8ca88ae9553004c00b801514be2b544d88ac910da009c4298a29117a2b846ea86d3232a462a4d8c017002a004c012886d004e00c400b801500263ad450389b115520f1c6c3919714521dbc8cc846715c222e491e8a56a333005400b8013004e26c455483c7247600c401a8339052e096c6c38a2910da48fc52b88b915c246548cc523f802a005c009802713622aa41e380311b0e28a48cb876f1d6a281c91ec85b1196282a91dc02708ca48e6093839a9363005c0098015136228a400b8013002a00c40138eb5140e0edc77849b1802e004c00a8031004e3ad4503860b0796215c43b8a0b076226c291bc78b10ed3fae7f58ceea35b20548d65235902222ba919c04b215247cc28652318ffe1eea917c1d1025542164168712a0171e1c13b486d90da402c0138017002a004c1e583c7145242144f7522d8f0213146908acca457137c2da86970bcd48a636585fca44313dc30152138eea137c2628914a3cf012c90951918d5a22928c6c1270741449e21180d906e13a3635789c4958322bc45881d91d192ad655a826a813b009c2338dd5013a07641cd48db888e229204ec02708ce37541cc88af063e0272436d00b002e00540098ac10ede236c4368a289cab06043214ad188ce2a4255ac31f1ca92a962da922091b72b0455c900b002e005400989b111b62b2400a8013002e215c50584c523d227bc5528ad11466348c2e4865f15692b462628017002a004c8c649b1802a004c00b885714162ae41b98a0710aa2af426280dd15a2)) (q (ReplayFast.packedGroup 6 0x4a4c4568321101a4a562359268a5271a540ed846924d21b443668c1d252330ac325928f9c562fea946c5ad1e2e214427284e3132228f2945c1d9245d4a2623b927ea50f1b44942c81711594a0e42988b1242a1b4c934527f903222ba67cccf90ea13d0e7a18e2ea4e70c84411526790a649cc93f88ad064211ac9339268813b0cf42d6810901ba0e9c6548989131e345c49289b90b96192404e4c99993232a2763c7511d8e3a2293fc8530d86076c2349268a4e7214c45788b10d861b14934880f189d49a6033801b003a006452b525fa4be2a42933c80d189d497e033860b0d7e17f445685fb24b3075c665522f863e317290ec1270bf931760338c5c9fef019c3698ff7003600648ca804500860e828f4c15d08251e8645d87a080a30d4402851b18ee646c2034c77300d11bb61d886ec8217225c0854969917625a28aac35122a93a1619e8e84964f1e5c5934d038f96340a410c067033e01e240fc81f01362082881c5af2205115e211845680a309cc02851b18e32499a566c78115991bb63c086ec806b00b401a4ab9805a2ae28b6c03f22d9042e1a8810aa2ab225c0055073807a41ca8a8c7771ded346e19f8d1a9d0b0e9c742479f81461e7a840cacb210129a63ba8a68a057128c8154fdb8b1e3f6a73bc7211ced0a9e3ba82a6a1d7202c8f450cb90221db27eec3c723613e0e24e915088b30b6422c4505862e14126f4c5851bd13da606590ca9dff019c00d8019003a27c2776c8ad0f0a162c3b14ed5819648ba766c0670032007400d8ac49c432f444298bce9b3f2e7412f8c3e9ae7019c6cf4c5d80363f725b3cc0d18ae0d8460e4b63924e27f25adc3bf16af119c1cc4b53889a3fea5a7c69d09be141c87589c8968f0d9c2834b438d32193c3774b3f9e3618fa597c47107312cae0258d731d89179645d8882815f106c8f240ad81ba0e9c1b540a98d42271204fc4470719023e27a8c5c811b106c442408b8bca3a3a034c71924d1019e5ab80af013e2cac0548b6700d22d3c046808b011e38845b18ed516662d6c76680ad0f162d4c5978b3f194628cc69180670c2a183c5a1921d168d019e0578ed5013e2cac77683dd00cd3bb642a80ae9dab215c0574e2190a602ba5abc0af1c422d5a68cc3a5044e428c68a8f10842b085411a4b5f858e1ef2057cb5f01522d9c7768b5f015e2d8c0348f91169d33ee5398884815f02bc5af4cf59a2e28b47214b3784ae0e6254ec01f01f527fe5168d9322a90a1642d8e1f166502be0548cfb16cd027e67a809f0ede02b45ad409f81522d9c0348b4f153a2d4c0578cf516c63bbc5af8a3511d228ac63c8ce70e322d6c05689ff0f162cdc5978b3f0756496468c804b0eaa1fb42bc828505061364180821f013e3b541c84e2181522d9c7108b5a9bcf18f420640af9bce2d8c0578a9d16a601a45a788551dfd3c164008e9588c222ba6f3c859015f02bc67aca9d16a6214c5af8cf51a7502be5a18b5b153a2d4c38c80a916ce2d8c71080ad0ede3a5439e40ad81522d9c05780ad1bce211a77fcb5f1ddf22fc7374e458b5a45c2721cf830b912a7654e8b3e9c670cf41c74a9d953a2d6a572c10502812a760548b671d9a2d7c4038a9d015e02b44238787165e0edc4354a9d81522d9c3be8b5f1d9a2d6a04fcae5013e2a74082810118cd35fe01184f499d3119c6fc40a980d22d3c0548b5f117a390a49ac38f1afe0a0a07bc33d1ed102ae01080f6815324d40348b4f01562d4c4298b631176391432f888314e628bc4fb8b3f015a02a426285c910961d0c39e821b0ede1e0459783db054102ae5ab8e3300d22d3c046808b011e197c5ad80ab07460f5c1e583db07ba2ccc59b8b2f16560cf411392590eea3b146748e9c815701a45a788bb015a02ac24a8497088e1054767cee5114538ce38c8069169e02bc05687ed1c662d6c5b188bb108a211c3e2876f24d22cfa757c65f11053aa634e85ad0cbe3aa274ec7190ea5392e11d82189c8b2d6c3c28e9c9c77084c11a4e339d9e2d6a716c2a1053e084c11c4de9896213da5abc85316c524d642a8b4291cf3ab47f846fb8b6a1a9c7174377803e0602034c37700d22d0c37d86111c890dde0348b4306ee2d8c37d86110c262d7c5958b3f11722d9c5ad8e2d10d602bc0568de880d30ddc5b188e700d22d9c49a88b90df6185c5af493591ce1bec30b8e448d1f2294260c1c30bd50dfe3348886818f199c26085c880cf02ac054806702b6056406380fa80d301a45ad40f38c5a220c059c51300d71f143dd406991ce1bec30b8b5f06ee02bc056806900d602cc3b780f316a6201c3c388450fd22cbc91a886b08ce0eb459b40f3926a2cfc079837f0d1d24d61bb8b63015e02ac32492730e251a3e05680af108a1f1425bc5ad1c250dfe47386fb167e03cc26f80b30ede185c5af85ad015e02ac05487ed1dde3bcc3a88695147228fc3898d17137219242f6886b0b9603fc1d180cf02a102ce07988e70df6185c5af8b3f0b5a0ddc5b180af015a02ac42488470f8a1fb440388011dde2d4c5ab84df0eee3bcc3a88695147228fc3898d171abe291452d89b90c921a3c2e487ad0f5617b443585cb1116188426084b7041a0fac2b9851b0166392c1bf89dd1269239e4738f049bcf20046f348e78df638ec2d6837716c602bc05680ab11ce1c4c59f86951d5e2d9c5ad925f1092) (q (ReplayFast.packedGroup 6 0x190c0ae863f10a62ee4334866705f62cc45558a7f1abe266c8cd844706321ef43e2888525762e9420e88fb08c625ac5d1834513d6100438f82b2a577019c299852b02ee05fc03c8c8d0125466e5408db310ae21545d485ad0e16280c4568bbb07e62eb482586490c8618fc29592bb00ce466c248848f03f20ca403c52bb80ce068463e82b900f1466e2d683cb07ba2e8c7478b6aa097215c4298bb92096466c5d991e114fe357c44188870f8a10545da833125754786033885725062e9458b8ba307960e6418b8311091e12540d38c7ca337215c4298bb910aa2ea42d6871b0f8e28dc9538a7314da36cc68988a511421fbc5da8bb10f0a1d943b1826709aa2e8c1c385f087e70bec42b885317722cc442a8ba915e2195482592cf14da344c4d988a5114218b431785750a2605740df8c6507e62ecc3f7919b176a2ec45d2878523c2104a1f9c85510ae2ea44298bb90caa2aac57892830f762e943e283f302d240e495352cf90aa215c5d48853177219544418a3723de1f145d98415176a1ef418792bb90824986438848ea097215c4298bb9088e0c644528a7f1abe220c51b87c50f7a2eca501c8572576280c5dd86c30d8a22bc7a1c4691665280e34a92bb10ae280c5d8885317722ed442a8ba91e86412c93092cf25a22cca967c6950d6e4b3a968c85710aa2ea434a8a031762214c5dc86bb259f2eb432a92cb9c562e9a930c85706622ed2825c7190b5a211c422876f0f8a49845d34f438b5a164c5d384c509be1dcc7a14a03a5761a54385885510ae2ea42d6874725921e143b2876309aa162c50186bb166643ac1888b87108e164c5d384c50f02412a501c85710a62ee444b869510aa2ea42d685df16622bc45d686df0caa06cc0ed81d525962ecc5018a36a59719543cb8e0d14da220c8f787c5082a21043de840d05ce1412706cd1313662294450862d061a15d470652c990ae2ed2963c3cb07314aee34a870b10aa215c5d4885317721fb42c792c725922eec4508a7f1abe4b2c32a8bad0d764aec59952cd88160fac5d252cb946e2ecc3ff8bb4a593163c362881d16654b1e34a885717624b1c9648bbb25822ed28f4d1e917494b2642b8bb10e321fb438588a1150228ec3a884df174d4b1e3b98ba6a583163c362880f16651c2e42b870b174d4ad62d683cb07ba0f6c5d18b6b170e091c7478ee10ea51c2e385869510aa215c5d485ad0bbe214c5dc84c5256a4b049618bb1258e13542c584f50bce12c45008d17133635442e4884d0e36192443f865517662eb43e186bb0c8a0a8c599815d07fe0b145d252c790ae4b163b1878517694b0e26285ad0e3238bc6a88a00a583131434a85ad0fda4b045d887191ded4b062c792bb16661aec5d68655176a3a243ff89f9176632ac591c71b16454aee4058bb4a56b1c2c42b87810ee62e1c5d88bb521d64ad42c78b3303b6073c1ed8d44a56b215c5da877317621e045c390eb0ede21545d484c50d2a16b44298bb90ec613542c585e71666280435d8d17175a19542e4470b80ce215c4298bb910aa2ea495a8bbb176a2e9c67c92af17621e143b292bb0f022e1c92683db0672096443b88470c2e1c2c027849705420bdc11c52bb90ae21545d4885317724ad45dd8bb5174e4abc5d88cf90f0a1d8c26a84c50b5a177c95d8d171aa2172438d86490caa2ecc5d6863f257f14c495ec53309e94aee4e58a010a1a141c2f680490b2603fc4238339170e012c5b58dd18c2e0f746e852af898a16b438c84df0ee635445008a391c5e22643a84d51945a345c39e887b0b9133e642b885517522e9c262885317721fb46a892bd255e164c41a92bb17621c6426f877319f14aee42b885517522e9c262885317721ffc4058bb316661f1c0f9849510e60f741ed871116d62e1c3248781215233d44e552af80ce215c4298bb91aa221545d48ba7098a4abc437861710e62dac02792bb03e61c4c24884950c92105419c8e89170e27e44fb89cf14e6484c4458bb10f8e1ffc5d952bb974e4af43f68b33245e202c4028315053e2ec45d98ddf09be4aea95ec7ed1012200c5d88bb309be1dcc95dc7c71e314abe26287150e1a07cc3248e8913e6339c95d8b331012200c95752bb90162014957cbb11766137c3b98e769aa3215c4298bb910aa2ea419092bb1666074c232845f17462e941a28ba70fda215442b8ba90b5a13149578bb30ffe2ec438c8d50a55f215c4298bb910aa2ea438d897712f229244f98cd10b92144c32a92aea5771fb4404880317622ecc3e38ba72573131426f92b78ee63c6295ac857116222b45da92b38642215c40692b188d62cca957c64717593c265d28345174513ee033885710aa2ea45d585ad137213542f386950d3a1a5c5dd8bad176a22b44588807101a332c27d81d31e114ab62aa8536a5571a5c37752a98b5a4a9e8bb8882a54b089c5c54b0396062e22951c6470c7e068c0c052a180e61a4a94fc0cb03014a7603388b124b222b294dc77317ed3fd603380191fe925164a28c030caa308294ccc33181201a45fb4c818b62088464045a78b4e191c31f81a30ab61a4a2d3c57d0aa2169a949ce090c8e18fc0d1855f0d254a4612d8398a507019c16287e6a4cf214c9338c37188221546069125252622bc458858f101e1a549419269183a1b3c9485297879e104c10b826aa527214c61b8855181a) (ReplayFast.packedGroup 6 0xfcc45781db1e86215c18383f310aa2ea49698695176a3bb49658bb099f3215c18383f3176a1b443698b3309f7203c8cb43f390ae2ed418388ad256622c2183c4fb10ae2eec4298bb90f8e1c6c42a8ba9174e13141838bb10fde1dcc95b873d09aa137c5158cab1756333453a85fb19a2182c2898baf236a1792183c85710aa2ea45d384c5230a13ec5da885317721f1c38d878507e62ebc183870b175632543058b330bf621dc0f984d507b61c545c385930f023c2a183c857176a13ec5dd92e7175633e418352e790ae2ed43c28855175213148c284fb0f2e214c5dc8c950c162ccc2fe85fb03a2072c27887150e2216843248537146e191c5398bad13ee41121f9c857176a1e1442a8ba9174e13148c284fb1776214c5dc87c70e361e5c32f85e514e629d451789f714921cf43a18e890ba217243c0821b1756033c2d78b87192a2eb459992df25ce074432386430a26155466885370fda12c41f952e780ce17f430188730c1e13c4027804704b20a7296fc12302f603328c2c85717762ed44298bb90f8e1c6c42a8ba9230a2ebc32f88bb0bca29cc5178ba7098a01a439e8bb10f0243ac5c3518589f6215c5da885317721f1c42a8ba9230a1fb44058bb1174e4adc26a84df19ae2eaa8c2c85709f62eec4298bb90f8e21545d483071756182c2fd84d5230a2ec43f78ba7256f131495b518589aa215c5da885317721f1c38d885517521e148758765170e2e9c18884c50f0237b439e8593168f2d1c51944fb80ce215c5dd8bb50f2e214c96f91850fde2ec43c287650ec64b4427d809721d637ec18b831125ce2104423855d22e61c0c03c82f709254b9e2c588571776214c5dc8baf0dba1b6c45d84f10016282c4b08ba489f7215c8c287ef17624b7c5da87850ec6162c969885317721f1c42a8ba925ae2ccc5d785e514e629dc4fb84fb0d964b8e5d38ca717594616969869510ae214c5dc918525c64b5e42b8a0325ae2eac35e8b32a30b4b7c969869510ae214c5dc87c710aa2ea496c88bb175e280c5d58ba70d6a2eb42d791851c262ec28c2c85710aa2ea42628bb510a62ee43e3871b21d61e145c3876525a21e0418b91e923094b961338764a5bf4b4c34a885710a62ee43f692df25c72ebc970c8bb25b14b7e2c787ed25a61a5442b885317721f1c38d88551752280c96b8bab16661ad418a831b06422eb42d791e914da222c20a840b091e2e941e58ba3068a4b7622692db93d629fc45451e990aa215c5d485af25a61a544298bb90f8e1c6c5988aab15e226cc82091e922794b4e42b8853177221545d4865f25a54b667588a36a5af215c50186c117554b562898cd0a5a72ebc32a8a03175a1ad45d552d183b61d943b192c58b1635ca8dac85710a62ee442a8ba90c92195431f8bac87e7215c1f992c517610fce5d987ef115a2eea1f8c213236a08ea1a7c06702fe05dc0be85310a5614cc599807914160b0c95d87bd06423f94179840a841b0834159430790ae214c5dc8a030e1621545d485ad16622aac38d87c7069e2a0453f89b51abe29144418e5f0c92199c32a8669175a18fc28987af19a20c1c10683eb05ae39344b182b0869f019c42b885317721f1c38d8a03115a2eec3858855175216b45988af107e628dc9538a7514920d3c45088a319a21eb435786a70d62144c1828bad18ca18fc4b286770ce60fc41688078869f0d3c1f9c79725a2019c3248a0310ae21545d48853177219545d6863f0a26190c38d8797115a2eec38586e10b5a228c6688447148e29244da8a751cbe10541f28ba502fa05dc0bf840b07e62ccc2968523012a0aec03c52d190ae280c4568bbb1766177c4298bb910aa2ea43f78bb517621e143b1834f0c9219545d691290c7d4b3625884f4869f215c50188ad17761fbc5d88bb50f0a1d8c26a87f50fee1c2c4298bb910aa2ea42d68b3115e228dc5398db323e20d3c63251f18d6222940e185f0869f1c2c42b8853177228dc53989f70e361f1c42a8ba90b5a4a9c5558af1069e0d241a391f0869f215c42a8ba9140622b45dd8bb50fde2ec43c2885317721c6c38587c70b5a4a9c51b8a7313ee4b345178ba304ee2e1c968834f040a1cfc3c08ba6a5a3215442b8ba9016e39fa966c5ad15562bc41a6834b23e347c4466504b868a2e921f8c7ad114608341f882b087e7215c5d78bb510ae214c5dc8bb30f8e280c4568bbb10aa2ea41f9876f0f0a2e9c5d884c5191f137c534c7ef1e310fce033851310ae214c5dc8bb30f8e1c6c17d8a03115a2eec1f986af15e22cc43588c650d4e2eb43858855175216b4555904b0eca2ec43f7922719a2291c5248a2f136a29d44418e5f0c92199c334841507ca190c6438ba514d2102c0bb8b87191e4932825c85710a62ee45d987c7140622b45dd83f30d4e2eb404d885517520c5c188855d10821fa429b9173174e0bdc01084b108161d8c0c08bb10c86192425b43f38136215c50188ad17761c2c42a8ba90b5a0fcc5d6904b0c9218fc289919b17664b4496688a10fde2ed45d887850ec61d9425883110aba14da966c85710a62ee43e3871b150229fc4da8d5f148a397c3d7841505464b32968c85710a62ee42238d73114a29fc5228cd10fde2ed45d887850ec9466e42b8a03115a2eec385919b114a111c8f0519b8f2e215c42a8ba90b5a1c2c50188ad17760fcc5d6904b0c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197c34e8e2b0b5a2a0453f8a8513ee36cc6af8a271d1239fc2f38883110e2af4263819509ca1f4c884493f908e21042c987c51dba1bba102c857174e215c5d78a0317561c2c42a8ba90b5a0c1c5d98131176a37245dd8bb10e32214c5dc8b3115e213143b984df1b6a25047768b330366081495b84b70e7a1fec3338a3300b20d9c4f49210840b215c5d8885317720c1c5d98131176a37245dd8a03175621545d485ad0e16137c6da8773098a2cc45558af10f8a3b1c289893f040a19545d64ec790ae280c5d58bb109be21545d48773098a0c1c5d981310e321eec8da87ed1d8d24fe42b885317721f4c3e88bb1060e2ecc0988bb51b922eec42a8ba914062eac2d6870b1b6a1c645988aab15e2144c10286490cd2190c726834f11fe2e9422787fb1e9508162d687191d123c1c4f98ce71b5a25e449f87550ea217b4102830b017a319a776c85714062eac5d88307176604c45da8dc9177621545d488031c4a38ac25b86a70f8a3f345d64e258262215c1838bb310a62ee442a8ba90caa46d42988bac9283019c42b8bb110a62ee41838bb302622ed46e48bbb14062eac42a8ba90b5a1c2c26f8db516622aac57882fb100a466c35386b1175a016463288ff13be38943e187bd0f8a361c4a0867720aa2e92712c06710ae2eb41838bb3176a20145d88853177204c46e48bbb14062eac42a8ba90b5a1c2c26f8db516622aac57882c505722e944a087c50fa21f4c3dd8e4d0a56061403c494189be1dcc26285ad0e3212dc39e914f0cce28cc1a5834d0a3e2504466470b90ae0c1c5d98131176a37245dd885317721c2c45d8bae9407019c42b8307176604c45da8dc917762ec44298bb910aa2ea450188bb175e182c2fe85fb23c22e9c26a8de90f8a361c8da92b703f21fb438a87110f86167c41d81af1c4a37647764a0380ce215c5d88bb50262214c5dc885517522e9c2628773232e1f143e887d320ba2ebc8f0886f10e6183c5b5804f218a37a43018a03107e3efe2be8fbe9407215442b8ba90ee613141838bb302622ed46e48bbb0e322cc455587ed1406200c8f487b916661d4474e81b3024e07440eb84dd09b22e8c2098cb5174a47d4959ca7f18d9431642b8307176604c45da87190f761f043f68a031006298459991e90ea23a7426a823d0c060a7409390c5170d47a642b885317720c1c5d98a03176a200c59987ed10aa2ea432f81311b922eec5988aab15e228e451f8cb71a2e289c54185c90ba23cc445185af01b6111c8248bad23a22e928f0c85510ae2ea45d3905d175e214c5dc865f17621dcc2628307176604c45da87190bfa17ec26a8de90f761fb450188030ea22ccc51c81d11a2e191c2e485af1759417642b8bb1174e1dcc42a8ba9098a0c1c5d98131176a1c6430585fd0bf613546f487bb0fda280c4018751166628fc0e5836720ba1c528cbc85717622e9c3b988551752131438c813110a62ee4034873d175e32ac3058a750bf6220c6f491b4a0ab0d3c321504b889a0d141c94f7b90de1c32098c85702622ed2785c3cb07e504c642b81310b1e214c5dc83071766280c59981d5039e076c96b8baf0fda4b4c34a8801177622ec4508a7f1abe221c20a8493081a0ce467cc00b1749280e4028bb487e707640ed839a8263280c96b83f310ae04c45da87c519f23c2c5d2800b0f164932785c06710ae0c1c5d981310f8a1eec2c38a03166607541f985131e161ef44298bb925a61a5442a8ba9081a0afc20a888714da26cc21780790a5641545d64a0387e6215c1838bb302621f143de8bb519f20c3c1628ba51406002c3c5884094070fcc42b81310f8a3c2c67c8bbb0d2a0c1c5d98a031756478435a8a7f175a357c96743f390ae214c5dc8131176a1f14785830717661ef467c8bbb11762ebc96b830f221e210443884948263215c4298bb919f22eec9698307176621545d4813117563dec45d8baf176a4b5c35a8331175a2e9c8878e2507e6118c5d88ba30e321dcc670845d2095389642b8855175213144298bb9092a124c43883db07ba10544238b8716d6222c2c987811c49443e033870303f2361c4224f7b90ae214c5dc8cf917764b4c34a83071766220c5368d13114a111c7bd8baf23c24b5a7bdc85710a62ee467c8bbb0d2a4b4c4418a6d1a262294223813117560c1c5d9885517521b847bd85af175a1b1c3658b3325062e9458b800b1746401e12d8df89ef7215c4298bb925a6220c5368d1314ee289c53989f71ef50306060816a9ef7215c67c8bbb0d2a2284452830d25a62cc442a8ba915e21bbc79886f30b92150c0dd84c51ef504c642b8853177233e45dd92d30d2a2cc442a8ba915e216b45018baf117617945398a6d14ee27dc6d98d131a8e289c73f836114ca0014379910f038604c4186818f200d33e642b8cf9174d46162d685af17561b245d64f0b83b6215c1838bb30f761ef42c38eed86322cca67cc857259222bc1f98bb103b64b4c34a8307176621545d48e2b17561b243688bad16660c642d787bd0f8a384a1f9c78525a10c1e42b830707e64b4c34a8bb510a62ee43e3871b10aa2ea467c8bab1dda1fb4403858f101e22ac5d88b33039e3c2c445841509260ce42488b870eea4ad2785c85707e60c1c2c78bb5101e2ccc3678bad11561fb44298bb90f8e1c6c53a8a6d149247a415187ac9ddb215c67c8bab060e) (ReplayFast.packedGroup 6 0x2ed466092b0885338941028bbb1156269c2148bb4934f04c45db876f0ee24b445d8442980ce08145dd8e2508ce2e8c42c8ba9230a076c34a844710f22cc45558af108c211a45d28b33068a1b0c3668baf175a280c32587c50fae342c5d981850e3625e44da914f1456417c263873f05be269c2144e2590b22ea41028bbb02622edc45888af0d2a163c8c287ed176a203c400880716663a8c5d886d31c4a2eaa724ce4907313f361028bbb11624b044574a03840a2eec0988bb708ce11ac2348b33101a33042c08845107e0ce43b78a029e8711ac7a14f4b91621c2e37f8492840b04c45db88b9117a2ee45da8baf040a2ec418383a3026234ec5db430780ce0c1c0988bb7040a2ec43b8870b0d2a3d2c44a87c50fae342c5d981f90fde125c2488339088e2e1c4548a81145e28ec6718e9d04ea21aa7a5c0671be61bfc776c337092d1c2e183870b00ce342c44681f90e2620ec24b470b80ce0c1c0988bb7040a2ec438c88591752225433a8df3175a0cdc2d784970e16123c3838709069e1fb466585fb17561a9c712d151174d0c1e0338131176e08145d887710e3221645d48b3115562bc42188891111e331c5d285390b420c1c0fd81f308fe122c2448b6b108a1fb47128eed17460e6411e922f1d3a162451c85650c7e28b468b84b5175a1cf43a084cf0b5e0b8424c89eb0b9217341a5834d032e31fa776c131176e3b1e3b88b469c4b04c45db858f245e0e645d18b47875e21aa183c067198e1684447889102622edc1028bb10ee21c4c18388450b1e392424a870b06422cca183c067198e16844488713111e04c45db8bb10ee20cc419c848714060fcc599858f0f2607aa102c06702622edc102880b10122ccc0f98307066e0ce441788351be62e1c44a87130efe121c1f98a03a00621aa183c20510162024599870b060e2e9a385c06703e6125c24a8891198e076c7e0430782622edc3be8e48840b019c0988bb7040a1dbc183888f1a1620e41f7c1f91c350c1e0338131176e21645d48205174e1314183834f0f0e2c1c3b78845112a0cc4218847d198e122c24385390e261c5c1f78d2313721c2c5018bab0c3a16b4890815094071af43608b328e171a5407f85f521662eaa1f7c695174a13140988bb7170e2cc45788a3310d6400c1db83f307360e641328b6b166603fc2fa81171fb62eac04a8bb30b5a17ac24c871b140226dc6728d17069a00d474481970b990d3e033888d201237ca183c0670ede20dc2d0883d198e22543848e1a840b019c42c8ba902622edc3b184d503d61f144478d0b111a07e43eb8bb30e3608142c98ba7098a1df45a38e34840b04c45db88470e260ce49688b8709221dfc72441eb80ce210441f83370b4237cc66388948263215c42a885317522ee41838bb302622ed46e48bbb040a1ffc3c290210eca135411e81eb11761c2c5d78bab0c1617f443b8ba701fe0e8c1ee839507b613145b58ba3170e1e04025850d1396272463c838f109a213c6a841ed824602420f5c857176a08143c2830717661ffc3b28853177221545d4834f107e211c3e2831103d62ccc64a8e2517562e9c44184c514e627dc74441eb80ce215c5da8307176608143ff8785069e20fc6c387db03d61d9481081311b922eec0f68bad02e2191c321801309621edc33b81ad08222ebc5d2869d17564b7c0488259001507b6353869917562ebc30581ed0e290d3e0338857176a08143c2830717661ffc3b290210262214c5dc8855175215fc1a787c50fb6361c1f791b519aa220c18b850514e62ccc0b789f70c8e4b8a1f7c06710ae0c1c5d98bb50fb2361c1028785204215fc09884b10a6a0fbc321817102ea2ccc6fd8a0a87df019c42b8bb5060e2ecc6c382050f0a40842bf86771db50d3e0338857176a08143c28307176640842bf87ff0eca04c43dd87bd108212c42a88317042e0b9c28285351666024403c834f0c86004c0d6840d07cb075c06641eb90ae2ed41028785060e2ecc3ff83e5175632541f7860b221a019c42b885317722ed41838bb3026237245dd82050ffe1e141f28bab07de182c5d788551752197c763887314062e9c26287c50fb6361c3ec888314e627dc2e485af114a2eb42238171002607aa763ca7f150a357c51388830dde36f63e28593107d0fbe0338a0310ae0f945d5885517522ed41838bb3040a1ffc5d384c50f0a408427884d50eca04c46e48bbb0bfa0474093812303ae2dac5d18e471e8a09645d28b87162e1e0402583ee9407081442b8bb50f0a0f945d58c95060e2ecc3ff8765047a04c46e48bbb1ae62ccc875928304ce2e945d18b1700161134540860b131621dc1d18ffa87cb215c1838bb302622ed42ef82050f0a40841f291b51c4a4b321f2c857060e2ecc0988bb51b922eec4298bb9040a1e1481084d510aa2ea42d685e71b662a044528447114228046af8d170ffe2cc45558af107ca46aa102c85710a62ee41838bb302622ed46e48bbb16622aac42a8ba915e22ec45018bab0e16081432f869d1c5625040028a651d1a1fec7638a23157a0a9402c89e90b321f442a28dbd11053b1e42b8a0317560c1c5d98131176a37245dd820510a62ee442a8ba915562cc45d8870b128229943f68005088e1a7432f85ad0e322bc468b8d5f13d60f967448e7f1106221c25f923d0f8a10541f28bad0f762e941a7840c9283)) (q (ReplayFast.packedGroup 6 0x30bc34e8c14a7e3314460c869d18654fbe6288c3d1da6311282bd05718794fb662888bb18654fae60f8c392436303a9f3c02327ce148c26653e998361a7461a53e7a7be216423084b5249618fc35b8c4f088e4f4c34a876f16364f966288c450e364f8e45293e192ba1cf29efc023099d4f7632f8c32a7b74f4c83553d99c1218fa9ebc6cd0c7e4f562c488aca7a73f1462753d187460ea41ce9194a79f32d41c553cd8abe12ca9e5c0790a563cfa9e4c7bd0fb2361c9249196a78f0744065812ca78b310432a8c22a787137c2d6850706ce26da9e0c07500ee1112224c449089631929dfc3d306f54ef65228a389b230ed46c853bb848a1fcc3a953b98d821af49b3c01b26cd4ede19693b388c612529d7c3390f0e0a7a2d5c89500ee214c62a8bfd098a1df442d8bbb05a219245928adf16ca164c2d185ab0b0616042bf857d0f76312c9d989cb0a0e4edc43593af18854ede3be886b266a137c1da8bd3183e2e149dac11f0c054ece38d93b1898a28b468b8e571903339486485d1190217229d7c89507464ec49d78ba0a763214c62a83b310b62eea9d7c55b06721e1c24b8fcf0e12168a9d6cc9308821a0433a8a6308b605f42478493079207f2045ca011312022a9d5d1471e3619129d4c803100a3fd29d3ce890b9216bc60853a5869a25e29d1c811116d048e0918602a74308cc1bd539f862e1f0a812c16520494e7618e8268a7371b4c3688c5ca423099c1d092110bf23f8a9c4c3970ed94d4e6d388b1115a4e2423b8479100e4d4c9ccc01900494e5e20d808d22720fea9cac11f27270f241cf539199561d029c7c80f115d4e360278296a717096c1d0538988ee11e400e53878f0e00929c2d3550ed94e0e08d839ea70314cc3dd537f89e2011a9bec12726714dee00e8024a4234dec1d0921126724ddc021537b88f246327a4c4f31e9211b42378ecca6f348bc3b44cf1824e33c29b0c4f308ca118c9b0537789e21db29bac3c71ab54dce22d840ca6e3097c1e3936f8f0e4daa9b6ccc711294dae92c8f52a6d30c4c42253678032007450e536588ca35cc1df846326c73fd41ce536180364d529afc81510263fd29aec593108d25364a688f6a6b7201c45953598a664b3a9abc3c11ea94d5627884f30032011a9a9c2650036206c7ba5351803a006400d8a5ea69f00649a6c01b00494d2e1338fdf0c054d26406922ea68f14842c8855909654d1621e81fca687158c03c51f38a1a47cc2885341902e22da99fc3c125214cf66af8f84a67715fc27a5339903620747fa529f8d764a7a99bc3d903f605526d1cda30de9109e6508ec51d0a197c330865d0452109a99ac7711b394cce2d68f16a6630c4419d51db87b6123c2488333035201e2888c7f723b515162a29110a65f0f24495532d8f0e462a995c46b115d4ca645e9154a2a31fbc3909150887710f421d8078a64f190c31f81770a5601e2992ca710a093d7621b8f5c92fb192c262897d25554c8e12f8ce8a643345454c531f83e211e408d81dca63b10041fe834b069a107c20e8c7e9da71fbc7698e6aa09f1d948278768a6370b0c00d5319903a22ba98bc42f085a01e221cc439086e01e298ac51519112cee38d8e5f0f8e2cea989c45b07314c46401880500314c3e3b8877f172d4c363bf8b9e991b30d43258c2880cf019c646524380ce490a009c0670025425e03390969fbf019c7ef4fbd80ce3ef27a2c0671e893cfe0338f3e8037019c00d401980ce006200ec06700393d260338f489be7019c6f947e780ce1f9a6c3c0671b0d360e0338d829a17019c6854df580ce37d2663c067198d324e0338c9299bf019c66f404f80ce013a665c067199501e6033807898fb019c63e47df80ce1f7a8eac2e323a94c2e2d885b319694c26033840b081a0afc0bb8078a60f019c62e8019003a006c0238766a60b019c33e867900f14c0e47b815f120549de38d9276a6030bcc11c52ff879a41b2252c067003a1292790c0670d9a1b3c79052fd8f8e46c297dc8af245e0e8297ccce718f24b04426838ea5ef2f1c1238c2ea5eb1c4438a855b0b4949260339248a5e70bdc17a837aa5e3197c51b52ef80ce1f7c3de52ed80ce01e464985270c7d4bae45d8eae8def019c00e86f6a4b3019c1ce876924b21d92974c5890c8e343431f92e7834647827e2cc4d117e30ca4d1c1db1f890b6e1d282470eea1c641138741145628d46738c7911d2261474e875507160e3c1b9827f06d20db42bc81c305b6065447f89a2a5c70c7c13452df80ce1a0c3438078a5af3ae474e52d38cf21912967c7c10f760c6c16452cb80ce006c00c801d13d94b06123877b0ea948de1ed92369dc33b842f752b58b0a12c429a52b1804614bc165529f80ce14ac03c923f8cee05c4321523d8f121d92908c125074147a640e88b6a3c3074494f51bd89e6167c91f51b58e3238d28cdc6551105286638d8e5f0f8e28dc3fb873f1356066416f88dd190e286463286a30d5a19aa8cbc177082146163f78bb2a2432b842ee510d875e2e8a884c1db03a6190a862c131176e081482ed05d10c9370e2d68dc2a0bb04c45db90558efa2e9a7e6c3391fa1389662c8864929f08ac46c894e940707ec38a49a792c63932214c6330c5a07048de420582622edc1028bbb08522ee445f8bb5175e3f342358469233a2cca214c2051776389421488ad0642) (ReplayFast.packedGroup 6 0x2cfe0d181d303012bae5758b3f20e23f6a884d0710f753f6e3e084090c8929be537801895d72cfc9ef8aeb10b2523c9ef8b3f15d64424a49885d10aa175c86291c3292e3f6c00c51c388f618fc2988d73259600647fa926926ce12941ce88b9078e470c8aa5497a7be2cfc8849495a0e219140c08073259d524ea4793df167e2bac8848c731ae600647fa885d10aa431425293d1133152467c8914ca91f50f459f4aeb9c1250c4a468aeb1fb618fa575ce0915d5523619087baa9173ae491353d599624f5431f547d8032161c9364a5f943a297452f8a11141a51f44f8548998aa50cc433540d97ea2e6461d8c17281a2df2a43c6030bf6183c7b45485917231246068c1d18822feca3ec5ad22a151cea0d86b726ce007400c947324d151ee4128ecca8f317f4a3c85faa89f44d4744540f97ca2edc19f83faa81b137c48a400180022a8a9f1d41d17b23a3c5b753d9976a042c5f152f980162fa259fd3df088e1dbc97c9109167e4eac0bf885927aa18fc22e846110aa1a5425a93d90d6e4d9c00e93e2a7b31a549ec53e58fde22a29ecc4b5281d4f5678d84af01292cfe97c885925f244249ef844727aa50349ec847b167e215434a9443096a1dbc627944f27c94f66884846328fa4f64a3d53f78f124fdaa3dd47d0d2a111c25a885528f5520e9528ba4a8f71dbca0754378c0a51eaa06d2f910aa50328c2d1851761503697c910927aa521423d809b06420c7459f943706261ad44228559290e133401087030b261a543b7940ca8b7311c6298bf9183630fc647c7c7191d50ce5e983a917755036884847b0626111c25a885d275605740c081a1092e0e8ca069433290621ac6295433a866516aa43d4530ed95216a1b93d525f244249ef8447096a1dbc231885528fa1a5435b9367003a00649f1d269094a284445c871b0f8e4f8aa41c8b927f62f945db8a2b067e1dac67f547f98ae307c5fe8e7518863c6626f8f18a86f4f5497c8447096a51f4a3f88550ede506ca1b54818d8e007400c8e46a8ff1a543b78785281f506ca0188a5150228bca07547da0e218faa3dc5fd0bf63fd4a3cc12509da011aa3bc71b17c151d65f180af176951ae3808844967f026c59f5453895a13d2a22c0cb02554fee45c93faa86728cc1b3886b17f2306c8268c3ea81731243f78c40a7ab4be49ef8447096a1dbc9d5815d03a64f5436688ab0d724f9ca05801d00324b2c9348a110f8e1c6c39e8a2b0ed62174862802719fd502e223831308ee211442a815d27a621745da8f2917c6313c58d9396a7cf15642d153d58c7e4f5478d52f99c124f9c20292f8a7b31adca384b0f9c8e2c3a202c40511294be6a1993e71c1250c4a2993df088e12d43b7846128d64be49ec869508b6133c00e86b70b1e5104a2291dd8f12477297cd3e7286651ac23083e31c1250c4a2b8447096a1dbc3c58785099e2c1c00e86450c7e1b1c35b858f0d2a2114242845b10ae502c9e38f3d05b6054497c941715022294a36c8bb28da300aa35c4611c1250c4223876f27b251ac00e84cea8e722e45145471803a4e62a19c45d27cd5036a198867281951666288c4d117a30ca9f3ce09286251649f34aeb8c8a007400c8aeb09a151be19f84df266551b645d8bf1185e4b0c609546b8d2a1adca0193fd114a29fc6af88651816311c62992f1186951a604b9467a8b21912a32c00b10ca2f92a17c0c9285d50aea20942aa8c733fc4d08850a8c31dbc9ed545f96362212a15c857285551766078bfd18ae310c73a80691871513ea278c4ca8b733cc62b5459899e134c0108aeaa8af156426954558ab22112a29c4ad099d5066517873c846308c417c53dfa8324f7c8849446a8334f7c8849419003551466268c4f289f22e4628544d8be613d2a0cd43d2832025c18e83190432007c18993ab030206840ce807310ba08ec1498496a8970b0410c544988e611d400d5419a8324f7c704863f03b6511e22e801aa88b3a8c62888a5150228bc39e94439636313a202c4050c8951069f68c4ea87f315c6078e751c2950f6190943b86321ef2a1cc99b19fd506601184d11c1201d4a0c543790ca50d6a038c54a86728ac68988a510ce3152a0cd4192863076c0e98640a833007ca0c542f833e0602a16cc4f27da50ae0058be2a853002c5f3541ba7fa3154a0d8c56a7bf02649ef8023003e133403a8181228d509e60f8c431cda2ff2a12cbaf11762eeaa11c33f19fd06960ab8159034a03eaa10c7210ea5507e60485ad18314bde97b8b94a83b2f642d68bd6a83722fc61c5419830219129f3ce090c894f7e9ef885527cd4be65fe8ba11896315c60f8c4317a62e1426f8b27048e04241d592f91455505e51794159d46504e3a08b2728232ecc1138b98a7cf4f7c42c93e70b0e1dbc23086b728064ff434a8447114a2a0451788590ede12d4925940327fa503e432940d988e2c8c629540b890221129fed40b27fa314aa05c8b9117a30da9f3d3e7228e05dc31f85230b1215f4a04d00900f1501e6238c3f18a6489c4ae8b26a80b3a8ca028865205f40bc623540591462a045178740a80730e462a8f9118ad50064328c3ea7ff219462a53fd917630d29fdcb27188d4f9e9f3885527bd4fe61238ed2a7ef313c534cb1b18a230f46228c1920ae29a216dcb2116c231045cf8bd117720cf416d53f598ae307434e8c36a7e7))) (q (q (ReplayFast.packedGroup 6 0xb1c00d93ab82fa104a704c78729cd176e1488037235a4eac012817f24da51f470481d90bb603329d5ccb100490a462678859006e0a44a6d90710f4e1dbcab68787099e49b45758d652756133403b823b2af61adc404941b0d8e162c83887a724da2c1cac18e7b047a3e2c2eb85db025a55fc0ab848902a555feabf8865179d55fe4328c1b176e2e745fc8b81067a089cabec3a50096042449a53ab9452282c04989ef0766219c42c9472852300dc57584cf275605f40bf957d004a1e54a6d95810d2a09643b7885928a2500c6279583003655ec160829108160c8c20a87ed2afd560e2c5858f0ed9560634a82590d6e006cabd82c10522102c19184150fda2164a288c4f18a255fe758945eaafb442436486cd28a6009400d881d2a0955eea258263003555e615d8218aaef0cf45e6428b85160c8aa6cd4d9173d55d67dc93d2aae7024c04a809128f555c652287acaadf0b1c209556d90ba133aab5d45f189d55a632f8c06aacf2c9c6318e5ea897512c00d55658f7652544135537aa6e04aa36cc09b0db1558e1338398aac32e1c7618ba2aabf106c70e4037806e557642a84ceaab731d4602550daa1a3072aaccc0927bb4f746274c7598ea31025a7cc3517f22d3c60d555782363fd2aaac6b50c7d554e084813aaaa316b487b542797d2312c6218ba117a640a41a282470e42509c4bb554f907a1252aa6d40110ca311caa5cbf91816306c3f7872124dd55266248c171862486c6034a5f8036006452f554798ba3fd41cf526b9886303c5fe8c1f2052173493589f2aa8b0ea45da5543a8a24f62aa0c1f923c2190aa9fc0cb0085509e65b9426aa7b2f9c5ee865f17ad54de0ec9536aa774fa462a553983a2180aa9bc1d10c8140a68148c0eaa6b1aec32194d1039220c4389520b8a62482aa99c2b92a630ca417c552f8086011469b552d97ba1a745ec552b85de1112a94c3c70032096c7ee832d022e4e32a93c5310d6e18fa78dc6430c8a1b3478d5525837e05b2a91cc2f1a522fc2a90cc151d1e2deaa8fcc1916fe2f3482b8e52aa3b0ffc1fd83050565546e0b88078aa332f64a8687a89f5f06847d75517977e38bc5e4504d977e41345e45515917e49a2a89c4df0e4254461a28f16aa17542c5eb4ac983562b22a87c72d16995436609865f17fd542e20d8ba8aa13123c24983d91edd25364a6822aaa0f0d145e755059d9a3f8c56255038b5a3a3a9f1d3e317794e2ea80886a806f4e2c01b4c758cbe30ba01bcc75006e1e32a4ac7bb06361f0201bc037292954061d483b516d953fe6898c5129fb2f3458b8be2a9f72f345da83a906d5533e60e8c0d177235d45c154c787461252969c2b90f7913460bd8090806f3e6c01b9071099a536c3dd92d300ea20540ea94d2806f3e6c01b84d11c1201dc3e087a726364b3aa4acc7515d65252a22d445299d53163b7906aa92b52543b794c4a92b531c3b794952211511612d839907420f34a2254f9903a09743b65109916e442431f54f7865a123aa7ac5ad229d525635c93daa213162478d4c75a98e31d483887a698eb31d488488052622200c00d9494a213442463a54f3a836002aa78c3b319d953be20d83fea9db4c6c3de54d182e205eca688078a86b18fca1a8644a9cf41c49188792a9a342d404854cd983a31047178bfa9e133ca4784426187360e6402182611fe951962268bc0a86b0754a174c7598ea4e2e42c84cea3a70e8c4334c75a3a6536ca3286b50d6e1aeca68869515d612d43b784cd099e01d42ac938b29ce1e1c75194cd286a0ce442287ed29da22e49fd8bf9187e306c63a8a2aa9db2fec6208c1d29be34a4a74ceb911515336a3f93670fda5332a73c6b70d761a543b7879329ce53a4a75801b28e553ae40594d4a9d353a44aecbe5188e314c5e787c7162e257458f54e990ce217480154e798aa2e845e983ad10d54e2e35b8f1b0d76539c3c9864523c24e2ca6954e78c8a4784a6994e584ce0e82a32d4db23a62baca0d84b50ede41c426684cf280601d496991e103aa51943c394e30d8e534c9c5943590ca50d2a71c86528b5537e5f3844d17a12c8ea6f844d1645538662a8bd3168e2e12591cb2317c1537e5e58fed163d53763028d8aa8cb1dbc42e9464a9b741c4266855f0c7d50d65f28bcf089a50d2a6cc2271771535e40794d586622112a48c6cd0d9e5242a69c019030153463388036a99f31747fa83a0a3a72bac6b29071099a133c3c980750ab2157c9698c7123a6060400c880f299b0cbc42254cb987a1fbc62254c98d6e1642a63c55f0bb21342189c31906260be2a62d45120d5530e15f87c0a9833fbc435548180365202a5fcc1d17722f4407b8b82a97b50f415f87bd0f8214c441354bb83ae3fd2a5ccbe50f522eda59fc0210a662cfaa5bc67700f152d660685ad1839529e60394a7181d52ce6058be5188e306c61f8bb70b5a3a24390833f226952c65dd94af9c3e2e82a56c8b92957310c5c28bbb1b222ff2a54ca6d1a2621944518c54a94f489c60254978132525aa52c10916dd528e19088aca9432ed4a4fc7a917c5527634e8ee2a937205c9a7548fa87a11ea575caeb0bb2523aa4cc23308760dea9b4c32126d15196a0d9464a92f026c23d5491a4d23c8400e94909fb7510c7ed54938b5a3c1aa47caeb27bf157c2694b3f967e191a8e1d41914e53f6e6af8883189d) (ReplayFast.packedGroup 6 0x505e42a94570d2a0084437887102621c5c96381fb082a2c2c495940d981230645e68e8516fd500e5179403163e2ecaa01cb1f21462e62963c40b061e123a554cbf51732305c5d98c0715522df2930d3172a6201e2647c3310925219e01b84af10ce0084a3384d300ea397432248678526214c647829328ce00dc25790530f4e5034a0187850d2a2bac25a876f10ce303c6258c5717fa30e46218cf30f8e197c9618cab183e29d4363888b003a1054198926090cf0a4c3c580370046519c42b8c8f28ae12bc3d3940d20a60f8ca01878515d612d43b792c70d8e00741988871108a48bc1cc8866a58f0f8c34a86dd013609aca3692c6991f500c1498785006e12bc82994670f4e5034a2e878b0046515c75183e30d2a2bac25a876f10ae323c363801d066221c442287ed245e0e6416d88a1150228bca094c8fa8ba0f8c34a86dd013609ac64792c7a58e0b6a647cea3282e29cc54088a1191e504c5198d232a921fbc9788c2ea8cf2154149540d8d9a3cd400e54038526214c01b8293280612bc35d885528cd500e01b84af0d761adc00e94950d6a2bac1498fb90f0a1e2c01084b50ede500c42a870307c61a5419881fb10ae211458587ed245e51fc1d08ea305b6505c54088a92a96504c6478a2b1466339c6d68367281a550c4279484991f323c603554b9d46504c5158a3319ce25e41b3940d191e16b4aa1cb91182a3adc5e154c5874a0cf45335485a1660e1ca8b540390aa515c4378716852700dc25782930c7d4f9eaa18c5092bb0ce41e3848c852700dc25780210526257432287a715aa2252990d485188e552c61f495d92ba538c1498037095e008457586450f4e397456a9589033a562ca0d51d3981616b460d4e51875a2f024aec76f12ba41aa6b4cbc11ca22dca4aec95d0d721b349f38037095e1e9ca6b801c92bb53145758037052612bc8298645004239740ce87a715aa12d434a958b09220e8c3b78d690f0e500c8e98be518a6311c5ce895d0f8e0efc58f9321176d562e35b8493066200726b4cd690f2551ce196848d051b0a341915109862e0c6c3b645599752089c5c74293852610c444a8293806e12bc829864502ee1e9c0118aeb2212538cac4941b28e60cc414994eb0ab21c0c98b849285275624a0d86b5004651cca7183310d2a12d43b7829328ae21143f6947f290a516a265d31708150a4e011958928e6538c1988aeb09961e4c03c93172b160a4c2475589a9c61b3435c9588ab1751cc98b9530a21300dc25787a7095a4424366801d2b161e34a7c8794ab1700dc25791090d721e9c3669589803a4f9ca6b51098ede4424835556d885a54c615b9530aad7096c1914c8f981a2ffc5f58c8f1809539e2d68e2e85170adc14582f8a803089c5ce5109806e12bc829864502ee1e9c57594010856102ca73830f2211539e01194e705955006a008787006e12bc32287a702ee2bacab6956b003a202cac4855929a95626a008037095e1e9c32281770f0e2bac98b956caad75154177956aaadb008c11b956b29ce0cac88482f8a9cf55b400e5401806e12bc32287a720a605dc57584b50ede1e4ca739401003955b6a2a82e70815539ea73945509960cd403c556b80f2132c42f555d856e102aa2ac5810b1e2112a00c32f221250042055109856e0c6ca2a8078a0a71e9c9059495003938265da8c19181255645e68ca116fd379e196958690cf0b6c4338d8d2829219e45d8c3125ee39ac6174291a0a6532c4508a7f1abe55aa01bd55d006e2bac14888671bce382488454e3a8a21ae49e95109912a55d4a284de795d600dc14888671bce382684a8553262d379e7bc88951bce32c45148a5711721e3c50e4de79ef2379c93687a71452295c04988bf28e61ae4529486790ce2bac01b8291221238229ead24b0c7a55ba884d0950aa6425431e8413057e10bc03c4867852200dcab68aeb0ede3de4266855324da28a450585db10cd425632284070f8138261488037264e0afc575957e8f1f200445b4291806e553401b8e09212a19140bb87a70d2a538c3c7829122124f540ff956d15d612d43b7941b0d6e1ad400d82c10662102c21680790ab221143f6922f1c9609cca3f945b11722b6c5908c41183a2fec5dc8c4922a23b5c26f85b90b6e28fc466836711de14346c8804cab0f095419154e3a9c6553401b5585972e1fbc5cc54e3806e382484a87a7052244249ea8aeb096a1dbcac2840b0582006c36386b729c6500aac2c291096a1dbca00c41510ca5242829cc4b2ace315a704c03727aa2bac704478fa21200dc3c7954d28a11e3e148878f221200dc9ea956d15d61dbc7048695212a1e9cac2958710b2102c7c58c0914c2512c3638c511bf22f344329401176e311c60d833d0b5a414aac3c03715d60a449ea91091c1242543b787a70862561634a84b5189e5614a2f841508160b0400d86b727b556165398a6d145e344c6799581a9962282704ce09057655fe216840aa21355fc01b8f1b02fa4f5457591090d9a4e3c00d510995d64422abfc2910f195246623956718a54f5601b956d15d61dbc9ea909524da1e9c5148a0b0126176ca4888672a9a51caa48c03727aa425493680930ede1ae4a48954d88622252a73c6950d8e1adcaa694029c1318fc321855302ee01e22edc043008a0e8c1d4839f14b10a4601b8aeb05223e6c8d68e090bb6)) (q (ReplayFast.packedGroup 6 0x2d445888a1917e55976aaa8de90bf5596e21d9642acb332c403b843304660be415d82b72cb1279647789e5009a47cab2cc6430c7e05f4ac680950a6d595e441808d2a795956a5b96538e260674321523fa47e593a49ec84f0b66464c10082031d3a227c3fd840107f223e40c5893caca34524726564fa4325936b26801aa6b3008c9ac564d900a53b2b25c3d3143e590c1bd964501f13a1e29984b31d0e3cfaa9acbdd0f522eba537c07300ee19c44e88e8b2a6a29bc0c056498c8618fc8f0959a94df4c449698a6eac8f08b415e82f8aa6708cc19a807300ee0f4c21d963f2c8654cc1bd8a6f01f159160f9870926222112b21c3d92c8307ec24b563f83e6287a8dacc4117f646d4606563d8a56492a1f2d5af07ca0062b1dc53324325674a64563982ee191ab1bd6352b49580e2d09602ac6b10cc19a82bf2c6708cc17c563182ee190ab17c1b90de9418e61f8c470fde2d7456b906311423ae4a98562d948e33429c0cf45270228a2b15c17f2b5e353c20986cb058a0062b14c1bb0de9586698b96191149589e9258f790a564c5a9f7d62127dd58963fc84e50ea1588ea4681d309490ff615387d307f9588622e845f0949587e237846d09493abe3e895fd07fb318c757420d945a266c15388fb190e25ac63281c107fa08341fd561da60a4c9a118c2bd0461586e98b9308ac33111c984561780321bdab0ac6f30dde06ec47f89e30b32131c2a3873cac27002c5ee5611938a4124452560fa1d24122b06d3171f25439e33490e6a813361ca04560b900a0cc422e910f09253d767ae8c92ac131f6401b9602848b09143fd8e9cac0f492498456058a9a1cf2b01c7d90a5619cc2b25601807e00f43aa55ff99264c9a764c52b0ac90dfe211837e85d31dbc25a8ec9006d08561748214abfb131c3e8873cabf715cc8e552d990b62e7a831c8a114fe29146af8a81145e4b6493b8b271cbe33442a482df033215c483191caabf30efc1cc50838ff2420aafbc45b081557d61139276a50329146af8a37250233420a0c0ff028157ce9b2839aabe3168403c55ef97be1fbc5f055ed8a261eaaaf5ca49150557a608b8042abcf2d1458286b2abcb2f341d68b9aabc72e9c1d48bbeabc32ea41d48bc0a9631dbca5855dfa83622e4a5b86b514ae57760ba8642abab01644f495d49df7267454083f911460a8c77d55db97a2537c65255d988360cfc1fc55d787660edc5b555d58a1a143c2a1859aaba708f41cc55d18d6222a2ae7c53900f13d662238f58ab9b275c04355cb97160eb45de4ae79e1230fc6238b9d176e2f3c5f283a51d6e091c2268ae6ab934c5c9b9553787420e641e49536ab8f10b4176840aab8b4c1432155c397f657065f5865f17e151f6a3e8cb0ab7f1b3466055bd97f6137c60e55bb901a2112adcd43d03b61292adbc53309661eec2c69564ab6b492c16382190a621ef418f88269b5336a445155b38c8618fc0bb852700f14a063249280ab630e8c1cc55af82fe32c48ae840d0c8e4c14a5b81af0aaa1a4aad6c17d2b574574ad55579885a3e2cabc55ab80261032252c019094956a67458a56ab4f16b474d55a5a96e4c9aad1d43d1f2552de33994b6ab431834501559fa4325674acb817d0c8e37a42fd8603023a187aaced43d2b31566e6f48602ab3320149415597803a3fd4910539388b64e4a647c45d191d56562108886ab271fec47f496f91fe25bc19355918fde3bcaac7d41b10c95636296801ca54301dc950558b97fa36445c255899b222e0a595c3a5067a091c59555698c1a44c29ffc76f27fd552e0bf8c6eaa93167c80455438c8e05fc15d82b7008e13b4a645531987e39dc62354e3846610ec17c54c9803a05f432354918d3a2ffa89fd13f00f152165c88c15182e2f0c1239420a8ff1c242495469971e091c5e054678b3e5322a15c7191a51504619b8c8305d654229f7d317057e3de411b8337262e0be28ddcb9b187a2f3412393eea0d74c5c2074ee19dae137c7704f1ba8223c1a72ec6cd0d9e4c6400e4cc3998e124c8dd848e852710dc6614037806e157c14984d294d3538c83544af976e314c5f2841b29210a4e2ec8036852318e48ae9304806f00dc257829310a60a4431f4867895a2ee2148c037095e414c14980210522219c78d8e5d00ea215426948678522219c01b84af20a60a4c534885528d1505e751941894d312d43b78aeb27ee313ca15878914d14fde36386cb00393a5e2c7882495d71adc35d801c8523219c01b84af20a60a4c57584b50ede19143d394170522510445786cd0d921fb400e9319062a510c75188550f2254244808415189e1cf45158cab19ce29d4445950d0cbe548a256cbfb181a2e7c61b86ed17050a46a0b8037095e19143d388670d2a414c1498aeb096a1dbc14886cd0d9222bc00e93190fda0c5475188550f222404a848415189e30642d68c3d1de6137cab38bf48523505c01b84af0c8a05dc3d388670d2a414c1498aeb096a1dbca3393f701361b74256878907b60cb414884151d2e1232256c4ad004221bc43888570bfe03ec3c89563160e3da40ad8e9783be3a5aa36cbc70cbe2f027edd56918613a5eaac8c331fb63a5a9fbc4b50ede007436393f7004612d43b788572886313c26980770596102c20a945f2807500c5395417806e12bc3d3886705262bac35b86b5282e0072a2bc1fb1709) (q (ReplayFast.packedGroup 6 0x20ae3b789431db230fc38c927b150228ec51782e9263a46e4b158a291056459a8dcc79312863b64629927b14fe357c3b78c3f0e322a0451d8a2f05d24c749df93591006201425281db23714d664a18ed924f61dbc61f8719150228ec51782e9263a4d64514817f1a9e58829dfc649260a221c3ed8335082a577293dced91286045445088a50fda111c8b3817f22ba4c14936852b2c35459e7a2938114521f6c6c38533260a459a67fc76f0f263b645fc811518a630fc38c8f0316ba2b5c4a185c10c421b847028c1b09be49ec5f2923f150229fc517897f1b6628ec6af899b135636dc11e90ad10ba38bc7b685ef176e52e442780ff197e00a45e783e9031a0e8c67f8447073d48fe45088a5162e1fb4223923f179d49ee3c98ed917f230fc4a18e051836137c338952702461dbc08a87191e062d7456b9619150236cc51d8db71eda17bc07f8cbf179e587c93d53979b6e03fc11e8d36905755bc415817d2c9d4d661638cdd1f7a1ef429880730f8a587467186cb043635cca25531d8a663a1c0bb867d0c89381633886b50c0a5972287c0a701422d1426f850e92871e5c08a87930ede188476c8ad7163a2d7461f8bf918a6302c38c84c51e0638145db851f140229fc45088a50fda111c4a18be5162e11445e7923f186a3abc32f80690f521f4c539931d13ee037c2e8523f878e0ce40918495091e07e40f981fb00f2502402782f30b3e0a5c870c25b18b9250e2238c0b18a62fe44a18c3500d2539c3e28c1b2c564e024a1c44718162fe4a738c1b2c561ad4b3193808a3f131438c8a2d1abe3394afe914906fe088472688f713aa424428f89eb0686234426c89429c0b314c6058bf91c0a2f948708a0114fe539c4528b171836111c5e7890524f637e461a933f024e01a462e87c524314386605871917ca1dbc5fc8f03098a28b468b8d5f19ca57f439e90ad04361f148708a811b66539c60d923f186a197c44385d1082a033c9df523f8d6a58dc91f50e196ba2c7456b88a5088e583c4828c349c0b314c5fc8e05140229fc45088a50fda111cb0387d92702539cb158c1a9c0b580c1f183510ede2fe438c84c516ba2b5c5168d5f2bfa1cf43e28e0515022a146d98a2729ce306c8708c350cbe221c379819123a9438635a95a49c0b228445287ed088e552c9c04b3b8442547250cc9ab1096031a482c12302e912be856960e82eb0ce41e9843b091d048e2d09608822b1dbc3108ed9163a2d7461f8bf918a61c6408a8c470f8e1fbc0918c0b10ba2edc0ba8be5095e023426184b914e629d45368a3b1492344ca9887ab114615dcae6851a82eb311c1618c3f0fde1c645fc8b5d163a2b5c1f18a19147229fca988e6b114615dc18481c7011223fc4b581748587340c631914882eb1f1c8ad8b3b0f5a108c5238e4d145e26aa091cc3f188e1fbc62987c716ba2c742628069256e501c5938f190aee071c51586b319ce0c2473541159db2314c34a879321c24d645db94a917ca0cfc08a93052b8a3a2c31f815d0a5614c403c817102ea12945148805065e0b0cac3964f088e1f149cb411597ca2edc61f87190f262fe45ae8b1d15ae1a543b782d100e61f6c19a8a6f006e30d435086a3287229cc5178a3b13563a1c08a866526390456536876b14e625fc53b8c350d461a84a9d82d1067e106c3cb8c3f16ba2c7456b8695263a38145e7811520fa3e9c06c81e5009e0e8c1b789050436057414b86471a9e096c12b8c5d1bd2048c5144e05867e106c2268e051ea257643fd818901120dbc4b584a0a8731a845db8be5067e2d7458e8ad70d2a52e432486630c86583cac9815d287229faa54c6952c3a1f6c19a963b2c694d6642e90e0a63b393482488ff0ff652a28e1c6630fa2220a870ced918a630fc38c8bf90ede302c262959f263a2edc87091490fa6470a870cad7163a2d745f2833f0e3243845398a2f13ee26d44d58ce50b6616c411088d111ee19a406f90bca1c32f9419f841b098a1c6444386490cce43843a08a2b146a25e44c285c306dd43865ae837f15ae39344b1833f08361e5c38c8b1d0d2a088484889b5133a4384a8e531d9db2567c5f28c0b18a61e4c5fc8c3f16ba2c7456b869504e61dbc3108351263a30d4b318ed90c421dbc3c9827315ae2c745ae8c3f17f2314c605959f17ca0d4498e8c350d2a592491fd359247d4c7626287191d5e197c03487d32c96564c5398a6d145e27dc51d876b2639592e2628719150229fc51789f71476266c98ecce5263a172291fc037296e48fab24ced92b3e1a54039964b2a764a84b24564b8f261a54b1b531da32616c410082031d3a227c2bd931d038224f2b1bc233066a01cc03b964b2a65567e76c8c0b18a62fe461f8b5d163a2b5c34a876f2b3e2edc6408c352c6e598e41b87db2caa361ab1bd6372b49320626287190d421a8c757865f00d2598c3e98a73145e27dc64056638e3245241bf8e4d11fe1fecb2f8a3914fe598674e83091145597e2628a2d1a2e3202b1bd63b0f260cd4b1ac42d2bb939662e885c901be3962acfced91816314c3c98bf9187e1a54b01959f0f8a01a4ad28c34ab3f1e4c76c86952c6e567ca9d56038fb658d2ac9c6a10d4643a4b078e4d2b26228aaeec2bf24f2591c514523fac0601e491f95dd1451592e21d964aa15b1f4c8564a199abe28b42e086950f8e4a048ba87ef0fea) (ReplayFast.packedGroup 6 0x1f6cb278a5726221ef2891c3372c86562280bc11511723104a0d8a1719621e4c19c8bfb202e448c2d08d110e2655540f995b30aae148c52b884524d20b04190840b2ad210ac8788b82a24758c403c5017822a22e4a0d879317f60ce450b8cb118821c642169643202e3124a0591230f8a20dc8da8d111456555466695eca24732c419c842d202e2e0cb2c90f19b222ee280bc0731b0e591cad44a17822a22f43b78a17202e19fc64986810cea1f8c42d8baf066e51548788cc30b46076c9b490d6a1e3387c5ca50d7803a453280bca170d2a192408a88b92836310460686b5251e307272dd31708ba124a50bc649022a22f43b78e5b0f26285c33f8c930cea0b4419a885b185e300c5f88ac7169a2c345d78cc70e3236445bc83d9091e125c0e6901718621fbc9d88a391a521d4499a8c1309aa4ed45e350178cfe331c64983350fc619d48b39647167e4c445294a178f26396c324811511721dbca0d8adb16422d846208bfb181a19cca5b83390e32131416890171892502c50b843b177236445c193b1147234a499a8c1d240a2f4250bcbfb2c86013c5c18d9117720f4c119829306f608f40678a171cd5405e5fd8339296e19dc5f38c410c92361c80b8bb9067e36445c1964305d6433460e85ad289d43363068a03216b20c43de50178cee361c19c94b70ce605d421d8a1f167e591cb228a569fcf28b46c9901713d5396e08a88bd11721e4c72d8c930cea0cd442d8c2f175e4eb499a8bc69cb71e4ca0d8c4117f619dc33994b706724c5cb21804f170636445dc817507a608cc149845b08ba0dec1388365803e03e2149c3d304660a5a08ac11510b20d9476c8c47187e1fbc3c98bf916ba2c7456b8ea3022a09cc3b786211816131414986951efa3b4c7818a8114fe28bc4fb8a3b148a395c6728b1f2a6234a410087cb09b2306c35a8c351cb643345f24e5b96ba2c7456b83e310b62edc72c86611c9a258c4ea840485271dbc3c9811506ca3b641498bf9181613146238c3f16ba2c7456b8ea304e6396c5f28fe7186a42d45408a7f145e28ec72b8ce5163e54c473582010f961364866c93d0456464c4a490d713d542d65f287ef244e31b422382e9179e01d41e3864323c20e6a7f3cbf9181613146238c3f16ba2c7456b885b176e0cfc7f38a8114fe28bc51d899b21e22c7ca9887c509ba021c8664fe78fde489c636844705d22f3c03a80770b420f1c9768d1115fe2cdc5144e5b8ede1e4c08a83651db20a4c08a96311a165532149cc0b188e2fe461f8b5d163a2b5c13986490cfe324c33a82d11cb6111c76482e917ca293c31c86c70d960a4c2524ec9a7d238ac60d4e5b898a3a8c9139405150229fc51789f71476395c2e48e6b2cbe08048c94a4f8cfe10e464983350cea111ca8495aa949b2fcc7be8bf4927b0cfc110965f1cb627aa3eace1717e510168ad8e4e86cb045443c87930ede1e5c1b28ed9187e2fe438c893d080a2f945278ec915022a14513885b176e448c51784c519ca1cf41708b1d15ae0cfc11089b5212216b45268c1b0faa1ad48478c349d9310145f287d7162e229491f8bcf088e0ce41e383f3112a515424a86dd20da110c7f34a4f8cf6293c60544058fae00dc9cb90b50a563b249368831080a4e0285ac7d708724c2490c95b8927b1e4c76c8bf9187e0d9408a876f10b2302c21b8be5127a293e2628b5d15ae1e5c43c864919261a0433a8e2b05a230d460d90b5150229fc54289f719ea289c2e8908f0de6063c5274437886e57fa9cbcc930c6e530a9accbf1175e418c26290f086cb3b6461f81150d2a1e4c1b2893d8c7e235629586e38fae4db21b2cbf90d2a216460584c516ba2c7456b82730ede1884324867f192619d41688c350d421a8c21b8be526b20d94174c447089a0ba45e743658e32228c5408a7f145e27dc51d899b0e8217442e48e9d0172213c2d8893d040223541b280df125e1b8a9acc7ed22cf19d4649867f0fae459a878ca2d13d643c43a04437866a1f5cb1d84372bb949ee1e38b3715fe54ba8b3d0092432168a831cbdd067e2eba67fcbed0d3a2fc24a1c2b925dd20ae42d8bb08df3029c05186f885d3331c1e38da0822b1dbc310811505d23b648318c5285d304543c9876f12863b6456b8b1d16ba30fc5fc8c530e323c0c67f8c3510562f941748c1b09be459c5408a7f145e36cc51d8d5f133646e44d590ef0bde42b4874885d0ff6321c5db8c65037a508a8b3c4df0e323c0c5ae8b1d15ae229458b844723722f3c5008a39272e17ba174ced910562f9467f8c350ede1e4c5fc811518a630fc38c8f0316ba2c7456b89430b821e5c31085df22ce0ba45408a7f145e357c4cd91b9135642b487488fb11ba25ac93d931d90ba2eda93dc92f067e508caec89b5018605b42df8083001e0aca174cc350ede2fe461f87191e062d7458e8ad7114a2c5c2238bcf078e2bfc8dc8a23147209f42578a73145e2cdc51485330c8a3ebc1748e86a37328b46af89ab095d459e5f28649260a19f485a8a7f1abe2174a5c50b58fb622844528b170fda111c5e790b5078e2bfc51485331e7d20ae76c8cff186a1dbc3c98bf9022a314c61f87191e062d7458e8ad7128649ec5408a7f145e36cc51d8d5f05d226ac98e93bf1056306c42e90ef1c5e3db45db87fb0b723ecc8a488f71c9a234447f81ff036628a4a3e86d91961))))) (q (q (q (ReplayFast.packedGroup 6 0xa345f2844d179e0f1ca94825b1fba125414b814516150a3658e8ad707c610ac1588bb712d623642dc834312ed048e33886bb0d6e129419886b518361a54091880511aa10ec5db8a29170236346c381a10c8a1edc473828d0929239e223846311cd3636338803728d617740d587bd05d64f2a514c8d50ce20cc46c64a17867e25e2479c66f082a0fbc6298115283630fc5ae8ad70ede18845fc8a17188e1f1c3f788f3187e311c3f787c717f21c64216931714de52dc2d08c0b1a221314aaa93fb0a26386a479cbe511e629bc60548f38fde1f1c38c84c5256e4fec26e84d9145632ac6668a750f561eb444582a90cd2199c4794a17822a0fbca0d866f0246285c0fc81f31b0e01e4b2782eb190628a49888c7c942f0fbc61f8115283619bc5fc8c53142e302c9578c1b02464c5c86695550c8637a40d08e86a19b0fbc61f8115283619bc5fc8c53142e302c9578c1b02464c5c5f2843b176e0cfc3cb87930672105438c8b1d15ae1dbc3248677296e361c16882eb05e643340278b8101ba42f44f989f913fa1dac4bc8cab130a16cc2d88ce506d608841d183a711b2125414b8bcf12d611946b9951d02ba353a482c5ad0e3228bc6d98a3b136a2c7c46b8ee71cd60d3425f90728cdf0454a0d83ef187e1dbc33786950d6a1adc35d8c1b094a0cc43c98bf92c86137c0278b81120a311c3f78ee101fe04247ee8bce920b1aec35b84a50662590c5c086b518361a5448288d5176e125c24983c7088e239e5e788e701ed23561988805221d19be08a941b0cde0fbc6298c3f0ede1e4c46a8c470f8e1fbc537cbf90ce230fc38c863f1c0a144c60d87ab277a3b5a46ac3390ce2048c46a864321e207e46c38a6f00f143c619c849709261c4c1e381d3106e523a337c3ef187e19bc62387ef18a6302c08a941b0ede1e4c5fc83392c8613140278b8127f6516c5158a3319ce33346918e6b19a208f428995550c9252dc2e8829301ba2eda85ac3bf212b18fc2c4884525e650bc321466f87de302c6298115283630fc3b7866f0d2a1ad460d92c317f12d1e4c4838a8cdf0454a0d812307de302c6298c3f0e321e4c5fc84d30672590c26292af009e2e0460d88d517ca2d1caaa95270c8637a40ae8905176e037433781f91d0f4784301466f867e106c24b84930746111c1b5866f2845241619c8123120a287cb1f8d7303f20a4c03c4b47867223545f2964317021dbc3248677296e361cb238b3f176e106c06e833f0ba227cc4fe8ce7130a3a1c1b58a290746591424b4b3fa96e0ce433b8d872c8e241450f8293167e591402248d591aa3a2c99387db2bb9235633b94b71b0e58ecaee43ef87de21641f7811511721dbca0d8c410f262fec46a8b470d2a1ad435b86bb183a49a484a8c4928163b5c7708cb701fe2a0c7ee886b11520e0c5e850958d761adc9348bfb067219c409188050876443c5dc8d911706363630983d90e2e125441b943c968f045445c941b07de2fec3388c4110ba2ee46c88b8314bf184c8984a178246274498b843b034211146c38a6e91ab045445c941b07de1e4c19c964317062fec620885d21e10fbe08a88bd0ede285c5a386951b1a0fbc6178c0310b61c6410286e318621fbc46a84150862223c5ee8e1f172a0ce45f894551b222de41ec8a5f088e113424a8bc7039e41b436e4a5f97e2131438c90631c3e2f745868ac711522a0453f8a2f1476266c9ac87411d3a4cd41fc895304420c0c12748d58dc630c444a87c5107246a45ca8bf11c6a42d451585131a26191445484472a111b8e3eb921911aa225432287a7212a525422194d287df36345a38695142e04543b7885b0d6a1adc35d82050dc60fbc663888f0b4200dc2b285270f26297c19c9369108a48bc6fc916703f64e2a8b3c339228a12541ec861c87df285c6c6876f112a20e41f78d0a8dc7048c3714d8d968e1a5408a876f28361ad49908115168e506c35b88b90d7649a41988c0d0d6a30742d68c410e321a540918805221e396c5f3879317f6137c78b833f040a10ec50f4b47942e045445e876f168e36346178c0310b61c64321863f0a26235461887ef17e237a485a87c5112a10c4221906323c2180c60995512a4542d671a8e1b8f5633345154d8d968e285c321863f1c3636346f488950862331c22191e10b42180c68850178b5a2f0270dc7e3088222526c6c8372caa342a5a3ca17022a22e4a0d8c41181a405c5f38d8d216a1e4c5fd8e1b23264f042d08d110e2655a40f9847f009e2e0c8b383d30b420ce43b780370aca21142918527245e0a5c1178a5715fe2d1c5e85193898a1c643b78079087607e45dc8713067e36442c993c3170655a460e4e1b97f60ce4620876f2c862e0c70d81f900f2168468890f1229b0ce41e9848f229a459e2ab9554a29b168401b8565108a4da429188289c370ce470d50b59b1a0454a0d8a1702463a2c03c879303f259543888837106242d40d08642a16b0ce4a0d96430c3a1eecaef929f2c9d363608a88b9202e2f9c6208719181a506c50b876f00ee42d43c98bfb098a363421d8bb9067e36445c19569183a448e6888593278536365fd8c49066e3104b21804f170636445dc963f0526448c11e87c51cd636348da5123866e01dc0ba823305260c4c23d82f904ae0b3a85acc410fb61e4c5fd95331772448c175914d03e642d4389514d9d16) (ReplayFast.packedGroup 6 0x38ba935c7ed101e3bfc00d8019003a4d44a158a0c9cf3534c00e8e78a47f1b2487895bf1162203c8a69596a2cf56fc8b351b597c22f545eb87c71c69465e407919388ee22ba8b3c8ad1162203c23c9268a29b1b248a0c1d703a6566c32345c78b8e1d02898c1f90e25448e1ec8494a21f11cc7a280928def006459990010ded414e2999052a1e31b2445650e188ea512400e801914b9433608c8042822b04543c650b18b5a386a84ac84f1d8941465d283b516dd3a1e15f92789c4f0c5c10b82709c37411c8284ddb82fe0252661ca3b1cd52d3e17982ef052d2cfe538961c945334ac5bf4a1b9c4e0e6249ec43b091919b60328a1b0cd90516530829682470b1c10c41158ede04546218c5502461a540a28bfd10b2216c5dd8a290d8e1b2c9b3886b1b220e8c49e9432949f10c422e9509081928a65fe8c0f098a310c38c8c1f24d6539c5008a2d19ca0d8c4354145822a31543b781452b1d24f6231906d17091ba61e3845b073d16ae05c80e2828b04540a28bfd18ae048c34a8c5518861dbc35a86b70d76307c9b385ab181e21ac1d1885d177650cc8a09457276d16ae9618864828b04540918c5517420514a0d93fe828b1dbc35b86bb26ce0cc443583b7075a2e145e981fb08c6531a091c11518861c6462a876f0246216442d8c0f1776051461c893d06722ff426286e917d20cfc2d5863f0c8637a46c88b8507b222446638443111e15448f088450c061fb460f902910ca28a426f86e51de5224644a849703ea342a2d5c85b17762fa419f8bfd067221646078649192622444468d910b562e1480483d91b42125c9b481ef26ce332c2c48ddb14511ba642d8bbb08621ba49d68a4e927b045462a812310b652c20a2c1150246216c5dd8c4318aa19d40a28cc70b421c4c0fd958a8247045462a876f2b1e048c08a8c550ce221745dd914114be2e12091c11518aa1dbcac7893d022a303c0918be918ae310c38c8c550ede2ff42628b3f17760cfc5a795692246307a5a7cbbb170a52b46954b3f822a048c49e879318aa1dbc4358b3f0876168438981fb03e611fca70863f1bf24cfc2918c5c967f0f4c19c811518aa58fc50f9643091e07e45c283af17a6118c9b3859f1a22549c8a6909500f12b9e4a18e4c927b0454607812317d2310c38c8c550ede192449e8bbb067e2ff42628d91170a28a4ac78c43240a293e99a8bd29453303c60f9029289d24f608a8c550ede24f4ac74943a1224e94464493d822a303c0918c430e321dbc33b8673296e10ec19b893d2c7e0f4c50f82332c862ff4383837b009e131406780f9167e5384a1f801f2a5251e4814493da96e0cdc339843b1279048e08a81232836310c62a876f12862eec514833917fa21ac6c883a328662e1422d91a092870454091941b0ede10ac3c9833907a6590c4a1848e945331543b794ae9287116ca70493d822a31545d0899907460edca2b8496886f1f64b1e43ef9c2e2ff2091d3ff022b048c21b8943198e22444478037022a161c2c08564822b0fbc08a8c3f0e32048c43c8943086e2164663889108622f9421f8205067e1b8c62387ef145230d429c8c0b0d2a2d7458e8ad70ede1e4c5fc893d1152111c2268bcf078e37e41f990e0927b13145408a7f145e340c49e87409453302c34a8b5d163a1b8435a86b70d76231c60d84a5151216b499982fb13d6139453f88ff08a222a24a1c43702460fbc61f81150ede216421f8431198e11042218891111e302c009863f0dc647842918551188e1fbc4a18c3517f237a4262860329661bac5a749438ede1c4c0fd81f3091211fc2458ad5094a0e6c422801f15ce0c7c980938c886f048c1f78c3f0e3204543b788591816216c10284370d2a28a444a86e30f8a1f846858c470fde250c5f28a4f173a0ba45fc88a9098a4f82527c33f187e311c3f7871916ba2b5c6518a2b1a26339c6668979115254c473587ab0b6616c4228857120e5250e0bb86450b0e250a514c85b0ede19fc64986810cea18dc31c888d066e51544a18a291b1a12945278ae71986168c9b44d8d83b642c2527c4a508c6124c24783c9158128a6a4a95b9216212924a1d621081910de091811507de30fc38c885910b608146058b5d163a1dbc21b8be5067e250c44a86e30c7e1f146858c470a2606143f787ab148e28bc4da8b1f0e7e16cc55c494387de04540918c3f0e3221640a2885b040a302c5ae8b1d15ae1dbc3248c9305a20cdc4a18c470f262fe476493b1147254c426a85fb0c06187c0a483d9092d250e0918c9307de30fc42c888d0d0219240a28c0b2432250c3c98bf91d92180c6f484f70c8e588ca084943866e37649d489431fe910de09184370dd32254b188d0a886f0fbc61f811502461c6442c8437188e1fbc0a28c3510b608146058b5d163a2b5c3b7864919260b4419b93ad179e23cc5ce8bf9098a3b249d88a4f139628e453f95311cd622a426a84dd049a1a8c37485fb1206144430f88f1025e0132479c33d0e32089c1d28eb711cf3f9c51c443790b61f5c37192192bfe10dc33f93ee828b19d444a8837028a342a337d19702ee0a3618c840c828b19d4b29412387de30fc38c81150ede506c629866f11e61a5435a86b70d76306c25282fb06621e4c5fc92c309be302c0918c4728b654c43e387ef097228e465b8a2d148a2a0c93b87ad1152086c16a8203088e)) (q (ReplayFast.packedGroup 6 0x4b9a939c4471d46177c96a920f24e54b56231846526ca4b2c934801b003200745998a5d141a284419f85ad098a1f1c8a7520f8bbe3a8ca1388ed24ba34a496a8a3917ce30349078bd0a4bb2e345fa8beb17aa2efc2d6925d1d6d4b566948a41196e264454188a311524abc5eb8bc128d20d141c985e312ed23b69c593b52bde1fbc2d684df173223b45e54e15a47e01843b7859f10aa3854a598bed183a305c5ff87c7098a505c5238c15182e1f1ca5892b709aa4b542c854b38c16362c2fd858525cd52c660f87ef182d385603088551d461dbc70a94af97be30ec6028bf318821f1c2d684c5229e52b619f81309c2b48fc03088551d461dbc70a8be718ae31246068bfb281652bc76b4e15a6b20184a4b88550b3e111c751878b0ede3854a5694a717ea2ff4451928114fd529e7518d29147232dc5168a831146529c2628cf2a95f16b451c9047026152b62ef83cb10aa4e945c68bf517fa2fac5ea8905296e0cdc80482f7092e07ec5b88857174e4bb44f986491c7124163e38bd5167a2adc386861716e218fc48285132c594e9642a8d29274a28e46038b8f145a4f863e390b5994604c270ac061292e21542cf80991d461e2c3b7938b0b5a4ed426293a527c2192438981f9090a01e442290b50f8a50548a78e15195629d4a54835b110952a68c28bbaa7c3131497e88571e354ed65fa87ef17f94e962d684c5255e4e946a88ba10c92272c38692130c2e2e129d2c4b7255e39d29c5cc070fde303a9acc6730a4618fa91fc06110aa22b440787ed2b7e48fc93588b0a4e73a8c5ef8c3b26b23102935c46b252a3bfc9a8801b003200745068a1114ba137c3e392b680c3045403091b59b9222b44588819102e4efa8b3d3e12ae91e3642d8bb480c301843c64e9b915a49cc4584061822a01844588dd708d633042524061822a375408a94a900c2375c74d8cc1116211ac8ca4e9b8ede216c6ce82049caf307445f8c12929f2f4445f8bc680c304546ea87931cae1e347518115295248fc0308e9b209a458c4a78c49117e30c28b1cbe7117e2f72826cc2f117e31024a7c3391bae1dbc4a78bd1115a2034934929510d60e8c1d7849503de2e0a4a7ce9b04e61dbc45f8ac7161a2d346098bf1178e1f1c1a291630b6e16e445687ed1a5228e45168a4519c61eb499a82a9055e253a74dc6711bae22b4418880d2715395e030878d1d460454a54923f0ede413472b8bd917be2f9ca0e91b517aa28ac26f8dd519ce36b44bc8bbd1b6e0e2474d504d9d4648fc3b78c071876312460b8bf50b5a137c2628dd51aa22f2c5008a391d3636dc1c2886a9caf1e347518115295248fc3b78621209a30746208adb16c2459c6068bd1276a2fec26285ad068a28ac4f993c30e8217242e6914f1cae0b84375866d832e19b2826c0610f1a3a8c08a94a9247e1dbc45f8dd526b241346098bf1180649ac5e35359980a30545f98bc924d71f1c262834529e94136030878d1d46045491f876f24d63fb45e08bc3177e38d425b84c5146619241b38d110b264132935c115247e4d6419c876f068a49ac4359335075e2eacb2d8b74a4d7045491f935906721dbc9d285ad14b656fc51c926aa74b21ac1d795e12cb62dca9acc5a10ce634428b1c4df0f8e296c8a78a01147212e474d88d7197e36da537c5a10875018608a8be5187e311c6298c4d00c22e7453787c71baa2f3c90c931c9d7f0e945db4a6f80c22e7408a923f183630fc3908c5317ca1dbc60585ad14de1fb440693a5179e0d1475f4a6f8f8e1c845ae8ad726b222cc5e78447068a091c52d8977131228e46558393277636dc671810f021a087c8b648ed868a43dc9604061822a48fc60d8c3f0e42314c5f28b5d163a2b5c3b7827317f2137c3e394ad181629bc61a8dd71baa2f3c1a288ad0fda2034a158f19094a28e451f84b9036628b452289eb06ce26e467187ad0b72080c15688d11192240c476806122c60132a56c4df0b5a131495b914f0fda0d149ac8bcea4e74ba493952e78c7e4b9c32354a99db2498c626548f933a0feaa3ec46908d61292954c65f2551429e8538c1aa8f3162429b4a3d980a2c045a08bff147a2f02a35c099004214b40c08646a8b71524b0254578b1a16242598094a89f026404b8822a87f00749a65439a8125046a5b863ea5d3163497454098a6229c2a03c32108d64b2c77f801d00364d4400c919514ba0d142d6871912f150162988aa0a7ff07340eb8158a7f70f4c117837aa41f0d1490753efa83e4c445e6529588d24a529f4c33309194f8623493bf88d64ef600e934ea76b2f9c6068c1d17a216b41a28978a763158c31f53ad981a307471c8bb8a6b34d6445753a5a74a22c423c84a4a74b11dc458539788ea56bc048538b8c861c4c9c0c1c9033a534a990c5550c8d47365168d5f148a473259fc531167d498e76c81152702045476c846b08d24c8290cc3450836498a740cd87243129be7408a6e95cf1c6432f888714e628bcafe8a6d0ed627dc2628ce500d217242e887d3109e16c41fd83f90312080c573538191624e3c790535988f211dc990d5bf09494c461a289eaa4d71dbc45888ad08d649aa984c3b31531143e5a8850f1679473651b8b271cbe1f1c93b802f0a9210540cc82df0816393415189d50f5a47343d752f39fb63122976cbeb17da2e9c2d68a16a4db2f7c5ec8bd5283a) (q (ReplayFast.packedGroup 6 0x484e6078c1f00da2e128b2c33b092937d66fa88b1115a29f42358469293545362a885a4a1df28ec6d98c0317fe1a748774e9b91623a6c456914d250e0c84acb50e3a8824a6285fc4c517f940ee5f18c19283e415c5bf8bcd1ca64fbc5004cb98a5619cc31f43c5983230249ee8bf727e238aa0c9c06110aa064c6208061078a37245ef878b11da32e4a5984ac99732f7c5d8841b067e01845f98c05098a1e2c5cb8c15095a32e444f8b7a99730ec48b244ad988630bc106c8bb0015064e030885500c20f146e481930e322fa45fe878b17421dbc607820d296640a442b92e11775083603083c51b92064c5fe8c0f098a1c6462b8be90f162e843b78c390cbe23b45dd833f0836089c3768eb329262e141d28c1f21c62f4a0c9c06110aa0184106871917f62f9c3c5876f181a32e4606806117f62f9c3c5876f11da2ee40c9833f0b5a12b460e8efb8c1e46e265cd4b3183a16b442b81939772536419f8192841b018442a903b041a0184a598cb917b22f5c9578bd499731c643c5876f1972215c96a8d69171a2fac9768ba716e225ec19f955e9ad31c64a0b8cf789be4abc55d8b4116022e3c5d48b7307622a644c0897b196e45fc44c942a99731c643c5876f284e4a04939871909be4abc5c78bc128d22dcc1a292c1075632e46b4489fa5aa509a106c3c5041a40ea2e3c5ad09be131438c8131067e411c999914f136a28e43e2942b113e3bea28fc9b9136d083638c806129661e5c3c58b070ede18841068ab316722f645c58bd7283a2be45ea84df1b6a215c5d2851f1396280451c92130bda4b045b780ff217e07ec30b8158841b1c6403094b30f2e1e2c3b78857041a2e345f592ed174e28ac536897b067e106c11387a90b8e0dba106c78b0ede33dc7849427041a49ce5c88bff178649cc5ba420d8e321e2c3b784df28ca13142d68db5274a25e410689f31aea2e1aa32cb8f178251a45d485592afa2dcaa13c78b160e0f740fd861702b21c5492981d72a9d33de38c86e10f16188496a8cf7282f2e445ff8b7517560cfc20d93e187623aca67bc7190f161dbc26f813d098a16b46da93a5041a2e1c19f91351ae908362d684c50e321dbc90989cb139228b468b904719ce36b467b89ab0e7a3a245788b312856091471786691102227c10653a596d62da4970c33f044e064e4bc8a2b19c904f638c8abb16822c045c78ba90ab22dcc19f841b0762299c7888feb0fa61f444bd8983005245fc4bc892501b2064c2f1813ca5ab0f2c3c58b0703f6185c0ac815b0e22045c33b80faa5032dc45c68beb17da2efc08485ad068a091c8b0904aa4e71314720525d8426011281dc061078a37243c58719207622ec5ca8bf118062f749578c1310ae46e4a1290630c1e106c75983b116f148fe5ec8bd717aa2f74a9e90b4a25f44bc5c8520fa6ca09828dcd2d50bf940ee03083c51b921e2c3b7885700162acc59c8b8b17ae2be45ee953d174a520c5ea8c8187fa1c6475784c51902597c6728f071e06288c51c8a7f145e213c3798245114a3c0437681b90f3d23b642b8060878b018442a83c5247e1dbc4768c2f188630ec6028bf3188222ec3e384c514374bc46318b1e91db0f1491f80611d461e2c3b788ed17ce315c6248c0d17f6502c50d93f524de307250dcc0d173e315c50d8bd111e604c250dd09710ae2ee419f84ac91db01843c5923f078a23b45fe8bf1241e2f52476c76f00c21e2c91f83c52076286c75184c5237223b45f08c31241f22ec42b800a9c83012c22683ab1c8123b626287c70fde2c9c95b8a2b146632ac01f84d509ba13646738ccd06ce29d42fd8e6b19a21eb4975860f04122e545638bdd11da2de28dcc061247e1dbc5f48e7519e630e4655865f14ea222c20d81309437300c5eb8c07171e303c9c588bb00160f5c9408a3914fe3adc7358bc1047a286a81dce151e322fd45fe8bf12b824ed467f92e09e33131481d8f19182e30c497990b58d3a38aa78cc7c70fde505c78c8a732a1a1794609503ba7d6347c6794e159d46300c5ff8bd715762d045808beb181e4e2c34e8a6511763c0c53f91b9294d2c8e262941491db42a44a183eb8a76278c2cd43c5a47e01843c5876f29660fac42a83c5183e30545f68c1d182e2ffca5884c5164e28ac67394851cd60f2cae943c59d4652bc75188ed07962c8c5f38c57189230345fd940b1dae16b426f8a39120a411c07f83c517712c8e7518b23171a2fd45f58bd50b5a52b43e38979145642d2591c3cb1d46137c5918d29147228fc51689b91c2a16b481d85ec9c2b301c9f08b8e9647137c751938b0b5a40ec482d5d322e123b6751920f284e23b492e94df1a5228e45168b23098a19b6a328bd687d748fc03094b30dc21e2c3b78621088e215493985671c2a1fb41f58c1f17b22e4460a8bed183a305c5ff87c7098a2c9ca0b8a2b133a2a0467388a9048a579c0e0942302610fae030876f10aa3a8ca57876f00c21e2c91f94b310aa49cc70a87ed0b3e111c370862107d6312456d8b61181a2fec76b85ad098a28e478c8d170f921f2c2e4866d0b990fae0308ea30f161dbc9d28b8d17ea2ff45f58bd50f8e16b4482864927c228ac6558ccd12f229d43d683eb11154e9675193a5294d49ce7519273182a2fb460e8c1717fe52c43e384c50e7a28ac673948508c611949a854b38c16362c96ac5fb1bd2) (ReplayFast.packedGroup 6 0xf2c1eb83db07ba52cc78492231b3650745d28dbd97162dbc4d88bd49b371c646cd8bed175654cc5c84d9b8e32377c2d6897913d63854515897b1392280451c90f72bfa248c581850f222e235c6de8449171a366c5d35223982a2ec45cb8b7b21de2fca8a0c80f259543de2d6871913d6262451c8ca91b7a2efa7f0cc0507960f5c1ed83dd1e122fac6ee946529662ffa72ac06d00c221dc3058617009e39545eb8b6f283a2f5442b81311f4226c45c54e5580da018443b8617009e182c3708e551fc2215c0988fa11be230145bd8c1517e62e5c877c5ad13630ec44d84df188360cfc6ee8cf71c2a43bc60f8d691be143be38c85ad12f227ac4bd8a391c3a36f45c64cf79bba2fac5ff8cf7181d3f86036806110ee182c72a8617009e1b84310885702620cfc20d8fa121de2e5c6028b7b182a3f845f950ef8262106c19f88570e3204f470a8fb91be242c69f08b909f73037420d833f0b5a25e44f98a6d12f635d4046873b06dd04f66ee8beb17fe303c26f813c9f430ce414f82a104264c0411c849705ea3e827d2c8571e113bee38c8989131a262c4f58cb7150216dc2dc96251b6e3d3465a4e558c163ee46e488ad2b7e375c3f6926a9c2b1c645b88b750b5a37d687b8dbc9aab086c911406d9aaa313c6aa8be31aaa302403692930262106c70a8a6d1866197c6fa94431115385609888b108d2111c4568dd50ed6508c0ae86470b12501c8a095969aab01b4456880f1b9224feadf88b108d603e600c801d254651e403a85551ca901b603680f918650f161eb83db285903e60368c3d00da03e4627419f98ae30749fa90b081f301b442b83c51df601b45f194411812197c07c8f09176a2f345bf94a108360e9c06e8f8c81f301b42ef944106fa3e92036c85700da0e8c1ed83cb07ba12b407c8c3717ba30e45d78b95178e4bdc54c844d1aaa3fea07ccf0929c2219c32f953080db01b442b8061033e03e461b8c0317ba30bc61c8baf1826418c38c85ad208e26d451c8a73127e570c6dec5ad0e3225dc65584c50ee650ac9e1873d0fda36f249fd57d2a6903e6036819f00c2215c07c8bdf18823014621955b176212b460a93f3067e16b445d8339235624fc53f8d898fda29920cfc0610c8618fc9ee8de90c06049c8f0807500e63ebc2318ff50a6216242be87e9107d03e6030806d10ae04c4321863f01f254f419f950d2b86137c0cf8c0d27ea1c64999419fab86197c3b994e11c2a0ce429585310b4621243d9884681f304c407c8f6f033e36245f38c1d25da0cfc9394d899ede04c46c48be9183e40a45c2833f0e3244d471c4d8982ba22ec6c48ab316722f6434e8941114a3df4450844717c21fb424a8faf066e4f2a6c4c1312ad20cfc20d87a9067229b424a876b088e0fea0cfcc0d17ae303c5ff94e1083622ec34e8339110e24fc24a8a6d0fda111c6c440f9826203e4947819f17d240a45fe833f2abd067e91f88bb02ba002c19f841b0f520ce45368a430ed60fec7a88447216a3d04a2240f9826230345eb8c0f17fe53845f5841b11761a7419c8773110e24fc53987ed21dd0326064819f01f14a063ba927695cf1dcc5734cf981ba42f2036c13110ae19240308cf907460f6c1e583dd10e612b403685fb09aa4a34a70929900164a945c58b6f177a1c643ba9280a51b300c5ca8b79251a2f1a94ccf0929c24a6445d8b9f29b2576c38c87752b133f9c4c4529997422e145e9928d8e321dd494c406d9e124a3461b8c0300da2f7267cc85710ee06a419c84ad10ae1924ac485df0c1e562c5f48be719f22f72ac5c13110ae0cfc433841b2b16300c6f88b9516f21c649f0558b867e219c005953111762e841d88b84ab131924ab49587a47e2fa2ab4c857001655a461b8c031872304cabed2af17e155a642b800b29c255a45d087192aeb1dd4476556991764a3e60e93f5251d557e38c84c5296155561a29176a16b2f4c5df90b5178555466018c39175e2e546188bc72a9f1dd447941a9aa9606a4349554b8ac6552a0d4c1af0352125aaa5c55b109154ce20d8eb2aa63219ca70952917d233e645d8ddd19f154a600588bb2a4650945d090f317f901b66098b79083601b2946cf0929c24a34a94941d174a520c68e8b6eaa5354a4005528d98ae3074a6f928caa53509445d952317a62e841d29212895b2f7c2568c40a51b3c2456d8b2116c22f445cf93f517721c641d2928caa47106ca1254e1981a2f5c1068c0ea9a73cf40a854cda7ea53329d6cbb117522eac25b8ba683274eb461e406180c2214c0c954c7824a4802a58d1350b9133e638c800b19f22f5c5c58bd529062f745b784c50dda213c78348ed97762ff45d090291e5d064e0c988ed187952be06b9186a3730e941d88b6c9d3743dc69448ed80c221540c991b91d3623b294ed29d0bf523b68dc88ed03261dbc45687ed0e322f8c60c941f17ee2ed4a15833f21ed46e60c980610ede21bc8dc949b189e2f8c2e3c131083630646288c0917ee4abc2e354a7981213145fb549ba8863144a659417983230245fb9057256d3e966048bf72ab23e945da94a1098a037453989f70ba14b5638c92d4a7df13148a753dd8c8618fc6f49486a75b306460484b717ed438ea2190e3189d4e9618e8270a5db4eb45c152e18ac61faa96acc0917362f345bf8bb52533089c940c0dd19d549ce38c85ad2269)))) (q (q (ReplayFast.packedGroup 6 0x3c84a3e938e9b370a8414e831104e135a6336813099ef28e496049058f8a2102336d531027a302c61f8be50e32306c2d68c3f0d2a411c50094e717f104f6a98866d027a241438c8bde920b1adc35d88530e32310420d8c3d1dfe3054602869506a22b241988b7b1d0a2f241e584631d46235424a413daa6219b435b86bb027a301460a85ad17be0cfc4db8d2306a230f45648b7b17e613146ba45c78f16171a09ed5310cda1adc35d8695027a2f5c965941d17b20d445ea84df26663c241e5846307360e6407f825b120a1dec5c5413d90a60cfca98866d0d721adc35d869506a204f467b959f183933de1a886bb0d6e1ae434a813d067e33dc6b48c190b5a26dc4dc94e717ed35a61a8813d1592366c3b7878b08360cfc1a88df1183e35a45f64df18b5a4b0c4bc8b71171a25ec70e4d9b809e0cfc3708351193e37c443b83a30796366a67bc3510d761adc35c8695027a33dc19f941f12f227ac5368a7f0f520dfc8a4866716322b4c5ac961118a133de1a8813d19ee2b267f081fb07ba185c3c58b0724a6056c0ac81171fea03ec1988463159133de20d833f19ee1e2c7d08b7517224f845f64fa1867e16b478b8fb909be2dc267bc41b067e0d4467b8b7517da013c64f90b099ef0cfc2d68df512f227ac5368a7f0f520dfc8a4866717fa2cf455b8afd2c2104f6606957d027a3024198950d1812013c7d08cf6827b30346048621066204f4a86cfe103f60f7430b878b092a2c1c2319252827b1b84027813d1f431e2c64fc3db1f4248da336d5310cda214c38c8c15180a30bc5ef884b0d2a31d46208c9f188622ec7ab87a914e62fcc4fb8db3243613f42f354ef87b60ce47e886dd03b63e7aa03c469115e2064622527f908e3b6c420466daa621a543368b11185e30145658c1517be16b419f8c9f1886411c4da89b7144629fc5398d232a42214c63a80631881327e36686cf1dfe13ec61e466daa6219b460c866d17c6501c93f88530d2a327aa03c66d181149fe3368be30cda1b343678c09183230cc93385ad067e106c32f897914da222c9de8b1b1d9711a493f466d90a619b4ac386cd0d9e13ec965466d86a2214c34a833f0cda501ca778ecb193f0cfcacf85ad067e327c78b84df17fa22ec5f854efa80e1a5436686cf09f64d442d68f1709be562aa03c3dd10a63034a03926b00160ce43c58fd10dba076ca7754078d9a1b3c27d957c8cdb0d4442986952b2619b4a038ecb983e304c60e950d117654647ab800b14da164c19c878b1a263b2c4235407867e1a542d69407161a2d345bc8c3701ba411c20d885112f228044c289f321660dbc6ba8e39020619a455c5407867e1a54a03959fa666137c5fd54078b5a0cfc32f940712f222ec4f98e39170919b65ff8c0d0cda49ac00583390f163f4478586dcab271a5436686cf09f64d4486a957d2b2646541e584672a8d564e2d68c96aafb006400e957cab1f03fc50090b2ab17006400e801b141955f600d8a5caad3214c5f34c9f867e16b4a038c9f1e2d55462db84e31e2d54d65248976aa6724bc469553180da302c5f28c3f00c20cfc60d8c4d1bea2fe2a90c0df0cc2172aa77c1ef0929531e06f85ca80c722ec03150838eea420a3e7c7f70f9d0ff645d83fca7a33fd49e852c38ee64b0a1f8c3f10471326619e8c98a967007ca63521188ee4842994c6e1265150ae3b9942a818b0d0c062524f886a493a396c81121e248d46d388ad0da61cb29e7c811115a1ae436188af03b61cb66b9876d1d9a0c643e1943d0aae4ad2087c38d021e04349e740338eea00ca031c72d00c5109e1d384268b2b1cb42ca44af917612baa01cde128051f3e45d87cea8cb1dcca3249419176250251ecabb14790f960bf83e492fb16b44be4a4f865a293a757c8bb1d5d4f4662e93d087e329841f8430790b60c1a754c8bb1d51014644b80509b6b13946da520f877e483aa13d4271fc125be052896ea58f11749635211903a484295dc7b725753fde3688ff680cf0b1c03352478796491a8f3c77b23cd09163ba8244a7771c849dd4b4391762d0a955c64b255502be19f80ae818b16cc062510f9032443aa56c6c5238d0a4e1998292a9371f8c804544d867e53ba7cbc6051f2d4c7e362931ea76f0f1c9db508b8c1a422a7efc2671fbd511629e95faa773162ca2652b18d7e4ee2920c09b2561472e29e91ca83930724920524385ee490aa16d5bf28fa22c2a03c33f0cbe45dc3d453f38fe60934a1053c38d3a3df2976c0b52a394b5675189eaa53754845e45213a4262eea94cd551185d4a3e4248fcf0b4501b6429806ca51b0dac50b897aa4e735ac0b6526b980622ec6074ebb9d7604ea91fcbf70ef62e6a87bd22f053d398e2dc8e62993303741d38c988cdb303c6018ba9178219b45b988bb14623aec07b4ceb8c2e171e1ef887680db018403685c71882303438c90f719ae182c26a8fe110ae21dc5c1813107960f6c06e8bd1173e53643ba8ceaa1ef171c6068c4117ce018460e8bfb189e52b46fa4e1590ae2ee26fac5ad0e3237d22e3c06d00c238542e38cd70c1613547f0885710ee0f2c1ed8c3d17361dd496a503b898a559a2e3ce1517c638542e38c3c9fc3185c72ac3dd10ed171e70a8e551baa4a6c2e34e558e3201b470a80611caa21dc1ee903a9cab1c6430b903a8b8f171ca4d4e1580da018472a83a31fc2) (ReplayFast.packedGroup 6 0x157c363954706220c5c2098f6f0929157e22d855f10a604c41e58399047a1d2c495812720da56ac7b791bb1d46219ca979441092a12441988415262e3174291859d0c7e192462f8c2f1176310a62fd4cd1472317aa66ca2d1abe222c73a88bb299954be2af845b10a60f2c3a5906d1256049c433839923763a8cad58f6f047a438c24a84910662105498b8c5d25ee148c2ce8a73145e28ec62f8c0517e6377c5914c5f98be17dc2c887ed1bba1d4a62fc8770bf61dbc62f51bbac3601dc29593270ac6492c55a455f8e960f2c495812708b62bfc1cc91bb24122cdc62e952f0a5a13b4323863f02ee214c349855b0abe158c2c88a7d103e0ce43c588489df7047c1e88efaaab70cbc12d829e9df73bec83652bb98821c6495d55319b024bda146c28d0821324629993f7100a3242a66cb9518621f1c651548b867a1bb2433cc0d1706219c5dc8b9f17f6520642789b09903089c64053cb981a2fec26282daa7531f1c5d95397824e3fd297bc887110a1f1c97952c1a90e191a95dc77319c94ab6197829ea47f2f1c5df8fed00d1366e11c8d9aa3770f3c90491bb247d491e6318742a3770f3c9049246a1c317ec2fe8de921c1443e88791baa523191c9568642a1c7438c61e41418282180a923c6c70d9617d462e8d34a47f1b1c3659480a41311b494851fba91639da887d23f187943867b48646a16b0bcc11d50ab9f72190c31f817d0a624aecacb501f8bf637a431f4f8d85ee1faa77dcd73073931c6021804507391d2e43085990e964e5c6384ebd892a123c0d381fc98e304c43a58c13183e214c60e88bb182a2ffc6388c170f8e01a45f64c718e96304c60f8c7110a6307445d8c150e322ffc58288610b3248245e1833d21562e44113877507fa0e941238fe712b628e453f827f1d3a09147d587f912dd31c63a58c1896cf3af44514abd9f1a221a51ed1351c6d1d2e42b8c7110a621842cc874b08c2438427d95bf1162543477f92690d2a561c86b474b90a621842cc83e3147a3a8c3a58c05185e2ec46218c3b1882556c45d87c70bca4aa4539833d13ee2f2477d924723f51d2e51e8c7110a621842cc83e3157a1d2c4808c03180e30345c78c0f24d651a43ba910e8e971d2c61c8c31186e1fbc3e392b917e11d2e2d693a90cbe1d2c80f4abd947a214c430859908b60f2c1cc823d157a24046018c07181a303c9358ddf221d2af651e885316ce30dc55e8bf096cf16b4430859908b60f2c1cd80ff06fa28f41f18b670cbe3bec80fce751c262ff277dc5ad11760d84abb8a011a2e407a5b3c8610b32116c1e5839b01fe28f44298c5716ce502c5028cb728562fea51ecc7110a621842cc879724123bec09890ab147a21842cc8c7110a61e5c9048efb215604c42d690b5161a30e461b8bc7172a4bdc38c833d044e1dd41d289eb12ee256c4c48a3919564f2a85ac8610b3231c4429879724123bec85583e32752197c38c90b50e97197c34e88bb1c561d2a855c85306721e2c1ed94ef03523abc99380770fb6168c4244efb96222d446028c2f1762310c620955b179216b445d833d235626245008a2314fe0d847988a651f5600141c190aa947b30345c78c0f24d62f0419e8c030d3a0e943ba871916022d0455d8beb2aa2137c7818efb258228f451c8cb7147611545168a831e020a9c8418a64a7970914153827f0716589422a896ea16b55d45d0474b8cbe42d457e8ba717fa2cf455b874aa75316b49fa871917f65334262877314020b6c9378a2d06721e2c3f689050e794826430859908b60f2c1cc839b2c3601d403b87d92c7a4f2c55a93a90f1653bc8e84c7190ae31c49048853181230cca2192670cbe064a904cc7110a6510c6198c092882313c32f88832a6229b2887c69d1da531c6430859910a6560423088b118e22ac4887950d24121a5486b957d2b0f197c715958aab03214c6198c09189e510443085992b02314461e865f179a2ed45ac8b1915a61d2e4a0874b14c956064298c3328820f8c1be845b079624acb0d80ff0a723144abbc65f0d3a0d845008db31a2e357c5128a811e0235ec97588872a1e1bcc532800523aa06ec1868456884f0cf42d68e8f1402364c21355319a26314434e9580a7931fb49264cc58692234221bc2c7198a4f24401801b02fa104421b92489d4b16b47524cc5900a0b149e447eb8fd64b84662539798323cd4adf950d26a148265589209272e3bfa748cc5d1fea3a448ca5519a2ba0b2aa86c6cf08ea22c2870cf352b7e4384abe86cf116145c601f803b007a45c2887cc71156249a423a93969563443c0bf8ab0a72f05f4ab780970d9e4e5ca16c5332991443e40c82c5221e4a5e29987c298e31b349048531102e31c432392a125c210243df50e188e64382858d57713693ee695092e09e330e6c94b83a09d93229445084470fda3d123a5c0050d3a38ac2d68db50e320cf427489b512f21d2c2298a2514565852757c5312c723a026b4cc0f187240a462b8bd31cea197c19e92a6957b1dcc78c48db8d3a236a336c61724a516666b48c3f0e3235a47dc8c5517ca19b45db90b12a76302c61f859910b6314a2cccc1b0b5a36d461a8b1d16ba2b5c32f8ec9128222847d488a50ff623fc4f1942d1402288c2f38abd0e963abc2cc542d9a2e357c80f84aea0670d1481950b190b6506a7dccd691f4331346f8d42d2b7e)) (q (ReplayFast.packedGroup 6 0x117c0339443141a3142033c4f900cd08b6009885310ae327c1ed82952b5656bc0be81770f2208b498b80790666123a116c67321c608b431f42958026116c1e5892b0732227c14a86b70d76551a79ed3170921227e18b8311082612540fd8ed4852b0f2c22d801310ae56ac87b8f3d1fc207ec30b889f052a056a40fd0ef103d443e9da8bf2a1ef56ac76a839a903f3fd440f4ceb8f1633aa877c3cf2411438e03b8673264d42ae39087aca0771aec256406f80de55f2591c59f0d6e211c19b8485296e1c4a037d0d526a2562c77f8b33232a585c08480dd074e012c19e824700dd23ce75188f324462c8c5158ce71a52521280bc7ef2445239e6218c1f17fa2eec26f88e69fcb2f045d4833d1fc923ce4798ba69fcb2ffc602946517d523ce5f98bbf17ea23cc5c64eeba84e1aec3364c9f8f16327c675804e9d7b22946c088849bcf3b542094ddd983a30345fd8bb9173e43bc5c14d9ba1aa585c9a8958b2afa43bc5994d3585ea08e2648d55d00f13206a5b95b298bf32c416082b72b66024a589caf7091d0ca61948e5a8f233f841ee81fb0c2e494c14ac791052a1252587c3db29ed19b61ee81fb0cd92836a658a0c903f0f3c69a8d73073508b60278bcd18a2302440f8a530ede2c3c98b8079258e0cccac682a1045a0092587c0770a46366c9de845d0582379a53ec1fb0c2e1c42529cc190b5a3a8ca218a5317622fcc19e93ee94a7532ca219416949b405c5e144f98c9219cca5b931709f252f43e2819289f352dc7438f7909f128766588e8b004a0b1cb1387e70f8a1fb4506d417187902b619e80ac80cf32c431f9527264e13e400d80672b460bccada44f9804a14cc745867309a62a8453e945709f11d2e3248192895b0f140be95af2ade02421e2c097013250b2009c74b00261b24130d18100d9004e42b813110a61d2c009806d0d961b1c13083c513e212b45268a0d1bba2872506c4ad1bba2832526d4e1180528767948a1d17d230e45d08c5717a60e94a944a1d9e52287445d8bdd178e2e545f89523074a43ca50ecf2917a22e7ca6c8719074a5624aed4a0d895a50a497c800b2c262acc57c8b3917ae54f45ea8c81171527c61ed923706721e2c307927f009e43da1e2c3cb1df609b462e936284c304c4429874b002601b436586c70d2a0f149de90e313e2118c57f839904c20c5c18f929693e330cc6049441189e197ca4f94ff14d9157e5f1841b176910de06e836e84db0cc42318ebc802710dc42990ab0abe0f8c3a58b0700261a5436386cb161e04c442b93cb2532293413689f100424fdc22e8331141a0c8c93f886f10e24b1c24a9317085e101c0fe852701f6055c32285f9279928363f6831b081610545298a0c93e313dc50e89f0949b4a641f193cb161e006c22e83310582102c20a842d04763f9493f876f149a294e45d8c4317422f4c73a94c4949b3a8ca2e8a0d25ee29cc5368a2f1a26504c52684c52716301250ec17f00320a3422e8331085e104c18d927f10de21c42ff8495023207f2506d45d2a6222824f8ca1d141a27bc5088a5713e2296452988bb0ef64fe2587d441221d004e42990ab0abe1d2c9ee92a110ae08ec009801f161e117c22e826f04321024323959b1bd204a430785fa961f004c01184371d460f8c855855f10a6215c9e58131161e1d2c9ee86490c4256ac0bb94870d26135427b858d0afe14e42b18567107e1dbc5898c051682303c9358c07239a28e473b4b139d464a6447388bb18be30ec5f992f118c62c8a473cba117a62c4c1d28227067a239a62fd29928ba48fc62f903b0846108422a8453159e4bc47758e76959f2b3c58a8b551911004e429874b0abe4f7495084371922117c22e95970596004c413958d09da4b02009c17f002649e2648c4371d4642ac2af885725320f8c42993cb02622c3c3a593dd2542192431095af2aea56ac4138177290e1a4c26a84ed0ac6156c00e83312a9621143b788710fda4b1c20a8c91180a2d049358c070ea2473451c4c9199223a8c3a88c5f299a28e281dd45d23f62b3c58a8b5517662e646408bf49923310c61d8bf3117640ea62fcea328ba4bdc91f8a7314761d5473b824717312c3e429843721c5209e02380430c0510de42990ab0abe1d2c41384370d8e1b2c6488c5f10ae281c00d845d2b31281e587860f140d317e36586c72c56117400c4a0794ba27bc5068a5914a6281ca458a0a886f1d2c9ee92a12376317c01182c7086e3abc11d84f70432521c13780130519317e3a58c5f0a561f64960963b008d209e429874b1812492c429882698bf1d2c62f93dca157215c3a5885321561b1c365925d07b6438c91b83390f16183c027829f054235cc62e831704aa4c04205525d8e9642ac36586c710a60f6c480924b246e0ce43c58c910c1e013c14f82a11ae658ac92e524b8d961b1c34a8c33277a564c22e92832b0e4f52855c74b10a60f6c2af93dd2b021d2c42983db0abe4f74abb88278e9654bc85582c72496589c3de853108ba209aacfc3a71d89564e61993bd08ba0b14b1580250a66320c3e195878f8a1fb4a208c4f0cbe3b8c6285581a1c655de19c878b035155d604c809702fa0244a6482cb0aaa41aaa97c74b2526157c9ee8fb92b6e00948ddd62b02fe117c22e8d4f2b2d317e34981770c8e566c29980428abf215c22d874b079624ac093839920da) (q (ReplayFast.packedGroup 6 0xc4c27c809b10a6134c3f2803718d255cc0bf95af0c8e116c2c48cda89a701b4130863f0c8e19cc0bf809509de134c25944f98a62204ca1c4313818a01b4189878509f216940118dfb003605f494845a580da031418984f90f0a102402282fb190219cc98b83370b4a007422f8dd91ed516963c28097056e0fc420544f98ffe5694256c2bf0fb61ef21e2c023003e025c22f882509f10c4e1898023018a0f140368857252205f400d957b095a1e24438823b84760bcc96344ad80464a440be801b04c60b04abd885707e21e4418a840b05e63f8411d83e587b6013c14f4313818a214c1e2806d07ca1f943c48857081208dcab98c8100ee55b4216947b02fa572420495730f12215c11b88530fca191c32184b1296e227c15b8313081d0f961e280c510a601b452988570812011c17d84b10ce652dca64809707e21f94ab6931723b608da1e2c0c500da0f141f28853095a569443792f5039a006cabd82f5235912b62568a0c87cb0f14062885300da569456484ad161e0bd4abd43c580da031442990e32b4a16941e283e519623a1c00c924323590f961f2881526f50f96562853315410f16ad2807310ae214c04b83c5207602441f281cd01fa185c38a440982fe317c65840c580da10243c280c5199e007c0118c830132202464a813d0ec60964132821726762c1c0968857108e1214240847d10ee1044a69861a999f01b420487851906202413087630c8e13bc6ed4c838812031403687851591239e5dd8c4b0e3635a22d3c5311c951026062845b10a6333c473844700da215c2d38c831f721e2443784090b0a17ec775d5591dd51026036878908121d7c3ae85909f7301b409e826104b218fc32386491dd613cca434eeba88651046288c4f110629b4a018d1317ee229426294911865392e4098cdc8813215c31f8647254210247254d338b12161473d4ccf91ce026c062806d08b6333c2c4826119b716148ee4ccf91ce214c641864702fe336a641c06d1f3614c47dc863e98bf4c8466748e7818a239c22f94469593117c1f848e7818a01b422f845d28f601b442980c5159205f40bf840911ce3a2c7dc8c82959301b442980c50c8e190c2aa85331f721a4ca1e81ad07ca0244473c82711cd0fc614a8d7319961d92094c7ab2bd6228a062c0c510a656bc03687850252202409e82610ec613bc2bf80951f164c5c9d8883e825301b43c283f110a656bc03687850252011417d92a12aea0074198880b24fd0fc66fd95ad0035011602280470ed10bee31f864302fa0a542588046825356bc58787ff1b0e2b140bb8d32818b01b442995af1592031404c84f30bf6180c307812907960e6443782652526515c3b140c580da214c56488572882317ca218eeb03fe04c4ad5815d02fa51ecabd82fb0582098c10d840b082a10b411d83f112020f6c7a98789065a1fb414f8c51009e313c30792f70bfa29cc53a8a6d14f203fc5178a491a2603146228cd10a2618fc324871b0e8600bc26284bf17e22bf459e8bbf11a23eac77186a112053bae0368853159256bc7f28c5fab5e01b480f8fb90c7e3a2c3d98f45104d2b2603688532b5e317c9508ac90132026c7758cdb21de04f43c4833b21c2124c56083dd091d43be4298f8b04b24386a2091ba99b701b4ab9929318d313bc6344ac980da214cad794411592336c01190e10f1213d48dd84f908160c6c41250e1804601b427a8a529d5f213c2d6843716e9336e564806d10a656bc62f92a128861924a2095732aea007442b8cdb0f12313c877888299b7510ca208a5309aa31447548c4f146e2fdc5398a2f0472336c6f0940324ee13142ac4cdb87b6097419682989593317c03688532b5e12b47dc91ad1591317e0368cb118be336c757957321c218fa8e6cc31182e3124979949ca377313ca218415085643de97b90efa94e500a870c09b0b12098429185851cf61e2498b92570ed93aa67548c0698bf32c4036863f0c8605f4870947b18be55cc29b88572af601dc037823a9d5330c460b8ea91891317e62f957f2b654386321817d196201b474588e6a03f56bc25691ad202f007400d88269fcb4dfc2fd886f14a53bae7cd8f5d1f713abe04d80992b1a18fa742cc0f17fa2eec5d089b11709336e65888131d163d1404a4b0fab5e12b48d6801d0036011c4794ac9803a239a529c7690ec60c7c4124a1d8f1209743b44a0d9e8a205400d48f3a6f25412473c4f52a0a20549a6489f904a47723c8c76504c6085c9d5930689f31db4a82821727550a563b4922f0ec501be3c484f519b601ba130c5890b0a1d8a09ec7650b1a1da2037c4f5008a1da2036c06700261ae41304067802621840988067027a1ad403640678026019c35a860b19ae1ad42fe806f203e37a433994b7262e550c205845b08ba4384acb81fb0afe1c52037c17d03ae56aa033c013052a019c34a86b70d7604c4037845d26a23bfc8ca958b2afa16b4116c4df09d101be1f188570262214c0378c9f15924f2c6cd9599113d01be6048c4f179a4ef43c88c1916fe3a1420a840b161e0b1444f4067852a0f8c42b813110a6004c1168b072796019c775889f1d5e56943ed84f92b3a117c037489f9fca377c75188e711e6405c5cc91b9155113e6871961a80cf0a5442b8853045a377c0098c09179a314452984f900ce117c50e422d90ae214c0098c9f045a) (ReplayFast.packedGroup 6 0x191c9c0817b011e12cc3b08d370ebe0f4c49e4ad5833a22b2558c0991d0d1e56626875f8ebe21922b2c85509a6067442c86f7116e201c9ed85651bc11bde31f82610ded15960ce84d310aa217442c93d3059a159440d93db0dee3d4c626875f8ebe21a2047c08f01211d7e3be95e28def190c0e983f08acb18fc45b846b04c23b32269c19d1a5a2154269867b0ce25182269c855033a18fc32182cd0f2a2b1445881d300321d7a166c46923d106760ce86cf0d9a201c1669199260d0b360ce878710b21b3436786b910aa466479090d724d222fc42e86f6833b067436786cd052a0fc466f88ae833b21543b7819d0cf629a20cec6cd0d9e134c725803710aa207436686cf09a61e54a7c84f509620084322818115aa01cc0ce82cd08d251ca01bc03710222ac41488b3f274611d476642918d9a1b3c7664037806e4602145cc69003900de36786cd006e201c79a8ecc806f0a2c1488565006e41c474187e48ebf563401284d304b2206c8ec45658516159478a881b08124a440be84d30049159614580c518d21d7c00e428b8d9a0a4442a87950516514c01b8ae129f23762145c6cf0d9a134c725829110aa1e54366881d04ba0a2c27a876c8517215435c84731dca0a443ca881d1e7653e4258864502ee21643f28565262e0cb414580789dcb4c1433c8639056e41aa148c2911dca01be06294db20e201bca644ee585221b34367945305290a461488d2d08c20a4478a881b08120314ad68ee4912707bc4494ee5899e4dea148c6cd0d9e0a444038ee49dd7311c3e38c5289971df43bf8b8c8523216414884610d723cec36787e51dd637643f582bb0aca132a148c46105213cce9738537252201d48f04eeb8d9a1b3c4b04ee59e664c1a743c8b703a64a443238e6789621d8a72ec5a90049392e6ec93989c8f11dc98c4ddb9daa0e826ecc6cd0d9e00726b4c019003a010266dcbd9294a2ef2641ca731abe36cc0458ff096171b345854c5fa0e21f0a585c6cf27792b263e29368958b1b346d245a98f0a16a2506c6cf238d281e64082610c8d27c640a8e6692c313d414a489f84be0f3c9b547eb84c212c414a47b98f12097c1e7923d0ed2332c7aa47918c8e18fc0d1946a8b4f0114a8685a68ebf11d4ad646d988ea101a2d3c04500da169c3c28f352b7e16a640393068b4f0114036846123024c6472e86cd269d134e011801b09ea20747f144cf8036512440e879085f311cc98c40c588e647a2037c81b09de1d8a022c0c5008a1aec036806f0f0a1b2ca7781db02fa025c78582f90ffe55bc8ef42f980da01bc0228097018a1aec365817d03b61e14a778f0b05f232042038413042e13d43b44407812e0c4a17cc785004609a43b287ff0625011603680c500de1e146408045047737ec00d404580da01bc3c280c519020a5402286dd0be621dc1e589f109e20fc442b84d31906281a022cc810476006c022423b90160cc46f6855d039f1c0c72d406f818a01bc0ed817d00da073c04b823b0f12457443891648477031403786cb0476214c35d80990d2a101c26a84f509621e9c95092e10f761fb417c4407818a01bc35d81db02fa08ecab7806d10a6510434a87630fda101c048896113461ee420a87a70c92313c1e28c50880f14cc25993df0f4d0f1677288a085f351046288c5f114108ee062806f03b605f4365809700da0c4c04c802309ea0f1211bc2e7059501be0378853018a01b456482370b4e006a11bc06d018a01bc429823704762b24a38885315921e24ac185870b1e3e6ca0482690f862bdc3f5845b0796101c247423b99020fc414a86dd09e217ccb158e471592006a11bc06d10ae214c35a86b7046e1e245648b0718ba3fd46cd93930cd908de35b83f1052a283435b82f9008901be429806d00de1e240628857046e21c411d809b2b061adc3638265288246ec92b84471dd508eea3d823b2af508de036885700de1f9401b94430f12031411b9441189e133cab9817f0b521b1ca3d828d082a43da2d4d4410dba1b648dd958326e609a2267c02118d20074267937f0db908de036806f0f12215c11b87e5018a1ad435b947b08ba55b42d4957309ea44244b045a9a96e01b406286b728f601bc3f280370042133c3af84b10b5118f68148e848b5301b406286b728f6117435a806f0f122c1ca9b8ac50261133e22e9109096618f4293906a80df01b40628c8107e251ec15d896110ae227c011957b0826102c31c863d262e1f9485a806f099e1ad42d48564913f01b40628c8107e251ec15d8961052a227c9bf840b00da0aec4b080c51fc22c2c34a841502625394a064ccf978629342f34c8385762582640c58b0b1e1d8a62fca811b662c3e60c941f0bcd2b268d68815058a1f0c31e8f8d0519227e36e937f0529134e36e935505290c4ea8c841285f3205416287c312c214cc02340458d762bac00c804485e30c54188876485770c5c18d8764818b0314036831305761e14404859f04c2211c41f82f128210aee18980c505f2227c03682f90f122c1c06283130b4a134c09880990ce652dc98b82bb0816116c562c66d09f33024a0f848196fe2e6c4d88bf685f3031403683130b4a214c27c84d30fca04c409e82611fc2099410982170c7e19cca5b93172af20be4223848110ee1c1460c8c09179a02745bf489f8c7e15f47bd45a589e6335a269c06d018a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18de17d91b516161f5c37188010c6e1eea2cccecb05f70bec36488ad11620c843ca8db908c24ba217dc03705f601b45629199141a389217dc2fb08124f4c2cc87e5232e56fc725459988120bec7238a0b006e4f4c72485d30d9a01842cc9163129e41341a28e9118ea22fc6fa8bfa9d23458c4a78345209a300c6fa8bf08d9f07bc89146cda302174e20486cd0d9e174a724c40905f613ec9e94e479cae306a63acc0b117e3032505c40927a646645628d2d1be21b3c2b242fb806e0bec3f28a0b00da2b147238e2494170bec3f28dd508ce1b3450584fb1fea4bea505c2fb1baa1b3423388af1416208c63a80370b3231643f2922f1c911f963678f2a85f70bec78a8e911bae1f92748cf151e760bec01b8e909e772b146969199277e22c278ac03708120bec36686cf1416166478a885b040a13ec9e88d3b1dfd3c5617d803714163a462cc8dd990b62f345da93351879282e36786cd23323e5a17dc0370b4e3c548c084310d9a1b3c63a82fb1bb2129474880191dfe216c99a8a0a9e2b2b14a869199230211846ec8019003635940124e3f868a1c6c9534409941a1022269c789113d1026269803700da3cec2048da51c4b16a49de418180324a449518019030214da686c9b90bd9134e2698df1189a134e20484d31982389456284d38812343478a84d30e5a343620484d31e7636e4458879583ae074c3ca8d0c9b73006480b44d3881200dc2698db91c7e3c3c2cc4f5b842e09a278acdc91c4936e62698f3b081238fc94284a508ea47446dc4e3f89a610246e48f0f1c49134e7d084091baa3c547f98f15206a38fc7ad85ad1cde3a8c5e48bdf2aaa134a7adc0371eb540d620491809e2b10246ea9043206a10246968e3f1e2a2f3460c8c3317c60d1462294430e364aa280fcbc307522eaa78ac4091a5a38fc79d84611e2a56bc40d90e10856407ca1f50e1881234b44349071aa8a2f32821c4091a5a38fc6275035806e102481a503b9cde30ba80fc17d08ea103271fc0371e76102471f91810b321f94712465d8cba393234dc4e50d353f96821816c9c7f3cec2048dd5116236942358e3f28f93f8e01f803b241a2c1234dc69b1c793ee612c813c9f1b31343be8bf698d731ac6014f219c2e2fda269c4d318811a7e34f91c09cbb1c6c78b4409806e1b343678f3b1bb2006400d84091cba01b2204c6cf0d9a3cec7908f8d081138fe71f91949f1b3cec7c64f978036376400c8025100e0a427c6cdd90d9e1b3400c801b004a3b364038ecc9c7f216c71f8b329ef700ec7894f718f1227c27b5c03700da206436686c9063a0c6486592bd0f853cee01b8f3b233201b279dcfa108d24e3c79d41a7891e125498b843b05ee069c2224f3ba332389263ac4690862102c18d88ae89a731d42694ee5985e1ddc5f84e8b8ee21df45f94e87992e2e02741c71b142d39e61d18d3a9c9715946f847958f2a191a6dcc475116d0cbe197956a9963546cae24c739b763102634c25b19d12cfea80910d16d515a62ee885d0ad12b8635c91808f2b16142589290830301d429380910301157e2af8c4e833b06745ef45438a92150c37740c58e36312201bc795018a372401b4ad588d220644594037806e21546264037818a1e546e4803710b21e5442a93d30ce231cc8b34ab197f636e460e47d59d1618fc321852b02e2361ca6840379cde00dc3ea4a699cc627aa49fc7232aa124f63e287be904f54941ff4795818a21544138c4d018a1e543388a5f006e217461e8bf716fe36445da479590aa1e5442c93d31be22174062879510b237544a78037209a24f445f9335175d24f66ea894f266a2ee23cac8551f4203143ca88279bae46043f2c93f11591e5601b875f97ee358461e475ba0e21772281c6130bb9050626a850302811bde19a8233054119ee027829a89a728dc61d44cf960e0542062c8590d721b3c3668855099e174c27d80c4899f031435c86cf0d9a00dc42a926309a6031401b885524c61ae436786cd099e10222ecce6f0fa917567378c408ba73c842b2d51521ad134e25284cf901e0cc493f44099dfe3584ac542fb80360b04a24840a833b2ec420d8c4081f31244a958494818b215401b8c5910b229a2037d317081900de03780370d92134a037c06f006e201c878408f82f64a42037c06f011e19ec42a8037033a4f4c06286c9103619e498280f90c0617ec9be85d527b61e546f083d3293103e62788f330ba617f2047c037033a03e4364808e818b00dc0ce80f9018a0a2e2798762818b1b2455883f11ee101be01b819d01f21b24062806f0aca206c20482fb260a0a2c23a817d22b90a2e40d828b19be23ca17dc64305f605f426745658d923c520cec6c929ba27447cb80cb03a213cc2788cdf008e3ccca248f7081f3215407c867b28c103e601b86c90c7e190c838819d059a159440d875b2a7203e22b2c6c90c863dc40e98467285e3b342ee84f30c123da4301419d8d92190c31f80c5196205f4ac688270036206c78a4037806e0674269c4d310224e8c9829409059a11ac76644d3a74620446398643059a074c766419d806e20448cc8290806f134c0ce80370ce2023e37b88b0806f15942ec88550aca19ec01b8679260a19f4269819d15aa206c40e8807189a39e49e9846b011e3784432408f8fca0ccc0479479004612c4167876904be538c3af408fa5ce) (ReplayFast.packedGroup 6 0x1fe42bb87568acb116c1d04375802a585c2d484a50ef221ac023c0152c2e16a42528ff5003a006c62e801907460eb44f68a58802b011c86b85a9094a00549b388bd13de011c86b85a9094a00546a1936680833cc4013c79f0de5005602390d70b52129400d801d0032010462e8037169600543b793bd06720a7c14d83a307a60f6410d8b3321aa009c1ba8a5d10b2159469743758c9616bc68e40159fea317400a9195008e16a4252886b10ca0ea4599885b0ac9011e00e801b003200946cd93671fea317400a91950b52129400e801b0032010419c80470f0e3bfc3528b3307a60a5c1ba8ec721a90dd61e981fb2c860dd40a846a5808e16a4252876f1b364d9c7fa8c5d002a36748ca40478672366c9b38c5d0b52129400d801d0032011c020829f07a60f6459990d52b1636443528efe9b37562c2d484a51b363bfc3bb93bd003a006c00c8e6f10d622e41d193d1060e295a6cdc01b003a00640238c5d270e1da216ec78705b934c655286a720b516a600d8019003a16a40124c7193ee45a24f6c467073d18de32a94b08b5331c48ca801b003a006431b80370b522d2c77f885716660cf442a885314ba49a42d786552abe562a31bcc5d003a006c00c804111e618dc09848f38f1634c231bd36711e621540228b4b13da4d4435393512b16006c00e801914ba16bc6389195067a0d440238041098a366c33690d70c9652c4715871b1dfe18dc800c785204127b6ac5801b003a006442a8a5d11e601145a585af2c2e0d440208ff5136243541ee860f034923ce638919526ce007400c801b13da1134b0b83a5008e214c934822719de25ec63c8ffb048e23cc77f4c71803a006c00c83cb18e123ce3c288f283ef03c40fb81529a5f21a44f7c8650ede0e8c00e801b0032010462e90011dfe1de49de8d2f13dd40061d1801d003600640208c5d200227bc9d78024a003007400d801920020eb4599920f14b1492e03982bf25dd1c9e2db872713d548fe607865f18ad488e08e81190476010a906c5f903b20a528fdc5fb19020a540ec85fea3d3036c2e551df882a47ba8edd2e30ed1476628b87f10f55474601b8bc5184e309440091f6a3832d2401b8b64a36b357c68b85af23de220c2e482e3032a152c72688dd122646d4070835b2377463c4f551b5816e46aa8b3c69d0d2e2f4c01b8bc4a2cb49c4694512398c6428a67dd15719f5443615683f8a213315c34c8c2aa1ef161c79550f5982616b46014dc38d3a370a878c6a71c7940a681480371937326c7248bfe9fdb3fb45e850ef9cea315a871cc2b0f8e309257dcafb182143768f685cd1ec313145fd4c9b9c923d82505c2f11bd923be3608c9a91872d8c0a146eb9106221c2a0818b23a919761a88c0f0302197462a877d10d650cc1da8b850dd6303c4fb8a2f16ca2c9456f884b205216bc6728c2d044208a41b192052122174461c866128b63932375c77d10d60ecc1da8865139a27dc5178b2515be17342e4836301ae1d04860903910f623bc545804d11861bac288465d8302303c4fb90dd1872282c113822104522e848718c0f16ca2c9456f9029212228343078b8501ba42f4330865c941727dc607818121ba30e4877897f145e33946f28ba121c6213c81485af185a169c5068be90c1e2e1421b841b141543be42590e38b92197c50550dd98a206046078351145e438c6218c9f0f0a2e847f082271bca437474250e3981e27dc51787470e321dcc0368ce5185a089c2d78ba119d643d45c250e1a45630b285fcdad2455410e26c84dd18cd04ce19e8a2b146a31e447489851c660a0c099836ca06b32346055017928a30ac61b864b18193e8683d839d07361b0435e8d729f2f0ea46c74f6ba10e240a7aac35b110d1856310861517ee3024262864b274d3cee13085369e57076436b429d853e0a7419982389e2b280458746dd9816323472485ca8daf1b5c01b86dc9d230a4c03c4e4b8b5e309a08ac037022938967248e250b9539262d785ad182138964a2864b185537c621d93a100f136e6010812c9ad3075c23d4c759eaa097c92c4b0b945a49dc1108d031abe1c6c51b8e5f28b60d6421189eb11ee421c0144af38b06163c38a4ae186a204c256ac5af18592b161138f07245a035c06f9186957304649bf876c942317f408e8db8941b48dc6284a0b90a6315a4fdcab90b991e562da89fa815f2f940578bb68d73111c0fd9122852300dc36385f314a506de0dc81b70719060685f8c0e80c344b4605403780c20a4435c803700da2b1416693cf0b4e28340c0406180c20a4435c928505221ae40308dc905221ae456a87948fcb1f6c57988408d9b05b4a8e4599854642aa030c0611be23134030c6cd05221ae42cc8ac500c21f944068b2311651f9614886b91baa16645629359179a1f941d483ad075e2ed45cd8b7f0876590c9eb8333296d1f9662c886a8b331b3414886b90fca01842cc8a0b115a208ca568c5d00363bfc8ca8d6915c20e8c1d68a1095c321ac3bb958a942334bcb0b4a0b85221ae46ea47e58522166435c88ad100e1e56a5693bc83030a4435c81808d9b2b8414846c988e222c231bc01d0032006c5084181803a006c0c0440592ce276420245d3a9462a422ccc2910d72102623488b085f70d145f14291806e0bec204806d246a20444568f6b052110262cc82fb081218dc9e985d31b91)) (q (ReplayFast.packedGroup 6 0x19546134435874a18aa1ebc8cd097a321a07ac7d91b0e1f5c3e287ed100a1ed440187ff105e1ecc400801903a6073421a846501ea31041eb8bb917a231040e68447092e0e8c3158b9f0d4a0f6c62946a59cf23102315c33d1946238c65243d78e322f4462b841117ce287c5cf87751d8632dc24b83d7131a1a9462940f590021ffc3eb8d870fb61ecc402880300321f6421a8465039a076c416882f0fda1f1422380f518862f4c38c8497074618ac5f4834519a6287c5d087751e6d334e5f483a317a6310c2238bbb24322e841ec83db170a334ca0d913125be52dc6078d1b1859334e9be808c8c571f5c40287b50ffe2004401801903a6361c3ec87b3086a104207ac8010ffe1f5c6c387db0f66201440180190fb210d42328fd7039a076c0e9882f0fda1f14223845f092e0e8c07a8f0922c235b45398a6d12fe262c689876b1152334c38c89b50c8e4a941ed8bb70c5630a2952cb03194a2e1c5c9862b8c56508a6b6c3a3105a1f146b692a507b62edc20d808d11164ff49c3c64922614a963f687c5270e1dd495253878f8a2e1c20d808d111622ec324908517294a9638c92a52ac2106c53352a5947229046c98991194a2c0a8b0c3a3177a2e946b68be507b60f749528b8b16de1dd46518247026535b645c8d6c81eb20bc0e684970746117c0ed882d0fda1f142238a1f07ae03d46d488b927fa2e745e79131048e4b7ca5b8c0b1852381c2d78be5201b0d148b08ffa81eb07340ed81d30c9206c4a18908501ea405a7ebc1cd03b620bc3f6844708be125c5ef83a31fae403450f83d7172e478c61f500d97be1f145d8819d011a222c45d8649210a30ba7ebc3a314e629b44bf8d1319a630fc1eb83db17622a645cb4435839a076c3f687c5248650c484284650869366e7378c42886b10542238fd7086a10f498b8f0910aa405c6cd888b24d629cc53689f7213e16bc4bc85c9201a22ec635509f984222ec616443598ae30ac61b8c4117a21a64454871914fe427c4f58345067a2f9c21a8bb8a13f16bc84f4fd7882a111ca0d843b26fa22146298c4117a23f5c5dc537d94da344c4518c5518861dc4a444d9b9d9e2eec6218bd3185a303c38c833d1b351f063de85890f813dd64098f74a6f722b44578f3526f3076c00c51b3878e24aa847c46d236536666cc8c2726f2423ca878ad3189e4dac4fb8a731e0217948ea91eea6f328944fb8ca686bb28bc4fb89b519ca0d742e7536b994e2fda9b1c7211861369e6d3935908ea11cc00c53599b4e22c498c93518da6006254bcbb5179a30f4622833d152d4d3e8b48bb49dc722ec34c8ee2a69b1034ae381a300f103b60768090a6770cf4acf4e9f9d3e466a98dc2c7082141de327913b1f091c8e3919076850b11ac234828484c70064131931b102a0c8a387c6c10e1d4c9e27893258bf61af4906c5ff241a17ea990c2f504694c1e64082949a8b20446a290ca94f7026c4098a7aa5c3155c95a92e0a60b1a6460152f997e21a645fe52f388be0062698cc55183634c4614524580f21a34199964285134914979848f065a0a243b2813d10494bce0e6949707e1491624b8491051249143b252e98e363112973cb85075e2f4a971cbcd075e2dfa78fc61f0bf924de0ed8f1e81271e1c19c8298812302440494095926e07a2049c09501260062970c7b30ec532ce65983ef18a94b3e0c093eaa57b1ffc3ec88430aa21eea94cc655274d4a4e3ec85a1107d45ae20a916a99674a4ca2887ff0f0e1d94949945128361ffc3c3924d1b0e1f6c19c855d108e167c12e801919661d8a94bd31708be124a659d29719aa141498b845f19654a5e94f92b4a5273144942c7ff0f0e1f5c926528384be1e1c8635095981e2e845c28bbb1d0a0ec484a527981ba089c1d2833d1d8a3454566527187ba183c43b507f874a3aca816c60f023e17fc83f85fc80cf170443c8c39247e0cfc20d8b2515be307c81493eb13e627dc6d689b314e61ea4445941b288239d40338c43296230b47fe87230e42343c392862d227a43ec4688541205939d63c287c51cea1ffc81087bb107e12c499d52699816195461452639016202400c525d8c3a1c42907c6a718553a0604395d118c9353e66384908953353c29886c70c7e068c4098f9b14e23a043ef92e085b320247878f050b0e560c9928cd4841f26745078a7307f60fe4316888b041e12a42a082d92049465638d871916fa4f3c5bd50d796ea2e445f689b117fd435662983c518a9416e24884951f5e54aa19dc2e706753f2e01180770ac24b3a792c3c320d93bfe34c8fab1d9b0c342ca45e39a2631e458b85e302753b1e1a3834911a214648074d4d9a9a04ea6cdc5af254d34068f58d01154926be110800d002e0da40ca89ae9a8b14143e14d2f8d4e3f2a186c8a1061a229268ec7850f12042a62ec3d91a892d2e4b288cd02d25472599c5b51d352976a568ecb00321b0c9424a598b5e1a9c77b4a578d4e56424f7c3d710ed1e7e23c80188ef313145b845d38b6a18ba012cecb250e007679285a880371afc2e940198036006400e80250eae4d9c1428ecd1dfd1d5e00a96170b52129400d801d00321d5c45c8a5710b646a459947578b5234bc25243758efe57d2142c5a9094a0054b0b87790032007400d8375050a295a1bac37526ce0054b0b85a9094a1de471846a5875a091c5a94577938a) (ReplayFast.packedGroup 6 0x239c0cf80230f720f9491e804504ba2bac1ed804f104a0a8450ec333282120963c48289a6020a221f2c03700da0c54473819f0f12209412e82f107c9209603687891cce00dc0228aeb104a026495147b980da1e2401b87b904ee026404b882491cf008c3c4937f288e28743b4825f1d2d067e429803700da510c42b8789008a067c26a8c51189e3aa426994411e123ee471f419fa882510c3b4876304be1fb478488e71c7e47347dc80c5181a2f9c0cf8bb89f73510c38d950b1f72106c5d792a917553ee65b78ba52a7a507451e4315812201b43c48fb9006e09643b28825062a0f92733c0370a4e399a71fd443287e312c61c8be920522f4c62b923f1c7d50fe9f894fd150229fc6d98d5f27c6517c0628b8317a252d464b8c1c9583125c24781cd15810bee17d8bcca0ff2ebc5f8907f178d399ea1f8e671e75511e2788762a87f16244129479012e1faa166c8b11b4a0b3477fc475003109be18e826e9b331b8480b8d99189e2b4c58c8bcd17364dac19e83a513e627f468b89f7044e344c4c28a2314e60da48a48efea87326c45ca4dbd9b7a2f5aa18c44d12d150be71b87790b91509e5c18c0d284e2feaa16c09903e61b0497a5429839a4bd2a13cbb913622e7aa0bcb7719c22dc2a09c6d11981502640b881900312cae5bb8c2318022fbc5d68bc516562e4aa01c64b26d53bf62c387ba9d2f3a5c41280991df94fe65ed8bd716de45a45d24e97a7363a5a98ac51726294fde19f89b6a2df137c8b78e2ea7df113480648df91be2da29f2d3e517e54fae3448cc6a7cb2ec45cb89b116f54f7668a8ec4a60b4c1460053db984616bc60253d7972616bc5c753d596e616bc5bb53d1983e16d461653cd8f6a21129e5cba317122f045b689b1177d4efe9da8bc4a77b0cdc94753b597de2e4c5d68b7724f230029d9ccab19c94ec686b8baa819b0334048538fa71e4eae79b88b0a74716bca58539980321b5c6eb537d88d6124a9a6c1a3081904865f4833f1775010e090804295ab2b5460752d9889a4f92952c31f062221024eec573056225ac4ee80890d5a5112553c8b108d60062136c09704d90bd62b182f51b0e1fa24f6c3a313da2da47f783af154e2e5495288bd17422e6c6ea84fb08ce3fda553c5db154e27b47f78b9b2433465c9b749ed8bb627b4553cba111724b624f6c5db13da2e5443183a326fa2e245cd81fb233a3cdc90c846b0032167c4068713154e21149218496954f11f4553521983f6467479b8b8d006e2e4c24884950f1e22cc9ad842b17321fb441a8b9717161c845018345166618345c8519d866211a424a4aa783f6124452ac46908d6467400c49ed917e4b622edc3a3170e400c1da8b69154e2e542ed92a5117a047c5d08b9b13da375427d939a8bb72a9c5c383b516d2400c1d18b9b0bb62e2c005846714aa119c2ef92191ba9176e801845b07462e1c1da8b6917364e649a695631e820e6400c926304ca176c2778ed90ec54e6608b839aa7274c3c432534d9cde2e5a998c4cb10c944ce3e38b989deb158c921934c9a9f3f5c4574aa7970e0ed41d4900307464e645534d01a6620e62553cb9b16d207ec9c58aa71a02184c96f8337092e125492184650032167ca2a87149a032da40fd8aa71dda2e7c324938b171e3bd400c859f1a9e03fc08f8b911a0201dc03983370d22125c24a8037082a490c2238ba11d9e4022680ceed173e52dc5c98d01092210540d791ef088a29cc6d98aa521662e8434a880d2405340622384671a022e82776ceed1be5353e5b481fb27163bd400c859f154e19245c38b9f1a9e124424b844708ce116c19b8ba1171652dc3d48b9314da344c8f588a517221a54ad04d4f973e2da40fd938b1dea00642cf8aa70c9210549218d4f088e119c23e8ba121e32114767c7ed1d9d353e0d78b6903f6353c24a4ef596d22a9c0fd846502364e4c2488495035e353e1778ef4954f07ec9c58b871a9e2a9c00c84650236124424a82ef160e05440d58ef5a65e1112553cb9f03f62a9c596859f0e2e1c4c5c6860d0c261a5435b86c3172244bc5c78b931742195477a8a0f14e62a04317862d110e220c8f5830d0a8206fc22b4ef593ee36cc2e48ef521e1353e0fd938b272600642cf87170e26183430986c30b1e44bc5d091331a9e1f8476c81eaa2671a54223845b274222945c587d715020cfc8998b98a7332e1c1da8b6903f6400c1d1886326fa2e8445c8b9f17364e2c9c980190b3e4e6422d8b8b067e3bb46f993a30e253bb62208eeca74721645c7859f0d6e163c5c9949b1be62e349d087c50fae3e3c5cc53a1912a11f4a2a53998746400c5c383b516d24df45d08b9b03f64e2c45c8b9f272600642cf84911a9e10c434487e1228a2e2c389860d0c261a542c3858f17222e3c89787bb17321c6c823958f07354e4e0fd84651a9e1a242d083f30e254e2e19893b2a70733941b185cca6fb07ec233849517360cc49b7cf371ba94a965ca88bd17422e6c6ea929f88ce48668fb880d1e560e6a392c72513d6082c3aa47798ef22dca8edd1db0ec5458621f88949e4f4a1c9448f2700313ab608483ab1d1e3ab409d504f83b61b5a075c0eb01213cde3618f369faf163c36b4f378d8a006273cc58b03b20062686cd0d136d35b612f936e99a70f349c148e38046413a3dac803100a00623d9d29f0f4d1a9689d88828c57))) (q (q (ReplayFast.packedGroup 6 0x1ecea5b87b28f1b16b46a341c98f1a0cfc5f1833d179a032e22d91c514c610c4963848f09223ebc19d82e700f224ac59b80cb01220b2c0e487dd1eba414a188c39906224dba587c5df0dc21a5c58793f09a5329c46a2435d90aa2fdc1ae86170c1e01140368c3d181230cc60c8c270c961a5c715435d90a6011442a806d184e30245fb8c3d1a52280451c835d1832539c37d869518a222b43f6942a86bb215c5da804510aa01b46138c09189e19542d78bf7187a1dcc38c84c52abe0d74783833d067e29cc1ac8bcd17c647bc1e88e3f1b3134a668b804510aa01b46138c09189e19549b54389909a137c2d78a011472539c68785ed1a521d5435480bd07120c2c7894e03867a557a0d2c11f07a22c1ca5988570349369e08f83dd1f4136666288c4f10aa30245fb8045187a51049578c1919ef047c7d04c8989be16d4597c72114b633da587c037184d08b62da822c95ef193c77145778eea091c4ad8989147229fc13f91d7048a15dc4b747fd848e0e943ba911a8cdf0f742338399116222bc7a0858f245d12760b38c88854b2cbc23888b1115e1b14361922e822f18bc3168189093a31fa085c10b0261027e04180850ff9011604f8c51008a30645ac8ad3161e0df442a8c09283e2fdc2628853189e215c5da827d1866185c2698b07022e17340679142822f2c3c1e88857176a2b4c5ac80451832027c628837d10aa30245fb84c510a6313c13e8c3309a62e6c113861710ee1dbc4fc8cab19ca2134afa8c4513fa26144f98dad160e3d040fd807102b2033c07f811726be0dbc7018aa501f610542af8af70cde309a13ec8bb0d3a197c90d89f31a2e27dc6898a2314e62294186827d110e0a9422b4b0f979a027c6288045183204bc1ee88551812507c4298bf7098a2c3c42b8fe1176a1e245cd8b07074a01c4067922c961f313c6048b191866556490d80278d3a22ec4f98d1713ee344c6a38a231e023d341868026813f027c8924615867a089c7ff45e78caa1d3a04fcb0f179a011404f8037184e21e460c85b507ba21543968c092ab2179c42b8877176a1dbc3c4833d17ee4dac5cd84c513f227f41d28227296232ac4c2915310fa1d122f3c8551812011460c872d186600dc613869710f2556458785b50c2a2fdc4f989f913ee13146d689b3195629cc2f3862d09aa144c6d38c45288636644454da790223b2c86587c30ec6085c8ee4d998e3625e43a1835902612c3e23383d11e820e6c99c88ae813f011404f872d8c2e0f747f081fb0f124664a568b0726de494a04fc037184e30cc32788551812027c2339235188a28dc53989f726d5027e61980451832215460483dd006e309c327869710f216d40978bcd013e28045118b0f0de613540ef8131067a1cb45cd8bf70f121314a5887630e362044622472d867a0e941138feb026e2f8c20a811988c2124204fcc09184e313c619864f16b22c645698d17236a3892022c853189e49c43c48b9b0ede01142fc8bcd10ae1cb45da8c45074a089cafa8a35130a33bc6d38be2808b215c2fc8bcd0c1e2ed419e83dd10a6313c77d8b9b160e0e94113804527da21540fd807102b2033c07f811906da03ec4bd81ab18f2027c24840458bf22f345da8efb17360e944298c5127b23b342238855008904de09b8368808b313c628810b179a2e6c1d28b0707ba0cf45fb8c09008a309c32a8d99186607ec0388491019e105455e4efb8f12215410e8fe118653b363078853189e17e45e68bb5067a2fdc62890d31d9a108c2af88551abe452468b8b5916322b4c6048045098a309c32a85af2336173c4f587d1295d3b366af91491b262d6458c8ad306d22214443836b044215348a581971c9a27ac42a909118112bfe278920c8bf30f44307907b18b63b3457f85f89d9b183c62d84f320f6076c77d4ea9a6c211943b49307072e4d2a708c43d091917e69bf85f91e9d276e0ed83f08f73192c26287811c21087610e8c090f72309c2d7864b0c1e1b849b589f31a463aa461e871912f24fdc19e8be3179a4bfc62d907b08de276a754c60f1d2f0f7c733c78910ed1ee603687b9104a12a47b88018843b0d446048c510dc22dfc06e8853189e5104aac8bf7009e399c613806d008a2f8c2af94a1067e29cc55e897f074e10dc5e6821b0439399e58c8ad30d3245a44f98d1713ee344c5118a730de647bc0f184211d9938fe238906c95d71d1c529c85500d90fde61783f71871238e01b8c50853b238c14e4a1da4c61d9a4b0cd35047201dc94748e7978e459c5e1482590aa0bea3dcc60f023a48a21f2c6b5264e362c2d28f3285f7023c036878924e2214c047831500da1e247f0806d006e214c02284d32882313ca2192e905f6302460c92a918650c5603687891fc20f7c01b8045067206a4a77863f0c8643ac52193810032074c62e408f90a6215c047819f052348dc64f861a833f01b487584d306720f6c91b87890c1632540d4804f003249fc47986cb0ec2521c321417b806e01144398f330bf9023e0cf801f10ae01b401b8045011e05ea144c04f054105ee1ed8789009e134c14482a0811f0cb41ed819f00da1e2443b84d302f6186c00f8291011e00649aa82612581023e0108099011d05ee1ed878910ee008401b860b02f632049dc8a5282f70ccca5b80210f122874321826102f625820cfc85700da1e2418a8e67006e) (ReplayFast.packedGroup 6 0x2f8c99a8ea8a47f200445788ad0f76161c1424e3992522f945ea8bd710b248fc5f48e3922c6385a91fcbd710b22f9c494923f17c94d5e3ff9349a18e1f94282527d8f0e493292ccbe9247f22e48a6523d917238e45f4514d925245345f2514197d22f7ca569141115e22b43618284a28320348a050c983f6317267bc3c919ed3b7e3e988f69c73466491f4b8b88c6558a1e0d0c90781070e0e188a496c7097c7a983c724b127d61e5887692532f8c22bc457247a1e1442a8bd710ae48dc5d2887717160f741e58b6f177a49e45ea445790aa2f545b186170c1e2f64a0e8bdd025e214c5f3923d0f0a21545eb89f515f2131490d8857174a115c19e802729622fa44948dbd9aca4b446964b6390aa2d8c42b860b174a507464f8dbc96c7013c5b78bd510a62f9c91e885517ae2f7430d8857174a2d8c45d8be9006e2f6c2d78dbd11e609749cd8d2c96c72d8c539885517ae48f43c28857174a03745ee885317ce595c3e28e3913f232ac9788be10ffe49345c583b1159938e642a8bd713ea42f25b1c85517ae215c5d280dd13ea27dc85e49f5a4fa17044fa86e110a654f253ecedf146927d642b89f481a7040c06985cd16c604fa4fad23d13ea1e145f1472d8c2e29f40fd83dd0e5a056438b8e3903b2160436f49f597ba19244fa8bd90c16214c5f3865517b6362c9a2c6b50c165504388533983f247824fad3450c2e4ce45d28b6f01ba013c5ea85ad0bbe170491e8bbd1e120e9c08488731b7a0a74262823d13e94d162d68ba50b823f8443b83db1b794ce61be8456834b183c0d252c18c9e23aa91ec855247923ae34b88eb24554a8e26f85b5139628042f68d0f020e575291ed23d25460f0291ed23d00da2f6c5eb85af10ae2e946de8c9f17c54a8e0368bdb247a2f5c5b7885706fa2f7c2d7871925464b045d252e993e6172a960cf09147948f6036923d17ae4b045ef523d97c601b45ed8bd710a62f9c32a8bd5098a16bc5ef8e130b921f143e389f317c236b44d98dc910021a54457862d24da144ca46923ca5832f6c2d7871917d22f543b984c525822f64307885317ce2f8c32a923710ae520c78352c18d4e38ac951c6552ad149f642a8bd6a19343245f1525383f60f2424a50c990a643245f2523f9e6e3694a5692ca8af728cc6918e88860315ec18088fea45b0ce42338dc1245a358c0e59344a47b1b4436992caa45b119c1e3848ea42b2f545f1914d117222f45f38bdd1b1e2ef41d495cb075e2e9419c8b6f087e590a8a6ce1717a9432642d9219177a2e947cb8bd49e17033c0664ea987822ef48cb8f37116222b423c880d25951e461e5936f08ce464c18f839888af177c42a941d08ae1e445f14e398c2e29f40fd86b7160e056c38b914d28691e465de885517ae214c5f3865517b601b426983c10f0a1e441e8861710ed1e4609888551b79115e2ef8855283a04c442b845717c60a446de44578bbe2154a0e8bd710ae0f045f18fe10ede1e146758bdf17aa520c38c8f2c87832ef45ee922d07822f9442a8bd708ae2a044fb879117b2486c2628bd48f2304c443c88552a7a2f5c3c890a516de037485e8bd488af0f045f28bbd08ae1e44559cdd508ce22bc7858fd68f23119c90a8791073621cc2fe86d325f51e4609392cb232e2f8a22bd22d10f20f045f288552a7a2f5c098885717ba2ef45598b3917d222ec71c8bd9214a2dbc06e83cb1d520e6c1cc879117b64fe434c8e9f1a2e27dc452830d0fa2288c539888718ea115a3c8c12700da099c13292cb024a1b1cac687909d53215422388a50d2a1a645ed806d1d524d8443785faa14b21541e885f90c1e047c836806d0bfe41ec2c581db0db538e65f488bb10aa2f5c0988ab316722be42d6869d000a111c71c8b6f07a20e6c07f8361140236cc68b8d5f2232432490d91491e0245e271cc69d10aa2f5c0988e3913e60f2c6d690a4a0232e2c9b88be298eb1a8c93e43c1a45a21e48b18bbd202248a463a83c11a562e921e0c25f07824d5c92c878717c531d65b783cd10ca39bc3b78c7517bd4046916887922c640428dacd17236a47b2916cbbd17ce214c42d8be5174a48b48d48b8aa45b2f8c9168be9232e47dc1e384671baa20341cd81d9002933a68fb8f41269233a2916cbe317ce2f744298be5117a4dc4914ce6f17bd47761a180d706d90f5e81c873f0e7a08841eb51d98382071ca075139a2725762886c1f30e2511261a288d1119a240c224910ca39b1a0c96f86ff0651459e306907aa2a71c648b741178056045a720c7731c8106962fc81a49c4b17047124133875604ca771c5df1dc5295e3908a5685d3214c1744fb99f724f4a694c8111a51452e39091d8941b00dc506440782f2101a80dc7ff1e7d05fe40887ba82e700dc80d409182e602420bcc17901210496092809081cb039404840e981d20242073c0e7012103ee0bf8090816302c40484021804203ea0c1c0210305007e00f81828257007c095412d803e04b288dc4791ae5432e5c98655171d38461e98e109f7351447d0d28926dd3d766158c370d2e3072789c35d16fd3a6664d8c2b17a252fc5c18c1d131e04243538e989df7195439445a99d9622b4458881708d616a20abc0cf01fe055a771d29b2a2e17ac717810916e13b3645888af10323cda315c62b181138fe9e28c049b3348fc61c4d458cbe38da53dc53114f5)) (q (ReplayFast.packedGroup 6 0x180c43c8b1b100e43bc6698eeb1172498c13c8d85024e1d84714839c9a8b148443c8cd31dd62c6c93182791b0a049c40390ef26ea44cc3c18ef899a72c6c93182791b0a049c42b93a911de49b41068d6684f3177c669885715522c6c6698857275221e440390ef0fda49b413c88bb14ca2a0453f8a8513ee36cc513950f10aa49b42ef88790cde4df42d6865f1a8a35ec7f191b521c52aa658d88550f0a21e464f8fe10f8e011c5544cd390f22c6c40390ef24c6334c7754d67925211bc6b350bf90aa4df2669c8b910f221a4023825f217e119466950bf90f2011c1d18b1b009e4eba7abc6cb0d8e0062759c8790dc2083477592951c2e1482414c8411f9e20a2106c8550cde2c6c10687851d46148443c8f57008e44cc20d833f1d65083643c8f57008e0d44370820d22064f2401b93c521c5083643c80472266083458d92711b0a21e43e2803721c642fc90a9259100e4caa9fcc7c718754f2643c8f5706a21b841064f5790f24fe487793c91b0a22ec58d878b0f8a0ce4938884910aa164c337808f0cbe438c34c8f56a7f32c6c3c5833f10f21f1401b90e30c9e0ce49268fcf09f6215440380190cde3a8c23585af147a1b3c88153c98dc222ec13c93c90cbe4dfa9e4cb1b0f16106c3e293c907894f1668d937ea17f49b49d485210f8e2a6461d90bf12f50836936820d21dd36f64038dbca7371e1443b539190ae4ea29bfc8550cdd4df601b88570b4e0bec9b2c00b1251487e931921f24b14c1e235935aa5971af43609259a4c600641988840847713c4279812704760492117c22f012531ee1e68c7aa44717fc2fd811d260d454e2ad85a2a12f183c91b4e65a1d600626adc4f109e6488a63dc11f1ab52b8645c8e1684f71f1c3e98ace84f31a74936404784f244cc5708eeb075a3fb48a98c7b04f6510c0238f410746558c00c92631a960e6413295e909de1d8c73291a321dd39963b78e3084f709e48998ae11dd60eb47f685210f0609ea023cc7b04f244cc5708eeb075a3fb48a9930f008e3c9413dc4671cc9011e8a9827922662b8477583ad1fda0e8c7a09443212e119c92c938b04f6011a94ac8bf24db1f1c618525988ce07ec8a6c8af1fae375284bc27915c23bac9878e659c6243ba347c6b10d1d36163e38c1695c32b8463dc2792266454ca2187c527520e941d98fed1dd631ec3c28f4124c620fc97287630afe006263dc27922a644cc9d483b31dd60e947f688550cde148458383571d46377c03690e319361954797466f8f8e301a290c7c717e90d5e75a90970cde40b213cd153018a2e7c13c8bb929b20e941d98fed1dd62c1c5fd88550f0230347b08ce5146632ac69183571d6a425c2fc926720590d5e60694b50b9a0d5c4bb4279973e09e47f683ad10ae3baa255c46308ca006213dc80d115d09e613c827b229a315a13dd15328860e8c5708b0717f609e49368c1d1e82498c7758c490f9203143e2827b2ac6352c1cc801901fe0994af484ef1b0a225c5fd8eeb0b5a496477580c50746510c2cf90110a42519c2c890e30d2a2a9450084ab13d509ee5fd8c1d1e82498c98683a315c22e7c56d8b2108b64d945f392950dc2167c804884508fa217460694b51ec209ec6728f07146619246918d110b9a560c0678e3b06f509ee1d1821b043e09ec1bd80cf0b9a27cc4fc8979139e0d347328c7b23e54a5644b9258a4db49b4775427997f62c1c8a98ae11dd609e4936cf251d6a119c92cd41b1c2d09e65708eeb261a2e7c13c8d8590ba303213ccc4117f6307426f8f6124b22ac413a82791b0a4aea92cca39147e28b41b3822304f6143291ed0171c55454e91e910322a644ca91ecb9f1706454e1d883b702623baa881c7c716f9404621d8491091e07e419b807896af3cdc45944ab97f618849868b9f2886213c62487cb0f92031456d8b61164228045028db313c22a0443583a3075a0ecc1db8fed17722e0c0fd938b16ae31048088f4117ce00641a5834d0ace453487784ab07360e6413295e9093240944668635010e1e6c45444ab86962fec42787cb15b62d845908447115221743cd8c0d1ec2440c26b84aa96af213c8a8915318ae08f45ab514da886201c45794430f8a119c94a8fed229a4856403883f0b0234b28a6c7870f0a2e7c8a08eea9b2f1af46cb5141875a3bc2876c8071d29404692783bf08b624ac6378e399c72074400f4e39aa7e07440c14d978c0a13cc2fd4ba583e64df25b7c9c50ff243b21e0c92917ca2f543be88651c722f548a0892917ca1df442d85c107822fa445e8bdd16de16bca0e8bdb1b2e1834828886a96df24a45f28e3917aa4504262877d10b62e948a68bbd16de27cc4fc8cab10d640445ef87190e820d544bc4b6fa29a2ef44948be507822fa45f188bd17ba38e45ea9141098a1df442d8ba50b8217242e68649019e03745b78f41079207ec845938b2596167c6888695242a2814435901106c62f7c38c9390a42b24a41e08be917ca22f45ee908b17b207ec1e48be31c721704859926d01fe4dc4267514d92522f941e08be906fa48521e0cbd5228224a45f2877d10b62e946ce83c0a28324a45f28be7229a458c5f188b9247a450267bc60d19ed48f6494923d17c940464948be510d60ecc8084e3992522f945eb885917ce38e492c536b84421d02754c7f91a0938e671c8bdf17ae21745d2892917ca) (q (ReplayFast.packedGroup 6 0xbe272dcf352755395630590269c534c649d54d85859a24a4305861117fe00dc6088bed0caa08ec26293a713ee29cc445841b10ae2eaa17cc23b1c250b3616682f91e6d359e89c87a896ab22ec5398a811f561f3a58ac64f0b6a41dc3d292a692fb28b4afa47619dfe22c2337c61110ed148694e8d48820f16d435481070bd5115e360921c84f71d541858750847721e43b08eeb10aa21e43b08eeb10ae19bc43c87611dd6083403690e30b5e195411d8ea316364ea413d90ef0a4249b447284570f520cfc8bb48e59e6a3cdc8c0452190f21d84775827b21de4ea4337820d00da438c2d78d67163625f475186e11d6624a474a8f3508c24604406801d2732361479581d51e323fb419e8f1709be148213dd3a90cde21e43b08eeb041a01b487185af0caa359c11d8ea316361f1413d926d1c5244cc472876f1e5e1482472c97d10f21d84775820d00da438c3378d67163608ec75188e50f8a39543f687ef107e2c545aa85930caa2d0c5128a2313ee45a48da4e558b5e195445083c5150227dc4da835b23d938a644b878b07b60ce4714924d1092077c3f685931b4509ee9d488790ec23bac58d827b193e395213dc8790ec23bac3e3866f041a01b48718655163609ec2904e55a26621e43b08eeb0cde083403690e30b5e440c4d885209acf2c6c43c87611dd6083472a90ef1ace19bc03690e30d3219542d7926d10ae1f1c29093a9193e09ec89989b12205395672a8d6790f21d846b34e55963621e43b08eeb0d2a460422b803721c608ec33786550b5e148426285c913ee29cc3d481308ec325f43b887609c530ce4926882906421252652c6d126a12f8632d8fb092fb08349fc47618476219213cd2df14bd08ee43c823b1dd6083413c930f0ec109e643c823b1dd622e4877803721c64a541068ea316361f1419c897d08d2535c6eb85a10d2a1afc3818e5b1b0a4edc62e82790b6a3fb464b910292fb1f1458d887904763bac94a88b921de0ce46bc801903e611ac24a83a317c11b4e3ba833d044e0da44c0897b196e31e4761889b194908ee42a887b041a3a8c58d88790cde01b487185af047614843e384c518761dcc13d926d1aa2280442b922b1e36425c6c2427b98761dcc26283dd0b5e33ac5838071019e173c4fc8cab10ae505211dc23b2205007627d9413003908ee3378879041a01b487185af10fa21ec58d823b24da22ec877885727523acc71b892913e627f474a8f3508c246044d989850b1e3edc31780ad003205747f681d91e3108ee9c8820d0cde21e403690e30b5e2c6c1a88521193e26c4899420d963621e411d8fed0da63bac3c2820d100e43bc13d887b10fa22ec936885510ae3f8433793a92206037405689831a4642f4290427b90f22c6c3698eeb0f0a09ec4be91031fc242fa4bec87904763fb43698eeb10ae4ea419e897d150225fc13d8825008e44cc714866f044e3b12714c8790da6359e42a8eea92fb09ec43c823b1fda2c6c106880721de1fb43698eeb18da22dc494427b90f208ec7f68b1b041a201c877926303661fb43698eeb0fa2438c42b93a912fa440c6b38a731502228445186ab08a609ec42a837f0cdd359e43c86d31dd621544bf89f710f21b4c7758857275208ec7f683a7067a19bc06e86550b5e3b146a2c73b0b9d25f643c823b1fda1b4c7758b1b0f0a438c42b93a9067a083440390ef0fda3f8442a92710cde405c6c28e49234e29fc56c420d90f235148778b1b0da63bac3c287c5107e164c10689291c5249b445d8d6710aa19bc9be90e31caa21e43698eeb0c1e36144be85209acf21e487786d31dd64e44881926d10f21b4c7758d6710f21b4c7758b43144a27dc8b4937e9c5321e43698eeb041a24a411d8fed10aa215c33785a72752438c19e85af1c52440c1d380dd23da27cc4fe8979130a1ccc7624e2990f21b4c7758b1b1af71e147f0420d963621e43698eeb0f0a08ec7f68d4521de1134106926d1af63f848814d7b90f21b4c7758b1b10ae4ea420d88550cde0f8c3c2823b1fda32641d38d851a36182c1f290e2841b21e4369820d1dd5351658d88790da63bac3c287c5107e35ec9368e291a89083610681309c530b342c0937a9af72c6c43c86d31dd61e143e2884105e22aa679b88ac8da7148443c8b1b0da6201c554483583e620d42d092968da71b4c43c8b1b0f8a49340238be19b1e14825c5c6c5260d2b86931876309e63992554cae121dd1d86023886a8da72c6c43c8787008e266213cc7c717c108ee58d88790a4209e436990ef201644cc023876107962e2c11d827916361f1442b8785079620fc43b88550ec615fc00c8aa91e82186a2c2c58b0b0a18fa6b3d0e3116f21542d346d384f247da11dc27910f2359c11d90ef116e0df49088ff68477359c3698521163621e46bd8fdf07420e6411d83a30f0a1e1c7758f67226535ee6b3812707360f2c6b381270742097c899839b0746148443c87609acf4d843694d4590ae115c10693a899a71af436080188da709e473d8b1b10f21b4c092944720161dbc3c2804710d63baa369c2790a422c6c3e288790c061b4c25584670b0243bc9ba9133008e3d9c7758785107d1b4e13c860310f21cac6a280190da643bc290887919a5351630188790a421b448778cd3a6ea0e6c899804707961d867b38eea84f32c6c93182791b0a049c6a2926d0d82) (ReplayFast.packedGroup 6 0x1e1442b8de50262089c31e8d2519ca28d44c28fe1212934969928c95264e212c38d8e851896356c3ff90c72526362c2fe8535273e4ac231ecc5111da1e1442b8fe10c7923b6607885318ae310c0368c2d0caa215c6928bfd17421dec607871911d9349642b8bbb00da2b546218d1f1742060474282270e32088c5158da70bce2f4a68fc6170c16215c31e4d018f8a222a477c11d11dd335e0f9929685df0f740fd849509224f0417780790356321658380708f33102c237846d0031179e19e89788abf38f45008d171d1113e645792d111590f9606e90ae8217042c3f68c5123ee042c62888570fda214c6278bb51e262f341d38037184e3c4c74a892910aa346c604410ba24a0d74a658897021621546048857176a1e6444c93ed07ca0f2c43b84d30c1613e21f2c89727da21e41ae85e7184e169c2af940d0c160f922f3cbcd112e4fb478985af0caa1ca460c860b10ee0f6c2f3479990aa30247898857176a03746228cd7179a0cf464285a7184e16bc74f91ed0f3244d2642cf13074e0cf406e88791252157ca3a8607089a25fc6424cd790ae532c66b84d327b1335ea65803110aa30242d38c270b5e215c2f38bb498ef419c55245e786ba1202085c8530bce238c6808c45189e1e243b78b9b021657d4098410b8bce00dc6279443146632ac1b38a750216510444188552ab1042e2f3810b183234043c48b9b17ee3c4c025876f10aa1ad466b8c0909aa424a085cd010f1231145cd8bf71e26012c5ac8b190fea1fdc627876f0bbe042c45d8d1f10aa28ac5198c09283e36b46918367098a3b9c0638c7723e5042e2f3810b116e2f8a085cd010f12042a2f3cc45189e34043c4876f1736309c68f8cab13f2179c5fb8855194e302268fd5f525913406a658d01179a30f45fb94cb18a200dc6138c450e421dbc3f68e9512520d14a218ce10e9d340662887ed23ed248607885dc8c0f106c056408f90f2181c305808f2ab117ce25595630031023e3058607128a004c324860f0f0a023c86387ff2042347c2f985f70faa4d2a047c60b0c0e3f6c4a288570c1e023c2d389292b82347c6808c0316f22e548318baf0762106c4904d1f928a215c04785a7125221e46cc95c128da002c45d926b284a2de493c8b94811f251400986491a3e1e248758c95011e3d5c00c87ff0fa9347e43c95589a03182c30389450026134c42b88791b3222ec3a58944965f21847f487711966310a12ac09b04aa512a57dcdc520fa162c255906c952f184c60c8a91823e115c83e8fdd11e31af400c48d788ce0f240fd925309220bbc68048ab81c60034976482b89be3fc23c8c64f2b291d2e00585a712511b16613934f1e25027635f912b0bf5013623c804d013a201c40e881b1c523cdc3c88018813b11e401b88550262499c3a58f3711562064407831b1d4608ec361809d14e61b1204ec89724be40a44da833f12520274858474ba4be21549338479009a22c41908a550f22006440b858304761d2c3864791813250a2362c62b11151b0e20a841b081624a231bc3212975143e2da925a88f322bc45684691e6d0a96675835c852307cc00c409d88e20a9436488af15220f443628f370d860c6c6f3404d90ae0134148809d08ee11e4239cf3705f3369400c409d809a4f3c04e82910c2e18443058f0910a604c4437850f0c6e0be48ca847285f30e9c17c4637809a4f3c3058d851839143e44b9029006e21845e08bbf178a2f2c71084c50e3618da239c8970c1618448148617006e2ddc5b98779296219544298b8285f33c24223889720520424654898f13723a3c2f6869509aa36942358294809b027449488970c1618448148617009a2fb45ff8b75182a215c5d580dd038b1c642628d2527ed013614884670c1602744948291088e225c30890290c2e00dc37082f910a620ac38c804d1a2e07142398bc1178a2f44262929888e71b8430586110c2e0a44223809d12520be4415804d0e32225c814834508e62a5c96a41c5a6222efa026c853112e40a401b89891396280451c8ee30d2a37243c8804d16e22efc07b8130809b445c771871909be1dcc2f6827b0a1e235c57d81c512065754478804d1782347c5e8404d89be0d145978e53009920ae4298929112e40a401b8bf3180a2dec5e48e3f098a0d14a58882b1d46280454bcdc90d2a3b8a17cc60b013a24a444b86112052185c17c482b980a345c9d38d75105638fa239ca01013a24a444b860b0c2240a498842f9987a2f34a8f8719068a147a166c0dd16f50276148847508e6006479b88ad101a160c23884470c2e18443058c1918122dfc5e6809d25910a4630586110c2e3b3417c8291059a22bc72d88b1289e3cdc361831b1bce215c4588695112e40a477189b9152d379e6f392fa9d6746e45b583ab174539566128c0716fa2ecc5cc83b11a35347e32a8b9698770d147c7479197ea2df48e78bca85230a443c88e2918792e5e26287c7274e347c58f479197ee18446048ecd188a0be43908773115e22c43f6869524dd0a4617c8ecd0c2200dc4298d650522312461d8c2517ea301c32a823b096d0a466b289290c2e184430580370f22308c0988b7b180a214c62083511a360ec41488b968f230be430586110c2e1e44390889720523e943a389b713723edc77142f99d9a225c3058611205200dc5f68c1117fe38a460a8e550caa))))) (q (q (q (ReplayFast.packedGroup 6 0x405c445823b004a106c0638d1700ce1e9c43c804d202e357c44587c50476266c1a893a718d61b146e488010fab22bc22381db2bb21b5c15185870f7d1e9e6168c0f15aa19540c085c880cf031c01b863d14a6283462880370c7a20947b8878900ce1ffc810858526ce1e9c3ea85332771276e64089da818f21540634ae386a23acc5c483a716d129a61d38ebb162d227e041816c8353197c45d87a8818f357c44b80c7035221e4aac94410f5106a619f841b1b2629a40368d271abe2b8c0638879113e22ec6a48b9507b60bec19c87ff204206a442088470b0a3b6a6a4cd17145a089c5f88c6b21be1e0443d8744913f106c43c83e3011a4bdc3e287ff113d349e0638a6900da225c6af841b10f20f8c935808d0f8a4bdc6048acb8ffe1e1444fd3490f79031e0638a6900da364c1a88c090f0a3f8464f860796e62a6c1d88b8e818f29a4036801b1b26345c516841b067e0d445658ae31fc221dc305860715462ba43bc8b7f16e22dd464f85ad1d122da406385cd13d619a43c090a301ae4622303cd9315960cfc20d8ae310ee182c68b835101ba181c70e8c85113e327c5e64c85a25e3a4c5c64ae38f0a1e247898e1d17352b2e1d183db07ba2a6a534c8971abe106c43c8a69202e2b2c44587a9117649ac5868ac70b5e269a54dc41b067e0dac6778351153242242ac4a699536225c5718d27067e0d441f18a69190a1e1464f89eb0e3639543ff902126ae1f0c94992b4990b225c6af841b181229a45698b190caa3212693cfe119631e141ae4ae39b262b8c8118fe095c7300420d833f16ee181c70e8bc509a62e4a565c879202e2b8a54dcd5f083621e454d8acb180a2c446118e3f27b6321644589a78f8e1f443e9801b1336364c20d833f208e446438e8733204a547487c89a69537225c6af841b067e1c644f58c9b14d230046138a9b27ae48dc047860b15c7427c3d44a9b9b2628b41138775202a0dba534cc9b1b26357c20d833f06a216bc6048a690f5249ac30592370ab22e3c788836f074a0ec40678bc121162dca534c5af1936266c6c9841b10f20cfc1a883e3202e189c04783fb246e111c2ac90cb05de3c441d88b72942b1ccc58c8a691831006e6428b41003619ae42a8b5c8037357c19f8c851682006c0468b590836221c324823b0f8a364c9848b2d133619ac5a6864f169247049058a15002a1ed4a1e87bd05460c5c1fc8df9089a2cd250ac8611c42482c5a6833908361e9c2958a9b168a28543f685a310852a6e04b83e31eae32c4321807302ba47847a88d251669285605180a70d3a349c532466b8c9221845a08ae300fe01f403d80571536014c02a899b0dc22cf4554877d16ca35243f687b50ffe420438c89eb1e322d2433590530d76381450a89d1168a13440ff8e629e332ccc3138b451ea2181422b8b349a9301fc03e807b00ae014c02a899b249a1ef4710878705462d2484083ff0e32189c4f5401b80fe01f403d805700a6015445c88bf16ca47045a68b59295a2aa4567871b13d616d45a2801b28263fd46a44aa9a95a1ed47658aa89dff22fc6834ecd87660ea41da8b2d166a2ca419c846724a532166af841b067e321444587a91d9a2d7445c91c10b5e469a766cc851a2e3b345a48ca716793b366af8c850f5217046c9862100da470445d8b4d16b23bfc3c280dd1fc22ca2642c5c11b26197c32a8b4d16923b345ae806d1dfe033c06e8b291b263c645968a990746321277fc5c100da106c19f836b06de3bfc5948227165a3c663c48fe09dff170403683b10c0e2cb477dc4d316693b3632a91c11692197c5a68d9308360cfc45c8d2b16523b342d685c3168a0dac90283a916693b3619f841b0caa470445c8d5f011a364c4f58ecd01ae1ccc1b74ecd867e27ac6af91c11172023403e807b00a6266c766892d12ce05b422c944c9d9b0cfc4f58ae315361c7488c88d091c700dc584454b893e43422a4c54b0a92222a348c33103f6590424a924326d108d603b80730d21067e11a837a80cf00dc628803711c62f4c31e864910a6315c42a8c0f10ae169c5068bbb17d2067c30b860f0302019a0cfc0371776214c62b85a717d2106c090863d170a0e9c0cf921291c700dc31e88e326e2294a742c3cd1da903f607e80212bd20e6a72dc63d17420ecc62a4e2997a60eb45d04e218f0e04526f3c4192a3937961a589789b63097c14c4195823e0e84133819500313616ab19557073506563068456832306440ca81429b0312ac8fe42f385e606ac03c4d25878e3f741cd8f57095616143014d1f8fa24994afe4adf9e2630246138bcd1df63062562cd812335233e60e8b831b6235d232ecfc917fd18f632e863d174221546288c1f17fa30e44298c571bca060496789f313f236b465588cf10ae39d48518bba919f310c03690e08cbb233c2e0863d10a6366462b8d1f174237940c0865d27da215c9388bbb0f0a089c621806d0e322b54783465d974237942e0863d10a636645fe865d188601b438c8ad51e5e04c232ecba11bca170431e88531b32060462b8bfd1a3e2d9456f8b250bf22f4c32e8c2d15aa329c4fc89f710ae32ac5398bbb239245241d28ac48cbb169c42b892917761ea432e8a729a3f215431e8c0f18722ff45c28ba102621bb6a4086ec8c7b215431e48ed89be26046c98cb704f64a8a31ecc5117fa2e846078d1f11da) (ReplayFast.packedGroup 6 0x574aec820305aa0a2454c8b9d0672290c42488470f8a200c931888b188e1924320844885132e0434a86b70d7a3f446148c1b067216d47568b9c81c7086ca008339078e0a22007c0c705ca0cfc20d8d931e220dbc06787a7001e319c62a8b1d10f2506c01583a30036266c68b8a2d06a20f8c2a48bcf1ea20e941d38189016a2e745c0833903f61254a4b80e30366075c99b86130c1a302c0308c1b0b5a3a244f591190caa1c747f240e3970207ec19c84952c82033c3ab8d730642038c38d8719121e311c61f933705ba1e1c92c80930c1a13d40118d3481c72e045fc80cf005624142e0861301c624444d3876f0e7e26ac76f49a78532210469a924300464482482cbf91816018467287430ede2412487c71b0e32311c61f82dd0f0e49640498d5b05ee04b411c4549867e0b94063841b1b263c441b780cf0f4e003c6338c55163a21e4a0d802b0746357c68b8a2d0a922e741d88b8103f6422c9c584cf02361d5c2cf8c81121e1dbc32492771116311c3e287b5201252dc96f89a699030b940638d93067e106c1b780cf10f2003ca0d8f110f4e319c2a48b9d07622e048458b1d00560e8c6af8d170b3e218c19b890f0c9252dc96f888b134f30a46058c9b134d243e0fd87170e26184c35b8c0b00c2326c93485c890c707ec58d96408a93031c172833f0836364c788836f019e1e9c0078c6718aa21e4a0d86e100560e8c00d899b1abe28b41a883e30672243c5c080dd01b2302c6408d270b3e3f3c42387c510c6200c703888b0e86111c62389eb0a925764a1182a90c4e00a2693c339095612540f98757009e556a640c33918aa28b43b78e210f0e49dc6148c3f188e338c38c87c513d61d042da84b51836181422b85dd0f6a4b7c42287bd0b3e0ae43ab490f85ca031c00787a7067209cc1be833f0836364c788836f019e319c58e8879283600ac1d1899b145a04bc22c81fb2c820eec22384ab13262654a118b1b121e062405a876f01c6463c6728bf898cf21e4a0d83a306a20ecc1da88b90bb650cc5c28339211611640fd964109562c6c710878727a2404c6214b1b8b3e3f3c4238fd12486421244fc3510766176c1d48bc72192540222cc33924a5003e6c9833f08360dbc6af8887032e02342a687c50f4e00ac78880c705ca006c4cd823b0f2e11642e180b9113e038c1da83a7026a0ec458e8c5518162f3c5ce9149250623ec61f896b002a0feca26951d20920a8c00782090ff22c6c3108ff91a62181422b87b50f792c6e3fc8e4d109600a44b680a909ca2a0451d8758802b2374497864902ba189c014816d18521b840d990530c86451cb2786d7002a04947ee489f9abe106c443808d0a9a006c489914911b911666c9833f08360dbc6af8887032e02342a6802b1e220b9400d89eb08b20ed40688b1d231e594222cc33f1abe023411d87971b26106c1b78d5f0836221c0cb808d0a9a00ac00d899b067e452488c88dd11f624bc489896b1156547432a84588f4f364c19f841b06de00ac78880c705ca006c4cd8d5f10f251446268b19011a221c1da854d032e08ec8a4879711ba23ec726891312d622ac2e180d7237511666af837f0836221c046899b067e170c06b89eb02da06fcaec9423113e1162312cd5f0836221c046899b067e18943d34ad5894257623d3c73313d5031e3d382e5189a031c58d8ad508f252b440b801895ab1e9c56a8c4496371e9ca038ad5818e1e9c43c835107c62b541d183b307520ed45cd8bcd16fe119c0fd925320b612449db8333263e111479b801916ae160e0d785830e252b5601b87a70836357c6138ad30036364c6778ad51116196432d8b1b045223da58dc7a7006e309c5698b19067e266c312871b13d52b563d3879716351afe6af808d0f2e08ea290c6bf0c0a1482431c48f2782069a3eacdd7101a0a4484247a78f4e2034407801908d61e9c063880f27551f3658e8ad718cd1126522899b163a2b5c6148bcf187e41e40b38169204a11243e6914a85e320fc42087650ec6167c1788d7f04d11e9e23c80c6893b0b9456b8b1d0036266caec9423055a059424e46c5985222fc61046258c4e421c101944c818f00dc3d38d5f05ca18946148c21117e023411d88010f8a266c0634625806e1e9c6af841b0faa189445f864f11161f1411d8801115e266c40082e528fa504c362462590f20b943ea80371b26357c516841b186a2b54445862504523c441d48863129e340c67184671e4648d482646259abe106c56a888b0cb2196c5638b0d006e006c522833f11ee3204791871b13d6189484382af0f5d32065638d5f08362b5444586590cb6006c47b891111f625ac726865505ca30d458688790faa00dc3d3899b1b260cfc3cb880123ee253c1d48cef06d60884455908700ba46ea56ac87905ca1f5401b87a71b2630d49848b9506722b1c586801b1336106c19f87c504761f4c3e8880123ee4934422894f0f0e3efc1d48c2f0f7e33bc39182a3044240941ff47d5806e1e9c1728d931abe106c04688871a0e08ec7fc880126122e543e291f7249a2f1c3b78f768f4f0b946af841b10f24f4c4438ff918663bfc61346c58faa22b2172c85500cd031e457844705ca5762033c067018e357c68b841b10f21e9c026901711161f1411d86c5181237244008025141b4cac77e86d68d8b345c06380670f4e357c20d8879009a)) (q (ReplayFast.packedGroup 6 0x2c4007899b05ca31340fd8b9d18ba111caec82d50406508c0638b1d0036357c68b841b067e0f8c04080e30366076c4d3888b0c921c4452f80f913f6302a07cc6130c1a474a071c1fb173a317418e83d9067235cc23d88631b3e0e5c482828f0e32056475a89eb0c26326a058c00f13360b9462681fb173a317422395d905aa080ca1180c7005a006c19f83e3019e062405a8081063a02c41cb8d6881632c7468b93370c261834605806118363a242d68667230e27aa040c2e5173a0f64007821b189a0ce458e801b1abe28b420d833f0532024c5fc876f120a30fc614871902ce12744d5890f111501760038015001e266c6af841b110e017404095d90406357c046841b110e153400782e1005a006c47b82e5163a0cfc3998625001227aa040c00f005a357c046841b110e1534170801b002a001c02e88dd132e244c172812f1b260cfc22680510e660eec1b589eb0b8616aa02ec2e51336364c20d8879067e0d441f181850cca06341f48c3507f60e8c0fd844701f1001e00a800f04360b944cd8d931abe106c19f83511172221c02e80070cca196c0c683e90a920fec2ed84470672227c9298c211c420b7481d40079abe22e4046841b110e153400782e1005a006c4cd833f11ba23ec497896b01621ccc4f5800708920024006820307f20ffc228816c8013003c6af808d05c2106c443854d003600b447d896b11ba24bc4cd833f1cbe5474061816d010606fc56a4007800e02040048b0d1dfe397c36640b1801e00b46af88b9011a106c443854d05c2006c46e892f1c9a017400a899b067e0d4437081fb0a921ccc35f89eb0bb6317422395d92846080c0618627005205b4040909080bb357c45c808d083600540078d93067e0d4458c8449184e017461980b10b820dfc35f873306c627aca7d9205283d02c66198b1910f20b941f180c706a24f9c6af808d0836221c2a6800f05c200b400d899b1b260cfc6048029032e0634a7d944d152e080c170802d1336357c72f87332a3a27ac4b585b90b6e236202ec8b916321124613887905ca0f8c063835127ce357c046841b110e1534324800f05c20054097802d0036266c6c9833f03523ecc46e88fb1c9a244c4b582211cbe285445594fb023e349200ac0c705ca21e400a94511452313200ac2e51abe106c43c805d27fa005405880e31a0e2c3422440e385ca21e49fe8d2b16ed02c600a8d5f08360b9443c805d27fa221c0588f630cbe34ac5bc40b19abe0b9443c805d27fa023411d8797002a106c443854d001e0b84016801b1336364c19f85c1016254041b583e911ba23ec489896b1a5622aa058cd5f05ca21e402e93fd011a1f1420d88870c9208ec829801522aa388419c854d001e0b84016821b00360cfc1e3829904ae02c46958ae916f23ecc110873311ee23444f585b716ea049469240159abe0b9443c805d27fa023420d88870a9a192400782e10f8a00b410d80c70036266c19f8b811ff230d4310890503523ecc47d896b01c62e74399833913d619ec5e783c70532095c77582211cbe414ca8e80b1002919ee007802d1abe023420d88870a9a0b8400d88dd125e0b944cd835107c63d44061816d11a6476453442dd878e36c2071c35104e653ca02ec28905ca1e9c5c082dd01c62e7433d8bcf074e017233dc3c71a4d01763d382e51702364c20d833f06d6037402e8fa7163a0b7407186e1001e00b400d899b1abe2f3c7a8844d2bb2080c16a8a43111619ec47b802911a2189c38e89ea8cf7357c20d833f00360b9400780e305ba1e9c6c98b811f4e01741b580dd1816266c5e78f51089a576410182d51486222c0ae8b9d0672086c1a883e30cb230a4633892d12ce05b40d9808323b245ec3ab84a113162a0496c8c3f04ba19ea633cb1d005a234438e89eb13a216dc35a8c1a94872e7419c8b1d04361f14926804f053648bc0d989a78fa2243e01688dd11ee1ccc49788d113d616ec0b647a785ba038c6c98d5f083622e444385490f4e0fa435f47a786a20e8ca808d270bb51afe19f801b001e00b46af841b110e02342a6873313d60b8447d896b0dc2266c6c9836b0b8600a4224862700121afca8e45499b264c2216ec76f0a9253c445c82e505ba2ba45b484491c422dda224c00f1abe0234170841b110e1534016801b089115263b7800f005a0b9400d899b1abe28b420d833f163a24146148289173a1e1c5fc8c3f04520884391871913d626ac843902512ce23dca8e865b1cc10a26113800e81c7003c1728d5f0836159c07185490512222c3d38c29120b3884a0047a785ca2c74007802d0036266c20d833f0cb6196424e83fb289a0b54824449d85ca003c19f8627044e2e743c39013187d0a262cf80e30a921e9c1728b1d0ace026443d8289185224140b287d109392416007802d003627844cd841b067e0feca26889d08a2113c1018f6b0c5d127600782e10f8a0b9458e802d003612723d3c2e5163a159c04c800f005a006c6af841b011a221c3e2854d05c20a24614865b093b412424e8c470f6a089c422833917391526007802d05ca006c6af841b11720234443854d05c20a2416e8ae916ee112632d862511ed0b763b783b519d90a263e281151f3608ea071c59f1abe038c45c808d0f8a20fc401823a81c70b945c0859f0132003c00d899b1b26357c20d833f01c62f3c7a8844d074e) (ReplayFast.packedGroup 6 0x28442b8b308143006c596814316ba3bec0a18b5d10aa02845a282bb16c21b3400d8b2d02862d743c48b41062a2d242d38b3905ca106c2268a7f193228c45948fe116990c560508b4505762d84366801b165a050c5ae87890146029c32a86a70e522ca47f08b4d2556368c51287ed1b663e1c7d140a182862d7448d814316ba0c545a6860b05762d842e080a10c9219545a48d8b0b4e4d12050c14316ba006c5968315169a215c59884d3166a1e9c59480a116791e9e0a18b5d00362cb43abcceb16b1028605080a301ba0e9c46187a6862b1b3415d8b61112e050c5ae86e110aa2d0432f8757062a183c5128b29167a27dc3d3c14316ba33e4098475782862d7400d8b2d0df348dc5ac42bb82860aea366cb6502862d7400d8b2d0f1236f45ac46838926211c0f986828287050c59e46bf8b424cb235cc59f1fa21c32341c59f003119ee34191448c7b1f846634627812201e2312c6551d1115361ec8df68a930e6474283a087730f1c7af80ca84071a5c34e91c08287363c5ac8203169a006c596833907722cc41da83a916522cd40a188bd16ca375423384fb115e1b3c24ecca51fad0ee61018b4d167a216c5b0877d1f210c760278dfc84070e8c00d8b2d04062cd41d483af16622ca40fd8b59067243240408447082a10ec21f842b0b422d841478b6511720b54389869503b63af4564847a85ab19242b190f0851f16848ce846b1e6e006438985632b75080e1018b29076a2cc45ac801b165a48645b2885b16c222e419c8b3d009e219400d8b2d0ede1ddc6ff8b508513119c6348b5684072d6410183a300362cb4109c339219212ac76c886284070e8c1018b3103f6006c5968b5906724324b208ecd09562d942cf88b916c2331c3f08eed27421c4a101c14303f62d6400d8b2d143e486421f82128287385c59e401b80362d740a183b304062cc20a1c01b05aa2d7200dc0a5003604c442a8b4100da2d242d78655167a01ec03e805500fe014c02b801b21021c643ba8f2e80370a3c598801b23522d7200dc01b014b214c5b0401b851e2cc400d8b4d014a015403f805700fa014c03d8acf0f8e050c18e401b80aa01fc02b807d00a601ec0528acf0f8e0a2400d8b588513050c1d88b29063a2d341448fe0863b246c32f8edd0df1050e5ac878502860e8c1d283b110ee2cd4594861723462d3445d8b6482872d643c2801b169a22ec6de8b6480371e1405080a31fc221545948b4101ba050c48f8d17003647b459c85a716910aee4298b5c851f0a3c101c85b16c21dfc7c89141169a2cd443288b916ca48645ac40a5814a0c7410182bb10ae21945ae4315969a2d94a8786f90d3a023c5a242bb8efe2d7442b80a48407080c5b0428f90ae2d72101c85704062d72052c0a516b10a062778018814b0ee41408b31051e09cc86382bb042e09a418e8b61051e431c11e80a512b6006c59c90ed08b64dcc5b2831516ba22dc1e5892b08933ebc71c43b985022cc4175828f218e14141dc8f0516c90ee6147831d16c21054863823d014a256c6af87ff062a2d7445b8b49077222ec5a69293262d0ee68f7891a862b0ecc8f142818ffe2cc418e8b61051e0a041dc831501490ee64ad801b167210bc63e4281851e1ffc598831d16c20ee411e80a512b6006c59c841119aa1ef46c3817725c1029611380a501420a043c08b3c87730a3c863431d96b20a3c16e4315847a431a16ec7ff0fae1ef43dd8841107e1f94187857d0aa200646638079112a068c6579356851f0a245ae828f10b62cc41d982d59b9e2cf2147cb6105122d743b78865040722e445f820285131e145ac421396ca22e45b0420396ca4f3c5a641978eda4d7c1ce40e398ae502c63940c783e61c249e6408187aa590202ec6bb0d6e006200ac63d002a3144016c857193d00566288015246e18f200ac855002a183c60f863d07b62ff46078c5110a60ce418a8c571b323ff49678e2b13ee310c5398e75001e222c0a78e00802b013c31e8c51001f0f6c19c878b11e6215c150821312c100266c982e5018e001c62a800926122e82004c08100ba031c172800718aa003c016801b1336357c20d8879067e30e4a0d8eff011a221c170854d11ba1ccc49789eb002a00240068203104d0206063800718a20ce402e82e518aa003c00d899b067e0d4407183a3076a50cc5c284590956111c43195d92846388410182d5185a05a404040e385ca031c0038c550163363c5fe4081964a00b4516876f1c421e1c6168bfd18861c6439189ab18fd0176063800718a20b944cd8d93083621e419f805d28360ce4040836b077206245c286b907f50206063800718a20b9402e833910f2506c62a899b06a20e8c1da9433170a116422384ab2846218c0b28e2118590176063800718a20b9462a899b1b26357c20d833f06a2221c874818d07d230e41fd83b52866111c22c8b84802b357c20d8887001e266caec94230406189c0044007818e0b9443c8015000e0174a0d828913360b9462681fb173a3174223942302ba0f6419c9641001e086c6af841b10f20cfc1a883e3016202040c2818d02ca11144458c2905ee3bac399890513d6218c14c884101f212ac6b986370ffe4cdc0ed93a513a22a72058c99b088e5764151942305ca003c10d8c4d06720cfc061816913d630a438d8e07120a311c59187bd053235cc17b87b28103))) (q (q (ReplayFast.packedGroup 6 0x131410e8b0d014e28144e7850d0f022bb46758b18843b2c0426283b9160a16b401d803f10a62c8490d89f31b5a17a41b0821d11c62c9214ec2bb074604bc02783b902862c4442b8af107620e9c5768af50f12097c14e42bb87722c1458082bb0b5a00e401d80dd027e24746d6911687730ee4027866b10ae028c58c466b95da2bf43c083b915d2215c57883b1223a256c51688551602184606e8acc8773050c5888afd007a00e401d85f90c1e215c57a8af1067a3a5c57683a50f02089c49a42bb90ae2bc20a1c2bb0e32050a14fc8af115a50f46524143ac0228fc1b38143007200fc42a8b0121262bf20a1cb1d02862c1414f8b2516320ee430884fb89f63292308c29f11622c921dccb1902862c1414f8b2528260a1218ad21924590a7e58c831515ea0a7c57483af007a00fc3b88db7148226441dc429f853e2c3445e85299c2e2bf214fc31515ea1dc414f44f5888e432214fc03d00760a7c4c6904b15f20ee41d183a9075a2bc4576842b1a7d0ee601d803d19da38cc1c3cb2110b62bc214fc03d007e0a7a18ac38702862c1418a84a507722c32252c6bd22cd0ee657e87771df10e1e57e8777070e3be4586438782862c1418a860d08ae006458c84ab0662494a1a3c3b71a810c56574831515e2364457e43159cde22e417242c9876e0eb416442e590b62c82164cae91e4a2bd20a1c14305771dcc57e429f996e36da10ec6a70d2e00540268b0c8287050c58485b50e3245c2101c85d15e1050e5758b1d02862c3401b8e731649050e5758b1d0e8e00f401d803f02862c8433a8771163221643718b011d4639120a1c037164a2bac58e8115917239ba053c5df1fc5022e1a38cc480fb006c6d690b3021a344c3c688a5061a0e1c87e407b858e0afc0bc816f0a5201e202ec07b0fae1ffc3dd805d112a155403e8f9b192619d42d1900880fb1f5c3ff87bb00ba22542aa885324fa2e743de8bf910b62edc42c8c0b21324ad42d7876d1362085c18b8b8104d23d04252852f0afa57a4804932f0a0901763ff87d70f7649f45838853173a1ef45fc885b176e21646058431198e1104221850500ba14a42928551213221142d7876d0662121c24589b109ea0b2400c8b81153a04740a8407b90a62fe43eb807b112a01f408a867f192619d49de407d90a61f5c5fc807b112a216c5db8859181642642d7807d067a0cfc5e78be526e6567422d81a31ef20ee471c91f880fb19245fc8c3f2abe302a03dc85310b2302c2628c3f0e32216c5db8431198e2f9402e833f213216bc03e807b067225e45ce8a2b1d5501f6429843117ca331c02e909910b2302c2d7885b176e0cfc2628c3f0e32168464694b080f7006c429843117ca331c02e909910b2302c2d787d710b62edc19f8539082a30fc3b984c50e321e5c56b8b1d00f6211462a87ed208e25e44288a391456268475487510ea61d0426c8201045240945a5808707f501ee3eb923e80bb19fc371404590ae1e2402287ff20420ce464f8053a4fe15fc423404580a6134c03d83db10aa215c0988853002a1e240228fe1009e0a7411e805d116e240464d8adf17a230747b08b830142022a02ec789008a3f84027805309a601ec1ed885510ae04c442980151ee2029c02e807c814f2b7ca6f8e98811735d446783a71a2e022a050d20f183901f614e8259197201f4409801903e61ecc199849726020a8203ec763280a4b34550404580f6014c9f8878900a60054269807b00fa1fb43b184d510aa3c5442980532882005442a84d300f61e2403e87ed0ec6135405388a50262345c022892905ca537a022c8b71202011405040a790aa01ec02984d310a604c400a8a8114fe36cc667833d014e24a445b89011936405c8d58056814f0b942268c0d183a370c61b407d90a6510442a813100fa169c49480a514fe0b9462740a598da239c450407da8823ff44508a8113ee30241ae80a080f71e24938805310ae013c051807d09e63dc403d80188147327c007407b80f607cc360860b25e9028680b8e4b285d01fe14f82a104b24c0203ec78900a640843b18813241a182c03dc855026208746194057a02e30747ae8c0d1ec2157a02ac8571759014e3c4881109f1006e0a18b5d0142006c5298b4880371b3415d8b61062a2d14052814316ba028c053801b169a080c32786f5144a27dc42a8b4122d204c200dc2bb16c201ec03e805500fe014c02b80a121020c545a2814316ba01345b286a7003618445a08b3d0caa38aa00dc2bb16c2006c32a866b1681006e0a18b5d00361be448d401b82862d7400d866f16591be60a18b5d00362cb437c8b35079e21da37cc6cd062a2d140a18b5d009a2d9439489ef16611b360a18b5d00362cb459486cd0eae2d32366c315168a050c5ae80a10cd601b45a48b4105762d8432a807b00fa015403f805300ae420405280a311d62cf2335c1430cd519be3c58b58862b050c5ae801b165a0c5430586f8862b006c596814316ba2d643c59271009e003a052c14316ba029403d807d00aa01fc0298057014242040a18b5d16b20c545a688bb16ca00745a2885504062d049618b3c862b050c5ae801b165a2d6491b878b07b601ec03e805500fe014c02b80a121020134337860b16ca2cf45a092af168902860a18b5d00362cb442b80a1193e2d62050c0a10d9a050c5ae8b4d11760292050c14316ba) (ReplayFast.packedGroup 6 0x214c61590171176002c49483cb125603fc1b08a011a2e357c8d58f551c4900b6430909910aa015480b802d184d015602a827d90aa300202ac05516a22ddc5f784c516ba2d2c61583df06a209f400a8c270f16171c007833924e2053c9d38495092e27dc2308415278229cc44587c5251d09f65a88b7717de13145ae8c21169630ac2e08ac3184e171c3078c1119364e9c013827c96bb2d445bb8ceb184d2d465a8813096b34b5c4514b558ff6228a5a8c351025e214c6158b51082a106c4948b5514e62d6464f8c2696b30f6c5ac846109223dbc2064b5987b630ac84f8883161a1f14613878b06724934247845f0f692d5606e8b5896a3214c61580dd06a22d441d38b5514e62d664fb8b5c96a3214c61580dd16a229cc5ac836b1306348c5aed0bd17dd2d661a8833d16ab221c44587c7184e474464f909e96a327dc4bf85cb109e0daa5a4c4b116912d366b28c269697218484c4b4989da55925a2c09b012e1b5a4aacf0f246a1184a3e85870b1634a23aec78d12aa093a0c7c5050f7e1d748ff4095831e02525a0d38b0031295e26f8a56967b0ab41548a96961f2c3c6194b3996ee1a5c5bc41cb83960e6a59ac9510f1909c604c809709ee008c1384b31824a4802596cbef0d2e2fc2594c7572031284e4748a12964b204c3e14b0f961e3062204c6d7081200621cac39501992c8e48886e28f3f11dc3cf4b21992a498c9728018963b03c40d84b19a4920a320ccc19900512c466238bb307522f2a586c23b11052c2e72f8c5295d30e741cd823d15d12c261878978960b30d460d953b0d2e00dc6144b0192be2a5a328c6350c6223e432886e295fb400c5ce8ebf179d2be693986be95eb0e9c19e88bb150229fc542898b1abe289c8bd8791110e16542298fad049a2d9a15ec2bd00f1010645d8a2500812bc63e7878c95db1c646024aeb8e323052574c44715911bae5078a73150218bc3168b170dd52b9e3d986be95bb214c5fd494d898a339439e82e112992b563ab86be959f2134427833d17562eb45d38b8729521a9c3bd8ef6959353a474e47cda62e123a045cb9f11762e5201cc039011501f601c807c8037006c3e648ed803600e44764a9f8072006c54f4aa18072006c5aa4a97803600e498a43d7803600e41eb4301803600e418043898072006c1c44577807215da4d6c039003626b208bc0390036045a013c039004d09f600d827c93bb00e400d89dc94d3006c01c8ec6935f006c4d74a43803600e47404a298072006c821420f8072006c1074a158072006c8bc46eb80361baa504c01b00722c2a4a6c01b1299109e00d8426821f006c08749fb80363dea4f7c0391cc5250e01c8942895f006c01c84ae93a3006c01c8ae692df00e44b746b3803600e435949a7803600e4aea4997803600e472c49618072006c81249418072463a496c0390036444248ec01b00724c0a48dc01b1281243e00d91d4920b006c98549038072006c70648ff8072006c80748fb8072006c82048f98072421a47bc01b007245fa2cac0390b2900d601c801b006900ce00d8039006523ae00d90d891c7006c8b648dd80722b7246cc0392121235e00d909c91a300e481c48cf803600e484140878072006c04348cd803600e48244029803600a23d0c03900361e8225dc039003612ea031c03900c5232601c801b206d230e01c88d8802300e400848b780722332455c01b0072417a413c039003641923e7c03911a11ece01c88c88f4f00e400d8c648f1b00e400d89028eaf006c01c88fe80b300e400d80588e5300e400d88f8811300e400d80888df3006c46e46f5803623ea032c01b00c91b8e00d88f68d9b006c64346bf80363932337c01b20e519ae00d80390f9d17a601c801b1c1514a600d8cbe8a1b006c65a43b99d7250aa1c8c1f10c2e056443b883103b21c521c3d277070d08365168d5f070e08344414387981a03147b087408677214c5e8430faa0e2f92172cbc117ae4c1458b42c983de04740aa42bb88ba103a01ed4130079046601b83d50856354c23081191f5e123c0f783370306007c073819e853b0c3c19d4119885604620a1c143173d080e7788b9a828722fc5ca404180720c347808040814f11747c9403f8f8a144c3df403b954a0e0c8f540398072080c0538b1d15fa00fc3be803a807f2c6401f8aed02862c440538b1d07524dc457a403d9bae006201cc0a7163a00e4574803d15da050c5888b190f0e0ce457e804f1bfe2bd41d78d8e807300f45768039164a029c58e814316220a7445c88bd16322c8458683392c86331c3f086be853b029c2948b1c807b00f4053877f163900f601c8b25014e2c74432886b11720ecc1c3403b814e21ac58e4039814e2c7401c8aed00762bd41d6803c80770a74578803915da00ec58280a7163a3bc40538b1d08ce0b2214ec03915da00fe0538b1d076600f66e78afc80732bf401c80a70efa2c7201cc0a7163a00e4578803b160a050c58888cb15d231ec6ce8af480732c0401e8037161216bc0538b1d007200fc57e84c50b9227e44e7877d0a1900f601b803d161100ee01b8b091602029c58e85df1fc6280468b829d15ea00ec1d48af115fa1314744803d8caa0b9201dc5df1fc628244c88143162200f401d8391088e359458c429d82862c448d18b18843b486446b40a795fa21541dc8b05007200fc580829d15d2)) (q (ReplayFast.packedGroup 6 0xf2c42a806d10de0bbc35a8457095217ec2558fdf07310bbe42a806d0f1e21843c2805707960b6c58388570b4e37740fd872d1e820bbc0ac867326be5014255486190aa015c16d885713ea3f843058ddc8f1f2154036814300ae0b6c42b85a71252219c00594410f0a1ffc86387e525ca3d041328a7b00310b6e269806c80af215c5e8885500ae169c494834500da0b6c430860f296a185c5fd878f173e1e040a194d900161d34a2087ff0f0a21d69ab9021257e1f0a02bc2db10c2185c0a1860f27ea2154a5a8c1d17f61e3c5cf878117a2303480b80571c5613546208c4f10ae1e145dc94d920420cf43a6486197f621546068bd10f1e2e7c5c1927902611e3e430804f0f1e003c627478f8f1e218416d8855181a3d843058875106630aa43acb8317a2307408488550286315c5528a011a2e215ca67478f90c22e0c5e88855181a3d843c7486185b62fec42a8c0d0286185c3078c1d27ea2184620806d2479218616d86170c1e21546068f6110aa52d45e8885717720cf40228855181a2094062901729611d3662480c5223e0e1a16dc2db0e9a0f749cd8c4e85b71d345e882db173e385442a8c0d028601b405385af18822fec19e955f202e33ac62742db90aa30340a1806d014e16bc620871918ae2f447b08273048e215c5dc82db074a4fba3c7ce1510aa303406e833d0f1d20ce02282fa8e9b2f445c18bfb0e9a313a3c7c14310aa3034620806d0e32029c2d791368e9b2154606923710ae2e7c93c8bb88e9324b435f45a98ada2ca217cc3171eb5050e627926701171e146de4013961e2154009808b0286225c9be8ffc8287005401b86950116004c0a182f88027215434a85a91ffa022c00985a71252215c34ec045001516162628d212181121e4b287a688eb068471c440981ae037c5734143828624a4098833f0f2e21546968c9b128a08ec75192a685f330c460b869d0d2e005401b8172828722c44568475101a1022045c14305f23ff4529808b008a2092045c87902860be47fe9441090e294c04588e7079621dc42a861b1e82498c9728763003215fc2c28a07107e4a840d193428117050c17c801511762fc443c808b1ffa215ca128ac706fa0cf41d287490b4e49ac4948c6b2a462a643c08d1920fe260c43d87d10fa61c7c69189968e9321540a1448782860be443c94411ffa1e1452942f98d2a0be460c8d2d182a0e4645888ad101a0a1217cc6951162050c34a91811252119c473834508d211ac00c85a9006e05cc34b8c310b6a0be46178a5b14022cb401b81730b6a137c7298cc11e250be634a846908d60be20a1c8790d2a2c147e28e47283622fc01b8c2102862ce4696839080a70ce43c380530ec50e4634a8dd5129e00dc61085b51bae41347728487075a27b419c8bf1071e137c38c8019101a22cc2309163068a0e44308cd0d147217b61c28db6890f3b94435438f88d61b3a1a3c3390d9d050e2da88bf10f20e3c4a7846726b641340a18baf076a34ea0a1c12f245a0d1c0a1438f825e0ebc1c78345067a458c5d78d5321da10ac7b7904d143e35040a1438f82120ebc6eb838f090e111c2358ca90032263c40689b90bda21ac26a876f0e921d8c6174487a6b61e3c9b1904c871f04241d7925b13d63434223898926b60e3c435874d209910d62768f64872316d44f542f1966a139a0b9cc27005b029c00e8bef014e215460084c5009a214c80b802d1726215c5d6822716a23044a49871902e6308c13ec78509f1029e5a8813110aa30046138ac3184200b45c980a718461e145ae8fe113022fbc5bb8cab07621842053c0a71252218484c8c2b08360cfc0168b93044e21546008ac31842005438c83df178a2fbc8798ce5076228ac5bb89790c2e369c64d40a7984e029c21793171586308420a8857175a2d845a58c2b002a00b45c9827d05e2121c1c892931f7a1e1461183df066209ac9898bc487bf1c64113833d074a0da453386d31b261f4c2bb4391805a2c1c5f78b930f6a20cc1c8885510ee2ddc600860b1c9226c2178c7d90b422d440168b93175a089c4228b6510921ed40f98889092a0f7443a867b165509f698b87d908be117423e87b516cd029e42b8bad158630840168b93184e11245e280a70f8a09f4223843518461e1442a8fe1276909f62248c27158630845b080a71b0e07e4647802d24ae124c192883904fa431c61140a796c20f7c05382f087bf2b0c6108c2716c21ed43ff845f03e6308c249832504f90bc60168857184e11245618c2116ce0c9413e8c230f0a21541ef82f084fb215c5d6802d172611245e283a5067a2d441138719048e09fc4ad8fe704f92d9e422859f0b42335c00c4b658f0a1ffc4204449879624ac22d844926e52d860988c25169630ac0168b93158630846138b512bea28d44c28a2b19ce00545ae8c231d6e39ac5e2823d07964c4a5aec02d1726089c42a878517de30047f08b77076252047624b51805a2e4c3c08bee9587015413e45c79176470a02ac8612132171c60886e11ffa170464d8c2b202e005402a8bc510ae2eb465080271e72486a2e3c6e100aa005461588bb1856170480b8015178a00b45c9885702620cf411383a5026e108461383df18461c643ba8fe70aed0f7e016878524e24efa02ac6e1005a2e4c02a90a516ee04c43768bee80ab005460886e10b82326c01688570262) (q (ReplayFast.packedGroup 6 0x540c752869b21f62e24271866f0eea3a721e8cbc3067a02b451e84150e4236348cf8c1710020a721e2c02d006e05cc17f800f22d227cc6d680130b82015432f83db0b5e022c94d88790e3228f47048f2906720e4474a84611f3e3f5a17fc055011600b401b81730b822db45bd8b6b067a20ca019c33d127e1c64274822713d625dc4288979296213944ad8a01147232ac4c289f3098e1a7c8ee95210065022e1e888570116004c17f8055005a170443c83c487a3215c17f85c10116004c02a88790f0a38221e2cdbd1c11022e016808b0f1213e41e2802d19be11ac9ac43c5805a0f1440d881d003224dc9ac43c581161e2427c802c811700b417f808b006e05cc2d7848102610bfe17f802d1aca0d7217fc02d1962276c696835c80ab015401682ff078a484465243c5805a01549a982fe86af4e2430142ff956600b202ac02d00aa2aca16dc8b107e6353a02ac055005a00dc0b985af001e197c2e081311e4e50bc75189f312f20cfc433892880ab00b41e8860f023e41ec836839d0da2446a016c02d001e005445d85c10cbe015449485a702e61a6416d427d9a2626cc452827d11410b8e34c8d131366229418680a90c5e06fc4d642db8b8224a42d381730b5e0df4224841523de0f145368d131366229413ec30d0c5a18bc0df8575135906a63c08f2e80ab04c4016800f002a22ec32f85c100ce06a453f8a6d00aa061e098833f10ae00540058fa912f2134c16d8ea302e61e5c34c87191205015642b85c10b5e002c16d8054821705749b940b3974e03745b8402d801e005445d865f005a05cc2d78699021602cc5578bbf17920bfc38c91b10ee627cc4fb8f011e061f443e98d1313661b34452830d0c5e06fc3d340b3801e005434c85af1176197c0598a8114fe27dc6af89e10bca221c316862f0a82062c1718ca7156e2fcc37a8719135226d4819833d084902ce00780150d3216bc45d865f11421fb40c389f313ee26cc539862d0bca02cc5864187802a003c45d869911421fb42d7865f030e09f45078a730c5a02cc2f2427d801e197c2d78ca717e61c644da833d0261061e653910e8217003c00a802d02e61a642d788bb0cbe1d1c42b810b030e29cc53689f71a2626cc316851304fa08ec17f8fab162e2bdc452830d120615d43d2878d136a336453442ff994e2efa13ec785008a1ffc81090c70f761f6436a8a0b04d233749b241878f0a22ec2f28b0d0f8a01143ff90c7107e4a947df8269042e1efa085c747002a1a642d788bb0cbe061c085879728062f344f98fab1205061e54089f72805042e0858eb1161900b642b800f002a22ec0c3802d1049061e2e0874a805b170400780151176169c494869d00d9009668989b321fd003e2e0800f005a30cc012806d0b4e1e144948131204249c403384d51826004c5008e3c804b009461985c1001e2fc40b989450b5e061c816927102622f1c3c2833d2abe30ba0c3cc330b8231ac0168bf11826004c17f878524aa157a012cc33005a2fc4012880104fa0bfa016c02d17e2061c17fc5c100da30bc4a28860830f00b4618871b24da170463590f517e2215c09881870b4e0bec8318b950f02453a0c3c71b0b8243d44a28b9729621e0419e9063172a00c45e3402d9862003c3078c3310ae48dc9388baf172a2c1c1ab8785178e0074617954f0029003e098804f0b822de45f88351186622cc00a8889005a01b42d3892920c6106c033891f1312061c5e384d3001e2e5442593e0830f0d442e0802d0b4e418c49480dd074e02b48bd813b089a3fec4bd823d0ed623cc7a88b951bc6061c46981e905fe24e2444c889186522ce619803702e622262d7800e90cf3a541e586c9262624ac2c7928a801f013c5bc8bf1001e50e2430cc13002638aa419cb7116e64f545bc878f8c96557a3a6cb730e32505a396c8df17190f3e93c8b9a85df33344bc87ab0f5a0d2c28c851505522b9a0d2c5af07c9055e42980568287105422440a7906601b2050c1790819015e42b8057079e0f443968b0729b2313c050860f023e41b462d907b073a4ffc96240a1834a0bbc42a8c0d1ec22fec0a18c57183a028405390171c56157c62084d52001029e5fd8855181a015c1e783d102860bbc0538f6118ae185c0ab88770f0a4aea0abc5af1456055c519472d80ae134c6208c4f079e0bbc02b8bfb10aa30340a18ceb186e405c8848e2b214a30721e7c855181a050c17780a70b5e013c42b94270146313a091c2570245069642a8c0d02860bbc05385af079e069442b9426834b215460680c502860bbc0538bfb079e2e7c3c0872d1882315ca058a59183a069402b472d879e2154606814305de029c2d7805710ae509c39685f918391cb65fd8855181a015c1e883cf173e1e0458380c51892050c17780a70b5e3d8462b8bb929b23cbc1c39017145628cc30b81579b5a348c55281570b990f3e02b84d300ae0f3c062814305de029c5fd8855181a315c620940b0ee6296460e872d0c1e047c83d869515d11cb65fd8c410ee6050c62b940b10ae2ee402b83cf018a215460682ef014e16bc7b08b83009e03741f285cd288627cc4fc878b19ce32ac74e8d55257512a66069017194d0bbe02b8bfb10aa303403685a71252215c5dc833f05b62e7ca6c878105de31241c38a35130a12a42fc8b8307623b12254d4b50e990bbe3c7886100ae) (ReplayFast.packedGroup 6 0xa962e0884b0b5a44bc5f693e116e901b6098800100ce185c0bd80450476170403681730b4e24a420d888b14e625fc007912f044e3aba036c1310002019c30b8045047618842d780131252106c445800f14e5019e0bd80450476000443c85c110ae0a9403381731c9219540368ea31bbe0b349d6406d80ce05cc32a817b1c920004026801510ae0a94022823b0b821e140988fe113ea435c353806d141e29cc540913d1116057420a841b052a24a417fc40d0822117c66582f90ec90a56000804d002a1d8c8ed87690fda085c45484470d8501b6724800e80cf0004026801510ae0a940bd80450476170403685a70f0a24a409888771fc227d4033841b074628041e787631012476c011823b052a07cc35d92910e2218ec17f43cf8b82106c26a826105fe1a5471e8ccf17da2e441aed27916e90bfe323863f02ba19244458a7314da25fc3b58f51160505ee02280010b82182c42b82ff00da209435a837f054a17ec3c284f102f621da17fc13102e619542d7800110ae182c022823b10f2170417f835d054a1e147f089f5079e4f2c19e8979145627cc4bd872d00aa13a21e7c5af008a0f1638d8b7d173226c45fa435d87b6399a17fc17310ae182c75182ff07b6327c43b835d16fe2fdc3b781a485ff3a8c0b985af10ae17046ef82a5059b00849f282cd067a4f2c19f801312510b362d785c10e9a25e406e89f321b908d672486a71dc628045028d17196e47b405982ff046a0b345d8423589be08d217fcbb301ba2df211ace7714b61dec5678b88835b1f3c4ec404590ae011201cc03913cd0116022800110f21704152823505fe008630b806d160e0f7403881fb02b206b40ec8429004223c217fc131008a0a9411a85c100da05cc2d793e50caa170403681730b5e1c641e28b71171a0ec411382ff1ade3b1217fc06d05fd0f1638c85c100da05cc2d784c5078a2da41138223145625e417fc33f05fd0f1626287190b8201b40b985af01ba0714a5882ff92520cf401693ca854b2ed41ae8b7f17ee2e6c24080dd044e0ec4427909b159908d611a80450002013400a85c10ffe1e14863876310ee13543f286170c16098466a85050b4e05cc724865527621a9c752855f098a02ca130c261259908d602283dd079608d45da8b7f17ee0f3c5e642358796011400085c10ffe1e1486392930ec60be409192b519a9048e3ff87850796431c17c87bd1b0e07e43ed85a7296e0674439910a808b01141ed88570002327c2e0806d02e619542d788570002013400a81f1176a0d745bf8bf7187a037495784c50ee60714aaf87191c2630647838929067a1f14305942d04362f3440f812312561af40928b490bf507c642b85c100020bfc1528b07078a0f4421441ad82b61c4438a8235035a57c208dc1f102360562214c6171fc207ec1ee8159085213e49ff81d9092a20f450144f987ba07ec5a0866c8853185c0fd83dd02b201c404c859f0cda280c38b85870b164f7c0d684b3153a57a21e8c001078a0a9458382ff0b8223bc1e8842907ba01c4010826f8032167c35e95a0804307ec08f83312c82125485a81ab04de0c6410c8021219910a600082ff054a2c1c6e843d180020bfc6bd83c586ba0bfa1bfc6bd0b490a9600082a505ff170417f80a702e60dfc74f85c1014e05cc32a8001078a29cc4fb90bd07a10f1611d80450b82029c0b986550b5e04c40008887078a13141e8cc9f17ed0f1664f8bf7187a1dcc38c8f0706b2557a1bfc13101ba0bfc0008c9f16fd0bfe09885c10002013400a83d102e616bc32a800f141e29cc1bf91490f52466c58687c50fa212041e28ae327960cf427c8aa316d21afc1138d6b06e2035c21489410a2648c417f437186e20db227cc0dd06e23b14399873b29610dc64bd898312f2348c39885ce801f28bc4fb897f001e1cb411384e901ba0ec42e7801706e247748938421142913a6113800f0b822dc43bc87812146173c672922509f10f4609885c10b4e24a419f841b09d229cc517897f07a22a8c5b88b690ef21e0411390a319ca48941b784f98fa61f4438f840887a313a41e88a7289d317042d3892900da04c4000804d002a02349ec87c5159608ea1e8c13101ba17042d3892908360cfc0368001009a00544fb897f153638745718c850c1634744fa43c582e619543d491ef028624a21c8c4c50f022c7a17fc5c106fe4f2c19e89b512f225dc4288a81145627cc65b899123ae1cb46ef93e51246233c761419d8ffe21d202ac227267500b61e5845b08920e6c1cc842f1c7255bc847826a80270f2c22d844907360e64216842f1c72104c18b8e70801f00bc01585ce8003215c000813100aa00b401b8173001e004c2d7865f179a380c5fb408b936644f2009c001011630f2000c0130001007679a9413194a1d82009c01d0059000602a808b005a00dc0b985af001e197c0008bc317562bac19e897913e6329c5f6400180020d7402a808b002600b401b8173001e197c09882ff1c5616bc32f887917920cf465384c513e627dca5889b314e63a8c31688011e0a144c3dd819d1a010bfe5f9803702e616bc5df8ab700662e343c58339071e0e447e8939880670e94019400182620bfc02a808b002600b401b81730b5e003c32f80dd22d227cc4fe8ce71b5a26cc4938985253618bc1e28ae31a3600044948e9523021fb47eb81b307a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105e2a184c8868f06b428d421386861f3a0b9c3471846084c61081731852105c45e85a5185a309c240860f1aca2f1423586d70c4e45045c9462786721e1c7e84617a3323292307d1991b4a2a9a282c43108c246044578fd703aa32721a3c17318521dc42828bad0426308443288bd0b4a4cd469d8c2d184e2f141d983b508ce2e4c5bb8347229916961098c2102e630a445e8c27007a30b227dc92d18d900f627d91c70079141642d85048a83068400f448188ce2d3223ac757242e269a22cc79908ea104a109c213184d10a61e48d848427084c214847d08b230aa23ec82d105e1f846858cc70d1607e424987130642076c2c7801888b3084c214882f02e630a423e88b9185a203c4068f3700321f549218ba488532fbc2148c2b0b4a12045d6817318520ea41d983b5178a2e4c5bb845903f6150425593a10ae916960b98d8f185115d67e0936c885305cc2148c28820304ec8bd81010a19151e03d87ba8427084c282cc2b02e630a45f784298efa10a40b9886b1851084e1098c270a4a151c2ba85050e0620ec24945758a8e309c109817318520d3c44a8d0b03f2124424983a306723bc45c94547984e05cc6148481175a331c2d087e1107e21143b783391c3e2e4a292c525198e1a242d087e10e26122c422452589f21414685883b1f3114162d081eb26da20f4a3f44f9869e22548988d0a80f70b1415f807b003214949208626842705cc6148481175a13e410983a907660ed46158bc517262ddc2558505184d1506342868b1be61a2422092448a0b0ce42cf88450c7a01b227cc1731852363c5f7449b88ba4bca240c1731852120427c88b9185a141461381731852120427c88b9185a10a424d880f101a0a1400c81f31ac6150224dcc2702e630a4240842909360ce42a0cd411725126e24d817318521204214886a8a0b11cc61144f988fa1202274c33907a6123a269c7d10d99126e3b78c2702e630a4423855d08762fbc0408783009e0b345c941e9836e07a2239d199295a11ca240c85b185511f60b98c2910d210a620b842904260e8c0b98c291172309c6169219178a0ebc1d68b77172607ec8648339143e0a3c21d441782e6105c614442982e630a4214877d17dd10a60b98c290d8a219220ecf6f12b9084e1098bac882f385c5f743f78e7e0d7c44242778c262a42109c17318520ed45bb83a9178a0ecc5c98213023e3f7413b83dd99a6459a13bc17318521b144328c7b18461ddc5f7421382e630a41d48bc507662e4c608821318421b141ee8c2300622f6c0048a7f10ca1dbc99182771b1230b2109c17318520ed45bb83a9178a0ecc5c983a3184e0fdc0b9821318510fde0fd8173185222e49db936f18590f760b986c51cde30a21e8c8b119821e7a1e7cc43006e308a1e2c7ff1085073619c848f143e49340e692628787201c2ae435d8d2a22b219dc7771dad014e403805285ff05ec5e78859129d0b7e38c8db704f61d72081c34302060344880417b90aa2f04000833a80c728945398a811e021bbc441888700c6151c48740f39096357c4f080f2807f31340bd8c4712aa30fc02e8719006e314c7fc8c2928fa05ec6239287183616d42338b05102e11845f2830f179e111c1248851136e26d44d089bb14e60fe4316888b054600fa124cff91852306c2da8b05186a2b5c20f841b083a27ac4db8bb71402348c4dd87950c5a18bc0b4885d18161b749d380e10a7a2c8a0bdc037185211845f28467061e51f42238ad7189a504c60d8b050b6a0d740bd885918a63fe412488ab08364c72124c037185216d42308467061e26d20bdc0371852306c2da8467160a11845f2830f179e51f42b38447186a2b5c605903513d621444db89b51e2e52c450089bb1156126c2f5869f02f6257c2f4810d05fe243448987570f661be412482df12150bfe2338bcf183600dc61485b5160a11841878be513d628042f5810d186a26dc4dd895f1a461b742238ad7206a26d44558c97112e0bfc0708a8f083623021aec79714d50bfe81a8c0b1852306c2da8b05186a2b5c4f589b7136a325c5008d23137622ac2f586dd02f6257c08686f9082e038217dccfd11f10b362cf85a102ea10ec50f81cd03f235cc74842a583f60f0c215845b09210a5642a8c04846b11a4235801908fa490cadd41f1867a41820c9c98519dd05ee28a86530c59019e1ec8fd4808b0efc2d0859f09564042007d4cb112e214c8178067008a003c0fd806d1dda56141d1817a801f214c8178897001d011602294cb10a640bc3f68897087e331c21891850ab61a24af7884507ee0ce4994406780ce5614429902f10b646a48c24067a996214c81787ed112e0ce41ec8891198e1f8442285a107ee22f4033417b9b9e443a036c3392c85019ea6586e10fda225c44a843f086257bc0058ed924990116a658853205e225c685868b001f0fdc45e8e17221d0006022823b0002013400a85c102f6003c17d8857193e2ed43158adf09a6064a007c00100ce185c0bd85c1026207c4036800f0b5a2934897835d17d9003e00080670c2e215c2e0804d002a05ec0f8806d10de04c4022823b2762003c5078a731502222c20a841b1252169c0b982350d4e44f414a815d05fd07c609880010c2e011411d81f10b82195443f81730b4e24a419f82a5067e17041e293f712f2348c515897b0e5a089c70e87790e85) (ReplayFast.packedGroup 6 0x3cc17f8e57209a22fc2da8697052903ce091803d006e05cc07985b51fe503ce091803d006e05cc2ea80f30d2e3fca079c123100200dc0b9864f01e62194511876f261e1bbc19c935c85b3225c01e90291552048c40091f726563b2c45680190d2a0b64432876f1f9a4c3a16cce57209a253c45f82958e3256f4a8840f393c218bc6af80f31a0e0fb44f54123807a2aa44008d2d05b2048a116c04b2225081e38c85b510d6137c4f58610833b00045e78c1b1d0e2f920c3c00118362fe425b8c0a82af000460d8bf9045a2eda091c6d703b622ba053c0a7130e1b240c38156814f11c41d0839b0746029c133819d10d2048a0cec00108e21b246b28f3727a5048e00084710742029c7758c5304ce3d3c189815d189a000401b817311ca201c61a8ff924063e1434a8ca514da306c4d985d2814f11c41d08037014e085c0918412814f061c23880a6830f025c04d8471006e261c97d831b08b1055e0ec8f370939048e09181d50d91050e0008c4c82630f2409541238816150420941058a8e1ef2053c3a1236609aa051c00116ae4f4a047c2c508da0cba02bc80f003100862e485cb01b6285200ac00115ae2f94623816902ca0e52009c0011d1e306a000c8570286215401080131252214c3c2805700022ea4004841b14fe028c0b980a7180625146de801524d6023c68382e524e229b464d8186814f21544298057000200843c28fe116e617e464f8b8f00962ea41d88013125200244ad85590c0e1e041418981047a32ac8638387180d028e42a80a710aa214c02b800100421e140518fe1002624a45d485f9171e04140ce8c070ab2181c3c08d1524ed041605180210f0a2154009860b06fe1ad46c58877264e048c79940a3806e21544298057000249ac053840e811f21544298057000200845d48015180604143c2887724d6004c494841b067e013c5b980a30c36023c2ac8b8f076204da082c01312520f6c2d340fd95822252026c6170c1d0086529863d00421b8442a8ba9009a214c07e803d181103f600989290c7a21545d48057001229fc01086e1009a00549358c090b4e0b9405190a5009d01360098929067e30142fc8c9b17fe3a9c7178a0115da27aa010c63d009a2afc31e829502ae21e4305863d10aa302491b80211bbe18f45b980131252055c5d4800912b6106c19f81730bf2302491b8aed171e181c2ac804b076225ec1418a6712f209043e982fb0209013610381310c7a0a540b9804d002a18f407e80131252055c0048a010df617e642a8beb00022b72243c46705b70b6c458848707320c7c65245a791764552042c08502d9121e45691931949112626f85b51e2d103e0099364879700dc0b942b18ca21934318420d8f5a2cf43d5420790a6015c0008abe82671a847814013841a214c02b8001002603f642a8bfe8027214c02b80010266081c4298057000203f4009829482f70e9419e8e3322f607c411f8af080e32a045508a64802704c4009817b10a6015c000833d00e221542d38173180e32245f5427d890e0ac2106c85300ae000409980fd10aa30145c787750286214c02b801d002a000409980fd00e2004c0bd8855180e30145c78eb710ae28e44be8ba88287214c02b80010e9d04ce42a866c81fb215431e801301fa2fac4808b8f18121e149388b73009605ec42b8ba9074a0cf4429805700e2301c2d3817304761c6c3c085590c2a57d451a813311d2261411f836905f61084082c973222503f642b8beb002605ec2d38c9b12022e3c0388c0717521c6c3c086150476055a038c15700022154480807102ae000442a85a7002604146028c090ffe1e14949876301fa1d92082c07102ae0004429804d002a21546048b8f0eea004ca348747157605ec42b8ba9004215645f5833d074a0f7c5b984230842012c09987fd126a25640828ce7119e3a72038c8550b4e05cc3cb801302f60f8c4298057202e000455d8c0312022e3c038946910ae1c645d48559067a0e946048f05002a49ac98283df084610842bb8a2d1abe364c39189eb0446171c2de86bf00ca258c3d989c1126626bc26482b515ea0c3207ec2f9256a1f0a038c8550b4e214c02b8001180a050c00a930524d6300c0b980fd00e22d7c76487c5267a29fa038c01302f621542d3885300ae0004602814301fa405c42b8ba9067a24045c783a50ab249ac09b841500e21b0c16282f90eca21c43c28b128287204474a40fd8ffe3022038c85300ae000442a89010b4e05cc009844708c2126c9ce801524d6204c7ba876d17fe135434e406b85f24e74207402d8b6a147c2f5401390aa169c0b9866d10a6215c098805700022e3c2ac80130796116c43393131256558c00a823d04ca03fc0168bff00d62c1c5f584490f0210bc07e807116e60ec40258aa51b8e0a0a035c5a710a6015c0008867002a04c43368b8f10ae156400983cb1256116cab19313047a0994016865d193605cc1be83e3202e49ac13e8a6d0286221a016c057000205cc2fc8127024a2dcc5f5957d0762012c3c0837f0506405c601926b12b6357c1068f8526be14bc03540138cda169c01680128d3b34bc8f5466d90a6015c00089008c7b00040ab462b867e059c4da948e8b4b24a45f24543802a31521cac5190a2a2b9a0bcc6cd24e9053608f907b0c0613c47a4906d07423d3c0a6839502f23f7a240c011128d)) (q (ReplayFast.packedGroup 6 0x16b41ed85b10eea089c87c898112f6260c6558cb71a26289c6728e9d1b7622a411e84e7088e15ac9ca86f103ca0bea1cdc71b055e08841cd85410eea090483a890b14810e6e157833905d222a45408a7f1262266c522823d0f62144c40742e9878e0ce422382e9092a01d497f839b024e07f2407c3c708020fe40ae841502e60f3456047dd8b5e192c4da92db141e113c2288b010c591e8e19f879f90b60bfa36cc66123d118d64d0840087ff0ffc1fc81651199161e1ff87a30c69160618792dc8a5302f432643b988e20b9400083b927850d7647c86e2802b193400a80bd90b20cba00ac4710c9a050c05e80150a3102f61ae80bd0a3300f41ed40bd896e0f2c32585af0e361f142ef885b05fe160417280b79c560fb200ac4b70796192c23881430f961f2438d85df0e5a12743f6880f100e20341728019036602dc5008a39002a3e7405e8d0f0a82138c3ba866f0ea502de1e585b508e2127468b89e113d6146473f85c9227a169405b811702ba07fc36c4015828612dc1e5864b0b6a11c432687cb0e36177c39685290e6a3a24a5889f3136618b489e85050b4a0d2c00a4529900e0b941e585df0e5a28047ce84e30b6a17ac07f8d0f147220343f6871b093a1d4c11e852908da1e7c69b4581896e0f2c3258d2d1aca201c5a281db003216041f6883f03521e1c2a0451993c2161c28c862c8b0f27844f5913d0696258223bc17f007a12142c3885b08ee4cfc04b809b0f8a510c40c94ed156a2d6a2c3c03d090a216ca218ca5116a3704093940882ff121442d817f08ce3594a21417f890a4a243e28473102205fc45a8dc1194a43da134c2f904d21ef43e180230fba161c29a474f8e9e0f4242bc7210fe2341221acc61086912165da820510ae121417f8ba71ac221a45d880530e61215e24282ff08ce2ed46ea803d1aca4a7c5d883a3078e35045c34485976a486417f8485176a1e0c82a88568f072cfc8648730890b0bfc3c18b3f10ae2ed43b784691e6e3d0c01b880d0b3e211c41f8485066e360c389478388d23cdc7a182ff03f62e9c5da859f0e2608d40368731170e1e0c42bc86b05fd0cb63988469065a0e8c8d08b3e83570f6424b81ab02a9213619f928c8dbf1d5413d875d001a27ea107c84d041d1b4e1d286d286230efc18840038682000a060c84f018107363c381cc8db716bc86e410596be0412282c03d0a09188631086de8d1b188436d46458c421a3200fc621003d060e31081828a6b188429a41738c8a05ca321c64302e51346268817281f703ec0b9452d8a5a05ca33cc67902e519f633e81728d031a040b9463b8c7605ca0b8c17102e518e631c817282ef05dc0b9417d82fa05ca293c52702e519fe33f81728d971b2c0b946bb8d7605ca35bc6b702e51ad635a81728cef19dc0b946758cea05ca339c67302e519c633881728a6314c40b946c78d8e05ca291c52302e514ce29981728a5714ac0b9485588c246cc1d08413042e0c5c1358a63246a029a16ac55b05a9081e3b982068007000c4d745d58baa103a0e6c3d30399214e1d68d4087af45d41eb483d90f24bda257c5c7095d12a631084a89067119c8a6482f8b6a295a069c5b301a506be0d7934c88131f1c50d402b80561022017c02f14292096432840e903f334ca1b481d88c6401a282c8e50a0910a6255842884ab025c12a481b877e57ca2a9c5531f95205e1e98df083ef184c0fb43298c96329a163c077065101ee163807a90032cbc2a142f59a160bd2361c0370d851ff680f83da8fab41442d247a9929e11b23d2d1630b491e6682682e48f2b578c1f64793abc20cba3c5d4330a851e26986840e8f0b3fa42a1476993da15022edc5db0a811d86931900a8e9f465c65241b9837226b231fc63f02e5190632081728c8f191c0b9446f88de0e6a3a6d1070c050f3608f83cd0739001e58b800714fd0006000902e807f000401f474b80022c42398c00115f91cb60008b048e2b0004585470380022c22187c001061d1bbe0008f1e8037000400d40f9800203e236ec00114d51b4600091d88d9300047dc46c580024972361c001196519b600090d48cbb00047c640af800202ba030c00100c11946000912c8c9b0004775463d8002587a319c001214d187e000947c8c3b0004688461b8002514230cc0012835185e000940e8c230004a79460b80025162303c001297117e600093fc8ba700049e945a78002367a028c00100a115660008e068a8f000430c454180022e7225bc001186912760008ad688e3000462343e180020f82236c001179d1166000885e881f000462943ed80022fe21edc00118350e1e000861c86ff000430f432f8002302a17fc001176d0bee0008b8085cb000461f429f80021e4a14dc00118b10a5614d83d9009d09867ee84631a96002a0e0c30d13f5030631686330382030205ed0050b6a02f487d89b7137618ba124ce17177d048e130876281e716d495340ed9cde2dea075c00101da03ac42f403780020a7c5548801006e05cc0798c5323ee00f40918c1b187e16d438c82950f8a3c1412442d98eea1852124c001179e3fe41878be5161229b4124888a853f1f5c14acaa9100222b414f8a0c81e73c145548801006e05cc8fb803d024603cc6178bc718262f743b88345040e2fc2079c123155203cc8b1922881e7048c554803d100247dc01b817305b2) (ReplayFast.packedGroup 6 0x1a0433f8f6f227d05ae2948163002a150c056800105ca00342d28471028619343e584b70f8a05ac35088a9150229fc51d8a4505562b243b7877504a21502155c5430b6216cc00082e50b4a11c424e8247049615043e7896722b633242b88e770ede094619c8a4f105105ae2d885b30e36169405a87cb096e12740b586a3115229fc522825104961f3c2024251896e1a8c564816d8ee60fb20b5c37d0b5a0f6c3e2871b016a1274482816b148232dc4c88a8307260e2c45480ff0746216c34a84312a9a1cc4340867f1b4201e4301849b0afe1634a4d416b8b5a16c43e4871b1afa39ac3b9873709ce270c4e389d711ba016428d82ab1992242c5254163802a150c056800105ca193400685a50a5211c40a1871b096e12743e289b513d625e45408a3913e6058c35186a102da489c42d86e502d652c42e582ff08b61cd425f80d708da143474e416d88e2169438d844702d7150c00080b510b610c4aa691c5081a1a0433f8a6100f2498419b88292a120a7a0b1c71b016a4b6c223885b0862553417f840d0c921a0433f8a3d00f20bec19b848f2a120f242a0814daa9e11b205ac4b70d3216bc32592db136a111c507843115de44f2056c00d0a5211c400a80ad096e16bc38d91350c9616bc2a186990f961f2438d849d0b9626d4507913d03121be449785af136a283c540862d227a1e6c05a816b037e22a2056c00d0b4a14a4238864d0e361f1405683db0b5a25e44f9954d0c92194474440ad8c9a00342d2852902861f1442d80ad088e058c0a684312a9a4714017840d0d0219fc53082f902fa01e4930957924c64e120a6c14d023e539404241638f8a0bec42d82ff096e0fb401786ed0a8102b60a185290c9a00342d284710f961f2438d87c505fe170425b849d2a9a192405683ed00c200bc2a0908d0dda28ac51982fb18f2348c903899708da1cc411f838a81bf05f420640ad844e1504017c43124fa4cb444a880922a500362948471002a150c0a1864d0f961f2438d84b7093a1e8c00686950e5a1a6435186a110b60bfc12880ad12fe00bc06f87a7055a26d438d85b30b62058c03286f913be24bc727816d0c6a292a0b1c5b10b661c6c20c90f907f208844cf80111492277c72740df92fe235c36680df21f2088446e402f92fe1c6c3fb89b5216e16cc01740ad85fe11c424e899d148e058c1fc80ad08321d220b1c2ff07c611c424e82ad055e1e9c36681850832185c0ae81630c86191c00d867f093201e429b94790afa526a128c44d05d211b2056c4010f6205742898646805f12743d3801b0d9a088487c400d88e219340a180150a521e8c017800d0f3d021636586c70031003600685430f961f2438d84b7093a094404287f50fee02b41ed85ad136a4fdc4ce8d231372548485986cd119a1e9c0de8400815b1fdc3fa87ed0f961f2438d87c505d202b493e8541044e3a0c129ca2b074902b624e85b30b6202b44c0897b19561dac200891d24fa1f3c2a08221074902b62e084b7093a49f42a0822721f20fb403086bf0f021bb446c874105f628ac1e4811f1ab2241a042c251001a150c3e587c90e36127412982e9073610dc2d985b1015a22a41108a8114fe25fc4cd8a4521f2100403286f913be24bc0428e4e886f150c1f3c71b25b50e9684683ec87371c6c25b849d0fb90ba622384b705d2150483782fb0dda0fb2129c5430e3612dc24e83db0b5a39744da93f725b6291c6918cc92a4215c44664251801a150c3e587c90e3612dc24e82ad055e0e6c22383e707ea09447a983db0a8216b472e822727ee214469189852a420dbc46684e10055094622382e90a82089c83787cb0f9212dc24e82fb04a2037421b88d912fe1afc33081e511f909461be87470f9612dc24e82fb01ba10dc4c0898304a235c469188d70b9a0ba44a989710e6a15041298327076209fa1cdc2af0f3a150c3e587c90e3602b2128c9831a461c6c71b821185f631ec2a081a907d9037e06f89f712fe173c39d90f8815b12dc24e92db1152236454086bf13ee25fc33090f90e76265a006c7470a861f2c3e4871b093a1f14236844d10b60bfc0068211055a1e7496d88a90b6616b446e88d9150229fc48b89530d7e25fc4c5899b083242847a880ad074a057c12881130725084600682ff08da113438d849d042222a43f687f50fee49f42a08731044e0e6c20c895721f10e6e36686bf0f4e23644da8851133a264485d840084232a0453f90b7133647d43d983f908321afa006c2ff08da113438d849d001a0abc110839b0b5e1a6c93e846d0a821cc411f82111ff51a6e3f69263115206cc5408a7f12fe266c87c8af908010e6e226885125b6242c3f6823f24fa1502017c4710c9a005429487a30a860b94000802f10b611b438d92d914fe47d44cd8a81147625fc22692db150e1f2c3e4849d05fe0e6c46c86bf083243e47a883f90e6e057c1568dbb14520fb21cdc71b055e0884125890a805f193424e8471096e1c6c3e580150a8614a43e481430f4600043ee82e510b60bfc40793f710a2285c4bb92db1a4626e44c28a2b196e111c34d839b05d215043ba822704463a7487c823d005e4e548ee881987620bea34dc4b7093a0f6c34d95211199203e24e84b70e361f2c3ee87c90b6216b41ed839b0056237446c89c30d7e1984407854105d222a454089f712fe469487c480f8cc2))) (q (q (ReplayFast.packedGroup 6 0xe8c19c964108822f4c1c78067091e11a400c880d08861ea44324443879659044488d0b10b221142ad864488831e542368b3f074601fc39883392c822f1c1e1c8bd1c2d08d6295863e80ff1e54236877d17462cfc398807f179a1e1c5e483c3178e227c0fd82350f160a145e8832d9c6211b2142ccc7088610c468593eb0b42525c9b493790ae908d659f81fb065a3cdc142859f046a1c4a1e1cbc90f2a11b437083c30c7222f45e983cb10b200f43c987fd11ce192c715407f88da41c403f8bc90e321e54236877d167e1cc41d183390b9e173466384410b26157471687ed009221643c984c50a22272c4e48a2d19ce33947c087528b9f1cc419c879508da1df45d18b3f17a20f0c5e3889f03f62c6c1428e310f150f0e5e88eef08d901fe2368b3f0e620e8c03f81ef03ea11fc24585cf24c649f42ae8d0b034d01fe236873100fe2f1c2e783390c721ea445e8cc707862f4a31cc7951c2e11b203fc46d00fe18d43c190708c6b025c04d83f080ff01fc024879508da1df45d18b3f0e620e8c2e7878306722c6c223849b00322ef45c581db0f1618d43898a5f0b2616843c98cc7098a2f442888009139518d620a846d0c923bb49218bd1108222e4767407f88da1cc41d1807f067241c22fac1ef24c5173e838846c8b9b0ce48c585cb8fc2342c66380668b0f05dc0b943b386a20ecc2ed4537801a050a294c7cf13cd059632b8165002a1722241c6750c7d0ffe2d7863e87eb558c29b43a589ba0fb21b8c0fb0c8507460e883a086570064931872a860b37944a142b7865e19d42d78df30c920fb40309167056e0bec00c92630b920cac4fc88451082273c2c9876f0f0e42a42a042b7824e0fb4197864922ce115c30182fb0e0a13542e489f9139e060c2a083351b55060e3c08914801b14a41ff87c5001a2254326400d87fe0e94006830508e2192432686751be61a2c2d7833707ea07cc0fd87070e120bec27c92630906123c1d183c7077e150417f80dd044e0dc419f85a514c6471400f8183056e09aca9f8564890707cc93182e50e4248643f68543088e116c2418ccb0b4a0c1c2d7833f25b61a9c2fd83da87eb00343268df3066e19d42d783050c920ffc23884931cd2125c22d84ab05fe0f242d283f505f60b9406e8721142e4ba221fc6730cee01e21ffc00d07fe10fa29bd239003110fe18283a5001a1f143268431087e331c2ba85a505fe16840f981fb08fe122424582fb0a4a212406e926307da0a7c02782e5166e071498085af052e14dc91743ffa7d619321fac00d0b3e20241a7864c874b00341828471093a1f1432686dd24321f243e5854310b2216c19782ff0b9a0f6c2d685cf082a10c42d2833f27ee21444da89bb1342172c1d280191e820fcc17d83a301ba21321d2c6950ace1adc1ff83a507ea161a2e7c8951be61bfc37e834f066e163c25584928b9b216419786b519a616bc23183310b961c2c44a45cb90b60bfc42c832f08c60cc492982fb01ba10542188cc70b4a168418f95b1109916362cf91308b13148c31f431f86620c7c422457da62e168422d9313074212248a285f50e250c6e198831b108914de2c4863e8a4f0fec00c44fb9f9e212424d947e89eb05f435d864287f7167c35b871281bf037c00c4305860a0fec00687c50c9a19d4aa6430587f608ec2078305065e16bc236800d0f8a10c442d88950dba050c17f86491be61a24282833d066e150c4bc89f312f613d40fd82fb01ba351499d44f5867a27ac4c48c8f09264a5c00c8b67088e332ca2a87ed25b6106435383da89c310c444a8df3066e07ac4248fcf106a1c2464780188963114c3ab444989ea4b6a1fdc3fb0c9910de21d85a12b410e9e1d382fa883317ec301860d01fe0bec1d3838c880b12c46ca43fb801a050c18785a5060a0cbc23684710f8a1b7420283fb079619d42a1889526da105422184190b5a0f6c35a85750c7e190c23f85270a4647849c085251016488220cc85113420fe47a8879d02ba4b6c203c6950c850fee20285af07f51016223844d271e150a1fdc9b5150221444d087cb0f9221e4370849d0f8a0fec20083f90316059c20a86bf0d9a2a2c463840509f6150a202c8951be60cdc6bc861f1e950fee4bb8cb710f21b843ce83fb0a8600f423983db05ca50ac1f643fb8f3a26d496d8a810d5a1aac3ce82ad18da1d5c54488c6874b267454083fb07f2059c0b2879d055a1afc45486ab0ead0e6e390839389be3432182c8590c990ba632585af14790b9e39683ed08920f6a155c6470c86155479d4295880e0c4c27881d103aa180a049c339052a024a13ec30504f905ae340816a84a303ec06641c1867a1694053846c815b213c1ed872d038217aa045c69900c5005604589f2801b12dc3e2864d002a150c294800d0b4a02b4427885b0862553417f8649067a11b4531845b02ba068c205823707920bec7b78e37092627cc17389b300f219fc34c913c846f116c2059313258e123c7c5823682d719fc03c41638306007c07340ad8c9a00342d2852908e200542a181430e361f140568001016a058c2d683db02d6111c0a3c85b086255348e2840d0d0219fc530817d0c7201e49309579066e006407d848f092613b40fe81470c0505ae29481630b5a0f6c3e284710e36193400a8543001a16940568001016a050c0b5846d086255349038a6308b6) (ReplayFast.packedGroup 6 0x1e4c34c85af07cd09563c383392192493443192630c6e1b046f740b58f161d2c0728645001a177c03f82ff067a0e9c17280010e4202d42d281a710f218d4004841b0bf222ec53f81fb0c1a4b6434a87110c92222c3148a7514da29243b587ab0f5a1b442b982ad0d65069e32280e500ee0e9c398840f034e07ec12a81b1850a43220d3c0e50b4a039425b8645081e1d2c17287210f16000400683ed00fe0bfc19e849d10b21e4c0308773229e2c7c2d98a2b1a26339c28492d8829311fca4b847b112a454c9b440b58e96039417287210f160004322800d07da1cc419c807f05fe0cf403b83a70746069c207843110b2095424b848f0f264adc24d80b509aa1b1c2fd81490c05069e3c587310c8a0ce403b83a710f2069c2fc81fb2192183424d845d15e62d9a0d3c78b01ca00041728645001a1d2c1f682ff00fe1c843b981b1147229fc0d3463580124aca2e7c7c10b9d051671381448b9f0afca61849b0c7641aa06fc469235a204c24d80de8a2314c424d45098d4613f67bf87530ea2093451440f98c1a03e226dc17d03b911a68d68b5f0f7614c4299852b09360064203d31701410fc693187628753204c23443818f0e3f3a1afc78715c104b609687ba84ab590c44a83331be5069ea1083811145053e3dd84ad025b14ac03c40f999a6284207ac17d0f6a0412079c6751129039603f83a9218901de03b873100fe0ea42428bbb074e19142e58bb91172385c3ca40778e620e9c32285cb07460ce43e2807f05fe0cf41f6840f04aa03d425b807701ca0f2c01b864f0e961b7407c832f0cc23e140798a73145e053a07cc3a70c8a039401b86dd01ea12dc39885cb081e0f2c327825500fe0bfc19e93a281cb03d425b82550e620e9c32285cb081e0bfc3e2878b01ca03e43c940e58e620e9c32285cb01ea18643c58077096e103c17f83a306721f1403f812d0fb2361c0fa80f10a22069c75e88a5082a106c53f85a5267a19f407241a78d2a1a6433e875b0c7d04b639883a70c8a172c07a86190f1601dc25b8255081e0e8c19c83ed05fe12743e2812f00fe1d2c36e812d029e28ac5198cab145e344c5138a75154245242e38fb31146068622984550f41053e58f87430ede1dcc10d82e50532488c12c825d09e24d5407482c8825b12dc1f6833d093a0e8c1ed872d077201c43c389b5145e27342db85b90e86086c1af822105423af445b804908a6115437387a681f3197c9758a73145e27dc2e485d110960d8c3a1407781ea12dc39883a70c8a172c20782ff06721f1403f83a300ee00dc3ec8d870f1618640fa8067085e068428884152486169475e9431080d01de07a82550e620e9c32285cb081e01fc17f833d07460ce43a580f918ba069c247814f00ee1054716876f0f0e559c3308619007a151a07cc6dd0e9603d425b82550e620e9c32285cb081e0bfc24e87c500fe111c07c812d065e18241ed872d07e2193c1e5878b00e23af4517835f0e850fc61ed80f5096e1cc41d386450b96103c03f82ff067a1f1444180f314da0f2c68980050f1504b632f92f114e628bc4fb874306c6174207cc03f0c3103d612a8731074e19142e5840f00fe0bfc19e83a3067207ec86496410b9e490c18c8793025a03e407a8d87088a1b7424d94b10caa0fea07ac3a707461cc4322807f05fe0cf412a83390b964324b2085cf06321e4c096860d07b6490c0fd840f07da45cc21780f50b4a00244e58a0107e21c4c2c988371c5a37d402482e51f0e14221f8c6950e02539c423878705c904b619c96412486173c86481fb07da172c3e291450e221c5c03c87e9262e076c2cf883703562aa423d8d7305324c0409686350d6a0b942d787190ee6453a18cd24303f6184c33d82790e2e01e43f4931703b620b40788aa908f6177418c8c5e84ab0e8c39883a70c8a0ce425a806104aa07ecb2086130b9e19ec921892100f109561d18731074e191403085cb081e01fc17f833d0f8a12dc3308255079600dc32786dd070700f4079c0f307b50bde26d85ee84ab1e2c1d18731074e191403f82ff067a018433084b70b96103c1f687c507e210544428a7314da29dc6d98d13144e09541ed872d000a111c1c18c5d0bde077c861425587461cc41d3864500fe0bfc19e80610cc21e2c3e285cb081e10544428a77144e29cc4bf82f7248612dc25a83ed0c12177406780f106de361c03c844504361ce42ab864d09aa13f42fd8dcd09662d0c042825521990fc61d18731074e191403f82ff067a0ce403086610b96103c1f687c5092e123c03381df03de111c6c3874b0dba1a2c1f882e5244e1dcc0d88a7e87e31e1c64a83f08d1712dc1ed872d077200143c39263150a211c5138fb48b970ce42e54661867219842e586188cc30f2c01b8859007e1b740d3848f278200f4876865185ce0b92326c3a70c8a216420786dd0e960bfc3e2873107461e2c0d88a3914fe39dc17287872446325487584f11ab600642fe82c90d2a03a445082591a790e9e03f8b3f074e0bfa322d071028506b60d691ca8c7308844ee43f7a55228b46af89eb229222142e38fb30b6e01941af89c109921d0a0d8ca2d1abe0fda072c177263606c4072853302e5173e19982f72c851446223844d091a4c5c2d24057867249347e7805688d314c43dd44438a62110635b863e80ff11b4838807f0f2a11b43be8b3f0e62)) (q (ReplayFast.packedGroup 6 0x1a5417f83ed0b4a51bc1ed40df8d2a183493783da81ab14c431f409788b609941cc8131074101fe29b847107da0cbc030857b0721008e0118fbd19ba01d429a40778a6e11c42a182e500023df439094211cee2dbc3d590ab0d460c0c25182f080e319cc21f843b066e1f6c063849680831ebc3d687f50a3500ee21580de800b0954072809700821cb401d83cb0f160f6c398864506720e9c03f83ed000a1fb403887ff0f6a0b940d084df01aa2a02038c0050fda0954072809700821cb401d83cb0f161cc4322833900ee0e9c3a5800d00e20b943c39263034229fc52287ab0a26069e0f7833910924a3c62e855b03b6074c32041a19152111c367407180760f2c3c5874b01ca191400680050fda0fb412a809700821cb425b83db05fe127403f874700e1001607283ed04aa025c020872d096e00ec1e5878b07b6191417f849d00ee01fc39880050e96003493e82e5000201c626f80d5148e2a0403890ab1152103c0d382a3088e471206acdb3147603542f740058c8a039403b873103ba010401d83cb01ca191402e8619081e0fb412a80970e5a12dc3c583db05fe127403b83a7025e01fc39884df05161dbc1e28271144a29cc5408f012292068400242719b6628ec2f685ee84ab191407280770e621c642ac81dda4fa0b92020c03b0796025c07283db0c8a01fc17f833d074e1cc41d181fb1a7e432420a8285081e0104324843f0cee19c417587930b5a018474494b113ee29cc44585370ab231f2020c0e50c8a0e8c39883a71a7e07ec01d83cb21920a1420782ff00824c5c2d28009147228044e5807707da1b843c5809707b604bc03f827303ba49f492682e50ede137c6db871904f60e1475484750d6217ba0eec0e50c8a0e8c39883a71a7e07ec01d83cb21920a1420782ff00824c5c2d2800914fe525c223878b0fda0c8445480190d2a074c32140d5870a1d62020c67327820fec24d403b8e62191419c80e5074e0e8c01d840f008207ec69f90c9198e0a3c142404181ca025c322803b008201fc17f833d0ca2039404b872d0e6201dc322803b081e01041ed85b500fe0bfc19e927d005e1fb440385a525ba1e2a020c40f00ba1b7201dc0970e62191403f80e505fe0cf403b83a7025e015c3c580d50b4a077412a84b70c9e21e430c83db0d4e16d424e80411b661a7c01d8a7f150a357c99e8a271f661e443e890b884ab19140728077074e1cc41d18d3f2192100c24d87c10db9077607280d50b4a1cc41d3807700fe0bfc19e8645012e015c3c583db0b6a0ce409783a3136a0774172878700824324431849a80832a041ed86a710f212dc30c864f1f5601020eec0e505fe01fc19e80970e620e9c03b864500ae1e2c1ed86a702ad0356072809707b61cc41d3807700fe0bfc19e864500ae1e2c35385b50012280451c8a7f089a22a43f6927d249a0fb4172876f09be1c643aa83850be1015e19c8037071e015c3c386dd05ca0b9c6bc861f2191025e322803d0e62191419c807f01ca0bfc19e8077074e0e8c3c5809700ba103c12a82e501aa34fc8648415088e03a442285a10b3e4c5c2d280091312020c1ae86b509ee1062041c3ed0ee61c6417f85a5001228e47548989088e177c19e849d025e05a40ee899d136a09c404187fb09f909c62dd85df025e09c40d9943b003109c6286878d2096246408941dd85fe16940048a391d52262424e86172bb2059c15184fd0f7e1fec29a878d093224642868113209505a62de816928c503a630690c91a7e0ce43da88030c6e1b0422f82c90c0256849e082f304e220c414c40d581ca0e8c39883a700ee191404b825505ca017420787970f160fb419c82ff093a01fc25b861903ba0a2c3b7871902660f1402f80d5029e03a47d587a70d9a45243e982291bd503a603b835d01ca191402e840f05fe0e9c5408a7f13ee00242d28b5f219a03ec06680cf01d21e4c0308d5c86bb14cc3dd414f88a61fec1268b5881ab3ecc5368d1301aa114c5aa40d59f6629b46898fab067a1c6453989b512fe28bc3328423030a04cc2ef87a70e52053c912836f19ca03542df414f92ca1e5c250814f0b4a11346b3405f8e3204cc207833d093a193c34c943106ba017c2118be10cda29cc53687fb136a344c2de85bb1f56006c3d3850d0442241c4b282b486bb1a6438c83c502660d745398a810f223eac1868ad486bb1c641e28a2f06ba1f4c114873e86bb0cf438c89b528621bd4371835d12d623e43fd82b50442092c49843c58b8e318c4d5435f849624ca1aec69915ee22841ae8a8085170ce4145884286bb28ec38c87730fa226d47bf835c852b117c44941dd80ba186425b840f0fda1ed4401863503de04742d2849b091a105414a81dd02fa193c34c866c852b186425b840f0d2a1b2c327866c85170174207833905fe3efc94780750b3a0a2c2d286350fda3cfa145c33909363cfc36787b484ab0ce43c38255016b408495e86d50789025e3c5864501ca01dc1d387310746003405a8255096e0f9c017840f06be025c3f6926310162bdc08e845f010a136a04bc7310c8a02d41f387870516126c73280971cfa0a521afc1ef06bd0f9e39883a700ee191405a927d0bea01fc3c580e50b4a11341d18731074e01dc32280b504aa12dc3c3874b06720bfc19e927d10924a3c62e84970fda498c7df93c10ab6076c0e988590c82) (q (ReplayFast.packedGroup 6 0xba4155c78721d647ec04284f10dde3da415543ff90b215ec19c8787063a00141ff86451b1e2faa322c3ff0af60ce43c3831d250a43ac64a8cd3003203e432281708c9b10c42bac49b092505c60f986750c8615d40b88d0a8c8b00142d7863d0c8a2e9c0598bbf067a457a322c0051b1d18f6867871b17ea1df40ee43ff8af60ce43c3831d250a0cbc36e83fe863b0f1c63d831c87ff00141ff846c8c771e1c4bb900d195608f43a1821b01250ffe02685430af64a1423880df0f0e0ce48758c9519a600640f987130aea168423e888f252e511c3b286830b4a3cec11e844707fe4032290c2ff0796013452e8ad10a420b9429b847108da0cbc19e80e507d918de1e3843108b6298c9048b37238a3dbc9f482ca8af7050c42d80ca8407232c5bd40cb819612142bd83b3040509a630791990796204499582692b0600622bdc0cb0af618dc634936e8c6f0f1c2434629a50e3b2c6528aa68c3f0f540fa80ef02b5182e25583f48197032c3058f2085cf0b9c300c4ab1b090b9e10a87c105ce4c822fac45b2389173e1da8b7c8b7f2dcc1da8ba88a13033c40b412d886204b203ec5ad1a263eac03e44038a66191a096c5cf0b7e568c201808513463f5c284924b0259100e06a84028bdb2f745eb832917a9161ea9693e28a1b17ec2fe8de91ed2191a284c43100e605dc2c385090a6214322dfc5cf0fbe293c2df85870a6200622e7c6810cfe1f7c03c82bf0b9d169e2dc88b68b03234439e4551903a334a202d5d70bb50e1633a83990d6a093c3868551080907265cd83b31a81032e06585810cba216c5da81c910d5097e7b49220832f396c1da8197170907261da83b316fe065e0fd93b707b9032e62881c9032e21646ec80cb10b6507c60c8bb5187a1c645f19047140234ec1d983b5103a2dfc7a0801904be415c7d1425f8cea110a065c43108b6298c06591c51ef20f241e382c504d6376a0e4cc51032e2164a658ea30536507c60c8c3d0ab60e8c0e48e9b17ed065e628858110b621642d3855b070a0e8c6048c19176a1a9c1d983b504be3d4c5bf8bf708ca12ac0fd84c5032e162c2bf84d50e2619242af45a78b02216c2ad83850cea169c2f683b321890e162c0855b10b621641d180cb1812507c5da8c45070a1c6c51589f30cba2fdc26293828bdb0f1c12f93751ea620740cb84ab1cf203522f4c5af1f8516fe218845f112a10340b787de8b4f1aec11a864326da05c43ef459d821a2a922c0c85b0af700142ad4579aa6a1eb20f8c8b7122e1e9c08981f08ae7092c15a89328ab719744354549899621aa29aca7d0e7d14364d186d68a1308d4321868100f112961c8854085df138c47187cf055a1fcc4ec8e4e846b19fc11a413d8b5e1c843b980e5098a384c39e834d0cae0bbc51541318b5e1d1c1f6813105f626c40d285410b4e1dbc252813d0c790c1618286be89fb16bc32b94c685d7301c6028bff05d62faa273d30f10d512963c3825f231a2c8221cc4a50cea342c4478177051a10e432144db9b1e2efa260c00510d5129633a84f48907232c5c244418d5615c4316424f8d6a17ea105c20b049d10e635b801888331aec00c4403803205f432143e78b5e4072096c7df02590e9e969807887331ad4241436586ca03248ac42138682084a1c7c33f11f225844b38de70dc50e165f18e8318890e062bc835d8112342219ac77d17e10bde29580f502e50bc65d98ba717562ec4175c5b50d4e4542173cd3316490ae67c187ae856f1ed479f92ef0a5e0ae400c42998d2e1a6460f428f8efa2ff2145c52d08810a1611e85a70ee63b4a138c6af05ed0956000942b05c908360fd86130cf507ae22d81fb24a6184c8a1867b066e2084ae441c7838e13020eec8cb16f905363cb853700360774157814d1471077624e878d003619bc4a890750eb21dec27341a9865e16bc3cb8537093a25dc4da92db1492283c22887ad041a195c2f441a188da16042d2414d948a42aa06fc7970a6e192433a8685065e16bc06f82e5029a1e1c2a083ed00c2383c1c8414d8f2e1b740d0814d0b4a037c17286750d0a0cbc2d78df30fc6192429b849d03ba1bf42cf81a900c2150415b833507b6210435387ed11f627cc2e441dd9be61f8c88241a99be61f8c34286490dfa167c03f82b707b506860a680df05ca19d43428df30f3e0cbc2d7830f0f2e1b744bc897b136a291c23685a50a6e12741a88195000a42840d087ed24c606cc10641a18fc607aa0a6c0df05ca19d4342832f0b5e37cc3f187970a6e216c36e82ff029a11b427081958ede1e1c30a8540829b216c17f8df30fc61a2421c82e50cea1a1419785af0c9205342a085a7066a1e1c1c088490c7a1bf415b8549081905361f686dd03520cba098c4a50c7a0652072c7731f1d037e1f686750d0a0cbc2d786490f2e14dc70940bd85ca1e5c29b83ed017a192433a8685065e16bc70940bd87da037c17d87970a6e1c8407287730f3e213c1f280bc81cb0fb43b987ef0f2e14dc39080e510b20cbc0308ce125722c7c1ed8a2b0d6a3334af683fe81cb0fb43b987970a6e1c848a7885900c1037e1f6872101ca331c036854110b20cbc0fd87ef0ef604c444a80df1076167c42d8d81029a0bfa098c859065e07ec33a8eed0b5e0f241ea846d1d820bfa06fc71301be1c5a072c859065e07ec3f08689228a15d48b0954d0c1a) (ReplayFast.packedGroup 6 0x285c0e28bfc801f15ec0268897005e003c0a4806710b6016c42c838701660ce43c390eb09c206c444686b881fb10c421c80f280b7003c42d8005009a00bc02d8d8f17d9016e11a86a70b6a016c2bd8149009a225c0078067005e0ce4784826d0f0e03f478b820309aa08f43b38a1d0fda11f40f992db265a111c2d08cc7092503f6784800528ee1c6c5e580fd16f9080e78480050b6a00b44f5820319b509b6751851f1dc508d62bd8897001e0524033802f0672013442d867510b200141c383e70f0e43ac35c801902e31aec0b8420393122d4c26d41dd8efa2efa0d8c4310c9a126c7e38018829300bc007885b000a21a443588bd0669016e007802f0af6216c94280b2801f00bc2bd8339009a0f1c42c81a103624dc40a486e103960bac0ee8c1517be1a9c42d82f104060cfc007805a83bb00bc0d8857b26e23a2c11a800f0fde216c0ee423590b200bc0d8857b26e201340a481cb05d617a47458ea303420f1c11a8bd917da0c1c50b81c590d6071451585c4846b216401781b10af64dc4026814903960bac7458ea303420f1c3538a5917aa216c101c2eb0bd21b84751833905e20cfc224805a83970ce41e382ab009a19d440e80190b3e1adc30e41498af606c442c802f26e2216c0e581491d16003c3f781dc83974dc461788bd0bb1052602681a110b60f040a48bed0786304a0a4c7471d163a8c0a4833f1ce643d474d8bf0836315ec1e38339034e1ed423281cb0929069e18e87d7067221147df918283430f1c218845b1b4105267398bae805f225c2bd804d07b6017436e8859065e16b40d3846d005e216c03082ff067a26dc6918d7505f6019e0fd81b100d900be0a482e508da01341ed832f0b5a15ec24e84b70e5a00bc3f6927d0b96216c17d82ff192e109a017c04d0e5a052417283db065e16b42bd805d08e200340d0885b00ce172c0174149809a0f6c0a4832e834f2164197857b078e069c6b682e4834f01341ed81498af60174238800d0fde04b695c83ec81fb113470c406788da0bfc002806681bb0cbc03094f480cf0f6c17d8109067a0cbc06e85ad13d6214492d8579140226140e3844d10da005c1b582d704f900b6353802c809b216c42c81a7009a15ec01e833901fa172c0338c390a862ff46078c431d1604b408f92071fba04840a481a58b5e1e3a096c4c10a85019e0d3804d00ce3a2c7ca81a70af603f42e58067009a0ce4059811f240e3f740968149810a180c7a092ff199600642bf8844825b3a2c0d24067809a019c07e800f0af63a8c0d382ff001a11c425b82e5065e12741f680610ee64adc58f84dd1456344c6738e6b047a0f34236833d12f2241435184551151019e07e81a7009a15ec01e805d1d16019c0968c3917762ff46078c430c9616bc38c8f2d10d60d54aaf412d8af601340d380fd00ce017474582031f29019e1ec85cb007a0ce4096834f010a08d4663889100ce125c6d0816b03de052415b87b5023e1d3442242039d1602cc90381a59df216bc5d78c2f17e2418c5ee8719038a21ac4bb8363276503f6026857b007a03f4a55854281fb069c1bf804d0af603f40d282031d1613041e3863704da02142fe85fb1bd218fc323868123c1080e751849d05fe0fb41978061001a11c417d82e500021dcc58f83e501ba4adc5158a330b6616c426e8ce7199a348c73587ad0f5642f4104853f068d069607e81a7009a15ec0d28e8b016618dc10141a59d460bfc1f6832f001a0bec1728773034903f60d3837f009a15ec07e834f010a17f42fd850d024e37a43da9182869f1f5c40294951f7e535207ec04d0af6017474587d7034e0ce405983c701fa10c4101cf9504062ebc7398bb0840716bc74582031ce62f745f88cbd0389069e2bd834f10b2069a1a7c1fb0b960f643068eed228a4db20d3c57b009a00f40d394ab0a42150a0d3c1a70af6013419c83ff078e1544155834f0cea0e643218de90c0620742e791e10b1a00621a7c3ff0aa201342bd81a7017a0d3c60285bf1a750d3e19c83c7055602f4370805b103a13f400c85250b3e0d3c27c847f0e2513f61e385cf0b5e02f47458ea3009e0ce413987ed09fa17343ea833f069a0d2c5558ba71762131409e87c90f9618ec51c8a2d1a2e253432b85c88c7716bc73b8e6b09b208f43d982970d7e086c32b8f2c8b9f10c411b44fd817a0f9e745886a83bb07745d9405b8b5e3a2c75189eb12f2272c51c8a2b13e621ac02d85cd04e60f9c5d38bb119ca39ac10d823d27190f9e1f38d0309fa0ed43668b710ef227922e6c5cf17650ffe026857b034e02cc05ec0bd08e1069e2bd804d034e0c763eb8339078e207415587b51aee0062155c1f308ca12520d3c05d01673a2c260404d90b20ffc2bd8787009a0ce418e80050c7602cc6018d43181d02ce1ff863b0af60ce43c3831d000a4a1402680b30b961734017927d1f7e3c243f69263034e1b3c223863d0b5e0aac38d92db1b1e4be2155cc3107862fd2059c3390f0e0c74942804d06fe0aac059863d97762ff47cb8bd285574a1415540b38c7a02cc5d783c3174d02ce00280b31a862f1a059c5af067a3e5c059915e8c7715ec19c8787063a00141ff9285009a0bfc2a1832f00c2003436e846d067a19142e585cd005e49f47df85a524c6113431d85af034d19162bd928506721e1c18e846d067a12dc197837f05f6))))) (q (q (q (ReplayFast.packedGroup 6 0x481c17d4131883a4dca090c7ff08d103f60fd938b07b903d61b58dbf111503ce006833f0381039622d85a481bf199c68f40cb884208a467d40c78ff6598205ec0650d7e27a43d9859b0972136428340b382ee361c07a407b88362a64226897f041d019e35a85fc80bb003422c405b803e150202ac42f0ae9007e19c83c705561d8200ac3390f0e37fa006c85b10b20032007c81525a500362bd800d002a2aa402e801f001e21ac02e400f80ba003c3b782dd261d007e00783b3003e2eea019c0c709250056006800f002a150417f832f0dba016c1e5867502e2150c05e8055000a0ec401982fb198e223c0fd85a129d6149a02ac00d01fa169419f800f0a82089c238853700aa16b41ed838507da18341c893dd05f5016e29b832f05fe16bc033805b0a85019e0078541001a4864239846d05b20b9202dc4710b5e14dc0078541001a02f406f80550b4a553402d846d005e185202dc4311a1607e4647847d0a6e116c53185f5026214940ea80971f7501561138a1704a500ce33a80f308fa342c0fc83fb0956124c29283310831007e00783a307660c1a00ac00d001e005400f83b3006601545d04033802a00ca02ac47309cd00ce007807b003f12145dd4015801e005400f8b871f2e2e32015c49b003207cc248401f802a0df40028ef0802b003c00a85db1b1e2e3200ac00d002a003c3bf801f076621aa00fcba307920c1a00ac00f080a1522006c85b10b2005419782ff096e003c2a0800d08da127400f83cb0c9616bc01582690c520b941ed872d006500ae00a82ff001a11b419e800f0a8214dc23886dd0c2a050c3b78775007a0b941ed872d100e3e1c72e401f802a007c02e8142803f00542a1832f05fe0034236833d096e003c2a080050a6e11c436e954f05ca050c00f85a5089a00ac1ed872d0b5a3c5c96d81951f1100ae017802b0c2900be3c083ec80570cbc2d885df044e0cf424e873f1fce28d44c48a23130a2d4c09d805520d20db411f85c311ba00ac48b83ed207e165c35181b70de1007e00a800d08da0cbc17f800f0a8211c4aa782e50dba14dc113833d096e1274002802f003e0f6c39685ad1e2e06544da88510c2a135452389850f02476c3b191dd03fe1fb481587aa803f005417f800f0a82089c006846d067a001400f844708be126c93184f3192a1db43b7823d1fce2d1a017c32f001e15043dc83ec803f10c40a3840d02ee342a00ac0cb001a0014007801f002a139c3078d65100e11ac36b858b13321d8a00fc0cb007a00560068005001e013400a800d000a350a00ac00d000a003c00a400d90b615ec007800d0166016c017843108b6298c2fa920700ce3dbc5308405191e124c19b82cb1f1633c4a25801f035e553441c8c9509cd035e37a804b12ea444a059c57b00b600bc218845b14c617d42e783c91daa3dbc1d08c8f0926085c19b82ca805f00342bd800f005e119c2428d650766139a03dc3b31de1016e006857b001e00dc3eb802f0862116c53185f52a9a3de403d81a32306406c3da8ab503a100be00783c1001608141d9802f009b3bc45d0402f801e0ecc45e80159de22e52006c57b001e150402e82ff001a1b7400a85430e9e119c6ea83db1aca00bc1728a2b194500562bd84b700b61a6402680b30b4a298c903885902ba0bec19791690c960052059c5df0d320174006800f0a820cfc0598859065e192c2d782e9042102ce19f847105ca00046518a2b1a26339c6668979115209148a585bd0b7611440a6404d80b615ec02e84b707b601342d28a6310b2057419785cf0c960f2454a82fb18e2283a026c05b07b616d425b86990af60174238837d067e411c50b93f7140227cc4dd8859065e06a4026864b05d20d843fb87f501ae2a540b389fa80b715ec02e800d096e003c2a08859065e019c2d2805b01660fb437682fb023e3d041e4906f073a12ac363934a81670cfc238849d05ca00043ba8ca31456344c6738ccd12f236ec83a87530f5616cc2d888dd0ae219bc04386a31151019e218845b14c6173c0bb817d0792342c0fe954d09260cdc0b5405b8af6216419783db0b5a003c2a0805d08e2003450b8a2b00af0e441f6404d87b616d425b9059065d00be23388af0b1e0f2c2ef85b510663cac50b81d510aa1692007c85b009a15ec017800f000a015c02d80b30a0a21642398f0907ce003423883ed065e0394172405b80ba2aa436180672955015e0268005001e0f2c02d404d8af600bc007937124320c746218ea30a862ff43b8805710b6013460f85b50af64dc462184df0a86312c0d0837d04e604845dd8a5b10d62ccc0a4839b14720ed43f886a90dbd015e42c81ca805f0134017885b00ae0f6c5e18bab1f2e2fb202bc57b005e01340028057033a0f9c3078d650c4e413a0cec057005e001400780b080af15ec007802f034e06c42da804d0a861cb436e82ff08da141419e819d0b96015a0d8c04d10b200dc3618c0f1872310c32582991c562ff20d3c02f001e0f2c42d80b3800a016e0588542805f003c2bd8339009a0f1c0598c1f001e01342bd8339078e02cc9b8802f18720a6402d8ea310b605262bd81a10b6a4dc462181211e2e137c5fe40b387a2119c7cf883280b70ce402e885b006e069c5dd87b5100211943678482805f15ec9b881a1001e01341e5885b079e150c5f4885917761c643b88c0f2052) (ReplayFast.packedGroup 6 0x25e424f80bf0d322bdc2de830d0fea006a05fc7870bbe170424080bf012508b602682ff06d60b0c24e85c7146e3ecc7c286f500ca19244ba89df02e249dc5158a35145e344c66688e907da08b4236833d154225e44508cd10d42129c28d422d809a4dc49038541045a0bea0b8c21b044e15043c3809304ba096404286430c7e0dc40be87ea815f0f5c0268543096e0bfc1b5849d00ba17042d280af067e106c0468cfb14e6088451789b5079e2c7c05c849f26e200444a3943108d90286026805d00be0b941eb8543096e0bfc1b5847f05b2193c34c80a11f0a4cf45398a6d14fe05c451783ed05ca1ffc3cb836b093a22940df884b0e7e120c11381850a8212866c3927c837f26cc48181bf0c5d120e51789ab0e7e1cf43718221097223e410989b4814312dc1b5864f0ffe1f1418c8b5f235a04143dd85410a26089c0358415026e221c427913a80d74dcc035876d1eea4ddc9aa849b014111fe026805d00be0b942a182ff06d616940048989079e1e1c9b890c708da08f45a9431986721e1c05a400d801a0c62074c00d01d103ae00680ea88fb00342ea40a7801a029a051c00d014511ae00684a888d3003438a4459801a56f2071c00d01c5011e0068046889300343644445801a1b6a21cc00d1ec110d600694b4818b00340624431801a2ac2213c00d2575107600687a8881f00343d24405801a1e621ffc00d28150f96006882487bb003430d43d7801a18621e8c00d28850f3e0068610879b00342fc43c3801a174a1e0c00d0f110e6e00691728733003456d4385801a31221bac00d17a10dae006840e86c700345dc4361801a2e0a1aec00d18190d6e0068c4086b3003461b4355801a315a1a7c00d17f50c260068c1c85630034349426b801a11120f0c00d0fd1066e0068b9e82c300345f3405f801a18642a184b705fe103c24e87470e32017c29b847100020b0c0a3812914e629d45368a2f147629246898b270e7e334485580c70c722282094caf705861c642e38a371f66192437a86cd12d6058434a86a10d4618fc3d38513025233441848cc3148d05867be8ed314fe456cab841478e320cfc004841b0c6a299c51c8a7f19f62dbc73580c71f5208843ae405f801a150c38c8619096e0bfc20785c10f2e06241f182d90d32051c99e8f8515ee288c53f8a7314da29e43fc87fb114a28bc0b8873f0e7a08840cd805f02c1066e006840f1f0a29b44d9849d0a7a12f483b82b10b7a06fc00d4161801a103c24e86e30d9a23e43d38fab05d1051e00684b70a861a641f187970e321864207849d0fa209ac5398a6d14ee29e451d8d13144e2dbc06388a505ee017e0a389ad00be003420785a91685051e006840f0846193c0f081611f56066c23680d9028d0bde34c8d13114a26cc3e887d30c9e01941a389df0f4e3eac0df82f705c509ae006840f0fa21f4c3e284b70c9e0f8c3cb85430e8e186424e8fb3110e0d1c20a80c100be11b422d920726e63de42058f6f058a257413583a119e204943da84350031030637c892f0dc61a6438c80c1144628e453f8b6f018e0c7645281792c5e1e9a060c9bf0e3228b4060872313d613249b588f8818327846c98a2d01820d6c1ac8f8324a10b6617880b309361b1c16c4189801a1c6417f840f093a169419f8009083628e453f8b6f018e3ea43c680890f4e24444b5831d069e22140578cfb14e629b425089b50ed651340c485aa869f106c19f87d3068e3ecc3328a6d157a04dc3b5818916750c76006840f05fe169420d849d063a0d1c44280af19f629cc0688229145e0f5a1a3c7d309a50c7620d833f0cca036455e408f856e181422b87b516be0adc3028457103e0674047829e841f02cc178851102e502ae3388605041e1ad4388870d14be07e42cf8a9309ee02ac2ee42eb85d602ccae44307867a1c6437186f511f225ac110857283a308840e842f78b76193c28e863085e302cc03782eb8cf21f6417b42e98c9e0b8a16ec0b3081a0a3424d808505b314c4323404d809a0f9a16bc3c709562d3c24742cb908a2d9c2d0960c856f18146c3868703f210bc0d38710840b181440e8204853301b4106931684a7017419c83c704ee085c9c68de90436298449e8ce2842f18142fd8cd311aa4eda107c605049d06763da883f1082167c0ce404d801a21a4129804d0ba600dc30c404d801a094c43493cf0c36013436188b9041d01361298869279e085c45c804c84db36e42664253801a21a412982990ba6014c00688690532174c12990ed0f4a121410b88bf186209b45ca429988e6094a136ca991a2a0dd2134c23d0125094e4348245016322e40584245801a083a11ac1090059085e0068ef1173d0846403927c841f363c5fd420599a617ea101cc791a2611346a688a4817f08f405f8e32838318140e041ff8a661f0a090c7c5024208ea0fec2210e5e07461ac89ef13d5072e3868a5f0e2213c42d081f9099a44542ee41c58e360ce466887af0fda0a8c2ae91b7262e1a0a0e0c787264e1ffc81089f11cfa4d5466981ed0bf902d63e280b5047506c66d68d130b6a1a9c56c8d470d1e0c341ae41a98f0e1f1411d87ff249903e60fd8c8f01f1069eb058cd280ab167c0fc805483430f240fd861327160fec08d8018833b0cc400c41778dba03cc4bc4171884208a48ab416b8b06208a0a6c00d189d0526110801a828f)) (q (ReplayFast.packedGroup 6 0x11c45048a7f147218141728e771efa13547b94003809a150c0a1800300ba005c302804d05fe00fc03785a5056e023c6cb81c10ffe008a047c06f0b4a0dac06582e5011e1c64236833d029e04a444192a714e629b42de85bb145e262c51d8d130e7e475c5b78148825316943cb836b093a192432c865b0252022417d406f8f2e0dac24e841b00de33ec172822703821502094c20d14be4c5c0d3406f8e320cfc004841b011a28e453f8cfb14e629b45b780c70452088451789b50ed601bca2d81468007017400b8605009a0bfc1b5849d0f8a050c01f80031b2e07043ff854100ca1694011d1ad004604142568cd316ce01ac96f848b0e21019611380091fd601444ad8a7f0cb622944518c8b068e1ab486d87a68007017400b804d06d6050c01f87d10fa61f143cb82ff093a1704172871900ca05b4047846d067a053c0948a7314da25fc4c58a3b136a344c5b785bd0b76475c3ab801b0d7e088489380028253023c23683e305ca1e5c1b5849d17c2221c20a81a701120bec14c8a5f04f20a7c19b84fa81131afc0a7833d0e3204a41838989147202220b6c2ff06d612742d28607067e3fac5398a6d044226d43b581478b760e3a032c2e50e320dac0a187d10fa61e5c24e88810cb60d1c35f80650b4a023c236833d029e0f7c2a0829905f604a41838623131229fc4e2917b0f4d04a6428897713d6264465b808994fe45ec5b7875680cb1c640048a3914fe2dbc06388cd23221e9a01fc6050ce21ad416c87110c864ce42fe4017809a0bfc00b8065078600dc07986dd0a6e00fc25b836b0796193c01e83db0b6a26dc0bb89bb14da2a54445815d082a106c206840e80cb0134032814280df0cfc95388f9104e259ca8e4065809a12dc1b580170796193c17f80370a6e1b74079838280bf16d428c4017809a005c0a14059a292171c7d986cc802f01bc026805f07b61cb41eb8543096e0bfc1b5849d00ba170407a8747017e169406080af08e21b7400b8a8114fe28bc4bf8db31abe291423491490b8e3ecc20a80650df21afc4e0891303fa1d0c02c846d067a27ac393836d0b56132427f8ff080b301742e0937108b61504205878105460ae200bc04d00ba0dac25b854307ae017c39683db05fe01bc07a8747017e169406080af0dba11c424e85c1061a22843fa814714e629d4517897f149204a4236833d1e9a26d458a81710f1a016404485b70b7224344ef896b0f9e088400b874306d2472c21084230f5e16ac8ad8c82828f150c1eb872d114201741b584b707b61d1c05f85a505fe03040578471093a19ac7a6846d02534dc401740f582da0b92037c04d0286013402f83db0e5a0f5c2a184b705fe0dac24e805d00de1d1c05f85a5018202bc23886dd008229cc5368a2f1a2649dcafa830d114208842a087f526e211b419e8f4d12f21e9c2db85a680830bfc1b5805d07b61d1c06080af08e20b0c36e849d08d2171c7d986bf00822a0453f8a2f03a249da020c36b0b8e0bfc02e83db0e8e03040578471058612747d986bf13aa3e1423484150dba22944508407088e19ac23681b326e24dcc04b8541081603ecafa82a3093228ac6668040815f1e5c0578a6d1a26229422382f10c9e16d40df40c186d61f1429b81210ffe193c2da81050f76144c31689e1137629fc53b88a522d6221a05fc3d70a860bfc1b58007079e02a69b8846c80df0bfc1b5849d0b820b9438c806f07c602a405c847100024f0c53f8d5f025102e61f180af14da344c452844705e2193c2da92a7067a0b8a057c5e51f0a192410740a987c61c641b5849d0a6e02a45368d13114a111c05782f10cca16d42f382e281530dac3e887d30f8e14dc1f18719093a3ecc35f8963017211b419e814f056a02a45408a7f136a27bc110835e815302a47a6875681733ecc1a387d10fa60f8c2e0845b015e2a046d982eb0c9e48ac0608886815f1f443e986bf0f8e0f8c054830d0eae06ec17892c1015d01be17f836b0b4a06243e387ef028d017e0268143009a017c037802f805e1502037c04d00ba017c0b682e5096e150c1eb876f05ee0c742d283710dba11c417f836b093a4dc4236833d07da01bc32786991f0a2bdc953933d14e61fdc3fa85bd0b7626245118a7f12fe475c00d822106d210842ca406f87da0cf41b5849d017229cc5368a77145e25fc4c589b51a26475c05f80f500de10848d740f586d6108c3328fa701ea04dc17d80cf04360f6430480930592488c12e825926a901be03786bf0d4205c205fc6630986165c3a1854f0436088425380be82e324b47e9875680df229445084470fda24b4a238e7d0d7e03ec29c806e81730cf42ef836b093a17048a485c7146e3ecc32486bf02e2101c5408a7f145e25fc4da874306da02e42a5896c880f3eac33588a111461a8425843718ede1ffc81082d9192a00bca23849b0046150419c89f1257a101c9aa431d809a0bfc1b5800913120234539897f19de2a6410d854104d34dc4236826916a50bde1b5802f06321502116c36b001229fc4528007088e49ec2364179a36620749cb40af868e1a6432787d10fa602a4186817905ee1e9c51096288143289454080a9061a0c7202fc5df07ae01342a184b700ba017c17280a10a6e11c436e80af009a0bfc1b5849d00ba08b45398a6d145e262c68995f524ee2c7c2a0821b04424dc4236833d23ae) (q (ReplayFast.packedGroup 6 0x1e02e82990ce213d419c803f08b60f1c247805b0dd2001c9c6405b89ea096c12b801906260a2c07d4049809a0f6c17f836b001228e402a403f80ba01bc055400d80ba005c338804d05fe0dac01f80d708860f6c2d2800912b6280402482e50ffe0fb402d800d0a82089c54c898119561cfc851922510961c7c25a801b0c26083452f85dd0d7603c400c8d87074d006e1f683db05f6012c5568ee705060a1c08182fd003500363ff804d06d60bfc0048989002e017419c878726e249f43f2846d2aa6003202dc7ff08860dac3e281a90f7a1eec2a082a322522a644bd876b2bb25134226815d08da190c35d832a809301341b582ff0b4a002451c8a0108360cfc1ed801700ba1c6402d8a670a820ce402483ed0fb6137ca158755113208f4014846d1056003617d9643001a432202dc04d0e320dac17f85a5001228e41ed962512b60cfc24e805d0b821f143e880490a82089c54c8373130225ec655876b12f2088c2db85b900b601944de88b709920904736406586d60bfc2d2841b010e1e9c0af861680b72a644bd876b044e1f443e9800912b60d1c46686bf12e257644f7832721c90126026871906d60bfc0048a3907b6589450089cb13120cfc00b849d00ba0ce41f684df28561d543f6889b113208f44228593005211b409d882b021e03fc17d84b90c26374c024850a80530ce41e384ab24a64e341cf848f0556001e0959300800701342a1800307b600a40a1805d0b82013417f849d002e1b841b58471141229fc4c4853701961b7402d86a70b6a47ac56c830d0fda00043fa80070b4a01942a082272bea33ec7ff8a2b08460d041a189b3072a23fa02dc01700ba170402682ff093a1b841b58471141229fc51c898912b614dc06586dd0ce2015402d85a509ea498c0328541044e57d467d8a2b195610546668a75146e066429f87ab0f5e1fdc3fa82a32bee11b430a8f4d0b6e16e44b790e50035019600b804d05fe017414c83390f0e4dc493e82fb0aba11b40f080f7262e0bb422391b70d05016e17f836b067e106c0468cfb14e629b411389b50a82178c054405584aa0fb2014c04d0006150c0a18797009a0f6c00b82ff06d6017401487470ffe02243538065000e169425692df00a21504583822707da33ec20a805508da016c32c84c32246220a02dc5b50c2a0cf41b5822719f6108c065849d0d9a1afc4b88941021a016c515895912f6428c889836d096a012c067850305f5016e2da86a71a2636b456c830d1e9a0e042f8405587da1d1c1ed845b03d64dcc17d8ed5009606c41d089591b5d01463ff83390f0e49f442380551b0d001e17f836b0836001c75e846d00a2016a032c7ff07b60dac24e87c50352150411380650b4a46b43dd8b6722520c943ff87470f2e1db411e827f03622562044c017009a0bfc1b5805d01ae1694004841b1312022467d821b044e15043c3826881131ffc1b587c503521ef42a082a3153201444bd876b2bb100a600b8797009a0f6c17f836b00ba0b9438c8029011e169406b86a70b6a022432c88830d4a29cc29e9418811301341ed805d002e0bfc3cb82e50052023c2d280d70b6a0dac0658719093a02242a082271946185467d8a2b0846344c6738dad12f21b8c8f58e8d018e084c4d684e323e1022602683db00ba005c17f879705ca00a404785a501ae1a9c1b580cb093a0a6419c814705f6361c0c281f9085e022424b83c708d9035e338820e811f0dac0658719093a0cfc004841b011a28e453f8cfb14e629b4b1280c7044228bc4da876b0e7a16dc2dc83ed09861f3c4b3891d2a3900a602682e50e321e5c1ed801705fe0dac02e87c50fa61f4401486a70b6a023c06b81470a82089c08b89b713d615dc09b89bb08da1054085862e822f150411383db0b6a1a9c1b5849d067a0d041a1846d0252084c371842317c229cc536897f247626cc08b8ea080674b7c19b842d0065051e02683db0b6a1c6400b833907da3bdc0ab87ed08da116c16540d787b616d4353836b0fa21f4c17287190f2e1274440865b068e1b8c4a980d70a82089c1ef846d0252084c77488508253150417283db093a138c1f68b07244a07ac51588f705f5035e1f183db0b6a1a9c38c849d04e60a6417d83ed011245bc26f8ef70616082c78b408f8b6a1a9c38c82ff06d612742d2816d067e386c32d90310ff22332014c04d06d61f443e98719002e1b8417f805d0b8219c410785a5067e002451c8a7f2c4a031c0478541044e2a640288feb12f6229401489790bc21d52047c04d06d60bfc02e80170ce2083c2d28009147229fc06387192c4a272c3e887d30f8a1b842e0833907da50ac26f87ed0eaa21142c980291fd61cec283402986d60bfc2d2841b067e127401483e9031a25ec3b58979289a185c2db85b90412114400d4003809a150c001814300ba170402682ff093a005c370836b08e228244ad853701961b740118d9700de023c2d281290a82089cafa83ed19f632ac20a842314ea03e451b82fb0cb2035a094c05d002e365c026808f0b4a126c03785c105fe1274370836b141229fc4c480cb0c0a0a649b882fb07da11b419e90d323ae114c094842301b24792094c787152e120c52381c4811f017400b8605009a0bfc1b5841b011a33ec5368227040602a42a0406f80ba181433886b5049e072c03340238b820bfc24e86e106d6) (ReplayFast.packedGroup 6 0xfb4113833d07b616d4353849d05f6012c0848e19020600b463b910108aa250404a4097a5be07ec106931700f207dc9e38b1c81230cf42d285b506d606a4028829908e21b7417d850f1ffe25dc44d84550452088452487ad04fa145c668401b809a150c00183dd001a012403d85a500660f6c2da86a7002e0bfc1b5805d003e116c2a0822707da022417d804b00361ffc3f380971e8a0b142eb80a90176361c3ec87b72b9202440b78281096502ee11382cb020a0c942068287082a27fc4ad40a98f8a21ec16587bb064a144c1438a130c59006e1f6822707b60dac29b84710dba57d47ff8a2b146a0d046d688e91eda006a04bc7ff095a4b7c04b8d870fb207e4ae487110e2e05bc2cf8620812f116c16581052b921034245867a8113116c0fd820d07923cf203dc04d00660f6c2da86a7002e0bfc1b5849d00ba00244c4809708da554c09d82fb01fe043410680550a820224583807b128207dc32c865b00f20b4435f4055809a0bfc00b805500b9025e026836b05fe0024500895b002e017400f8541044e022458386dd0ab21c7c38e801b0c2607ec1069143079203c408d938b1b0e01e4aa480188067005c02682ff06d601743028d970152169424d80ab0a82089c1f680bb08da0cf4019853708e21b74afa8a35130a0da420a80f905f60f84025848f064a14d2019c6051b2e126c15b8033235a334c04b40bb8936115c931801906621cac133832309e215941608124815701746cb849b0c0a4dc414c80ab012e17f496f8f6922b902ae3c3833919a602ac6f640a980ba005c6cb86050bbe013417f836b093a0cfc004841b12b626240378541044e2a641f6898112f632ac3b59277244a11c4054846d089a04ec5a98f5107f202ec11f824302ce22dc461891712d6044c159804b05a60a1a054c45709560cac00c84f11fbe0cc41d08263024901be026836b05fe00244c4805d002e18143c3937108da04ec5a980ff047a17f40498cd3259637ec69a4049809a150c00183dd001a005c17f836b00ba0b94024853708e200040378541044e57d45158a351a26339c6668dad130a39ac73b8eb72776452c8558cef047a135423682a30b4a02a41ed86a70b6a22a40e389ac8153116c30285fb19a647342be840a80df01342a1804900020b9438c800307ba003403783db0d4e16d477b83ec80df01342a18049000211c429b82e50e32000c1ee800d002e0bfc1b5849d00ba01bc2d2829905f6023c236833d0152192496f82d107da032c5238a73229642ac3d5888b0a2a108c35f896322b632ec22a84b0819725fc7d384828153017400b86051aae126c00b805d0c0a0a64027804d05fe023c236833d067211c41b5809719a602ac38b80a90196571c0f085610ad20a32065c05d262e12242b081450ad2104a055c5a1039d02a63028299012e334c38b831b063e102c19c841509124e3410d8f1d24ed025e6ab87110e1a07e40f985a100324c5c648408f840a116c0bc84ed24f501be026836b05fe002451c8e7709aa39ac11e8a7f13120cfc2ef8719002e12741f6885709b2020c236844d00de3dfc96c81690d5a07c2041c05d0c0a0ce413b83c7009e17ec9c68cd30d7a118c2b782d70471012602682e50a86000c1ee800d06d6005c17f805d0092150404183db0b6a025c236836b0e3215041ed85b5011216943708b0703d6023a04bc71907be21f430a408f87b60fb426f85b50d4e089c38c836b093a0bec0258ef711ee3c5c47681030ff228ac4e48341224e0a9c4d580bc81130cfc6b78a988107181404185a5056e0a7c0ce81f30d82117c0198710810718142a082e50e320dac19f841b0da6299c23687c508ae0a7c0ce4049809a0b942a1800307ba003400b836b067201241ed86a70106051c6c381f9085e125c1e381570659020e026836b05fe16940048a0107b6003437d83ec8093000c1ee8339002e01743028049056e019424d82cb0f6a20d4019870e80cb026c4018b668093013402e801700060f741f6833905ca150c00682ff06d612742d2841b009211b403782fb041a0f64b2190c900ca03a4a4b9243010501be004898916a6093438c8a391d520cfc8bd81010f4e16ec25c8979229e25ec7d3834680cb01342d2836b05fe00244c4846d027603fc20d805d002e181419c82e503f608341ec8a5f219206ac07486bd1b0e020a024c04d06d60bfc0048a3900ba005c302833905ca1c6413b8217078e115c26a87b50eaa08f49c682530436064c51a400d802e013417f836b093a0174338800d0a6e11c436e803f07b6012402d8541044e57d41f68b07145628d463c8dad11d2261467785a509ea0194236833d0c2a0db42db85b9019e01bc17d810904e205ea037c61303f608340a9826d0bb9019633884f508b6068404b82fb00960a0c11e83a11daa104c0b995c9062616842ab831a80b7013400b803f07b6017433882ff06721e1c9b8846d00aa169427a9263243e157442381e10b3e0bb424d91b70031015619e878706720dac004844d13120e2c1c68ca9047a03fc17d80930c260834b2182f3266d01260268017007e0f6c006853705fe0b940248541194628ac673805480930034026800105ca005c01f83db08e2017417f849d0092169414c82fb000e11b419e810900b616dc1f682551dc2290444e86af1322043a02dc04d05ca0f6c36e8e9b07d9)))) (q (q (ReplayFast.packedGroup 6 0xc0028142801701ac16282ba800b0164002847300150166001804d87ba3c82020c1bb15c9007e7c288830caa300a003c909157500160018bb5000e001400583b300060f0c432876f16c5002e0058003176a2dfc1da804c8017000c61e8bb50392007c00581fb07b2017400183dd0892119c0208e23276e124419980a31e6e016202ec005009901660b5826a80833e84053403f80520afc21f402989ea110c00c401f80061d7a00bc3c310c9002e001800987861d7a003c003078621a2001c009000e000c002801f0bb6002caeb881905fd002e0018005000e002400f83a303f601749c58613041a2c1c0ad811b01e2498c00c80790b3e0cdc804871724865902004c003000a001c8d180090a860f5c0018007000a4dc42ed82ff07620bec25b836b0e8e0df41d1805d036a089c05f85a5240e10a4989932f07b6202413295e9018213bc057876308e21dbc93b8c63008100260038003000a4dc41d984850006001c002937107660f5c82e40078012001c0019219000900260018005000e0e8c24340078016016417f8003007e0bec1d88541002e0f6c172854306d600141f68773005211c412a882f1472001c00487d48053000c1d1800506720aac1ed82ff06d61ed401480090b4a116c03987d9059500a626f877300ba000c0028a0114721bec6db8671047a110c014403f801607ec01f801700b20f6c2a182ff06d6000c00283a300ba184c04485a5001228e41f68b07053e095408d815b033a03c46c34059811a002c00183b5076600fc5bd8059170901ce22d87cc80b3000c1da83b3007e04541b0403f8672000c00290c900da07ec255859f00ba184c579871724862112005c01707ae008c2a184b707b61cb400582fb05fe000c1d8854105ca12741b5800500ba1c6401f877309be0ee48b28f030ff601cc6af800900b216943d382eb03c64b02039ca01147229fc2f78db7114a03fc69c403f8e32170424e836b00e6169401f84710a6e4f0c53f8d5f07ee0d4c23440738e320cfc004841b127e288c53f88a5138a021c25789bd14e6105c517897f136a16e445b82210e860dbc06c8346801704bc00b80230e5a0f6c25b82e50a860bfc24e836b07ae017438c83ed0ee6137c1dc813322ca1fec03984df096e150c1b583d7000600141be83bb04e6002c2d282eb258206e434e4073932626543ab805914e629b46d98d13038617ba01fc71906fa0bac05c864f0b6a0ba43e887d314da3ecc02c888701420d4c4da402387ae176200bc01700f6150c17f80030746001407e82fb07621504172836b00ba023c3ea83ed00121dcc51c802308e239dc73584d5047a020a011c023000600141d180fd05fe0bec1d8854100ba0fb417287730e320dac04787d5001228e4754841b067e00fc19c82ab093a1ed410b84d504f636ec6db889b047a094c515876b12f2185caec8209104d008e1728003000a0e8c07e82ff05f60ec42a0805d07da1dcc1b5802300060e8c00280fd00ba023c3ea80091472013c039407b80f602365d88bbb022a0d8a03dc003002e00140cb83a301fa0ed41b088b901d901ce19c82ab0f6a085c26a8de91b6e08f412982971956298453a87bf0f8a023200bc073096e0b942a182ff06d60f5c00180050746017438c809105f60ec42a080170d3202541f6877302660f1404b817926260124142807b08e1025e34c836b0c9e0bec17f849d0faa181c4b4833f08361404539844f08a2079409c897f0eae1afc114836e812b49ec11680e4802f0bfc00182fb076215042e084b7093a0dac2ef800506fa0fb404a85a508b605e400b927b0d8e14b498b86790c7d025638c877302660cfc004841b147229fc0638fa90f4e1ca44b2805914e629b44bf89b50ed623d416f875d145239ac06880c306de08a4a8e4091874641f46e2858b01220fcc3464091a0fa021408f83d7240e09842d2407b8f6a14bc79f842f002d01ce0398363175e3bbc5d8407380ba01cc00183d7076a03b2039c003000a0e8c57d406f8c9e300a02fc80708f1016e52a90c880ab1eec4d985130c59014656288a08093049c237403384ba4ab2017c6b5088618fc6f485330c06049cb268124805b0d6c1a7830907fe0cec1c2401d87f612ac24a401ba1d6021464a849b003205f43238643035e1554158401788b6481c098400d87ae21a2001c04d0006005c006847305c900360268003006e14dc36e847105fe03cc00b83cb112e12741b586e100ba006c2a09219001a0fb423688c50ee62a24546802d0b4a0a6400e82fb07b604242da8392805b106c00489891472215c9f98757089618ac1c5824b11f1006e01b80f307960dac1138a670eea3ffc20d85b50b4a00741ed400d809a000c01b853708e2005c1e582ff093a0dac370805d0b820ce41f68773058628245008a3910ae486423693f3001a29cc5f088851106023420a86590b4a590c35f801d05f61d5c08383da801b0134001803705fe1b7407983cb00be26d2001c00d000601342a18017009a0bfc02e802f26e211b419e801b0b4a014414c80ab0dba016c17d823507b5006e026937108da015403783da801b000c02680f4800701342a180170dc20bfc02e800307ba0034024803307b616d403d85a5003611b40488541160e00b40fd820d012e4c5c0398337058e124c94b849b24c6167c5b388470f8a361c36e8194805b) (ReplayFast.packedGroup 6 0x39c277810b0ec5039600e80b126e2039401080f191724cc2072c00300b2007405883a30106032c9b880450c0207ec0878b0709962024718835d06120d3c35380fd140238f455284d501fe1d8c73d876d01e2133c4fc80ef01ce32ac072810b9b0e14bc804818e81fb000c1ae8439069e02c41d180cb0612043c300880901364dc45838045145a345c0788e890c92187473c95831cf60e5caf490111fb2154c072c047018a38d2065c0030c16202427986bd1cf603940658125268e4042041c01d26e200b61eb93308043066c1db8360803b001405883a3003a0e641ad816106aa042c1b083b7075e066c1ba87710e320d3c07e805906ba10e40418309086a116401086fb0d4e2804715933302ca28b4329834b12990086001843506120d7419c82ab008a0d841a7835b0e321dc41cc8075017a0e141ff802d0236454474d8a390f961a541a6834b1a2e18743248020817b1ed46c388448107000c1ad8355069e01641ae843906720aac02286e10e320d840b08399103a334c0798567010616bc095838507fe04f43e587c9017a36ec73584d9047a4e3410d84271e5a28ac32b8304817b16bc38c8a39147e345c4f58367088a0d341a580db017904ae3da88450f8a361c9c38e1281072074079805906ba0584081810113e627e41c28ce71956273c0418b1e82371c6409586af0d62046c51c8dbb1d3a08f49c6821b1ffe338c1a6834b14563334177411b945a32b408d412b8e323bcc27284e30236280451c8a7f0bd63a747ac88a8823728b452289eb0e7a1eac1a6834b035904561eb88648217000c00e835502c20d6c05883a3069e1ddc0858375075a0d140cd8719022a21740868309086a116423e8f1711323a6a08ac3d71ac1042e001801d06b602c41d18161069e1ddc1aa80fd10ba33dc087835d061210d422c86fb0d4e28045028a2d1a2e273c65b85450e4a042c0cd834f06b6109c13a8430821700141a7835b073209cc21c871902ca253207ec01d06b60d3c3bb802387ae0f9200ec0b1003a046c0018023003a042c097885d261e0a7c7188c43183e2ff460780bf1bea345c1c44023803a02c401181151c51038e001885d06620cdc07e843f01c629bc30e4023816200741d18023021e046a046c003021e01d4198833701fa10fc03c86c50152122c00c85230c820234064819e821f000c02281fb271603f43898673087e10ec19b808081fb1adc20c401d81fa00740858e8b1c62310c5f48bd3183e2ff41a2820681fb007405880fd021d049e5bd83af1791041e001843b02ea287ca4b8321052103f6001801d0672042c01180b1074621748648d3f088e105421e843b0ce6168430e86950d7611ec03593691b0e03f46218be917a6307c5fe90292a26312a07ec8b91d790076001801d00460ce4039810b10ba3a2c2f48e3118862ff40838c0e803b008c19c8073021602c41d1801d01fa310c60f8b850e321dc402c9029181e2ff40c090af1b36354409a8a012b4d022e68b8a451aa227ac3d684bf069a0d2c15487b301150076001833903f634fc00e86730875042e001802301620e8c08581271fde38a430681fb11722c1c094c159023a09bc1988497092a105421d844705aa4512093c10b004602c467b811b822a045e5d083b71709045645c93928217008c05883a302160434087411397820ebc5b9410d800618340fd90c91a7e04340ed847b087616843489144821f03f4973410d800610dc69f410b8672008c02c80731d1603f46218c0f03022ff438c873d1466348c08185af020f19547094103800620740798cd319ee016403a81030c9219cc28490bc820701d42c48003102e03243214101800601c422140fd9172176207dcb95075a2f1a07ccbc7075e2de207bc64701ee18fa06ac6c70a62191c06a80f783463cfa07acb95076e2de2079c003272e206a06cd061036e0362058c0b1048903c6001885d03f60d740a880cf088903b637c953281b31ca449d81e881a3034406c40b18162156a075cc4517ee302461d8bcc816302c41f3854901d311cc02940e580060efc1ce8d4b0c0611947ef40b1816221a2071c00307aa02040fd8331066e0fec248801903ae1aec0a8861d01de57c206cc003077e011430e86bb0d6e17ca06bc18119e5034600186b5077e011438981f324c6032c1fa90110a4646f2065d36106ad030e3be95c081831df45ea40bf981e06043128c1e80df195403740bb8ffe49f205cc00308760f541bd80e701de0af2057c003077e010c1d4860081571ffc3c390eb1cfa4084a23935503da134406680eb0941010e00183bf075212ac40d95f92ac60fd476a82650032010c0ec8402815307cc35d86c481430f5c5c28b7916da28c45ba409d83f6183404e4099987a2f8c6048bcd17ee195404bc5af068a557a04ac00303f60f5423383111c4502462078864811f000c0fd83d50c1a0562046c0990d6e0ddc320407580060efc03a81f90cee40441fd84aa80bb001402e408b8d7e19a40104089843e479c2949232810f000c35a81fb07aa183403887108107000c00287c5077e03f41b0835b0e320d541cc86e1069e10e421382e1005e0ffc07183851d3a13643e48201128625244f19233045500be00183bf005d01ee33b8d8680e7000c02283bf055601ae3e293cd047500be038802e80bb193c045405990ba000a002c3510007)) (q (ReplayFast.packedGroup 6 0x45c43540a3a726011e02c80e90012001c026803f0176118406480c1014601bc02380eb1e8e22ba075c03714ba005a074c0070012013443288b907ba0384621845b25ce34ea032c099067200ac0fc8d8700c9039e22e82c50181000e30f8002807700ec001407180e2000a002c00502fd0386274800281af0b3400140cd839a000a062d5f90005018e0028062808b011400140c3800a1baa060d1bf000502060408002817f08c400140bb9aa6000a05ac0e7000502c640b8002814b1bdc00140a3a7f6000a050c2930005027621d80028137493c0014099943e000a04bc3bf0005025621e8002812703bc001409198de000a045c0050779020e002842480fb0014115406f86f6000a02dc00501c101462198002809b10ac00140478466000a01fc3d3000500b61ea8002804b0de40014021887e0084001402381660a3401f8410804302cc0b980290a562c62006c6b50c7d001e00480070042003400183d508560f2c6a98461237e085414e837b091a03bc0f781628043000c004800708560034230854d011500360268007800600240068007023200841e08051054a008a010c0030012001c08c800d099604541528e311c51001e001800907aa10ac69f802107ae0334001800908560f5469f802107ae2174480811501860cd474580070b5e00b4586809b004a29b2016c0030b5e002421586c3017600943e28a6d2335001e001800908560ce414a885d07aa34fc01081151d16498c01880bf066a030c3b783d7120204844418a7314da27dc003809b005a1df45df8cff00fa2fb2016c003288e035c0738250801b1524001800907aa10ac69f800d0043000c19c842b1aa61184a84401d800610ac16e4009803a002405880471fde008490c802c804302c40048047003a3fbc01080f5005a000c1e5864f117e370407f80370e9e2c345398db322fa40f2023c003001200741e580b1008e01446e0821d00b203fc08f8359061245f45008d1708d60d3a023c009003a02c402d821d2bca02c40048059003a016c10e808301420f2c32a85af099600dc02388650ed20eb45e584c51c1e2c7a02dc0090162016c07d84cb1f21016e00e846701620e8c16d40098162002402d92e3003a01bc058805b00120f2c0728059022619542d7803708e608ec0938e1301262dc2037c0030162016c004801d0796039402c81130caa03e445f92e3006e0ce4586886514e61dbc3b889f7024e47b41088807019e0e6c2ae881680b7016c02c8009003a0f2c32e806f02c20d741ba8439069e16bc1a28091013a0c24103835b279e0f44062914e81230f0c70b406f80b6197402c8009003a0f2c037808b279e0f440758be28117197400b406f80b60164004801d01320f2a02dc059001200741e580e900b601bc0b0835d06b60dd41a78359068a0692037ce8b003a0f2c048806f10ca101445f841d1806025c5f840098006007404a8315029a000c02c801d079600242f4809526460c5414d8b5b047a31a423380a5187a2f8c22480a3188a2b4c6048b7f07a23a8c3f694210caa28e467a84c7011502960018095003a4c8c18a875e80130014001801d18d2119c0798ca5268211dc9918095062a01641e5800905121fb461e8be3188a2b4c604813d17ed025600e932319d2025400440a1971a0eb45df40839ca22e3a019c8130a6229c2016cb7f076e2e6a00ec04d003a020c0588e2901e2014200ec003005a020c00e80b107461e1c19c8033010a013c16688471092498c083885d0ac607cc1c39144810b000c19c878710ba432469f843b0b421574aa5926303b61872019c01d016200b404183d70066021407c80590226197c0508b0d11061f1405d40a181624b9c1eb8a7314da36cc68985871c2e0284049c3af177d0216041802d003a00cc1eb833901620e8c02c8547010a08ec04d80930fda498c05a84471126105441e8a6d1a26219405280c0816b36a406188648127024c00e83390f0e157204dc3d707dd024e001801d010600b401980b1074601642a3808504760f5c05f87870876026c1cd81e1102e0ac411986f7019e024c0a5825d0ec6124423d812309aa111c0ed81d30c823a7c5ff869d07dd026e001843b0672210c2d1809b292e0b3c47081f52c6601e2042c00306721e1c05d8d8701de07d4708815513e235a2019c3d7019900b6001808301620e8c0198fef1c522c1c028802d117207ec3068128805b00cc016405183360eb41ba40338006007405883a30f0e0ce40288085009e0b3401982a1108e212466987ff24c60e6c17a910c810b02c4041805101ca00741d180bf06721e1c1eb804f016a00cc02c837f0226325400c808515fe07b2042c37f0dde17fc04284f126aa3a7c0ea8f0a81cb0dd41d7836080a3007404180b1074604341eb805907de1e1c02880d7823a356c1f8405181620e8c05f8051019b385c1a740bf80060964117405186721e1c05a80bf1cca033427894470c061fb434a86cb15ee014460140cd8006039c066815d03a61344449801f082a29cc53689f70ed617b47a88248817f1e1c64a408380b2007405883a30106032c9b880e506aa307c08b87852052303c300810f101202fc4f989f91b5a32ac06b80fd04ca39ec768839c81fb000c05883a30c02202402280fd01fe57a485984ef0a5e1a542c840fd8006180440481fb26e201141ce84cf01de) (q (ReplayFast.packedGroup 6 0x150c0008273063202ac97584710dba006c5398a6d14ee1694187898b1a26289c2268c6d254e3eac798892d0b66264c04588c8802b001c02c8001012e005401d8075019601141ed9371011a150415580bd00fe19240684015800e00241e5854300b20cbc00084b707ae197c1f680610046013c00a85410f02102423880430f8a4bac5398a2f13ee390a011c009000e016403083ed07960f5c25b8097065e00049b885410f02102423880af1b0e0b9c049809500dd0006004800705ca000401b85370796008c02c832f0caa061a011c03d00010046004802d03f6023c07f811d209609bc4c483311abe477c24b4001800e150c172800100b20044003800907b61a9c1978655016d004600480070002016419785af0caa0b94008802f00a2011c29b8022808f001c0048017053e01841f6832f0b5e195417285410eea1b8438c804908da00ac17d8023008e3cb482287d10692015c4fc402b809a069c073802d2b42167c0154049812e026c0248d8703390146004800705ca019429b8059065e19542d78023800e008c197402f800e002400082e50a860164197865500a2001c01785410002016419785af0b4a004417287190a86016c236830f089a091c4f5900d13120eac82582fb01fe2c1c047405b800e002400b82e50a821dd419785af0caa1b8438c8cf707da018417d80471e5a4114709834d13f21f4402bc9cf011100be003800100b2004401782e480a30f6c35380b6805f0024003832f0b5e1954017830f008f001c197955f07d900be004800706720cbc03980239c260fb2008c00707ae000425b854300b20cbc006c3ed0012005c19489f700b900060038009002e0b9438c854300460164197802f004211c429b8001007611b400685410eea3adc51c8cb7145a29148fa8a8325022c9c3d587ad043e12fc15180110182277c2239445115100360038021000214dc238804d065e0b940368047000e0024172871907da01840278773164e28ac6738ccd1cd61eac11e8513014210fc006403b8042013404b8236805f001c02c832f00460b9438c85430b4a00bc236830f007615043ba824700a20f6c2d689eb1472016c3aa4051800e0b943ba832f00a211c429b8eb7147228b402b4051800e021c17d83ed00c2390201dc0070a861694017846d089a0c3c02c832f05ca1c64139803b08e214dc000805107b618cc2d68a4715021c0c2bc92db0f5628ac15482af055a1abc521894b13ae01f48e5874280a3001c00480170a8600ec000853708e200fc017830f08da0164197802305ca1c6408686b507da01840278773256e035c8a78b2709ba13642d98a2b19ce33347358f7f0f5608f43e780a113b210fc28d91312b9d00ee003802f061e11b402c832f00461b8417287190a8600ec1ed86330b5a2a0438189eb1392280451c805105f60424686805b89be0fb2028c007001216b4139812f07da1dcc95784df155a031c7a68474807700fc038810d0d6a003408086430a66097a017c0070b4a016401182e50a86025c087802f08e214dc000803b0a82001c00480170eea0bec19786e10e320fb403092b707220e9426c8a2b1466339c666836720ea3344854894307d500ee003832f0076011e09683da8077001c197871907da01843b98f0d020500be04b810f008a01d40388d87005e02a405e83390119008e00b80070012150c17284b707ae008c02c832f0cbe00ec53f891b1abe0f6c00e8b0c8077001c026803b0166007404888db07b500ee003800905ca11c429b8001161a489c53a8447149216642054023800e0f5c25b82e50a861694011846d061e01640038009002e0cbc32f844d0e320fb4030877300d204cc1e2955f13a2053c3e985b3083e1b3437187a712223eac5408a8513ee289c2e88c7500b500ce00485c70063002400b90e7215a1afa011c009002e001c2d283d7096e0b9438c854306fa0164197865f006215041fe802307b61cb42d6891b00c626d46da8fa9061a27dc6d9834d069612ec36c80ac8047001c00482e5006215043ba84b700b20cbc32f83d70bbe008c2388b0d14e629d45368a3b1492344c97e80768047025c01180f309562014062856f062e07fc59840318012001c25b8059065e197c1eb82e507da01a429b803107b61cb47154031903a03cc011c80301a9005e003849c80130dac003c007002e1df41a740078062008c00b80091bc243b4018801700b2001c3c288b90066002402680a680673fbc43440318062197400b4031804600248768023002e0024018803310d222e414740338066005c1d781dc8067005c003877d16e1008e7458016804300840288022802f011c00b800700b200cc072886a80371e1c00d40338012013401880a68053039c01d80291dea10fc019849a808f016405d8047002e0d6c00380b08177005c0a640b181ca34ea032c0e7009a00fc032404780120134053845b01c1005e02380b1017611cc00b40bb8162011c8768008816302ec43288b907ae0f74023800700b202c40748ba08163002402680070f0e033401f833907360d94963802b016220242ae40bb90ca0f7445c8047000e1b0c05d40a7800e00249b995f7012e032410a806e801701340828b5f0015028e04b80ca808f001c02380090146219407580a7298103ae01b8449187a2e6c4298bcc81d3045c77840a3808e001c05188b90177) (ReplayFast.packedGroup 6 0x1000e050a000c00700020034001805f0a85000e0048007001a001400883db001611b402c832f000619542d786a707da0184822855f13e627dc26b8dad136629cc00990b30b3a18bc44582fb01fe10540c5802d03f6003cb2084cf0a820cdc06780930f02161403c853900690046000800d08e600240038059065e000c32a8001001a018482289f91956002c1f689f714e6222c20a800f0a821e0439e871d0ab21d14112839108e227f449389cf13e626cc63c85df000a11b42d787470a86004417d83ab0096060c0c884d508821db4275823d13862d4c4d280828023003c583802d2c8207ec047802b0662124408e847a801f00043c3803f067234fc04c804f03e6035c9318846801b0024003800b000601641978001096e0fb419489f913ee32ac539801f07ae00dc02984a508e1002e004800700b20cbc00186550b5e00043e28537006e1ffc2a1806100160f6c353904500aa27ca005c009000e005c006887d00b2000429b87ff0f8a01840d48005006e150c3e887d308da0cbc00186550b5e002c2d2830f208a52c44f9871d0e3e1dac4b08f50801b001c00b800900b214dc03080370a860014236832f000619542d7800d07b61a9c82289f70185003600380170012000429b87ff0f8a0fb40d485410f0201640308005006e150c3e8846d065e000c32a85af00161694187800d05f60eac0259045296246ac4fb873312b6262453f8a7301860a1c8bd8c6d060200c2006c009000e14dc000800d03521ffc3e2800b0b4a2c1c01b8543000a11b40018059065e023c008811d047a3dd4a768ab8801b001c29b80370a8601641978003096e0f5c0064005800e000400a8009000e005c02c8005065e000c32a83ed001e29cc4458a0f00c2006404b837d0b5e00041e680cb07b64dc435385410abe18bc31690450f02135c0c589f313f236b465589cf154a43ec3a281bd0b0200d448b853b2152044200cc009000e001402c832f00061954441800f14e500568d18542801f27dc004800700b20cbc001865500c24112002c009000e025c0008059065e000c32a85af0f8a14dc00287ff2506150c030800f079a032c02283db107e40243538e890abe27cc26a8dad136639ec3b68aa50c5a03fc289892b031d003e004800700b2000403080050a861f1c19780030caa1d1c00783db1d1206c44f9400f800e002400b8059000214dc03083ed2506150400285430ffe1f443e987c70f8a025c19780030caa16bc3a380a30c16002c25b85670b4a0ca434c89f313f2345c4fb816511d6344c4d989cf14460d1c46689d514a2229c31686f31272027c28e81e70946060a001c0070012005c1e5854300b20cbc000801508da000c370800f07b6006417d810907da0184027801b0a821e0400e8021024211c436e807f072203743338a2b146636b41b38dcb007248ca00ec007002e002402c832f08da0eac02580d30f0216b42d2830f089a554c92d8989131a25045168d17139e278c50c9232803701640008787007e0ce406b80a5108e10fc054926280330024003800f07b6000c00a8059000200b4042854107da2c1c3c080e30102013404a809d061e1684339861d0d7601ac05e86dd01b9003e00380030dc200542368059065e1ad41f6806100360bec00e854107561e04025800f003211c429b8391145628cc63c8d23124a0d9c0c190a909aa164c2b581410c06077c07f8713027e192406d85c9109e036200cc0070012005c00083ed003a15043c0846d00360bec1d580590d6a0f2c2a1832f0052169400c802309aa060c4e589c9145a345c4cd8cf518f2286485e87d310fa04ec06d80ed1ea1008e00087ff0d6a180c3b68f6905f2190c03d87bc8033001c00482fb08da0f2c2a1864910fe190c0ae8f691ea2180c4ce84d5139a060a007c0070012000c1f6801b05f600742a0804b0f02005423683ab00b2018437083cb0a860cbc00784710a6e1b741c880df145628cc689892506ce010485492330ada05c44f1400f800e00742a0800100360fb435a86e10ffe00a407b85310a6614ac04e80230c8610fc19b87db001e02fc42280190e0a07b40334023800e0f2c2a1846d0b4a113418782fb00960eac2ef815d1ed2180c26a8183139627244e9899b1a2631e4493840100822a7c1818b52803b000400d804f0d6a1e1c01f833901ae02944248847087e498c0f9908480371ad401681fb0c1a568438885a1087e027419b96408007001c00480170796150c02c832f096e0f5c32f806100060f6c3968e8913ee018a001c0070012005c02c800306fe0bec25b832f07da018432f83cb07ae00542368543003615041d58781081211c400e85a5061e113410190d3145627cc53691ab21be00cc2d885b3043e1eca00dc009000e000c027805900c212dc1e58543065e00043c3803f06720c6405582a125d61b7410d92468007001c00484b700b20cbc030865f079600542368543025e000c1ed85ad004e486a001c009000e00b4097805900c20fb41e583d7096e0cbc000801b0a822c1c3c0840908e21ffc011876d26ee0094017800303ea17dc0a8402f80021ffc6c38f3f0f7a14ac10a80b8804b00043ff8093004a02d479f82190a5602e2011c0010ffe00b400a82f90f861ef42958d870fb602740498e3b00dd006e00480070bbe12dc02c832f0cbe0f2c1eb801508da))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h50 h56 h58 h59 h61 h96 h100 h122 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2834,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3718,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1454 u61 61),Z4114,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u7 Z292 7),Z3178,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z974,Z3883,Z974,Z974⟩,(R u96 Z1618 96),Z2365⟩,⟨⟨Z477,Z3384,Z477,Z477⟩,⟨(R u7 Z1120 7),Z3957,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1805,Z2466⟩,⟨⟨(R Z627 u69 69),Z3568,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1327,Z4029,Z1327,Z1327⟩,(R u71 Z1993 71),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z854 50),Z3758,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨Z1499,Z4132,Z1499,Z1499⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3232 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z3902,Z1003,Z1003⟩,(R u1 Z1650 1),Z2390⟩,⟨⟨Z512,Z3434,Z512,Z512⟩,⟨(R u71 Z1156 71),Z3975,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3596,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4047,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2051,Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2907 u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3792,Z902,Z902⟩,⟨(R u96 Z1522 96),Z4156,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z385 1),(R (R Z3286 u32 32) u56 56),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z3920,Z1041,Z1041⟩,Z1704,Z2415⟩,⟨⟨(R Z552 u44 44),Z3479,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1225 57),Z3993,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1915 6),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3641,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1403,Z4066,Z1403,Z1403⟩,Z2117,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z935,Z3840,Z935,Z935⟩,(R u96 Z1564 96),Z2342⟩,⟨⟨Z442,Z3331,Z442,Z442⟩,⟨(R u6 Z1076 6),Z3938,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1757,Z2435⟩,⟨⟨Z584,Z3515,Z584,Z584⟩,⟨Z1281,Z4011,Z1281,Z1281⟩,(R u70 Z1950 70),Z2639⟩,⟨⟨Z743,Z3677,Z743,Z743⟩,⟨Z1425,Z4085,Z1425,Z1425⟩,Z2181,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2838,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3724,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1468,(R Z4119 u56 56),Z1468,Z1468⟩,Z2253⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3182 u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z978,Z3887,Z978,Z978⟩,(R u96 Z1625 96),Z2369⟩,⟨⟨Z484,Z3390,Z484,Z484⟩,⟨(R u7 Z1127 7),Z3961,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1821 u44 44),Z2476⟩,⟨⟨(R u6 Z638 6),Z3574,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z4033,Z1336,Z1336⟩,(R u71 Z2000 71),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2858,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 Z863 50),Z3763,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨(R Z1507 u32 32),Z4137,(R Z1507 u32 32),(R Z1507 u32 32)⟩,Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1013,Z3906,Z1013,Z1013⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨Z521,Z3441,Z521,Z521⟩,⟨(R u96 Z1191 96),Z3979,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3603,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1379,Z4052,Z1379,Z1379⟩,(R Z2062 u100 100),Z2719⟩⟩,⟨⟨⟨Z141,(R Z2911 u128 128),Z141,Z141⟩,⟨Z909,Z3806,Z909,Z909⟩,⟨Z1545,Z4160,Z1545,Z1545⟩,Z2329⟩,⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3924,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1715,Z2420⟩,⟨⟨Z560,Z3488,Z560,Z560⟩,⟨(R u57 Z1232 57),Z3997,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1923 6),Z2597⟩,⟨⟨(R u71 Z714 71),Z3652,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1407 96),Z4071,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R (R Z2138 u44 44) u58 58),(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,Z3866,Z945,Z945⟩,(R u96 Z1569 96),Z2348⟩,⟨⟨Z451,Z3339,Z451,Z451⟩,⟨(R u70 Z1089 70),Z3943,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,Z2443⟩,⟨⟨Z599,Z3522,Z599,Z599⟩,⟨(R Z1291 u58 58),Z4015,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1962 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z763 u32 32),Z3696,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1431,Z4089,Z1431,Z1431⟩,(R Z2192 u44 44),(R Z2804 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2843,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3739,Z814,Z814⟩,⟨(R (R Z1479 u89 89) u125 125),Z4123,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2261⟩,⟨⟨(R u71 Z308 71),(R u122 Z3203 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3891,Z990,Z990⟩,(R (R u96 Z1636 96) u128 128),Z2380⟩,⟨⟨Z495,Z3415,Z495,Z495⟩,⟨(R u71 Z1142 71),Z3967,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1825 u44 44),(R Z2484 u128 128)⟩,⟨⟨(R u6 Z647 6),Z3579,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1347 u59 59),Z4038,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2005,(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2891,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3780,Z876,Z876⟩,⟨(R u96 Z1511 96),Z4142,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R Z2300 u61 61)⟩,⟨⟨Z368,(R (R (R Z3260 u123 123) u125 125) u128 128),Z368,Z368⟩,⟨(R Z1025 u5 5),Z3910,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z528,Z3454,Z528,Z528⟩,⟨(R u96 Z1198 96),Z3983,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1892,(R u50 Z2547 50)⟩,⟨⟨Z682,Z3613,Z682,Z682⟩,⟨Z1389,Z4057,Z1389,Z1389⟩,(R u57 Z2072 57),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z921,Z3818,Z921,Z921⟩,⟨Z1550,(R Z4164 u56 56),Z1550,Z1550⟩,Z2333⟩,⟨⟨Z424,Z3321,Z424,Z424⟩,⟨Z1057,Z3930,Z1057,Z1057⟩,(R Z1744 u114 114),Z2425⟩,⟨⟨Z574,Z3498,Z574,Z574⟩,⟨Z1269,Z4003,Z1269,Z1269⟩,(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3658,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1411,Z4075,Z1411,Z1411⟩,(R (R Z2143 u44 44) u58 58),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3093 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z950,Z3875,Z950,Z950⟩,Z1573,Z2356⟩,⟨⟨Z460,Z3353,Z460,Z460⟩,⟨(R u70 Z1099 70),Z3947,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,(R Z2457 u44 44)⟩,⟨⟨Z610,Z3546,Z610,Z610⟩,⟨(R Z1295 u58 58),(R Z4020 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),(R u50 Z2649 50)⟩,⟨⟨Z772,Z3706,Z772,Z772⟩,⟨Z1439,(R Z4105 u100 100),Z1439,Z1439⟩,(R Z2196 u59 59),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3746,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1487,(R Z4128 u56 56),Z1487,Z1487⟩,(R Z2270 u100 100)⟩,⟨⟨(R u71 Z312 71),Z3219,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3898,Z999,Z999⟩,Z1640,Z2385⟩,⟨⟨Z504,Z3425,Z504,Z504⟩,⟨(R u71 Z1150 71),(R Z3971 u56 56),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u6 Z653 6),Z3589,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4043,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z2034 u56 56),Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z896 u114 114),Z3786,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1517,Z4146,Z1517,Z1517⟩,Z2306⟩,⟨⟨(R u1 Z377 1),Z3265,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,(R Z3916 u100 100),Z1034,Z1034⟩,(R u50 Z1696 50),Z2411⟩,⟨⟨Z539,Z3470,Z539,Z539⟩,⟨(R u96 Z1207 96),Z3987,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1905,(R u50 Z2557 50)⟩,⟨⟨(R u7 Z694 7),Z3627,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1398 u32 32),Z4061,(R Z1398 u32 32),(R Z1398 u32 32)⟩,(R u57 Z2080 57),Z2742⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 (R u121 Z2978 121) 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z3833,Z928,Z928⟩,(R Z1559 u32 32),Z2337⟩,⟨⟨Z433,Z3325,Z433,Z433⟩,⟨(R u6 Z1067 6),Z3934,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,Z2431⟩,⟨⟨Z578,Z3508,Z578,Z578⟩,⟨Z1274,(R Z4007 u56 56),Z1274,Z1274⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3665,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u96 Z1418 96),Z4080,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u122 Z2160 122),Z2782⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3158,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z959,Z3879,Z959,Z959⟩,Z1579,Z2360⟩,⟨⟨Z469,Z3376,Z469,Z469⟩,⟨Z1105,Z3951,Z1105,Z1105⟩,(R Z1797 u100 100),(R Z2461 u44 44)⟩,⟨⟨Z618,Z3560,Z618,Z618⟩,⟨(R u122 Z1315 122),Z4024,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u7 Z1977 7),Z2656⟩,⟨⟨(R u96 Z781 96),Z3712,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R Z1450 u61 61),(R Z4110 u100 100),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2214,Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z798 1),Z3719,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1456,Z4115,Z1456,Z1456⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 Z295 7),(R (R Z3179 u58 58) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3884,Z975,Z975⟩,(R u96 Z1619 96),Z2366⟩,⟨⟨Z478,Z3385,Z478,Z478⟩,⟨(R u7 Z1122 7),Z3958,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1806,Z2470⟩,⟨⟨(R Z628 u69 69),Z3569,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1328,Z4030,Z1328,Z1328⟩,(R u71 Z1994 71),Z2667⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2855,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3759,Z856,Z856⟩,⟨Z1500,Z4134,Z1500,Z1500⟩,Z2277⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3233 u59 59) u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z3903,Z1004,Z1004⟩,(R u1 Z1653 1),Z2392⟩,⟨⟨Z513,Z3436,Z513,Z513⟩,⟨Z1158,Z3976,Z1158,Z1158⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3598,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4048,Z1375,Z1375⟩,(R Z2059 u100 100),Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3801,Z903,Z903⟩,⟨(R u96 Z1523 96),Z4157,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),(R (R Z3288 u32 32) u56 56),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z3921,Z1043,Z1043⟩,(R u50 Z1705 50),Z2416⟩,⟨⟨(R Z553 u44 44),Z3481,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1226 57),Z3994,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1918 6),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3644,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1404,Z4067,Z1404,Z1404⟩,Z2124,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3070,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z3841,Z937,Z937⟩,(R u96 Z1565 96),Z2343⟩,⟨⟨Z443,Z3333,Z443,Z443⟩,⟨(R u6 Z1077 6),Z3939,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,Z2437⟩,⟨⟨Z586,Z3517,Z586,Z586⟩,⟨Z1283,Z4012,Z1283,Z1283⟩,(R u70 Z1951 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z746,Z3689,Z746,Z746⟩,⟨Z1428,(R Z4086 u56 56),Z1428,Z1428⟩,Z2183,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2839,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3733,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4120,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2255⟩,⟨⟨(R u71 Z301 71),(R (R Z3183 u58 58) u61 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z3888,Z981,Z981⟩,(R u96 Z1627 96),Z2371⟩,⟨⟨Z487,Z3410,Z487,Z487⟩,⟨(R u7 Z1129 7),Z3962,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1822,Z2479⟩,⟨⟨(R u6 Z641 6),Z3575,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1344 u59 59),Z4034,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2002 71),Z2691⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2886,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3775,Z866,Z866⟩,⟨(R u96 Z1508 96),Z4138,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3257,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1017,Z3907,Z1017,Z1017⟩,Z1661,Z2396⟩,⟨⟨Z522,Z3443,Z522,Z522⟩,⟨Z1193,Z3980,Z1193,Z1193⟩,Z1886,(R u50 Z2542 50)⟩,⟨⟨(R u70 Z676 70),Z3606,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1383,Z4053,Z1383,Z1383⟩,(R Z2063 u100 100),(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z161,(R u57 Z2926 57),Z161,Z161⟩,⟨Z913,Z3809,Z913,Z913⟩,⟨Z1546,Z4161,Z1546,Z1546⟩,Z2330⟩,⟨⟨(R u65 Z405 65),Z3318,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z3927,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2421⟩,⟨⟨Z564,Z3489,Z564,Z564⟩,⟨(R u57 Z1234 57),Z3998,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),Z2600⟩,⟨⟨(R u71 Z717 71),Z3653,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u96 Z1408 96),Z4072,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R (R Z2140 u44 44) u58 58),(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z3868,Z947,Z947⟩,(R u96 Z1570 96),Z2351⟩,⟨⟨Z453,Z3341,Z453,Z453⟩,⟨(R u70 Z1091 70),Z3944,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1772,Z2449⟩,⟨⟨(R Z601 u5 5),Z3524,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4016,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),(R Z2645 u123 123)⟩,⟨⟨(R u96 Z768 96),Z3697,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1433,(R Z4102 u100 100),Z1433,Z1433⟩,(R (R Z2193 u44 44) u59 59),(R Z2805 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2844,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3741,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4124,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2262⟩,⟨⟨(R u71 Z309 71),Z3204,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z3895,Z992,Z992⟩,(R (R u96 Z1637 96) u128 128),Z2381⟩,⟨⟨Z496,Z3417,Z496,Z496⟩,⟨(R u71 Z1144 71),Z3968,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,(R Z2485 u128 128)⟩,⟨⟨(R u6 Z648 6),Z3581,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1348 u59 59),Z4039,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2011,(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2892,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3782,Z882,Z882⟩,⟨Z1512,(R Z4143 u56 56),Z1512,Z1512⟩,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z370 1),(R (R Z3261 u125 125) u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3911,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2404⟩,⟨⟨Z529,Z3456,Z529,Z529⟩,⟨(R u96 Z1200 96),Z3984,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1895,(R u50 Z2548 50)⟩,⟨⟨Z686,Z3620,Z686,Z686⟩,⟨Z1390,Z4058,Z1390,Z1390⟩,(R u57 Z2074 57),Z2729⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z924,Z3823,Z924,Z924⟩,⟨Z1552,Z4165,Z1552,Z1552⟩,Z2334⟩,⟨⟨Z425,Z3322,Z425,Z425⟩,⟨(R u6 Z1060 6),(R Z3931 u56 56),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1745 u100 100) u114 114),Z2427⟩,⟨⟨Z575,Z3500,Z575,Z575⟩,⟨Z1270,Z4004,Z1270,Z1270⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3660,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1412 96),Z4076,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u122 Z2155 122),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3094 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3876,Z951,Z951⟩,Z1575,Z2357⟩,⟨⟨Z463,Z3372,Z463,Z463⟩,⟨(R u70 Z1100 70),Z3948,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R Z2458 u44 44)⟩,⟨⟨Z612,Z3547,Z612,Z612⟩,⟨(R u122 Z1308 122),Z4021,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u7 Z1973 7),(R u50 Z2650 50)⟩,⟨⟨(R u96 Z775 96),Z3707,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1440,(R Z4107 u100 100),Z1440,Z1440⟩,Z2201,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2849,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3749,Z845,Z845⟩,⟨Z1488,Z4129,Z1488,Z1488⟩,(R Z2271 u100 100)⟩,⟨⟨(R u71 Z313 71),Z3220,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3899,Z1000,Z1000⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨Z506,Z3427,Z506,Z506⟩,⟨(R u71 Z1152 71),(R Z3972 u56 56),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z656,Z3591,Z656,Z656⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4044 u56 56),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z2035 u56 56),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z897 u114 114),Z3787,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨(R u96 Z1518 96),Z4153,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2311⟩,⟨⟨(R u1 Z379 1),Z3267,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3917,Z1035,Z1035⟩,Z1698,Z2412⟩,⟨⟨(R Z549 u44 44),Z3472,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1212,Z3988,Z1212,Z1212⟩,(R u6 Z1909 6),(R u50 Z2560 50)⟩,⟨⟨(R u7 Z695 7),Z3629,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1400 u32 32),Z4062,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2081 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u122 (R u121 Z2979 121) 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z3835,Z929,Z929⟩,(R u96 Z1561 96),Z2339⟩,⟨⟨Z434,Z3326,Z434,Z434⟩,⟨(R u6 Z1071 6),Z3935,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1751,Z2432⟩,⟨⟨Z579,Z3509,Z579,Z579⟩,⟨Z1275,(R Z4008 u56 56),Z1275,Z1275⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨(R u71 Z732 71),Z3666,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1419 96),Z4081,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u122 Z2163 122),Z2783⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3172,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z965,Z3880,Z965,Z965⟩,Z1586,Z2361⟩,⟨⟨Z472,Z3378,Z472,Z472⟩,⟨Z1110,Z3952,Z1110,Z1110⟩,Z1798,Z2462⟩,⟨⟨Z619,Z3563,Z619,Z619⟩,⟨(R Z1316 u89 89),Z4026,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1978 7),Z2657⟩,⟨⟨(R u96 Z784 96),Z3713,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R Z1451 u61 61),(R Z4111 u100 100),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2217 u105 105) u123 123),Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2836,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z3721,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1457,Z4117,Z1457,Z1457⟩,Z2250⟩,⟨⟨(R u7 Z296 7),(R (R Z3180 u58 58) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3885,Z976,Z976⟩,(R u96 Z1621 96),Z2367⟩,⟨⟨Z480,Z3386,Z480,Z480⟩,⟨(R u7 Z1124 7),Z3959,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1811,Z2472⟩,⟨⟨Z633,Z3570,Z633,Z633⟩,⟨Z1330,Z4031,Z1330,Z1330⟩,(R u71 Z1997 71),Z2678⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2856,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z858 50),Z3760,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨(R Z1502 u32 32),Z4135,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2281⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1006,Z3904,Z1006,Z1006⟩,(R u1 Z1655 1),Z2393⟩,⟨⟨Z516,Z3437,Z516,Z516⟩,⟨Z1163,Z3977,Z1163,Z1163⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3599,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1377,Z4049,Z1377,Z1377⟩,(R Z2060 u100 100),Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2909 u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3803,Z905,Z905⟩,⟨Z1532,(R Z4158 u56 56),Z1532,Z1532⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z391,(R (R Z3289 u32 32) u56 56),Z391,Z391⟩,⟨Z1045,Z3922,Z1045,Z1045⟩,(R u50 Z1707 50),Z2418⟩,⟨⟨Z558,Z3483,Z558,Z558⟩,⟨(R u57 Z1229 57),Z3995,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1920 6),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u7 Z704 7),Z3645,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1405,Z4068,Z1405,Z1405⟩,Z2126,Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z3854,Z939,Z939⟩,(R u96 Z1566 96),Z2345⟩,⟨⟨Z448,Z3335,Z448,Z448⟩,⟨Z1079,Z3940,Z1079,Z1079⟩,Z1763,Z2438⟩,⟨⟨Z590,Z3519,Z590,Z590⟩,⟨Z1286,Z4013,Z1286,Z1286⟩,Z1952,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z752,Z3690,Z752,Z752⟩,⟨Z1429,Z4087,Z1429,Z1429⟩,Z2185,(R Z2800 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),Z3735,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4121,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2256⟩,⟨⟨(R u71 Z302 71),(R u122 Z3201 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z3889,Z986,Z986⟩,(R u96 Z1634 96),Z2377⟩,⟨⟨Z490,Z3412,Z490,Z490⟩,⟨(R u7 Z1130 7),Z3963,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1823 u44 44),(R Z2482 u128 128)⟩,⟨⟨(R u6 Z642 6),Z3577,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1345 u59 59),(R Z4036 u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2003 71),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2888,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3776,Z872,Z872⟩,⟨(R u96 Z1509 96),Z4139,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1019,Z3908,Z1019,Z1019⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z526,Z3445,Z526,Z526⟩,⟨(R u96 Z1194 96),Z3981,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1889,(R u50 Z2544 50)⟩,⟨⟨(R u70 Z677 70),Z3610,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1384,Z4054,Z1384,Z1384⟩,(R u57 Z2067 57),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z162,(R u57 Z2927 57),Z162,Z162⟩,⟨Z916,Z3810,Z916,Z916⟩,⟨Z1547,(R Z4162 u56 56),Z1547,Z1547⟩,Z2331⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3319,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1055 u69 69),Z3928,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1742 u100 100) u114 114),Z2422⟩,⟨⟨Z569,Z3491,Z569,Z569⟩,⟨(R u57 Z1235 57),Z3999,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),Z2604⟩,⟨⟨(R u71 Z720 71),Z3654,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1409,(R Z4073 u56 56),Z1409,Z1409⟩,(R (R Z2141 u44 44) u58 58),Z2761⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3078 u44 44) u58 58) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z948,Z3873,Z948,Z948⟩,Z1571,Z2353⟩,⟨⟨Z454,Z3351,Z454,Z454⟩,⟨(R u70 Z1093 70),Z3945,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,Z2450⟩,⟨⟨(R Z602 u5 5),Z3531,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4017,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z769,Z3701,Z769,Z769⟩,⟨Z1434,(R Z4103 u100 100),Z1434,Z1434⟩,(R (R Z2194 u44 44) u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2845,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3742,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1481,Z4126,Z1481,Z1481⟩,Z2265⟩,⟨⟨(R u71 Z310 71),(R (R Z3208 u125 125) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z996,Z3896,Z996,Z996⟩,(R (R u96 Z1638 96) u128 128),Z2382⟩,⟨⟨Z500,Z3422,Z500,Z500⟩,⟨(R u71 Z1146 71),Z3969,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,(R Z2486 u128 128)⟩,⟨⟨(R u6 Z650 6),Z3582,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1356,Z4040,Z1356,Z1356⟩,Z2016,(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2895,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z894 u114 114),Z3783,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1513,Z4144,Z1513,Z1513⟩,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z373 1),(R (R Z3262 u123 123) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z3912,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,Z2409⟩,⟨⟨Z530,Z3458,Z530,Z530⟩,⟨Z1202,Z3985,Z1202,Z1202⟩,(R Z1900 u69 69),(R u50 Z2553 50)⟩,⟨⟨(R u7 Z688 7),Z3621,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,(R Z4059 u56 56),Z1391,Z1391⟩,(R u57 Z2076 57),Z2730⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 (R u121 Z2975 121) 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3824,Z925,Z925⟩,⟨Z1553,Z4166,Z1553,Z1553⟩,Z2335⟩,⟨⟨Z427,Z3323,Z427,Z427⟩,⟨(R u6 Z1063 6),(R Z3932 u56 56),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2429⟩,⟨⟨Z576,Z3501,Z576,Z576⟩,⟨Z1271,Z4005,Z1271,Z1271⟩,(R u70 Z1940 70),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3661,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1413 96),(R Z4078 u100 100),(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2156,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3098,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z953,Z3877,Z953,Z953⟩,Z1576,Z2358⟩,⟨⟨Z466,Z3373,Z466,Z466⟩,⟨(R u70 Z1102 70),Z3949,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1794 u100 100),Z2459⟩,⟨⟨Z613,Z3550,Z613,Z613⟩,⟨Z1312,Z4022,Z1312,Z1312⟩,(R u7 Z1974 7),(R u50 Z2651 50)⟩,⟨⟨(R u96 Z777 96),Z3708,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1442,(R Z4108 u100 100),Z1442,Z1442⟩,Z2203,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2850,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3756,Z847,Z847⟩,⟨Z1490,Z4130,Z1490,Z1490⟩,(R Z2273 u100 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3221,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z3900,Z1001,Z1001⟩,(R u1 Z1647 1),Z2388⟩,⟨⟨Z507,Z3432,Z507,Z507⟩,⟨(R u71 Z1153 71),Z3973,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u70 Z661 70),Z3593,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4045,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2040,Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2904,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3789,Z898,Z898⟩,⟨(R u96 Z1519 96),(R Z4154 u56 56),(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2317⟩,⟨⟨(R u1 Z382 1),Z3270,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z3918,Z1037,Z1037⟩,(R u50 Z1699 50),Z2413⟩,⟨⟨(R Z550 u44 44),Z3473,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1220 57),(R Z3991 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1912 6),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3633,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1401 u32 32),Z4063,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u57 Z2083 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u122 (R u121 Z2982 121) 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z931,Z3837,Z931,Z931⟩,(R u96 Z1562 96),Z2340⟩,⟨⟨Z437,Z3327,Z437,Z437⟩,⟨(R u6 Z1073 6),Z3936,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,Z2433⟩,⟨⟨Z580,Z3512,Z580,Z580⟩,⟨Z1277,Z4009,Z1277,Z1277⟩,(R u70 Z1947 70),Z2627⟩,⟨⟨Z735,Z3668,Z735,Z735⟩,⟨(R u96 Z1420 96),Z4082,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R Z2165 u105 105),Z2787⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3173,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3881,Z972,Z972⟩,(R u96 Z1615 96),Z2362⟩,⟨⟨Z473,Z3380,Z473,Z473⟩,⟨(R u7 Z1116 7),(R Z3955 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,Z2463⟩,⟨⟨Z622,Z3564,Z622,Z622⟩,⟨Z1322,Z4027,Z1322,Z1322⟩,(R u71 Z1988 71),(R u50 Z2661 50)⟩,⟨⟨Z787,Z3715,Z787,Z787⟩,⟨(R Z1452 u61 61),(R Z4112 u100 100),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2219 u105 105) u123 123),(R Z2829 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3722,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1462,Z4118,Z1462,Z1462⟩,Z2252⟩,⟨⟨(R u7 Z297 7),(R (R Z3181 u58 58) u61 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z977,Z3886,Z977,Z977⟩,(R u96 Z1624 96),Z2368⟩,⟨⟨Z481,Z3388,Z481,Z481⟩,⟨(R u7 Z1126 7),Z3960,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1820 u44 44),Z2474⟩,⟨⟨(R u6 Z635 6),Z3572,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4032,Z1334,Z1334⟩,(R u71 Z1999 71),Z2680⟩⟩,⟨⟨⟨Z35,Z2857,Z35,Z35⟩,⟨(R u50 Z860 50),Z3762,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨(R Z1505 u32 32),(R Z4136 u56 56),(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3236 u59 59),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1009,Z3905,Z1009,Z1009⟩,(R u1 Z1658 1),Z2394⟩,⟨⟨Z519,Z3439,Z519,Z519⟩,⟨(R (R Z1187 u32 32) u56 56),Z3978,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1378,(R Z4051 u100 100),Z1378,Z1378⟩,Z2061,Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2910 u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3805,Z907,Z907⟩,⟨Z1534,Z4159,Z1534,Z1534⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),(R (R Z3290 u32 32) u56 56),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3923,Z1048,Z1048⟩,(R u50 Z1710 50),Z2419⟩,⟨⟨Z559,Z3486,Z559,Z559⟩,⟨(R u57 Z1231 57),Z3996,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1921 6),Z2594⟩,⟨⟨(R u7 Z706 7),Z3651,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1406 96),Z4069,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2135,(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3074 u58 58) u59 59) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,Z3861,Z942,Z942⟩,(R u96 Z1567 96),Z2346⟩,⟨⟨Z450,Z3337,Z450,Z450⟩,⟨(R u70 Z1086 70),Z3942,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2439⟩,⟨⟨Z596,Z3521,Z596,Z596⟩,⟨Z1290,Z4014,Z1290,Z1290⟩,Z1958,(R Z2643 u113 113)⟩,⟨⟨(R Z760 u32 32),Z3691,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1430,Z4088,Z1430,Z1430⟩,(R (R Z2191 u44 44) u59 59),(R Z2801 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3737,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1478 u125 125),Z4122,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2259⟩,⟨⟨(R u71 Z303 71),(R u122 Z3202 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z987,Z3890,Z987,Z987⟩,(R (R u96 Z1635 96) u128 128),Z2379⟩,⟨⟨Z493,Z3413,Z493,Z493⟩,⟨(R u71 Z1139 71),Z3964,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1824 u44 44),Z2483⟩,⟨⟨(R u6 Z644 6),Z3578,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1346 u59 59),Z4037,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2004 71),(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2889,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3778,Z873,Z873⟩,⟨(R u96 Z1510 96),Z4141,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,Z3909,Z1022,Z1022⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,⟨Z1196,Z3982,Z1196,Z1196⟩,Z1890,(R u50 Z2545 50)⟩,⟨⟨(R u70 Z679 70),Z3611,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1385,Z4055,Z1385,Z1385⟩,(R u57 Z2070 57),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u57 Z2928 57),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z919,Z3817,Z919,Z919⟩,⟨Z1549,(R Z4163 u56 56),Z1549,Z1549⟩,Z2332⟩,⟨⟨Z421,Z3320,Z421,Z421⟩,⟨(R Z1056 u69 69),Z3929,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1743 u100 100) u114 114),Z2424⟩,⟨⟨Z571,Z3495,Z571,Z571⟩,⟨Z1237,Z4000,Z1237,Z1237⟩,Z1926,Z2606⟩,⟨⟨(R u71 Z721 71),Z3656,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1410,Z4074,Z1410,Z1410⟩,(R Z2142 u58 58),Z2762⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3092 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z949,Z3874,Z949,Z949⟩,Z1572,Z2355⟩,⟨⟨Z459,Z3352,Z459,Z459⟩,⟨(R u70 Z1097 70),Z3946,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R Z2456 u44 44)⟩,⟨⟨Z609,Z3545,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4018,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2647⟩,⟨⟨(R u96 Z771 96),Z3703,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1436,(R Z4104 u100 100),Z1436,Z1436⟩,(R (R Z2195 u44 44) u59 59),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2846,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3743,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1486,Z4127,Z1486,Z1486⟩,Z2268⟩,⟨⟨(R u71 Z311 71),Z3211,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3897,Z998,Z998⟩,(R (R u96 Z1639 96) u128 128),Z2383⟩,⟨⟨Z503,Z3424,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3970,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R Z2487 u128 128)⟩,⟨⟨(R u6 Z651 6),Z3585,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4042,Z1365,Z1365⟩,Z2022,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z895 u114 114),Z3784,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1516,Z4145,Z1516,Z1516⟩,Z2304⟩,⟨⟨(R u1 Z376 1),(R (R Z3263 u123 123) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,(R Z3915 u100 100),Z1032,Z1032⟩,Z1695,Z2410⟩,⟨⟨Z533,Z3469,Z533,Z533⟩,⟨(R u96 Z1204 96),Z3986,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1901 u69 69),(R u50 Z2554 50)⟩,⟨⟨(R u7 Z691 7),Z3623,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1395,Z4060,Z1395,Z1395⟩,(R u57 Z2078 57),Z2736⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2976 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3830,Z926,Z926⟩,⟨(R Z1555 u32 32),Z4167,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2336⟩,⟨⟨Z431,Z3324,Z431,Z431⟩,⟨(R u6 Z1065 6),Z3933,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1748,Z2430⟩,⟨⟨Z577,Z3503,Z577,Z577⟩,⟨Z1272,Z4006,Z1272,Z1272⟩,(R u70 Z1941 70),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3663,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1414 96),Z4079,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u122 Z2157 122),Z2781⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3103 u123 123) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z3878,Z958,Z958⟩,Z1578,Z2359⟩,⟨⟨Z468,Z3375,Z468,Z468⟩,⟨(R u70 Z1103 70),Z3950,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1795 u100 100),(R Z2460 u44 44)⟩,⟨⟨Z616,Z3555,Z616,Z616⟩,⟨(R u122 Z1313 122),Z4023,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u7 Z1976 7),Z2655⟩,⟨⟨Z778,Z3710,Z778,Z778⟩,⟨Z1445,(R (R Z4109 u56 56) u100 100),Z1445,Z1445⟩,Z2205,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2853,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z849 50),Z3757,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨Z1491,Z4131,Z1491,Z1491⟩,(R Z2275 u100 100)⟩,⟨⟨Z315,Z3231,Z315,Z315⟩,⟨Z1002,Z3901,Z1002,Z1002⟩,(R u1 Z1649 1),Z2389⟩,⟨⟨Z510,Z3433,Z510,Z510⟩,⟨(R u71 Z1155 71),Z3974,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u70 Z664 70),Z3594,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4046,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2045,Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2906 u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3791,Z900,Z900⟩,⟨(R u96 Z1520 96),Z4155,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z383 1),Z3276,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z3919,Z1039,Z1039⟩,(R u50 Z1701 50),Z2414⟩,⟨⟨(R Z551 u44 44),Z3477,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1223 57),(R Z3992 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1914 6),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3635,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 Z1402 96),(R Z4065 u100 100),(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2086,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R Z2998 u114 114) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,Z3839,Z933,Z933⟩,(R u96 Z1563 96),Z2341⟩,⟨⟨Z440,Z3328,Z440,Z440⟩,⟨(R u6 Z1074 6),Z3937,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2434⟩,⟨⟨Z583,Z3514,Z583,Z583⟩,⟨Z1280,Z4010,Z1280,Z1280⟩,(R u70 Z1949 70),Z2630⟩,⟨⟨Z739,Z3670,Z739,Z739⟩,⟨Z1421,Z4084,Z1421,Z1421⟩,Z2170,Z2788⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3174,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3882,Z973,Z973⟩,(R u96 Z1616 96),Z2363⟩,⟨⟨Z474,Z3382,Z474,Z474⟩,⟨(R u7 Z1118 7),(R Z3956 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1802,Z2465⟩,⟨⟨Z625,Z3566,Z625,Z625⟩,⟨Z1325,(R Z4028 u56 56),Z1325,Z1325⟩,(R u71 Z1991 71),(R u50 Z2662 50)⟩,⟨⟨Z792,Z3716,Z792,Z792⟩,⟨(R Z1453 u61 61),Z4113,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2220 u105 105) u123 123),Z2833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
