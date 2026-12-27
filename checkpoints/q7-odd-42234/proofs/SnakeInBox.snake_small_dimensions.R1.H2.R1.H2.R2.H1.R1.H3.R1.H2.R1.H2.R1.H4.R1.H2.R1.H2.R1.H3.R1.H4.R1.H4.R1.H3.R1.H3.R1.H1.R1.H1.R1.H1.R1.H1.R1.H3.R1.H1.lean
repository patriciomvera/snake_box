import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101717107957927) (lf 5973401625) (lf 140754468700348)) (node (lf 88520954912905) (lf 102816351084699) (lf 15504007363) (lf 119858042454056)) (node (lf 125905424130211) (lf 9371810785588483047582) (lf 1071985919098699946) (lf 1867876)) (node (lf 15906250925) (lf 1053955576194228418) (lf 1007699) (lf 15906250925))) (node (node (lf 1695919) (lf 66524816023607) (lf 122610379350171) (lf 140203706269886)) (node (lf 837756402579759250) (lf 139101174472891) (lf 1062975421309026468) (lf 128654940913716)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 139104127590605) (lf 138554169589866)) (node (lf 8781505959783715651750) (lf 14027448523) (lf 958565) (lf 8781505959783715651750))) (node (node (lf 99516071190675) (lf 101717107974297) (lf 138553297944780) (lf 3178765)) (node (lf 10805829787) (lf 9298023808194401632412) (lf 1908841) (lf 117660227125306)) (node (lf 3837174995301750325284) (lf 13691822274) (lf 140203773485287) (lf 3837174995301750325284)) (node (lf 3691405347) (lf 712787) (lf 545000433883217976) (lf 3691405347))) (node (node (lf 118208171548823) (lf 136901614182553) (lf 1144036915530088654) (lf 102264782405656)) (node (lf 105563922088088) (lf 106115691372719) (lf 136904835915945) (lf 138551351017536)) (node (lf 129204227498147) (lf 126457663250626) (lf 17248919729) (lf 129204227498147)) (node (lf 4279914870218672078868) (lf 122610110882003) (lf 8389615675) (lf 4279914870218672078868)))) (node (node (node (lf 13020446866) (lf 855785096552530086) (lf 729113) (lf 572024230805094494)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 8634112179769926238370) (lf 128654135607336)) (node (lf 125905692598437) (lf 141300197744829) (lf 15906726117) (lf 2064508)) (node (lf 8707709976289488486564) (lf 14832738507) (lf 4501537042519412064306) (lf 8707709976289488486564))) (node (node (lf 10403094675) (lf 35737953542185) (lf 8191345281055680184474) (lf 17249067257)) (node (lf 10537361557) (lf 139100906021037) (lf 4353927054535982596134) (lf 102266795671606)) (node (lf 127005338443943) (lf 13356277955) (lf 69826438324327) (lf 139654889193596)) (node (lf 106114751783081) (lf 13893198023) (lf 8121147495) (lf 106114751783081))) (node (node (lf 98966248267922) (lf 136902151184567) (lf 1826911) (lf 3244303)) (node (lf 10671579287) (lf 35738356244535) (lf 8121032807) (lf 126456320278586)) (node (lf 92919941079177) (lf 15302492357) (lf 140203773452495) (lf 92919941079177)) (node (lf 12148170915) (lf 14430134467) (lf 141303956185305) (lf 12148170915))) (node (node (lf 118209782145171) (lf 1531963) (lf 1859683) (lf 1245208)) (node (lf 15235063971) (lf 140200686117023) (lf 16712016041) (lf 125358687682646)) (node (lf 129205167055019) (lf 468422745127436296) (lf 1153052362330144976) (lf 129205167055019)) (node (lf 103916265447589) (lf 122610110881943) (lf 8255266907) (lf 103916265447589)))) (node (node (node (lf 147339658756124) (lf 855784546461073558) (lf 16644776150) (lf 141304358887647)) (node (lf 120407194837147) (lf 68723839311931) (lf 130307766132963) (lf 100067638165556)) (node (lf 1026915284316102818) (lf 141300197744817) (lf 139104127639781) (lf 136354743648356)) (node (lf 12819243183) (lf 15906513101) (lf 15168323762) (lf 12819243183))) (node (node (lf 14161207443) (lf 66524279119913) (lf 999919527894007962) (lf 141304224751809)) (node (lf 12684894365) (lf 139101174472885) (lf 131407277777095) (lf 1490998)) (node (lf 127005875298467) (lf 14161600707) (lf 17114718443) (lf 127005875298467)) (node (lf 11879686313) (lf 16040714439) (lf 8523800663) (lf 11879686313))) (node (node (lf 30238650343447) (lf 106115288703145) (lf 69825364418639) (lf 3178833)) (node (lf 14966579351) (lf 69823216705591) (lf 66527500738601) (lf 139650460008506)) (node (lf 8560118009301034123428) (lf 6912860231) (lf 17248936173) (lf 8560118009301034123428)) (node (lf 12282388627) (lf 981902380672499858) (lf 140754200363224) (lf 12282388627))) (node (node (lf 963870386017198226) (lf 105016045559979) (lf 7181492323) (lf 136349643374616)) (node (lf 12013887651) (lf 140200551866543) (lf 131407546245291) (lf 138552827412566)) (node (lf 1053944579064430763) (lf 120410282221763) (lf 1153052362061512880) (lf 1053944579064430763)) (node (lf 846777897163571348) (lf 999917878962176198) (lf 563017031416119388) (lf 846777897163571348)))) (node (node (node (lf 13691617436) (lf 31339772813337) (lf 52233044189267) (lf 140754603065566)) (node (lf 102815008776339) (lf 68723839311925) (lf 128108474179749) (lf 119858847760436)) (node (lf 30239321546787) (lf 141300197728433) (lf 15906676941) (lf 136354877866086)) (node (lf 16040452267) (lf 8707854109071898132676) (lf 8121131061) (lf 16040452267))) (node (node (lf 1220629) (lf 66524816023577) (lf 8389369933) (lf 3195139)) (node (lf 14832607389) (lf 139100905971869) (lf 1071984270166999206) (lf 136351656640566)) (node (lf 1035927981128999074) (lf 8338874188302428700867) (lf 16040911055) (lf 1035927981128999074)) (node (lf 1466419) (lf 184723389923404) (lf 7986667575) (lf 1466419))) (node (node (lf 87421443301523) (lf 136901614280873) (lf 140202699612367) (lf 3219847)) (node (lf 106113677910169) (lf 106115691405495) (lf 136904835916005) (lf 125357211287616)) (node (lf 58827831894059) (lf 127007486173379) (lf 17248919785) (lf 58827831894059)) (node (lf 1482805) (lf 1761367) (lf 1153058409375531192) (lf 1482805))) (node (node (lf 3246879172297385738248) (lf 103916399583387) (lf 15772459235) (lf 100066832859176)) (node (lf 29140078370853) (lf 7084410014100092207262) (lf 1071986469458690250) (lf 126458467762266)) (node (lf 11611234469) (lf 129206509461699) (lf 958563) (lf 11611234469)) (node (lf 1499191) (lf 999917328870719638) (lf 141304224653533) (lf 1499191))))) (node (node (node (node (lf 1335443) (lf 105015777091751) (lf 8120901719) (lf 139104060407996)) (node (lf 119309428007061) (lf 855787295844221098) (lf 15504007331) (lf 1376296)) (node (lf 125905692565667) (lf 9371806279240076607646) (lf 1941613) (lf 1884262)) (node (lf 12684992677) (lf 5436448837) (lf 811091) (lf 12684992677))) (node (node (lf 13825851550) (lf 31339772715033) (lf 122610245066907) (lf 141304359002361)) (node (lf 981871590655615122) (lf 103916399665325) (lf 1062977070777794724) (lf 136351522422836)) (node (lf 100616656707747) (lf 9445602264933327044768) (lf 139104127590573) (lf 139653681234026)) (node (lf 35737416622121) (lf 14027448519) (lf 7852564533) (lf 35737416622121))) (node (node (lf 99516339626131) (lf 136901614297269) (lf 121510666272924) (lf 3195149)) (node (lf 10805829783) (lf 9298010295745849426076) (lf 66527500755045) (lf 119859250413626)) (node (lf 3837174991453258285064) (lf 125358017388738) (lf 131407411994799) (lf 3837174991453258285064)) (node (lf 3691405331) (lf 745555) (lf 4464643554372395663416) (lf 3691405331))) (node (node (lf 118209782161559) (lf 7084382990303170461848) (lf 1004422578034032798) (lf 105563317338136)) (node (lf 105563922071704) (lf 106115691372703) (lf 16712016101) (lf 139650862661696)) (node (lf 129205167038635) (lf 126458200121538) (lf 17248886993) (lf 129205167038635)) (node (lf 103916265447603) (lf 119311441748167) (lf 8523833451) (lf 103916265447603)))) (node (node (node (lf 2751668233) (lf 855785096552530070) (lf 8120901657) (lf 572024230805094462)) (node (lf 7969822190145161576584) (lf 855786745484361882) (lf 4280131071041755430980) (lf 136350717116456)) (node (lf 125906229469349) (lf 106115691389105) (lf 16980484331) (lf 2080894)) (node (lf 7449468971) (lf 15906480331) (lf 1859795) (lf 7449468971))) (node (node (lf 14161191059) (lf 35737953542169) (lf 999920078253867162) (lf 141304358969537)) (node (lf 12684861595) (lf 139100906021021) (lf 4353900032388126785574) (lf 105565330604086)) (node (lf 127005875314855) (lf 13624713411) (lf 69826438291535) (lf 127005875314855)) (node (lf 11879702697) (lf 14966972619) (lf 8121147479) (lf 11879702697))) (node (node (lf 98966516703378) (lf 101717107875993) (lf 69825364451415) (lf 3326223)) (node (lf 12819095707) (lf 69823350956091) (lf 66527500754985) (lf 128655343566906)) (node (lf 128105521160359) (lf 1630279) (lf 140203773452463) (lf 128105521160359)) (node (lf 12148170899) (lf 14430134419) (lf 141303956185273) (lf 12148170899))) (node (node (lf 118209782210711) (lf 4501284810151336230954) (lf 6913040483) (lf 125354526933016)) (node (lf 11476983971) (lf 105015911309487) (lf 1117020816129425576) (lf 126458199326806)) (node (lf 129205167022243) (lf 468422745127419912) (lf 1153052362330144944) (lf 129205167022243)) (node (lf 103916265447573) (lf 119311441649815) (lf 8255266875) (lf 103916265447573)))) (node (node (node (lf 1417373) (lf 1515577) (lf 14564376728) (lf 141304358887615)) (node (lf 102814874558611) (lf 33539064504365) (lf 128108474425541) (lf 102266661453876)) (node (lf 1026919682362613922) (lf 106115557171377) (lf 139104127639757) (lf 138553766936676)) (node (lf 16040468655) (lf 14832738501) (lf 8389599349) (lf 16040468655))) (node (node (lf 12013756563) (lf 66524279119897) (lf 1810525) (lf 17249050817)) (node (lf 14832378013) (lf 139101174472877) (lf 128108608413863) (lf 125356540198966)) (node (lf 127005875364007) (lf 15235342531) (lf 16040943823) (lf 127005875364007)) (node (lf 12953460909) (lf 16040845519) (lf 8523800631) (lf 12953460909))) (node (node (lf 47832447000599) (lf 106115288703129) (lf 122610245099727) (lf 3342673)) (node (lf 14966841503) (lf 69823216705583) (lf 7047258153) (lf 117660629778496)) (node (lf 8560118005452542083208) (lf 6912925767) (lf 16040960209) (lf 8560118005452542083208)) (node (lf 12550824099) (lf 522468140216107076) (lf 140754200363192) (lf 12550824099))) (node (node (lf 963870386419859607) (lf 105016045559963) (lf 6913024067) (lf 138548666662936)) (node (lf 15235113123) (lf 140200551866527) (lf 130307900334251) (lf 139652339056726)) (node (lf 1053944578930204834) (lf 129206375243971) (lf 1153051262549885104) (lf 1053944578930204834)) (node (lf 828761849185206420) (lf 999917878962176150) (lf 563017031416119356) (lf 828761849185206420)))) (node (node (node (lf 148439304618014) (lf 66524279136309) (lf 52233044189211) (lf 140754603065534)) (node (lf 120407194820755) (lf 106115557187765) (lf 1062977070778040516) (lf 1474612)) (node (lf 56627600613411) (lf 7121298999747529801888) (lf 15906676909) (lf 138553901154406)) (node (lf 12819226791) (lf 5436465223) (lf 8389566565) (lf 12819226791))) (node (node (lf 1677893651) (lf 66524279021593) (lf 8389369885) (lf 3219847)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 138550679928886)) (node (lf 1035927981531660455) (lf 1613893) (lf 16040911023) (lf 1035927981531660455)) (node (lf 3691421747) (lf 14027448525) (lf 2039929) (lf 3691421747))) (node (node (lf 100615582834835) (lf 136901614280857) (lf 140202699612319) (lf 92369177608216)) (node (lf 106113677893785) (lf 106115691405487) (lf 128108608659625) (lf 126456722931776)) (node (lf 102816082665643) (lf 127008023044291) (lf 15906709713) (lf 102816082665643)) (node (lf 4279914871868140961828) (lf 4353854988144777773126) (lf 8523849851) (lf 4279914871868140961828))) (node (node (lf 119307280507029) (lf 105015911276715) (lf 15369789635) (lf 102265856147496)) (node (lf 55528357437477) (lf 9371810785588751548590) (lf 1071986469458690218) (lf 128657491050586)) (node (lf 12684992683) (lf 129207314800843) (lf 974947) (lf 12684992683)) (node (lf 4353710855362368127014) (lf 1777753) (lf 139104127525053) (lf 4353710855362368127014))))) (node (node (node (node (lf 1597587) (lf 105015642841239) (lf 66526426882073) (lf 1153060608667254972)) (node (lf 6789122479188201341064) (lf 855787295844221082) (lf 15772442819) (lf 125355600674856)) (node (lf 125906229436579) (lf 1581121) (lf 68726792478821) (lf 1917034)) (node (lf 15906218149) (lf 14027432139) (lf 811059) (lf 15906218149))) (node (node (lf 1543675923) (lf 66524279136297) (lf 122610245001371) (lf 17249067261)) (node (lf 981886983952629915) (lf 103916399665309) (lf 61029808365607) (lf 138550545711156)) (node (lf 127004935774371) (lf 9445602263833815416992) (lf 9298226494919463764140) (lf 138555109113976)) (node (lf 1369129474381430828) (lf 14966989007) (lf 958517) (lf 1369129474381430828))) (node (node (lf 99516339658901) (lf 106115288719529) (lf 138553297944732) (lf 3162383)) (node (lf 12819112095) (lf 9298023808193998979228) (lf 7047274597) (lf 1523770)) (node (lf 3837174995301750325256) (lf 15302435010) (lf 140203773485263) (lf 3837174995301750325256)) (node (lf 12282405043) (lf 6107619411) (lf 545000433077911608) (lf 12282405043))) (node (node (lf 100615985488019) (lf 9150449853405433594024) (lf 1144036915530088606) (lf 117657945423896)) (node (lf 11208532131) (lf 140200686117047) (lf 15638241449) (lf 119861129461846)) (node (lf 102816082649251) (lf 468422745127436356) (lf 17248886961) (lf 102816082649251)) (node (lf 101716973740197) (lf 119311441748119) (lf 8523833435) (lf 101716973740197)))) (node (node (node (lf 1245321) (lf 828762948696850582) (lf 8120901657) (lf 572024230804963390)) (node (lf 7969822190145161560200) (lf 1548349) (lf 4280131071041755430948) (lf 138549740404776)) (node (lf 125906229502117) (lf 141300197744825) (lf 15906726093) (lf 126459138850916)) (node (lf 11879702699) (lf 14027432133) (lf 1859763) (lf 11879702699))) (node (node (lf 10403111059) (lf 66524816023605) (lf 999920078253801626) (lf 17249067201)) (node (lf 14832345243) (lf 106115557138605) (lf 4353927054535982366758) (lf 117659958689846)) (node (lf 100617059360931) (lf 15235326147) (lf 69826438291503) (lf 100617059360931)) (node (lf 12953460911) (lf 16040714443) (lf 8121147447) (lf 12953460911))) (node (node (lf 98966516727957) (lf 136901614297257) (lf 69825364451407) (lf 3211543)) (node (lf 14966579355) (lf 69823350956087) (lf 7047274537) (lf 136351925076026)) (node (lf 101716705222821) (lf 6912794691) (lf 9372022478413690945710) (lf 101716705222821)) (node (lf 12550856883) (lf 14698569923) (lf 141303956054201) (lf 12550856883))) (node (node (lf 819742003801809042) (lf 4501284810151336230938) (lf 7181475939) (lf 126454038577176)) (node (lf 12013854883) (lf 105015911309471) (lf 1925227) (lf 128657222615126)) (node (lf 837765199746654370) (lf 120410416455883) (lf 1071986469257216176) (lf 837765199746654370)) (node (lf 103915996881045) (lf 122609976631447) (lf 8255135803) (lf 103915996881045)))) (node (node (node (lf 1679517) (lf 35737953558581) (lf 16644776088) (lf 141304358756543)) (node (lf 120407060603027) (lf 33539064504349) (lf 128108474425509) (lf 105565196386356)) (node (lf 1026919682631049378) (lf 106115557171361) (lf 139104127639725) (lf 139653278580836)) (node (lf 11745452199) (lf 15906480325) (lf 8121131109) (lf 11745452199))) (node (node (lf 14161240211) (lf 35737953443865) (lf 6241869901) (lf 17249018049)) (node (lf 12684861589) (lf 139101174472861) (lf 131407143297191) (lf 126456051843126)) (node (lf 819750800968704162) (lf 14161633475) (lf 16040943791) (lf 819750800968704162)) (node (lf 12953460905) (lf 8781650092566125297862) (lf 7986798679) (lf 12953460905))) (node (node (lf 47832447049751) (lf 136902151184565) (lf 140202699612375) (lf 3252619)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 8121032745) (lf 119859653066816)) (node (lf 8560118009301034123400) (lf 56630687948871) (lf 17248936169) (lf 8560118009301034123400)) (node (lf 12550824083) (lf 522468140216107028) (lf 140754200232120) (lf 12550824083))) (node (node (lf 963870386419851410) (lf 103916399648939) (lf 6913024035) (lf 139648178307096)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 131407411765419) (lf 1785946)) (node (lf 1053944579064422562) (lf 129207314784459) (lf 974965) (lf 1053944579064422562)) (node (lf 846776247694688404) (lf 972895731106496662) (lf 563017031415988284) (lf 846776247694688404)))) (node (node (node (lf 1433759) (lf 35737953558569) (lf 122610379350227) (lf 140754602934462)) (node (lf 120409073901723) (lf 106115557187757) (lf 1062977070778040484) (lf 125356405981236)) (node (lf 30239724216359) (lf 9445602264933595545776) (lf 16980484301) (lf 139653412798566)) (node (lf 16040452263) (lf 6375989319) (lf 1024117) (lf 16040452263))) (node (node (lf 3556941843) (lf 106115288719541) (lf 139103053766861) (lf 3227907)) (node (lf 6375596059) (lf 9298023808194401697964) (lf 1071984270166769830) (lf 139650191573046)) (node (lf 1035927981531652258) (lf 827461) (lf 17114718415) (lf 1035927981531652258)) (node (lf 3959857203) (lf 14027440332) (lf 545000433883349080) (lf 3959857203))) (node (node (lf 118207768879251) (lf 136902151184553) (lf 140202699579599) (lf 98966247473176)) (node (lf 88521290514584) (lf 106115691405471) (lf 16712016103) (lf 128655746220096)) (node (lf 129204361732267) (lf 127008023109831) (lf 15906709681) (lf 129204361732267)) (node (lf 4279914871868140961812) (lf 4353854988144777773078) (lf 8389615723) (lf 4279914871868140961812))) (node (node (lf 119307817394327) (lf 105015911276699) (lf 15369789603) (lf 105564391079976)) (node (lf 55528894308389) (lf 9371810785588751548574) (lf 1071986469458493610) (lf 138553095848026)) (node (lf 15906218155) (lf 129207314768067) (lf 974931) (lf 15906218155)) (node (lf 4353710855362368126998) (lf 729175) (lf 140754468831452) (lf 4353710855362368126998))))) (node (node (node (node (lf 1597603) (lf 105015642742935) (lf 991321) (lf 2089087)) (node (lf 7969714099905612644488) (lf 855787295844155546) (lf 15772442787) (lf 126455112319016)) (node (lf 99517413531813) (lf 106115691421873) (lf 68726792429613) (lf 2031736)) (node (lf 15906349229) (lf 13758980293) (lf 679987) (lf 15906349229))) (node (node (lf 10134659219) (lf 66524279136281) (lf 999920078253867210) (lf 141304359002305)) (node (lf 10805813403) (lf 139100906021045) (lf 4353927054535982596166) (lf 139650057355316)) (node (lf 100617059377319) (lf 1597507) (lf 1957999) (lf 139654620758136)) (node (lf 11879702701) (lf 16040730831) (lf 8523817079) (lf 11879702701))) (node (node (lf 85772108734610) (lf 106115288719513) (lf 138553297830044) (lf 3211535)) (node (lf 14966595743) (lf 1564735) (lf 57731273498665) (lf 125356808634426)) (node (lf 97318121824421) (lf 125358017388738) (lf 140203773485231) (lf 97318121824421)) (node (lf 12550840499) (lf 14698602707) (lf 544999333566283832) (lf 12550840499))) (node (node (lf 118208171532435) (lf 9150449853405433495704) (lf 1144036915261587614) (lf 119856968712216)) (node (lf 11476967587) (lf 140200686117039) (lf 136904835899561) (lf 1753174)) (node (lf 129204361715875) (lf 468422744456331272) (lf 15638077617) (lf 129204361715875)) (node (lf 103915996995749) (lf 122610110881991) (lf 8523833403) (lf 103915996995749)))) (node (node (node (lf 1376393) (lf 855785096552431766) (lf 136903762043033) (lf 4686022498755334094910)) (node (lf 102815008792731) (lf 35738222026805) (lf 4280113054993776934948) (lf 139649252048936)) (node (lf 810742502202319010) (lf 106115691323553) (lf 15906726061) (lf 128658162139236)) (node (lf 11879702695) (lf 14832771277) (lf 1728691) (lf 11879702695))) (node (node (lf 12013723795) (lf 31339638497305) (lf 990912328639266970) (lf 17249050873)) (node (lf 10805813397) (lf 106115557138589) (lf 4353927053985891008550) (lf 119858981978166)) (node (lf 127005338427555) (lf 13624729795) (lf 16040943847) (lf 127005338427555)) (node (lf 106114751766697) (lf 14966972615) (lf 8523800679) (lf 106114751766697))) (node (node (lf 1237015) (lf 136901614297241) (lf 69825364451359) (lf 3178801)) (node (lf 12819095703) (lf 69823350956063) (lf 8121032805) (lf 138550948364346)) (node (lf 128105521160357) (lf 5839118407) (lf 16040960233) (lf 128105521160357)) (node (lf 12282388643) (lf 14698569875) (lf 136904835801273) (lf 12282388643))) (node (node (lf 963857191877664914) (lf 4501284809600976371738) (lf 6778806339) (lf 128653061865496)) (node (lf 15235080355) (lf 140200551866551) (lf 131407546245323) (lf 136353804124246)) (node (lf 1053937981860438178) (lf 129206509478091) (lf 1153052362329948336) (lf 1053937981860438178)) (node (lf 846777897163571364) (lf 122609976533143) (lf 2072701) (lf 846777897163571364)))) (node (node (node (lf 1679533) (lf 31339772813353) (lf 1794139) (lf 140203773386943)) (node (lf 120409073885339) (lf 68723570860085) (lf 130307766132933) (lf 117659824472116)) (node (lf 1368103) (lf 141300197728441) (lf 16980484325) (lf 128658296356966)) (node (lf 12819226795) (lf 15906611405) (lf 991349) (lf 12819226795))) (node (node (lf 7748434236364146507923) (lf 66524816023593) (lf 8389369947) (lf 1157564759124410560)) (node (lf 14832345237) (lf 139100905971885) (lf 1071984270166999238) (lf 128655075131446)) (node (lf 1035923583082487970) (lf 15235375299) (lf 17114718439) (lf 1035923583082487970)) (node (lf 864788446912544936) (lf 1712209) (lf 7986798647) (lf 864788446912544936))) (node (node (lf 10256632915856673923090) (lf 101716973658265) (lf 122610245099679) (lf 3187075)) (node (lf 88521357631641) (lf 69823216672799) (lf 15638257893) (lf 1572928)) (node (lf 8560118009301034107016) (lf 118211393151171) (lf 16040927409) (lf 8560118009301034107016)) (node (lf 6863008549520194945170) (lf 522465940790083604) (lf 136904768684216) (lf 6863008549520194945170))) (node (node (lf 1253401) (lf 103916399648923) (lf 15504023779) (lf 98967321215016)) (node (lf 1351717) (lf 140200551833759) (lf 129207851638955) (lf 125358956118106)) (node (lf 11879686315) (lf 120410416439491) (lf 1007733) (lf 11879686315)) (node (lf 846777897163456660) (lf 999917878962077846) (lf 4612235521360850026556) (lf 846777897163456660)))) (node (node (node (lf 1695903) (lf 35737953558553) (lf 122610379350219) (lf 1153061708313116862)) (node (lf 120409073868947) (lf 106115557187741) (lf 1044961022799544484) (lf 126455917625396)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 16980484269) (lf 136355146301546)) (node (lf 16040583343) (lf 7449862223) (lf 8389566517) (lf 16040583343))) (node (node (lf 3556974613) (lf 101717107974313) (lf 139103053766813) (lf 3350935)) (node (lf 6375596055) (lf 9298023808194401697948) (lf 1071983720075411622) (lf 105565599039546)) (node (lf 1384489) (lf 125907840311491) (lf 17114718383) (lf 1384489)) (node (lf 3959873587) (lf 1728595) (lf 545000433883349048) (lf 3959873587))) (node (node (lf 100615985504407) (lf 136902151184537) (lf 140202699579551) (lf 100065759117336)) (node (lf 105563922088092) (lf 140200686117051) (lf 15638257833) (lf 136352327729216)) (node (lf 102815948431523) (lf 117661570228418) (lf 17248919761) (lf 102815948431523)) (node (lf 4279896855820162596884) (lf 4353827965996922093590) (lf 8389615707) (lf 4279896855820162596884))) (node (node (lf 119309428007063) (lf 105015911211163) (lf 15772475619) (lf 117659019165736)) (node (lf 99517145063587) (lf 9371810785588751483038) (lf 1062978719843958954) (lf 139652607492186)) (node (lf 12685025453) (lf 981897982156300482) (lf 974899) (lf 12685025453)) (node (lf 4353710855362368028694) (lf 8120901719) (lf 140754468831420) (lf 4353710855362368028694))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c2fe47bf849217523dec4d90ba11eee28885fe8f7309543dbc6350ba51ed60e2824304191ece2cc85c28f6306f414b81da8f5f0e4c00c47ad8b420cf424747ab88d612323d4c5e9078616223ccc3890f311e9e24f849d072a146c00c47a5893e12741ca83408f470ec42bb47a182d614023cec52f0a011e4e2d3860a8aef067c01145158c521862278c4f10e0a177438485e30e1615dc28a879d0f2615dc27887050bc61c2c2ee87090bd21bd415582a900321e84216836d0f0e18823d0c4f10e0a1e743c985e30e1609cc310479f82ca0a2a3cec4f10e0a177438485e30e1617a437a87930f160bc43c8479389e21c142f1870b0bd21bd43c9853f0f151e6e09084a88f2715dc27887050bc61c2c2ee87090bd21bd43c986130f0e0eb421682730c011e661c585fc8f2f163c13b842a8f2713c438285e30e16177438485818c4a18722bbc4f10e0a178c38585dd0e1217a437a843d087e006415485770f0e1e4c2c0861c8f271e2c210878d82b60a1a3c3c2f305e2008a2c0c4f10e0a177438485e30c4a1c2a2bbc78d03aa074c004858f0b1a13c438285e90dea177438484330bc61c2c2c0857708b20ddc218827d0c4218741d8862306720cec3c3478d89e21c142ee87090bd21bd421e843f00320aa42f1870b0f1a0a0c0be87728f1b13c438285e90dea178c38582f305e2008c3c5878c8f1f120c2c8478d8bba1c242f1870b0ecf1894323c53d0c3113d6323800089e313c427a870a8ec70bcc22f862089e31e3438484f10ec605a40b581630bca1d9c37a837d06f60dd43bb80090046006404f81d5087e1e3a27ac78d0e121d8c27884f502d21e4c179802307561e5631286188f271d8c278878d0e1213d43c8c6250c351e36278876302d205ac0b185db0bbe1c2c37a837d06f60dd43bb8009004600643c6809f03aa0bcc05c82848f1f0a14069842a8f1b13c43b1816902d6176c2ef870b0dea0df43c580090c87027c21544f18ec605ac278858b0eee1bd42ef87090c861e3a3c2c05303f91e0e09081fa8f03014c1ee46438ec605ac27887770f1913c63b1816902c613c4321870b0bb6179438486f5013a027c04b80230ebe144c00c84f9087a0ecc213464389e21d8c0b481630f021c242ef86f5013a027c04b878b0c861d7c00c8427072e13e23c0c4f10ec609fc3c244f18f221d8c3c1878108621bd42f2870b0bbe1c2427887930bf218623c9c7830f0210c437a85e50e16177c3b987088f231e04218878d8dea1794298870a8f0f0f4c1fd83f10e5d13c63c3860309e218823c3c27b0c0613cc2c847818ec6058c0b581690f021bd42ef87090f06179438587870f1a1e3e28584f88f1b13c430885fe8f0f163427985ff0c2a0a123c0c42f0f161c2c2ed87090f0210fc00c47838ec605a40b582790f061c2c3c387090bbe1bd43bb84310f17116c3c4c45900451e1e3c1870b0ec609c43c2c6250a62186a3a0c7410e0d1e0e3b1827902d6058c2ed85e50e121bd415580190f0310f43bdc42f0eef0f3c3b2c3cd00111d8e3b187650b16163414487770ef61c2c2ed85e50e121bd415582a9085e1df621e80188ef71ddc3b187650b1a0a24145858b05e60bc4321802309fa1dfc38485df0dea116421847778ec61d942c6828905161d9c38582f305e2008c1b7837b0ef51d963b187650e161e0432185010efa0a2414381d303aa1ddc004477d8eca1c2c3c086430a0213ec3b1877f0efa1c242ef86f506f6008c178877505151e063b2870b0ec60bcc143828b0b1e074c0ea80090efa13fc3bf87090bbe1bd422d84308eff0aac289477d86fa0dcc3bdc6f50bbe1c243bcc2ab055200623b2c7630bb6179438486f50eca0df43b382890eeb074c3b5c1d500111d9e2ed870905561daa3b2c4ff0a260aac21f82890b1e10ba3b1c76501561d8c04e809f0ebe1dbc321870b0bb61dac38485130ecd1dbe27d8501030e0e2c00c47638eca02ac37a876f0bbe1d8a3b2c765013e024c37a85e50bbe1c2c38485130ee718942ff47658ebe1de404e80970eca00240e982830ee613ec280851306f61c2401185db0ee91de63bc80a3015a1bd42ef87090a16180a3bcc6f50bbe1c242f2870b0ebe023c28987708ecb027404b876106fa144c28087090bb61d923bbc37d06f21bd401185e50eeb0bc438547738196067c0118545075a1c2c3b385db0bca1c2437a80970a251dbe37a85df0e121d9c05582a900320e243b747718a6213ea3b7c6f50bbe1c242f2870b0edb18942fe476b8bb6179438486f505521da61ba80188ecf13fc27e8485090e002404f80990dea17943b2c70b0c87151c2a280228c77004431d86428ec7144c3844761890a0df427f475f890a121c004475d8c461862328c6510c891d6e28f80188ca3195c32845158c4a1802289c5150a2600623acc37b08b2109a3abc1c705360a123a1c58d0e851d562d982d10c151d4e2da84a68ea30ddc19c4647803618e432c86468e9f191c00d474d844216fa2e3c1bf0b111716196832b09f115d62e385750b891d2e1e48749879600223a3c12509751d1603183f48e8704ac25d47418e5e1cfe2cb85c08e6f1cdc399473d845a1aaa39bc7350e6e042c39dc6ab0e7308dc33c47378e6a0894110810b0cf91cd610981ef0e671cc4355822d0d211cc610d82210d291cbe383872d87fe1b9a395c5970b79) (q (ReplayFast.packedGroup 6 0x25644a986579282195c4aa49538b4a1b1c36c828f037a255a3d4c95b0a7e14f429886290f52254c22a83c7087a187401180cb019e10c41fc8965865e0e024a9c7a90172254c00b844292a71ea405c895b0a7e14f40ec82bb12a6258e22f802292bf138c25149538c5214f429f861d12970ba40114939842e236a3d4c62912b614f429f89470bde16ec3b681870a2e147449c895312961ea24a9c455078e10ac4a6c0ab0031251e0de81bb12991ea6298853712a6251c38686f70f521c3a4a3c537128e1c0a4a9c5370d66251c35a45538aa6254a4adc6290c32186c22e845f12a2256c2e985d1081e257c12682f9032225862b585710a3a0ef24afc1d912ba098a4adc6290c36186422e845f12a2115426e84e309d2156c4ad895d85ea008a4adc28d05f206442b7850b0b4a255c4acc1bd03761aa24abc9570e1a1c3c35986f70f5316dc23887a892af255446d8229042e1aaa4aac67912821a1c34086890b6e1ea22adc55b12a70ef41c785fc92a30b9c011494f871e15ba4a6c94d1293008c3c38948929b1aa44a5c02305ee252622f861c928f1db428185370a6225042d284c51131251606783f8922324441fc4943800a001c4874335885610b419a8380928311ac23687168cb316e432c465781fa1232322c6570c8924fe1958380927702d440b4939927624f449f85a3127124fe300876d0b4220d434e493d8b421c4a49dc6250c521c9249cc7130c4a1db430088170572169434e493787fe1caa49ac5950b79076e0de81da9267013c1ef49318c521742492c5dd124924be29784b6925b0a042c8492b8b422262494c1cd0b21249e12d84128eab179c3aa49258a0a17c2491c6350ffd248627b8430923f176c475491d8bc6182a48dc4f70515246601980a0922f11dc47c49158a821862489c6250fa924461b08005000e0ccc487c1d70b21235e1e288d6921b149c305490b881a15d2484c2050b21241e0e38590920b072c2c8490388ee042c26d849e92030b2c30548ff8b42232a1e8c003000e0f42324c6490035183e163860e91fb135c24d48fb8a2e1dca47cc1c50b2123de294860891eb0b4430648f38c4e21a245dc005013e22ea478c5310c4112c624d84b1067122962f088a48ff708843fd47eb8bc21faa477c4050fdd23b60e3828491d70a642cf85f491d3093c04548e7839e1642472c471094d238e2d180fd0f55238607e848e908b103c42248df807e077a46ec1bb0b11236e2d088d981fa076a46bc46b0b11235623f84f89143165c20588a091a70214209489f8b6a227a468c003000a1222467c5b50782227a3c0c5b90f01233601c88c091970cf41e948c98a0a1232463c3c107a52316126820c918709642e948c187820f5245fc3c10b1122f609884be91770e0421848b986a622de29484a6915b166c45648b58b2a16a426185bc916714a425448ad8bba22b2458c449084d22be16481fc915b14142f948ab89ba18bc2e948a98c5e17f232cc5eb0b8d18e632c86388c830d2c1ef40118c820042453c28d0be9229614b85f4914700fc1ea48a18472170244fc35307b5227601f81dc9137141444cc33d09151fa61e387e8912f11b41a3c50509150afe1958387068d0af615f8013057922561228893825605523e8c2b50fa122461c8838d0935223e29d812f09712236122820891171e641bf48898c32187417487a290b70d7442d488787260d02441c3c906b6220c25b83f90a7614e4442c06b0045220e003835b110312dc43fc4bb0a7604d243ec53b0ae121ee269871490eb21c4290852310e921e623b849e90ef21c428f851d10eb1df400c8873856a1802438c5fd0bfe0acc3be486f898a134c343477d887e1df2436c3ad074215c2435c2e70a7e187a434c2e50c39219e15881f090cb165c3f74819880620623adc0b3072e1d6a431c5e510852186091820c90bf16a426485bc90bb179c306485b8a7212da42cc5270c11215e08b81fa90ab060c00c4853859a182a428c25b0ba5213e23f84b6909b103c2eb484b859a07ea424c5310a29210e2d98842908f138c2e9484584b61752421c2cd0c19210608584e5093920fe28f883d856e17fa41ac2b9056e20d241dc353094d20e623c85908ff308cc3fc48378b4e170241ac51d003120ce0e3829b03dd20c612881b50635192e2d685c08c7f006c31f864a8f63167c3d8482f8b1a13ea416c09f086120ae1948360903716bc40d48298486175a413c2a70c05209604f828a9047146400c4821899616fa40fc2b10c0120762d3860c903714ac30448198b5616f240bc51d0eb51f7617287dc902b11ac253481388d612aa3f8c2d90fe1204609584b8901f07341778284901b0ec42b8480b88ba20262a48618900f04ac3e747d38c361f4c30e48058336008a401c4dd0ba1200612185d48fff09542ea47fd837e07ea3fdc5ad0fe90e7e306839f0c151fe62cc85c08fef073415082848feb164c2e047f3854e0a123f8c1cd04151fbe2d585c08fdb0714121820a8fd70a442fa47e988a60dec21847e78a4600623f2c5370c351f8e1ad83f88fc30b7c3ab47df88920fca3eec1c5047a082a3edc45707f11f661be84308faf09740da81548fab14dc30c47d388be14fc01147d1856600623e7c1c5047e08323e6c2590bad1f2e08581508f9316340f747c788aa0fe23e2c2490ba51f0e2d281de8f83) (ReplayFast.packedGroup 6 0x280612f85d4932723d435843398786274c373870b0e12236436b83db07ba23d41a5804f0d620924105858d0b1e073c0e8800906721f443008993063d0ce63cc8339072a0e4c2fe48378c3a20da4ffc7030a821c1241bc70b0e5e1c1c41b89fd8d0608c434d49fb93f608dc116867693f719f4118869493f327e411282310d2127e633b821b0cf127de11885c091b30a3c46c49f58bce179436149d38e161bd422586e692cf259c4e9415d82ba13f24f9c00906660fd23b7c16b0edd27c64f886790476197a4f8c227044a196a4f7c6b70a0a1aca4f6c5bd0b4e16b435e49eb818e03724f4c199033a03d24f3c12f097d27960b5864509f5278e32284f893c300841d58501135a05b24efc5e10bba1b2a4b0c9610b7901ce068807293bb177c2ee86fa916711c42d788b293b7274c4b388f50b5e1ad24ecc2cb05a21aaa4b3c60d11ea259a4e8c9d113af1c8c282871493ab033405049d18e46274438a434792820d1a4e9c6bf10861aa24e8c46d091523d62d988f4939f007423349cd890e11960e4859088c3119400f8460939715542ac84f8939317842ed86d0938f0344037440d8e0e10343344405880a1c1a4e2c0d100e9270e24084b6938307c40fb81c9022126fe4df8679043e196a4dfc235043a197a202c6e7080a19a24dec069041526ee2ef85e10d8526e60bb84fa936f005405049b58d72002407582089353039c4d449b381fa1ec24d8c1f303e2060c08848d9837a08a446c49af86fa0ce24d6c4f902fa14024d5c5b70f5526a60bc810e8f5706fc164821d0f0503ee07d87aa8aa716842a948838902220a3fbc3fd119d19562c989a88c7b0b643fb40018caa18f400047a1890e1e822a9c4c50aa512c624084b091770f3c45d48778c6621da4d4c5a70b7d24ae0e7892a8f53091c3d448a58b3e22923f9c1c70fe5238e26388e290d718b4435488f8906223a3cec47f0f3925fe0bc897e934f18c44c149a584aa20ca4b5c25112d524fe1c3893e8c8307fc0fe81170b0e190425e49a3839a25a24d0c0b9088e267e00b82c4933b0d7425f499b8a1617fa3adc75b064926661bd84f8874f15ac1d38572932f0dec1da499584ba18d44b749938166110a4c8c25d12dd263e06682848eb717fc3ad86008c8b143428780188037191400d498d82fa05ba4c5c393094123961a988e4872315ac1c8857092e709744b9498989ce175a4c3c5db0be518e631c8000905f20bc141498582d20a0a4c1c2a10bfd260601480a9009525fe073811492fb03b4075828292f70a1c0e9816e8ca3194400d497988aa18824bbc3c70b21030606080a701b925d639785bc92e718d44b8c4e90ba525be27385d292db0de419c496b821620ca3b7c28b050602ac3b748238a36208a4b4c12b0411259e16586aa92cb25942d985b90de5259635685b10d7925862d585ad0d59254e38e85b10dd524ae098821085fb109c0c380ab0f32006217dc2fd003a0bea03cc07900161a0a488c35f07460ec42b64317862e0c241044899802a005c15d482b81a60bfa3e9c1f303de02d402347a985c6017c105455b87220ef22a9c46b11310fde23884a8840706fc16481fa83cf13a446141e392a618a43e989530c52078c29f819112c213a40f181910a7e18a44a989610ab615bc285850309820bd41738787058e259c0f389411255079e27186d90d661c343638685037e087441541e392a61e1c163820312ce18a4011845f05d20bdc06786190aa6078c1e4836107ee103c0f389650f52138c36c86b30e1a1b1c33589110d091ea64b386290406259409d858f0b16254c011845f1092174c10982630f52145c28f86b30e1a19ac34281710e96048400584cd01ea03dc0a149658b1613a42e982590d3a1d2c28b81010939079e314820303ce13a42e982590d3525562d083d283cf254c011845f12ce033c0f183c906c20fdc20783fb05ee0ba40f34911846a228e0df882b8b6e1e0a0f3c62912a6008c22f861903ce0efc47f47a98ee615cc15b81b683cf18a4219876d0c02153c2e9883504c5078e314845f0c32149c067884905ee254c3c387a912ce24441f983f907f6103c1a5882b06c20ccc2c889650ee6079c0f1895f0ba6130427488a30bfa10cc4a0896912d6255433c496b92d60cf4005836692d7255432f49698df20f0c47f49658a4e140c28b854f0ba60964451894110de24aa4aac5b7094d228e359870d0e1e1a142db8471099a129a3d4c9530c5211541e3861d0c32212429f80230196033c215843107f210f44b2420392ce254c31481d9040611541e3861d0c321e1c29f802305ee033c488420392a618a43e989670406254c314878712aa1ea41fd840f0c021dcc21985170dee169433583c31145259e4a986290a6e244c40184dd0c36117c1f38947900a12f2101c9530c52080c4a486578a7e0bc430d42038b46254c31489550f52080c1fd86010ee613a421983970ba60ef41268657128d254e22e8766928f0764011845f0c3a033c48883bf1195195e0d5853f0ae1080e4aa86290f521dcc28b850b0a06195c29b891309ba186c1f385d3096e12f4241819b040604d232bc5a510de254c4ad861d0ece251c011886f05ee195a4a9c53f12a6186a4adc45f12af117401149558c521ea43b985170a16140c40185d1098213a42a786190c36115422e845f0046254e2d282e705ea))) (q (ReplayFast.packedGroup 6 0x2ab626f8810955713442ba458589a61612554c43311d523662d188d8954f01ac10847c3863e159418d458581fa1f0c2c287ac954b0b1c1054aa3899e15d2550c6290ba52a7e2138a9d876613e254dc54508b2188254cc20707f12a5e14b85f2952b18842aa861c9527091c03187f08fdf0ffc3f74a918b5e1ec2547c19b026d2a3631682e50c352a2e1cd83b88c8316e43204a898c5e200a543c3c3086e0f52542c4df097122be10a88ae950705a42804a8182d20bc4145445182de0a221a7c451069e0f6a44ec2990b3e227253fc4e904c507f601f87c280a316cc16b805103f929f627284a294f718b430c4a7985420a0a0d4c1290352068253bc12705c2083a53ac16909f524062f3890094e7034c06682868c9708843254a71836a055a451c36107f1088e11188a28fbf16cc3ef47c381fa1f0a537c1210b6e12a2536c2610ba9077601f85a503b9030e04680890186037a535c2df0c561872534c4c508d61d4e1a9875294cf09243db4a6587821e023c2c21f0b721e12531c0c701bd149600a80130a4929862da8a60856f0adc15c80188f5f17fc2fe82b705721eba42ac5ff0bfa127405c885494c30d4c255c4cd0955297e142817b051529764768289032e263252dc10b09392966177828294af13c42f686c494ab1784529c4f10d8924be23f892e94a3090c1044a4f8b4a0a5c0ee483384a620ca526c45d0a921882525c0c900d929262408483001127de31a89f6889b113440d463b846218ea523c52f0971056607e833d02b120de02788368ff306cc2b7440b88161fe2522c22b11391f9e29087e6916f11c445b47b18f621a6a521c4dd0bad262e42e86948f630044385436586a60d9214ac479131611e4250849d0aaa17141a0418b87860f4a008c011052a1a0c31787090c6a1b5c2f382cb0c1608a414b85f30a0623643d8870101ee138c0c54a4189b2175a42ec2cb10b923a6031840f11d128ee4ea842e84db09b42134a178a12126a32ac4a10a0f26a427f443b879e28c21cfc4870b210b4e066803684db0334217401180221a6a07dc50701f509ae0df8a16831728fc24e415988d6131c24740f98866229205ec38507790046385815904d2272416980110c1a06f414b80bd04d90046008860b037a0a5c0c5826a8023195434180f904521b5c10b86b1052e0e7c00d88a50be610e421d80110a0e27dc38040f9873e006c4528439087603e400846558d061c1c11887070d06135432a42d5878e103c51542d382b20b5416882d3059628ec34186b10dae290c117866914021b5c358829704d227244fb8701114a10e421d86e70be6141c008801b0dae1f1426e8a410e05290e36b868313ee26cc3804a4188a2206a51dc6830e0e08c420387f482b3056434d426f88da1a820edc6010bfe148c3be415982b21c2438585e70d0606f413488770dae0b2c147822904de23640ee81db0e0200fc07b86690c16138c5048a3b147f11dc23c87030a521c12137c68310ee1b5c114826f0e0d28f6075816c8fbf07f4306804f0fbd28ee3d28005000e0f344874a3987821bca51bc6e305921af231cc40f0c7128a60e781d1001128861e38a0507f2281e2298022940b0d7401149ff8b061eb2149c6ed140219ba07cc29301f2076a4c9c48702c213ea41bc3c107b91d3e23b84d7093918ee07e81da85fb18042fe82fd085510d6502843d087e20da20dc5130bfd0ce61d5893e82b31a6c0ac82958e0e28a4341426f880e17020acc6f507861a0c384870b0672281c4ff899314421c041378669007e10241e183d5037a077414a844f089a10d420d815884df103c2e885d509b2097c127870303bf1b5c4d586b082b306f40ef81dd01f20a3431d87bb0e9e1c14169815904dd288634180fd13fe06f40ef88d9007e1b5c500866893ff084c11785d5081e19a24c9c9930e02138c51049938d06236436b89ff07f61754124899293ff1c2434188d90dae06f44ff8705140a28d621988ca94670ca41fc4a3183a21642500c40f140128be4fc85be945b08c42df4a2b80c60fca08dc11f023613d2514c23109aa16fa513c49f093606140874a2391220ef250fc06304151d0609088b286730ce43a0870893ef138c3e2474194461cbc3a087270d1e27dc353474194461cbc4e98a07144e287c3a086a10c1a23d430482cb0d22149c29486950d3e145c2b5847714511d0651186830e0e08c43a04a29897212740d98131021d289e26086091452149c47b8a270b7a1c7a514c4c109ae16f438c4a2788f2144427c85fd144b17fc3cc8a1c94471c2c27189d3140e288630688f505961ac43e286d6943f11e428885fd0bfe126c1c98a1d8172110a50dc00701ca1e9250cc3c107b5285e16881fc942b0ec41af4a1388ee136425b464d87460ef219cc46104d20ce231cc24f0ba9015e31c864d00ad284626e85d2941f142c2fe49ff88da162241bc5130fa217fa19cc339058e20dc36289ff0bda1bd24ffc9ff0e5e1a0c38389f70d35282e1fe86e693ff1c0437383c10e121a6c3ae81bd0b1211ac23689fe906f274c41b89d30da227d43064837940e18343854339906e18743628a0b0671283638a85b10dd1282e37385b10e15282612785d28673281c19c869a940f179c2f686fe940b17f430082b50a250ce638086f506721a0a501c1cf026d0ce619c86e707f6100433488d90dae) (q (ReplayFast.packedGroup 6 0x18c2d586e697f315242a5802282932fcc0a48bf104820714106820b17be04cc09882f7001220141ac8bf517f216ec5fb4bf997e22fcc12081c5041a04cc0a481310012082c17b880506b22fd45fc85bb08212fe65f88bf3038a09045ef820b05ee1f74007804501be022a5fac95b07920fe25f9c5a90e0505265f88241038a16a42d5800300b601043ee820d04160bdc5f986eb15da0f2c01b8bf5029207ca5f9c241038a016c106820b17e20bdc40282f5008216ec0958bf317ef003c208808897eb021405380de97e70f2c502845d07f12fc62d3870a97df0bbc3104bed839607240044beb878216c42c44be9872e18c45f48321063a02cc12f801902fa03041434be9872e060400c80ad15820a140c681d30a1605ba5f3c4fd09f203cc0b64be585d2186a5f1c65717a6186a5f0c5fb03e2011440b4bdf825608322b2c5650ab20622156c2af055a00623b4c42b084e025c3b444a58bb60b342d984a50c152f764d68a3c97b709342eb4ae1847e0714570465f97b6198c110865e97b708e411386aa97b317ac2f486c297af0bd45c54bd58c0220d42fe4bd38a7a008a0b3c16700450a7e3968574853b0a7c14e801897a318941554bcf85de2ccc31082110496271a50ac4b9142a12ea5e6c2d90411070633f82370da5046610e81c10232212a5e5c59b0b3e1a725e4c533178f14d4011475f8ebe13e427f81990a66008a5e2cbc50d0a132c3864bc5898613443434bc38e2613443464ab785120a0c0658ab6904316a44104bc18a1613f2464c46d11912efe05580a2977b092c50f4bbb856e17fc0c281f49773116c0114bb78a0a154a5dac10b14b6127c5d9c39515c12ec635881210e052ebe05c82c0975b011412989c092bb186c30c880b01a625725d5c51309f52d4610684bb16a212e25d4c3ad078e10c43e38427174f02b45af4ba5804e01b24c7c0d3131d2e8e26388e188d6168c4704ba18eee177e5d087290bbe1bfa5d0c5db0bca1bf25cfc4ff09f206640b64b9d80e203525ccc4f9173213f25cdc53113c613f430d8b99890e065c0b64ad995b217f25cbc631086912ae09084aa85a716342c580d105a52e561d4832f06fd2e4e003837902dd2e4627084b8971f01a41084b8d86be00140374b8b8a9618825afc0c916bd2e2626b84b8970f025c1444b85826200223a6c5ad0e992e0e17b895c9703069c2b7495185d22542033c06700112dfe0678036876f140c1db856896fb0e8405e4b7b8f621a4a5bcc4d309152dde09984b8902b0d4c294881496eb14a458b4b7387fa227a5b8c24904112dbe2ed860896db0df41af4b6b86a62052348c693037e1a425b4c38907012d9e36380fd0cf519e610a82290cf12d9606782f896c710c421380ad01412d86009844696bf00b40504b5d886e1bd25adc2bf0862109c0568393088d2d66093820896af02d41624b5588ba151430c4b538a8e186a5a8c0cf0f452d3e0ce8022969b04fc5a641fd845e07f2008c1d900212d2e2d78b4a868f13b41a348b78b5e22da4dec1d11379111605480188883110400a8444969b181c3d84a4f837a293a14ac5090529004630380109697178c47b463b8b2a18ea425c5b310952276115889c869f16c41a749e1876627824f9c58b13e503ee26380fa924b166c492491d8a52247256bc53b15ad2a1e2ce8a868fdf165c3f7444d8bca11324f3c48313cd23d62f388f495d3121c5744a77848a29da52cc1cd14b128f60ca8a3c962b0ea458a4abb81ce2aea525c02d14952abe0168aae9693093c125867f0b561a2a5a3c10f09412d161508600968708f417282088ffb0b443fe4b41800604143e94b3f826a12ea59ec2cd02422b1259dc1d30b212ce61588b378c6617fa59ac35f09752cce0e682ef04112cc60e280630482083246fc5a511bd2cbe0e287d3160e000c5764b2d89c61ee254bc5e10b3e2a5a595c2cd158903b60768134965303b42c8497184c225c2593c0e702212c9601c81f6964705ac27d47c7878e1f1a590c12304112c7e298862d05be186a58ec7bf140201b2254c46b09512c6e0e28a5096330f1c4944b178b6611ac263879a962b0cbc1b04b138b2616f2501c20b1406083a588c3cd0b212c3e12289688c870f3c3214b0d8bc20a442f94b0b808e07d2584c37d084d2c1e0f980270fa52c161998360903f18cc40f414b8422052c1054b03813e0a22041c0830099100e201889e960310dc2f84aff90a2104a57ec5030aa50d1e2cd834695f7027c2174af98992170a57bc34b125d2bd6046808b004e01d23abc2d915e602a43ab4af3847a07c2578c1b50ad52bbe274824d0ba52bb61068a8f041524762d7891c95d700140234ae982d613fa570c1f303de02d45704ae7838e07bc572c2a3054a0062571c1c908fa07cc0f7849d093e02d41ca8ae1830e006256fc3cf08ae026c2154add872e02e400c4adb855217fa155c6010bfa0aac40b4ad98a260ae43004ad789be2b5609484b881f7166c07d4ad388be2b46174861c959f152c173861a959b11ec23e8008959718cc0da85729593137c09a4ac78062271a562c1bb042a07ea561c58f04120834067806e809300ac0244ac1817202b41434abf870e0dfa55ec0ab01412aee0bc816c957302cc06e4ab7815a028a55ac47f0a8212fa559c1f103ea09640884585807e1612558c47f0a8629d2557c0c900dd) (ReplayFast.packedGroup 6 0x316e0cf819709f531663068c578d1e1c9c35382310d1e1c744108726986f30dc3944c558b5e16cc35a4c35986a1c9a49ec59d127931460038345068211f424c8015070e3144629c0d3019610b2628c003004620140508197085e163c07a4c4f815202820b8c01302e1239e23e88e6989b01bc2de4b29965212fa201c00708060db41a0408b8112022c057804a989701bc62586ee92c3164c4b04bb197621a0a201cc0309c6100a623c2ad047a07ba621cc4d085910a60038003078e31342144403803e100c0108c4705fe300c23e800700060b1c26084d710ee0d0400a8017014210b422484530766254c3978bf31885311e201801f000e000c6238c4d814200541a04c4b80de16d438c4c498c060c242fe4c4788b210b2621cc43184131163918729068e1c52611cc2b184631066208c3e988730dc3064c4192822f2c2474c3f8e1e1ba43868353116d123e24783470d4203f43444c238e522f2c4e849539846254c3794c3d8b7a30ee2c985950e2530de2ed85e30e410c36186830b0add23262cd88c8986b1c7c48e871890cb01bc5894403800e100c259c4e30689100e0e980070982300c23e849909ca135c1a08017070e0e345748c370966112422983b30e5e100c41388770c0609c407a811710ca254c61c8c2711661c7a613c9fb0ae9219639787270de627ec43244038e5e074c01082c718660b644b28591077e30843818c350e4a100c3784c218e561c9a259cc03186e001c1a0838715d2135c24c847d03a61304610842d096609fc2938c2701e930e63958718984f045c3858953184e1c0a61bc4590a7a30842594c35984a183249ac06f126930ce0db8c318c6e15ba617c25903dd30ae389871b0d1a2e8c3524c27916612b41a986ec92a716bc4a9494192821c3c238870c984b176c2ee8722984716d44a94c2188fa074c4bb4c1f89062cea601c0070689100637384010cd12fee5fd85b90b6e1baa5fdc6ad0b6a1ad2259c49908fa074c0038341070e0e3421683b504fe0d8c25980f497f301bc35c85b90ddd2fd61c6834097e700641ba89e297e3071c27d850d0c8a2e1e5728b86977b033c064828a971f032401680749693167c3d84b09879a2c2257cc10b04a207da119c06f04662be2542c2e1064529de2d0848a93cf15bc2b4818d02ee13940db499d918e0f4c1e186e492c713945da495d8a8218824abcbed0b2122362c681f28b5b072c0e48c288b5701741fc44b588ee136c25c429f899e1aca0a4c1cb001101be03785ad0d6101be2d5806f096a19fc26a8149053e1a5a3eac0cd039a0a2c4c7817b02dd0a7e118829e896b2fcc5f884b50c2311743ea86150c22258c22f845d111204cc446858d039e3082446c1330422308c1f789e6911307440118133171d1f5629b895c896b12d444487d4896b305425a82f505ee281225acc1503a2188425a8b8e911322243108b8b184e24ac6148bf50011222617a82f70c262674502800909022a8c10384be8f831f0430082b50fcd1e4629f87908e8714f45f745a985ee008a037cbf1029216a42d5806f0d2e1a7c09587431112120c4ab8c2291132fc40a4806f0b521a7c0958c248e87052403785ab0d2e16a43a1869e80df2fc42d5806f042608b41198889025629dc369866505ca2234617858d17f22a1253bc12b14ee198c031820d0e871d0c1ad8a2894ef04ac172888d137a073c615488980de08cc116821317e216a42d586eb0db619b41728063137a2ef453b81cf00122fd44ad862d111101be0378bf29547008c1ab8bf492af0bdc17a899d140a255c601406f82562fc4618806f05ee08440328a49184901be60f8c31025604fc5f88aa3042208245fc8b4900de001426f84bd06be0ebc3104aa38b56101c0958bf105ea008c2a48bfb08ee2a8c3744c3182562fc42c68c24985f0bdc616c05f041d309629b8a84983f307c61281d118571d0c614c35b00111d0e26f8742984f01ac5fc4c2582562fc45538c2305ea28144ab8c0309be12ea4abc9571829308e5538b8f17f22924610cc170011307e0958bf1039e120c553899d0a962fee25c84c117f52a9e17b8aa6983b13545fd4c1b85d60bb40114c1980d60b8c1084c1786b612fa587c12b048a137c5a88b0e921706442b745a78476242a0a4c5a702921c2a2bbc3b301a615da60ac06907960fe2609c2e305c2008a5c2c20d07960f245c24bd78a7214ec01141818ae215a40c081b68e93117c03582f7003a24ac25a8bf50e920fe20a4cbd705ee052422f85a90e06304629b8620921713544854c0f8a6e1e42606c37d173d30260e2823f12d126760988483004615244ce4bd78b521c0c2d586e718120bd45eb8c0d0c261854011835d17ea0fe42c583cb170a12fa606c7d518120bd44ab4c09838a2f5c10885a90b5630243818133004611743734c09838a2f5c6048210981704cc50283f89813188429e8b4e97af16a45eb870295170d9c545836a980f15143104c01838a08fc5ac4bd7829201a45fc8c01149212fc1ae83ef17ae008a602cb5d0be9300e2408008980305241038133149a008a202c7d3008e004c0884149829216ac2d486eb0cca07142dd8c0318021b4c1728b0f0cfe08ec2024c038982071426784d50dd219fc23b823f176930062d581490cca08e42dd8405880a15d25ffc3a306bd2ff608281f297f7101c2ba41498292)))) (q (q (ReplayFast.packedGroup 6 0x12640198c3b0efa0aa462c832d10ee1dcc635830098b3065c0c881889877328c26b80330726081465b832b06520f3464989e1187631dc61284e509320b1c2238097016e10c4201844918a23162228c2eb039a114261dc3cd05e230ec01183a5192f10c4056844699270cb419583cd09fe316c2e2827f0862034c64b4c6d8dd224dc388478985e21e22632c3b5004530ee17882f30046116429e83b4868713941a14b4d860227860698ca4932f124c2c8490b923a1c0a43ac1d302251e4e0118bc906f613f230bc4590a8a265a201c1c719310c460678022840b00cc6518493040a316c65b800713c20c0e1e68302861b089441041498b2227340a44303800a0df420142059946138c10242fb8da2324c35342058606328c65b80071876034c01984990726242c10282fb0efa119c01082ff02ea21d43e8831103110bee2f18005058e1304272830d05f61e4a186c0d319550bee21981c5197a31b2102c303121631dc2f18ca3196e0ca461d80d300661074224849909260e4c16384c1061a1df417d820507f61cac632430d8606242c65182c7061a13943c9430d8066328c1c98c3b088e02e405b80d308a6008c0c8819f190a0c0c24c81f7061a185a485c303194632dc19480331876124c26084db121631d45a680d3083a245c655ccab08cd242e0698453100a008c0cf84be860730ec069861508b2008c642890a85f70bec18188750fa20c440cb8188987700cc65b8005079a30ea65fc1f503de090402343fd8dde0ff446386ee98db31dc61a8597197e011c12081ef114e31b265fcbcb042631dc2df4cbd816e02e40fa4cab803e32aa65dc23f17951e4e63b89df18ae1ec436586c90d9a1b4429487929973067c30c4cb7910e00ca5a6c72f0e5632dc5a64c47838a311a65bc5a50d4532d61208bca9967033c065800903a200da658c29705221a524dfc9fb137e1b7a657c71b0e4a20843464cad8d8e1fac36c490b833e242a655c021060532a6043826298770cac201459b98761c442cd8724994f1c4438f83470e49329600f80cb127e10c2651c03319430e4c1a44c9f8c622802102c977040a0fd264dc2b7121d100e20184308ef71bc449b8724880702b406580a08067326c2018033186215dc3bd4c9995ca07d264bc3b300451dee27c84fd0b1609fc217440380661dec2498c5b0806325c4f0c0d313c2008a64bc0330ef6124c2018b09140d31260658009079e10aa503cc310682005c5cf473d833e05745cc403388061cf424c80331932325c5038c49193a322c00483cd067e10bc13f8273012e00640d98188991b190c6458426940f281c64b8c8d06013266010819703221ddc49f8afb085e00241398097067e326264ec02307562bea646c49318d630c4641cafb001131ae0e68b1095f70f3c57d4c498c86322c3b28426940f0bc43c582f1192e190c6458c82806700cc6248a0691731c7c38c86ef08e222e2119c7270d4e1c741198674940f1cf42718a0698a316742d286a494630fe41f8840f1495281e5188a070e7a100c1638c8d18d611244ef84e509ae315c6284c6b9462325c5038303004224fc2018777033e00cc39e849918d63274642830c993b07dc627842e991b1ddc2498c8c980701bc6018726940f1cf427180331462325c39e8499058e130464d8a0718ea327462b8c9f12ea30d264fcc5718ea130426d8975169b1b343938b4d0d1532760e28c13047a07bc1d983a5060e0c242b74a0785c2281a64dc4030eee1cf42498403191930c61c3832b068128c6019873d08060b9c2498777192e1e246464033992e1cf4249840300660bec17f80210eee24fc6188603085e02ac51880a09933062400c4c318e7a138c6184c4380de16fa618c033192e0bfc0c8819f0042185e6428c308067310c39e84930c2e325c22c8c85127e185420187770b2210bc0198c991706075a64cc49311f2242c17c4c97803e24fc6294c958dc61bcc3538727045a1fba649c5a50f61324639485af0e35310e2018c430eee10ac21380cb127e323e01082f898871cf4249840305ee32341e683cf1916310a646c5910856109c0198c8a94c304845304c8b865600225e5c1c503e5168e3d88bcb0b452d9e5b38692902b1c4438f86ef102a1c622d1c7130b461a923fac06f0fe93226194835e990f1c84294871a990b0e341de49b78b7a30e446786ee8e7b1dec15f8345079a0cb4217827d0b211cc639886b9042a1b7a398c7310e791dee201877a90cf0714433477b857e314c4db82bf0ef5320e0118c8188b21ddc2134c7f8e061fdc3734c7d8c6615ba63dcabd0c0531e62d085970e21178e63c85e70bc61b2a63cc6d10bd61c8a63ac06f18ea1c9a63bc06f0e3216bc3934c4f8052313a63ac5b10ddd31ce196859093bf277c36785eb0e4131c62bf85af0d0e1c3434f81fd0cd931be38a87290e3a275c2a94c6d926e1bc24dbc345069200144db4c6b8322067c156830918d30e342b74c67802a005c16048e38e2a1a9c347871d13ae238a62acc550d7a16dc38e4c658c1a1c9a62bcc650b26167c3514c5198a2315a632c7250b321a92628c60d180701bc2d986b88807100c0038c51180611f424c8c6500460274069842d127e0dd41a04c6583a6066c631c16501e93186179802298bf1c3448e870e986f27443944c25984a30da628c40318a131764e485e70d9d) (q (ReplayFast.packedGroup 6 0x1592076c15f06560cb421283cd085e025c13683290066216426f8113038e03b457282a305360e344f4876892371cec3b5c221044a19f23b4c023036e23da076c32d050603b40c6876a81db001c076816e822721640af83cd065609b42178097065a1da426f80330226069e13b85908227001c089832d0652069c00c838d1252246c4f4c53b125b15bc0c784be9237001c01181351615069e19680ed034e1dac0c440ed804623dc0bb8283039a03b4585485998ee057c19583cd085e09b419684250ed23094224833b098213ac655891b004632140d58858923731dc61a48f7874a0ecc2b747978dba210c35b476b82b6066463480188ed3025c1e684c10932135c19f8c77003230d4011815b0967069c0c48277132d10961e6826d153e331401143438c52195a0afc4b302bd0ce649684fe82bf00cc47b83390ed210940af8343070e320a212cae9084a1e223afc58d084a246a0afcc2709d6126424987690672057c47b80330f2e1d7c0e9816b12fa03d23afc75f084a1dac142475f95f609b43af479789261da419c815f11ee00cc3cb84250f121dac41c4993816a00da3cbc42f04f213fa3c4c1d313251da60af8427070e0d0c61d833911ee057c3b4816308560274213837b00661e5c141882f0f12317a3cbc6430f2e060c00484870ede27a40114c3b91ee0ce40af876902c6124c27d84991876317e2ab818898770ce447b815f0f2e20e219cc339068930e629f862d18750ce60af88f709262cec19c4c358892114c4db433991ee057c6468339190530ce04e828a984f135c1a24ba383aa1642585c3af076612fa44fc12f0045057e0af83448f3f1c543478ba30d4d057e271834502be0f1c20844458db60b3435a415f89ae0f1c397815f088a315c62584c119b111161e78009078e1cbc47b8603054217f40af8341002a0e346188c4b09320efc2608ae90eda13942aa84450892309c44f8c38888b003c1e383cf00960d8c625858f0b1610b41da809d088a037c03a80870f3e279e2cb88b90e4d1e7e1e3872f0466309c3cf499382d60a2a3a7c6b30db20b3462f454d8b7a225a0afc88702be0d12222c023025a0afa0afc4e302bd108e2ce86ba82bf12643a7815e857f318c011415f8932124c47b803302be2bec41381c7098213941a08015002e0e3422282bf13262c2c1e3842708a6108c2a689e90011108e31b89e7186615bc2118008961731dc66d499395f62ba4004479f8d721b7c1668c34888b071c14d883316150afe4c9849311ee00cc15f85908847063c07a42bf8eee2a5422c84230f3e008a0afc1c7070e0afc5728499050623b4201809f088a057c64541df83be1b124e7c021139d33964b2896699c704cc1044ce1804e2bb266ec6b305a2317a666c7290da22d243534ccb8e1a1a1c36d88d90d3d32fe34286d913561aca651c1c504862f2c2c880e9136123de1a2816789c6059a0efc1df0d0507d60fa81ef04b6011a458c7ab0d71059e4438166885317d4658869311d61afa1fec5bd07f90c3602f802282cf0d1426b8ccd061a059c214872710ee3262214cccd068a059c3018c7709261304618859712ea0f1c217826d19950c361a281670bfa124c61889ca82cf10a41a284e509ae059c66684c119ba32fc6518cbf199e30c41e38c7713be22c447a88f70d120c3435b4cbf999e1c9c38e868f061a1af2651c71f127f1a2c38c87410d7110a66668345127e3374019849909ae13942144a2d8e0624663628ca30dad10a61e38c770982333c1a0842908a60d8448c87b10d9a19ec5168692923300540e28919048208f420a8c6707ea01a465f4919838a287c59744298682005461883c7085210b45af891907f208441b08021026d337e64c872699bb33341a284d718ee130466dcccf0e5e33662de8706936f1cbc66789b6996f11c445f4c6b8c1a31ac2948cb6946f00b4004493f82ce33341a284c109ae24fa503ca370da124fe00f893f140e0d8466c87db878e1f6a66ccc770e5e308439588b8996f1b2416586da940f0344064842c93db279c27d4167868a33342498033098230c450384f909fe03ac299816701e232dc13683c713d932de65b8cd904212a7e1bd8a9e99b303442164a9d86f62a7266bc1c5047e07ba4f6c72f199e27b43834cd581562462666c76d1999332e0558cca99a720ec381489f913e1bba668c7810cdd3336666899388b6264a30fc5310c3d12ae1a984aa999b0d140198ccd19a22a6c011854719821dda668c3c7079e163c1df8a950932130426b84e506820054625845913be1cbc66780230a7e186c3168c6719a216f4366871f0e321ae423885c699a332fc3978c270e0d33366668344999f16742cb8724999b124c6188341085e0054665c9190b213326366868b0e321b7c4d586b8804f009c0044cc784ce26c2662c4f9033213fa47ac6c911ea1ad204dc09b0011053e0f8814f03e927e64fc8cae99871afc16686a89983121c0b384fa92b3024404d8959003132de064809b042203ac004499380662a524acc99300111a464ac8690995f166c2df485990b215ba44bc7110e3e225c3924cab8b3630da652c6cf05961b82651c5291201326636686df059630d2635c6cb05961b7261dc1ad0add21d6392868d0d76089465740338066138c6514789838e21d2102c7890c260ed2019ccb7040a0f3464989e11946) (ReplayFast.packedGroup 6 0x18fc3298368846308c411d865c86d30d9c1b483830771125e652891c8067125c01948b984621a0a454c38115f5225e64e86428ef71dec640487188b2191a42cc02304fa0ddc2184853879e1642416c1d516052086413810d0ef9124e0e3809f0926190a407c09f0c860a1421880b90f870e2422340ed935203b4087478d8a6a29d2327cb1507f116f61bd853309f10b1616d82c48aeb16f42ba85930d1a08ec339416788f611f40b381a5982a2b3200dc01b0c9e06923bdc37700111d061bb80228b7f005c5b045658d061c143a086b08aab14a44294499813e0022249c43107122b941a4c8ed0512065c0b74295842e06ec46f4265880e16f20bac71b0d1a1c9437082371041059e58a882d001103b60c1828681430f34011809d0861021e07683930692135c019c033194203b2019c0ed04ca021c0198a9501da16fc2aa81670ef61264003832b0efa001421f83cd010e10c4050801d10ee05d414a876102f617fa0bac72f18ee126424984c102ea159447c872b0f1915961c9890f193615943d7478d993232523bdc0ed0aaa059c19585bf087e0f34043843116be28ca393c9d9140d16fe2aa816706560f3404380ed0726325a1fbc67f0dd61bb4356812107ed158e03787190b6e1ae22aac499010e03b41c98c3106820f341948431015a027400c87270552076c2b185550b7e1592393c0ed072630c40438341079a325a301c7230d42247c36e45c58a6217122dfc15b18c9107614e828687fb16d4472433b8b4a168434e42678c6221c2043c08701da09961c9823389c60d220d3c70902271b143f586d6810f03b41c98349034e135c63b808710ee1f0c01980ed08421df4089876902be178c2248201034e1c2a0afc2a90f19044e0d380ed010e10fc3be87c302be108421980330225069e07680870efa116422d8625190a008c29f8b8082271cbc19d84c118ea044c63c83fc82271cbc00284c109ca135c43b841114c6044c63a89e6822731d408985bd19bd044e0078c750552297c47681cd009609940468233137e16fc45c408781da0e4c1a480870f8611540af876901da0e4c22380b90166004c19680070842107422480330982139426b8c77022605cc0d3411388aa23b458c81130e3e24fc393411398ee044a043c0ed0726111c05c80b3016e1f0c0af8421083a1124219860308b2116c642802318720d242248603199e0cb400284c10932139426b8411001e312c3bd880f13be10a447c81f7138a021c133480f98961dec397880f12c21c1a301c3490982135c30148158d06089435847c382be0cb400380ed083e0e4c26085c50ec22a7466285270ed2008c3e18b9f002605ec22389cb0bfd1f0e397845b18ea11240b1877d18422dbc3bd415f910e03b60af83cd065603b4213474f92821d3a3b4c45308ae008a3a7c48b187d1726141818d06390b160d6832081db057c19582c501da138c1e680050692005451d448f8d9e32443d842c581da22a407684dd09d2138c0af832d06560f34019833b085e09b42128769058a24a42c881c704ee30ac2e785c9127a13046378c41081e030418f848e858b03b42718349002e057c1e6832b04da1da42178097065a109426e84e900660cec63787c3058a2c6449e8907091f13043a78941091e30aa162c4dd09d2138c00384c108ce00840b7890705891f0e07684dd09c6057c195832d084a0f34136876909d2001c1a4801702220ca4002833b098218d44d28c23163a0fd23b4c4590686008a18dcbeb0dd10b1616282830636238c615431b927a25040e68c2b091e1d3a076c15f06560f34213815f06560f3400280ed063610bc1368c7a8c0731dc4db454d999e16f218dc31b02be0f34195845501da001421789d5002a0d2426084d70e5e333c6258cd886370cec019815f01da0f34195826d065a10942178005157a2754053831b0a9a004c194860309be18dc3b480210a763214496460393be112419d84c118ee0804622454d8f86166c2608897042601bc65744b3864206b4011431b800e001419583cd085e27540098173014e09b455e84490982135c63b8c350046069e0d3870b13be08066358608834f139426b81ad06420c6c2aa81a1027208044cb40ed81da057c196832b079a10bc0d3860281db057c1e6832b085e025c196842501da11541368459004632142598329000a00cc2608c390a7e298c2a684df0e5e12fc0ca813317f22e3c636881505060a34382872b115a1c9240ac41117f231b4007872f0372071c0258087137e1cac392868b0d461b7c14c88da8a9b12cc26087090e5e312c636872b0e3e2edc38c44b3867e00640ad84990965044e6678a2e81db057c195832d084a0f34136842f01da044c19583cd085e09dc63941138226137c26b8555012e0cb419480070066130440a81c70506153400b816f032a12fa2a6c59b065a0f3419d801902b6008c494845318061cbc2a64815865a0f3449488150d461c9438f87110d1603f44644815980627e2089c097022609dc42c8815053618da40ac4c106760cb440a4975824e068242cc3cd132d044e089833b0982329c08984c118ee101c61e4815902a315c63b846716322164392871f0e322edc38848598b7e216410d86b70d760d1c35948598d3a1a941a386a0902b315c63b84c108a61c2c4ba8814822731dc2608499067e30d400c802302b6))) (q (ReplayFast.packedGroup 6 0x104c2e84981930202125a0c2670f711d762668684852712ac38042678efe13a464b82930efe099c3ae86230c3a067c0f18b9b10ee1d9c0078c3b087a10fc5c182f916ca0314065857f0096234c2e78ca891a7234c2ea457f800a0f3c646843084cf1dfc2718266892301a457643b983b62d8415b403389ce00cc1218491079e0f3400481c5020a2d045fe83b9008a1f9a133c77f09d21dfc133857f18aa325c647883b08660fec2078c9d0b42236c3308c9c92ab1a9c34781fd0ce9099e3bf84e9193106be3be843f087a093413387d1035e2dbc19282e301b9236e3d886c88aff1dfc2748c97052615fc3648877199515fe64c877f05aa0f1c64b8293107618bc43b82fd086610fc40b85ff051a15fc38a85af193915fe1fd85a1192219842bf85af0d1e1b8c33a823511b519862d087b1192219ec330833d03fa161c4aa4c9992a6325c64e895319313276363869d0e2a16940084c9b947223fa64cc5a11231325e3bf8293192b18bc41f877d17a920d641a86008923139c121849111f132463498a910d4d323e1e3842b084e2c545184c2796120f1c2138591162a121c60a8008892b066c09e446588fa1192248c49509220ee25c3c1c916812d9e01389b095c318ac4344a5199961b223e4c5e70b110a4e381877f052621243e4870a947706fc3584a338d2216224e8c67f0da61a5c11481bd11b524ce12a82ad067a1eb451983d69203039400447c98b5e1dfc149884909d2138c36285a30efe24043e484e3052613a426089d114160fdc1df88138b5e1b9c1a98813022e24cc3da49d189d216bc255c46b0d061b9c25586b08f931dfc271893d0b5e0a4c42484e913a220ec2e787c912331ec436247c9878e27341fb8919162a10c421380ad0b7e191416081110f922e7a41dc3c710760fca1fbc24307ed27463bf84e3127a0a4c42485af09d213044e887b116ce28be23587ac93a30f1c12a89cd07ee246458a8431084e02b42df8645022228bc5cf80090052223248cc3c7139a2d6c1fc8a3109522e9c215802706ea16fc22380b9138124063bf84e30e010fde4e681c5194616445768485004d0a4e3bf82930c6a0fdc48c86cf0e52324464389010dc12466149877f0c6a2742459c9190e09125e0e288b3123a045c1638a5085271c0c3bf84e307ee0a4c637849713a31dfc27188c9927a3032149c2930e111ffe46786f085271dfc271870109821dfc27184e907ee24f43a78941067a23242d783d914761b2c34487b10ffe0954207829304461adc5708b2e84470b4411148c98efe138c49e83f7098227423a7c701067a1c2c382893d0a0a1d3a44dc8c90d9520ee1f88b15174d0fde3bf86290c322e1c27484e30982309c29383f71136250441d489b927a250438b889b0e350fde5fd852707ed20ee5fd883a96c314845b0489b91361c325d3c427174e10c2646c3ad0701322e4648716990b042c65d490f800e11ec4874c7b803e323a61cc2f50c4125360c1894c8e5701bc39544358c4e10d25d4c69d08d61a7a4ccc54513312e8e2608c4c93db0ec45d449ad86f626b2458cc230c391dfe3bf87068ac71c642b188b084cb01bc13247f985e60024253c3cf094d16f623c85bc8eff01bc26088de8a9b01bc260854c82db11e429885090efe2e8c27d8cc113da1fe461c816c98f31cb44324c7781560b0263ac389086131ce298850918e52c4e03784c1162531ce23c8c5b09f62aec2504c6d8c4a2f4456dc77d0a3e2b6a1c1c37b18ca0e0c3ac4c6b832e2f0420f8a0e973718945cd4c698a7e186a632c6450b79171e2e386b898c70bdc17a8c5f90e2008a457c04f115d31160028380988316fc2494c3f8e1a233c3744c3b8c32153c3b64b87878e2e1a613c871184d30d617a861a984f186454a8c238a7e16a25c3c455170e21c454a853f00461154610c0cf0196193c2184c0d8d8a1c043828505161a1b5a601c2f10ede00225d1cb9b08b20ef23bfc015002e1dfa5cdc5310c311096242837d08492e3e2c889218b16027c490882c970f115430c477f8efe0062254c3cd09512e0602e80088eff0dd45cd45138a2610fc3bf860096ff10f43bc85fe96df1df42fc81af06392d8621e85fc96bf0f1c0e28a2b1662287c229845710092c9e05780b103e12c962b780bd09f927e6229845713f12c8628689e88f8710c405b87c293f327e4011800902d220b258ec19705092c0e21985f695d3147c159860495c303dc3d6415d8c8a14d40ae4abd853a0b6c1904a9f91a22e8a54ec6c5037a1a6a53ac1cf1641262e4c5869294c71cbc50f840c93530a744d44a53824e008a51dc33d068d0626287818893f3121c2de89f9004528ce07b8b24945f001c2428c0c93f314d466049e986ea2ba2407c1d5101e2dfc01149e7890a0df42de878d0141275604b8430937f071c5c3801883130a8c0d88163020e06224dbc3c7013e075440787e90516115c0b480228edf121c0e9876e894f075440743558a560d5425349af838e2b944d4c2850506025c4cb452d8bce294a254c485135d047e08f852d0951265e0b18018927f05e4593492d8542181248fcae118ce335a472c2370472196a24bc4970e41238e36485290d95237e203872a91931a2435b87ab0db9194e03480088c7f016c00443b9838a12840f9847b08fa33820fbc04503ed0e0e056843084371a6c10d86b086d3) (q (ReplayFast.packedGroup 6 0x1aac32c86dc95bb1004209893109d230fc14781bd13ca236432d41a789c6069a4b8c62f12e12b0e56186c108921fda563c56b0ab615c2561c6e7157f17840de859f117d2a8601e8706840b0ddc102448b878e122a248c00309211f5606987d48bf717ec4d34a2d855e28b208fc5af023d1d5e152875692671684499416d820205b2407c09f101d08161798204835f18c40d7449183a2124246fc06f11bd15d603785748b930b6c2e44349838e0d2252ec4831651004603780108fab00743ea45fb8bf62fa2522c017177528b60098bac9443071c52e473f80de1cfa4f2c5a514890e0e22c838286ab16c41aa411f898e047a4f0c0d3189127660378c3c857f074c15f49b3826628824aac24116bd0576009815c926f151c601430386062c22205c06f081522f624188bc923301bc49b426b8b6609aa3abc1c50ead243e24389e4914301bc45047b380de1eca2e1c06f0b85170603785c08e4f09a439348e38c662ba2398c1d90e61219e11e886691b700845c9427784ee3352464c60718b922c61f68ac686570cac55f46bf830e2b722dec62518c616022bfc5170bf9040628485bc80930f3c1e680490202002217ec33709110b2637986d10cea1b8c16486bc8303255438a403d807a099c31782fd030110b631782fd915e283a0c0c03d0c5e099c0c083c7115e0bf20d3c62f03b6145c0d385fd08f61df40c1817f12be2fd42b94181807a18bc1338181141215fa0c0c03d0c5e099c35f88af10ee18bc2fe82fd0c02205c28e83cd0156174c216833504c2323401083a1030122be21e843f0efa205c2ff87c982fe0e9a35fc03d10ee325431782670d7e0f1c2e982fd04c610f421f877d0362205c1d3c573074e0ef235fc03d04ce15fe3178b64834f2d8428b8854807b15fc35f8249034e00f43e4825d04aa099c3cdc05718a2315446d82fb0f621b2c47186a90cf611c4266879a8f9318ac14846bf8afe00f44578267034e1f242bf8243007a01dc14886bf04b622c438146bf91921afa458c8b10e1522be2e6883a8f9322bc133803d0f921742148c6190c3a21c429f8290915f18a4384857f007a22bc16a8170915f314462a817104c224622bfc2670ba618d413381a7115e15fc03b87030e161c142d78a2c91931b2c36886c90d5222ce166891c916316bc00682191916276448e48af84ce174c31a803d04ce175c3e4c40f0f6f1c240b8cc5102e21b123d5c6e30d4e1ca43688c990ce916161b087c68aff099c55045078216335a239c10515c500f6133803d0f7200f40d389f708e5127e3158b6e88eb174c12f841288e71b140d3803d08e62fec62889950f6111ce31a82bd8c3a21c44a8405780ae078210cc10b04b22b8c09ec15702a606ac09e41e188f2142424d849d1862141a0eec21903b900f601e8708817f0a3c2c240498b160f343d2403d8e06099c0d3803d00ee01244a981e080ef11e4284849b093a30c40868105173d00f602486c512a6069c13380bf03f231444a989c9141632c415e80770dce2a7434d81e10a1211e401e849c83c322cc38540bf8d8a31443d8849f00af11e4284849b093a30c40848101173d0126133857f009100f607b8353078216d42c481e1119e0f7c2398475007a02fc02b457f926218a450484128093099c0248103926218a457f40498d8a16740d380491962178413388490a2a18a429f853d0c3a174c17c8261019615fc2c583cf079a288c00487a5020606dc2b985030a322c0c19a4785820a1e9224fc69118a227243738cb70e090af662881718cd22a7465886d7148a1a6a09dcc7b0c4103d61648668809318a430e85150a7a2e0c314861d034e099c2e985150a7a14fc42482f9018a032c07a859d009103d6314861d04ce174c28a853d0a7e21240f3813b057a162c2c783cf079a002408287a702e203d215ec0cb13c210ac2188389070211ec2c881e5093d01264ef82bd1962098c2bf858b079e0f34024800902021e9c24e80bb0a062c0a2bfc42b08620e241c0857f121d168e12185d28b0b06f452243b78d3e19b43438365845e1612164c2c9037e1e120d3c1a70c5218744388951034e18a430e88710a2a14fc133893105220fec49e83b70e361c4c45886f117f60d921dbc1a710922322148c3c71842008a0d3c93d076e069c38187090d8a1c2c36b85af05221eac34d8a9d0b46291413086688f571c2c2d786d70486096435887ab0d05069e1db81a7127a1c2436287030e161b5c14885af0f920f1c3db869b153a291433482d5081e1ac445783f28f931c0c38585af0e0211ac3848a55127a1b9c1e087c910272a742c447c984ce175c49e87010e161c0c23583fb0b5e1b9c1e084c50d8a1f244098a3a8cc31b8c33086a6929b325c0f881f318ce25323dbc2670bae103c1e38c8f038a10ac2c88c97111a07c4651810718ed122e0e283cf079a2b0c48087d2876f2d043db821304ba1c2438086c50d3626cc341436588d60cf42628b6b06ca122c29383b68f6f099c3db4c97805202a402341a7834e18d464b4c99837a2272330c89d0ce9069e2198661034d325e21981a699231aec34682230ce530ee2d186c4834f24f40d34661886624f413387c518aa30ec12a825d04be198446d4b758e021c2c341870516ea1ac25fec39717f930ee13385d297fb0e3c2b946618ba20fec2d186610d8d2dbe2e9825f16cb) (ReplayFast.packedGroup 6 0x116c3fc407383da20dc01b40338b76015c0248033038e179c2718353070e10ec1dc858b08f611f4566809f00e6297c28d810d0b7e0a8c4f08c59112d01ce0e38493013e01cc1a481eb006d0ee60e387230772001c08287a7002a32f41528097137e23b40b28301003e0e0462943b98e460ee432c4723802604343d3465995ca006404b834888770e1c27184130bad0ee628c83b8870f16ec02b804903b61464271825b08e6179c1a9843b0e3a1c8c35e8471070e128c0858a610d1d10ee02485e706a61c0c36b870511661ac21dcc49b070f0e1c1dc435389c616ec02b82430bae104c271824308e610ec23d81c70cb2042c1a98aec8cb3138c1218473196a17e60208008887724a421d87648bcf16ec02b80490066071c23c808709c6040458185090f1a1274082810d0bce26bc572801919260c044c78009079e010c40745e786ea0ee619f83931905076e12d815a82f3139c12c8bb482b7071c5728ae703e204340228018810f11e4121843b0ffe138c23980088067071c1dc82a703b6021c01981790bf210f421f877d104207d457383cf013e20b42e587f302b62d342514179854e209c3f385210a46025c4df87f31442059418080d3003e0cd2019c087054e071c121803308e607bc41087e7012e2882043c4790a22208425080870939012637387030e9e16ec02b80490a4e069c0bc870b068618a428a85b590e22ee20bcc52709c614a451f87050a12040424e878d09f213ec0118179013a179c5f983cf03aa1adc4c780d1132512be52f816e894b22bc15543fd839a0822024c0490dad0f7e4b7841286a7016c56640498d360ff402484cd0d0501263c583fd0e9e16ec02b86590b4a13042da83c10e161294358824d13120fec024835312520f7c234804f095e045c46243fd906a1d3c27181e107fa1c12581c4e3018d20d634d878b0e9e139c2da83c10b76015c2d2870b034e1c2425286b10092334c2348928894b06ec10a84a510692b8e438802315b7116c179861c83b7188c0ed8b610ef123160e688c491a3234421d4a3b96fe17f2516c2f3145924de49b81d5013e2a02516c09d0f12007422d87f9142f0df405049378a8e05a449b848513170df4280474f8b76015c3a788ad8c5e2b6c155474f8d361c24373878b0e161d3c19d87010782176c010801f12a616ec02b87030dae11ac14c88350d6207344758433112e22fc4568704917f0dec29987ff0f4200223a7c69b0b76015c3c588bf139e119c06680d101a611243a7870891bb07544c78a5f16ae00da3a7c70b0dce254c19d87010e060f04235874f0f1220d435881cd041608441268136917f1a6c38486e70f161c2c19d870112a616ec02b87030782176c23586d7053220d435881cd115a1c143ff88eb0866190c004816b18360a2c3b7809d178d20d62ed88dc8fff1214588478b8b76015c2f0c3430c5221c45dc85e08e9f2d2c382471786f6275463246ed898a1d3a35bc01d013a10ac2188389134216fc2238289016e203c2f38381000e05ba2f3c37d02d600222f0c6290686318430e45c7843a212a2bdc5e10bce1ca215ec62d057a21c43c5895118d10af631682bc8ac7158c34543dd8b8e1b321a3c625107e1df4149c8350ed9015e02b8706818f11e450b405780ae0f7401e8449018e1a7c594871d11ea071464a871b0c6a27dc57787c50f7e1c342608413067a28b43d4834708ce1adc38b40c78d3618d42bd8c95007a11240638467052627dc3e287bf15de13041fd8413145a1adc3a787fe85272cb42bd89530f7213a414940c78c6a15ec12a803d01a6034406387ed06462cb40da895305251ade1fb858b18c915ee594803c885b06e45b8869087bb1c0c1ee86c480ef138c03b43dd87ba015c01e8449085a1b5c2bd885d0e1510b6238803d0892116422d898b15c618a40f3847108d228ec21688bf0dd910b631484e3126221441fd858308d2008c2168cd10d6d28ee2358cbe931711a45d486a1117f10b401143dd8e060f7436244ab9392276a1eec057007a1124255895307ba32544c586a687bb273c415895308921a6c45f87ed009e254c37383c114160f7245fc7090bc216743738a3b117d12ae314803d08b6116434d81e715c612ac31481e70206138c65f44ab97f612aa55fc13702162c1a550cc0107ed05b6316816c80af015c38346e398d61e42252c4a5109515e637189e50ce90b2636c89e50cd5015e55082c90e061b1455f847108d615ec2bc81d90f6213a438080570e092afe22d84590c5211ac011853f15ba064438084e3158d156e2ad856a885b10b456e42c98e062a8455f82c895870b9c5a94abf8c6a2afc4a9887116052afe36281d910ee314459486e7037a2afc561872896531164581c45b15ff008c574c2e715b90b2655082c912a62fec22c845b15c7008c17a8add8c5231a24b7c26112dd0b2616486c49587179c5f549d1851e27922f5c479085b142462d42c995421694561844903b217ac3d882c912e21b8442e8728859316940ec87090f6218bc57784e9085a178c4ed82c88bd72a8456185eb0cb3069c38445eb95422b0c22481d90cb22b744b885eb0da61ba444dc28f13a117ae2248ac3037a169422c845b0c522b741e080230a7e1e4417a8c6b0b1217ac44d4add8fee1bc232cc62908b611642d284490e122b743698023078214fc3c882f518d6))))) (q (q (q (ReplayFast.packedGroup 6 0x6c06e804d01f6103c12d85d709c6125c0e383c7073e1ffc2fc89b081f70f1c0e38591023e090c2488b2f01d2002423d8ca3127e325c081404d8e1622b407d875f009a22b400d8b1900361c0c38284f30e060f1c0b386d081f7013406e801b023e03ec36d86ab0cfa1b742948471099a29ba07dc8ad009a006c08f840f184a0f1c35887c30d35013610c80fb009a1d7a0fec1bb03f9013600d81cd0ffe0f1c1cf876508ae114c0e68023009a00223b2c01b039a1ffc1e38c2713421d9210cc0fb00360ce41e3839f01ba047c09e82190892176c36b86ed90861ac232cc67d0db21a54262c4c5094b03f451742198036103c1e38c8f07e20fcc2df8b1500ba01845e480090862121404b8bf2827b1c4c19e8c2a81f718bc07d40dd843213a400d83c7094a196438e8c6f0e2a154c281878d038e1f3412c89cd0bc203741c387ff07d2003400489f9027a027c0f680368cb313a4252821900360f1c376878d038e09642f087df153e1f4c08380ff0cb2005402381f1051a1fcc413c93d130e208638285050e011fe61e38a3108611fce38d86e10d7622cc39047df801a0f1c0e38591139a1ffc3ef4387838e1ffc1e389cd0b220e1c00447df801226dc04f83870fd2115c40280230f9f06ac0aa478d8dda1e323e1c1bb059a08543ef47978d6627bc2a9478d89d2129400d85e10ebd1d961cf8775171e00221cfc1d3073d129631784a48ddb1c0c00d80dd04320d54368c7010e122edc38246bd849a0bf43b445138cde2edc33543558c5e2bba10cc4e90036069c36885e10a261ca435e8355001a08621aac3550d4d180e2248603088b11143064513803613a42f081a70da2003410c85130db61ad4336869f0dda1c6a289c01b09d217840d386d1001a086428942d5878e0b52289c01b0672144a16ac3f107e62c5416a4339878e11e4581850918621e3419c876908611d7e36b87090d6219a4376869a8a27069c61286030892144a376c1bb1139180e5a587968a2731540d3801b078e323c21985bf1342180c16384a7159a144c2c883f90c9e074c00484310652025c411849a8c073094305891d0c06321a368c3c7039a093458c82fd08f611f4004809f00d226f401b82ed1836225c22987c28cf719ec3638b170d51198612d884c8bf71b1436b866913a21a6a2f0c2611099139e27382188b6b1a6c2d285b48b972554031824f0922022a2ddc7cf100a1fb22dac6c515221c0a0c0c6d10d4e06f40c0456587d2294c106820f0b1a073c0e882ff032e067c4c580088aab006c1e38c41191d144e5258acd00da164400e80cf12f5131e0b78286877310c45b4842a86ab06ec33042fd839a0bac5ac42d7842a087433b404d813e0f1c08f806905d600dc14280b500990b5652584308283018c430411f839a0b541278a1f08a6306a07dc513147503760e68b19049a1ffc2438009137a027c03482ed0fd20166402820c80670c8c18e80b101b9006e37380330b76015c02c801b038e269414d80fb05be10ec49f828281f71c0c02c87010e1611ac17e80590e0216ec02b83c10066006c4d2807312e604444378a0b002e24ca00dc0330c6a16ec02b83b90e0600cc00d887700b21c04376870880371c0c2aa895300b200cc43b83050d361c0438587090d6211ac0dd89730d062ec407e84c7042e047c07d814103f60d5416b801a8aab16ec02b8033039a0b644d4850d13d2092410586350f7e1ffc004805b0825146e2fd8b4480b300cc59680330b76015c31a805907732ba45714059806601641dc89f70e061c2c34184cd0ac90ee64ca803280b3138c23c81010a12078431a84e3036a288c2b94049812e111a019c6e70b76015c2f083b900660164024849796ea1c0a024c04900b20ee401987030e021c2c3828683098e125a279c44916950ee602483b9087718a40f343b98e06012464a8059184a0ee45fd86d70e161c142aa86b087731c0c019805915de18a4380870b05fb1c142948a6885a709e43bb842f05fa1642081c1ed051101662dd8057009201cc02c89370c5216d44244073838e121c0b583b917e214cc011809d05122c845724059809216ec02b81c70876040c1c389cf0b76015c02481c70066325421d858b00e60fdc081893d00b22f241c3809f0602008c44b8a5f050a0e9421986bf036e15bc2b685cb141623344d84059870e027c2c581c700b2034c16984010ebe00e428d8afa870f027c2c5892106a610c2039c43b0b1601242dd8057038e0624081809f00e6273c0b4843106ea26fa039c5bb00ae01240e38033192a10ec2798103013e096427485d707f6254c49e87650602225c2538285086611241c3858b00e51e4e304878b8bb61c223b2c5bb00ae01240e3843b0206027c12c84e90bae162c02c841289e712142c585bb00ae002427982eb154113ce3a78bc904b212140e38023112e0dec2798c2f111a1afc01384fd04e21fb2279c74f0046027c2c5837b08620e945e484e904b212140e38765105a07c427980270ada051c3da47658e9e008c04f837b08620e9444b8bc909d21afc3c9856d04e2051c58d474f85da01943f6443b809216ec02b81c710a610ea2f3c71b0e261ca43468b170d75146e21988c080b3010402c8036887716ec02b8049038e040a1dcc53502d22fc21c3c8cd11190d4e1ba8ae482071ffc0044033809200cc27181028547) (q (ReplayFast.packedGroup 6 0x286483842b086226841c4837d088e002405b81d50206203a03bc01b09ba22b425380e3078e292442d8c1f00ee0282071c8ad094e006c26e8a4901c6008429c8281096e0d641d1800903a61dbc09280eb12fa0a2c04b81af0c6a15c418985d2835f0a3426e81af1222208c49e82870d1e1c5419e887b186d0a1e413870883af24f45058701067a0f5a071c8ad094e006c26e80e30c6a01dc0e9888f0046027414287c50ba6097c18a8b9c80ef18d445684a70036137403b8009079a0b842df81d7004606b429d8ac681c7006c26e80a1000e074c4478023013a0a2c06ac0eb166901c603880e301a9028645684a70036137403b8009079a0b84143832f014210c429d80970972111c0c78397071e15b2170c42708560274169832f001101de25380770c8a002404b87770fb10a1e45685bf0036137425d84b7001214ec5a783cd02de027448389a1050d0b6e1ac875085ab1a740dd86b284eb09d4353407780ee2ac4011412f897204bc0758c3300450b4e25d8b4f096d0a461d683a9096d0a0625c83b1097509de218809f04fa2b342c842758e2a1a3c1b2867484670dc41cc421983aa2092100c86f0eba1c320f0cc9b0e2907760bf8288835f06dc0bb817f0505069e0c281148343001c513415d815e0c9209ec8cf02730edc38640fb87821ab2077c1bb03b901de01e809d094e1e24004403d803a007c50b401b803600f422a8629052100f603b801b01de00f4224804d0c6a21dc4b98a01027203ec09e8c6f11ea05743cb8513176e1b2c111868882bb33743634139809a25cc43b80ef13ee138c596879a80ef01345cb801b01de00f422b8453078e03ec03b863512e6280409c8255139a1ee449183e7004605742c681cb00120df42548cc5072a08ca0aec7ff136214d40d68009008619144f58b25032e0c8a09ec71b0e523244367413998aa16d4666407781de01344b9807709c6078207dc04d003603bc01e845708a6092431a8a01004600ce0d682e1006503be0ae801b009a0b5417d80fb027a112431a8a0108ae0f1c0d38a9f00da114c62a80ef02721da416d81ad035e0684563820115722af41cb894e84030b6c1e3820104ea0a0418e842f0b9e2c541fa4201878e2a7c2c882d313e6173c2e440ef83a6008c2c882db035a059407781a1035f149c612860918dd069e00d804d05aa04f431a8a0108ae114c1e3811f09c62cb42e985d107d2020c004876908f60b6c0d68a27144615c419f8199157a030420e408383aa027c0118037020602d4041413d809a18d417d801b02ba323c2df80fb05aa0f1c50081a7153e06bc0e9859101d203cc4d2813d05ba0b6c03680230c9e0fe41d1843106961e8c04b8447072e15a426082010e1a1a1c35a869f03fa19b2100cc6f116e1c3c35084a50d1104f609e8283051a209c63741af8c6a28041e38009043216440d782dd05b621620d7c3c7001218d40eb8ab900da193c1fc843106ae09dc25941a7803618d45008c8f078e138c2e9820106160b7416d8bfd0046111c43689d481f70bec0ae804d00360f1c0d380fb035e0e7c00441af88ae114c4db82db0045069e00d83c7035e0e7c0d3850d13ce00220d3c01b078e069c64742fb90ee013216ac9730099080600d83c7023e16fc25381d700da193c1fc84310012025c10c8329088e0e5c24d41d7803e007404e8009014205bc1c4841c835f26dc04f82dd05b61fa401141a7888e025c218817186fa00220aec04d05b205740e682490036287c1fe83c7125203bc09b818f032a0a2c06086350645059e318851a82bb006c02682490fe201ac16c89bd039a287c1e386bd05fa29d4011800906ee10c42138097035e111c1c783970c6a06d4274857280b3018c1278059143d021e6068708809b021c62a815d192a013401e84490e1623244b3408782ba325400d804d007a115c229844902ce021c2f181710e0631bc2d7820082e3071412184e308e6175c1f48aec810f006c026803d08a6115c0b381c5078e021c1fb416789d21f341f485ba82bb006c026803d08a611240b38171034e18bc0ae81d7087a10fc3be88af077a205c27485ff02fe15bc293833b18aa0bec3d8867b0d91075e1e386010bfa226440b80ab085e0e040028007066e075c4bb417198aa31440b88181091e12ac666418189d217820b8c7ab1192276a0aec01b009a00f422b845302b9059e026801b05aa0cec0b8818102ce3034247416789d2059a0c0c17105aa013401e8449003618bc1aa86390302178c638820082e3006c026803d08ae114c0ae817108ae114c274824d0aca175a0aec62f141e1df420f815d00450b5600d804d09c6069c0b38171809a3144247801b001e05c420785ca82cf17843db411f88fa2cea081cb1d051103ee242837d0ed214d454140dd8242212a026c70b115a047c61281030036037402680fb18aa0f1c0e3859102ce180c00d83c7153e03ec0e38591115a323c16a85bf0432122407480f30fa626fc2e685cf072e0d4e1c783398ae615a40c981b684330cdc19987f882cf180c23e85551599047e00d80dd009a03ec62a83c7038e22b419c839f0ffe0e1c224845308ae047c10c871d0012059c38a421986a61b6c10c86d886a7176c22285db10861acc10cc00902cf008c2a98bc902d2140c416835309f9047e2f380090046149c0b4882d15ca14341ba84fc8207) (ReplayFast.packedGroup 6 0xbc00d8add0c5213740c88ac6805f11543738455014e00bc02b891909921c0a017c70701660d1c66780a708aa1cbc017885f0dd500be05981c705e20d1c6678455014e1dfc397845b08b2038c3f7821308e600bc10c828305162b340048ae50842288c28c833f046500be178872f032a0634599839f0f9600ba071c4970e5502ce22a80a718961cbc05980570b2e038c4ef81270e0a1c0c1e084711025038e3bf853f08b2189456381910f2102ce38380e3199e11543978459024e02cc08141278d2e0a1c369410381c6333c22a872f0a7e0e543f78733039a049c5e740e385e2057c5e840a788aa040c26b853f08ee12e4099845908b6038c3c88ccf05a6223c3bb8ad70e5e1124644834b0b2221e40f280a7073e1bbc35c8a650ce10d2e22c845508b6040c26b847705a632244478ad7144d0b7636981d58d5a1fec378410388b211541a581030e221a1426a88de82071cbc38384cf0e5502ce00282f1013e07543c882dd020502be44d8696814f003c22a841108b6116457a80df014e02bc00a80b317ee10bc62289c4851f0a3c31d402f801e104457a80df014e02bc0588bf7005e0a121a5c4df06950d161b886c4805f00bc4e2415f8efa10840af432d865a0d12253c01d0042257423f80e2894b15840c684fa87730ee421844999886125e38084c30e05123e5e28c42825b0bd409681cf042112260d5897488eb007c1bd8b6288a31cc439986a287730ea419783b8888f11dc2c84445926a1c4a1bac49d0ada063455d40919612109c2158375012219144ac441f8482082a20ec4290e111016007808487fb13244ec43f78a7e0bc431041b1899e27620c2c1b102ae06142b64287845a170209dc45500420d7409d8c15050d0f6e10985c0873f197c2e041af8c4204ec0d7848101c50e564fd85c0835f188417c813b033606ba1c3c621070e0bd40958023075212f21c3c2f902760d2a1bec62d159d0d2e2a5812909720d2c25e43718d62080c36b42db89020b6c0114077890201da1b6c71f0e22141439243558e66170209dc54902750d2e240835e866f18a450843358a6e1452143cb630e820a1c00442298452196a18ac2e50492280a187c54315a90c2e3d28a27021e005c1a042fd825609345a8896885f710144d841eb8b3a2c320ebc5430a0101c600d803d03d6007c22d82f3013a2b6c535895d0c46129c15180070906074c3c7828505160efc1e382fb01ce03ac1528b1b00e2096c1af81f3097600e426c81d685470274179845b003a007c1518171079a071c21582fb0b7e131a0f5c03d0c520d0c62f407580ea1a720d7c35f0979035659380de81070bc45c540778a920d6425b403d803600f403b8481090611fc041809d01a609b2041c01b09ba020c5338083115a006c26e807708fe120c240858d007a03542298a4900460bac44440d588ce273c00483af074a0ecc04f8897097a05c42df812b036e114435f856c8107006c26e80770b1600f406a86350f72174c2e8825f1492104c22983e901050356456801b09ba01dc23f8483090216342c5803d1492027c0d780210a76273c08182dd03d612f440280d483d70fbc1f3803703d6175a16ec2ed134222a2164c77d134106be180817081ab065410c40778036035403b803d08ae06ba136c01d001207540b841af8c6a137423a880280ef006c01e84dd05c201dc0c7c88f004501de00d84dd007a0b84169846706b6038c0c78077001104be0bb816e81f724fc14440d5807a112400d84dd115a0b8406a81d3111e008c22b80d301a204bc49585270e1625943c940d5803600f426e82e1115a11243bb8907059214bc497807306962fcc04b80d508ae06bc004837d04da282c4d0898f039a259416e89650f1603ec42186d681f71ab407d83da81ab038c06a80228593006c3bb8907115a00f4164801d013a06bc00482fd065e09b42df89a102de29ca17ec01b007a0b2422b87d512ca22b426e8449096e149c3c9870a8593137417080e305920024011807780ee0862164c4dd05c2001416442e1875e0ecc25b42dd8de628e41ed42c988ce30a416941af81a2034c46e418f88ce28141694171895e0a2a06ac54302d2140410c81708143064c0c784b880ef06540cc84b880eb0b54164407382c6143c27d403d803622b401e858b090611fc524809f0c8601cc21885bf00420db41704073813e06bc321403d8036137403b803d0006001c0e9888f00e6007c29c885b050212dc092813101ca03ac5ff800f060201d44d286350ae20c3c18583070bb20a244c0841280e701cc00d84dd007a074c00388ad00ee0b1c0718c1b05ba027405083c701aa0d7c61281d309ba12dc25d852701ca03ac144828d054a1e9c49e82fd0e52275c2f942fd92ca309430540d5807a01dc45681d30036137407182dd01420f1c04e8073000e0bec06a828885f7268419a82ed802a267a039c03d03a622b400d80730a5e05ac48784fb012e140c144828d0e1631444c38708807b006c26e8777007a14e414884b708620d6424c403d915a01dc00d84dd01c60b7406782ed013a00f461282c7014210c40ea8009065e12dc3ed852712ca182c385403d915a006c26e803d0eee1c5a01ec01b01c60b7401e42e1888e05bc05c882c850f0eb41d488bc835f31d445d40a1920e1ada01ec09d007a00241e780a081c70b4c40287a30971))) (q (ReplayFast.packedGroup 6 0x38405d81e9082629020d2c6f3034a19d21a6c1ff003e0d7a1a5c021036d07fe23b8009079624120eac6ab0d76108c0ea408588ee137424d853b0a72296c3918329067e008c25d800f003204d44148243038a2c9c0428413110601ac06987ec810b017c04240d780be035c042c0450109076e0f3855114b5014e08b84770dce16e40fc84dd0f721b5c003832906b2240c24d8a230d0604d428c821d014221f4314870b059a07fc1a2805303b619a21a3ca890e1220a435885d712621c2c12a86d7059a25941a385d704aa20a4358893104b6084c33486e700a61c2c36b82cd080219021a3ca5512190c0e25c856d014204d216ec03f08120f5a16dc06301150436086801885930d341a884f48587163c1e4890103dd0af65ae8708850f1024334427d89c2174a13bc4e105f909ce068820988c600bc233420587860f0437241f58c5e1eba0efc3c30dfd074e15886310bfd06961ec89d30f01057e19e8714828f087c338413b8a1e26e42b5410189b6296a07ac2ef0c39027e33e823b0cc5025623b895681070b9c63440498a7e30d2017c02f00920cd400d407f997a07d203bc32f06bd01b637386b101ea1b5a024c0490e0d015e3a48aa68093015c1e3802f00ee077c02489ed12f201b404f807f0f8e0694484407f805e27b44bc82e5078e01fc133801f01060ea41ab83a316c6109c2188ba7145216fc4438095104615b425181b7029a051c106409f809200bc02b807713da25e403682e503be01fc04f87c700c6057a04fc9ed12f20b941e382bd00fe007c1d4820880ff007c1e3813a80db00bc02b8077009227b430c862d050d012603b802f0e8601dc024810100ee015c03f80570092077c03b806d078e00bc13b811f06ee0b0a04bc47709ae12da024c07700ae01242a2837b0fd22a6c3d08097013e09fc00486450ec1012603b8057009201fe16f806d8a7a25e2024c0770a7a015c01783c704e60fc43e38077003e0b2454f806d00f601fc1fd81df12f2186402481d30b2203a40f98ccf06a90126004877b06ee081421883bb009109ce0ef807700ae0f1c01783b107520d5c4bc843105be09f413982c3080e333c2c880e90e6a1702164c057078e077c0178b5b00ee007c0418a4d06ba152416d82df14ba0b0e041802f0012190c2df816f09260b24416428793da31ec4bc420991a22d8a0efc02f0ece01da0afc415107501de1048077005e020c02b802302be28b40ef88f0841301dc017808300ae0f1c011815f145a333c4ae847f04120c0c174840702920d520efc303019e16120afc28700ed049e0ef870280ef01dc053c407024d01de01780570106008c60883c7019e032c1dc87c680af1c1c0af8077005e015c05385451536186418182ad057a162c4cc855f06c6185a15ec37b0a8a11d43ac84310b7e02543228b98855b0dec23f879d135a272c51e84b8814f00bc0418077055a01dc053802f12a20a8a156c5a911e10a8e316861e853b03ac09a4287805e2e6a104c5a912b9057e03b802f02be15141bd87a10eee0e0c218858d013e22fa0afc15f05e6020c011415f805e23c403bc2bd00ed040e3168868813b14dc53d40778e0e057c04e802f00ee099c0538057199e1cbc04185c1189a084c104801f053a1c0c45a84cb050e228436c81030cf90a1e26581c5003e00bc133828708e61ddc47c8acd02062bb402d865a8207040c08585bf175e335a020c04119090826667872f0b82084c143829d038a11cc2d48023031a082455f820a853b1704116c6d7045a1a6a143cccf1819057e02b87088207071411f8bb5190a162c0af407780ae02740538ccf0e5e020c01780770a9a14dc31082f700460a7421982870dae040c341429d8a6e277c606818702621ddc48b84288467120c4d8407780ae029c667872f010600bc37085371746188417b802300ee08cc2e042878c420bdc0b68387190108ce11c822d046e19cc352868d100e05b431f409d814e015c667872f010600bc5f782ef039a14f401182a3013a0a2c07583db166507563f586a8814f1cbc02b82dd0dae029c358405790ee015a0d7c7670b51015e02b802f0b79015e0d781d518da015a10cc10b04ae07ba0eac6e70fde0d1c39941af805e244a0c6c1c500be107a0b6c483024a0a02058c33d0e01020e01780830036152c28a40838e0e020c01780b1199e05b42a38c3910d61b9c4bc8619031a17ac38186b10dae1c040cbc4c30e99063623f84a70ab2316a0b6c407024e00bc041816d01621b9c29f8979033621ac2038ccf030e313460684cf0e25061e23b8b8882db020c01782f1016214fc4358c3912f21b4c39781d4810700bc1ec808302da0fdc02b416d87b2020c397812682bf313c21541098f4e042400c408387b21cbc00e802f1716020c2a582e705ea1c1c39584c1035d02ce1108738816300bc29f8794805f116c22c802f0045029e11087ee805f029c0178add003611fc2a3845908aa02c2053c02f126e11540af8057016610d466782e70a8e116c31681ad0efe05b41c8856b014e084c24c415f86fa02ce22a872f016600bc49b8057024f1c0c264872a81671154397802f0166333c383802f08fe2b5c2a3872b0b8213043b584b902661cea081c2370b8102ce2a386250dc502c60cd8197156a2db4280402f857a00ba053c31d06460a74156818701620b0a017c4590a7e) (q (ReplayFast.packedGroup 6 0x7d408741838bfa28742ff410f8b4a165c35184e30c5e145c2fe85ff03061f441598393071e257c24d8acb08fa043a0c1c5170c5e17fc2fe84e303060aa43bc830106a5060e28b862f0bfa02e42718899057621540c1847b110e257a0fac517070e18bc27181f503fd0e2e23b88fc870f165c3834383836e15b2021c04300110df644883388617078c209415588ee289c0aa830b06b23222126c3b30411061627185a282a71e641c9824c80d30d7c5ff880c80b704ac26f896917be033c5a88bd71492120c25e806900b62ffc0068185022a054a140c24b1859068614084bb142a32240d0437b8e96111a144c1c705110dde15e85f086e3162c27d83ad09fd0da62c583c9078e13ec280838b06fd0bfe00f802105fd0c0603884410c5e0da2065c2890506032c180436b89d217441fd836a86d301c4220836900fe10cc1b5c6f507861a6c2d283d507a600fc058896f0cd10da61fd8a6d050d0d9e23981c517960d9c576807b160d0d9e23b88791766127206ac3f501aa0fc2092c4db02490d1e23f838b172a0d1a1aacc29097e0d3c4024351882a0fca1a7c0d31289049623b8bb481ff049407f834d89be06d40a84349982630221a3c4ef096d0b06160852f08fe15b432684b6858314bc00a850d0ada0e1416043458256137c17e430388fe14e43168915163e0eac5858bdd0f390bf623f8a4685a7199433f83650dd10b0623f89e2854f090450f429d8b26310a0bec39310a9039e63d861b0766187203fc62f01ce01c403f40e7854e17fc3008397053a071c00180e70836006451080291489039e00980b7156501fe15385ff0c020e5c14e81c7156e05f400c807f016e039c559429d838e0a9c2ff86010f761f9c29180ad197a04141a442938c562b0c5aa8ad3004509ae005836884b3206c295839d0959093628884790ca907fe25185d303d217fa0f9c4e90fad07ae225886283cb18cc4cd41db84b201e20d5c1c517690176030805d031e00220d2c4b70b1616ac52440a1834a028429d855a81ab0fbc06882d2805b0b8416980d107e9000603c802d04860002062c25b038a23a450f80c501a9055623b887f142504761588517166d044e126898880db01e412c8243005a00c426e87b90e022954036407980f200c4455893d09ba00b43dc87090dce044c0188701148600b408e89250e09047626e892f08fe0f8c4834079806200b452183fb115624f405888c680a31b5c3418669046a01e2016c051048622ac19b81c509ba20a421980310f720af40aa840f03b606ac17e8bdf023a00b452441db8b160f343bb8131142906ae15e8071038a090c4148ca300f608343f681ab0266032c17f41ab857a01c40e28243086608343f68133105610aa0aac051048622ac15e8071066e071426e8829086600c43dc894d091604740d5815507d2115c4d9820c8357137421980510486071445582bd00e21ee44a6848b085505560e28243139e20ac58d87ed02622d9c00289c6823b2f7c215842f07d20eac1394051806213743dc805104b222ac0ed893d057a0f1c0388155181a24bc1ad811c82ab014412c88ab09ba076c35882bd00e21b140df843b0af61ee404285e1001a10cc33986e10e52087c2d9860b0a4e215c26e8155172212f40d58a4906ba2b7c01141db80a2096445584dd057a07940ed870883cb162c1e683cf0012049450a41db89ba0144018870104b222ac15e8071127a1ee436b81db023a30320edc6c5057a10cc0f585030a0a1094382405188660524028862f17a90526219802f0c520a4c15e4001800201440188c9509ba198438086f50b420f0c07d411d88fe0522028c4dd0f7200c449e80010cc21c2c34187010e12076c03881e508721ac436281bf0b6619a436b821f0e020d14028811d01620a1c00584d306ce0dac545839b0ca10796296806c83b713743dc87090a5a00c4380893d057a01b207dc0b1050e0f4a036c1130be22494281870508fe14bc55884b9053a13ea000c03109ba1ee4000807113a600942ef86d70dda1c2a012c1c70c5e0aac15385ff102e32f405680fa80030094000405580da1b12012c3c10dcd000601884dd0f72076c12d88ab0e161b9c49e8a0b12ca2324341870101621ac436281bf0dae08742c483d7068a0464135834f08de009408e800100aa19220edc4dd08260d1a0eaca39005e081206bc33d1339021650387271985014e54383d7067a1c4a023c047016e181201ac46d067a134c53b40318062041426e800708ee1e92018c47709ba00c401a88290486071417e80531426061c1ad832906b204cc209800f0936008c06b882280a707540188551010900d6018803506b6075423b84dd006200d4194849b0aa2061c02986b0806b11dc26e809703b600d20eac03108ee13742d188c30ba600d4194833110f207942c8403188ee137400481cb02f207fc01885a3006a2ffc1af81a5026a0a020d2c0a110f900d623b887f012d00c60ff847709ba00240e581790e461ee43178591005600c401a88230032126c1c681a5060614e429d835f167d06960e588290486104c0f883550e9e0b0201ac4dd08ee005401a80970aa20d0424d40358c5e137423b8009039616441e782bd088207fc31489d3174200d4018802b077e05e43dc834d06aa038420080bb054a0d440f9824303aa33940d2435584b6035420243518882) (ReplayFast.packedGroup 6 0x17f40c18307129d01fe012862f0f7e00d4209822300ea274c26e895307f6092427483530a4e153c2ab89a70bfa10cc042807f0a6608040f080af0c1e280a057c07d05a102160cf819d056201f4107407f8046017c1718a0280eb009401a84dd09d2078c574807515c22a3418a853d04e501d60128ae900ea008c3b381e30892085a03ac1e3006a009408780e70c5e0a14174854f0b02282c0e9876d089210cc46581fa804b043c073803509ba13a41a9807f00ea0094042815902920a1c074408580fe00d43178049010a06bc54a408580fe18bc03a81e301ce00d426e84e906a61124209880101fa0212012c07500fe078c01a84dd09d20d4c3178025050e104c04285d504c603d4224813c80eb01fc0f1803509d20d4c3178075004a03440578449152a1d9c17980f080eb01fc0f180e7006a137427483530c5e03740c6815f00e90636111803509ba0d4c31784691282283c2858531144a13e20afca5102be149c30c844916e5057e260875282b3078c01a84dd09d213041a980af089214544248527128201d43a98a5081bb01fc0f1810f01ce00d426e84e906a6052406e8a0b01d3232c15a40dd8c5e20fc5ea825b03c6088c01a84e9038a01245f081b703060e3c2b7853d01e2308c0c640d181ea093c0e682ef041603445f1407f81ba00d426e84e906a618bc0af815900fe090c40081c5165e124417d80e901ca1ed41f2859080ff037403f822302be18bc14380350242039c274835303aa2b6421988fe82b3088c01a84dd02b1057e06e8223006a1374317884502b3274c63f412186a61c0206ec3530e0218bc06e81210c7200d426e84e9076e00d407384e90c5e03740908639067a043c0ac867705ba196a0acc4c50d350486111803509ba13a4260835302b2048435387150d1e1c740af88e082b3043c37b86810df2056434c4121806a1374073822306a618bc09082ab1416274c2198c3f141623fa090c03509ba039c274835300ea112c1c68b730d3e1b6c34388d90d9103f65b9813881bb0c0401a84e906a619641a9803509d2137411180dd0e021ac434d803509d211ac19e84dd18aa043c0738353037603f434785e50b1103f60dd82d70242212c3cf40dd8d021abc37c86ff0daa037434c40e7844600d426e84e90b0e08140f181df05a60c2c07383c30d5e048407e8c9f0b8e1b5207ec3c301ce00d4111820503c613742748353031601fc0dc40e7806a1374111835305aa13a410284c10c5e18e407e80e704862cbc07b89fe81fb088c01a835305aa13a41698583098203f43d6430b87861be216ac3c30ded0b4e1e1868082bb005c009844311c5011e43381c502ba011c3e942d18c1e0c8a10bc03509ba31fa0fdc0af006a13741a9869d05aa1acc38681fb0e2a078c3fb86e883f70d4c01a84dd0e1a16dc2748685042e04840fd82c705a2059c36340af806a13742748353015e078c62a82d30d3a1a1435986d90e1a2cf438a42d385a60c0601a84dd0e050b4e01a84e90d360b4c262867c85a71a6c358803509d219e426e80af03c631541a982d302be1e7a169c1bb059a1e0c111803509d2218c34040dd8376085c06e40af806a282c26e8353187e18bc05782ab0866282c111810f01ad02be01a84dd09d20d4c36282b514a21fdc05786d2856b1b1c65f870c80eb01d43744223806a137400d418b83161aba0fec9650f61075600081b90d621b141e181bf070d06e637f86810cce1b0c35782230df1062e37b86810d3207f433340e787861a62042c2d30d2d013608787b0806b18bc0268301102e00d430082b517aa0aac18540758d2e19fc36088d90da5013603a83bf0602205c31780350c020ad41558aef01ce142c2e883fb17aa02ac28e804d010a062c20c86f4810b18bc01a82ab17aa0c0440b8601056a2bbc073808500ea142c28e80ab077e01342f181df0afa183201bc03700110136026842f08560eac1c08481128501d618088170c5e00d430082b505562bbc073850b0bc625c45ea8691051a0d4c1b586b10b6607540dc807508da1b744f2866e86d715e435341d5821e28ca073c62f006a2f541558aef0602205c30082b50a16181c0f181d5021e00bc100862f01ce1a441a9839a84df17a418941b984de1a7201ac3010a3e1df4219862f03720dac01a418b86a6043c37a80b103150e6e07882850a6e25045fd8588850b186c069861881e3008c104853f0a2902b60568ac1050a03c40b7431b91960c6a1cac7010d361a0c1b2866880cb019400443918b621b9a1c6ca0d19390c2e1a9869b0d061c0436b88d90d8900d618083530a16140c3828683006a1c020dcc62f0ba2174c180851f0efa0d4c28588170a06090c03f81e710a20c2c0dc420197b21b2c2f686fa837300041c68387037232f407b82011282043c2468700871b0f0c37a438798aa25042f18313821e1622180c62f0bfa17fc05c83010f920062180c62f0ba602e400b8bfd071e0c4c19c830103ce0aea1a9c62f09c6145c1a985d30bfa17fc05c817f062600641c9838f12be053419c417d82fa17f21a9c51709c618bc2fe8bfd074d00ce00e8032863315b418c8568849b093430d42b1835a2a120fbc25703ed02561ad80948553001c23e8784808f07b4023410f821e07d20ffc255056217fc0aec2b1102e147c2ae815d138107d62d08700821f043c2ce8708821f)))) (q (q (ReplayFast.packedGroup 6 0x186a05bc0b7057207c20c2c62903090a16514865315d909f6010853d070509de0858a7c84eb08240118cb90c3909ce19c83a706960ef2136c4cd0e0504360868c46832f216c5eb8b770045047e23d847d0bf1031635d8713032e1c6a042c11f018a0212082c105106507ae0f586d684c7133c26a868484bb02cc14e42598902120c033411595d6009a047c08f0229093e5f6824e83a318b403f81d0849f17e40f8415d82ba1c020e8c86b0045055e30d861918b6256a0a8c04912b5024e12580928103042c12881b509ca11cc0ab815102d62be466b8495001a0204418416b84a2139408581b502ae11cc15787a708f622342fc800c811707140958c09047e201c5a8808b03e1023e4dd85ed0df901060b581630082023c1b980188197007400f81d1019509260128706845f1d5435841e585420792115c58b0e96039424e400980120062114c00d1125088e29c8348842f07345e64205838a2d0a100c24306ce20a209ec595027907fe41085f0839314240e441f3838a2bca043c25d0c6a06d427481f303ce055c072808683b7076c1978551065212c20fdc4790ee107e62728af083c70eac19584a082b30a5c2f78269152e209c281852f02b213ea0e4c47f039107860e28b31151e287a0efcce3061a082a0edca290b2107563ba859083a713ec27f83ad06fd074660d8282839f162c3a584b709720d7444f41cb90ba1b120e4c52f09f506e600b8521168d067e0cf8310811317e431f8088835f18a41a181ad80fe25220d3c0710d89068645e8653040e120425f419389be04ac25e418d97ae251a0c5cbc50539060e017801b000201c401e8c3a82eb0fd42c587470e9501761ad835d00b9059e20389d882bf2084384415d844a2aaa064c15d0192000a0aeca37019200120acc2fd027628f20aac44f059e18320a4c24300f101662078058828313a45ed41158d9e045401789ba827b13446264039807200da045c4810906009a02cc0590115048e62b817481f716bc12c40df821e03ea05fc52f0559028e54e85fa8133064c2524093839e0502042c04104d900060ed8000802316640084075838a0a9a025c54111a90026049800880830264004402b80560022014c0290011001600280a28007000c05140358ce6169c3464015838a0054153806316620bdc17a8aa312b6302c23281370082002200ac58b0b1e0f2c3a583c9010a0834105812d12020b941778b8312b6005416180bf0ece319a00ac74b0b1e0214106820b002a0bdc1e582e5024600d402580df080a1c1c20680750e7d00562c7808504160f2c1068b83079224042c58015017f1e941a084a10ab201fa042c0850e96018c5c380630cd2102c34d40858e96018c5c38035116201ac08783c90796163c33886a3010a1b3401f80bf0dbe23cc172872514ea293c117868a810b00bc0fc82ef136a021209cc62b1586186430e8545129504562bd89c90d9d03163ba88388117018c127800f0922031404540d589b228244b784d908ee21440aa8a1b0341034e1ad80d480b3093c03180590b1e2e1202cc24f081e28ac3a2835d022a034c09c858d00b104564de81148273103c3a2835d1456034c02c87a3039e07441aa411598520fbc4954087834e045400b83a6807b25cc012802f007a043c04340338b1a072401941218d361c0449c86b081fb0d6c4e1407b80f600bc0128c2480f7009403d40f184c209f203dc9dd00f61c82074c4e3126100d601a874b0b1e093c0748141001d03a620783cb049e0b6a06ec0e9078e1bd434d86d714ae009415e80dc81d300d4073c635140102be5ae88ea806b00d41e380250bbe0af4057869b0dae03764758708815f1a6c05789f70792162c27187a501ee25cc3348683052a1ac2068c68306ca1c02057c973072902161458bbf050501f62c7858b04ed01d603a86630452197203ac075045e08ac33e40758d2a08d433b4035804a0f1c01a80750c5201fc5c18787010a0f84424807c810b174453f85d480ff1174323407b8bd21bf203ac07b08ba01d203ec2bd021e080420e407b80ea117c56e802280eb18a430e405f97060d7445e4047937610a201ac03508be117457f40358c56187417482e70c8e008a019c1c5039630a44404025806a009408780e70c5e04840198c9f04be282c03d8a350bf900ce09080470066009401a84dd09d20d4c09c805f0d222bf44d3405f86a600d427484dd008e04e4090846b06a600d4073804700ea13a413a80330446062c2f284dd18aa0c4a023c035004a13a41a9862f03fd00ce3178035004a092403d85fd0f7e088c26e84e900be18e401981830f320e3c0238a0307d201ac1f5802315720ed42ab8322808f0d4c01a80e70c5e017c31c807509d2009412484dd0922011c13a822300f6269c4fa8c71021e0b8c0428bc91282204a03dc51d0aba1f443ad405f844600940ae82490c5e1efc03a803508c2104c03f80af00f601f402f88670562008c06880850a3a15743e8832481a318bc0128249056200d426e80750f7e0fec08780e7044613a41a98167063e0c8c3e885670aba1e642fe8be7076a10cc4a0820103c20d8c0038137085a0c6a057c07f004a0924111803509ba13a431780af0bfa060c042838f140606b463e40af804a18bc3df8413102e036c01a855d004a0924274800f0c5e234c49d8324810b0094111862f0bfe) (q (ReplayFast.packedGroup 6 0x324002807912b6001c4958087152a007c11588a2800b0004384802501560a340e682ef041608440178021003a04b409980050e960d841fa80d70482105206bc001005e023c62b8c04819307341778211019201e40ce82a717dd03260e682ef05160844017847d01ca021c0668a95093901e609b8537012e2fbc1d787d5004501de000828d039a0bbc105808f047e315c0178c04804b0bbc0e6802f004a01e41414025804a0bbc0e6802f00ee06645f782a70ca60fb423d892880ef05c40b780130191009617781cd005e01dc0b2802480ef2ef404340258e1201dc5f7802500d62f4a012c7091416073401782ef004a2ccc10987f501ab000438340778002073401782ef004a2ccc109895b00ee1c1a043c283010e0a2a047c0d509e2023a06ac02f0e12176c38540d18e5a2762065c16905d6122205fc0010e4a043c33986e1047223bc37840b18a6e064a057c02f0de900c62c6803081531c2415e81fe814711fc0b48ab1068e075a012c0eb00f225f2000c02500021c2204fc487164501f623e8477023e18fc120807c80ab14c431280550c35024631387c0810718b4048808312b502463168ad103a1021e055800280ff08342408b8306b212fa03cc091051501064cb81d2801305a40b1804100460dbc46d800880ef1cb43fa40718b021d9c5c1403f84a200fa036c24d10d1016647b876680ab0bcc17880230a7a142c3b383ab09fa09c42ff4051922614dc3f28193075e2e0a027c8e5013d00fe085800d14e100f608f888c80770a4403b4031890612042fc82328037195c0d6400b83420fe2000c0010c6a002c50080310e16006c50586e700aa01fc2d884dd15ee2862018c01b00020a4c065807e80370004005825f003618d4423401b80361c14380846d104202c4505859d006200f45bc8682806316745ae80d68037002c073800080170004005869b04aa2cb403c801b0dea2d7406f400b8cd2000401886f500e21b1414b80ef0d6227dc00540318cd200fc1438a8680170034334808701a1000652a86d700021a6c005804f00760144018807e80a3000434d804f007618a436b8299017e1c0c26e8a0901e21a6c34186b10376048201dc62900da103c53680590075013e3858051081e013c358814100b1013e00080dd0d361b5c52a87c28063000434d86d714aa00c4027870b00a2044c35882cd05550146000869b0dae1b9c02a85b100a201c40e5405194aa02ba027c62900da0352018c0010d361b5c52a800b814601c40574001800200c400084e300160614314843b01d22144209803b835e049a005c00109c61b5c52a870b015203e412181c500361bd407a82870cd21c0c2d782a90dae11340aa80fb0d062bb40278051001600ec11a80f681f7090c0e28179021628fc5838aa50c1503de1218703027e09b4100828501ee0c9c08d814281f3138c38185af01520034143866900361bd452a86b109ce2ec410f868304da002c0a2884b023203ec0aa81a303860b2413540f58dce104c0f588290d6102a6330807e80031b5c52a859d0002006c38186f516ba02fc07a870b0b5e037c12d818100b21a0c3588bb1043a080c36288a70151037e1e180de81eb02fc1e18629108a037a05fc6e700aa1fda000c0010c520cdc0368927100501fe02a8c7e80fb3214576407b81ca04da036c62909ba14dc401806d0a2a01fc22f83e7031901b631487e480ab043c03e80550bde01ec30389d3003601c403686c50d360a5c413863513ee26440fe407b80aa18d4224870b005e09d45ae86c500f62cb4452869a80f71c2c017807d16ba043c03d407d8892015409c89d30e16006c038847f0d8a18d400084dd0a5e0bf434d813b147a07240ac405580fa015431489d2812302ac064407d8dae00bc38580710d8a01f43588965012213a400d82ad0d362cac11781170a4e0bf425a803c812301c4362807d0d6200bc4b286d70d0603d415682ae80fb01c43628055089201f4382801b09ba052405f852f08fe0bf434d8b770262008c3bb80f9012103d65a4869a80fb1b5c017870b00e21b14165890b00fa0524130407d8dae00bc38580710d8a0b2c02a84e9003601f41a2812b007a03d45c881db097503d638280f50e0611dc01e40f5805e2474385405588920154382884913a6069c02a870504ce03d422488490e16168c34d859f15de060a07ac6d70892015438288490e16274c13386b112ca09a434181e70d36085407a801a84d3112402a87051092259435886d70e16099c10e82af01eb0bf408b87fc80ab112413489d304ea1b1407a86b10dae01543418335055f26ac381426981ea1ac436b802f0e160b34134869b12160ab6087806c84d301540ec826081eb099c2d180550bba1124087826113a62d7407a842884c3043c01780710e161b140c1c3910f6101565778055005e13b42f789650036060c1ef87bc80ab11244e9805504ea1b1202acaef04ce09a42e9826100a9099e2248267055a09d630e861905e614f413a42ad80e2274a133c449055a274c26e8266855b137438182ad0e06112423888490e090ab626086e708921864293875285130d5c4b6420d8c7e0832065c4dd093d02a60e381f103de24fc14480cb192e02a400180050bf101ee03d81fe8227103c0898058855716cc155860b022e149c0c342ab8b662b12153c021003a082214ac3891732) (ReplayFast.packedGroup 6 0x1d2029c3c300a5004e00980ac80a31894028407d88f601f2061c4170885000e20b8002817b105c1e840a5882e029204dc09b0de902ee21f86f4817310f437a40a188ae1bd2036c4530de9014e0fa80528043008405040598c4a016201ac2e500d9009601a8024815b02e405640ab8482078203ecbed00f902a62408c16813f08fc0d5409d88fe0c3a03cc24b00f1024e29b8186810f11dc08040859786009202dcbd700b501e603180930e9604ac5ef820f0b1a28a41ad8c170aee0fe202dc4df0256064c25a88110666163402d400180020d4203bc00106d901ce0008a6280ab00045fb404b80021042021c0010d1500ee00086de805f000438f402980021ae2013c0010c6d00960008724803b000420a401b80021a8a00bc0010e31001e00380550076005c00d8a0b07fa035200dc0010e321c6c39680010e32125c4324017809614c40438029013e1d2c013801b01aa00ec0128055000e007400b84850b8a0a2200ec001005e0af40e3859b011e1e1c310801d0189005e0008531010e00a404f874b08ba005c1d183f107f22e0420a4017805e015422080170052012c0c48531010e027c3a5800703aa01cc00c804315ca071c20181f1029e05342b6407386de0cb41cc404b8002001c02a859b004a0c1406a8029004e1144023c4070b8100a60038055004a035400083050b3600bc15e8709195a101c0d84027802e14c45f780cb12b500764538076802f000401d808700aa009418280070b36023c298802f004e008400e8cc10096011c0b4882f09f613f4146858d090a0dfc540801705da00a4088888d057a084c24785f50e49011e000804b0076009402a8007005e01cc03c804700ea19a438387090472062a023c001060a011c35186a5178a0212023c001060a166c02380010e4a1b3c389828f0d1901e602a802f057901ce000859b060a01cc48d848e80e700042b186cc809700040138021010e14c401d8007005e0bc462d81910e7a12141bf838509d615b2013c001007601540128305000e166c298895b0c42009c0258787170621d403984c104ba000466440738a62009c0258087004a0c140178073172a005c1c2838280e714c401d8087160a13e2025c0010076021c0128305000e14c41d483a309d613f42b6817704f9009e000853112b6188401d808700aa0094182808f000e012c03c809f0ec62fbc3c3874b07f201cc2c68485146e009c5c080e1198e1a6c091809d09fa0ed413881630776006455480ba813b01cc2c68087004a0c1429883a109ee15b40ee827c80e7021c01283050a6213e4039809c80f3012c298895b0c42021c012830500f20be463d834f06d2162c3a5816109f206dc05e856c80f314c4310803b00aa00940038b83015201e41fc40a9810e009418285310b161d2c1b884f902c202761d0827c80f300042cd806301aa2394247404b800200ec00384ea8077021c298802f013a027c558803b0ec6256c502807917de2b2455a403b80021c1c2988087009611fc01d84c100aa001c068403b807612da04ec001010e012c298847f09f60154003802f013a28f40ca80eb002e2e5449784c109be04d4051872f13b20352051c95b0e962a64310409d8002015400382fd0982059c3834099961a1b1203cc47f00f1021e000802f0a060154003859b011e0ddc38440798146216c011407792b618544c2402580f200040038055004a1c4436f80770e3211ac01786f501061bbc1e28531151a2fe42cd808f07b9015629880550c4a142c5078773010e0acc14a87d0810f189450780870a160154298802f01720aec0bf817b00b22eac242888b1781021e285862500aa14c441f85ff15b20a5415b408593f60a72012c02500f32c7c36b40258002001c2cd808f00de14c401786f50dae2a3404180770e061ac43738701004a1b1203bc0830c5a14c404e830317ca0822020c4cf0db100960df88d68013000432f86b9028e1b7a003c07700f2001c06a80250e5a0024177827104f61cdc39f4009800201dc03c8041000e14c4284809f08f213e40048025010a031c25084e5001e03b447681e9054a07b420880c2810b14c4284847909f200bc19583ab180d01e600385310a12027c23c84f9001200bc16f862d03f21f8415180ed03c5010629884790a1213e403b8055000e027c0048169005e110403c862105e609c413d802301c220e41bc836f005602ec0204079805e009408780d50e5a11e4298850909f20eac1958ba3018d01de23c85310a1213e40038b7d06ea130446f80d4804b035423c85310a1213e40ab8077021e2df401280990ada1304132402592b614c43108509000e11e427c8025186231ca012c763013e05a4011874b12b6009203bc5090a6211e40ab8625010613e4003802f00ee18842f5807905de0bcc04f827f04e2008c070874b06f20ea41b783f9088201045d280ba80f314c403b86210bd6142423c84f9000e2aec61884a080ef1424298847902ae189406a84f912b60264000840d16fa15b426084e50ae900961bc83a917020fe2003c50903f5001600080050b3600bc04780a8800b00940e682ef042200144be8a59032a26340b78017002605dc0e682ef042201e40a581090b1611ec04280230a7a2fbc1d2856c800b0734177802504220014075819504f205c2002c1cd05de0a2c055802504221c24017882300ee))) (q (ReplayFast.packedGroup 6 0x84c0248051009e015c0e2806509ae03040078027104601fc022804b01190196024872d018a0014109806b00a21a0c11b813d0db1014600981c509be04ac604880705fe2d44067818d00ae2e32024c013000a071403580c5042601240278a1f015a2cc417f882b02621d2c03187e300e901260288012800b01ac0028065018a012403980948093043c035800500ca1cb402440658026071426f812b161e06d4111819301160c5c034404984c63132002c70b00d603141098065003e0124002406580260714032400580d601e40628213000a0a1c131808e800b004c0e28a1f0f522cc403182c7026200143a58449181501e626f81b500f101ae043806b0171032e026822100a903261ff81c080fb004c0e2807d0111024e33582390db101ae04380c5012601ac059c04d046e0092035c0c5010e024c0358c790d0608dc26586da80d7004c062804f080e02cc589806a8167101c05940938026043c0e28087018a084c2038c4d0982125c0448507021611ec04180910682128a043c087006900be2c9802e810f101c0438593012502ce2c98bc518990256341823b0cd1024e05b8c4c810f004c2038593010202ca010c01309ae0aa4010403380660dea016c7f500260aa423b83fb0e5a1d2c04a802c804f009c1be8272804300fc26b84770c5a024c05f802080e7004c11e81c5007e003c26b847700e6034442d804a807f004c26b8087007e042c0b581f71045008601081348187101c3fa4075802601d45988131100a17e465940c1802611dc391409981321b5a05fc5371519022e0458012817b0a1c3fa408992c6004a02cc44900b101ce009823d08e601f406b8823021a126c19f8088808f0764009c047017e035405e804700e6004c4fe40bf845a035205ec0a701a902de05f8702814710dc017405f82521f3a023c0d500be011a050c287073d00460088b00800b004440e40038006001204fc00302bd014e00180528123000c48f408f800615d2041c00318cd017e0018c5080b7000c292405980221822013c003004d015600186ba809b000c3704043800619ca01ac0030e1100be00885f6804b000c346401b8a060b044104013848a004c006812b00b60b8c140401789be14dc31681b5158e15c41d28618802706d426f88948023023c001c00300de0352001c0d5013e004408e8003080e017c341815d0d610046124800300e6017c60e86828007027c00181c5047a027c31980a3103e2ce405b83970185000e0088003004a006c04f86330a2e004c36281bd014200bc02c801708e2020a008c69b0006010c04f86330a2e015404f86330a2e004c012805f00220b9404888fb006a1f441c981b9017a239a021c09f0c66000c28b801300be010c060804d0d2503060018043013e18cc28b801300be0042050c09f0c66017c3dd8a0f02a61f4202cc517013e18cc02ac4d708ee05f41c540139306027a001c09f0c66017c19d80d500b2036c06c82a105b218f40e680cb15260094060897f050e03241628321036605bc079897d18320afc001801300aa157442d80a081b7027c0f280d980b2010c06a833b00be2dec008c70b00221b1202cc09f0c66036c06c82a105b218f40e680cb00b2091c55780c104220b1419080eb036605ba06cc0d50e5a027c319805f01b20b9434d87e511722f143d940db81aa027c00381e501b30cec02f87b10d261b0445c87ee8167125c626405f813e06d4059851709ca2b2c04f86330a2e0e9c1c7857e80b3027c150805e804b027c31980250a3e205c02c887280f3091403c822881af094c06d804501190196609806481a3304c0ef40cb813e0b6453c40c984621a0a063c1c5047e0492062c10f008d027e06a8407016602e408786d70e56170445084c1045a08dc334868300fa027a05cc407021e02e205fc4cb0d0502ee02785c081731b5c32586b0816702ac06a40858dce021448c40b18e021c0c20388b48157021446f40a980ae2ab2051cbd5107e0162050cbc50b8501a62408068812f088414f40298052310a042c4cf0e0100ee06a86d704421ac2014c029123600ea041c3c304dd00b601683f080ff2c9c411407786ba0e940d2407384360352038c0d917ad019667188850415012623b84d7032d00d6316858d08f611f40418035009204dc032406b848211cc055406580ca084202cc0bb00b1017e16c8283042e172418e897d025d016605c801880ab18cc49640519812201c26f812b05fe01ac0cf818f0152194a015c0a100da008a012c5ff0bfa02e43e8400b8a061a6c005802505ca2e0c17a80510c4a016441e81b6804b303c005c00700161f945c18549101620241d7809700ee208449e80b10de2021440c400b800e140c34d80250c26002c02f807102be09043098b83038a02bc48b8087017a01fc103805500560d6404b40718c26002c02f8b8305ca140c03880970746021c26b872304f9017e17a8b8306ba017c05184be8017184c30a8b8305ca162c23b805700e20d740054071904202fa02bc48309020714120863f17be00c2012c0070d36071402b802508ee057a02bc611149a18845c580570045009634d80070a6e188460481c500e2009425b82e10b220cc41af402589ae20840124071838a09040ef82e100e6130426b807710421112021c62502a201c2014c0b300520874021403188ee00c2056cb310336) (q (ReplayFast.packedGroup 5 0x160058003050e00242c980050175002e00880098b260004055801b014e000c00980a0800f22840264005800200540018019003a008400f81150fe1000e01a8009000200340038003002e0014005891b001e135c016400f8002001400b800b016e003a009c0c7002500860f98012803f2e1c009401d8eae004a00dc96b0025006611e8012802f071c00940158536004a007c013001a000400281c70012164c0038003001600a2006c0350026001400081c70016003405b84770982030400480270a32056c10980c2801b101c432400b8026095c085803d0111001600880350012002c2038865000a1fd2005c4070e56004c12b8001038e130424b89a30256015c5a84009802602ac129800102b6071c14d81f1020a17e419f82190a320e2c05b88de800303140078001009e00240058013190a141c05a8aeb0106042c048834104ed002e0058001001e031402682390085002e062800f0002024c00584cf10c9002e1438001808e031400780190002246c0598593001a02dc0058098801b00640628213002e003c48d8001001a005400940198026005c08780c50426042c01e800f000202bc03e84e51082032c3d3850303ee0a340514017818a005c0008007013e003c05981f50131005e062800f002e032c0fa8001000e303200bc001080e038c00985370151003e062800f012a003c2038001002e008405b872a802f00d400780c5102a004c00087dd00c6001c081809f054e02fc0098001015e08140e28437001e0314109807b03de0a34017400f8026000400b808101610036064872a800b025c0204001818a001401d80130036001406289f1001e0034035821300620004396804b01ae25842608263018211cc41180190716224419f85f9049e02340388318803701ac000803f0109000600980c5000201ac109801b09ae11cc019401b8002004613188de801b009411280548003004c0628005003e0114035803f042600dc3a581f5036a137c006801b00be00740088023005605d42d6800080571d2c033825901a500461ae83f1002200aa000c01d050e1d2c000817500560d6c5028053019a00e2022c055044e010a00fc06b0e16004c26f80c5042600dc024874b00de007c0228bec8093018402e8b8117ae270a00fc0c5042600dc00f8034806f03fc009401f802600fc0da84df0036007c0628213006e2f5c01180fd158e027409485f9069a07c4083830902e606a201bc74b00de00dc022c35b01fa0fe42938058806f004c0fa85f9006e004404d401f8026137c00f853906ba216c03b816d039e03f442781a50b1a15b45c085f9006e01b402d80a4800b004c03580c5000a) (ReplayFast.packedGroup 1 0xd5000600140218007000a237c00080ab0036135401240058006002400289f10179))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h64 h100 h106 h112 h120 h122 h123 h125 h173
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u42 := (R (R (R Z4115 u48 48) u106 106) u112 112)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1350,(R u42 Z2227 42),(R (R Z3207 u122 122) u125 125)⟩,⟨Z564,Z1471,(R u121 Z2528 121),Z4039⟩,⟨Z875,Z1585,(R Z2752 u125 125),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u70 Z1099 70),(R Z1901 u69 69),(R u57 Z2924 57),(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1382,Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z627 u69 69),Z1511,(R Z2592 u122 122),Z4058⟩,⟨Z907,Z1637,Z2796,Z4160⟩,⟨Z1158,(R u71 Z1988 71),(R u57 (R u42 Z2954 42) 57),Z1158⟩⟩,⟨⟨Z450,Z1404,(R (R Z2376 u106 106) u112 112),Z3372⟩,⟨(R u71 Z714 71),Z1531,Z2647,Z4080⟩,⟨(R Z973 u148 148),(R (R (R Z1741 u66 66) u100 100) u106 106),Z2843,(R Z973 u148 148)⟩,⟨(R u57 Z1231 57),(R u57 (R u42 Z2067 42) 57),(R (R Z3075 u64 64) u188 188),(R u57 Z1231 57)⟩⟩,⟨⟨Z507,Z1421,(R Z2429 u112 112),Z4018⟩,⟨(R (R Z790 u72 72) u112 112),Z1565,Z2682,Z4100⟩,⟨Z1037,(R (R Z1795 u67 67) u100 100),(R u120 Z2900 120),Z1037⟩,⟨(R Z1294 u154 154),Z2197,(R u57 Z3112 57),(R Z1294 u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1370 u123 123),(R u42 (R u36 Z2238 36) 42),(R (R Z3232 u64 64) u191 191)⟩,⟨Z577,(R Z1479 u125 125),Z2537,Z4043⟩,⟨Z884,Z1617,(R u120 Z2780 120),(R (R Z4145 u48 48) u112 112)⟩,⟨Z1105,(R u70 Z1940 70),(R (R u57 Z2929 57) u185 185),Z1105⟩⟩,⟨⟨(R u65 Z399 65),Z1386,Z2324,(R u120 Z3295 120)⟩,⟨(R u70 Z664 70),Z1516,(R Z2616 u179 179),Z4063⟩,⟨Z931,(R u65 Z1670 65),Z2817,Z4167⟩,⟨Z1194,(R u71 Z1997 71),(R u57 Z3001 57),Z1194⟩⟩,⟨⟨(R (R Z471 u66 66) u106 106),Z1408,Z2382,Z3385⟩,⟨(R u71 Z723 71),Z1535,(R u36 Z2655 36),Z4084⟩,⟨Z980,(R (R (R Z1745 u66 66) u100 100) u106 106),Z2849,Z980⟩,⟨(R u121 Z1251 121),(R u121 Z2104 121),Z3095,(R u121 Z1251 121)⟩⟩,⟨⟨Z516,Z1428,Z2488,(R (R Z4024 u48 48) u112 112)⟩,⟨(R u65 Z828 65),Z1570,(R u120 Z2691 120),Z4125⟩,⟨Z1045,(R (R u36 Z1824 36) u164 164),(R u120 Z2906 120),Z1045⟩,⟨Z1306,Z2203,(R u57 Z3122 57),Z1306⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1374 u123 123),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3245⟩,⟨Z610,Z1485,Z2568,Z4048⟩,⟨(R Z894 u66 66),Z1622,Z2784,Z4150⟩,⟨(R u71 Z1144 71),(R u70 Z1947 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z409 65),Z1390,(R Z2328 u125 125),Z3303⟩,⟨(R u70 Z673 70),Z1520,Z2626,(R (R Z4069 u48 48) u112 112)⟩,⟨Z939,(R u65 Z1681 65),(R u120 Z2834 120),Z939⟩,⟨(R u120 Z1202 120),(R u71 Z2003 71),(R u57 Z3011 57),(R u120 Z1202 120)⟩⟩,⟨⟨Z480,Z1412,Z2399,Z3689⟩,⟨(R u71 Z730 71),Z1547,Z2662,Z4089⟩,⟨Z999,(R u36 Z1752 36),(R u120 Z2887 120),Z999⟩,⟨(R u121 Z1258 121),(R Z2112 u106 106),(R (R Z3099 u122 122) u123 123),(R u121 Z1258 121)⟩⟩,⟨⟨(R Z524 u67 67),Z1456,(R u57 Z2499 57),Z4029⟩,⟨(R u65 Z835 65),Z1575,Z2730,Z4130⟩,⟨(R Z1054 u69 69),Z1883,(R u120 Z2910 120),(R Z1054 u69 69)⟩,⟨(R Z1318 u122 122),(R Z2217 u123 123),(R (R Z3179 u64 64) u190 190),(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1378,Z2277,(R (R Z3258 u123 123) u125 125)⟩,⟨Z618,Z1494,Z2583,Z4054⟩,⟨Z900,Z1628,(R u120 Z2791 120),Z4155⟩,⟨(R u71 Z1152 71),Z1952,(R u57 Z2950 57),(R u71 Z1152 71)⟩⟩,⟨⟨Z421,Z1394,(R u42 Z2346 42),Z3319⟩,⟨(R u70 Z679 70),Z1526,(R Z2642 u123 123),Z4074⟩,⟨(R Z948 u67 67),Z1687,(R u120 Z2838 120),(R Z948 u67 67)⟩,⟨Z1216,(R (R (R Z2035 u8 8) u48 48) u56 56),(R u57 Z3015 57),Z1216⟩⟩,⟨⟨Z501,Z1416,Z2422,Z3868⟩,⟨Z771,Z1561,Z2675,Z4095⟩,⟨Z1019,Z1784,(R u120 Z2896 120),Z1019⟩,⟨Z1269,Z2170,(R Z3104 u122 122),Z1269⟩⟩,⟨⟨(R Z551 u140 140),Z1462,(R u121 Z2519 121),Z4033⟩,⟨Z856,Z1581,(R Z2747 u125 125),Z4134⟩,⟨(R u70 Z1089 70),Z1890,(R u57 Z2916 57),(R u70 Z1089 70)⟩,⟨Z1322,(R Z2222 u123 123),Z3198,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1353,(R u36 Z2231 36),(R (R Z3209 u122 122) u125 125)⟩,⟨Z569,(R Z1476 u125 125),(R u121 Z2529 121),(R (R Z4040 u48 48) u112 112)⟩,⟨Z878,Z1586,Z2753,(R (R Z4141 u48 48) u112 112)⟩,⟨(R u70 Z1100 70),(R u6 Z1918 6),(R u57 Z2926 57),(R u70 Z1100 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1383,Z2315,Z3291⟩,⟨(R Z628 u69 69),Z1512,(R Z2593 u122 122),Z4060⟩,⟨Z926,Z1638,Z2797,Z4161⟩,⟨Z1168,(R u71 Z1991 71),(R u57 Z2955 57),Z1168⟩⟩,⟨⟨Z453,Z1405,(R (R Z2377 u106 106) u112 112),Z3373⟩,⟨(R u71 Z717 71),Z1532,Z2649,Z4081⟩,⟨(R Z975 u148 148),(R (R Z1742 u66 66) u100 100),Z2845,(R Z975 u148 148)⟩,⟨(R u57 Z1232 57),(R u57 (R u42 Z2070 42) 57),(R Z3076 u188 188),(R u57 Z1232 57)⟩⟩,⟨⟨Z510,Z1422,(R Z2430 u112 112),Z4019⟩,⟨(R (R Z791 u72 72) u112 112),Z1566,(R u120 Z2684 120),Z4101⟩,⟨Z1039,(R (R Z1796 u67 67) u100 100),(R u120 Z2902 120),Z1039⟩,⟨Z1296,Z2198,(R u57 Z3116 57),Z1296⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1371 u123 123),(R u42 Z2239 42),(R (R Z3233 u64 64) u191 191)⟩,⟨Z578,(R Z1480 u125 125),(R Z2562 u178 178),Z4045⟩,⟨Z886,Z1618,(R u120 Z2781 120),(R (R Z4146 u48 48) u112 112)⟩,⟨(R u7 Z1126 7),(R u70 Z1941 70),(R u121 Z2942 121),(R u7 Z1126 7)⟩⟩,⟨⟨(R u65 Z403 65),Z1387,(R Z2325 u125 125),Z3297⟩,⟨(R u70 Z667 70),Z1517,(R Z2618 u179 179),Z4064⟩,⟨Z933,(R u65 Z1673 65),Z2823,Z933⟩,⟨(R u120 Z1196 120),(R u71 Z1999 71),(R u57 Z3002 57),(R u120 Z1196 120)⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1409,Z2394,Z3390⟩,⟨(R u71 Z726 71),Z1538,Z2656,Z4085⟩,⟨Z986,Z1746,Z2850,Z986⟩,⟨(R u121 Z1252 121),(R u121 Z2106 121),Z3096,(R u121 Z1252 121)⟩⟩,⟨⟨Z519,(R Z1450 u157 157),(R u57 Z2490 57),Z4025⟩,⟨(R u65 Z830 65),Z1571,(R Z2697 u100 100),Z4126⟩,⟨Z1048,(R (R u36 Z1825 36) u164 164),(R u120 Z2907 120),Z1048⟩,⟨Z1307,Z2205,(R u57 Z3123 57),Z1307⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1375,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3246⟩,⟨Z612,Z1486,Z2570,Z4049⟩,⟨(R Z895 u66 66),Z1624,Z2787,Z4151⟩,⟨(R u71 Z1146 71),(R u70 Z1949 70),(R u57 Z2947 57),(R u71 Z1146 71)⟩⟩,⟨⟨(R u65 Z411 65),Z1391,Z2329,(R u120 Z3305 120)⟩,⟨(R u70 Z674 70),Z1522,Z2630,Z4070⟩,⟨Z942,(R u65 Z1682 65),(R u120 Z2835 120),Z942⟩,⟨(R u120 Z1204 120),(R u71 Z2004 71),(R u57 Z3012 57),(R u120 Z1204 120)⟩⟩,⟨⟨Z484,Z1413,Z2419,Z3696⟩,⟨(R u71 Z732 71),Z1549,(R u36 Z2663 36),Z4092⟩,⟨Z1001,(R u36 Z1754 36),(R u120 Z2888 120),Z1001⟩,⟨(R u121 Z1260 121),(R (R u42 Z2138 42) u170 170),(R (R Z3100 u122 122) u123 123),(R u121 Z1260 121)⟩⟩,⟨⟨(R Z525 u67 67),Z1457,(R u57 Z2502 57),Z4030⟩,⟨(R u65 Z837 65),Z1576,Z2733,Z4131⟩,⟨(R Z1055 u69 69),Z1884,(R u120 Z2911 120),(R Z1055 u69 69)⟩,⟨(R Z1319 u122 122),(R Z2219 u123 123),(R (R Z3180 u64 64) u190 190),(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1379,Z2280,(R (R Z3259 u123 123) u125 125)⟩,⟨Z619,Z1508,(R Z2588 u122 122),(R (R Z4055 u48 48) u112 112)⟩,⟨Z902,Z1634,(R u120 Z2792 120),Z4156⟩,⟨(R u71 Z1153 71),(R u7 Z1965 7),(R u57 Z2951 57),(R u71 Z1153 71)⟩⟩,⟨⟨(R u42 Z425 42),Z1395,(R u42 Z2348 42),Z3320⟩,⟨Z682,Z1528,(R Z2644 u123 123),Z4075⟩,⟨(R Z949 u67 67),Z1693,(R u120 Z2839 120),(R Z949 u67 67)⟩,⟨(R u57 Z1220 57),(R u120 Z2040 120),Z3052,(R u57 Z1220 57)⟩⟩,⟨⟨Z503,Z1417,Z2424,Z4015⟩,⟨Z777,Z1562,Z2677,Z4096⟩,⟨Z1032,Z1786,(R u120 Z2897 120),Z1032⟩,⟨(R Z1291 u154 154),(R Z2191 u171 171),(R u57 Z3106 57),(R Z1291 u154 154)⟩⟩,⟨⟨Z557,Z1465,(R u121 Z2522 121),Z4034⟩,⟨Z858,Z1582,(R Z2748 u125 125),Z4135⟩,⟨(R u70 Z1091 70),Z1892,(R u57 Z2920 57),(R u70 Z1091 70)⟩,⟨(R Z1344 u155 155),Z2223,Z3204,(R Z1344 u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1360,Z2233,(R Z3210 u122 122)⟩,⟨Z574,(R Z1477 u125 125),(R u121 Z2531 121),Z4041⟩,⟨Z880,Z1587,Z2758,(R (R Z4142 u48 48) u112 112)⟩,⟨(R u70 Z1102 70),(R u70 Z1935 70),(R u57 Z2927 57),(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1384,Z2317,(R u120 Z3292 120)⟩,⟨(R Z630 u69 69),Z1513,Z2607,Z4061⟩,⟨Z928,Z1639,Z2804,Z4165⟩,⟨(R (R Z1187 u8 8) u56 56),(R u71 Z1993 71),(R u57 (R u42 Z2956 42) 57),(R (R Z1187 u8 8) u56 56)⟩⟩,⟨⟨Z459,Z1406,(R (R Z2378 u106 106) u112 112),Z3382⟩,⟨(R u71 Z720 71),Z1533,(R u36 Z2650 36),(R (R Z4082 u48 48) u112 112)⟩,⟨(R Z976 u148 148),(R (R (R Z1743 u66 66) u100 100) u106 106),Z2846,(R Z976 u148 148)⟩,⟨(R u121 Z1246 121),(R u57 Z2076 57),(R (R Z3077 u64 64) u188 188),(R u121 Z1246 121)⟩⟩,⟨⟨Z512,Z1423,(R Z2431 u112 112),Z4022⟩,⟨(R u65 Z821 65),Z1567,(R u120 Z2686 120),Z4123⟩,⟨Z1041,(R (R u36 Z1820 36) u164 164),(R u120 Z2903 120),Z1041⟩,⟨Z1297,Z2200,(R u57 Z3117 57),Z1297⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z1372 u123 123),(R u36 Z2243 36),(R (R Z3234 u64 64) u191 191)⟩,⟨Z579,Z1481,(R Z2563 u178 178),Z4046⟩,⟨Z889,Z1620,(R u120 Z2782 120),Z4147⟩,⟨(R u71 Z1139 71),(R u70 Z1944 70),(R u121 Z2943 121),(R u71 Z1139 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1388,(R Z2326 u125 125),(R u120 Z3299 120)⟩,⟨(R u70 Z668 70),Z1518,(R Z2619 u179 179),Z4067⟩,⟨Z935,(R u65 Z1676 65),Z2824,Z935⟩,⟨(R u120 Z1198 120),(R u71 Z2000 71),(R u57 Z3003 57),(R u120 Z1198 120)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1410,Z2396,Z3424⟩,⟨(R u71 Z727 71),Z1541,(R u36 Z2657 36),Z4087⟩,⟨Z988,(R u36 Z1749 36),Z2858,Z988⟩,⟨(R u121 Z1255 121),(R u121 Z2107 121),Z3097,(R u121 Z1255 121)⟩⟩,⟨⟨(R Z521 u67 67),(R Z1451 u157 157),(R u57 Z2493 57),Z4026⟩,⟨(R u65 Z832 65),Z1572,Z2700,Z4127⟩,⟨(R Z1051 u69 69),Z1880,(R u120 Z2908 120),(R Z1051 u69 69)⟩,⟨Z1312,Z2209,(R u57 Z3124 57),Z1312⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1376,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3247⟩,⟨Z613,Z1487,Z2571,Z4050⟩,⟨(R Z896 u66 66),Z1625,Z2788,Z4152⟩,⟨(R u71 Z1148 71),(R u70 Z1950 70),(R u57 Z2948 57),(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z412 65),Z1392,(R u42 Z2334 42),(R u120 Z3308 120)⟩,⟨(R u70 Z676 70),Z1523,Z2639,Z4071⟩,⟨(R Z945 u67 67),(R u65 Z1684 65),(R u120 Z2836 120),(R Z945 u67 67)⟩,⟨(R u120 Z1207 120),Z2005,(R u57 Z3013 57),(R u120 Z1207 120)⟩⟩,⟨⟨Z493,Z1414,Z2420,Z3854⟩,⟨Z735,Z1550,(R u36 Z2667 36),Z4093⟩,⟨Z1002,Z1763,(R u120 Z2890 120),Z1002⟩,⟨(R u121 Z1261 121),(R (R u42 Z2140 42) u170 170),(R (R Z3101 u122 122) u123 123),(R u121 Z1261 121)⟩⟩,⟨⟨(R Z526 u67 67),Z1459,(R u57 Z2503 57),Z4031⟩,⟨Z840,Z1578,Z2742,(R (R Z4132 u48 48) u112 112)⟩,⟨(R Z1056 u69 69),Z1886,(R u57 Z2914 57),(R Z1056 u69 69)⟩,⟨(R Z1320 u122 122),(R Z2220 u123 123),(R (R Z3181 u64 64) u190 190),(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1380,Z2303,(R (R Z3260 u123 123) u125 125)⟩,⟨Z622,Z1509,(R Z2589 u122 122),Z4056⟩,⟨Z903,Z1635,(R u120 Z2793 120),Z4157⟩,⟨(R u71 Z1155 71),(R u7 Z1976 7),(R u57 (R u42 Z2952 42) 57),(R u71 Z1155 71)⟩⟩,⟨⟨(R u42 Z431 42),Z1402,Z2363,Z3321⟩,⟨(R u7 Z701 7),Z1529,(R Z2645 u123 123),Z4076⟩,⟨(R Z950 u67 67),(R u42 (R u36 Z1707 36) 42),(R u120 Z2840 120),(R Z950 u67 67)⟩,⟨(R u57 Z1223 57),(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R Z3073 u64 64) u188 188),(R u57 Z1223 57)⟩⟩,⟨⟨Z504,Z1419,Z2425,Z4016⟩,⟨(R (R Z787 u72 72) u112 112),Z1563,(R u120 Z2678 120),Z4097⟩,⟨Z1034,Z1789,(R u120 Z2898 120),Z1034⟩,⟨(R Z1292 u154 154),(R Z2193 u171 171),(R u57 Z3110 57),(R Z1292 u154 154)⟩⟩,⟨⟨Z560,Z1466,(R u121 Z2523 121),Z4035⟩,⟨Z860,Z1583,(R Z2750 u125 125),Z4138⟩,⟨(R u70 Z1093 70),Z1895,(R u57 Z2921 57),(R u70 Z1093 70)⟩,⟨(R Z1345 u155 155),(R u42 (R u36 Z2225 36) 42),(R (R Z3205 u122 122) u125 125),(R Z1345 u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1365,(R u42 (R u36 Z2237 36) 42),Z3211⟩,⟨Z575,(R Z1478 u125 125),(R u121 Z2532 121),Z4042⟩,⟨Z882,Z1615,Z2771,(R (R Z4144 u48 48) u112 112)⟩,⟨(R u70 Z1103 70),(R u70 Z1938 70),(R u57 Z2928 57),(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1385,(R Z2323 u125 125),Z3294⟩,⟨(R u70 Z661 70),Z1514,(R Z2615 u179 179),Z4062⟩,⟨Z929,Z1640,Z2806,Z4166⟩,⟨(R u120 Z1193 120),(R u71 Z1994 71),(R u57 Z3000 57),(R u120 Z1193 120)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1407,(R (R Z2381 u106 106) u112 112),Z3384⟩,⟨(R u71 Z721 71),Z1534,Z2651,Z4083⟩,⟨Z978,(R (R Z1744 u66 66) u106 106),Z2847,Z978⟩,⟨(R u121 Z1249 121),(R u121 Z2102 121),(R (R Z3078 u64 64) u188 188),(R u121 Z1249 121)⟩⟩,⟨⟨Z513,Z1426,(R Z2433 u112 112),Z4023⟩,⟨(R u65 Z824 65),Z1569,Z2688,(R (R Z4124 u48 48) u112 112)⟩,⟨Z1043,(R (R u36 Z1823 36) u164 164),(R u120 Z2904 120),Z1043⟩,⟨Z1300,Z2201,(R u57 Z3118 57),Z1300⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z1373 u123 123),Z2259,(R Z3237 u191 191)⟩,⟨Z609,Z1482,(R Z2565 u178 178),Z4047⟩,⟨(R Z892 u66 66),Z1621,(R u120 Z2783 120),Z4148⟩,⟨(R u71 Z1142 71),(R u70 Z1946 70),(R u121 Z2944 121),(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z408 65),Z1389,(R Z2327 u125 125),(R u120 Z3301 120)⟩,⟨(R u70 Z670 70),Z1519,(R Z2620 u179 179),Z4068⟩,⟨Z937,(R u65 Z1679 65),(R u120 Z2833 120),Z937⟩,⟨Z1200,(R u71 Z2002 71),(R u57 Z3010 57),Z1200⟩⟩,⟨⟨Z474,Z1411,Z2398,Z3545⟩,⟨(R u71 Z729 71),Z1544,(R u36 Z2661 36),Z4088⟩,⟨Z992,(R u36 Z1751 36),(R u120 Z2886 120),Z992⟩,⟨(R u121 Z1257 121),(R u121 Z2109 121),Z3098,(R u121 Z1257 121)⟩⟩,⟨⟨(R Z522 u67 67),(R Z1454 u157 157),(R u57 Z2496 57),Z4027⟩,⟨(R u65 Z834 65),Z1573,Z2729,Z4129⟩,⟨(R Z1053 u69 69),Z1881,(R u120 Z2909 120),(R Z1053 u69 69)⟩,⟨(R Z1317 u122 122),Z2214,Z3158,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1377,Z2276,Z3257⟩,⟨Z616,Z1488,Z2579,Z4053⟩,⟨Z898,Z1626,(R u120 Z2790 120),Z4153⟩,⟨(R u71 Z1150 71),(R u70 Z1951 70),(R u57 (R u42 Z2949 42) 57),(R u71 Z1150 71)⟩⟩,⟨⟨Z417,Z1393,(R u42 Z2335 42),(R Z3313 u112 112)⟩,⟨(R u70 Z677 70),Z1525,(R Z2641 u123 123),Z4072⟩,⟨(R Z947 u67 67),(R u65 Z1685 65),(R u120 Z2837 120),(R Z947 u67 67)⟩,⟨(R Z1210 u72 72),Z2011,(R u57 Z3014 57),(R Z1210 u72 72)⟩⟩,⟨⟨(R Z495 u3 3),Z1415,Z2421,Z3866⟩,⟨Z766,Z1553,(R u120 Z2674 120),(R (R Z4094 u48 48) u112 112)⟩,⟨Z1003,Z1783,(R u120 Z2892 120),Z1003⟩,⟨Z1263,(R (R u42 Z2141 42) u170 170),(R (R Z3102 u122 122) u123 123),Z1263⟩⟩,⟨⟨Z527,Z1460,(R u121 Z2516 121),Z4032⟩,⟨Z845,Z1579,Z2745,Z4133⟩,⟨(R u70 Z1086 70),Z1889,(R u57 Z2915 57),(R u70 Z1086 70)⟩,⟨(R Z1321 u122 122),(R Z2221 u123 123),(R Z3183 u190 190),(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1381,Z2304,(R Z3262 u123 123)⟩,⟨Z625,Z1510,(R Z2591 u122 122),Z4057⟩,⟨Z905,Z1636,(R u120 Z2794 120),Z4159⟩,⟨(R u71 Z1156 71),(R u7 Z1978 7),(R u57 Z2953 57),(R u71 Z1156 71)⟩⟩,⟨⟨(R u42 Z437 42),Z1403,Z2365,Z3328⟩,⟨(R u7 Z704 7),Z1530,(R Z2646 u123 123),Z4077⟩,⟨Z951,Z1725,(R u120 Z2841 120),Z951⟩,⟨(R u57 Z1229 57),Z2064,(R (R Z3074 u64 64) u188 188),(R u57 Z1229 57)⟩⟩,⟨⟨Z506,Z1420,Z2427,Z4017⟩,⟨(R (R Z789 u72 72) u112 112),Z1564,(R u120 Z2680 120),Z4099⟩,⟨Z1035,(R (R Z1794 u67 67) u100 100),(R u120 Z2899 120),Z1035⟩,⟨(R Z1293 u154 154),(R Z2194 u171 171),(R u57 Z3111 57),(R Z1293 u154 154)⟩⟩,⟨⟨Z563,Z1468,(R u121 Z2525 121),Z4038⟩,⟨Z873,Z1584,(R Z2751 u125 125),Z4139⟩,⟨(R u70 Z1097 70),(R Z1900 u69 69),(R u57 Z2922 57),(R u70 Z1097 70)⟩,⟨(R Z1347 u155 155),(R u42 Z2226 42),(R (R Z3206 u122 122) u125 125),(R Z1347 u155 155)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
