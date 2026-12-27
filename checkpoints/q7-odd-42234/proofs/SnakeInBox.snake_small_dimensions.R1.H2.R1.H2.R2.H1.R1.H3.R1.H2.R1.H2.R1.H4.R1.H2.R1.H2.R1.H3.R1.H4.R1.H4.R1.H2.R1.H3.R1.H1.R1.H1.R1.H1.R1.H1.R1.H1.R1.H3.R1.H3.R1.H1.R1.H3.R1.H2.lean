import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2432695 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2089087) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 128653061865496) (lf 55528357437477) (lf 55528357437477)) (lf 4161241136) (lf 12913288357932668928030)) (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 125358687682646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 2080563219) (lf 3342687) (lf 2080563219) (lf 2080563219)) (lf 12819226791) (lf 15906513101) (lf 130857655943338)) (node (node (lf 10805813403) (lf 13422362631) (lf 10805813403) (lf 10805813403)) (lf 2287666513556575436826) (lf 119311307415701) (lf 131407411994831))) (node (node (node (lf 73733) (lf 140203773386943) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 139649252048936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 8265145767599913156766)) (node (node (lf 1450129) (lf 3309861) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 126458870415456) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 60480052314150)) (node (node (lf 17593863946260) (lf 1089543) (lf 17593863946260) (lf 17593863946260)) (lf 797232803100295312) (lf 16040730831) (lf 139104127639781)) (node (node (lf 6375596055) (lf 16107044871) (lf 6375596055) (lf 6375596055)) (lf 4094124085) (lf 122610110881991) (lf 62129789829168))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 125907571876035) (lf 141302345490641)) (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 139653412798566) (lf 7315365933) (lf 7315365933)) (lf 8560262138234951729288) (lf 136905372803301)) (node (node (lf 6789122479188201341064) (lf 14227767301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 53328528793625) (lf 14227767313) (lf 53328528793625) (lf 53328528793625)) (lf 1135011022429913260) (lf 136903762026697) (lf 9445818464107210014896))) (node (node (node (lf 630829) (lf 3326217) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 128656283091016) (lf 128104447402149) (lf 128104447402149)) (lf 47834058006599) (lf 6913024067)) (node (node (lf 117108525670547) (lf 3293515) (lf 117108525670547) (lf 117108525670547)) (lf 4228259887) (lf 981897982156300482) (lf 1925227)) (node (node (lf 120407194820755) (lf 16643981317) (lf 120407194820755) (lf 120407194820755)) (lf 4161159206) (lf 8855446076609772716176) (lf 69826438324271)) (node (node (lf 3422855203) (lf 16643981329) (lf 3422855203) (lf 3422855203)) (lf 8523341883) (lf 14698496154) (lf 2039929)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523595838) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 98967321215016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4026925088) (lf 140202833862875)) (node (node (lf 1695879) (lf 3277079) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 136353804124246) (lf 58827831894059) (lf 58827831894059)) (lf 8486466157489772093574) (lf 127558718357668)) (node (node (lf 84023517438318590189256710) (lf 3244397) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450033) (lf 5436465227) (lf 62129722712109)) (node (node (lf 12684894365) (lf 14362001415) (lf 12684894365) (lf 12684894365)) (lf 270248416591036442) (lf 118761551593620) (lf 140203773452463))) (node (node (node (lf 1122437) (lf 141304359002337) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 117659824472116) (lf 2751782947) (lf 2751782947)) (lf 55530236715075) (lf 53332690051153)) (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 16913268832) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107668906183) (lf 16040911047)) (node (node (lf 88520954929301) (lf 1089553) (lf 88520954929301) (lf 88520954929301)) (lf 434227) (lf 14966972615) (lf 139104127639725)) (node (node (lf 10805829783) (lf 2064519) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 999917878962077846) (lf 141303419363565))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583082487942) (lf 126456320278586) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 117111747322053) (lf 141302345375905)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 139653681234026) (lf 12684992683) (lf 12684992683)) (lf 1486230763086635074) (lf 136904835899561)) (node (node (lf 7969822190145161576584) (lf 1785861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32988905898004) (lf 132505178595533) (lf 69826572574827)) (node (node (lf 6509830173) (lf 1785873) (lf 6509830173) (lf 6509830173)) (lf 1564735) (lf 123709622395033) (lf 9445818463007429755056))) (node (node (node (lf 1679505) (lf 3260685) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 117661971955796) (lf 128105521160359) (lf 128105521160359)) (lf 56630151012419) (lf 106993846205060452603936802)) (node (node (lf 117110136316053) (lf 3244369) (lf 117110136316053) (lf 117110136316053)) (lf 7449468971) (lf 7315497035) (lf 495455339820105770)) (node (node (lf 981871590655615122) (lf 17046683653) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088216215574) (lf 5839151171) (lf 110621361578709332567638062)) (node (node (lf 3615787041520735256611) (lf 17046683665) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8523341855) (lf 1567305453124878364) (lf 16712016089)))) (node (node (node (node (lf 1204359) (lf 17249067247) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 117659019165736) (lf 99517413499043) (lf 99517413499043)) (lf 5570601027) (lf 140202833862815)) (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 15302606948) (lf 102816082665643) (lf 102816082665643)) (lf 40136939708425) (lf 61029808365639)) (node (node (lf 711652314142883974) (lf 3285391) (lf 711652314142883974) (lf 711652314142883974)) (lf 62125695672361) (lf 5302214727) (lf 62129722662957)) (node (node (lf 2214846491) (lf 15033171975) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 52232641470535) (lf 9372026984762097385646))) (node (node (node (lf 1105927) (lf 141304224686305) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 126455917625396) (lf 6912548903) (lf 6912548903)) (lf 46734412161093) (lf 53332622934096)) (node (node (lf 3422740499) (lf 3244331) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 131956697071716) (lf 3020251173) (lf 3020251173)) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 101715631349909) (lf 11274616837) (lf 101715631349909) (lf 101715631349909)) (lf 483379) (lf 1712209) (lf 139104396091597)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 119311441764505) (lf 141303419347177))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 16912957498) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 1153045214564843680)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 129206509478091) (lf 132506789159081)) (node (node (lf 1270031589472165906) (lf 15301640197) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103366442524820) (lf 123709085556937) (lf 62129856897103)) (node (node (lf 123705863938201) (lf 15301640209) (lf 123705863938201) (lf 123705863938201)) (lf 8523341883) (lf 9150593986187843240088) (lf 6577340466))) (node (node (node (lf 1417373) (lf 3211535) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 126458065109076) (lf 101716705222793) (lf 101716705222793)) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4058562945784431853606) (lf 6241755205) (lf 495454789460115498)) (node (node (lf 4093878299) (lf 1187975) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 51132995625029) (lf 132507192090831)) (node (node (lf 93469629776035) (lf 102264782405656) (lf 93469629776035) (lf 93469629776035)) (lf 139650796044462) (lf 53332690001999) (lf 141303956054201)))) (node (node (node (node (lf 1597587) (lf 141304358756543) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 126455112319016) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 140202699612367)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 16644784248) (lf 129205167038635) (lf 129205167038635)) (lf 43985364631560) (lf 60480052543558)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 97318524526761) (lf 7449862223) (lf 132507057873125)) (node (node (lf 2080595991) (lf 15435874311) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 51682885648454) (lf 62129856946225))) (node (node (node (lf 581639) (lf 1157564759124345056) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 16912908340) (lf 6912598055) (lf 6912598055)) (lf 97926090784102505085681668) (lf 53332488618016)) (node (node (lf 10134659219) (lf 3211569) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 128658296356966) (lf 4094042157) (lf 4094042157)) (lf 128107668906121) (lf 132506789404841)) (node (node (lf 119309428007061) (lf 12482723845) (lf 119309428007061) (lf 119309428007061)) (lf 3959840787) (lf 62128917192783) (lf 9298240007368016167116)) (node (node (lf 14966841503) (lf 12482723857) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 119311441666201) (lf 141303419314385))) (node (node (node (lf 368645) (lf 3211529) (lf 368645) (lf 368645)) (node (lf 22542538801160) (lf 14631370824) (lf 22542538801160) (lf 22542538801160)) (lf 8412670172896167501956) (lf 7181475939)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486564) (lf 120410416439491) (lf 8855486620552901755048)) (node (node (lf 102814874558611) (lf 15704342533) (lf 102814874558611) (lf 102814874558611)) (lf 4228276263) (lf 8265082710607389065360) (lf 69826438324327)) (node (node (lf 1008894837821472912) (lf 15704342545) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341871) (lf 122610245001371) (lf 2089191))) (node (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 16913170516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007083520195) (lf 486444291670442020)) (node (node (lf 47830433718291) (lf 3342685) (lf 47830433718291) (lf 47830433718291)) (lf 16040468655) (lf 14027432139) (lf 130857723322570)) (node (node (lf 4093878293) (lf 12080021511) (lf 4093878293) (lf 4093878293)) (lf 136351858360472) (lf 50583239802948) (lf 132507192058031)) (node (node (lf 29140078338083) (lf 14630977560) (lf 29140078338083) (lf 29140078338083)) (lf 4228358193) (lf 69825498701855) (lf 140754468831420))))) (node (node (node (node (node (lf 286739) (lf 69826438225983) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 131951596797976) (lf 55528894308389) (lf 55528894308389)) (lf 4161241120) (lf 12913288357382309134366)) (node (node (lf 1695889) (lf 3162391) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (lf 7896134315035445444742) (lf 130307497435301)) (node (node (lf 47830836371475) (lf 3309923) (lf 47830836371475) (lf 47830836371475)) (lf 16040452263) (lf 15906480325) (lf 1941613)) (node (node (lf 10537361557) (lf 13422878792) (lf 10537361557) (lf 10537361557)) (lf 279256166205636650) (lf 14497259716) (lf 131407411994799))) (node (node (node (lf 172037) (lf 1153061708313116862) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 102266661453876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 111063963566275) (lf 9371954918370892693662)) (node (node (lf 1712273) (lf 3326245) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 128657893703776) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013063) (lf 16040927463)) (node (node (lf 13745371906056) (lf 1106053) (lf 13745371906056) (lf 13745371906056)) (lf 1080961229026328720) (lf 13893198023) (lf 130307900350669)) (node (node (lf 6375858207) (lf 16107233392) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 14967054551) (lf 508967238280806448))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 14631256122) (lf 127005338427555) (lf 127005338427555)) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 29138736029715) (lf 3195197) (lf 29138736029715) (lf 29138736029715)) (node (lf 3984766962290204688420) (lf 131957099724906) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 8560262142083443769480) (lf 132506789388489)) (node (node (lf 7969714099905612644488) (lf 14228168788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988906012708) (lf 101553310987325458780586000) (lf 9298240007367613317292)) (node (node (lf 6509830175) (lf 14228267092) (lf 6509830175) (lf 6509830175)) (lf 1135011022429913244) (lf 119311307448473) (lf 8892402629997261095088))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 131954818023496) (lf 101716705222823) (lf 101716705222823)) (lf 56630151028807) (lf 6913024035)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (lf 7449485359) (lf 1053955576194228418) (lf 61030211084387)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (lf 4161159190) (lf 5839167571) (lf 69826438291535)) (node (node (lf 2886000675) (lf 16644186232) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 122060489179290) (lf 17249018089)))) (node (node (node (node (lf 1204357) (lf 69826371108926) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 102265856147496) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 123710025195679)) (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 16913186902) (lf 58827831861283) (lf 58827831861283)) (lf 8486466157489704943750) (lf 129757741613220)) (node (node (lf 87421443301523) (lf 3309933) (lf 87421443301523) (lf 87421443301523)) (lf 3288719401) (lf 5436465223) (lf 59930565189709)) (node (node (lf 12684861589) (lf 14362402902) (lf 12684861589) (lf 12684861589)) (lf 279255615845777434) (lf 14295793812) (lf 9372026984762366017742))) (node (node (node (lf 1220741) (lf 141304358904033) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 14631206964) (lf 56627600613411) (lf 56627600613411)) (lf 46734412128323) (lf 53332690051105)) (node (node (lf 3422724115) (lf 3309863) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 139653010145376) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119311039013061) (lf 1071984270166769830)) (node (node (lf 119307280507017) (lf 1187973) (lf 119307280507017) (lf 119307280507017)) (lf 3959857203) (lf 16040714439) (lf 139104396091621)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 4094074925) (lf 123709622509781) (lf 141303419363561))) (node (node (node (lf 79791760605864921497911300) (lf 3260675) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 128655343566906) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840344261) (lf 1153045214564909264)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 16913399920) (lf 15906218155) (lf 15906218155)) (lf 1486246156383649867) (lf 128108474212521)) (node (node (lf 7969822190145161560200) (lf 1785989) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447573) (lf 123709085573321) (lf 62129856929871)) (node (node (lf 6509830169) (lf 1786001) (lf 6509830169) (lf 6509830169)) (lf 516155) (lf 136904298930329) (lf 811091))) (node (node (node (lf 1286277) (lf 3293453) (lf 1286277) (lf 1286277)) (node (lf 101716705222821) (lf 14631469140) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 1876069)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (lf 4228243495) (lf 5436448837) (lf 4058770143806306730026)) (node (node (lf 1286173) (lf 17046741118) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 5839151123) (lf 110621361574202983892762670)) (node (node (lf 11208532131) (lf 17046839422) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 1567305453124812828) (lf 16712016057)))) (node (node (node (node (lf 1335431) (lf 17249067231) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 14631108648) (lf 125905692565667) (lf 125905692565667)) (lf 6644342851) (lf 122610245099727)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 15436824678) (lf 129204361732267) (lf 129204361732267)) (lf 44535120437257) (lf 61029808365607)) (node (node (lf 963857191877664902) (lf 3309935) (lf 963857191877664902) (lf 963857191877664902)) (lf 7583703085) (lf 6375989323) (lf 13429734148749317144620)) (node (node (lf 2214846487) (lf 15033491552) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 52232641470487) (lf 9372022478413690945710))) (node (node (node (lf 73735) (lf 141303956250849) (lf 73735) (lf 73735)) (node (lf 3154436131) (lf 128654940913716) (lf 3154436131) (lf 3154436131)) (lf 55530505183301) (lf 53332622934048)) (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 136354743648356) (lf 4094009387) (lf 4094009387)) (lf 119310502109321) (lf 128108608659625)) (node (node (lf 119307817394325) (lf 11275378728) (lf 119307817394325) (lf 119307817394325)) (lf 417827) (lf 62127843434573) (lf 139104396091565)) (node (node (lf 14966579355) (lf 11275477032) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 123709622509769) (lf 132507057856721))) (node (node (node (lf 7379454313395251101828) (lf 3326211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 139650460008506) (lf 26940786663433) (lf 26940786663433)) (lf 8412634141899923931268) (lf 9445746397715736690848)) (node (node (lf 83417800140907063963435012) (lf 3211591) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 17047715966) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 1270046982769180699) (lf 15301910628) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 101167217803412) (lf 132505178579145) (lf 62129856897071)) (node (node (lf 725166411895472272) (lf 15302008932) (lf 725166411895472272) (lf 725166411895472272)) (lf 516143) (lf 9150562459341049888920) (lf 2089209))) (node (node (node (lf 1679517) (lf 3244303) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 128657088397396) (lf 128105521225897) (lf 128105521225897)) (lf 98531217821735768159698950) (lf 59380406698052)) (node (node (lf 7822230220957683957892) (lf 3195229) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702699) (lf 7315497029) (lf 131407546245323)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 101716906541208) (lf 51132995624981) (lf 132507192090799)) (node (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (lf 139650796044446) (lf 69825498701911) (lf 1153058409375531192)))) (node (node (node (node (lf 1597603) (lf 17114718431) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 128654135607336) (lf 125906229469349) (lf 125906229469349)) (lf 3615931174303144902723) (lf 140202699612319)) (node (node (lf 663569) (lf 3178789) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 2064602) (lf 102816082649251) (lf 102816082649251)) (lf 43985364615176) (lf 60480052543526)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849709) (lf 14027448523) (lf 139104396091627)) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (lf 103366643761306) (lf 51682885648406) (lf 62129856716849))) (node (node (node (lf 1122439) (lf 1157564758855909600) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926681079912863791333380) (lf 123710025179345)) (node (node (lf 10403094675) (lf 3244337) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 131956831289446) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769540) (lf 136904835915977)) (node (node (lf 101715631349897) (lf 12483338298) (lf 101715631349897) (lf 101715631349897)) (lf 1482805) (lf 53331750395977) (lf 9298240007368016167084)) (node (node (lf 8191210140627843104918) (lf 12483436602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 123709622493385) (lf 141303419314353))) (node (node (node (lf 630789) (lf 3227913) (lf 630789) (lf 630789)) (node (lf 26391030841352) (lf 123158724870216) (lf 26391030841352) (lf 26391030841352)) (lf 1630279) (lf 6778806339)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 129206509461699) (lf 9150634525732254580904)) (node (node (lf 120407060603027) (lf 15704563818) (lf 120407060603027) (lf 120407060603027)) (lf 4228276247) (lf 8855378520966094717072) (lf 61030076833871)) (node (node (lf 1335331) (lf 15704662122) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 14899962058) (lf 2089175))) (node (node (node (lf 647215) (lf 3178773) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 139652204838996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486189767) (lf 59380406452260)) (node (node (lf 2080579607) (lf 3211615) (lf 2080579607) (lf 2080579607)) (lf 11745452199) (lf 13758980293) (lf 130857723322538)) (node (node (lf 6241361941) (lf 12080701492) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 50583239802900) (lf 140203907735759)) (node (node (lf 55528357404707) (lf 123155503644696) (lf 55528357404707) (lf 55528357404707)) (lf 4228358177) (lf 69825364418639) (lf 17181941948))))) (node (node (node (node (node (lf 548883) (lf 8523726942) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 16912678936) (lf 55528894341157) (lf 55528894341157)) (lf 34088887386144) (lf 123710025195735)) (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 58826892337187) (lf 128657222615126) (lf 58826892337187) (lf 58826892337187)) (lf 8486430125394151096454) (lf 129757943210180)) (node (node (lf 5838659603) (lf 3178861) (lf 5838659603) (lf 5838659603)) (lf 16040583343) (lf 1062963875027697860) (lf 62129722712165)) (node (node (lf 12684861595) (lf 14227767303) (lf 12684861595) (lf 12684861595)) (lf 279256166205636634) (lf 118761551593620) (lf 140203773485263))) (node (node (node (lf 303109) (lf 141304359002361) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 109963242962996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1613893) (lf 9371950412022486253726)) (node (node (lf 1204243) (lf 3162407) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 131956428636256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035271) (lf 15638257831)) (node (node (lf 17593863946248) (lf 139269) (lf 17593863946248) (lf 17593863946248)) (lf 1080961229026295952) (lf 14966972619) (lf 130307900350637)) (node (node (lf 3468267126628559306774) (lf 16644104312) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4094124061) (lf 14967038103) (lf 62129789599792))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 783718705347707014) (lf 123157785346106) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907840311491) (lf 141302345490593)) (node (node (lf 46730922074131) (lf 3277117) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 136355146301546) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443753096) (lf 132506789388457)) (node (node (lf 7969822190145161576596) (lf 14362001413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32988906012692) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 2214830105) (lf 14362001425) (lf 2214830105) (lf 2214830105)) (lf 1135011022429847708) (lf 136903762026649) (lf 9445818464107209818288))) (node (node (node (lf 1286289) (lf 3195149) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 16913072200) (lf 128104984289447) (lf 128104984289447)) (lf 56630687899719) (lf 7181459523)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (lf 3154468903) (lf 1679437) (lf 61030076801067)) (node (node (lf 120409073868947) (lf 2064389) (lf 120409073868947) (lf 120409073868947)) (lf 3355754518) (lf 5704933443) (lf 69826438291503)) (node (node (lf 3422871587) (lf 2064401) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 53332555767885) (lf 17249018073)))) (node (node (node (node (lf 1335429) (lf 69826371108926) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 109962437656616) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 140202833862871)) (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 139652339056726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 118207768879251) (lf 3342701) (lf 118207768879251) (lf 118207768879251)) (lf 7583703087) (lf 6376005711) (lf 59930565189677)) (node (node (lf 846764701413228692) (lf 1785863) (lf 846764701413228692) (lf 846764701413228692)) (lf 105016045559979) (lf 118761551593620) (lf 9372026984762366017710))) (node (node (node (lf 1351813) (lf 141304224751857) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 123157382692916) (lf 3154452519) (lf 3154452519)) (lf 55530505150531) (lf 53332689952801)) (node (node (lf 5570207763) (lf 3162411) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (lf 128107132035269) (lf 132506789404901)) (node (node (lf 119309428007063) (lf 10200743941) (lf 119309428007063) (lf 119309428007063)) (lf 3557187619) (lf 16040845519) (lf 132507057823949)) (node (node (lf 14966595743) (lf 17046757502) (lf 14966595743) (lf 14966595743)) (lf 4094074909) (lf 119311441764553) (lf 132507192074449))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 1013431976446263456)) (node (node (lf 46731190542357) (lf 3293509) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 139654083887216) (lf 11879686309) (lf 11879686309)) (lf 1486246156383641666) (lf 136905372803273)) (node (node (lf 1269787) (lf 15033171973) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 132505178595529) (lf 62129856929839)) (node (node (lf 87046200935750735069642768) (lf 15033171985) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341807) (lf 136903761928345) (lf 811059))) (node (node (node (lf 1417349) (lf 3326221) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 123159530176596) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 59930162520101)) (node (node (lf 6641530511650192507012) (lf 3195219) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 6241787981) (lf 495455339819909162)) (node (node (lf 2214830107) (lf 1187847) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 12470386349580669698066) (lf 132507192090855)) (node (node (lf 11476967587) (lf 92369177608216) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 1567303803253391388) (lf 16711884985)))) (node (node (node (node (lf 1597575) (lf 17249067199) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 123156577386536) (lf 125906229436579) (lf 125906229436579)) (lf 5033746499) (lf 140202699612375)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 15705260138) (lf 102815948431523) (lf 102815948431523)) (lf 43985364631620) (lf 56631493189671)) (node (node (lf 963857191810515078) (lf 3342703) (lf 963857191810515078) (lf 963857191810515078)) (lf 7583703081) (lf 6375989319) (lf 13429734148749316948012)) (node (node (lf 4228128799) (lf 15301640199) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 47834326425623) (lf 1974385))) (node (node (node (lf 188423) (lf 1157564759124410608) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 131953475846196) (lf 56628003266595) (lf 56628003266595)) (lf 55531042054213) (lf 436900847076114464)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 16913301604) (lf 7315234859) (lf 7315234859)) (lf 128106595131529) (lf 136905372803303)) (node (node (lf 101715094446217) (lf 12080021509) (lf 101715094446217) (lf 101715094446217)) (lf 417811) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 12819095703) (lf 12080021521) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 123709622509721) (lf 141303419347153))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 116561655005256) (lf 26940786647049) (lf 26940786647049)) (lf 8412670170696942895236) (lf 1153045214162190496)) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906218149) (lf 129206375243971) (lf 9150666052579048063176)) (node (node (lf 102815008792731) (lf 15435874309) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 132506252353741) (lf 69826572574799)) (node (node (lf 8264866511433774596240) (lf 15435874321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 516127) (lf 9150593986187843141784) (lf 2040039))) (node (node (node (lf 1679533) (lf 3260687) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 131955623329876) (lf 128104984289417) (lf 128104984289417)) (lf 113812943986883) (lf 59380406698020)) (node (node (lf 1237015) (lf 3244381) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 7315628109) (lf 130307900137643)) (node (node (lf 4093911069) (lf 11274616839) (lf 4093911069) (lf 4093911069)) (lf 136351858458792) (lf 46734814781461) (lf 140203907735783)) (node (node (lf 29139809902627) (lf 116558433779736) (lf 29139809902627) (lf 29139809902627)) (lf 139650795946142) (lf 53332690001951) (lf 141304224653501)))) (node (node (node (node (lf 873787397950718084) (lf 17114718399) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 131952670539816) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 1187977) (lf 3195173) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 17047437438) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614661) (lf 495452590436827174)) (node (node (lf 18143619768329) (lf 57349) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849705) (lf 14027448519) (lf 132507057873101)) (node (node (lf 6375596059) (lf 15704342535) (lf 6375596059) (lf 6375596059)) (lf 104466155389082) (lf 47834259308566) (lf 62129722499121))) (node (node (node (lf 1237127) (lf 1157563659344281824) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 109963645616186) (lf 96218610196643) (lf 96218610196643)) (lf 112713432342723) (lf 141302345490649)) (node (node (lf 10403111059) (lf 3260721) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 7969930299079227113608) (lf 136904835915945)) (node (node (lf 119309428072601) (lf 13422362629) (lf 119309428072601) (lf 119309428072601)) (lf 33538661834789) (lf 62127843418185) (lf 8855504637150434525356)) (node (node (lf 1318945) (lf 13422362641) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 136904298930389) (lf 132506789224625))) (node (node (node (lf 368669) (lf 3260681) (lf 368669) (lf 368669)) (node (lf 26391030824968) (lf 125357748158536) (lf 26391030824968) (lf 26391030824968)) (lf 47833655337027) (lf 6778806307)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (lf 3288719403) (lf 129207314800843) (lf 9150666052579047833768)) (node (node (lf 120409073885339) (lf 16107044869) (lf 120409073885339) (lf 120409073885339)) (lf 3422871575) (lf 8855446076609906966672) (lf 61030076833839)) (node (node (lf 2617548835) (lf 16107044881) (lf 2617548835) (lf 2617548835)) (lf 4228341807) (lf 14899962010) (lf 1892567))) (node (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 14631485526) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023060679) (lf 130307766132933)) (node (node (lf 47830836387863) (lf 3277151) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 12482723847) (lf 6241624093) (lf 6241624093)) (lf 34638710399019) (lf 46734747664404) (lf 140203907735727)) (node (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (lf 4228259873) (lf 69825364418591) (lf 16980476092))))) (node (node (node (node (node (lf 548899) (lf 8523726910) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 139648178307096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4161142816) (lf 123710025195727)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 131955757547606) (lf 58827831877675) (lf 58827831877675)) (lf 8486466154191170060422) (lf 129757943210148)) (node (node (lf 5838725143) (lf 3195245) (lf 5838725143) (lf 5838725143)) (lf 8781505959783715651750) (lf 1695823) (lf 62129722712141)) (node (node (lf 10805813397) (lf 14228185172) (lf 10805813397) (lf 10805813397)) (lf 279256166205571098) (lf 14497259668) (lf 140203773485231))) (node (node (node (lf 565253) (lf 141304359002353) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 1843297)) (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 136354475212896) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 114912455614601) (lf 128108608413863)) (node (node (lf 17593863929864) (lf 1187845) (lf 17593863929864) (lf 17593863929864)) (lf 1080961228892078224) (lf 16040714443) (lf 139104127639757)) (node (node (lf 10805829787) (lf 2064391) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 14430036119) (lf 62129655382064))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035920284480454790) (lf 125356808634426) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125908377182403) (lf 141302345441441)) (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 16913350762) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 136904835899593)) (node (node (lf 7969822186296669536392) (lf 14362386518) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140413874196) (lf 101553901350691461298487312) (lf 62129856929895)) (node (node (lf 53328528777241) (lf 14362484822) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022027194524) (lf 136904298930377) (lf 9445818464106941382832))) (node (node (node (lf 1417361) (lf 3244301) (lf 1417361) (lf 1417361)) (node (lf 101716168335497) (lf 139651399532616) (lf 101716168335497) (lf 101716168335497)) (lf 47834057990211) (lf 7181459491)) (node (node (lf 117108525703317) (lf 3211601) (lf 117108525703317) (lf 117108525703317)) (lf 4228243499) (lf 5167996997) (lf 495455339820105802)) (node (node (lf 837756402579759250) (lf 2064517) (lf 837756402579759250) (lf 837756402579759250)) (lf 4161060886) (lf 5704933395) (lf 110620845065368920025317422)) (node (node (lf 6644097059) (lf 2064529) (lf 6644097059) (lf 6644097059)) (lf 8523341871) (lf 53332555767837) (lf 17249018041)))) (node (node (node (node (lf 1597573) (lf 69826371108926) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 116559507521576) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 140202833862863)) (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 15034171488) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120453701) (lf 1892455)) (node (node (lf 118208171532435) (lf 3244399) (lf 118208171532435) (lf 118208171532435)) (lf 3288703017) (lf 7449747535) (lf 62129722662989)) (node (node (lf 1302559) (lf 1785991) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 1761367) (lf 9372026984762365821102))) (node (node (node (lf 1613957) (lf 141304224751841) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 125356405981236) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 53332555735073)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 128658162139236) (lf 3288703019) (lf 3288703019)) (lf 114912455598217) (lf 136904835916005)) (node (node (lf 88520954912905) (lf 10201636888) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 11658617006051033448476) (lf 136903762043093) (lf 132507192074417))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 136351925076026) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 1153045214564909216)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 16913465464) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 136905372803241)) (node (node (lf 17044376608787) (lf 15033475168) (lf 17044376608787) (lf 17044376608787)) (lf 103366442524836) (lf 132506252353743) (lf 69826572574823)) (node (node (lf 123705863954585) (lf 15033573472) (lf 123705863954585) (lf 123705863954585)) (lf 4228341791) (lf 9150593986187843240136) (lf 679987))) (node (node (node (lf 1679493) (lf 3162383) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 125358553464916) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 55531981545509)) (node (node (lf 7822122132367603810436) (lf 3342675) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449600047) (lf 7315529805) (lf 486447590205374506)) (node (node (lf 1946378261) (lf 1105937) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 1744981) (lf 140203907735787)) (node (node (lf 11476983971) (lf 98966247473176) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 1826911) (lf 141303956185305)))) (node (node (node (node (lf 1335443) (lf 141304358887647) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 125355600674856) (lf 99517413531813) (lf 99517413531813)) (lf 5570617411) (lf 122610245099679)) (node (node (lf 270353) (lf 3244321) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 16107913328) (lf 129204227498147) (lf 129204227498147)) (lf 40136872591368) (lf 61029808136231)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 91882494582086001678942224) (lf 7449731143) (lf 13429720636300764741676)) (node (node (lf 6375612447) (lf 15301927012) (lf 6375612447) (lf 6375612447)) (lf 104466222637210) (lf 52232641372183) (lf 62129856946257))) (node (node (node (lf 319495) (lf 1157564759124410592) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 136351522422836) (lf 6912532515) (lf 6912532515)) (lf 55531042086981) (lf 53332622835744)) (node (node (lf 3025491222364862709779) (lf 3178801) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288703013) (lf 139653278580836) (lf 3288703013) (lf 3288703013)) (lf 128107668971721) (lf 132506789404873)) (node (node (lf 119307280490633) (lf 12080685108) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 14966579351) (lf 12080783412) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 136903762043081) (lf 141303419347121))) (node (node (node (lf 237573) (lf 3178761) (lf 237573) (lf 237573)) (node (lf 26391030841380) (lf 117661166649416) (lf 26391030841380) (lf 26391030841380)) (lf 8412670172895966150788) (lf 6913040483)) (node (node (lf 83418980840616371454885892) (lf 3293511) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 15906349229) (lf 129207314784459) (lf 9150666052579048063144)) (node (node (lf 120407194837147) (lf 15436128358) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 1008894837821505680) (lf 15436226662) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1040447) (lf 9150593986187708924056) (lf 2040023))) (node (node (node (lf 918828892453732484) (lf 3293455) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 136353669906516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 55531914428452)) (node (node (lf 1677910035) (lf 3277149) (lf 1677910035) (lf 1677910035)) (lf 12819243183) (lf 3984911095072614334532) (lf 131407411765419)) (node (node (lf 6241394717) (lf 11275395112) (lf 6241394717) (lf 6241394717)) (lf 136351858458776) (lf 51132995510293) (lf 132507192058063)) (node (node (lf 55528088969251) (lf 117657945423896) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196232862) (lf 69825498701903) (lf 17181941996)))) (node (node (node (node (lf 1089541) (lf 17114587327) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 16912810024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 125359358771296) (lf 129205167055019) (lf 129205167055019)) (lf 119310502125765) (lf 56631426072614)) (node (node (lf 18143619751945) (lf 1105925) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833321) (lf 14966989007) (lf 132507057873069)) (node (node (lf 4228112407) (lf 15704580202) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 51682885550102) (lf 62129789829200))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (lf 117111478853827) (lf 123710025179297)) (node (node (lf 84672462880915) (lf 3309873) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 16913317990) (lf 7315234853) (lf 7315234853)) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 119309428007049) (lf 13422862408) (lf 119309428007049) (lf 119309428007049)) (lf 29140480991253) (lf 62128917192781) (lf 9298240007368015970476)) (node (node (lf 2214846489) (lf 13422960712) (lf 2214846489) (lf 2214846489)) (lf 851282596235411612) (lf 123709622493337) (lf 9445818464107210014928))) (node (node (node (lf 630813) (lf 3293449) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 126457259802696) (lf 92919941079177) (lf 92919941079177)) (lf 56629748359235) (lf 7181492323)) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (lf 3288719399) (lf 129207314768067) (lf 9150666052578913616040)) (node (node (lf 102815008776339) (lf 16107217008) (lf 102815008776339) (lf 102815008776339)) (lf 4228177943) (lf 8855446076609906933904) (lf 69826438324303)) (node (node (lf 2885984291) (lf 16107315312) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 122060489179290) (lf 139654621610198))) (node (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 123159664394326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 130307766132901)) (node (node (lf 5838675991) (lf 3318163) (lf 5838675991) (lf 5838675991)) (lf 16040452267) (lf 14027432133) (lf 129758144315562)) (node (node (lf 3394471143134332141588) (lf 12483354682) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34638576050203) (lf 50583239688212) (lf 140203773485287)) (node (node (lf 29140078370853) (lf 126454038577176) (lf 29140078370853) (lf 29140078370853)) (lf 4094042145) (lf 12913153249393488019486) (lf 140754468831420))))))
set_option maxRecDepth 524288 in
private def p2432695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166c2f98aed8fb227aa432c7cf06c9214633889d7049a19644b6892710ca1afc4df8bd1086610a44e185bf0b5626bc4e380ff10a20d943e783290b3a2f7424782b70f4d214607f896d124e024c0ee88510b3a123c24887a70f3e048c09282b705c605cc11d806315da2292428c96d124e1f3c2b5836300120bac427823b10a222aa432c42503e6028c050809d04f6089c4324c0783e61a744eb84250146028404e86b904f6089c60389cf10cb219421a89bf0b9216cc25f89af138e116c2b18c0981fe1672603c66b17da27ac602cbb70fba271a5f6c0a3014201a40338775166a1d043e14bdd83c20cc419a82071136210441f88ad0012103c3738bdd0ddd233615e82b7081121964e1896d124e16ec2df85ab137e26bc4e3842901fe0d943e781e1066a0ca42ce8009092220fc09181251082071443d80d68d3b276c32c869d13be1c143a3824d03e625b449380a1013a024c339869b0d321e7c3d0822703ba1034275848f0a160adc13b8865136e081c1b5889b113a22844d78841108a21445f6883f10b22334004804b0872031409148718a821e7a432c96d124e024c34d86990f3e1e8420684eb091e142c438884510862194465800900c610e4601c32f018e159c1a2817d0af521c616f896d012621c4469807d08de30061ea810717e30ca41b1469d97e21a725ffc6f10dd213a42644bf193b62fc45fec75917752fee0e183d5080d2fc64f5882713cd1a7634789db0146028404180810d3a1c0c3e287c90e8a1e4c368865917e21a625fbc0cb06892fc65fc89be97d7033c5af469d93b6196433989db0cb207cc2128beb137e028404e869d04ee089c34d869f0eb211945fb89ea97df072c31b469d93b619640f9842517d626fc21a89c30d3a10a433580a3014201a40338bef0e8a1d643e289eb0e822fc434f8bf988ca2fde3ed89c697eb0e842014bf18eb62fc434b875913d61d6c3a2896d124e024c41187db0bde271c58c859e97e3020403f83c907de2fc44db8bf3876a1fea5f8c96d124e024c19d832906ee0d8c2d88b19138d2fbe34c869b08ca124423189c70b5616c44e789af17da072c0924bed92da249c04980f701f62c5a34ec0a3014202742d786cf138e1f1c13d84650e8a089c34e4beb8146028404e86d10f8e09ec25f8745044e116c34e4be986560e841a14b35814602844138b3497cf26fc5f2c70517a12f8e431806297c309ec4d94bdf8ac62f525eec2e905192f6e1978af790822bda5ecc60513952f5e232859897ab033c2bd4bd3819e0d125e8c4350ce5244e03e876710ee23fc48940b5870a1f4405a815090170f4440548db9232236a1e1c41f09f6115a1e0c3c300e20f025c5c55517152f3e28084ff0d092f36022812697972a342d78a7a97930f2c2014bc78bde2ed25e2c7c917870be43df4bc1847a09f25dfc3e116d52ef6171840697770f5c40347a38e061e8a5cfc961173e2ee65a98934976f17cc5dac3d710112e7e5cf884d125a2ed45d88bb2976b17145d9cb6112812ec60748586909b03fc4264baf84361b1434348c39236230a57fcaff11e524761de83bb12392eb632f8bab88ca1a625d4c21b0d8a1c643434b798a1a2de2426c0fb109924763988076909b25143ee87db12aa25a41eb80230042247443a884d11fa201c40481270ec6072c2ff4879804e00845cd485580fa215443c4ba790ea213447e85fe974b1e6c31b4ba38a8218da5d0c955171e25425cfc7d712892e763e7857c9737150424d4b99876a1ff25cbc16507392e56396807697271d8c4024b918bee20325c7c027004a2d325c6c44d0d092e2e39687c896ef1cc45bb4b898e9e2e1e32b8698970b11945c1c6570d3d2e0632b874f0d352dfe180809096fb116c34c4b7b8bee18dc5bcc50f10092dde399807696eb11242c14b739232222a5b8c1b907e92dbe4048519100d2db61cf87fa911b246c4464b6b8be620225b4c5990a2e20125b3c75510092d961da839696c70d343454b61804e008c5afc5630af92d76221858296b71cdc03b4b598bde20125abc5ef10112d4e0128023124b0ca41a3491d924a247440488070a322d4a5aac3a107052d4e3b2807c96a31d3c4034b4f88c61a625a6c6570ced2d2e48b88a896930cac5a3c02500460d1a5a2c44d09892d0e03e8b3910e12d06420888b02a12cfe39087f8967b11b42cc8b3b8a321a6259cc845111a054259bc87311ab245c46a4b358eea1f1a459c891122222ca599c4350ced2cc632b8674965f0b741464b2d91b624644644b2b8d121a1c281872f00ed2ca634486870a061142593c2a10e012c9632c87050dd12c8e32c86f0964313f41658076963f1d1c5504b1d89fa178258dc4fd0fed2c660838105162f08dc11c8add95ba002258ac1f30d152c4e060834696230e5c587c1b90bb92c360b285dc961703fc1b14b0984620d82583c68b0d0a1b2410f4aef801208145774b0587722b9a581c6fb0e020b5c27e807696030c040f84aff9236225257ec87115f7018c422886495f31d1c34d4af7907e002257ac4df0dfd2bce0688af180122bbe031883f15db24644314ae995d221ba575c8db15d324644724ae78e521c9c03b4ae589ba2b8e30c85da95c30f84403447588ea2b7e26c842295bb01f4421891b10e12b6e438807c95b3107c37c4ad781d2162256ac02b0176060c0b3807f00ed) (q (ReplayFast.packedGroup 6 0x1ab43424ca3818203d40a04ca18e56314264fc6c51365327625e89be9937086c1bc4c9990361be264bc0f5017d325632b8c3499271f3434d4c918f221be2647c74f100932363a3865f0d31322e194834298c3116c6304c838182320a644c0e306a9321e1bc8352990b0dd40748378990710942c44c8184062cc263fc3d7101931f63818672966f2cdc03e4c7b8fae278a63cc0cf068d31de2a0863098eb080c1a14c738e921be44ed4c7187420e12096c139025a02fa624cc490d3d31be0e5863298db1f544eb4c6b8ac6166a634c0a301421dbc38d87c498cf0c543d04c658c121942631c5630af131863a2869898bf1d244024c5d8e8a2012623c45b097d218e07f859a908302d44ed8659188e26bc62e89c310821734431484193b602d462389af18ba270c32c8841139e1724431484193b602d462389af18ba270c32c8841138e16e4431cb33137d210631389db016a311c4d78c5d0b1e173c24689db016a311c4d78c5d0182279c4e185630cb225b4493809318ae15f433a8c310bce10bc381870d0e0a018c4ef8863189e21044f588d10be620142cc875f0eb211c262ec0c113ce196407489b70cea1c0c62dc34918b30e7c3fe4c578ac615ea62ac0630992236c4314c4d8ac61f42623cc47189a1c0c3fe89e698a3209c3fc4c4d93b60e7c62387030e0a279c4ef8c4d076a26ec6288c53989e27aa628c0a301420f4440384030e8a072c3e28831139d313e41387f6989b0e7c06080b5069226da625c7d7138d312611889b2988f02d44ed8c458cb219d2621c7590d3131063a48c3f8be620125cdc435173530f63a28bed84621a6a5e4c5410f4d210e232869e834b1d6434d40b593b606944d98bed179202d41bc8203136e19644f3839f03e6210c1da87cf137630a61e5884586c2093c20040b5834a26cc4228203136e07cc05a89af01d20d5205ac1a51366080c4db81f306aa02d40d289b3108a030407f8c28987710a422e8496986715a457b4c2b8bde176a614c123024201144df85bb0396273a5e4c1a51366080c4db81f3069e211405a81a51366279c0f98203136e222c4d78bc9139e16ec4df804506a60304613c0ff0245309607f8c1f87960d8a445c0e906a521165f680b5034a26cc10189b703ee08040f989db00ca24ac4e18563186221144e78c1f184e0d4c1a7843501820e7c4df857b0b9226bc07780a51115307e4ed81a5136608040fb8203136e02d44e186590ac607cc041806900ca24ac4f38843135e309460f835501de006405d84e30bc2272a612cc31185215ec2178c22983f276c0f981a5136608040fb8203136e2fb405a86591386158c618884513ce0ed44dd87d106720e7c42189af139e222c609867313be1c0c5ecc8310fed222e0fb820112da249c049842f0aee002441f884110c6018c0e28c2a908b19644e185630b1e07cc31385d1108a15ec06083531086279a422c6590ac625b449380930bce279c0318863108220fc4218c27085e3092421c139183e0d5205ac1a51366080c4db81f70402276c32c89270126271c5ec85b90b6216d461989bf1386273c381870b0e0a19c44f389df1086179c03188630ffa1fdc420839f076a209c44589bb13d60cc41e58bb50bf202d2421c96d124e024c2bf8579015a1594004883f10862104422886311f6018c0e481790c7218cc201853507ae0f543014c3990621ffa5eccbed034a271c1bc8bd8986f1c0c3fe4c3584621a7a5eccbd913cd30ce2dc85b1137e2f444e14bd9834a26cc10189b703ee08040f989db12da249c0498bd9135e16e42d885b5137e270c4e7843518620d4c060857f185b15f460cc5e717cf15942b38af097b306944d98203136e07cc4ed8bd90b56273c1a78bc9873e0ed44dd81cb17912f6610189b703e619644e1834f073e30646168bd9139e277c2d98be6986319643858c2f886e19ca5ecc0a3013e30b44e7883117b21942616c1cb1857102412a812698531964339857f0af21c2c6154bed93b619645f68c28985715946114c298ce61c0c38289e71842277a613c5630afa3066060835297db06944d981f70402276c32c896d124e024c5f689c7183226fc2e085c70b9a270c4e789af086e10bc2b18c230af6179c0318863108220fc612c009066a1f42611c96d124e024c06280cd15e1308641687f6983306944d98435138617144d780450b7a273c5f68c19138d307e1da89bb183b0cc43e84c198396306260dc7f713cd306607f8124980f03fc1b24bed8b6e16bc4df843513851a761eb8360834b1a744eb81f313b6028404e808100ce0694603827b044e08fc15289db0cd6301c60989df17da27ac05180a1010201fc034806707ea0f5c1b0880706621d144dd87c30f8e1d0460bc7f5072930561eb836698271964608c7050ce5301e32c86b90ce61c144ef41a58d3a276c60381a513bd303e248812297bb07140658120834b275c3ee81a49153002445388659236210a428c9af1093072c20441a590a2273c33889d7049a07cc4b689270142027404989c710ca089c0ee827b0d7e26fc21984290a821e9c3cf82b705c61d2c11d88a5114e22a442088451092218c421887300c6002403e814f839204140a785f507aa0692432c67110ca19645ee836107ae2bb257ecafd00f92f76126896d124e0ca41ad8bdd181b0af4605c2b7080121964e389cf10ca) (ReplayFast.packedGroup 6 0xf2c2004993888e263e26f842293171be41658700930f0b1c10f497f86620f2c584497b84022cc24bbc3291b0500764af801c92e7251c4bf4971928625ea4b3c96712ed25be4a7897292c7258c4b8494b92d625ba48fc95b123d246e49f891a923324dc48c4917925e245a488c9571221241e4a98906920724cc48148ff927623fa479c94b11e50246495809091df24ac47748ed925223b201dc029007500c64908030918f007c4634983805a34f2491c2f31b01014e0148052809f00a4027405180520142024c0950091011e04a804680970254025404980660122023c033008d012e019804a8123248c0484015802a0242009c013012100460088090803b268c00e497f931600724bdc987003925de4d4801c92e7264c00e4971934a00724b7c9ad0039247e4cf801c9237260c00e491992f6007248bc973003924464cd801c920f265c00e490392ee007247fc97f003923ce4c7801c91df25c400e48ed92de0072043c08700390216042801c8083010400e403f807e007201dc03b003900c6018801c918f247c00e40898112007201ec03d0039018e46380628013231c00448a3918e228a430c8c710c101f647f807c909f23fc42748e191fe238246bc8ff11ad217e47f885e90d3244443448539222214a425c911109522f648888bc90bb244442e4847922e211a44fc917113d221e48b888690ff245c43f485b922e216a2b6c91b0ad9237648d8906915f246c47948ad92362372452c91b115d227648d889c90fb246c43e4883923222b243bc919114921d648c88828cd3240c334456d91da15b2436c8ef0ad901f643b807c90d321d403e406390da018a433c86700c5214e43480628013214c004484f909e0022425c84b0011211e4238008963300d458c4b17806e2c5a41fc025107d2476395891c9b0b1d1c5d64d4186e2350269bc3711a6d042601a8108862f026418b41cd812e073206ac02301a9035e01180d6840f00941034209804a082211dc037047511be01c846e88e700e42394471807211c221dc027087510e601384388a87026c2a1404980420122023c021008d151e04d85468a8b026c2a2404b8042012a069c02301a534f61638d3c9b0302846c04d0581463412634c82718d1157e051855e8917010424544838082120a243c041090d12260208488890b01042424455805e1152029c03b00a5158605185608ab3028c2ac455d814615722adc0a30ab503b601580ec81e300ac07840ef805603ba079c02b01e50c860508320864b0284192432781420c9a0e9c09f03a5076604f81d8809f00ec027405180760142597c2af165d044601e8110822700f40894249807e0922122c03f0489045601e811488a300bc228432381420c8a112c02d0449075e04f81d6848f00fc123424b807e092a22bc02f08ad114e017845288b300bc22c4223805a088a110c02d0441087e016821e83ab027c0ea4ced89f633b21e1c02f078520fe32b86610cc60024104883f1232226a6c1c7cd0666081c33a4d81858a0c8a6bfc075078d35f626e85da9af7137437c4d798f8214843e44d7789ba1e0437c4d75809a130a6b9c4dd0a5d35c623e85b3097535be2f7864c9adb0f9c4034d6b809a052a6b4c6f50bc1359e14883069acb112c3464d638e461be427d86849ac306cc1cb4d5f8e3a1c7c03b4d5d85320e52437c86f00f9356e16582a49ab311946934d5785de0bb41b04d5587d2354e2fc8808974f2e9c03e4d51986e1e9a435c06311fe21aa6a7c7cb0ce535363e085010f8d352e2128494980f0ca46034d4990b2219643280089a8f0b8416f83609a8b0e7c1ca4d438f9e218a465c91b1195350636985cd0fe534fe3828a729a7b07b41114d3b809a050269cc1ef072934de02685cd029134d616383949a6708dc331869a9a6315443264d2f8eb22012696c54515d32ba403e4d2b85420e52694c4410d0907560d3818103a9349e34c87cb0b39349638e86f89a47112c3424d21873a0e540c28b02972b01f443788568e771cbc5ca47398e7201d439d48d19232234268fc6750cf6196c21c4d1d86620f841c24d1b80e601c439e4d198ff60fce2ee85db05ae061458d807687e30fcc04583f09a2f11942cf4d1587d217f44044d13942a2a945558a451a230c541e884009a1f0bfc1524d0d8be218dc685c50b0b3134260398075077d341e1a9834f031603ba594cb29005e1a22682c5010ab1340e32b8bd09a030cc467fc3cb06c133f6107868696ff00fc5bf4cfb863a1df43e34cf9805600bc2c44cf7931e024267ac2cf077d33ce4d2809099e3195c32c8ab899df06142f0486f923221ba676c41f09c533ae015818b16ed24764a9891d145d33a6015802f0b15339e195834299cb10d424a4ce38396100a670c70319bf0c543d34c9d8146027422d8465193933763e989ea99b70c543d24cbf8b8232fa66cc65f0eb22fb266bc745177533561e589ba99a71d1c34c4cd18e8a1bea667c4350afd33363a78bba99970f244034cc98e8e276a663c541198b072c31c4c738e8a31ca661c3d717e133063a28806997f1b1c5a2c0a3013a2d1265ec4651977150424a4cb98e56028c050882d0d821f2265bc21b0d661a2265ac4350af132ce2328b8699631c146224caf93b61c1405a8c44995b1acc3424cab86be1a82654c36316320d82439c87300f9329e232859c994b))) (q (q (ReplayFast.packedGroup 6 0x19a476dc9c1130a390a334cedb06d30cac1f08669006a00dc1b44ee183ea0d1a76fc7210d152fde19583a917ed3b7602384989db7026c04b86389db33b2468e4ed787ca0f8c56d4df9866237e276ac0e103193b4e1c1838706720542768c4f90ab13b3e218849a9d9b26dc008801500262462765ca710e9e29d2764c199015e0542763c2e104b53b1629a846109313b0e0d185f115b53b0600989029bd337a406a4ebf814e15ac2cd4ebd8182161a010c023004221340914ebb889a1a3275cc49b13793ade22685829d6b339c7078eb383ea2bc2758c4470b053abe44881509d5b1b941474b698bf62da2724c5170b31380e2fd8b92885721bc2158ada908b380c4228a3b126e26dc7248a389d5719645194ea9946a1d3c5184ea794661d2451a4ea5819a049a751c72b0fed3a864378adb1c6e3a3c2bd8579086e10bc5f180c710c93a7e05383629d3b21bc56d8e371d3a3a3c2bd4e9d819a0314215cbe30856219274dc65d0cb6219274cc5f318d52116701884515562aa44a789cf1c913a5e3ac8aa29d2b06841b14e93954a1d245514e919c6e2f54747c5650ace2192746c86f15b621cc4238be31c6e10aa743c1ef054534661e886698cd22fa2422cd19108a3a1a745c3a119c53a1e7438a209d13158c5464e8793d226ac4b4832b1cb2383c1d08be9068a07d40648e870796397c0a883849d0f223c448884710a617942154e85812a026412e4e8185c60bb412b4669901217dc2fc88071cb207d4012832b1d0207fc0fa8203004a0cac2f28e371c5a21ac56d87d10ec21d94174866908260e0c1a0857c9d0339c474085650af23a0e20987d09d03212c423889110e60544174838a9cff15ec2bf8e2b086e2f8a73ec39f1cf705341c24e7990de2b6c5f18e37086e15fa73bc86f10e62b6c5f18e370856211c738c567019215ea215c565085615e2422c3a119ce39c41e8832b074221126edc3631aae376c0844e75884a1a2a739c53b092939c619589b112ea0f441d08807101217e42fb8e59068a0e141c180c9168539be064857c9cdb1f544ab4e6b886a19ea459c15111660a3a734c7d7150d399e5588749155d399632c8a849cc7367c2f987d71421398614b86fa9cbf0e8472ec1c30805396e2f381c90c65396619583a91cab03441a24d199c06346472a8ad29caf0054008803e9cab367c2f9832b15c2200c5458a1f06c208c43ee8abe9ca71c647204e518e4a1a2a725c0450935390635686869a330dec68c896b13d6288453d87fb0fee0fcc1cf82d713362adc3908e41077d346668c8e4a9c9f1c3c29f879e9c53080c32b8c810eca38a26f6c6590ec237b2725ca0f130a27046cf85f90bee390e19583d10742390a68cce4b0ff61fdc16b839f19d20dec6cf85ef1a3217742ed806901062b544cd858b13a61c846764e4d840619ea725cce9136639261f98e478bde367a722cd9f0be61f5c545416f815205bc5a1c2e91685390e1a283850802338c20180a902da0c2c06a887f10e50fce3fd83f30fed33be3fd87f705ae33a468c8cef0e421cd403b8e41830a062c2f0858b1c7f14946764cef8ff61fdc16b8ce91a3233bc0c580771636178405d8da499df0b5c67485870b161704281845300ee107c6774e3d8cc62b7271dc761100d38e63a48ae09c6f179c2f28afa9c1f0cac7074e358fba2a4a719c3471c631f2c2ba86769c5f1d3c5704e2d83ea07fc5f34e2b8aca159c57b4e178bca385a701ca2b1c06284c6e68a909c5319dc56d84f315f5389e38a8063121938964ea899915f9320e101867719060d1a701ce03153a2a6c6ff8a950fba2a4c711c75915c13886117822b15b9387e1d083449c3b21bc4644e1b8b62160a70cc1f317d1385e29d86309c2b07cc3464e138d121a1416a821e9c232f3c2ac4e0f874e38360ff83429c170c544244e09958615045304e0791b62f8a702c39f0ffd380e54e8dcb1769380621281f30d1137fe39087f69bfb1b043434dfb862a10026fcc3e106c537de32f87d09beb1c843424df3862a2f226f8c665051d37be3848afa9bdb19d456d870b15f537ae32c87d09bbb08041d1830f050e37726f4c87f10cd379e27a8be29bcb150424c4cf78136025c31b49cb939633da6f1c6570cb229c43bf8a729bc3195c32c8a930efe2a526efc32b0fa1377638682c29bb7221c4394dd98a061fda6ebc7030fed37562f28dd3886e15e26e8c84711bd373e43e80d29b9b0e844cd4dcb953a2a3c2f98a7c9b930cc41b04dc785261bf26e2c51f0a52130a6e1c2a11a41370629f853915f936fe5258dbd87960e126ddc4ab09621f0a6dcc0ff0b3d36de39d8077089e1a2a6dac2ff060607c26d9c2a11abe1bea6d8cd5f0df136be2948525084536b60db81129b5714a424541a58cbe06926d4cac9159a2b046d3c7470dcd36960d98166908321044e94da3923e241c6d0c6590ce5367e1f088089b3b29246cdc33107c20e0a64acab7144232545604d998a5a1e446cbc08b0c45365604480850c45364e3d587b10df136460db8114963f2c7c5514053813a014a6c7c1670bc1363607f89f89b170b1437d4d89883e110c63a49a5802e26926c3c07302cd360e32b82311b031f4434f8d3d8b2a0d9263ac6f913161d0a4d6c6fb13531a2c4c3c1ed130d269607189a386a60d441698220933f137c26b84530b05266e1958c74932f) (ReplayFast.packedGroup 6 0x1d542fb8804a04f07f47475025861a355c3d050238016003c0068966a04317ec5b3501f8a8218e280ec971203716c467c5019840a0eac1a1501787ce40566ab8806a0270a7c37d501199d225c2807cbb516de2e9a806ce2b0fa2402e337857ca013080c6225007840619d2802c1b903660e62801c80916de19a2800c0f5037a05027ffce2b1136081a7fec65b0cba2bda7fdc203068d3fe611882569fef1f2c2be4ff58cba2bc27f9c71b0df13fc60688fef886e10bc5784fed8a4a17827f5c1ad03ad3fa62d585869fcf08146224fe58e4a1c8c03b4fe3846219841b28105108d3f861b78fdf81d20d427eec07300e21d027edc39f06a93f662328c089faf1b342624fc588d611b456e4fb587760ef403b4f8b8faa2b043f38fb5084a2b4c7eb8a0706e228841188fc5156e37fc3fb872b1f162b327ebcad31f6a1f5c54687e7084a3f5c5f58a7a9faf27ac4b58a9d1fab33bc3fd8fd38fee0edc1dc850300ed3f460ae85e09f9f033c2be4fcd8aae130a7e5c41d09153f262ab86549f8f17c46dc4fc5958228847dfc20316993ed656987eb0fce3ed45108fbf0ff63f0e194839f06853ee622d84651f713ed63f387ed06e23ed27dfc1f304063efa7dac329140e3ed47e0cb6d06893efe3448ab69f7b0f2c5294fbb872e0e7416483c69f7313045334fb7872e0b241ce4fb58182033c2c48a7a9f67069c3264fb185ca078c1464faf872e0e6c17e8d5a9f5b086c3434d1f8a86347c4734fab86c63e4c1ea886e9f5319d47d3c7cd06853e962c38eeb133e17827d1c64b0caa06b40e94fa189ce10e27cfc9cf002600444b74aef83fa2bba7cec65d065a1f427cdc03915f63e5a7ccc7d106c60d8433080f701f62c5a088c1af02213e5e28a8f9583462b6a7c9c36305d60d927c8c56908ba16727c7c0c3065e0d127c6c6cb009a13027c5cac915822be632f8af89f1319fc34085049f0f112478d4f858026005401e4f838ad221927c0c4250b053dfe2278ca49d73026c04a8eb89efb03041a24f7b90621fea7bcc5690fa13dde1c18f7583be0ac41474f738192211a27bc53d09ed3dc616b83be9edf2b6c7b6ce9b0fa13dae210852309053da62b188629ecf080c6584f6588ca2952771c80518be1d3c55c416f865605bc50f89b112ea28741e883a110123d7c4038b6f0e8a1d2450d8ee3142e1c8437d828307053b8e1d0832b17d20e0c1c281fd040a06747714f6391ca150a7b0c0c10af939a604d8e689ebf0f8c7aec757100d2d6e39a8b5a9eb710d46094e859d0a080c4e84f59886212527abc02b005e16344a14f55813e028c32a4f53807200d42ce4f518e92201a7a7c85700913d362a1806311d53c2621b870f1c9905be6cf8f09065626844ee83d107420d141c2838316de201c0ce816e9e9716ec75b4f4988ca3d1e34c87cb0b313d1672e8ada9e87072c2034edb86620d8c6ed8567014e02bc76d857a985330a45168a0914760f845b58a290fba34645184f418e221e8279fc66304561a6a79ec5831e77107c79cc4fb08a5347e4658afb0402347a79bc39f1a393cd62ee8f339dd6162a798c3d119c53cbe5668a21132f0c544cb4f2d8e1e1c4442d88669e57072c06a4f29832e18e2793c53f09e61e7a73ac1f31ce93c9633287d098530da4510832b074230a45f44f2388ba3c4a790c1c902f618ca78fc44d1e353c76060858a9e3716b42c14e45814e0422689c1f3162521162d8858686d321141b48e451a262aa278ccef10399344e1bd882d0742344a78bc4fb0bc128362a08a0c9e2b1a1c34586c708a13c4e2b485989cd302643d24e6381363702722c3691cc60da44228e691c893c4622d8f0f8ac61662734c82d1cd13c3620c84709cd33c241e88b6b1cd13c2e2a087a49e130f44783c3a11bf53c160a68f038bde1772780c52309c53bce77985da9dfb1c643424ed790ca3b5a77dc9870dfd390e2f380d118ad37c60c9836296871ab439586869323150463b81770c6d0da61b48e43155228546cf8efb1322372c1f087dd1df926464fd85ef15520cac1bd8b430bde17740a68a15139a25344c8832b14fe17f42fd8e0f07c22b846ab836306c20e2c56d81050b2608a445288651be21f4277fc53d0e0e1e7a77dc5ef1df62a3a77ecd1915413bee08b832b0bba3bac2c3858b084a3bec54f844d0baa0f841b082310fba2a8277dc99b1c9a3be61cf8c369c87390c6cf4ef7808a125a77aceeb0bc13bce0d985e09de321a444c4eef8c6e13b43194eed89e218c2775c183017603b2774c51709292d0e2d88b429c8717bc1958e43142617740a683d118e1390e2fb85f906d215bc1f08ee9131a27247214ee98bde379619585dd029a31c2019c039006637944c04ee787c234661188dc8968733a42c185870bba176c06081830176059c20f84fb068a023403f839f09c62b9c3fe436986d2367c53689cd132239641f0880716de0e84334c32b068a0e141c180c9033a2d0a1b4c369131a27245098d1914d50da633483691b3d3b9639087fc86d30cac2f78369141e17740a68975126226c42fb85f907c2201c76dc38b070a0acc1748e3715b50da62fb85f906d23b6a771cadb114a0a3a1b4c5f306d227141f08dc904621f744ea46699b3e0cac2fc85f70be619a44d8893112ea283c1f08ae11ce2376c6e48d57019e2f5456d834703ba3a3a334c5f70bf2)) (q (ReplayFast.packedGroup 6 0x12341948947129e003c006800b1286158c600806d1252248400f901d020a0d7c20985990fb240ec4884413925224842cb8ec3202a318c209901f8fb2255a209c921003e1a7c331841310c940761948b6d128e01bc4a786430ac630044948921003e0d94635859d1d8617c4446887302a6235477c901518c6103458b8470a02b24a400f862b1c6e0eac808c8cd06853956494801f068a395462b4ef9819202da778c05d075a0d14204817b203e0c5a759c1bd03ae06ac0d38eb29d9f0eb442ec1c9080501b65b6894700de253c7ab892f065224a4490800f001a002c1e583a11d9e25c403685c3127e100c0e481c319ce0d146e483630802029c1278d4701aa21ec440886f10ba011c7624cf999f225c2767cecf00db0cec036806b06f60efc1d083cb16da251c7ab892f005600a420181bd20ba050a767c7d30742339c5b68947079637240ee822718020ca4321806f129e158c2b78929124200a4007800d003e002c01685cf08020c2415b8d47049e39dc49985f104f6166435f846d12213ace007800d0016100c048839f20b539b62d8858896db3d5c497800f001a002c80e87db12d60f5c037894f1eae0ca44948921003e2db46aa8809100e2dbc3158d5708062b6c72ac3ab1c6d2db62c78329125224847388d55100e2dbc6ed4b3f913e08220d4c5150d3101be005800d001e259c005800f001a01bc4b981a90c0a23ca0d4c1a912d60f5c005800f001a01bc4b98b3f10620074007800d00161f745a88910967f06a44b583d71eae24bc005800f001a01bc4b985b5065200ac01487dd12222ff41b1891f01ea050c2d481bd08b6100c1cf87f9167e1c6c4a98b890039256e0f38b4b0475191e18283f48353002c007800d20a601be03781a90fa625aa22ec29f07d60e720d4c06f07ae003c006800b1eae24bc2c785cb03520dc4481832906c208c4736406fa0ae250c3138f57125e0ca403785c9127e256c4b586431802191c1e98d47080e073444a889710b61172323c32920ae250c007800d00163d5c497806f0b92190c49f8563067624a4490802b0052395442c8adb08c216642ce850d01ea041424a84990862109c023824d06ea05043238eb316da0d0a759c9291242007c0ff8eb29cab0ca482b89431eae24bc03785c912b625ac321893f0ac624a4490801f08ba215c42d886f08c216642ce850d020a1254218842710ce21941d581f90685190e1d68e5488bb003c006800b08ba0e7c82f896688bb0d141a180c91252248400f845d10ca07d40fc80470c851176494801f084e11746318495092e13b482480469cbf248400f835f03ba40424adcf57125e01bc2e4893f20ae250c2b18627065224a449083d706c640b4083895b185e397c2018401039a351c7784e5f801600340078b6d96da259a617c5fb08c216625fac3d7065240524adc00b001a003c4b3833b06520f5c82b8943001e0034005836301ea00ac7ab892f005201bc323814106ea093408385c9127e189c418801d206a256c1868ef92049256e81689291242007c56d886f10ae224c02381cd08060eac321cafb205e3b3a290c1bd028501be19d8f57125e163c0d48375049a415c4a185630b1e3d5c4978329125224840158029003e002c811806f028603d408a905d1f260d942cd859d031e0e7c28a8345068621cc06481dd16963f1411d406f801e003400581bd012201bc47f409187962fd2037cf57125e073c0de90571286158c036806b001a002c037839f08060f241eb896b105214840b4839d0c86208c17f80910f0a0a92321c02f0052003c006800b0bde190c2cc845b097a1f6449f84651221148641486090fee176c32588230a42397a037cf57125e073c0de905712860ca4035800f001a002c830840306c640b420383ab020a041c6a3905f12d601bc1cb839502d21fec41886450bb61ff400e86f51ea2256a037c96b20c224a4490806b001e003400f806f00160fd404782fd073605a43fd88310c8a176c3fe801d09c61c0c81a8ee515b6254c6178afaa0c30f5c4b5905f90521fea82ec58f0652003c006800b01ea04540d78363036a0f2c82dc39711fd416642988f70bd5415e7ab892f0b7e33e20d4c02b0052002c0a3814b035204527abc00b001e00347ab8966a0233e444324f578016003c0068f57129e0ca4808839f0ff61ff441888290e0600744b583d7204a0d8c82180ff20ab24a4490900ea0230ca4007800d00162f4c808504590ca3e5a7abc00f001a002c7ab833b022e0ddc1948029005a072c82a8361080e089c18482771206094c8228126a0ab002c006800f07ae25ac674894320a2414e3ed89729eaf003c006800b1eae1f5c4b94f579eae253c007800d00164044828c0ff209f072c0678120a09b0eac7cd4f5786523d5c0678345001e0034005839f12ce20bc3fd4dd79bae19ca825c749164941260ff8afaa08f1d7c4375045819e40421f4c3e906c60684404504387d203ec1b15041805e00b4362868c918b214c462503f963231aa7abc00f001a002c4b885bd1ead40f620784c8a0773f1433187d0a073041c2cd50378c36176a72fc00f00de1bcc2714d53879e397a1f2c3e51aa52e463aa8b90a06b1d542fd880ca067101c0ba8400985f3a6c6175031861a355c3d2502f89d613b4631502da056100c0bb817318ad40ae0be817918ad3be677c8400a053) (ReplayFast.packedGroup 6 0x10dc2178aee92bf0bac82249538eda1aaa4a7cb3d08d6250e265841a925f195c499892f127e250a4a3c59d0a2a166a497cb3112f624ba4a1ce2115b6095c15d8afa927f08bc740869a926f03f42cd8197024124ce100892f83ee2bc2495c5630afa080c494842f068e0d243e6832f205619d442382c110cd24a60fe832d068d248607f81208827033c209491d8f06404a45dc3ab040a0d22251c30f0402095a209c2031ff61f3459941e58eb2201a08ec309080101be0e5812080db2bdc023845f092d01ae1868e62805f158c2ce402d8bb600ae29686f8805306540cb8808803f0cbc3e8400d85d60032007c1e503ba0d0a006c2df0801002e495802b001e0034005802d00d624dc49f895f003e254c1aa80291266410448e89668053003c005800d00522444118806e8053007c4a9893f12be00bc01686ad0d11007e007800d001624fc4af841300d624dc014802d1caa10042018309023a246c7628947003e1b4445d8281044e0dac674401f8826003c006800b00da3954201811d12363b144a38e6b0802128c15d89291242007c4818c870616250c7188de7125e17244a781c31fb621cc43385f109de13d43184fdb801e003400584131caa100c25184010576047448d8e6b1d8a251c481830b190e250c7188de70ac601ac490801f10b621fc02480d30afa19c421782590452211a6f3c563082624a4490801f01fe06fc43183670b3a1454114886f1bce10aa762c06d001e003400585b90b66245c0e5894e9cd7104c007800d001601b419a836301ee041449785b912e538c6007800d001601b420981c9205a253c2d989729a8f0cd44abc5670fa1128e007800b001a047448d841300da39542008309127e257c03782271176240c12782310cea255c32c86b7123e1db4355896709461c6c3e14c87a00201b40358937005600b42e18c86917700a401686d104f504762098e55080224fc08e806f05be38c46a384330cf619cc0ee824f0cae08ec18b8b4b117538c672a811d00de089c2098401061224fc4af8029005a0adc1878b311266255c35c827a9a8f104c72a8401023a01bc16f8403127e24a400f8e3102ee2bec45c8ec5062e250c1278e6a823b104c72a8403080201ac4948921003e0aec08e817709ea219c5f1889f1a8e0d9c1b081930f9a0cd41998847085219dc10382550616126c24b850b10dd351e494811d09ea007c2098e5508020aec201817715f6239c45c893f05be3b1418b894304a610d424d84970c5e24ee2858546823b104c007800d0016395420082bb080601ac49b802b005a01bc718843309de126c4b382531a8e24cc1a9893b06d60cc448b811d06c538c6007800d001639540378413080610047188ec512e101be007800d0016104c03589371b9201ba762c929003e3f6c57d88b9005600b4035893706a624fc800806d05be0c5c12683790b7e3b140e1894e9fb701b40e481c5129e16fc4974ec5805600b4035893706a624fc80089291242007c5f18afb10de225445c8317049a094c1bc81172036073476289469c63104c72a84031252248400f84350afe15e40b987cf0ace1594718886706c207744234e5580d624dc015802d1fb525ae31c850d0a8924fe007800d0016259c72a894f001e0034005841300da01ac49b802f005600b46a3835306aa24ec1cf833106c61004201831512660dac48b80ff023204744b985ab0b66250c49f896b12ae32dc4a984351fee1e7424d496b801e00340058e55129e01ac49b8d4712760cc4209802b005a0d541cf8b51070a23cc4b5814d0c1217727fbc4351fee2f4272ac41300d624dc0158029005a39541cf840108060c2418a81bd039624cc497836b028209dc07a9015844e0d9a209c00b001a003c20950118f3a1022800c06d005600b403589370fda0d4a7abc5631fb13ace1cf8ce280db002c006800f00d624dc036833100df01bc47f4e5f82c6177272ac06b126e00ac01683549a8f00ac0168cf9876a0d52674c91716db03fc1b34521885e15e2036c00f001a002c0368413879623fc035893700df00ac0168355076a259a036c36301ea01ac49b802b0052003c006800b005a0d541cf8403080206f40c98d470286245c07f81cb0016003c00689730fb641544b5406b80de2db44a3806b12d62edc4a7406b8fa633a4005800f001a33e4036806f129e2db44a38ce91d66148419489291242007c2b1864300d60d94635859d203a3b0c72a90150192318c72f8431209a0d0a035cb6d128e158c005800f001a01b447f806f129e33a475983c90a4230047ab892f065224a4490806b005600a400f80f5020a0d7c0a18413037a075c0d38d0d0c660e5c56d839f202238da759c06f1eae24bc194806b005600a41b180f51d66050a290cf57125e0ca4015802907a6351c7c9840701ea1482674cb6d128e01bc4a78f57125e0ca419d8ce91286407c12683752002408c1e9822d06c1408e1948b6d128e01bc4a78e0d0c8630044948921003e2b6c73b8e3715f6000c114902f06c20d942098630a003158c01580290be234348008c6a9c1b0eac706501f8652408c1e983610472407a811c32916da251c037894f19d2250c3218c0120460d8c1b08105181640ec11b901ea0930fac1ca503b8ac624a4490801f1cee17c42cc8fc51153119c454823a98170eac6058342a0472db40378ce90b9e)))) (q (q (ReplayFast.packedGroup 6 0x20c6324c738ffa200c04f80a30bde1934313839f18e6045c2da85bf138e434c4e14c73813e028c32689d3195e31cc26f896d0126249c4d790c30802100c189831520f2071444e8afb182e270c21b8673173a19ec32e8206982f027c051864d00d216ec852901c870f027c05190cf0bde19344f589df1cea270c2df85dd029a305c3908ee5073e435c3a288030df60a0c1c883871375435e5dd89ea982f176c2ee808100ce020c03489db19da138c3a4858b0036201c8528ad5054a0f2460b4e75a19e27ac4ef8e751cd6276a73ac9eb0c4e25b4049808100fe020c3908ee5073e0f5c2008403061a0c540cb89b3177614643a7885513ae240435985ff1f5a434c73a8ecca1ab25b40498401080640b41868f18a1a717ec2fe896d0126200c3ab8403205a3c62867c9eb07ae433a73ac0cf173a39d41a450d1819e26ba867c80913d543361da8c36a17b42f44e350cb839643268088636a18f0cc460f4b9d97a6033c5ce50c5857610024a7c86717c6211c46d894ea1871c0c3cc87fd073e1002860c329068942fe0b2839aa17b18144e550bb91ce1512851c5ef214542e6071858aa16f158c5eb50b582ca1782859c24b04f5319663289caa1630fd41ca50afa1522bb2770c32d1dc142b61f38757101908a619982290d393db656d896d124e04141ad8f6c98b7030462d50a9a1522ed2855c149029602e408a4c9f92da028c0508093124e11945eb859f1e8e1f2c2b585690e8a1d3c3ac876310121a7c4ef89db033e1c647108c9f0f8542a62f989cf013e17bc051864ca14f151431b50a580ce01a43fe85dd15aa0ed477550a38bb6272a850c4c31f96131283ac6b320e9427e1da8394a13b1c143734d3d8f9e34f279ccad91e71426e5298cd91495426600c80eea12f0a8437f508f86a60d3c0c5908ea12b0d3c849c3b1076601da848c353069e1a1c344818b0a06423e16b8076a11b215448a508b8be620142cc851708e12c0637982d516023482844c29f0f0e1bea843c29f072a0c1437d4f5d85c23d72842c36d06de013a2d7c5af0b05420e3fd87f707722dda840cae7077a1fea83fc58b0d060d5283ec5570b76192a83dc62b080541e64038b6f00520b8c56d507799fe294283ac6b90e8541ce01380250cf541c66a38333108d41be07180eb02d13fb67f685dca0db26bc00980150022245a835c32906c141a629f85e519d1419e0c580eca0cb1d1c5195063941228c44bf8a229a332a0c68c8a4098cb20a463250618396417662c8402a0b70c4c57e5057884a406c2c54f13881a3c4a248c4250ade3c7420681cb12da249c09081270b2e03e42488c6f09e210e446488cf15ee21840fb804aa0ab10942c580c1024e3c6c24889bea0a71c0c3cc904d8ffa0e7c2045045849a123482089af0b7241144e348518cd60cec05180a1013a21443ec89d70cae2e0c113827b0d3207cc4c1874516621c0c37d87c3195e277a428c8511fab1f644eb4851813a028c22d84bf084a19ac05080690cae19cc33b870303e602d413d8c69044e277c34d87450f322b6422b87fd0b860e7c428400b80163f527e9c00b1fa53ed60058fb49f0b002c7c24b5b80162d6a7f2c00b1fc90fce00583f29caf002c72b4db7801636da6d9c00b1b65370e0058dc2810f002c0434d95801636526d8c00b1b6102160058084807b002c01e40898016022201fc00b007d010600580408e77002c39d4d21801634826afc00b1abd341e0058d0696ef002c5bb4b2180162c82595c00b16552c1e0058b0680ef002c03b4b0380162c0a573c00b15cd2c160058b04a08b0ca42b186bf13ae195c3e8504192da024c493903b819e072c49488bb024e3a4442c804a98cb028c04f8c64a0471afc4eb501f8a06114a80ec4530b15406e0e580c1124140062e180ec9fb713ec2704f95859e0c8a762c18502cd38c616382a29bcf14347ca4b2f9bce002c39089070e3600744778ae7077a05ac381803111da231c3fd882912de2cbc3cf87a118ce393c29c830d06262f8c4358fdb114225dc7d54de78016252c4778ae7010a021c59783f515c2379c47f4b2f80161c6c00e8721120e23bc5738703165e0ef43fd816b006223b4463882912de1f644888b310ea207cc1aa80c101ca03ac48b8971039623343a9812101f639e2597c00b0e423b144b1871b003a1d144778ae7077a1c9c394803f0082252c3a789110d561f744b98b2f1c6223cc48d8bb50d7e17bc11085dd15aa0d527edc00b02d600f401d8031118e1e7c3d08c670a820c4c481891b1cc603ec083891712e60dac07285b9028d3b1600588ef15ce0ef476288250ff53b16005803f11de2b9c1de871b003a1ca43908085010e00ec4a583f506460f5c7628351069e060c1108b6504fe23fc35e8e2f12213b161de801d06de0db448b8903062a1fec4178f4312dd2cbe4a5801d165e241c390891f1cd71d245dd4b2f80160074246894b0fc200fc020803111da19ac59788ff07a22b847af880916de1d143a785ef0bfa23cc488807d0d5622ac36f85dd049a05341988dc90716078c11d4b2f8016252c38188ef006223b4463837b1c621e7c3d0853d0a6e0c341898e5500fa2b6c45a8afb02d62b9c48f8659164a19d40ef8b2e9cab17f41ed880c9c63002c4a58085010e23bc3a4891f15ce0fd46f3cb6502ba23ca674c5f30c61321e41487f695df) (q (ReplayFast.packedGroup 6 0x1f8433587950cae028404e81cb20a62cc433981f3084a124434f82270b16160c82b80c1138e049c2d682510daa2f82248c1970922273a1afc197139e020403f80831d9a0d7c3ce81cb20a51e76041808100fe3b340e08197139e43dc4eb87950cae32045988673136607cc3ce869f0923072c2489055138d1e7621290f7032e273c3f0866b01420274113827b0daa3c6c82b89c686bf07042b78197139e43dc4eb865712da024c49390e10d32393c1af8b310ce61e7c3d090fb040a10342a0853905be10e446488cf15ee21bc031810117b90d7e0cb89cf21ee275c72786570d32438404989270e061c443fe839f039643240068ce31f360d7c5ee41c1810201fc04189c317ca1d143ce8ecd03821c0c61641c1a1ee275c0cb89cf21c2195c5e8879f0f4214e416f81c0985b31640678b9d0ce20d223cec197139e43dc4eb8be50e8a393c32b869921c2270c0498927067630b438187110ffa0e7c0e590c9001a41842048f9b0f3a179c31c4c2da1ee275c0cb89cf0cae1a6422d90e113861f8408b80a3013a2cc45e886730f3e1e8487d89bf084a10bc29c82b7049e081c25e889b0ba223442c7846e97cb270c0cb90f713ae1f8460289eb0cae045c051809d1d2230b44db8be5199e19cc21284bd0fb61742667c197139e1c0c3fe83b513760f2c8304be5832e273c87b89d70fc219ac3ca8657014202740408067137e1b545f28bd11666150421a89db0e0607cc72586fb0ffa26cc1da8e8704f530b64e18197139e43dc4eb865712da024c49380cf125240744df8bd1086a333c3878711185940760cb89cf21ee275c4e18e91091a40746409040a03b12344e18197139e43dc3f0866b0f2a028c04e87030e0a276c37c83c3097e1b5c12690409d23270c87b91032145070687b89d7032e273c067892912da024c4938c81166208147488e9d10b2070480e5103980a44063ed89eaa147271c2b1845b010201fc04189c70916166421090a2a1d743ac26250ff86520d92420c5831082162a87ecdc9137543ee32e81dd0ce942364b680930ed742343b550f98e0a1e8287bcc0515d943d63b2880705d64382879c5390eaa1e7a878c1f30ce943be32b8672a1db0ca45854d4f9a9e15e2875c4c3083a115a874c2bb05821022873c4f509de18e2872c2b9062d3ba629a8ee8a1c72bec42c8048a1c3195c34d50df8e222f8a86ec65717d9436e38d87fca1b31d2463350d78142027414081eb04fd30160cb89cf176e30144ef8bbb0e8a271c3ee89d70eb2276c4f3807f0102020c4e5871b0df21bec26f88ef178e1772477c07f00ca23bc00b82a102cd23be040806711de059415150d588421212869c71b0fed30165dd8197139e1d3c60289d6a19f1d5c3d24197832e279a85ec0c1068a03a44db4bcd979a0c5a6c4c4471b11416e404819f0b3502e604f809d00ca052c0a480b901e53db64b68093124e3b76186905a993b027c04e8c9d18ae16740608e4981ea050a6b6cb170d3d31ce42b8edc98cb1d5c6b64c17a0f2100a300c8551202180256ac0fd0bfa166a2f4c5191c9113de10a8354899b0f643b28806870f143428c879e832f020403f8083099a20c4414819713a60e1c4e54197899a20c44ef882913d6027c05190cf0bde193427b89c70b6a26bc2d989bf0b56270c313896d012610d42f487fd073e2e744db83b513760f447af8b6f0806065c5d345e9886a26bc38187f51fee19ec06080cf03e6319227bc09f014613344148831219e17bc32689df010201fc033808300d2272c1c389d3195e13dc4e185bf0bba16ec2ed84df08a6305c2c586f51dd62b541fa909e89ef13344148831219e27ac4ef85fb0bfa189c2f487fd073e31cc08b84f698e713344178083010201fc4188829219e27ac4e583870bd21ff404f80a30bde19344e989df18e62b844dd83b51d9a0e7c2b7858f12da024c49389af0ba63e3c0678b9d091a0d247b68aee91eb402c63c45e9899a20bc04f80a3105220c486785ef0c9a189c4ef89eb0bfa17ec03f80810106272c1c389d30e061fd42f485c9135e23d4852c6750f9a3d561eb8b0a91eb1334417809f014620a441890cf0bde193431389df13d617f42fd807f0102020c4e5838713a61c0c3fa85e90b9226bc2b181f31eaa15f42bd8437085e19bc47a4f6da14a2f7247ac96d124e0f5c8168b0b0bd641c447a4f558182033c63245e98ade163c4df85d3086a2f447fb81170cf603040f985e918cb0d544db4b6789be176a2f4c96d0126249c06483411d3643541ec8ada89ef0f5c86a44cd8146027c328808100fe020c27b84cd217913de63289eb0fee028c04f86510bde1cac39089df18be276a266c0a3013e194463287fb13d617bc26689b7076a367c4dd44cd93a6028c04f865118ca1fec1cf89eb0fee1c0c2f78f550c4e3db44e185bf0b7626bc4df8fa91f1e3c8c381896d0126249c05a81fd040a1b8438d8865108e277c46f8b67099a13dc1a287cf100a24dc3ab8ada89ef23d44e18093124e0304065858b10ce17a421284f69edb31944f585630146027c32885ef1eaa166c3fd839f0fee1c0c85284350cf63db405a871b13bd42962b1896d0126249c4df85c9135e03e40678bdf0afa0d24494842f15de080c432817710b2407602581269edb158c2cd896d0126201440487570eaa067c7b64e75862a1022632c08100fe) (ReplayFast.packedGroup 6 0x274c13787210e56276c5f289de84df01a44e981970d0a1a2c365826f0b9e02e25f2cbe51faa065c63184250ac6163c2b787e10146027464e8cd3188e173a5f2c06913a61b2c35989bf1b0a275a5cdc27f21ae092a5cac5f71725214624a862917ad1dd6074835f86d60d4a0e0c5b101d902d61eb906a80d30d7c03489e70cd6019c3ba81c107920f2c4dd80b5136e0ed484f834f108307b411040b5980a27ac05a89e7104e277c3ba89b3062a080c12b82311fa907063ba89b300d207044d7809f013a020403f808310823b34194820306c6328c1a34841980a27ac05a89e7104e277c3ba89b3062a10041cf8407032e273c5fd8069038226bc4b6809306a21ff406080e90e06270c66f8c670a1e18bc2bd8c570f9e159c6ed477593ce01a442089bb0eea089c5ca836120d621444db81f3076a0d3a5cac841137601a44f38b9b136e0ed45ca834e973730144f580b513ce0f541e98775044e01a441389df038226bc0cb89cf12da027c04e8093124e0ca41b280f50282030445d8345073e0eb41fc8dc11aa11dd642089bb00d219ac050809d010201fc041827703e621443ba83c9172a3b344c18d4519152e560f98c0513d6279c1da87fd0e062f92428c9e70f9a0ca433a90cd136d1dd604e80a100d209dc0f9827f108226ec4f381c1135e027c1b180f5028203041a389b7076a03a43ba484193ce01a40e089af0142027c04e83cb06620d841b1822701ea09fc13b814103e603045f489b701d20d343bac7fd13861c0c7fb8b31204626fa034cc0513d602d44f3882713be07044d78197139e028404f809d010201fc041806913760cc41e5836106c6089c07a884113660dac7668be9074202440f981fd068a00340e4827b0182029c0a18b9510a21dd44df4b95816a30144f589e7104e07044d7866b138603542e1887b0daa21dc347823a9083065c4e7896d0126249c4cb8315045a0e7c1d183a517f61ff46e08ce080d30dec60289eb016a279c41389df0cd607044d78197139e25b4049806700d221044db836b076a26cc3fe83150e061cf43d387a117921b84287853f17f62e54846886f0462215c024825a972b30144f580b513ce209c4ef83150126249c1e9822d080240cc25188c5918a0eba420c66b06760ca41ba824d1082270c3218b950eea26fc5cd86bf13ae31a466a4b7d96fa12f2634c657065230144f580b513ce190c41389df038226bc4b6809f013a024c493870f0e2231a44338be3018203240a180f506ca3eac11b8751108e312623486989737028c04e806921d51dd60cb89cf016a30144f589e7104e277c0e08093124e10d42a0849b0eea3cb40234b95865230144f580b513ce190c0cb89cf06760dd4126882713be0704049892718d2333c387871115f621640238851173626fa428cc0513d6279c0cb89cf208a2142420cc0513d602d44f3833b06ea0934194882713be07044d78197139e25b40498841073e322c85e8587195e16c42e189c7137e30042a09031189219c424a849b08c22e54023484193ce30144f580b50652209c4ef866b00ce01a43fe87030e7a40944208c498dc2279c60289eb016a209c4ef81c1135e065c4e785b10b8604e44e389bf180215043cf858b084a19cc7748657211921064f387fd180a27ac3818583084a21043394c2381d2162a445c2a10df502d64f3888b137e020c040807f18463b340e089af0652312405a89c30cdb170c2c340b58106020403f8ecd016a277c194896d0126249c3218d490ffe0e7c6458345040a07f4667870f0cda2f8c71587d09a930ca4321870319ab31a4667c96d0126249c0648ccf1a9e10dc2178aef191619d41d58ff4999f03240cb89cf12da024c49385e50aee19ec339820503fa196c5784c698c86065c4e7896d0126249c49488bb068e39fc2f2900d17c53126041808100fe3b340608fc0984702d44ef87fb073e0ed44dd8997136607044d7836b1376028404e8c23069a30b613b82271a01308e04f81c1135e0dac69d80f5218d2cd61b585c301d235aa445c197139e02d44ef85410fee1c0c4458cdf1365222e3fd839f0fee1c0c0e089af010201fc0418b351386222c76690f713ae195c3398425065242f42c5488b966a270c60289eb0fee1c0c0e089af06d6222c0f98be5908219d259acc0513d61fdc3818bd11083195c7ea4775886a07044b6892717a239347fb865d0cb6011c0648d48816b21044eb8c0513d62cd435b89bf0142028c3ba87c50e0631a44ed86590ce62f4433a8425138602d42c14841980a27ac63489db0cb2028c04e8841137e1fdc38186730cea109405a84bd098a116c3688c48908330144f58c6913b6196433587f70e0619cc5e884251082270a0e0c1c113cd2f86437879d88da3f1a248c40308120b8418b41c1892207044ef90f713ae195c60289eb0cd631a441387f70e0619cc21288408923065c4e789c30382277c60289eb13ce43dc4eb865718d2276c61880a3013a1e744df8491166219cc05a8425085e131425e86d108b626cc34f897b03ee094461181cb024d1246602849113d51e764e181c113be30144f589e721ee275c32b8bd109231c0c62741c193ce07044f1835f980a33720e0c197139e43dc4eb865703820d7c0e5879d0d32124438187fd073e0ed466a8402892343dc4eb865716621244339479d8382065c4e790f713ae))) (q (q (ReplayFast.packedGroup 6 0x11f408b85b9138e158c60080a3084a15f463180c10bca09bc3438703188e277c049834107f618ac3178c6b01ea05041ba827b044e41ac1fe87a687f7065c4e78d0d1eda1022049c083010201fc4cb8ecd032e273c60085630652190c4b680a1013a024c49383430756301471b89b304f6089c83583d307f6343456d426f8106020403f89971d9a01a44e981f30d06312a051c083010201fc4cb8ecd0b6e278c0cb89cf00ca019c4df85a7138611f42dc89c71802158c194864300d2274c4b680a3013a024c49386890d0a12fc0f98703188e116c1a1826f13be16641d585e51c6e17c43158f6d15b60f4c20345a78106020403f89971d9a0ca403389bf00d2274c2268c690d1111f64cb85b706ee26bc041808100fe3b34194806913a6028404e80cf18f207cc3448281084a26ec4d9406580ce26fc051809d0986019423e90af138d01962db806913a6019c4df8b450146027426284250172020c040807f132e3b3426183290142027c0328fcb17360ddc2d38143018203cc1a3801703e642ca05cc083010201fc4cb8ecd138626cc1ba89bb017243422dbc9e7132e019c4df806913a632fc65c89df18da07cc34385b7135e173405c837113660c543ea8c5313ad16de03489d318da07cc34484250106020403f89971d9a019c4df8cbf1386033c65185b716be271a651c06913a631b40f9868900ce26fc04180a3013a130c3eb87d51f9531b603489d313ce020c040807f132e3b3403389bf197e270c1948c6d18f226ba636c06913a6019c4df8cbf132e173405c8371136631b403489d31972277c18a8ff8973701a44e98067137e1b2c050809d01022e6a4f5c65f17d9276e226858a9377020c040807f132e3b340cb89cf12da024c493857d0afe1f3c2f285e71c5a0d1a4dbc3e11b91265e03489d300ce26fc4f38ca3132e271c03489d30fb61f744f589d717fa276c4db8fad1366279c4cb89c70fb61f743fe89eb13ae0ed41eb823121f9265e4f3806913a6020403f8083199233544e1856319ba10942be80c11396265c3438355136e0e7c1da8ced137617841e583311cf5265e03489d3032e273c10d868313661ff41cf83b513762efc4cb89eb189e277a66ec197139e01a44e986850d12311c4db821b13be276c4d98c41062a27ac6298fd499ab33240cb89cf00d2274c03389bf089a2d142c585c3018226bc669c1cb1241332603489d300ce26fc651c6cb0d861ac44d989df13ae0c5462987fd073e0ed44cb89ba98a71c0c4db8cc90f412fe600b82151a0d23be46e8ada80cf279c5fc8c4718a62fe46238067010201fc0418ca30ffa0ed44dd8d9f15c217bc3a289cb0bb61774676841f11de1bea651c06913a62fe4040807f01063b3465186c50d5a26cc4eb8ccf87ae32be118906a994701a44e98bf9188e1a1c0f98c22989731641a14c239f861ff25fccbf91846065c4f387f710761f544ef8bf913ae019c0cb8c2313ce1fdc41d89cf0a82109462584650929327e41d87f697f3065c4e789df0fb2275c2a08067084a2fe424a4c2393be26dc4ed8c230fb6271c6c28fd4984727ac0cb89cf0e06311c4db89df13b615043a4879e9837030c1a34be583e6322a3b4cced0bb5019e3b489c700ce1f744eb406780d2274c0338685188e277c0cb89cf0a8226dc4ed870315db1d1c3cf4769832e273c03489d300ce1a1462389df136e276c3b48aed13ad243e4c383948ed3019c03489d30d0a311c4db89df1b0a276a033c06913a6019c4e3876913c61b0435789df13ae33742328197139e17cc3a78f468ed3065c03389c7091a01a44e987e10ed21acc35689df121e19fc5f289db0fb227ac85485cf0baa308c4c386a30df52f960cb89cf138e2bb66208aec921f1da403489d30d6626cc35689df0d161c0c0cb8df3139d1da603389c700d2274c4eb876913be243c6c289db0d1626de03489d30e42279a487c067138e275c3b489df00d2274c3f0848d0dba086c6c289db03e6020c040807f1d9a322c1cf89e700d23b944e9476980ce271c4eb846500d2274c3ca86c5188e26cc4db868b03e608c44b689270d3e1a843e587cd0cbe198c2f48e810ed23f8c48749b7832e273c03489d30be6327a033cbe513be311c03489d30d5a275c36289b3183626dc11887db13d6019c3e6869c80cf06944ed806913a61a2c10a808100ce1a6c3a286fb0546279c64ec3b51dc9306e5f28c1a98f7005c0764c699a26162a623c06913a61cac4f34c1b80d2274c4ef86ad13ae1b144d9823106521a748804be598f6065c3f0879517ca1c0c3ed883b18352f960cb89cf0a821e7c3d3806913a60c544d986b313ae1d3c880426f8106020403f8ecd1ce21f844f38bdf18c626bc62389df04de2f944f5426f884a163c2b7806913a6065c4e7896d00ce249c67490690be6150462f8f1313b610ec39088c90d1609bc57b81db043d2f964f38083010201fc7668bdf135e311c4ef8c63084a163c2b787e100d2274c634826f17ca1c844ed865f1fa931a64f3806913a6065c4e789b3062a2f243d089bf18d21c844ed87471fa931a63a2806913a61a1434586b1130e275c37d8cc8988f065c63184250ac6163c2b787e100d2274c39586850d5a1b0c4eb85cf193930160cb89cf0126249c18a8cdf1792097481790e297cb318c2128083010201fc7668bdf135e163c2b787e100d2) (ReplayFast.packedGroup 6 0x40265618a1d1562402451a516d811e02341fa516b958e32c455a51698be62a7a8b3c34f06aa0dac07751658cb219da8b1c6a503e145865408a8718262a12132c61922c21f4c1325161a2be133c838515f8bbe0e3c3fe4265a2be1a048b08fed089a113c1c9838f02ba1f6436e81f100ee099416c5161a2be1a0430c808f0fb24584365824903e20e4c2ee51618036114427d85da8d4f2b2c5458a65157e3614563452f8d02006c22884fb09fe177c2978393090e1a9c0f8515f8c32176c21284dd22bb2b2c5638c131569456e51a8a33182628ba8acc3b900ed455e27f84509ab702240438d5b054a0b248aac7fd137d454e0ae818b0735452e4008011002a1d143ac891f1a42452c14c85a500ed453e58b83608b4b05742ee86170b4a168c8a7915187ea0e5a8a7c01100760e7c760818903163b342c38143065225c45e9906ca2970a7c03984d722961be457385e1229b058c4df514b8532184c864514980ee135c6d851478df61c746af8cc99d8233228a2c30107e902f60d780bd0229450e3618b8ca2830f7c56d513f845e44f63ae869aa21f004c887513b886a30c44ebcb331ce215fc4eb8578a2730cc41aa9137876a294a89acfed19da1782899d1310f2a0e7c41d8091068a307c06081190b0e16fc5034f7d9efa162a898c7fb0fee1c845ad8185031644be7f685e119da162a896c7c50f7e0bcc16286c506413ce66d88d5f1e7130161068c04a2571b147a0512986721f42893c6b3041e2ca2892c5b11761448e42c80469cdb03a47365121878612fa88fc827213944760b1807ea23722fc248511983fa2bda88bc63d0b05445646a8866a2270e8452951118fee42547bd510f802200544a5510d8a5a06e41828012a2173034187825c9d4b071475251098f8e1efc1688320a20f227c433510589be379a881c0150022004c4b9493b892e24ec24d510184fe09f41668322a1fb01dc2278582a1ef01cc0c3855b0c9943ae0228122a1c716fc2c350d780a6173c0a34ce98c1633a243bc31d0f850b960ee82e5056221da823c761208d3d668178f58a1ab0ed45cc835101ca2dda868c7bb0f620b62864c5dd0bb6057426b807690ef08ec43b82089abb0edc6ae50c585920a9a85ec20f0d1142be543874f150542a618a8f42a14708341a7509d8ff61fdc84ac7311f69424e1e58382a1230a74009508f8cbe3072846cb5b0ff942163dc864ea1070e6c0d88168a103074c32650718ffa41961dc9061876e01da82bc7fb0fee0ee45ad5055904e3f52829c34f208b32141aa504190623f52489c80716de244a59aca3114e228644ff8b3514bd40c616090c4a0470a541ca501d8ee21dcc008500d81ba19b2032c06521093fd6032908e9fcf019484a4fe580ca42027eac06521053f4e0329090801701940054fc780ca3f4a7dac0651f692d6e0328b5a9f8b01947f243f380ca0fca677c06519dd36de0328db69b6701946d94dc380ca370a6d8c0651b61004e032801280230194008401580ca005239dc0650e7534860328d209abf01946af4ceb80ca33aa5bbc06516ed2c860328b2096570194595404f80ca013a028c06500a101de0328076960701945814ae780ca2b9a582c06516093f0e2b28567162d3e861028b3105820d0a7cbc6b70eee11ec3554f8b80ca019c0088015002601043554f858e361bf27bfc2d304453db616a835499e7019430c861b19e53d06032821b1f5a1a24281908e9e5b0f5c5664ee9986a1f341b24ed187ae0d8a760c06521253a4643e88949d0f239447388e910de2bec11a80c7108d39fe0328ae70df5395e032807709a6176a718c065002a3b026b0c1b91ac138b610186769c4b161c2c585bb08a538860328011002a2cba6f3c6ff0df20bfc1514dc186263d026a8c0650026004400a88fe9a93207437c4d1f879632a2689c06521021fda686c5f3191d341e291842109c1136e00d84db054933a603284d700ee055c2ee4ce1841e36d266ec64f0ca216cc2ad4aef835e2bba3dac64f0f6a193266ac1b9197133260ae839a997f0a6437d4cbb8eb228ca65cc1b10bb921de43b889a994708c411b82068a7b14f4219849498db2f8c433886f113e25dc8124c69809a1742629c5631839043e08780849897146c7684c4781fe27ba621c10b0109301611f827c97370b4c1ca4b0180ca137c26b815d02ca01dc580808696ff1d6486e4b458662288a579ca470406282a577c0bd02cd279e21a8cba93c701940088f8493bf28d48328a3093af15940fe8af293a70a6c1ca49cf8a3613e42ae49c78786176a4e1c5c70da612ea4dfc0650026005400889669377130426184ff08ad26ce0268280935f0c0c033c06500cd0da619d8368932f1c347f3478d80ca060c03b478b8f16023c3c6496d8136347a499c7cd20e1249e01289328b6f009457745a780723f121b4c80106d111f601b8e2087f72554712426f8cb242720cbc72d1efd044632f8c428173026c6f340a380723e5a050c40f1f41027e3e98f8a813b0bec74340938a464352041c1ed1c61020605e811080ff01940098011002a2442034c06516fd019e0098e5680cb019c4df806913a6019436386cb0d861ac44d989df13ae0c54629823104ae07cc3458425089a12c405c406593ce020c040807f132e3b3403389bf00d2274c0cb89cf0142027c04e83290b6e01942d389c30c86)) (q (ReplayFast.packedGroup 6 0x443458690c90bba022414c838f0df60b643d786a30f2148a640f90c90532207437d520987ee3c5c886922504ca0f249049229037248849178441244548be91481b9244a0fdc886920904ca0f24907922b0a5a00549135229a4120fdc78b910d244a09941e48b67161a176c65c80891296483c35886c300fe2d4400e5209903e48941f683f71e2e44343408265079210945b38b0d0bb625c404484d7241e1f643ed86cb00fe25cc4818563161215f419480c11d9a455676083549e2f48948aa87fd076e0ee41c78f1700ed45569148cd5244a4554904922107ee0994917843f12cd48be79d85e107261bfa916c6d32305455666a922507ee09945b38b0d0bba021c044838f22a948a691283f704ca0f241e191b9216a176c914922b104214b400a9222a4571bf41c985e0a4530c1456c8086a44f0044911515fa41e457c228522599aa48241f7521f8bb6177479d91dd2361482688683f6a3f720248ccca5314760cac1a2515f80ea379a1fbc26507ee1a048fd91992412487c3fb87fd076e0ee403b84fb22be20641fa522396ae252a90fc26507ee1a048cc9209243e47ec1fa5209811e0bf417b8ced216a1784043838f02ba111490452218022149485a521fa3f60fac90e8619137d487658691f10bb5486e5648a67159a2b046c28a8c9def298450d8ab9150a3bdc5005219958e485e55f8cd9143d484e90b92131451485e194816f242b292c8cd8df71491484e5118a33144e4764518412b825609da84dca492136282a908ca53066246fa902d20514a13a9e7538a3aa41f13ec20f8450a41b29243a78a4c9a333464508520b954a2a84551919f142946668cc83f0a4130b6403b520794a22b4c902c16f1471480e520816f145148065338a8d216e2b0277bc4651ded47fe010892ca333207c8cc51fda336290443189f0a3f7023467691b8a3f32944638c32b18e147de53d8a5315922a345608a3b0656475a8facc2914a5474e1d08bd296932d2449c51998bba176c0d88ced011e0fba1fbc3f704ca44d40b291f10bb60e3c3fe8cd50792474c8cc51f3906e1f1436a51d387d6474a8f8cced083e0222579caf3144547ae8f585de997732ec51851ef94722a2c8768a04a3db32cc56043f787ee0fc28f5d1dd0b0d47a631d863d0f89479e5638759157d0fde40f83f6a3bf292c5238c131499471e1b583509b0f12b427f855887ef0fdc89a81b123ba176c27d841f238d0fde1fb83c323be457c3fb88191b0e46e41fa4e2d956e2b2432c8e2ca3cb004400e51df9b0e477c1e49199138d477e1e191b923a72b8c4df4d8787ee0f0c1e483eb0bc2176c1c787fd23310fde8e983c323720fdc1e18ae30bc200540088d8708ad474e1e185db23a6477c1f851e39d8a1ff28f0c18515dd477e40c87f6a3a70f0c2ed91d323a9477605d91b6a3b729445638a79157e2a2c8ecc33123af158c6fb4c11a2ee30428eac42522b9474e17b8305237a1f1440c83f0a3a3115422c80191b0d46f625684ff08b1363e0398075078909961328cd5002644346c7826519aa004c1f59135071e1ff467691bd0bb5363e1328cd500260bf40348d8f0d0207c22d0c5a1090547268e48ab49b1f44340458d8f0036005c89a8167236e01cc8e3d1b108a5363e132801b1b1e471c34091cb239e004c0b181b90bbe33b426b82a108a21bec35886c30f21473e18091cd853607c28e5c3eb07da004a8e3cd8f04ca0f0c8e385daa3932b1c3828acaa38f06e400983eb237a1ff41c785e0a38b2adc5648c13159946f61e49198a3772ab40f28aaea2f345e455d4d8f84ca46ec8de86b10d961b0c6c78ced221a004c0dc910d1972004a8e1c809100e45f43a7917ea38328fc5e989f0a21b0c1417e86fa9b1f363c2ed910d0df217840c287fd234146fe5108b09158146f600d8457078601cc6c751bb8036114403984fb1b1f363c8dcc1b90362177a6c7c0171b1d46de0c18166a36b30a452851b3841a07c2421ca8d1582210c53351b18962161a8d7ca31145228cc6c28a2484cb0994047808d07dd46b650c8a491e0e28c28d5c1470292061c07951a98cbe1a6a8d3ca4d146a2a947458a02a34b29d42b18a86a34729cc32f8a70a3432b2c5638a1f157e467e3a389eaa33b29d451a8beb1405466e5208563147d463e15391748a5f18642ef4265811e09947f683930a5e1a0436286ad22e914be132801b0a5e1b3422984fb231d46565578a81155a29748b8c465022114be2978fed071e1ff413283c922e246548ccc5ef232f2024569519584ca14bc7f6838f22e2006c2ed84cf09ba114c35b87fd07922b4c56381e5157d464e5578759155945c67f6815d011a006c30c8ae3099e146c22984b1096a1b443ed9171232320ac325517180ee075c2c38c8521563bac1088fe68a5f0994047808d23220fd436186190ef645c429751918786463e571916c9c5b38b451d518d811e45d28c5c677156d38b65108e2d156d462619088370f89461e3649174a1470db4851518586da0d3a8c1cab5157e287c7df8a38a3032b4c54585f3155145a68b48a80a2ff2a842f98a82a2fb2b3454385f3154945ee55d846514c545e66098ab898232b2c5638c11156945de6788aaf0cbe2ab28bac24903e145ce8a281f0a2e31a04047801b0bb617743ee84cf072611448b7c1f10d960922132c26522d92a9e54485f3154d) (ReplayFast.packedGroup 6 0x5c15590d1073e4a1c52852fb88ca30d297cca410796346297bcaa315f22a82975c9c70fb24bac57292ef25eb1b2c8bc52f380e2056c978c087054533de67b89cc993332642ed52efa41e457c9728012a5d7271c96c92eaa5db33b4047807102b60a9c0f891f0a5d71f643ed92e30d4d4b9e67692a90c32208a971c6cb23414b664e392b58d5a4ace3629178a5274704511525f8cee19cc3889107a20e081a906c57d02f615e27d9c315142d311e8bb8c1c938f271c92f8c471de63cec25884ad0fee483441d860b1f661772906c9c7188e3bcc1e18f3b0962161c3fb808d19da135c30d8811252547ee08285a6988f271c92f92d9188e4acc97387fd0fee487c1cf863d0bde161c060929709ae3ed495a92e323f646641f0920ca5c720148cc52b5938e4b9c3fe92d9188e487c3fb863d0b0e4a5c26b8fb50c0e0e7c95a92e30022004c6a88ecd1c62266c48352e7988e4acc4e3845708aa0f0c03984b1096a176c2f0929715de17bc30287f70c8a050c8fe52d19b3e2b428fed1fd1b3e4ac65468a7b1ed2281a623d2d9138e497c13292b10daa12c496887fd0892161c3fb921f073e3ed406091dd031620ec1df8fed0c2a205c16782c925422d14973900d00220c1c113834506ca311c51452e7868a2462968c3c325a2176a958d2d91aee4ac490f87dd0fb2188a96cc9c725024b6430486070c0a33b42f0929725d24b9c3ef52e9a51a18f43fb52e788ae11540398075096212d435f816715de005c3fb87fd0c8a0efc0a192e186f2268a96cc9c72502497c96c8c9ea4a3494453752d990261fda93cc167212214b42ef49c7938e49e430592750bba12c42568fb2a4f3497c4e392b325c249e42f792d8a5334b9426b92a10df60a4c94c52e58df20bfc37f5279a4f2271c95992e10c0e497c95892b50dbe12c422492e30022004c6a8910f07c2488a971c78325421bec14992990b0d4b862ed921f07854b4e5708a46a567182493a85db0bba12c425683c30c9a069c90f49c7a4f2497c95992b5138e17bc96992d9a5b22b4c96fd2db0e9e367c52652db9b3e292296cc80515a54b4e92f927925664ad436a84b1094212b46b989c70c364b4422492d30b0e030496c92db00ed4b7611e81f0a5b709944df878706320a4c183826105b22d141cf834514714b6607092d7937e1e1c96ad2a1010d4b4e2c380e301d601dc4df87871cc2021a968c457078601cc03a85e11b4a005c6f352cf951629e451c8beb14094b365658abf15a64b2e9388b50a593082c0f852c794a22b8456952c581161e4494d52c381161e42960c787257f0a4c37d52bda4ce4aee0b08084938f49e42ee85db25664ad492f86d50962271c2248587243e4a4c3c680bb0e8a1bdc042820b257307c41138ab5256f438455f52b58d7e35dc79d845324ea1be42f080730f0606cc93352b3a4f2497c36f86d709624ac43ee844925661f64903858701c603ac3518d951cc201da959d27924be1b7c36b84b1256211242c386a325254ac66bb8457078601d437f8ef32122379a957c217069d4ab641a8651034e074a955c6050fbd498e9469262a553149c67652a78c16181c0095279a3aa497e92f927924961b4403984fb24ea17847798da5203a1be2952ca5325470cc41c45279a4be4a54258927921a61ff43d592a30892161c7da818b077e0b2473f521187ae4842951c3c30df14a8684886faa53f06dc05f529d8026259a948cef309ae022c94d85dd036e182c05f929123114a6e0ab8161252201da94cc0770546038404352978bb64a2c2f052959e761b6c3b686f8a527177490f878d01764a467308084a51f47741aa528995162afc5eb8a64968b0ca45a25261950a2a8c9378b6aa4bf49e4940928909624a3422b8075078617840398da5002e0aa435b925f0da2099412387df0366184c93387f70f564982946d1350b0e4a2e0d991dca51349e494085ef24be3cec2f087fd029a0e7c5da8a53250f0cc46de5279a4be49e4942c5ef15a649c48cb52838b261f42940c5db24c60f0a93fc24705520c1a93eca4714962bcc8b2527b87a2291a93cd2750d6e49de3689178a4eb3cec2ed5273976e2a2a938c3d114a149be1e88a4aa4db080c51c525f989e497c3689264a4d71864934c61b137d499e0088166a4cb1f648bc52638bb6487c0468ceca4c31eec183525f8fb23cec22986db00e613fc2f08ae3206e176c0b380110efa0c7492ec8130f892e1655a8a65157e2e14545525b8406459292cd2590e9e1d2455c525995761d6456152578d821b34229519da33a2a1a92ac7d924a71f6c3535225883e1bfc8868ad90726178c0dc9224a49f493c5378a7524a3304c539524f98c64582926ca1b14c2392c500524b8d8a1b442295249950a17cc5514e659cca2a02923c677120d491604085a8a4870f248f74d738c321e146b95241a21a0a6437d86ff09ba1e4291fc3930bc548f65848a1aa47730a45058a23149229044f88231180d480e9018a8ca47330fc520523794f2158c545523594e629ec0f28a70a467290407f89f0a35f46bc51a44878fb6121a918c1f1010d48be51f8a7b02de289a912c52d00294846614921114822dac5225209817e02128bcca51157e3c5e4bf8a1e8f5f45e455643f794f2318c5454265879209941fb92251e2e1a048869209088e335491487af2442022491347afa452))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec3fe839f254a35be2278fb5226634469928d111ade282a688c16f1a222822899ca53159a28ec1959132a54b35dc90792ef0df21bfc30587450506177c0a692a5235b2b845058a4d1adf0f5c6fd4485938e04ac09987f70ffa2bfc6b786c524f21fdc3fe883b005a121498687de9b7f294c5668ac114ce2a3451d846506560d140608587092e12542df8a07023e046c204879b1a4d35be3fb87fd15fe0e7c34084250dba1eac4188d930df613ec26e920f05923ed46db8185031617742c38eb9185228f45058a451492294c6b785b113e20f5c6714d6f94a624e42f786231482063c5eb8f491e4611943e5856b0ec611f434f4aff873e109425884a1095a113435886cb08961b0c7da883b2606189c9178d6f264a2bfc3a7930f23592bfe9928ae1141629048cd8a2318c62fac90683151caa336c204902f039a2bfc2f54d6fa45e27a44b48a53159a2b045108a8d1d1228ec783857d19ce0c541e783cd019207d420485a7037a35bc2cc41338256271c6df81330d5a4cb6362932d157d4cce614909aa65b2b4c999875926594cd607f8df8a5b730ac96d8d2f2667292c7738a1aa6632b245608a210462197c4214e239542388c52245ff8a0e04440d287590cbe079401c82270de2068c175828303c621a40f888fd011217fc0528465127a169a983c5bf176147ae8f38804a3d320249378759261d04ce8f48dbf0256271c998813323d61acc956cad3253349645dd51eb8fba1b728afc6050bb5392e6cf915f149504ce998868102661acc09ed307243504ce099844f25322b4c5e38ad3084a4ab4298855b0a3647ac2df8e4a8267114427f930915a620d45e392070c9619442e98133027a0d4a998c6b10d964cbe9959259265b2b8484d532b959a4ca65648ac1233e2882993d25910094c96526816f14694936525816f1465392e9268e4b0e924c7693888069c97298c50e8e4b14054c3e1e88a48a3d336fc8f45307a4b22b8497ad30714954a6696f929922f92a9e5538ad0a5334a6456952df976a2b4a744ce8914f54a66930874925e9499e96f8804a3d302346768ef2a2bf317c5264dbfa532271c8af802d025636fc34091e91b0e499a94cc9c722be00b4227812b1b7e1a049788d870d8a1ab4045824925e23bcc361883726221d1437b92990bba17bc30b930ea53305840f88084a4cf4c7441b9310a3d300b498e86fb254247a493385dd2646161c94c8d5107a2489a991c63d0c764c42933d2f31b6e0a4c93351e9805a4a8437d910f12964a6417982930b0e47a46db932182b6177298ec7450ee63544570910ea62344b437d52f595c248e691c8a44a5e3182c2ee929b034e1eac976c7ad0ca1457e4e38dbf0d86483c8af86f90dfe1dc477990909b7f04ac4e386811b7e4bb435886b31aee4bc48299206a5e3483c77992eea5db04ac6df89c70d024bc436e9279089e00b4976931d26224bd4311531f81ce161a97ad2f50b4600442c392e501c24a6403b86f705f20b62988d2ed0bba4bd4008815b26214bd698b92f4a63b48c42ad92ab25594c6e03b931981ce438a956c835255a16fc32552eda5ae4bb4984402d89ba00b298bd0911b7900ae26e802aa62b2914989c5f314814b1696291dca62301dc149831905b14ab641a85dd0ca20604956530f900a2b045468f4914cd4c3630285ab23c149e6907845122be1be437f92e500e6005c93c808d0f214c0e30291e09b7f04ac4e386811b1e0f046df86b10d661144981930b8fba4c265549273a4e62b4a981c6a30df60b2403b80eb06a6438c1bc4dbf9b1e04ac4e3868125e211441e08d8f0fbe4bb46df80e30b0e168c2ee8185078a0b2437d92c78e8a4b1a6dfcec51fda36fa97ac087137d4bc697a89c6a3c317748f085a8a5db023496286170bb94b5e918860b258a1772918c4dd0c0e176a6dfcdbd21220b249784dbd8df626bc91887908257271c09587f70ffa313c643930325ae4c143ed88130bb613ec7da87d9168a05341cf92ed1b7e36f4983ca3d149229046c28a4ca5db12c425a844d0d964bb2982c5dd0bc2186467652ed873e418c5a2814d030a477405e81d725d94c0e09587f710264c0a0cdc3890706066c0a8530382561ff43fb85dd0bb6061427d80770592204473f5301868a12541b080a708c6117c58b52ff95422eac52d52fd80a20ddc13b52ed828636f48e052eb9506218c4ff52e7948a2a848478aa2a5474a8c52252d98f4a0aec3cf4e759cea286281bc15700ed04ae095861b138e0aac96b87d9011602343408425206e177427d81a702c24a6c04286f70fb620448ba86cb0ab6194465ecacb15522afc5458cbd14c94b5e30d808d0ed10aae30d808d206e177427d8ced0ede4a6a095c9c704ca4bac227844d025618242ee91dd1fd20aac57292d7250f00440ad9255a58201da155c6090bb60aac64cc7d90d4d0aae304882b25ce1dbc411412b938e4bac226868104ca0aac96c87d90fb6326409586dc825b00744b78973123632f4488412b95ca20f496b80110f0e4b0494c86fb104602742c389230bb21754096812b017d2d1e5a389348557271c975844d24aa271c975844d0d8a014c89a91dd0b0e1a0413282ab0c2a18642ea8d871026206c05e87c5250e36dc18d9266a50f06140c0835502830dd40a042ab8d8a1ab489a814d0d02176c67692e7011e09249768db702ce) (q (ReplayFast.packedGroup 6 0x161c8a592750bde3cec3e9909723121b3c56992171ded46ee1eb91baa3134c9c569514b81c603ac9ac4d5b86a61f543c983530b7a161c07180eb04ca4c1c0958c8517324d6479d845322be13fc4b38b99212e3e8c41986a6990b1a0422787eb1fcd0d4e0958b990f26109464284b10b02356c79d845324ea178485a807509fe452c1a989671de62e649a987d90baa1a8c311808f231208341af5189a3121b7a1a9c5ef0db64d548bb835303e6083492343538db617bc1a9835f04e6175430a91f318ba2b4a9aad097120e244432b867703e60d541af83910baa1bf43ed93478e8a465e402894aa2971e4c64284b1025616046ad92751732182456986090bde452a6adc681089e4552642c7930b0e03ac132812b1732356c64280e326b249d42f787d925bd452e1eb9196990b1a0422786b3190a3f9a6adcd5b0f26161c07180eb176204ac5cc826526ae13ec2248ef30bb617bc9a380870112245c48893551b2a443c8a58804a6ab2444044808712361f6c9b19102a68f04ac3c9826517322ec42c380eb01c64d549ab84fb0bb617bc22480510db63bcc9a3936115c64b7a9aad3470d02113c6db8ec126a94d1e9ad844f26ad356e3c9858701c603ac0608bb102562e641328d5b26ba4d9435b86b91e76114c93a8ef322be13fc9a3891b122e240c4b980ff21d54d1e30393470f763e8a9b2c26502561e4c5cc935d0b0e356c07193651e761b7c93a8ef30c0e259c106823f23994d962c38d5b01c603ac21284491d8201dc1ca8299052a4d7e48f8907182600729aec5871ab6038c5d8935d26be3cec36d805124ea3bcc8af85ef0c0e4d8448d8917122225cc9b1c0ff1a2d4d861068013053608f418e8395069609da9afc58726ba038c07584ad089246447608077072a0a6414a891f243a24444a585ef1a5d4d766ad80e301d64d6e36a935988924d5e760807726ab0e5414a89669ab7038c075844f1d8201dc1ca839705320a540b18d5aa6a7168c2ed535186aa04e41a7517195a62afc5458ac722e229929a7c08f049147ae6c2891e9adf1d1c63347938f2611548f586b702562e646b791d4a68f004c121829b26831a8c1834d6f825609946b790b517324d028f5c12b173209946b790b512ce425c9a385db0bde47ac569534da32620129a4c013239a36d417a87c4a68f1e4c132812b1ade10945cc90b5268e259c84b9177237a2b8c15585db269607cc9a4534b8cee2ad29a4c0130efa473417a925ca68f1e4c0958b9904ca35bc85a842512ce425c6084b7f950628445bf8a84a68b29c45078b7f14e54d0684b8966a67f058c30585de8f2704ac1328d6f0f261b0435790b517321f4c99b92ac8f2704ac1328b990f2635bc3ec933d95a62f1c2ed51cda39a004a99cc94b239a443a93cc745100a443a3c9c681025609946b790b5173249e436186c508a201cc03a84ff267e4d0499c93450bb6184c99e87931b6a021a99ec837225a46243e2933d010d4d1656991eb22fe4d0e5fe8ac6a67342d48a490970e8a4ce44a55341825609946b78b9924f24cfc8af87dea67f0aac361845109fe1a0409590b50bb6206c30c881312ce1f148968013267b0bd40f851918c12464299dc76f229149e60958b9904ca35bc85a9279266e2b4c92c933996b2176a99bd09701124ba637c92e50f2149e609582651ade42d45cc9279084a1f6c65e82651ade18242ed52798d021b2c2258ec122aa0e541cb878d05320a54481891f1222467c00e4d6f89f60f0c7608681072a0e5c8aa81650f1a0a6414a91f0984b291c5058fbf149104ae974812b0faa04ac93c8d6f184a1b3499b4d97811e365a612c12b24f235bc61293379e761fa4998d2970b0d3096612812b0da635bc986cad3157e2ad45658a1f25df1d3c86e5279825635bc22a86bb0da61b341e18c25192249e26b7cd6f25d304ac96dc7e30fed4b165298ac112fe2882900d20114f54a9655f8e2f159546b60b78a351c5e28c26dfd1f5240630a451e8a0b1492293423282310e9e1a826b7cdbf1ade113c09586c90d5e1b0461291ad24f34864569523ba52e44d46769213811a47728d6c7d7235a17142de923aa35b00b42c392c50bba44e62f792dea26728c4797c97f141136fe6b7812b0d5e1b046128dbf19223bcc7974c91a5ca00b46484dbf8256309434086c10d5e1b1c6b7844f1b7e33b40468f2fa26a47743f485869b7f13742ad87e90fae1f8c3f5858717620d3c07592c5078a3e8c2ee82c91b321bea6b7c12b0d8e1abc3608681184a3c5493c86c7241e1a0436386c90d5e1b046c78d6f0fae484c9984d6fa52e0d52612c7d302552bfe5568a191b9a28c24e3c355069e0dbc07748518fba2944242cad315162efc554413d957e2a2c5328bad158d04ce1988c248257271c09e86b30d5a04ac24281330fee1ff457f839f1ade1acc356839f241e21446df8a4b149a1d248d64dbf90a2367c2f785df029a3472428cf2f14a504f60958485138e04cc3fb87fd027a21442278fb510761b14999485195fe1a04907845110761b1468492db1582288494b8fbd22722c222ffca7b151a3a24631846510a104f60958485138e04cc3fb87fd15fe0e7c34084250c4e20c409e844f25d23ed42ed84c719da148c9868dbf24b23ae4403880524de17fc987413da41e457c09e4485890a271c35986ad025604cc3fb87fd15fe) (ReplayFast.packedGroup 6 0x483c6428dbd0bb20e742d28299036e021403b818b017d16966de85d9005a0e7414c829f0dee01dc91085a50316365499185869b7b17841c886fe9aef00b43b786091b0e204c98849178d0209cc0a5826d0256099436e84b1095a112c832802d10864ba42ec8c85005a0e7414c829f00ee16940c4818b106a19546ca929f0c45210e30d88ef1086259a477c61b02ca11749104273829609b409582650bb61774864920909f6137414c827324960e5414c8163161a0b4c6de8163211226fa139c27306a6052c09590c9053217740b185db09ba09b41328425072a2c3416982ab1087370c6da80128557246448389111f7e240a139c14b0256176c26e85dd02c6432414c86fb135e1a049048b0d24da259a0a5c2730f2a09b41558917029645dc0958265084a35dc2f78e3f0bc23bcc8ce9247049a1b4492584e50ffa3f1c1cf839120821eac3dd93490026141c309884322ee202475c91950cee19cc15f880505de4d3c3ac899d0e2a0f6c477534f93322a841ed886f07f622dc9a6c1c909214d2611e83069087299c560896913d217bc3118a8d1086141c68b92519e462c62923cd7704da0aac0a583530bde10947169177100a4d3465d8677040628643ac8a1aa33b04ac6bb8e3f1de609cc13682ab122e09948ce86d1248e0e5414d80130c2645c2923c273233a492c03a8353025635dc71f93590bc146760a5835304da45dc212934b22962ad26bbc27304da04ac48b814b06a609942129275252a1b4414a8395076e460a139c14b23aa1ff4095826506a609b40a58917055635dc71f85e102ba1b5477991d5076e01dc2248391073e12d4258878b0dae109464f801701e6181c3028013047a02f418382732356074c8c642ab922e052c0958265260a058c8ce82ab0da23cec57180130efa0a6c11e831d060d0aae8ce812b122e052c136835304ca1b6c25682ab189e4c140ae926b0efa0a6c1ca83c717370c6c92e42ab8256099494a829517360aaa8cec12b260a05740b18917002e052c136835304ca109436a84b1096a1f6c6bb86190c12004c14d8395073e47541db807703ae1124079918d817a456c0a1919d24a22e745008c1313f935de2129295052a0e541db915c922f09b4095921d0bde38fc85a8911123e491c095814b243a38fc85a8917010e313c9354917a43a38fc85a9354829709b409583530d02245c00b8d770d8a1b0c02982ab231a41043fe839f076e0ee46db92951fd6483c07985e11de60e440f8934f0bde188c1ba935302962ed49ab518d84da1a0448b8d770d8a0aac095918d1c7e3bcc3ef915f0c26361c41b9348a6b305741e35357947629ec503934786522f4a155c12b0556463430c86091026361c9a4518d8bb64a546768295231935de095826d1aee4ab464f87fd076e4aac94ac5db0bba13ec0ae80769aef04ac48b868104da0d4c132930502c635dc2ed86191026473400987f7047a46826bbd30502ba1f6c0ed86810cd6109427d8ced00ee023c28382ad052a49b48ba8395044e0934365839f235e43fc1948c8b006a0d84104819f11363ae41e9886e922f09b4095921d0bde38fc85a8911123e245c6bb92479a5e252a6bbd05512cd245e095921d1c7e42d448f826d122217bc48b801d12961d1c40249178256487413693050c2a05940ae8973003a244448f8d851236112c4b386a5a67201da136c12b04ca09b46bb891d0d4a491c48b82a10026058c1ce52478d6e1ae494a491784da04ac13289170d461ff46ae86f9077213ec03b520982564ce4864491784da1f64352812b122e1afc79d9275216a1be42f79346922f09b43ec86a50256099436f84b108aa17bc35191630df613ec1e185d9053201dc2c3818b072d1a96136812b04ca1a943518dc28d4b09b4095891d0fb21ac435980530d5a35dc1a986a51dca1fdc64f83b707720dd486480770bde18f432286050c16113c9109103215625c47b489168d4b09b4095891d0fb235dc13286a50bde458c27d85d9072e0e741648077031626fc0db9208a2c742d49a386f88d4b04ac22acb0d12cd09b60958353248e09b435b86b91e76114c89a90b500ea089422a86a50ffa0e448b146a5a48e09b41a986b9084a1a94563534195b63e0e2b58f828d4b2ad48a5916488ab10948f5426da48e04ac1328455226a058c0b287d926aa1a9435f92750bde09b464f92de84db08fc303801324b60a6c13693408d4b44d40ae86df089201dc14a839505a61a949365355884a4d7a22ad24702560d4c212845708aa0f0c03a86bf216a3bcc2ed82250fb24d7c92d8607193e457292dd1cd0486004a923c12b0d021ab492d9135089e058c0b2815d00ee1f64352926d248d4ce61db87fca4db0a540f85247811248742f79246a4b71ac4359805302561ab43408353084a11449078073216a178477985db01e617bc3ec87dd0d4a496c3fb87fd193e18f4322839106ea052c0f8891712e23da44b9525b8fba04542f792470c0e4b3c1ba90d6a48f1a948e69339003a317c48f52179582299c5468fd9140d47ce5618d0d154547ae48c89071206496c48f426184c20c1a8a5d26d143d3bde19487d09ab72b2c3a48ad29a6b47ac00e4c8585420e723c9cec11a6a45521a9c3530fd20d4c3ea87930b0e038c6ad812b06a632145cc8265229649d43e987d71b2a0d4c212812b0f262e646428bb104ca))) (q (q (ReplayFast.packedGroup 6 0x294c5fe8a488283014c0a04d879f6a4d424f5ca11150627ac5424b7f96fe2a126b3cec1138d30465698b9b9596333455f4b858462283a5bfcc6314e52d7e3b78ad8934708f496447e995a64d0c55f46bd808200f42d446bba64e2b32357c1c315b509964bf8a5282574bec4b940f38256107c07992db04ca176a296c5c5176111666338a1e882714b43c742738c0e182c00a4265882604ac20f8265025a03cc21282730c2a1abc36984588d5f1abc21286bd0d76304235ec7d90db11abe21284410d5e32f222cc6bd197909ce095841f04ca04b407985ef04e5104e095841f025a03cc3e9860504ca17bc20984590da61af422144598fa618142f784590faa4c3222cc4410d5e110e99392008827111c21f84130d7a4622209c7d50db109b65308a1b146629cc2098a0084cb03cc610812b083e04b413280f30d9a1ad436085ef003209b422c80731b4a4c1413a8ad284db03cc3f480f30256107c09682650d82498a132c0f3184203cc36086cd04ca116403a812b083e3bcc3e989a30fae1b3c311808f0fc609b2132c12b083e17840ae844300ee03cc77987d31346099421287d70d6a1b3c360862323063b043f18395058a052a4d1c0f310661fdc09580f31346107c30586cd0d822d7c8e885e096bf16f499849a38256182c303801501e6107c2f0815d04ca1f4c97286b50d821814367801b084a2e145cd81d323060dbc4d180c115a646ec9a28b5f16fd2e6e21281d3260e460a5c2c41f0bc205743058607002a20cc3608b85237a1fa432a4b8590661ad4367801b0b7a110c32a8077048e1ef43d68d6681e704ac20f80f30bb5274e762928e8def4214326435385b243443de865081e704ac20f801901e60d4c2f08ef323c51a0613a920086a704ac20f812d06a6185430486810fb24754212844119791a061a986090c3204ac20f8ef3002a185400d812d01e600642f08da500e20aa40b5840b04ca109495a8681087e1adc368917726962ad40128a51134e279453c8a1f15522a2c1fb820103ee17945f18af706723132340c77d0d021ae418e83070d4b089c5c246818fb21b6a28fc3cb148d0d4e079928484eb47a440240f38256107c2f0815d0a3e1a04779826501e6186400a87d920aa1b5436b843d00ee0edc18c87ff102e0d4a079c51f0dee327c28f82650256107c09686a50bc20574340843d0dee1ff41c8839f084a245c5cc801901e63bcc3038605002a1b5436f824117321fdc31e86450d460c1c13a918c8def04ac20f85e102ba147c3408b99025a109437b86b9178e38b248bc7fd0886418237bc12b083e17840ae851f0d022e64096840b084a1a9427284430dee0e7c82091770bde2ed44f4896913562b2453d8ab714762aac8c58e5b132e07f419488671ee60d1237bc7fd0a3d1a96095841f0bc20574352851e8d031114352451f8256107c09685e102ba3bcc89c86190c2a182400a8d870a3e4754095841f0bc2057489c86150c123bcc30c80151b0e1f642f786810dee10f45458a790dfb158c94446f78efa2e6c03b46818a3e1df421f84430db601dc18c925c8a3f1094220844500ee147c3ec8cbc8a3f1df45cd445594c229cc55c90b715090d4e148826105b109b600a83210297147c29687c4825b3bcc01692e5002904ae096812b06a610940a5826d08aa176c2ee921d252a33b41c887d5076e0b4c0479187245a49d222ac12d25b611522d2d195156d115609687d3025a052c3ea85ef2312052c0958353025a09b471f85e102ba35fc92b426d829604b4095835304ca1ff4136921d20464a52136ce3f216a3bcc136861912ce274c009426d8bde09b4139c7d5231109b621286c10d9e1ad48c1414b825a04ac0a5826d161a176c2ee90c92412058c16987d309f6495c26e812b12ce496c98b426d825a4b6c0a582650256169429a827304ca04ac1a985d907863cec258826c8557062c7dd427384ca04ac09683530d8e36f490785d90fd209b67dd818b0b0d052e09582651a561ff422a8265025634ac48b8534825b052c136812b04ca09cc09682ab1b7a13ec83285a51f7e23bc4b34535a16a259a155c26d025a0994095814b04e6169401682ab216a4ba437c88170ffe259a155c2650256245c139412d84ca04ac0a582730b4a17bc29a812d249613ec85a85e107221bf43a2876f232d04b629a82650256052c13985a5025a09b41a986db095a0aaa2d2d0970bb23212155c4251b7a13ec83285a51b7a17641ce8299053e1bdc03b818b05564a449104535825a09cc2f7814b04da04ac13284251a561a0492586d109f642d477988c711da021c488891b120e02245da894b0c2a1824881896f08ca345c7918b83092a14d458c4843a67649e48a4468184da04b4139814b02560d4c13284252112169647782aa825b09cc0a5826d025609942128681005a169436286cb108636f427d8dbd0bb232140968fbf9b7a176464285ef073a0a6414f807703163efc94f92209f7f244400e8c8f1295210e8b18d77025b185430488ef025916963408273029609b409582650b4a210c3618fbf22c70a8469c81f09f7f00b47df90898bde245c8b14fbf8bde1dbc30d861511de4a844b989111206246c2328c350f962f5a421c14b0b4a3b94016868104e609b40958265108635de97489178bb20e5a2d2c273029604ac13289170d8635dc6de84fb0bb2) (ReplayFast.packedGroup 6 0x1ff41cf87f71076294c198921b0c0a35642ee4e8795d224643658a6704ca2b345608ac90e8e3a1c90d4ee792322ba43658a6715822b2432f8265159a1d1c4d5896913d228ec90d8c8d15f2117c2318e8714a62fa460e832b074207741a2800d015a219456d83df251d3a1e48c83e70f161c0c5ad879f02ba15042ee860515552ba648c8265159a2b04564874714420c547438ee7123209945668ac10e8e288418a909b14a61b74246865f135627a41f387fd073e3ed427287f71076189c66d913f191a37ec2858543079e2ba284dc91904ca2b343c58ee78e061e82743c91904ca2b3451083150dba12345608ac90cbe1d1c4d5896913d20f9c51d8cdb0f42323457c84ef0a161c0c384878b0ffa294c8fa839f183a0cac78386271e96105c1a283cf0a863a1c53d426592320f9c395878b04c934469888ee484cb2b0436282651441246691083e721361c8434589191dce344410782191bce3b943fb883b09ae01dc0c292aba5561772688d22107ce426c390868b12323b9c39087fd073e3444988c2d30e4208547da84d71bcd4b6e26386e6a56b2b8451f52a5958638265518e090f3d4a7e5708a22a51f0cc46388c1f033202bc58b522795c2293284dc9191dce426a811cae12045426e60883e120453c0e30585dc9dcf0f9c3c58b5b02ba246439092591e06201248cc3e724421cac3c589191dce1a2c10e82151bce3b9426b8fb49dcf0f9c395878b0d8a426c1988d9f0bde1ff42ee839f1ab30534842491987ce2f64395878b0d8a4884999872b0d1624643fb4bd98e562f621f3c3e715a532ae30285b30b512b5e2e18ad6992f4c8403b435781ca0d5a3f4c6610d310f9e1f392a50fd1240e2328cab1ab11fa63f48a4907ce333452643e795a648841f392270e321a2c10e87e9042a1b0c36281f31bce137c26b8077251e3b9c64b89029dcf379c26b807709be07cc9478ee71222325e6fc815b01be325a773cde709ae01dc26f81f31dce4a3a948c0eb0b154a3e51e8a49141623fc0ad80df046202fc3ef810d04b201144f84cd18706201c1418cd087cf1fa491387190d8a48841f34ec78cc63f8a4d6c22f1d8d0f9e4d683e7149126b64d68ae087cf2d145a3897d1372282c511823116120d941f3928f135b1d144d6528f900a1a6c79f86a10146198443280a7162a0d1a913c7e92659488633e80f2a3c72ed42f790c89823496440347e998221e2c38c87e89f1303941bc4d0f9a2e31ac538484387da0fac00888429997332c22a45499e1e2a2a297c32923ad04ae36186c50f1603cc345852f042a15241f583ed02561ef69108b0c82572b8c095454981e61a2c2978215043a1b0c3c585491d82343c3dc85050f7a204c2ee47bd9d82133c10a816502c60e443de4d0f8f163e241ce8d0f09f217827c4c16502c60e4457187bd8d861b14123812b0efa021c18384d30f7a3e22095c01500fe38c448f891b0cbe1f6c0954549a33a0e540b2815d054a2b8c03b808709a6108c3ed84888a5f03cc34586c50f16261c8f1821f0a9214bc8ca815d102a0e72297c21f002e261c65783eb071e210c190852f0ef6146c3e24cafa4c60e722a4ccaf0a91478e36289870f160b4c10990bf15c60e54421c3c907d60fb44214ae3a3c62b8a421c07f108638c2665cccb157e3efe53284651515332e55f8a1f0cbe30d2657c815072915261cd839502ba0fac8e5807706421dec2a487c4908732bc766478b81e6210c3c5868b17321fdc48c928f19963b941dc807709ae42d499b4ccb85a63b9248cc6c50f56261c37d478b8f16210c079868b03e62e64611478b908603cc3458b9903e6489c3c5820f04321fdc64f87fd073e0ee403b8ccb12324aac5864ccba4f2134c3208f888f17210c079868b1732489c92c878b0dba261c7df821303d6327c3fe83b9064e01dc2a88505099e332c9425227908603cc34581f31732489c611cc2314753efe3458b991f7d489e36280f310861a2c5cc8987244e084c0f587f70ffa1ee43d587bb077201dc28284cf250a0f241c78b570bb94926404917f03ca4922942c39d060e058c009522790862e6407988430d161b147dfc21f05a61ff26bbcec1072d210e9428843252200ac97484df1aee0f2488681b90026489a6bbc02b25d2137c26b8fbf1aed4a46942884301e61a2c9478b0d12ce084c864528f89be108c37c852b25d14a169428ad288ef11dc211528590864a6293cc5dd0bb6057426980769233322c48c526382ba4652800c58b2002160a23ac475011148b6079868aa447194425b864e908703cc36286c30fd2491c8098843221e2b045338163244617bc0dc860b0c2e321454684651e8e2f5c3a28e890df60a6434591e9043d488e92390131cbe443a421d22d0fd21b1407992630d16087410a88430c2e1f7a421c5ef2026491c00a801124460f24421815d07660e5a931c9a90df649763a28b58a45b1fa4079922d0d1608748644ca78ac6329a916d22d0fd1495e3a28e60a0271dcc809522d8d8a03cc916524789ba1dc437c522d8d16261c904ccd70df547a62c1858b01d217528f1c4d90111474626c8014a37b17cc4b74d0f9a1e44b28cec39707360bf41525197957e287c6578a38a32b0b4c1e3518d923224446578902a29b45342f15187802a058c2f151638efa208a844c5f116314216811838520c30f847de50239496)) (q (ReplayFast.packedGroup 6 0x11c277849aa6970b6485f81f304162ccc48d53458aaa4d8299bc3b1063e0a6410b82d8a4233ed43fd4e819cb618c457d850b11ce16123afc0cd024118d63b1846d0d31161656d8545038618d200fc2650ebe161400f871b1569007e2c282650db61d7c00f91b724224d5c9a190db1d0148461328585156911de26f84768b0b099436d875f003e46dc2c2871b21a603cc3fe93431e36162c418818b00ee0edc90851bd9446401c50551b1a52203ac8d84585976a099436d875f003e46dc2c28abea36f1c7426b8553089214122c2c75f003e17bc2c2871f0bba1e3432b8c7d0b152ba619c85a68b0b03cc13286db0ebe007c2f7858515d20f5c4038745236a17bc88e5159812e0264203511d8bba2d9c85c858b253646da574c3d701e6099436d875f003e17bc2c288070e8a17bc5b38b0d21923c6c73091bd26c916162dd85dd20fa1bdc9188b670f621eac0c081a701e62ba40e992a10b0a0374020401f803e2ed286dd06521b53a066148a469c6300447184d598a161a624d8c71b12eb135c2a98504926308bc6ae9158857702ec1aa425b9d8208be1cb839502ba4d9a00fc2650ebe1b6c24687950bde4d7415d9357003e28645388aa104b629242fc89551332275437083d715c208bc48982011d01096e38d90c905320edc9239087223a0e6a117c5f91226201c1858e8105da40cc2038f4303ee096c315804910ae21647158dd315f5007e2f793570f2a007c49889751362283c50a8d5914160da41eb8ae10eca195c1178c0d206219d2117c5f90bee2b6c43e822f266e38dc02f80031c52034c73c4d598e36432414c83b7217e491c843839b02c638c2117c8070eca2b6c4378afb116e0c5c819401fa6ae007c53689c10e361b84246879507ae4d2c117805f09ca29b42fc89c10cae4d7c5c788071ab2289c9a1cfb50ff938a60e590e70c7213ac877422f8bf208bc32b935f0bee2b6c46e88cb171e1c5457d90ef1662072421c840d0d321a7c401824f080d007e38d801f012e0264826401fa6ae1c6c24687951c5225ec32b935f171e1b8400f9031268a4da45164e29a6ae1c6c3ca848d2686195c9af8b8f0dc2007c516848d26864da45b78e28a6d30f44742cb99148938a6117865726be2e3c71442bb957e287c742935d04ca0aec36d53538a8a18e215dc48d13ca29e4554934312f6080415d8ff8a68708bc32b935f171e17cc2fb85f9266e4d4c4394e8584ca1b6c2ab935d0cae1d7c63e8e8526c24da4117936f268508be117876521c14dbe1e492711d820e546958397053208843c68354a687195c9af8b8f0bde4d2c9a18a8b0bf629e4545936d0bfa40b457e536d94f210dc1fb936b89ea19ca9b4c099012a08c412d5367853201da9b2c2991cc22bd44b953618e3a4d52742c65726be2e3c37087951d0a28e400f8a78a6bf00e401b869e9d0b3a144da535d8bde09943af8aad142e2ad49ad897f148d4d6e38d90c905320edc57a90bf120e34ac9239013073606c400953579062434a9aac4d70a094d0e2d99342a6a7235496d475f8ebe2ed29a7c5bb0b0531f62128c7d01e53d1657d88c51e893a1e16388408ebf3a1c50d8ab904ca2abc4ac899d13b21d7c8bb86db091a2b1c8888aa30be62a149a9934f14e54d4e84e8f1b0f6203ca9a7c5f90bee17cc9a288070eca21cc46a92db1d424d2e818897a9c5308c42518e28a68b17e42fb880307b23cfc99b887312f6080415d82c110b609744248048a68708c434f836708b603d42d453378bf23a82714cb0904620ccc71452db800e08ac237869e9c531a7c1b38597034238a2743c75f04ca1b6c5fe8a19176a2afc96d8e86a66738dc991c1c90c71444641891109d0f45dc55683d71d0e29c2988c15d0bb93a1e1148e86a5b742743d8883101e63c6c8bf4e87900e1d845b78c311a8e4b6c381870d1d0e4c8c81683faa5b730c45b78955133227546d08675085e249c423816b10e62ddc9914e87900e1d845b7895513322754381870d264638a26f6c5132079316e28a8591082e11ba49fc50301e51d7e13291770f2a3a1c3af89d9133a25645578ab91466286c80382030e0603cc62d8a73003f080c33b842f200e13cc49f801f0ec64b6c1ed8deca5b721bc482871500ba3e84197892e9bdb40c438a8905121621bc4358029075a100a00fc2030cee10bc49f8f3f0d321a6c40288070a2a068c051847d1d1e007a3afc2651d0e45dc36d8bfd143228c4556900704061c0c386870b01e6316c5388a3114322ab41018aff0ebe292262dcc5b0b151d7e4aa899913aa4c443af92db10120f6c6f6932d81a20eb41a452db8ebe1d844aa899913aa200c9918ded205a4b6a991c0290bf2100c550839f18714c46402880703460f64988904122fd4c860d393178302074a988c5ef0b1e4b6c2fb8aa11062155c2d9864aa5b725544cc89d5174e0fec750832d0c85426e0888515034a265c61881e503460bac7cd8adb01a224a47478ef69dcf162c2e18eea9d0f099455f8ab5143e479c86e4e299d422e9a6acc7631c512ba62ee85570b7641f437b87b1034e060407981d3097a04bc2c249198b56160a3c5c4d3010d0f9e52487591495099648c83e724420994390878b0d16294c0f98d1117d228ea132c91904ca2b3456083e715921d1c32f8ae90d963b9c7438d590e062d6c1de87fb243620ec96d915e9ab3) (ReplayFast.packedGroup 6 0x3cde14883949d731fec719d0d30fee2ddc6758185225d379610188589833155c911864b034e17240e94981802a3e7a42cce330fa1070600b80ee833b3f543d880f30b46160a00fcbc71bca007c3688265033a070415ad19325a507061bd8aaf14ba464c55689d122ee06940888d2f03ca0bac28a845f0146229445685db17fe131c7d882b50dcd06760ce81c11302216452449d7865607f44eb8c190fa126066f281c113021d6481149819bca07040ce8a4b10b317741f9814d0f623cdc3fe41c184ca007c368819d1bca45dc126898115722ed452f8b0d10b217742ed83f32082057479d87b122fe160c2c58b99038121664aa899913aa29c421a8b3318622f44381870d173228c40fe89d720822a842f386291c6e2f8c24d88591c563f3c0234981833a007c6f28b0d130217742ed83f302c61ec43d587bb0ffa0edc8328391071e49e42678d2f123e4d240094981833a099400f86d11bca2c348bb89810bba176c1f9904102ba3cec3d885830b162e6407685b1257e492440180951966441454249818da209343ca898120824d943ac9105138210d475c5365971e27645518a7316662f4415f937b0bce17947134981927a260453087592082176c26386e70e1a4d929becfb117fd4dee5c7935f26ca4dec53989c126f94dee9af8b8f086a2ccc75c857f0af207cc06087cf19f24dec9bec75922094dee21a857f154628cc4eb80cf1db64dde29d937390b24dda9b2c9bd14c2296c52a81e5022206942f985f70bf230c4175885510de2f8c46c846f18b610bc906535b8e3603cc9a18d130f724d52813d0650ffd37966f28bb49db71f4481386769bcb09940ce85ef26e6007c6f28a6f1db64d5c8b44edb955a17bc9b285ef26b6291c2c792d3153e17e42fb88031db53e661d084009db726544e8895106621a747e18f991db537962f78de526e71c6c07985dd0bb61ff45b387f70b16135c3d5878d25360edc8ee4de58da21c6c07993731bca4d5c8bf4de5a6ae1b446f2537994820cac5145369948a0cac51652bf94ae17cc52d4de5971e195c2f7871b0dc21e5495f85db26d2379426b88070d32438404a8cb326864ad41758a2914fe2ccc051820510fa23749bd53738bde1c6c9b985dd0bb6160c2c584d70b624d0c77553738bde4dcc9b28aa10bf21c6c3ca8bbb133227542f786e10e8a200c48982db16ce17742ed84d709ba4a6c03f53738bde195c95f935f171e163c9b28de526d2201c34c90e103460bac95a851526e610d45998bd11d72077415f8adb1d1e38dc2bc53698bde176c26b871b268617740a68de50cae4afc9af8b8f0dc21e5440185190eca4de42fc937d086a2ccc5e88eb9057e21a442a8adb1c6e22044869368a6fb17740a68a3f18e2289a9bdce3726d14de65228c7114594dce4e68ba6a6d3195c9af8b8f086a2ccc5e885790afe1c542b38e8f00be14ec87381fd0936047c0694de58bde195c95f935f0e3626f452d8a3d0bee17e42ed84d72686289419587d11bca200c1f1869910aa236462d534b829a31c295fc71b26d243241db831f05324afc9a590bf12e14d9641883f2a6bb2c6434f53459b3e288a48cd15f1e7624620cec19d1769025604d8095138a119424c533788be106a98ec33f0af94bc611c90e093af10d44eb52c78afe15e40688be6a4af1c7c99b419d84ca2ad40ce826522ee007c36889e5157e2b1c53291e7220b069408881e505d61454051845f114a22b45ff83e11f621c341588674a03b49e448f4eaf8112138a0cec265156a06746af87030bde099400f86d126e617742ed8c618306242679d858a833b06741328ab4833b318407993650dc217bc00f86d1049a1e547598965134e2afc5328a7914a2195c5999373057e067419d832b03fa24243e88e2b09ea241438a419d94f2299455f865716664dcc15f843514a227944d389650dc21e540ce8aa90bee17e47578dd5241a389a757c7cf0ace3ffc0ee81df21c2200c3b2838b070621a40b88eae833b29e45328abf0cae2ccc15f89e512ca1b843ca8627268a067403b84f502d6389a759c5dd0bb6135c3c6858a9cdb491c73680129ce7006c8824e6d8ee64a82630c265156a01c415680f326ca17bc132801f0da2407492b8abf14ca2aa48c086570be617dc2fc8c611cda28e47598967014a294419589e5134e25949388ae106c2376c3b28bf70d2e2c5c56d84291ce62bea759ce610e8a4c72736c2171cda2814963896701c60d549388eb298c3137c2118c611b614b1e9638e60a4af01d42ee8b6725e24774712501d80e24d942f7801f0da240744d389e5157e29e4554918114a2195c2f985f70bf217742ed8aef012616a42eb9271022e0cc45708d471bb540769b285ef14a22d9c80e8ae124ae259a95fc20b052e0b6280ec5dd24620584008901d257d24264b289a7157e299453c8a390cae10d4599857903fa159c2b288471c56353c48488570afe1c54067935ca6ef011c24d419d92ca269c4f28abf14ca29e45288657086a2ccc63185790f9e3ffc0ee81df21c2200c28c8765071606745d353658bde4d9438f90c8a6eb2ad49b9cabf14ca340c53c5371831219429b2c26526ca2ad284bc4d7212d4dbe66484d70dfd4da626f92472026461a664ccc900ed4d9655f85ef003e43242f7829915ea2c344b3820b1cc207c43a2822721c14d868098012a6bb)))) (q (q (ReplayFast.packedGroup 6 0x29c49878a4906560d14068900315c144a63a78657171e39a45c08b8908b64c0c5708a23148218d423583d716322fc260bce7b09421614132801f0daa2aec51a865718fa44a441d87f715ce2c140c5858b182d44a62e48f050fea2b9c58281d1149a391c3274f05873e3b6c8328a4d07a23c1273dc585003e39ec811c83b0ff5305e51a8c170742293273dc4a10b0a007c8118ee103a21ff43819129231628c49878a4907420cac1a280c11cf606328c5c265003e1b542e486d7009a45063a7879f0a622df2894c07123c52df632b874f18fa2df2811cabb146a195c77087fd0e0619d48778205204629341e883a11e0b0cac6cf8f050709408e0e8807102d625744ee862702ba43240c686050182039c5438a75086e416462b4ee195ce1ff260bc9dd12ba268455d8a3514ea293432b83d1065621643e881fd1d1e305c7cc4cd187a20e841958cd09ad3344c41d8d6b1dc124fe0ae8d69199112862c2801f094224fc41d8d1324b232ac3fd83b524c23b8c711cae12626388a49fc58504ca007c36a893f0b76161c9a780eb1dc245dc63e493f8b0a099400f86d7127e496489483b5204544a692c91770ffa1c0c68d867503e6408c878d167002e05947d7493f84ca128400f86d70daa161449f8ee100e64d0c3818e2104d207cc1068b31261e20242f78b670bba056c5974269a3fa17bc5b3807326860ef41a7835504d2037c0c18b2f0bbe1bd40f84e2180e64d0c03889311992432417e82a10c0e182c710493f86d635ac770917722523ed449f8fb50aa20ed402685c9097a44ec282870321e24a5c1af513b899e134c24551298ffa1c0c878834e9dc32b9c0798ee10ff935ae2e4836b01ca07446b54ee19a263ed43fa8edb8aa24d52719c0e515cd12862c28265003e1b5436b84a10b0a007c41d8d1324b22d641f94cab95762ff456144a18c0a17747199307269e1284040c081195538ce8af83c325321af62d986050bba457c23b84d71f6a4d0c3948ae70f1a056c1aa820d0d79387610b80769737262c86445858b0a2b4a256c64d095a4d3a4ebc8f90bd5212615081f08b0b007c5cd4553999a2b2a234d2cb159506762a8864a80db2ccc10289d6803f007c23486d114ce4d942c285ef158201b4716839f1c661ec4079855314763df43e7832b17ae294c0ce8a8c8aa74d940368e2d1c661ec4079858b10621eec23486d10b0a007c894834d21724d0c8f480e906964a5c309861700a209dc269910f047a00fa036c01f08d21b44533824d0b0a17bc1328ab71582195c4d5896913d229ec21a855315562ccc5e88e5b1c2e0afc5f1886710b6212451d81fd1c5615f406480cf00d92126132801f156e2b0432b84690da2299c53d858526ca154c5558bd10bde385c59982bf12d227a472d8867113e2f8c5b9824d067644a41038a53257e0e7c716455394f617bc30290b7151911a600f82650b0a4d9436d8ee11556123451085ef156e2b0432b89ab13d231f4234856f0b1638b478d858301820e7c54685c3140e072c67188491dde18dc0938121033e0b8412a82530cee1a6c789850f1c3a10e2234c265003e2adc560865714424d9436d8ee118fa29ec76d8a5323ea37349ad8e2d15920e7c7da8c3108d21cc42a984c70a093b6e00f826514f644a476d8a3aa2534b6c9b24ee194423b8455b508599d61fda770d111147620c46e68fd514a53b6e55b8a2104062b0432b832910b13a062e18bb09bbb2f8c696ce2b22522bda2ffc71d212d175e11081ed26dd161600f8265156e2b0432b93651dc21614529839f0bae28ec195899b068a28840608c7d1f42162c5298a3b17d21b4453389ab12d227a453d85ff26ae2aac76d85e513ad17fe529832b135625a44f48ac90fa215cc89d45d7803e4d947708585073e44447da8aab0e6203cc2eb858b01d2281c0e58fbd0805175e77093651f6a007c1328ab71582195c2c2873101e61fdc3dc8505098e13949ad8ac922222aac19d8a53073e29ec23486db14ce024c21a8b330bfe07cc8f085dd0bae05341af80c10afa1f3c8424469955629ec55b8657135625a44f486d11442377489f8d2d0bce38dc5f1886710fe3a048c581f71c5615f43e88339124e034c20d81cb08d245042014e81885e15c43e88339066e2bda2c2cee126ca007c1328ac10b0a4d9477083b9076e395c00f8b0d1296419439880f3076a09942ee90010bb60fcc1c8838f02c61b6c26787ab0f764d248874585a0ca1cc41dc83b71cae2c344a59097076a16148208aaa9a5b26ac4b489e90f2a12343688a21227e3a0447381c9074a18e4696840291cf2f8c57d886f11ce070c9a94edb955629ec52989ab12d227a451d91f507420cac7388dcd17d239643688bd30b6e07f45338edb26ee4b1a696c3cf1a593b869b28e2d8ff61ec43fe458594762adc56489970cae26ac4b489e914f630c42c285e717c6219c71686d114ce10d459981fd1c5615f406485db15ee131c99b4e2d94762adc4d58969144238b4101842f0aee3b841a3832f108d16165648ab7186228ec4cb8657135625a44f48795227639c42c252db97321ec47ea458594ce1b445108e2d040644fc2178e81265a195c5f18afb125e234457b88e70b0a17d496d4e818eb61a6428a8e80a6cb007c56952bf80060cdc0ef819aa493357c736512f8f664dc45bb510585fa0e5a7cfc2c91605) (q (ReplayFast.packedGroup 6 0x3234186840d0a151af65648acd156e1af49a7842518251af65668ac115921d1c55b86570d7a294c47a8a7b156e2b3456487051582195c4d58969151a3a248e28437085e32c43e88da903c20ce459e8dd109911af668d8ab7159a2b2438283b50cea07cc878450595921d1c3828627135627a424680f3269e29ec2828a3b18261e7c21b842f0f423234186850b8a16150c47288d110de3004237450595921d1c282934284d301541328ab71582195c00f89ab13d2161436a89d70e062b9c0b58269147631f49a78a7b08ee0cbc4ab42698b0a099400f86d500aa275c5738703156e2b0432b86d71ad238848d8867503e609a463e86bc93af03cc9a78edb14f64d0c51d8b59140e275c0678a53074246625accacd158203cc76d934314764d3c53d8627156e26ac4b489e9022e275c529832b074239647d09199019211dc3878afb112a024460f81938326073259bc7fb0fee0ed47da850309fa2b5694b858a80ab1614132801f0daa123402a89d1132a2ac45568ad5153e2cdc8bb8aaf02222be469781e5205217e4175885511b2316c1acc3590fa12cde02a8265003e1b542c28ad5155a2ac43a7883b15c2291c2528c9e95ab2ab456a8bfd155d2b565588aad0e9e2b8452389d70e522d6486449d781e63b6c838495f9a9e2cc45ea8e710b6e19be3e786428a0b1544337850491eb457c337c4c704dd11de32b8476894b2c143fd4477966216dc33940818ac6377a02ac01f04ca0204381805513322aec23b917724b22ae4339879f0f4209bc62f880709d62de47ae903d094322b405c4477894201545188b7d13fe007c55d82650daa1614040870308ee2a8487984a514e219bc40285ef22fe17742d68b808cdf161402a801f0102099436a848d09422df451889ff157611dc3818aa121e612945388ae702d626644ea87570cde1f2c32d88f5150616b42c3818b204523d68458ad5166d19be5188aa121e625544cc867518fa19cc1028f1b0b1645fc77585dd1fda188c0c78e631dda0fea252caa10e522aec4aa899913aa033c4948f05149243242f78329215a410c5e98c79057a3a7223bcae702d628c44ff895513322754381862708ee29c42dd85871dd64aaa23bc0cf038e1f2c3e688f4838f19d4339820512bd0156132801f0dae1b5424684a116fa0204381824d08ee49648fe866f195612942b789d700aa30ac02f8a0121de2e240e380cb081a049c21c804b1c0b218446744a5a4b2195c4eb80550f3e12942f386291a5e29ca655d25923fa195c84d9239226a12c45c0ceeb0b0d19be00f82650daa1284246808108ee49648fe87030c4e32ac02ac6570cde015402b805f166243bc3d0879f26be2e245c081fd05be142c2a1840d11ca234457b886f08de0cbc1ea8ca8896b3bac89a447784ca007c36b86d5091a161425080810e060934573816b096a11dc4ebc74f0cae19bc5c78b3121de39a43cf8f2726be2e24102853900c6103446788d90872462c237447793ae007c13286d50dae09342c284a116fa02043818ae702d612d432b89dd12ba268433a81fd18fa43bc23b858b1e363bac0c5917d150e17747f685e11e2618d431186f5200a29346ef91c30ad63b5a23bc477160a408a4ebc01f04ca1b5436b824d0b0a1284040870315ce05ac25a848d0c4e275c337c74f171e2cc48778e690f3e2e2410284eb0cdd275e313865713ba25744d08c7d166243bc9a7820514ea257e21b85b700c6275c73844b58cae28d475489b5126a12d451686750f42393c5c082b721f6441a25ac935136a1234313895f144e16ec9a784b52281257e32b867521de1e843cf8b89086e0adc337c50b1e9912963379259146a26d45168a33144e353c618826f0f422e2499381e5205240f47ae88ad014502065be84a10b0a099400f86d501e602048bb9259094a2aec6158ab8894b49644af91fd247212942c58eeb0bba17bc77144a5907638142525239a4b2426c78d91c1a2fa20124afd259269e47f43fe839f094b426c92c8b8f1cd24d7c5c48b81094a003c7c791c1173a10bc771895f1821426e92c909b14e947f651a8c2b1465426e4ee895d13422b0c84d88048cdf32ac5c7935f1712129433791c197fa29ca337c0cf17aa24a47478ee311a6316a252cbfd140102060798b7d09421614132801f0daa129451889ff01022a0c64f8edb269e29c45f5856320e229241958ddf0cde31e2040c265003e1b542c28b7d01013c1619583e51ebe2fdc8148bd318f20af473b44a584ca007c36a858509422df407984a51db6327a252cc9f269e1ff41cf9065094a1d3c94f8ae106524702252cf05146911de4ee895d134228d45018aa514ea2934067832b0fa221641a285650ace07f410283a9108e16dc43385e50afd020664f80f308ee3b6c30285b325ae177498b864d094a02028f0c299217d462e59885b7020a3a62615c26f18be131c6155129820a16da801c46b163139ee2e1858296fb007c5be9298982f1f3c2bd4b7d89421614132801f0daa39ec1cf8c172252462c3818ae7160a062c336900304ca007c36a86d7009a450425b8b7ca317007c894883b0fee16125bec74f009a2df457085b9247144a660b8e7b073e12842c28265003e1b542e491290e062b9c582931f2316400a894c265003e1b542e48c171cf60e7c250858501e63b6c832934f2252400e4ea89991462) (ReplayFast.packedGroup 6 0x287c1948d829a1f007c41387b101e620ac08691771a1e35243ed8ed7958e2de65458b79155137965568a5d14de2a042328563194e374634f8d6986ba1f426a4c01f0fb647a2687c01f104e2d660869177158e1f6c55a8a3912ca269c4f28abf14ca2a2c6598465065230046ab875b0d3e1f4456d82371f050fde53c8a65086a0fda4ebc0c112ad25d654f8a8119a627f24abcaa91516334c502492b96b22a12036c01f12ea275c03688e78c120fca036c01f12ea275c086806d091a1b446a485ef0c2a3ae48bb87951ba2343c67b9177148e24e44be8a49149629145208a3f2336255c5058a2324fa396c6188b3d0e1a44fc495857711cd343e57f8f2f0656343c5378c4d1501343e1958d0f189a32aa687c32b14d237945084cab9b9a283a036c01f12ea275c75c810d22ee1f6c6a485ef19ee11546b48dd11c423a740368f231a1e2d145a387d1189a16545388a27079632ac34f875b251d3a765568a6f216e2a02710ca5514ae02045124dd1989e4254716406d99ee29a453f8945131228a470b806c9ad329245208a3d23362f5a6a4c97507e6275a655ca7114d232cc52a4c2ba3a2138a4ebd27713ad306630492230bba060460c49d7803e25d461587db195618240869177157e2ad45288a7914ca2a2c2b18b3d19661d144eb4cab803e30ac30489750bba41f42ed8f3b0b1647740d881a725da208a615c10d22ee007c6158aa9158e1f6c545927716f130ae93b810d22ee2ad4554801f0fb62a2c63e8ac714a22afc4f289a712ca29942328bab0d3e1d6c3ae8bd523d228e24ebc9e5134e259441183c913ad2f5619583a11aa61f44007934092eb043400f882722ee25d45288a7915e22df66298a8a96f32afc53c8563167a2ad461889e5134e25945329375251211945d584350e1a17d434f82ed241a2bf24bac975003e209c3d880f31056162c2c180e90fb649dc2ea4b599546334c5004af18fb6007a4ebc3311ef232a2022c045062d25d600f88270f6203cc415810d22ee207c4b289a713ca2ad45288a3915522b1c53c8dcd186201b450f86d114c9207e5288a390f770e841958f7c84c30a0c849410d84c2357c086815d003e1dbc38f871b21922b942f0861b11de137c4df86bd87d6370c043410d821a098438d87030d7904361308d5f02d6007c3ed871b0e0604343dd85ef0c1249dc40f4957948e292432b91bc903f33dc4b289a7157e2ad45288a6514724a2454586570cea43bc1958fa10ad215ac0fe843315e11eee2ee81570f73487c15d46bda4ee4dd215dc9d70bb9098635e82611d72255c15d4585997e432215dc01f04c20aec30d86090c32207c3b792770db615643e2831d137d0aee00f858504c31af4079810d003e1dbc41387b905760f044ba86db16b2186430d88191cda04b49aa89bf010e098403b80e10b1509863dd8b79052609825acc2bb0f721af4079801f0ede2d9c2ee935516b12de614990d096b34a6c4ebd1dd0b1525d600f882724ee0aee00f88270575207e039881e8d7b007c627801f12ea1f6c35e86d1151629942c285ef136116163b788231a921bec88684d709be16124bac6bd0da2007c4138a6512ea17bc30a8a8b13632afc85b8a78825b137c09649758ede491c37c84d709be177494d92871cda259a4abc01f05771dbc15d86fb053e49ac86446bd803e313c8bc86db01e6007c35e88271362409a35ec6bd003e4cec0ae9247202649a42ee46bd803e1af4038876f1cfe0b2462846bda2f2007c15dc76f197d043600f82bb021a357c3ed80eb252246c42c38f3b0db617842ed81850c1221042ea410d857603cc35e9291003e043440fc0752675043603b876f021a3e7c10b8e610df20d5426f80e312cd16e60088015103d0aee00f810d05761c0c2dc86d126e9210607291c6903f440c03f8971216e246a2dcc01f021a0aec8bc871d0e3e357c1d98cc910823fd47c483548577007c086876f0b720aec03980711ce61bec35e86d1103e259c06f92f312ce177405f85ef0c2a03d45458c6b0b3e3d94538481f9cda186c94d85dc8577007c35e933b021a1dbc7308217248e1bec37c92c105920aea35ec5b90d790aee26f89670576004430d85dc8b0b207c2c285dc8d7b007c08691788b73007c086876f0b7201cc038815d04b6332422e83ed24560a843de84df12cd16e600f933b24ae03cc36d897500ee007c086876f1cc20a641d891e115ea259a086c8271a2500f6086803c8b0b4a6c1c983ee84d3039c33642658ea6438416f87a080ab1c3c02a8be2829f2fdc5f1405592520d1c71586710af9007e02a82691556099455b8ac10cae007c56689ab13d2161436a848d0dae093441d86bd15921c143a3814f1476304c33a879f084a07f410285310a7e14e43d08c8d061a116c20685b914f610e478d88c9151a23d6600886e8b7326ac4b489e9091a0934750903b140e013425e85b918022a320a7cacd15921d1c55b8705135625a44f4833b166e29ec65891c518621e843cf8c8d15f210bc18683130a720774103889b1142234457b886f10d6053c23746bd956e2b0432b89ab13d2344c51d8c7d0fee1c0c57384a50cea43bc0b58a5307424664060850b0b1629ea285c0c90b6d141638792c684d3189c1328055156e2b0400f8acd135627a42c286d5091a1b5c1348ac90e0a1d1c28286bd1476304c3cf84eb0f42))) (q (q (ReplayFast.packedGroup 6 0x3e7e77285dd05a6264e0c28076890f043403684870dae1c84910868b03e634442568be9226512b65248a4d14160c544c94487821a12b49108721090e1a2c10d8ee5077e3e260c285dc9f0720a41f944ad803e12b40868f7990220fca6bdcd7b07093b9e77385829167100420182dd032222ca759d3431b4f135c37c4d3d89e24daa665c2c9054512b600f810d1996007c08684ad168a1f6c6b98d7b0bba05346388a2f1462289c69e8a289af70f2c6b9ca47149228fc5208d3d8cae31321fbc42f07ed332e2ee8b6715ca176c26b934315ce1bd40ab815b165e004c11e91b2895b17743dc8b670bb6055c26b8ae725350436036810d234212b4365810d00da494c00f49b1912a0732086c10d22f10f7e3c28d7a821b12b40869221090e48c41ef455f99d2176a1efcb670bb6177426b8ce900ee056c4df8087041e424496e43dd8cbe377a086c06d07ba04348d043dd803e1f6c25686cb021a01b4353410d895a157c36583df003e1e1c3c2874512ca269c4f28abf14a226fc50f818f1e7e1f6c408881d15160434198823116123f8c35083dd08da21ca4c9cff91415157e256922100da1b74244824d15e226c2244ceb3090f086472843df895a01b41ef92e300da2b2c53283df158e2afc5788d8515150f7e256922100da121c36e8489090e287c55f823114a20cc455489e5134e259453c8af116122a2c1ef83dd0ac60d9408287d10953198433188650b4e3b0c2cc448989520aea243c01f00da12b4910824d0d96121c2af8af10912264c4d8ca65157e2a2c2328acb155215044f289a712ca29e4017810701fe041465e84991362109c02385f1162e215c34f866315ed264e2ee8993057515869509287010d121e04784dd19961c0437c82a30e46006c2b084871ae512de32f8da689533adc2ee84b70952264e0ab8fc513264d5494d4ccb89ba262a256c01f157e2ad425686570fb62df2256ca51003e12b43a28abf156a195c4f289a712ca1a643ed8a8b18fb11b42358d1e895b2afc55a865714a212b403686d5003e1f6c4118a8b07920cc463e8b0b140a170c56b85891472030470f4b9b88da400a256cabf156a195c00f8b9b095a29e452889e5134e25940368acb0c4e1b5c12687db15164db42b18b3d06620f2c6658d1f8662347a665d02d000e10bc631925f1f4241621e2cb0305920f120dac1ab036a0522627d1a5183912b603686d5173617742dd87b9034e12b25beca5116fa29e25cdc06d107926a68b58aca8b7329e45458bdf147104ae4138eb880db01b436286c3003e34f476b8c4f0bde186430d86150256332c361871917364d842dc412b803e182430a8ed70d861b1491089a902561cec2c1858b01ce1752627c06d189e34f2782cb0d0109313e00f8f5d189e007c7ae8f0502553d76988873a9e0b1dbc38c85849353182430a876f0e321bec8f489a89a7b01b400f8d3d1daf1cac6274de5834218026c0c4cf00ed352651f8b851b9134f6959806c987b17742c581b123b9306688686fb01061a2a5cdd0131abe057422e4b7989ba2e6a5acc82707e526f638d8c4e8f6715ac2fa8b168db7357c92344a394e62a146298a4a87ef0cdc6ee4393942e08c41988d8086a71d6c34f83310fa215a42b58b19162e17d468b410d987a208a036c06d16b24b6c55a801f0726128c0868c190db504363d9801f0726189c0368b5925b60d4c3ed810d22ee1b441fb409593aa02544de4393803e01b45ac92db06a61f6c086917707261b443d98b79156a17bc67b8a8b12ca269c55f8a791552287c9b6856318d6396c89f8f2f167a041c57e4b798f660e4c3688353003e128c5ac833b00da04348bb9055156a007c3ed837b151625944d389e5157e29e45548a1f26da158c89f8f2f17da2cf43a28823079240b47a247b3803e01b40869055158d0e4e086801f0fb60d4c7ae806d22ee41545bc435396b2128c036801f1a7a18242ee907d260e176c0b1815d0db6074c32887b30f5a13e44118ec100ee0e4c10b83529a7b007c2518eb916b21f6c08691771a923b5c2f78de50da233dc7bc8951155a285c5408231227e1a7c69e8df70b360ccc19a8f829bcb379467b89511e0a2ab276bcd49003e128c75c8b590fb604348bb8ed70da23de44a889d1155a285c540913f04622fb434f87451a7a208c6fb83c906660cd41b38f83820e169a7bccc7d1ecb2b5c7764ed7956a379663e91e89a93128c75c810d158d2dfe0098015120d2d6600f87db00da2d643688d4920aa007a5accb59003e1f6c036810d22ee3b5c3138b7f20aa37941fbca6507ee25944f28a7926ea2a2c9b684350ac61c34906905896ff45dc5578ab9146627644ac8a7314c22a1459984350ac611941028b7f241a3d6482c4ed7803e01b482a8ed69ebb2abc55c8aa314e62984542845508ca10d4672862916fd3b5e5ac801f0fb604348bb8ed696b32d64368801f09461f6c75c8d4896b3007c2518eb916b13d361948f7c9e5f1c344bd4e9d9d3a2972782ca5d15023b6e5d584651e46345c3ad935c9a1f006427144a3803e209c08691771a1e3b6c78287db158e2ad400f882b0da2209c4b289a713ca2afc53c8aa915164db450f913f04621a7c251846b189a351c19989330b4e219c2fa8e5a9e0b1ec4079882b104e2b5c3ed8eed93ae162a76dc01f104e343c36887db1a932ad455f8a391516) (ReplayFast.packedGroup 6 0x2b845245261a2ee1f42711c10d08d23f4c3e992bd105e4bcc95f8e231f7144be2e685db139e44ba7dccacd1f7249849944fb995822b2432f8a8d156e4ca438286730b4a323421285cd009a3ee295fcb45242a3f4c3e992bf23ed35963fa8d651f694bce3eb8469257a20bc3e98fd325da49645708a45148229346208a4aa5df29a409989f4a5db2a34971ca530266281a96dd2d70ffa06141df52d789fa1cf2965c21d0d0d4b0e53d927714a54ace53d92b31599469e1e891a6a4ef281c93b8a3aa57f496457052bd87e611a2959cab7151a2b0455592aba4d2299a94fc70510e14a3e41690d29af31f246bc85589fa711a441683f288d31f5c2344f1792fe2852619c56b1865121610a8fd288d304342428a51157e29e4545856308d21f4c5698f1723e62b82930c36f1e813c5e5458abf106645ac93f8a651fb22812234cf17157e1f4c2348ad29e2f12144198a3914f22afc0868a51074249845028f1724fb172c93e528184360db47e9527f8b960dbc3f94efb8e321a14343920f1df549f61b887f2890b29443e98484a4ef0e84930c32b17a5379e3428687241e08641078de6a473483c3424b29842a2ca2915d20f244f4b9404186fea44706340d581d8a2d7171c87c51338bb617741e180bd0b8e013469b8649098944be1e184bb0842148c24550f99066155c32540ef8176060c077410d821a43e40ce8cef0fde161c2ee8583030603cc573923aa12b42545264f89945e1c145194f7998ce28220cec10d0fa6043487c819d1ef220bc3fd87f71f122d6a7bcd0f9021a06743eb8dbf8d821b243638dbf0fc61b62711d25922d6388c5da46d98ff63de47da419d821a43e40ce86d9105e1fec3fb912f05ae34241df873d030a06242ef865109ba488c2ad46d9821a1f5c0ce810d0db21b4c367922b1ef72d1493b8abb14ea2ac432b91328db3067408686d90d9a3dec91c92269ef73dec55d46d9833a1b6457f8a48a44f30a45245133989a2a1a7bdc19d021a1b643668a4d156228d46e68a1c8db343e408686d9105a44cc7bd912f0fed44ce0ce91f5185229048cd8a3d148a11942f98598833b43e40869261244e067436991330b4a48ae5248ac115422efc54145a5a45616920cec10d21f2498490f819d14922b041f0913324f9436638290d8a4fb470c5605227821a43e490f8a4d15762ac432b9133244d498641787fb0fee3ed427e85da8b4b49842d2522ba456344c4179277a4c22adc8b48c8ea4c349845468a6714f62aac934c46513cd49863a78e2f148232cc51e522ba43e29345588657244f487c627419d821a43e490f86d92456489c0ce87d72471067641785c70ff606747da5227959a4964913522b821a43e490f91331a2620bc9159239a472294c52392ef1415494e54f8aab25de285291cd25324724bbc962525f8e9e17cc40552539c5e288291ccab722d2367a915ca4d1562195c627521f905a42728c9c3cb251d43e68c990f8a3fb4c9456651f395961d3c56951e595621d3c55b51bd811a4b0a8d9cacb156a29945698a8b0e9e32ca2dcc5b9140943e687c92cca36349643a38ac8a33316f42c151938fa604328c7c01323c9462e325851b09f2156a8b5d1f31509450621a8a66a2671f5c0864b7f80222dfa87ccabf021a1b3c78b50f39422266c51450f1951a1d6454250d1997628ea84dd193156d409e539875914f53c5e78b8a50a0070cc45284f798e6a1fda61ecc3d104525f65b392bb0bb9228e068850a890f228c1034247820a0d8a086c10d003e3de412343dd9576469456183dd14690d065f48a328553286450d865f141e28440408a08848f043400f806d090e3e0c1a0922107e617742ed897d204e205480187f5030a0eec7da868b064e395c2678215048e0aa418392bca0071ff45ad867f20052d8e2c5929116b62d8c3fe5095957625fc50e5093957225fc50d50278bb617741f99221102a2bc40398071030a055c0ad83270ffa19fc81384e3011e463c5715027803649fc8e84af196b61ff434582d3077d25f600f810d0bba053403684871f060d0457883f324421b2c4be821b0d162d6c3fa900383060d526bdca8516162802616caa3039628024bed2f507964bd463891ae897300345ea44a3948e32c4526434180da1b5c24386d5021a007c1a085db0fb6131c25c897d22ee128c627900518a635ea4bed177148e29245268a4b0e0a304c658874712fa0ac437544b98bb61774940833b091a09348bb856f0f72160c2c58e81011a022c0d384b9018224ac8ff8ea120061ff41a6834b1f2a30b2802ca81150e3f8c1375003898e1c0c27e86e709c6102c7f19003096e2c7c6698b34a00727744d08abb0eb6347a7f1ca830e8e2a1a750ca451482334c4f84d7b94de3f8c538497d804e45dc523897d149229344dc8a45147e292c520919b0e0a10bc3a38d3304ca2be459e8ea1163217d42cd434180da121c8bb86d5021a007c94085dd029a3b9c5a287db1af60e7c3fe870306820e848134341968a45dc5238a231482466c80186750682041405b4d7b968a35ec51f8a2323be40142bb83449af72d146bd5003948e25f45248a4d137228fc5258a230e0a400a845ca71130a27046548a68a04f289c6268a28894745dc2515005948e25f45248a4d137228fc5258a230e0a39c4801c64308ed3fe651789df21f228d27f1c74704dd)) (q (ReplayFast.packedGroup 6 0x370622e8dbf937e1af61f68cf288bb1af40b2845c99e7058c6428b898116186c7828acf89be461a35ec787053e1af426f8700958b195c34c8abd08da23d44644abd8cae2eac34c8e4f08d610e2559c5630b3211b483492c31caa21bc6e08be295131f840ce8a89105a3f52544ca39156a2afc32b8a77951629e451bc3291899270e08391fa88d328dc511846914ee2942234c4690c12294c5248a41148e195c528921f105e1fdc52687fb0e9e3ed45f68cb30a0614045c48a0b147a116c4e14a77905e1b62527c8330b8e155c3f98065214128de51b84690c1217bc527921f105e344c53b925920c2203a53bc82f159a48049948d4125d9293e9ba8468946f11a43048e471475169610d8485890a09f20cec5a5033a28dc55e8a4f0cae197c5598ac5159e0bd63908d11245a4afa13ec28104fa0bd41254a4f8b4a29dc5278c53151116562ca869e954f19747fe884717c6223c1d18ed88b4b11a42f7928f033a169451184690bde469c90f8a508b4b1f4c23485ef0b4a2ed454645a58fa611a42f785a51b3e2aaa4b1c46b0662453a2d2c5a5033a11a44b187d30bde4b4492f92c48b4b067423489630fa633cc55385a506da11a46cb8dbf0436121412582791f2a0d3a2d2c19d08d2258c3e98cf3154e17bc96885a5035a38bc97152d1976a2b32679c5ef12c12a9e3e9935d08d1278658c8af892c711a42f787d326ba487c4b0d3451475202e1378c3109910676340819d1016182452785ef25a1202e3408abd1016197c56286571566293c53b8a890ac627844b0819d0bde2a9c30c861b19e61e1c16d8acf0e424a849608e7312c602941e59277980241ac2cc82370b4d202e9a68681833a1a0440592771492195c32f8a47149629449bbc82f1bfd49de30485ef26ea20bc3fb937724ee195c32f936b26f61c846478ac2a6f7195c6478ab0a6ef4d548699176a6d72adc3908ac8a1e3056c0c6426b8b8e20cc36687f30aae2f143e4868700260b34135821e9017067434086090bde202c93b8a489017067434086090bde202c5208a3f0676294441787f70ff60b5c1df818921e242dc51e50f1905e294c7e4936a9017067434086090bde4ddc4058ddf1d1243c48d2437386e61fca878c3d10e9e203a405c82f0fee0cac38d937b189a2a34878880a9f93171c7e4537b94f6409c4055377833a1a049bac60926bb17bc9ae5371813e1fca5e2c8330d9a155c5e2536d97a627f29a0c31d26814a3e9478a48a6d7323c52653658e424c4c9b0c0830df534163e38d050f811a060ce8681149217bc947c7d324ef367c560521590c6281a69bc011002a4852340c19d0bde1a0469b91a7949a1f4c6478a529a6f0674340928f0bde0cec3e98c29234e06b469b8d9f151934de6cf90b714cd06b62e6804d0da6371431181b7035a34da8d3c33b24ee38bc8d3529f8e8e4a7a48dc011002a004c48d528f8bde1f4c6cf8a7aa42b004c4b846818d022944416833b21a62d1490a4681833a17bc19d87d318524d6c9ae882d1a824a3c340535d9b3e2b4a9adcbb525d943ce1d090f2a6ab20b475153538a0215729a0c6cf0f8106762348abd033a0cec9a093530cae197c5598ac526263b946848f9ea6a711a49a6ca4f1512020453b4d758b92155c6ba4c198e3220ac3b788230f7e1be460c8557241d4d062348acea67703442f3857aa66f37549438afb1c6e03442bd52878e22081459844a98f9612a28e1c80123850f7e0b083de9df30cbc77c51b18f2a46c28a7c363020e04148a74c6da0e631b25eac03717a9015638880549e8b45647a24ef183923bc2334c5190cd125b6839896ca1172504845493f927e01da83cc09920f10f7e1ef928692ef41cc4bb4fff804a3ffa946d28d0b052c0637a8b009dd308c4774479380ea1e4a893c01b224d44fe32f913ea65b0ca460f4ef98ace3be235ec7870d7946c634791b091df23bc586506186f641826f6c6091f0516862738dec8a5314a42d044db811e136a81ec4e720793f6e20f8fda846b2bec5f18adb046a2bda992cf270875397615b82bf119a18b43d343cf879e3972981cbe903e6354c19583a1068a03440648989138a25149818c4915024c4c5428ddf191a2be42b28573001e21944698adb18b614e43184c499f4211dc0fe870f1cee2f8c3a88c4915ed4c5e04b809908114c4e390868689730e844c289c1128229c453991a3191a2be423684b8a62317d40e18632846b1d4c11a869a9f733ee434253038ea6003434d52f38ea22b6a4a7c41b0b3217c4265450b8192158c6ea8fa103fa142c4a74de79bce3e8400181031ced4b0e1ec876510192a9e5688aa71b3d4ace32f8dd51f422cf45f1886f0ebb1d7411c91a89a5f17cc69752479d4629ba915c56b17d20e84195899b1f4207f4619887b116e4d3406a4fd38e32491a6f3cdd51f42389c23b446988d23f4c3eb8de69fa720bc1f94f7b8e421a1491586869bcf379c3e98fd31c473dec7118a49148a34345204f7b949a45f46cf4e23a0c2470a6f3c7d31c463f4c234810d1bce4afc959810d08d2388c6f392bf1fa644bc7bd52bf8e4234443434f7b8fa64bb26f3c7d308d2388c7e9810d23ea4b0c95e8f7b0e42379a7bdc7d31fa604342348e2325864af47bd8ac0a57b44bc39086850d0e3ee62258f9e9c471f5c3e992f308d24af44178fd3021a4afc7dc92591c46) (ReplayFast.packedGroup 6 0x2e6428184fd02c6176c5ed8d9482171f840ce8147173e0d2c3e9810a86970a8466a91470ee2004c0b1839b0bfe3b02085c147173e14d43f0819d19aa33cc36d81650f7a30fc0858daf06962c426d7cfe709ae42d2679c7e1033a051c5cf8cd506da495c36d87bd19e646147f3871d09ae36f2679c165021633cc1a68d61219133ce0b280bf1b5a2c32085c0db021602fa36dc7e1033a051c5cf8cd5243e1b6c4b34cd58ee60a7c8a346db89be051c5cf87e1033a3bcc00a83f50db601cc12d4b9f8fa62e7a620c45d0026472c679434b82ca3b041a584d7017e36b42f14c3f9d0e088416990be973f14d43f0819d028e2e7c1508c3f03e23104124830106063482620c7e1033a46141d883b3160636648644c3f8fc206740a38535173e175c106930c8baf0a8400b83b5213e428c1cd815d15ce271c92085d6973f1f840ce8147127e30fc5cf834f06aa0dbc077839b072e0a7c66a83f4973f3b041d884d7173e259c0b28beb0bc600ac9744c3f8fc2067461f82211d0e0b541699241072930fe3f0819d042e2e7c4b3816517d64324015862325d2358426b8ec097d72c743a14b9f89be2e7c3a1850316ce3bcc5edcdaf0c452e7e26f8c90927f0ed4689893f12df1f9c1a7493f927e088416a92411ab924fe10b8b990e4e24fa29ac7d30a69257e3968d228f4701cc038873e8a6b1f840ce81470f4625bc4af86c1161e14d400d8215165601cc1d9815d19920e5c14d83f5011a138c8dc4535961e14d45444b0f80e208745954a899d8201dc0ae919c8a6b1cb434284fb088a14d24b7c7e1033a051c4af86c115121c648098687042a25bc12d8ec1244a0fd46b08f0492df135c22290b512de2edc4a5495f828e1f840ce87a312bd2b6639184d7192125ce364928092bf2afc8f98b9e925b1c8c66447a392e63274357c3b517322d6c39a873702ba33245b28faf05362c3c1fa462f8d1603cc34341478fc2067435781470c5e25cc545462f828e2a2c0a38a8d0d5e2a0c3f0819d07ae18bc0f28a848c5f1c84772812d125a41920a3c6af0fc206740a3862f12e62afa317c7e1033a2b043178abf0e8a4d5492c87210df2135c838462f954230fc560451d8802101c1cf862f0f461ff2228c563065230043e8834510e619843318f72828f1f4c0a341ad8756398a0a3c7e1033a1abc0a3851d0e8a257c2b191f315a6460436091e71ac62a2438c8fd320261a1c56c86fb137e11444c38e5f035a218c502451d8e8a4d544b98bdb159a4964390851c97b725cc3a2866b0e8e1d3c8d8936b0a3b147437c86fb241e0a641508b068a3b1c845ed41478d5e051c3f0819d17762aac4b98aa8828f1f4c357814717d6147461f8ad28a3b14742a08c3f0f4a0c545104beb973e051c35787e1033a147461f8a2114ce319c3818bdb8d8e2ace342844b20e1051e0a386af0fc206745598bda97bf0f4c186840697b7051c61f8a3a8a3b4d548e08acc828f257c0a387d30a3917362a08bda8a3b30fc4f4896908ca1fa435090b72112349a0a3c6af12be14743e98c3f0d92158c53385cd15a64d540a34bdb9dba1e925cfcad3230231fa28ec7d30a3a2f7c5f585e50396033c126866b0fd22e7c093451d987e281a0a3c51d084a15f406081468a3b01347c684c50a3a2f3c2ae47e988d61fa20a3c371009a06b42e685dd017a051a5cfc04b1c0a10ea559c97314712a263608efc92bf1abc3f0819d14e2257c5598a6d187e2a22559c74f151329ec53c8973904a415a4afca7526aa29e2375c2bf19151abe54487d30d5e26d44bc8935146228a45138a2d145e28d451d8ea90be6391a357ca890fa61abc55b8aad22d2479440246afa4022a243e986af128a27144c48a8314fe2a34543874f12be1504438870f0e221e9418686eb0bf217dc56d93331db91bae375863692bf2a243578a8715061f4c546874f2402257c86e8a10925b135c84b892c92bf29fc5468a5712e617bc5438a830e9e26244e28ab30392179c1d68639173e27dc808895e973f1b4c8974ab394fe2a342fb85f9150e2a0c3a78e4f131227144a28edd0f4a1e8431687111cc60f642034973950e2a0c6478a8c925b42d44b946af8fa61abc5508ac10be624b249ec1c30c6d24b65da8ac08dd720341fe87a48d5f2a243e986af15560f5c8e146afa51e48042b187d320d23d4c3758b610d5e17cc3a78e5b19ee2aca357c5631ea625a44f48a210d5e17c42fa892d0ea62b6c640870f0e221e5c71b932315f524b618a8c810f4a1c0c316904c8d5f158c7a98e5b125a1d4c3a88c811e124a1c3cb8afb0d5e18da496ce5b0cae158c7a98c811c9e1664388846b17c61f447ce8bda8dd748042b1928f1ea61f4c37592ab0be61d3c72d90b719ee24f455946eba402158c9478f5315121f4c83487e1033a0dec375925f188217cc3a78e5b19ee2acc5cf904f1259257e3cf862912bd31068288a068dd7158c7a991b11cd21bac2f98c411cb6256455946eba36239a472786570ac63d4c4b48ac90e0a1baa947c7d315122b3479691c2a4bf1b4c0d692bca4032a243e98a6914e229b453d8d0d14e9469e19483d7229d461e18687a0a0d32a243e98aa915162afc53c8965134e27948f98ab515962b4c8c08e479cb62aca375c7a10f3e0c4c18685391c8e17d472d859910d6018c23588b511c613243758fb10d35391e2b1933b1cc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c8644303836a2e7c0a285c70da60db43f9882f15a60f5c60886d30b8e0db43f9882f15a6096c03a91e2836b05145cf8303079218ec0da9197105e1fec3fb9065071e2c7231dc145195e2e7a0dac5c7009a0dc40da83f5011e3362181c303173e05144878ad3173e0514181890f228d0c0e31d808b011e0c0c0a28b9f19aa4c3466cc5c70da6013493e8371214219248554cd586062e7c0a2882f209e1fdc2528d410bde1c0c9938ac1156e28ec6408a208c772e7c0a2863b195f243c3c9463b860605145cf863b261a2e7c369804d24fa0dc48809133254e092a31dc82f209e12946a086070c16443c00980110c75243e2e3882f0ff60ee483285511f450c0e1818b9f220a1e4e8a38ad28e7f2e5c04346c199fa11d4220808888d3182c5674303973e44140a286c70d8241a439f808f06061e4c00c81651ee63edc1ce83c700e6138c2344793921e0a6c1ca839d195e05742eb86868607023c14f8b8b06061e4c5cb890e8f271e4c695490f9c2611040434793995e473239fc6c7220a41a412487930c0e2c3439f92310f251cfe66a8cd9121e110422586830e7e0222487c90f0d113366487868699ab335434486850f46465266ac4410896022465786870e7f49b439f4caf930e32ba3c9cecd221e01fc6678e308d831b1c5cf85c7009a49f41b886c1011642ac3228b0d022a46aa360d1010496083c69c8f95050105165cf87e1028a110a2d2c283060d11a61c885e084db09b45574145828a2e7c82087930b4a11a466a8ad323ce1b024e3c397072a05740b28e87138d2e2e14f8d208f272e7c0a285a520821e4c5c585550a9e41a41fa8011002a004c03f910f04b60f5c0f2891e971720cc5c54bc385aa359a5c5d0510b96192a31dce31002a18ec03f47938c0e182c4df46c195162afc55a8cb314c916962d28145173e41042348e468c77336448f45a5828a2e7c41986cf24fa01442d285ef0c0e182c583831d0d820db43f9827f0c760c0c3e346c1828a2e7c82088330d9e49f42d285ef0c0e182c583805108d2490c82088330d81088e16a82228d830c7436786c1268235343c98fbb073a0a7c7ee4b07976a443a2d2cb9f028a20cc367927d00a2169418e8b0706da09fc140823d042e2c3478a4b07828a169418e808b173e20cc367927d00a211a48208b070c8e45149a08d4d04f60b548648740960f05142d28b9f10661b3c93e805120820c7436786c1268235342ee879382ba01dc2eb8f368d83022c04782ff135e0e741ca926304f516965cf814510661b3c93e90410b4a26fc2a790508d03175c1ca45a5a0d22e7a04fc09f147511a65cf814510661b0434086070c1616942348b0722d21e4c32382f705fa2e2c3e0872f19911e4e8b8815d01de1cec3c980770aaa2f0c5c55171872e0e7476082f3171545a630586c110660dcc31d91690c8e3bee17b87c688d316945cf86810c16181c2f781450d8220cc93f8efb08d245a432382f717161f0439d815d0bc2483c271801b1c2545a6820916902ba2cac8ca890ea2d30e7414d85e1241e384a2d2c145173e410434088330d8249f402885a50bde4ac48a3c3d723dd414632893210bb91a0634081449eaf2c3414d82911e2b49e40434b07a206246c69b807f1eae41b2340c6c10bba057439d8685241e176a234cd372206246c85b807e828b2e7c3f0814508871a0423441459e2a17bc2218145173e41440a3c82f094905165cf910522e22e7c78a860b0c0e17bc56c81470ab6483c2ec8b0707920fd417e82db221a3dcc7e28ec122a606245da8ac1151a3a244b489e914760514897d0ed140d05162e586550fce051408a80a524ed44164179056a1bb422434284fd00ed3c565cf904f20a22e7c8278e5f22e23c541fa910d217f1c948644f1595b22c34117825b16ce259c642815d1f8a465478a50978052100a583cc8504b63edc1ce86f5160d422634482d50d0941a60b18f02a0a346cc55f4acf959e058c5868c8501092b3e045808d159d413e41787fb0fee0ee4832850116361944325933f0b96074a826c0ef06a9409e1818700a03b409c538501192b226744ec8afc9f1b25444ca89d115f93c5e78b8a449ee744141cd4f058f921efc17c83209c8f29e455a8a65086a460a702c31d04fd36f6111827c9b5f089c0f9827a99e7072c5024c9d88b6044227fc4c3098213fc2ae4c93913608222d2c6c906da169261fc705164a2cc41438fff0fa12f6e0339100973f1f5c085496f8e0a319a49fcf891469089616982248db70be413f45d785ae0f1a252c4a50fed051e64881470bc106762228684828f05747e2410b8fa6042c5418147150a2ff454641478216051c3f0819d0bae2a2a2ffcc9306c1175e90f8c9d127e327490f85d682171f4c0a3810b243e1b6a085c7d3021514d6586901c88b30cd4423410b82161b6a1a5c4591595042e1a58535021645dc3f0819d028e0ed485185ff15822b3451091b117d917fe29a834b028e1f840ce83b521462e7c08580171732346c4e381ed213e0f242ff434b86961b6e5548bb715a517fe2f986da86971f840ce8147076a042c1a58165217e46747d782c712de1fe21a5c7e1033a051c1da810b0a6a0d2c2ff815d138e088416a8b98973f2a849298aa48f7b46ec55b46dba4b220322ffd19d073601d40388e871acd0d2e3f0819d076a461410b8a89233a) (q (ReplayFast.packedGroup 6 0x2b9c0c2818b121217821a9c18b1f65089604a8b45168e04f453f8a87148228a499685411aa60f2c1d09300827b119468b8f2317ae12547a380b3020e1f2c2878d6c81db1f6c1a980ed0bb63e0c3ec86510d4e20ac112854f19da04f461e5145950e41460998a028ca30d4c0768f830fb219443534d3587aa2c5a328c5dd02c6176c41582250aaa153c27191d107d6458a112c82b0bba464432885bf2641050618f8217050104f63a2813c81db1f6c11287d90fa6050403680ed06a617742ed8d3524763cec9548ced09f6023428d85870baa4144587914700ee0c840ad87c30d06274a828c22506a6050409585dd029a35126c3ca3118e229226a2ca3914a20f2c8fc4d358fa6050409591e9103e08963ec87d3028201b41a985dd0bb605741128f3b243a4a5439d82a784261a1a112c3530bb617740ae87d90fa6050403690dd0fa6050409591e906a6176c07685dd02c605743ec806d054e08941e489bf099e146c03b9197063e20543e342a78ef626fa112c7d302560d4c2ed85dd02c6057458687d900da162c2c18eeb027204dc4df84cf0a362b8c03b829522e20e54112917482831f6c3ec86a70fa603b41a985dd0bb61f6469a810d1a8a465491d85870baa13ec05e8fb300e2056c0c082a723e2050410a8d8682832d140a0820f03e2089c67f92f49f672d6c03b87fd05a61a1a6a2cf3b228934d61a983f301da17742ed87d9161a05740b18c99102a47441ca9065099e01fc881891b002634d264cc39116421ff2076c7db01da1f643e9806d02560d4c2ed808f19da022c2ee91e905761df404783eb02ba3d5c1ca85d7078e25cc18d8fb281db1f6c64c808f06a6176c676808b0bba1f642c58583057603040c180bb07d63d5c84f80ed0b620fac6a29104932302548bb89551332297c55c8aa115762ab42a0870518ee26447db87a70c6e34f43a58e1183863b721a9d0510fb21f4c0368e11025618543049169232a48ec89a8447089e182430d86190c2a17bc8d9807f2206004448d80131aa22604232891f118e23b432f83531e8d46ce30486190ab218542f791b30e761a0c8dc818506a946e616d8bd4a3671df440987be97ab2afc4b289e515522a2c5328ac714a228e4232865f1e8e2f5434f51958b16160c94b85d501ce43725eac75b17a9384682887d90fa601b48b4881b1026414430486191c221efc396873b02ba332666491858c3205740c585e11ee63bec27151698c2a41443ec812b0bde45a28b8c31f05020b543e1516b80260a6c8e58394a2d32afc4b289e5151629945638ab508ca345c7a38b830eb649428a3c36b1e81414682887d90c2a1a9a828d0512267204c8985051a26618543ec9147084a41444098f718fee1fec59b8d1b1ee141468bb9050a28f44cc30486150fb21f4c8a2d1e925ea1eec8d751338fa61f648bb86150c12204c899842521f24142899d1e90b160304353912f8ff60e7c882d0c1235d43e67e387faa0a347248b08673155a2ac452e8d85155d413e8bb8673155a2ac457c8aaea0132ad451c9007143d283650690089fbb176c047808b19da0aea7dbc7050f3d11fe23f80149f6715643e14f95954629846f98a1a942f297454f8df3142d3e2e18a8bc9200e28927bcc47909753c5612086aa9c8f391c8554a0da54a1e7c3d08f791f663d9c5068a1489ff3f2c27f4efb8c32186c00a4b89971211747668e938c321e145bc4e678022005401d4e4783ae35fe0c38586971302345c44d6783fa30ca5edc3cb1aa12e065c085dc935f38c44bf8d508db72f6c4d786da86330a4c18c83069a9b29441e58a51155228147458a389a833cec3804d3993fa291c0998a8099b327fc54181331491002e00585828733419c1cc4cd5966e1fec00590670b153326982858a995f1e0c3804ab39b922932487cab3145d1cfe58d90b48827104c034890f0d55104e2098f8b0d56021c17d8b968827104c17f873e97872a1c8d28598973f29ec5668ac9156e3d6c5334b1d945e2b7e54090ed13f92b66546912f1475110e2218a74956729bc234936c949f0a6438f86fa938f399c55b497380e635fa487c3050f1d1f263a4826e8d031964373463b8faa09aa23fc47f15bd11a61948a2e88871d24539438f9d262aaa1b9cb0d0bb64874020803b139e12fa181c5dd02ba2d6c55942fd88964192135c7d304d509c641986cf24f909ae3eb8144836b4a141ca839d059e4d620a2cb9f0fc2110c5cf81450b8e06d441986cd0aae09c41358a4f0c0e43e2138c3730c1606ac329426b85fa2e7c0a285c7036a1b3441987f32082155c135916b0c0e182c85083030d9a09c44df87c70f920bfc7ee868084d720cc8b586070c1609ac39d815d1f9206241cb42fd973e05140da86cd1066155c17e916b0c160dce3238efb07e90bf65cf81450b8e06d436688330fe641042ab846922d6181c85082fd06070dcc09d8fc885fb1b3413889bf0ee61f1a0dacb9f036a0c0c17e92ad105e2fca17ecb9f028e18ec1c782fd1d821d0c03891e117850bf626b933f0c8e0fd417e87008c772b641c7872519920a7c37a933f07e90c0e18181b50c76271c1da930c8c7706d45cf9105255a2b6412d4303836a2e7c0a285c70da60db43f98973105e0c0c1e4863b18222b4a31dc38f0c760c1417b830105fa09e4380821709ae1d0a31dd06907e90e3e886924107ea) (ReplayFast.packedGroup 6 0x186c30c80ed014a205c0b0813d137d02860508b2d207904f607680a5102e05848ea813c87333b048b5413d827a185407680a5102e05847b2413d814a0bfc3c480ed102e05844108615091a15bc1cc8b9702790e6605280ed102e05848ea80a50f1203b440b81610c2a12342b783990279207e288903c8733029417f80ed1042160c2c585c31dd60e620b0cb370fee1fec0b082d70e7904f65288a390656207a052c61b0c3218542f780ed091a15bc09e80a51df626040088013220635445bf801d123e231c01887050cb219cc2128f1309d610e446488d10b164a5c26386ef0dce12dc145874b186611c42cc43938cb2359c6ef40a581da02941c990b901c61094224913502b601dc8ae855fa6863ed47b64393827a157c8e4861501da029430d8b89084a10fc91d9135010e3b141aa8adf0fb207cc106867523be2ab41c98a809713157c8e4861501da0294740813d0b16030494b84c70fb22b2c55f84b71255157e2af80a496f310846d54b5f8e0a4142275c4f109d618c2527cac70cb22ad240fd1770fa22b1c5658aa915162d4c2b5853f16bd108e23c8422814b04f4076881f201a02942128449247644d42c3815b096212cc03b8a4f22b92b7e3ec9176949f18543e9837722b6477c8b0851f149e19cc3ec8cf0949f1c0c3fe87f7073e0b3c16982c91032266c1838281044e301c4f6451f8a3e2b7a052c0ed014a006430c848d0b164a5c27184e509fa293c3ec91770ade2d145afd15d004e1f442088439119226a44d38ab5223228e2527cd090ff9207e09e861b103e109489a8da51d8a346c3fe915c903f03b409e858b2002062c68d87fd103d1b5e36b804f097d0a460398449200104f630d86190c2a03b409e8efb13020044009910316fe007448f87051b4610941488e810b16406c8364291884a186c30c801101da162c8008073230904f630d861907d6293c09e8ec122d60e541488a88827b18540768e81027a11247764b5395962afc55a87471f6d2cd68608a38949f1f6409e91c907d603b45278b3519923eea59ac16502ba01dc1488395059e0c1c1139001084a413a527c07308923eec0b29000827b04f430a80ed17321ff41cf906507721124800858b201a03048608919945a28a466989ee8b0b1afc13c413d8e72346c09e855f90262cda244c74715f21e8415b8ca2844b2a8459a8cd3150504f630d861901da04f40b084e320ca42d48b5808682c3112427e8ee70bc104f600c843f200103b609e80ed0fb21f4c2ee8ae516ce176c26b81610ede01b45f08a4f17121c642b08b7882c303b409e822516ce17743ec85850912157c08681610abe03b409e85db09ae2d9c57285dd05762d4c3c3891896a703b4572813d1f0626fa48cc5611f8a1a0c0ad89d28abf03b409e85db09ae432412d8725245112262c280ed027a08945b385dd0fb21224086891902c3157c0b08725054e021248cc225027a12242ee91dd0b0e16fc7f48f830d4b294454581331409122609e80ed0b0a2d9c57285dd0fb2432422e88ef02c6310414c872500fe246c47688c70df61f6c3a2910308ca3d1c69386a10fd2240c58c918d0a1a352c244458581da089409e8b671f0617743ec89190b0a157c0b08085052e2d4c10886a503e12d4e09e822501da2b942ed84d70ab617742c281a70c9a16fc93a8f348b0b04f42c28b88844b04f407687d90fa608943b7806d16a62f8465c87191fa63bf46b186870df62d7c2ee8561010532e61128b53027a2e225f0cb670bb6177426b81571abe4a6a5c4d27505752de69b0868696a703b409e876f149f293c8644879843a39422c2c13d01da432422e8e93133e36fa112c7db04490fbe07f8f9317c10d7e44f8ca2844b1f4c076813d044a0d7c3ec810d07de32f421291e887df4afc93a91e886bf089443c80ed027a43241d88075045e0fb4749899f137d0b7e2a092d91e16195c8708e4f0d320b7c5f1846310dd08963ed8585044a29943ec813d0b0a089407683ef157e1d1451c8965151629441958f4907960d7a1f7c585044a1f4c41e8879027a208c65c83ee844b1f6409e810d01da0fcc2ee8b670bb6089426b884382ae2b9c408929a8b0b03b409e90c9133e21e43ec87d3107a345c2c287450f0a310435e8b89002a004419480310fb6246c4c0809522062d4c7a487e9120617c465445858fa603b409e90c9133e20f403887d90b0a208c2eb8fc505a20b541f68b7922d61b54733806704f6210a68bc0ed0fb2345c3c286bd00fd345e076813d0fb2208c1f68b7900fd267e394933890f31f6c3ec80ed011604f422e810d044a32f421282ba86bf02544d38aa9151632f48bc85f1084a122465484291569089615d9275089e3e7c989413d86be109411287d9025618542f78abf12ca2794532813d1515206e3818abf0ca343bc55a435f81da186430482250fa604ac30a861b23d230f440f42258c1218543e9822523d210943ec80ed0ca2345c55f8a650bde025440d8d8910f20d7c2ea93310b0e267c07592211f8a3eb21afc0e9238e0d7c6c7821b08a521e678b909525f221e409e4d178fa61854304861b0c3203b43ec845d18823bec4c08011123601fc881801d08ca15046a591e8844b35b432886150c121f640768d17157e29942f78425044935b60768651103e345e30d8619187b11744df465181da204c89887f70ff6))) (q (q (ReplayFast.packedGroup 6 0xfc30d801108ba18542f7801702c203b43e9900d0fb22d14226842508ea1c0c3fe80f3073e04f40a784b304fb3af41a2414f946a28b486589ee827b0ddc23a87030ffa0e7c7bf827d20c6147c612403f814a00fc6be80ed02c200fc3ec843f014a04f429a86bd010a0dcc3ed814e86e7029407681610a6a04f435e803f0fb21f6c36b414f88921b6c156818f089a109455f86810e8a0dcc01b814e8db740dc2ee46d7821a113421285c309fe1a9602691828d033984328c7030ca114d63ed8535027a03b40b0844d0fb210fc21280a5187a259c00990910f0e1bec38184748a6b1f6c0768161089209a403b85c3089a04f401f87d9087e10940528c3d021a13fc01d801310364b0209ec0ed02c200fc224843f014a0fcc2ee88430279147e673827725f2080c09989ec827b00fc2ee81610fb203b4224844d084a029409e815d04d206145c087fd0e0616b423ac27721de2a0c4ff8a31149203fc99642778a3e28ba09ec077133e059a01fc0a502c21094076844d087e1f6401f861b0c3249ac3c3808710364a8201fc7d30c2a03b405281610fb2113430d8619084a04f423a853506ee1a942c384b3007e1e1c36d89af00fd00fe212844d0d4a161c2598377089210fc340807715ce1ff495082cf05a6244401f808704ee26ba352d0671a72336435287fc8d0310fc22684250b0212cc1bb86808d4b1c0c8774681968a1a04881906d17b62c2a340cb4503b2021c14e92a10e021c0c2ec818d073e1a040f98bc120c6309428f90ef15fd1a0633d8343145d14d630a816108ea029409e80ed089a1f6421280f30e0634e48778cd888eb03b4052843f0fb2186c30c86150b8609a457387f701e6205c27f92a100750fbe74986bd0021053e5a28acb12ca27945548ab514a22a2c5028a3907de393c0a74373951628146038a3885d32afc5c38ab483ab0ddc13c416182c202940768ae516ce176c2ee84d7139e0754740929121723c6c2c580770182089417482bb010a1f641088297021a122c728917503e212fc11382671fea4d0c88e8745256e34e2174c16310410896045845d02cd07561928161844a075430a80a501da1f640b08e81252242e42c5929709be135c4e78b7900ee21e430d8619014a03b43e986d7137e0a4e043829313450b66039807118ea1d0c26f92d484c71b2c85e41618c2a08942c580c101da160c2e18160844b075430d8619187a02920eac615014a03b42c1858b0b8604f494b84d703a64a44573934283a703040b0cea10f76246209ec813094904be8988160814b03b405286090b7617747a58f830bb61ce409e8ced01e602342a585230c9a130c0c081d3025e161a09ec0a5269e03b2052c0ed014a113413183730892475491d813c814b098c05280ed06e62b5c3ed86a4814b03b41b98ad70676098c052848d0fa615bc2ee82bb1e36162c2ed90b91fba07540c780c1098e1f645b18adf12ea3a84495900516be11d433a86ef03e60a0c112824d22ea414c16c8fb4844b1bbc17481df05620894103935f096e1d6c44d89dd10dd11d64ba868112550dce1b980ed08ea11348ea447581da0dcc22682632476109405287d30bba161c2ed8fdd0cda16b425984b119da4b6c046807102ce005c3ec837722b6092c8ef851f22024254609909287631ac48444373814a0c9614880ec85b301cc269808502cd0a4673d8f3484c70294131829101da11343ec8b0d0bb617742c5816305b201d41d886f108ea30aa16cc1630f1a133c27e82d9042a1a2a16cd2790a6a021c488801d06e6197c3a386cb17da38c2132cb5b1731098e14880a504ca2cb439c80ed08923b0490e929513a20a5410882d91fce098c1924b2d852203b413284491d82109419d80a5091a1f4c2b785dd17323a0494a81d50e060b542af90530fb61f64060824d044a43bc4ba46f187d63cda132c2650e721f4c05282910fb203b456b85db0bba42e44e781630de201d41d889d123a23abc27182950422148c7f382d90dae098e13192c893a33d5c82446f18bba058c2ed89cf098e162c0768f1b2172472456b87d30f1a133c89d86d70de2004c11e820d1eae07c2378d2790a6a244425b801c84cb1f4c05282910fb203b456b8adf06760dec246856f0bba0ed45cc8f1b0b16176c0b181d50e064b5c16582d50182131c156839520a60fac12691d1044a25d449586f10cea076c103889b1142220c42f804b04ca2a1c6138a0284cb1d1c132828d0dd91bc65cc85db217213f47574291814a03b4148844d0de111d604780ed089a11d48448213052a45ba4cac6cb21111bc62ee8b0d02ba4002148c0a50bba057458680ed2002109490e9295052a1f6414891c90de24b24113904e8de3472456f90088523176c0768b0d0bba0574800921d19da1f6456f87db0a0e4a5414a8425052241941ca87fd07921c0c3399161155e2ac44a889d1132a0df62348aad19521d1c3f440a5814a0df430a86f101da3adc2e1844d1dd920864c0910319a641b2378c0ed089a2d8a1bec0a501da11342c580c11d6e170c30a8eeb0bc2131c41087d9165a2b1c59a8abf1596197c5a287470de22a2c5028a5106fa2c2a596c0a501da11342c58eb70b863bac2f08b8910422cb25c4c61b0c3203b477d80110522138a596c0ed089a162c75b85c31dd60fac155c2ab072d208689980a4827b4d0c2af873c814b) (ReplayFast.packedGroup 6 0x40c57b426999ee09a45398959133a2a8c5428aaf1572390c2b18f0f18d64a1c2368dd508d62f8c80881031f3a2bda134ccf722ee076411e895115022ab47878c6b04cf2e6c57c423d8e0a304c4cb8c3120e610bc0958a8314fe3f8c6468fb71cb614e45f188d108dd04ae65881fd0e0a41cc618899718260dec2b18f531e1e31ac45182251c8616dc5f181031106236c73c828d0e9604aa112c563182610bc6188aa1163e2cf44058fb715d6150a0ecc98514da29a45378a7118261d1c56241678e96336a0a7c6bf1e29025601f86150bde173c04a87d925ea0f748d78455014a0e8419580ed029e0d145e98c770a8203042bb85730c6e126c84781bd00862a0c4ff8e4918d5053e52f865f1c4104f65318bd1156104ae376881f1b41025630a85ef007e1f6440986a70ff61fdc1cf83b90e062d6c8828adf132202548d7935f08aa3a7464580ed114619ca076ca6914ea29546c28a70814b2a845368a5b216e29fa01fc0ed007e0294304882b20f902960528ae5025604f401f876f17c20892095c13d007e02943b7845d011603b48db87d316ce17748ee812b1d020aec2c3814f02b6061423a80868257029422e808b027a17748ee80ed025605862d68586825703b40b0803f025604f42ee80a516ce1dbc3ec845d089a109404591dd236e0a4c2c3814f02b6021c13b8e6d0e0643bc55f4161814a117404582bb027b186c30c803f025626fc052845d027a1f4c076803f05b246dc3b7812b10260c9407592910b0e12ac67d9264829f357c03b831b1b7504f6133803f01da1f4c16c80a5236e1dbc0a7832504d200fc052876f01da46dc3e982d9029e0c940958167078204f421f844d0c3618540ec837702c21f640438e6d0e0634e466c8657201233ec18e823d095e09fa192cd5f00ee0c6c3e041d38f6e0bcc37d414f8c3603b401f80a5027a10fc14981d90256059c1e081d31032113430a87d305b21dbc19287d9029d0c96076803f014a46dc6af9254852740341349249010d074e8db87b7063639b403b808704d207640b041678c36186401f80a5025630f20a7c3770782255c060818d0bb21c0417d814f22f105860ad8ed4827b058409e861503a6162a0b0ce7b01d904f630d86190bde1f4c076803f05b2029422e8c4107de3bec4c08e67008212fc26085310b862fbc83640a582c204f43e980ed007e0b642ed85dd1d020294149923b0b0e12cc3ec923b19da02340768449089a00fc3e9816706f20d444d28ec482cf33b4047808d02ce056c8f8820d13a5059e03b8167042e0c7c00b90b2852705840768e81027a02943ed803f0256112490e92951d8208444eb8354814b05842c580c101da3c6c74080a4834f3d5c4e8831d26921e2c7604161827a17740a68161007e04ac6a2416182c204f401f812b034e4aa43be877b229906d658687db0229069e09e80ed02c2113421287d3007e04ac16c85db0bba33b429187d90a9a1f6c0da8eeb24864a5490e8295007e03b41ca82d7059e069a0dac5c30d4a130a0b0c325027b03b401f81610c32186c008813d0efa38fc0da8449226a42d4998815b00ee0c6c1498dba87bf09041b9c04d04f50b6635b806c836b00fc30c861b02c20044076813d089244d40ad8077063606d471f877d266212ac25888130f8d0a6e6d680be836b006401f812b02ca42d41f5839712e6138a0b0c61b0c3200fc09589bf036a058430c861b01da112421f8087073248ec3e991351d023b141ef89d284cf186430d803f044b04ac4df41b582c2162c0768ad70c2a00fc09589d682c3186c30c803f025626fc09e9135029a03b421f8087007e04ac0b08d45226a3bac01f877d01da186c30c812b22d605742eb83c70636069e6dd858682c304f489a80ed087e021c71f85c3266203b42e1803f0efa186c30c861502561f4c1f5916b02ba0a6c2eb83c71fd606d4079831b047a1f0c1ba84af2155053e13c8983060d04f630a858b018203b42c185c3014b00fc0958956807f00fc30480ed0bba16ec05280bb0b0d0296052803f0c12176c26b80ed1e963e0c2ee8b6715ca16ec9a78425027a069c3ec864f1022206c94d413da53a022c3c382d9044900fe0768161089a112401f8267014a04f40a7837305261d0a0a7c01712fa053a133c0ed02c2113409e87d9007e112421f80a50a3e099c3a28535010a1b6c14b8211257114d60b0803f027a14d407680a5087e112428f8d7d137d099e0b0803f027a14d405280ed087e112428f8d7d0fb226fc35e80850db61f6c0868071052e0844581834f06aa07c48ba858104ce13fa29ac0a501da10fc224851f1afa1134045845d0f0e021c950874305aa274c2ee451f81da1f4c9a18fb51d022b9c59780eb08eb0d541efc351041a0de209ec03f01da058422480a50c2a186430d813d01c600443c3900d1b5a02fc2ec815b00ee371c149c2d705aa32220a7c0e301da4d0c7da900d03b243c4573413d8c36186401f80a5027a26fc05280ed02c210fc224803f027a186c30c844d0fa61e1c04392a10e860b5c16a8ff50526411209ec8131a2500fe0b0842501da113409e814f0fb2029401f8449157e19441b9c3df0bb904f60a7803f002e03b40b0844d084a02943e985dd12fa23bc80687b901761f642c385ad096604f20a7c0a50c3200fc30d801108ba053c6a680ed201a00fa0a7c0a50c32)) (q (ReplayFast.packedGroup 6 0x289c19587d1248e0cac1d0834517d237344cb8393245622dc26041f9812a415430a8a8b007e025482a81d70fb201b42f781f9073229e42b18b611e1e31ac7a98cf722ee0b6c5638abf15522ad472d8c3108da04140838adb0b4e2bec38681fa8733186c30c895f161e0e6454441f98fb2025482a803f0bde1e5453c8b611e1e158c7a98cf7155231ac0eb848d05b62b1c51c8abf0cbe396c236846b0a3e04140838b1903f1147e235846d065e0cb42d38af72622070c47285e5214d142e618899700c62bec4758adb0a8a24f2260c1cb0921075e04a81d7223e185454584c103ae025488f86150fb2142a260c03f0c2a1f642f784c083af18543ec82db0bde147c5ea851f012a1f64036877d0c32209c682831d1d46075a28fc09520aa18545458095007e41542f786150fb2130430a850b8bde1bf2260c941138229a453991a314e23b6c52a43758a9229e2136c6591899075e01f84c10a1618545a2837503ae09b428f8a2f23a627f228fc65918a643cc51441d780a6185401f85cf0c36186485581d70302061c03990d70bc2343c6c8450b9496291c51e8af30cb22cca260ca3f14de32ac51344559cc6337a052c315143d02563e986150fb2025401f85ef08aa02945418945138a26245348a7f150a2a1c7f18af9191a089c1428a8b0db2206440b84b994ae2a0c542865f13d6086c3658d650ffa1c0c0ec42859cb6150470b8f0b08c60a12259c5670aca38ac747884711a612cc23785390c624b642f288668967150470b92d917c5121610d92eb06d6013424240a5812a115433587d9067600fc16d85ef014a29cc4ce89d915462ae42b1859b1e1e2f5c72d846d0965029622a866b0c2a1f6404a833b007e0b6c2f780a514ea27744d08aa5234a2aec32f8b3d0b363c3c5eb8e5b096711ac257c863020e041456d887d1196034c2be84eb0875029622a86150fb2025416d85ef095e158c5b0859b1e1e3d4c67b80a50cbe2a8408384b307f5029630a87d9095e00fc2f78cf716c2115404a82db014a3c3c2b1859b16c20f04259c48d0ac60cec55092eb1cb612c429c874b19b61e9450c830904361b2c1b589b28963158c2cd8105020e218c7a98f0f15b621cc43e88d501a611c4789857c814b158c7a98f0f0b36029408383c107f7396c52f8e1708c20aec38483fa895f1f6401f85ef14e21d1c7a384ab88da11ac4e0894115f20a4c4e0894108eb15ac3e78d35229d115630a87d9007e17bc67b8455150625145348a7f150a2a1c7f18a8122c24a7c72d8c8d1f6e393c382842f0a721e8423783132229115601f85ef0fb233dc8bb809506760b6c1f7856316c23c3c6358f5308aa2b0c5518ab9155e396c59e8dd5046b11ac0838105046a169c38881fb83f619d222ac7d9007e185404a917708aa2b2c23a8487989e293222ac7d9007e17bc04a833b07de31ac7878b610ac633dc8bb8455155a0f0659e83c088ab1f6401f85ef012a0cec1f78c6b16c2158c67b9177182610bc22a8c1d0833106452444558fb245dc04a845508eb0ed440987fa88ab2afc20ccb3d13c10fbe5368a7314ea29c453787051962304c3a38af9157a319c3d090fb119e0c4c24343dd99ee45dc74e899108aa2e3c07685631e1e31ac59e917b078311ac4f0432586620f2c6a387d106c2303449390fb1ffd0aee2a0846117920a16708863684ef196460e426788d611b42b18fab046e300446485a7264a39ba04ac7d9012a2b0c51a8abb065209da0fcc1f90b4e2b6c142826684ef185432f803f234a1f420fcc46d1cb6300408285a715b607a40fc82679c6e2bec8178630812b00fc2f78615012a12343ec808104ee0aec1338a83128a27144c48a7f150a2904514865f06560e8484783450ace159454585731e424c0c31886cb0a7e3ad4154426784ee1f6401f86150576158c97385ef16c23c3c6358f5319ee099c51989df14621fa48d4846d1631099e7218267157231f452542678bde31ac133856314920e841958ddf068a106433380c9108e223c76483cb1b0d0aee5368a69144e12e451f4277807e18543ec85ef19ee09dc5138a33126a277c5188a290fd23d1c8d4846d207d09de01f85ef0c2a33dc3ec82db04ee29cc4ac899d15462a1455c8f0f18d60aec3e6869506c2300408284a885771854542803f146e29ca13bc03f0bde185404a848d0fb2020413b82bb151509de01f86150fb217bc04a848d010209dc2f78c6b1e1e2d8467b8267157e0aee409905684ef00fc2f78cf70c2a25044c28a6d14d229c43a38af9191a11b453c87e904ee0a4e58c859a84ef1d1c3f487cf04ee0eb4790834484ef1d1c13b87a10f3e12dc189853f18a909de38187070e121ff45f1839f001e30ca0ecc7a10dd20c242d2408185b609a404083dd1499020667b91770102289c5198979126a28b44ef8f89144628c45178a291ff21a6c72787e91cb60c4c87d8ddc810333dc8bb808114e625644ce8aa3150a2abc55c8a4b0682390c1d0832b0a160d12040ccf722ee076413b8a810102291a13bccb1182609dc4c48a4111460cac70f42778ac63d4c63592e7267644a2134ccf722ee0b6c0818a751342257455291a5150e2b0c51a8ab11576390c6ea8b3d132e23d45f1410399ee45dc1348a27146625e449a8a2d13be3e245188a2f14523fe434d8e4f0fd23d1c72d846d18d60c4c76e90fb17c6) (ReplayFast.packedGroup 6 0x25419382ff213e1d140fd845d06f6158c3ec82db16c23d4c1db85cd0fd211444ee8aa5158628d42fa85f10cbe46a45d68e4310d21a6453188910b2e0c0c0a98ef908fa2872228c5631ea62d841f5909f08ba0b6c04a8e690bae2a8c51985f50be2390c51984511a660eac73b45d79cd21fa42b18f5316c219ac16d865f175a2cf42eb86818bea215456d88cf264a318c31492d91c6d175e5d6865f0fd228b497f87d106060cb41978a150012319c66d88eb0e0e150a2e6c2db13aa2ae45508abb146217d42f88e4307f6297c1818a1918ce336c3848e6287f73bfc2e643b78fb207ec2b18f5316c209a41f58095064e0bfc84f874508ba0b6c2cd859919ee0edc1fd8a33180234cc8fd43fb852646a21dbccf715422aec51883291802396c55c8b6105b60fec1818a191c1a398c66d4327a0ae0fac0478b0d13a20ee43fa83b71eae4a5472b868b010e07ac942820f064d09a60fd83eb08ba158c3ec803f05b645dc5b08f530bae1d1417f909f04d20f7459e86190c37158c4ec8aa315862abc51985f5266e2b6a30cd17716c2158c7a983dd0d361fa45d58699167a18642fa868113ba2ac451a88731266186a340c5f50ac63d4c734807d15b621cc4508e690b2e1fa42b18f5316c2467c69989330ca2099c517465199624cdc72e82068c3345dc5528225153d0f764ea8ab9155a30c41ee45d78ac63d4c5b0845d22ee0fac16d8095007e2c344e8839f20ca0ed41dc83b70bba3d5c2728e57029a4c5c04381db04d20f7459e85d70bea114430c8ab1146a0ca430dce43256511462288a328c330b6c6468af90b2e169c1138ef9060e0c247fc45d788a228b21eecab915422ab451885f50be2265c7218afc84d3163c1ee848d04d107ee04a8b59007e175c3ec8095021a29b40fd85f10c32186c01f8a3f257e4c4c70c8a268c3700fc53a8a3f14e226144e0894114e61d1c2c8c7e91a3d0a2e3a38c8d0fd216445ff87d105162ba230cc03f0fb2175c51f8095021a29b40fd85f113820b6c4c285f510e6216c53889410b1e023c53792ef079625fc0998d1f1a92011c2058c3b0916295402685db0c2b273c89045d785b600fc3ec8a71012a11741f591a30bae12ac01f845d14e60fac2eb8a750e8e361452a869b007e2e14181c6cb060512ae5388a7314ea1d1c5368985138229bc1f78705158a43ba0fdc4ab0fb200fc538858f05b60f0401f8827223e26f40fd44ab8fb200fc538809507d6175c53a845d14e61d1c7a383eb0bae12ac53a429388d611b423a82928baf1df441388228b9f158c6ea8535a05a142a254c5f10bea158c5b08f53205a45644348adb10de22440a884a9066237241c0813308562f8a1c0c3a308020abc1c0442b90d2220403085e50af610ac06981dd17d1142e8ac8edd15f60e8c20044a9949a291c6ea8e9b15f639743888674846b0e8c57d40958c36186404a89bf012a186430d87d900fe260401f86190c3634dc30a910300263bec00888ed118e00c42f78235003a31ac787846d08d600fc69b911f1d9a0ca48a78107020a0f4c2548c4c846b3bec30d86190022004c01f8d3711da231c30a91030bde31ac0828f0f08da11ac0838b1715f2247c0188e5b1a3e354411a8b7f0e42415c3fe9065102e369a11ac10508da11ac0838b170ac6195c6ea82350ea64382257cf0f08d6158c59e8c6b046a12ba15dc5630fa2198c78789c318d5025601f85ef0c2a025422e87d9057629e45458a51157e152401c846d08d62d8467b8d1e878329a41e08a74857702544de850b0fb20aea291c721245a4c4a15dc523007e17bc30a82db012a117467b851f057625745438abb079611b44b142bb807200fc2f7861505b6025422e8cf70a3e1e1c15d8a83128a29fc72d83cb066225fc6e4836325f208dc34a8697050a12c451482f515023acc38185348963295c19889450742322c1a28d532606029c62486cb15010aee01c803f0bde185416d809508ba33dc28f8b610ae631f42f78e5b18d62d842b180390f0e117416d83cb0662372408281070b4a28c417a8aad1d66375438182bb096214e428b879e8b4b00e41d08c0b1e0e003c4548e768ae700e463e8aa08a4700fc2f7861505b6025422e8cf70a3e2f0c7878a83128a262453f83cb066225fc6e483631cb608dc2918a2905ea2a0432b8699218614d659890ef181a13ac883452386620f2c1d08c8b068a354c60580a71cee20fc3a886988a3f466c49c8a49148216642cd8105020e169c33183331899142e04a845d0c2a00fc3ec82db0bde29a453a8a71078328fc1ccc985138225041e583311b920d8c11b8105020e169c7a385990ea215a468f4375807e29e2154c45b06e907e65b08563157e197c0ebc3c1157d02563e980950c2a1f6403681d703f20e64545803f14d22904541911f14522d141d083cb17a62c244fb82a9009a2fa4835831d1b5d0e663ec8615007e07e41cc91da89832b1c32f8b7c83372dcc3e7856b18660a2c0cd43998fb200fc0fc809505b617bc413911f03f6158c1cc895913b22ae45258a3318d60f2c0829276873300fc2f780950fb207e4413911f03f6158c0eb848d0f2a33dc1c9865f07323a8c787846b08da158c7a98b6105b6130468f8a228983396c32f8ddf0a16291a1ccca2d1bbe29121c9ca3114920cac751926083f71e544a0898514da29cc8d18a71147e)))) (q (q (ReplayFast.packedGroup 6 0x4ac7a2406b9cbe158c5bf807f1d9a07ec4cb87471c8601aa255c79514e229bc255874725e1059e0b38a6c87ef40b45b091590cb232c46098c31189a30341fb45cda2b20cac1d08d5318e23e646ef834501520c34332866715b915ce4378af7020a251a172c3a117d23c1c1728382896317c4787445186620f2c2b18d570bd2114222eccb1181a1c148398c3122b2158c816806b15f61d342f48ada86bf29fc6298a4480d71c147db806b0f4100e601c8035005e2622193c435166615f40f980c119f10c6621a857c834f33e41a780c106d6334c4fa409b956228d432c8a36806700cc31c8bdf0a82398c52b8e43144902063e983270fb602540d38b5908ba02043c3803f0fb2043404d8a6914fe2a1c5208a8115060f2c198836306c20d7c2588227161228442b983188b4b0f0c4e7861518d212ea2b9c81507e50c663c385db0632135c64b44b196ce021a1afc3cb06622c245088657131227144a282db0116023c84892a11cfe1c0c0b590ef0cea2f4421b8c0d09620d7c433451f8796291222ec7db034e020404a8a7f14821f64086845c8973323432f8989138a2514981832b1aa6190c23183fa88bb2a0c5428a87007e29a457c8227191a197c7f18989128a27ac1988d331a8e1f442b2884711be117428f8a290db2086c2a4830905f20bdc78584b88a9325144c48e8f11a6271413c827b06d6010c02889f7091a3a9462d84b28a3f0cc43e88565138a25149818463232511765438fe3150240147db85091015069e0d3832781021f6c54541a78fb6025419381a701021f645ac851f0a92117416d8945138a26245428a29150e197c7f183290d3227ac321823d15020c0c52b8541050a3bfc23192d91f363a541fd423d8cbe1c147ad8fb708ee08f43148e708ac30e7c1a245498fb629fa28fc7d901021f6c54141a7807e02043ed8a6881031f6401f8081034e29e455f85630b1e0b6c4f28965134e2aa45288331079604cc67f836303f640b411b81050b4e15242f8886f10d210ac4488be306833b241c041f98be219843318865020a329c01786910d01069e3ec8081012a11741a081f900da069c20cc08f0bba176c0ae83dd99da43720d3c45d158e11748bb8abf0ac62cf49af8b6107d602543be808b036a1e5458682db13ca2aa455a81fb10aa2b6c43788eb05fe28e41db8e370bb63cbc0d38a1e876f2ad461889e516c2158c2bc8c57086a030453285450c7206f40e481cb17c628147978a1f06d634ea17fcc31132e390c57d41f981021f6422e8341012a0fac17f866b05b620f44118745155207e4563435d8d020a4a0fccabf0fd2158c32f8bad167a1a6456585631ea62d84734868103f2166a17fd177157e059c1f5883d10461d1417f8395073e0b6c56387e90ac62cf47a98b6103f64c5c43989331bed059e0b38aa4868302041ba42699656086403b422586ba1a7a0fdc5f52071020604a8b590101059e8bb8a9f15463d6c11240978ac63d4c5b0917713aa2ae45568a3107ba3d6c09540818b1e1f6404a8269021a020404d8097149a2b0c55d865f007e313a04dc08b011e1e1c3908d63258239cc2b085dc812f1f640fd82690102025c04a810d0136059c8ec83b703e60d0410d9092876f023c04a87690d11059e2c787d903f6158c7a98b610cd60b6c4dc92f51496123432f8747167a1fa434084190b35026e5248ab9133227544aa856305b602661e5833119fe0d8c3e88105020e19943338865114e2b6c11d853902cd025e04a810d148a025c95f93131c3228b204bcaa1154a29144e6894d154615cc646408183f61f64134856305b620045b08f53051602044ee8abb149a0cc467f84a905261662040c2690102026c04c8e6913721e9c1e590c281030b6c01f87d903f609a404a810d0102200414586e1012e11f42b18f5316c20edc2fa85f110aa21cc47184a9095d04fe01f85db139e0f0c26f84d709163ed430a84bb0ba204dc09f8350895317c41e58d1f000a12a2257cb610ac6163c52386571baa35cc6a384a3866624cc2d3842f129d0ede16d803f0b1e1f640fd85631ea62d841db447d8ac63d4c4ea8a49155a37541e58331026633fc1b189ff044e041c08284a90b32114429c84610a2e336c3d28a5f14320c24026836b04fd11465b0853515b50a2e2b18f5316c22a844e68a45153e15cc32b8599005e2cf46f2409796c2091c145845108fa025c4da8091137111f62f885f5168a158c7a98b610b1e2b6c6b984a308fa28ba251ce5917d2397473b823719fd11462b18f530b1e33dc1dbc59918fa147a145c5631ea62d844e68a45153e28b42b986571cb20f2c34c81c70f323e62123cb450ac627545508a4914620f2c67f8c011cb2091c25485a50b31020601f858f0fb209a48bb84870fb245dc01f81fb0ac609a47a982db076e2cf414589d91546292c5578dd524d2020422885f515b62d8423ec3cb0b9d114619d89d90ac63d4c5b082db1cb612ba040c5630b1e45dc59e8f5316c20b6c30d8080851707ec2b1803f0fb209a48bb83b7167a3d4c5b082db191a1d1c734845108fa0cec2e685f500fa215445088e30516291c2518705091117363a38e69191a2be45b0829288fb163c3a38e691b0a158c8bb8b3d1ea62d8416d80810bea215456d88e30516291c99b8a2288a315cc52243b78ac6311c5244327876a2742134c26907d6) (q (ReplayFast.packedGroup 6 0x7e2112c03315ca06d404a8033159e07e604089be836b025401984a5219220546ae419b90ce2f8c4238573020a3e4a0b3caf7108e2f8c4478287074e05441c44033807e00cc3ec91db00662a2c01981670fb22b2c036837503362b2c5638abf0ac62aa40fd809713ca00e45b080950eba2b6c7ae8685084a15e471b82ad2529066e01c8b61157e158c04a89e515522b1c55a809703f61d7456d886f05fe28e40cd808d11ca2b1c4f281b5076e38dc2ee85db055a069e0ae8d808337020404a8e5f137d059e0198a8b007e00cc3ec8a79157e00e45638103155103b6206857c81330b1c152407984360dac1a740338fb200fc019807914e625644ce89d915462a145618ab90ac6447c51983291c86025c82a8a4b1dae33fc9968aaf0472379a03cc0330fb200fc03c8945138a26245348a871506447c32f8a290652190c82a8a411dae0f2c67f8ddf1502302c11b8c3117cd01e601987d9013201e4076865f007e121c88f8b45189903b62b18abb104e447c1c940998fb200cc076807901321d7482a856303f62d8432f89dd23ae0cd419985a7044a1672076d05515750266552911f01d901e601f8941130a29b453891a314ea447c513832920aa28fc1e58dc912fe377c1d08ecf18163e6411c8317033622da019c7d9007e00cc5398959133a27645518a851572158c0fd809700f2292c19883cb0b2204cc6e48d1f1aae40b422880050855025e23684b080f300fc5398ab9154601e469987e9012e08e41e985fe812f158c0fd8ab913b226744ac8adb10e622b44328933012e351c15d866b03f101e6551803f14e6158c0fd8ab913b226744ac87950ea62b6c439887d115a01e44ef809702ce0f240d386970d2635a42ce40978ac62ae44ec899d12b245dc55787d11a8e375425140798ac60ca499b8c4d03f20aea019c7950fb200fc04a8033021a01e44a2898914d229fc5208fe3150612e419883cb0cbe28a458489eb1bee15946998c8d15f230fc74782271502234c10d854906123c2c3d2853908dd01e603c8039012e0264081c7471cd2158c32f8b3d0fd22be46c28b6103f608e458c8adb18d62274340870519624cdc244409996c200e42b189d5149202641e5833103f6372403d874d061a2f7c116902d0b9a49843d2862d14320fec518848514bd025e550865f06bd01e64a089c1130a29b45388a3f0e8e164403d85f1073100ce3ca87d9007e020404a8033128a27144c48a6914fe3f8c541865f17da28446468af9044e08e403580970a0e01e451483b50206086c67c834f01820dac4fb81cb024203ec56d8fc31c6e15ea081cc8d0f2a2a048b0870519623d6c217848908de031e46b88a080f31e547f18a8314fe00fc534806b1a66197c5f68a11131227144a28081012a0ca4321823d1cee01e454040979cbe440a03cc03f14d226244e28945031e0f545fd910317e20c2407d81a113ee0a1452b86cb06e62c341078ae280d70c4c38487a0806700cc3ec803f00f2031c01c803f1766031c081856300d61d1c32f8bad167a025a035c03f1766031c081856306760dec040809513aa01ac0fd850704ca099c816812b0e0e1c244628edd0801099e1da83c904ce2d940b581c92056059473a821b22cd09962b181fb13aa00fc5d983b506760dec3a68adb10e621f4461885b1696059c1e4902d034e09946fd90a9075e0b048858df30091099650c823b04360ccc1a78b0b06d627fa0d3d02d0ac607ec1b08367066a24cc07f80d30af615f42f28f1321863b7431487a682cf2d940ae82648207158c1da87951542273458f920b25ee197c3f48b3d1a8e086c58b8cf9069e03041b5893713f5031e1da8a6d14e22be45c2821b034d01e6019833b0f2a1f6401f83ef007200fc19d879507de031c2838b610f2a059c03c8d85012f1d1c7348af90fd232342b181fb233e34cc11c829315b6025c340407996c2158c3ca816722ee0ed44ea8aad03f632c403c81f307920f4c67c8b6515b603040c181650af6459c71b82011431031e01f8b610ac61e540b39177010202540358e5f0e8e323457c8b3d16fe39a41498bed1a6608e403c8ec3012f2274328406b9cbe01fa019c7d9012a01ac04b80ed00722d8433580810206141c0198e69018e0c0c5188d85191a1fa457c823906b90c0e283902d1cd22d842b181fb065241ac1fd812b18161c1c57d8edd00c62b6c3d284070a3a233c119862d258e3c4c99240c79cd22d842b181fb04ce179c99d8c571462031c3f48b1715f1099e7348b610ac607ec1e98adb02561c1c6f7412b9cd22d843d0879f205e3b72019c09501021f64035866b012e00e407681030a0e2d843ca87470e9a277c4ea83291802390c56d812b06062864019826714bd00ce7218c0116c22f240198edd17e2385c2cb8f588607383422a42678d962c342ee86c102ba2d6a019c48d00662f22095c6e3189900ce18983fd1c6e00ca081cb610ac6397c0098011002a01fc76688ed065236143a3865f191a1fa457c8b3d0472099a076caa10a5e28b204bc795007e29c48cf80ed0606283a035c03f0fb212ac01f80390f2a059c5d98081012a01ac283812b012e39a40818aad08d228bc6c28c8d0fd22be41e982679632099a081c7950e0a3d6c3d0830d0c32040a04bc2ef0e8e025a095d17722b20df403cd159205a0dec6588f5b1862117460680790bea) (ReplayFast.packedGroup 6 0x485416d83291802190c11e87070e12018c82c8afb119e318c56d8f1308c210ea11ec033135608f404a812a847b17bc2cc845b0b3603d4019910f05b627a44d589690d1e1d142f48adb10e622bc46a823d14ce11c4358840b0d56090c209423d847a318c2be85eb018240bc0a18043093508f624784311dba1e9a0e3c6670cca15cc423889310e607343a5809521d208f209fc033226220ec31e9117251a113c89a922102ba3eca01fc5ef00664b442f7803300da00cc2f7803f027e181414381c70bde00cc14585ef1c9600cc53d89ab1f7a294c1fb8a8c850f2adc62f8aae838f17bc0198287007e04fc30586070c0a189c2f78033038e099e5da8ac8838f17bc62f85ef006629ec4b489ab13d247141328e89151a109465881f324b648540e38a3b19f20ed45cc80db1f5e252c2ec8422838f1c1432c8329038d04fe09f80330bde0a1c01985ef04ce0cec14585ef1c961c1432c80330bde29ec4d589e9155647145298437085e32c472d832484cf0a2c13382868517392c56442678e0a304c1338e4b222628ea142c1c3174a2fea09fc033107617bc3fb87030ff60ed441d87fb073e04fc133c28514e626744ec8aaf1466099c6454285850a0a1e55b89c710090a1632c867518be33dc53d89ab1476099e45190c084cb29ec8a08ab6807f17bc019803f0466091e0368aca846700cc9468f710c7a20ea01fc5ef00664b4401f85ef006601b41198b3721f21fec2c1858b20ca16fc58d8ef4846717bc0199117084a04fe5da91c4807f00cc41d803f15962cdc87c87fb146a0e7c7a6403f8bde00cc01f806d95a6317c563403f806620ec0978b3721f2327c3fd85830b161c0c1cf906501822c6c77985e1216a0e4477585b11b2e11fc6ca803f03e607c411f8a0d071e3e5450b87490cb23e2c510403f80da00fc6228e0880db322c517403f86923a9a019c7d300da00cc3048d7d007d043638f8d8b0f8100fe019860900da1f6401f813f048e043411987db0c4e20045658a7913ca269c55f8a51151645e42b1833116ce30642458ab50266307c83b8657140a041c11c8b3d1aea18049444233846601b211ec23d17c6066c19a8af684671f6c09f824700661f6401f8232848f04fc6e04245802a463a11ed02f044a1e7a119c62710022afc5458a7913ca25944d38a510ac60f2c198902d20ee0d8c11c8237020e04142d38f0f0c0217a41c387e9047a089627984f518c507ee3598fac83f306440b68f1883df14c466f41d993e24d1c51141a7802a0044009891e812b0e1c685879e80db1f6c09f803f0fb2476c04a81ef027e1f64019860903b201b40fc89bf0a9e1dec3e387bf05a2176c0d385dc83f300cc3048e5e83b31f640ec41ef806620ac41487d90fb607665658ac7157e1d1c32f89a712ca2794545869908da07642c88a5083b32b2c5638abf0e8e197c01f806b151629e434c89a712ca0dec0ebc65f0d3611ac23685630fa224cc45888df26f9071e32181c6836b0c541168f19080d02563ec8095027e2afc01f87db098104fe6f68032812b0254019860907d61f6441187db0efa06d48d080330fb22a2c3be89a7007e29e43a286270d4e04fc0198609161a33840439279088226520dac8e7006502563ed87d9007e00cc41491db1022025209fcb6122ee158c4f28ac7157e2b2c55a8b5305d23d6c3f48b3d1862075c2a188e511d224cc7d54095806620ac41487d907d618245638abf159646843538af9044e02543658418812b2afc5638acb0e8e197c8e481d88103158c7d08e431baa025c0fd8afc80671f4c01940398e5e1f0a019c7db007e00cc0da8a8b14f21f6455f8aa914a2158c5b08039012e07ec19883cb19fe45648168363047208dc56d8105111a0d04746407b83de0912019c095006635f403d81b5148200cc04a80810fb2043417a93131c3228a2040c07b1502025401981b514fe0204881803f137a2a1c3ec8a83021a2904198818f14d226244e28945079633fc68c8b67091604fc52b85a50bb504fe4f3843508c61a5c7e1920d05bd01ee0198095036a00fc09f877f021a01ec39093131f723dea03dc033012a26f409f877f007e06d41128039021a1d14370880116c207e413383310ac607ec1e58cff22b240b41438abb155a3754123807b04660a141324247957611f4123428596c204ac26587111c0d099e2b181fb1372292452380970fd243841428b17066a32a2112c03f0efe1d144a089c1130a28fc5388a6f1bc61a64236859083f3099c550413f900200fc0da8033012a1f644de85db021a137c245808103f2063c4be81db044a4d94263803904ca099c370813f050e0f2c8ac4287812e2d841428dc90b2208e434b84a91e1d04fe4de87d90bb6137c245810d007e29345239269147a04fc2d28af309590a161e583d315b621cc45684ae84cf291428f828b066208e41b0426596c227545508a4915760f2c556902d0ac63754228823d0cb610bc631841b0a3a119c76e423d86620d8c082884b033622440a88380844b131c4a089c114da29c451f83cb066237246a48363047204141e085a70be2164c8458661083610946fa8a6f0b4a10a452a41f997b6354469b80110026260403f83310ac60074463803111da40b40998cff06c6025c0fd8239020a16442158450836b00cc04a8225103a06d426e923f0e0106d611283ed036a))) (q (q (ReplayFast.packedGroup 6 0x19c0098015064601fc1eb801f0082069c5dd87450e921aac12286ad0d6e241c48d87dd22062dac47989811062444475c91eb086a25c2191c01f1c6214748878013002a004402088ed118e00c44f1823107ae08a41b3869d0f9a1f3c19a8bb50646201c34f85ef0b2e06843b2910315b621a42d488651112117c2068109123616b42d98971130215e47a1830f1c6d0c8e5c987630a2a1a82162c7cf0f962fb44018b08854708c434d87cd06ca0d840cf86610d423cfc48180ff020a169c57b8f4f1359047616883228077041411e401f8a9226fc01d89810a1220041eb82a300fe07940d38ccd048a1c6c1628745139620c400f87ff0f820e7c08e42c5802a004c0088ae1208223fa151c80107ea0f5c00a801300220a8c00e82c50d7e1acc48d859b0a6a3d440d34535802a004c008880107ea0f5c47688c700621f74881902111e617343ab85cf160e24c42f785fd11fe1ee456d8df912e2165c7ac85348b9f1c9c6d345cd802a004c0088ae118fe23fc2d2c5ef096243222cdc80107ea1a8c162c80100260054008804100ce1aac3a2878f15c231fc47f85ef1aba432447942a380260054008804100ce1ae466086aa80772ed45dd89bf0e8a142440080150026004401d80670be6440c47987dd003e0fd403f8bfd0e9e069c122871b0df21bec26b89310546020c162827a8b23155c36884c28a3f1ae44a945098faa005400980110a3e26044b3882f0b4a3b342c885091762166a2d2c51f1302169441789be8b4b1694194851d221e0f5c71887d5161201fa2d2c33b0026004400a803b13c61f542c885a520da0dc48d589bf001623ca2d2c51d221e0f5c3eb90ed2205166e0098011002a14244798cd512cd164628f89810b7a14222b9c99f2191147e3eb91030026004400a851f003a1f5403f851d1a1a443a2a4c51d221d14be07f8e988a3f14bc00a80130022259c416851e8a5f1f54284451f9d72272a260c5c70981147601989ca8a1309ac4e544c18d9a3f3225cd05f05ae321a259c6b10d5512c603882991cfd12be3928cbe895b15a479244ab95521f5c93944a9820a2c64350869f0ea638f2251c5bf1d6112865bb80eb1fd1123e8019076891703342bd44898f9e0d12243c0eb20fd12168508dc50c9511fe4e4803313d111f6910919888db16f42c34235874a08d2234c9fb02662912233cbb71481118e6a18f5488bb29fc2b18a6c88ab3a2401983f688a30e6c1ca81b10c8d10c61e4839508570f5c7de44199b9248cc1b344139b1a29f21feca65086a2ad21fdc0eb0b0d0fde17f8a6a87e741846e443ef811e0c821e0cf2d17e228d21dbc70f21bd0e9e560823121fd0e6622f846315b90e4e206846e856f2cc43d090fb056e093c883438f8cce1f421bec09d204d0dd60db832486bf29ec744857c86bb11e422084be868301dc5ad8d22864b18840198622860700cc00f42ff8ac629f217ac32f18350b9635886848517299c51087d50fae2b0490b8a8d02171f2c97d41038da64a0201fcacd0396189c56089ab021620ec490803f14f6033c0818a3b1a262b2201fd057094a00fa085c1cb0c4e03fc2c7810b0b82161c0608120850f294c2c783cb15b1099e1a88fe701d60b5403b42478c762a7211ec23b114e22ac432807d0ad217c42338598846709ac52141d78066290a0e3cef3002504fe418907c807f00fc0198ad315962b1c3a48ab5149e47244d3826f1f6e14248ae86e918be201c81e82e7094100fe01f83f30bba176c019883b03ae3cec2c185bf0b5604fc5318a03159a2b0c4ee89a112ba3cb454380ff100e2dbc68a8f551f221d8419a833315b904fe79d85830b7e162c06085ab006604fc56483d714022a144909021037e071a0ebc0330b764d3c2c38ced09f648ec0c1808d011e419464c90b0838f2a140198ac913b226744ac8a611e76160c2df8a011af603fc19a8333100e3e443ab8adc827f04fc73580330c4e25a44d589e9156e47143828425070e4d3c2c1858b14ce16fc2d580c10866281c5468921037e07143008edd0e9a1e8209fcc5f00664714212934f0b06162c53385bf0b5603045038a8d01fe303c6dc412f88963eca036c1951be100fe01f85ef00661aec0368033007e17bc8c4812f0bde4c9c30586070c0a189c0198ac112d226ac5648a8d2436197c8d886991e96071c53d837b00d6075a097c66b0bde00cc41d913120ae1b641458b4504ce1d1c6fb865f100a47dc53d8969135627a4555858f0d32396c69984b280db00fc2f780330d7601b48bb85ef006604bc3028287264e17bc0198ac112d227a454691b10d320a4c870412f825e17bc019813f0b1e4c9c8bb85ef00662b0453d896913d22b2455b8aab238a46c494f86991f6e10dc217853908de01ac72d9114827f4c9c5608a7b13562b245558103151904be019883b04662cdc09787fb21f241942c1858b163603042f0912f0b623baa01fc5ef00664b442f78033048e00fc11e813e85771424373413f827e19ac34785ef0066099c36c883b0c4e1814303860b1c96071e01985ef14f625a44d589e91f7a2b245298e89151a443c1988863189a0b6c8168363020a041c0e34267968a392c7de8a5314760b941b0423d807e04fc01990571076191431e86270c0a181c30586af007e17bc01982670cd617bc0198c5f14f625a44d589e91d122a348878a3b0b32) (ReplayFast.packedGroup 6 0x62c169834d077d1b061808cef24761f942c343018fae1b04180882f154600cc56481d9150a17cc36b46c18fae1b040ec8033159a0c04417917d0daf1f5499346bd8b06161c07386bc8d830c043f281d90066160c212913502ba1af43ea87bd0e0a43bc3d746bd889e2d6c83843018c76002c3fd85c520ca1cfc66a42498602092235dcea917751ad61eb84008d5f05bc52446a18f0a1e1c0084695946a1a5451741d98fa61a840ec801f153a0a2c3eb911114fa2dac54741d98d42076435a86cf14262a4c54e8ccf14551a860ec86b5105a3ae413546458ff642142c3428b87a2290a0ecc1d9184220b43fd8ceb213a3f5438d93550fa610ac3228eb90b0e17042de85c50d420a2a322cb450faa45dc3e987d7028a0fdc3e841d998421c6c4168fd50fa642749aa87330ff633ac35787d50fae051421581d90c8a1a8454e41d998421c6c4168fd50fa642749aa87330ff633ac35787d50fae05141cf83f703b11abe3ea85870b82162c3f685c500a2407c00d8dbc8d4b02fc04241d9968a076460e86a5121e19645008bd314e507660ec8a3e8d4b3aac51746a394a60cac51d46a18fa61f5c6e587d5101e2a543ac8a928d2b28947ad8a268d230a3445a88e10b411a06361895e8ccb00cc509435786d60d5a328c03310761b62323ca29145617cc0198a3a8c8b20bc93e462980362ca2311c3cb1485111622280768c4306e4192461fa0be0ef45ad8c868c37037c04246198e6e4b2a307cbcf1e09127624e91568baf183c2eb46158e3237f2308d0651dc9175e308801086a719ac37085d70d0a113c569858706a63b92304c5ff0d0a1a1c22784470432083c03b808501c2161a2ffc66b0dc2175e9b58ad281af049409380a701ad173e3b88773002113fe6748ef285eb22ec1a3892906920cbc1d68fee80ab033c38882f50afa2e743e7805485eb033c494867105ea0d240be8fee885b1d446ac879e850f195c32e823a820721942168afa813f1b440ea40418df61c0427e84e0807f1b4c0208a3b0b9e175c53d87d70b824dc4416809f0faa00fc0268e47011a13fc2c1403f8bae29ec2e086d30faa010451d9371105a1f5c54685cf1556281c54e803f050d027e04f80418da60db400f87d714a601043ea87f31582170422a8103156e195c60e40418fae20bc41685d714f61f542e08ac100822dd47da45d78ade091a2e7c82f0b8e4dc215bd2870e220ada0d8c39b072a06c41fa45cd8c3e00422d7c5bd21fa161c758859b81c202122b9c32918f11526150839a87c71d941f1880684c7113413144bb88f210fc25d43078022090c8488783060d14d63438685043a113c03b452f8c96344c3fb85010e7913e63598f40811341cc4a8408795222a546588a96810b02140448087002100ee29a8ad30eda1ae42a487c1063e1efc297868f0df213e403b87dd0075152629787dd0ae61c6c3b6868f00761c6c37d87fd0592152201dc03b0ffa01cc1de906508562b6201dc073151a2aac12689e9135625a42c88a3b18021ff41cf906514a60fcc863800d001e00ea2c8c0731f6a21022b9c52f106d157627c86f88a5f14bc4188ad28aab055c2f04549a2922a72297c6b90eda152418e852f0022153c29a87be8a5f152418f876d0d7215542ae851f0a5e14d437c45558e3a15543df455d8a920c7c35c876d15a61c6c37d86f90f7e1ffc04e84f920c9152635c876d0f8214d638d8ad28a5f33a4683405582fa01521b9c7790eee00420eac37303a9148e1988a408a3b03ac03b43659b3e164c6fc43238b9201342c842a583fa000c494834302f237a2133c8651d1e03b2122c6cb228d069e40282ef101101963cc840880831f4c00f858700ca02348ee804080cb1a3c2c380eb034e01d47f0855d00ca0d3c95782d5009e1fe43f190a080cb1a3c2c380eb034e01d42ae80650fd64282020c58701d6069c07180670082428c34787fd1fda1ca46e593272655069e03b827f0ff9019e21f8582803f2fcc412882f003e019c31d87d714fa2a3c54e8a6b0a5e27e2041c80d0e9e2a5a033cb9917e60ed40338b5b0e6a03ac1338cf90fe21a0c2c6406780ce2e6404181a717e62e6441682450e7a09fe2818582848b0fec57341a797e620b4491801f076a1fc43f785c1069e099c02881ed1d0e1c9c15282fb04fd020e5f980671732209441783b5213e0e6c0d8808306a2099c83784fd0a06176c2d78d9707e9020e1cd87f100ff160c2c385030f19019e5cc8bf3076a01d43f38266803f0ed43fd83b506de0d440728fdf0c76036c00f834f03da0b1c412806701160a945738b9880cf05a47b991508083022404380850a11007e1da801e806329ac62b8a7c803f420c84f401d94ba1c1453040159a7e29ba008c549137e200400980150022069c00e8b7f0e422eec3a286fb07ea23cc29185cf1262020a00ecbbb00260054008836512e2091448d832300fe069c03383d7003e38c4400804111da00c43a286ab0fba0fd435b9103003a40b43aa88f30b9e2c1c49885f30bfa23fc1f9813303690d9633581a7064601fc008806700260054400804106ca1d1435583f511e6173c58389310bde1ee21b2c1a7002a004c0088ae118fe23fc2f7857311e509162468cd70a12007c33581a7064601fc00880670026005440080410d560fd436f871b0df61be447984d71c5a24c466541a78022)) (q (ReplayFast.packedGroup 6 0x4ee2c4852b090a171c36688330fe6155c7e4864b0276073c0e88dc50982004420e8bc50e76115a2c4c8330aae171c36687f3090a3f5c09d86548a5712142e386cd10661fcc2ab852b0b1204d47eb452b90661b343eb87d5090a171c3f985570a56130409a90e28a573f2c047852b221112162ab88330d9a171c02787d50fae12123f3c0fd01f22b7221dc8cb08751f8e06d86a48f771eec54e46658cca28823ded1b115811eee1808ad28f7347cc55f47b78eda1bea2c2c42f0ced14962c28f730bba178429280108b0b058c58844879732121c5ad42798fc20ddc1bd87b700662fa42158c2907e607cc7cc822706124bf42c2830304f11ede1bd8b4507420d149968091023227e22d2ca2b14720b645188a09006628ec3db8cbb006628ec3db87450db22c245a285a517690b663dc8a0914561eec4f780ff006628ec3db87450db226d449a89791eaa08a41b387cd0f9e0cd411382ed16d234542ce8adb10de116c43286ab081a3e4451282d90d6228d451783150ce640cc1db47bb8fba28a23dcc7d5141228c411889ef0fa61f5c36c8b6d14511ede40087af8db2201a3c7cacb20962b1a3c5c75325e51e1621a8465196612543cb86728eff43b44fc477d93f2033c535461d906616f43f943db87b6425a079c0f32331173630e85cc80d30dcc03486aa8eef185c30980108ee330a40eb438f86660e3a392c3730f851bd62fe905a83532e4c3b181a88d6b018427a84ed020639349b9467f886a1f2c33b8bd1040608140fe8e2b10ae2f8c27a84ef0afe126c06780468cd3288c5a283448c770ca41f445e38ec62d3a2d1cc570af239c47f844678d0e087410a85ae846707ac10f41d78faa075c5298a51148608cc677882f148a1f5c233435383fa0d4c7ce45558da233ea29acd3d1ba512a628c82e310dd129e06086a489071c441d582051f5111d62fc80290c6510b60bc857e86fb0cbc064834686a71f2c3e7885885f322ac11d41039d3619d433981fd02050ade7e28534855316fc2c38eb101b90a7601a8aa68537041c25442859cb219a2139c061056d096e2b484748487195c21641d3806632420e3c2f903a505a63b68db0828b00cc0a240e380663782042c0e3010905660ac808482bf057c04240d981b2021206ec0dd0109036e06d808482cb059404240bb8176021200cc01902d1005e00b8168835b47cc08a880683031f6c8f9415b94262c24549411587ae2b4a089c3d7153903c66798aa881c3004c3908a9a80571d3c54940138066004c39080e100562142070c7210e3200ac01992cc81bf056c042401381be029401980130fbd037e05280331f8a1c8c39087190c0a48c42ee8181106a337205fc20f25b9004e39087190e4a00ac7e28723017e037c07084dd0dea1bcc07887dd0026090c00d8017006607c408a8215041e19fc91786ab2406158c22d8483055216742f785dd0f1a060407f81130b9219342538142822748cc4f7816f140d03c6070872519d1038605f80e12462071a070c29d195d037e05f8fc52462037c2aa80f10025037e39292311f8a4c647a580bf003633a437a86f30026090c06f858325223cd429486ab0cfe07c206fc68303e102fe0158fc5017e4c6406f808502b603842ee8fe90535037e26f844715a902fe392802b017e02145b384df04e617bc302837d0f06037c4c792210d55037e39082a8817f1c949188fc502b617742f086f30e421c64015872301be41d4019815b017e481a06fc15b0bba182c00880330c0a17bc08980bf81be02fc30586050bde096a089c2a90d560904709922f240610942b18c6b01ea3d8405f40a58e4a029400b85af0c7502967e28113014a1f5413580eb08d9044e39287230f1a11b431d40f1a12232ba052cfc50bba17bc3ea826b263211b401580330e3203c42de847d0faa499c1a9402ba17e17bc0158fc502ba00cc0d686050c16181c008829f0bc2137c3798f731a42454c1cf8069014a28ec5468285010a02fc07a811318d6438c53d428597ca4732052d0bf035a182c3038fc502ba00442f084df053e1bcc69080691ee60e7c8a986050e421c642f78acb04b602fc04291cd041e029435a425b951603d40898c6b21c629e20d6c02b0e421c6485f8fc502ba2b2c55481ad14f217847f686f5073a454c0dc85870b460c920d6c9e5134e00cc5698a3912ca17bc0b5825b215a06b41eb83ab18fe2e4471b828515b506b619486330c6201b40d6425b8bde27944d3803315a625940b583d70652322c856906b1722100c60581dd038639da015cfc502ba1c9412d86f50bc63f140ae87231d823dcc6b0802b0021096e496936e805700cc015872322da096a3b4c56316d11cfe2208f788e5f15c433942a385463ba461a81070f961f3476385e91aae21ca380c39f1dc11bf679d8d89203e1be2378c3290cae320a353c6f1154112d635386cf0c7616f441987f30c760dc41b684b48de33a5c55546df839218da353c7d50c760c0439c86a701e6466436f46a78c761a9c1b8836d096a1bb6180803309551b9e10582808d4f0c043ea863b0fae1b9c3f985c10d4d1b9e0198301107218ec8cc830123a91b8e180863b0dc647548cc46e38faa1b7e180803315a61b7c3eb91808dbf3b8c56546db86e61aaa36cc3d7147512d623684b523311b060398d1b26850c0631d830119de1b043f285828daf) (ReplayFast.packedGroup 6 0x29423e8eb1089e18542848467130e06da016c7d70faa05142de802d04e21b3c30e86e706da3e92016c7d70faa05142de9199005a4c7c0a480531e7100b63eb87d5028a46649188fcb0b7a013c2608fa51e760fec77985cf1b61004e3eb87d5028a004c2e08b750dda1f4c00f836f03b2388c01f820e80271bb418087d70faa0514009862f042604b4016830309ae01dc08580eb042a1b4c06f83750bb9042e3eb87d5028a0c040098213005a0c0c26b812d0c5e042c03b87d3043e1dc4864815d0c423212109c301002618bc3e98219043a0b1c10982d315ea17fc3b8430186020dbe3e984aa86031f5c3ea814503b20c0433687e50b063cec0e985e10e5201fa01fc3b9007d083e4cf80768217042c10c820f06ea176403b859b0d4906de27086fb0b9e11bc15384fe80a71f5402985ce829309c409d40538b96014c41987d703b21f4c3a281cf0292193c3ef85cb00a6073c00f85ef037206dc0d98143055610ac4074149839e20cc2e5836f24fe05243d681b70ca5147628e8e24854711fc01a846505451bbe23f803506622b846cf83e11bf2405c1f485191bb601f405980af116a1f4468e838b05663ab2308ca8b18ae29e2135c52307d105c61c1838b02e23b2201bc5bf105212e482f93070b064c7c7e383be806b09ac01b8035182909ae30889aa801709ac2de882f00151b9e419826b08da16f42ab8fc9030e3e8a22cc33308b1069e23f8c6b020a1da440481a706b63dba369c0df0d4905560aa8ee08d9b191c516415f85420a640af815509aa01da364c08b03611b1e54b81d91531088e4c182230df51a1e2c5844f1f6a0d52304c15900ed11fe8ac83d708fd171e38c87b686434c4c3908685244e13ec9a1410d8df61f0408682f30641145e56991e705d111be95d8f0284573cfc1158b830a2e11ba2e2c96b0c6516be0098beb0a570a641cd42f180260bc45c6424796ea01da01fc15d0a49007e00f86c7007e091a284c52b0d0d00fe54e803f0a122adc2d780a50f7516be00f803f0c5e14ae10782190b5d142601f91990b7a007c33584b51e7648c49988ef322be14242958a8c807f1f5412387bb0b8a007c01f8ab70d92182201fc7d7048e171c3dd85c5003e19ac569803f153a160c79d85db0bc24cc46cc815d164e1ce40b243718da60dc498f804d01ba1b9c03b466d894a33ba2e2c7d5048e1714366866d14751b3656987bb0fca344a363c03f15a519b65608a07155625a44f4856f0b822f2c533846501fe43fc6048f9126c61e743d94651a6321cea308c033131910462088e828bff05941cd45058eb62fb2207c91d00210c962248f7c8217042c31743039de60c942ed42f18d620c0a13cc27915a50ac60758b5a84f309e454e42898cba0cdc3e8427984f2103c529883b159a2aac4f48969135619446898b37156e2b2453d87050cb219d48e28289056237ac22a850505e2077457c85758fba2b02178c567085e25a44d5800911c60bc2282c53909cf1d2c7db42f1959219645668705207a1f746d442b1885e1c1432c8675066e0ce460b80090bce238c7f782b100d61bbc3a5903c851315d413b4279881e294c41d8ad1155628ec8fa86a307420a2453d834501820bc4336827885e3299c41d8aab081e28ec8fa86a3051229ec5298acd05e237fc55b86e107420d140608d5313d226ac2c58541084a12543fb870321de2f24438830d0a2e1daa178cac9081e2aac41d8a3b23ea1a8c1448a7b14a60e8456682f1156e304c1a284251e390bc68988a9c8513093452983a1159a25a44d58be9068a03242738ab705122b041788dff15921ef4847806b1c56324a178cab703ba2be46ff8ac88513294c1d08345019237fc564828905e207741f942f192d226ac2ff850485130c3400683cd0e9a0a2417845ff90ca3a3c79245058d1e0934453823b07e5139e5298e5917d22b344f489691356120c0fe85b7089617945f18ffd1bad112e2828d4e881f20ec20784a51591103e555883b081e415c55b440f959a103c5f98a3a881f0ca432c837b13d225a44d587d1081e02b47e0440f982619643e884110e0a19d40fe8205200e213c00488b5117e233c225840f075a190c0e4843908120c34778444b9e4e139c225440f8cb221ac43388b5108e103c137844b8dde1d34146417582ea05e4093414785a6062c03b410b841e086403b80df0bb9007e08581470d8e1eec2ff868715a6112c00f8d111539112e51085c7159a042c0a386c70f762b4c18a85ff0d0a112c51d86110d9a075a2ffc1470bfe1eea0a3c10b048e170455b87d5158228840a386f114751fb6060858c828f1f54962801f15a5042e5108147140e299c3eb87d502162b020a3c5c7028d14b61098076828f051c123852d147628842e287d71556299c5468acd0f7615043ea8ac1046211943788ab701c21fb46a5868a8fdb288418a81f304ad1fae2c3858301ce1ce657389168d9b10ac7cc45c783b22b4a2c4c8970399042e546810b0b11051e0a38ab70f764ddc56945899fb22a320a3c7bb14422b4c41781471a26075c6e68a3a8a5719ac533829f1a821d143c191ec89c31bec37f852709c111466da8790805700ac5dd400b801609aa00cc7390e8601c416a82cb05ae0d548bc839508a206c41cd91cf1316022c05d8b01003112168d681d682771b3441985570b1204ec03a85031e09))))) (q (q (q (ReplayFast.packedGroup 6 0xa446e592de85231ac45c6872b0fb2051c2268cb722720a42119c18b13b5051e3588eb70b863d2c2268689171a08cc3958197056e08540f687d9236a162c775814707350b662f782911b950ade3588b8d04661cec22692911c2508ce3ec86b11d6e17045c6823316b611342c580eb0b863d2c34481f305b220ec82b8b45162508ce358844d04660bc494882b68d533d2c22686b1171a0d74211851b26a50bc6358844d0d1208545c687a30b164374211808484671ac475b85c3009e11341d88689171a08cc709898700360bc43d187d485e31ac475b85c11e9611345c682f10d521aac23d80408d531e049a986a9097d0f7e026827b07be08fc00880dd02851fe62f4874d02891dee4148fe4871b0fb41f580110ef61c6c37d838d0ff108e611c83d306c120be1ea806d080518563cc8615032b10040ca8408905b0f5c5b78bb5099a209458482c502761f3419a88871ba2165c084482584620d9a410c02d1361207e4fc8a43266a0f8419890430c39207629d862d046a100a40dc3d720f62ed2409c3291f25203e03e88be901b40c46068b30901705bc46f46958d2a28ca3ffc0d3036e22023f9c31312ed1fc607b83a3074a172a3f3c7e703991fbe1e280188fcf03cc44c42fb8a86014c475407b85f601ea20fc41f0d091f96452814485f30324068867e83a7074c17c47e18eba09c22a6c18b05ae09fc03b44c388f6153426147d78eaa0512363cc650c39073e3e786c68287073c62181428fab31ec2c544a1894230e23e9c5ef0bbe372a3ddc8db00311ece031890b0e2d1eb604285868f3b142c0a24791a63e2b9a3c5cc430d491dfe5408a1121b22a123b8c8ad02890fbe7828d7907de1562346c44f0d190b3603e88bf062d00e60388039059a2caa01ec03d02851dae0968f628eb31b5c34547538d863aea3a1c40705720dba39cca2b213e290a37eca8b0b562aa2346c72d0d191bc64b489550eb22562376cec11ee51b9e55b90e115811b8e3a99186821f043c35246d38392070c5a080188d9f34cc1388b868d8f37442ce46b5820a11fe0b7813a88d32a4c5eb8a5888b311a453f401f83860422005c7d3003e002c3f0847f0d8e333422c467f82920062336c77f1455194e096801888ff002c54d44598faa002c5494035806a11620d3c035034d112e23f80350895193e01a847f0cfd18be01a847f0d69188601a847f0fcd187601a847f201d168e23f80350b45185601a847f0f15040e23f8035020512a623f8035095109ce23f827284cf00d4133423588fe08d202ac03508fe01521dbc47f076d0a9623f82a4873300d423f839885eb11fc01a82f48c0311fc01a876a853711fc01a829a8bff00d423f8fee847b00d423f823c82cf11fc01a816683f300d423f81f885bf11fc01a82de8bb311fc883425b88fe096a149c47f0525066e01a847f0335142e01a850a8b9700d423f8e8c8b7b00d423f8600836b11fc01a81b4810300d423f8080825700d409545b7806a30ca14ec47f053916be23f8e268b4f11fc8d34525806a11fc76e4509806a34b227fc47f006a228a260c47f20b111de23f803508ed12d623f80351a3d12ae01a847f2075121601a847f195111f601a8ffe88df11fc01a8ba688db11fc01a92c688cf11fc01a891288a300d47fe43c5806a11fc823437588fe00d4636437188fe3f0a1b7c47f11890db601a9078860700d423f8926860300d423f85b6855711fc01a892e817300d405c428588fe00d47d540a388fe028a138c47f0b4d092601a8e8e845f00d4715421f88fe38da10ec0351d35086623f80350509084e01a847f1ced076601a8e6283af00d423f8dda83a700d44274009806a00220dbc0351095060e01a886482df00d44234149806a2bda0a2c03508fe2b6a09dc03508fe21ca096c47f006a21ba085c03508fe2152079c03508fe21a203ec03508fe01f2052c47f10a5018e23f886a80a711fc031403f88fe219a016c47f15f5006623f8be2802711fc58b400b8fae1f540a287d3002611b48cc85bd003244d491d8163001601fc16b82d505960e540168eb122e602ea016d199003e12d4124926d178e4872005c7d70faa05140099199003244d42de846d00161f4c079803f096a00b409d8f3b267900fe0c18eb121fa0a9c05d402d8dc600663ea801300161f4c00f8019014a28e4016805319a2075a016c03f002600b43ea87d7246205142de919900161f4c281874305ae042c3c886f3060a08bc998410b802600b43ea800b007e1f5c0a291990a061d0c16882d70fa60064052846d0b7a007c37e8d8906e23bac2ee85250bde499a052c7d70faa05142de919907f60db405285031c3a3fd2052c36d0fae1f540a285bd07f600b4918846d00161f4c09681d3010a135c10690a31fce11441e24019807e004c01687d50fae48c40a285bd233211b400587d3014a0fec00c812d03a6021426b80770422114473040198fa61f542818018814b00fc009802d0faa1f5c9188145233211b400587d3003e28e40b781d720d2004414f915300a6140c03b82d70b5e08bc580830518e9014e3ea87d7246205148348011053e00b4236800b0fa604b40e9910d210e1bec26b82ab028e114405d403f802600b43ea87d7246205148cc846d0fa6007c052847d089e14243178467130e051c37d8791210e1212016c7d70faa05142de9199005a) (q (ReplayFast.packedGroup 6 0x300c0b7411987960e841948643265a34041a2800f070a03240cc81510fa2223c2b2816e81072a6c0418a2b14d6046454e905f10520e7c04f8a4321f23d32041ca6b02322a740418a59006e126454b815b1536321c25c88290ef614bc54a85ab14fa3614242415b82322a7430f8a9a827f3b04227868b069a162a08cc94907ae02f454d8f51152a0464515813f15ce3b845cc9343073e290c2728403080234741988b6f07d205b4292413f823228ac05e813f1522020c52c8a6b129205ac0758fe914fa056c5218bb5066237e41b28597020a1f4429e865b0539056e05e813f15222a6c5358119145603ac7f48a7d07ae3d4454a807326861c0c041815519f227e40f990a482330f5c05e813f15223d4454a8a6b15361e5404180370c4e252404f848317e2290c07a81191dc2055420985ab199a3fa42d48a93090243da0aac0730b7e039c2c687eb08a504665f88329073e41942018345105e139408c8173104104fe05e83d714d604fc515809f0652290c7a88a9b152a1c84772839f20ca0d0c2278b14827f02f41eb8a6b0c4e2a6c9838f51152a1c845cc828a817b2a5c54d90411486027c0ad408394d600dc0418a93017a04fc54b40bd999a2a742708a9a810729ac04186bf0179020e535808302aa2a5c0dc8a9b079216ec01b8c87153a0fc47a88a950ffa247483283f5035634c20dcca9715360f243ee8a7d0b7606e47a88a9515ce0fec3c8866c8373051c5488a9b0fba16ec54e905f1052153412890f90b1905565358037027f04fc54d408394d6020c05eca13153616ec01b813f152e02f43ec8a9c817b0c5401b83d71bf6101c1cf81bd0ffa193438181ee81071f7454d87d9153a0f5c04180f5017a431c5f88a4316ca28aa041c1471522020c2ab8a9715361f741eb8f51152a0554252825082ab002c0418557152e0f5c0a38f51152a2a6c2a8854b0a6200dc3ee85bb0c9206e4200830902aa272c18382410f06019c11181d482ab06ec0a68d1d148641940aa41b9873e1ff438187a707fe29f42c38791018224844fc40838b7600dc54d813f0c9a192c54b81bd10522a741eb8f5108062a541cf8d7f1dc1019e03387ac806f06e454d829114fa020c52c85ef0fb22a4c2349363006e27e2041c4b514560ca414d882b0bae0a4453e808306ea155c2aa87d914262a4c1188d0121fe290c5c58a950cbe16543e844b589320a6e5e38a9d152e0a4453e85ef129212d452c84851e4611947a3859f0ea20a6a25aca9b178e2a7454b829114fa17bc4a4882908e21f645488a930cae138453583f71e1e2cf42358293096a2be452184a51529138682f8c870b7615342c344db8f8219043e142918c1a06e65e38a9c82b7444451540838bde0f240dc84db011e056c1488a9d0c4a020c71a429189b6183440c83eb0522094454844858fb22a4a01bc03707ed0a462388a9a84a3290c04f8a2b066229f454d813313f2344c9838a9507ee37aa0adc4db07920a4440c83eb14860cc41288a590aae15543ec815a84a30dd426d82911032183453e84e115220fac521833105ee0b6c1e485ef129212346808133218e3c8c083810504a2139c50986b9152611a46598465090a08dc2db850f18e5139e5218dcd145612668888a9a84a33c8c3e087c70e0614c40db814902de215c09d84610b3212643e5804704a219d2270c3eb14860bdc3ec8a9312fe284c36287c10e562a6a148c5ef05222a7226dc1b90bae0fd21bac7450bde0dd492e8a9d0c1a175c3c4878715262a5454d865f14fa25242388a9121c20a4c34c44718c3e415c1d8ca2b013e290a1bac81724ba2a72178c56b0fa10a669b384e0802737e482180f70025057e14f829902be004426884db0c110b763dd84c8859b14042ae428b9486207c1989016849f2d743d6423d87aa05120dbd0fb06660d820c8d0fb0475027e1e5809e8153029c863409f8742100c195834502e6027c783840118162fa44a4838318e2077c0c880a905ba22cc0a8888f1122227c05280f3041214cc273409f952e0e84195837b01220f2c04f882f17d20d1468090c718161004006824f014e046411e409f94860e841958795013e0a2c3ec81b715262a3c1e5882f04722c242f88c0b059a1002145ca4306560e841a28a9d051617f4200840318e205cc1b680a9167106de5218a9b10621f648698a93152a431c32f85931bbd027e5218a9b06560e841a28be91292027c547883121a62a542568d01218e024409981dd020a05cc0c981b71131027e521809f0b1e290c1d0832b0f2a2fa41a28d53079634048638c0b08023a2c127800d014e08f60848317117a222204fc00b07420cec1e583310f2a252453e83cf17d20d146808c0b080207cc75f822703ba093c006830914260c5c11e809f116e1a3c2db8468856f018c1ba88a112ee098a04ac5e90129098e083836304bf068c63542338afa483406940ed828e123453d87dd08aa281c54680ff1476033c3478ad9102648544a3859d034604ec46a80ed08e1051e12f86b1171a051c11982631f89097e3588b8d04661c6422684230de6097a131c2630b36276a148c3c91011097e0a386b1089a1a2423c86a904be1aaa119c6b11d6e170c2268147196e0ec44ed8eeb1e963c7c3ec823321ba0d043e992de84671ac45c682911d6e17047a587a30466408a148c6b11e963c7c5c6872b0fb2) (ReplayFast.packedGroup 6 0x10604f905514850016194802b151e027c521894920aa2a5c6fb874715da010429f8539000a02b41a284b700d60eb416e40418cbe1d1c576853f0a7212dc3748c8d15f2105426481e31015003e54d802b151e027c5218a9d12922a540078041152e1b8c02983c907d60fb476789cb0a0e0ca45f8906b181608dc03280bd0fa2096c09f40bd8cc21a4c0a4879f0a7e0062032c0b302021f440ec86930f3d014e0158a9d151e027c5218a9b152a010454b800f0dc62524029806507560eb462c87211522195c339867504860cf43e88411017a15ac09fc7db14f902f632b867503fa19cc0818477029200240a2886d003217d4275406586520d1403280bd14d6032423b8ee5152102f67728f7d15221094877406582d63b82029c02b153a2a3c04f8a4315362a540208a97001e1b8c4a4839f20ca139402987450d42319c438879f0f42063c29c83130a4a051444e88cb19160ca469982090c86195c33984110871014e04f8a4307724194582809f1486370c1cf8b030df20a7c1c884d109aa13ec0088329068a3df4060878b0ef901063b788270e36014a007c00f00822962029cc5120ca0ee458d8db08083010454d8c370652027c5218a9b20ca13944a4834300a60c945354053857e190c00c87b30cae07f411787d0801f003c020c39f0e061ff454d400f80562a3c54a8a9b153a0104007806109ea14ec27990e7198a18c424d84950386119428a860311f6240446e88610216011c006830b0802095c177820319b61c4a020c02b151e123438189491d9e07241e4840906120b840208a970a822e8c0328639034605ec1a287cd065a0cbc05e40418ede209c41187c502960b342ac400f80562a3c54a8a9b013e290c54e894900a6010454b876f104e0e344118b8b001d010602086eb0f65014e0158a8f152a2a6c04f8a43153a25242528827152e1bac2a0806300a600b448588f90c2a1c5c2f682df1e5231da007c68f091a25242f785cd14fa11a479184650f961f3c2b5869f0686003c15f867e80ab0cbc0b74041886a195c2a08b3321de080c10281fd0896126c02a821f224500de30180f311f9005e01b8a9b002e0104521809f145620546894041902a129201bca9b001600dc02084a505422a7401587df02ee20ea020c3f1002f2a6c015804102da372c09f8a9d006e2a4c0bb8a971c5e005c521417780562a3c38d83d70dfe1bec3fe85271fb60e7c2c185b119c627e20b6c13f00822a7401b816d152e1c6c62e86fa82db2a746478a92802f370c6958c85237a0ee400b413f80820a0c1508a43153a00ac005809f1456344c41d871b0ffa0e7c6cd4041806e2a4c0cf8a2b0fb629f40dc8a43008207b44bf813302ed01060cf8a2b0372290c09f8a91006e2a4c3ed8a7d02da195c00d89491022010428383311a0206ee12d87d083730a8484f419f82da027c52188111b8505b62528d13076104fe09f816d148504fe00d8d2b190a0e7c0c28fc50532113c09f868b17ca28aa0b6ca9b01c205b410a9343089e3b7a0bbc9f90eea284a01bc7d902a600ac5478a9d006e0f245b54037953a2a6c005802b006e290c0158a8f177e054e3ee8a7c806f370c252876d107500ae01587db006d03ee02e83ad0c8603441a487cf065a0cbc2be857b086a109c0bb81490812226c18a8208817b0e6434c4083890603ea015ca9d017a020c01540fb886a193c7e7857d0af2032431784c081f300a420340b7837e03ec09040838fba00de0cf8a2b1536020c548861f153a02dc2728fb5006e02f47a88ee51529020e0cf8a2b153602dc2728fb500c2020c53e82ff017a1c3c21b8c6309da337c3cf8c310ce619ec50985e9152a1f3432e81f3040e3b8444d83571b1a0a1205bc1bb0e06020c53e80bd03722a4401b82ff129240b404a80f9016e19d460682b6816f020c53e80bd03720bfc0dd8703012a00dc8168a91033e28ac54d862712921f3432c865d0cb62a547f28829153a319468a80f3027605142928891113205bc28580b7080d03e60418a7d017a06e417f81bb0e06025401b902d15222a6c3138949062a37ec6338cdf080e0e7c0de87cd0cba196c3fd8829153a1d5c68a80f302760514448889902de142c05bc1cd018a03e40a980b6837b19d45e88c0d05f506ee0418a7d017a00dc8168a9b033e28ac4a48c8717322a7452190351ebe34543ce41b9833e28ac54d861f153a00dc0418a7d017a252481a8f51205a2a5468a8525080206ae1cf8ee4833f020c01b80bd14fa40b454d809f1486189c5f88c0121da067c272902f20ca06ac0c988930ff620a454e9035025a0c3486741ab817a027c5218a9b033e1394832808314fa00dc1948c0b17e20414600902d17be06ac54e90351ea2051454a8ee512922a4438781028357020c05e8a7d033e40bc01b8bf1020a30048168a9b05fe2004414847115221c3c6188477012a18043cf419f810602f453e80370652302c5f8810521da30048168a9b05fe189c4a4802d112a07342038bdf0a4a40d42f48a9d105211c454886cf090900de01b8a9a8227067c12f4037806e20a4089416d813e28aa01bca9b010602f453e83c905fe00dc313894907ae2a744118471190e1d1454887030fb21e84071809515260c3434d869907aa05b20ccd20d01a219c417a416d8b7a0a4a0adc577117613020a8cc57117615f4278842f0032))) (q (q (ReplayFast.packedGroup 6 0x2b60028bbb00562a3c00280ad0be600245158d55002e2a4c2668b950276221c09688b71136200c3a78329016a2fc45848c0b046e0c5c1048407068e072c72240ad976a001200bc00507ae00140158a8f16d6054a004c00507ae00ac54780051aaa005c4fc80091012201c5b7802b151e072c19d840708060b8c25482b9116e230447283af00be05e40be86390f362f342a240178012290c19d8005100200ac547811707ae2a6c1da80ad002e284c6aa8bb5105a38d46e540ad801200140158a8f129229ac6aa8bb5176e201c5b78045015215ec2f3862b0bca1d0c40d40a9815221ec05580d302f22172055c0ab1d3d02a643a812d1c8a0bb41b340458f9e0112043c57b182e01162b381d6801300240158a8f153600141e8847515c2367c5b58045010e01ba04fc3d106da0ffc446802d055e3b4a043c74507a200ac547894903963cc4203863907460e9418482e3095214c40ec8019152e14ec3958a590d861f0a022c00500562a3c0228d9f15c2002423a8a6b07a22524548808703963cc420383a3074a12a400c843721ce353a043c00500562a3c1e88b6b15c2002423a806f96de0cc4377800303ad0116004802b151e027c515800507a2200423a8ae11b3e2dbc6e58045152201bc89289f880df20040158a8f1b3e372c57083d11292072c798840707460e9425480191c5238d2022c02b151e027c51589491e3e449452c89f903963314203881d05c60512004ca9b000a0f44404802b151e00241d283a3073e027c51583d1100225246e585f90bee18ac570840705c612a40a2887b116e006410f84f509e229ac89289f901ae011454890ef1c69019632d8472808b3b9478f8a9514b23d44022400987a241ec6cf4005953600245488005145600ac547894900ca290c037839f1f6a139403cc3310796431c1c183850806100415780af0da501be54e806f13f201e4509897f090901be6508a9700562a3c4a481cb00de284c10d83551dca030454a83cb1a02431c09380b717be101c11380f700860c2413d86b30d962a4c52c823707323232037c02b151e0f2c8544065953a0014515800915222fcc4138a97076a01944fc807914260c5403781f304ae08c4242406f876a0d54072908c80cb002c01580091522001451583b5090e29ac5478a9d17e6209c54b837b1292045c0e5806f00ca0ae420383c9072e03bc67c8c9b06a101be0158a8f0396045c2018e0b0792284c1cb821b2099019603285e70bca0dba032c1cb17be18e466385390a7e0dbc0bc857f182e02dc208843b028900260048a9a8063143401b400980562a3c01889f9039600145158009073e0ed43118402801330dc0048a6b00562a3c01889f9039600145158a9d1292447c54b806503e623341aa80c1024201bc3398437085e021c1fb85630ae231bc1c381a10fba180c54989010dc6042a043c7d10af6078405885e706061762037c7cb2015019654e8b31090900c60028a2b153a00c40328a9b00de290c1da808706d6284c054911f152d02a60158a8f12920c546338cdf1bf610240ca82ef0792072439c81d90506080416140878cd60d441a780e503e61fec4138ee1010d01be018800914d601940158a8f12920cc41e590c7080610041c28383036e072405782af116630c43694065953a00145158703006201943e6865901c62a5454d8b990df609845214065953a0024032800900562a3c5358031022e00145158a9d129237543e883311a8e0ccc521806f07a602a402981c91cb6179c9068639085e060c05c40a98e061c4454d8a97076a3142037cdd5080640c40e48053807e17fc43f82328083070c08984028063001454d8a2b073e19ac54e80310ffa1fec381882700a60af40208e33010d014e54e8a9b000a0e7c3fd8827152e1ff4381800914d600ac54785e50bce25241b7801900a60a2432e872e80a7220c5b9894900a619cc217850880a71f3432c83cb218e40941478170806300ac547800914d62a7401880531baa01963ed83f6806305e401840538012001408b8a9d1292014c1b7803f10fe00c405480d280631f6c0184053801229ac002839f153a0af41608041018215ec3e58674808328ac8e38a1312f61212004c0091535005e07491c680132a740048657090900260028a2b00120ccc19883351486005c1ad804119f207cc8668674808300ac54780c101d201bc4fc401794560ed4005802b151e252486686750ce607cc6068cf920a60304074824d13f2081c0e58127113622840a4885f0852012a004ca9d000a28ac88f8a9700562a3c4a480410e061c1454a801700122e6452140098e061f441e58d01218e02cc004867708224174387871103921b4c1db838b03c60522004d0c7016603d468083cb0ade07cc0ee80650816052400483b700a607245ef4065810a0d5473e86a4801300244364053816615a42db81070b26060c1db81450a721b7a020ca9d000a28ac88f8a970fa215bc0158a8f129219d433981f30822010452183cb218e30340db80b30292002444d88c910da081c2c98df309d610e2020c02b151e33e406080e913f2334c09f4005953a0014242400f8ffa0e7c7be4005953600ac5478a9d1292003c0028041152e1d1c38487050e0e32341948df7082e1d748cf8d3300a602cc0568bf1068a0f541d683f903b21e92029c1491136006410483ad1915) (ReplayFast.packedGroup 6 0xa5436481b1011e138c92d8583053a10942f79327238907864048aaa80170d54108800a82472aac3538bba80170d5410b800a811300cc0448ee50ffa344c38d825f1dc203ac1a6408980660222046c3250915022611081e10ffa444438180af0d824c1c0448ab7140e25a45338acd238a2b2454680ff086632c486381f314a633e40608921024602dc0e284930f3e1e9c3a5852481131c0c044824b176a17ec2fe85ef053a0cf479d8b2109fa162c13d842b23ba0234271840b05623d44632827f02750ac68a28a4c84f7092c5da85fb0bfa06c4218808f05b6138c09d840b04f63d4413fc0351af509ee50180351ea9092e5428e6b150d02be15880ae8443078403987fd0ff6097c5bb80eb04961ccc110424b8446161a0f0c50d0b5612842c184250a764714892853b0b56160c7f480eb094201443fe827f203e138400d82d505a21f7414581e104f6092c993808f011617bc25b90808a773fa4075908c8a1b01cc3fd87fd04be1c0c2868b77084a3cec3ee8539027e11c413a4539956e43bc56040738ff601cc12f450d8b16160c07585ab0a1914ce79d83ca877b3ed41da8735089e1d642c5424f849e01da1ddc3bb077a091a297c27307950d362c3858b0c7a3cec14e422181d22ec42c5901f00361644110935080e71cac9a180af0ffa01cc03a834d1b6d149e2e78f848a1b2ddc12f45078ff62c6c1da83ca85234c1c740825f05221fdc281921089f71e54370874b24363edc3cf8cdb156e1c0c6568a2089db13ac7758005067a13ec88b44eb8b0e162c31e84fb0539139e05580d4847b0f4c11e44e18e7a137e03b858703161ff2234cd6108d113769bc8385148113667708ee518c102962f680a511ed135e5ab82d78fee1fec16b829d067a2c6c4c944d585e20a72269c2730dfd13460ae84cf1b66049a267c2a50df111ce239923905391326972801105fe0a72261c7570fad12063c08480897f1be4139807688e7104c23944bb8ed234540a240d982ba15240c680d9054a001225ccf6b053912de280855a896b01dc24ec15d06791266178848b85f20a72243d0fd01ce3fa2242c2730539120617886f888eb097c3fd447399fa0c16093833c85ef0bdc18284da88e317bc14e446985f20042229d20f21b9112e0b182ff0679111635686da8877057422281268843108478044398bde0cf220fc7fd083b1b5c2c5441786a20d5410d8284855f1acc3bc8241063a1aac3e182af0d09067609387fd033a419220ac6c519fa0cf4093841f0539059617381648827111c34243ff832e41c21fcc7090e0e00621fbc40b02910fd6403876107e102661cd8f7301310fc66aa8b6f02890fb60a288ad0cb22c8c5ff841502210fae6aa83c5100d0e0e62c838287bf179c24543cb853a4a2c00243b19c7e33b4909833c875f38fc27d8f3b25520cf49a18dbb030a33d21d1c5c316e90e660e481c30ca50e3686281f087172a143828a8086f3005453a400d8cbe003489e43778cbe1d6c5a74375820a060a1aec50d205e11ba105c32308f601342ab84bb063e0f7c16a820b0f8603740a1837286af0744326422b8b7e0b7a02dc05b0455016602e805881030ca40404103865a040a0e7c7cd039d0d1e03a855e82bf222c0af40058bc2001219ec5dd0009037e06f8004864b1364002415782ae00120aec15d0009058e0b180048613134c00243078c2e001217fc60b00090be6303800485eb181400242f189ba0012177c61300090b862678004854b137c002427389ae0012115c4f10c5d059e195816680b301641394007800e08aa081c001054903ee839810280af015c07d42df90621912123c5bb048d09a636282688047008c17c42dd909a1882013c0270bfd0b3601285d885871adc26142b98d621cfa15bc6b106b900ee019803a855f107424e429d8bb6001214dc5df00090a663bb80048017002c9704279801609e20eac00b03a900ee005803a8523002c8f4428b8016414a142c00b06f10986005883484bf002c41d425b8016174212bc00b06ed094600588368447002c2ea42158016174a0fac00b0fbd07be00586dc83c3002c36a41d994922e0c52341bd94a22ad46e68a1e83731b4402685c92141067e2a884be82bf1bec0af86f8832b042c48a417b951646042cc41778e062b045698a2115922ddc6b78acc82db2b4c0b68acd140e449451d832902ee0304073834516ee31620bbc845140d05b60058a0715a61e540bb8a3b065205b455b82791fd20304073834516b631620bbc00b260e09e20b6ca3b0cd61e545038ad3065216c442285830182039c21283450e02471200ec01d14c502660f6809882cb1f941464153916a3ec20a5c105043900ce0198004827f3f44002412782ca0012090c1f5030503de292840917be0eac32940e38e9a461a06bc6310dbe34f400c40bd8cea23342ff40af8b161a1c22786832685005e01690ba80131c6437d91430df2312c8964005800a00245158017016902b6138832f05e1005e0028017176900ae27985ae802f005c54980ad00562a3c0028009145635542668b95028a17cc0578003000e3e741a9856c815f00ac54780050be6005c54980ad0cae00245158d55099a2e540a2812d129202bc05e8ecf100e006434b8d3d1c520ca45f88dd1016702cc0eb40bd87ae0012057c6571f422034102832f100619dc0c1840d170d)) (q (ReplayFast.packedGroup 6 0x2245da80cb8bde1b3498a833d07a24d2a044c08f00fe032c07480888197040c55b808f151a01fc555896900e628ec2b780cb026e281c0e5832901fe40645ee80a4811316b403981370111040e047807f00e603a409b81030b5a02260448f1a8207040c04741378b860e8c2c3906501ce0882081c07f01962ed2074c4a503d6097a065c0730bde0cf40ae822120ca112416c408f80e601fc0478137020628ec3518a53156e0e841a29019155625a451d856f02ca03a450385ef0396032c0524165908a14cc70d4137811e01cc03f856f01d217bc1838299026e040c5648a3b12d205b455b8aab18de072c4cb80a51e4205f48604137894a0a7c12f85270e3609cc83840a58c663bbc0524103811e01cc5e380e985220cf414e85b101d1023e081807f00e6023c0b28a3b12d21a8c5298ac9156e2aac54683a10cb20f3c7be87d1068a12b42128f3b0ad62fa4339829d03fa1c2c2f78f2102cd023e081818b00fe01cc869871b0ffa0e7c04783bf19ea0b2416981b30b16160c0608223026e04e458187ab050230a457983491445059603f8103015e088c0c5816500e601fc057858101ce2ddc5da86cd262a0cac00741038316040c0f5c71b0ffa41940f0c273000a06c626881630b9d040e0f08ac900e628ec03f8ab714ce265c5468aab12d215bc0d88221073e419427290c10182161c2c582231e76045c14e81030bde3c8c7908ebf0cfd07860f0816582ca162a0f0c07f036208841cf80730182078479d829d0bde07aa0f0c0c103c207aa0fcc23f0d5507ae40490c10db107867a686cc8363057413f858b0b06039c111418b80fe055612f81eb04f103760ae8b5a811f062c0c2858b1e76001203fc03300fe16fc0aa808f1062155c32a81d116ee1fda047c15500fe16fc04788451f0e3c6c073843f01ba06c44228f1b087e03740738f8700ee16fc0fc8ae7052e1bec17a87dd067a46f48ee41b1815e01dc8328295072a0bd48b684e30539023e0aa807f0b7e01cc0478a3b06523d2c11581e0811f055403f85bf00e63d2c04781b103f22d14115d0e30182039c2b08ee083f30e8c3c89070836301fc0aa8f4b011e045c0398627146a1b64514903521c60e8c06080e71dc20e7c83284030cd22d1463281f90709023e03f85bf015e055403f85bf21c60e8c2c1906509c210fc3fe82d50596037436481b1011e496c6768471264d055603f822b02a906ce79d86fe82e70bd4148415580fe16fc039827b02aa3b941cf86bd168a05cc13e8a3a82e701fc2df827b02aa1af40398ee51a121c8425185bf21c6137c06e82972411055613d807f022e01cc313856f036628ec19481550856294c5f883a101220d140b981931d22139a0aac5bf02aa3b841cf827c85233cf414e427b80fe16fc13d86bd015d09ee03f85bf036607867c091c4836701fc2df858302cb3cec5e3829c80ff01cc0b281e100fe16ec03985871dd6001419e82f10bde0bfc008935b03663dca0f0c07f0b7601cc2c180898b0e3bac13f407f80fe20c482081e1011107ae5e382d683c316ac16f4089885601cc26b8ad880ff01cc0b2807f01123b9439081b325da2ed45dd85ef0e8a0cf437d818505920efa044c07302ca02240d992ed176a17bc19e829d01d33bac484408980fe01cc0b287fb1dc202249768bb50bde0cf426c829c811304fc0ae8f3b222e0cf203fc07302ca022403f839f036610ac08e8b5b0fee07840a684dd08564bb41588f5101d104760c5818504fe162a03fc08900e6059402882570ff61ff42768b5b0e6e0784775815d00fe162c215863d088e19f4341829d09c6023c08e828125da0ac47a8924c83c30cf413f9116811301cc0b28089036610ac97682b11ea203a454241b3a0ca13b458d8fc71e660012044c07302ca1fec04487fc82cb3fa417a8eeb0679022e0b28b24811302241258a8c8113022451289f30116299a044c4ed0e7a0b2c3818431011203a65198a011592022e07f8cc281132c7456c8da10cb2201c5b78f51085219d43b08ea70782280c0fe82dc80e700cc0398fb50112022c689825f0e4e09cc14e80050366173c37c408b80e63ed40459125011203a41de84e5076a0e7c14881eb0b161cc41d7829d0bde10ac0f08bb512d201e4529408980e63ed404580e9011107ae057852f0b0d027e56683d11499022e019809f0116344c12f80731f6a0ed4215839f04e60a7400285ef0366053429382832546202413d409f811601cc7da83b504e60f2c044408b80e60ed42158fb5073e022c04f8f8708b209ec5b58ce313ed027e03983b51f6a022c0f584e5073e1f748ff842b0246027c13dcce3140d027e5da88070bf20f9c20084030392027a0f5c223015f02bc2c3408b80e60eec8888073076a10ac1de808b03d616ac2c18425182247120f5cc112435022e3ee80731f6a0ed42158089015e0f2c28386d70c7a0c2419e808508324774113808b071902262c584eb1bb101ce01980731dc203ac3fe871b1a26022413d825e80e700cc03940758792427c2154073811201d413d80730ff61ff411085870b16097c38187b10f52109421f849f06aa07cc13f815d01be07ac35591770a7219d415a427f800a38fc19e427b8b76161a03ac0eb00ea088623a8b770ff901d604485bb00ea02be1e583b10b0501d65cc80af208202242dd806701d6091c00d80750422) (ReplayFast.packedGroup 6 0xc140ae8548827b00740078167149a04f43908ae10e8a1be49078edf03e62fa451a816184e64d0a09ec167013e2934007801d0dc2189c53a8ae1101237e40b0813d0342163c30e41679e5a0074007816702db1c8424c87fd099209cc83241678dc205840b2c2f5004a0cf4139815d041d04f65588a6305c6355c81987cd0f9e04f465a416194c629d45588435150e4694617902d18c604f43e6865702c2201a09ecab114c62574599813d1a7a30342d7416184c6355c047c1950ecd0076313800f003a023c5648a611586292c539926f16de319440489591bf20cc41f481450d8e04de81685971eb2142a07bc33101d30fa430e408f803a003c07480f7011e04dc5338a7b1dfe01ac5298969066234043ee8ac106ee34cc6fb822f06e200641d2882e826f023c07b801d01d2040e3ee87bc811f03dc533801d01d2003c53d845524362a34047806b1dfe294c4b4842b06620e3c131902d095a066a047c68f151a003c22a8a7b0c4e17a43a68a8d14a625a421592ed022e0cc41c7902d1a02098c86384ad036a023a07bc01d1cd603a6566809f01d2201c3ee9258817f02fc25d40e9801e4694543809f159a20242fe85fb100e1d840a280bf949a25741988ed1071e12b41ba408b94ea25748d2924f00ff4834260402585ea0a7200ec025001e022c00e80bf155d0076007808b14e6007453089590c4e01fc0748a3281170094007808b017f0bd40b087fd053a0cf483283b90722483c0b182e106121f740088305017e07bc86e408b801e2e7c007837b003a01fc00a8749004a0bd414e84c7011609bc52e408b9eb601ca00ac01514de289c32c80898cea08140fe808a80ff0ed4012800f05ea2e6414e833d09fa032c39e834705aa03bc1a785b5011100760128acd14c6003c53a8ac30b1e0dec31382f5053a0cf40ae816300fe28d400e8b5b0ffa419417087dd00222aec608932705b6197c2f181a308dd00765318a751586257455884350cb2265c1a98c3108da007433784c080ff298c5cc80cb0e062ac421a8da0804b01fc007802514762b2456680f7151a299c2308537092a109427d40f7951a299c5668a7b08aa2b244b4862700ae0ca4131838f095a03dc77f806b033503de3a687f90b7a060c0828c6a804b003c03f8627026e055c0128a3314c22a1468a8c65204203cc44c8d1500ae25641eb8bb517e243b42cb81931eb203da012c24b001e04dc5d9802518be17bc0b087fd073e01fc0ab90210ac6317c7a881a30db20ca45fa838f095a040c1a24161893a2d6a0abc443177504de007807f15862a1c53a91a50ed20292081c1450192060a052cd1512ba28d41e0832917ea0e3c08284ad08fd01fe012800f00fe1154566921b014a2a3206ec035027502960078a6714f62b241da8b9901961c0c39b8b5b233a038c0ed912709ee199406080e5012a15f40528a0680ff009403f83b518220f241cb80cb81ba2e6203fc07f0049029621382dd21d501fe00783b517321cdc5ad815d233a026489384f7069e0394142402586f6189c007807f173e0094065401d814a1f4400e8b33067e0c62012c695004a1f3432c8b4714c22b0c53980e980ae020a065c695173e25445578a5d15022ac453789c71dfe34543b48c6500ae01ac3294025814a00741bc8b33086a009415f9161249e158c27a80af83321302052c675040a07f4052808b14c22f44539408b98be3d443a483870346022a052c13d14e902760e080ef1f5d01fe1da87fd0e06003c19d807300fe1f2c3e68e650cb22b2453083d7158629cc18c8363204a40b425d8b0b020a373a03fc00f00e60ed43fe87030ce619d413281f3069e33e403f8bc701131b041da87fd001e0224098864d0a02156c28d829c811342640e0830480ff04e410a4073955e2adc7358ab0801f00cc044818b0e5602bc007844d083e1d4a007c0af014a02240c5872b013a01cc03f866b0ffa0e7c68480e90196299c52991f50d462b045f48d53049a1b1400781f32626047413f8ac900ee05340068377055a0e2409d81df167d032e039807f013a0294057808903161cac3fe80e9019634243fb8103026e17bc183829905de367c13a85cf0ab2071c3e186c514162d142158b08826f34241cf833d053a06140498aef0b5216c4134842b1852338c4f8410394924c3c6388d9f029a10e2065cb490196367c5248a3d14823d2479187630b4d03a603980af0112062c39587fd1a12029403f8aab26d229140078369088e492c6cf8fb30bde02ee0c2833c80ab0cb402a40af814a02240c5872b0ffa41942278329001d0296052807f0112062c039872b013a1ff41cf80af089a10743a940af9476288c1e88a2d19c627bc4b085ef0d9a0cf414e85b1108a47740d780930b51029603f8073013a03a486887af14750276044818b013a022439583fe813b1ab439584131686065c0a387fd1f660b4c08e818509be1edc3b6833d0a520274355408980660222047c10503a502260478089015e2adc03986a31476294c1d083450182058403986a31476294c1d0807f068a030480c82790f2a47d41268aab151a354c1d089690ade161c2e18a0703963a2c5fb80a509220f342f8880e815f2f1c04781031e3610fc2d68587011202bc7c3807f0fba0cf48ee80bb0f1a055c0d78297044216a473f86d708b61d140f8822715c20762081c07300fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2b242c7848d238a01647db84250a6235c44b786bf144102260818acc802b002c007801501122b2455b84550d4637aa044c089138e4b4a044c08914e628cc525926f0742202410c8ae0811339ac56191a504ee293200ac00b00021234313800f067600544b48ac914f62b3455b845514a61c1432c8cb11bd60cdc8e28c31085e142444d88e500e6150c3a582ba80e71e9c66f8313040d00560058089002a01cc007837917661da46328d15025a022c557927b1ea1022e38283b724de40b200ac08900e6003c1bc800b0c4e2b0c558809f0e1a1c2c5618ab10cb229344ae856310121f442fe85fb066e0ce4570801501150266217847e8113002c0078089067639ac4ac8a73155e2a14525926f0ac620243b482890bfa3d7c0a2889d205a142c0308437205e066c33d40898016003c4ae8ac314ea2ac454391a5149a027c32c88090fa217f42fd8337067219cc5708015885e1d8423f400b80021234313800f0016163c0448ac914f62b3455b87050cb2471421b87dd0f7a2b043cf86990486005202ccac1159a1ef45648ab70cb21c1433a91c50dce077402c896f0d32090c10380c70725022600580658fba4a6200ac3930a862354474400b8002189c007800b002a01cc0328ac9159a1c1455b407387162a1a032c00b001e189c0008015127e0de4246806500e62abc4e387090e0e39543b48c651f1a0514096902b0c86034444e88e506920cb42a18cdb041101ce5b085630e0a1c4438781990ed2319468a901080cb2d842b18ac315621c343858f9d015e168a00ac37b002a25a45648a7b159a2adc22a8a8d147619648e28675086e13fc04a820503fa315c07180650c86056a032c42f065e0154013813b022640b200ac015150a2a1c5408e65011228a200ac099091a01cc04e80150ac61e843cf8e55061a40bc0324015802a29ca04ecbb308863a9c04dc4830ac61d5c3aa83531a2a130c09d812d02a2034406480fa81332b0c04d8a7480172e6400583b5001e346c04c8ac9159a2adc0bb8cb103e633e41a7836b01390266005929880cb02543b5400b9732003c68d8703076a00040058ac914f62b3455b8a8d196207cc67c834f1b4202740988139026a10941b58a2119be14c432684bd0bde3c42005c3d70e0600042468627001e0194005877f1766055c2b180951ea201cc8168a1b18ce041c66f8757205e04b4041c8e503b1002e68d83b5001e020c04e8cf900160264106807725ae049c281842281071afc1b591c7009a0d3c602809905aa036c3c68479087a067a032c00f12ba2b0c53a8ab1150e469432c8065143a202433a85fd040230c4403902d0fdd01960078a750cb2257419d824d189a041c199833516d2201c3b083c5028a226c0c1842f0cf2303410340578e42065200ec7d1263a2cca000c001003a015c772816d0e42003c01282f5032a0cf4907818515e10006000801d01f2015a000c001151a003c53d8acd14ce007402b8065158211947ac8ca7216e068422a872112d2189c0418425241e0d7c9068495092e1be4053811b0a6e1d14772852517561fa41cf8663080a05bc2c4408380022b3400e805700ca1c8476f868503e607bc10d8a3b17d205b4529406581f2003c0b68f7b0d6628840d58dfa80af0194215800100ca294c0078265156e29ec5668a67003a020c56085390cae2ccc0c58a8d03822e1c870845f03ba1c0c4b481950a1228ec02b83b68383062c54687030f323e6451d819582c200920c5c6570f09020e00080650c4e1f74529800f04ca2adc53d8acd14ce25a422a8a8d06be0cc409980ab241a020c3e8823308a221ea09ec3311aae098c3004065801e00041328a7b159a00740c5819500ca04f20cacab7159a299c4b48ac10a72195c5c390e10e061c443878b3308be065400c81f303ba08bc18c80c1004633e451d406585ea019209ec18b156e299c5468cb315820086010813c832b015c5cc8a3a8317299c0078265001e062c55b8a7b151a0654560853908ca1e5c67241958e8a04f62588065032a0bfc17c83b902ba3dcc00841378ac6069a07cc16d085500061eb800080431e0c3c0802101b30bfc0084001803a003c00088070e421d1437d86f9241e3b7c16381ed101217bc39084cf032a037c19e40018002201a062c12b0a4a1c4417d87a480cb0084258816680431e0c3c0801102c60a6c13986f320e1000609e801d001e036409b8001004205945238d9f034237e2010c13d038204da000c1c102ca2ed40d080011bf228f2000c0290b1e1d543a78001080e008446988d1018900863cd879919ca01945e840018b1e000401086ef1271031642b80f9086a1e6c3cc831509362f447fb8047018a08720ecc3b7038f150c29287a683831d5c2c781af8c4e187209bc00f003a04f409b80d88337337c1034137801e1d5431381af0366130c0cd8951148e297454083311b3e04dc76841b3820e09aa0cdc7570eaa130c09d8b4b033628f452b833102663404626902d036a0a1a083c5fd020e31aa0d7c74509622d5c0b3419b825a18745d98563205a0c641db80ab043a2f420cacae7097d03663a78a7114de1f7406c418b8e8a12c417a816681b31d3c53889410e8a29a406c8a3f066237e41b28d150fa2041410e84c281b312c40b385ef05fe0be4231801113ea0a7c48e8e7f160a074406c4167853a09cc152906500ee) (ReplayFast.packedGroup 6 0x9451390e106f6201c1ec899700fa054c1f640a7814a027c04d87950002003c0538bbb067645dc378909b100617e42fb85f301162ae43b28145101a087c05781170152021a057c80d0bee17e408588eb00fa242c5008c2d1c52171438a8d028117200c2fc85f70ec20f140458144814f40745dd402198620082052c7dd013e17cc5428e650be62a045dd85f70bf21d841e28145100617cc4a2800f14d2026c3ca808b91ca30c404e821f0032022c1cc8545080610d4216409f8002048c3ee80011546000454f8bbb000229fc2fe83c51006000453f800f14da40b4536894d0cb230c400c809d8e1a303433a409b8002055204ac66f267502463b287630bf2200c1a98ecf101a084a045c3990113087c31c407396c22512036c7dd176e29a2032c32b07423ddc5f44057845e006201ec70316ee19cc0b58026804b407495a4021932e0062005d01708cd0006005800110620bd416b400b80164d5c000400b80022f64000800f001629ec55b8a8d15921964820801b98a6294a00ad3210679002e0008bb50bde20c416b40018036005421587dd004a2d1400091fd237e1aec5a886ae8003009400d8b450002002c00a80210fba1c842d9800f0d9633f43fe93130d0a0e7c68486d703e611047d98189007a4a4c02b8065191638bc51d406594e228c45e989fe80af29d451a8bd3140500f6026803c804b002c00a80570043006c2158015001e1f749978021182225a453d8ac91582294c51d865f02310086000800b002a086c12286cb001e0bd419e82d701de359420b401b801605b400d802500424caa012c0150016000436582f5004a0cf40ae812f21b9008694c801b8fba00560058001002a006c01080610d621b2c962406194a60c849898e1914750086005801517762ed43a285ef0e421bec37c87fd04e60b2405d80768037002c0b68015801600042468627001e0054215801b12d22b2453d8acd08aa2a3452983311bee1f44256838f205a431c680813304c60414039816f0306052444b88a707f20194633823a80372eec007842b02ae006c5a892590e921d543ab806d0d6225645428a4b0c32158c08383310682130c3e8816b111a229428590c71a0205c403081e7051d006e5618a87234a29341989017017d0056005800f002a25a45648acd08aa2a3401087bd1582197c646869b167a1d741498627003616f46008a3a8043003c00a8455004101ce3a685e90ff204ec0c188d5020a3c342ce402180160004358800f14f6415c039801b16b61fd451d80ed02ba07440c680c1124a38042be4015802a4a6200dc3b501962e641cb8f7300363eba00ac00100161ac401080150d1e189c007806d177501ce3fe82fd05c901b622187490eaa1d5c7538a8507ae28dc194810702762d2c32190ed016a06d40394021876a18640658b9916ca46747b9801b8e6a2dc48b6801b09c60a6a00ac00b00021ac40078ac314ea2a1c8d28f2d0ed2201c5da80a50e8a032c5cc85ef076a186414d919d07361cd421081f900f612ca005c00b0116294c55b8001002a16cc86380f500421f745608b8708b60bd42d4402180020054007800b0116294c68090c7066210ac55b8a7b12d2008424686271aae1f745608657046e1d4417a833d029a430c1c090ef16620224036882f02020e9405e4089828a022444e8e591945022e0058015004210ac5a88c650b1e189c3ee80f7149100865588acd002a002c04f8b6f001e29d43ee8abb0cae29344ae8ab306620fa4010400b802a05940054059880e4394201402186e21f4200ac01500b2003c55b8acd151a29ec22a8627004202544a387110e1e294c4b4842b205a04cc082802d007e225443f8193098202440698c568043002c02c8ab7002a00840078acd151a29ec000848d0c4e294c4b4842b205a0cc413180c50e1e04aa010c00f159a2a3453d84550dc217a40104089825a022403080828043294c4b4842b205a0cc409e82631aae20340444015801e002c02c8ab7151a29ec0108ac10cae28dc00a8a3a80cb0c345ef9033032501665dd8059001e01945378a8123ca2ac43ab8755148e49ec3138d151b3e130c03e88ab12a2022c816850a8117158c112835d19be0cc468087d100e7079c11d406580b2002c000808b215e003c7658bb30dc212343138d1524ce17ec03284c3113a17ec3ab812d100640b41db809b00e501962b18a4d15760a243b28657028a1f44456833904e2060c217841b00ca43ba045c059001e022c5438a6914820f443ab81b3035d022e0078bb31a2a002c04e87550eae130c09680af014e158c045809a814f029c51f4073825a23941db8072815f002c04e80af1a2a000424686270eae1d5409688e5098622740078bb308562ed481690c300e7071c21b835d0cf619cc32e8072815f3454261800f147e2ecc053c33106ca431c0a587d0813b345434786e1149a027c23382ed1a0102260a2812d005a0edc21b90ee80cb13a4265405997760194005874f00b2022404e8021155902763ab87550e9e008454189551d52158c68a809b025a022e0cc83b68113003c0108a7080cb002c0078a7500b228d45588a8700422aec32b8a3680b3002c00ac3b517323b84394815d02ce3dcc234400b8002003c005801500ca2b2453d8acd156e294c3828659011201643518a3b0742471433a84ff0689016619d8ab7159a)) (q (ReplayFast.packedGroup 6 0x17bc267888b0609010600080370136000c38d86e10f2a1a3c3b686fb050600f42158b45177601046aa8d5708cd01065228b55145900f6001809b0e361db437c8273099e06c448e888b20ca0e5c5b88304806f2ed404d80030e3617bc2429342800f001c0fb8b3280631a4c6804027948e24e432b84cd101217dc2fc83f1101a04ec10f80270fa20dc434e40278f9e148401a402594920cc46cf85f90015008654f8a4515420cc432b84cd189a03a200bca6d14e20f5c51f92b51b3e25fc5df83e307ca1464037812d002d006e38d8b98801b026c001871b0eda05847f940038002000c5518ac901361e541eb8b6b001a292c5dd8b6f1aaa0cc46ab806f025a023c5848017839622dc02c400d8006000404d8ac915460f5c5b58a85001a1f7455c803114660ca4020923c8007000c32f801b0aea008400d8003002e10ac2c786670cbe1f340008bbb16de1d8437287dd004a25546ce8a491aaa1bbc3f88ed08043000c32f809b001a1cac5cc80271582008451d40278002003404d872b002e000c5cc8bb90036199c32f87cd0fba00945da8a3107ae35542fb90171d9e302c109401b8006197c00b809b001a1cac000801b12d22aac5608a8d168632940f9842518c617943fe839f1f4e01e489b8a3a8037000c0068001004e006c21587cd01361cac0008bbb176a1b941c193148037026c39580011732006c010c72b168607cc62c8fa6803728b43238bb48007005c006809b000200844b48aab003600f451d809503ea000c08c8a528007163c5608329047225a401b804114420e9c5848e0d17da0f543ad81450276084c10f888718de000c08440418e5610543628cfd053206747b9839f191609fc70a4037958217bc0208a21074e2fb40d08519006d01063958414807b006c04d800d0e5600c45d792c48063026c006872b1731006e04d800d0e562d0c0f98c230fba2a345cc801a80430004010802500622ed42fc85f71772005c013858f07ae351c5fe880714621d84194906b1d9e302c0eb85cb03ba15ca018cbb500020084012800d002e009c2c7809b0e561e542fc85f707ae2ff46a3880707d60fd44aa8761116e00c43e7824903ae08a40e5805880631f441988b9907cd009e5da8bfd22fd00965fe8aa08043005c04d800d00022d0c0f98021004a1f745da8d550be617dc36683d71a8e0ca42b981d7100d0096010809b0e5607ec3ee8bb500e617cc50883d704520fd412487d11732148a010c09b0e56000400783d7176a201c5b78761004228b451b863b08dd008601087dd08b900863e883311d09005e0078a7b000229b41eb806d24690036007802514f600045558ab7159225a40188e5b001a28ec01089970cb20d4c013400d801e009453d8001155600c472d8ab7159225a404d803d158230c4020800d14a609dc21583f3101a08dc02b400d8b1e29ec55b8c310676396c32c89690f2a0dec00b837717a20c9c38680a306de018c0068398802f0dec2c78a7b156e30c472d865912d21e5400b81c30396281c0528a211e5e44fc00c812d110623443ad80070d320a342888b22802f0dec53d8ab718620cec72d865912d218dc05d80630a0a005a020c00f14f62adc5608c31067600045558e5b0cb225a422a8a8d0fa231ac058804114a602bc14481c301fa02ec0294041958200040078a7b1e1e11ac63580b11556025c55b8c310676396c4b4809b06f6010c50380a514423cbc02082aa8087003c7b48a7a807b00c4007802500022aac3ee8a7b15922adc32c8455151a31ac00d8ab70cb21f44058833b14f625a41bd838f06b6027a018c025156e003c53d800115562b2432c8969006228ec1a98095132e0084013c22f0fa20cbc013857d067e4592018c0251592010c053858f001e29ec55b8c3100022aac4b4809b007a159c0188a5300ea431c03c81a1021208d44424075804a2b2402180a7001e000404d8aab007a00c452987cf0b1e29ec55b8ac1186219644b481cb017601d4510913f0146179c1d28ea5019a18e4204840302fe094c12a80b906fe07a412440a38ace159400c830311a208bc599800680eb003c000802515922adc0218ac11556072c053809b007a00c453d8c310f2a0934529896908561d7403c8059046a22e2018c7cf156e2b0432c80011556003c53d896901361e540188a07014a32545108515161208c411e807504920a0c0fb81e880630dec19d858f14f62adc56081cb017630c44b4875d0062018c016824d1612028c64a40318396179c0668639016e00c2031c36f00c6446a01eca7b15922adc32c87d11582351c1c7833114a602f450380a514423cbc01e40bd8cb2072c01e80bb8e1a2334598403d807a2e62053c00f14f62adc5608001155619644b48455151a17d405340af8cb2029e3e881cf1a8e0e3c3f040918cb21c3404840438fba003c0128a7b156e2b2432c8d4700022aac4b4809b08aa2a343e8838f146e17c400d833114760ed41938a670d6e010c04f835b047a01d42ce82671d0e03041aa404394ce2a3422a8aab12d209340528a0704b6072c07f81250b3a010c025845b13760fdc42b40a586d6435204fd02d1baa196404e836f19c6014a020c36f008102461008674804b00945da408b86e20d62012c0a5013e17e42fb809b0f2a003c0538025237645dc5dd8bb921a2022c0488ab8804b29cc5378a71203a) (ReplayFast.packedGroup 6 0x2afc32b8ad31472006c126862721ea011c2a980010dc228e44b287950056012454582f5004601b2024c657035243d468a80488057000432b8965065a07f4494901906862cc433b81790055012632b80ad17060ca40dd404780022afc56981a912ca479c28b8805100e068c2378d330159007e3e783390dea09c4085814511c6250c0c1401b8002003c55f865715a6287c51c862700064024023801b0f722fb200dc0010dc22afc50f914b169a13cc32b81a921ea1c0c51c86270ade1e5400f8a510092345454582f500350126085890d0e2a0eac18790e91176012408f825c803f00044b2801f1c1e16ba023c001157e195c56981a921ea25948f38517100a201c79f81a3015a11ba007c033001d007e1d4899a801f00045698001001e1f74545400f8002003c55485f325bd003e023803d0006003c00f848d0102408403c40818002189c54586fd02e501e6000824d156a00c4370868f18ca345403e88ab116a019422580750e06064405a403180022ad43ca8ac722ba1e3c3e48c5f1ea20b9c28985a103461dc200fc001001e09340018047156a00f4347856f0fba2a2c810801f0dc2319468a807d115622d4032844b00ea04543818031016901960008a5124e2019200fc001156a1e54563915d01421f22007c0010006189c0238ab50f2a259401e856f143e452c9028f6708962b1c03a8703201239347d480790f961f3437e85bf0b763fec5b48a0514ca05e40618433003e003a03cc001143e2ad400190091c9a1f3421287ed1ff5011e0008ad300022ad40008047159501d6240840e80a71efc62586f8808f011c029406187b238ea02bc0012611014e000930a808f00f40298003008e0184000868f1516015c68a81150cb22fd42334047808e1f74039c0010f2501b60008a5124e20cac1d08ae11b3e3e641ed82e3095222dc605831680af000402b8a8a80a7000455a800115961f7400093090fba014a030c2f50b560a4202dc1290ded014e0008003007a287c8a58a8b037a016c8048fa90cf61f34527839f084a3fec02980c11abe16340ae818d0c7e0cf202dc001007a06f43818053149e015e08a8329176a4a0c5f840538eda1204267891d11160364182404980ba07fc1878e0d0692102419781cd1d220352023c5bb0aae1ae4026820b098a112498d4031836e08ea005c3e107d2002a00fc2bd062219ec3d3825d092625b2001c03f002a000c0188033003d00c60198001007a1a3c001896515962b4c1a9848318ca045419480b50c762dbc321812d00fa00644558f090475007e0008ba10f722b4c55f90e1100e0ba44028657003d005e0008aa915a635544b29181026e2a2a001c00114f2000455a8033000600f4018800112ca2b4c55f8aa9099a355404a80168063000400189650fba00045548ad3230200c45454043822206940f282eb04e1000e001803f800229e2001c0330005008e19e801d82ba357c0d84003800600560008ab4801b00543264003801a00f400180010c4e1e544b28a6507fa2afc32b8b33040607f4102801d0f9e193c117805f10ae2394236893b02fa2f4c0234003801a00f4011803f00022b4c55f80010cae25942c7811706a606a419487d10ace092431d8002807f00040068abf0cae48dc77b803c804700f4006848d000225945028abf019e195c19487d110b20d4c6a38565091208bc101820502de215c0258175007e0c0469e857e801b00cc0008a790fba000401e800d022e2a2c55a92370652010c53283fd18c63e743e8857d0cb60344064805b004608147d382c10cf5010e0008043007a2b4c3b6800d022e123435b85c90aae01240268323098a11e41e18d2508ad01260008329156a259450f914b0fa20df4228821d10ae012412c822d0975010e3ee8001007a2a2c5278a36801b00cc0064041853a0a94182400d8fba00340008a8b140a03fc08a8bf0801b01044f78a29001a03fc2ce845b0b4a1b6480a851e808300f40008a4f14ed00f60008a388077108409f40378532009a018c5631aaa069a013c4d5067a058c0084021853a0cf40499244803f068c28a808a801f114400c400d944e158c514400180660002001c885028a04244094001801e026c001871b001a007c0108001004e30a43628cfd1ef61a14220868104d2037c19e85ef1b3e0182013c001168a10ac04d8795001e294c49c8a3f148a1a741b18b6b14821f745248b0904722ed4012c5f70bf20dc402940218e36344c19081611b25007e04d80030e36078400190db0135006e0d8833c802f195c0d4835300ae04ec1098055040a1612006c0030dc2026c3ca8001001e005c4b48a7b15562adc0068ac10cae006c2158a53101a0fcc4bf8237004a046400f8dd5004100960e483a50805008616685af1661007e32b822f08fa24145988677086e1c5200dc65712d21b843ca801b14760ca404a8fa11a8e0d4c3e8801f08ee092411785af09de08f406b85151675007e1948361046e2c241b1823901023e8404a86571a8e1f4423b82490c9e16bc87388850956007a006c0030136000401d800d007a47d200bc0030dc2026c3ca8001001e00dc02080430856005c0108b4517722eec6aa8b6f004a009c01887d106e20d8202bc657172a0d4c3e882490289014e2fb85f901e601f444488bf00b2072c3158e450af5010e001809b07ae1c6c40388090e8a))) (q (q (ReplayFast.packedGroup 6 0xcc471c89b71bf20fa45b780f300fa224445a833102e2078c14782b300ba3b62004c0130072002c03c800f1b3e17bc57080a10fba1d141138008801700e40098147007e1e5403c800f013e1a3c19887dd00aa041c6268d9f0bf6002c80b8df9095a199c35a40398026003c03c8015009e00fc02d86270f2a1a3c198800b04da00e2027c00f00f2004c02d80010c4e003c983804e80b701e43ee80b91b3d013e027808e80a3025430783ee809f4cd401c404d844e116c222400b8662002a01ecb0f000100b600085570b9209141b5804d02821314281802c802300042ab86b70b920dac0268323180a0b0c23c801101b6050a006c0010aae1adc2dd83fb007a4c1c2c1824704220a14006844905163fd417f82cf0e4900461b988770021009600085570d6e16ec983800d07f600f417f8025048e08fc1b981f1063e0b2c26d40138066004a021d12b0001004e01580790146008400080790026029c5d480d6803f1bec37c810d225a1b0c62540138026027c015800f00f2005402a80a30cae2d440458d9f15c217bc05c87450166010c01f80c7003e3132021c001053a0a94139851d1c4a1c7c7308084803f0a2432b863506721bd429a83e30086026400f403d800216ec033403987c20cc46cf901716de00e2009c013005601e400a8657001e189c2c783e303520cc46cf803987d211ba012c001042e083412740138b1e027c015800f00f2005404080a30cae0cc4266880716de07941f289b71bf201f4079806f002622d4448841102e23dd433b40038676000601e8003007e0004027805501160ca451b8c010c8600e481083d71eaa2edc05a81b518020094347902118ca02d44ad813a8007000c0128147009e00e40008801176a026c03985ef01720a742df918a809f1f74012c03300f20004065802480971c8c13984990991011e17a8485096900ee2258499002100e60198078804b00ac010cb5101150006019800080131ab425c86aa8003000c00080090042112c012803b00a20dcc35680390022019412b804b0176013c023815d023a3dca027c33d053a05741ee404b8482381201cc6ad0a9e0be4036833d032e057401c80768077155c1b986ad0076013c15b8681017600e403b815d027e016c19e403b828e0dcc0258011055e053c38c873b0e5a00ea025cf9705f2023411f8304804b112c012804b012601961b986ad002201943ee806d008e057409f8f6b0d5601a403d839c808f1ab439d84db05ee0c6c17980470729024e35682f900db0cf414e815d08a501963ee86ad00ca004412082af0db61cec7b5813e80cb0be43568473067a057439d404b86e6009435685570b920ae40258681007202ec03b8357027e016e17c84e2809717242ab86ad0646013423d84c500220904157831d0d060752010c079007a0004347800900061e54010809f00aa003c051806d0742367c5708d1506563e64201830b09520db423388930096023c2568ce71f1e0482025c627022e00940e68643007d00960cb85bf0ca2161c72082a901ce14b2010c7dd000301e401e802b00ca00ac00480030e32016c24c90130022063c04980210c4e1e5404f803f00aa380c26680f3021604b447b88eb10ae009402f80011eb2151c24a84270b4d00960048499004a123401f8627049a0364025808f017a029475284f10bd503662ab81b88127007417a833c80b701e43ca803d00da093401240218012000c0fa8f4b0b563fa417a802101b20a7406f848701260a9c02d85a8804316ac17a802081bf1cec0c387b481b316ac17a82a90041002602b87dd001102ee2e389871ca500260048025819602ea004c0790102002401f802b0f2a014c126802480a72edc02a4025899a00f404f858f019620241948361004a2fc2004c07900a630a40078003012a002406bc02b00cb2ff404b400980121d143b988050bde009a029c057007a000c04a86c500f202040158b95099a355403e88b500ca032c5fe80d9012e1c6478f844f088e014c3628d79063e035c03b40538d8a1c64029826919fa173c0ac859b021d036677e81e5012d035e0ae827e800300047df40d580021842069c0010f1d03460008d5a819f00040c040cd800203c2065c0010229032600083fc818f000491b40c58002293a061c001135102fe000834a817b00042dc40bb8002465a05cc001230102ce00091e68163000490c40af80024572056c0012391029e0009178814b000496740a3800249c2050c001091d027e000896481370004130409780022b1a04ac00104a1023e0008a0481170004565408180022aa203cc00115a5017e0008a6480ab0004545404780020f1a016c0010e81006e0008a1e801f0004528400380022ad40198001001e2afc0008003003606b413c4003801e000c015c001157d000e000801b001e000c5d08ad3000228e400090f50cae06a43ca8aa91aaa051402a802d1516011c69785690ad600ac0c14055a1ea195c0d48d55025a22dc0a288dd0276017402f83ad039212441018c81169a0d0c38a8055081a0442016d0f50cae06a46aa814510fa15bc01683ab040a3e8445d8fa9065e3cac874402da1ea195c0d48d55028a00b469e8e290b1e195c0d48ef70f9e0f5c40380b317e10196000927103ca0192024c71d03c1011e32b87d11f3a0cbc0008ad312ca2a2c0bd86f504e1006e0198001001e) (ReplayFast.packedGroup 6 0x99c20584a6800301e4005808f013e000c000814700be001c065808b18ca2dbc002813b0fba015407f8f551f2200d2000c07900560004007808a80030024001800100f202c40048021005a015a003c00b00121ab40008197007a0a1401d80770072007a002c00b037e0f5405b8403073e0304036400180261b14000868d0e7600e4027400380660054004837b00f2001c04b80610006022c06180d1015e034c3e48c5f00d60032001c015000a00fc00380971862027c3ca80030036024400e80170031007600e8079000e025c1e280cb100d005e00b8005007e1f7402a80cb2059007600b80791a2a1f7402a400380f2001401f800b011e001c04b8061002a30c4062809f00120dec12680cb16de202404e8003025a22dc00c81c500b1000e04f81bf03421d7c00140178046001e005808f002a001401f8007004e005c31380790116319404f801100360c543ee8055018e1da468a812d11e200741db8cdf205e17ac65a8082803b071481584088023002403c80cb002220242f78040802f01e4002803f0016001c045809f010203340658c65205235540a28807080e0c4c3cd8088800f0024016879500121b840058079010203346aa801d000e00ac01483c9072e00ec00b827302d100a64038bbd08cd001e03c8005007e002c0478081019a2dec6aa8015013e195c87a8053025a042c0a2858f116e2364014801b000e09241ef8dd5003243a44bd4029849a032c02c400d83be1a42002c033001a022c03c8005012e032c7a8400580f200a4006808b002a002c047809f00121f7406580551eaa03fc1998335100e34543e687cf0b3a130c0028183081a19ca014c00d0066009e0158025811601e4007c0cb16a10036013800f012e002c047809f00661f7403c80551a2a009400d8029019600345dd80ff04523d545b7805f0ec20cd47c8847e805300cc02b40258016023c013800f0fba015401980790d1e025c04f824d0196015c5dd80ff1eaa0d9c012876106660cd402f8f9103a5009e00780330047035c03c4011802208fc42440058e06018c48e8163004e00145b8827300b5003e004800f0092007401d839b1d0e011a010c049003a00ec7b98036801f0024005802d00a2012400e803b00ee0e5c01c92228017008c005808b0066008403c80cb0036003c0338b5100550086005808b062a045c019802100561f7402a80cb00f22dbc0214021819601e400580208047002c04581170046006c18a8031017e337c287802900aa00cc021c0790196319468a8bb720661f9c20340298016022c18a858f006601e40658c65176a101c014862d08dd00c6011801b00160054045809f0e1e1c4401880cb07a60f543ec802b0cae08c40218bed170601543a8846b01ba360a021c657019e2fb2018c00b01160c5404f800906f637ec81980428047093400580150116045c004803300f2032c6328bb500622d444038b6f00561d1402e806f00aa02e468a8bb7004604ec079803f113e2d2c44c902d0322073434e87f3080d01be005808b006601e40658b510fba00aa02ec70300c6133c445815f1886017435240638e0601d405640038006018a000cbaf000101b620b800080d32ea4000406789f20002032c61b0001017606d800080b735dc0004051a4ae0002027d1550001011e1458000808b2fe4000404380060dba01dcec1000100e60758000803f0d44000401787660002009c21b000100461068000801f0dac000400b80660004005800f0012008c00886ad002e2c3c0214011801601e4004800f0072006c04f802b0026017c00882a300a9004601c80110161004e00981f4801700240078039001600ec00f86ad007a014200fc009001e00e401d809500f2032c05888070e8a007a008c001009600740088046808718a401d8ca5005a10ec13f403b80021c6439d83b302ba039427b8fae807300041b58042802f00b400b40138002155c2e486c305ea0d5c3408b0f00ed002e0008095048a005c38c8013003a002c00f80db0f16173a00bc0010d861a045878ec100ee057407284f72339003e007801500f200e401f801701920114065803f00be006c02788070e8a1f7400480b1007601c4023404f818e32d4906804e808b000c01f805f00f2045c0408d5501962dac5b788070152011418c4017807200540078079002e032c001801b101217bc40387450452155c2e4803f013e045c1ab803b0fba0154816804f01aa318c055842f0ffd013e313809f001200b404b8c310122130201dc0010036002401580b1104a004c6af801d099e03d43f14017800600e401f801500f2027c08b800906f602046aa80cb16d62dbc40380170152021c3ee85e710361794015880d06dd00e6011800100f202040658b6b224a0152011d30700010046760852a801f0004004809f002a01e40078627260e00b401f8097018a004402f80c9186219cc38680cb03ca00ac3ee80c700fe32d2008c07900220c8c64e802a801f000c03c809f022e00241bd80810046017c6aa80cb10122dac4038b6f017202a4007803f1fee021c27a90310bce0dbc40d4023800201e40048e81007e032c00b8bb5100e1f742f78023016500b6000801d000a00ec13986ec8027000400e82a10a923b0438e84d28023000435c8d6b0022357c016400fa24a0002005c6c31a5100260198009011601e40078f5f0146)) (q (ReplayFast.packedGroup 2 0x440258035050a00ec03b840b008a019400f400d80060004003800b011e00fc06580090fba015402b80ff06ce00bc225804c800f00ac012800b011e000401f802b00f2027c0018009019613345fe8bb5000a201c5b7813b028a025c3a280e100d2057c445801b04522c2441282c50f9a0cd401a80f51ba2) (ReplayFast.packedGroup 1 0x66000c0058009013e023c03c8001000e00340458c65019600144038f5116de1d1404b813b095e1f7402a80571eaa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2432695 : (runProg 6 (evenMask 217) (s2432695,get4 s2432695 0) p2432695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h45 h52 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2432695 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z4027,Z858,Z858⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R Z2406 u45 45)⟩,⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4125,Z1003,Z1003⟩,Z1789,Z2583⟩,⟨⟨(R u27 Z486 27),Z3757,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u71 Z1153 71),(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3955,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1449 u157 157),Z2158,Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3257,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z4047,Z894,Z894⟩,(R u65 Z1679 65),Z2430⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3495,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,Z4141,Z1048,Z1048⟩,Z1828,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3897,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R Z1210 u96 96),(R u71 Z1994 71),Z2784⟩,⟨⟨(R u7 Z704 7),Z3971,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1482 32),Z2201,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z4080,Z931,Z931⟩,Z1722,Z2469⟩,⟨⟨Z421,Z3598,Z421,Z421⟩,⟨(R u6 Z1077 6),Z4157,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1849,Z2684⟩,⟨⟨Z574,Z3917,Z574,Z574⟩,Z1286,Z2028,Z2804⟩,⟨⟨Z746,Z3993,Z746,Z746⟩,(R Z1529 u96 96),Z2263,Z2907⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3359,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z4108,Z981,Z981⟩,Z1751,(R u57 Z2502 57)⟩,⟨⟨Z454,Z3668,Z454,Z454⟩,(R u7 Z1118 7),(R Z1900 u69 69),Z2700⟩,⟨⟨Z619,Z3933,Z619,Z619⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z2063,Z2821⟩,⟨⟨(R u1 Z800 1),Z4009,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1547 27),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z4032,Z868,Z868⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2411⟩,⟨⟨(R u71 Z310 71),Z3427,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4129,Z1019,Z1019⟩,Z1797,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z496,Z3813,Z496,Z496⟩,Z1163,(R u7 Z1962 7),Z2757⟩,⟨⟨(R u70 Z673 70),Z3959,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2167 u105 105) u122 122),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3293,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),Z4053,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1696,Z2437⟩,⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),(R Z4145 u62 62),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1833,(R u123 Z2637 123)⟩,⟨⟨Z554,Z3901,Z554,Z554⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2002 71),Z2788⟩,⟨⟨(R u71 Z717 71),(R Z3976 u62 62),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R Z2218 u105 105),Z2887⟩⟩,⟨⟨⟨Z163,Z3322,Z163,Z163⟩,⟨(R Z949 u91 91),Z4084,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1730,Z2481⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4161,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1874 u5 5) u45 45),Z2688⟩,⟨⟨Z578,(R Z3921 u45 45),Z578,Z578⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2040,Z2808⟩,⟨⟨(R u32 Z755 32),(R Z3997 u45 45),(R u32 Z755 32),(R u32 Z755 32)⟩,Z1534,Z2267,Z2911⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3376,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z4113,Z986,Z986⟩,Z1758,Z2511⟩,⟨⟨Z463,Z3691,Z463,Z463⟩,(R u7 Z1126 7),(R u6 Z1915 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z3937,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 Z2078 57),Z2830⟩,⟨⟨(R Z814 u145 145),Z4013,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u27 Z1553 27),(R (R Z2352 u45 45) u62 62),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z3242 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z4038,Z876,Z876⟩,(R u1 Z1649 1),Z2418⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,(R Z4133 u45 45),Z1032,Z1032⟩,Z1803,Z2606⟩,⟨⟨(R Z521 u91 91),Z3823,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1176,(R u7 Z1971 7),Z2766⟩,⟨⟨(R u7 Z688 7),Z3963,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,Z2181,Z2857⟩⟩,⟨⟨⟨Z88,Z3304,Z88,Z88⟩,⟨(R u27 Z907 27),Z4057,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1704,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z382 1),Z3521,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z4149,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1839,Z2676⟩,⟨⟨Z565,Z3905,Z565,Z565⟩,(R u57 (R u27 Z1229 27) 57),Z2011,Z2793⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2253,Z2896⟩⟩,⟨⟨⟨Z189,Z3326,Z189,Z189⟩,⟨Z954,(R Z4088 u62 62),Z954,Z954⟩,Z1741,(R Z2485 u110 110)⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4166,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1881,Z2692⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3925,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1318 u89 89) u122 122),Z2048,Z2812⟩,⟨⟨Z778,Z4001,Z778,Z778⟩,(R u32 Z1538 32),Z2272,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3384,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4117,Z994,Z994⟩,Z1769,Z2560⟩,⟨⟨Z471,Z3742,Z471,Z471⟩,(R Z1132 u151 151),(R u6 Z1923 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u6 Z641 6),Z3942,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,Z2122,Z2835⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4018,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1582 u91 91) u96 96),Z2387,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4042,Z884,Z884⟩,(R u1 Z1656 1),Z2422⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,(R Z4137 u45 45),Z1039,Z1039⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,Z1190,(R u7 Z1978 7),Z2780⟩,⟨⟨(R u7 Z697 7),Z3967,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3314 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z916 27),(R Z4061 u62 62),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1715,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u65 Z396 65),Z3546,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4153,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1845,Z2680⟩,⟨⟨Z569,Z3911,Z569,Z569⟩,(R u57 Z1235 57),Z2019,Z2800⟩,⟨⟨(R u71 Z732 71),Z3987,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2258,Z2902⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3352,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R Z4104 u45 45),(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,Z1745,(R u57 Z2493 57)⟩,⟨⟨Z448,Z3651,Z448,Z448⟩,Z1105,Z1889,Z2696⟩,⟨⟨Z612,Z3929,Z612,Z612⟩,(R u27 Z1333 27),Z2059,Z2817⟩,⟨⟨(R Z790 u96 96),Z4005,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1543 32),Z2317,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,(R Z4121 u62 62),Z999,Z999⟩,Z1775,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z478,Z3749,Z478,Z478⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3947,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1426 u91 91) u96 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2839⟩,⟨⟨Z850,(R Z4023 u45 45),Z850,Z850⟩,(R u32 Z1589 32),Z2392,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3231,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z4028,Z860,Z860⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R Z2408 u45 45)⟩,⟨⟨(R u71 Z303 71),Z3422,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4126,Z1004,Z1004⟩,Z1794,Z2586⟩,⟨⟨Z487,Z3773,Z487,Z487⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2753⟩,⟨⟨(R u70 Z664 70),Z3956,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3261 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z4049,Z896,Z896⟩,(R (R Z1687 u105 105) u113 113),Z2433⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3496,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z4142,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1830,(R u123 Z2625 123)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3898,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R Z1213 u96 96),(R u71 Z1997 71),Z2785⟩,⟨⟨(R u7 Z706 7),Z3972,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1483 32),(R u123 Z2202 123),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨Z937,(R Z4081 u45 45),Z937,Z937⟩,Z1724,Z2470⟩,⟨⟨Z424,Z3599,Z424,Z424⟩,⟨(R Z1079 u150 150),Z4158,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1850,Z2685⟩,⟨⟨Z575,Z3918,Z575,Z575⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2033,Z2805⟩,⟨⟨(R u32 Z749 32),Z3994,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1530 u96 96),Z2264,Z2908⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3372,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z4109,Z982,Z982⟩,Z1752,(R u57 Z2503 57)⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,(R u7 Z1120 7),(R Z1901 u69 69),Z2701⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u57 Z2067 57),Z2823⟩,⟨⟨(R u1 Z804 1),Z4010,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,(R (R Z2328 u105 105) u125 125),(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4034,Z872,Z872⟩,Z1640,Z2412⟩,⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,(R Z4130 u62 62),Z1022,Z1022⟩,Z1798,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,(R u32 Z1168 32),(R u7 Z1965 7),Z2759⟩,⟨⟨(R u70 Z676 70),Z3960,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3298,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,(R Z4054 u45 45),Z902,Z902⟩,Z1698,Z2439⟩,⟨⟨(R u1 Z376 1),Z3505,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z4146,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1836,(R Z2643 u113 113)⟩,⟨⟨Z562,Z3902,Z562,Z562⟩,(R u57 Z1223 57),(R u71 Z2003 71),Z2790⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1492 32),Z2250,Z2890⟩⟩,⟨⟨⟨Z164,Z3323,Z164,Z164⟩,⟨(R Z950 u91 91),Z4085,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1731,(R Z2482 u110 110)⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,⟨(R u70 Z1093 70),(R Z4163 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1876 u5 5) u45 45),Z2689⟩,⟨⟨Z579,(R Z3922 u45 45),Z579,Z579⟩,Z1307,Z2042,Z2809⟩,⟨⟨(R u32 Z758 32),(R Z3998 u45 45),(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 (R u27 Z1535 27) 32),Z2268,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3378,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z988,(R Z4114 u45 45),Z988,Z988⟩,Z1760,Z2541⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,(R u7 Z1127 7),(R u6 Z1918 6),(R Z2723 u181 181)⟩,⟨⟨Z633,Z3938,Z633,Z633⟩,Z1415,(R u57 Z2080 57),Z2832⟩,⟨⟨(R u65 Z821 65),Z4014,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,(R (R Z2353 u45 45) u62 62),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 Z3243 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,(R Z4039 u45 45),Z878,Z878⟩,(R u1 Z1650 1),Z2419⟩,⟨⟨Z315,Z3469,Z315,Z315⟩,⟨Z1034,(R Z4134 u45 45),Z1034,Z1034⟩,Z1812,Z2607⟩,⟨⟨(R Z525 u91 91),Z3824,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u32 Z1178 32),(R u7 Z1973 7),(R Z2775 u62 62)⟩,⟨⟨(R u7 Z691 7),Z3964,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2183,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3307,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z909 27),Z4058,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1705,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z383 1),Z3522,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),Z4150,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1840,Z2677⟩,⟨⟨Z566,Z3906,Z566,Z566⟩,(R u57 (R u27 Z1231 27) 57),Z2014,Z2794⟩,⟨⟨(R u71 Z727 71),Z3982,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2254,Z2897⟩⟩,⟨⟨⟨Z190,Z3327,Z190,Z190⟩,⟨Z957,Z4089,Z957,Z957⟩,Z1742,Z2486⟩,⟨⟨Z442,Z3644,Z442,Z442⟩,⟨(R u70 Z1100 70),(R Z4167 u62 62),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,Z2693⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3926,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1319 u89 89) u122 122),Z2049,Z2813⟩,⟨⟨(R Z786 u96 96),Z4002,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 (R u27 Z1539 27) 32),Z2273,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3385,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4118,Z995,Z995⟩,Z1772,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z472,Z3743,Z472,Z472⟩,(R u71 Z1139 71),(R u6 Z1924 6),Z2729⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1422 u91 91) u96 96),Z2124,Z2836⟩,⟨⟨Z845,Z4020,Z845,Z845⟩,(R (R Z1583 u91 91) u96 96),Z2388,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 Z3254 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z4043,Z886,Z886⟩,(R Z1661 u161 161),Z2424⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3488,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,(R (R Z4138 u45 45) u62 62),Z1041,Z1041⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,Z1193,(R u71 Z1988 71),Z2781⟩,⟨⟨(R u7 Z700 7),Z3968,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3315 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4062,Z921,Z921⟩,Z1716,Z2466⟩,⟨⟨(R u65 Z399 65),Z3547,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4154,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1846,Z2681⟩,⟨⟨Z570,Z3912,Z570,Z570⟩,Z1269,Z2022,Z2801⟩,⟨⟨Z735,Z3988,Z735,Z735⟩,Z1525,Z2260,Z2903⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3353,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4105,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,Z1746,(R u57 Z2496 57)⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,Z1110,Z1890,Z2697⟩,⟨⟨Z613,Z3930,Z613,Z613⟩,(R u27 Z1334 27),Z2060,Z2818⟩,⟨⟨Z792,Z4006,Z792,Z792⟩,(R u32 Z1544 32),(R (R (R Z2323 u105 105) u110 110) u125 125),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3412,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4122,Z1000,Z1000⟩,Z1778,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u27 Z480 27),Z3752,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1148 71),(R u70 Z1938 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3948,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2840⟩,⟨⟨Z852,Z4024,Z852,Z852⟩,(R u32 Z1590 32),Z2399,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,(R Z4030 u62 62),Z863,Z863⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2409⟩,⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1011,Z4127,Z1011,Z1011⟩,Z1795,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u27 Z490 27),Z3810,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1156 71),(R Z1952 u110 110),Z2754⟩,⟨⟨(R u70 Z667 70),Z3957,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2165 u105 105) u110 110),Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3291,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z4051,Z897,Z897⟩,Z1693,Z2434⟩,⟨⟨Z368,Z3498,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4143,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1831,(R u123 Z2629 123)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3899,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R Z1214 u96 96),(R u71 Z1999 71),Z2786⟩,⟨⟨(R Z709 u143 143),Z3974,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u32 Z1484 32),(R u123 Z2215 123),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨(R Z945 u91 91),Z4082,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1725,Z2471⟩,⟨⟨Z425,Z3602,Z425,Z425⟩,⟨(R u70 Z1086 70),Z4159,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1851,Z2686⟩,⟨⟨Z576,Z3919,Z576,Z576⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),Z2034,Z2806⟩,⟨⟨(R u32 Z751 32),Z3995,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1531 u96 96),Z2265,Z2909⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3373,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,(R Z4111 u62 62),Z984,Z984⟩,Z1754,(R u57 Z2505 57)⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,(R u7 Z1122 7),Z1905,Z2713⟩,⟨⟨Z625,(R Z3935 u62 62),Z625,Z625⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u57 Z2072 57),Z2824⟩,⟨⟨(R u1 Z806 1),(R Z4011 u62 62),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,Z2340,(R u123 Z3084 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4036,Z873,Z873⟩,(R u1 Z1644 1),Z2414⟩,⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4131,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨Z504,Z3817,Z504,Z504⟩,(R u32 Z1172 32),(R u7 Z1967 7),Z2760⟩,⟨⟨(R Z682 u110 110),(R Z3961 u45 45),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1456,(R (R Z2169 u110 110) u122 122),Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3301,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z4055,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1699,Z2444⟩,⟨⟨(R u1 Z377 1),Z3517,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4147,Z1057,Z1057⟩,Z1837,Z2674⟩,⟨⟨Z563,Z3903,Z563,Z563⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z2791⟩,⟨⟨(R u71 Z721 71),Z3978,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1493 32),Z2251,Z2891⟩⟩,⟨⟨⟨Z187,Z3324,Z187,Z187⟩,⟨Z951,Z4086,Z951,Z951⟩,Z1733,(R Z2483 u110 110)⟩,⟨⟨Z434,Z3639,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4164,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1878 u5 5) u45 45),Z2690⟩,⟨⟨Z580,Z3923,Z580,Z580⟩,Z1312,Z2043,Z2810⟩,⟨⟨Z761,Z3999,Z761,Z761⟩,(R u32 Z1536 32),Z2269,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3380,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z4115,Z990,Z990⟩,Z1763,Z2548⟩,⟨⟨Z468,Z3699,Z468,Z468⟩,(R u7 Z1129 7),(R u6 Z1920 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u6 Z635 6),Z3940,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,(R Z2086 u45 45),Z2833⟩,⟨⟨(R u65 Z824 65),Z4015,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,(R (R Z2354 u45 45) u62 62),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 Z3244 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z4040,Z880,Z880⟩,(R u1 Z1653 1),Z2420⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,(R Z4135 u45 45),Z1035,Z1035⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2610⟩,⟨⟨(R Z526 u91 91),Z3825,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1181 32),(R u7 Z1976 7),(R Z2777 u62 62)⟩,⟨⟨(R u7 Z694 7),Z3965,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),Z2185,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3312 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z4059,Z911,Z911⟩,Z1707,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),(R Z4151 u62 62),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1841,Z2678⟩,⟨⟨Z567,Z3907,Z567,Z567⟩,(R u57 (R u27 Z1232 27) 57),Z2016,Z2796⟩,⟨⟨(R u71 Z729 71),Z3983,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2256,Z2899⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3328,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z4102,Z963,Z963⟩,Z1743,(R Z2487 u110 110)⟩,⟨⟨Z443,Z3645,Z443,Z443⟩,(R u70 Z1102 70),Z1884,Z2694⟩,⟨⟨Z609,Z3927,Z609,Z609⟩,(R (R Z1320 u89 89) u122 122),Z2051,Z2814⟩,⟨⟨Z787,Z4003,Z787,Z787⟩,(R u32 (R u27 Z1540 27) 32),Z2274,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3386,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4119,Z996,Z996⟩,Z1773,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z3745,Z474,Z474⟩,(R u71 Z1142 71),(R u6 Z1925 6),Z2736⟩,⟨⟨(R u6 Z647 6),Z3945,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1423 u91 91) u96 96),Z2126,Z2837⟩,⟨⟨Z847,Z4021,Z847,Z847⟩,(R (R Z1585 u91 91) u96 96),Z2389,Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 Z3255 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z4044,Z889,Z889⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3489,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,(R Z4139 u45 45),Z1043,Z1043⟩,Z1826,(R (R Z2617 u52 52) u179 179)⟩,⟨⟨Z532,Z3895,Z532,Z532⟩,Z1196,(R u71 Z1991 71),Z2782⟩,⟨⟨(R u7 Z701 7),Z3969,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3316 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z4078,Z925,Z925⟩,Z1720,Z2467⟩,⟨⟨(R u65 Z405 65),Z3548,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1847,Z2682⟩,⟨⟨Z572,Z3915,Z572,Z572⟩,Z1274,Z2023,Z2802⟩,⟨⟨Z739,Z3991,Z739,Z739⟩,Z1526,Z2261,Z2904⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3355,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4106,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,Z1748,(R u57 Z2497 57)⟩,⟨⟨Z451,Z3663,Z451,Z451⟩,(R u7 Z1113 7),Z1892,Z2698⟩,⟨⟨Z616,Z3931,Z616,Z616⟩,(R u27 Z1336 27),Z2061,Z2819⟩,⟨⟨(R u1 Z795 1),Z4007,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1545 27),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,(R Z4123 u45 45),Z1001,Z1001⟩,Z1780,Z2579⟩,⟨⟨Z481,Z3754,Z481,Z481⟩,(R u71 Z1150 71),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3951,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1430,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2841⟩,⟨⟨Z854,Z4025,Z854,Z854⟩,(R u32 Z1595 32),Z2401,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z4031,Z866,Z866⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2410⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4128,Z1013,Z1013⟩,Z1796,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u27 Z493 27),Z3811,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1158,Z1958,Z2756⟩,⟨⟨(R u70 Z670 70),Z3958,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3292,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z4052,Z898,Z898⟩,Z1695,Z2435⟩,⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z4144,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1832,Z2630⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3900,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R Z1215 u96 96),(R u71 Z2000 71),Z2787⟩,⟨⟨(R u71 Z714 71),(R Z3975 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R u123 Z2216 123),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨(R Z948 u91 91),Z4083,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1727,Z2480⟩,⟨⟨Z428,Z3613,Z428,Z428⟩,⟨(R u70 Z1089 70),(R Z4160 u62 62),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,Z2687⟩,⟨⟨Z577,Z3920,Z577,Z577⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2035,Z2807⟩,⟨⟨Z752,Z3996,Z752,Z752⟩,(R Z1533 u96 96),Z2266,Z2910⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3375,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z985,Z4112,Z985,Z985⟩,Z1757,(R u57 Z2506 57)⟩,⟨⟨Z460,Z3690,Z460,Z460⟩,(R u7 Z1124 7),(R u6 Z1912 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z627 u69 69),(R Z3936 u62 62),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u57 Z2074 57),Z2829⟩,⟨⟨(R u1 Z808 1),(R Z4012 u62 62),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1552 27),Z2342,(R u123 Z3085 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4037,Z875,Z875⟩,(R u1 Z1647 1),Z2416⟩,⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),(R Z4132 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1800,Z2594⟩,⟨⟨Z513,Z3821,Z513,Z513⟩,(R u32 Z1174 32),(R u7 Z1968 7),Z2765⟩,⟨⟨Z686,(R Z3962 u45 45),Z686,Z686⟩,Z1457,Z2170,Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3302,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z4056,Z905,Z905⟩,Z1701,Z2450⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4148,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1838,Z2675⟩,⟨⟨Z564,Z3904,Z564,Z564⟩,(R u57 Z1226 57),Z2005,Z2792⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1506 u62 62),Z2252,Z2892⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z952,Z4087,Z952,Z952⟩,Z1736,(R Z2484 u110 110)⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,⟨(R u70 Z1097 70),(R Z4165 u62 62),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,Z2691⟩,⟨⟨Z581,Z3924,Z581,Z581⟩,(R (R Z1317 u89 89) u122 122),Z2045,Z2811⟩,⟨⟨Z772,Z4000,Z772,Z772⟩,(R u32 Z1537 32),Z2270,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3382,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z4116,Z992,Z992⟩,Z1768,Z2551⟩,⟨⟨Z469,Z3706,Z469,Z469⟩,(R u7 Z1130 7),(R u6 Z1921 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u6 Z638 6),Z3941,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,Z2117,Z2834⟩,⟨⟨(R u65 Z830 65),Z4016,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1581 u91 91) u96 96),Z2382,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3245,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4041,Z882,Z882⟩,(R u1 Z1655 1),Z2421⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3471,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,(R Z4136 u45 45),Z1037,Z1037⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2613⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,Z1186,(R u7 Z1977 7),(R Z2778 u62 62)⟩,⟨⟨(R u7 Z695 7),Z3966,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1477 u89 89) u125 125),Z2188,Z2862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3313 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z913 27),Z4060,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1710,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z391 u137 137),Z3545,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1069 6),Z4152,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1842,Z2679⟩,⟨⟨Z568,Z3908,Z568,Z568⟩,(R u57 Z1234 57),Z2017,Z2797⟩,⟨⟨(R u71 Z730 71),Z3984,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2257,Z2900⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3351,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4103,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1744,(R u57 Z2490 57)⟩,⟨⟨Z446,Z3649,Z446,Z446⟩,(R u70 Z1103 70),Z1886,Z2695⟩,⟨⟨Z610,Z3928,Z610,Z610⟩,(R Z1321 u122 122),Z2054,Z2815⟩,⟨⟨(R Z789 u96 96),Z4004,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 (R u27 Z1541 27) 32),Z2275,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3388,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4120,Z998,Z998⟩,Z1774,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u27 Z477 27),Z3746,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1144 71),(R Z1926 u166 166),Z2742⟩,⟨⟨(R u6 Z648 6),Z3946,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1424 u91 91) u96 96),Z2135,Z2838⟩,⟨⟨Z849,Z4022,Z849,Z849⟩,(R Z1586 u91 91),Z2390,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 Z3256 123),Z35,Z35⟩,⟨Z892,(R Z4046 u62 62),Z892,Z892⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z4140,Z1045,Z1045⟩,Z1827,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z538,Z3896,Z538,Z538⟩,Z1202,(R u71 Z1993 71),Z2783⟩,⟨⟨(R u7 Z703 7),Z3970,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z4079,Z928,Z928⟩,Z1721,Z2468⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3550,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),(R Z4156 u62 62),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1848,Z2683⟩,⟨⟨Z573,Z3916,Z573,Z573⟩,Z1277,Z2025,Z2803⟩,⟨⟨(R u32 Z745 32),Z3992,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1528 u96 96),Z2262,Z2906⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3357,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,Z4107,Z980,Z980⟩,Z1749,(R u57 Z2499 57)⟩,⟨⟨Z453,Z3665,Z453,Z453⟩,(R u7 Z1116 7),Z1895,Z2699⟩,⟨⟨Z618,Z3932,Z618,Z618⟩,(R u27 Z1339 27),Z2062,Z2820⟩,⟨⟨(R u1 Z798 1),Z4008,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1546 27),(R (R Z2326 u110 110) u125 125),(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4124,Z1002,Z1002⟩,Z1784,Z2580⟩,⟨⟨(R u27 Z484 27),Z3756,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1152 71),(R u70 Z1944 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z656 u142 142),Z3952,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1442,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2843⟩,⟨⟨Z856,Z4026,Z856,Z856⟩,(R u32 Z1601 32),(R Z2404 u45 45),(R (R Z3210 u110 110) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2432695 ok2432695)
