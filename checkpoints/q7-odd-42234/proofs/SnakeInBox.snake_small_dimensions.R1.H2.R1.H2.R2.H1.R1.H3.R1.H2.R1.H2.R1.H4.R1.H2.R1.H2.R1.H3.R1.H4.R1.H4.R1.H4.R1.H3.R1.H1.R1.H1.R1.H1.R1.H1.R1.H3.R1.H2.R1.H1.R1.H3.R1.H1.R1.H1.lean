import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 10200875032) (lf 15235080355) (lf 15235080355)) (lf 106115557171361) (lf 9298167940976811344076)) (node (node (lf 9961593105864873607174) (lf 3457353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 15301640264) (lf 4094009387) (lf 4094009387)) (lf 1477224663142137864) (lf 7181475939)) (node (node (lf 7822230220957885309060) (lf 3391859) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608782372) (lf 15101206735) (lf 1639378441197944876)) (node (node (lf 10805813403) (lf 17046741118) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 136903762026649) (lf 16980345020))) (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1572904) (lf 99517413499043) (lf 99517413499043)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 1187977) (lf 3277139) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 15705227370) (lf 3288719399) (lf 3288719399)) (lf 981897982156300482) (lf 6778806309)) (node (node (lf 18143619768329) (lf 3391869) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163456660) (lf 14430134419) (lf 140203773485231)) (node (node (lf 2080595991) (lf 14227767303) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 12765570287405265141786) (lf 1148553160883421374))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 11208507526) (lf 119858847760436) (lf 11208507526) (lf 11208507526)) (lf 55531042021443) (lf 8265145767599913156766)) (node (node (lf 14161191059) (lf 3342687) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 196819964149798)) (node (node (lf 7969822186296669536392) (lf 1187845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 121510599237829) (lf 2023651)) (node (node (lf 14966841503) (lf 17046683655) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 53332555817037) (lf 3178761))) (node (node (node (lf 1286289) (lf 3195197) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 138550948364346) (lf 96218878664867) (lf 96218878664867)) (lf 1026937276964839556) (lf 123710025212065)) (node (node (lf 83417800140907063963435012) (lf 3506535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 483379) (lf 14027448519) (lf 131407411962027)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 135804653068439) (lf 25233924152)) (node (node (lf 8264866511433774596240) (lf 1753105) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 123709890978005) (lf 3178773)))) (node (node (node (node (lf 548871) (lf 3211553) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 10201137176) (lf 1351717) (lf 1351717)) (lf 869299194305118384) (lf 9298154428528259072156)) (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 17046683720) (lf 4094009381) (lf 4094009381)) (lf 58829979607107) (lf 811075)) (node (node (lf 10256524826167014998022) (lf 3539315) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363464596172608667668) (lf 6107603027) (lf 7449960495)) (node (node (lf 10805813397) (lf 10200743943) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 1117012018962530456) (lf 210015244632158))) (node (node (node (lf 73733) (lf 3506473) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 14630469672) (lf 810742502000967812) (lf 810742502000967812)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 123159932829786) (lf 4228243499) (lf 4228243499)) (lf 5436448843) (lf 128108474425541)) (node (node (lf 10330428900450345598984) (lf 3506557) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1396149973103820838) (lf 51132995625029) (lf 16040730801)) (node (node (lf 6375596055) (lf 14630469639) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 121510733439131) (lf 3219847))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145828) (lf 136351522422836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042086981) (lf 9371950412022486253726)) (node (node (lf 12013756563) (lf 3490145) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 16712016101)) (node (node (lf 32437673631771) (lf 10201636888) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703129) (lf 990910679573217476) (lf 1859763)) (node (node (lf 53328528777241) (lf 327697) (lf 53328528777241) (lf 53328528777241)) (lf 4228341807) (lf 68725718605909) (lf 3244301))) (node (node (node (lf 1417349) (lf 3309887) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 1753280) (lf 129204227498147) (lf 129204227498147)) (lf 12027628456416746422278) (lf 123709890961617)) (node (node (lf 99516071190675) (lf 3539307) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 14966972619) (lf 130857656139946)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 9076798002144061571222) (lf 136904835801273)) (node (node (lf 2617548835) (lf 15033171985) (lf 2617548835) (lf 2617548835)) (lf 1144019871287689390) (lf 121510733455565) (lf 3162391)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 123155503644696) (lf 55528894275619) (lf 55528894275619)) (lf 869298094524989600) (lf 69825498701915)) (node (node (lf 1695903) (lf 3359055) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 125358553464916) (lf 11611234469) (lf 11611234469)) (lf 129206509478091) (lf 15772459235)) (node (node (lf 118208171532435) (lf 3424633) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447589) (lf 6107586579) (lf 8523735087)) (node (node (lf 14832345237) (lf 12080021511) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 52233044189211) (lf 140204310388959))) (node (node (node (lf 1122437) (lf 3244331) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 16643981352) (lf 1368103) (lf 1368103)) (lf 15235342531) (lf 122610245099727)) (node (node (lf 5570207763) (lf 3359067) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 138553095848026) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 127558718603460)) (node (node (lf 101715631349911) (lf 3408255) (lf 101715631349911) (lf 101715631349911)) (lf 1396149972701069334) (lf 1531274456545771540) (lf 130857454665904)) (node (node (lf 10805829783) (lf 15301640199) (lf 10805829783) (lf 10805829783)) (lf 139101174472885) (lf 122610245001371) (lf 3326211))) (node (node (node (lf 79174032212100) (lf 3506487) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 12482838586) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 53332555735073)) (node (node (lf 29138736029715) (lf 3424613) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460911) (lf 139654889193596) (lf 12953460911) (lf 12953460911)) (lf 7449747535) (lf 7449960491)) (node (node (lf 10404224882845128286226) (lf 12080685108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565532881048) (lf 990909030104334484) (lf 16712130775)) (node (node (lf 106113677910169) (lf 12482723857) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705567) (lf 53332555767885) (lf 3162383))) (node (node (node (lf 1679533) (lf 3195205) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 15705047146) (lf 129205167055019) (lf 129205167055019)) (lf 117661570228358) (lf 1013431976714764496)) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (lf 12550824099) (lf 16040845519) (lf 8389484645)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 123709622509781) (lf 1121531562716496056)) (node (node (lf 2886000675) (lf 15704342545) (lf 2886000675) (lf 2886000675)) (lf 1144019321196232862) (lf 139103053766813) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (lf 5570601027) (lf 69825364451407)) (node (node (lf 139273) (lf 3342673) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 120410416439491) (lf 15772442787)) (node (node (lf 963857191810515078) (lf 3539321) (lf 963857191810515078) (lf 963857191810515078)) (lf 846777897163571364) (lf 14295916739) (lf 16040943791)) (node (node (lf 2214846491) (lf 1572871) (lf 2214846491) (lf 2214846491)) (lf 11658900734477227884572) (lf 12765570287955625001034) (lf 140204243271902))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 12886376500) (lf 3154452519) (lf 3154452519)) (lf 1613893) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3178845) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 761933) (lf 127558718357668)) (node (node (lf 119307817394325) (lf 3539327) (lf 119307817394325) (lf 119307817394325)) (lf 8120639541) (lf 121510599237843) (lf 811091)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 990912328639266970) (lf 3482023))) (node (node (node (lf 368669) (lf 3440955) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 123157785346106) (lf 58827831861283) (lf 58827831861283)) (lf 954875284410613892) (lf 1585320401457250336)) (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (lf 434227) (lf 7449731143) (lf 61030076801099)) (node (node (lf 102814874558611) (lf 1572997) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 135804250415303) (lf 3080313)) (node (node (lf 123705863938201) (lf 589841) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405487) (lf 68725987057693) (lf 3293455))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 14227767368) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1477224663142154308) (lf 1013431976446263456)) (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 53331750395977) (lf 8389484589)) (node (node (lf 4093911069) (lf 16644087928) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 123709622509721) (lf 208915598639164)) (node (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 106115691389105) (lf 139103322218701) (lf 3490073))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 98966247473176) (lf 12013887651) (lf 12013887651)) (lf 106115557105825) (lf 8265136760400524181660)) (node (node (lf 1302673) (lf 3490121) (lf 1302673) (lf 1302673)) (node (lf 368683) (lf 15704342600) (lf 368683) (lf 368683)) (lf 1663051) (lf 6778806339)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 15101206733) (lf 1957999)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 136904298930329) (lf 16980345020))) (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 589864) (lf 125905692565667) (lf 125905692565667)) (lf 5570650179) (lf 140202833862875)) (node (node (lf 1319057) (lf 3342675) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 16644751480) (lf 4228259887) (lf 4228259887)) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 18143619751945) (lf 3416479) (lf 18143619751945) (lf 18143619751945)) (lf 4228276263) (lf 14698569923) (lf 1144045712696787118)) (node (node (lf 4228112411) (lf 14228185172) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 122610379350227) (lf 3162371))) (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 11678310534) (lf 123157382692916) (lf 11678310534) (lf 11678310534)) (lf 46734412161093) (lf 9371954918371161194654)) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 196819158614054)) (node (node (lf 7969822190145161576584) (lf 1089553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119913) (lf 121510599237781) (lf 2023635)) (node (node (lf 8191210140627843104918) (lf 17046757502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298010295745849426076) (lf 68725987057755) (lf 3211529))) (node (node (node (lf 1417361) (lf 3277117) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 139650460008506) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 123710025179345)) (node (node (lf 83418980732527781374738436) (lf 3539303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417827) (lf 14966989007) (lf 131407411765419)) (node (node (lf 120409073901723) (lf 1753093) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 135804116066455) (lf 136905775456473)) (node (node (lf 8265006124671624773776) (lf 1753233) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866543) (lf 123709890977997) (lf 3195157)))) (node (node (node (node (lf 286739) (lf 3244321) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 116558433779736) (lf 24741763391523) (lf 24741763391523)) (lf 869299194305118368) (lf 9298167940976408625308)) (node (node (lf 1433735) (lf 3244363) (lf 1433735) (lf 1433735)) (node (lf 368677) (lf 14363033684) (lf 368677) (lf 368677)) (lf 12175256455500821782594) (lf 811043)) (node (node (lf 87421443301523) (lf 3252619) (lf 87421443301523) (lf 87421443301523)) (lf 101716973740197) (lf 5704933443) (lf 69826438324303)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 1117015867454570648) (lf 210015244632126))) (node (node (node (lf 172037) (lf 3522857) (lf 172037) (lf 172037)) (node (lf 1026915284114751620) (lf 15033172008) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14161584323) (lf 123710025162911)) (node (node (lf 1543675923) (lf 3473749) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 125358956118106) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 128108474425509)) (node (node (lf 10330428900450345582600) (lf 3539325) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1396149973103820822) (lf 51132995624981) (lf 15638077617)) (node (node (lf 6375858207) (lf 14630838362) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 121510733373595) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 138550545711156) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926090784102505085681668) (lf 1843297)) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879504) (lf 139653681234026) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 5436465227) (lf 16644907236)) (node (node (lf 50031738724379) (lf 327685) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 8117540287063797563540) (lf 1728691)) (node (node (lf 10625473221738958618640) (lf 1187880) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341791) (lf 51133398294557) (lf 3260685))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 14631305306) (lf 129205167038635) (lf 129205167038635)) (lf 118211393151171) (lf 123709890961569)) (node (node (lf 117108257235091) (lf 3178861) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 16040714443) (lf 130857655943338)) (node (node (lf 981886983818403986) (lf 15033171973) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559979) (lf 9076770979996205891734) (lf 136905708339416)) (node (node (lf 2885984291) (lf 15033573472) (lf 2885984291) (lf 2885984291)) (lf 1144019871287689374) (lf 139103053766869) (lf 3211543)))) (node (node (node (node (lf 1204357) (lf 3424547) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 125354526933016) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 53332690034719)) (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 128657088397396) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 15369789635)) (node (node (lf 711652314142883974) (lf 3449251) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447573) (lf 12470404363979179180050) (lf 13503584176538449985582)) (node (node (lf 14832607389) (lf 12080701492) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 51133398278171) (lf 140204310388927))) (node (node (node (lf 1220741) (lf 3260715) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 16912449576) (lf 2751782947) (lf 2751782947)) (lf 14161633475) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3391835) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 139652607492186) (lf 11879702699) (lf 11879702699)) (lf 663629) (lf 127558718603428)) (node (node (lf 119307817394327) (lf 3441023) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 1531270608053633044) (lf 15973613744)) (node (node (lf 12819112095) (lf 15301927012) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 999920078253867210) (lf 3350935))) (node (node (node (lf 237585) (lf 3522871) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 1585320401457348688)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 6375989323) (lf 7181459531)) (node (node (lf 10404368998033204142098) (lf 12482723845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136352328261812) (lf 990910679573102740) (lf 17114783959)) (node (node (lf 123705863954585) (lf 12483436602) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 68725987057749) (lf 3211535))) (node (node (node (lf 918828892453732484) (lf 3227973) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 16644571256) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 99516339658901) (lf 3162479) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 8781650092566125297862) (lf 7181475917)) (node (node (lf 4093878299) (lf 15704342533) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 136903762043093) (lf 136904768684216)) (node (node (lf 6644129827) (lf 15704662122) (lf 6644129827) (lf 6644129827)) (lf 106115691421881) (lf 123709890928845) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 139648178307096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644342851) (lf 69825364451359)) (node (node (lf 270353) (lf 3162451) (lf 270353) (lf 270353)) (node (lf 846773498580123812) (lf 14631485530) (lf 846773498580123812) (lf 846773498580123812)) (lf 129206509461699) (lf 1053967672365564066)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 14295916691) (lf 17114718415)) (node (node (lf 2214846487) (lf 1572999) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 12765570287955625000986) (lf 140204243271870))) (node (node (node (lf 73735) (lf 3309873) (lf 73735) (lf 73735)) (node (lf 335911) (lf 12080185396) (lf 335911) (lf 335911)) (lf 46734143692867) (lf 140202699579599)) (node (node (lf 82814444134824463330082835) (lf 3277149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 7449894951)) (node (node (lf 119309428007061) (lf 1105925) (lf 119309428007061) (lf 119309428007061)) (lf 3825541145) (lf 119311307530437) (lf 811059)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 999919527894007962) (lf 3514795))) (node (node (node (lf 630813) (lf 3506491) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 125356808634426) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026932878448541828) (lf 1585320401323032608)) (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 7449862223) (lf 61030076801067)) (node (node (lf 120407060603027) (lf 589829) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399003) (lf 135804250415255) (lf 25233924152)) (node (node (lf 123708011454621) (lf 1187912) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 68725718556749) (lf 3326223))) (node (node (node (lf 253959) (lf 3375433) (lf 253959) (lf 253959)) (node (lf 1053944579064422562) (lf 1753160) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101424440460528091144) (lf 1013430876934635680)) (node (node (lf 6641530511650192507012) (lf 3342703) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834773) (lf 12396576851988690042896) (lf 8389435469)) (node (node (lf 4093878293) (lf 16912449541) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 136903762043033) (lf 2072796)) (node (node (lf 15235063971) (lf 16912621692) (lf 15235063971) (lf 15235063971)) (lf 106115691389089) (lf 139103322218653) (lf 3522841))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 102264782405656) (lf 15235113123) (lf 15235113123)) (lf 106115288670369) (lf 9298167940976811344028)) (node (node (lf 1433745) (lf 3539273) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 16643981384) (lf 3288703013) (lf 3288703013)) (lf 58829979623499) (lf 6778806307)) (node (node (lf 1677910035) (lf 3473779) (lf 1677910035) (lf 1677910035)) (lf 11363446580124630417428) (lf 1008921229322190992) (lf 8523735147)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 1117015867454570708) (lf 2089087))) (node (node (node (lf 873787397950718084) (lf 3424553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 14227767336) (lf 125906229436579) (lf 125906229436579)) (lf 6644392003) (lf 123710025195679)) (node (node (lf 1450129) (lf 3375445) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 16913186940) (lf 7449485359) (lf 7449485359)) (lf 1053962173398212802) (lf 6778560549)) (node (node (lf 10330428900450345598996) (lf 3441021) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3422871575) (lf 14698569875) (lf 16040927441)) (node (node (lf 6375596059) (lf 1753095) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 122610379350219) (lf 3187075))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 125356405981236) (lf 95668720124038) (lf 95668720124038)) (lf 55530505183301) (lf 9371954918371161129118)) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 196819963920422)) (node (node (lf 7969822190145161560200) (lf 1187973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 119311307415701) (lf 2023603)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 9298023808193998979228) (lf 53332555816989) (lf 3178765))) (node (node (node (lf 1679505) (lf 3309885) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 1572936) (lf 129204361732267) (lf 129204361732267)) (lf 4899528771) (lf 123710025179297)) (node (node (lf 83418980840616371454885892) (lf 3391851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 417811) (lf 16040730831) (lf 129207851638955)) (node (node (lf 120409073868947) (lf 1753221) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 9076798002144061571270) (lf 136905775456441)) (node (node (lf 8265006124671490523280) (lf 14630469649) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866527) (lf 139103322218715) (lf 3227925)))) (node (node (node (node (lf 548883) (lf 3277089) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 14362542104) (lf 29139809902627) (lf 29139809902627)) (lf 869299194305052832) (lf 1826911)) (node (node (lf 1695879) (lf 3260747) (lf 1695879) (lf 1695879)) (node (lf 499757) (lf 119860995244116) (lf 499757) (lf 499757)) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 118207768879251) (lf 3375481) (lf 118207768879251) (lf 118207768879251)) (lf 103915996995749) (lf 5704933395) (lf 69826438324271)) (node (node (lf 14832378013) (lf 327687) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 1117015867454554264) (lf 210015244501054))) (node (node (node (lf 303109) (lf 3162411) (lf 303109) (lf 303109)) (node (lf 1026919682161262724) (lf 15301640232) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15235326147) (lf 140202833862863)) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 128657491050586) (lf 4228243495) (lf 4228243495)) (lf 630859) (lf 125909316706469)) (node (node (lf 88520954929301) (lf 3359103) (lf 88520954929301) (lf 88520954929301)) (lf 1396146674166186006) (lf 46734814781461) (lf 15973810384)) (node (node (lf 86441664369572614550798358) (lf 15033171975) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138605) (lf 122610245066955) (lf 3260675))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 139650057355316) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926681079912863791333380) (lf 53332690051153)) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (lf 5436465223) (lf 1925227)) (node (node (lf 50031738740763) (lf 1089576) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 990910679573217428) (lf 135255098540210)) (node (node (lf 10625756950164884652048) (lf 12080021521) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 8523341883) (lf 68725718605901) (lf 3293453))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 15033958496) (lf 102816082649251) (lf 102816082649251)) (lf 113263053914246) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 3195245) (lf 99516339626131) (lf 99516339626131)) (lf 12148170915) (lf 14966972615) (lf 129207784521898)) (node (node (lf 1286173) (lf 15033475168) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 9076798002144061472918) (lf 136905708339384)) (node (node (lf 3422855203) (lf 15301640209) (lf 3422855203) (lf 3422855203)) (lf 9371810785588751483038) (lf 121510733455517) (lf 3227927)))) (node (node (node (node (lf 1335429) (lf 3457315) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 128653061865496) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 69825498701903)) (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 136353669906516) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 15369789603)) (node (node (lf 963853893275631750) (lf 3473785) (lf 963853893275631750) (lf 963853893275631750)) (lf 101716973625493) (lf 14430150867) (lf 17114718443)) (node (node (lf 8117414157133615939732) (lf 12482723847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 52232909905947) (lf 140204310257855))) (node (node (node (lf 1351813) (lf 3309867) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 17046683688) (lf 2751782947) (lf 2751782947)) (lf 15235375299) (lf 122610245099679)) (node (node (lf 5570224147) (lf 3440987) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 1044961022799544484)) (node (node (lf 119309428007063) (lf 3473791) (lf 119309428007063) (lf 119309428007063)) (lf 3825639465) (lf 12544200348022960848916) (lf 130857454665904)) (node (node (lf 14966595743) (lf 15704342535) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 999920078253867162) (lf 3416479))) (node (node (node (lf 368657) (lf 3359035) (lf 368657) (lf 368657)) (node (lf 58827026554915) (lf 14362820666) (lf 58827026554915) (lf 58827026554915)) (lf 125908377182403) (lf 1585320401457348640)) (node (node (lf 29139004465171) (lf 3506533) (lf 29139004465171) (lf 29139004465171)) (lf 864788446912544912) (lf 7449731147) (lf 7181459499)) (node (node (lf 102815008792731) (lf 12483338298) (lf 102815008792731) (lf 102815008792731)) (lf 136351858458776) (lf 135804653084887) (lf 139654621749462)) (node (node (lf 123708011454623) (lf 1572881) (lf 123708011454623) (lf 123708011454623)) (lf 8523341855) (lf 53332555767837) (lf 3244303))) (node (node (node (lf 253969) (lf 3342661) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 16913006716) (lf 837765199746654370) (lf 837765199746654370)) (lf 40136939708425) (lf 1013431976714764448)) (node (node (lf 117108525703317) (lf 3244399) (lf 117108525703317) (lf 117108525703317)) (lf 837768498751226002) (lf 1712209) (lf 7181475885)) (node (node (lf 6241361947) (lf 15704563818) (lf 6241361947) (lf 6241361947)) (lf 105015911276715) (lf 119311441764505) (lf 2072701)) (node (node (lf 87650737709102135901454371) (lf 16643981329) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421873) (lf 139103322218709) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 12080021544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033746499) (lf 12913153249393756454942)) (node (node (lf 401425) (lf 3195219) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 15034138720) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 1876069)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 14698602707) (lf 17114718383)) (node (node (lf 4228128799) (lf 589831) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 12765570287955624935450) (lf 140204243140798))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 319523) (lf 116560312827956) (lf 319523) (lf 319523)) (lf 55530236715075) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3293535) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 6644359207)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639529) (lf 121510330785989) (lf 679987)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697964) (lf 1810525) (lf 3547567))) (node (node (node (lf 630829) (lf 3522875) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 128655343566906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026937276495052932) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 100949364644900102929465414) (lf 13355938164155175485482)) (node (node (lf 120409073885339) (lf 1089608) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487963) (lf 135804653068487) (lf 25233924152)) (node (node (lf 123708011454617) (lf 14227767313) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 68725718556701) (lf 3391763))) (node (node (node (lf 385055) (lf 3408201) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 14630469704) (lf 1417261) (lf 1417261)) (lf 1477220814650114056) (lf 1859683)) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 29140480991253) (lf 12396644407632502292496) (lf 8389435437)) (node (node (lf 6241361941) (lf 16912523388) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 136904298930389) (lf 2072764)) (node (node (lf 11476983971) (lf 17046683665) (lf 11476983971) (lf 11476983971)) (lf 106115691323553) (lf 139103053717709) (lf 3162395))))) (node (node (node (node (node (lf 286727) (lf 3178785) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 12886147096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7121298999747529801888) (lf 9298167940976811278492)) (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 16912449608) (lf 4094042157) (lf 4094042157)) (lf 58829979639883) (lf 876643)) (node (node (lf 2080579607) (lf 3506547) (lf 2080579607) (lf 2080579607)) (lf 11363464594523139899412) (lf 1728595) (lf 7449960527)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 1008925627905638552) (lf 69826438225983))) (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1753128) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 1712273) (lf 3391829) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 17047404670) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 1603336999258325028)) (node (node (lf 10330428896601853558792) (lf 3473789) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4228177943) (lf 1744981) (lf 16040927409)) (node (node (lf 4228112407) (lf 1753223) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 122610379350171) (lf 3195139))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 128654940913716) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042054213) (lf 9371954918370892693662)) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 990906280989769924) (lf 1612349146315407398)) (node (node (lf 1269787) (lf 10200743941) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 121510330671253) (lf 1859795)) (node (node (lf 53328528793625) (lf 10201735192) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 51133398294605) (lf 3195149))) (node (node (node (lf 1286277) (lf 3211583) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 14228652116) (lf 102815948431523) (lf 102815948431523)) (lf 5302198343) (lf 123710025113761)) (node (node (lf 86321931657363) (lf 3457387) (lf 86321931657363) (lf 86321931657363)) (lf 3959840803) (lf 13893198023) (lf 130857656139978)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 8191327264458147414166) (lf 136905775325369)) (node (node (lf 1335331) (lf 14630920282) (lf 1335331) (lf 1335331)) (lf 864796144299262110) (lf 123709890977949) (lf 3277077)))) (node (node (node (node (lf 548899) (lf 3359011) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 119856968712216) (lf 55528088969251) (lf 55528088969251)) (lf 869299194036617376) (lf 53332690034767)) (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 123159530176596) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (lf 99517816152213) (lf 6107586627) (lf 8523735119)) (node (node (lf 12684861589) (lf 1105960) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 1794139) (lf 1720444884026638398))) (node (node (node (lf 565253) (lf 3195179) (lf 565253) (lf 565253)) (node (lf 1026919682631049348) (lf 15704342568) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13624729795) (lf 140202833862815)) (node (node (lf 3422724115) (lf 3539285) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 128108474179749)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973103722518) (lf 1531274456545771588) (lf 15973810352)) (node (node (lf 10805829787) (lf 15033491552) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 122610245066907) (lf 3293443))) (node (node (node (lf 79791760533807327459983364) (lf 3473719) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218129416) (lf 12886425658) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97926681115943859833552900) (lf 53332690051105)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 139654620758136) (lf 11879702701) (lf 11879702701)) (lf 6376005711) (lf 7449960523)) (node (node (lf 50031738707987) (lf 12080021509) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184537) (lf 972894631594852500) (lf 17114800375)) (node (node (lf 106113677910173) (lf 12080783412) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705583) (lf 68725718605853) (lf 3326221))) (node (node (node (lf 1679517) (lf 3178821) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 15302393956) (lf 129204361715875) (lf 129204361715875)) (lf 117661100425350) (lf 123709622460577)) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 2214830107) (lf 15301640197) (lf 2214830107) (lf 2214830107)) (lf 103916399648939) (lf 9076798001593970114710) (lf 136905708208312)) (node (node (lf 6644080675) (lf 15302008932) (lf 6644080675) (lf 6644080675)) (lf 1144019871287591070) (lf 139103053766861) (lf 3277079)))) (node (node (node (node (lf 1597573) (lf 3522851) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 136349643374616) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 15772442819)) (node (node (lf 963857191877664902) (lf 3506553) (lf 963857191877664902) (lf 963857191877664902)) (lf 103915996881045) (lf 14698586323) (lf 16040943823)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 50033349713947) (lf 140203773386943))) (node (node (node (lf 1613957) (lf 3178801) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 102266661453876) (lf 3154452519) (lf 3154452519)) (lf 8338874188302428700867) (lf 140202699612367)) (node (node (lf 3422773267) (lf 3490139) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 128657893703776) (lf 12819243183) (lf 12819243183)) (lf 630853) (lf 125909249589412)) (node (node (lf 101715631349909) (lf 3506559) (lf 101715631349909) (lf 101715631349909)) (lf 3825639449) (lf 1531274456545656852) (lf 15570960560)) (node (node (lf 10671579287) (lf 15704580202) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 999920078253801626) (lf 3449251))) (node (node (node (lf 630801) (lf 3391803) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (lf 125908377247941) (lf 12986944728738600452128)) (node (node (lf 46732801122323) (lf 3539301) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 6375989319) (lf 7181262891)) (node (node (lf 120407194837147) (lf 1572869) (lf 120407194837147) (lf 120407194837147)) (lf 136352328261784) (lf 122610110881943) (lf 2039929)) (node (node (lf 106113677893785) (lf 1573009) (lf 106113677893785) (lf 106113677893785)) (lf 11732696719070832476190) (lf 68725987057741) (lf 3260687))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 17047224446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453641) (lf 1013431976714698912)) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 53331750412361) (lf 8389484621)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 136904298930391) (lf 8389369917)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 106115691421857) (lf 123709890928797) (lf 3473689)))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 12482723880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5570617411) (lf 123710025195735)) (node (node (lf 663569) (lf 3227987) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 15302574180) (lf 3288719403) (lf 3288719403)) (lf 129207314768067) (lf 6778806341)) (node (node (lf 13745439023113) (lf 3375485) (lf 13745439023113) (lf 13745439023113)) (lf 846776247694688404) (lf 14430134467) (lf 140203773485263)) (node (node (lf 6375612447) (lf 1105992) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 12765561280206010400794) (lf 140203706269886))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 385063) (lf 14362771508) (lf 385063) (lf 385063)) (lf 46734412128323) (lf 9371954918371161194702)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 128658162139236) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 196819964149830)) (node (node (lf 7969714099905612644488) (lf 1106053) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639513) (lf 117112149942421) (lf 203416228479026)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697948) (lf 53332555817045) (lf 3383707))) (node (node (node (lf 9887797121271134814212) (lf 3178813) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736881380318609451) (lf 136351925076026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8412670172895966150788) (lf 123710025212113)) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 14027448523) (lf 131407411962059)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 122609976533143) (lf 25233924152)) (node (node (lf 7084274890716363292816) (lf 14228267092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 3522835))) (node (node (node (lf 647199) (lf 3424585) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 15033172040) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154248) (lf 827491)) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661720085) (lf 14027448525) (lf 1639368545190641708)) (node (node (lf 6241624093) (lf 17046683653) (lf 6241624093) (lf 6241624093)) (lf 855787295844221082) (lf 123709622493337) (lf 16980345020)) (node (node (lf 12013854883) (lf 17046839422) (lf 12013854883) (lf 12013854883)) (lf 106115557171377) (lf 139103053717661) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a6025812a98cf2a9c2b98a9898cb06c40de840c961317c45844c6389d6137c39a4bd38aea2f4a630c6270ce1317e11d8b6498bb2cbc3ac4c5b8d2a1aca62cc90f0eb1233e4998c050eb1220647e88808f6b1ed44b788cf1865315e11286b2985b30b44b94c55973a243a629c29900e531461a6876e98970d343b647b992ee312c3dc4b7196e21afa626cb9d0a6d312e6258327128e3134627c3330edd31362bd896298971d444b14c479722247a3dcc7b912ed20fe1c3877c8f73311c4a7802d00560b6418287b9107d312638a8b3c988f258c3a88327128e31161a68c438af61dba60fc6c9183b30cc4b74861923a218260ac3b70ef9304e348874c982300b401582d9175d303e34886b29783133c60f4327864e2f044bb4bf98bea1e0a5f4c02f00562fa25e7c2eb07360c625e0c33f129608ec5e047db91821ece04087b30fb52eb61c6836296eb2364497887a96d31d2437448a782ca16ea3ddc51d18250c9e6078963064e15dc2b9896b12be1eec017802b0a6e16f42e9877b12f51eee45387b98f6a208c0168029175a3072193c9630ea2040c017802d005600a44ab8c19129e0b643dc897f179e0c9c5b4895f060a20fc42287b50f761fcc43e88ad0256305429b895b12d62dce328848096d31d44017802d005214542b5895b08c6252c5ba824a8f731d4460c894f05b200bc016802b0f72257c18288450f7622b45b3853312ce141c31985688f731d4460c894f05b22da43dc884316e52f3e3a88c19129e0b64017802b00522fe4608895f107a20fc42287bf0f6a1eec49687f3115a04ac60a8537179e25aa5b4c7510a2a15ac231802f00522da2620c42708d930fe3878788987b0b641824c15805e00ac60a482b874e1e023dec7bd10552096489882498772b8c3bc4c39925a1efc46686a6986f2ea45a74c3580e6115c35b4c33805e00b45c04ae395c621025b8cb7111c130c633f86be985f19fc3614c2d8de225ba615cc0d104530a65c888c2976b1e6c5da879c984f0b0404a4c258f6e231a586cb0d1259308e2e186549843185432c8c1f89a21e2260ec24b1295306e42f839898330d2c3b74c17924620fa60ac53316ce141c4b38c138c3e15a2608c75116e700b40158b730edd2fe63a8802d00562d0c306876f06962fe44a74c0f8676252a606c923119d302e57a88209813245c3fcc8cb0ff1301e3a88b428d8f1c143634c058f6e24423fec91b0ff9300e0e083ee98031e3426d878a97ff0bac1bf4bfd8102054c3e987ff923a1ffa5fcc30517f220f25fdc75d17261e325fcc7bf125a1e325fbcb270d852fd638d8bf38a021cca5f8c45700e5209e3dc882697df18c424e85ba97db0e843be4beb88a215225e2c75317892fa62e9853697cf20fc3da882304952f96306878897c717f43bd4be18ebe1de45efc90f17bb248c4904bdb8ea22eda5eccb9110792f5e2b9876e97ab1d442bb86290cf215a42b6851f09c211b25b3c02f00562d9a5e9c5150ad52f4657a883c979f193c3c64bcd87ba2bba5e5c7b511b52f26308878c978f18342b44bc58a2a15c45e1c6290ad12f06016802916cb2d941254bbf8c6a15ba5dec3a70ef92eee1948b6396c621225dcc5170bc216d2423c7bd108d2ede2bb876a976b18f438e80949767243c3ae4bb1876601ca5d7c75f121e248c41f8304975b08ec4a54bab8f7622b25d4c533174f234c47e88aa974b0c145d1c8ad1743232c4224b9f90fa2e7649188a697371d443b64b99860a1a9c5cbcb1910852e563a086b2972724345c8c92f12592e2e33f8b8a971f1afc5c6cb5312192e2e017802d0d4e2cbc3af4b898e920c625c3c6330add2e162e187789707119c35f4b818cfe1a9a5bfc88111fa24525becb6312592dee1b088558f7e21525bcc2db16ef00b4015830496cb2d944134b7588fa220c4144b7386960c144a74b7188fa220e3dd888296df17d43bd4b6d86961db243bc90b10ed2dae343873e96d3220423e895a96cf14242994b658f7224543af4b638f7e24343af4b618ebe2cb6596883e96bf02043e887a5106e0b2a5aec3b108212d6e1d8877c906723dc4194b5985b60e341804b5785b20cd411d83050d862d5641e8b53925e23625a8c4c500e52d3e22386a6969b1d3c5a5c5830edd2d2622b8545063e0ebc1d68072968f142439f4b45897e1dea5a1c5150ae615a259fc4ef167d2d0613986ee967f0b1404a4b3d8e9e1e6259dc26d07092ce64978820966f1d2c1b885b4966b098c1c04b3387ca0f8c04a4b318e361e62597c8cf165b248c4874b2b86521b04594c84f164f23f446f4b25819e14c2591c0c50e992c863a983e50c7a1e8258fc0cf06092c761bf81c10b692c6e0b285b496331ee44694b17888e14ba58ac23b06512c4e1bf87450f352c463da883f06052c3e06b8530961b1efc4524b0b84521ada584c5ef00e52c1e17882f300492c1638a86e896071f4c580c05f0f531ea43e347a38f46004257fc697093e1bb257ec6970d32009257dc0df15f3004402f87a312361f1257bc90d15eb24bc4244af387521e02578c49d0c6e16ca577c2eb07360dfa576c3cd0f152bae2238a7e95d308f411f8ae7802202043d3891d0fa52b963e9808095c71edc4924ae191fe24bc4864adf885a10a43734add8a3e14840124adb86022b6610486b695af115435b4ad5867a2882569c3391471) (q (ReplayFast.packedGroup 6 0x342c3c44d6d8f6e14e403080651ad2181a6b5c04b049535a605380a30cf1359e381878a9acb0bac6094ccb8f6e029c29c80a300c2019466586790c0d34ae355874c9997332c6954d6399ea1b026b0c75918aa14ba6afc7530ac93576177874c99971c0c29c89e70f6e029c0518ccb0e2a27fc69189f70cf2356c4f54d23814e02946914d5b8c223502665c9f30e0614e43db80a7014a028c0428061010e019439186870cf21cdc30186c913ee272c5d089cf06861d7c48a88fd11be1afc4f184630ea631c628a8564974332fc3be453993ce1edc03080650a72192c4f18c710ae227dc30485bd0ae2277c2bc8ccb138d22b64568ba10605332e284833f0efa34146654d598ea61e625aec0a501460d2c5ae4d5795ea22923eac7d501012e3e5c787589a032f7c3ac4cdd867234044e7455b8efa0fcc4eb453993ce018403286030c0e35544f5855b0a7227dc669c57313c5329e47e88df0d7d2bde1ee8cd28a732bdc4ff85390f6e329c48a88fd11be278c3a9856f0f32118c3818bd70d7d329e3ab858b1a961d8257bc9c713d6184457b8913122232644e780a50146275c1d88ca708212bde05380a5126633722adc083130e355457b855b022d35562ba89e299fb02043eb88f7101a072a57bcaf713fe18440418987022e14e42b989f70106261c67e8d53818a1d32614cc290ca933f64ff81030106261c0898d4b0186354c67e89d3079a0b843c68d0f065533f63a48cfc9aa7021404183ef17da0fc257bc7b71aa6274c4f185730ab627dc6a581030f3a0b841e38af69aa71edc6a9879d0ea6278a464c8cb1191354e1ee89d69aa300840b28cd89a9b12843734d458e96127c2dd837b15fd34fe3a486e699db0e343bc4ce78dce1d241bf47b78f6e278a669ccd313a5339611d832c994733944f94bd78e2a1a1c4f94b398e7e092c59c88fe925b1d445eb47b78f6e339c69f89fb13fe18342de8d4513ad1ede6738d3f13f627fc651860d0b7a0ccc3db89f7014e02943ad87bf921a1efc4968cdc8f6f14543a885730ed633b42b584630f6e1b244f747b78f6e353467847b792661edc46e89cb1a7319fc6614ced8ae61d443b585150d9233b469c4d4f8106261c09780bd0225353616c8333014a028c3c683c713ae10341c389cb0ef2085c49588470601352e05180a106660ce419f89cf138e35262ba8d4781ee05126a2c0a50146103c20883c7070e1e346a1cc470ef1350646787889a7f328c04380830bd617d43224d3d8d0e1afa69dc40d13ad2d0634c8b409a73020c4c38065128a044c01080bd08b6153a69bc2d9060134d61e3879a9a5b033c6964d338d820f1c381879a9a6303c418f4ce799ce275a697c35301ee0d5a696c4390a9d34ae05380a50e6533fe67b874c99cf029c05287330c66018403286290c0e339c4f980a7014a028c3818797081e1034199838707420ec4343873713a6273c16d8cff13ee272c46cc75f121a1efc46c8d1a99ff0ccc36489cb13de085c11d830116aa1b02651c06500c2278c65186290c66180a651ccff13be18344ff8ca3014e0294399870313ae1e2449687bf119a24343ac89f70d921df44ed89cb13de0ec4223867f139e34a610b86a69a4f1b841c24d258e0a1e22691c6c90e6d34863818788984b30943ac4d1f81ba0c1268ec67f1a3708ec3604d19919a345e3df88ff05b21cfa68ac23b0e7e344e3608bcb97962402688c3291a1f24cc686c9131099342e4998d0992262372683c21706022e5c5a74d0581ba340e64a875e9a030294051833316ba275a67fc9e300ca0184305861f0c1133f61bf83a113ad33ee09e858699f332e419489011246212a67bc01f00421a6a67ac23b13953096612891099e70e1c3bc4cf1939e0d2c4eb4cef907e0c0a676c34f13ad33ae1a6814499d30d1c3af4ce7814e0294672c7150e65338e2de867699c32f441954cdf8a4a059a62ecc5d169d33763c48cdb8e061cca570c73f15c21d7a66cc4a30b752e1e3a98b8699af1c1435f4cd58f7e23fc65c4cd385c20caa668c3c7079a10341d089d2999f1c143604ccd8c1a16ca665ccbf139d33262de877a998f1a942974cc5997e0c7a661c23b0d853306285850d15f12bde3af8af7065532fe1d889d6997b0bb417780248fe3212449787f09977260c4a0809701a6036c57c4cb985c21cfa65bc387063132d62f5877a996715cc4ed844713bd1e9e48e87a696072c0c0404cb185b20caa657c6dd095a122a656c6f113f532ae06c83029953260c4a08097020a041c57447c58f8a017a653c3330ebd329630686769947029c0528736994318343c747a58c1a18443d24c9f97be1d7264ec3dd0819324664889f2993703742984c99868a1d723d2c5b313cd1e8e3d287a2992f1d6406e8c95922e2eac2984c9381ba0c0a648c6f113dd2fbe28e8bee991f094c12c859b0b32052c0a78489090a2be2443c91b110d0efe21484bd08bd0ef61df806d0779323628b85b497c71df45f18bb099171de4644c91f190f1efc4968aec990b140c39b40c5818a044a5d8c3b51761320e26086b09903147428a860898fb31f42fc877a98ff076c2fd867498fb1dec3be85fb176131ee5a284a098f3131422c4c77956a15dc54f4c7594fe15dc53d4c73898a117a638c0a3014e278c4f585770cf131be02280490ade269a636c77b0efa0ecc5844c6b8682) (ReplayFast.packedGroup 6 0x1b0a1dac31d0632063c07e430d861a0ed44c9877d0762266a1fac2d70e990c363a88d9b1aa62ed418682b70e3a354c6ac86290ea2366c1fa87329667240439f4add888e29f2186cd530ea2366c04a863d07c206cc0de8bd507ea0c3428f846d0ada15ec56e8b330d9229ba5a3c23b16571a1c5954b338ea2354c5a34add8ea2366c6a980950c7a06f41868b4303662f541f08b3314ce1d446a98c6f1b36025431e879918921dec66482430cfe1d2c28387470e061df40c9860300d601c456e8279040e08245d3844714a2288c11d8d1319712d1e3b683510efa1cdc1db82d4861b1d4431e87990e0606f45a183e11aa6366c5998c6f19a215a42b7857b08c6310423684310e9a0b5c3be830d1b1e29bc33f8b711452289435f8bcb168d2dc65038a6514ce111c0258b7098df1d446cd8d530c6614743ce8799189231bc38e8095037206f42da85bb0ade17bc6ca4c27808e309a1dac7511b36354c3be83b5074236744cd8d4e9b3b1c741f1879a9b3718ec59843b5876a1df26ccc033006e153a6cbca5314a2295c6c6c509162d0ed61da871d0e361c546a987510ef63634319851d0bde1e746378095037206f42dd856f1b2b10bc2514d8d8ef6064c6a983b50e361c746c680710766266c3a880950c7a1e740d981bd17aa2d0c3014d8d8ef6064c2de83b50e3a1c6c38a82f71aa60eec6c6863d012a006c49f899f1356263c4db822917622f8c34384c5134614246c789b31b27085c6c8c447174d363e36486b89b1b1d446a9871b0e3a0b641c3879d07e60f843b7876d012a15cc364899f131e268c4d9867f1b0f0cd46834d85856e1cba1dacd530ea21e6c6ac863b0c7a0ed431483f51aff0f9c6bec2b70e6535e628a85730a990fd628284c30ef50ed61ef83b3076a0fd404a893f00e61dec6abc4c30e65354e29c877a9a9f0254599863d0f3934ee4dd80949a4706f42b74cd19af215ba219c5b50b6e10cc2514c2b9856092a3e8c91b0fa1331621484a2997f00cc01b855091e7246c4794cbd8e06346a659c2db06012e9e2978ba70d4d329e5948328960f1d3c3b54afd9a4627ba469c2730dd923464a28987197922a61c38d3a909b244c4544849893e1b9a2adc91311a114e629c87b70106261c4f1851d0ab627dc3a88b070af6329c2b78d5313c61edc2ad89f70a72329c5838cd10f6e14e44f1851d109a156c4fb8751194e15bc3a4867d02062c1c4ed857b138e17ac4ef8945130e16f457e8691017a27bc6598d7f10922d3c10488d3139e0b6406e83370656355c29b48d3998a2132424c8cd11a624bc47e8849115614dc29780dd0e7a273c1958333197e0c6a668c51d0ea215bc2bd8083130e021c0328d86994f261c0438d8f0ab627dc29c89e30ea214743db874d194e16ec6be837706e202940518d3a994f261c043842f08d91fd648987f4960f1edc29c89e30ab627dc426851d0ea2159423185690bd6277c58389d696bb329c49a4b078106261c043806516ba1dbc4e7834f138e044c06289cb01ba36143a6867d0d2227bc10b8b56909b21342ad89f713c6018403285730aee182a426c9fb13c6156c4fb87510a7214743db806300c216f42b4810319a236344e78d91160e274c1e18ced124a244c4268d4f13fe364c1e3879c9b270b64627832a9a9f274c67689251226213416c80a5014602140418785079a0fc419589d70666101a583c5390ab627dc3db89e30ea214742b48565014a028c4a28987160e10bc21385bb0a9e0dc41bb8d4f080e275a6c8c5390ab627dc3db89e30ea214742b28987010e1d346c7c43108d936362ad89f713c61d4460c89d69a531b942dd4cd18f6e029c051806100ca19e430549218e7a14c2488c67f1a5121fe489887e8ab7278c668855b13fe27ec2de8d8d0eba029c05280a3121e24444918913124224cc3bc83870e661c0c3c583c71a7536363db80a7014601840328d4b067e182c4e385790cf1362e0bc86549b131a1c3828d1a99a3278c2ad89d713fe33444ff8d711b071d6466ec911122624cc3c5485390da214a46fc6910d61156e29c851d0f6e360c6ac8bd713ae3564381875319ba1d7c48a890d11fa24bc46f88490d7e156c23181030add360e6c187530a7214743db80a70146020c4c3808700ca19e46ac85790e062f5c38a8759122a23f446f86bf08c6361c2b74d838ea614e428e87b7010601844c3808700ca182c3ac891511fa237c6c1870317ae1c5435f846318e215bc2ba8d878226361601080c319b1360e3db8d589b031b941c24d7f8e9214e40428063128a261c1e38d7f13fe0f344e989d707420dfc1be8165040a2bf413b4d7f878e1edc3ce4d7d810601846bdc0c902cd35b638186e89997111c29b4af78de227ca46ec0c306fd156e3ce8cdd078e2bda29cc7b7014e028c03080650a72156c33c86028ab7156c4fb8d6d0bea27ac4f38ccb13c61d4c4ff8d4b11b935ce5c987889997156c4fb8d6d0bea27ac4f387b71ae627fc3cc8703199535e62368021004610c46bbc2f50e99332e2ad89f7199627bc33f85390f6e1d6448a88fd11be1afc2318d7598e2278a6b9c6111ae2350246ec6110eb6244448989330f1a33444eb455b9ada14e43db88dd13fe1d3c3ce855b0edd23766b685f513d6279c3088ccb13de35c433f87891266244c46e8d629ae3029c0528cda99a302940518cd09adf))) (q (q (ReplayFast.packedGroup 6 0x93a709cabd0b862aca708c1b503c1383e15f82c3040d383613986e89c1713a43734e0980d6019c3038cbe9c0f0124022856a9c0b06fc08b4ccf8d0e333a701cab70b862ab2700cd39149d37fe0dd81669bfb2b2c3788ac49a730f343c64b33958a34e451a49c3806a00cc18e46438d320bb43a6463f8c86024431f49bf811a022432349bb8a321a5c3a649b785da1d340fd831893670c6c19082ed045501460508050935f004c00a82f493572ad42e18aaa934f170c54e49a3933e181c2a4499f8a9e06442a4499b85de146c3a64997851e1ba24c9c8bd0b8624224a2c01f05de25124c7c06f02cd262e01a80330641261e37489858d6e248e0fc892292fb1a4437486b30406248a4bac21716b12516078893f863a0c6c14c822a9277066c3e8492f893e10da491c2910451247656f869108ae3532012c9650049246e4b0891a92272564489490b92fa242a484c96d1211241e4bc8906920b2604482490392ea240a47fc95d11fd23f64a888fc91ef252447b48ed92e223b2465c94d119522fe4aa88be917b25a445e4095928a025245bc945116d22ce4a188b2808700c40214039927a00e2435c02710d501460188050809f0264027404d81320132027c03b009d013601d804c812b24fc04a401d803a025200dc01b0129006600c8094804b269c012491b93460092489c99b0049242e4df8024921326bc012490793760092482c9c30049240e4db802491ff267c01248fd9326009247bc98b004923b64d980249197263c01248bf932e009245ec9ab004922de4c3802491672614012408b81160092044c089004901260248024808f011c01240438086009201cc039004921ae49d8024811b02340124045808a009202fc86b00bd00464358010810322fc04047af917e1eba458c8bf11791f2e47b87ca8f6323dc3d847ad91ee1eb2446c8f71119201648588048f57242c3d5481d921620723f6c90b0fd91f9648587e49027247440948a3923a23b2444c91d111120be48e882e9037247440d47e3923a1f8a408c91b102120b648d882c8fd3246c3f44891922622423eec9130fb922864918b328fbf248c3ef40bb924602ea44fc9231165215e4918856902f24bc40b44dd925e13723ebc92f0fad21b649788b08fb321b43ec47cf90da1f3a42ec86d10b91fee43687fa913b232c45b41f591fa07d239fc9090e7d226e483873e9123240c39f481791fe1cfa40ac9050e7d144e45085129027227428948119136144a407c8a30a25201644f851289bb224426e41f5902a07d23efc81103e91f7640981f48fb3205c0fa47d7901e07d20d6c805035902ee3ee80ba8f9f1f7c05d40818fb202023e5c7d70101017e3e7805e8f931f2402f47b18f96017a008c7b100211ebe3d780108f5b1eb400847ab8f5600425a4c03716912ba601f8ae89bf71d7455c40cb8192032a6a8c5251aa12dc633f8b709bc71a446f146c78d0e1b1a608c3391821042601e81088597027416541cb8136072a0e6c09b0399038e01580e281cb00ac072421f805a087a10dc02d04350876016821c88d30104234444d805e1132225c02f0895013e014804e809b00a402644fd813e13f227dc09f09f5038601580e087d71d441f54df986962f3a620c049188131e601b8c7898e700dc63940c5808a0312237c04908dd11c6024847088db0124236445d806e1172028c04300a11416053850481f700cc07d40fd806603f207fc03301fd0b5605282d483bf028c0ef41e5814607920f0c0a303c12cfe0248b3e822701140894117808a045a08ac0450229090e02382428233011408c4459806e1162080c033020108be01a822e83c7028c0f14241808e0902122c0470489117e01b845e88b700dc22d4461806e1182115c035045508b601a822c845300d41144d8b8146362a6d7c0331b5d331625e8cc4877f00dc1df4df78326182c6fac071078937ce24e85b296d719dc33881dd0b112406491890116d537c666e875a9bdf12743734ded8e5e139439b48e791fa239a6f5c3d30f1537a6602875c9083244c42048e5924623926f3c18108151f4e3a7879a8f8f374c38580810fa624743e386f90dee017a6f2c263058d378e37384bd0d6137860dd837e9bbf09ac1be4ddd82fa1de23e8c7d10101376e24886e69bb3131435b4dd78ea618a43ce4dd585160c02227c47f090210542274dd38bb237461ca87789b9f0ac415783289b9b0f546e5c6170f19372606c83950605371e1e98b029b8b05f418147cd80be22fc3e64dc38b862a326e0c66f0e6d36fe3a7876c9b7b114c3584dbb82060cb26dcc41f0d7d36de33f8a908f4f1e9c00847a980be1ea441c4b6996d20df2439c90b10e536d615182a1065136ce138837c9b631d043584871923a21c26d7c0bf030603fa0ffc1ff03fa0df26d6c7490d221a5413b837c9b570a441be4da98e061e826d3c38105e209da6d2c6f11525368e11e868b0d813686139837c8acf1d0c2b34d9f870e082418047718ea21dc26cdc39b0815237617988dc9b2b18cc3d04d8b835e06040f04d4f83aa058c0e14d1389361b9a67fc49b086d3346499878899730e6c20340cb819633fa5a1c2e1079a0d8a1f5c1bd03822d0a1f4c3eb011e0fa2637c925118e17646c5877897ab0afc13b4bcb965a0c022ffc5ff0bfa01ca2fdc5f90bf601ca5dac06f00e20eea5b8c75b171a) (ReplayFast.packedGroup 6 0x2a344f289a912ce0d0c16d850b0a1a1eac10683051966037c06e852b0712072c580865b09f229f272dc3430eba243c60b8c0d0eae0b6c10b8e5b1cff0c145abc7390a5a1a9a56ece7f090d12a62548ab10c223a42254c2db095234e430886170c2a2a344b389a913ca2abc56e8aab1ca62b943e888711d3a283c1a080dd16ae3a1c5d28c9b042622ac4578881108e0c0c1c587c514fa012c2218ecf89f21202743c0dd06820b6c32785d50ba21f141c48213061220f4422881717561fe42998c6b083611325abc6170c220b6c285850d16ae3a1a74ec7510af63a9a743c9a912ce1e9c10687ff13ca0b6c1a080dd060a20f4422885517561fe453e853718d6110c0e48b0102a60e245a14e53879e1e2c381870d1d4a2ab25abc7390a0e1d444f289a912ce1834327852b0baa17445cc8e87141e15ec2b2846316ad2e66106821319811fde44087f695bb1d4430882db042e2b745cc8ba51d392e6656e87510c22193c74e821713ca26a44b3834101ba39143f98e5295bb1d4430882db17322b7474eca0f0af63a743b74add842e0d0406e8305108a2eac56e853697331ce410b87510c9e14ac2948ecf141e15ec3b7833317313b465cb83049d9f085c743c341060a21143fc8e5398d629f25d2c3410c0703745d28c9a895324dc4648931113e24cc42682db06b2394c54a897713722abc28485bf0c22224464d859b0b3219f40a5814f029a120c2548ac10da62b1c752877d0ef61bb40c98293057e180c13a84c503f21ada254c4250d021a143d380111012223c0e586570952132c2464e5392663a443088a8d1ca62aac36489e51352259c3a888410fea213416d876b0eda15ec1998a0f14fa0374182830318d60834109838b0c9e326c29b8e7508861f1273ac50b0a1a1e8a736c5d11d5d394e3a88933109a29ac73687390ef616f464d8a0f0af6394a736c2171266156c5a78a7c962f14242df8b169cc724cc4208c8f907e32ca243c2db1466289451485090c22121c5188e310f121c0c6478a2d1d4a3a1c5174e379d561cb2647c6110a1238da243ca290c2228942df8509131a252c4e482db090e28bc5108c8f114a21b45c888170b3616643c68789029e053421283cf0e06135475287d5145a1a143d54c8f8ea2398c3b7834f191d398e2bd8c8f8a6203745004487931a252c4e482db1a7224cc498889110ae227c75f868f191e166c2cc814b029e053424284870f561f243ea8389079e0d82723ce471cc639b2734c5110f55398e7318e751cd13b363538ae5096e2c02765c70100be23c273ace910c2239d2764c2590fbd3b1e2b987510ed53b1610b8d2c9cc7398c5684d2d981a305c3538d2d0609321e643890c9d8724345c88ec18e0a2bb275fc68d1d7b143c4504ebb8396196a75cc239046a2b9a437c1c70fa221ba75bc5750a913ad63828d739ae61d6a759ca331cfe2b32758c5c11d5f13e43294ead88721ac2755cc830a093aa61c4821306013a9e364876a9d372c9c49a8aec9d2b1444287814d15cd365e24688870f8905be6cb8e95154a2a9c74d8e2b15162a8c51389e1134a2a6c51f8a9d0a1216fc1a1875d121e243448b8b9d113e2e4446485310b361e3406e814d02dd3a9634886e70ef63a663be8b451d313a6e74d8aa69d470d3c53b4e9b9c562a2c54d8a3f153a142416d85bf0d923a6c5508d39126624c44488ea1913e1b4c2cc4e9f879a38a274ec34f14d53a6e348877b0efa1ac42628e998326180a74bc0dd0b7e14c274ace2b1cee292c5198ad11d2334e41e6833504763a42749c2090d653a466878e289d1f1b243594e8d879a2c52745c34f0ee53a261e6832a9d0f1a1c38288a112621e22742c4f50e061cb2741c51908aa10da740c5050e6d39fe1a18e7d8eba39e6727890c9b2f0d6473c8d969cef259473b4e7b87a20f3c5814e7386861d724f3c96913ce39ca73cc965154a39de4f18be314d139d64b489e7156239ce5f18a6a8f531ea41654e6d9cda292a738c9331cdf0b844484e6d939e25445f18a389cd7053c57c4e69946625344e58be31441399e2c08e529ccb1f943e44e63930227fc5f18a769cc3027c04d86589c8f2aec4b689eb17c629b26cbce4714b6365c51b4e5f85b222826cbc67f05b2294c52b850914b216fc40b88a51b2d39764f3801d0032006c45e4e5b92ce26a44f28a29155e085c1a1875d1c8a243a723ca9f1c8e2a2a72cc3351629391e54d8a3f153a142416d85bf1c8e229472bc67f102d395616d88a09ca70d3c3b74e518e9e1e7271cce3902a105be1e7816e9c9f2e4469c4e4d8fda1f52725c8a1126139260e587b11019391e297844714f5391616d8b9d182e22841828cb30d061a1406f80d707121e8c3e28e438ba23906224852e9c7f12343d5888a9c7b2a7c3ac8177121d38ee33f8a9e82ef19fc450416f8a1216fc329865517821f2c40681cb02de05dc2cd8531109a22d271cc7ff15c938de4c6894b13921e341e883cf0eb238d62df890f122e2e7444f88a1119214c42cd85990d061a1432980ad09962b9a719c655184217445814e3192663014717c75d1c5b0cf419c8a1c9c572a9c54e8611153538a617083289c4f09943754e258a9e109c2b54e239572170c5574e218c7618f400e4e1f9c0e10c42b54e1d91da1bc44814e1b81f20ebc18d4e19867e0cf45004e17837605a270ac3470096)) (q (ReplayFast.packedGroup 6 0x3bbc5188c8715a53bbe6478e4f06863bec5394eb3888e14ca647ce4f1d66321c7808efb0eba243c60b8c8e9c673bbc0e58e32848f0b6c3ae890f182e0c1406e80d71d5238d45bb8917119224345c88915104e215c3c5878d0c2e18547828ed70fa22b943e08807106e1f143ff8ed50396054c32d836709f207c402782cb048d3c1e223852f0e722d3a782c2a5055e0922781c2ab16053c062c7802d041a084c77d875d121e243460b8b911c6a3c047818ef51dfe1e1c1e883cf187e3b5e3ae890f173a3b5a781c93d130631b277fc75d121a2e443c686150c2e1e2c4878c171c6a215c5ce820d005a0b6c77f8213005a3b543888ae49e03250c04b8c6c9dff3bcc77c850b0a5e3bf620d88a09df31eb43d588030faa054c77c4efb92f227dc6364ef985560d9a77bc75d121e2e7468185371cea11243e24ef58eba243c60b8e35121a2e445ce87890f16185c30a83cf1daf1f443ea8ae50f8a3b5421f8ef30f553ace727858f14423b5c75986170c2a29cc4ea899915da1e1c3ae890f182e38d442b82db0efa1dec1c385bd06c60d8436c8ef38a1a035c681443f8a1610fc2974e4d8656373c72681089de314bc33e84390d6d3ace76b82db0f1a0f441e78a7313aa26644ab875d121e245c60b88c91c6a3aa47198eef1d66072a777c80710121f4476a8edd9782194a759c9571332275406e8305041a3aca76bc933180a1d745394e4f9dba0cd47274e638a0e205a72bcaa11dd62852727cedd1cc63bc472b8e4f0c2e18543c382db0efa1dec7778387076616f429c883d16122bd442a8027127a250c1b1836105561f2c3ea87ef06560ca4059810904661eac2858ba49c9f1df41c38cb31c9e20f272bcedd1cc63bc4779860d0f0e0d6438182db0efa1dec1c38bb50be232cc1dd883d052e21541b181471dae29bc399850509be16ec2838e569de73b7477883590efa0e1c659883d17223802778c209042e3bc43be877b076614e458480371b1e25c2778c2170e060d643be877b0be20eec14b8a6f1daf1b243974eb38efa1dec1c385bd01ba0c0c4228bab1192326c29b86550ca639d40e484af0f89398e7598e6315d93ace5768edd1d66185430b82db1266210476b8eef8efa1dec1c383b30a720c0c58480dd1dd3259477589489daf24cc4208e351262215c109820d005a0b6c2c78ee9079e27544cc87d515ca1df41c3830301ae3b5c77187aa9dd324cc4208e351262215c68682db0b1e1df41c3830306c6035c06e815310021fb4084832a9d673b743c4893310823aa47748eb29ddb284c54f8eeb869e310e3a88c429dd30f443c4893110ae24cc68682db0efa0e1c1b18ee783420caa759c3cd0b1e3b743c489331262215c4208e3505b62ddc3be838719660c0c1b180d701ba054c40088030ffa201c0e58ee70766354c759820d042e0824499884105b62ddc01b893d12e21eac28588910cfa1ada773c937119227543d885d10ca93b96364876c9dc7142c34688909dc31a6413486e89dbb321c5104eb396121dea71ac2db0716037c1814c87929a272c636448782de38d42438c8715a1011e00e8019008d321e7598a33159a0d0c3ae890d15ea0b6c64387871db93b7e181817106c53b765198acd06862c5276dc04b0499321e5198acd0686321c3ae41238246093276cc4ad0db93b5e3ff882f04ba0d9405681529d9b1a4435b4ea580961202751c2170cfe1c447664e9187661df2723c2171c7f2d846594e3582de121c54b8a3315a2145c71a860d154a15cc7638c07020638fc3648ac29c7f0cd416d8217079a0cac425867f1a5938d67488a32890f32d424346d985562ff2243c96113be31b4533435f89d233120b7ce4702de293451e8a43129e26444e68a4b1482121c5248e35148a38bc51e8a43148216fc2848611121e243444f8b910b3616643c6878906be1c0c4508ea50db2291a71ac5bf0a1218443ac890f121a227c5c8859b0f1a05341e7835f1c69121e51e8a43148216fc2848487148a3a1c1708e3e9d0f290c5208e458c2234e271fc933109a2244297867d0872367e36486b0890f0b843088991129e34e42df8509126624c449b884d1122227c464852f0d061a14340859b0b32194c224814f099638fa0b7ce47090e2aec515816f15720d0c5b08d9e97cb1c0c5f24d9f99922aa45478a2b1c8a2ad41a185091b3d396e344868b15cd367e16d875d121e2e74450852f0cfa10e43be8d9f0d6d39161a1850913d225ac4d682db042e1d6c4878b9d182e228476983050d061a1406f80d70f461f14677c5c71c8105be7238487151e2aa42848a2b157605bc7228e53142203746778845175633242984e538ea2394a677c2db19dd394e2bd876f069e29b2722c75106660d043b7857b14212b7621c8532890f0b6c723816f090e25fc4e089fd146a2b4454c8ab30a1216fc56e8acf06861d744878b9d182e2284297867d1c8a2b14647843915b1391610b8e4495bb2a642df8509146a0b6c56e8ac50952286c1a086031936082445288170cfa3a3a254c75109512b763a882db042e2e9450d84a98af63a8c3b744879c8e05bc24384a906862b7430886170c2a2a344b389a913ca2ac472d8aab0eba243c4868917173a305c5c888c91ca62b943ea87d1100e3a1c7698ed5193614bc29880df160212bc75d4ed58baa17445804ed386863aa616d8ea89d0f) (ReplayFast.packedGroup 6 0xe3467685bd0bae1934588875d14621d442b98d790a9231c4067843908c60c0c5118843110211e2588c2db121e243460b8857172232cc1b0878b05163c0a004c33500111fd600d890680133bbc28b858f05b60e3436d8009000a249448f884110aa2e446598ea906060d8c1b0878b0f1a083405682ab0c2e054c40188330e0a0972002c6db05b60e3467685d716f600143c68933126224dc3fa884110ae23245bb830306c602b47308b011e561f22002cced0b7a1d5c16d838d19c200144f087510ae635e45e380cf162133863dc8ce116ed001630b838d16f633b42eb86db05b63c9c3d88005007a200c19581531096215c1b146db85b60e3476f40098b1e0b6c1c68f19124a247c4208c0510aa2e445bb8cb31d520c0c1b183610f161e3410680ad0556185c0a9880110061f9441980e304ba1b6c448880500123ca464c89f49e33163c16d838d19da16f42eb8b7b1e323c947964f2b9dba22543f28f2a9e4b3c9460889769e5b1e344998931126e1fd4420885711922ddc181836316021ec40568edd112a1f9c795c07f0342066407186590252012c27d4f259e463c9c3ae89b89ddf3c9419a82db071a3bbc76fcdd3124a247c42088551dbd3bbe4ee895f0b1e0b6c1c68eef0f1a24cc49888411a1a2f7442b832b19da0d8c0d085d71db93bbe4d089dd12be163c16d8f271e522a2c5ee8eef14153ca630a861705b60e347938925123e210442a8b9106060d8c1b0878b01a21b62793c6150c2e0b6c1c68ced0bae2dec58087cd15ca23bc793878b126624c442088571dba0d8a793c2db071a1c3415583610dfe2164420897496f70b6c5bd4e659cca038a792c9dd12be163c54a83430eba3c8e16d838d121e24345ee8c1710ae2e446768dd306c61e342eb86171db93abe2eb8eae9c932c047248ae49e43033c2a64f1f85a61cda78ec5730b022832724c61507122f042eb8e490cb13c6e36a825c864f00ac0148327024d3c6616d838d13ea277428b8099013e1d744878915182e220418180cf0aa210e478bc48113b13c5642287f9024d3c4e6598ea91e23083457c4f0d88aa152276ec2db1d520c0c3d880ad1006054a729c00b001e144a243c16f090e2af451a8c87866a174c6768925180a210416d838d0eba0c0c56780dd143612a62548aa6890f05bc1e68c871456121c76e8f0d0682394a787ceeb15393c3616d838d1e1a1e34499884106060374729ca111ca62a72786c2db071a06941b18a9d10b2210418180dd1e17394c5084edd9456163c785833513d225ac16d838d0e223b743c54f0b9456163c4d6896b13d20cd416d838d1bf6300476ec933126221045ee88571c6a3aa467683630bb63c2c3fe87c49bf70b6c1c687cb0fa2200c6fd8ced0bb617743e28b7b9d520a0c5bd883c9bf70b6c492891f108221547858362890f28ac16d838d15720d0c7238ab51bf6243c486885717220d843c586d104a21c0c24386e9156d321e16d838d0ba633b448f885517220d8c1b0878b0f1a0aac76e8c869e031b6c12e4edd8ba633b448f8b910f1a185430b878b071a0b6c42a836105560d8c49488c9124a21044268bdd0b1e2fa45878edd139226343e58ae51006054c06f83070a6207ac77c4edd866a2134587878d0c2e1e2c155884105b632cc71a8ea90606083406e8edd1dde3c02643c6150c2e174c6768925180a321c7178a30990f163c6434f0b85b638d418180d702a5321e2e98ced124a210442682db071a2fa46438343137227d457287ff161e054c06f83070a62083477c4b0f8a1a2c3a643c5d319da24944268be91252232448f8b91180a210416d838d0eba32cc71a8ea9060626e44fa820d01ae321a784c67f1a0d3c064d289e1190d3b764e28989190f091c1c4c6151db9091e3e88c8715c905be0b7824707113bfe1578e289df719fc5a7438994960e2451c4ef58fa22b9476a8ef51df2340a77ac0db01a6321e3e2843f0f4d2e9634286830f4d0e264e7895118d9091e0b7824715760e2453644878d221c1455b438993d625b4636424782de121c6438a3315a2091c50c8ef5159a03741a0897b13f226f416d858f07120c0c41e884510aa2e445d58ba5041a084c69c86170c2a3bec57283cf06c20aac3c54efb9daa326c77cc50b0a1a1e9a5d2c0dd05b60d042c78ef5159a0e2418188450ff220f45c8885513f226f41e6836306c21e343c581a50556185457287ff174a31ac5434ba5834a072432781530a1a2e92719c8450ff22eac42188811632037402584471e0e2dce5b98c6a871303741a0838b07120f3410b8ac30d9208244bd89f9137a0b6c5438e331df21e2c499884d112214cc33e84390d693be63828c0f159138ce16d850b0a1a2e6471985d10886229429b43898682037416d8305108a2eac41e8b9115ea0e241c5897b13f226f41e6878d0f16185c30a832b0652373c08282330fa22b943ea87ab0f8a3b5421f4ef581ba0d044fc89bd05b6163c64c890f182e0c141e68efe848f28cc19a824714e93bbe28e8e4f8ea215ec5e342478b1e28cc1238acd1dd62a925e3c84b12620cac3c68103178d38ce57a885517220ca43c6878b1b9a08cc30a8ef8848f25ec4fc89bd023638cc1e682469c671d744878c171d5238d448b88c9121a2e441068eff1dea0f441e787871c65321e243816f190e323e4ff898118da29da643ce4f191e)))) (q (q (ReplayFast.packedGroup 6 0x1b6616d830306c60d8406b81a50db1002638180089b870e2c6e24cab86ce0d8c14082ab1daa2b92327c20d060905be16d838b1955002612886e8800b05bc0028a4d143a002451e864f1b863a247434dc39492233c743464f800a05bc5268009147a28746e1864f1d1324cc6868e889d770e3c14183609d3b0f441e78ae49d1328fc3a885730ede0ccc4bec3cd1775193e002816f149a002451e8dc30a2e290c4be864f1a711fde5e084d908fd193e2de860d0c9e193451f87510ae6301c6bc8c710ede152408180cf08c60ccc0978439140628ec09287f708f125f60048a3d12fa24946868d390c1a28fc3a88573180e1dbc08183331bf70b84744497d9a7225f45764dc3800a370c5264de98f1a0f3c1e887790ca60e241c784b31605370e5248a1d1c5a321e1e68c258eba243457a8bbb847638a25bdcc2516e5132e11d8bba801327344a78a430ba6002452086110a123a1c4998931126e2f7444f88c90ef2166c2cc828d095a0e441ae805f1122223c21286d3091a132c3294009943a002419d8b7b1472280c5248eeb147d25f63bc838f072225f25bdce2d0011048e25d85048013290c2e989cd1322253c50e800914920f340918925123e2f744268d0d17221e2c3c68c01147e185c5bd8a0305c20cac7148dcf020a08cc57287d51df21eac51d843b0a5d2dee3a8851d0af60b845e34123948628740048a49079a174c4e68991129e1de41c7839102462dec3c68933126e213468688c90caa194c25987c505c20cac714811d046639d42984bfd939e006400e801b11f92dee5218a1d0012292409185d30ef20e441c783cd139a26444a786170c2a0b844be878b12662134686832b1c5204141198237048d25f65218a3f0ea2147430a8617139a26444a787030e222b9458086fb0dee291452386c90d2225f43a64123940628fc7758a388013290c2e989cd1322253c3ae890f122a243448b8b9d17ba2c9c5c888c90ef20e241c7839100121e2c3c6861716f61c443ae891711922454413890f173a174c57287d11dea2c0441b800b001e12cc25b82cb0cb614dc75c812296f71d744868b91121e2e7448a8b27122e23242e98bdd07121de41c7839100121e3430b878b15ea27344c8894f1dfe2dce1c487d11c92201c2598eba90ff3c1c22386fb041e330429740098ba627344c8894f07a20f3c5728b01087e12cc25b86530a5e1e1c39c850d1d721b02002c16f0012001451a8335146a21fc54c8e1319da2494602884112ea2b143ae8b73159d2d867338a7690ff321c55e4005801205bc43f8335000924ae2e98dc2800b00240b7800510ff28ac51486db879a121a002c00905b605bc1c6800515520f3436d883d108e21545c8892b06c61e342c88cec8db70f3436d887f151e0b6c1c6830312ea033c55a8b61123e2e443c686c91d8e38aa5b0cced0b7a35e454e487f95520b6c1c685c919da249448f884117220c0c3c680dd1e1638aa36dcaa91572327c1c682db19da1d74254c90f121a215c5c883630b221e32002c00902de0f3436d848712ce26a44f28f230eba2abc002883d108e2e444958f270f19001624389e51352259c36d84a90a4e0b6c1c68cb31d5225d41068aab10fe283c794878d126624c45ee885719da00141b183610972141c3e68edd112220d403e8f1a90ff121c74e8a9a908b14542a744a985b60e341e6848712ce26a44f28a8d0ba633b448f885517220d843c5878d18020aac30b8dfa890f170c3088ced188e1e32004c009146a0cd424380091532145c51a89fd12fe2af42c782db02de0e3425486db108a20f44238af510aa24ac1b1836119da0a0c2eb87b110060cac0d0c1a10166054a422ca9916c22b3c36d89fd12fe0b6c1c6830316f6249448f8d0d10fe21541b18bfd108a3b9c76e4bfd815a038c3f087fd065606840a94b7b871a0b6c18180cf19da16f45fe4b6196c22dec670cc9f19d92dee1c682db06063aa436d89fd12fe175c6f487c910b21f941b1875d15123b7405689170342066407187f9009604a2254c48700122a6428b8a35157a05bc5bd8acf0952249442089751e3121160678a9918ce153c21c8a8900963b3a254ca99146a145c5bd8acf071a33b46708843108a22043fc84a89e332b145b9c6c91d8e2a9a254ca990952286c6338b729e07069c0ce812896e716f42a68549019e10e4544804b16e533862de82db0606033c5fecd79154d2dee64f8ced1ba616f42eb8b61071a2a6416d8de910b227f44e0897f19663aa4181820d0f921f3406787e5106a154421c875d1512243c48a888116f6038c789804b08fa108420f88a096f702b4058836511420aa478d4009890e163c0b7800914560f3419a89e912d626b416d838d16f6249448f884110aa2e4418183630f161e346008171015a1c440d28bfc96f70b6c1c68ced09722dec45d817502fa0d8c181884110b122ee2ef87b111752c465b083028013121c2c7816f079a0024512851719c22c42777c33714013b7e00d88ca99c30ccc5138e2d125a28c2588c94b13920b6c1c686db16221e34499893110822f7442b8cb3060633b41b1836104fe07ac05685d70f921f343d8881d106a200c10e81530de201f412e4b118db626344e482db071a185c30a8b11124a247c420885517220c0c1b183610f1602b436c4b11944e185430b860d0db626344a589c905b6) (q (ReplayFast.packedGroup 6 0x382424e80250aea257428288f70e660b2416888cb04ea3854175821711f9013e00b801500263c24483874b0e92250c01b8033004e00d44c588fd009e246c6cc85510b7a1f0c4c089131f7a242c3ac890f122a243448b8bdd104e2e44464877919da0a341c38395117e1adc4b886f10df60ce44818b01046e0f1c1ba8d6d0f1508de2de8943127a005c00a80130812102c164866b119625b410b83891b9a092411b8ae49f7b005400b80131316013c48d87c31302244c7848907006e00cc3a585510b7a3f6c2fa896d0eb2243448b8b9111921e3432a83c7038a102c1d089af800a25523e1c98b135e1f0c4ac49af8e8a3f223e1c3dd135d013e00b801500263c24483898b11fa0ce400a8013002e262c47e8fe3121e305c16b8749006e00d4465804f070e0c0410b8fbc809f256400a8013002e262c47e8fe3121e245441388cb009e10241e3890d15ea0b5c58a404f982e2e746068017002a004c16b8749128624f401b8027006a0b2435b8971042e0c04182824f070e037406b80df16ae1df448586fd11423e843418ba50f461f0c3e2804f0bb63c1a7f1c017002a004c7848759120d3f860e081bb07013f7e3168b309fbb06f409e498b931625627edc74b006e00cc00b8015002615442f585f5117a18444b6498b9fb626047ee8017002a004c784890713160e1c17589550762242c62c8017002a004c3a58bdd10ae1de45a185bd028e32fc2da89610b9222f27eec2eb12aa005c00a801313160e1c3a5860d12b20ec44858d3912622f743bc85bd197e25842e985c912da22f430f89649fb71d144b28fdb0c7618f404a871d0f360f7c4ac4fdb8e8a1e743cc871d0e3602541f089589fa71c7438d80949f931e6c3ce871d0e3602547dac63d12c93c263a289651e12254417589551f6a0f1c1e689810f361e7438e871b0c7a02527dacfc91e122544175895512ca3ed44b08745002e0054009876d0ede1b242bd895d119625c447b833b1fa53f662bb8c189f933c247e489509fa7012c2238fcf8cfe08ec714884f104e2204593824d09021b0416484f519b53f2e34186850f4538ce10b8e3306093d762238b4f060a1ce47ae48ad915a14da784c013002a005c7848fca9f7f08ec1244f09802e005400988ff12ca3ed44b08fbf12e23f4c16b8017002a004c78489131dd203743bb8fce9e1325947da89611f7e25c47e982d71e113efe4b28fb51f7d3f5e048846c9fab1e6c31e863b07be02527e7c4470a6e22bc4238fce9fa73f4c19987450edd3f4e4b28017002a004c2bd88f7068225327e8c6fd0d061a1457c4fcf860a085c4a64fcd8d923c244b84fcb9216005c00a801312263ede7db877c9f930d2c4ac4fc78476232a7e2c09307cd3f0e1ee879c9f8308ec4a64c7f8e9231fa784c017002a004c4658f0912b91126224844115f13efe3a4801700d600d47944fbd8d6e25c27ddc817123d3ee627485b89f6f005400983b107420bd27dac74b0ae636627d9c1b503c53d462b88f509f6303dc18d4b7596ea11fa1dcc3b7077201ca5a8c77d0ef60edc1dc8b5098a71df43bd86b30326314a7d7c8db0d853a5e2848e969f5b1d445534fab86fe0a4c1c24fa9854e07c412d4fa78e760c027d2c1b503bd12ae255844a9f4727ac00d80191211365e44f88a10b36167c21286d30c3212b46cb4fa18d0a0b744504f9f80822c047ca4f9d95ea205c19583290d1204140838ae89f370e342e48ba386062e8c2984f9986922f3a7cbc1b702253e5626b81ab15c93e4e19582ad06593e4606882df06052fc62a6854f03262fc27c7c6af098d3e3600d801d00893e2e0ee81449f13186461f4e478686391a7c3c033006e154a630c50118c13e162b584ed18813c5e04f80991e2d3e0e281867a9f030b4c2064f7f8a12166a7bec0bd01f53dee16987329e43085c79083049ef30b2c1244b2d81ba326459683029eef07ac13f825c9eeb07bc10e4f739d262d627b8c0dd024d3c5642c89331ee11ee601580290f722ddc78a89469ee30d84368878a9edf16f46764f6d829e052c0714f6b8a663da65d5889a9ecf077433a4f659af2153c2f98f63884e116a7b0c5170bc21532759c0dd1d651f6e3ed861c9ebf17cc22d4f5d974614ca6b4cd531ad13d6e2be876e9eb3085c1254f5781ba31aa7aac0a3014e14e433b4d6998fa1a4463f47b78f6e35a27a9c033006e25842fa85528f6f028c05387b70cf53d4628a854c9e9b17943bd4c7f806a00dc35b496998fe004c4b485e50a3a3d342da81d502cd3d3e127824b05420b2a7a6c5e50c3e19d27a5c1d508193d265e084d708fd3d1e2ec8f4587221de27a1c8c718de3abc3e242af854a0abc1264f41849a092c14282ca99570b841958e4d0a1a02ac0598cab1a053cfe34582350d813cf62a48f3b88523ce625e845a9e6f3a1c2a84f358d1a1bfa799c5090a5d3cc634687aa9e5f02ac0844b1f84122c7a796c2a304993cae1e58ae49e3707cc78d4f2988b21ada571cae319d9324e1a08c929e4f2b8c1814f258a2a145c7154b5d8e1e119c5ae8c3e8ee315ec3b84f2390da230a754c34102de3aa45804f198c2229aa785cdff0b713bfe27384a29d133a242d94ef58ba63382773c6b71dbb248c3764ed583360caa767c6990e993a260dd85b88963196425886548fef012c3fb4e87830602fc07d4dc5830615426e1c2db1b85) (ReplayFast.packedGroup 6 0x152c4a8839b063d152e09289810062005c00a80131196152c3e789708e171c2c3e847cf86721d6c48a8b27006e005c00a8013006a08ec66789688a97005c00a80130a96242c1d08013002a005c3be890a8a97085c19c82d906b2250c013875b121e24544868919181a305c4138b9115ea1bf41828301072a1bec58087c50f9220e43fe88731956152c06e80d102a21f3c39c86a70832112c70a8db5059532ae1ea832b03521e322a5c339042e0b643ad890f182e0c041ca830506b21ff4655854b197f02b40a8454b86721d6c48786fd004e0b6460b8301072a250c37d87c90fca24345c88305122e232457a893d0a9625b465f80e301563e4c5b94cbf981a32fa2a5cc0d0a9632fe5ab82368a9725244a180370066005c00a80270026246c071857f0162365c45e85e10a2e152a655c339042e0b643ad890f182e270e3bb8300935f1ddc18147cf85b224f401388a11f421a0c3d1810501a21f3a4c5c3d5020e0caa4b4cecd120525565f6890a8eff145c2a843b18c221e342cd83c7028e0dfa034c3990f62218a018c12512aa01a43bf89691292260400b80150026241c48583b111fa0ce44c589af12da2d8c0ee80150026005c1d888fd06720f34170803300620cac081813f0af225924d7c3cd128624f4013875d121e243442b8b9115ea31fc3c58c011955262e1d880050026005c00a891b0afe3d4a4b4c9810026005400b8907067e0f341708b631f8e0ca23bfc0150026005c034890b076204944d7895505c225a47c580150026005c1d888fd138632fc6e588f701ba398c44d8817175620f4181838713161dfa731c0150026005c34389031ad219fc4b84dcb869e3ba24b4c9c3002e00540098509004a22f42bb861f12d1270e00b80150026246c2be8f5280d3255409280691cc625444e18dcb12f1270e0928e6312a226044e183cd05c2250c49e875d121e2434602885717222bd43c58d3918020cac1948dcf0352020441a82e1079a3aec0278033002e00540098035063e0e1c465836104663c5412e4e638c96260400b8015002632fc7318907071a0f341708943127a009c3ae890f121a2f7460b8857172233b475d878b1a7230042548dc309721b6445d4e639cc63e2e2bb89649cc7005c00a8013119632fc1708e6317b62592731c38d006e00cc00b801500261b247e68971123625d42a7867f1cc620f2774c03300623e2a65fc03300620ccc19b8339129225e4243c5831f1501a6092898112aa0f341708943127a005c00a801312da3f8c47e8487071a22f40348ced1916249448f88411a1a2e4442a8dcd18020d8c1b082ab15ca1ffc65f89791fca0cdc7744fe586060cac0b881a0997f270c65f4069802e005400985d300d2145c48d4fe3824a26044aa83cd05c2013c4a1893d0066005c00a8027002600d46e5831d063e241c19983870eba243c4868bdd10ae2e4457a87791e8e3aec1b08dcd18020ca42eb87c5054e1f427eac31d07e60c7a77ac3391de93f4e20b848a9f83214c1964125824a3f044b287531fa93f060928017002a004c7e988fd05b21e7c1e38b3d120e270c3af890d15ea3f041944ef78a123bda7edc7430f3132fe3258c9f12da005c00a80131dea33b448d85bd1326145c65f4fd3809e00cc01a831d063e0fcc3cf4fc98f62218c1cb4fbd88da15ba7dbc6390b653ed6317879c9def03747cd4dcb809e00cc01a8dca824b3f4c77b81249e130f843ce4ef78ea62592704c81712190ec60278033006a0ec418f49c3809e0ccc19c89c312a1372e1a5831c9b330e6c1be4c7f87a2372a4c5c017002a004c2de85e5117a142429849618a12325a352c6230f3914b6572852987a6373c3c5409584e21ba2034c017002a004c2de85d3197e246a027c9590e8a013c4c080690e3a1c6c04a812587c23ed43ce40698e8a1e643cd81c107be025431d8964809f013c00b801500261d2c3a48037006a01a465f8961024a242c35b894d12e2005c00a80131e12241c199875d121a243c60b8b9d05ae14a440b82370bba176c342868306660b5c4a1893d004e1ddc37e86a10d3e1f1418085330f4625440698349129114a600b801500263c24483875d121a2bd44878c1717ba2e7460682d7128624f401385290ef21bf437d898b0d4a14b4182895105d625541c883cd1dee08cc714498b8e72250c49e80270a6e1a9c0bd898a8a531ce44a1893d004e176c2ee85290d4e1bf44c5c20f198104963bd80698b7a005c00a8013009e0ccc16b8943127a009c092890f121a30345ce8bdd00d2258463f89711f6e242c3bc828d0df608dc4c586a50a6e05ec3e28e75041e232a4c5c013002e005439c87c3969e23fa11bcb9d11421a7c2974125802e00540098f090eba241a034c017002a004c0348fb7121501a65a98b910e9636642de8017002a004c7848907009e0ccc3a48037006a1dd43ae890f122a245c6028bdd104e1fe44648779051a1adc4b886f10df6240c3e1898b0f1208dc3068749006e00d435b89710e96366400b80150026013c19987451286009c0348717004a15d433f86c108da23dc35f82ad0ade3e7c081817902f604924c5cb910e9636642de8943127a009c3c382b1046e25b432a838918de067458147c38e9636643c5870300d208de2b8896480d31d2437486e7006e00d435b89710e96366400b801500263c24483806900d6))) (q (q (ReplayFast.packedGroup 6 0x27dc80c89c719a6278c3d289f717661d043df8cad0e8e159421885692032271c05180a70ce627ac2a689df0ba602140418087173a324445b80c30b6a39742848cbb193627bc37889cf19e227ca80cc7bf014632b43a38741014204fc80c89e30aca10c445b8c918d2a1a646485019821a278a656ccad13c537765c6875c9ac71f940704cd3868e272a656c083010a021c3a387bf00ca32b43488693094616cc72e87a513ee1a5445b806304ee1d243a08ddd138e334c3ae8cbb121e277c5ee857113d611b42e1856f0ef202f406183870aa20e0c35689d3063e33b45fe4cd38f4a0cfc4fb4cbb8a1217243d289f70e9219f405380a50eba340c4878915019e03745ce8bdd164e273c29787f1096e0e1c146831f0d561cc44e587031e7e1afc20a8cba995b1efc3d289f7010a020c0438c910d321a5c45b8759121e2e7460b887f066632b45fe8d6313be278c6ee89c701ba1f3c72e8cd313a60b6c1c683029bbb1d1c3a0810d1f79040609d81009ac7021c64886991ac61a5c45b87bf0e8e154405e89e30d2e1d1c3a08fbc9ac701947aa4cad8f4a27dc6488759121e2e7434b8699116e1d1c0328cad203233c634b8699116e1e944fb8759121e2e746568bdd0f7e1d243a380a7014a02140418063010e277c115831f070e1fc472e85b30dbe1cca669c747163521fe4f787a513ee1d644878b9d181a1a5c34c88b70e921d1c33e887f195a0c7410486a7087215444ef8b4f13b532b63df8747010a020c04380cf017e03c42da89df0f9e397243fc9ef0f4a27dc3ac8915164e209c4878c17181a246434b8699116e02a4366867d010a020c0438bfd0df61bf44e5834312ea085c3538d97195a21fc20a8cc290ff250404b87c9130621fc11a87aa995b305c5ee83951bba0c2243fc983012e25043e487c50f5620b416e825f0fb11efe43f89ff0c1a029c05287bf0f4a22a63ac89f690ff21fc3d289f7014e029405187330f2e1d644878bdd11521de243fc87f13c5225644a84fa90ff021404180870c6618a472e85c313d51e9657e8cf119a6277c4ed87a513e6354c65647a5814e029439989cb19e2111c29c867d1306025c4a087030e2a1b7c4ff877b13f6406c4f587a50ba61bf43c48d631266278c426857b0a6e21fc06d89c6a03715dc4f150199eaa154280bc42d08bd1e963a387a4a02b05942dc50139a12346a678c7410ed61b244f787410ede14e43a3867d014e029403289cb13b63d542a489df088e1ccc3818d630d4e085c6784d63919a2d4c6b14ca3814e02943788ca29eab10b422d4c9d814a028c64e47b78aee1eda591c9e30c523d52063c0c7164540462de8d028c9f0b74327500f8286051405e8118a01b323472e500b81ee1532804c6a70e760c1265cc0a5014632e279ccadf1e71401e53190059b122972801c19118f2400601080fc9fff0bac18c8ffd87460e940394ffb8b8618442ce4ff987c609c439087a11fef1d043744ff58e8a0dfc1c28193052601ca7f9c89d126d3fbe28a8fee9fe31a5435b4fef8ae61522734c50f1cd13fb61758fb09fd71dec2fd8fe987521df271cc5a10b32068c0ba8e389fcf14245704fe58ab621047d386a69fc73abc329865509ee05e45814fd98c7a3c22474c7511fb1217642e88e89f9b17847a84fc7927a0b8c3d54fb980be23c437f4f8d8d423e9a7c5c0f101f205a27c3c5171f7232327aec9c70036007400c88f696a32eec52a401380262d421dcc01307713d4e0098f8c98a7004c6294bf180262fc2023c013008d30d60098c348117004c04549bf802626fa044c013011101160098044811b004c0464e078026381a024c0130091387e0098e1e8bff004c2ff45fb802617ea1dac01307692f8e0098be29763004c5d84c6d802631b2584c01316112c2e0098b0a80e7004c0394f118326061c1c04ee9897a1282731c18502cd393e14882749c67111c6b041e1831a078270ac33905b22f2e5e5875a9b9708ac18f4c7d802631f26cbc2391e0a1b025d4c215041e2be25b9c21105ba0c12571cc550a6525c606e897093032b8c5ac497980963a94266847c92e3111c5d487c292db243c6068b4e92a3012c4a849698c361e324b2c39501b20c223e1c2170f861cec5a7495d8e0a1e2a4acc43d0d061a9a4aac5010e592546232847c929b16cc4a4c4f10dcd250e38f86370f41067e0ce819f0f1924f6172850d1141133626684fc899f196c26784fa91ab10ec57c4845888214ba3f8c5c90ef11f3e28485c90a61004e00989588a9715d4422406b89ae1afa033c2710ddd013e16283ee806f09c41f183848063084c78840278362046200bc4410f5500563c68c010fb5004e00b8015002600c40138954806703747194027802a004c00b804f12f21dd4013891b0a9600cc2b989648067019c01b803300d6153c7c385170c0d152e01b80330afa153c28a8964806b049c3f8832c804f013c4bc8027006a25c2092c4e70add00d601b80351b1d009e00a8013002e00d4018804f12f237e447e812513020b644a1893d004e152c46688d511ae30345c88bab1192211c4658335042e0c1418080df01ba0e4c4a4895d088e1f3c4b685d31b9a14bc5b98507004a0f4c72747cf8b06372a2a5c0150026005c01a8031009e25e46fc854b11f91f0e10b8f5c8a97253433f8017002a004c10b87c2809f00c40278033006a) (ReplayFast.packedGroup 6 0x1e2c3c48d5b203e1cdc29c83c70c1a39742e98f930d5e1c8c20685b513be2cdc2d98ffb02ca11541218207116d26be17b89f713fe1edc4f5800513a6272c1a1877507ea14b44f787a5010e01944f1853919721c144f986e90dce2b7c7fd827308b212846a588b7201a40fc2da8c130f1a158406682d91b9a413406789ae99731edc4f587a5010a020c04387891ab6183472e851d0b66331481686e898bf082470a4c4b998a16ca58fcc4b0b0d0fd61fa852d13de1e94358430f8aa20c3c3a643f593c614b44f786c913ee272c19e852d13de1b244fb89cb0a721e9458f89cf0d6e08241128d4b18be08ec5b283f50ea627fc3b08915121a245c5938af51192408c39d8329078e0f344eb89d3069232e2811cccf13e614b44f787a50d6e08943db89eb010a018c36086c30e0611dc37486e704ea40b43299023105627ea1fac52d13de1e9435b82251a96413c081875f121a2bd41fa832ca09f14b44f787a50d6e08946a580a301421d34187830b0279317e29689ef0f4a1adc10489f7138e012c62f4b1f8a5a27bc36489f70ebe243c60b85390f4a0b6482789df0a2a1adc58f8550a09f14b44f786c913ee1d7c4868af5139608ec16c832d0652069c1e38b91122a2c9c4878bdd0a721edc4f5877b13f6174c826875320961e6a826c7b713d627dc4fd89d7078e0bdc4c180a3012e25044ff83d31ba61de41c3828d08162dec08d8354a0971c0c5eb86c097cf012c5f38d1ea0930e1c70a50478d922db2822c0dd066e0c0a821c4550aa140363db89eb010a020c043860d0c2214e4806504185120a1c124503f8a5a27bc3d2806305e60bc417588b704522b5a7e0cfc111c540e63a78e66a06b07e41155027819e0c82811c7b713d616f42e98f9313be03dc2a8452d9aa614b25c3c0f7063d21fe28e8b868a5b27ec296887e9f271edc4f580850106021c2e985c3204e277a64ec39b19393c8638a8d5587ba1e6a6a5c5210a3e22da68ec2d9065933d608381289953033c1c3831a97430bc41be4af787421e02454cc590fa114b667a89f70a5a22a44878087010a020c57b8bfd05b619fc45087b713d624345c88d1d1742271c60b834502de31fc57a88571306025c1e68d3915da0cac71486111b9e1c146548ae508321ffc4178c5503423ddc1b34d1d8f6e27ac30a8d388a5b1edc4f588a9121a2e444e9852d174b185461f452d99ea27dc043808501062bdc5fe87b713d62e844e388a9121e2f745d289fb0dfa374c4868af51722025c4a086fb160214b262cc71118431e2c15690288a5b0d144c1809705b2262c2964ba593ae0e8481a4ba1810e02140418af717fa2e8416c89df023622a448b88c9121a2bd45c8890f182e303467a89f70f6e27ac4c1809712820ce46e689cb042e0c1406f80d716ae22845d287eb101204240e58f9318422b925d0cd551152243c60b8087010a020c57b8bfd19ea27dc4f185390a2a352c16c8f2113952bde67a89f718b22e844fd8af719ea27dc3ac8915164e408c68e89caa0471edc4f58cf513ee275c81189df0eb224345c88083010a021c5d089fb2072170c72e85170b7a227c81ec7a50dce1ba47fd902d0f1a34e41e38aef13a540e64eb8ba113f6407c454ccf51151408e67a89f7119e33d44fb87b7174227ec03280610a4e182c4eb87a5014a028c81c839b05d640f4203833313961d744878915113e2c9c37889f306fa2bbc7fd86e71a3b1c0c68e4ffb828e1edc4f580850106021c2418ffb2046397281ec7b713d602140418087078e1e2c3c6870313c618343088e5d0a3a16d41bc87a50de21ba44f95039974227ec3db89eb19ea27dc4e98c7f0ba6275c3c280a5014602140418aed1a720fc430a90390666101c1c3903b9a021de281cc3cd05c21edc4f58cf513ee260c04b89410eba243c4868bdd10ae2bd47a38ebb1b9e1bec58150358a721e02605c32d1816092a67ac69d13ae33d44ef903513c540de7338c1901f540d629c806100ca1d446bc85731fde3bac60c845b2067008407d50319dd6044a67accf51ae3354c4fd4cf59ae2275c3db89eb010a020c04385d320620ccc1a5834f17fa272c4e382d9042e33d468f8b55205140c605280a3081e10441e38387205f350c3c5502d8f6e27ac0428083010e18343088e5d204616d2815c4b90966196a811c49f204540a633f86c0a04f145c72e50258ec61522811c08300c2408c00f827302cd408e0428063116e059413a5021885e11b280fc0a7014a028c487890d17ba2e443bc83870e661034381901d878e1e2a80dc5dd0ef140662ed84430a5d113611b844c9d5b148c3a64daf81ba0c2258dc52516352c8e112831e8f6f278c59187b713ed2f96499884d1d5a14ba591cb2313fe14e405380a501461d644868b910cee2f943994d758412092a678c74b0a42334e07e831e9977127c2d94cad838e1952651c43108d9324605488b698ab1d6459786a68f4b14e43d2877b13f51e9629c87a490ff328c4ff47bf82ca0e0a3d2ccad0f7e1e944ef87470a9210b43a0808708da35d23d2cc91019e1efc3d289f70e8e0214041808700ca21fc3488693094616cc72e87cf18aa1d6243fc7bf0146029c656867313d6174c64880cf0f4a27dc4f78cbb0a622e744878761066621fc57b4cbb99221efc29389ef0e8e021404180870a12397437885b513e633c46d74c918f4a)) (q (ReplayFast.packedGroup 6 0x412483d8915164e243c5ee851b0a32009428b8a9b0e961d0c3a38da90756064c0c2818b154a0e143bc81f90b861adc3598a9d0a761e6c392867a9b530094039908304460a4c5508207070a08c470b86871b521b02824c5150a36146401285170e961d1c0378071186a08240fc82252116412451f508d80da099c845c37d07060f940b4508384e61ba43d2871f094142061cf839d00e514f63a386b708ae14f43c0907f87560ea403948a98a2a420c5538517153641fc83d890d17222454593890f17ba1d2c3a39087154a22a41c3837d078e1e2c3819080a1131d1c37448a993c226944b186f10ef22a8437e86fb0b9e1ba43e287030f161e240d586191151421e28a8e76a10714548418aa5210b1dec3be83a90bfd420e83f851513ee42063a386f10dd22a8283fc5150a3614640128273154241fc3788aa4a0ff145428d8519004a099c2ff877a9a5f0c64697831ea0fb1bc45504f8b9f160c7a83dc75d1fdb145419c8a3f06660cfc5348a0d07363fb283cc26706f941de38b871900313fd67fa86970d32232a7fac6e70dda0afc38b8ede80c301847fa4fff80c23ffa7f5c0611fd5004e0308012877301841dc4c5380c2314a5f8c06117e130d60308c348037018400d401980c2006200ec061003938860308e208bff01842ff45fb80c217ea5f1c06117c531f60308c7c976301845d84b0980c22c225a4c06116912cfe0308b3e80e701840395075851a3f22839c50b0a1a2ba2838c219051a0c02837c0610bda17a4039506d81ee062c0c68fb10e961532835c18502d141a63498695120d1fd6030801d0fe934ee03086370c7234ea2afc55f1c09419e5a98af519861cec196506580c218a46eb8d5907ca2cfc6af856d0a42044a7fec0611ff9418e079834913653b7e030801d1dbd418628e85bb10fe16cc82fc18719e1378605e8112985707046f0486f98562e0232cc44f10de196260dc46709ee11fa143c335047619fc10b86a7119a235c5a98af50f7a211c81486c306520cb46cb824906020c1426c81a7050e05ec3e88c1a978715dc5e1505d80c217cc2fb8072a0b7342c81450598bd216e282bc6ed0dce0afc13a505580c2006c00c801d117d414e37386eb0d32414615e8274a09f01842f783b90ef941360c8831a98db0184636504b8e9e1dba81fc023093609da81ec061092e01cc2f381570b6940b617982f111f933c60db8cf0a04705741c1502184d61ba280fc705148d403611d823d04353fee0ee8678997f167c2cc81a5197d3f1e16787329f5b0b4c2084f9b80c21cbc39682d30a0617ec5d88782822304440444f97837a03327cac4df02453e4e1e682e106613d6e0ea86749ea7001451b4f1b851e0b5277bc6670e6502de05b81509d7315dc2b24e83914224c43c74e4f85320df2712c6f1148d387e1708a369ae312fc2514d5394b6085c50f4d4b837a0f9a67ec06d0c1533c6061816699af294c06e8a04993b018400c8f52992324ac54785c915512bee285821115f5309e136837c97af0efc2dd85b3030e13143054ba9831e0f125ccc2bd0dd12cb631d871f0f312bf6390879a93ff018400d801d0032242a023c2c3008d27ee54f89f71549011e030804693ef1bc44f9c715154100ce1a0803293b714244ed49ef868a2cb24e9c2f713a527ae28a8cf0916f1d0445b460580c2060c03946018c0201bc30249e38e763f1a4efc02d1751276e16d8f9a93af00b45cc49d38f0a00124e7c03f1d71272e16d8ef69307026c67e49418a323892469c4f11c1523463438cd6916f1d1c70f47b780823e523d2c69911a519363a78f5a8957105c25545398e9e3eb2296c2831e3510ae3498e8287eb139c81040a783f2393a052c0c31f2d028e030801b0032007448940a180c2309a023c01b008d025e3fd88ae80c301844ed408785c20cb2042c2e11201020e4518ae480cb0bc43a6406193ae01842968afc80c71d4c28a874c80c322dc4e7852d13de0fd4030845511a2354c4fd87b713d627dc05087a51306029c0528097010a018c4a087330e6e32743818bd70e2a1abc4e9827913e6272c37b86f90eb2243c48a8bdd164e3d1c35f904b1e7e1f1423282310f46081c64840618f6e27ac4fb8d5313f602841fa8439010a020c030808700ca277c22c860b0ba610ac2148d610a12278c72e86330b65028645b89cf16b627fc4fb87b713d60fd40428083010e27ec3ac890d172202844f98cc50a721c143c489e30c1a184472e851d0b6502864ff89cb0a7227dc3db89eb0eb2245c464890d1722243c44f8bdd116e273c4c18097010a020c4a080870142028c3c487030e22278c3268e5d0b8635263bc8655051a271e0cf8fe28c9b147481e40a38f6e27ac5e084b30d9a14b43d28983012e021404180870c1a185c308864d13c639743bc851d0b660a3481686ff0dd223ac3818deb0fa102864fb87b713d61d6448b88c9121a2e4448a8881180a22dc4e783f50872028c05080850106021c03284791d4a119c4e389e3069232e472e851d1a9618342d984291a9211626a5c7b713d6260c04b87890cb231bc388819f19f932e630885c30ca522de6b889f7014e029445b83390e661d8448a89cb164e08ec82549af86720c0a45bc7b713d627dc4ff8759121e2f744868b91113e305c17b83f50a5a27bc3d280a7014a028c0428083010e00144e989af0e06) (ReplayFast.packedGroup 6 0x44661fc8732a22f0d247d850f9a1de145c01190f90b6544563788a70a2272b1c56086f1159944463828ac6a21f1c1455f5101804643ac87cc48f08b543be01190ef0d921172877c093012210e4885869521de43e430686310c42440463683eea21b2b4c3b0510185e20f1c3aa874d0a0e4404552878d126621346028759152a2ae42e9852ea2032b3c5688a9921f62af287cd10b0046116425e86af0d2a0bc404991010b6d43be31b871b21f243ba885c02308b9442604990fca20f37f456850eb8c6e43aa882c2d50e65440e11d8d36937b2b0c4de89f91466292c143c2d9050d44061bc90fca1ff19fc3438abea1fb090c10350fb8ba6358287cc0230a3a16cc87bc48f08b143d6467878ca1e7174c55a50f185b2132a877c02308b212f426090ed88de13ca875c5b30a2e1172874c4c108b13e760ae818f0705396e7ce881707a6396a21fc1910326006400e843f21d622fc17088cb09960f348568753004910fe00e80190322064c875875d030e01bc030843f215a21861ee80a2887f01b43a28193030e0e0c13b806f00c20f1c4868b91003200743a0878b0f1a1c0c30686e7094210fc2f38908887f01b40b6806f003a006401c88b310d61d0c1ac815d0b6a16f458485ed00c206440c989ff12360f1c87486150c2e43ac3ae890d122e30145c88af50f162eac4928779051a1c44572886116020e5c21f82d9161e2ba419450eb8e8a0ccc19c831b11f943a63c68933126224dc6028bdd119243a20c5c15d0ea21d141ac851d0b6a183430f86350ac2155400c8fa30fea062c1bf878121d627fa0c5c01900860e1c7fe818b031e2ff42a6813f05b2246c4f78f5ca1d742b400c88b310d605b41e3878d126624c449b8c0517ba2324874891b0a9a03d407c8f5d19322ff2874c5d30eba1de43298339096641d2873c74121c5439603990e3892e1b9a870c1bd036e0e1286fc1b70186046286ec06f00e20f0a6eecddd205132ee2918cba9e570f2479550db8e8e15ac2b484ed194543660e38655035204a286bc2390e121b027bcc2351ef142b600d90aca1ab1304262867a95f72d3c587853715f614ba869c5171f0e33142dc50d1a12a0c7a867c551019e2c42866c7170e323272865c73305663c6a864c509153515b6039908d0ad9320613486ec82d714742908187190205ac25f87a485d30ba440b50c7819e0512862c7490639430e1d590c18aea402a85fc0f70a9539ae0a58e6aa17b0a347f14fb59f6a2a8285dc71d0f3542e622a86930d6142de2a7899f01f542d654b8da59b4a2a42859c0dd149e276c53a50b185a6384420650af8cc61cca32ec65d0ef542b600c801d120942ae27881c1058a006a854c81d0f91429e24f9056a14b007400c801b0049133623e84cd0901428e03984570a9142861da80fd00da08aa84fc6f1150530261a3804b0ec23024093509d868e012c5b2509b8afe41742a65099844a0c7284bc2270d6d40f6312903ca12b0bbc1768904a1271bac373820504e91c2e386870aa1230f843cd456d81e60c6a2b3c5670ad9423e2e4859ea11b0ebc1d68072a10f421c2da508b8a2e3234843c5b302ba125c03950838ea215cc638507b8752377a7d2c33f140d3c9633d8fa50ce135be3be877b0bfa0ee2326c34b0c9934de3828d6f199d22a611286b6875734dc792890d15ea2e44487851511522a9c1d58a550a0e3fb417083cd06521aec4505049921e2f741c682db095233b27f6caed154d3ed63788a9e915322a44928c051e4b34dc3ad4da98e36006a454c8a91a6f14544fbc33d144d22a64548515210e2a9428b8a9b0756295428d8519004a1d0c28387470a7a2a742e18b8519da0e1c51f89f707be0f8400d82e10eb61c6c4878fdb113e228430684e90b321b9c3698aa093ef1e743cd84f10e3a27dc00d8a9f036a089420687270d6514f63a1853d0e3a1c6c00d83e11f6922a628a8a6884df09bc00d453d8e863f6c3cd81c10c5a0f7c00d453b867228fa1d5c5150a2e2a6c4f089a512c61d1c83d890f121a2f7444f8b9111522a7c6d48aa70a7a0e1c1d583c706d61e2c600878d210e1c0c30d8aa50ef212e42e786e915421be43868b02875741ec487889f121a2e4428a88a9153e36a4553853d070e24545938bdd0a36146401289e112c61d2c29d816d0756061455283850ef209cc25c8aa10df22c045138705199e23444ae878904721eda29dd07b121e305c44f890d172214544548a9f1b5214f41c3851715362f747f6851b0a3200943a58f25070a421c0b48e17154a06bc3bc85bd0b862a7429d8209044a34dc51f453b8e8e1adc29d86749e4b1d1c824453d8a2a2a9c28d8519004a145c3a587470a7a3c941be904983f2099c61a4f25878e41241c181b902d114f628a8aa70a361464012874b00da14f41e3878d0c1a3c9482e9049070606e40c0908300360f6453450838a0219da824c27312ba2a8229ec5150a2e2a6c28d8519004a1d2c1be837f04da09cc0fc818702aa0604550801b0a7a2a948248a9d21161404841508b8c1a3492841c7470ce614ec35b50498e96141c2e183b09b5314544548a9f20f6243c44f851b0a32009428b8a9b0e961d0c28390491b524234039908306fa0dfc1368147030e05543bd801b154a1c6c3d0860d0c5a269c2cd50838a2a420a6d4c5151b52420e1ee8a689b530e1c28a88a9153e))))) (q (q (q (ReplayFast.packedGroup 6 0x46561628e2720a530e6482860d234d251e61c86c9128d4476685895c928f028461c86af128e466c8ca83c7223a46748d4860d22be45f48d5852308a616e41bc836d02ba01cc169829aa357241c87a8904a3532c6c8d28523120e24144818759121a2e444ae51a78f1a233c48351a5963645f42d9519da23a46541f7511d87ba44728cdc093057a0adc8b18cc5202a16e4045836d02ba114c8b7515f803213a480ac525202944768ca83e323360f8c8ca8b1b22fa45cc05149478ef6251a885d08d21df0bbc698494798721b244a34e31959236245194d7f8ade15942bd80a4928f44748ca83f10126331405091631afe30e435783c7128e1d142d985b921ee3f547184947a23a30e405083c721de251c718c60d2216187c8ce8aa31c621e32885d15f000a0b6451b4947814230e488e90ef223a46541f88093198a02848b182c51afe30e435783c722164694199911922ee187c4a351a5864243dc2dc50efa32a0fc48b186a921dd401e8038a1ea33b298c1709142a23b35fc61c80a1223a145c22b90d3233a1e4c3ca85b3198a137c8be815b231d46768ca90f71afe30e435786a9014243bc3a686370f2e188c064917705ea423488c8320a23b0f7c8ca86a9223a46743ca91a38b66468625e842908b12d465a88a26a33f423418f511d8a0e148c292917122fa242c48d86c908721fd488e862321f63e8a88ed11d0b6d46768ca90ef233718dc8ccc633214935fe6bf83e8a2df0a6c03949478c1a2a8c3ad890d17221e345534327864e251a6bfd16f0f2e465431b862322ee35fa8cbc5070a461494485891b121243ec4835195812233148a0518ba3161d6a725c6871c9625728c9c00514c5462e4868b9123112de65bc8952a3132574538516f814245bc291852522c602241f3516f8b6a16cc0dc8fc5198943be3a685b50b6603248be4c39814243bc28b915b22de434c0b2836d02ba1e048be85b318720f641ee918b2312464632389bf09e2138c228918f9ef601ca8c5c631230d30e6877851722de0284869816522fa16cc306836d0f0205741bc915b078e10e48c583ef056e022c22880730536082461c9106a31b1c143c74c39a1fe1e3461c914aa3170f8c8b99186a31318848c3c01d22d546062b98e06a2fb3314214808ca2df1dec8b74d539aa628da8b7d16f21de456c8c383f1058a0adc8be90af2301343e687878e975b0b6c42a8baca30f45bc877915b07e246160499183858a0adc8bc51818a2e15348bfd0f721a545f687785170126312a8bdc705159145e68bb8732a2df43bc05090d3037245bc31b87970c4645dc6be916ca2ef1304282516fa1de459628b8f3b0b6543be3bd90eea24708b414d50ef814245948b790ef22ee0d641df914122a60f1c21c845d08c2148c00e80710b6618c4278822b0c1a1ccc89182d4a1df45dc1e390ef077e2c6c2d985231c3a242a8bbc3bf228245cc8b6516f858a0adc8b7517595a629ca8b7d1530e65459605091650ef60efc8a083f1077e45cc4c7916ea2e718dc2d991718a461494046516fa1f245b600e801922d738744ff51698de223b24c7c01d0032263c22f51679cc61e028b2c3bf0142458c8b285b8a1ef02fc87b5165811e457289cd107000a44e451b51638a46149404551618ede0fec33d515d88ba1184010898ea2a71304230510b856e0b1484684c10e6543ae037807107810286875910b22b6006c050915d0d2a1abc8a9515da1d6442c8ad801b056e0b14011913ea2ab088414d513f8e66130422d40a1a1d6442c8ad801b057a0b1428b913f0d2a1abc22b86e922aa33142d986c90142006c15e8695040e0b1417682d7056e0f1c8ae9161215e191a8b0c60d0c3e457e8a1878d172645128aec2b7058a188c2828732a2b707040dc8c8ca2b3076c03951558a2e007c8aa51578afa191a8aac54d21ee434a89fd13f0d322e6289fc08f2216008c00f90d302ce01bc22d510ba1d6008c89f910b0d2a1abc8a9801b02c607042db8cc5092e11628a9c2f1058245461368206a29f0f8c1f2801aa29b3e943ad514b945a2afc8a4c95d228f342c6c4513fa1d644fa8a2c0051c5e297a5ccc2c51731450e51a8acf149a0d0c51a84cb159d44fe011845d08b21a54357806f097a44fc8a0c1c1037216da89fc01f003602840b382bd0b721d2c103513d812244ee04983f0a273274c530913794b644d63788a5ca1ef060c0b350eb812243ac04990f707e144960028a60a1ef43dc28b90eb0126024400f863715e216cc7c3848f09d6059c0368279224944ce16d8baca24b008c22d86af0d2a43f43a28798a1ef008c87b912495c72b8c3ac51318282050c0c480fea25f1a1c3604ef5953a2a8c77a8a3ea25b1a1c549512b847628aa894c51d1abd44968758093012244941f8512795a234dc5645125a1d60244011801f21f244760b3806f08b143ce8798a90a1f318dc2db50ef8c1a446a875c09305e243bc7c3837921d61a5435790fca1d743bc7c3836d0f02145c01183c7087243e422d8071097a13043d290eb0b661834318911d0412441c89090ff0ab61a9c54f511d8a2e16cc31884f10c1a1e947c3836d0f020d641e3911d224737e44de9107223e4486499878ca23f156c8808a9ea23b024c8825101a1fe1a9c3788a47042e28ba87cd0ef1f0e0db43c083c7220243e430684e90f4a446e88390f52225) (q (ReplayFast.packedGroup 6 0x3f5c1ec878d003a24cc3188c051c5e2a8a8f1c52307c646cc00e84e30a0216ec0c3860aa38710b421485230dda2e6456f83790b7607048e151e187c618dc00e51df867229128eed18507dd476e13586eca3b30a6c6be8727239713cc00e51b387c60f9400e86370e3613ca8bcc6311939456e0e0915a86d302848e5917920de151c1f684c5078e46cc3578fd506d20e74169829b04d63f5c8e78ac7229228c28e7ce2d1c5e24345c891438f16407c4ae9141a1e228ba7ebca4d05b2450a1b4c0a123960fb48d986af0d5217848bc906f0a2e47448c28fd707de1d54048816303820da48a04fd7a39e3f5c1f751d7814a159a8eac2f104590da6135874d0dd21c9c1b450cd993a433424e86eaa39f0fbc0de81c10acd46b63199129167e35628bcc3ed0142472c8d985e107ba151c26286af1faa45d42f5906f0a2e29cc1f683e304861abc35483dd014216f48d6838723021d348bc879522ee1cac26f8f290535460617982f1122545e61ee83c70e9a1e4c86582070706059446590f111f944a631991289fab0bac8c04f2986f216ea4a3c3550821234e7f48b0886d30dd41b4829a87db028426289470d521abc1f68b9922f2234c8e78f290a2e17842a383e907e20fac7ea91d3800a2952469c45f11a6070400e51cf8142473c28b8c78a39f02848e585e1239d47462a08c78a39f45e41f689470d522e6435780a1078e31e42a3854107d20fc40de81b31faa0144002813f14be287c51b8e1921e13f562d687451fa945e61f689470d5202848bc85a50f2e1b9a8bcc3ed0142117c8bc91cd8bc231e28e2ca5f19da29228bcc0a107da117c8e5906f07da251c35487150dce1ba424e828f22f1117e291845e9e730a4c3be4df1867a132a2d6c74d0c860bbc044445f8042127c2d643ed9e72117c05083ed1be144f6310865f1afa00726f8c1c1227a0fc432382c5056e197c39943ed87da117c0e086310c3e37c28c1c5e700e53ce61f6845f0382188c31b8df1a30600721f6c45f038202842d189470d52472c2f08541238a0fb479c81c10ea218c43a6846d0ad6031477583e887db471405091cb0bc2117c0e08f39238a02848e585e10a8e251c22f86af098a18c48bb81c1078e0fb46f8910b1faa0bb404583f0a38b02848e5906f0bc2117c31b91770f2e07047bd91cea36b1d1417682ef1c0d466e045919a88bf028422f80210a4646d28ddca9312ba2a628dbcc051be546be80f8aeca35306440c9831e88bf46a405091cb0a8e251c2f085170d5e13141e386c91be20fa48858fd508be0bb48db4df1800a297452f8a1f14c628dc38283431be146a605089470d52472c28b915b0bd641bc2a085470bda178435785bd078e1b248e69129235245dc272872b0126137c3cc83e70b761d140b38fd5003e09ec14d8387154638b48e291baa35341bc28b91d107be46bc8d451d18a2e456c8e7cd7d07cd473628b846f07ea018c6bd85baa39731e405051c9980a471e8868a7287f70fec33c51c58ef22eec49251b7a2fa16ea4a3c0a1128e46dc0e085a5232a46cc56f91c389e200728e0c38d147146ee5308acd184a28ca5ddcd0d180a1d6c52f8bbb1461251e050913b0bc246ec4a381c11e72251c31881c1014213147b1913b0a2e15048e087510ad6327416285e122ee46ec8378f7b07d147064a3860d2376028489d85eb078e446a1f6c3ed1afb0b146be4947a27646ec28b894722b60fc24a3c0a12276145c0498cc5128e46ca8dfc56719e216ea8ddc0a1227617ac2f091b70c6e45dc8dd51bd827e0d428ddc6370f2e07046be91b993fe387600e801b003238728dbd13b0a2e02848d98021236b10a42d651b3814246c6262845aa35f1c6c7bd51ad8eb246ae4878bdd0ef229d28d4d15b198a00642d6515b812206e48a0ccc50b7544ee05084c508c13ce689d86469be71d645514947804216b62dd845f830e06e40b340a1878e02844a3845f1e721aa43578b990b5a11548ad8df32352457c0469140a353422c646826b06da1ba48d3c727053537ce28b8df30f2e1e5437483750e9937ce28b908b191a09ac1bb86e90f26304a2d6cdf30382117c4a38f390d522e642d680a1078e46848d484f1003a450636491a69be7251c22f91a11be516b679c86a908be251c8a087970f2a46a437485ad06ea304a8c0cffd063d3ce68d68f3908be46ac8d789470142456c8af8517078e3cec8d485b909e20de400e86ed234e1d048c090a4a35b117c8d589470f2e46b28d7c45f128e0b148d6cf3b235146ae8b28f38a28302844a3845f163632ec1ee89129e73117c4a380a1077e450480a8df31e7246a4278801d08b946a637386eb0e8e0de42dc4f39858a2b7c0454df38b6616dc3a383790dd9117e22f8f3922b6251c3548b991be60fc28d3c019187137ce79c915b128e117c3548b99014237cc46987970c461ba48bb8275233b0a3c3994df3973232346f9816700da4144374871507e13ce64a3845f0d522e640508f390382234c00e898ea337006400e90178c66009279cc94708be1aa40508cbb131d37ce2928df30031263e8d0919b08b1117e80b80a1128e117c8ad83f10142251c22f915b202e145c578801d22ca1e5c79c898f08b5405e4a382c51e72465222fc3bf2282465422f91710b66234c2789017131f01c4829445f877e263c00e85b908be1d1c8cdc07120ad) (ReplayFast.packedGroup 6 0x9342408ae51e8e0a1427c8b00999b1d6448a8b27200e497c7618758931f1b2c13280c90d5e49744c78ccd24c3297c5638a310e0a3a6e74d8d88999b263c8d0851d199a350692f87051a81497e52e9203145d263e21c91a11fda2b3c8c99095131d49760648265077b2a9c5518759122a24345938b9115420ef4803498f95a22a6455e85d30eb2243c5ce8bdd0a6e263c3bc525b8e56103a92cc57f201537ce6f99255921a2e44924c78924431c14550520592022eca8bfc4ed08d92dfe3ac8b7f1d4945be8bf8fcc9fdb147430f85b2977f2bb4527498f870e033c18f40c3818601120b0c26501921b2c35786a9012233144c78160877b1c147f64279971a401a0b0c091198a0ef42369145177e023c22c807104f2090c8b7808902c216dc3068aa715461d6448a890d164e2e4469c9006a2df081c3a58e88977f14745df51458e863a22857ca6114b2174c529498f8a2e3a221dec1bf036e16da132c0c90d961abc35480a10872263c28b8457129a0ef48b792210dd248041328c8d215e45dc28b894d0c8e183491092010dd2149c2c792050aea15543a682d72492451400282f5122a24344a9899513a2297c5288a1f14b2298c82a8a05015222045c88e2d1ae6373414e87f724a3254472d924d900a1f52924c51722164932910c71920ee006c82a90ad1dbe480c483516f877a1b2c354898f0a2e2534357922122ee49521dec6cb0d52263c28b894d08ae032435780a124a245dc1de916f23f2323431a87550b5a474a8b7d251011e090c28b8e89129a11b438187270dc645bc646860d036a18d4206840f211a0ccc002924914bd45be0b081b7035e45bc044840f211a081c1aa80050e8a2f4c52a43bd811e090c28b8e8924a61c9c37183bd191a18d453443bd82c245bc04483bd05da081a92ad25524a542be8578f7b05260b4c8fec667081942be13a91fd05a242bc2a652218a2e253492a86e92402099464692570a9a488405152578cc6494a132d22f186a09948ee52558e32028a929d0cb0dd146de8db8932a4a3189464691f9035e1c9433b498f8d961aa421c91a108b2263c37386ed09821c5c13792511d12141c28e9233954a48cc551516fa3f2055c371916ea4a318942db81af0ced4936321924d2129253624e894ca49f0994166c2cd0535480e170833d2405493645f83cd1871492e90f80a2929312744a452499ae62a9a923c1851af5491604580a281931dec06452438b6a16e431b8cc4a4830d941b081a302a548fe3448f1281930da40644fb786ca0d8c154825c86d318e404880a10f3a1d0c7db85b5097a331438a91f8819302841b485170192188c91d85b2a43700640ad921b00e548ee311922724731c543cf522596ee253a064c3690a2e032457891770d961aa438a92010dd21ccc86582d305a209d26f3c1851bcd0326365836900a2145c86990f70a9a1abc35480a1244a18cc31b858b22ee03243a2879121be1ccc91d923905a2429291ec915164e330a91dcc35059e477291cc18503020c7c91bc3530279032602890f70e9a35ec06481850302437c09e9231246b1034393879aa4630d4c1768912a44b145c91385b2a3470d8c1b283c9079609644ab899915cd0da605083690c4648c41b4862323450da60508369244943ee3fa801b1f4627fc87d891a86d314943a192310c6e0da48cd5233951648a46b052318e861e72917c06d02b6022c13a522d81ba2b8a915ce6113d148a654e85d31515466e31b919aa44f331490886370f3d489691286cb0d5e468422c85b30b7247ec03784c10c6e47746bd871d0e660b448758ef5863e29d452a8ef514cd489631991a2843742a410d4e099c121d62911c0bd0089488690f849724021ba413291fca43f1b9c15f86eca43b2bb452d521b8e42486613286e8a42f058404452158f4248442d952138c3e31c2908c4eb1989483e149831ea2cb4594869854d0c7243da906c005149d482e8468265052200648569055233e0c8448388cb05ae0ccc9015209871a0d92903c56b017a381a902c54d23f61274900919d23f9480e1e684caa4031a6413786e899031a6464051f982ae05848fc8072a3ff2b4c6b94b2f965e2e028fec07304ea03bc04551fb8b6647dc2dc51f99dc2022270fc2d91c3d47de0dd90f6a3eb2e4469051f3867a28ba8f8ca9f20fa2a928f7c78922371c145384945a20e183488d894523db0f345304945879a44da013c145128a009c0a04ec194c23b0456451eb94b629746a986810d4d47a679d845b098a16ca8f3c217149547962f58c72a3c30b4439951b98c6e18e48dc51dd8032059a8c8cd8b081946162f08c72a27708b453a43ed8d360da685d801a845b445453740a186d21b241f6836923ba148c050913b20de151c2f091c322b6109c214802323c246141f7839d2322475411691d986960c6a8c8c0a1227641bc1f6836923ba148c8e1915b0852109c8f085e1230a0fbc2a091790bda008c010919123b147861f191b323c22cf4272801ca3c7188427951dd86d20284262913ca2f3145c841875122f215aa8eac2eb23a944f6364845a86d30fb405088d30d961abc1f683690a46470c8ad84270852028426291dd0bce01cc89e91d98a4616ec1bc836d05361cac8ec51dd8d96028426283ed06d210a421385232386456c22a91e30d5e0f1c305815d032216ec7ea860d23ba))) (q (q (ReplayFast.packedGroup 6 0x1ba435791a702c203241f685b3093a16d40b1908704d61aa437480470d5e2c6c59b839d0b5e244a8dac705145d05860b086caa2131c748f04369a36a2b3a0b0c6a90d5e05841b480c907da0bc43a6910906be3a243aa82f11fda18c48a851e78c1a18c46f9cdf3154d46d65268a9914360b644f7436981920fb41788369221218dc3119151a2ee0ad2884c2f10b6636ac66282672211405e30f87549b5716cc2da84bd02ba01ca0b0c3ed0192032c8d2860d06be405448388fd12060ce480b81609b370bcc3a6498f868635ca2d7c267040d0fb628b845d0d92145c1f6845c8b0b479c51943ed8a3a149401280c901961abc1f6851721d2468428e85851fd611bc8a8845900e201bc3a5874701421e949328b6b0a3a145c2c2924b22a21d2c2838747078a07fc87d91e30e062a9c5398759121e24544868b2717221e2c538912f064624021f6c6af0a4a14743bd83ed004a032428b91a122a21164260807100de14743a58747019602842d783c524ca2daa2d7c74b06fe16bc33843ed8a3a145c3bd8507087248ca1dac2730709032e06480a105d6032c1da84c50a8e41bc7fe8dab1fa90ed6065851701920bac1da91b507da15143b4876308b60c743a6807103f608aa1f6c0cb0a2e1534078900b24c603241da91b501423cec22d91e920b20fb46cd898f137d366e3a8863108da02942b5498f876a03240658517236a498c80580a10a9a47a479d83ed01f2384422d80711d12191c04984f1131e07ec6fc8a68931f0bac3a68765227e366c16a43ed8a2e3a242a680f105d61d3c4c786370e9a00943a787a507d9498e06583b50afa3d8407c80a10a2e496406491b51e76116c8f48e8900e213043109263045637e4792526385d6006c136837d07363c928dac2eb0d521abc22b874d0eca3ffa59dc2eb0736445a1dac0cb01920ed42a28b3b0d953ad63818d7296771abc49dc4571fa90ed606480cb0a2e0284415900b0a9a03e407883b5019e1b2c28b82eb0d521abc22b8c351ffe3ff413e833306fa099c135890711fe00e443588b3121624248d288f71196240c30687610d0e012c6048915122e30144408b270ff23d0c60d90d7127604aa1dac0cb0192028428b854d0d9603c407c851705d61abc22b8fff1ffa01cc199837d04d6099c4838903234a183431181619d6a2412065cc7901920bac05080cb167611743548161076a1b242c241618a3a05842d943b59676117435780c90142032c80a82eb236a1da42c183b4a36b028406480cb1fda405459d845d08b201bc3578cd30d5243a48da924b004a0bac7f6858924ce45449329262a4cf0c7c09d8318a4cb188415a52639fda0bac2db8373040e08c45538a730eb224545938ccf14e1492e311879d0e8616ca8dad151202a334c3d2808d24952cee59d845ca357174c54942b5803643ec70782b50e65466e3919104a32f3164581515182c618942db4b3b8d922cea87dd15100352cee35786a901920284065901510560bac22c806f00e213046698b3b232e29a428e85b30c6243ec3918e0f011543ee86591050e6643ec0455197a02a1e944895185964e362259dc459098245f459d4cd385d60e6c7cc8cd296770da422c84c10d5e1aa40649015014210e459d874d0b661e4431b919b0e66432c00d90fb856a081a59dc5070e86465c3ce86370b5e2cec87d517d8c4619c21dfc71521c9032e17584bd077e3ff4357837d17fe3f540b2860504d6099c8be40c9a30a03248d58517221646d489e8f3b00de01c4262925f0ae61d8c2d985b91d1237fc323801f0196024c38b82750dd5497e28b91fb0a9949463a2876524a20a6418d525d9a1624cc684900714e21bc48a55185819246ac2be8f612216461428b8f3b23f5452e1e6914aa4a31d143b2831ca463346c50e520b8a2e47ec8698cc5239b024487b51c18b0630628dac0a1019246ac88585170e9e44f43ce8f3b00de41643cd86390c6e1c748ee51ab88ba442e36480c89af748a45524b7b863e0c641a680fc8d4b1d2c2dc8e891af509963a786a48193032413285eb18f1099613280c923a2131436586af087231e42a385e116f6297c0028a731b2b442c8cf82ed120d2dee2de906f0bc2365413e85170a4e163c8d582d3236a00148c98953132a27445288a1f14c2296451b8e730686243c48a890d122e2f744408b9111921de46e98389070e0a6c70f827904d2373426588bf07a602a49288b7aa36b46d48cf51ab8b7a46ac002875914c2243c5ee8ec0a35716f48da831f063a0e1c19991ab0eb536566ca82d323a6442c846919f21a20a6c1768089011a482c666516f88da159a761cec114e9099605080c923a2263c55180a101924744365826518f2263c83785470bda13142de86af0eb236544878bdd22de3b0c6798aa49d870b4c206840905363b0c86181d106a945be7bd879f09c645da861c71d0e2a1c6c00d827a9d87467c1a487451c221e726caca750eb2243c5ee8cf31b2a3b061de87789b2b0c7c19082ef2461263e3a991291b2a13bc23643bda382293a132d1cd019105862aa874c81931dec064843904ca05844c783bd22de3b0c86192609a1738c46858ec084f3001413c8e2ea18710e41de916f199a3b0e4fe897f1382298c5678ad1146a2a2455e800521860cf411d82e10eb2286c265890f122a012c84e83cb07922f7441388811836) (ReplayFast.packedGroup 6 0x28626ffd09f150133468d58ab68ecb0bac1cd834b0d4b0df41598408859b42041668072856b1dec15a43698e9e447a15ac037085210b407d82b519a20da4364860d0a46008c01080a108721d94785846100de01c487586a51bfe08ac921910716f647bc00289330ab647aa785c0a1006e0084291842906d20ad43b28f0b22bb15cc534511f8c6e18e43cd871d00393c2e1b480a1006e00842918429085a03ec15a87650d9218348b2910724ba38023b2c6c90eca11840378f0a8ecb497c3b485b91bce37fa15ac77b19a20da4364860d006e10b42148523014210e41ac85b91d1203ec91982b50ec61d3417583710ec940566c5840a8ecb26f43b49107234e15ec6c5840b223d0ad61b486c90eca118403880370a4610a474492330b7210b407d8cd1084e10e415a90150ea215ac1ac80a518a2447e537911513794056323809320290ad61b486c9006e10a421680fb0eca148c744923300461184038822b084e008421c8df9056a1d44818856a856b441c1ac860d05691d9601b83690a4610a474492330b72057421680fb19a21b24050843908a201cc3b28573220e191c59782d3223d1d9601b84290a4616e40ae845100e610b41b48e89246603ec66886c9084e008405084390a9a45743b2911f220d48ce31b845d003945763a891790e9a0b3c131915386e2475414d511f8f0a0d64364860d0c8e40dc1758ffd06fa0a3c5975037a4ca26f23b2c07321020b4c81b8765081133463bd803706d2334421485230c4a1b2488f915d0b71447e2be925e99a300dc3128621003a0da421485230b7205740508265085a487c364861f0c1a008c21c91530cce1994668846100e208ac53482d11bf21ccc38191070f1224cc88f8aa499a30d64010843908a2153403982cf04c61ccc381923303be49644de9107223e3342919d081206e1d141be51538852148c2dc815d06b2099430f86250c420074364860d085a10e493191530cf61d8c3a682eb06e2441c4de923324cb447c49991eea4c7008c2be84510cf601cc120872b0e4a37921b4c0370852148c1b485b29cc715bc7318564a2cf2a0c517909d1429398e2bc811286d300dc214852300420da473185b91d12459a92bc0cf233d492e56391031461479e8b4890d0eb229ca8b4cb9123de2a9a77ad1e70c4a0074168861f0c1a103c1998aa3154e48846b94e63a2d2188c31b9177006e148c2148e89003a18cc21680fb06d200842dc8e6323f60284884913b0e3a1abc22a879b0e8a3bd28b4c0a1006e0da4214842d01f645a2919c62123ff1034168801ca2d3008421485230b7237fc0c08e891cc618348f3801d22af44fc53b8d4114e544fe168840ca23728f410b8a2486d300dc29184290b7205741b486231d1218dc00e91770d96114c0398fc78e3a3f1a83ccffd06f9405e8ea837c859b098c1664e25948a38945255015803a0b545974d218de243ca597c4e309e21cca1b4c0370852148c2dc8e89085a03ec1b486ca8ac3441c8898ad307db446c6b9436982ba183429180210d5e1154229805100e6479c00e8263059e0a6c1c38ffd06e20e7407f8c27202e45dc3238fb30e6615542b0813f0e060da48ff8a7281f7148c744894d243e007201bc03707da34843bd80c907da2cbc1af8e89006e41e407d863708ba006a613c6a90e9911763a78d9c81f72cbc06480cb07da00dc613907906be16e41b8815d1d124054306835908721b2489e845d220e01c426083c5045e03ec31882b5a34e26f207dc2b50e82399c07d854d1af2455a83cc35f202a45a2613cb2f006e0fb406480cb01421e0461391a51b560bc483c4c2786be4054744913f0c6e45a41788c27003545a6481890b0d9245a289fc35f1d1218341ac84390d9244fc178837d04da006c3189233137949267128a44a467469c88351e19a4a28ba8d3d11f1266492289fd0151feb240c482910311952cbe01b83ed165e34862d984bd227926fe70389be965f028406483bf1a4200dc1f680c90d923cec2dc83730dd61c545974da186f61bb26c0c6ed06f61d32690c0a10192011c01b8b2f0e9e1c543cd4b2f806e1b240648f3b202a23b44658439019623f410b8b8111ae1ef44668b9107da47a430689050f121c0c11d833504920b2489f43bf8f4a16c41da418b8e9216c46c04161877e439469090ac808f0bc46d040378d961abc354804702c20fb406480cb0142062c3c0803705e209cc0ff8206806f253401b846d0c1a2cbc2d891a106fe1d14179902d120e011401c886b1166232c48288ff121638b47178c3904760f541e98c051ae61c3c3e880250c3e2f4c48488f71e86084c84e4b2fa02a3a243738ff5120e23f44828703131d00de38a86390c6600dc900802483171aa4023816107da032406580a1165e469c25e85b123420ed48d385b10c1a3ad41c2818b04d606fc0448073031e033275ac2f306de241c4828e2d1d6a1ba20c5d1a70b622534609838504d609c4371807322be0e7c0c5818f137e495c2a651a78b720dcc3764b2f87da1aa44a680c90e2a188c374917704d643941cf9252876b0bc41da40378c720bcc0b2803722bd011e02380cb02c203241f6908704d616d40b185b3093a028421c8b2f06fa2da48ea91a6965f2c6c59b839d05322cbc34c8e0d1c1e006a597c90711fa23b4465910d042e2cba023c0c902c20fb4843826b0d52)) (q (ReplayFast.packedGroup 6 0xe1c538851d0b7605941be874905e21adc02482411db20a5423580c9058e1c0c69e51298a3a16ec0b2826704c6012488fc46b0191442e6848c05221a118456750618a3a178c2f38073005215942b786690af241840de8d7d07dd418683087490d6e0294491907985320e02830c0a51f552516349869500890ad63a087450d6e088c113892305320e0c1be81650b5606e415a494192ba29da15ac3c70e861d041f7808b086e118c15a446191a22b1a15aced91fae234453840c98a4600740b185ba806f1c743cf4029806e1314064802908c102863a8856e805300dc26280c912822514014910b056a0284214842720c231b45344945814200a488590790046008429186a90026251283cc037098a1abc014910b0852028401085f10a460ad42dd816718da06bc67885e5084e03242b791bf0e8a163483c80ff216144561e68a76a163014491b50798772499a13dc5e70cd63e0403940a18052442c21482b5084e09ec83085230b76008401b818702ce06bc0508d410f3e1c0c3938a69081e0ccc551875f206f24545938fe9944e2a847d9c23b225d09ee014910b0852148c15a85bb004200dc0c38167035e0324262860b00e6109c01186af0d52028413d8adf15fe1c9439382930cf2103453484c5030e182c67885bd0ade15e43a290031f6629d213dc5bb030e059c0478091098a01cc13d87231fd229a4169829b211a25127f4c4c5030e182c0398cf10b7a159c2b786690af21d147bd8733200629d414b8fb3863e40dc7604eb98ea23ae26f2c66d081900a606482b5006e131405086c9005211643ce802300c231cc120818702c60074039871d059e3792014c0c9056a00dc26291a108b2008429184270b76061c0398fb31fd200a27d9c6af1faa0bac7ff80fd0276309c09785670ea900a60648037098a468415a84590a4616ec0c3860b0c961aa403991db02c6109c01186af0b7a028421c858f048215847d987030e4e29d481b8779070e00a414d5037a3922492014ced904fa104c12882630052132400e4ed9964e24548e3402980522b3c5188d89158d00a6717890f122a2e745ee88e511021de45388687225e3b6435f86dd0916222c44388771fca11a44498f17099a14dc014817b0f893f9611d8a249f67148c2dd81631f663f946f2801c9fcb14048f14fb38e560b3c8e5456185a64204206840903ba0d52064c2b50142032472880c9056a00dc26286c91ec6420c89e80211e76178483785ed0a2e02842dd85611f66059c048808f22ee1c8c7bd8a689f673ecc5344fc79faa0bac14890789f670b4c840840d08120d3c6c5456181921b2479d8517056a16ec01b84c51ec6420c7aa913d20de028456f8aff243e1c5c3938293003a06bc2b04df3a4662ad26a0c71515bd31ce38d879e9293243c5ee87791549032e34386c281931b2c06580370bc241bc2a08517056a131405086a90d5e11540648c730b7605940b189490e8a33ac13382070486024c8a84ceb809201142b34c738b560fd4030856481971b2c01b85eb20de150428b84c50b7a028435784550192032c6398c8f154a25243a2837d070e1de44928c05221a2a8a647c2d321020a6a639c45520de150428b84c504ce252403081650049252663982f3184d250636484608cc30a4c3764369847628ba17ad08107010ad615a80370b4e16942d184c50b7a028421c86c9227a3d8c7aa846100a2008401185410bda151c83785eb0bc20da433087510c6a45e44a0874d243e252417a8c1902263ecc675494986b2098c17591d5137a0e04166838714de1de43788e25124a28bc19a82171fc9198601b82b50d92131423085e10bd641bc2a385ed0a82169c05084390cc2252489c9251166b306453449498c1a0d640308fab05d6441c81b90811cce42c2330c037056a1b2426284610bc241bc7aa913d01422b7c57f89490e4e0a4c32381b50ac3103453442b58ac231b45398561056a46dc05080370b4e2c2433091a7166a18346a08df3191e158259ac3a9166919866f98561236e19826f9c0370ac2179458482b50c6e18e48bb8fc7003919863068c6d23cd15863308df30c6245dc8db8633056a469c01b84c50ac2182c0c9818d0b4e1834050915707020acc77ac2bf0e6537ce33091b7056a18346f986370c7245dc00e910914d135de5529115153d25163aa8d768cc3158401b84c508c20ad488f80370cbe13142f38073059e1ccc15f91b70c46187c330860d0b7a0284357829b1dea2a948b4891f19e515862b080370bd6150415a8455236e109c8dc91291289158605080370b4e41bc7d582eb098a17ac2a082b508aa46dc213860d237244a48d38263070242042b051b9856a00dc2f5845523e246de15a842d006e169456f8949243e1c0c8d3801d0c72183455391b70f110ad601b85a70b46131405080c923a2018415a91b923ca2c24613923d248546e62628459098a169c03091d10b4641bc2f0923d1f560bcc63991b8a47b0bc41338384a373022c8dc89be98e7309c1788c72877f48f43ac42b5806e131405085a7019201848e885a3077e0ad4921c2f318e7381c01242b5898a169c03085a3070a309c135906f18e500de01b852308520ad42d952338de22ada785cf0b149547ae2be8674a34f18c431a801ca2cb15cc8bc511f8c42189400e50eb85d61d32785ca87152e28cc5618abb0066) (ReplayFast.packedGroup 6 0x196a59bc39b05d60bdc1ac858f010625dc4dc89f5152a28c45668ac71572174c34387050476362469b88db164e185430b8b9d17ba239449a877912ba1bdc1e383d320ea0df4572817b04a2222429b8fd30db9020e3ac8915164e020c58d85b30b6a05746698227044a01cc24981ff9196362448140838eb2245459388dd1c62245c464890d15ea2e444878bdd173a1a742de877907120a3404183c70f1646ec3c6895d0e22185c4f889b5150628bc572833d04760ca4451873d20321bfa041c2b5121a2e4448a8b2707360bac34e8aef06fa05940ae85ab19a6229c3058225094e09dc14e808b086e118c46889f1136a1bfc6e68082826704941ac813313fa25fc54c8acb159e2af451a8ad1149a1a1c3ac85d3121e24544868bdd164e2bd46e9877921ae0a3437b8b0110ce07fa219c20d05ba08d43eb41ff959e293451a83431fae0f5c16c823b034e0cb2099c125026625dc4dc89f514622b345638a4915720cd416c823b1b1234dc46d88e30c2a185c5ee88531ba60ca437b86f91b8d04ce28e81e3024a00a40ff8b1b0b6616d41fa8133091610ca099c51d0e8a0ddc59b85650ade16340998135081510ce0928759122a2c9c28e802903c607fc2da816302ba16cc58d890d1722243c47284330e9933f624c808c886738c424183590b1e1ebc35b892319fa01cc114848f03ee006c1ec82d1058e1c0c3c587890356237421991aa99fb248c14c822306fa0f1c1ec90611163126400e41ff856a16f43ac8915164e243c5ee8e310ef20e1c8e783c703fe1d24453816506fd07fe15a85bd0f5e07fc1788b0a856b01c467e41ff8b7a1d644878bdd122a2c9c7188779239e0f1c1c3837f030e182c03884a7078e38bc4878bdd0b7a1de41c3837d12460dfc0b185ab02ca147445881e703fe43ec26485bd1c5e243c5ee8779051a24345c88915164e38b446e82b513e226d44b98a93148e37341e983951dad0ad61e38bdd0b7a1de41c3837d04a223945ce851d0e0a1a1c4688ccf0dba01042318fe5083a15bc5f482b491bb28ac6c48ab6916309dc14e808b086e118c717890f17ba1de41468917119224345c88915164e2e7471688d113e226d44b98a2f15262adc5238cc31b9a0e241ca8ef30d16091a453c6930d2a022c6d647af8e821d1435b8e2f1246243c48a8bdd164e38c43bc838706fa0f1c8e741e383c629a20f8cbd52195078e09280290a3a078c58d85b30b6a120c1fa815d03e20fb435b848b8e8225142b743ed844e0894039848f092612ec045919a83e30d6453b8a7315a6443488f890f122a2e744728b271c620fb43c38a710d0e29944688ccf0dba0104232912b1fca0ab40f8828304b62fa441a893d0f5d10ce66788b10ba63f920f1c51d024a00a40f1843305d61d3434986950d5646a430580710ac605944a280490add10ce53b81e3086628c45638ed91b1110ce6fb851d15a644344878915121a2e745938b911c6246241f68a71078e1e1c3438a6511a21bdc667804108c6119c232912b1fca15bc46e894517d20ad417891810d6e08a421b849319f90ad646e88e50b1e0dfc1be85ab04a210dc36e80450916079c447893d0021078e28e80510e821d1415a86b7041210cc112856303c6229c4a3d1bf159d229e4538a728ac716ec25f8ffd0ab32ffc1c182bd04ed078e3a0851d02ca061c2d5816300e6078c26185630ab210dc045808d2335158e3a08ceb086e158c09f83150285229e2de8357229a243c48a8bdd164e38c43bc83870636064403980fd097e229a219c7410d6e1d146fb91391246408a092c1251636398c6958b6b0a061404219815d00e6251c1138cd29a57398c0928b1b005214747f685b502ba058c8bc914305d645446958cd2a2873fb41fa851d0b6a450c052856ea2871d043a286b7041246e48a191bf946a2a2450d823b213946e654a8a31150a292450b91b7866a0b6411d8be6a2f315e47b351439c5a38bc48a890d164e2e447189179078e450a8bcce2f121a2e4448a8b27121e239449182090a3a16d40b18fed0906192c1ac858f06fa0a6484082290976123c0fb86770036077420182c70e061e2c3c481ab116228bc11d916691631a1c66788d10dba1be426b8fa90c3a22c441a4e639cc629a28bbd0690e9a1adc2918225120d45a634991578d2a244a731c125163600a428e8fed0b6a0fd40ae81631cc60bac8a8856f128a1d328a8c7410d6e0824113822500e6123c249808b120e33ac47f88cb0af208ec84e8f5c9cc7049428e85b502c605747f683f5163600a473191398e821d1435b892312820df41e38a731fae447e569918a92830a641e241258bc6179c0398941024a251c17582271ffe3e64669858902ca35447d5910b8a020fea4a3c561078e2a8c8e78fd6824b178c2f3807300521474885894705d6089c8cf8cd302ca354405e81250b75251e28e85e30bce01cc4a385650f760fd42dd8165128a1d341bb8560928f178c2f3807305a642043358579128d442e28e85e32102179c03987410e8a1adc1118227124615841c183c707b205942d59061223e10da830c8fd120e232c69ec33d21e1250653a8a690052178c2f38073056a14744a08ffd05d6089c3a6831f0d261a54911856f07ea229c02449418052178c2f38073056a16f4830846307ea442c4998a711a7a0f1c4a04d3da252118c88589250ef2)))) (q (q (q (ReplayFast.packedGroup 6 0x1843058907026706f40994cdd8d220c5469589c70d6e058c348820912462bfc3768cdd092e08a40398db305e20ed47ce908b21c20f6c0d990b1237136ce4918cdd045201cc17881930705337614c822307060bcc48349c780321fd2092c0830d2200a409286b70412089c11282eb138e33746a4cd490a4614940444d498eaa304a66ec6911a560c5485249c785d61a4469583150a3a421c3ac890f121a245c5ee8b911192271c5198a8713fe058c11d85bb213a125c24f8a1900e60224087813383220332092c0830d2234ac18a8029024a1a443ac81330d6d11ce374826b04f6421a099c9230dd21bb43818cdd078e429409981630e960e12099c497124642940b181330b6a11cc788860a9a571c6404a49c7a10e09ec2de82eb18261a4418a869d0ef20a341c38cd3138e058c2dd8bff0706125c1ed86e30a0a494a669cb991b65271e13d906f0b7a1b3400e80191f4610fc45980390712373430590e5094e1c0c37f878b11d60f4c3e8427b8bc6460a092c0290eb224345c8827b02491d862bc8ffa84f71a4418a86b712461ba43818719203a248c28e847302c61d82092c759121a2e444878c170d2200a44e386b7024a38b4104892314f228ec37486ed1c2a0b643818725092e1e2c1c38d1f14ca0f1c504917904f63fea4e3c6910d6e147418a89230dd21bb43818719092e1e2c1e3876102c616d41c082f51bed1d86491855500361d1432cce4f045104963ac890d172204922b0c3f50add155600e8c9d1f790c5624e87170dcd049628e86910d6e248c37486ed0e0613ac38c849707ea1e2c1e3813320ee049476f413382c641e481e4125878e248c10490cd0036159c11d82290af242742b08a06810704945448acb010600a418a8aa70a4e1a1c5688a35159e25fc4fe860d0b1e187c3188635157a42b414e8759121e24544868917180a209c5938af5119231bc757833d0476330c89784d908ca04cc85f8a1b0096427412682850f510c565538a350d0e2a645678759122a2c9c86b89171192243c5ee8c0515a227044bf89fd0c1a0d6430f8abd18de3abc2e987790caa1be47f1819d20ea0bdc7eb41e387b244fa092c12501062a8c30692550eb10496041860d0052187c0f182eb024a492c3068759121e243448b8bdd172223243c487050c3e1834915851d136a25cc5648a83156e0c542a485510aaa03c43a686930d2a240a092c0830c1a187c092924a83c7492c0f1869d0a4e14743ac890f122a243448b8c0517ba22045c887f911921e243c68c3f24560ac480f8705136a25cc5648a83145e2adc6378eaf062a15242a88575019e2854604804b18d6069c32c8ae50ca22c04230c3930ef10c563c68789056216f483787790caa09f44e341e3824a25dc4dc89f5152a28c45428acd158e292455c85d30e0a34dc3c48235126624c449b884d1a122f744648b0f08c2374c73684650df22be2092c759121e243448b8bdd172223243c487050f1a1e24158922b136a25cc5648a8315262adc2e98d48810700a40418125154e28d45658687159e1d6448a8b2721ae243457a890f1512145c293858f0476330c231846708ca04cc85f87611436122c56c909c826728d411d8acf067a27044fe8a4d1fae0b6468e8901034e02d49264125824a020c28b80290266078c3b08315166f15242a880f70b150c5683782270d6e1a4c34a802483c72a8c5528aa10df2078a0ffc7110fa1078e3ac890d17222454593890f17ba1c144688ccf12ba1bdc54e8789055a27844b18a3f1ba63e7a099c0830a2e00a40f1876103fe32342d98551062a04ca3b0c2eb0a2e007c0b28b1b01e2158c2f483ed844e3f520ffc2eb0a2e17a48378ffd044e0c7c35b85430e8207fa18ac0830052078c85f8e190ec20c545418a2f142a08ec84e82090d6e1a4c34a8903163603c42f48fd4862b24345c88915164e078c17580830a2e23444ae8463078e0c5400f816516363eac2b14315810600a485f81250a2e122c35b822720de32342d9855102ba362c1f68315062e102a0f1c083024a149c2c781e3137227d45188a85158e292455c8687066a0b6411d8d891a6e236c47088e30c2a185c450888310a6347419480b507a61f543f68805021210644a841e38106049401481e283ff25142b441e38eb224345c8851703c625740ff83c705e6059458d87af9f5641ba0f1c759122a2c9c46e8e2d121a2bd45c88881104e28bc523914105b208ec6e683d3065a040c3d785750a92078c2b447af945e2a0c4da89f1142a459c025821318362d7c12641ff921a2e4448a8b270a2e23444ae8463078e122c35b892308e607fc2ba854903c631c2239cc8d07020a6483741ff9d0e02942a8856f03c716f43d741258106145c01485e117722c6c2d985490aa215fc2b88e87026604945534133a0d21adc11382250c0a124c483412585d61d5470c874d0ec21a4c34a8915120646144654083805204940f1813308e61d5455382eb166e14948bb8759171a020c3a385230a4a1adc11281fe88e72a9c5518aa10eb224345c88915164e243c5ce870511a2333c54e878909ae35ec4f08963144e2a2c53d8a3f0c2e2c3c23289ce8267078c09283590052147409982f7166e27f44bf8a9915962b3c55e8a3515122b4411d85d30d0e1d644878915122e2e745ee8b2711921de436186f720ea05ec0bc853708e6) (ReplayFast.packedGroup 6 0x35761ca901a994f0a4481a4c87a30a24525e5c1af15b306040ef49058e1e3a8a355cd1b1459132e281807281071c1452e4009801231b40418a7684f30ccc2658e1881070024014808304f2329c34886b7044e089458490570f02125c1dc427980123d34041802904f21a4435b877b0efa0a64584427984f21aaa265c0f306410b2e60b8ad88013020c01482cb0d2200245318a351512132c35b8209044e089482b8497093e01cc84a89050a4a056c076874d019a040c567875505c208ec19e810d1816012c50d44cb95a2298c3488029149a0b6c1c686b7159e28d4526834304122f2a004c2cb0d22020c01480090d6e0824113822520ae125c24f8073099628c45428a5f120e1494177815b01da1d3406681030eaa0b8411d810d142e012c19d8c0a899700a400482cb0d221adc1138083044a415c24b8073093e08242658c870eaa480c46585251ab938be1708df0874b145c1d24c878412415c24f849700e6132c28e8c8711960b841e682ef02b603b43ac80cd121a040c0868af51c320caa643c33d20ae125c039849f0412321c26543a581f20e92666c1031bf5132e5288a1f117e252429282ef02b603b411d875b0e9a033448a8755104e0434125804b1409002604182cb099600245664bbb8f66226466640099492297c16d838d0d220f345dd800895b32b645ac4bbb94620cd45dd400990b224cc1b080090f15132e04182cb0052132a6e3d1ed162936ce1c682db06c135261e68b50930f08e479644cb9c5e24345c884cb0d22261c57644cb9c3e38b4717890f182e48944868af5122a2c9c348899513a2287c51b823b09960cb41e98d49130f1c0c4c34d499ae61b0479f86c50f6e1a243d380ab15b20c12666c47d08fe12bc27e42cb8106329c5318acb0d0e2a2451a8acf138225fc4fe82e1067a08ec265875b07960f244878915121a24044138b2715ea44bc661832d0e0e119405a8f2b01021f543d3883b0fda09643eb820b02120b2c76d4ca7810633349304949867a287a355ce1f158e28c45248a5f066a362411d83cd194d13868378c8c83ef07dc35587410f3a188c270839b1f322bbc6c5923489c31d043ce81f70d2a1a4c3a487470c4618cc270816506fe0e1c6a48b37154635ec4a44d498b7a2a8c4a4c9490eb1138631c8637248907de34a86930e8e07dc1e383dd1a7a18dc2704d3d87ca0f8c00c8d3c89c302340b285bb07ea13845398ad31b6628fa270c87f020645d4539875f1b66243450e8af504760cba0fbc7410f3a18dc31c8dc683e3138404180290d6e07dc11281f107c60f741f28d4922be2c6a6a4ccfd014507c601486b703ee089411382eb09c2020c6a48ffd0736020c727838504ee07c48b184bb0b71393e0b2816306e633f412080a30e3a022c16384930e563e3a6a4c2eb0ab20df40b2815d04ee33f4039916301161d3424984370ea611c20fbc0290d6e138404189231a9208a47278229003e248c0fb83e307ba0db469e82d521f21c6c26f873283ef07dc178838502ba058c4a08e6d003618dc6394e6d8e3a0b441634d499246020c14a829904461efc67e8d491a7b0f1c1f183e50fe933f667e91728feb1fd476f8d3d17f9352649185a306fa35240dd8745165e371e3198d9d214936ce8788a209b5318dc59845a9803a0ddc24c85ba89c300a435b85bd010636cc56684e1044e08942d483871ffa0e6c26181f10ef224946848da907c60f9416a89c70e361cca6d4ce6d01051386041892309c208a4837827b1b5113864918083052a0a6411184e117ea371c3df83e307ca1fd26d9c0290d6e020c6d98227044a16a47fe839b098612fc0f88759122a2c9c73683e307ca0b543998703167e1c6c8d9801912063ecc4654e6d85d60e142d3879d0f3e1d4c731c7031fd116a6175855902ba169c2d480730e9a130c73183e307ba1e4c8824e6386fa1e7c38e82769b67020c4918db309c208a48378da985e2393c0c98df700e60f7426183852212169c0b18da90f3d393e178838306fa05741f183dd229e01cc16a871b09fe1cca270c92301060a5414c8223056a1efc6e383c707c60f94830801d0e36126439984e10855371e49185a30b4e35226d9c9230c4609ec14a82990f7e38b46a483c707c60f945fa8edf21e22ff26a4c37d0e8a1e72041c08311a7234c3bd4cdd81220fba61ccb090ef51efe17987be8ac7450452343a5a0de15420b0c2eb02ca158c58d41338a4616d42d9815d092601ca092c16516363eac1bf85bb20de09ec0c984bf0c15020e01480830d220c546958125215a04cc31a8aa682671a4418a8d2b215a058c0b082eb0d6e089c1128d490a3a16d460985bb092e127c0398061026624120b0c691062a34ac856816302c20ed42d84161878e3f5a092c0830d2234ac18a8029024a05844e38163038218d41da8c3905d62ffc7d583a4987307042d8c6b70b47248c83c822882c304940418691005216c417586b7044e08940b0863518560e961d28ffd21ca125c39284c70eaa168c3a641618c1a1a446958315003a006461c83c70eb224345c8816102ba0e945ff498f869215b22d8c6911a560c544c2860d15fe1ba437687030b62263c0e08fe1076a3ad41c2498f8c1a006c00c8bfd131e232a092c0830d2234ac18a8029024a271c0b18cdd05d61adc11382251a9214742da85bb182640f48378497093e)) (q (ReplayFast.packedGroup 6 0x37ea6fec1f10d9227ec9468d0b252e37f455081f10d9227ec37892969bfb1d442b986f114ba001460c8a709a1707c436489fb1bfa441c68581f10d9208b26fec9fb03e21b246fe8a61154a2a5c5438ac3088e28cc5688fcf1dd628626fec1f10d9227ec6fe9297958a452e8a58a5a9bfb427c0f886c91b4a37f422386f114ba28bc72b8fcf80960f3419d8fce9bfb07c436489fb1bf94a5628b85e10afa4a4e0148548a523111c880528f8042044a946c1f10d921eec8f852678a2e17845dc857d23d6499c2a6528b879a294a3ddc7510aee14743dd92898aca0fd482f5287a4422a9a942d01f14994a0e541870515114a068878ac49c3b2a4c3828a9893f707c43a7879923ca1b244fd4b2187c23874590527f852a0a64206527d8e3e3fe493dc7410f31494e929879ea4f3140c8465277866a292282fc5b320be16ea93ac3df07c2271a939c2230d6d126627584a282cf0244010849902ce16ea938c67f14892eb65d6891ea4df13bc275843701193f160488fc4a4a71784929526d84f616d2930c27b207a16ca90dd2012436022a8fcc2c522730f848524ff98e3e37ba7d7c1b3037a050a590c3df07c227fa430c49723f11ebe11d868712023eba0fbc71d07be1e7a0f8c1f10012479455141f18d9600243d788d3164218dc31c863303e2062c85241f183e2002446980290e8207dc6ce886096431b2c3d7800916423fe40f8800900521d04349869503ee367486188609ff3002436587af164236a43a081f096431a4438a8ff921f21ba4698827316424294861c3e5011241a62929068964314743a98b210aa942f61ee922aa06f1ba4135901c9a631a4418a47af801240dc31b86390c66188c3d7877b0efa2c242f782970a0a498439947af801240dc31186cb0c6618e431b860d00521ebc5528759121a29544f0891711922bd44878bdd214a0a7454e8963134a35ec53d925d0ef20f2c85e47af8c662a9428b86230c6618e431b860d0eb2243c48b8bdd119234c43d78b3724ca41bc2f482d3075a141414d90c30e651ebe28b87af227216f43bf85490b1604ec09c80f50787103c20582d3078544e63bc913924aa13d488452618e3a42923d7c3c707be1eba698c6230c661d644878bdd0a2e18dc2389261166e49942de85a50d6e1de421587490d2a0e1c6988912a4c31d6428b890f17ba2b4c7608e1f0b7a1ddc8678a38a06f0024930879d0f3e1c543818753206d49ae2da92698cee47760d7818123b9499e0d790f6a06f40dc3ac5265844e41bc59b5261801247941e39260a4c712fc2dd52618eb2243457a925ca4bf294c7f28e28a4bb27dc5a84c2595aa309292acbfd071a4152926c7152499494e646877f037243da926c69117321ba4925c0a70d6d062e138871d07c634ac0c586ea98731c5461c8798a37719fc2e98779124a156c37d891f10aa21342238b4f0a5e14dc37e873d0a160d8c1b0817103d646ea922c71d1939490e1e3879ea47b0d0c4ba47f58036007447647af80321fd22d3c5a70f5d058615a8160864b1b0c1928816a46f334456452358122024c38d83e70f3d33668ee801d19b1479628e86330ea647946d4879d0e3a15862aa8633037a06e42dd87530ac148ce0ed8676887f006c21f4f398a2e16d487b855098733ce461c40fb8d2e127c07d4d298e8e059469487bea4570f8c1f280a2a273194c89c4ec3921e2f747614f398e2a1d0479c86e883171d040c5879c874b01b41d252038e8a0c6a8f3c65514d947963198d58a3c70f8431c879e925f148c497410d821a0112612ca4f184a2882191c63901450aee19188a083fb0aec0fe8244a3ab2bb452a51cf82ca02328e5c5ef0ef51b663c68c010db1472624b907ea09f413c3bd4cb1867232c28e3c273040d46fe05880e282471ccc09186eaa3771f14174ce7505d21e8a2d7c2f10b5d46e61788382a3670b6433f8217066a362473f88daa3570af41bf519b85b6205a77bc2d10e323bda66fc5b319be16da8c2c48f098d3e8e00e8fa2a3071c647135181a1020f642064e7f981a305c73f88a09b37007c07e4c4d99320374626890e99ef33dc6cd4fa9905e22247d48caea2f30bf4571517794b20b6c5215167813e026c32d515f8d4e12dc38051558a0a35f28a8c2111f6d3d1617e85329cf71bf473d4e6d8bba3d12610c5031cd92bee223867f0c2a185c37d85d318421bf4492855b109a2bea610c67f0dfa35743e287d10e22450c46d89311841450e2238c0d173a2bea660c5370a5e037c66041ff8c2a185c7a38e7b0f8a07fc3c551418df23ea2813c209204d429e0118697214d44fe2238a66a27329646768a42a23f07742085105892e1e9287dc91b0ba624227cbc3c70709049617981251f2e006287cc697093e0c5469580c8a09b413403950f182ba16ea870c19d0cad43364e3816321633eac27048498d2e212284acf290dd5422e28e816505e604945f783850c6a09c400c50798d323832834c2f30249408e8098932a03b41bc845501b84d24552004c0090d953fb669c8a589dbf006476f4e7b9e8e39ea27dc89309f53f5e8408fd384e22da27dec71905a20f6477b840c9e5b3ff41758f0586fe0df40ae8ea29db33c143c582a3055a0922736c0291cd924be34b892e9daf08e438890289d6b08ec1264ea384d601ca736c4970bc6131a727c041007e1b0a6f5c7111bd5) (ReplayFast.packedGroup 6 0x39440fb8da922712b662c1834d0ee516de33b8ad90b6d3b7634886b10d66468476e4d078d221ac435991a1044e089482b4c77a3421ac262bc6910d661ac48d087bba43e029c37646b5831a070a185ce510e9e03fc3b68b3d0e36312418587470a4a148c62b8088861706e48ad85b50b7612fc25186930e9a0c2c35a456d81fe15b45ed87bb15492c862c18e8a8f7715b407f8b2106661eec63b834b17b62a7c70f8a550cfe29ec51f8d07144d31de2b680ff17b629a23ddc7bb15152c862b680ff0ee615dc5908a5498eb0d044b84b21a3f203fc2b687730c9631dc07f856d0ee6160c2bb8b210c962a9c5458a0d18ea30dc5134b218e9e09946248da903ee2c828fcc56d01fe1dcc8dec57714d1342e19b8a068adb15b43a78b3d1ca236a438e8cfb23f229d42b68c49045933ee3a7851d0aaa06e40de8ff10b752eb61e685d314de255c4ea899914421bf411d86fb1c52212c4288d0d17ba23244998f471a1515b62b690a717592f4614c8072975b29a42b68139175a0ccc1a78cfb15762ad452c8abd148628ac8958975079a2f447144cfb9c3e33ec78585d323792eb65cd8a9d175a2e6e07f8b9aa1ef137c3964bad8ada04e494b87430b6a2eb487b8aa4975b051c5528aa7147e29541e68bad19d94a5e07f876ca1ef174c67d413981fe2db41a587430ea21dcc2da85b30b0e04e484684970976123c396873705721c8a07ec0bf030603f209cd203027243dc0dc840aa18b37ec51a4b2585ae1cf4592831a8adb03fc2b68a690ea21dac2bd8a4f14ce29dc5378a65218a2882944c67f243b111c92d456d8b7a15b41a5834f2379474e55a8a8f157a290c51591b3156d15b607f876d0ea215b48f84c8b89861cda2b6c5bd0ada322c77591bc9a0f0e3468351bd800a40d690e8a5a99f700145294c8ba3a615b607f834b0ada1dca5bdc3af0322480a2b6c0ff16da1d443a2874106960ad42de85870ada01bc25f90e320ae1bb4381801f206a2dec1c38c8b153a33ec8a1ca55079a2a9a67dca55154a258c4f089a5153e46ec53d4c8b952e294c6458a9881ff07fc65a81ff1e9a450c0ff81f125122cf472882c50e9e0c3461c8c6d00a21dec2f785f107ce352c0d981b9251a03fc67d8769237933ee67d876ea51b008429284990b754a260ff8f4d228607fc636920ca4cf29345448a350066286a92dcf690a5d487633f80051ea6294c50f8a511aa62964502844700661cf45d35143a09e07fa853c7510a3a16d42d983f51afd3fc61fa80a09bfb090c16186e899b30224046808b19b1361e90e8ac49a93145c2f0857d0a91337e1128ff096eb2dd435f4bd7888e2a224fdc295052e0c7a3fac06f00e2125c2f1926119bd0f0600c87f483ff27ec0f88c4903fe0f046a48aa6878307c44fd8c4903fe0f043dd8aa6878307c436489fb189207fc5628a89153219fc5688a63146a0f0452682db071a361a1e0c1f113f631240ff8a7703e227ec62481ff0d9237f455341ff83e207fc1e08d4915490f060ff81f107821eec55243c183fe07c43648a6113f631240028bd7154a1d44853876907812f5e0f886c913f637f455241ff83e207fc6a48bd714d1009e07b834d0b02009a5ebc1f103fe35243648a9f03e207fc6a48bd714f535263a88573214d2f5e52a81f113f607fc9338c49000a352454e8a2712c628341e68fcf067611145a8884b109e34345ee8b2712661bf47a38bd69a93145c73380f70b02402c928906e83ff07c40ff87bb1a921b2454f4d4983e207fc3dd8d4914d14316223905f9f9e281a6a4c1f10f7629540f887bb14f63524813c051069e07742c181430cf2403c0de925a9a93289c5458a0d186f111c7e74b8983ba160c0a1900f037a102a406c447054a0b5c40b88cd114a2d3c8138532854b111c18d8319019e082461b41ff83e20a945c48a55013f29ec54e81ff013e20344928d0d144e0cec6a4480d953a417c54e8f470dfa303460f86fb144e35ec406409f953a236c4708b27181a2f7444188c9126a307c37d8a2713c2012c6bd8f470dfa027c0208d0a83ff19fc0ff8925123e24a42ad8d091722232460f86fb13c2393c63f8a2715163b5c37e83cd1c920e448dd41ff83fe236c82fc9311e8e1bf437d896317ad07fe6068c1f0df6289c6bd8f470dfa07fc406cbd7126e23244998d0d101a185c32a819b04763e4a5ebcc7f144e203633f8e4f1dae330c23389e1160507fe7a388e1164e232449a89e118fe1ec440681cb0caa26940ff4b8983e21b244fd8c490ea2417c8538769241a0f0628e87510c862f5c1fa85bb0b66061c15a83c104562e2482b50a78a3a4a242b4505f83e21b244fd8c491bfa00144a989d1143e294c4ca8a59215e28dc6a98a5115f71bf433f86fb088e2bec8a18b4f174e2d7446288db1262156c39e86551dae1e346378033033a260a6fec51d0ea20d2c3218bd707ea16ec2d982b50456429c82b8049017e43125ebc51d0ea2190c5eb80a11afe24bc82f85b52446125c15a860b032626ca04fcf470dfa11fc23e809f088e2684685c1ff1bd10a960f886c915022ad487981f114de28b452d89ed13623bb402583cd05c208ec19d8e291096213c4288d0d10ae209c44087f9119224cc75d824d183643645af82a5243927ee68589fb03e237f45308ac9154a2b443a88573180e420c3b7810308c60ccc46888e310a6))) (q (q (ReplayFast.packedGroup 6 0x1d4428e869125a246846958d810b7616e48d38c788adb47bc306856d02161d4428e90a7056a37dc8c483c720d2229c4a2874d0ade0bc496d804882c3042c28e8161214d2516052894502261d3404781bd1b4d35c62dd8d710b694b9e8d3869aa5cb2a64549911da23a2342881ca21220629c2971c781092641fa96dc4270d6141f605285baa09b09c43df8ffd092e1baa796c299045d34a628e856507ea16ca085c757013e41345348757013e042c54f8c6d154a3cb451f907d1bf234a49728025194e2bfa796ca9d154e29a46368aa502162a7c33f8a8b134a0b6451382170dfa0cd411d8e7f1046236c498824920523b5c6e6870f16bd36f63a1876c821729a43ab809f18da4b8c6fc839b0696089411386c9208e1d943a0810b0ab24b6c0b28dbd0049042e11382251a624b448528f2d02160222971ca9d14d231b45528a8b147e4ad49714d119a221e2a793cf270ef13da67b48c9aa5c7289c11d833515421a1c94382d9154e26944f08fe91a6e236c47186170c2a2f7445087bd10a6374c19486f70df2275c1e98b5f04910a9633f82a4a5af2b0c54384471379470e24e91710b71461e1a78586a2c73aac39b51059fca34da826c74f25ad005e42688910a5e0b9417180169e5b114c8e18f2c9737006c8c3437384ee0dcc8b185b917361d32702c2e50f5534a6175869904e634ac37487170036058c1c191051ff904960b287471a524b8c2dd410b82ca149417580910216049418b87bf18564132092c1650a4a03347028124821703a408580cca5cb329c11582990f7d4b8e24b8ffca09b059429282eb210e41a42dd836b092e4132970c69105d608948e352df8d26244a96ec2270d654b6e7fe807302ba15627ffc2eb1ffa3ffc18d822701e601ca96cc6b700521aca96bc45d1b524b3c85252d58e9e11746d4922b014618e43ce52d39f5609da968c6c911bd4b3e31c92cd87ca1e72965c5d52593072432a50c387ca058c1da808f0c72430c963c49f01914b1624f86eea12b250c24e871f168245c484a52c3893a1c5c7568b4101194af63c492ab8e0641e2756c6971d593bde09c86210696188c36487731a0e19943318ef705a2103c16287349def1c8c9614c2182721884636834b0c4a2a9454f90a520fa0b4438c8ef708224234610872e9af74234208409f813e2a8a69dcd7b1b5234ec93a90ba9af71e746d49274813f4af404f8a6899e71b24683409f99e6295409c92ab1af6191c27884e318da4b0c5538aa5153e027c39652c38d921cb26bdd2ab18da0d2c09c860d038206d42058387154e2a946bd92a90ef14aae955813899e704e451b80050c6e18e49538bfc964b2e745ee88a119e62c92738ce711a714b0615b82bd02454afe161879aa57b2f64551500f83ba160c80752ad8cfe29ba5ecca55255a3d345ec52bb8a721daa94ec3510ee52f6694e92ad154a1894311860d071a29a454592b905b62a9c5068d3917b2411295cc1dd069e160c028900ea56f1b241a7876ca56b1b2476e52b3981e029c37452b185ee0012957caa115fa4292956d29d255a29a257ec3df15f94ab652a82f7000a4aae31b8639254e4292954cc471a714a9e3a792a587be42ea950c019003a4a82951c019003a006c47f52a18036246a94fc2970e6515b6364856ca53b04e4551527381be1754298526d81be14c23e3c70d0f8d499e32589d2a0c70ebc831508f8a12423a596c7531659398660a85fb0ef537a67308de89fc739847f151a385c2468a932c51724c904960b28124a2031a748804be786822f9a813d02716412d7e04e8b5e8d4b0f64352455985d61562832c75320c9419e11d9066a0c701b4831476587b21d9213cc2791c59323e0388c8e9f8f01c47e3520b8a8e482a6bfc7511afd435e34390d688671a2c219448b8e8e122a917c15d245d482616d9208a42715c4909445f88be32ea86dc74121b5416628b905897871d445e1464f8686193a923c69524e547e617b9174a1330bb484c503f812640fa801c5472005472e1b89246a05b0bac8164ee988523ba27ddcfbb19d943a6384823f225d371e0568fb6973710d434d4b09a4ce2b1209cc1391e9a2e6a2b6c77d0ada1dec3498b0905320a5c6c790e90e6d2e6e09c80ff0ef617bc584877d052e239e39b8ded0a0915b68e58c52827303fc09c8751176e2e6c473856d027231dc1a7834b066603fc67dce1f1dba33ec5688a331592371c809cb291b1133ee70f8f53232600144e88a53132a29648578a0514ba29440418a1f01ba1a1c11d8be71a36236c5ce8bdd120214dc6e9844313ad239e07f856d11ce04e46838c77124f293c4938a7691cf03fc2b68edd0272163c63b88e714e931de3a88d591ca236a438e8cfa91cf239c5334b9b973604e2493ca71079a1a1c382895d1266404c51048e794da29dc2e98ec1124a249c48f8929109a239c5c888c917d20e248f78a710c2e1a1c3828a39149e2e443c5919b079e27544cc850b15ca222477c8259195d04e62b680ff14d247e41a5813916422db43a087430e8a49b484685e318ed49b618c831b044e03f4936529b844a316a09cc0ff0ada29a48fc834b1b7e2db409c874116f6182c94bc4c50d6147e65349297154a03fc5908e1f23f22a2c52a8a3f154e28341e6838d01ba0cdc181883d25332bd45a8529794aa29a48fc800498ef31dc2d951f98e9e) (ReplayFast.packedGroup 6 0x13ac03285bb02ca10b4937413182160dcc30f81390ea2187c28e85770ad23ae43b5876f1a520fd4364827b0b7644a44a281310cf214043958ca322a61d32465c1b30cf11d962b687bf05e2022a216c6930d2a02321b9c10b0eae0dcc5ec8a69147e3bdc6104373821629a421682eb1bf20e6c1a5831b0eca0dcc3b4c0fd194e0e0a1b9c05106e51d961a5876507b60e6c6fc904725720894113874301fa09ec2ac85b923424b423b2c39b15de102c0ee80fc885b29a40858feb06b210b41ed83d90eca41f485288cb15161da438b88ff0e691da655392210ed11d9608586c9214a140431088fd0e6b1404310873505a60ff413d8676885b042c7f58a690eca10b45528a8b11ee1c0c38c8aa70ed324243b48a9e91ef29a43b2842d02160b443998503210246040ed86670cda01cc0998954885b0b4408586c9085a321415f908123020df43a28dc10ed51d960858feb14d20d6447b892720fa232c3b290a50e2e3ed24aad017191d24264848a3a924f042c3648edd0e46140431088fd89d637b4169827b0cee16cc2028dbc91ef042c7f58a6900a223dc47e88cb20d204546a788ff214924265418a812366288a47fc5011ef600a413d867703b6461403948fda04e18942ab48f782163fac59088cb20d204546a789552149232e3108625214910b608586c90e5a140c840872f085a0b4c4918ba1045110b6364842c914f140c39640958e8202523b4d291119a2d4c7f4476581220584391455f8e8601842da4133963609b41318133011510b66c786b3085a11622abc34f201d0dce1a78b8884031a448ed41e185b241120b0c16102c641a41da808882c3023c04892c68217042c033863318ed048e168872e8203085c73f40678202042c03381390c1a05846368eeb0246080488385a92296360484f86f1088e29747e78a2e8247042c0b08eeb0ea231b403386c9208e1db41998cfa82030584636810b00ce04e431a86310ea214740808eeb03c20d2c321831302461d24177855f0115048e7568123127d0c4e18992a082471c64168808b01da384409182bd081d0c4e82a92a3215a3b7c7ae8c370781080654b8ad114c228cc5618a87186e28620f0c005215e40d2080c06719e64ad2064ca330476449a033c16100ce032408587510a3a04040f082eb07360d2c3b2874d136e4b9a0f0c10b02c236ec03380c90c1a3bac31a851d0ea2040467b81130c620d6483e820104823fd48d383d905a20c4c163872f06e607846ab918086e70f643a8851d06e60dbc1bd84090b721da41fa856a86e7098c28e875119ee1d341b988b70ed21a92189c3d90e060afc189838723220e02100c2f100361d341ec82d104da0804163837d0e060e1c189d10706261e22080c10b02c2019c064860d1dd618d431887510a3a019436490470eda1dac2ab81011fea469c34983d905a21ac4755873508a60afc8c08d8b05e904061798165003203342b6818f020116a68828a92886325cc4da89f116050da64b789b113da2c0a064c1611b76042c85382b50b7a019c1ac87510a3a3bac4538cf701920bc43a681fb040a37e483e8369078e0f6c089856f08c64b948e99107223a25cc4da89f1157e291c5178afb15050da61ac907d06fa0e141c38d7f08c643fc8838d21124a342436188d106d1032677587510a3a0114218874d01920f6c1ec85a8819314743a88045019207840898ff10ade16ec23591cb23fd229e0858eeb214e1d4428e86c90eda2eb41fc83db07b2322c2aa860b18c643c2022c049008a15ba2afc49f243d019e6dd816102161474453855f00ce24243a88da71dd6246c46588ff11da23dc47e823b0676111c0258df9041221ba484c6350c62422c1ec801891fb246c46588ff11da242447b803311f9157e08587510a3a249c6d3855e924f1474493455f8216157c24b8ecf21f20122453c8a70215157e085851d0abe429a6ddcbed02c12fbe19b8d1e975b042c28e875100ca0ad483480c9022615bc024843125b50326048808f02c602240648277097e0bd2493d08b02ca0f6c1ec8bef0aa9157e305815d0b763fc424f804482c3058409c860d0216157c8278bad19e6249a5d6c05114ee29945d6857b069a380449b88c91266213453a8a6d14ce174c53791e7088e07148638536975b299c53a8a4f14da281c510833b1759311e77d8ac28abf05849064313988e3482092c51d05d61d346d3804902ca049431a855f00320334189856c80cb1a54032456da3560e0a033c697093e469c38c806682c329dc4698dbb021615b428e875105d61d3453a8161045937de39b872d05720b52218c43508623b3a0b0c1610c1a440a0b0c6950d26042c0b08049091536ee085856d0a3a1d441758da71d5a37dc31886351226028c83b904c8adb29dc91b8dbb14da299c5108a7125861b248a3856c9b7748dc08587510a3a15ec5108a7114721c1434382d9066a08ec68d910311c618344298dbb0ad14b0e5328a07144229bc51c803385b200ca785ca9714323c2c5258ac314662a1c39e8c74a46f234c08588a706b241f45368a670ba6255c4cc89d514ca28845378a3915f7085c57d507da5ae2a5a690c7791a4248da767c51d1afe16ea6fbc2eb1d5a1474321874d024a4b0c04580890aa9369e1788ece9b0328543788a12928b14744a2456d8216229c2b649458aca15a41fa907c914f)) (q (ReplayFast.packedGroup 6 0xb3e0998715004a07c458d85630a2e0c540488b4d0f421d04430906f0bd2141416786e890c332ec4304b4d82661c5401281f10f7e2c6c18a85631872145c1f081b90b6a16f45c44b1b8d221acc579c9230dd10c56099831515a71efc01281f10266158c38a894112ab17a4282872c9283145c65d91e91e710c5618a87411b511efe01281f10266158c38a901d0f2e01c481087bf0a0a1cc43a08749052e0a543d08d2f1a79244e1138ecc8f2f1c7c24e8b410f2d21862d988610b6922c686180a28c6717ac579412383e2048a2b1c323004a18cc31c863703e22f62216c25124810c8e3198a68859f0a3c3984133859e145c09985e10b660fd4191875324250c8e099842d0a2e0b3c2f085b3196a2ee401281f103ee0c8c2b1871b242247749358f390a061ca40ab83e100e610341d68ad28ac7145c2f085b324a61e7c39a8cc4894715fc7b3432383ee0f740b2816324761e7c3ce88b1064510b628b82cf026617842d98cb50ac603fc489842d0a06140466284a3074a10d403992dd23e1244e2b18517059e04cc2f085b3177210b42808cc524a61c748ee86750afe3cda2b1c2cf02662ee40b185170bc216cc21685030a02128c45883e3006d10b65dc85e122fa19dc2bf8bca8267009409985630ea634ec2164563804a10b40f8856320de17a44894563804a04cc167842d0ac607dc0f885170b662c6c90890f71989158e0128d3b0e8a07dc1ee879f0e364332216c02514e604ce16785170ac61d4c4aa82cf085a04cc07f89410bd62d3453a442d826617a483782cf004a1efc21649418ac61d4c1678517128225560fb879d1b520f842aa4941826617ac2de8b89085b009409985630ea617a483782cf03e22504116851700ca10b485c8044928304cc2f58a748ac704cc2f489410ac60b3c07f891320dd25064a082cf0ac603fc0998955169b34042f4906f0bda16f428b822d0ef24b7411386950d260e1c8778cd892ab04cc2f58aa4928304cc2f58563059e03fc2f4906f0b7a2e24489c2d311cd158e01281330bd241bc16785630f7f0f740f882d30f3e1c6c74045638266158c01285eb0bd241bc167851703e244ec22a8b9b122610b60b2842d251a16ec26f8731051e0a5c3df4563804a04cc2f5906f0bda07c42b183c7128244ec93286b8928300940f8913b0d621ae4349894105221efc34a90608ac700940f882cf0a2e41a42b187410d6244ea2b1cd770d62019496f4133859e145c2d985b507ea2d3401281f10266145c16785b50b66158c4aa90df1636482c662922718c615341fc83fd0b16014409e4b1b8a2e0b3c2da8025166e2b4c0dc8f3895a732d428b85b50f3e1c6c8ee8f390efe15240ab8e8702760f0a4aac563004a07c40998517059e16cc58d8f3b2422331426f8ad317421d0496e895495a700942b18b1b0a2e0b3c2d98f3b198a32d40f88ad317433f1490a4ad38e822b4c3ae890f14ea28fc5698c171ee6293a58dc025196a07c45d6913a8ac700940f88cb50266145c16785b50b662c6c0b188b11742158c1ee879f0f3a0c8e6d883229743145c79d91a5173636aa2b1c517059e16cc09985b502c622c458d802503e2158c8ab86b08ac7009465a8517166e0b3c2d981330b6a058c4588b1b06462e841e38ad3153e29d4378856286471c6c1914ba1996a145c16785b30b6a058c458815d16361e843a087450646123c67e807304ce0df479690fc82670b3c0fb8517059e16cc1fa85b502662d363a98d290ade15d40524133804a07c465a8517059e16cc0498cc5011e16d459b8f390e3a024c1f1815d02661e843a2837d078a23f45a642cf804a07c43118637174217a4282906f1e3e00940f886230c6e2e842f4850520de308438e82ce984318e431b80a2974300940f886330c7218dc5d08bd9824642925d0c02503e218cc3118ba1175a115c31c86370c66429431186370a0a1c743964bad8a2e1dfc2a4858b01d645a435841238e3a048a167c2cf0e612e863198cb51aed2e6e1118c5a97133b0c3ac4b4d859e14143984b0385d63f541d1829107051e5e28b86370e3e12746f785bb0d2e473a185c0eb0a9d07fe79d86ea804b009496a81ff1892188c3a787150f3636a401292c1169907fe3a78da916061d3c28b8cb523ca0c2c2c08b070d9207fc9678cf717350c8e00d916a83ff47941858581160e32d45818025064607fa185c02525aa00945818b4d0e9e2e24364876d06a20c2c3ce863921490c2e1f3879706152e260128cb522752d363a78b3d0f3618e41f34b0396061d3c6ce871d21760adc5a6872f0a2e1ccc01485050aa212ec8fd4b4d8bd24552581c5170bc235243118c4a804b2c0c3a78da9254e006c00e8019009245940124b038c720f847284afb8d661ac4114807108b126de850893e82cf16ec2d9818702cd255616a8730924f023c04482f311fd24266a1878891ff4b4c1c2442d82ca10b458d48fd80de37d247bc09319b910b69318d5084cb0b64522413995322a245268a35143631d45624131821604c4311813911a61d3c13283e507c610b46d48c49229e45b22dbc34d169910b608581310c4604e413283e50e9e3f0c3cc88f70b0648ac27584e50b6e09ec216852322e231e4923442d8b7605941bb842d0e9923de311826507c61d3c7e187990ed600a4121922b09ca19c413d88f70e8e45c411185ae91ef) (ReplayFast.packedGroup 6 0x36a45b64043a14a4a8c00d801d003235fc48d81311cba142476f82f70086327424588ed18ea3d741a7857b2261122e00d801d003201243648afb17b6122a6bfcd7f1b531d448524d7f803a006c00c90a51aef15cc6b8448b8c8a122a6b8c5151c0d076607a81d9027d22de00d801d0032327485283ab19f622dc67585491c0e183422b87450ea642b469c8d25117e21fc05190811ae61e3438183c7204218141bf4d5787361d0400e80190e061c1443f8d4d21ce3c126a6caef02d201bc6a647f79d5e31bc7a18e490fee1f424a2c4ed128935462a784c51af1353e0c986089a87130426286769a8330148a64d3d9532174c5684d3b97963ccc5584d3181b614c2694c3870fe131163a88c449a031cf41a2830299fb1d4481341df8ce219e40c681de99f70eac2a6466183261a5c3304cf783261a5c35b8661898a10a4330807299e7279401289fc889b2f745ce85090fe214bc146817b096e1f143d8805f0fce21d44788cf7089a038417d8cf310c22282226c00d015e113267bcb9d0a1214bc25b889f088e10ec37f8cf301c202bc05688a10da6423a679cb9d0a5e12dc58787970f4533760df814299b315f47b04b1b916a249449985990b3637a458d4cbb9c262b42642ca9d154a170c54d4c7794ea170c5354c638b7a00943bd88d898b72a3c31b852e98972a9c0128c2098730e0c1be81b9009d30868648a8a97b344545274bd795562ac43788aac8a671f3c2998bcb950e111c5614bb994ea17245334bada22a38a25d4c09305a92e8604b812a971318a43384b4d95d631040488de096833eac5d4837e967f187c70b4b1b8ef212b457cc17320e92bc65698de0932f15cc05e899715d715cc28a87511f0a301a4cbc5730a2a265c569c091037e310484149979bc2044c2a680210bfa116a05ec5150ea2153c85b80bd00422556603917f0ad50c2e2c0851b0615250e11d8d1c92832b1456586910efa1dec6ec8bb0920f11942338ae691af0b6446688d715ea1ef44238d1d0496047c18249038b8a4b2246ccc9115622aec2df8a9691630ce416c8fe690c33f2c79a47979f420b7437f87358d1e2282323c1bf0c7119063a4874b086d18e632080250c8d188e27284f10cf1158e057817b15f115861a58e1a8abf03e41a6858120da051215cc47301260ae471b44739bda458a1f3c5091565067634886b7044e089482b818b897e01ca0b0c19d1da9027e54c8bd7158900de31c8a94804b158c01b80250c4649f401b80250c46062c04f87970e2a478c852409f806e0094311809f01fe1c543cc8fdb0f3e1d040b0926117320f9a0b0c9970e5d027e0b0809e88bf1d04239418b804a188c28e87531bae0b3c2b0409f831622c201bc0250c4600dc38d879f08be03fc39a8fc4806f157c01b80250c46271c430809f1bad2186551855f88be0094311855f01fe218438d87350f3d218622f80250c4648d42afc037004a188c2af851d0ea6375c04f85548abf2a8401b90a514d21a1c8f1870313ee2364513445f806e0094311845f10c214743a98dd70abe356247ac6f70df21f2243fc01d0032006c481455f8aaa2cfc27591ad10fe16ec2bc80a488bf009431183e502c64b3c2af87430bc616d2167cdd7058a35620b0cf4d004b158c012412382c635c2012c02502461d4c59880250ea6048c28e80370aaa05841678955037a430c22f846d10fd0b3e0918c3902c3048c01280370a3a1d4c2aa879d013f14740de81b9056621fa012c161013e2504167871f11ea250c01287471ff1009624e871f004a2bc415a905291a70f8491c443f95aa1d72167c03714d244e404f81232471058604f8037024600940b088d3059e1c7c24e8b4122e245cc2dd82b502ba059403989070d2e438a0b0c09f0246058456987410e861e4c21f849d1e521bba569c09f0246425421fd0bd02c3027c56987411ff22b4c4a08123013e009401b871502c21d0c3a086e904d6421c21f90e30c152b4e091809f12ab1c543d04941813e048c61c48f58e8237ba04fc02511ea027c430c8f514d200dc09183dd1a761d0c3cf871b10c2271a47ac12311ea29541708a27067a37c43ae83c7122a1e7c5938e6291eb29a401b812307ba1e743cf87430e364294430c1630abe35c424985ba8feb0a4413b47bf888e2b8a31cca85088e2b0231bca8f15d62ad201bc0250262048c38e81f1006d18ce33e8e92806f361401b41238c7218dc09191988ac7009409843238f5623d2091c0250262048c19144b585a61cba09bc40d026e1022159c2b30b7512be0f8872e862b30c456142b389ce10bc6b84167896a12bc329413395921a045614025856604cc38a863302ce158c01285170bc22ee43fa8af1197621843cc89c70e82486a159c1330e2a158c31980ff062a1a446988eab0dd21acc39882b3014d0c5609985630e2a18cc07f8517062a02444aa88608f2f0f7c390879e8c67059c2b18133004a40740c587970c660b3e86189c682cf158c09980250a2e059c2f08bb915e232ec2d984970e2a07c443087990e8240dc4a0921b2565059e2b18133004a1c540f887bf059e2b4c0b386911a62237c96e8de30d661ba46a084e12436029a569c5170122218483785e91dc21414398828f052e0a5457f90ef0111059e16787bf02661c542b1894120de2b4c7708517012612740b3808d0dd634fc07880a7241d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x209c4878b9d10d6429422f86c3127a0f0439e8ef90a160cb4234810900964274126820b16bd0f0602189c71dbe1d64487801b003a006448d823b122a2c9c361886b007222841e089e288bf246c43580390cfa1ce439d868b0d12408419687ab01561f3c68188bd0b7a43ec28e861f210d0126004801b003a0064022891b0086271c76f8323215a1d644868af517222454593890f173a22cc43580390f0e06ac79f8049067a08ec3fb8d1b09ae1cec34487b3065a1eac46080ab0f9e340c189c5d30c39012619183d32159002600d801d0032011448d8043138e3b7c19190ad0eb224345c88915164e22cc01c80090092117c189878903560f4c3ea823b09ad0c4e02189c7064642b43ac890d1722006c00e8019008a246c004804908be22cc01c870f0e220f543ea40498086271c4878bdd17fa357476f8343121a2e4442b8c17003a006c00c88b3007222fc92a83cd20921b646c14009808a010c4e38323215a1d644868b91122a2c9c00d801d003201244598039193a134c6c1878d12ba300422f87110c1a21fc45f87d518fe186c7d190a5117a159c00485791a0e0c4a269c323215a3b7c00e801b003222cc01c823b07a60f5426b87d488bf0c8c856801d0036006445980391b061e344ae8c010e061c44306887f0faa185c30d90a51f4622f428e845f0aa9011602189c71dbe0c8c8568759121a2bd45c88915164e007400d8019116621ac01c833d0476135c022873b05b20b8417282e31a362ff445f871116763d7426987ab0faa0f54083832e89a7011402189c71dbe08ec3ac8915164e1cec36183c188ca4a8a022c043138e3b7c19190ad0eb22454593890d172208ec26b833d008a2bd4487801d00360064459886b007222846f88cab065a19fc345868907a60f341e088bf0faa1eac08284d31eba2cec5fe44d7987e1c3c26b86c489a7429476f8043138e1d6419190ad003a006400d8df1079a22fc1e3890d15ea08ec19e832d1722243c60b8049193a04140558f5d06062f4c2ba83870e8a22dc675837f030e169c59f8644808b010c4e38edf0eb2243457a8915164e1ce42698045083e330a269c73d1dbe010c4e380b5067a3392022c0450e8a1d0402189c7064642b476f8759122a2c9c4868b9109a621fc39e8af5003a006c00c88b310d600e441f8789187e1e343818711078e0cf46558d390faa22fc3d586e91aae09442198bfc907f010c4e38edf064642b43ac8915164e1fde39e87391a361e1c6f84045a14a010c4e38323215a3b7c3ac8915164e24345c884d310fe141c48b88c90ff22204602801b003a006402488b310d600e464e8d7117a601142b892a31eba18347d1864500960d1c3c4878d00121c0c38883c71e061fdc13e86fd0782378c34880730dd21d34359922f04ea0dbc5ff822889a70c8c8568d891dbd0c8e02189c7003a006c00c80251cba134c476883f0ebe243c1918509214a246c3a980a317c627fc37889931e4221fa41fcedf00860cf44e343238086271c19189150eb10c8e00e801b0032010c4e384d311da19fc41f89ff114230343c28edf10d600e44138b27123a1bc45c0867f067a08ec68d82e505c6365c61784d9082a0c8c389491d803a006c00c84d311da19fc0128e5d107e27fc4508b9d0412247448d80a3003a006400d82e1117e0b645fe82d7004a35fc1cd8f8a923b1724663483f982e007400d801909a623b402189c71dbe35345fe834305b2085c41f830089a7007400d801909a6242c48e8d4d96b6028a48ec01b003a006448e891b004a39742848043138e35347d185bf1ac210e43ac890f17fa0b64480887f0d2236ec35b84a100e208a26ddc6911dcd35366a6801b003a00642698feb121535360128e5d003a006400d88bf09a6242c02189c7123a246c3ac890f0a120b8405188a10cfa1a1c63d887f0efa0ecc82b44d38086271c76f801b003a006448e891b0eb2243457a890f113e2f745ce80251cba1424459886b007217243e787f11ac205ec14684b71602353445f833d047638a41ad8f2b211e134c2cd4d4d8036007400c891d1236009472e8043138e1d644878bdd0fe22e743e7817b0b920a3443588b30a12358425b87cd11de1f143fe87c9113e1a7401c8359197e105c4f189010dfd24766dd89ff123a264e00e8019003622fc02189c70eb2245c464890d15ea243c5ee80251cba3b7c4358039193a0cf411d8e2907960f2485283ab0ea62f142aa8fa313264a8c3068b85071e3f8a48ecdbd0d22009400e801b00321c5448e86e920421b9c35b84a1097608a486583dd1a9936f676f823b0086271c3ac8915164e21fc897870301460f743cd8753214936ee5f180a29b632e7477888a09b5f084473488a0917312b42cf45df917212e43e285df051636ba6c1c0431b06271a6d5c389130619526d4c5bf0a12180a6bfc01d0036006416c82e117fa2f3445f4d77838e3f8a57dcbe10b7a3e0a4dbc84d1d2d010e02180a2891701c46fb40438036007400c8043004a1d3c72e848b16da2ff416c90a51d8e0c3448d89ff0a121724951928907822bec775867d1ed23d72245d0a50086007400d80190d9223b433f92a3004a39743a7830d1aee27fc48d85090b92111c92d8ba705b20b841048bfd1bf222fa021c01d003600640218bfd0696122c36490a50ea231146bb8313205a26da245c04317fa) (q (ReplayFast.packedGroup 6 0xcd411d8ed506520f345f68a5a9dab0f0463e8ab5196a2aac4258b9d1dda2f8c74b8a909d9f0f045378a69061a29943ba8ecf147226644ea8a2104760cd45d68a4f050e421489f4ecf94722994761c84f164e209c4258c0d0cfe288411d8cc3042e0cd41258475170132d665a81309d7b2acc5558a7d1452283c52b8c3715193aae5178a2b14461a042df921c9d432aac53e8a291482283c3e18a8c9d2729042848a3c92e328dc5298a5b143e25c45284e8b8122023c39140cd819a0222740d0bb10b61e726f1c79b03821e6259ec0190c721c7459e4d0f87c21032645ca6305b62932641c1c10f352c2655e8b0915310f9e1f38a9898a70f348c643ff87fe1dec3be8c5300e2129c2fc85ef0bfa130c6418b5b1bed320e39687030ea230843a78e2b070e16f41e08df717da2a9c6418a45145a296c19a823b079a343c7144c839c3e1d4433f889b102e22845d5883d12621e3c945925b134a00bc2208a3f144e278452a83351c6a2c3c7894c5387fe1d443be8bb114d10ffe3bd877d03261dac1ff8073052e1cdc33488e687ff1db40388c8b09860ffc6fb43c18d92314c1e087410eda1dec3be8193052e0ffc03984c31bed0f0636483c098a71b2439b8c530d921cdc3a0876b0ef619a464588e698a7320c629447388e6378c3594d558e9e3552732c6672211398e16883df081d38de0f886b09c2f28bc3788a2c9c2338442fd4e138e0640ba708c3b31f5935ae512911b1ad50c8e1918a0a8ecb0d9c3b2859e9c0f3fcc2cd4df5838218e26f1c2b9052a0b525a3c3cd168d067617682ef0111004e5de877b0efa004c0c9819c81db03b4044485b8c5a216a6ecc4f10c7137063a88dbd9a0e43aa6ddc6911d1d360e2628dba90b718bc00c4765913a216a101c7650ada080c179c2f3011135fe2be92ba9ae309cc34886b1128a3ba43d240e58d22369c60986b105e6115404440ab825204ac05580e49aaf1c9433d81b50ce1353638b8719003134ee81e8e8899f30bac1c149bf85c233e24a2c74704171ba427586ec824b34ec4a2875105d6024c138856d06fa0b14052820b063e0c6c8448da70e9a049411586970ae601c471381310941049604982eb1b4e1d342b5822b0d2e049403884a11c4d082e175856d04e20df405283e3011e1d4405f818301fa082c28a85731376301c30f8da7137d34ee4a2875105d634ec6538273063e341c3a68697011202fc1bf8d4d0032328c0454d4d81222cb41f74d3b86fa0e0c64e81b9165a00624a2c75105d637e41cd834b194e0c6c1be852507060f6400c80bf030603f405281690a2a15cc4a2856a9a473bac5088a2b14fe290c6918131151e2aa42848c749a473bac5088a2b14860d0410b8a7f009615cc05e912b087221ba683c5210a3e0222675c4c50a9d339607a81930a9905062c0834d01ee0502663c5811d1532a646388c5109a2f742998ca90fe12be628488c7118a21345ee889f1a7636345b390190fe2166c4f68af885fb156c4268891169e0bf429a4c9d87060df40dc83ee98cf29c45e9c68717a52ff664d8a0697df18445364bd385b23da25cbc57d13c6153478680ef81de022259fd08106fd2ca616c8bee91ab14243e7852f2032036c06988d495b309cc8dc43cf8e220f3c3c549ff8d123af2004c3e107be00224f1d05d2145271e35986b1044e115c039499381f217dc2a6497d892200624a0c611151d14961ed837c8a470f6c00c408d8a4a148c044408b8382348a044c089011a022c00c458b8aa6154428a858a923b055c2dc491ba1020f6c20647c381ba085c19a82d91a3e2e5c3e1490b869e1dc2033ceeb0ea2286c0338a9918ce3b1c60c876f0d922a2451a8a4d017a0ccc562804b047610e410b886e80cf0b843a88abd0a4e019c55985090b7e242c526904715124a24562490b8b7e142417083371ed236a44e5867f0d0e08244a08ad091db2a542e48aae9183162433a4425943a38b411d8b7083e7216445a836306c216640f98425095a0a0c73548bf941a289c53d8a8b18ea2a7a45ecacd12122b3a45bc2e114a922ce314879e90d72df4700483f976a116a3b4cd89165200e236cc21100162dcc180817b1cc918762e187391d41155631e863b0031134e01e803f1a390ac63c482b10f19117e3a18ad924b203dc928905c87831dec35884c518a50ec69568890864b3f143cd84f10f390c8e2238a0886271da418d42cf8ea2147c2b4420b85d605a42b683ef17fd059e5c8886d0761040665383188147227c5c883b080d31d4457e8b2d00860f8431e8e50809318a41674045860a0c040bd828d00d100760b3852e8037012c5dd40198146002600d801d00320024485804517da22fa022c043138e3b7c00c801d003600244858b5b17fa0d0c3af890d1722243c19190ad24ce0b6c7d1804510fe0f34191895d215901165f18d69123623b433f810080130c8c8568edf0086271c00e801b00321d644868af5001222fc01cc33d12f90026004801b003a0064022891b0086271c76f8323215a1d644868af517222454593890f173a22cc43580390092360c3c68c010e220cf411d8df1065e1fdc39d89e3064a06a420a87b30a5e23042e483128093010c4e38323215a3b7c3ac890d1722012461f87890e22007400d8019116600e41ea8ae504760cf4692887f0e06002443b87ed008a246c57a8915164e) (ReplayFast.packedGroup 6 0x157c6a3814103620c2c6228119004e0bbc22b8fb117a20c72185c141069a16046a381b1061642fc08c4cd7a3b641ba65ac2d90cfe0cd47624c3b8476208c42588db126209246558ed709ae2d7a5fec23b066a3d625f2c08f19392f4e28b929296730f742054af98b021dba301cc3b06010b061608242880b09cc4a2422f8d922c1a09cc6291ab1012611780490a2a341c28e874b0a0e1d1c09c8a6d01b229dc53a8f1901b228e446c8a6b17fa036446c88a5109a21b449285990b363b043bc8483028e0e1c3d28383045a07e47474139845e147428a80d911b2012468385070e8e04e436484051482290c51e8a4d0c222f947a98d25257a291a202c51d0a2a012411781390e8e1b2435982090ea21db4199852101b223646838507000a2be42028be50c06283c50286111a4a4af450a4af99282294c7f28d371ae22a4a301c2d90c05148655e8a9915662f4c50d4405942229fc515912b05b22f9a136ca2b18ea2ad209cc515045e03647858507009204e428e88d91d4209b44e68991129e280c5218a3d1476291430880051b1a2be442692cb163509b628e85151d4208bc06c8f0b0a0e012409c88d9080a09b419a8a1f0db628aa202c51d0a2a3a8411780d911b2012468385070a4204e43088405126621344128971141629e47f28a91066e35aa4b8cc9b0a5e0c8c509440582724af4202878884db3c2c136838d12e22812290cd231569101609c928325021c1470e8a2f0f862852136ce1f1ea6001466b8f26845f012428a851d0a42147c683874b0a0e1d442bb8cb517b61dbc19980d90d9204e459c840508da342c306862b003209b470f8d4b041208bc03884a1230643fc755873f1096236c423900716b23a3450e4d4b9c3e0064683874b0a0e1d1c707826f1d5643fc46d89311122401c42c83cd137e1e3c1189285040e09446d94d0b81b22f6c2bb85150a3a14842b39031036219d433c85030e56353c63244058a42024431385010226159c33c84ef080a1cca59cca19152e2ce4543426d84da0f641c2906b06f932d62bb87511d012ce65258a3318ea2b0a024c51f167232d46858577009218a48328d4b1f8a45ba685c0d918cd332631d871b1ab1319e59c8cb50a2a147446c8d070a0e33246338925165a29d48a78ec0999328e442688d917fb2ff45334cb5996a18ec7284c6791b228e45338c67140d0a1e1438ab6996b32d472843ff87fe299c5038a39216629aa65ac7510c7a42ec00c426f9a0e09bc8444c638e3e1c8400c4b39967218f431d92a700312f4e16c8da89757283c5468a7d148246dc514499785b2265a59cce5107c20f7c00c871b1fb50a1e1438a92932f228440b88db114a346c9188a011d2e28a2355ca991566286c1f38acb149a16fc5e943ff9a1628e21e0c6111a490a1e50a8aad1d2e291a06cc0d9078229a206cc0d9050e3bac5f18a8a8783395406cc3ff1ade0362186c3cd137d03661ff8bbd050e03641e08a91144a282c5298fe50cfe0cec4df8a8b061a390a1ffc28701b20ffc355908514f228945058a3d22363f9433f834100960b6459c46ab9c3e0ffc14380d90cfe1aac53c8a25141628f488d8fe50682012c59c46ab8782265c73b43ff850e0f045488997153d0a1e1438c7d07fd19ae94086aa888b3acc50043ff8cd60a1c06c8bab088a3bac5f6877b1c3e16f41ff8bada51228ea222c66b050e11145f68e1e888b2eac33f8cc908892eae3358ed4888b0f0406c866b0a4e32d444d925b175618dc2228ed48cd72d6c14345b78cd63842222c527088e0c8c53e8e9714750a1e29380d907820a1c1868a650b6e3b3c7308c63175a11122dbc5b7050e0c343a785271fd62ef42c38e8186a21dba2dbc5b7177a3b3a6f1c79d16620f9459e45b78b6e3b3a5d6ccb5078219f487f877b0e2a3a6437345b794ca0a1c186874f0a4e03641e085b718c60c9459e8de30e2a43fc222ca6f088e22dc92d428794ca29dc5d68287088a111c5de8a2120be293a5d6c287188a29a2222c3c114dd0a1e1e0877514de26644ea8a211472111c11d83351d862eb414340d9996a106c61080d90a1211147758a6a888b03642848cb50836308418683c11d422ef475e40d9996a106c1e08edf14ce03645ad911a81b3106c65a8fe512be3b8476e8c211dd63a0419d804b0496208c06c8b5b1d25036665a841b151a26844ee8edd07823b7c10b83411dc21cf439c8775181a305c3538301060a111414680d917da294c39e87391d961f2473482351d9125064a08a8c9dc329f42848a789dbf2aac2848a909dbb28a42848a249d03282c2848a0e9cb334dc550441b97c6106c5348e55988a3b3a20dc3c117c629a46b7899687ff3b3c5f18e811d9e2fb48a183ff0835390e9458a9888370b6472c8a2687ff3b3c5f68ed507fe212c6068c1f182e2e747678c7d0ef61df45458a9d0b7a0e1c4f08a55144e2c3c4d292731c8614bc72a833508363c4a740c2d91d9e32d41e0874f061a2f8c5f68c211d02212c7558c7d0e2a31243be879b1bc618e427483b320a53aae87f88a09d030c3465a8ecf17c630845f692a70e9e0b6476a8e81078e0f8400c871b16623f7c27184e91ef6414c5a8833515163aac5144e81861a32d45f18c2107fe1d3c1e0879d0f363a0427886390e4e06d4207834f117d3b5676783c1148a099476a8ac5061a2a7a76ac3c1145a))) (q (q (ReplayFast.packedGroup 6 0x16f45f0427b83ba09ec6d28fdf1fba128c16985bd1fd21d5c3ba8f1f0d962f843978f8b070e0b142064fe98eea09ec6d28fdf094615fc7fd85010b7a3f7416981f70032343c1c38f1f17c13f7e3ab8fdf10b63f6e1688fda9fbf0774306827b1b4a15fc3ab8775220e3c7c6b987031fbe19ec7bd905c9fbf15fc28185010d96014439782d305a201cc00c81bf03b109ee13d811b015e18343ab8775004a07c43128621220e006416887590e5e47d4486427b83ba046c3ab87750eb224345c880af004a441c0f8827b00e20b4c7c5872f23021c0c576913684f7046c057827b0cea15e47da40af9bfe1dd43ac890f17ba2e7487f8c2d17ae1fc42e485090f9e38246b0817b015e0bec22380e1157e27b43f288f49fbb41742514fdb8e3a3f66365872e97ef2fdc4274f299a164922243c447069e14240288487019e14d44558b191e5244027e5c74f254e33247ec80429f8b367442d87988e530754394850312353ec60b18aee9f473eb46e68fa29f5b1bec37b8abe9f470ac479641d383a6050a4b9c6f10df626d44f889731cf629727c5c72f1bda1c8a76fc34f1b7d1dc63b8834f14e919363ba90ff1ece36043268da502622f5c76f8d0b249203741328817114a1f3a326c64d1a1723a47da464d8eea19348838f671c2e3c7c55f82651f6a08ec2be80bd15d636240818fc08c9b15f47b3864d153e18a468580bd169a3d8c2f98d789f0b012c4304f678eae1dd48898f67069e29ba7b9c5c908993d9e3ba91131ece441c825857b1f693d9e3ba91131ece04c476f90ff1c2e443c68d8a9f11b6311413288a09ecf2be43a88fb49ebb001431e4f5985a6417279cc349211a03cc7ee840a8e6b0b8c39a425584aa32ba796cf2d157e1bf42184f2d8df21bc41b44f1f9e5a385c78f833d22253cd637886fd13e23b2278fcf351e5a44ec78f83331dd637fc87f81411b4a04c45eb85c90262308479c82e10c7a0e6c4068a9e9e73308492d8447153d3cd67968e17066a4922796ca331e5a0cd45254f2d94663c7c19e9113188a2a92794cc4515413c7e78f8a330676286278fce170676360278cd08d081610240ed82d300e53c3642d879e9e173c2c0db801e9e17030c0db80209a1f07546874f059ff6442442d406b987e1c3c0354481888e1ce462a82170432084473a87c10f8a12e42598537090203740264ef7833e07325efc75917be3572778c2110d4d3bb619c82d919553b9e3878b8283eb097c0fa4ee18afa1daa5cbc6b3138e089c1128b969d9f190c0444da98b0240ca6a9c58318a12c6e58a873b1a3518f6527863d0d922c6c5ed8a54963718f46a9813114ae294c06c8a610b921b242848a591dc2281476785870ea2411c3b68a371c3e2c6c1998da90d0e08246dd8a5c9d9f18f4364876b0ea229526a9c63d0d923b1c52a4c438d26022231eca4f0c7a296c06c8a6114aa01a489a49958afa399c02882ee8c7b295450f863d0ae614543a88a5b047626543069083180e118c0818c2f0ede236c4718333196a214c51b832f18322f624cac23b0c7a15cc28a875114c6296c4ca81030ad6118c61788db164e32d449a8a37183238024cac63d047629442b98751149e3bac60c876f140a387c6a983330096302a31ec13114ae18f45318c4314b6294c50289951dce3b3c5274ee78a1219fc7738b1a9d9f23a452a4b1b9de228da4caca590b7e184452785090cfe254c4e889951dda37347c482b10faa036400b8a61118e24946378ecf16363bc670f8f689ddb18442df8509126624c449b8017113e24f446488011efe4b2c76181509887310c527463d94b604c452b8a5301b229842e48a51088e1d3c284852f0de2229452e886d18921c54306879b0b32295424191950c79310e1a78c4314a93b9e2e480d914c13b861a786c90ee2295235ec73b0d7a0cb2759c2111d663e8276acb911b993b3e2e4850905ee254c4e887790de21bec52e907502f605cc29888a510da3dfc3068c4914c6184452a88e914b118f631d863d20a9340e2ee80db1a053b2637d91969d8b185c0cf86549d87185c656444d973a11343e74eb38e721cf473f4eaba0ba152274cc57f0a9a05a407542c185824afc1214ba181e21d32430cba10a61000e001886091af0cec46b45638056158a707c51f1c1d2e5e0788b969a17342c75c492782be249a74bcd07240d351604691a49a770bb469d430b8a2e0c2a1b9c02506e505ae0b58d068a37351417941698a323c32078c51902d10226078808882b30564044415f82be0222073c0e7011103ae075808881d303a4044416582ca0222060c0c1011105a628d8088817f02fc04440a981520222010c02102d104560108114803f007c0b44113803e044a08cc01f02313a4e519909d150d39de51485c9144939565dc8a6a8b8f14242e384431ac138861798c129c3b033c3e74e1194d614245334e0f9c4215926eac7391a3535c613882c69ad71d3c2aa92cd00852bf63a78afd0f321e7438f83e10085031e0638114972f17dc5cb4d4b940e0cec5104d3b844a081a691c74f1ca21e6c390885a9337266c4dd8088823f08ec68688250676092c08f832c99fb34f455e4cdd84f634ea0adc15b01112f4694d80ed06350bce17882f28abf0e4c6ea455780a2121a1a6c1031a390c2e07a85ed0a990bbe3a8834f03ba155c66e8cfc828303dc1a6858100a2) (ReplayFast.packedGroup 6 0x15cc2bb81311921364e07680cc963b2c742b685b50b7213a400c4b1d82c62c726bbc39305163e9a5f8c31d044e2fc42a7831b08aa067218ecd7706393606071800b1b8d35ae1c38fde95af1a4c56b43b78bfe0edc6b54c438d2a310a6b5c5ff044e35ac18f8d778e922b5c0ce4d6b8bfe089c2a386b7248e310a230c5c308c1348e0388b0a9a17216c9668018985b14542bb8f64978714542bb87511d7215ac315845b9bc24a3c22d854e966b3ff4092445d831e0e02057c74f08ba3a9c05748cb8b9e1f221a8c07320ba19c42608548815f02bc22e8b0706a23944162871b0e4a232c00c4351815e1c7442d40af8e9e0d4405743fba51e11b2057c0af0e9e117459a43518c521e62057c35101b20fec69188b3015e2a921a8ca39185a1d3c22e876f0666342c7e283511ad600943a78fc514d611743b785070a1229a43148bc31abe48d40978c410a9e299a6b5c67f01b229d431e8817107a25d45104d0b8e9e3f1470f4c2d985a375c54f4c7583aa0062616ca6f07f70f7c1f0801910b6117428083fb2095240e13d8ac288bb30b431e85770afa160c0128a9b1516283422e8a3f066e272c06c8aa488bb15dc6168583141a15f45458025153629ec22e83c70f0a312c481863d134a258c4f08a2700960cec11d8b51137e212c427868b173a209c46a824b050a0932616c45d07ca0f8c00c874f10b62cc2586c3350676280a55fca1d145228944e58a0093e329f451d8a79139628224b9caad152628545238a2f0682272a46ac5c911a9197650780dd1519117669185770afa160c3a7802515362a2c506865d04f61b243b6833308ba18f44e58a3f12e3411c534445d88ba25c232ec577154a1974728497190b63942481ce6115491fce2be87728f6f17645f0464d898a3d5227bc45d199235aa13dc22d015f1dd4057911304f613dc2b98fb489ef37fc27b92490eea02bc889827b21fe30b47d68e171e3e08ec16c8fb51d8e3bac6c080bd009600a45758bd702063474605884b042e305c45089ff136227b46e48511006113de3ba80af222609ec7da84878ea215cc60c427b890e1dd405791131f5a36940988bd70b9219346f98dff09ee2afc7b38d811c2e3c7c025827b0fe621f446288db21b2306c48190e91e5909ee3ba80af222609ec6d2834b02622f5c28485c921fe2c9227bc6f113e21bf43268df30eea02bc8898da502622f5c28485c9090e30b47d684471b1a395c45288ab173a21344368881118a3d0c2cc8653110e385c27b8951091919363ba80af2226342c13dc775015e444c326827b220d19369248da50eea02bc889813117ae14242e4848721fe385c6ff8d93157e3d9c6928b0d12e1121e3ba80af22261edc88389731b4a04c45eb86110b9214246f98fb50c9a23a43788dff2492121c70b8c751b0125ce3ba87b7220e02bc88990ff12e637cc326857d0de21bf44da8e171e3e3ca4665c2d9042e30ec4508507196925ce3ba80af22261edc883861117ae3ed477587511d8e15cc0148c1901791ede3ba80af222609ee7e58fb4815f380c30680af0e0609ec3cf800919923ed213dce03015e136c6bb8d810eea09ec6f98dff0eb224345c88915164e243c5ee8b9d1f5a441c9408c590c2e3cb42ec8dd31e8e1de4924913702f62cec6658da4815f380c3068d771b0243fc3ba827b1be637fc3ac8915164e24345c8890f17ba3eb436086bf1f6a118c23380af220e3ea462c86170f161bc437e8f2d12e627c46e987b72492206c8068b3b18ba3692057cd81004a1d4c0578da50aea31c2701cd771b021d6448a8b2721fe3b540128e031f4602bc37887030e3a369454f86bf0aaa0eac2ba84631abd3b563ba8dff0eb2245459390ff220e3b9c3ba827b1be637fc3ac8c0518de441c7d490ff122a2c9c727890d172230b476a8f349f471dd413d8df30eb2245c4648757004a2f5c2e1865309ea3fe276ac27b1be61d6476a890c9aef1dd413d8df31bfe1d6448a8b27122e23244868b91180a35dc3788ff51fe2441c7f98c6f1f453fce3ba827b1be637fc3ac8915164e24345c88d771fe2441c48b88c90de23fd487f8e4f0ff2243c5ee8c2d0c2e3cd42ec81c90ef205ec70b8f1f18d13fc613d8dff1be61dd43ac8915164e245c4648d770de23fd437e890d15ea243c5ee8fad004a2f5c7da87531c0618343098fc3226e3d1c7f984310e361e7c1e3833f047e38a2701c27b1be600943ac8fb51c06245c46487570ca613d47f88ff30e363fe6365872c9feb37cc87f87751dce119c27b91070d7e009426d8e030ca535de87f877504f637cc6ff8759122a2c9c72789171192243c5ee8c2d157e1be47d49107004a2f5c2e187791fea35dc03f860f1fc53fd655f8759122a2c9c8744d77957e1dd413d8df31bfe1d644878bdd1f52441c0128bd70b861de437c90ff122a2c9c7278917119230b47fa8d770ca93fd63ba827b1be637fc7d491071f5a1d640128bd71f6a1d4c4878bdd0c1a184c7e18f2d1e8e44da7d4cabf0df227b43ac890d17222454593890f11ca2f7487f8c2d1f5a3b9c8878ccf11a234944ae8d5b055a11947cf87b71e8e3ea27f9c75300121e727f8d1090aaa3ed213dc27b1bfd3fa637c8d2512ba3e7c468427b8eea3c7c3ad8915104e385c13d8d810eae012c3658fe905923ad27f4c75b122a2c9c87f8cbd0e5d37462e78dd09fbf)) (q (ReplayFast.packedGroup 6 0x1f146ff87fd0859108629c802517ba0e343bc81ef1552374c4b3827f1c4612e435c8c1705b6228419c8d771f7107be012827f17ba0e343bc8e230a7226ac3ba88d906720e345ee8b8512d626b43bc85cf0a4e12e435c8857182e0b6c5ac830305161f343e488350fca11f4450867d103207bc165843914fe1d6c48a88810b2a36047db804b084239aa2cac8571d7e1b54419447d8b2639a40f592088843108423e4539804a1a745ee827f0a722abc554827b0e2a0e343bc892b0b7a215c16d8975135e0f1c6d982510dd21d043a38595165a00247748b57a3f2433a4d7c0250f361e7c3a184e91dd20ce486749758dd61b9c12887411a6a0d82419ce6b06c914e6012827f0d722f741c682db0ef21bf45c284b91c46173c4b587c912d626b460b83391c2a3e346d742a78e9e02bc537871500d2165213fc2a7040e2f7413d885704fe0e343bc85bd0a71206614590a919e516562ca87988a731d3c0578c490e2a1e6c1e381c11b66094437581ff09d23fbc59e427f8a7209fc5ee838d10322acc3f88a98903314e45ee8775015e2d5a2cac79b078e07046d9863904a213a43754539804a0a9e13f8066840f09fc7f98bdd19da0e3413f8207054e02bc3ba88d90ae63212160cc4b11410a9e5ee87751e3e32ea103cc17071a0b6c13f82a700ce412c1998303019e2d641048b77257602bc01286b910ae2f743ba8779051616f425c88d91b861f343d885530a9a207c40186a90a0e1d2c07888a1058233cc103825106c20d940d180ad02a62e144d6923e854f14e413fc9af13a615f460b827f054e29bc364877306662d64155c20905550a9e13f8c171066288213fc9d3135e15f435c8857182e0e3416d89951c062d641818209019e3d8413f897505562aac4ff89b116860f341538db2855715f43648b951d4d0a9e60b89951c060c0c0568171041a033c1048b7700621eac25388310dee3ddc15382ab06523434499878f0b2a228433e8e8f132a2a7c616845a84ff305c1c682db1c060c0c5ac8b770d72215c500898d14522d0c1e680d113fe36cc13f81eb1cd61e8c40c86fb0439380e17b8b0d1ddd371e1e68eba969701f40a949af826226ba590c33701c527b61a78b4a935f305c5ee89af13da2a345558a6b1c062c846e38a0e96431b245904e038eea2d5e46c8cec93db26bc60b82db13da299c54886c90db62a3c5908bdb1416308419b890116b22a4c56ec2091b7527b65ee838d0fe126be1c682db0cfe228470889af151a3b7460b8c0d042e2d5c18349af97ba33b42848857182e0e343ba82db05ee0d6446c859306c60f1c88d8e771c0632cc1a08a0a8d73275435c89dd135e27d460b8add16b2272410b89ed0d923b1c4f04add9d5227f44e9899515b93aa681c8add938a0d044e449af982e0e3416d8add019e26ba56ec38d17ba2b744f28b8513d21ae44ee8ea913c12b7635c89dd17ba0e343bc85bd0efe10e419c8adc9d533dbc7a84add8eb624544408f168d732f7467685270b92279435c813113e920ce19a89748d73305c1c682db0d7214ac4d746b990660b6c1c685c90eae279460b8b9d11423aa406b830704121a844f681f115ba1ae2754c2db114201dc03a805310ae3aa4400883102a614b49044ea985b6228402a8c17071a20746798339196533ce3508f7490671724679807700ea014c42b8c17071a0b6c1a183cd060636cc89980d70a56054c4508803106614b203dc341071a3e440b782f71d523c4c4048efd19d201ec01e8341122e1fe40e681289dfb192c0028b85004a26a220cc4191df9403e0258ea509661332806c5cf17c13fee038806d0c113fd60b283829fe700940334ff185e60e0a7f4c52702613f7e0338a3506862b3a7d6c067159d3ea619e8a349a8b02346a2835f0b71248617d89209f4f1d2c5918d069f470e2c7db4f67820a0cb27b2c10d01993d0e5ee8d5c9e6b3a2431c85b285cf0b9c40b4adb8e920b5c56d4f2d8f621f2440187ab082e32fa65dccbb0ef22b4248ec08d0326063c48e849f01993ca60bc817b025535fe075854e97e3008c34c8dfe973f1bdc7f44b1d811a05942dc91c916392d86077854c8f530bcc3a642a185421bec37e87a8969b088c0394b0988aa3882033c067154d21be07b8bf08d5704bc575406794ee3bac0334521973e3a92033cb4d00ce0bdc43782d91612286c51a833b157a04c429082091b761aaa033ca77169a2a644378a4d02620f9c1a587511512411c56280670cfe18f41cd880c969b14542b98b4d16c2153c05e8c431b3d2d865a6845708aa15cc3a8913d0ed52d3628a85730ea22d845a690830ad606fc6f08d50969b2d845a68a771a3315cc24380bc969b13145a68d7896c32d8422dc5150ae61d44841856b037e116a5b0cb610ae63d8c05e486f9a3221bc5538b61890e29da437caa7146a293468c8d7f0d922b1410b857d15121d443b7833316c2286c05e804b087208ec4374b619a321d445b04d19954e3ca4526813107ce3c7c51a87511d4e2b1404f82170cfe34645c04f29954e23a453b4f1f8aee2a9a76ac0eb0a99395e59288da9ca3075448d4e178372007a706c2eb1c1a266a701c34f03ba103c20590dd052e01cc0c785569bff1ba437684eb094137ce044831a8c9b14542b98d790c9a153a6ebc57d1831147e2bb851f0ea23ae42b5862b251d371e1c681e09b4b) (ReplayFast.packedGroup 6 0x1b54141802d17ba0e343bc84b905161ae43e281ef05b60bdc16088a1000a39d443f40b997ba0e343bc84b905060a2c01686b90f9209fc4dc82db103211f405c88a082eb09fc42b8c17071a1dd416d82f706b205b42ec81751b862ae41b1833303ba0f1c1e14007982e2f741c68779000e0ce46e14007800e274a05cc28317ba0a2c1c6877909721ae401687cd106a1f2440e87b11006215c16d821d0de23edc05c815300fa068c331400785ee192c23d8e2d000d01ee03d81ef256101ee141827f0d720e3416d829f00f6137450b8209042e2b0460b8c9306820c0c0678f911b9214ac37b84a88a572a544dc802d006227fc5578fcd1545137603d827f146112a66078ac680f7192c60b8bdd071a1de423d83391b86001e16d86b9050600b45ee838d0ef212e440c88a10a0e0a2c3e688350c96215c60b83030a5622ec2548593000e268403d8fb688f70a0c5ee828b071a1de425c802d0d72215c60b82db247a0f341a191330606370c7dc89750a5618b214fc64b050600b435c8c1717ba0e3416d829f0ef212e4145847b247a0f341a18dc30eb63ee46028f1488f709fc23d8989095207c450744a985062f74145838d0ef212e401686b908fa232a23dc38d05b627bc254429f84fe285c518827f050607c455786b9182e0e3416d83411b923e443f08a85096e012c25984ad053e119c30c870f09ba21ec23d429f84fe0a0c0f88c1705b60e3455786b9068237247c887e10dee084c01689b9041a27fc3d5883110ae3edc0a687a311261e9c542804b096e192c74e89cf106636cc14f824d1052220c80747e1937200b44ff803089530a0c5ee828b071a1de425c802d0d72305c16d83451b921d6c45d83cd0951030e061856e8c5b164c45d4283982e0b6c1c68307005632cc35c885717ba1de425c817d0c5a1a7414187e10f623ee440187e712560d1445086d506c20d940d180ad11da054a495c6b917ba0e343bc84b9182e0b6c183802b0c5a1a740be87e11f720a0c0f7827f10ae24ac567497590ae0b6c495c8a1079a1b546d947e1982e0e34659833904fe0b6c42b8ebb03de0f345674283982e0b6c1c6830717ba1de40be8cb30d72215c29580b10fc20a0c75d83650346164c0a988010fca2c823f0c0b10a5605f425c802b0f621f9c590462d982e0b6c1c6830717ba1de40be802b196618b429580b116422f741c68779097207bc35c885705b61f843f387fd0f621bf41418ebb158a0d941e8859302a518b660b82db071a0c1c5ee877902fa12e40158cb304fe1ae4450862d068a03444dc8fd1158118b616d827b0d9a305c1c68307196609fc17b862d23be2b02476c7f101c518b65ee838d0ef205f425c802b0d72215c16d86fd1f421ec43e688030fce20d46c08fb70b9218b243fc64b11751e5e34892d88c5b2f746ae838d0ef2215c16d852b01ae22840a981a31b6644cc5a5852c88fb2f741c687790b9e12e435c885705b611f431646639eee36ca316c81911410b0635c8bdd071a1de42e7887f11e907be01286b9182e2f741c682db0ef212e431682c10df2198c4598b7716b20c0c6e188f500be23c40f7879711da26a43f889a091db0b6c43f8a8d0a56035c79888a08f2f1be425c80070f2e21fc2958a8c83df07bc31682c10cc622cc29e807a91670bdc716407b97ba149c37c838d0de21de42de84b90c961ae460b82db16ee2d641818dc31176033c47a8ebf0a9a20742bf887f000e00ec4c4807b043921fe25c86b910ae0e3416d859508fa2282331cbdd0c5a0e343bc85bd03de009413f8c1705b623b43318333066e285c0ee84a31cc6216a331c303019e3d44551462d8cc62f741c687790972009435c885705b6255c4cc8a6b114219f443f859514e21ba4128862d24860d82316c2db071a215c0f78bdd0cc609fc539887f0d721de425c89571332009453588a10b2a29c44ba87751caa16f4316862f24023ba40788b568b2b1a3c37c859490ff1c544808a708cc72f741c687790b7a07bc01288570eea0b6c72a8a6b0b2629a41b186290ae22f141e38b890cea22cc28081b1248914f629e80f0885b1c7442d842d0e36006435986630d6d20ce4dc897715cd1e6613f8c17155e28a491e8aaa8a731e7c0048bf50a020b4c1fe905d0ced10863cd879907be216a160c2c104f607bc13f88570e2a10847ed8f0c88430f1c1ef8db310b609447fb8798858309fc60b838d05ee0b041048cb3084214e2408c691160914e619c8ac6858307bc16083e107be006442d8bf50a021c6c16983fd0cee19e482e853924f61ada29cd1d12342109c27942c183de1dd416081f724721e7c38d887f0a72198c21686b28cc707546a180250e4e1c9468786770cf215046a745398d6e10b63a0879c858307bc3c28c17071a0b6c314862d10b61c7488482d10cbe198c333840f06660c0c067842d0d6e154c33e82c0885b009442b838d05b63ba44ba8aa088431a4438a8af2859713a477486b683df14e4012827f0d72305c5ee838d0eea0b6c3bc84b90b7a236471181ef12ce2aa46e982cb11ea1be43f2881d0f8a0ce45ac83031202149c28390cf016210e40718a7d193224544408811001e254410e42cb97ba00940f78aa91ba609fc1c687791c4614e44d5877511b22ab421083390d22259c5ee838d0ef212e435c8857182e0b6c5ac830305960a2c058845708aa)))) (q (q (q (ReplayFast.packedGroup 6 0x886029803b0f8d03260298ae8804f1d441b980271a92267411090d30afa33647a6874f0e864a541118f3b0b661834064422383061d0c0b489e3173602fa110c0270ea20dcc2be8d49133a1d04110929502d2115c6dd8b9712460a0a110c75106e635244ce87411e76451404ecd4d0dcd009e01387411b3e0274013874125b20a54038802911cd027604e80270ea20dcc3a787430e8241bc110802921a6115c039860502ba055c2a68767057211cc1f88de684431d0c3a090250d610276013875106e61d143a187410f2e027483780fb129a3cd424b8073044203e4112852b02b6191c27042218ea20dcc01387430e820274837894d1e6a125c3cb80730e9e08a47ae901d02ba37d41da409d804e1e5c3a78745044e0a44111829915fe3fd47ae40278ea20dcc3a787450e861d044d589ad0e2e11c404e82211e6a476c3768c810c7a1eec1498051000a009c18f9003125e0222110c9ab135a353438180d90e9e019c3a887450e861b8c1108163070a0e0c1e381c1070e16d42de902f154908864d589ad0dc63cec24f8717013a01c428287190ea20dcc3a787430c7a0e942a780050ea20dcc3a287410112088487e43a58e9e1d143b187670e6e0a5414b8319000902764d589ad1a9a1c0c06c875106e61d3c033874520de451424b8f3b0dc61dfc03983a51f3a027451f49ad93561d043738741135626b4872875106e61d0c7ca8f3b133e1d8c39649ad8e821b9c3748f95233926ae3a880d923e11dfe79d877e934b1d04358845708aa0a0c359857d0e9e1d443a287431d1626ac82e89e30a9a3e740c489a493571d3c3a28299052a30e41be83d91f150a0e3a887430e8237fc374899d1a9a0a0c5cd8cdc93531b244e349a58c46192433a49a18d924a742c1805105de26624cec5e106e526663a88a6893230e6c29241338de22b0c54b813317961a9a064c27b019126363d284bf17e10b563998d7d05a92626597867092eb41747a8492b83763762488c2e114bd23be5678a5f158219fc73848ed9722380453b48cf80de37fa269ccc909a5232e785856a8503014c01d885705c22bb469c83cd1bf614a465584db1c9a020405a80b3106a22845a1836705023c0245dc1fb01d21a4c1154885804a0d241cd82eb179a0f744428de703a2008400f80e9063522161cd8b3890ff00ec1588c6f1b5521ee011905690530d841b3817303411f86313862b0031134e0fb8018808306745e8403f919e2f2201eccb70fe100ee4d287e10ea200fc020803d0cfa1a1c33f89b5136200ec36287030d922edc23990471d8e1ac435991a112461baa01ece4f0077238c42987bd0fc200fc01d803d09a626444c688290496082419682e10c7a37e44cc4829934a1f84622898906762632269c8e310a6134c19a898c8fc31f844dc463b8c7631ca40cc7530e2a206240ecd590f362e642aa4819965a00243cd46a58ea60e6c1758fc30d4a15523f0c7e1067a26323f0c98d007e00ec020875f122a209c4408b27049a1b1416487030e66267427a847e8d733f0436146638d224b4439685011dd21b9a316c0530b861de42cc859b051a12b40b98fb88b2b1d1c34a86931afd14b61718e0486b7166c1ad878c8a5702340ad80cc89bb09cc135815f02aa1254039447d88fa2d6c06c8ac109531dec3be8bb1097e360a23ec0d9150a1df406c8be3152a111c33f8b5b14920e8452f8c6d05b60f9c28488171462233448843e781b22aba04ec63d15da24c413f8aa48137176c720409997622fe204bc003178d01e62f98f8280ef3f146ce871b1a1501d60018bb280af0564039405380a6272202ac5bd19b640ba029c05313ea1d6402989f5067a2454413847c80a70f9c4ea809b00a627344ec80551e2e278421c8eeb1a3227144ee813101ba279463580970f9d015602989cd110a1ef404e8099066a3ad2029c07500ee015403c805300ae27544ec84dd06d212a417589e11f962744622848713fa271461b89dc89bb411c3a889e0895327544f0875109523062267c06904f512a61a5877511d2121c6d289e913ba04c48b389e50a1232a223ec09d01323ad223dc7590b7e142464a43e781b227e21e1c2930bf50c5624886ea8583186454d429f95a245ec18a4283a42e18942da41ef80060d0c5d941759e7e08d461784d908d105be2678654827f07543368d4d0e6503561a4911e80f709ac1c140079a2e2432001c38d05b60bdc60b88570d7207bc141802d000e270451a8fdf000a083418180cf00f6000c0b78e3502e2035450d8a9906c648240ee857f05523d845448051156604fc08189ff128608ec1e587ab109e241c4188b270a5a1b0a001c07b182e0e3416d81ef000e09fc5678a35247a0a0c1068ed305ee00144e0802d0d722e7400181750f9239a445085951f7105d62c78fdf0606033c25b85cd096605d454c83e70a5d05d67ef8a35151201445bf8a1b03ba15fc09f810316c6250a001cc1703de001c13f8acf146a48f4562828304122acc00186f70f2e2b2a001c1ef000e305c13f8acf146a2acc1c682db1fbe0c0c06782831da60bdc00289c10d72000c54c8f610ae22a9a001c02d0f9a23bc3e2820d1cea035c4508003006101ee0f78a77000f001c13f807b14e502e62bc8aa280f709fc00389b900f60a0c01686b910ae2f741c68779051612e40ba83cd1b6607ac05c82171f72) (ReplayFast.packedGroup 6 0x70428b85c503e2058c0e084e1037a145c014845505e62e6c06645c582c6070464685170a8e07c60f8856181221ac446f8693024514b604681650b71113637c86f70445081e2d0859d129a171414841019c5a49dc5184095844a3e62019c999012a00cc08d875101b22a941038027190a2a6c2268141020228fa226c963089a2a2a080c0950066046c3a887431e3a331c3648a27196a2a7a04ac033069e1d4406c8aa50e9e019c1038027190a2a6c71587430e8224c469c878d1a4a1e2431e83c715421c0c04a838721021de4373891f09063e5425e84bf10da1cb42cc87630a92308204ac7450e821ba4135809506fe102c6f381d10dce25f403940338ea21d3c0338207004e38ac0198a3f069604044988d390f1a18f41e3839b202a2ffa080cbdd02021d440198a3f06960364552874f00ce081c0138c851c561d143a085870ac226a43bc8fb5070e0c645138ca71ada14b2080c751006628fc1a580d9154a1d3c0338207004e321471587450e821dcc51386c9047614b472c87030ef20e1c08086e880671d3c0338751004e2a6c1038a9d01b22a9436d863d141a0cdc16c82f7190a258c71587430e8229ec45f8d250f122a8438192bd204224bc1148a271b76012c71d8a9f0066085c5fe8a8b1a5a208a497c74f00ce1d440138a9b040e2a7406c8aa50db618f47158963190a283453d88bf0f121c0c3a08d2515421ba41289021257a37341588c3f0c0a0cdc16c82f70ec61cbc1148a27059236ec11d804b049a38ec54f88231142085c3ef894c917f0cdc16c8933126224dc6868bdd1192262c2308779125e0f4c6e7823f1a2121fe65a884a90c3231c43f46638dfa2762177c7970c090a963d58802840f266410382a51d2217ea152c77b040f1d4401382a50cc62a9451f82d9040e172454d42078ea227d402882ef040e198c506823b0ea2009c610874f00ce037453d88bf17ce14c410488a51b762d4c4ca42c1847630841608963153629ec51f8a0d0b92186c16c80dd009600d42988105135a2292152c2a50e9e081c02882ef0cc6009c3a88c2112c62a6c53d8a0d154a289c2e4833b009608ec4309287134208241258823181a2e742978f0708722692430c5c913321d44013820718421d3c0338861116a24cc2cd878f028e0f1c1e68aef0c790a963318751154a1d443a78067004e0b0402882ef1536289c30d82a493fb2d4c57a8b1a934326643a88027040e30846dd8df9153e22dc94442a584761d4453d8a0d00960cec0138a9b12c626641a582070e9e019c4d087030e224a1c1528925104a27e6125824d13d30a144e242a58ea2009c54d85c914f630843a287410ef20e1c37382a5234226969688a9e934317244cc82070e9e019c3a28861124a24cc3bc878b15da0e1c1e3863d23b203f457748618476012c19d884d104a3424125824d1b460a1446a47f382f2036c43042ef85de2662331c2070ea22a2a177c58305dd19263bf822288bf1bec11142ab8a56088a103c57d08be19244d086490ea228fc3a8874f08be036455282ab144e1b243f9833300ce0b6458a884b109e081c593863d0cc62652155c7510e9e019c1e6863d0cc60aac4718995944e362455042ab8f7a1d4453d899508be1b243f983330ea22834513804b04760aac12546638c92117c36480270cc636ec49189a48c93117c2be87430e82264c4d4445f8ea229ec4f4874513320d2c3248319194e08244fa823b08be03643a88741153e2a94506867f00960cec125882116a61bc43608d6d154119262be87431326009c3a78751211a0eb403c835103aa100c597864893eb1d4451349e98ea227a44ca8a6893d327a482e827d0afa1d4454f8a3f141a0cdc33f87510e9e019c4ec8a2693d315f43a887430a9210e454f8a69147e26545068a270476085c46b8b809067334c64e40d1842e305c37d8305052203443cb452d84761e244998d0d1a121b046d186c50e76258c53d8a0d067634444c586bd07a60414483403b807614b2029c053106527960298fb893c300ec0298f2c890300ec029848093bf00ec0298f7293bb014c5cf40158076014c00a42a180a60a824ecc03b1995275e01d8c3a93ab014c01d8ec8889b00ec029844c8db3014c36c403180a600ec01849078076014c48341f38076014c0f948d58076014c46a45638076014c2b144498076014c22445df80a6177a022c0530089006e01d80530035086e029821a91eb014c47a49d180a63b2a00bc03b002d0ba601d82e8939f014c01d8e7a939b014c7e449c980a600ec8dd49c580762d7a3edc05300761f6a4e0c05300762eea4dcc053007633024dac053234526c6029803b1e5526be01d80531cd51c2e01d80530e1526b601d80531cb526ae0299074933b014c83949838076014c71c494d807639a2497c03b1fc5241601d805313bd1f560298f9e8fa300ec77c47cd807639d23e5c05300763c4a3e4c053007624123e3c03b00a6275a3e2c03b00a639223d9c03b1305091e01d8053048d1ec601d8de88f5b00ec0298e4c802300ec00847ab80761eb23d3c03b0f4d1e8e01d80531d291e5e01d87aa8eff00ec3d147678076014c57246058076014c3ea452b80a600ec3e843f18076014c3d943a58076014c3e540818076014c040437380a61ec215cc0530f99017e029805e8523014c3e4428380a62c02111c0530f89)) (q (ReplayFast.packedGroup 6 0xb645f3891d0a1208247b48dbb0d0e2b22176caa51f9629d213fc2ed1645042e13f86a50f0a042a352ca6904fe03fc55080330c1a019c62580250d4a324431e86871256411c51f8e1f1f7524ae07f827a84ff03fc534803304fe146e823827a84ff28fc53480330c1a146c7158fc30c7a09fc46d884b05b640e407f8aa1144e380c343823b162a249e1e3879f0e061b0228dc02500ce183407f8aa10a2e289c002863d0e0a08ec3788a9f147e0b6419a8d11078e00cc032851b17420bcc2abc4551b3d146e3a4855681ff29a43068afd01fe019a085c10b1c5503fe28d863d0f0a38ac53480330c1a03fc5b680048a371e1471580330c1a146c0984819905e1d9a406c0d701be19223ccc2c90e5d1a960198de28aaf1a4c0b290b08a37009c28b901d1b4e353413588490a361bac7fa8f95253d0d0e2358cfe85430d0c15043e78e8e1532122c24503fa1c643744307857220ea150c217175d06de0d781b70285093e1a580af00662f347e186a51256355201aca9b01a229ac01a80d910322f5a068ca6b05420344554803515560c1c546824f148223a41a58c2114fa19fc406424f849e18f43ab83e715620e344cc43078eae0f9c558824f0c7a03445548067145200d455580331bae29041c68996854300d40688aa914d600cc1508dd71aa6093c75e42a185422ac4535824f0c7a28a401a8aab1482085c3cc82db10960c1c4218b190aae283c1a0824f0c7a019c7468a288aaf00d455580331cce2a3477d8a7c860f0a84558824f0c7a0b6c51480351556085c535838701a22aa45ac830706660d040678557141d0a8653580d118fa2aa2127c2a1070e249c520824f156226660338a29006a2aac4cbc21705b20cd41808c170dfa275a150c92714d60a8401a892f132e26641ec8fd2932f29ac0688aa9054235341ed81d5132e10324ccc0350542249c535892f01a22aa44be89978592249c5208a29066a0b640688aa9006a2aac10b867f047609244118c0d1cfe22845c08a8d0a0e10e42be8eaa92fb1ccc28085031ca20062497c07105a609ac5f89122924f00d40688aa914d60c4e175803306960e6c6fc91c11bae0c4a150c24f006a2f5a127c0d11fd62aa2068c91d151a29ac0688a41090e2a6a068c033123a2a3453e8a291cce283c025803515561d5c1f38ab112ce085c1a080d1104a2104125824f12ca0a82068c91d151a00cc7338a0f14520d0401a8aab042e29f4025875707ce2ac44b389250dfa374c37d828310723d3c4118c0d12b2034435384391a322a6a068c3410e761a14068491d81b22a6c5358ab10a4e00d47758ea11d7a0e6c092827a8ee73fbc3b98d788cbb416c3c546599246196201ac03514d50316295844c806b00cc01a9047148100d632e82f7006a02bc019891d1cce2a6c63385731d8e031405e491d806a02bc3648b071f96461c6df465d8eae0f9a01ac6c90eae00d47638a9a806b2abc019865d208e00d232ec033256d00d654d8aaf006a18f400280a18d922f6a01acaaf009229f450780331452012c52083410cba019c0508577175608ec16c8209006a040c2b4860d123902865578aa917da23645588a7d151a28a4520833505b208ec0338a0f0cba2eac02580351e4e082454d8103072a012448e860d0142118c6dd8aad0e0a1a1c4cb8b7509f21f1a48ecd371b762ab2202c4051a0d23fe32082f291cf0bac6cc48df8126023c31c48a9a25e2a82437c33b16291dce5788aea8ec713147b1845a8ea3176432a474f80660bac1398ba08ac3158424640c5984e2bac56980c48dbf03c42a845c5811215322d8c0f710de426407845a788aa0bca2b0c8890ecd13866fb88e717521412257c033080f15f475343eb8d221b9a1e2c0f91886425c03942b38e8e22a4078420581ea06520f8c19d169104ee5528571157504d610983931c2900a67fe856c804f009c28b80290bd64b8c74440298052009c28b849f0d2e335c7444029805244ec01380230052058c047851707b607c447f87450276323415985eb026a06c42b791f0826b0f6c0b1813b191a17a417a820509c104be09a812f0a9d04ee0f883db1f62009c01181630a2e06d41f58e891a8a124c2a88549078a420417a806d051e40cc09d840687d706d41ed816320de17a417a8205851e246a0f8c3db004e058c28b849f1d124164837826b05e9048e5678ddd1589009e0138163024613841358c8d004a0bcc7d583db17ca07c43a086e90e0617ac1c383c70b7a009453a902f14ed07c60b1812305e613847d583db004a07c4013826b17ca0a5c28b85bb0e9a1b7c25741f182c6048c27082f31f560f6c1f58a688247009c1798517038206fc2d385c51d11009e17981630122145c09181c1070a249c10281f1004e1d320f8c51705e6024409181c102c60e1449382050e9a009431a87548053058c28b81f10052158417985b11f560e143a0906f09c23a240df85c5124e07e496c45c582c60dfc7d58497076a2474039456188aa1a4c0f88e36878b008c047851720de09dc74485511fc2124c83f818f21020f120f8c163011e145c013806503e241bc2708e89038215842a885b10926127c0398277031e3f822d8c0651c42249a2b0c51708aa388486941f1804e058c28b81f108aa0bcc710915b1f5507c628b802700ca058c0f88fab0e920bac2d841f18a2e070436485608053) (ReplayFast.packedGroup 6 0x300437d871112ae0aaa0efc26f03be0b0413d41df842a0544019876b1aa61c9453481b183be0244315867903620b3c8b741df8032189c0ef426f811e09bc6a6827a84df08540a8803304de0d2c60c82d10e660c9633785031af509be0478093042a05440198d5314d215dc1378d07064a183475c83fb0ad10c960a880af042a019c019832521d63802192c527026200d42e48509042a00cc498889f0b3643ac1d8863c84df023c0498023022611b42b5826f04f50c8e01a85c90a12149c2ad884d183e14c42978a9f06461a7c37e80d301b62244171844885fb064433d42c18dd23c6c3994237803214043138760842b054401982fd13da08545868e03143908567f480350b9214241608237124a156c4268325042a19fc64d8a12842b17242848287148a28ec5018a1d0d0a085478343258b92142442682870ab6224413282d905c628ec5018a1d169e085610a88d4846f0b040a88fe9046e0d6401a85c90a1202bc03387f1051a0c941ae894f148a28ec5018a1d0df6012c3f989cc86bb09ec3668d5d06ba0b644488817102a1cfc49988cd114a2c9c4298cab088a30cc3e48d1a86bb25bc13289e5096e496a192cfe9006a1fc414682c104f61b349388d5d0cfe1a2c4b78a81142628b44f288d5096e12cc2904237806a1724284863d1c3e0c946768779129e291451d8a03143a0e441c786fb088e012c15c925b046e20ec35088231e9d0c9670f863d02a202bc03389251912343444886bb1d3d0bf60a88a390582149c0578067026229bc01a867f0a12172431b877914ca249422382fc85ab00cc74042c182a200cc16085771d4d0b06364803302a21db41998ea70b06149c7f480af00ce28fc53d8a27141a0b6411d82c117ce2b7472c42c38482090c1619078854f1eac3f3428f8d2237041398dfd25c10a1e017802b0a69093e24187a4834700cc1928c831679054600b81510a4e00cc0d1824f045e1b2458f424f84f6068c00b81510066312438a879b03822cf462484e309d200cc38a879b0dce1bac5978699051e414412782d48347005c01981a318921c54136cb2d0aaa4b043cd41a3834609ea0fdc9c50499068e00b8151188a00cc8238d4b09ee18f401280350a12068c33e803305c2288440a823b164e34cc4df41a38d920544019904708e5054600b815103463f2c51c41a3802e068c0a88eeb1c0609b42938069004a00d428485d30eae0b6427b87b90c7a0e344ed8abf13e225cc06f80d70d0e466c3d7925b107a119425b87ca8347068c0a88017004a149c3ba822f09ee15ec1ff41a3802e05440d1828705b207ea143c0330cfa43fc38a881c83f7005c01280350a1209b42e98891102e216445284f70c7a09ec0fd8d8d054d07ee13d806914c9068e0a88017004a00d4284826d0ba6291427b8e1f175905460a88017004a00d4284826d0ba62a7c51f8e3b05b2205c4528d8d14f505460a880170d923b7c5344151947e283400b8025006a142413685d314d2380c4e5863d1aaa0b647b4868713e5005e29380170262247200bc1a3126e2324499884d1262142400b826d0ba614bc36485d300ce2f743088509113e16642568779051a166c0b9869d005e10e4111862d1b1e1ac43fe861d03f61a4c44880a906ba054465689de834709b403386110a12163c00b85270ba600cc0d1852f08724b448f790470c660d3c692828687d702b40b881508347019c30885090ba62294426886d124a1de4146859b02e6166425684830f1a1e2415881a30e061b3c26a83eb0861005e7f4803504da019c30885090ba6005c4998931109a2f7444f827b0ef216642cd84ad0d9a05cc14689991b1a256c15c867f10ca224473882d9072d005e13680670c2214242e9878d0f1234e41e387030c7a005c452884d10da24942cc859b114609ea00bc06704da184469c863d0f121c0c3c683c70a12174c4d08017116a24942cc859b11471de42418147070e339a00bc26d0ba6019c308878913421b346e682b10a12005c5409019174a14bc3b3843b1112228c2468599113a1bfc494828d0ef1005e6e68611056214246c6895b0cfe2e9400b49a1a5063634887499992de27921d8c93117ba1de4499835d0761005e00b8604908f03744ef46378cfe0e4c51082d9066a085c45089d684db29b4787826c8c6700cc772426d94da09b45218527142229fc4b58033208e2ad431b8131145600d4648867f0096142462d8ba7114a22ac104820f0df622046fc84cd12a218f4174889284db09b42938131006909b650880dd0a121f3c13688a5115e1b2442382d9165218cc40b426d942209b453f487f8c2230a469c4445888a288a3e1c0d901a11a960af837e861b24c444f8933109a172c29881710b350bb654b88d91b19034618680d10af62a92068c30d01a215dc55240d190fe04c43528ac3150e21fc54b8a3314321f0c5258bcb05da2b440688a7511b20d2c6c688ab1632311c7e78209179e2982495c34f00661dba186ca3310fe2a5c176813101a214243528ac30cfe24ac5688bcb0476266452589bd066a0c324ccc03318a124ae50c8a75150e21fc54b86a5158600cc60c8a330f86292a43fc6a5154a21fc3b98a750ec6346227dcbc10a5613ea43fc0331cce29d23b8c2d910fe2c52352caa50d921dc45438a3305da00cc3648bb7143229d45b68ec7149608ec54b813111b2))) (q (q (ReplayFast.packedGroup 6 0x2c9c5c88a57225e1afc54d8467088a35cc3c581ab055a1f6a1efc1fb0e0600d45578129148235a438a86911a9a2ac455981d50a421d6c6b9890f0c1a2f740018a5707b61ca433b85bd0ef20e1c20680470e4e0b4c21986b283f704a452081fb18fa2ac41ef83e107ee2ab43488473121e000c52b804716d21b9c491805706fe0bcc56f86b687ef11cc0fd83df145231f455881291482243c48a8003164e295c6c48ab30f3e3c34884866703c50f8663e8ab104f604a45208c7d156207ec5558473121e000c52b8915104e0f7c2908b6904e225f41648a29042e3efa1efcc7d156204a452083df0a06420452b8003121e11ca1efc38718fa2ac42908035155e1ccc20182d117c216f433b87e115350ade09484ac80af09c413584dd0032124481f8056846700d47768aae83f700d4557812914820ce40948a41006a2abc0fd8ab104661404123807514ad08ce119873283f70adc0fd8ab3006a2abc3be83c717620fdc2fc86770c1a2fea15bc77d0a062ec2123c3d90a4507ee11983e107be07ea119c233056e04a45208035155e14043958a2900323e6c1ed8ab103de295a119c233056e216c30683c715661e345c98472846728a416983fd07f200d45578129148219e433b85b720ba2ac45468233048e39ca119c3c707ba295c16c800310962c52094c521006a2abc0948ab3145208ec3ad8915121a2c9c57a82330b0618a454d45838f3e48e4381912f155908ce1e383dd1c52295a0d4c5010a06006484681f707be0b448fe41298a4200d45578b7d02521c0c5768a57073600d4557878b078e14843ad8915164e28a42c181a903aa283c1a4840a835300d455785210eb6245444081290e061e2c1e987890352192c1198a7c8b0735342d3423380963d243ed41298a4200d4557864b0eb62454486891711021fe42c1859b01aa283c119873309ea29f4514804b08fe118c4be81e3038a19bc33381290206159c54d45a79b122ab22cdd08d0a061cca2c1c59b0b062a6a2cdc05105a20b4c01a8aaf0a421d6c486864b0a02140c00c908d00e6075479c823302aa0f6c5ff458385a21f8453e8a29059200d455785210eb624544138761141e08ec120432f8df60a0a0d4c035155e14843ad890d15ea0f543c681a90a420cbc11d8a288af725b43ad423394ae2bd45c88035155e08cc17085288ad31d7448b87f91e521eda2adc0f117d60f8a29ac1dd0afe01446a34521806a2abc19e8a2889ab19fc03589d4895b00d45578339148111ce01a8759155d11161678ab288670bdc1144431820e14aa1ffc17b139909be3458796848f259c01a8aaf156628a44868b9115ea0b642948eed121e2f746ae8915164e000c5ce8527026a08ec6c484d70ece20bc137825f1de610cc12343fb98fa2ac21f4caab004a2b12178c2f1238d0f8e07885c481f7009c07d82f302ca0e147c3827100310d2e2f5834b05e62c721d8cc0503be21821aed0d901890d6e0ce899a869b169c56d42958b9a0a521a5c5eb01f50c964638925126631bc32987790f6212cc4d54253847621bc19d804b1096213c42b8827164e0d8c1b0824d21ae053412989c486472cbc91a431187ca0f8c00c871b06462cc427483110dd50c8e3a086e906230dac3be42cf8ea633246ce80190aaa4b32160ca950a12240214ac8b5117109be13785cd0b92257c141426f92ce2a342ed828284830d1c76d4233941e295c19f83cd05c2262c00a422d8e421552115c2d312350856040883a83f72fd400c41df922e23244868b911d8906c65ce8739225a14bc298841908861a2c4064151921a2bd45c8890f1d3e08cc1404125826a08ec0fd40e5807a299c8ae803d14ce2884072822f045a00cc3b78333045e29bc38a879b078e29a428a877081cb29a401e8a670a2a044c03389d30c7a288401e8a6702a20394537899707260492072c0330d9203920a8ca2104760cd40338113006629c48818d890c1a042c471856910a60d32092c3350cfe2762089c0af00ce044c2be8a21066a12bc537867f0cc5044e01e8a668223291c06e8a14814b160c495403d807a054410a80331d4e15dc4b8403d8066054410a8d53024a1d1c0ef8577014a00f408980910c56328c75c40a58e8e15ac2b48627194500f610a8151015e077c2bb803d024a1d243a38527026200d40198d530eea019c052822b0222024c0478ca31bc24a3c2b2831f0d3618341c387f1123e2e44476878d04e23e5a088c57703621404088422b8aee00cc6a980a504821dbc5db8749026202bc1888ca704560e0c03682951ff60fa479287250a020b1c088cca30032147c08841df94d200f6092803d0d3209ea01ec1250cfa08540198c190a4e054409880350b920d2c057850911d22c944988b6d0e92354c033832304de2494115803c824b149c10a8151026200d42e485090066354c3ba80af00ce04945b6834b183223a413d8323116a249449987f1070e09bc4d980cf03be14cc11588a506320b5c71d881684df01c41698f19064a0f1c6b3873283bf03f41c380af00ce2b646cd863d03b606441ad84110c1a1cac33b4125824a46f40a8412584de05440ef85030a0200640cb8a69042a05440198d5304f62cd40928527026200d4284863d14de19fc7374125842a05440578527026200d40198d5300ce249449987f104f60e1c14681250c7a2f645378bbf0722) (ReplayFast.packedGroup 6 0x15f416a85c51ebe35fa101c1c1006a0f1c0198be3048e0f6c1ee80d100ce0dd4101838721020fcc57c84910ede24b408b857d0c7e2a740d985c31c250dd6123803313761a5c24d83750dd9080e1ee81c107b6091c078803305e638843d4838304d61b943708203019a0f94326811687cb00cc733436b81e20d2c08b858119d617121a5c5731aa1080e01980ef244601cc0d984e309da080c82e8543057b3a5c31f42038066131c2a28e9722c218fa0d9cc0709fe43b2060c03305d626ec0d9839b23b22b640608ece8367070401a8bbd01a200cc1e382030e8e141c07885150e9e2b647fe8e0d0e0642ac02781b307ca019c3c58931113e26343d2848309760af407f89a70b310af62be8672840700cc17589bb1b4e43ac6b28ecf019a06f4101804f0dd609ac1b58dca809f318c02742038dca33e47fe84bf097a15420e0c033004a145c0138da703820fbc10182bd19f23ff424b90588383145c12391c3093a17a483785bb210209ac0e083830e9237ba101c0330a2e369c0138025078e23dc1f7804f040632342dc849f0b8a0d2c2be82d48697009c3b986388407009403380330a2e369c1a580d10b7a1784837884904060e1c3bc8e27123e16945c8878d021615cc1fa85648bf303642fac27b01a1171607885811da90bc634c82f08b6f376c0394309805600b418445ad8a9236a42a844898c7a297a242c489090a19222d3c2831129160e6b182908af71a4437486e71f2a432a291cc0105c20a0400587ac8a43310c356893a88e71ce43518ae28867097441440118022203a1fdc781070e433a188c78116d209ac2ff41fb83f61e6a119c7150efa0c443cd907f03f71d045a286e682530b7c3cb403594d600d45588bed07f5049636086c50d1211a201ac1291552148c55982330c2e00d4239890d172229f45d281fb1482243c5ee8dd3122e232448a8b27104e148455789671bd610cc0928a288abf1bdc37c8282824b1d9c11d8135024a1b1414184770096175c256c7b30cb510ce0fd8a4105b200d45578787086510163738f950e6108ce094852308e624345c88a7d15662aa45d281fb1482243c5ee8dd3122e232457a8c170a42259c1588eaf04660b643b3855f05050f863738b6900ae2c4a0fdc52307f60d645ad8035155e14843ae890d15ea2e4448a8b27095a2ab417b81291552259c5598dcd174a37ac29587670c0a10140fd8b3b141e0f8438187171a9a368c1238aef02be104c51487a7007608ec7b343e1895a2ab40fd83fb07c2169c1cd87410dce1ba426f849b00ae02245779119240510165588035155e14843ae89171192243c5ee8b9d02522aa454688d90ef20e5e146885f112623ac1cb805b02f605e42bd86fe87f7295c29183fa87c312b4556852315662a6c1f08a5705d60e6c20287171a9a091c29280470dc236f2202c52315660f8452b8a9b095a2ab42d384050a462acc5ad8ab1006a2abc290875d121a2e440948aa91b9a2e941f08a570b4e0e6c54d890f17ba12b455685ad0d221a5c34c80c30dd609ac2738089151a23642c1877889cf0e6c1758dca81871a6434b86e509d2139c0618cf88b5b43ac52b45a7873612b45568247008e239c577827100ae39740af859b8d2e1b9a2c1c035155e04a45548521051a0bac3ae8917119224345c88915164e243c5ce896718262aac37d8c5913aa14ac0bd8179112615ee29b844702dd148e1d08a9a89bb015c37344ad895a2a6a269c7a7136112b61d08ab308e624545938d89145111163858aec87431d4c1d092a50aa90e863a98f0909a50ade01a83ab155d07ee15b81fb0d3211141d08a56888b00d455781fb078e0b84219cdf114510e86139914f0e3e1ba215bc1fb078e2acc15b8473121a2e44955878a856f0fec52b41fb82522aa401a8aaf12ce07ec55589e7156214843ad890f122a24345ee8b2717220e845598ba5056e29042198a570dfa31fc7a389d4886709cc4738a6a87430e8491c42b7806a2abc290875b121a2e440948aa9174a2454593890f17ba259c37e80031ba6295c4ea8617257907ee1d092390d32008c01a8aaf07f6295c1398047076a0e1c0c281fb131a01c415b8c3518be29021fdcab307c3148401a8aaf0eb6243457a803914510e861d083df808e0ed40dd8185003d0e861d083df14ae1c0c3068699004604a46a68715156618fc3c485151262279c55880030b5a29021efca5702521e441f0863e87431a64011907914ae0e844f383e10dce13a425084bf07bd0f8601a8521155e18343a98e7d15650f7e01a812915621484557874314ae1d7448786e7000613a45208ee9166d0e8634c8e0b20f2295c34c86e905c207e43738ee913ce295c34c8035155e2ac4290875d121e000c52086430d6e141c0bb8aaa825304a453542b79ffa115c35b8225062e1b7a0fdcea31bfd070616281c109e20062094ca7d0252290401a8aaf07be2aac0fd8ab10cfe0adc5148217074217d42bd8a8c874304a452083df155628a410b803503f62ac415b8aaf0f060e1c1d08e3f14ad07ee01a8aaf155607ec381864b0a420f84559875b1ae624544868b2717221e2c0d5867f18b201ac3ed43e183f61c541f043df87be0fea201cdfb1316041406443df87be0f861f08aac87ef0b6429443e18a4200d4557875b0d0e14840fd8703006a2abc0948a410c96243c48a890d0006)) (q (ReplayFast.packedGroup 6 0x250434e8a8f12be00d4610862c817f1a4435886b30066341c1478c13022e08a2027c027008e04c4175839b1bf247646538cf906fa264407e81830042385c074404781b2034401e802714cd010e53385bf14d9009e02180bf01fe009c28b82b7009e03c41da814707be141c075870300661e7403387891262227c12785a08087013c01380f1076a145c0238185003e06bc1f983df23d5009e07580331b4e010c013815f1a99009e021804f006626ec34b837b0dda10a40138f111b89009e021803313760dec34b86ed085212546d3802705d603042d690850c0d0306021803313760dec34b86ed08520bac2be854f018e40ca021c033009e03ac0c589bb1b4e010c07280fb0a9e1544842857d018103ee228811700e503060198027017e26ec07585410c0e125406040e58066013c075818b008626ec17580e52065009e0138afe81cb02fc0198e6714d1031e01989bb0066399c3e182eb022628e2021c033009e03ac0c586971b4e02fc021818f032203d40c4838101f6031c13886e301ca151408a812f003200cc6ab8ee0825f13c4272867281cb00cc02780eb031626ec05f80c191fe13bc23840438066013c075818b008610a43718f110aa1010e019804f01d6062c4dd82eb0d2e02fc376836f0182010c8428c630e3e034423886410a8206540e780e4808700cc05f804f01d6062c34b80c10b02031c2be8da70dda009c01a89bb06de487c38180670c7e38ac0218781032a03440e28d4d039e1e240d98936808715040c688ff038613bc02140c18066369c02780eb03161a5c376802700da02fc2a6905d031a030408ac7150c7e070c6a640c1817e0454019876f069e29a205fc0eb009e00cc28a8da7017e03040ac818a818314542b9899f00da01bc019869708aa10a4213845b243e15ac2b2830b01ea426c707810f09e2191205fc0330a2a369c075804f018201cc1a580bf025e062e1798d270f5104be01985151b4e0304039834b0ae603ac38189bb0d2e114424a82eb11fe0d0c585921f2066118c00c810f180e183411681b500ce1e2449980511a12050c1a78c3114dd02fe05f89bb0d2e12546d040c1806614546d38573009e09ac06085491af2070408bc74905e610a48ed40c18066013c28a8573022e0ea4135807101823eac3a482f323b62bfc330842f0c0e15ac28f812f0edd0306019804f0a2a15cc08b839d07520e8c13580711b4e0dc44dd8c130372030208bc26b06fa0e043a482f323b62bfc21788ca81d741e4078818b04d603ac3a482f3022e15cc0dfc6e715be12544cf8072822f062c075836f05d6013c08b831106e906ce4648c2314d9045e0c580eb06f60bcc17587490066013c83c802704e209ac0788d55022e18fc0d98581018e06fc81981890386344c00c41bf806603ac3a4804f20f203c40c5826b004e0bcc08b81b30b02031c6aa863f06f609c40df85510dce125424d80730d6a010a0dfc0eb15be0bca0d9cbe315be15244d184bf0dcd045e2be905d15be1522075c033009e41e40c5802704e203c44dd8ba118261b940ff837f01d6171408b83e30a9215347aa84c124461dcc23781bf11fa355410181b321aa18fa0dfc033009e41e45d080eb137617140c581170ee611bc078854d244603bc60985491eaa13040ff86e5004e09c45b787d317c618fc0f281b389e6070c021411781b200cc0279079137607fc1bf838701e2304c08b80cd1d9e2d046aa85730579045e2b98033009e41e44dd80eb0b8a07fc1bf838701e2304c08b81bf05a903ae02781ff06fe0e1c019907901e2304c4dd818b04d6064c2ff905d00e606cc07580cd0696191c16ac7a114d20af603380d1009e2bbc51f8a9f132e289a075c18b04e206cc0218033009e41e4013826b0bfe07fc1bf819300e6131482e80f113763b3c91180eb0a862d046aa8203038602f431f4203806610043b741b38066013c83c818b004e09ac2ff81ff06fe064c039905d17421b9407889bb0122080c76792230a862d046aa81b309da0af2101c0f106d603320ffc18b0066013c83c8ba10dca03c44dd802704e209ac0ac80bf02be01cc00c834b0406417426181fe840700cc0279079174203c44dd80bf031609ac0ac8073069609c40af80190dca009c1f385510afa13040ffc46f09e61f4c31f402784e209ac013901d20de00642748f870a5a0dec756418b809e41e4019818b03721d2496282f2837326ec0b283848317013c83c8033031606e40e0c9bb017e0e120dcc1b90316013c83c80f10e920bac17986ef085215242c090331d0e11720dcc18b009e070483c8b690dd23ff483f90810e921a5c05f8b40831706e40c581c1897e1baa0c5c04f03723c440c5908116d106e683c80f10066154458481fe83171ba402780731f8e41e407887490d2e1a4483d836d01830b54303404fa10a03041bc81c101e200cc1bb89bb017e304c0dc818b009e0db40ac8165040623dc05783150c0d0db60ff85508407062c060837900660ddc4dd81c101e2059405f81b9009e1bac2508ee9097e15420c5c03301820ddc0e089bb02ca03c46098159017e0de41b6824723b21c5c0ff892f0dd6062c2a841c1806603041bb89bb06f2369c34c8517119e385a060c033038203041018da704e62b645f88945048e036447e43f384e62632101c0d9040603041bac0d101cb039451c42d581e2) (ReplayFast.packedGroup 6 0x29e05380d1015e030491c83c71c321d7c94c890c814f1a4438a86e71f2a0344060881100a2036491c910911a63dec88c8733014e09d41fe86b70232050c8d085450279036638a86910dce3e54865881081a3030434887150dce204401284e911be3ba492540c18d221c543a9881c817f170c53640af815e02f600b8aa2815f005c1d08a72814b04342b74097802e444a034c2f30d49019e00b87591599011e26e86e8807b039c06640338e260fc447d4017818201a401e84870066005c5134033807a03040348141090e283200bc23b012e011c0128069018200cc823803d002e121c033863d079a0cec71d89be812f00f40608069090e289c01e80c100d205042438a0d0e7a011c012803d00ce005c31e83cd018201a424380331bae0364068810b10de34348904047818200cc0348c19007a375c06c80d1090e042c82382f7012e005c31e804700ce029439c8963153e2a746428f1d017e289a052c0c1007a01a4243804700ce00cc6eb80d901a2042c82380170c7a38ec7384047814a00f6034804701b20344622803c808f011c04b80af018201a417b80170c7a00cc4af8a8f1416036482380d11b6e2a445128131192202f40338941017f2d741928d090df61bf476b92a9002e18f47a389cf05061e343b3893711923b0a05ec0c100d200cc05780d901a230642c39047099d02be06080690f8623a401ec03d151501a60198069017a1daa034c069004a04c400b863d017a02bc2f08004817b01a40988025002e18f42be8004815f01a45e9813080d31d5c01a8047015e02f451e8a8b017e1834308860f1f5a0304034912d1526005c31e82db012e3bac5128a0b01b203447f28003071a094c46d8926817f011c05780bd15161f0c51e8035012e030400b863d0006208c43e88db01d601a4775897314162894025834118363f9487480bf049a092c10989c481d7005c31e864b13a6019a05ec757022602f40578035002e18f420d80d10db628fa05ec017015e192c05e8067006a18f420d80d10db63d4a05ec573018240e405e8773045e1d8a057c0470eae045c0578a8f01d6044e0528fac81d703ac1f280c081d7005c31e83cd0ae645dc52180c1142202f419b8aeb02060cac089884a815f15dc0758047002e18f43e18a3d071a02bc03380331d4e2a444cb8a2481d715dc0608033125a399c76380eb017a17cc3b184552279045e54e8a3f008e005c31e87c30006212c0578067018200cc5458e67141a0f3419b8b50812f025c0238a78822b0f2c0644097814a29ec0608067090e005c31e8a3b13a629ec28a85730182005c31e80330f8623a47338e1f147628241e68337012d044e0018be301a103fe4d780e481f7009401a40c1818229a2072c2070b821672060c0d901a200f40608a66818f18545ae40c1818e029406040c78f8600f453380330afa1dbc1998a69125a00cc2578515002e18f43e180af00ce15dc17083cd178e03ac5ee85bd0be63b040a08bc308c6005c31e82e114de281c510867f04762fdc43740c1802e18f406080c71a95030600b863d00ce0304063c141000903063b985bd140e005c31e83cd05c229b45328a21047621bc0258d11109e2144388870f104e2324125824d1d8627a2052c0a50182289c03480c68183039406040eb8ae614542a68fef0d561dca072c57301b208bc2fa40c1944e029605780a50c1a0304072810b0f8503962b98c072106040c231823b002e18f41708033045e313c87f86b8818302943068c48814b029406080c7815e005c0198c490e2a09b40d140c1814a1b3411d80170c7a009401a80af00662f8c81c806901a2283453d8a9d0676012c05f871521221e6c95783c709922d44425884f0006209c5938a3f049a092c82382851c76271415786c0814b1f0c0528573045e09ea052c033154229ec0528a3f0a3629a205fc2e1038e041c1e5814d065a34340d640a58d0e08ec00b863d05c2000c19a88231096236c68e8b1514d2330c87481a72072119c2958a0d106e009e0258f40802f00cc3ab8027002e02fc16c80c1014a031c068803d021603945458aa1144e399c11d833514f628340258e591f5a3f0c6aa87031bb244bc0cb88e111c6220c3de8853183609341258db513d1039606080171539031e5f680a481831f0c013827b0066101c3e1803d002e2a2a05fc017014a28fc01980d901a2009c28d40a5802e29a2050c1f90fe9012640c825a802f009c2fc80490262009c05080d909ee03440338017128216a2024c0490d26155a024c5150066019428a8049244615cc2a782f30066309c76340498ae614540198954808f00f43e14027804e011c02487c3007a00cc3648bb71515013e1238f4a80931f0c01e802714ce011c3e1803d015e019c0138a91144a3f944af8313147a029488d8a7905b20cd44cb8a0b072a0e4c02588d717fa302c410810716a61f248144047804e04c401a86cd06b200cc06c80d111b200f44af8a8f008e28947f280491522013c33f8a3d22360b6419a8f2100ce25044cb83950726275c6068c1713fe22845c086fb0a22088c02f882d0efe21d43ef86d90896097c45f82b08093011c0198691017e019c02487030dd241e41359047045236ea05fc04700663c82024c0d901a200f401381310d9a25043c4893117ba227c06086c9008e0a3c019890b017e012403240c1807a))))) (q (q (q (ReplayFast.packedGroup 6 0x184405e8425002e24240b989aa87bf042c0c182d901d606e41ef882b025e174c07f80c3030a0e6c16b8487082a124c18f808f811e10b60a380bd084b060c1d08fad002e109220ac10b03060b64075882b025e174c0a086f70df203fc17282e305c2039c061815901f63eb400b823b085a105430686170c2a25741d483d30909121e24382d901d60e6c2498fa70179124e0858183025e174c075873d02b2033c07e8531179a21347d6848f8c220c92243c31501790f7e0dc82d901d606141cd83df16b604ba1efc5bd021603fc16c80eb05ca0b8c17080e70186060c0a081590eea1be437b83df01f63eb400b823b085a185c30a841512ba0f1c1e98bff090b014c07e841304fe059220ac73d126624c44268d0917ba14c429786c70ef210542b1442d8dee349448489371356232496544258e7a18447038788811f33e42b680a08063023c050803081ff1a7404b80ff084a122207fc69d015e3eb404b818301fe1844216446f86d60cd400c442d81a205263be877b06da2ec207fc1410d3a025c05780ff085a3eb400b814916b603420a4c68118a624c449e8857126634241e68e8312721bd4379815901d611743e6822307162d0c1b0814904ae30c4483811888bb1a0412c8211047a1f62216c35903710d962ea8d3081ff1a74216809681cb227c47280e50b2e164c07f40e5913e215c1b286d704b2039222dc3b323ee00d2228c35f198a47341d44449929a0a4207fc6dd0b32096428780fe885b042c214cbe301a110965f680d08843034c12942bd857a28621fbc3f71471106e34387071705101e44f873512020b9424280b688031a5c21b43f7874228fa1f9c02504f507ce39d81f2837f1a5c0df41338d9a04ca000c2dd000102de39e80b687cf14242994047a0f2011a1f2c58f0c0d0f862c78608803f163c00f40218b1e00821efc58f0c010eee2c784a08773163c25240358b7200d21d9c5b300690ea62da803482cb059401a415b82b600d21bdc5e900690de62f6803486ef17c401a43758b5600d20abc157006905760ae803482c7058c01a43718bd600d21b7c49300690db62f7803486d718d401a43578c4a00d21aac62100690d4e30f8034869f179c01a434b8bca00d21a1c5e300690d062f080348673127401a43358c6200d2198c48f00690cae24f80348647125c01a408d811a00d218ac51d00690c4e28b8034805700ac4f0405589860152184c3090bbd06fe28c81be82eb003c0ba41338d3a04ca000c0010db10c3619c83f6861731f421642ed8eea348216ac6fb139d0b2e284830c8583163c17642bd9d2604ba15bc42501d50a3e92e80bc807b341c01e4275868e31a2136c02b101900c62928be4805b00b40184253805e112210dc02d0435093e0388b0284670d2429a422f85d626420ecc57f03b108b61458cf284271a5469d420792921222101cc1102b107fe5c5815883f7066c3d941f98b7600d201ec10d0079005e00b911083cb005c16041cf802e45d2080c0170201048e00b8122838f005c2c541c1802e251a0dcc0171221014e00b80528173005c05c41b5802e23ba0d9c017118106b600b88bc806f005c01b41a5802e49d20d1c017166d064e00b8b6a8323005c6ca418f802e47120c6c0171a5d062600b8356830b005c5184183802e2ae20acc01712ed050600b8ac68273005c1a94131802e0d52097c0171599046600b8a84822f005c2c44113802e1632085c017152903ae00b8a4881cf005c50b40d9802e1d52061c0171581030600b86ca816f16642cf81a5016d029e246859e80fb03c404483e32362153a02bc23d1b462dc426c8712804b005c012805714e60e8455140258e2a08cc3bd877d004a0ecc03e8bb0804b1dec05382330e2a00940c983bb052e0a4c19186e90d2e31ec37540a784661c5460a877d0ef60ee403ec1fb097e414a02bc057004a1b3406c80a714de29d463b807d002e19fc4ab8025006a1e148fc82d917c21d6c1ca83930df6243c48a890d04460a444508b2715ea23cc4a6823d1b4630bc26c8dcf0e2501f606c80a700ae29bc03e8715004a00d41ac8a7518ee29a43a98a3905d6255c37d86fd20f2341c81d8759070e27344878915122e05ec0bc80c1181a2e7459388c90c1a183c30987cf0cb61e8453384f5217a26ec4cd80a91d9e030c532831f09e608242318959019230ba060c759180a31ba053c07d014e1c541d083dd1e4203043a09079004a2a94642853b17c20e1c1f040d9814e29b41d08a9c81831c54790874120f2011c5e6407d814e03041d08a9d01820e8452a83a100ae009401a87850d9a036439e85110a1e258c5528a9f0eb2243c48a890d17ba2c9c57a8f47170a1bec146807c81b30e8402b82e11c79030602b80a714de19fc5278025006a1e141708e0914de293c5368c7714ea255c366850f0a220b8481d875907220e3c48a890d164e2bd437d807d84460a0c3f488f30efe08f46d18c2f09b21c4c4d8807d1b9e0cc419f8108814f1c5405380c081a3005c53940a7802e029c00485010e2a015c7fc40a78e2a3c3402b801705a23f6202bc715004a1a4440886e7014e034402b92391e1a13a431791091dd206a44c240578e2a029c068842100ae1a44373924d0f2a14e48d040d1814e1c54060c13914d1029e05380d900af204438a90790d221b9c02b802507ba2f3491c85a30595) (q (ReplayFast.packedGroup 6 0xd5c15f86770a06420205cc1dd05a2460405c8f82858b14041aa867684af052c07d8fad02da0f541e983c701d60344005809918fa04bc0a08159070e0e54226852b0992095c0ee81e300320afe0b1835706fe1d2c1d4425784ae00640ea82678262102a12bc2d104ab04c4204416d829603ec12a8fac829b1a340a6409781a2052c04c800b012e0d2c57b414b81a202640a58bed025d052e0a080410132042c37c814b02da056422687fd04ad09661e9852a84af05041ac85090b923eb40c281590476101c46d8cce82db052c7d680d1002e002c0c28041021617240a086f90eea142404c815902da1a1c12c80730a06095c6c48d150232236c16c82e3173a03ac05e88d50736039c0f187e10ec1095e0c28257021509660b6810b0a1201c416983e10322095e0e281dd01ce0cec06d80e702163e1408c4191a302246c7c5897d00321c9459786768297026416780bc81330104085814102b212240dc8191025e026407d85090d0e226c44e814b021603ec2848d150309052e38387090d9e099c84740998282064409786f70df206e42448041021605647d683cd04ae17240a5893301320e445768d3918021134386861b0a55095e12b84891f5a0f340a081b91c95095e0058041021602f41a987390a0e12247d683cd032204bc06881b90282056415f8017066e0ecc1d48483028e0b1412b816d089a1f3412c836710ba1b7212bc48919e2095a162c5030ec20b1212bc3cd0282095c2b381850af2404c43780e6866f0f341a1834f00e60b4c0c29013162a21bc199911f01cd0b160c280e706762d1a15fc0bd0a0e12241e68141070e0afc0a3836310b2342415442bf86a61224097814107520d0c84680eb0006236c154cd890309095e2178efe8323002c63e80d0829b1a3c136414b8a123b8c448868f0daa1b4c4d7876481332164499836306c205340a586d104ae088c3c786190a55010606882a90016010404c819100de01c428185f313c619c42638169062613a41dc419181320aa4020800b0322039c2ca82330d6e03ac0c28101017a0b6410481dd076e152c82e80cf24fe0c141e3883d15ea2c520c8c141023602f428a854f133e033c1e28f7d01d62f1486d82d9066e3eb435b8209030a0c145aa8d888133026400540418016010404cc571017901061548457001602640208fad04c62fd4687819100321abc38e872e84c70b4c168905d00e6216c0d2c1db0ce906465fa8d0f034a0064185840d1cca1e7a020c45708aa05043c280170082061411d8d8911c62c9c4298935057e1aa4162841500e60a6c1318547032203ac08082d9162a0f7e1e3840d08120774098426387be07540ee80e706763a7c244826312fa00643928988882b076c2fb83df881a19d41e38ca0858b0b4c395905d186a076c33d42bf88ae115435987470d2a0afc169905d16c201ca15fc72f1f160b1415f840d05364562020c6ad0d5e08243c2845708aa05040c2823b1b12238c3de80410e5e3e2c162840d0812076c0ee89c70261010616482d3049201cc1998041020102660a0800b05521a1c04c8fad07be18a405e43df8a7a0f7c6af80bc87bf310438d85388133115c04c812f211a03ac8408489000624c446d884b1a72183405e83df0206159c2318cc303090f7e0808dfa8553002c5b7809684cf052c0a680c48017002c0578fac83d716647918654807b42fc22a819d0a2a15d485f900b098a0f948d48187044a00f207fc1890635002e00580d0811f1dec3be836d20fd002e07f8489030a050434380170016042c0478183047609541e383d507a6345469b8ccf0a121434285861511b6238c3b3860500a6305c472885311121fb4657825103d6239c07581011a3a2ca40844255830a45240a040ff830a050400b8e9a801705040058489002e3a6c0c2400b8852034407f80c3011e060c0a0801707be002a024c23d0d8d002e09786f70df2002c0c2400f86261e244ae860d078e0ea41bf837b2101002e343812f1f662c9c40a852702b20124005800f04a9012659389350f12185c5d2895d11b62394343835904ce012421186dc84cf0c4c343835902b2236c5938bdd11ca24d43c4895d174a183430b80490dba32bc241888f0766017c1338dd301d50126154804884ab1a1c28980111026223411a8f3f1a6e236c30b861511ca09543b343df8d0e060c1e089331a12346c0c243b78a2a3ada151c4571faa1abc11384e082e703dc03185210a95023e06881b917da0b64075808f069206140b9810b0e7a1cec0c18141025e174c4428fad1cae36220b9c1b9011e2cec16c80ea811f0b5c07f80c303720b64075839b07be05cc2de8267011e03fc06181b905b203ac1ef8173076e099c16b91a907ca03fc06181b905b203ac1ef817304ce16f41cd8071098a337c216855884cf0dec1bc8073044e323c1338fd503932b5c044417387be03fc06181b905b203ac0c2839b05ca0b8c07382d7030605040ac882b025e1be40b980fb06263eb415181c90bb211343bf8413082a0dfc01a83a909d2091a20ac15d02ca1a541128c3504ce323a151c0fb1f5a0cec0c186170c2a08ec6c4811911c62c9c02587bd126a09344ae82a3138907260a086f705b20b840c18159002e34944848937135623240e4875082e705cc1d080bc82e705040dc82d901d620ac09781830b861bdc17081591f5a) (ReplayFast.packedGroup 6 0x228425e868b0d120a9201fc0d114ee004c105808b007e299c5368043149e142421f83a705d6243c051890c807f004c1059115007d004e047837706da004c105920c86ef10a4068436d811e0db4047842d20fe2b64046845d06ee300c138840717310dde83f838104d60ddc3c0445d885a41fc22e81f904d60cac7f8403389b600ca1b6c36d064612ec3d2808c88bb11741d4837786ee01ca214ca770416022c21481cf07f61d744868b9115ea133c5ec8e1f14ce29b45378a39149e19fc194919b18fe2e944ce44cf8116082c21481cf0eba24345c883fb011e299c5368a6f14720b6426783d307aa138633f875d121a2e444878ba51d6638243e8876689bb183430b83a91e5e4042267c78b0f1a1c0c306842520f203941bb836d00e60cdc83f826b080d10a6047820b0116133c5338bd912ae29b45378a4f0eb219fc170842321ea382448686150c2e142c2868af5133a10a419f8e9e80771cf4422803a899f10b41d3882b19f20ddc1b68ea2811f023c068401d8ba2007225ec509173a12f201fc03f14d9023e53b808f087e24345c8820b14da18448f7408f811e29c2261cdf1145d023e53b808f149e1da451044c1990e1d7225ec89f0a620fac7bf42bb933a0aea22ec36d03a1114637486e712464684766441d896e35821fdc203129d052e221843b0296088a1e1c2df04a63d14353434b8a12172c936429986aa1c8a105c0d105320d2c1fd8e611fd61a443be877b07862ed410585fa87f70d2c730808b14ce29bc51c867f11610f0e3bd83c30ef90a6653b841d07f5082e14c820b0dda33dc1dd441d9cc204021fdcfeb17b2462a1b8c16306ae0ea21a5c34b0ef50dae6068b9d11423d145a7431186ae006214bc50919dd086e13980688367022c53341ab83561f6a072c08d0365022e0688b6f01ca086c53487530a2a1dec3be8cc90bfe17f414c82970a0a2b5c399846d0e3a155400c808b0f39086e10d8a4f16de29dc6b789d31471086e5328b6f01ca29b453b8d6f039e1d644868b91043612745e483c10e060f1c538907906221a4483f84571a45086e5b780e514da1d644868b91122a2c9c53b8d6f1472255c0e783710626086c3c08a71231241fc5d28ccf1a4a234415681ab08ae181423283fb02530b7409440e581a2039453741c785b625344d788311f460a42072c1c7004a35bc5b781cf038e0fdc8428e1f0eb6243c60b9071122a2c9c527867f114203ec4ff8857123229b44ab8a7108ba43a43be838706d6183c38386f301c90dae28887a313690036006841d1305086e1b88781097641fa0e3c0d1075629dc06881c7210a35bc5b781cf17de21aa0e3c0d116de35bc8428a6906e2071c30681010436387c1b58a391a9a10943c0883f07f5086e1b884511c0215d46a08932838f086c1d483b30aea3a1c79d81c689770c8c01a842d885a058c6a6445b9e763d54376421b86263cf41d941ed83da086a228c31308a215321afc03506be0ea2228c31308b611442a444af97922a72252c9bb1d9e0c7a250c5152181127e0ee857f00f112763088d7289330ce41d9447b825e11ec55d42fd80e6263c18d811705f9125e1a18099211a0b4c09f8410892b1d2434c86971be5124e19186ec890f09fc18d80f120860672242c3190e921d2c35b91a108b510be0238aee885b109483c8164885303243028f930fda0422212c32b0b3510066188da308c611943bf80a906562b7c200442387a61c4411f865c80b319fc063812f05b205642e186110db6108c02c83951ba206b4492891f0e2222445c885110a1e37340298767019208443eb882f04bd108e308867f0df6031c2118925126611846e682b10555108e37d86fd05b219fc44886db05720a442118835129a1c4412f8211047a1f72211c6110f1224cc684867f0df622446d18448882b188c4be44078e921a5c0b2838286eb09ac8ed824706ea0bd21efc339048d0ee66d183b70d121e5a1dbcda30d821afc11f89068763368c48386c4857f0ce410087a5057d0d8e1798b3e86c30fc4478852b0ba60a341cb86ff1e8e1ecc81543378dce4084191807285d31ecc32b42e780e605741d442bf81320234154c33906aa0eca07ac9e301ea25d212bc39d073e278a125c90d172218442e183b083a30c8c1d941b7821e07447d781b706d6070a109c24706fd07860448993042609844f141c58f2e225a0d9c1650751052e17382e8825701c403683e0817311b46208ad70a9e089c819409986860d3c03940418a0213ac919918e802f0b4477a400b8016010404c814b01a2025c00b818507360bac07d8fad02820aa408c88e304761ef405c812b00de01c40d980e700960cec1258209063e03f46cd855883670e6c0ee8349058a091c205419180960cec126412b8172050407d8fad055223843fc82eb02560b4c168898f00e606cc0ed82c5003104ae08c818507360bac06a819101ce07140ed804b067601cc095822724ad02e61cd82eb01f60d0c1a7807305a6089c06a919f059a03f48008d9b12fa12640468723165e07e200bc0d1001602640a580fb1f5a005c0a080eb05b2040405c8343069e420403982d3030a08ec1ef8b2a82db37b439b82471bc902e6075814b01f63eb4068800b01320504020810b02da0f1c12b80b901ce07844218b27055106ce0b1835703aa0ea418a81b28173077416280b90032))) (q (q (ReplayFast.packedGroup 6 0x25ec02241f58eba07be4878003149d04b60968674808b0b6402241e980963ca2034c0690031075e3ad890f181a2f7437d86fd1ba20dcc4018291113e305c0f7821712b2012c094800105420c044a68777197d05f67de87e081bf184463740a38096028a06bc2d10031028e48b87f9121a2e44141829110121f9477b80aa811f1424051404d8202023c0578013009a023c0c1810b023204bc2e980eb0186056416c92890a1a142c06f8013025e060c2e982d91e4e0e4c1c682dd1f5a030c33f81590df6108c00582df04461b341088b73047a20b40fa8842811f023c51e88b3011e2a440268a8f14f2105c0128a9900262a5c51e8759121e2f7437e8dd312be1bec14188390522245c464890d172224544138c17181a289488d8f4f1db2256402587c50252270c0ef408f8202004c026808f12de2b0c8798ab5148a2a043ae890f121a245c5ce8bdd1e862e4457a88c904f61de436680250726279456284432056077c1c4853701ba0c343d9408f809a023c06b414d80262a9206bc01307ee292c4a78a43149a28ec2e9875d088e38cc487890d122e077c37e86fb17c21cf45ce8b9115ea232429b838902f60a0c29487668137004c53a408f811e03ec012827b0026142455d8ac90ebe16fc4878b9d1f421bd41a5814d0a5d023e3ae890f173a305c04d86fd01ae4894047843e81af1d74487873b0e7a05f204dc0130eba245c464890d17222454593890f182e25ec5688abb0cfe3acc62c82d909c222848388617033e077c3e684b10baa088a047c7390d0a1a0c04d808e809b0134061810b01d6046401b82d9015e0404009867f025e05643258fad01ae075c0f4821104da086416f426d872a177445641e99da22d3a0ebc0130c9605640978fad01ae142c28680df81ba037c37e86fb050609b43f58eb3047a212c68e8329034e042206bc67f06d64a240eb88171ed621f446d85db119a1bf406b8ee7169e08440f442df8f9a117a16ec3950bba037c79341d7872a177406f8ba282fb30345ce8bdd1d66228437e8d5d07850136009804d15222a5c6db817d147a22cc009895f147a2a5c5458759121e000c52986f115262454593890d172201ac5ee86fd15ea075c105cdd1072a0d4c18a8be1085a082a0f4c05f044622643bf84fd087a119423c417d87e62a620a8c39517c205f4588404d809a00941fb90ff116203ea086c96308410136009864b021a01344b78ac3158a1d644878915121a000c5938b9115ea296c54f8151142610842bc83531bd63bb4537801503ba1d841e386750a060ddc04c908104d60b4c93f829a82a3004c5618a810eb2243c0018a5b122a2c9c60b8b9d17be25bc32580dd07ce0d4c18a817f03d2325c0a885bd21fe10b41d441e9802603741a28ac312de1cf46808d1f0726088c3e681e9199e27920bfc5db088631320a8c3450eb2243c60b8b9d17be406464b922d1c1210ec16e82df02521dfc148839306110136086804d0eb219fc4878c0d183a05440808eb2809b004c325897b150e2f2c33f875918ba243c48a8217042208645ce836b11021cf424087cd00b61f0444989b9099a05fc4f7804c887f1d6c4878bdd1d661bec37e8d5d04461f3472f42538cfe01ac0ebceed13a9054637e8bdf0df6088c3e68e0905be094c8bc8c54821b004c525894f148a29349388a3f0eb2075c487843f023615e44ef83530202046c48a8b27143a0adc918815108c61c0c51b856720f21094086443f94761d6448a8b27148a111c5018a3b24e2287491880c11d0a2dfa210c4210eb107b662a828b03d910a63ae83fb0843277c4874417802642d21f5c0131205075e0098e2481071da454c4013802631f404141b3827e10320d8c247003207542054177841e0922041c01316b6020c009847d0106002a0a6cb0f04a5020e0098be3010505265158ab714b21da455e408387d610840bb841700260fac70f81490202020c0eb877b0efa02142de83871762129c0d9875f121e305c4508a27244a3b4c181912d0362053454141b3a40a2972041c1b302ee105c1f58083029106ce0bb841707d6387c0a48101151e06cc55b417780262f8c0bb814886ef43fc33541778202004c214808502ee2fb401283768853075c0bbc013020200143ae890f173a2fb40bb442187ee3d4a20bc4a90025020e45980831596322c0d98a988107499c0418d5a87d72fb400943a79da627421c0c9b711690dde70f90ff15c10dd601f875883af0e8400941498292004a0a2c34903ae03cc0a2436d88aa056a1b2c3451ee10a9622a8f3684031a441ba8339040109be18a846f02c5097e28485bf02cd082e2de83a8839f0cac0fc416389320ea40b1801882ef296452d8a53162e2942069c31507660ea41fa91d681770b84284814f020a034c05d408b85b205da042c5091515004e0688013010a0fdc07d808b039e00945338a7105b206ce284920482c3184c0b08654814f08f412f87de814727fc13788a0811f09b42398304810b034400980250eb22ef400980fb0366243c5388509010a293a01dc509173a14bc220853116ce0a5c44f88a105c200ec400888b07d6029a021c365084100fe2df86110a12243c486891703be2e7444f8b9111920074297859905623e2420b85608027034453b803f0202004c105808b12ae299c5368043147214243088ef30eba0b6473e890f03be) (ReplayFast.packedGroup 6 0x247c4948d091722232462c8dcd00b2004c09784fb197101fe009812f0df61bf40c185c306b21b347d681591ba61de403f805906e6200c14886110cfe02cc46288db126201ac62c878d0b4e43843b340b390e619fc60680b313fe22842258ef1129902ce44f8c17181a02dc17d82f909564022045c515011610b4123833503ad02c6009867f01d604bc0ac84890006236c498806b18b231fc0408767106a0e3416d86fd00fe374c2ec891f1e4e180c42a817122a101fe37e832e800f004c0038ac307e601fa056c31306820eca03fc00714de001c54f8013000e2b0c13d8013016201fc0038ac3158a29144b7804d0eb6243c48a890d180a2f7460b8003164e2e4457a8dd114b63e2454080e30c3609946f589ff0ece181440d80c90a2222846bb8369052a02b405983050d7a419c11640c981920ee43c3832881c72a043ad890d172224544138d730f1a1c0c1e3835105920b4416987e1145a4174251823b0482284a058c07f000e01340d28a9e814f0c4c216808b07be00d203fc00714de001c03f8a9e81170114216908105ea0dfc13582f300e60cac1bc803480ff001c55a8013000e2b0c5628a4512de1d6c487890d122e2f745c888c91ba601fc23083c113ca12cc65c407f8026001c5628ac30eb624345c88ba5148a243c0018a5b15ea013428a896f07d60114216908115b2099403f8deb195619f4344868b0ece1e9c05482b7011501fe009800715862914026852704ca01fc1c9828b1c2901fe0098ac30eb6243c450890d17222e946f58af519560e94729876710361f8c5ee8dd3122e232448a8b27182e0da42eb84b300fe087461e80b101c6144c20f86532056047435f407f8fee194a02dc2d90cfe0a4415c894d106a084405340078026001c012827b14ea004c003802504f60e84552400780b6001c3ad890f181a307453b8a39002629d403f875b121e2f746e98a6c80ff1d6c37e890d15ea2e4448a8b2704a5016e003804d00b604540a88abd154e1d6c4878c0d183a243457a82d900fe048e6e7823f024501fe009875b121e2f7437e8dd30df60ae447c88690522088c00191070cfe1d6c48788a10a2a298c4868af5122a2c9c366807f078e091c1948cb1099208f405a87131b721e5a03fc07f07ae0ca4658823d016a25343cb842d008a104c1b1407f8d9a21dc33f819700fe353438990790d7e368c20f8469129a10020a8c75b121e303460e875b122a2c9c4868b910dfa2bd416c815104a5045602d867f000e1d6c4878c0d183a243457a8b91122a2c9c602804d0a4e2934521806b18b2059c39e811501be32ac1d2829e856f0cac30681f8853f1cf450e82b704760cb420f80b50a25059e0038a43149a1d6c4878c0d183a24345ee867f00b6013445082d7147e145408a8f470bb228dc13d8779070e059c12dc42d06fe15b4123846f03af0ce40fc4115949a1d6c37e890d172224545938a431b9a1352045cd73257a1c0c054832b0dde07e4138846e80b7004c003804d0a4e292c55d8ad10cfe1d6c4878915121a305c4728b2717222bd40358c5901161cf483881d706b2045465583a507e20204729888f106a096c14f86cd00b50dae23781f880b7004c3ad890d172219fc48a8b2700d6316457a873d19560fc447883a51ca6218c3f3890f182e41c448b88c912f61c0402d84b909660e6418180b1237e004420f902b0ca630c408ec11d0f0e32c214fc01315a22b248bd829f083e32ba08ac0130eb6243c48a8b27121a2e4462c867f00d62aec1e08dcd0229075e009875b121e305c045873d20e22454593890d1722316433f806b15ea215c55d8a6118fe0e940408803106a47b474f8dfb12ba2f2411e8432822b143c0eb408b8eb6022c487404586f612ea003c045004a09ec022804d07ee19fc3af8013150e0094564897b01f624544868007164e2bd439e85110a1e106c5528bc5059e040c5308cb1022a0cb21a8c73312fa140c7eb43458c360f543c642df8eb624345c88915164e08641c8900c84331bf433f806b13aa085e1e689688417305c4808dc90891075e0098c17181a19fc4bd83f10c0a23c409488a120e22534108915e834b15c41a083530946034a022c1a50432011402681d714ee1d6c4878c0d146a085c5c08bdd0df6000c53186fd183a245459388270416374414188391e9e2a2423a8b3284170c4c1a083710611075e02281a504321d6c4878c0d183a243457a8b91122a2c9c02681d714d22f7437e8003149e082c12941d78eb6243c6068c1d121a2e4448a8b2703ae19fc03582df0613030406b42df8ae22f7437e819703aa18ac4ea86751ba20d0206bcd4d0e5a1cbc28080d683af289c3ad890f122a209c4868b91181a307437d867f164e01ac0018bdd0d9a149c10b83ab14aa030453d895903ae0d0416f41d7842e1bf46e882230506221c41c848d03ae3d3a16fc371085a35341d4872f06aa035a0d2c219009a1d6c16f8a37147e0eac51c804d0ae22454593927101820adc91884630e06229c840817d18e21d04810905d034a0d4216fca4d05431d6c4868a1d15ea00e2136c4b500e5086613d8044834f365c4a182d904762c5468d81a7060209248208707138901160098a330eb6243c48a8c0d182e2c9c1368013149628cc2c28b81096e1b34022801312f608641d3426d802619fc568917b1a3508661c58e46808b)) (q (ReplayFast.packedGroup 6 0x59c05881090eba24345c88ba503ae2bd448a8b27104e1b34348803f085a0b6411d8df11dda14a468e83c70a561d9c1f883a500d20ed441b88790fde1c0c0468f411e7e35cc36281250fa211d491684dc812f001c090875d122a2c9c4878bdd173a3014000869d0ba62fa43bc83870366025c50e8325147e36243068611148e0c5404540978d3a025a088c915164e037408881c79b1228020d9c75d121e2f742e98779051a24345c8891711920e240ef8b9d17d224545938827000a287c51b8d891ba6279425b902b0a5e14dc39c80dd05fe365c3d94121947a04744af8a8f144a1d6c4878915121a245c5ee882717222bd44648dd3174a3f946f58eed026a34742958223138a201c126902b0242072a0d3c315085a022c56c833508de091412387191ae1062e36689e5096612dc329852f0c1a141c284808a80c31d74000869d1472243c5ee85d30ef20e1c1468b9d17d23d0c534818b00c229c20c5c9171192243c5ce86cd007e27942168315096612dc56c86530a6e183406780dd03f2281c19582f31ec9058e08e800314a5012602487cc82570c542168015078e01a438c846f04de04ac0454069885a0ed437486e7066e10941388339073e01a2095c1f9097e420204bc90f17ba174c3bc828d121a2e4448b88c90712077c5ce8be91e8601845f485d313ca12dc8158deb0a6e03743d9408b885a07e4195833905e6084a003c00701a2001c0028fad017a12240c1800b030a000408c80eb02b204bc34e86cd011618442e182d9008e24cc4988937117e34346848bdd113e232458a8dd308c218b41ea83d313ca1ce42598ee705d1011e3488789008e1e32030c90f121a2f745c88dd30255001e0038a77000e29a40038a6d000a001c52780010eba14544868b9100c2026c4868b9123de0fec538890f17ba1bdc4868b91122a2c9c343870512ba1afc51c912f1ba61be415687d480c315ec38187190f121e2c3068611078e058c022842d00c2073c0c54007800e2a9c0028007153a00043ae8a55121a2e4404b815d8eba029e48a8b271329025e0e38313014e0114100801186f201ca003c005000e29345218a37012e291c80f875b0d0e2e3491840078a4e000400380e3157a25fc51a91930eb62a244878915121a245c5ee8c17104e2c9c57a88c91ba6057456586870836435c4a181a705b20efc10680c51202119405a801082cb170c1ae415d81c61d6c4878bdd1ba6245c464890d15ea2454440897f0d3a1b34045846113ca250c25984b71d5e040c5bf84790c1a286c23185750acd001e002800705160454058875d122a2c9c04b81099b1205c204bc1d90115001e0d98109000e2adc2608a2a800f1d7400081b302121a744878915121a245c5ee8c17104e2e444648dd304062e946e68deb0a5623ac04b800708c232e41e084b30dfd025e29582f3069a2b5c1c98209138a088c37b8fbf145d001e4868b91121e2e9448a8b271bd6373430282d90002149c04b867d0d261a5445081650152201420f8007198628ba095c6f90dee04ac11140978002243c5ee8dd3121a2e445d282d91b9a37ac295809700462b5c32c83c71be22574517409785b2000428a874d02ba1adc22b8097059a30d4121846f04fa16bc072822302ca018437b83c70985057610489231c2a0e1c1c982230706129c0b2815d16990426000808b0586076453f8a2b22561d6c16c8135122a24346f88827164e2e4457a83d307aa135c19689c5074a09240c887ef041204241788ad7015107660008b7d038f18443488bc90f12011e95e83c70e064084023822915ae30d4179839f06fd06ce4a98a59143e1d6c4878915121a245c5ee8827172223246e98ba514a208ec6e68deb026a1d9c14189c509f2175c0c884ac831f1a1c66788d108ca4504657416d847a0972062c5c302c2031204bc15d06f20d7a007c37906f601ca003c705001d00060038001004a025a000c00104b1016e81085b680b341740ee849f210201cc0ec90df0409014e049871712f9000600080070179013682e82d3073a06ca000c0070016001c7d6804d00b2001c09780c3034a1bec37e86cd01d60564293867f065e063c16c842300b6249448f88411a1a34244488b9100d614442878cab0a56014c111821112ca000202dc3590d9a030c09781591ba21de41c3817d00b6039c2518fdd01820b4c0b6405b8446108c16c867f0652016c42588db0609063e075812f02b212240c782db1302249448f82111122215428781c6865f030c0978777132e0612194c73f102a22844298b27060b24c44c5806b0a55016600380af00b2096600380d080b3001c02c80bc84431bc40a0412b9b9a08843c4878b0c2a096202cc007009a01640614013802604aa17dc01308f500f6009803c857b004c15e42f980260f9217ac01307c10b0600982c08277004c09d4133802604ca16bc01319f906b600981ac856f004c5dc42b580262f2a14fc0131a790a5600982b48517004c8924265802645ea033c01300cd094e0098e30847f004c857422d802647b20b5c01302d5075e009897a82e3004c564412f802604ba0b3c013149505460098a18823b004c54b411580262aea071c01315a103260098a86816f004c30540b380262b0a058c013146501fe0098a6080b3002c7d6818301d6149c36680b10116004c0c18fad0d9a04bc37d807f124a) (ReplayFast.packedGroup 6 0x8dc16881e323020e1c57d4091800a00041d5857104ae019482e82d30eb624345c88075025619b439987030f160f1c12a407583ba447c0f1840d00321f848854065875615c412b8c6119f6006412382d1026e0952030c5710d2205f406b81311a9a34ac338872b12f9000e00180610136018451c8075149e0186030812501c501860728061000a07540cb80910092192c000869d00ca0b6c090807503ae047428480c90ebe3f9c0a6890f0cfa1a2c343862b173a05c41a5812d02a215e408786750ace004c1fa887b08d904b63af89170ff2243c60b80dd245a347c181844305120a0c15c8809103e07347ab821c82430754048864b0a4e01d40a6813b0c5619d482e82d3016204843b4838702e23194348856707ea11b43dd8ad6824302c4096803902a2214c48c8c9880cb01fc032807f03aa02440008a550eb618ac28a8571121e19d45ee85bd0bee41743bc82d3070e048463280b90acd01860308003891203ac097800310960b6c7d68e8d030904c682e86911a9a3dec28092190031018603081b2825b0b6c0eb811b0072212c60b885713fe32cc1818b43041a053c1538f6c80c301840728a4c80c301842de812d19c2298a096c0610b7a0124002812d193e3b02096c0750b7a019482e875b17c20b4c1c38121025a04fc095c131082104860ee840d143e0f1c70f8df080d31d6c5f08915121a0e445938b91079e2772030c12100c228e4095806101360184024815d077a01240028f51019e387c5ec83031e4e20f45c888551c0216448998a4e80c3012400280010d3a01844a78a4d02ce28dc51d875b121e24544868bdd164e2e441e78069147a171c3f8838f072227744f240698a2a15c42a4816918c2115c1dd8069235d0186030812b8256038a030c1a7000a0124030815d80ea01964a98a530ebe04244874061800214542b88f510a9205a463080cf08ae00641dd829d00c201a403282db071a2c42032ca051932243c48a890d17ba2c9c5c88dd100c901a600c8691243d01964a989dd14b901862b8851503ba03d474c867b1736098439286eb02c5012602480d100920194002800100d2002a024c06500c200140008049149a29dc51a8aa700d22b2c4bf8a990c9607ac5448a1b0ebe0374025890f122a245c60b8881164e1fe432790d708363d5c093819b13821d9c30284650fa204a4480404980ca001400080490eba24545938a3900d2291c6c48a1c8093057404d875d00c205740bf8a67121a2e448f7890f17ba357457a8915164e255c538918905b20c3437b86f912021f54024822282ff0014000806502ba29a4216869106a60c541d481f90b7a0d3c04c832b066e09ac179870310660e141c383c7205e026a0aec001000a0194034817f02b9062e51284c1152501a6348842d057e091c03483b51a9a02341b88343040202620bfc06500c2001432580010396062c0f5817f03df05440e78c9882ff1d744878915121a245c5ee8c17164e2e4457a87f91aba0c9c08882d906060e4c0bf91b5144628bc3438eed127a0eda0bfcd89150628540bf8f570506202477b41eb86a607743b085790cea140c28080992102091c7c041cb944a1d6c48a8b271b122a4c0c5c691012d019603280e31f5a04960958a4c80cb018403284890016000434880eb025e000c49883cd0f161c0c228406580ca0486090814c80cb019451c812500cb00143258065031628dc51d901f148e1a1c5c7875908ce24345c881ca831701940c581d98ebe073e48a8b2704a5072e6b9878b079e0f443ed418b80ca058e3ae812d921e24540018b27200a287a032c06501cb0a8451b406580c2019403f818b0eb1019600080050d9a1a7462b875b121e2e745ee8c1702c6000c6ae8b7914a2287c03285bd01321de413e82d3070e279409f840d20320f1c39e8df080cb1a4418a835305520ecc1d491a10d6e248c37487190e4a49a2030c06101a2018453b8061000a00040e5812d0eba24345c881cf06820c4c06c91ef00ca183474c83a9054a03920e7c12d06820c4c1b886911a9a036421287a8825b0d0418985711ea20d4c0e783b307ea04b42b341cf868215c41a980d2839701843ae8a3903de026a092c1f50135018600281a5017a00040028061024a06ce07181a780fe1d7c0c5c90d15ea00e4058412b80ea298a092c005034a00040308121800e28fa030c1a506820c4c1b8806100320b4412380d900ca3a64098840f0812095c840866f0cca115c263836f01c901861a0831306aa0ecc1988040800f1d74487800314a900160008007000a01840758fad01a2042c0058183025e174c24481590d3a04844998931126e21345ee8f4311921de41c38393031504862448691030604bc2e98ba505b2373416e8121012e02f2090c5090c221e2415887030dce120c0f5859907021eca04bc315085a025c1cf9081066e0c8c38c836a812f0c540d3808b05a211ba030c09714ee025c5368007012e299c002809b00c2293a04bc00700021a7404b8a9901c62af44bf829f149a28d48c9875d17be243c48a891717c22e744138b2711920a341c3892103162b2c37b890121ae113414187cd0f8e20e47bc4097800a001c0008121012e290c08a896b14b21d6c4878915121a2c9c5c88af511ba1a440848deb1dda04ac54e41098b92142464b89de812f001c09080010eba245459380970516)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec7a386fd1a362c54141812189b226c2088c75b121e303460e890d15ea2e4448a8b27021200e451641098dfa000c01c8a2a820300043ad890f181a307448b88c90ff224345c88915164e298c50f8a5914b6401c211823b0dfa1bec6e68ba51bba275429587030bb2224c5f08425070e05e40bd819d149e445c502827502dd03be0eb807f01c602cc08a822d0cfe0b84211875b121e243442b8b9115ea2f243c58c0112ba31fc74f8dfb01020e942918403106a200c20c88291eee315206ec75b121a2e4406e8ac51c8a2ad206ec75b121e303460e890d15ea245459380dd071e0e4416f867f05c21bec378812311420a4415c894d11f2015a075c0c5158a2ad4072c5c3091d03763ad8be1122a24342e185cf164e2e444b58abd04322ad2062c2f7000102461ce8dde800b0c541a98099000a0b9a03ac19f19e901965f4895e80c304144d64059865610aa024c26b013101061b882a90031001e874841b0189001618a81d080030404000400397ba3d1c63f84d48003000405780028003000404d800100060fdc07d8007000900262e18a8e800f000400183f7004a03ec2938a710eba0fec4878915121a2c9c57a8bdd05b2374422686f70df2001c874820b047a368c19687070861001e886890f17ba305c6e882d916ee23d448087e5129a46fc3278a20800b299c28480488003000c057804100060fdc00080fb010a01640128aa08003010400183f7004a03ec55080010ebe245c3fc8327121a2bd448a8b27121e29ec5068a2708360b64874823b240a21bc0258ebf213a1444781820d05dd000600380010082000c1fb80051c3e15fc29e8f05093e098c5fa81dd000a009455080fb0d0e0024206838719ca01cc93f829306161e7c786865f058e153474c8231019e079c1818843107a2c9c57a88170d8622a4288850f09b2258c52a84d3051d016616c9204809317246828428800f01040a6800301f600941fb804115421e140038359153a1d7c48b88c9121a2bd448a8b27121e2f742e186f708c20fec6e88283144e219c16c90e902c20f5c58a40478c761e7c00c8703032e0eda020c3a1000500b6874841b0096059200dd2051429004e1c387f114cd000e01680d1005a000c05e40058252014402c4003800a00b47d680eb025e000c024864b00020464020810b0b92011c07380dd0f9e229445588af16a621b441388810ff6002c3488d2b00c21f840cb81d507b604b433b81850026012c09381030386051c0aa816b1efe423c03986190906350c00d87a508c610dc0af406190da14240ac812f0d2204846a684c920f21b9c0c2848309363d5c84780a903320b644d640478216142416c804703ca22840a0867d1a5608dc1ed8124808f236c42582d9030a2c546c483c7028204943488d2b046d01060008005000600b403c8047001500b60168a69005a29dc0168a3900c200b4024809b0eb6243c4ab804080c300b451c800500c215c40168049013604e43ad890d17223e243ad890d15ea2e4448a882700a2065c5328a21026a08ec6f589c51a3a064408181d3140d01860168a77005a28e4016800300920014000809b00c21d6c48789170ff20194193810914cd019602680478ae214546a6804720f225d44f181bf01dd018608d806114ce255c21040618af2145407a8047009b28842608a70808f1a446a69020808304ec533402d808200b4553401b8036012c11c82af0d8900b60208a4d01c6000c0248005005a0f6c03c81251532286c2e48960805b010400080050092000c5448a4d01c6011c54c85c90a121d7c64b890f14362e7460b81dd046e0d2c80c8b0f0a5e28d40f1843b05b20e1c0168300808f293428a857100ca095c51a905d02620b4c56580750d0e286c0958c990cda24547bd8b27197901060018049008228fc0b3894f06b2001451d875b121e2f7402683db00f20494023404d82ce001451d875b121e2f744a7835901220394023ca3d140614243f885c71a0626aa020c00300920014030814d00821d74487804712c604ec545404780021d744868b91122a2c9c0288059132a0f6c0ea8047009a04b4652405983aa127c115805880830124030814d000600140208111023605342148a8a80830184001800500021d7448a890d164e2e444ca86911a9a011c09090210dce183482e8491008104a62bf81dd093e0144840805903c60b4c20a801880c3000c02480050c96000434e8061032e0f6c3158079024a04dc0a881d7019202c408e8c9901ba14244878917192e48b460b87f90b9610ec32781291ead04de00081d50d3a1d744878915122e2f7444087f91ba20c9c09d818b0d9a04dc0968ce282772e7442387ce826f29e45128a0b17c20e4c4f284b709663a92096c3db03aa140c8408266824b18ac0ea8579021e1d8433a81c30a06061c17a40798c5607542b880790cea3d6448d406180060124002864b00021a7409281d70192018408e85090ebe243c48a8917173a305c59387f9069604dc0a880dd245a10ec0588f570096193c1b2819b025307340968129101504de11b825301260482030c64b075604ec12b806500c24174169807503dd04960018049000a024407281118eba245c3fc8327122a209c48781110242014c08482c914f228947f28191141504866a68019048e0b441a841118eba243c5ce818b02221f3a072c57903ba) (ReplayFast.packedGroup 6 0x16408980ad0046337c1128695033a115c61a8b49211a0b4c14d82610246140400c83571eb5048e7bd82990ce102b600083130682044c08080ad0aa2310c09140ad8002115c22a86af0159048e000834106261adc2a883c50112140c1b78f8e822700041a0831303b60ebc07c81950aa209fc1b641018002271c85c87490d2a310c1f185510d5a2d2202cc00106820c4c348864305520d6c238805880d3000401c80d90eb624345c88003002a2bb4381870515421a4421286e70dd20674191874d011a0c4c66f8269024d01761c78223088a279201cc03900ba1d6c4868af5121e2f745ce801500061a7406f8e6d0b921fc4284838f050e358425b806913c9037e721925e81a700048468073044e0b4c489924f13d6468422c84270fc240048cf87451a7e15bc6328d4c80731d6c48680150072192c06f40cd8002008c112827f033a46a407e83a8816f03b408980b701a500e6000805d0006005418a875b122e1fe44868af502020c9c01c8691024603b4036812719be415c195819d0199049e8d0887b08b1048e000811301da423403980b7044e048a01cc75b121a2e441e78af5121e2f740a48f470071048e927846f01a50406000805d0006005408d834902021a4407680dd00da03cc4c79099033a0446195905682031d6c4868b91029231fc4868af51722243c1e6852315d903b60008071062a1a44191921f20ae11bc0118cdf18f20eca06ec001211a01cc05b822700021214190403998fe2e943b387ff105e157c01c8100819b03b40ad8ccd019901763ad800300ba0374072c0010a2a15c44c989e300e20eb411382d315ae0a6c0ce81fd233e07841e287e10a8e318463a867481bb000c02b89170ff2243457a8c05002a0c9c055912b1d3d02ae06280e480bb000c00a80570eb6245c3fc83270a4e243457a8b91121e1a7409380dd01be03143ad890d17220f3c48b87f9122a2204413890f17ba3d1c63f8ba50ece14ac3ff87e3103620bc438855f106e04040258f41015608d4088805d071e113c3288be08223031410f8f4e8203243457a890f10ae43140d082e1079a3a7c1b38ebb02d9037601c8a22802b29544a9875b121e2e745ee801514a603742e487f10a120a3420e812481bb00543ad80dd122e1fe44868b91122a2c9c4138a1f14a2362452e805f140a012c6f58075847601d4077cf4109ae085206eca53122e23244868b91122a2c9c4878b9d14b208fc5f081df018a2e9450f8d89072e37ac295401580021d6c48a8b270006145400a8a590ae2264c4f1800100e20eb411382d3200e2b5c80d80ad833a02248cf40158eb624345c88ba500ae281448a882714a200543c5878d0e22185c2958a1f106e01fe025823b1e81005602b80151409015e00083490aea16c200ac75b121a2e445d289170ff224544138a1f009601d44c3823b13f1000e00a814d00062b1452d82e1079a37c45164003802a2a9c001801500fd000e02b80150eb62434001864b01be2952001c75b121a2e4448a8b27121e303437e8c1d002a03740018a9c80af005402b807f8eb6243c6068c1d05be295202bc1010c961d6c48680df14aa005602b801514de015c00a8a7700ae0054527875b121e24544868c0d164e2e4457a8c1d0dfa044400180de80af02b403f80e3016603bc08e867f0c960b843ad890f121a228428480de802b015c3258015158a296c4b7875d121e24345c88af50222037e1e682e117222bd406f8d38802b015c32580ad002a2a644bf8a630cfe0b843ad827b0df6243c48a893d11422204284805f1512027c50d8c5d00c228d206fc5291802037a00ac0570eb6243c48a86fb1102048c325875b121e303460e82df04f624345c88915164e316406080d7032e0f3400a4127850208f474f4123981a19fc5ee86fd183a2e7402b80ad14a624f40918125818a1fc41ff87ce824709ec33f864b14a2111c62e805f140a287c030c20f12a207144bc405f80020d4c0ee83490af2125c33a4057818a02b43ae890f121a245c5ce8bdd17222bd44648057158a2ad452d896f1b0e2a4487983cf1b9a2e941708e9f1bf61c143bc8361133a018202bc75d121a2bd448a8b27121e2f74056812515322af44bf8a630cfe1bc47a386fb05c21bf402f82230246228447d80570f9904963ae890d15ea2e4448a8b27121e02b433f81ff18b21bf403580dd05be000c7f682e101bf32ac3ed40dd818a1d6c48b88c9121a2e4448a8b27121e2e745298a59047e296c62c8ba517c21bc41cb81df0a5502b605680b580fe038c058822d1c5d02b63ad890f122a24346068827164e2bd460e80ad14c62b1451a8b3305c219fc11d86fd162a048c1968d1b11420f2c26c841f016a271430281770f2d02b63ad890d1722037406f80ad024a293a056ce010c1a14542b883410159037e3ad890f181a30744868af51722037406f81110002037c4868b91122a2c9c4138a1f14b6049c1198c591f1208ec37e8197140a27140c88a50815b02b42a44127922a2c9c50f8d8906122972092c95705be29ba088c21705be3e246c382e1079a3a7c29189ff0805037e28a8571068215241a980ad9e7602b206ec0ef0eb6243c48a890d180a30345938b91183a040406e8a6314b2296c7c486fd1b9a037c4ea41018eb6243c6068c1d121a2bd448a8b2717ba04040888abd07d228d4599867f05c2)) (q (ReplayFast.packedGroup 6 0x27e00783a1029a0fcc0074093944a0d1c505408f867a2892042cd930001020e4ef806981562a3a007c003001e2b52032c6e70dd20c8c19c85052195015619f8150801f003c0018023867a02c2007c0010006003c01180551c32046c119805d92c601662108a8a80ab0004011800f00060ccc70c8fa903ba0144023911f081e0e1c84683c700aa140c65290f4808f000411982d105a6016404c804724f2064a02cc3550621008e000800f00060ccc70c8fa90af207740288143021e08dc1688411081e0e1c84683c700aa3e0a007c00300463ea4034802301061a740018e190eb2243c5ee8065122e23247d4811b040e24345c88c7f1e8e0f3c5d287b320560ccc02e8001062603dc18e8227001e000402c8487075e0402041c0031f5238643ac8a9d121a2e445d289171192243c42b8bdd181a046c60e8a551e8e0f3c63f87b320561f141708dc680d31d6454e8c05049602ac1a3894a80bb243c4b1890d17222f747a38c7f24520172011c0031c32046c3ac8fa900ca092c0114065867a28aa011c0031c321d644878b9d06662f7404e8065010a3d1c011869d121a2e4463f8e790c1a01a4041805d0dee47ca041ccd10ba6020c512405d80ba1de2043c001131e01b406e40698002000c70c83330d2203b406e908d04f203cc11287bb2406024a011c759121a2bd45c88915164e243c6068085183a008c55a81091579008e00080031c321d644878c0d183a03041998bdd013a24345c8811b010a3d1c04f8e790c1a09ec034870300461d043739063064601cc169840480d3361c043878a80470c54034808f004611b42b7810f2401023e18a8093011e1b9a04ec001062a014402b8575201642fc0db837b1e763d5404e827a813f03146068c1d173a2b1416b809f153219fc37e893d0a6e1bec2c14093862a0cac1fa80a4811f1a5c65180a480d30c540498335067201a424c40878c2a0b52042c207000501be295839680d30a548494059800215442a686af08aa07c2023c001069203540ee82d105a60b142058019037a0d5c09e819301e6132a004c5c90011001e21281572402056a001c0070006026a015c0e50299000e003800300370e840a64007803629a4000802b0036021c0018753000e18a402385150ae231c44c992350172278a023c003003600ac01280fb149e1d7c48b87f9064e243c5ce890d016a29c453382b714ca1a1c37c85091a06052c29740078056006c00180250eb6245c3fc8327000603ec3ad890f17ba245c464890d15ea24545938a4f14da3d1c538800714c900ae00d8a690056046c00d8003004a03ec0378085000603ec3af890d14e2299c343850919a900ae043801b14d2000400180fb0eb6243c08d803d12ae277c533401b80060094034801b15421d7c48a890d14aa209c5938af514f6106c50690e9051e289c1e5823b009627e200dc00300b201a4043802501f6039431481f70ebe243c48a890d122e209c5938af50ff20c9c015801b05c2023c34389010a12144453c925f078e011a047c2e1173a28bc5418a9304761724284853101764064047909d0482036c14282908037282c284801a8057227c5ce8a5d140a294450f8a530d0e08ec2e485090a5e14c449e9019213a090439a80db050a00aa00dc2e1003502d62108a0a80b301a40018025016a295454e875f122e1fe4193890d15ea243c5ee8f4715420a3c513823b00b1001e1708006816b0e8400140698002000c01280b504660e84550875f0d0e01a448640b58236021c001802501f6032c02b8aa10ebe243c48a890d122e29545ee8b2715ea23241708963153a02d453d40cb8006009407d80850ebe245c464890d15ea2454593890f17ba2e740658b670841032e4af8a93151e29e417080b59e8e001a042c9530109021e1f98002810b1084529406f800215fc3a98629217e31c491a8c4080d3000c07d83a1010a22dc40b400380062f64612403980021a4421286e7033a1d3404691a119bd00ce24e8114802b0474071811506ea1c1424e4003816a00e400a8a6300061a7451a8069153217240198aa7146a08ec1708a990a122a24028875f121e24345ce88a115ea14bc33e808708721adc0818209015a427450d4069802a000c5318aa7146a08ec17080570eb637c448a890d07920f2c4138881164e2bd403780868073005453180030d3a28d401c8033154e28d411d82e112fe2a24028875f122a24344138881164e2bd458a808707920f2c0818069015b00040ee83490af2050a037ca89146a08ec4bf806994360704120810500960a144e283b109b2134423f4033953208ec170897f157a0b5c3ad8df117c2245448b83c907960e441c78b27119201644f284b3096e194c6b080331ba901663ad8915164e157c0658121225d00e601c80e501b2016201cca3505c237c41e483cb154e28d43ad89151102209c55e823b00ae286c54481c10482012c1428c1b1389005601c801500061a7403480ad00de02143ae890f121a2e745ee8b9115ea258c10b80df0b9239b43f8852f096e0172037c00100061d744868b9101b24754381811300de0ebc07c85f704fe03c42a88455033a467c356874c82270004089845708aa09b40ce86af233e14fc613411380020acc0898c430aa2153c82e86691ef5044e00082b30d6e089c82e830e815b1d744868b91079a12ba02cc0010682) (ReplayFast.packedGroup 6 0x2f841c3815b19a6327403ecca70225004628a80d5008a10b407b856d025a09bc13580108033000c02c809501aa01f406c89bb01d6353400c907901e202240af80ed0292329c04886eb09be4462075c09502720f6c10d407d8012000c70c875b121e303460e809f00fa2f8403c80091c321d6c60280a300060d6407586fb01f205e448b88c90ff22454593811b0156196c5998a1b151211dc794411b942207a453f40a3946a02ac515407d8006027c0048e190eb6149c2de85c30b9a173c03e857114fe2ad45158abd1422020e37e80a280f301e4184407d8a2a000c2a48cfb01d201cc83c827302723532039c14b00e609ac22d406f805e299a02cc3d904e204f2017c5090b92000c1ac875920763584487828d005e12dc02c406586f60de4090808300e5012606a83130e99008e34c840680130124004800300ca0b3c03e802315aa03ec08d875b121e258c4ef8a8a80cb01940374001828a0002062c0c503d9028e06280a282c30bf4000415f894a00020aec42f0001056e24a800081ff03fc0004157894200020a7c5210001052e2ad80008293139c0004147818a0c920a1cd65000105060d48000827f08cc000413d91ce000209dc27f000104e61178000826f310c0004135979a0002044c089000104ce0ce80008263264c000412d99f20002095cb7b000104a69708000824f3f1c000412396760002090cfd50001044e0c68000821b43440004109a1320002082d08d0001040685f800081f303144d540f79ffa000207ad063000103ce70d800081db24fc00040e981f20002070c0f30001037e577800081b70c7c00040d585d60002065c0c501c102961d18000812b0e6c000408f862e0002041c227000101c61a4800080cb000400480fb00060194175817300e101f600080770e860bac07b909b1f8e27ec85e879317e50196011809b07e60022024c0230135010606c805c8013008c04d8009010500f6000831505d61a442168d2b00ca20cc23786e303f1002602480030012008c01e8ad50eb62454593804100fa03644ca808580020bac34882c325c2266a03ec0010af203dc85f851501ea115c1f6403d80020124004802300e200f4534405d80ba0002024c04900df008c534405d808e02346b24049800600240118ad50eb624345c8804900ba1e2c38191890d224084002405d95aa000c1e3804d00020bac2168fab00090126011800915aa1d6c4868b91009201743c5870323121a44032405d94ce031456a875b122e23244868b91122a2c9c4878b9d00060d645368a211b12174c0ef838907a601bc5f040498002000c01180f7054642fa01ac09900510026011809b0092002401a804180ba008c15b40358002008c56a8003008200d45f040498002008c004800301ee15fc024800105d6417413d83a313f609ac80d8c9d106601f421a9182809300042bf80f7000649642a980f11e761e9413d403584f60e1c21680350051010602080028053000417580288083000417585bd04f600a62168047005100d60248cf88013008c08d8035010a0024020408580020304011803515aa000c175808517c20e1c5c38ca706fa327461c8d84810b00042de85c309422a7201ac023006a00c4041c02314ed00d6000800300460bac07b803500020de41bd827b00e610b412740358002030418984a10346036479d874d076600d47aa81bb0c72138c245407180120176011811b008302945334029811a00d40208323005100c613d80030062011e000842d008d00c60008759121a2e44001842d05d602340188cf90ada2ffc1e38c0307de1e2c0fc81bd0e061b941958085066d011e1398ad90d32124c7fe403180021d644878bdd00060e1c7fe903b05da16f425d40238002000c44280010062000c59d811d06920bac1cd831b019e008c06d82fa80470004001839b05d6011c1a48fff0636025401880e300e20c6445d808d0e9a008c06c875f013e073a018c0010692000c175839b0636033c59d811b0062020c0ee81e308160f6c11b805c81071d644878c05173a020c3e7895e80630004023800307360bac1a48fff06360254074845300e20c6445d8b3b023602341b7874d086e118c06c809f0aba11ac01883b3003216f414e81eb0002000c06c809f05d60e6c18d80cf0d3a1d644878915173a2c9c047903b0a621ce406583bf1469032e0628917119224345c88915164e243c5ee8b9d11ba077c1c488d106c102e648a8b271512288c6c48a82811f000c5128a991b122a4c04f80d880b32e745ee8124808f016401180010006221402c834916760e6c08d80510172077406a81e30816023c1ed8237021a011a05cc759121e301405c40598002000c59d83490736016405880b3023a0ad43af890f181a2e7406580db83ba078c20583db046e0532065c00101920474001839b022a0b0405d817102661bcc1048321019e1efc29b850b0a1a175448240bb8006027c0a640598002000c4428b3b06920e6c08d80510ebe243c60280b903ba03540f1840b07b608dc4b18059008d02e65ce827b0172020c5b3895e810710840418a9881730004001839b085a027c5778ad9154e0f1c04690f50c1a022a04fc001062a0e6c175825a801f07240004003801e2b54001400f8006386400180230006027c047800f023603ec2e480a58a1235840178420813f027c001805713ed))) (q (q (ReplayFast.packedGroup 6 0x14240da400d800612247d6800f030606140dc800d01ce02f4080815701ea131417c401180060884002400f8006003c00980030022003c7d68489030a02f4001800b0006030c02f80e7023200dc7e740138036002a008c003001e069405e400f801e000c008809f01790046001800a801f000c0c18fad091206e40078003000a002408585d3079a030c33f8119006e031c37d92891392108c37e850d07220a0c14887670fca37344998937109a232429b8ec30195003e00181b90912060c7d68185001a039c05e800500e20272006c003000a0024061842304760f3419d886f1a22212c686870f17ba24cc37e86fb1e8e31fc155400980060562002c12f0007000c007809a800700140078003001a03ec00480d5229a243c5ce801101fe033c3e78a668023003c0068009229a243c5ee8005002603ea002c00f14d200246a58003001a001406a80630a2a053c09b85511ad603fa007c003001a0f7409e8135012a001400480d5004a0e8400780fd0276036c0938bd501421e7c0f18e6511bd003e006802500060f7409e813501f60014004800f030206bc6c5801f0042050400b82770112049a007c09501aa10340f182d31b5a028406d80e918690036006809b001200340a8800f00aa1d7c48a8b27104e038c0028003012a02c4129823b00b200ec00a80c904820b244be8053009e3532007c00d01360034004800500aa038c008800f04ca00ac019400f800602c411d8095001203541618129057a082400780da80230034004800500060154071802d00220762006c00d00123862006c00d003200c400c8009004600343ad890f17ba2e74002800301aa0364017805c80470064006875b000a008c018ca770eb624345c88915164e243c4ab8a7123121a1c667806b07aa0aea011c90f17ba2e74004800301aa0b0c0948d07004600be3f883871c3a03fa011c6911a5610b400d803d04de11bc0fc84bf01ed006600c800d009a29da00cc00d000a000c011801914cd008e006875b121a2e4448a88270012000c53b8a21140e299c0088a651f12012c1a28deb047609344f48b64801b000c011875b007e003404a8915164e209c00480d50062192c05c802f146a2b2c0e0823b21ae106c10486f90322036c4e280cf020e3022017c02f0eb6245c3fc890d1722245459388271bd600d40258074806b24345c88915164e28bc8f0895d083606aa018c03f0eb624545938035004600fc0178030807f008c0018005005e00ee04f8040805f00243ad89170ff20c9c4878bdd173a000c1ac85c90a121fc42108f331a0612dc07c40238eb600bc01180a7154d00b618980d90092053c09b80650aa1008e3ad8005005e00340118009122e1fe41938915164e3014072803b014602e401a804b00121d6c48b87f9064e232448a8b27180a02ac2b4802d159500ee3ad8915164e00c401ac8dd157900c63ad80b9001a002448b87f9064e24545938827006228d4565804b0476435c37b86f90ad20c1c7a0403180061d6c4868b91122a209c1ac8ba51bd63734295808107e220dc41a888f00fe2454593890f11ca28bc8da818e805f00243ad89170ff200141938031005e2a645458003144a1d6c4868b91122a209c04f8f8914f2012c7f28deb068a27e2017c005006a039401740358032000a017c00500121d6c48b87f9064e000c04a890d172224545938827180a027c05182c3025200d40178a7f047637ac1a2804b01dd00d60e0820915ae003c08640318006002450d8a0b005e28440728018805f1a440018c050156025c00cc0d90109003648a8b270012286c0e38a14800b00140a68009000a0544006811d0006006401280550ebe03ec2848171121e1cd45ce80b30ea601dc08a82fb0b7e1bd40218f328033001400c809a803700d4052802e8033001400c800501c6002400d80550ebe243c48a890d11022e44002800d0006047404a802f0a1202cc33f88a105c600240a88b9d052e24f436681d71f12108c1a2876700761e9c2e58441018a2544064402f81aa10b403d803480371b3400280e3001a047408a8067007e02ea006c0050136001400d8005001a0066004815101c602c41298b27122a33a2006c0050136001405880030476002402a8019004a038c059815103ae0d643ad890f122a2434211889f104e2c9c5c88b7109ae0d14302852b029a21dc41b80791e8204540258611179205d4234894d001900660128003002200640228002805340840ae9079048e0524074805a800b0fcc002827a80470024049818b1531006618980d5012a0364024815f194e008a002c019000a00a40178a8a8053000c2168031005201f404c40318062000c023808d085a001404a808b01be18341e390f5154d001600c806900de000c2168073000a01f6052826b025901ce034803194ee006401840698eb2243c3da80030032027c039890f122a243448b8bdd164e2e443fc8779051a00640348009018200bc05a80d701262a645488a2514f2065c7c4804b1e522752034c759005e30144af8069153101ce001809f001217242e185cd0b9e257c505809315322a44512875b010629e200cc01900e629a2022c0d50626011421680f700fa04b2039c0190006035428a80bf0ae204c416180910b7a3d442a480730d320bc41398d2b011e327205fc0030022006405f8091801206247d2800301aa) (ReplayFast.packedGroup 5 0x35d2007c0d50dce05747ca8247223203cc02d40018006034400180bd0006002c0028003001a0614003800f0216172428484891f5a004400981b9023201441e6823b0002039c025833b10de27f442588211aea36c2000c003000a042c2e4850903ba15e400080150c1a19d43b0850305e9004e001800500121b3408585c90d3a3eb40c186110f1206b41468119126e0e444f288c91d6100460018185000e003c08584891f5a00440dc811900a2004a00ac009079a01c40ee80ad0206043c7c982371096343416888a108220e1c0f9401380060024002823b079a142400980e7067621bc4df884b0d162e7442b8ebb11a9004e002807103ba02b4081810f1f2608dc42582d117ba34a42084011801200140018fad0e221c3c0068691030a001c007810b0b92142424481830c2202ac4268d0d0f9e14bc21c86b7041206e411d8d391f2621fc08f82cb03f5003e00180d1000602f40018489001a039402b81b9030600440734007800602f400180d10006001c04f800a800f000c0058003000a0024244800f021600340c2869d1f5a1b3434881b904760f340038aed1a2224c4199833b17ba215c0738e6d1d76017c4f284a701ba004c03680e102660424088400780060034348800f030a0c547d687030e1e1c4401c86e90dce10943a2825106720c8c00a835300be034c1a78007075100560018009000a041424483cd0372042c18a81830ba6004c073886f109621446868bdd10ae23240a38f4706ce3b0c30683a5016e200c06680a902a5004e0388086801f000c00681a500ae060c00780e68023000c0c2833b04763eb41e68e291a22213c686870f0e22209c4998c7f0102046441d8026801f000c006800f0076002a007c0050006061419d823b1f5a12240dc83cd1c523444425884f1a1a1c3c3888857104e24cc75d8c7f138a064408c400d80060344006800301790036001800f002e0034008800b0006001400480370232042c28485c901860614325867f0032039c0098d911e661bec17280151155006604a817d00b201c43b085010361005e001800d002202f400180790015005644080608023003c00880050006042c28485c9018606e4009c00302164a2408c40118006003409f80e70912030c33f8fad03720f340c2823b10de213c4138b271a361c0c08c80c10f320642006c0050012000c00780c31f5a060c008800d06b2035404a80130216097c452891f0df61bf409240138006060c30880c30cfe048c0738185067608ec0098703017a0014004800300521d040c2812301ce025406a8515015604640af8825009635d2009d0230f110036001800f03063eb4308800d0216)) (q (ReplayFast.packedGroup 3 0x2bc00180d10006002c0008095001e0354003800d00b2001400480111a9a1c5c0ea8729185606c433c8071022d004602c8691012a0354373902102ba25f412383fd07f214042488160801300340038001001e00143488095058604a4683814302fa00246a683db03aa1ca406f840d0cee0554393929705e9002602c815d12fa091c1fe83f90a02016c0958676800b000c0028009012a042c2e4850901aa0d647d681830c22097c452891f118600743f8865502f203e2007c00301a2000c0058003017a000c000800d030a048c07386910232012c0038fad01ca060c308823b0676003c3818d4d0f1203ac4998ad7104a) (ReplayFast.packedGroup 0 0x6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h43 h44 h51 h52 h54 h58 h59 h61 h64 h84 h91 h100 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),(R Z4015 u84 84),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1625,Z2376⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3656,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),(R Z4106 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2493 57)⟩,⟨⟨Z473,Z3835,Z473,Z473⟩,(R Z1291 u58 58),(R u120 Z2045 120),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R u70 Z661 70),Z3938,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2265,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,(R (R Z4035 u32 32) u84 84),Z876,Z876⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3703,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),(R Z4127 u43 43),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1900 u69 69),(R u54 Z2548 54)⟩,⟨⟨Z532,Z3874,Z532,Z532⟩,(R Z1321 u122 122),(R u121 Z2106 121),Z2847⟩,⟨⟨(R u7 Z697 7),Z3957,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1511,(R Z2302 u61 61),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z948 u84 84) u91 91) u115 115),Z4054,(R (R (R Z948 u84 84) u91 91) u115 115),(R (R (R Z948 u84 84) u91 91) u115 115)⟩,Z1701,Z2430⟩,⟨⟨(R u65 Z403 65),Z3757,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z577,Z3900,Z577,Z577⟩,Z1389,Z2154,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z732 71),Z3977,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1531,Z2331,Z3351⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3599,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,Z4088,Z1031,Z1031⟩,(R Z1745 u100 100),Z2465⟩,⟨⟨Z442,Z3791,Z442,Z442⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1991 71),Z2739⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,(R Z1450 u61 61),Z2215,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z787,(R Z3995 u43 43),Z787,Z787⟩,Z1570,Z2356,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,(R Z4020 u100 100),Z845,Z845⟩,(R Z1635 u128 128),Z2380⟩,⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),(R Z4112 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1869,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z496 u43 43),Z3841,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1295 u58 58),(R u57 Z2070 57),(R u51 Z2819 51)⟩,⟨⟨(R u70 Z670 70),Z3943,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R Z2273 u100 100),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3514,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z892 u84 84),(R Z4039 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z368,Z3710,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4132,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1909 6),Z2570⟩,⟨⟨(R Z552 u44 44),Z3878,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u27 Z1344 27) u59 59),Z2122,(R u120 Z2895 120)⟩,⟨⟨(R u7 Z704 7),Z3961,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,Z2309,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u52 52),Z4060,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1710,Z2434⟩,⟨⟨(R u65 Z411 65),Z3762,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,Z1958,(R u120 Z2684 120)⟩,⟨⟨Z583,Z3904,Z583,Z583⟩,Z1413,(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z752,(R Z3981 u84 84),Z752,Z752⟩,(R u27 Z1545 27),Z2335,Z3375⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3611,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,(R (R Z4092 u32 32) u43 43),Z1037,Z1037⟩,(R Z1768 u43 43),Z2472⟩,⟨⟨Z450,Z3809,Z450,Z450⟩,(R u57 Z1235 57),(R u71 Z1999 71),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,Z2219,Z3098⟩,⟨⟨(R u1 Z795 1),Z3999,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1582 u91 91),Z2360,Z3422⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3479,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z4024,Z854,Z854⟩,(R Z1639 u128 128),Z2385⟩,⟨⟨(R u71 Z312 71),Z3680,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4116,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1881,(R u121 Z2519 121)⟩,⟨⟨Z513,Z3860,Z513,Z513⟩,Z1306,(R u57 Z2083 57),(R u51 Z2824 51)⟩,⟨⟨(R u70 Z677 70),Z3947,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,Z2280,Z3254⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3521,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,(R Z4045 u84 84),Z898,Z898⟩,(R u65 Z1682 65),Z2419⟩,⟨⟨(R u1 Z377 1),Z3733,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4138,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z559,Z3882,Z559,Z559⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2140 u44 44) u58 58),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨(R u71 Z717 71),Z3965,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1520,Z2317,Z3327⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3578,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1004,(R Z4078 u100 100),Z1004,Z1004⟩,Z1724,Z2450⟩,⟨⟨Z424,Z3778,Z424,Z424⟩,⟨(R u120 Z1198 120),Z4167,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u7 Z1968 7),(R u54 Z2704 54)⟩,⟨⟨(R Z601 u5 5),Z3908,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1422 u84 84) u91 91),(R Z2168 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z771,Z3987,Z771,Z771⟩,Z1550,Z2340,Z3382⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3633,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,(R Z4097 u32 32),Z1045,Z1045⟩,(R (R Z1797 u100 100) u115 115),(R Z2482 u128 128)⟩,⟨⟨Z457,Z3817,Z457,Z457⟩,(R u121 Z1260 121),(R u71 Z2004 71),(R u54 Z2758 54)⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,Z2250,(R Z3102 u122 122)⟩,⟨⟨(R u1 Z804 1),Z4005,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1586 u91 91),Z2365,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z4030,Z863,Z863⟩,(R u1 Z1649 1),Z2396⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3696,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1889,(R u121 Z2532 121)⟩,⟨⟨(R Z526 u91 91),Z3864,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1317 u122 122),(R u121 Z2098 121),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z688 7),(R Z3953 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1505 u32 32),(R Z2297 u61 61),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨(R u51 Z905 51),(R Z4050 u32 32),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1693,Z2424⟩,⟨⟨(R u1 Z386 1),Z3742,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4144,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u54 (R u6 Z1925 6) 54),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z566,Z3886,Z566,Z566⟩,(R u27 Z1379 27),Z2144,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,(R Z2327 u125 125),Z3335⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3593,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4082,Z1022,Z1022⟩,(R Z1741 u100 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z433,Z3784,Z433,Z433⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1977 7),Z2712⟩,⟨⟨Z612,(R Z3914 u32 32),Z612,Z612⟩,Z1428,Z2204,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z778,(R Z3991 u100 100),Z778,Z778⟩,Z1562,Z2345,Z3388⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),(R Z4102 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R Z2486 u128 128)⟩,⟨⟨Z466,Z3824,Z466,Z466⟩,Z1274,Z2022,(R u54 Z2762 54)⟩,⟨⟨(R u6 Z647 6),Z3934,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,Z2256,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1618,Z2369,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z835 65),Z4016,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1627,Z2377⟩,⟨⟨(R u71 Z301 71),Z3658,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4108 u100 100),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨Z474,Z3837,Z474,Z474⟩,(R Z1292 u58 58),(R u120 Z2051 120),Z2806⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),Z2268,(R (R (R Z3210 u118 118) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,(R (R Z4036 u84 84) u100 100),Z878,Z878⟩,(R u1 Z1658 1),Z2411⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3706,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),(R Z4129 u43 43),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1901 u69 69),Z2551⟩,⟨⟨Z538,Z3875,Z538,Z538⟩,(R u27 Z1333 27),(R u121 Z2107 121),(R Z2858 u115 115)⟩,⟨⟨(R u7 Z700 7),Z3958,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,Z2303,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),Z4055,(R (R (R Z949 u84 84) u91 91) u115 115),(R (R (R Z949 u84 84) u91 91) u115 115)⟩,Z1704,Z2431⟩,⟨⟨(R u65 Z405 65),Z3758,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z578,Z3901,Z578,Z578⟩,Z1390,Z2156,(R u121 Z2937 121)⟩,⟨⟨Z735,Z3978,Z735,Z735⟩,Z1532,Z2332,Z3352⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3602,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4089,Z1032,Z1032⟩,Z1746,Z2466⟩,⟨⟨Z443,Z3792,Z443,Z443⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1993 71),Z2742⟩,⟨⟨Z622,(R Z3919 u43 43),Z622,Z622⟩,(R Z1451 u61 61),Z2216,Z3086⟩,⟨⟨Z789,(R Z3996 u43 43),Z789,Z789⟩,Z1575,Z2357,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z846,Z4021,Z846,Z846⟩,(R Z1636 u128 128),Z2381⟩,⟨⟨(R u71 Z309 71),Z3665,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4113 u43 43),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1874 u5 5),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z501,Z3854,Z501,Z501⟩,Z1297,(R u57 Z2072 57),Z2820⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,(R Z2274 u100 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3515,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z894 u84 84),(R Z4040 u84 84),(R Z894 u84 84),(R Z894 u84 84)⟩,(R u65 Z1675 65),Z2415⟩,⟨⟨(R u1 Z370 1),Z3712,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4133,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),Z2571⟩,⟨⟨(R Z553 u44 44),Z3879,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u27 Z1345 27) u59 59),Z2124,(R u120 Z2904 120)⟩,⟨⟨(R u7 Z706 7),Z3962,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,Z2311,Z3321⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨(R Z975 u52 52),Z4061,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1715,Z2435⟩,⟨⟨(R u65 Z412 65),Z3763,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4161,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u7 Z1962 7),(R (R (R Z2697 u84 84) u100 100) u115 115)⟩,⟨⟨Z590,(R Z3905 u84 84),Z590,Z590⟩,Z1414,Z2165,(R u121 Z2944 121)⟩,⟨⟨(R Z760 u32 32),(R Z3982 u84 84),(R Z760 u32 32),(R Z760 u32 32)⟩,(R u27 Z1546 27),Z2336,Z3376⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3613,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,(R Z4093 u32 32),Z1039,Z1039⟩,Z1783,Z2474⟩,⟨⟨Z451,Z3810,Z451,Z451⟩,(R u121 Z1249 121),(R u71 Z2000 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3923,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1456,Z2220,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u1 Z798 1),Z4000,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1583 u91 91),Z2361,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3481,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z4025,Z856,Z856⟩,Z1640,Z2386⟩,⟨⟨(R u71 Z313 71),Z3689,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4118,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,(R u121 Z2522 121)⟩,⟨⟨(R Z521 u91 91),Z3861,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1307,(R Z2086 u43 43),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z679 70),Z3948,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,Z2283,Z3255⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3522,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),(R Z4046 u84 84),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1684 65),Z2420⟩,⟨⟨(R u1 Z379 1),Z3735,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4139,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,Z1375,(R (R Z2141 u44 44) u58 58),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z720 71),Z3966,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1522,(R Z2323 u125 125),Z3328⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3579,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z4079,Z1013,Z1013⟩,Z1725,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z425,Z3780,Z425,Z425⟩,(R u120 Z1204 120),(R u7 Z1973 7),(R u54 Z2706 54)⟩,⟨⟨(R Z602 u5 5),Z3911,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1423 u84 84) u91 91),(R Z2169 u122 122),(R u121 Z3037 121)⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,(R u27 Z1552 27),Z2341,Z3384⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3635,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,(R Z4099 u32 32),Z1048,Z1048⟩,Z1800,Z2483⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,(R u121 Z1261 121),Z2005,(R u54 Z2759 54)⟩,⟨⟨(R u6 Z641 6),Z3929,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,Z2252,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u1 Z811 1),Z4006,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1614,Z2366,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z4031,Z866,Z866⟩,(R u1 Z1650 1),Z2398⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3697,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1105 u118 118),(R Z4123 u43 43),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1890,(R Z2537 u115 115)⟩,⟨⟨Z527,Z3866,Z527,Z527⟩,(R Z1318 u122 122),(R u121 Z2100 121),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z691 7),(R Z3954 u32 32),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1508,(R Z2299 u61 61),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3550,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 (R u27 Z907 27) 51),(R Z4051 u100 100),(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1695,Z2425⟩,⟨⟨Z391,Z3746,Z391,Z391⟩,⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),(R u51 Z2607 51)⟩,⟨⟨Z569,Z3896,Z569,Z569⟩,(R u27 Z1383 27),Z2145,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1528,(R Z2328 u125 125),Z3337⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3595,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4083,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1742 u100 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z434,Z3786,Z434,Z434⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2713⟩,⟨⟨Z613,(R Z3915 u100 100),Z613,Z613⟩,Z1431,Z2206,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z781,(R Z3992 u100 100),Z781,Z781⟩,Z1563,Z2346,Z3390⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3652,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1056 u69 69),(R (R Z4103 u43 43) u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1822 u52 52),(R Z2487 u128 128)⟩,⟨⟨Z468,Z3825,Z468,Z468⟩,Z1275,(R Z2034 u56 56),(R u54 Z2770 54)⟩,⟨⟨(R u6 Z650 6),Z3935,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,Z2259,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z828 65),Z4012,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1619,Z2371,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z837 65),Z4018,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1630,Z2378⟩,⟨⟨(R u71 Z302 71),Z3660,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),(R Z4110 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1860,(R u57 Z2497 57)⟩,⟨⟨(R u27 Z477 27),Z3839,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1293 u58 58),(R Z2059 u100 100),(R u51 Z2817 51)⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),(R Z2270 u100 100),Z3211⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3510,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,(R Z4037 u84 84),Z880,Z880⟩,(R u1 Z1659 1),Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3707,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),(R Z4130 u43 43),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1904 u69 69),(R u54 Z2560 54)⟩,⟨⟨(R Z550 u44 44),Z3876,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1336 27),(R u121 Z2109 121),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z701 7),(R Z3959 u43 43),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,Z2304,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z950 u91 91) u115 115),Z4056,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1705,Z2432⟩,⟨⟨(R u65 Z408 65),Z3759,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z579,Z3902,Z579,Z579⟩,Z1391,Z2158,(R u121 Z2938 121)⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,Z1533,Z2333,Z3372⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3603,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,(R (R Z4090 u32 32) u100 100),Z1034,Z1034⟩,(R u51 Z1749 51),Z2468⟩,⟨⟨Z446,Z3803,Z446,Z446⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1994 71),Z2745⟩,⟨⟨Z625,(R Z3920 u43 43),Z625,Z625⟩,(R Z1453 u61 61),Z2217,Z3087⟩,⟨⟨Z791,Z3997,Z791,Z791⟩,Z1576,Z2358,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,(R Z4022 u43 43),Z847,Z847⟩,(R Z1637 u128 128),Z2382⟩,⟨⟨(R u71 Z310 71),Z3666,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4114,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,Z1300,(R u57 Z2074 57),Z2821⟩,⟨⟨(R u70 Z674 70),(R Z3945 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,(R Z2275 u100 100),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3517,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u84 84),(R Z4041 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,(R u65 Z1676 65),Z2416⟩,⟨⟨(R u1 Z373 1),Z3713,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4135,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u54 (R u6 Z1915 6) 54),Z2577⟩,⟨⟨Z554,Z3880,Z554,Z554⟩,(R (R u27 Z1346 27) u59 59),Z2126,(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨Z709,Z3963,Z709,Z709⟩,Z1518,Z2313,Z3323⟩⟩,⟨⟨⟨Z162,Z3575,Z162,Z162⟩,⟨(R Z976 u52 52),Z4062,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1716,Z2437⟩,⟨⟨Z417,Z3775,Z417,Z417⟩,⟨Z1191,Z4165,Z1191,Z1191⟩,(R u7 Z1965 7),Z2700⟩,⟨⟨Z596,(R Z3906 u84 84),Z596,Z596⟩,Z1417,(R Z2166 u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z763 u32 32),Z3983,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u27 Z1547 27),Z2337,Z3378⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,(R Z4094 u32 32),Z1041,Z1041⟩,(R (R Z1795 u100 100) u115 115),Z2476⟩,⟨⟨Z453,Z3811,Z453,Z453⟩,(R u121 Z1251 121),(R u71 Z2002 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z633,Z3924,Z633,Z633⟩,Z1457,Z2221,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u1 Z800 1),Z4001,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1584,Z2362,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3483,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z4027,Z858,Z858⟩,(R u1 Z1644 1),Z2390⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3690,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4120,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,(R u121 Z2523 121)⟩,⟨⟨(R Z524 u91 91),Z3862,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1309,(R u121 Z2093 121),(R u120 Z2834 120)⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1500,Z2289,Z3256⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3524,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z902 51),(R Z4047 u84 84),(R u51 Z902 51),(R u51 Z902 51)⟩,(R u65 Z1685 65),Z2421⟩,⟨⟨(R u1 Z383 1),Z3737,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4140,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),(R Z2591 u122 122)⟩,⟨⟨Z563,Z3884,Z563,Z563⟩,(R u27 Z1377 27),(R Z2142 u58 58),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z721 71),Z3969,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1523,(R Z2325 u125 125),Z3331⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3589,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1017,(R Z4080 u43 43),Z1017,Z1017⟩,Z1727,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z427,Z3782,Z427,Z427⟩,(R Z1210 u84 84),(R u7 Z1974 7),(R u54 Z2707 54)⟩,⟨⟨Z609,Z3912,Z609,Z609⟩,(R (R Z1425 u84 84) u91 91),Z2202,(R (R Z3050 u91 91) u115 115)⟩,⟨⟨Z775,(R Z3989 u32 32),Z775,Z775⟩,(R u27 Z1553 27),Z2342,Z3385⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3641,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),(R Z4100 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1803,(R Z2484 u128 128)⟩,⟨⟨Z460,Z3821,Z460,Z460⟩,(R Z1263 u91 91),Z2011,(R u54 Z2760 54)⟩,⟨⟨(R u6 Z642 6),Z3930,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1465,Z2253,Z3158⟩,⟨⟨Z814,Z4009,Z814,Z814⟩,Z1615,Z2367,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,(R Z4032 u84 84),Z868,Z868⟩,(R u1 Z1653 1),(R Z2404 u43 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3699,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,(R Z4124 u43 43),Z1110,Z1110⟩,Z1892,Z2541⟩,⟨⟨Z528,Z3868,Z528,Z528⟩,(R Z1319 u122 122),(R u121 Z2102 121),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z694 7),(R Z3955 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,(R Z2300 u61 61),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3563,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4052,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1696,Z2427⟩,⟨⟨(R u65 Z396 65),Z3755,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4146,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),(R u51 Z2610 51)⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,(R u27 Z1384 27),Z2148,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1529,Z2329,Z3339⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3596,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z4085,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1743 u100 100),Z2462⟩,⟨⟨Z437,Z3787,Z437,Z437⟩,(R u57 Z1225 57),Z1979,(R Z2726 u61 61)⟩,⟨⟨Z616,(R Z3916 u100 100),Z616,Z616⟩,Z1434,Z2213,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z784,Z3993,Z784,Z784⟩,Z1564,Z2348,Z3403⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3653,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,(R Z4104 u100 100),Z1057,Z1057⟩,(R (R Z1823 u44 44) u52 52),Z2488⟩,⟨⟨Z469,Z3830,Z469,Z469⟩,Z1277,(R Z2035 u56 56),(R u54 Z2771 54)⟩,⟨⟨(R u6 Z651 6),Z3936,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),Z2261,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z830 65),Z4013,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1621,Z2372,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,(R Z4019 u32 32),Z840,Z840⟩,Z1634,Z2379⟩,⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),(R Z4111 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1866,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u27 Z480 27),Z3840,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1294 u58 58),Z2064,(R u51 Z2818 51)⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R Z2271 u100 100),Z3231⟩⟩,⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨Z889,(R (R Z4038 u43 43) u84 84),Z889,Z889⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3708,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),(R Z4131 u43 43),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1905,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3877,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1339 27),Z2117,(R u120 Z2892 120)⟩,⟨⟨(R u7 Z703 7),(R Z3960 u43 43),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,Z2306,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z4058,Z972,Z972⟩,Z1707,Z2433⟩,⟨⟨(R u65 Z409 65),Z3760,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,(R Z1952 u118 118),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z580,Z3903,Z580,Z580⟩,Z1395,Z2161,(R u121 Z2942 121)⟩,⟨⟨Z746,Z3980,Z746,Z746⟩,Z1534,Z2334,Z3373⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3608,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,(R Z4091 u32 32),Z1035,Z1035⟩,(R u51 Z1752 51),Z2470⟩,⟨⟨Z448,Z3806,Z448,Z448⟩,(R u57 Z1234 57),(R u71 Z1997 71),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1454 u61 61),Z2218,Z3088⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,(R Z1581 u91 91),Z2359,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3477,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z4023,Z849,Z849⟩,(R Z1638 u128 128),Z2384⟩,⟨⟨(R u71 Z311 71),Z3670,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4115,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,Z1303,(R u57 Z2081 57),(R u51 Z2823 51)⟩,⟨⟨(R u70 Z676 70),(R Z3946 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,Z2276,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3519,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z897 u84 84),(R Z4043 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,(R u65 Z1679 65),Z2418⟩,⟨⟨(R u1 Z376 1),Z3715,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4137,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),Z2583⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2138 u44 44) u58 58),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z714 71),Z3964,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,Z2315,Z3325⟩⟩,⟨⟨⟨Z163,Z3577,Z163,Z163⟩,⟨(R Z977 u52 52),(R Z4077 u32 32),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1718,Z2439⟩,⟨⟨Z421,Z3776,Z421,Z421⟩,⟨(R u120 Z1193 120),Z4166,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1967 7),(R u54 Z2703 54)⟩,⟨⟨Z599,Z3907,Z599,Z599⟩,Z1420,(R Z2167 u122 122),(R u121 Z3026 121)⟩,⟨⟨Z768,Z3984,Z768,Z768⟩,Z1549,Z2339,Z3380⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3632,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,(R Z4095 u32 32),Z1043,Z1043⟩,(R (R Z1796 u100 100) u115 115),Z2479⟩,⟨⟨Z454,Z3816,Z454,Z454⟩,(R u121 Z1252 121),(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3925,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1459,Z2222,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u1 Z802 1),Z4002,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1585 u91 91),Z2363,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z4029,Z860,Z860⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨Z315,Z3691,Z315,Z315⟩,⟨(R u70 Z1097 70),Z4121,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,(R u121 Z2531 121)⟩,⟨⟨(R Z525 u91 91),Z3863,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1312,(R u121 Z2096 121),(R u120 Z2835 120)⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,(R Z1502 u32 32),Z2294,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3545,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z903 27),Z4049,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1687,Z2422⟩,⟨⟨(R u1 Z385 1),Z3739,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z4142,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u54 (R u6 Z1924 6) 54),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,(R u27 Z1378 27),(R (R Z2143 u44 44) u58 58),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z723 71),Z3970,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,(R Z2326 u125 125),Z3333⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3591,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z4081,Z1019,Z1019⟩,Z1736,(R Z2459 u64 64)⟩,⟨⟨Z431,Z3783,Z431,Z431⟩,Z1216,(R u7 Z1976 7),(R u54 Z2710 54)⟩,⟨⟨Z610,(R Z3913 u32 32),Z610,Z610⟩,(R (R Z1426 u84 84) u91 91),Z2203,Z3052⟩,⟨⟨Z777,(R Z3990 u32 32),Z777,Z777⟩,(R Z1558 u32 32),Z2343,Z3386⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),(R Z4101 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1806,(R Z2485 u128 128)⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,Z1269,Z2016,(R u54 Z2761 54)⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,Z2255,(R u54 Z3178 54)⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1616,Z2368,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,(R Z4034 u84 84),Z870,Z870⟩,(R u1 Z1655 1),Z2409⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3701,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),(R Z4125 u43 43),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1895,(R u54 Z2547 54)⟩,⟨⟨Z529,Z3873,Z529,Z529⟩,(R Z1320 u122 122),(R u121 Z2104 121),Z2846⟩,⟨⟨(R u7 Z695 7),(R Z3956 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1510,(R Z2301 u61 61),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3564,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 (R u27 Z916 27) 51),(R Z4053 u43 43),(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1698,Z2429⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4148,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z575,Z3898,Z575,Z575⟩,(R u27 Z1385 27),Z2152,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1530,Z2330,Z3341⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3598,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1028 u5 5),Z4087,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1744,Z2463⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2738⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,Z1440,Z2214,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z786,Z3994,Z786,Z786⟩,Z1569,Z2351,Z3410⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3654,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),(R Z4105 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1824 u44 44) u52 52),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,Z1286,(R u120 Z2040 120),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R u6 Z653 6),Z3937,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1477 u125 125),Z2262,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z832 65),Z4014,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1624,Z2374,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
