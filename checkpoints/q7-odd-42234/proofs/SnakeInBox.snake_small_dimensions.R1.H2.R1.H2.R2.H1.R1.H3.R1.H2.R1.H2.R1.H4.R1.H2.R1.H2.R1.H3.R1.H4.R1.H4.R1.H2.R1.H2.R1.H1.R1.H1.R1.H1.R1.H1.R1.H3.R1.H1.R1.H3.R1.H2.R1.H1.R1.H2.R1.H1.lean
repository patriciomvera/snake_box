import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 17046683706) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 128108474179749)) (node (node (lf 1433745) (lf 3506533) (lf 1433745) (lf 1433745)) (lf 4094009387) (lf 5436448843) (lf 130307900350637)) (node (node (lf 10268893331) (lf 12080685108) (lf 10268893331) (lf 10268893331)) (lf 31339638579221) (lf 121510599237781) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 14228267092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550600218) (lf 6376054863) (lf 3195149))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 10847144907794660253702) (lf 138552827412566) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 125907840311491) (lf 128108608643271)) (node (node (lf 1450129) (lf 3506545) (lf 1450129) (lf 1450129)) (lf 12684992677) (lf 1695823) (lf 69826438291535)) (node (node (lf 10330428896601853558792) (lf 1089648) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163571364) (lf 119311441649815) (lf 139104127525053)) (node (node (lf 14966595743) (lf 16912621692) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 140202699612319) (lf 3162391))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 31338833174537) (lf 15435956326) (lf 31338833174537) (lf 31338833174537)) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 801725406134829203) (lf 3187075) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819243183) (lf 14966972615) (lf 62129722499121)) (node (node (lf 7969822190145161560200) (lf 12080701492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167016493206) (lf 12765696389844703002698) (lf 141304358887615)) (node (node (lf 88521290514576) (lf 98967321215016) (lf 88521290514576) (lf 88521290514576)) (lf 8523341855) (lf 6913040483) (lf 3522847))) (node (node (node (lf 1679505) (lf 3391835) (lf 1679505) (lf 1679505)) (lf 8560081976655523119240) (lf 180325276221448) (lf 1071986469458493610)) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (lf 91882494582086001678942224) (lf 6107603027) (lf 3080313)) (node (node (lf 1946378261) (lf 1106032) (lf 1946378261) (lf 1946378261)) (lf 12416622745) (lf 139103053766869) (lf 3227907)) (node (node (lf 12013887651) (lf 125356405981236) (lf 12013887651) (lf 12013887651)) (lf 1441185969646010400) (lf 1876069) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244351) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 126458065109076) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 1044961022799544484)) (node (node (lf 1695879) (lf 3424615) (lf 1695879) (lf 1695879)) (lf 7315267629) (lf 7315529805) (lf 139104127590573)) (node (node (lf 14429659287) (lf 14228168788) (lf 14429659287) (lf 14429659287)) (lf 33538661720085) (lf 120960776315028) (lf 13946306041455445753914)) (node (node (lf 4228128799) (lf 14630920282) (lf 4228128799) (lf 4228128799)) (lf 4094124085) (lf 8523603999) (lf 3326221))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 15705260122) (lf 11745435815) (lf 11745435815)) (lf 1026932878448541828) (lf 128108608413863)) (node (node (lf 1812111379) (lf 3424627) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 7449747535) (lf 131407411994831)) (node (node (lf 101715094462613) (lf 16912523388) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 118761685827734) (lf 139104060407996)) (node (node (lf 12819095703) (lf 98966247473176) (lf 12819095703) (lf 12819095703)) (lf 95509714816837451367415836) (lf 1004422578034032798) (lf 3375385))) (node (node (node (lf 684626317392527492) (lf 3391829) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724715757726105608) (lf 1917040) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 127008023044291) (lf 128108541542568)) (node (node (lf 46731190509587) (lf 3342715) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 5436465229) (lf 1657386792661942320)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 3825639465) (lf 12765696388194831515674) (lf 140754603065534)) (node (node (lf 2885984291) (lf 119858042454056) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 6913024035) (lf 3162407))) (node (node (node (lf 1417373) (lf 3375457) (lf 1417373) (lf 1417373)) (lf 1400875) (lf 1486237360290627659) (lf 68727060930661)) (node (node (lf 117110136348821) (lf 1105925) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 5839151171) (lf 25233924152)) (node (node (lf 4093878293) (lf 16912539772) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 139103053717709) (lf 3326211)) (node (node (lf 29139809902627) (lf 136351522422836) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 1603340847750594596) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 138552693194836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505150531) (lf 61029808365607)) (node (node (lf 927837191354318982) (lf 3342701) (lf 927837191354318982) (lf 927837191354318982)) (lf 90673421238059478307651620) (lf 13758980293) (lf 1135037413930401964)) (node (node (lf 7895918115861830975622) (lf 14630821978) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464594523139899412) (lf 52232641372183) (lf 1711436586065690684)) (node (node (lf 6375596059) (lf 15436226662) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 69825364451407) (lf 3260687))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 139652607492186) (lf 127005338427555) (lf 127005338427555)) (lf 1630279) (lf 131407143297191)) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 7449731143) (lf 140203773452495)) (node (node (lf 119309428007063) (lf 1187847) (lf 119309428007063) (lf 119309428007063)) (lf 12819308711) (lf 136903762043033) (lf 69827243532351)) (node (node (lf 1318945) (lf 119856968712216) (lf 1318945) (lf 1318945)) (lf 138551150149804) (lf 6376005665) (lf 3490073))) (node (node (node (lf 630801) (lf 3539285) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 16643981424) (lf 92919941079177) (lf 92919941079177)) (lf 1035945575395639430) (lf 131407546245347)) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 663629) (lf 1007667)) (node (node (lf 120407060603027) (lf 14630838362) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 121510733373595) (lf 141304359002361)) (node (node (lf 6644129827) (lf 11275206696) (lf 6644129827) (lf 6644129827)) (lf 4228325425) (lf 15369789635) (lf 3375401))) (node (node (node (lf 253969) (lf 3490145) (lf 253969) (lf 253969)) (lf 129204361732267) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 7822230220957683957892) (lf 1187845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 1135028616763703452) (lf 3482023)) (node (node (lf 29140078370853) (lf 14362001466) (lf 29140078370853) (lf 29140078370853)) (lf 6644342851) (lf 130307766132963) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 126458199326806) (lf 56627600613411) (lf 56627600613411)) (lf 6778691653) (lf 13208364209366475784230)) (node (node (lf 401425) (lf 3408241) (lf 401425) (lf 401425)) (lf 15906218155) (lf 14832738501) (lf 62129856897103)) (node (node (lf 18143619768329) (lf 15436128358) (lf 18143619768329) (lf 18143619768329)) (lf 103915996995733) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 86441664369572614550798358) (lf 1187952) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 122610245099727) (lf 3195157))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (lf 6912860231) (lf 1071984270166769830)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 16040730831) (lf 1144045712428351662)) (node (node (lf 7969714099905612644488) (lf 10201653272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12013854871) (lf 136354006220952) (lf 1720444884831944766)) (node (node (lf 2214830105) (lf 10201464856) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 193520355377184) (lf 3244315))) (node (node (node (lf 630829) (lf 3473751) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 139654620758136) (lf 128104447385737) (lf 128104447385737)) (lf 180325276237892) (lf 131407411765419)) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 114912791199888) (lf 1666398938913718322)) (node (node (lf 119857237680274) (lf 15436144742) (lf 119857237680274) (lf 119857237680274)) (lf 8120639513) (lf 999920078253801626) (lf 3162371)) (node (node (lf 15235063971) (lf 12080070708) (lf 15235063971) (lf 15235063971)) (lf 4094042145) (lf 15504007331) (lf 3506473))) (node (node (node (lf 647199) (lf 3375461) (lf 647199) (lf 647199)) (lf 128654538793122) (lf 129207314768067) (lf 13429788193594314162220)) (node (node (lf 47830836387863) (lf 10201636888) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 186922681647124) (lf 136904768684216)) (node (node (lf 14832378013) (lf 12080783412) (lf 14832378013) (lf 14832378013)) (lf 34638576115739) (lf 6376087639) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 1916986) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97322144410151951708749891) (lf 130307497681061) (lf 3506485))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 117661971955796) (lf 125905692565667) (lf 125905692565667)) (lf 15235342531) (lf 130307497435301)) (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (lf 7315234859) (lf 5167996997) (lf 139104127639757)) (node (node (lf 118207768879251) (lf 475141) (lf 118207768879251) (lf 118207768879251)) (lf 33538661834773) (lf 119311307415701) (lf 8523833435)) (node (node (lf 1302559) (lf 14362001425) (lf 1302559) (lf 1302559)) (lf 94905178115550791936065562) (lf 8523604055) (lf 3244301))) (node (node (node (lf 172037) (lf 3227973) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 139652339056726) (lf 96218610196643) (lf 96218610196643)) (lf 125908377182403) (lf 128108608643239)) (node (node (lf 1712273) (lf 3539313) (lf 1712273) (lf 1712273)) (lf 15906218149) (lf 5436465227) (lf 69826438291503)) (node (node (lf 10330428900450345598984) (lf 16643981317) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846777897163571348) (lf 122609976533143) (lf 140754468831452)) (node (node (lf 10671579287) (lf 17046683665) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 140202699579599) (lf 3211543))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 136354877866086) (lf 26940786647049) (lf 26940786647049)) (lf 98531217821735768159698950) (lf 136904835899561)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 16040714439) (lf 1657386792662171728)) (node (node (lf 1269787) (lf 475143) (lf 1269787) (lf 1269787)) (lf 104465954029718) (lf 12765570287405265141786) (lf 141304358756543)) (node (node (lf 88521290481808) (lf 11274764328) (lf 88521290481808) (lf 88521290481808)) (lf 69823216705583) (lf 6778806339) (lf 3178789))) (node (node (node (lf 1286277) (lf 3440987) (lf 1286277) (lf 1286277)) (lf 8560118005452542083208) (lf 1663051) (lf 1062978719843958954)) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 5704933443) (lf 25233924152)) (node (node (lf 4093878299) (lf 16643981319) (lf 4093878299) (lf 4093878299)) (lf 16711622837) (lf 121510733455517) (lf 3260675)) (node (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (lf 1441185969645944864) (lf 55531981545509) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 15705210964) (lf 125906229469349) (lf 125906229469349)) (lf 5704818755) (lf 1062975421309026468)) (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (lf 4094009381) (lf 7315497029) (lf 1135037413930598604)) (node (node (lf 10671546515) (lf 14362001413) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608782372) (lf 118761551593620) (lf 2072701)) (node (node (lf 6375612447) (lf 15301640209) (lf 6375612447) (lf 6375612447)) (lf 4094124077) (lf 52232909938767) (lf 3162383))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 14630649946) (lf 127005338443943) (lf 127005338443943)) (lf 1026937276495052932) (lf 131407143526599)) (node (node (lf 5570207763) (lf 3473779) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 5302214727) (lf 131407411994799)) (node (node (lf 119307280507029) (lf 17046683653) (lf 119307280507029) (lf 119307280507029)) (lf 12819308723) (lf 122060220711062) (lf 1153060608667254972)) (node (node (lf 14966579351) (lf 10201022488) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 1144036915530088606) (lf 3408153))) (node (node (node (lf 756683911430455428) (lf 3424597) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920724719606218145800) (lf 16644915320) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 127008023109831) (lf 1117020816129425576)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 663631) (lf 1657386792527724592)) (node (node (lf 10404224882845128286226) (lf 14362001415) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639449) (lf 104576584825607806998102042) (lf 140754602934462)) (node (node (lf 3422855203) (lf 125355600674856) (lf 3422855203) (lf 3422855203)) (lf 17114325151) (lf 13060754226330580041762) (lf 3211559))) (node (node (node (lf 1679517) (lf 3408225) (lf 1679517) (lf 1679517)) (lf 32438747504683) (lf 120410416455883) (lf 62129722662989)) (node (node (lf 6641530511650192507012) (lf 1089543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 5839151123) (lf 141303956185305)) (node (node (lf 10478020867438799962132) (lf 17046683655) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 101716973658265) (lf 139103053717661) (lf 3350935)) (node (node (lf 55528088969251) (lf 138550545711156) (lf 55528088969251) (lf 55528088969251)) (lf 4765294659) (lf 1603336999258325028) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 139652204838996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55531042021443) (lf 61029808136231)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 14832738507) (lf 1135037413527748780)) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 1540282755446358086) (lf 208915598884924)) (node (node (lf 4228112407) (lf 1916945) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 69825364451359) (lf 3293455))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 126459138850916) (lf 15503515811) (lf 15503515811)) (lf 5839052867) (lf 1071984270166999238)) (node (node (lf 3422773267) (lf 3375481) (lf 3422773267) (lf 3422773267)) (lf 3154468903) (lf 7449862223) (lf 140203773452463)) (node (node (lf 119307280490633) (lf 1105937) (lf 119307280490633) (lf 119307280490633)) (lf 12819308695) (lf 136903762026649) (lf 69826438225983)) (node (node (lf 2214846489) (lf 125354526933016) (lf 2214846489) (lf 2214846489)) (lf 138551150149788) (lf 23623090256) (lf 3522841))) (node (node (node (lf 237573) (lf 3359063) (lf 237573) (lf 237573)) (node (lf 128104447402149) (lf 16912449648) (lf 128104447402149) (lf 128104447402149)) (lf 1035945575865442438) (lf 131407546245323)) (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 7583965261) (lf 811091)) (node (node (lf 120407194820755) (lf 15301640199) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 122610245001371) (lf 17249059068)) (node (node (lf 11208532131) (lf 136350717116456) (lf 11208532131) (lf 11208532131)) (lf 4228325409) (lf 15369789603) (lf 3408169))) (node (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 7822230220957885309060) (lf 1089553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 1744981) (lf 140754200363224)) (node (node (lf 14832345243) (lf 11274616849) (lf 14832345243) (lf 14832345243)) (lf 1116994424494424216) (lf 1135028616763637916) (lf 3514795)) (node (node (lf 55528357437477) (lf 14630469690) (lf 55528357437477) (lf 55528357437477)) (lf 5033746499) (lf 128108474425541) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 15705227350) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 1612345298024710182)) (node (node (lf 663569) (lf 3441009) (lf 663569) (lf 663569)) (lf 11879686309) (lf 15906480325) (lf 62129856897071)) (node (node (lf 31338296188951) (lf 1916933) (lf 31338296188951) (lf 31338296188951)) (lf 99517816152213) (lf 1540282755446259734) (lf 141304224653533)) (node (node (lf 10805829787) (lf 16643981329) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 140202699612375) (lf 3227925))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 138553766936676) (lf 26940786663461) (lf 26940786663461)) (lf 6912925767) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 13893198023) (lf 62129856946257)) (node (node (lf 7969822190145161576596) (lf 11274616839) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819161239) (lf 136354006204568) (lf 14093884496544365527102)) (node (node (lf 2214830105) (lf 136349643374616) (lf 2214830105) (lf 2214830105)) (lf 4228341791) (lf 193520355377184) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 3490135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 139654889193596) (lf 128105521225897) (lf 128105521225897)) (lf 1477224662940811272) (lf 129207851638955)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 14027440272) (lf 1859763)) (node (node (lf 119857371898002) (lf 1916935) (lf 119857371898002) (lf 119857371898002)) (lf 66524279021593) (lf 120960977551514) (lf 3187075)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 3825606689) (lf 15772442819) (lf 3522857))) (node (node (node (lf 647215) (lf 3391845) (lf 647215) (lf 647215)) (lf 1417261) (lf 981897982156300482) (lf 13429788191944442740780)) (node (node (lf 10256524826167014998022) (lf 11274616837) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1466531) (lf 1531270608053633044) (lf 1153058409375531192)) (node (node (lf 12684861589) (lf 475153) (lf 12684861589) (lf 12684861589)) (lf 94902964506261946789871642) (lf 6376087631) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 917562) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13356277955) (lf 125909316706469) (lf 3522869))))) (node (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 119860995244116) (lf 125906229436579) (lf 125906229436579)) (lf 15235375299) (lf 1062977070778040516)) (node (node (lf 1302663) (lf 3359079) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 7315497035) (lf 139104127639725)) (node (node (lf 10671562903) (lf 1089594) (lf 10671562903) (lf 10671562903)) (lf 29140480991253) (lf 121510330671253) (lf 8523833403)) (node (node (lf 2214846491) (lf 14362484822) (lf 2214846491) (lf 2214846491)) (lf 94905178124557991190806554) (lf 6376054815) (lf 3260685))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 125358956118106) (lf 11342766243) (lf 11342766243)) (lf 125908377247941) (lf 131407277777095)) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 5436465223) (lf 13503584176538181550126)) (node (node (lf 10330428900450345582600) (lf 16644087928) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 828761849185206420) (lf 122060287959238) (lf 140754468831420)) (node (node (lf 12819095707) (lf 17046839422) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 140202699579551) (lf 3227927))) (node (node (node (lf 2751668233) (lf 3342675) (lf 2751668233) (lf 2751668233)) (node (lf 10920724719606218145828) (lf 138553901154406) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 118211393151171) (lf 136355080093924)) (node (node (lf 29138736029715) (lf 3277179) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 16040845519) (lf 1657386792662171696)) (node (node (lf 50031738724379) (lf 1105978) (lf 50031738724379) (lf 50031738724379)) (lf 104465551376534) (lf 12765696389844703002650) (lf 140203773386943)) (node (node (lf 88521156264080) (lf 116559507521576) (lf 88521156264080) (lf 88521156264080)) (lf 69823216705567) (lf 6778806307) (lf 3195173))) (node (node (node (lf 1417349) (lf 3490139) (lf 1417349) (lf 1417349)) (lf 8560118009301034123400) (lf 43435877294147) (lf 1071985919098699946)) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (lf 97318457409680) (lf 5704933395) (lf 25233924152)) (node (node (lf 2214830101) (lf 16644104312) (lf 2214830101) (lf 2214830101)) (lf 12416524441) (lf 139103053766861) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 15704948788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441185969377509408) (lf 59930162274341) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 14227996756) (lf 125906229502117) (lf 125906229502117)) (lf 6778560579) (lf 1062977070777794724)) (node (node (lf 1695903) (lf 3506535) (lf 1695903) (lf 1695903)) (lf 7315234853) (lf 12249124497688531386436) (lf 1135037413930598572)) (node (node (lf 14429642899) (lf 14362386518) (lf 14429642899) (lf 14429642899)) (lf 11363464596172608782356) (lf 120960574849172) (lf 68727732019261)) (node (node (lf 2080595991) (lf 15302008932) (lf 2080595991) (lf 2080595991)) (lf 4094124061) (lf 69825364451415) (lf 3211535))) (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 136354072559706) (lf 15503532199) (lf 15503532199)) (lf 8412670172895966150788) (lf 131407143526567)) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 6375989323) (lf 140203773485263)) (node (node (lf 119307817394327) (lf 17046741118) (lf 119307817394327) (lf 119307817394327)) (lf 12416606375) (lf 136903762043093) (lf 2089087)) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 1144036915530023070) (lf 3424537))) (node (node (node (lf 237585) (lf 3473749) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 16913350780) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 963883583311200390) (lf 136355080093864)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 7583965263) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 14362402902) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639541) (lf 122610379350219) (lf 1153061708313116862)) (node (node (lf 6644080675) (lf 126455112319016) (lf 6644080675) (lf 6644080675)) (lf 139650795946142) (lf 15504023779) (lf 3227943))) (node (node (node (lf 1679533) (lf 3440993) (lf 1679533) (lf 1679533)) (lf 32438613270563) (lf 120410282221763) (lf 62129722662957)) (node (node (lf 7822122132367603810436) (lf 1106053) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 6107586627) (lf 141303956185273)) (node (node (lf 10805813403) (lf 17046757502) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 1135028616763703500) (lf 3416479)) (node (node (lf 29140078338083) (lf 139650057355316) (lf 29140078338083) (lf 29140078338083)) (lf 5033730115) (lf 13134568224772871192612) (lf 3260721)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 119861129461846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5704884293) (lf 1612349146651181126)) (node (node (lf 139273) (lf 3342703) (lf 139273) (lf 139273)) (lf 11611234469) (lf 15906480331) (lf 1957999)) (node (node (lf 18143619768341) (lf 15301910628) (lf 18143619768341) (lf 18143619768341)) (lf 101716973740197) (lf 12617996332616565440534) (lf 1711436586065690684)) (node (node (lf 6375596055) (lf 1917073) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 69825364418639) (lf 3326223))) (node (node (node (lf 188423) (lf 3490121) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 15705342052) (lf 15503581351) (lf 15503581351)) (lf 6912794691) (lf 1071984270166999206)) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 14027448523) (lf 1076488969238724782)) (node (node (lf 119309428007061) (lf 1187975) (lf 119309428007061) (lf 119309428007061)) (lf 12819259559) (lf 136354006221012) (lf 1720444884832075870)) (node (node (lf 2214846489) (lf 126454038577176) (lf 2214846489) (lf 2214846489)) (lf 138551150084252) (lf 193520355377184) (lf 3162395))) (node (node (node (lf 368645) (lf 3408215) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 17046683760) (lf 128105521160359) (lf 128105521160359)) (lf 5436399685) (lf 130307900334283)) (node (node (lf 83417800140907063963435012) (lf 3506557) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719401) (lf 7583965261) (lf 811059)) (node (node (lf 86871888846994) (lf 15301927012) (lf 86871888846994) (lf 86871888846994)) (lf 3825541145) (lf 122060556427466) (lf 17249059064)) (node (node (lf 11476967587) (lf 138549740404776) (lf 11476967587) (lf 11476967587)) (lf 4228259873) (lf 15772475619) (lf 3424553))) (node (node (node (lf 647185) (lf 3539297) (lf 647185) (lf 647185)) (lf 129204361715875) (lf 129206509461699) (lf 68726792429613)) (node (node (lf 1237015) (lf 1187973) (lf 1237015) (lf 1237015)) (lf 1482931) (lf 46734814781461) (lf 140754200363192)) (node (node (lf 10805813397) (lf 11275477032) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 1135028616360984732) (lf 3547567)) (node (node (lf 55528894308389) (lf 15301640250) (lf 55528894308389) (lf 55528894308389)) (lf 6644359235) (lf 128108474425509) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 14362214486) (lf 56628003266595) (lf 56628003266595)) (lf 97926681115943859833552900) (lf 1612349146650951718)) (node (node (lf 1187977) (lf 3457393) (lf 1187977) (lf 1187977)) (lf 12685025453) (lf 15906611405) (lf 69826572574799)) (node (node (lf 31338296188949) (lf 1917061) (lf 31338296188949) (lf 31338296188949)) (lf 103916265447573) (lf 122610110881991) (lf 141304224653501)) (node (node (lf 10805829783) (lf 16644186232) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 122610245099679) (lf 3277077))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 139653278580836) (lf 22542605918217) (lf 22542605918217)) (lf 56630151012419) (lf 136904835916005)) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 14966972619) (lf 62129856946225)) (node (node (lf 7969822186296669536392) (lf 11275395112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954128038) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 270365) (lf 138548666662936) (lf 270365) (lf 270365)) (lf 8523341883) (lf 23622975520) (lf 3440925))) (node (node (node (lf 1286289) (lf 3539287) (lf 1286289) (lf 1286289)) (lf 6789194545579406164104) (lf 180324605132808) (lf 1071986469458690250)) (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (lf 7583703085) (lf 14027423888) (lf 1851570)) (node (node (lf 1286173) (lf 1917063) (lf 1286173) (lf 1286173)) (lf 11511308765289616048152) (lf 122060489179290) (lf 3195139)) (node (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (lf 11806195463340117327904) (lf 15772442787) (lf 3162411))) (node (node (node (lf 9961593105864873607174) (lf 3424613) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703019) (lf 1053955576194228418) (lf 139104127639781)) (node (node (lf 10256777027746147745798) (lf 11275378728) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1466515) (lf 186922681532436) (lf 8523849851)) (node (node (lf 14832345237) (lf 1187898) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550665770) (lf 8523604059) (lf 3227913)) (node (node (lf 99517145063587) (lf 16643981370) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 130307766132933) (lf 3178809))))) (node (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 125358553464916) (lf 99517413531813) (lf 99517413531813)) (lf 1017924579749298371) (lf 1062977070778040484)) (node (node (lf 1433735) (lf 3408231) (lf 1433735) (lf 1433735)) (lf 4094042157) (lf 5436448837) (lf 139104127590605)) (node (node (lf 118208171548823) (lf 14227767301) (lf 118208171548823) (lf 118208171548823)) (lf 31339638464533) (lf 120960776315076) (lf 8255135803)) (node (node (lf 2214846487) (lf 14630469649) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 8523604047) (lf 3293453))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 126458467762266) (lf 127004935774371) (lf 127004935774371)) (lf 954875284410613892) (lf 131407277777063)) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 6376005711) (lf 140203773485287)) (node (node (lf 84122774184073) (lf 16912449541) (lf 84122774184073) (lf 84122774184073)) (lf 846776247694688404) (lf 122060287959190) (lf 140754468700348)) (node (node (lf 14966579355) (lf 92369177608216) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 1144036915530088654) (lf 3277079))) (node (node (node (lf 79790579942186610048679940) (lf 3375445) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920688686960707141640) (lf 139653412798566) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127007486173379) (lf 1117020816129425576)) (node (node (lf 46730922074131) (lf 3309947) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 8781650092566125297862) (lf 13577312605488510795824)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 12765696389844702937114) (lf 140754603065566)) (node (node (lf 2617548835) (lf 117659019165736) (lf 2617548835) (lf 2617548835)) (lf 11732696719070832476190) (lf 6913024067) (lf 3227941))) (node (node (node (lf 1679493) (lf 3318163) (lf 1679493) (lf 1679493)) (lf 8560118009301034107016) (lf 1486230763086635074) (lf 1941613)) (node (node (lf 117110136316053) (lf 57349) (lf 117110136316053) (lf 117110136316053)) (lf 97318457376912) (lf 6107619411) (lf 25233924152)) (node (node (lf 4093911069) (lf 16912449543) (lf 4093911069) (lf 4093911069)) (lf 16711622825) (lf 139103053766813) (lf 3293443)) (node (node (lf 1351717) (lf 12080513076) (lf 1351717) (lf 1351717)) (lf 1441184869865881632) (lf 1603340847750594628) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 136353669906516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412128323) (lf 1892455)) (node (node (lf 1695919) (lf 3539303) (lf 1695919) (lf 1695919)) (lf 7315365933) (lf 14027432139) (lf 1067481769849749676)) (node (node (lf 14429708439) (lf 14630469637) (lf 14429708439) (lf 14429708439)) (lf 11363446580124630417428) (lf 1761367) (lf 208915598884972)) (node (node (lf 4228112411) (lf 15435874321) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 52232909938719) (lf 3244303))) (node (node (node (lf 1613957) (lf 3408201) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 138553095848026) (lf 11745419427) (lf 11745419427)) (lf 1026937276964839556) (lf 127008828350631)) (node (node (lf 3422740499) (lf 3539315) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 6375989319) (lf 140203773485231)) (node (node (lf 119307280507017) (lf 139271) (lf 119307280507017) (lf 119307280507017)) (lf 12416606359) (lf 119311441764505) (lf 69827243663455)) (node (node (lf 8191210140627843104918) (lf 117657945423896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103915929829532) (lf 1144036915261587614) (lf 3473689))) (node (node (node (lf 368657) (lf 3490133) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 17047568510) (lf 101716168335525) (lf 101716168335525)) (lf 1035941177349128326) (lf 136355080077480)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 7583965263) (lf 1007699)) (node (node (lf 120407194837147) (lf 14630469639) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 122610379350171) (lf 140203706269886)) (node (node (lf 3422871587) (lf 15704850472) (lf 3422871587) (lf 3422871587)) (lf 4228358177) (lf 15772459235) (lf 3309863))) (node (node (node (lf 918828892453732484) (lf 3473761) (lf 918828892453732484) (lf 918828892453732484)) (lf 1342097980676988962) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 7822230218758660702340) (lf 139269) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187603) (lf 6107586579) (lf 141303956054201)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 995415378645057692) (lf 3449251)) (node (node (lf 55528894275619) (lf 14227767354) (lf 55528894275619) (lf 55528894275619)) (lf 5570601027) (lf 1603340847750348836) (lf 3309873)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (lf 6778626117) (lf 1612349146651181094)) (node (node (lf 270353) (lf 3375473) (lf 270353) (lf 270353)) (lf 12684992683) (lf 14832771277) (lf 69826572574823)) (node (node (lf 13745439023113) (lf 15435874309) (lf 13745439023113) (lf 13745439023113)) (lf 103915996995749) (lf 1540282755446358038) (lf 1711436586065690684)) (node (node (lf 6375858207) (lf 917521) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 69825364418591) (lf 3178773))) (node (node (node (lf 319495) (lf 3539273) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 15301738596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5839118407) (lf 1044962122311188646)) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 14966989007) (lf 1144045712696787118)) (node (node (lf 6789122479188201341064) (lf 10200743943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819259543) (lf 119311374647448) (lf 1720444884832075838)) (node (node (lf 270367) (lf 15704719384) (lf 270367) (lf 270367)) (lf 1564735) (lf 23623090208) (lf 3195163))) (node (node (node (lf 368669) (lf 3424599) (lf 368669) (lf 368669)) (node (lf 128104447402121) (lf 138555109113976) (lf 128104447402121) (lf 128104447402121)) (lf 4765294601) (lf 131407411962059)) (node (node (lf 83418980732527781374738436) (lf 3539325) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703087) (lf 925777) (lf 679987)) (node (node (lf 119857371906203) (lf 15435874311) (lf 119857371906203) (lf 119857371906203)) (lf 8120639529) (lf 122060556427418) (lf 17249042680)) (node (node (lf 12013838499) (lf 139649252048936) (lf 12013838499) (lf 12013838499)) (lf 4094107681) (lf 15504007363) (lf 3457321))) (node (node (node (lf 385055) (lf 3309923) (lf 385055) (lf 385055)) (lf 95669055742114) (lf 129207314800843) (lf 13429734148748914294828)) (node (node (lf 47830433718291) (lf 10200743941) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 186922681647172) (lf 140754200232120)) (node (node (lf 12684894365) (lf 12080021521) (lf 12684894365) (lf 12684894365)) (lf 67624059232283) (lf 1826911) (lf 3383707)) (node (node (lf 55528894341157) (lf 15435874362) (lf 55528894341157) (lf 55528894341157)) (lf 6644392003) (lf 130307497681093) (lf 3473717)))) (node (node (node (node (lf 1089541) (lf 3490115) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 136353804124246) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 117111747289283) (lf 131407277777123)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (lf 15906250925) (lf 8707854109071898132676) (lf 69826572574767)) (node (node (lf 10330428900450345598996) (lf 917509) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996881045) (lf 122610110881943) (lf 141304224522429)) (node (node (lf 12819112095) (lf 16912449553) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 140202699612367) (lf 3293461))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 15705358438) (lf 26940786663433) (lf 26940786663433)) (lf 56630687883331) (lf 128108608659625)) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 16040714443) (lf 62129856716849)) (node (node (lf 7969822190145161576584) (lf 12080021511) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954128022) (lf 52232909905947) (lf 141304358887647)) (node (node (lf 270361) (lf 139648178307096) (lf 270361) (lf 270361)) (lf 8523341871) (lf 1859683) (lf 3408159))) (node (node (node (lf 1417361) (lf 3359067) (lf 1417361) (lf 1417361)) (lf 8560118009301034123428) (lf 180325276237832) (lf 1071986469458690218)) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (lf 7583703081) (lf 5839167571) (lf 2039929)) (node (node (lf 2214830107) (lf 917511) (lf 2214830107) (lf 2214830107)) (lf 12416622761) (lf 121510733455565) (lf 3219847)) (node (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (lf 1441185969646010416) (lf 8634112179769926238370) (lf 3195179))) (node (node (node (lf 1302673) (lf 3457381) (lf 1302673) (lf 1302673)) (lf 3020251173) (lf 1679437) (lf 130307900350669)) (node (node (lf 10256777031044682629126) (lf 12080021509) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1482805) (lf 121510599237829) (lf 8389615707)) (node (node (lf 14832607389) (lf 14227767313) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550665754) (lf 6376087583) (lf 3178765)) (node (node (lf 125905424130211) (lf 16912449594) (lf 125905424130211) (lf 125905424130211)) (lf 15235326147) (lf 130307766132901) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x447380fe979f2cc45694bc18b0e1cf2029c1bf00a62f044914b9b804e0094583437586b22e6a029c1bf01ea014c1db8b6f06ea23fa56fca6f0fe90dd61a58bb906ea240a029cadf037e063407a8bcf17ae24ac0298bdd868e009c010834b06aa23fc47d8adb045a1bd4576c91717ba10ec576888c80a72f3c47888e90ea2249c48f834b06aa23fc47d82f515b62dbc10b822d04520f2c48b8091120612841c780530eee221421d8be58c362ebe2df86dc91df2ebc5b8478d94de212a029c05311de0004473881110d20f8c16b807d0f1a1d7c3db814d17c715e42db4bd7837e2f5c56f4be18d2e2f7e2e0861497bb085c1168643122e244c21d8bdb8b82186a5ebcbd717a12f665b8890697af23643bb88690b0616da5e9c5c10d2e185a5e7c1130046008409287a90f5a1ebc3bb876f0ee2236440a87d710662f3c5bc88ff17a62ee25eac22d0c692de6013802500422b6c10b824916f12f4e287838712060e3c1c4892711fe0bd41b18bab0e4e0c8c280853697a3160c39c4bcf87c20f945e78b8992561d445c48926979f014c477800111ce1ce439b85950b1a0ac45c34adf837e2b7c5e0c35917812f3639b8bcb91b22f263bb8bc791661b825e2c5a317871ac43a34bc1804600845cd4bbf845a2cda56fc053031a000447380ff0f461d7c3db814b037e03d44918adf076e0dd45b788ff06962ee25decb1710d12ee60128023004204941898b9797461eaa56fc92300a6063400088e701fe1e8c3af87b7029a052c48581bf01ea2b7c5cb8bb897770b2c0484bb9804e008c1a588ff175614b44838bb7923e13f426b8bb590962ece2de8bb18ede21b25cbcadf004e008c1a588ff16de2e5c49587510e86249c567838f120e13f45d7c84f0e261dcc46a4b97804e008c5cb89070afa1ce427e8a9f953e236256fc0270046008409287ab0f5a1db43b787f3109220544368af711fe2ebc5d5852d15be241a5d7c3e1071e249c3a8892b0afa16da5d6c4310c292eae1b186f697532e8c4094ba78ee622f43724ba589521cd25d1c8cf0fe52e8659d8734973f135c48f4b9d919e21ea5cdc6e5024a22f45ccc8730f612e5e01380210a5a2b3c294857708621ce457688e296371b8c34b8b1a972b2b5c4344b93971a1b8a5c8c6e3171f1dbc45b47b591821ed25c6c8b7117220525c5c73909661cda5c4c38f12052e1e03e814d0f1a2e1646187b695fb014c0008afc970719a45684b7d96fa1fc25c0c6e516321ce25bfc51309621cd25bec77711b21ce25bdc31f0c152dc6013802316e12de622e88fb08762dde116891696eb2adc30b4b73884a01ba5b8c4df09f52dbe17a8363067d2db61c7871296d71dc43eb4b698b322d9e23b855c96cb107c2834b638d1201ba5b0c4490a552d7e3738b5d8e262d6e45a8b59919e23325abc52d0df12d5629686f695872b0c46c4b53804e008c56f4b518afa1ce25a7c5770a4d2ba657488fa969b17443054ae9804a0084574824896971f441244b498b3a14aa5a3c6950c692d1656e830a96870e241be47fb8eea1fea59fcb3f10912d063bb88d90e6d2cfe3b68b3d916a1b9259dcb190dc92ce637388b5119e1fcc1874b3785ea0d7c1a04b358ee6213a599c4d708c220bc3b6887b0bd52cc627d8b2f90fe227c4264b2d861e2cae4278b2990e61fe2593c82f164b233c4244b238d2e118439b8b1710592c861b686f8963f2ab43fb4b1d8e06243a58dc737163322cc58bc8db11b12c462e08b10962b1854589cad711652c4601380250bd62aec3734b0f916e22e444d4b0d8b3614aa585c76502992c2621c8614960f17042f54b059066227c45d4b038eb61f741374b0192061c044934aff85fa0bec00e47cd91621f3257ec14b0e0e053257dc7770ffd2be63bb88b30dcd2bde1758af5804a008c1874af3849a2ba657487d695e32bac3ec4aef8c7a1bca576c45d15d71dcc41a4ae98ee222ec3734ae78cfa1c92572c4410a2612cc30a4ae390ae22e446f4829916220a2570c43b08b9162e273858b0882144a56fc4e109f52b763738ab995721fca3f1c4e1120d1d963dd87650fc609ba56dc2f506c60d0256cc2eb072a0c2a56bc8db11092b5624c806e95a710642f54ad18b8217a2560c49315812b3e2968526959b1824303849b084d2b1e2618ac695971acc26180909593089c3208636958f0b3c0484ac58bb20072561c8db0fa12b0624a8722957f13dc2188409080d2af62e986dc957721ec55cc8cf11692ade44f888a956b030c27c4ab38616079c3054ab181860c3a557c8bb0bce2ab63b8887e95571b3c554c41909ed2a9e28b84f9154b2a7c4294aa38baa1b72550c0cb09f12a7e3bb8846953b182c3028643041d2a6e3f8877710a6144a543c00903ee2a1a54cc56500dd2a5e32f8665054a12540374a958ea21d2a549c78d0f03016c3af878095231d640044a8f8bb611e43314a8d8bb6177400e4a8b81a62a260048a8780b61d64460877e950b221430a4a838d0a1a0c0374a8188ee29fe2cf855494fb1b6c5324a7b8cd229e61cf871094ef11cc2034a75801201f43ae88c30f1929ce3c6807c94e31c3c537c76f11a129b636c86e3114a236c4594a6b87fe0ff432e4a698862186a533c1090a512996116863694c7081417c831b003a108c2854a6181ce142a52fc155001601ba52ec02b016e05bc0aa807f00dd) (ReplayFast.packedGroup 6 0x2a0a123c2470ded000649180010f6e1b3401380250042116c47f834911f60ddc32189131666247a288c82f08c1116e49187b7068e014c47b80f511e223a400f845b0dd614444858b6f15b62bb4604451180021b3c0138023004214444838b9f09f51ede491805311ee1edc12388ef86d21bda473c36f0ded21fe1b786f48f6f248c00086d10d9a009c012802306ee21fc47f830f0fe61edc3fb487f92460004366837710fe1bb437586cf00a623dc07a88f111d2009c011801f09f6241c073813d0096095c56d487f804e0094424884d0f6f1db43b887d310fe17ac48f89130c86301c47d45118002248c02988f701ea23c45fa87b686ef0ddc22dc9230df2000436780270046014c47b89230a66241c27d88490eda20bc298890b0042247c5fc84d70a22116a1bbcc171245000649183770002014c47b824717fd0f4610b8340848f009c01085330a62241c4858b9f16e100061bb89230002091c1a488fb0c8619044898917123e2e6c43d887d0eda1dbc44c88d114f6249c3a8892b0d2e135c36483d117b9091e1a3805311ee091c48586f90a662fdc48388490eda21ac47389270ea2247c49584d7153e160c1e985ba91cf0e7c47747d1962e232a123c05311ee03f629886f8800323fc1bb892300020d1c3e886eb00a623dc07a88f111d20094010801f15b6085c48f8aed11f60b7c12387d30eda2124025813d01ce2f62000c92306ee0d1c47f87d100a603d400088e701fa2dbc3d0875b0ffa0d7411c86eb00a623dc07a88f111d2007c604c04b027e04f40ba819f03811f4602988f70df214c4604890a86ef248c1bb805311ee1f444858369004e008437b8bf7173f21243b6882f173e11825fbc53317b11f4602988f70a62305c37b46298c0a1c6c28343779246306431488ff00a623dc01280230fa214cc4838b7117ee0ddc427876d124e1dcc43587510ff2247c495831309ae2a7c2c183cf0b751f4660b862911fe009401186f918361d4448f892b0fa20ba418789030fe20ef460fc77711b22f423e8c0f5004a008419f8341076e085c5ee88fb0fa2092260ec8cf0fa53066491862911fe014c47b80f5121614c460c4c1b86ee249a5fbc027004a008c5fb4377873e0dda60cc027004214a4218845d105e1db43f98af795ee240a1bbc02500460dda60bc05306d223da60ac39f0e25304e2c18bd118232b8c2894c0f9172215a606caa50a25302e46d885297f314cc4838b710faf135c4258bb10b6518a6314805311ee0dbc07a8bf90dee14cc4838b71109a1dc43eb4bf98c52014c47b836f01ea23c4474801f18121bac5fc892b16de2b6c1e58aed009604fc09e817503812fe63148c0901ea2fe4375805311ee0dbc07a88f111d2007c5e888d90eee211c5b88907123e039c5ee804b0279302602988f706de009c010891f0df214cc4838b7109ae21243b6882f10d6116c28885b2953f14cc4838b71153e2f42603c02500423002314c90b00a623dc1b785310df21bdc07a88f1004a0084314892b0ea22fd4493891f120e1dac424884b0eda1dbc3e988d10e1e19a4489864311f6300616f824c8c53242c02988f706de14c437c80f516de2b6c1db891f164618a25fac36f0a62039c567813b0a1216940bc81c097bb190c3208913122e2e6c34b887f0e6e1dc44704ba5836204fa405c7911126202a5bcc2170c392bf621d86148fff173c36e47a98dc222cc3bb88d90e6e1a5c48f405380a6248c1ac802300421b9445e87730f622f5a3cac4a717491dae013802309f9046e03e876b0f29014e07a811b00a61ffc47f834b0ffe23fc3688025004600843d447ff95fa2f74011802117ea1f5e3eb883316f11ea61878c010fe5014e08d805301ea1ea43ff8bdc97730e541bf47ff8ffe2ee2601c4d70b751ffe5b78adb042e0d5447d822d122e0edc3ff89270ea2247c591892a8fff0edc481838f0876300c3bb87ff110a0dfc36a861a9807009c010882d08b92ee61a588fe95db009c010864115d92e2644288db10591ea607a811b00a62e240df80270046008409287a90f561ebc3bb876d0ee2217c42487d710662de447f8bb918060e1c493872709fa241c2b0890f180b139c2bc85448fa3009c01087d10fb21ddc3b988d9106a1ce4288845c98070e7c5dc4b89837e008401181250f5a1dbc40a87a90eee23645c48b6f18052e261db83e117a22e22601c8ff17720e2448147b78f6e24aa600c76d0f562f5a5f8c917176f2e6c489411b921603d45f8811b176d2ffe1a386f697f30edc5b74bb797f214b4483802700462eda5dacbb509f92ff642488cf10d52c8e013802109ae2c8a5fdcbb110612fe647888e906960d5447f88fb16de2b6c11485290a4e13040d6809097ef1fcc424830f0dae13ea5fac7710f5e2f5a5f9c3fb089d2fc648580f5004e008c01081bf024a1eac3d6876d0ede21244368bf1159e13f44834bf18aee16da5f7c62f0db92fb63b6884909f92fae218852a97d315dc2dd4be786c61be25ebc1bf02491f6e3ba87da96031a8439a47d591721f523afc2cb079918a648b86290a510dde189837595be1c4a029c0f5004600840df80530ebe0ddc1ba892286ef0ddc5ee8afd8f6e24ac3a88b008f6f1c1448143778da200940118021024a1eac3d6876d0ede1fcc40a830f11fe2dbc1db83e106ee240a3afc18d00a62bf43db875f0f46)) (q (ReplayFast.packedGroup 6 0x4241234cf3997e1b72675c1f515a10d6e030805d06b633ac2cd856e99d733ac4cc4cf1877a25f2677c53111cd078e330865d03c609da676cce70e6933ae4d2854f00c201742b7854d0aee260466e886910d61ddc3b688d9109221ec4ca8ce719d6263420c84f70da61cd42f386950d2e199c32e85d5132133ae040805f0cfa173c33186dd19d30bec13b4ce78e0a25f2672c6670bcd338e66e8ce197621b8266fcaa712e1337626b85b299b70d9c4ba4cd991be335e45c888899ab07d41858b1f15a530be61786e6999b027c04e834706a63332669c65d132933462ea865c999b25c4084813e998b0d643724abf80ba23d4084810d01d9153e030805d0ae90d6e041807f0b5e018402e857500fe020c2d4854d130226141ad85770a9e331417d82f5133a1b6c2bb893511ea25e417e801d184e137c45988b50eee1db44298849157e144a662c981198a0bec3a886f5130a137c666898d132a33443538cb71321334636d808100be333e13b8664999b261431e89911332332e21d8cc989ae144c663c8530eee21a42d94cc586d214da3b9cc670ee62282661c05f11ea075c1074cb985ea25e2650cca10619153e03f80830b52153c1ad8577197133062e78994997f005c00c85de997b215446788a699731b7465c8aa3132932ee1b18978997326044c284df126a23d44c88cb90ba2174c00e85370876144c4298777108e321406181010181306e60d8848997326444c08985131a32de26f843b0832144c552caa509ed32d65468994958b24d447a85d7158932ce17a8ca58b9a1b7259fc09f013a0d1c1ac813f12e10d6e4c08985194a26741ad8577013e02746588971027e04e41a380c3167d32c61ac81bf0dca16dc5d8cbb1116d3296041807f00c2017465285af0ea215d2652cca50ded32be1c38712995b1dcc4278c84981b30346424cab808a07d46004ca985be092a652c9850aee020c03f806100ba16bc2ba8751194a2eac4bc4ca790a61ddc43485b6994b2604631836912e1318e0688c8510921db44358aa7837e16da1adc985130215dc041807f00c2017407a85af0aea0d6c4ce8751194a1bdc4bc8ca7068e25c40688c85109206fc3b687ab023d0d6e4c280f509be027c04e8aa70a2e030c429835b0eee25e445980d112e2318c0a04ca7813e027402e88f502020da40788140994b32941ad8bab13390d6e07a898509be145c4298777108e22cc27b8c9f05f204044b88c6308322634192820b12ea0d6c3734c9f813e027403f8935193e0442652c0f5130a030c553c4df154d328e60588b299430e244be4b3f967e32125d3cba710b5327e1b08140993b2eac1d74c9b8102017c3a38723193609dc0f081e30db9326e04180610cc2197c2a6840508f5326616f86c4992f03d45b74c9589be13da649c0a1013a32461b38c20991f15842aa4c8d8aee322e34a874699130d9c1a04c8786da1bd2642c4df09f1309661285e899072aec2f44c81846618ea63ec06100ba31f263fc1bf180531f6280856e98f711f42ae4c79877a2d4263bc3bd18eb06fc1f04c738bbe1b723bac775103531c62c187348e2f137c27c878d0e2d31be2988971037e01141aa812498db06fc08f4a6f94de21f2635c36305ea0c82634c4d70d85319e26b86ca988f028404e8c4698cb10ec30d4c63868e1b92630c4170bcd317e206843308b93176204850c98b7199c3944c5989c613945444c5785ee0be400e4c55926223c404980c7019e2a22629c52d08322602628c1b9019a047a627c0090f961d76461875c989b06fc1f34c4b837a2a4e549807c98930a2c14283e6950b10ec26b86c3112e236c5424c4786ce099a622c36d04cd310e26f8984988303341864c3f87120f8261ec34d18770bac1c4830a8eff1dfc02d4c3984c225d2538ca71116d30de26f8c3581a213e2619c4190bcd2a4659885e68eb71d6c5484c318876144a617c8bd166a13e2616c0d1061930ae20c85e7165e13da614c3bd0e7520e6460883887670ff4248842c87630ecc03483b0984308b41324c1d958211ea603c499084d2f7624c842c97b317343044b77869e01140924aed944614b45094ae98aba155429580bb0ace055254cc56715312b8660e87f2848f14bc294405380a623ec0008357048e247a3d4c2170491014e029800117b200043d48b771215014e02988f706ca000457488ff0f52242c07a802500461b9457088b5122e1db411687f306820ba41874ae980a623dc1b580010f522ba448547a980022bb45ec800117ba308407a88f111d20bd459b833f045a08a429583b7035a245c04885a30f512bb602988f715da301a613c34d0dc9309655d86e098470edc19f4c2180a60d9447b4c1b8eda21ac2db4c19844a0d0260bc90716e23026424876d163b22d437047a99256166458e87a8980f000407a852917bb10c45ee4bff97961ce25fccb8f0dc12dde07a8b3715c22dda5eec02700422f725fbc89f10652f661a688fe95c32f645704bf5840e2fbe17a832497bb11745ecc8330ee22e7e45d86e09667199c3024ae98dca22ec3b8883315c2245c00080f505ea0d0410b822d15d12b86013802115c12bb62978aed120d2bce5f7852a95db000401380230dca2fb445a4a9f8dca2dc43dbcb251169116e150806e848f009401082df15e5000602988f712461edc1a38001048d0dde39387250ace) (ReplayFast.packedGroup 6 0x1b74695c52b021a0bec57484790039333635387468f6317043348c328b6b0d6c47a89350f62149c08685b51342333469586e29b23199c6c7c6950cbd2b1647a893508922b126c1c6950d8533de20c84fc996b23d449a8c570db91ec61ad81290ac2260437088bd10e61ec4293810912e203d447a8935021a06fc1ac811f01a216d64bc82f5196a1b72094c05d00c215bc4c48129133a26642da89850af2338a2dac35b0b6a360c47a893500c214942938cf713221124214850b016a2b1267bc35b0b6a26246c1898d025226744cc8d8f134a1494218852719ee23d449a85c10dc622ec44f888b0c2a1a543a78995066e043454686dc9b1f15f46714d2d88763276289861515f32adc42c487195f22212094cd2d1b0616d41ad812910e226943a38d470d2a017c02e8d8f0cce32726c7c6f30dee266432484d706e21b0c4b8889d037e227c43785bc9b1735bc40b48719a5a04a42da8999131215f443883871b1536361a383e107be06fc16f897106e225d26c5c6f7068e0da41b3897112ea06fc16f83e71037206c40e88750b6d21c64c4857d0e061c943338cf110e2264434b87391b132384669c89f113a31a2438c6f70de60d1c320897505be319c44b889d11b6227c46c881717a20f944c281bf1a0a25c2094cd2d1b0626342da898906b6017447a80610e361d444d289990e0615f44388985159e33c46698525086236244c884490852142c05a812906c603aa6c4cbe119b21ce2438cd2d13121d444384d8797c2336439a4cd399e2149437c8431131215f4381808300c21ce446f88b911122f844c884490c4a188423d8cd29b0b19a45384d8380ba01843f985729b03344c5b64d7f8c7a18d26bec8b910ae144a6bdc4e7186135e619b86dc9aef04244b84d5d86ae1ba23f9c7f31aba26526bac8e11ae71b246b7c89f113935b62048d6b887635a626b84589abb020402f808300c219f42e7865f0cba11ec00d82768fe716d4040805f00ba020c0308d690fe626746b58d6d1ade1ae431e86050c0e35742b7842308f635c613b86629adf017c02e8751193b32743924d6d8102020c35b86b50ea22bba6b5c08101061c6c33e8aef0d691fce6b489990d2a262402e80610fe6199c2b784d70d86226c44e88b9113e22dc43786e919ba33dc2bc89849ad3020404185cf0b9a1ad26b3c4091acb1b843db84f69ac71cd46b0c8d911b6327e4348cdc8fe716d4030805d06b615bc3f989911312358430286250a4a327a6b0c5b500c201741ad856f0fe626444c488f5126a108c36e8c9f0a4a149c31280bd0c0e075c00e4c9f930a15e469f86e9184e327c4bc47f380ba01842b780830c1e26642da898906b624d43f98bf30a4a2614558c4e70af2332a3f9c9990dbe1814305864d03ce082c4bc86e119c622d42bc88cf130a1fcc67b86dd0a160ba45584d5f85f21b726aec08300c2006c0ea847b0cc51dde2be87030eed2ca62e6820b0c7e1822427c84f16520c326adc3bd0e6d35663a386951a8e26446abc43b17bd355634b843b1aa7304439a4d4d8bea1b7267eccfd07bd350631f86048f1f1e3c03e4a7194e21b8266fc43b0a312c5658a86e098fb2d6c37045b59312027c04e805d00c215bc2b98c7d19be16d409b852f0a660d1c4c2899d0af21b9c69fc8b7117221b466e8998987f34fc66e47a780fa1e4444987a701f516d61ad89711a822674296898509ce15e42da8871934a1c0c2bc84e70102017c4cc84d70b6621b443588711172233c439885710c2238c28985410e6a10ec2318695132a26442ea88338dba33a433245b58a5a26143a887470e961a544cc84d70b6a1bd46a389910876144c42c889f1066222c22f8615008a17044ba8643131916d61a384d7076e06fc2da887110e60d8c40c897d187e25e26a0c971133235046a64d5189ae353e0df85bc9a9b1b7c29c8cf70dd1352e17a86dc9a932ef42db4d4586a61b9266fccdf0a5e14b44b8899d19ee35126a3c6a7132935163748d439332350645b84d7176706fc5d94d3f97621ba266fc98509ce15e44c280f50a2e214c46d886919be22cc2998d3d8dc2267269dc5bd1a7321cc438476f8ede030c3fa830c9a6f2d6c38c435b92fa0d6c4d089990aee2db43b6c8cd0eda34d64358cdc9a670d241864d31813e02741b785331a2d34be33386069a5b018402e8572993f0d6459f89710202039c64f4b6d8e022db2695c8b50eda25f44668d298e023052693c70112f934960f38c6a9a47302c43447718eda2334387435b8ee20d6c041807f0ac216a2690c6970e69347e371866914e1347656b88ca9a37236468cc8db112d345e07381409a2b1f4438947718ee22662689cb9111a1340665c86dc8ee31dc44ce857719c51dde5e587348ee31dc4680835b0a5a1ddc688c7530ded343e0868cb48eef1dc44d28d0113421bf42bb836312f20e7c38988cb0eee236467887389a1b0e7c685c5b70e2634265ac886a9a0f1d4c3794d05813e02740848d0386d204fa680c35b010601fc2b085ac8ee3266402e80610b3615cc1ad85770ee2338c4ce4ac5803a2b1467fc2fb0db91dc63a8852d0dee1dc466d4cfd870e199c3924771933215dc26b82df193622743b8886f0b651dce3b9887099f70edc67c86c499371d4436586c90cce1a5464d899499f31a543a44cf7813e02741a3835912e20424297813e99eb))) (q (q (ReplayFast.packedGroup 6 0x1aa432e4e2d88ee131a715cbbd0b75233646686e49c53085c21886368feb22e43fa4e278412181a712c67f0cba124430248cd919a22d2711ca830e491e2e3c5807c9bf310ec6fc4e21836216f270fc3a70e2538762c487389c3703341d3830c8f0f016c43387869c33163470bc4e70a25227e36985e6913b227444f886e9c2b2fdc22f4e1396b22152418c8b91062117a6facdf50d85384637e87109c1f1704503480b901601f23bdc77b0ebb1d7400448239162208a706c6ff0e1d233646788cd0e21382e353874e9c1310242f54e078aee1492702c59b0e9d380e169821704b938060d885ba9bf337e430a4dff8c861bd268cc6691bed22163618d19110937f63ff8a0a9bf7139c5024df98da614626fbc6c51beb1c446f9cb5911311a3633386ca8d171a2c036868c904b23044124df194121a9c5054def845a0cf26f6c233068937ae03580690d1d37a62b087271bcf155c2aa82a502e22b040374de58ac216dc2bc89de9bc706a40d68ace9bc310ec3708ca30a3536a6468886d1b521c4a6efc2df077a0f7a5a2c6d1168937762b5856900dd376e2c085bb094a144a6ecc06b00da0eba6ebc1ad079937563718b130c35374e192832102f603b26e8c38f13f12b365668dcf805e1822615c5c11855373617486dc914f229c36c4dcb88aa16ca5ddc03f177537261b386f49b8f0f243a44dc5805600bc2854dc393de27cc6e0c4e1155136fe1e5874a972f01140df80d1024a2e5c1864dbb8a5a14226dcc3cb0b4a1d2a6dbc1f5163e33aa6dac965012136be0d4852a9b4f170451f4d8d82e2156a3c5c8c10f152c7e58f830a9adb0ff423e4cbd8db232f42894bc9805600bc2864af38eae1d1a46ccaf31339214e5e4885282532b140948561023223644ce4d598cda0b743654c9b85d60c2a638c4f7165e17aa46cc98d1302222626f885788323592424c41908b22c9c27b4119823223643a8812906b61d2c1db8999158a15844c0899509be215c4438889119e22e44248c711552263242bc999023223643a8835b0e960edc6da89911b6e2b144ca8c9b1172215a674c1e715a1326e6388d57131931c644d88150ea219f439283871b1a1bd4321897509ae0b7c64d4857825204641ad8ac51b6a26442b089811332265446c87511b6e215a546c66d0bd1215e42b875109be017c02e843b1ab2146430e898d01ea085c33e872515b60eba46ccac51b6a26444d2858313321a5c67688d911b621a46d74a638ea21d1a445c583196d046608c8998906b1bf4638454f8dfa1c3a08cc54f13422b146da899106b6020402f88f5126a018408c88350d2a1a5c4ca89a50e9e25f41db838f1116234446988cd1172227c4678831111222744098d8d0df2298c4c686930b8233a46b686db151a142c05a83410876367e10b861a94c7020402f85cf0c8633a44ba84d70cce22de16f86ca911722dc4d04835958a36d42a78119132223d449a84d70876367c4c68835110a236c44b882d0d8635b44ca86670b9e298c30248359b6a2644562843b1b3e26344d0854f023223d449a86150d9a16fc44588cf119a1c3c41a8dbb0cce298e32186dd0c16298c661488b90aa222a43dc87b119e226464c4d9f934219a46da89910b82185444388cf119a349c387488b813e027430a86d309ae36e428c897101ea340a41ac7131ada20d441884d710e622e4450886d0d920f642de41199342153c5628db513220d6c27f853312e2135c21d81190d9e1b4c4458db70c2a221446d88691a9d222e050809d0dde1bac44588d1117220c4444845f0c36011410b8d9e91171c3c33386691b4e265208ccdb51322153c562843b09ae14cc4b8850109fe26841ad805f00ba36e446788cd0232222c377897d076a1c0460a89791b7b0bd41914dbb8d9a16fc2e0870f16662632445c43b1b6e36ec30a4119910a222c46d889f10d220b442c81189b771b342df85c1131a1c3c333860b0c0a190c36e82f5198536e6417885510d6046622f8519023216f2656c0d1195a23526dbc6950d2e1d1c4d24c5791ea24d462b4db5932a1754094835b0dba2bfc23c8d990ab936ce33484190e1e36c63c684f6909722e44254daf933226942c18cdc9b5b2cbc2f34d9f84ca25d2695ca6f0bd121f645c887c958b04a456289851b5a1b7449a835b1b3e01fc47a8d2a9b5b26541ad89851b3e14ac47a8935021a2a326cfc9350106367c2018d93089d367e1ad8d9f0251369646f87ad91721eb25d9cbb311c12b164c28da5133a0d6c02e80610aea14b45678525021a14b4682805d11ea24d40418ac5089e2fcc201850b1a9603aa6d5c8b9106136a60b385b69b4f26342e7860499d31b74674865e9b4b16d44c24bb3956e18522dac5b513312bce37088b5119e233445bcb6d12f916d657985b509ae14bc4b886e1176622da6d1c6971b4326446c9c5d513292bce094835b15e6343c6c98d9f9b3610042ae8d9d9b321b726c9c35b0252153c5798d0f1b25366e57f86dc9a1f23d449a8d9b1a1e14aa6cdc9350106100c2274d958d7e0f92579c12913020d6c04180611b2a0424295844915fe2bcc36e855d0baa11f2582cb0508b12bfe47a893515fd2bce0848d990dba2bcc2df85cd068226341a3836106ca25f44bc897505d60e2466a4d9980fe01746cbc2fd02a934ae69589949b2b16d436f853a9b2701fc47a8935132a) (ReplayFast.packedGroup 6 0x3a32754c57913e13a9e4ef857913b93a96502857914053a8e2e085791d3b286c3538a189d1b39fc7508e831d1a274c51c89e916fa27f2746cea11d0639fc74689ef128625ec4ec89f313e213843708777116a22cc45e8b25108a302c58b8d39190a15142a085170e7216cc06980cb1d393a367508e831cfe3a32750ce7f14b228f4495896b1346275c5008a23142628c44f681f509ce1b84383835105d622d46b28b251746211442d841b082613e418585450b8a02a40b08e9f87222a225bec3bd16fa23a274ec18d0296128c15e8e9b970a29ca74cc93b11f625cc39c83c507861b8445a88bd164a211442d8d3909f215142a085c30b8a16cc05484a314e93a5e1a889db13be13843708777116a22cc45e8b25108a302c58b8d390a8a1ce40a383c313b624fc4bb89df13ba138428984f90b6e151428b84b102ca02a408a8e9594e61e6406a4e9394e63a4641d84669d1f139c28b4e8d9d123a2e1ab834d13813a263728e8791662c5c742c3bd0e7123a61c488e89d071c1438189f29cff39fc740c57d0b06285273fca230af228c273ec2710cc139ee28583fb0a5139e62d185a5002939de26a84cf152539d6212860a9ce70b2416681e49ce308c431d4e6f811e12f4736c665053209da735c70113f139a6020803d0a5112de25b80a29ccf1bfc5144e65834e0552723ce471491373e0168dce9c8b003c2e789391c89398e4df89d71cc3135c022845e9cbf169c26285ad011606ac35c86250a51397626286b91cb7022c2d74e59805a00ac1924e578bba16ae17b86dc8b4f16ac04685a69cab1c0437e8a009ca7176c36e4e5183560442727c5d70c65393617b86dd03b20c82725c32306520bdc1084e49813a012a723c669146939162e7842308f2143432e82990ab619fc52e4e438036078423d86649c8325a43874e3f9c7a15cc2834e3d8a1605f4283493986b6157c49c496d821a0cfa4b4c6ff0e0227ca4b2c3fd083e252249ac01705f224d24b0c7011a521c3c33489e092bb0e54380866912822b7c3884959807a00fc1a1495580d605524a8c02d00560ca24a6c041007e18ea4a4c65d05321a4a462c1d5118925161b489a8928307d456c493d86d226ca49cc54d0ac60a64037493581c224ce192832305420842494c47908e21534476c4290a0d23a6175834911b707d418548cf8b9e108c464c479080d0a6632e82990cc9231e0df835507cd231614a820e918707cc56848c1913a1b2a00ec921003922e648688b89163242445848af925222ba456c925115922ae49688aa9153247445448a79202229a452c8f91149224e48c889290ef245443b487391fa21ca433c90510cd21964888864812323d4048486191ea218242fc8f310bd00ee014803a806323ac018480f803e203a025c029009501260148048808f02540198046812323b40484015802a0242009c013012100460088090803b258400e48b9929a0072458c949003922be4b4801c915b259400e48ab92da0072454c95d0039229e4a0801c914b24e400e489392b2007243bc955003921ce49e801c90cf251400e486592a20072430c9350039217e499801c810f021c00e4085810a0072020c041003900fe01f801c807700ec00e403180620072407c8e900390226044801c807b00f400e405b901e016a004c80f001101f6433807c8ecf219c3b3479f90ce1e7a3c2c8930f091da644987688ec7224c3b1483f912620fa3f6c8930fd91d8645887608f8f22c43e347a591621e923cdc8b10f351df6458877c9077230c41d47df91861f7a3e2c8c30f891e6646187988fbb23043ee47c991821f223d0c8c10f411ef645c87bc90b7233c453448d919e1232422c8cf10c1200646788008f27236c3c9481d91b6217a0ccc81d0331201640e88048f6720743d943f990e60fe2421c87310c9207e439885a8e13231438447e791921c223e0c8c70e111b6645786d88f7f22b436c47bd91521b623c9c8a50db11e4645586d88b9721dc2e544f1908a13c2246c84309190fe640f83f885231f9c14841998f8206623c4c7bf033105ae3de816a80fb1e4c03e47858f2201f202dc78900b51e0e3c1805a8ed31e1402d40098ed200223b3c76700111d8e3b180088ec31d840044cf3817e33ca3acc0250eb137562e08dd49c4b173c7124c5186963142614c705185137b617d8dec9597010456542e181320b8206bc02301ad07e601281f883f700940fd40ff806a03fa07dc03501f5087e01b821e844300dc11044438072110a20ec02708392b262ec8ac8808f008402340d580460352682c6fd0e6d324e2988d0497e701045f94c07805e301a5eec6411925136e0178bdc8147028c26d444d80821132228c04108a1114e0208452889f0104227442b805e10aa025c03b0095137605184dc89b3028c26c40eb805603aa077c02b01dd03b601580ec81e300ac07842e781420b9a0e1c09f0385071604f81c4809300ec0244ac780822b1a088c03d0221109e017842681e700ac07942e581420b920e0c09f038108de01f8236885b00bc2164429805e10a2217c02f085d08560168214842300b41084213805a084a107c02d041d35b62488d6c876700bc1d94e3b8c861be23acc5c10b8e172400481fb0eb223043e14e39837e0d2c1f04e3788ee155271ac4770cc538ce225863a9c6311dc32e437786ee282a717c4770baa)) (q (ReplayFast.packedGroup 6 0x144c17882f308661d8441e85410b6612ac24084669d570edc27382eb1d561e4c42d87f111ba1ce447489d69d573b9c75589d69dcf17142e182eb076e2df4495896b11d20d241c487f117462bec409837f06fa0f7c0a482d505b21d843f0826e9d7714cc4774dc389ce3b2c6e189ed138227ac6f283bd17a2237c4718c0f0f7a34e428b82e901ea0cfc55389449bcb25dc49f897911fe240427386d50b8617141de8bd111be237447088e3181e20044228d6f1a72144c75d8de51bba15042d98545037a09ec2408ec982922a2275dc977127e23fc3938723070e199c1bf837d13ce051c0a48c990ec212c415b878e9b87139c76582eb1b86275c755885b1d813aae49d88fb05d613cc2e185c5077a0e245e888df11ba23943fa88010eea0dfc71c81450292269c3ad85330f2e1bdc06b83470619370e17584e70dbe3b2c0fa8dc31d76296c5e888df1d561ef275dc2eb09ce3aec0fa84e70dbe16fc773856b02323aac39c892d149e37744748a830fe21c9440e82970a82118c3314eab8b8a170c27388df11ba21f460788450a26145c2a28541007200040a48eab1d913b9e77388e906920e245d1881307be3ba616f8a549dcf17142e181f505d6139c36f8bd111be23743fa8c0f1002144c28b803900021c9c1c3831119360dfc053834f028e3b8e3ae87a301f5370e17584e71d96370c75d4ed78f361e0a76acb7d14b5370e75c8dc29d1b135c22f4dc38b8a170c27386df1d96215443585130a2e00e40008193153e16cc25288e907721fc4539881d0eba02b42a24a9f8136025c2dd48639d1a0edc4318a9f13de270c4fa89d913e627fc2708dc310ae27f26e1cdc314c63a8c4f989f10af227bc27081f510aa21ac2898dcb18e120fe3dd883f08cd3a8e2e089f70d4e27e254fca9f1d4a3a9c7678ea31daa1c1c4e48a2d03ea3b8a76acea71daa285426f8ede9dab13842bc8a1f138e242c4c1894b1da93a8e7518707145e3b5c5144ecf942e15e45124ea39d4e0bac7678a21142a298c2708ea31dcb1e4c4238aa89d9f0bac26f857913923b3c5174a9f953e1c1c51289c913be28bc51481f51dae28b4771c35107122d1276bca63059e1ab41e58e9d93120054008801310c92a7e74e8a9f140e28e44e589e1142e3a7e1a884df0dca22d445988bd164a302c76b4df19d6a16ca54fca9f138a281450189db141e139c17583510dca22d442d8df10e8d2a7e54f8a1f138e242c4c1894b142a27741a881f509c23a7a54fc4df153e215c4f44a9f89be2a7c76fc90f129e261c4e48a2d1dab07d41a88e9f8dca3ac445a4a9f85d6137c54f89d31d3e3a863c988b3184d3a7e54f8ea10e8d2a7e26f8a9f1d3d3a7674e8a071476244c4a989e1142e289453182eb09be3b7c592884510b613e427b854107ee032c2418ee30a26302c43485b309463b52771c4f7090613e406583f712a6244c2558ed49dbf137c175885510d6144c2d98edf0f26211c75a4edf8b6612944a9891307ea3ad4423881d0a8a15040a484811dab3b542e48eac9dab28cc3538a349d6b115427b4e9d9d3a27145028a0313b6284427382eb14c63aec6f8c5c11be13a7675a8a21142a277453184e105d62aa442387930b823a7275ac4df1d6a27244ef8a2f05d63b3e5318ebb0b82289c3538a289d6b137c76a89eb14c63b7c75a893f11fe137c42a886b0a2616cc2528aa9108e2cd440e85450a8205241f984811d9e1efa76fc5c113c61a9c4f24ed589be1b7c1758e9f13aa298c75087bf166a3a5a750c5c1139a1a9c4e74e9789be2aa2431ce7f10c63b2c76a8ea10e72237c4258b8f1dbe3b8c77284e71552271474b8a0e9dcb287c74b89c69dc728e474b89ca9dc30bac42d4edf939228b474bce970dc9218e73f88629dab39fc7658ed51426281c4e28b7d13b53b567658e7f1daa285c5118a150e723b762708eb29dab3b2c76a8a31144a3b6e4e48b7d13bd3b5626f8ed5147a1ce476cc8df11c6212c6078ed79a7213dc6e585129dab137c76a89ed1d661ce276ac6df1daa1ce474f89d69dab137c759c8df10962aa2746ce8d0e9639fc7598863940227d44f888631b872c946e14ed38ec21ee2431c9ef13e61384741897b1286215443588dd0a26145c2d985b70e721cd42528187057a1e143dd8ed30a8a218c4258dc29da7061c056815f02953b461b486f49d673b2c73f8eb313da276c4f089df1d8713847614ecf85e23ab2766c83d08cd3b2e382870714613ace73f8eb31426281c5be89c49d9312ac2338417090a17ba759ce7f1d66254c4c58a3d142e28942738ec1164a211427b8c850a8a150406880cb028e3b14763c81f11c63a12762c5130a2e12ac22a85b310d22c5c39c83c30f4d3ade3d2878e9d6739fc75984e11d6e275c761ceb51d8323747424ebf85f608da75bce7f0dbe3adc74fc4e11d72215443585130a2e16cc0008349013600e40fa84e11d7e170c2e28aa9108e214440e87fb0a8a150464d81450292120474f4ebf89c23af61758ebb8db21fec4744eb9974623a275bcb7d14453ad65928aa89d6739fc5188b7d13913ac61758b251746216c1878c9b0b86171406980cb07221d6c3bf8eaf883613da756c4671d571d8441e4a9f85d60d440fa86e5153e359445a88b3117a106c2098b251746216c6058d39190a0c2c2e285130b66034c06583910072026c5444e8d8e96) (ReplayFast.packedGroup 6 0x2e0629888ee8e570de47658ee90e5627044ef857d077a1ce447287751e762e044f44f3b8a5a1bdc79d81bf12893cee29686f7068e0f9479bc2df13cd3cc6277876097030ef41ab8b809d13135c4f3472b9dd21cac1bc8ecb1e623cdc1a88eeb144a15f47444eb98dc63ae445a4f398f4a03fa33cc67900b6224279bcecb1e6e289451c857d0a5a3a1437b88e50eea0ef41c48e3912793cde79b857d145a14b437b83bd11d20e245d188131c720da44d84f379d962df2414c0450f1e117c23088291e6b0fac2214f319dd20de476589c90afa0ef41c4873911be23945c787751c72269c2978f3113a63cce74586e29e6323bc4d34f158a5a1bca776c98f12ae2a4a774c72b06f227b44eb8a3d1dda296429686f711d20e245d188131dd23c464638369137d3bb67768a3c931314bc488c1090a4d1cae3958f150afa24444c48f11145d3cbe276885a9e5b086c10c8a748e571cac78ac92d134a3c5452d4f2b8a5e141a794c1e718791cae3958ecb1e5227ac4ea848114ad3ca6794890112f230744f24f2990c6237c5c78c27124a267460e8a4a9e4f13442d94f2588123c8e30486051e430a8c1074f1f93a63bdc5284f1d85be0f7a78dc109067d3c661c88f1783e20c2a395c3791d9614b437986f70c7a1cac51789eb13aa296c5298a450afa1a5c39a836911ca26f43ba83891e270b7c463472b8a5a37143958f13134a3c5660e8a4e9e2715f44c48f119452307633e8c1d1bba1c8a395c52d0de618f4765872b13da27044f389e31d0a1a5c787c4d711c235bc3f94ed989de13b40a38a748e5714b46e2872b134a3b646ee8c1d149d3b6629686f30a0e17f439147f385be1b22395c2eb0a5a37147658e8511be238c3fa8d390e561fcc6ee8c1d199316cc60fc4d71491307634485cf0e4a0a8414b860b0cbe198c21184bf18391cae29686f7068e1bcc6dd8507018617f418683870e550de67658e7f06f2307c6648a111442296c74fce851be3137c76c4cc99cfe33246f88a5913ae288c5098e9f13d937c66648e7f1d9637c450f89c7090227726f8cecb1cfe33246f84f0d97fa13da785cd390b653c264f286951e0937c66f88a2d0dc222cc58b87351e0f1a547828a289be33a1427388df11c6212c6078b8f1a72144c3708df1141d3c162e7867d0cba1c8c3928ac11d8d332673f8cc91446284c26f8efb1dfa293a664ce7f1d9633247828efd14353c1631e8a1d1432370e34b8d62999339fc7658cc91dfa279477e8dc314513b1620481e717b1370e73f8ecb1d8a370a77ec5cf0cfa1c8c392860509323b1e0bf856e9d8b139c77e4dc39cfe3b2c7638dc30dea0d1c27382eb0dbe144c28b80390862000474386950e6a237c47287f50f7a1dd41fa83bd07120f8464d830d1c7206dc0e680a71dc5370e2738e85182228247628e849993370c4ed8ef913ce137c6644dc38c7a370c5028a2b144e137c6aa4f0395c61cd26e1c4e71b863bf67638c309d8b237c471884b1a7237c26e1c4e70c7a2824520898f12ae3374436886b1096303c42284f909ee15142a080d10196051c7624c1f86f239fc7658c1f1b8628bc4f58a2114b6139c77e86f30a660ef41c489bd1e032f4471c8eff8eea239277ec63d14a635545224dc39cfe370c5118a3109ce26944968efb149e173c33e86070e461c941508ddc9df718f452a8ccb148d327e6058c9e9b8739fc7658dc313be277427383bd17a2237c4718c0f1a72144c77c86f30a662a9c4d44ef98c7a10ec4f14ef785be0d241ef4dc39cfe3b2c6e189c71d0a23943ba83bd06920e241ef82df1439370e17584f31d96370c4e483bd06920e245e88ef591be237447287f510021dd4777c30d06fe38e41f0815f0152061476dc14d01ae1e6c3dc4dc385d6139c6e188fb12760ef41c48bd111be23744728c0f0f7a20043ba85130a2e0df41bf8e3907ea07440a381491dc53b5646e87349b87139c17584f3077a0d241c48bd111be237447287f5181e1ef4400877519360c34289851706fe38e401281e9014e00e41fa81451b853b06261844c9d0f173431e8632983f0de47658e8713da27a460f89dc9d0f178473f8ecb05d63a1c52c892b12d6275c5118a3106a2139c37288b511662e8c42d8c0b0a26145c1fa8389187a0c340f480a70ece10ec2e54eab85be319a743ce7f1d963a1c4e98bcb1d093a1e73f8ecb10c6237c5c78e871dde28b2743c8e50eea3b044008ba305d613cc1de8349071238e4186837f06fa326c1ef8145029207240f882d51607035c58187969bcb108c20348639d963a122d3c85b1639152e2e6860486f339fc2d38ecb10c60de44f08a3d0a9628e474288e50eea0ef41c48e39136614cc49e86f68a97272c240ce871ddd0de62d388631cfe3b2c2408eab1cfe3b2c76a8e7f1d963b6c4f689c111fe24fc4bb89e913be139c6f286e10eee22d4459884510b6302c58b82f105e6144c28b87390962064c1e183790f1e152c1f987609de70f141e18a929de31b6c19f4eef86a21b9276dce7f1d963b6c52c8eed93ae3bae4748ee79572309a76dcb7d13a6307e74586e5077a307c45944819cfe3b2c2408ed59446271c5be89dc822b04542db44819d96120476d8a309b87035c3b1879c89033b2c6e184811d5727ac76a89d489030edc2738eab13da270447f893f17a2379446f88dd11c6303c3de88451a72)))) (q (q (q (ReplayFast.packedGroup 6 0x24ec47d89730a7a326c3f6848d00f53dbe1de807b0e71119639a88df181e23744008465078a3dbc7b9c34705d60e241a5837f134e063437b8531138e3dc626f85169edf11941e28735172323943ba87ed871206dc1f044658e6a23846b788dd100223f44ba82eb172209ec1c88a990e461194333827d0d8a2742246c39105d609fc232c3bd06f901ee46f87f51ed223943ba88dd10020bac1de838906ee0f7c1bf837d19360c3403d80a9039205343dc87bb0f8e1d843f6876903f6104c17084650cd613542464b918e6a238c69c8f6b17213db626f87bc9ed706f42db4b918e6a14f45c888e31a72237440088df0fea23ec4b982eb077a0e241bf8311015205343dd8f270ed12e465c883470e6a237c42583070696269c37b8531190a271a5c8c73511be1fd447e89751ed22e4464d83870e4e1c942b38a83139d3da617583931ecf034c1864b9191ba200446f87f5127625cc175853d077a0e241bb830d06fe0df403d879b81960724585437791ca1dd446e880111be1fd417583bd07120dfc1be830d07be02a40a682ab1d35057e1bc815f0e0a26943cd8a5a82bf0de41bb8b9102be296a7b2c015002200fa7b1c30d02c20dfa0afc9d514ae14f40af4f218c1218140e98f209ec32e143ef826f070602a40a64f598b9e1a043054f5589a237a6022846082bf0d444cf8967077a3bbc39b8739096616240af4b91972224b44d289d7142629642b083510e4e1c8c6f38387054a3d7c51e867d1eaa0eba5c8cb911bd2283a77ac66b09aa1b0a6f4c9c506a2251c4bf8ef50b12161c0afc6e5116a22fc5d188010eea0bac1de838902bd2e465c88349172215843938723054a0e1c5e48f591d0a15dc6f485570aaa0184041899d14ba3d7c286898d0cfa35b27afc1f515ba326a7aec1f50bdd3d6629e8eee9723274c7ac88df1d162e427acc561179225d46f385771d090dde1bc853d06ee28444ea8a5b06923d642c18a210a5a3c547778f5d147618f45298a450d2e356a7aec6f7077a23a41c48ba3102638e47adc36913793d664ea83491dde3a12784ca530d2e2912777c8e50eea237440088df0fea0bac1de83891ddd0dde1bb89a50f371cac509437785d614f47848981121227144bf89471dea15dc2c485870b06280c6f38a991eb20ddc5038689077a0e243cd8f5b0e6e205440987f510020c341bf837d015205845c3c2b7170d1e6e1c482eb11be237447287f510021dd40afc30d06fe0f7c71c83e10152057c16a80d70f361e3a7acc347069e1bdc29889ac86ef26044848ef50aee379c2b38377102a3d647adc725070e0ef41ef82df1419379e3938de70e450dde0fa890913021fd464d838706ed3d665418a0a9deb0bac29e83bd07120d2477a87389db702a476d4f099e121cae2b087270e460a945e48de90e5619f4343806f1eab05c40bd855b0a1a12f46b64f098ac21c9c39182a51d8701741d7472b8ac21c9c39182a5179237a4395817b00de2b042ad80b71cc91cae15285611792143424d842900de0ff46c643799d961cac1bc89ed13d6276c4ef857d1d86278478488e31a723c1a784c9df0afa3c2439a4f0799ba279a761c57d1d853b7e27088df11ba238c42587bd108a34e427b85c30b8a15142a085b3083605242518eac89032014472437985d61cac1bc8ecb090224ac4b589a313ae296c5098a3109c23b7c52c83510dca22d45928ba310b613dc2df8f07147a3d4464d838715ce293a7a8c40903ce182c33e8a4e9e0f07d47584edf942613844eb82eb170226fc1a78e9981a23d523cfc3fb0a551206175872b06f23b2c74c879f06a212042be85890b0e2814487894f130e28bc76f8a250dca22d44598b2517462c5c783878f1ea2216c27b84f907e2032c3b081cd18793d5e1a88f1985d63c627a8ca05129e243c27184e50ec207a461e4edf86a21b9445a8ba3173a1b7c17581f51dbe3d2618788638da613d42f5448189023a623cfcecb0f3e28445178a570afa3a1427088df11ca212c3ba8c35137a14c437b8347077a0e241ef82df14a51e7e1758ecb0f3e218c2be85890b0e28144a78987145a3d245128f0714e61e3c3d28b8113620d3c0688f511eab30d442887fb1ea70e241864f518b1215f427184e5129e243c3ae81e905d6143c1a780d1061e1fe45cc804501fe0482783c3c31e0e1cda7a7c1e903e231627a6cbf70f5d3d2e53980ad0eb93d262be82eb1e8a2e044d84f4583ea0d3c0688f41861e1fe459a8cf69e0b14a42938449088a16b40458236965b03445968c348f3f237442288df05d61e7c5078a2d09c215f43de85410b7e118c5be8a3914963c1433e87250e46198c0bf8297059215bc13b849903aa182a3cfc8e11ade237c3cf857d140a3d045128f450c7a289c51586971e8f135c3f94f45930e253c48787f510960bac37986f50a620d1c4d880d1061e0c340f481f1072630d427e8f3b1e8710543bf4f4191be1fd4474479f91c634e43cf8f3f99ba28aa79ec63d17b13cee27184e50eb51e7e472877511ba211440088df0fea0bac1de8389069238e41bf8c9b061a0df41ef8af5028a05240f481f105be0b5413787e50fc21e7c06b84e10a821ef41fb895f0ec13ba666e89b89d330bac4ea89c5139215f477489d317961cd434a8e9913963c144e74e998afa138474c4ee9939215f41de83890e7223943ba8e39134e) (ReplayFast.packedGroup 6 0x160c4ee8b4d135206fc744c3e1103234e474485bc9df30d544d48ed1170227742c184df17a23be46084b4d9efa379c54c82a10e42159c2988f730de61494261863d17e62d342274f7d8e4e1c943448a9881931c144f58977127e23fc4e083bd1efa1b8445a88bb116622fc5928bf7162e1dd439b873917a212cc2bb858913ba3a2c7c781eb03e6032416a83e50b623e647cdc1bf13513e66084852b083210c422c40c98f1629cc7ca8c2f09ee106c209877f01921d727cbc41908b93df64bc89c11d161b9445988bf162e1dd439c85771efa1c941c38f379e6e0f7a16cc5c50b861d720afc5831ee101ee175837902be01ec4ea8a5b05b226f41a783bd0c213e5627184e50eb93e0e2e786069eeb173474384491599103e3c5878f0ec2103c3bf479b83b609da16cc9d506921c144ea853d0f36295c1de8b8114422f4446f88dd11ca20043ba87ed05b13d462bb8b978a6224425a7c0f5169d1e6e382899f12ce1b9445a8ba3077a3e0c61e407b82be0de403d8705149e275c366834907120bac49689a509e6335451e8ae70cfa173c6ec872315320a5c1508a8f06ef109c305407b80f6275c1a482eb0f360ddc4df861187123dd21bbc79b13ae0ddc52c8b811446137c1c482eb06d21bd430881f5147a18f452a8a4705be135c21d83df172e20542df8dab1ea2116277dc4df14451e6e4eb837714b20bac3cd8a231df626fc068838918753bee4eb837714b21e6c51184df134625ac49582eb07120ee41dd83690dea18440fa81e9147a3bec31e8a550b02291c26b878f08762e5c2e38761019630ee4278c84972f216c417888708be08f430d461187120bac64d87f70fe21fe45568d6f16d61e4c59a86111f1628f2308c63d14aa291c16f84d7048a1844364479b85d60e245c08b97137d0dde4d1896b12560bac29e83510dca22d445f8b25174620043ba8f691e320e2461e830d03d2032c3cd83770fda05341bf479b8f721eec3b0840f0ed10dde1a886e5116a2e8c17589a312d624ac3cd8a3d07120c3461e81e91e323da445e8d3911762fdc1dc83bb1d620ddc26585b289eb0bec17e88aa86ef079c4d289a312d624b42bb84a7095e379c54c868909ea116461d885a80f701ec1bb8f951d16274a7cac34906ed3e4e7c882330a5616647b24f918466112c7b24f8f973a2c947c54f8d812a02641264f8b883213dc3698ad29f0f0ac415d82449d631b9445a8b251d613e0e37288b3162e1ce42c385890e6e22d45d18f6910022c940f4802505d612347c184e309ee0fc442d4f838ec61d843dd878f029a0adc1c24f1f8f161dfc20d84fc9d631e2c3c7877f081e12343b0479b97462e7417581f51e923ac2246c4e5019630ba207c4e3081e13da1bbc07b06ee1e6c2c18577077a0e242468f831ebe23a45d188131e3d3e0e7be805d00be2b147c1448d877a0e2403d8377091a326c3fd8ba3117e204c1ef82df0dca2942246c53d00f60ddc3cd85890b0e160c1de848d0e6e07c40f3857705d60ef41c48f751f161fec45f86e51f0e26ea7c5c2eb077a0e247ba853d1ed20c340658f87137625bc49b86e5116a20041bf8b8706f93e1e1c483bd1f0e1fec5d188bf10261b9478f4f8783d20e241de82eb0a7a3da418680cb1f0e200c1bf837d029a0adc3b24f8783ea212c6d58b8f0dca258c4cd8a39143e0424295843109ea1ef427b8c3b8b7e2e46204860a89eb00947a784f509a211623cdc53d091a3a123cac7950b65123646f87f51e323da417588e50eea237440083bd07121fb41ef837f06fa326c18682d50f350dde175853d12e624ec4e983bd0712123437287370e7222d42c48587174620047b4830d06fe0df40658b8680f701ec1a4837688cb25c4649898486ef01ec1bb846505d63e147c385770b061ccc61d8803102a2e44393838706fe050c2ab4b918d2a15942b3838907be0b7c4908b9115313e262ea865e9f0f01ec2328c3b11be3a127c0c4190bdd119623281f51d0a15dc7c285891efa3e027c2c05d00be04647c1c3af0e4d3df67bd8f7d0d122a646f34f7d9ef6379c2b38f7c9f031c943918dd90ace0ebc39287230ace04641c387330b0615dc34a8f811746204c5c8ce3907be0b7c5c84f818e4a1c8c2b38119070e07c40f4869505d614f47b4830d019603445c882df0d3e0f7c409880106fe2c2c1be4b9180ca26e47b98a1c88cb11941e28b9088cb14f42324c3b8fea30ea1bbc3771ab53dfe29888f89ef3182c2e7891c86ef01ec7bc85870b120ef446f87f51ed214f4472877507120f841ef809705be257c1bb4f798e6a23943ba8f79078a1fb27beca8314693dee48a867d12393de629e807b0e6a119646f88dd100223943ba82d98fea3da417583bd07120f7c64d830d06fe0df416a82d903d2032c585407b88ca160c4e3807b068e1bdc2988f778696269a03dc97511fa11942bb8583138e379c54c85670aca0bac03d86950e660e247b989a71eeb034471c8ba906193dce29885270a4a041c08181550aba12ec200847d1cd22a0c7a5c5dd04e6197a03dc8fd12ea14f44b988fb127611942c485771bce2a6413d83bd00f61cda232c93b11f625cc1758465077a0e2439c88df11ba239460788010eea0dfc1be8e39056e269c24683471ee61bdc29889c709be1ef4289851703a212c41fa8f4a891b23943ba88dd1002237c3fa8389077a)) (q (ReplayFast.packedGroup 6 0x2e2c39b899f12ce14f4175834f0712402c7f5881510261fd44008c41061a3ef41be502185f622ba7e5c3bd1ea2408429e84f30e0a40147e54ff39cca156a7e5c5610e722f442bb8fa50aaa155c28485071fda039406d83fd06d23fcc0aa88b9034a068c7e550218ac214f42798705200a3fac39c81430aee155a80fc989137940766dd8fed0aad3fd67fa8554a037182c4628662a033034c642501785fa1b7280ac4d71bd12c0e0f48b02a02710c467a501191ca403e3ba900aa01b1354364500b877a40261c48e38a00f13042d650058e0a0d247774ff38ac214bc28480db01ca141c5e489890b32042429483fb1fe60102801c2fb0bba1b72800c2fb15793ffe1c38c5a9ffb05142a24f3588be3cd46f44ffb808a11727fcc1a701813fde7f6855a9feb069c2ad4ff39cca0bec2ad86dd0bba35b27f8c2350c753fbe117833c9fdb05bc05b80ea9fd70bac1c48e3906fe20044094fe9808a117c79a84609d1b00e40198e8c9fcf39fc7f2c98913613f8e33e87289fc30e241bf4fdf8cfa182a620c2eb072631027eec3bd0c230bac3084fdb8136025c04a85bd024a1eb4436423f847e18727ecc04708bd3f5e134865e9ea31d5403b4283872e1c44141837c80f70ef47e1407780ee01ec72a8f5113d93f5639c83c3078a1c4c38785b301920e5c2448a929f9b0df41c082f302993f2e17d833e9ea327047e583551f9a26a44f483bd1ea20fc61f888dc9ea32f4439c8f5113b93f367e5835713813f2e6c089e9077a2db446588d7162e1dd45e8873913ba15dc5cb89a91f870e3c63a4f55882a118279ec9790022005400988a69cc722d41f8cb5916d9063e62c84f680ef01ec03b8f3d13ae0fc4509818f13ae0fc45098d2911aa34e44688b8f1b561b9452c8e631d762a9c4df4e638aee39fc5c0852d0a4a10c47314f3d80ee01ec72a8f5506923cf27dbcebb13613c160848343067e0bec17e8f0512b13d564e483bd170d35f646f843b1af93cf603b807b1caa0ef45c38fb70dca28b45c38987129e3d8c79e89b11f7e3f2a79ecb871a52232c58b8bd1170228525c3c57d1f952a865048697141924be233884100b624bc004407795422e1c4eb8a1300ee063e1a8834f1eaa296203bcaa1170e275c29e807b031e01dc4a0c7fb11ae34a2056c18d015a053203bcfb914b239547b189a312560bac1ca8c9b1e320c344a081e9147a34a446888cb1b562bec1bf837d1f863cf403b4fc394263d5675d89be831f2a845c38a1313ae14f4175807b072a39547dc8a591a52234446587f51b562bec64d830d128228f475d89bf1e7a3f0417587f513ae326c0f48f19134624ac0c7878707061f9415a4e639cc6295279ec0c303ce284c7aa8aed008a134479e840908c13cf622f843b1e7a291a7aac50b08123d52744c1970b0229ca0c7c18f1d110ad615a826e95c307c478c828915c209327bbcadd06192e1e550853d00f639541de8fc3138a2e1c1a38fcd0e72237c5c786e113a63ddc7e9c5330ded3f4600a80111f9f004c4394fcd868e160c4e38fcd16aa274a7e6c3531f5b3eb44d34b87970e3f2e7dd8738970f3d8c49d897305d60e542c485871a52234446587f515f62c5c186837f06fa1cdc0548b869f931fdc7e3cbf708b13f0e72a83491f853f1600988ac9f4f3e9c4dd4fc39ec63f0a03bc78700ed3d8e17583951ec501de74487e500ed3f0e29e82eb072a34a446888cb0fea2bec58b8c9b1e320c341bf837d0e6e1ce40f480a9056e1624585407780ee09ba7b1ce1f11a2232c3fa8afb1ec53f0670f8adf1c353efe2c3858905d60e5469488d111961fd457d8b17061a0dfc1be87371f7b03145c34fbb9f6a237276bced701ad3ee63728fb7916a3ed65ac8d289f6723547d8cd390b6d3ebe0e4827f04dd02c628d8513016203ea7d6c5770b0626244e34fab814e13ac28b4fa9899616ea7d3c5770b06262450f4fa58a5a14cc4d74bd7804600845eb4fa38db618d27d0c9ad172e280a7cfc10902793d867b08a729f3b1fe45cc81209f33326c78c8f8f83d22a227a1c4eb015a145a759c4230a0d3a261758f19061a1da40548cfd8f760532550c07b1542275c1f8c3491a5223445c787f51096268c4b5892b05d60e5472a86e519363da478c830d14b207a406580d1137e2e0451184df192a1ef41f8875b1e852a8603d8e55077a2a825bfc2eb11a2232c3fa87bd15f60dfc1be81d104de015c0f8814d01960c42550cd2911962c5c39c85870b121cdc1ca82eb15f60df415b837f11a21fd4425853d0ed61e54550897312761e1453987bb029a034c18884f903923e52550c34915412d36069831095431ce42c48737056e1fd429e8c9b1e321d9655081e90ec92a861758f69061a032c0a6479589ca2a822cac59516fd0de625885128193161c3ca407b86f201ec4f6897913d6032439589da819327ac38289c1019227a41de8b4d13c233f41aa89a91702277426f8eb317a133f63828e890e72237c43e88e11ade23943ba88e31a72212c4bb893f11fe33f47c581f313ce0b7c34f83df07ca0e340db8e770b653cde2ea863a99fb279c16f8cfd19313a264bc89010aee160c4ee8de715322e044d481bf1e6e1c941c38e889ee7279c34b89e29e6f1a144f24ef9819e04925a6c70512f224047be83871df22d3439c88e50eea3cda5a6c97912023df46ec83870aee) (ReplayFast.packedGroup 6 0x26fc02588151b563f1c527867d0b9e181c3768e49021214c409e4fc79446293c33e85cf0c0e182c31e84091ad6291a7e0c4df172e288a025c9d705be268c4b5892b07ce0f7c025818b0b620ee42988a230b023a2420787810eba213420a84331f8d3b6e2bb89d705be3b6c2b08e7f0a5a1494025850b086220542048dab1ad10fde4eb8a5505be0d241c483f7147a07d447487f70fe22e8c5568b6b1816204c1268245118e0f9c78883df0086085c4df81b1076e40ac1a18a2301ea3f02802c77d0f053f067b8851714261b4c27385330bd628c42048e018ac2141a1fbc9d714aa0b7c1a4838907ee284c70087f70fe22e8c6b78c0b1026231c1f38f11137e06c472484d70d921a548158a2309be144c218843b1d0e291a700c9d706920e2464d81e705d60c3406183f7142640dc4df8a5505be293c33e85cf0c0e1bac376804b1c9220640a084d71a723802025c9d7134a231c1f38f11137e06c402581409f7f06fc06b43f793ae295416f834907120fdc3f88ba31816204c46383e71e2226fc0d885330df2392431e813f148e03d4084902d14450fde27989d714aa0b7c1a48389134625ac49582eb061a030c76d85611d9628c41fb81bd1ed60f9c408c77510e90fde1a48f1905be0e247df83f710d220442d985b707be230626784d5036e0ee454943f785d620742a087930a8a0fdc0a48f9909aa121446085b29f7f0d241c48c9b03d20bac18682df09de13b47cc876309aa1e742d980d710ea1dd44634f6f9ede116276dc2df0a1a142429989bf118e20546d58eda9f7716cc0c585bc9f5b135424586c29723079c5c84f6389c213da777c43320653b6e2049014970f14bc2844b7f8ac214223b2c70505d61d94385839516fe25cc49d8edb1a522344465884b15f62c5c1de8b8706fe0df439c8b8b0e6e064415b857714e62e144e48143138a155c2ae84930aea05743ca814c9db72dfc3b28705077a3eec39c8fad06963f0c7da881296ff1d941ca8f510e0a0bac76d83bd170e3d8c7778d2911962bec58b837f0e722f445c58737032215dc5bf4eef9ec61c145c383491dde1ce45e885771f412dfe811900505d6232c57d837d056e0dfc46887f5206201f43c28a730fca1eec5bf84e51f2a05340f48b4c9ec71c141ca82eb1f761ce47b18941206d3d8e1a78f630e0a0bac7e08b87128e3efa81bc34f1859408e49b8b97129540164b78b9713053f6e81189b895bf2b7c1864f6392fe03447ed4edb8eca0e5438282eb09e640142be8589077a40dc1a48f631a52234446587f515f60c3476d837ea06f34a41a7903591ae1dd47e1500589e61c141de8b87200a1ce25d9c6a108722ecc580503389d2144a818c023004a0c42817c0990d9140b621d851aa00f34a468485b29cef026c73b4f6f981620b2782c63d0df13b7e28d8b0390b22fdc74647659ea21d944ea83bd1606271476f85770b06271c3088b97134d18461a586109dbf0e241de893b11f61c14175873911be2374400884506fa09a478289c909c21ef42a085bf08c6273c331867d1dbe272a782c705077a1ce447287752016269c175838911ba20041be837f11be24ec47d89730a7a2e944e38f050a620d1c5cb81090b3a392409e813f02ea0702782c2eb07121c141de873911ba20041be88e50eea237c3fa8c9b0fda09fc7b74ba5981e0bac26f85131e863dc43de83f5031a07447714b039ea21d944ea8b030aee15f42c189c9138e15842968acf0aae14240d180bb1fda03940aa4b038eca3d444ea83bd13a223f4382873911be238c4728c0f1a721dd480589a70a662c0c4e483691c92135c5d289c713123c1408485291bc6401a581c8e50eea402c4d3853305d61c141c483bd11ba20041bf81430ac2156c2ab85090a0e0ff425e80db1ada400c43947659ea201dc58187650ea5409e1b480fc9f7b137c2894f6189ae1a5c3614c7982160cfa3b2c70505d61d9463c83bd07120d2416f83df102a204c40887f510022c5c1868c9b1e320dfc39c8737171605840f481910afa1a7c4a789871ec131e638282eb141a28ac63c857d09c20ef41c488dd16fa216c4008845146e16fc1be854104d22924231867d0cc51d9629e8fbd204e237c46e88e510021dd480f8764a0570424298813e9a0704242988d02a0530da437c47658fea1c141758a0d077a0e241a487ed07be326c1bf837d1e320b543b250278a7a1c1417590271d0a16241de838906920b7c39b83df0d3e205440987f510023c641868c9b06fe0df4054816103d22c2a742c7051d09409e38289b9077a1ce45e8857720472e5c50e4fbd869e3ef48089022a04b135c3645023869e1c141de8bd10e6e1a5434b90230fea0e2430888e91936280c5048a0703ce3dd631e8f74a04720548054feb8cba3f7638d85549f7b3f745064b039f7a2c0a5d2c4e70a2e16ec07a8ba49fcf20744344b0389e63fac7f388df11ba23943fa87751605407e1de8ef787123bda581c8010e0a0bac1de838906920f841ef830d19360dfc1be8f19037a0b540548b029fcf3fac38283bd0e7215dc2be8fe698f31c1463c8a2a9fd740447f54bad8b7e2eb27f5c34f077a1c1417587390e6e2e2c2be8589129e261c515838920163fac34f88150f0a1fd43dd8c41061a03140a64fcb865a1b727dec4f30a7a0ef47e590050e0a1ce45e885771442407c38287390b12))) (q (q (ReplayFast.packedGroup 6 0x727bdc00f00ce00b45bcc5e11ef60dda47ac41903ea31c2048c90d174a002c006800f21aa22bc47a875100c6019c8758749098a2de435980910b4206ac2b78dc5089a43b437a90ef8c4e0d0a876c6db065a1bc431b4b798016003400790d5115e1d4487587490d2a24345d288f514be018c033889321da16840d588650ade139c6e28c3110b22adc21d90ef16f20d0a877c43b0db61bc46e789150b823272876c90d001e002c00690d5115e23d43a890eb0e92131404886af123943ae486800b001a003c86a88af11ea06b487583c9012143ae3a286db001a39bc48e50e9866a18ea47ac75114c61d2c16788f50d620f2c04848f594be003c006800b112623d443284e721c330c4607886d19ba248252fc00f001a002c2bb85830af224b443288f594c61d443a582cf11ea019403180670796024452f84bf0ab943565d2890d00c6003c006806700161c2c2ba8dc50a66229486a891521c2007433484d70e1e2354873cd391a9d4386007800d00164382872c4d7037e438e1cf85bd1a121c62870c70110cd0f5e1eb8cdca1bf3374436886b181e2d6428990dd8d9e1c3a86dc61b01f23cb286ac6db005e003c006800b005a1824305863d0c861bac333889310e6007421d804509ae117c5fb8dab10de226c66e86c30aee160c34a874712592e96486800f001a002c5e4890909be2e9486a88aea1b315dc3a550d78cd2007286ac90512122db446888d3109635bc27b90cf08322452867d0cf12412cae1858b2b09ed434e3ca81f703de034c868c41b08262a22867c6db005e003c0068067001600b41bb86090cce190c63390cd85be21ca865c00f001a002c864cb6d10cd430e3c988ca974b2434861892d0b062f2448482e911d6003c006801f00160bd445389050e0a0e241de8bd10c22237c46e880106fa2e941bf50c7836216da862c4bd0ab5430e03280630ea21c9c17a83aea18314b46e250bf8342070285ec1c1026d42ee340867f00dd42e60738322a16f0e1c19350b58a322be657c861aa1672e2422f50b1887e110453a50af87560eb40374ad58e4a1c8c1d583ad15a9116e39287230c0e05fc22d50ad89c230d2855c4df01a2213c27d50a98d86429e58786e2a14b082c30350a3873e0d240fa909ea1432e7444c509f90fa1fd484ec5e921371b541855047a08e179a84cc20b0d0219fc190832502f601ba84bc5c505da1ef2543c1ef150d42561e58110a1270e9433a8710a1231714176885aa11f0d8c19e508580724212846c5e721172ab4469870ea11314b429250878d2e19a463486fd0cd21dc444c50858f0241ea841c39521030c3459584f8a0ff168c358874ea0fb175c2ec88a8a0f712bc0cb8a72886713a42198518a0f308b41b38262a0ef387c3688e1a818b0314177830ca0eb0e7c1a587f510fa0c4c18580cd018a1b5417685e90bd619cc33a840d15112dce284850b02fe2dca736c6db1cd941ce0098015007916462c88b009ebf0d447af507189d21d72837c52909822fca836c4c317e541ae04d809508c141a62708544a0cf3ebc1be4ab981a2351455c830c9aa71a7421b8d529f3b31f43884d2f83ce34ba000c0230042000457a8f9d11ed419633486caa0c719a436150619a52417e40288d6a0bb05240a280d6a0b72cd43df505985ae0f7a616c34b1859415e26f89c4a0ab0a941d7505387f610a2828c65d209f100425d844ca09b335c825cc0f206d412659584faa08f2ab43c8502f813640ba822c70507861a7c39b4b638d0e2d8a821cf8d03ea262a820c5cf0cfa00b4017860aa07f2264361503d807200d428c4b4d85d60e4c5a6503b87123c7281cc8e914490fc61de870507e21ce281bc43b206318543698512a0570d5403d4d759aea3fbc3bf866f0e1d3fbe1cc87129ea30bec7f74823883a208c3c14f3590da36a4793877e9aeb0e5c415c6710e210f5e684870e8097012c4f6870513823d444f383bd05be0f5c2bb85890b0e160c26b882b1aea1cda415c9e709ae27044ee82df12ee24fc4f6869f0d2e046c4158f35172e26a279ad02d008a20546d58f3487af270416f83bd0e0a25dc49f873911be237447088e311ca303c4008d6f1a721dd481689a920620d1c26b8e4918ce1b2433386950d3e1a5c34e89e513c6175432f82690b7206c40db83d720561e3c1be89dd0f4a1b5c17980fb0a2d40c61de87050e7223943ba88e11ade270416f8977127e23fc1ef83e5071a0e2c0db84d718ce1b2433386950d3e1a5c34e89e513c629cc2ea865f0f02231433589e10c7a181a816c355037e0f92811c3390db93f1e2838fc187fa3ece24884289e33155c03bcfed0a19012e03b8ae100953c4627a86dc9db706fc5bb4ae18e161d4a1fbcfb31a51012e3b289d7134625ac495807714b63d4452a838906920b7c1fb804b147a07d447487f7174635bc5b58813049a091446383e71e220f7c02182b9137e06c40de85b120561b2c511866b0cda1e04744404b87ee15dc4eb8a5505be0d241c489a312d624ac02587f70fe21fe45d18d6f18162cd440988c707ce3c441ef89bf036206f40c583b91c9240ac6338e7f14461604744878f0f4a3b6c50987951f82325407d84150a321e0422b8ae09db715dc76d85330ac2155c06d80e5027e068c0aa404b93ae0d241c48c9b03d2079c175830d01863c641fb8a551db6284c7b490370196) (ReplayFast.packedGroup 6 0x43c47a988f91792242487988b31816444449690fd1e82316c34a90f3116a2e8c005800f001a241417a88a7179224247b488bf0eea22ec6b78fb9003a23ac0328063003e0ebc39486670d861b1416b82dd1cee1fb61dd87ec98b743cc45a8ba30016003c006890505ea229c5e489091ed23d4c47c8fb900ca018c1d78c5b21e622fc3ba88bb1ade22d45d1800b001e003448282f5114e007404888ad11d6007c88a836510e60b7c81d8f570d960ee41dd8e76a22b018c0158029222604dc85f874e9e8303d40848f40a227018c0158029222543f6888892d21e622d45d1800b001e003448282f5114e2f244848f691ea623e47dc806500c600ac0148577075e1ca433390fd0d2a1d3c195911387960cdc85e50fd801a002c00782f5114e24141c490f3117e1dd445d8d6f003a1b0c36285b105ae0b7487e83e0a2232f24484800f001a002c17a88a721c22412887c705221d3d4e5e4890921e622d45d1800f001a002c04888ad05ea229c48282e906a603447a9510f878a387255cc35315712f0634e8bc0a21b0f940b383dea217121c64a5109a1fe0f840b28c84a1ff05a46424dc59f7200bc015800f001a002c6e2850d0ac221942de85b3037e15e487f5107917a34e445d8d6f0d920f542de51058d3a161c39a51039f721b6c00780670e4a1ca439f865d097a153423d4fb9801e00340058fb8a20315e466e48cd872a233287fc8f90a5e22e287ec3b7001e0034005801d012222b4475801f0aee065c3a78e770d2a42a287dc1f707360c2a870c38921c143e61de8866a1e3003c006800b012222b41a690f09f7322bc04888ad05ea229c482834d1f7143de3728b5b1829356e3828d5a9f3f003c006800b1f3e219a87ac6fd18293e7e382800f001a002c04888ad069a0e241de86e5116a22cc5ac8b170e261ce47cf88aea1e7003c006800b012243b637088aca1d707d4641cc830dc543864828705077a003c006800b012222b41a682e911e623ac00f86e5116a22cc45f8b251746200458b8775061a0c2c7b4837d06fe1cdc39c8b8b07be032c0e48285056e064420750cb81ea41260d881369f3f00bc015800f001a002c28685610afa21927a0cf7112192d3e0df83e1102a2e3c6624091812243c2595cf3b0f8607e246dcaeb103102460488b2b11b623e42988e930dda024446d902711f125462e185c50eb5236e005800d001e236c457809121821b6c033802d12a20ba404890c11212002c006800f16560d2c0688b4f0dde1bac7cf887303ea3d027cfc065005200b46e7c26304ce0afc1724b4f81224304484800b001a003c46d88af165603440df801d0696135c3a8892d169e20648058866969f2e6469c811f169e16ea595c00b001a003c04890c112121b6c5958dcf0de61bd448a8531068e229420c80d11f3e41241b388fca0930ba47bfc1f51efd2cae005800d001e236c457809121821b6c033802d165625427bfc41915a60c3c369904896573dfc59589209eff02441a3834b1efe1bda595c0912182242420c800b001a003c46d88af05d22cac32088930b823dec45280d11f3e179c3338725070e213c27e4f9f91022cd427e4f7b8a62358e1b886f69657024486089090016003400788db115e0ba443981f505be2cac4418b9d0ff6226418583870e4a199c6334b2b83ea10641748f5d15a6199c3698725070e2caa665c2df0489236e8658d6311b60244860890905d2018c01580291f3e245487086ed1ef6034466550e1a1961bdc1cf8091218224247cf89150832358c46d82e9001e0034005801d0cd24384320887303ea2c7c7ae50e19f3e236c1b386489f3f3e7c007809121821b6c016806706ee199c86ec89921ab2d64867c39f0e31432e6b188db0122430448482e90db6003c0068067001600b429888a501a23dec48a83770cce3e7c44d889910962d6486e84f89f3f024486090ce9ef7003c006800b083213f44268851155a1fec18781f511fa190400e87b11125358e6b1834701220d2c47c8e93805600a47cf4d63868e236c04890c11212003c006800b0dd614c4452834f11fa37fc3208905122a00744498701072a1ec4537871291b70244007800d0016236c1a386f90a62354e1a588a4974b1b4c27d48db91b61fd446890ca91b71b6c6e789150122430448482e9001e00340058ba501a223e429886f906e221cc1cf88da974b0ba41cf830c96f335bc6334a5f955a3d724a8cb79122902464868063005e00ac014800f001a002c5d290d5115e297c87580910dee142c38f890912a2229c6318ccb91f206760a0813d033a0702048c90d0016003400790d5115e297c36d80911ef6242262fc4df19950246048892d121a002c006800f21aa22bc52f8ba50ac214cc43288a509ce43b462f90e11125317e273870314be23cc475800f001a002c6b1863d0c82245400e887309ae33746a9804510da21ac4348dab181e211458b8de918be145c2a08bd10e6a105c07c82bd1d25358e52f86db001e003400586330d2a358c00e50ed801e0034226808f0976130c736891ca1d72434048892d0016003400790d5115e297c5d282e90db643ac2b08dc510ca1bc438184e71b9e2454879885510b6170448c88a921da1134354832d0c6943ce6188513123210c487650f185ea2402875c90914be1b6c7bdcf7b122a137c007800d0016106427b8b251a6a)) (q (ReplayFast.packedGroup 6 0x33544844e93871242da72cc4e11ac9354e1c482eb1b6d2fb61d1871280cb00bc48a88f3003e122c20980650efd24b6087834491fb1cb402548f9a10e0072219cc0f02bd04b6273812c861307d47bf86d515a5019e20685c30bd50196475801f05de018e176875a80530244015802d22820194007800d0016018c456843312120c1c0178915005200b420c86e9116a22fc5ce8b250eea019c47e8263045a099c44982d30b822b4c5f680d1061223e4824915087a303d41e8412d8b1a145a032c091005600b4032914080cf00bc48a81f51f150196183800f001a002c03188ad0dd222d45d1802f122a4514031802f0c8a02440328029005a451a031c00d0016003c72c88a7005e24542198909025a24b46a988f91d26243420c8063115e325442588d122b1018e48484df1cb200bc48a809100ca018c0338751075e1c94333868f1856246655189189aa704b4496800d0016003c72c88a7086624241838091022603440df8d53067e03d408f87ab164a42f445787510dee1d2c28f85369aa70edc3088904954b0e1c71c412d805e24542198909005600a48a5890d09be457c47c8d53025a04dc20c80f5154a057a8afc4331212452c4868583001a002c0078e5918c6229a8a5c00f001a002c00e8e59114e10cc4848307005e24540488e93114a03440df915f10da21d43d68cd70eea047c07a833f06820edc10b83e517a60b7c48c914b11f9457e007800b001a3a4c45281bf003a457626b85bca17b43f436b8c349957342487a4c2381ea308a219c00f0016003421990bd114a43044868e59114e0c1c0df9153115e3e7c43284e70af232ac8adc86d0b6d32ae0178915001e003400587d5181e30c448c914b10e632ac00e5153801e0034005915322b334a44335153837e454c46a51578e06163439c4433801e002c00684331159455680488668867002c007800d086622940df914da29a22f48a9cd390b7a135c490514d860e1ba2219c02f122a0034005800f1cb2229c1838091005600a421989191aa614bc4868c271166302c096813701ea450c4328f9f115e0e7c8a68def10e607d45a28b5ea29b309c45f8775116a2e8c0178915060e00a4007800d001600b41db833b07be0b4c12e914590e623a4433514389ce15e428b412d8122018c09681c1033e0cfa6a9c063005600a40ce443380c600ac014819d005e245437088b3181622ec55b88b517461704006800b001e3964453830711e623ac0158029003e14bc486843b1baa185410b82bb1aa604dc07a84331bc214642bc85850b0213ac432878f1f3e1d84457839f2255354e031812d0382067c1a14307801e00340058347060e22c46a988ad1cb20d344534d53868e003c006800b1cb2229c6a990bd80c600ac014853303390c1e1a3800f001a002c72c88a71aa642f4496830710aa45148a14e938a623a4a8a2c00d0016003c1a38e59114e018c0158029069223f48a69144a2870d1c048833f01ea04240af890ca17b0034005800f068e450c4928e59114e0d241a588fd11f2452c449915100c600ac01483cb228a0cec85e514580ca00a40169144a2a300bc48a85c101220cfc19e80f50212085c48684df229f10ec85a514d867604dc0cf81c0860f0034005800f068e39644538307069221ca183d143060e249272cc0911cb10c1e0178915001e002c006914b112617045928b9d068e024420c8ad31cb2229c18384fca29700a401690798c8241e28a1c347012200ac0169142a09300ac01483b7067641241f1514989be14628a3c22d1bde4516820825ca2870d348a0c325120144fe2aa913d898a197289dc6ad0b3e1d3a89cc18903161ce289bc33b0a55410616082e4805f410401751358eea21427dcc2cb046d3de65bb8b990fb100be017802d1f723de2899c2df073e37da7dccfb9012217c436e4fb980ca00bc033802d1f7144c61ef8711225f2d64409512d89d229d2894c2b9225144ae0e781c7061544a615683dea24f0d7c19e5041a08224727efc5cf1fbd42de4808091005600b485b4ba588322e9461951258d820f9a891c6ff0e25448627084f89e2f0e6c78b511f87360c2c88ec28507bd446e297850aa2331bfc60a5005a00a011a88bc4af0c294456409911396b230527c7c1f11f1d3d9e1ce8f66a2231b945c683e0a207190437c50fd873e034418687f90fea2cd446884f90d9e30527d4c5811f51213e068884f186d43ce3348718a1e32b7c38850e18152052a415c3a51055420e65185189f73183434885cf0c113e7e017802b1b8b158428648078ed2201a460c4e1118135d6227852a97931c046ba48c181a2420a048c00f001a002c00e86db005e00b487988bb1ade2f2404889150c16063e3338c688123003c006800b21e62f2445d8d6f003a31a4006800b001e0bd44538091115a43cc45a8ba3120a30f40fb88c103de2f2445d8d6f003a3bd445e8d39164a23cc475801f0bca1b046e285bd121206f40c748c1801a002c00782f5114e24141c490f1179243cc45f8775117635bc00e88f311d6007c1f386c907be06f44604f538cc622a25e4c00f001a002c17a88a7120a2f244968f9f21c224225e4c00f001a002c04888ad21e6241417a88a70712019403183af0d2a2f2445f87751f723d4c47c90fd0e9e1d2438d9103123943f619591129ea738e46588f41876e316e2bb874e9793) (ReplayFast.packedGroup 6 0x160c69f86e0a2e31a5c4cc516f89be30c28b6c0e70a1145ae1138260a2d317ac36a830ea2cf18fc3494fb394d63eca8b2c3411f720cfa8b1c01901d92256192832102f622528b0c2f70ba60c9419086070c1205ec24d8895854a01ba08dc11b1129457e3208b20a1b72b5c60590310a26146c35086d309d213ac86d503195ae302c818515985be1b8c58786c4a2a7174c30551518b3a054c2ab514d8a5a141a8a5c49d02fe01ba798c4ed1e61451e48a83ad0e4d45161158634a28319cc63050d39e4e16cc2db84cb02ce2a4a866c737171644e41588a728bdf009c01285eea18b43142ab50bb81a63dac5fe8c84a15f25c400980150022229284cc17b01d53b0e383885a95230464375805f00c2190c34786930e4e094c4c68641132217043788a9100be3b0a548c667010201fc02f808300c2089417a83250186297436e85db0caa156c4308e9d01c226042708419152141ce66b889b18d140ce050809d04c21bc412e4f9f85ba2a4a014c1f700513e4e1f5903288af102428680c308ae049256ac6670d7a1ca41c383e68017002c56a4f91801642ba7bec00b20e52d8e0058b629ecb002c85d4e238016388a773c00b2131116e005845a96e7002c5b94de78016379a734c00b1ef937760058f909ba7002c7b24d8380163e4a60ec00b1839021e00580869273002c49c40858016021201ec00b0079256600589588113002c044403f801600fa5cac00b1cd101060058040929b002c4a64a9d8016377254cc00b1ba52a5e0058a98950f002c54e406f801601ba541c00b152d24560058a8286b7156c1ad855c921b434c642473b801600fc02086db1b0618dc4498f9f122a21dc5438ee70e4e1cec4568f530a661d4445c88a5003a22ac21d84d7037e160c5f08b950b751cee0058a870e762454860850d007e010436d8d830c6e224c43b8667010e00ec37088b5173a2b440f3890d00d203a44538ceb10e60b94130490d80161cec430890c9dcf002c543873b122a4304286886102f624326c1cf9f122a2a1c39d8d830a661bac86087270a1a05ec77350c1893610a26c1c00b115a245439d86670db600fc02086e1003a22ec6b7864509ae360c31d4f9f8e762a1c283849b0852245648a873a9f171c0c2c687349dcf0c640754a8780161cec430871b0e4215ac543473b801600f4020801d1dce22b437088bd1a721cec45c852b1eff15dc66e473b9dce22b400e873b0dc222f469c856122022192773cf531dce22e27a9c00b1f153b9e005873b0ac221942bc84e7003a1b6c01f804109ae3374436886f181e35bc61888930c6e18ec3208695219a1b2239dc00b003a1b6c01e80410e463dfc4328ee70ea222ac7cf894121f21c0c295857d0e7622e446f88e309ce303c69c851300161b6c01f803d008200ec21d84d7112616ec31b81b1037e1bac376813f11493b9e00580870e5241247bf86db011222b4773850d1ea642de248847aa0930a5c13b4ffb853a0b92773c3191ff63b9c4534f7f801602143948f7f0e461b6c01e804110c23e7c3a88b0d0e7e1d0c456894d0dc222d45d18ffb0a1a142482490af075a12447f9504980160ba445686e1116a2e8c1c388a7069a0c2c0f38dd912b214e436d8365085219343034ffb870e0ba40618319114e0d341864f9f8016021404487550b5e3e2e2968e68969f0d645a74f7f8aae3a4e0b8815496f31a5431d4b4584f20a9a598c29504ed25060058940950f388c454492180160bd449088ad10c22a0c1d68a870dc622fc3ba82f5003a002c01f803d166e0d141a08873076e0d8416f902d11492a1e1a383590646038c45249418d2a1a5c4a688929243002c01f803d15b52476191832706da084248ccb79102d245633e88a8921b2a0c45449098b2e0f0439e49018b0616ca234c41b08262a1a1fccae5087e11a41fc48f383e607ac54448eb85d6219a3dbc1ef05da0c3a184c7b709f50c1e068800e8123250456c40658d4e1d22014d093074a2d12005c91d0122002c48c401f83460442007c41916620c22006c4e70af2144a005c00b001e0034014801f06ca22940df8367229a22b2017c59d0a4d00b62ce8d748057085c07a8344803f2404486800f001a002c439802f122a007c01588ad0dc222d445d8b9d17ee248448488a48057007c007800d001621cc014830706c60da445380651149007e480890d001e003400580291162007c1b488a5037e10ec01588af1f3e21942738579194e144a015c00f001600340148369114a0d8c8a988a6803f002c007800d11622404486887300520c1c017891511e6007c45686e1116a22cc45e88bf173a2d645d18c0b1a721dd458388651f3e22bc015811306c2229c0fa8ceb073e19cc33a8313168a0c2c70f82ef1dad00ae007800d001622b44398029060e024447988eb005600b44528373037e16f41938cb116da129c1c385830b0a231c1f082d51017202c1e34b0789ce24962bc8c308333051c1dd8198924300bc48a800f001a002c43985c100520d8445381f515a5242621d84191ff501960df80d100ca1eac5bb4905821235d2032c02f122a07d45ce8ba319d62c1c189830f051e0e740324901920a3a4c007800d001600a4439890912020d8c4568361114a1b8445f8775001e00340058873118e0b7c4904909920a0c1c017891511d22e8c45a86e9124a0bac2e08e932182))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2461e84b3095e129c1f38c4908b20b847d68780a39b0edc8e5d00912f947261ac8217166e0d7c07a833d076e1b8c0df88bd117e2e643ba811f07c2471e0618387064534163518d05057246228e1c1e7184946f617a8e52a2e30bd48d54d9f99ae367a476c01911d9336666c873c913f227c27b4d3f869e1192678cd150e6d339e6a580ea967f03cc80b47ef808a0d540df82df09ae16ec436886f0faa36ac6b7824d1bd2179463340678e5a019c3f7899117ba46f24bcc41b1ac91fbe8b88978850f12242de406792f2471c69f8985133a019c59f86e1117e1dd445e8d39173222cc58b8931012633c46738739171615dc2c4807d0fde2444293897101ea06fc09183e507c201146a8828705c1019e69f8985133a470c4b881090a5e26048e48cf108321b8445a8b2509fa106437088b3162e22d45ce8931013e0274049808100fe23c404180c3026e0d841b28f3d12ea07d40658abb00ce1b342e2873917161d842c4878ea39325e48e3c69f1331470e4ce8d439a861b8269fcd3f133946fe5ee8974a313170430b497999e225e285ec34b2179311e2be873492f346fc4c88979130a160c623873c92f3470c4ce91bf1322170428784652312237c4728cd70eea185c10b872d010201fc4be83cd201625e48e2c2f5211d46fe8df897517ba26748e1c6e111662c5c8c451c183a608428dfc2390e5a46f68d582f5009625f28ddc66d0efd46e6200844ea36f02e436e4d9b81e6366a8dac0f30846366a8d9c0c3061a039c4bc51b189ce16346184965884625928d7c277235b1ae432f51ab81e61b728d4c7390326145a8d3c41509ed469631e9028a34724c404988f123430b5c7cf4ebf867e3afc1a1519f89be35928cec63d0de90de625983788b2b302c58b8594a33708141934c01808a0d54600519991be23744258b5922ea13da599c4091665465e3c69120a32b03cc4ca855508f232d26cecd9d0aad464e380838f0e21464625384b30d85463e17a8326a31b11e42aa518b8d3e29ca532c63f14c933ee67d83de9b430b7c1f34d77879a2dba59fcb3f06b235da079c0f31b41461e1ed8c6691b3106455d40f381e626744cc88d919c5449689285baa3030c9405a8a989a1f06d42db48d98aee23643078d0ea11b100c2274cc186b231d246cccc1131a03cc4ce88d9130222244c250778176155a6d2c28907bd347633386bd0e520e1c1ef48d9998201848c288d884ab0d1412a833e95771b8455d85ea91b323644d08cc10252143428389950bba176c43080db12e203cc4ce80830dc222f469c80b50a7234742bb8c7f1331368e60491209b270bac1ca830c9a3b176c2ea8d7499db1d6c83b877e997704342954c6f8a1a036c29c48d981e62362621c669211903ce8c080f31331194655b88e110690e9e2bb84df1a5903ce2f0811900c203cc4bc9185074e2604286899501c217742ed8860874f364c1d389a10cd226442df8cda874f0e9c07989790bc232ec08c809f013a01fc02f808300c231bc391868f0caa19442ee85db124233b44d28a6306c616a42ad80bb016e04dc621853699db25f41d389851b2626446d18d5b11be335c21d8be098df0e9c4c28d9313221d444d28da30b0633b4623d04d11bd0e9e6d08cbb09ae14b44c0853112e216fc1d3887911022c5c69c8c472316460c34a8697134a1d1c0df8be8988f0464333866913421c8c3a889a512fa368c6ad43a7997614b44c08c5301e625e408c86db0b7e028404e85e70bd61ec433381e713421c8c37786eb0ea20c9413389a512fa030c4ba8da31ab6369463740f38bc232ec08c85bf0142027402f82ff01e626542ea85dd074e264410a852d18a626042f385eb0f62199c0fa89a112ea1c8c59ac6ef0dd6099a1d3c985132203cc17f85e1197616fc498809300be23c42ee85db042a2184052843b166a311c4d0866922822e0c2f38ceb03ee07bc20689750ec240cc3c18217074e186c68e8718988f046402f805d075e1ca259ac9910bba017c17f85e1042a32ec3338ceb12ea40cc5488c4681e7018408c8cbb0bc203cc621898111022bac20c8b3512e214c44c284d708b210ec6d04b3580c204642f080f31886260420c888115d62cd443c8ad705fe020403f808301a213ec26f84e1130a3a7426b84591bd210c44ba8d93132a26442f08cbb00be17742ed8861042a40cc10b8bd3021a2c344d24c43a30a1432079c88115d62cd443c8ad705fe178465d85bf00be26542ea85dd13220854079852d0a6626144b8843b09ae186c22f8217008a40cc4ba40f380ba0bfc061898101e610642988c4309f532ee03081191976260428383ff198210a265dccbb133135260df8d48997733044c68cbb230e36848c5c5bf19b6460c4d086970ea22692676cda319d9461e660898d197619a44d089950ea217542ee85db134a26444308da3230e2f8455b88e12313356c4be5187886210ec4c2810d0a51460e26b84190d8642842f3508b99b21cda65dccbb1331336e20c8c2b0bce1b3c8454cbb99821bdc66d8cba9f0b030c0924cdb931a3e144d086f7068e460c66d518587fe10a28c1c6690b7e07d42f48883155a1fec469839f14f21b441855181932a173c4c64f858dee0d8c7c2517f87fe43028bec0a1013a08b41b28264a2f71b3c39a5179889a18ca8bbc4090c0945d62048b330e1d45ce2c18ce29a7f) (ReplayFast.packedGroup 6 0x16d42878ac50a0e14342978ce690c3039c29c45b580ce26344c285b501e6020403f808308a637943708463116a21144ca88cf1d3a1bfc27385790a8116d63e48067131a18fc430801908462ca45ee899d0b6a315c66d850a98af019c4c6863f00ba45f407545b580ba16d4283850d0a5e03aa5eec119229a32e2430c7c917ba08b462b886100ce263431f870b01e6028404e805f0106018413286350c6e0d1c3538431089a2664348850f09ae181456284091942267458286e89943328439f8f1498af019c4c6863f014202740ff916a97bb269437e87c900ce263431f808100fe020c8d58c571e7a25f46768bdd22fa23444ce8971171e351262bc067131a315c2118b28988b082c6224ced872a1c4266dd17d0a7132e6033898d0106046465c850d084621842268ac89973019c4c6805d197214cc2818b2901d532e6033898d0c7e01747828b2106e203aa650cdbb016a2b3a629c53318730dc437c47c992ea1f244ce80f31a4e1b74040807f01060bd44be8f3d06a223325a3c217168d201e26b889b116d1f264ba87c912e2266426b81bf116e34ec45047c99332020c040807f1a623cf4299811909ae0e7c1a488b7113622643fa8b5914f21b448d9850886b7170466d406780ce46aa094c4011cd9019e1ad8119025225c42f080a1013a020403f805f00ba020c1b482f505f60bf479e897d075e0854403833904ba25d43e487f511a2019c3938d291341019e1ad8067134a1d444d089990e0229ea403c35b025225c404f809d00ba04fc09b853301e10d6e403899d0dc222cc605812912e203cc04f809d010201fc0418c39026e03d40848995130a450c74e86dd15fe366423c835a98732674041808100fe45c479e834d0dc222d45d180f301861b741748ca0966b07541084807933a1b8445a8ba312fa04a44b8808100fe020c1b083651e7a23a44ba43a9900e0ea221ec43d0c292a46073850c91db0d3487b489f9e7a1b8486a88b48ef72c945ce889e895f089419e423d808e032c3bd412982522684040807f010608f48b88457873e3cf211ec1291342115c11e8aad11a6349c38844578cd22662094d171025108861b186f48253088411e8aad11761b844ce88830bc204a4391872708ae0e1c3fd808100fe020c79e88ed03ea12bc4ba48ed81e6373418544af895e088611e8aad1176019c4d282210ea234f2110c23d155a234c45d88830ff608844c8808100fe020c4d086e1133a04644cc866922e23cf453d834b073e1b446db90fd06160c344ba898103ce030c59a8508847b08f44cc42e1876e316c2db42af87c20f9c15782e0847b08844c885c1047a268433485e708122e0c0f380f311da1d5c08c86dd152225d459a850719b6260259ac0a1013a2cd2548c1f5197123b6476899d047a26840df83590dc222f469c866900ce269426b87cb215123b611089910b8208f44d086690bce2e0c0f38113010201fc041811915223cf467581f703de25d4476821706ce1bdc62989852282103421d861b110e2d645d18931012623c41a5839f018a33b2548c2211322170411e89a10cd2179c5c181e7037e2a441b182210bc22b5632486f49523019c4d285c1014202741b6825d0dee085c629898509ae10ec30d888d20e634e43e5423d80ce26942f08129047a26743a8872322e2199c1108991010201fc0418f3d19d62b444ba84af83ce0d9c25748ed8bc2017403090330832260428488ed01d512be050809d0dea1bdc548825c88af03cc1a58d00847b0d6411089910dc222fc3ba88bd173222ec55b85e1025217048df84af037e08f48c48615042e115c3338729070e0f9c1f082df076e25d417a912688af08844c885c108ae179a11ed1bf0442264437088bf0eea22f45cc88bb156e1b7c2f081290b82028404e81bf15aa2b442f381e70812115c30d82170a1a030c092823d0c8a30e2257c6e1117e1dd42f08129010201fc0418f3d095e3ce40df8ad49e7346fc11089910b823ce42f34457837e115a79cc4090bc204a408980f300ba14348db80ea895f1b8445d8d6f18d208844c886e1117635bc77a8ab70b8218548c488bf0eea22f469c8b99116a2e8c2f081291262024c47886670cda1ca41c380c5225606fc89291291c7212bc0cb90850f1e42c479c8c50a37f1b8445f8775117a34e42f08129237e199c3948387037e0f9c36085bca37f08844c885c1186626026a3c0f30102017c32f8e5704ed350e17a8aa2989f19a444f48098832310a110cd43133a08844cc91bf037e135c04988f106aa011416f87ef04961f645b587d517322bac40b889b024a37a422f88c7205a1b2c3648169082e0a3c15e90848f9732342dd46a58b8a071c2f4411b82361a92110c067134a351c110899d17ba25d40228067134a085c079863b0862266426b87ef08be15dc6d58a631136268433488b6844308840228359042e06fc37488b5117a22fc5d18b990eea048c07a87c9068a0edc1f282df13311f26040807f01060bd479e88e912f908861ac8931010201fc478808304420bd457f8f3d07d225f41c486e3116a22fc5d18775018a44ac89484a7989e087a110c083010201fc4ba91c91e7a019c1ac82170c1e24c404988f1037e1ba445a88bb117a22fc5d18d6f17ee2e6469c8775239a0d1407a8c5123960ae411087cb0f9e1f243e687e9101216dc0cb83c700fa)) (q (ReplayFast.packedGroup 6 0x462e359874e90af138442b4e6f834639ba8bfc5c1186545f60d681a50aad45c65de8bd0a2d70f2c1e48f3ca24f0b741ef44d389a6105c22c50e18a9215040c890e0a24b09a415350fd91a2212c64a50f189be36ca875c04b13b1435684389e6a16306b419f50a9836e39da83ecd5b20f71f448c95073846a18d2824d1930fa23a12819c47908993ff6249847c9fdf15e42d94f4f89be3ce6861870e9e5b27d40fa89c29e2f15742aa817302a93bb603485749db727ec33489f49ce31c3c38090cf13b139be05d81549ad310646b44e4393ce276c3d889e29c3701740088f7c9bcb0b1c3324a8b8b82179a26cc9e3217a26d225ac4e303de2a2a24bc48f0aba15540b984970ae9123e25a848f09b1374e1d9855d0aaa37360b984990ae9306e0df8c1b186936de114833c9b3b03441a58c6c9b330f246cc4d9b8b461ab43a34d998d5e1d226b8c4df0876106426b8f6f1861354e16786b49a8f1ab45264d3f80ba004c00a8011115d34f630889bc9a7706a45634d3183ce2e0a693c2cd11e134065dd89ae91e301744784ced80ba169473c8013002200fc01e834499cf1b4c75a496d847223f23b2c2ff0ec915c617e896c8adb15b4035857096fb1c145be48f3804a23ca234c02508d1336e01c90b085071c0414147658e5a1d92661c0371e59230617588c099270d44875496587fe259262ac6db1c85312e48b8eec988b0d246a94bbb869643f2598c3491e2d2bfe3808fee958b1c1c7fe4abf898a39ba4d2c70119d916463818590934300e483d499d8bb239c24ccc6a71e6d26562e88de48f370b143cd4991897646e24c6c5f722fd26160f0904883ab075459849818baa41f24bec05d0026004400a8892803f02ec00f497580ba004400a8013129925c64e9822d148524c602e8bba91e3004c6e943d19422296c0af8a20849b0b7c5d18813118d03ce204860c8127005c1028a9881031eb43ea812307a20922033cd3919b901862c1843b08b240c4416405d80ba006c6cd405f887229ca02ec093132a0174079808100be0184033842707fa35c2033c05d00ce46d44c6423f836e312a10ccbbd120104662be85b2810735b42aa407f808a0d54126405d80ba019c4c680f30126181202ec067131a03cc02e898511e2267408c86430c7a26644ba899108760864049860b040a01fc041851309be2604286831b0db9020e040805f10b2302c55b8277047d01fe040807f010615dc2bc91951d390866478899d00ce2634079893100ce26343218218847f10ec26b882d08be225c07989950cbe1a5411f86c891e301744c28067131a23c44cc89710bfe26544be9173134925f6079808100be1a9c32f81d504ed25c6033898d01e624c2049c093132923c6033898d01e623c4498c9950c16024e033898d0cce19f404948f18106020403f8067131a1b7c326820b1e7a1b8445a8ba303ce30f44be44658a362b8c5e8431785ea04241b0834080bb01744cc4219998646aa04ec01701d501762878ac500ce263402e899d0c8618f48a689911302086440a889b062e143c4ba8083010201fc79e8d3f09ae119404e80450f5e2dac5fb845f05be1b24309824a862f143c562914d12ea019c4c68081062e0bd41b18c93119a081411b9165067a2afc1db8323070e3c7210cc05d133a019c4c6864304320c5e4ba850f06aa119210cc05d133a019c4c686430c7a143c562914d062e36ac3ea87ad130226444ba84d708ca0bd41b18c93008a37a420a840b119a079c102824d0492459416d821901ea315409048cd85ea2a648c0801722c90c5e3d689810a1e02764ba8083010201fc79e846501a23b6a02ecbf900b9024e04e89a080bb1b7c26b850f158a2334333805d134a1d5439189a10cde19c4049405d919a199c2878ac500ce263407988f10e52182c079805f00ba1b7418b83ae91e3135c466889b10da1b7c4d087570cde33742878ac501e6020403f80830aee1d1c34a86c911e215ec2bf85bd037a468a049c50f158a03cc040807f0106024c2bb857d11e3367474e409391be1bf4882886d1262024c4788da90b761cd43c091392315233644d84d7013a1b0c4d08067131a1a542878ac500be01744ca867d1fc6351c1d748078a6205023e4c1e70c11027604e91aa8b6b469c2058f9881431c04466409d92fa020c040807f013a267417a8f3d0e022334041808100fe0d3479e409f8e020e54878409d85fa0bd404e89750b6a2604040807f01063cf40508971013e201c4cc409f869e03441748931012623c442587f5186a13f404f8e1b082a3d3a050c083010201fc79e90cf11a2212c3fa85b5013a25d44c081130106020403f8f3d1262024c4788aff08ca0fa44be84df190a0e543ca80d3234e0d247cc409d8b6a017462280f11a4e027204fc2e901a20c441ca897c813b020c040807f188a3cf4033898d0c860ba42da8981073e29e446887f5013a0d1c1b890fd12e1027617480a1013e0274133826503ce0c440688971067204da2dac067131a16d44ce81190f9246d42864b3fa22621523e4c5b5133a1f2459f8067131a32e63218c52967f1f242da899d188a017459f80ea988b019c4c68643014202746224cb5916a2d6453c489f8b0e2c022dac083010201fc2da889e9943039c5eec36b064916d62da8bdc98af0d7c1904bdd81e632d22dac067131a03cc02e80190846) (ReplayFast.packedGroup 6 0x55a8fac5a523e9491631d9245161947d62d188f086e704041b9503b80b6224433d4fd185fa0bec39d4eb9a02e0212587c4d70dd22c3c3f94ceda25e3bda5c9c9bd1cc2294a318c6310b4a168c5c987430e7e38cc67686db12e938ce2d285a31c6608d475c86db05f649cc31d4eb9846a0d149378523133938ce17e8011046a46ca5c9c6310b4616945c9810d05fa00441e491f4972718c42d185a517261d247e883c922d64a2c1a891d11c6625d42e68eb910ed2e4e31885a50d661a9c73c8e33115118c6318903b172518c600b8cbb0c620f241e592568c6332ec17e874f0c6246ca81dd03b0e9e48ec6f692730a5540ee1e483cb0e8238cc92b903b0112175c93e833b0c7540ee7be925297272f143a5928b1d160edc1e483cb22d64744719801110e600745c9903aa5230e544d2905f06fd4a3e17d808485231fd4148528d84520d12945c3c907960052944c50b1c7a03aa943c10913120d94942ce79250708a41a152818a1a04ac283527f86ca49da938ccbb0b4a49c293ec015088a48da93dc611136949e61e5810b068949de1e59275820a0d0a939c449008148ee087923aa4e332ec2d18010a4df24b41a291b324764914933803c925b0f2c496526d873e0f82935c3651c9204e23e4c4090f9129962e68a64a4d334e42dd5267889218ea932c10d248922ae008801511553be60dc8ef8a4c71aac3548e1aa4c31f1c3c1525f8b4a043c318852aa4bb0e1c891525b88f2475a92cc2f506be37ba92bc449089600440204e338466176400986b11c65495600a8011002622e2929d20912ea18842954ddd846a377429540ff814e03fa928c38d1ced493e3ab874aa49b2e4c90b4fc3871e3f0c90c8812a49705f4076524984ca098c14d82e4a48f1ab43a74db785ea0d7c6db52458bb2175c01e4a99953203b40348210a4872d647065241840a0c9291fc235247b0f2419e523b8d621acc70d5239841a225430552379cf214aa91ac1dd03ae098265ec4df1979420e26f90830dc148ce0718322a46308b41a0522f89c230ba916c47100dd48ae4688c14a453192443f522787be2ea4185522586ce1be2911c35f05ea2252910c359136d487e39287230ad23e42786c4191e1a3fba90ecc671be6464a90dc3c923150e661c2838105e20bcc1cc8397151148665ac9122a42f0b7c816521583fa0c82760c6351d8218da909c6af143548461e4801284eb09d4009520f8b521d3a56ec34d15ba30f2906c6b30e9139d65b18e74a2970d5c4e34da5851e369288ec28b2239017602e914a912b017444a516180ba4582005c05d00153e4602e8f909efb01747be4b6380ba2d8a7b2c05d1ec9388e02e8e229dcf0174773445b80ba116a5b9c05d16e5379e02e8de69cd30174734472b80ba1caa6eec05d1bb9360e02e8d82983b017460e401380ba004a008c05d0021005602e80149cf3017473c4a9d80ba2a7254bc05d152d2b2e02e8aca809301740244ac780ba2b1a037c05d00dd2a0e02e8a82922b017448a4a6d89be29b2905c1f715a20a3c185520980ba23c400880150026010431c520785ae0adc363520580ba158c2af806ea407039c900c1790a113a861758ea0a3df0d8407391eea3ff0a8410a51fd86ca3c6a8fdc34b018947e615183269f8b017400a8fc49b6b01742cf85a11b6947de02e91f70b4a168c00851f780ba16942d180131cf222b28fac7491a4e0d128f9c49b093a14328f8c05d04164294304849b112947be85c832523db0a848f5c17f076947a615282a30651479e03d912f23253f4602e87490e8e2f140d683c91fa1479602e89150cbd3f3e02e80151f9d34ee02e83410c6e34ec31a51e39be61b0a8f0c4bf23bf1574586855523bb05cc73751db8872132c22f51d99ede146266cc69719b22f4a8eac55f0ab5472e8e58a5b0dfe28c28e5c6fd0e0628ba8e1ca530dfa2952490c05d002200544904ff99cae472c8a391bf1d0628046cc805d2396451c7fc8915237e3a0c500867d13ea05f434287210cce1b348ea87490e8e06b48e884bd1cda247419391c313f9475602e91cb228e3fe448a91bf1d0628040be87210d5a1a9c8e883cb0e9606ac17a8345064e0c8c12782369ff301748e59147237e1c941d58f9109263a0c50091d51cae475c36d85db0e961d2443384c50d5e00447fc81ab063a0cfa8ebc6630cba0b2413b51d580ba472c3929147237e3a0c50083ab1f22124c8e782cf23a71ab41e591d180ba004c008801510cd472e02e9147237e0bfc765870723960eac7c88721153a124c50291d3145a47448ea51cf8cba473c33051d59d961d243838ecb0d9e1abc3568e9d0dc222d445988bd164a302c69c84f90e96060c36785770b4a32c47b58a150a2e1e667d580fb01aa1e643d151d380ba451c8df8ecb0e0e472c1d587211f22124c8e8874b0e9213143578e9d03562dba8e8c05d23a2198c32e82c9239a1ab41e58012a3a301742ee85db10ca473433082cf0d5a0f2c00851cf8bba47361638276a39701743839147237e388c392817d15ce289433386cd05ea0c9c19181e706c6309451651c993f61c1c51551bf80ba15942b38f911c45451e02e91470e4546e60be8322a2f72adc470888d103e1a5c2c1917b186146de2c18d549ff31b6c0d58ff8a36b12ec200847aa36704341a251ab83fe39ca8d1c08b011e11348cac0190221))) (q (q (ReplayFast.packedGroup 6 0x12649b981ad0b3e0f2400a8428a6eb0054009932aa6e70a049b7937180320ff4979536f85024db624c8428a6d70bec17e80889c6f4c2c71b5369a6ce35b400892f2a6cf02340d28d6d0ab94d961409363893210ba9b0c5af26bf023c1e6535d9ba21c4a9adc01925e70ccc2ae4fb38b3e4a2a71bcb590e1e2932199c173034a0552140cfb322fa0ccc2f99305079a4d6c8be83331f6617cc98292f30812108c1408abf0022010449885770b36266445c897d0876007426b845917ee21bc66e4281a60a155c71b814302aa219c0ae806902e24734394865f115e0f3438086951c6e00f401f80410062217c407855508ee0edc5868999117225f400e86dd08760ba426b8459105e20b46d5880115ae40c444d838506fe18742c085850d860acc140878b0cde1dfa9adc3331f6617cc98292f326b606b455f801526ad4d6e1998fb30be64bcc8c693569c6f38dc008535796364d5c2134fb3a6b60ccc8be933126ba006400884c51f654d76979833322fa3f042ad815500d601a49acd18523ad3ece7d9935908514d6e19982cf1f664d5298dca3914b2295c98d8a42a6b301b48e7535780da475a9aac2cf1cfa473a9a9ca3f0d2e29229a8c2eb25214d3e35b8974a6974d2c4ff4b1b89220ff4213435394b6291452b8a5313d626f41a98b1aa65b149c9968524a69b27dc34b89faa5ff386c5f9852aa52727f452c876513d125564598b170e6e293a199d2ff12aa17cc94983cd011e35b419987290ab605c480b8154a68327f44f482eb06fd4af607080df07620a9c0374333a6824bfc94983cd12aa4af43218332a6971d944f5534993e21d944ee433385960ccc56d92e6a57b4d042bb929325794d1e17a918106812f5e5eb88f6a5274bfc4aa85f325e60edc9a384232556050c97c92930e86167c95386dd26420ba405f8155010e22bc01d803d10ce05b41c78d4b06560dfc8b58137100242bc4098e38a68f255430085f32682167c6b686dd0ab602fc732806b25160dda9a2c5f31a954bfe0468d6d25fd3f861758fe0a5fb4bf44f25343809628029a0c9550be64bcc949c6dd0aae155405f8c759ada0ff4044495592aa45f41db92930e524aac391838725f205c45bf81551cde1bac05f8fc10aaa15dc3a19325079a023c16585af0a5e0d041a38a4f0e72237c4728b8f0eea1ba463a89ba9e5b3cb44ec533f8b324cf600a801117294cee29385251c364cb6086844500814a4e996895522fa0edc1e682cf05964cec04787530b5e4a4c3228649261b14b41b386f6a5271d4c949852d1756190497352938aee4c842048a4d267a147428f92930c762efc986533d8a124be4955533b811e020a99cc3fb08994cde05d8110a65b4bcc95581a52662167c1e4932ca66b293451a8e47258e179c55688d3263b374498e533386d60c8a998cfc10aa94cbe10982a6a647004400e4955a5e64c8c4aa52bda64a4af24aac3b325fe0f341d98a7f12aa4b849964955802a00444aa842ca64f4c84993532d802a4cae00888a8a6533a4c39453278aee4af61db92bca64b293c38289f8a5f302dc97c532381160ecc989d3130ab54c362df930ca64339ac526531f8176044497c8140a63b391c38843338116023c199851f0b5d4c6e8438a50a633293c98bcbcb260d4c564ff89eb11d22752989c42b085e00644aa531180d601b41da530d9c8e293c39c88df11ba21f45ac85e70e224c0e1cf89e0a5e74bcc8be8013058e24c498685d30c024c0a987c51d08990cce1998d10a61b4c342ee9304a61b022c00d8017255605540358428a617391c52652dfa10e2922962d2c525bd4c2672a870513fd4c1e39c873725a21a5c9695305859e0b1c32f530385f6079296fd2df14b54c063ba9216a5ff06b40d28558a4230f2c90852fd8eca27e297dd2f5009628044fa89f7210e27ea97cc16f02a94bce80092f2a5ef190c97352f5809627fa979c08d0036005c214806b02aa4312632ca2318ca291a978c5e713e94bbe1758bb886130c2437040f1827a04fc0ba80f0a5db27dc4f1900913694bae4fd89e70c2226e2974ca0d09be2872973c04b13f14b9626f8a1aa5974b2c51152e393e2137c4f752e18b3e156295ed2bd149d4b7e37e8a4ca5bb3ccc52552db86420c9c1b080eca5b30db419052d794b6160c51052d58b06285a969c58314314b4652a858314394b3e17382a6a59b10ec50d52cb9426317c52352c988762902963cda714694b0e9618a22a58b1bf452752c3992a284a960c58314354afe2c18a1ea57b1ce446f8b8f0dc2292a95dc7550e45220e3ba8882a573176436e494192821a5c4c08892a56f199c38752b591622ae485748f991f221da959c5631b754ac60a08e3b1c914abe0fa834904914ab64389188836b06d42db8195024522ae00988aa896b2b4c3ca84fd096a13da955d0c51ada156a954c50d01863dda953c5611cd21c8c33e8b6302e205ec862855b1ada1432952cc9509ee138450a4d13869a344c53d52a385e61e4a950c6db06494a7e2e6863f03fe2b3294ec35705be429a599cd6f17ee1b0c5998458a53714bc94a80e70a12126454e8f912533081c19452978a4a149c22581071c3540160de81bf20092036297916c878f20341e3529581ce446a854d0a907c9429e8538c66a52718ec31c85cd0c9d49be2e6863f0c693b260a28ec89e3b0d5c78e525782e2) (ReplayFast.packedGroup 6 0x4bfc29c83651ce646bc03493a49ce708a41a180bb007a0bec73993d8a5ff4bfc65d94070db9364e28480c327a211dc4c894290aae15dc6c98529276e0cbc9e94d939b26290c52c8a51143e135c34b80609b271b844598b171b2627fc7428a5a9b2739546c993fb262e0ef41a689d8a7f70d344f64d939caa1b8445a8ba311664fec6c99317077a4d326c9ca011b2627b2a14d3d525f1154e9b68553030201bc13882e3054d50968e88e851155315e17a8c56a7f74fe45238a23087640c29abcb1b084e4d5c32e866326da01ac00b93fb011a1ae2a08c1711b2d13d636e84f5235b0bec17e88670eca229a0f2c42d076232cc1d882f52622020c21686010be6109c326938d27a205ec0708477076a0a5c0f291ac930b349c1a14083885a17cca088729130a020ca1252cd947e307c9668458a84f155c2ad859f1ad9509636e82fb05fa31d4749855a930b10b4a0887290e4617cc54094250b421cfc36e93d90cbe261417e8086a847508c4ee5425950210b4a0887290be6155c2aa8171092201bc9f794172749508e6b589e2a8430dec57d882c85131b2414486c2a83f26b478989c4a8230a04a0885a1249d50766d089cc856b0e0c15a837ea837135c21d8c95164e11629edc70127b5506669489f0a82f4a3c36e40838b4202340415415802205449f7806e960b135c21d8b04a823504454082810eae504a57acaf511fd504e032874b0e9215dc2cd86950d5e36d492a897d0dc210ec81888b2a82310b495585f30dba02fca07c2fb11515036204939ca817286c64a8a0aa81328246188a02a80f0bec043474d9ada4f842cf874ca4c349840fc540585be272aa01c0f504a950064ba899d12994ffe2ee93fd816a00f29fdc15504ea13142ac536d8cba0b24331442da6da10b432248f9802223e29fcd309174123e669f897d002623e445541e584e2079404351af802646ba73ec661011e09da111c6af1cf9079611181e4a7ef4f6404353d581161ae49ea53f581161ae29f9c7190e261c0476d53f193f634a44f353ef8d5e09c432f53ed82a60212947c2fd251d10b671785d5085a3f0421493af0cba475403586ab034e4e929f4cf4b00dd10b62ea8e2f09b610b41d9806d0cc63fd413a91d69efb4fa47be53eb949a27e44d289e4a7d308a419e834506ca4cda9ddc6b3045618ea9b6c28126da4cc495581a70852191403593baa7cf081c19053e585ee4ae29f1d33125564efc28453e1897e35b29ddce6f27754f7e99892ab0a12168497c53bb9b2e4eea9eec80106f54f6e1ca8382972b14a405a8b94a7b3177413a865ea7af17741398662a7ab053c0a993cfa79e01ba1b9c345067a0dcc01e53d38a521b7408685dd00794f462aa93bf0ab54f3e7a58084a79b4be419353cb9cde0d129e4ca21186229129e3ca4b278b1b844598b172787286c9d58bd0a7834aac5bf93bf834e4be29dec43f0a254eee36e862306894ee611a83449efb00447be88f106894ede2cc859d0a5215c470d8f5117294ed652586e111662c5c9d9d3ab0e714ec61de89f4a75f3f0421484990aa94eb61de89fea7570ef44fc53a983ea27aa9d3c5a126e94e960088154a747188c36e53a18aee15729cfc2c705820a9a9ceca0b1436467c525539ba58a4cd29b3c1ad26cd4e662f986dca67f004c99f53978b3e1ab47164d798b3614925a7c7551cd10d4e0d48e1a85030a046bc85f306a64c145a7939580363ecc55f81ad00294d269a48a22a727153432e84c50d714de627f8c06969f2d3c1a98d790be60a046038505260a4de41e65391906a27c29c7c03b04b92d3e1a98d790be64c14300828109324e2c7d98b4f0c860ddc2b0938f0db94d96380838f26ca34a29c7c3b70796352c9b582fb05fa474469f838f114e00744398ef70e0244bc389538b8a9a1d1432e538593fa34a44f44b4f85020d4c7d98d790be64e142b1850509fe48149c58b4e96bb2d743704b4fa60a0edc1e581c11c6a1b749b582fd065645ac7e291d1007605041c48b4f215d4e2e9a28d78a6e31b7472b82f901093ece00c847925e50d4e6bc85f31f660d4c993c6431a964b9a1a9cfb3264a0d4c2bb83b7264e29645288d610e714c9e37088b3162e1ce46718a549f674c9c7d98352a64f0a046bc8601270a14149b8932725ee0d8c5f75327a6e20a049c28561264e0d4a9b8c281270a13fc6bc83530be61d0c2cf86dd26e21bdc19586dca6e306b42bb83c924220bf47e28ce300394da617b82f917290d4e140937106a54c660be817f064d0d4e6bc8281270a13fc2b0936906a64df497b43538ac213fc2828601076e4e2c3269321271a292c1a9891126310d4e1a98a4aa71b0d7c5f7538b8c7e32cc9735369850235e42f99368a713292c37088b516b229349c3c9e51a5227e29c2cc0705014e0e949804b270327bc9718d64a6e727bc509876513b50d4e99283530dc222d44aa8b5913ca34a49a68a4ea6d30f249b4524d86b249329b7c36117dd4da69b4936b0db935e61408d7926e606b42a6935526de29ac2628014a6ff1c046214e3584e6004c2ee8e34a6f3400c9bbc1a9034a021417e80c0a6cb417c1be536196da27d29adc49926b535e69bb9379035a4d84140849920a64d9427f8529230a35e29bec75317554de69bc937726ce0f329adcfc126b610a29bdc22d0c754de6140808f1ada4d6c9b753778502)) (q (ReplayFast.packedGroup 6 0x6c725854d09322a3c89e936d002a16849fc91d700d20a5c2ba842f0eaa2b9a9fcc0831c9615341ff936d227a00542d08a6b0d2a15dc2b08e5305ea4ca69948a5713d6296c1a693f8a6533954a1a88d111962e3c58b86e10e6a2962725c08300320ff49948e4b0aa94f7e5b792e6a73b516c4f553358a6645b2725c08307fa0ffc2a9939d00320a04725859f0b420054a3094271cca01ac9908409085e4f7c375920d266951862cd83ff0812108ca05cd4b0c7a4da452689e5072a502c989d3210e25392e04183fd07fe154c9ce82811c9651841fe946301164c4aa31c3ff264d5186725946528c65184a33d463003600642048a4d26164c8421792e700d601b417a821125b60e1ca058710a8cb16642ce8014a8c7006c321863d046e471497b4e4b87fa00642118e4aa8c31904a2fd2c72895517626286b69c974c84204855b1fea4f449f18e651d261bc40348e4b0c824cd2725ca4f1c964bf2a2dca1113aa28ec7a289bca8172344425940aa8b3273c50d89e5141626dc26f83069fe701ac7f9539d81060ff49ce8554a8af1dd452689b713ca37449d58e38a79b3a4c9e6539d81060ff400c939d2653156c7fa9328a76b293c5258bcb28894e7604183ff07fa0a047fa8553276a167c2cd80150eae48349ce8644a76b020c1fe83ff0aa64c842bb93b5149d51563598ff0a8a7276c0fa89c4a8a327945058d9d136d513e9dd864ea73b1024211939ca89b0afc15345539fea154c9b68014a89728fc5278a1b14924d4ca24d17b15f9511e5dd88b0a887302ca215445a6a61cd2a21cc310da6186a838ca7309d641c2a20c4c11903176464051b7a36e29229d4d3a913a94d3e0438089010a4d3aa1bca491b42273aa07cd051525476626b843b23b11ae632e936d0d71020e27a8083281e3f04214849928261bc47e0806b093210b4140833f1cde47528d7d1af0221396e0478e5aa86709dc3305413a7a21422a03c0870112021447c53a1a10e27d29a2c23506794cde7a88086a59f4ff48b252cd9b564b32815d2c9143919669e892ab1ada023497c44f58106136c2f98643268a13d230fd02b11c9136e041828109b6196431e8fc1085210ac0358499085a4f4436e85090c3e4b3a26dc0830ea21cac39187250932136c54b82a10be60dda32cc2810106503c32c9336a6f3195c36e53379f8210a49d7806b093247542d0859f27a239949d2850919e61abc967c6eb0e91408651989cd11d2278a7e4c2f506c62fbc4c2c6dd0e9b076449946598106503c2f986dd0c86180414084091a960ec43a693790ac64814a178659130a27fc4fb89fb13b227c421d84d7073e1164417882d16b22b5ca14940726da4f5c34a8e6c930b50cc4c282fb05fa00724c2c2fb05fa4a3c4538d9709ae4e8480346598a9a1d3c9f086af0cb24b3a3a6c083281e17cc32186dd0502352c2048fc90dd614cc29686f10e9a1d2c3a4855b1fea167c99b89849f930ba4a178509018640844e189ff13ee27ec4ec89f10876135c1cf8fc8a04302e481080b928260bec00e54138172504c17d88928e9b1bac378874b0e921d342d0859f0d5e43b2a09c38f0172030c17482fb10e6229c45c843b09ae3f261a48fc90619503ea07842a988b27144ed86691889503e2f98c07163618041bb806b085a1b729b4c9f713de27eca0d89f0a2e321344258bf711a250b4676c701286110b62ad8ff51b2d020e041842d0ac2301a216c08326f210b42f994130c7e503ca1b8a5109ae29644fe870513a6295c1de917126d24e1467689e8a2e3287c8b88900a86f503c21694130c7e32cca1b5369a6d21b72a07c281282610b42f986dd0eae01943a587490b42167c3598011281d35f652c8a1f257e35f45e8543b9caa1c4aa09d4132876290c52c8a510d2e295ca1fc9fd287b2db43e88d5aa877504c041842d0c02301c3268505271a1b8445a88b316b22c5ca1a89ff14b6291452994398d2e356aa1bce8b0dc622d45ac92f5286b3954389838f140243d44ec4e639cc61b82a09c28101064de4216942f0be61024a098a1f148610ec52b8a5109ae11644178b591a964e12a19c2fb05fa22baa18c713071e30544ec54138502020c9bc942f0932504aa17cd791c0a130c227541389ba1d5c22886e1116a2d64a1493970e961684a09542d948a28846b58a52a8570e3c1cf89d8a8534c849ae8a4ca80f1c4c366870113ee2bf44f853cf98fa4d729abcb6d13f53f4677f8d5a83cb3f4436e408381064aec0f2513f9986186a815c77513f229344e7902b136d43b64788e1b068533fe260844e83cb43b40f28083085a44fc9e785f305024d5c0868cff00794d5e9ab8d83269e4dac1a253d58dc222ec5fb92cca79f293c525935326421b844598b1727561cda9c8c9fb0eca279a89fc08303ca44fa9abcded046a021c17e8344a62f0ef44fb50ed83ca43b28d7c1ab235d4afe95f8a58a5ff068c29551af8346156277dcefb142544fe5279321278d43b60468d6d1fe939ce6ad939113fd05b60b68d969b270394284455388ee44fa0f2c1e5010610b42f9863f196613d20f2c1e5010610b430085f305021024326935718ae10946c985031ce646bc89e855311be1b745c782fb05fa43b289ec4772279154e2bb85af284a14bc0e18552a35f0234045928f034206ac0d386b9018206049e74e738aae155423b899127aa) (ReplayFast.packedGroup 6 0x2942773c2811495255610585cf1dce182a140c95505021b82960c10100792eb617a860b064a17442e992ce85034c24a1f88b3162e51142bb935311762adc51f92c11a962eb41404fd98bfe19fc44a4d8f8b8e1852278c00909e1255637089551fb2173c98483bd11662c5c39b8d8f05d63dca7ecc5cf26124f144ff86e1116a2d6436e82fb05fa219c95b90ee9e131df47ec4d8f91662c5c39b8f731e1222d45ac8b8f072a26943338d8e92ab4c244fc86e126a60ef44aa4077a736481403b543f8b9e352aa1dcd5f112542ae07490aaa84705442ab4d8f9006237c1be873704d2363a0c5c1950315506e1ca82eb06f94f7e02589f68317062c09153c785ea352c2e885d30bea4b3c950513f881644fa9e2c5fd052504861a78120a76b4d4c39b539ba40a155a54aca9514fd4e6621d8a20a7072a5c95d5381876e4ca65248f1d139d4b6e1db8254a1df11e4203865d09861ae2855d2050a19417e041860a9f8b00447e24eed8a56041c29d4e4b932214aa5c4c0151c3635d2430c50710c214325a2c6a30f150a0665d8280952b11cc044470d88e6005226dc06d1dd90a0629581a18ba2174c01e40839c96126414980830c7a068499385631f820a042ae8e6f09b61d2c3a786ed21dd136e14980830c8239247258499264e158c31e8fc103421574737850509fe10a400c8155033604e48c286dd05d2050c82990890ac20a0426d8a6b151e1a54134946f25a24b5c72a943b276a23745ac870f0cd24d8226dc64127bd020e725849909b61584217808303420a04149874b09b6392c38f8561152e382c8c586010c7e301c173801b1689136e14081a1249e020e72580830ac2126426d842e81070a4c0d08e4b09320a0426d9053010600641fe855d02e639bc0aa8b490e1a29ac34a864f24b24ca2386c49920a60ff42ae81731cde00640aa8b49264a4f1c52744dba8b60a4c31f81a11c9612642048b1b084e00641fd855d02e639bc0aa8b4919664e0a149c29309b64d8c72544f5873e27a226dc1a105021c3426d8a951c96136c14984f503420fec386856707fa1574737852b0932190c00c815501160b9c00d808d152e18042f9828108121ae413c82a7070e3e444f293991d7e0ba41a3836900964dcc4f890ab13551e7ea2682368e1b13d41fd83fd003217cc14981a11c960a0420484db0ace15740a18155011a022c3cf91df0e9e4e6434a86b505d22e2454782691a961c345218a0f2836287a386d3810dc222d445d88bd10022fdc69c942307120dec38683d522b91e7e27a80191c96136c2b383fd034215740aa808d0be60a4c204879f0d7251a499292bf278a293a6e6cf9125b51e7e72584f507fa136c2b381a10aba39bc3cf44db89ea0ff414984da9ae750fc52c4b8994a228349748d648e1b1b8445d84d71ae5192e9a98a4e89b7392c0d08dcd0ab90a4e0d08e4b09320a0420484ff0ac6141490285610c964e6c3a5874f0dda1a54a2d90532112136c00c83fd07fe157436e8649028639bc0aa82e9011a022c0cd86b502762a3c0248269052e0a4c14a832904ba085c3868a21148a28ec6ab8b8928591c36a32870d1482278c4fb839f20be43ca386c5c12312221c5ce8b590bce4fcc3869430a8cb27844fa936120bf417c9ed539b8342392ca2d85610ac61024041801907fa0ffc2ae8155011a1ae49cd53b59ce64ed2a1dce552876232c58b8afb1ce60e0c500464b8c96392c0d082810ac2493a325ce4b09fe068424c864b28b6414c292464b9c961584a2d92050a0a020c3259465258a29349e78a4aa8cb29ac5478695052a4e3499453b5871e2802994d329257e1b8445a88b316b22c5ca1a8e7314b54c9e31e842ea27b0a5c33141a1a27a06842cc859b276a392c2a68499085e17cc31e86b9264d44f6725856109fe4ed40d0859b0932516c82991850a521b743a9913ca7f327445298a3713f6279c4dc81f5069e024289ec32f0ded06869da8e4b0aee126414081a1227a2a5c2b087510e4a1d2414b869509b62a3ca35842f0c8651949fc8a48a8cb28744e38cdd2817135c16f8d7310dd4fe651f8c5f14154e4e4f78c5f13ed44f67258499227a10bc7258499276a068489e85a10b3e153420485f30c020ddc00a936d281544f60d0859f26721684725849928b644f4214918528aa0052966c7ef137944f60d0945b1c9648142d0859f0a9a102426d801504464c8498592c70aee38dc435942911a221f42f38cdd146d06867258499034215842178e4b276a18f42bb808307fe396c9c98a4f08124b3446f94450d9a512a0d0ce4b093251942178e4b28ca4ed428294670c824fe47258083276a519c3208e4907fe141427f94650aee29ac89e86950b5e06ac0d0813928df51bc52a8a3d13ae1fbc4df546f9ce623744718b591a724c24a37947199ba294aa37c70f07e23b6aa33d4651cba517c5358082a8cb4ed4725854d09320a042f9863d0c86397472d865d28b6519c213545b8846020a9fccfc925cd4ed69fc945b0b36020ca3283ff07f6292c99293b50aee1b844598b17149e1cd434a8ff0a76b15dc9da546d85920b1431d546b8b3e16849068014a89b0b14a265469a8d2283c50f8a4318be2942a34ca0b233e518e6718a1ca8c34c2c5258a711499516ea2d93f92819516e9fc8e4b0ac2020c1ff86dd27130bd49c450a3a14623429fcc08307fe)))) (q (q (q (ReplayFast.packedGroup 6 0x17ca14522d8796493a776c5cf0dba4a3c6fcd18d09b63f626a3c01129d529767ec86811eb20a5614a8a8e80bf0a046a393c50c9a297437088b3181622ec55b952b0d5e1ab434a82ad1dda114c464805f1442291469f8df907964a3ca01405fa78a0a0435686af0c9a1b8445a8b590b9e1a5402f92b70c16082ca18405f8e02017c0c191d09ddb0a045c494fb1fb2113c776942e9fb311e48c68fd924b5297652e82ad84123d6202fc6cd0e02240c4a189f713f625ec37084d7117635bc55b86c90d86185430b82ad245a017a744c5c70b921d7466d8e890a2554be36d85f5064154b62e79510a82b4f64a0a8086a927004c00894929067173c04784771066547e23b8298aa2b3d643059515054d351ea8f8757050254ac6a394fd8e960b3ca7e552b95e60a02a94c4771291547e14087570e961d1c16795290796547aa94c6ad097e15742aa8cf306650956876810505ea0952541ca83052e0ed2a93c19f035204faa92c70f0e260e3c76d50d78022004c86b8876aa47290451989f72a4319a48c9551f802a00448e8801310ee00743808d84a6a31c049a8551d893a1552a8dc20d240a2182a8cc1710769506e380941aa3df0bd48f755178aae14340d292f8aa2b174c13c55138b9e4c14a88c65f03aa182aa87d35b26614a8e2e087010e26234443e946f11962bec425841915a60d6c27b84fd0cea1b5c271837f06fa05840e492a29faf0e3c3808b591002464c1be86671fad543629c850aa94b52944c7550b8026005443b5509803211f2a83c5851ed554165198a0722de285aa81c9f713e24b8c61855019412355c50154ff879631ee9d2801518f553f61e58d3ea0e32e8c175834d07121fb442d912b20e14f3e99093cea9f7166ca7cc1a9034a392c2ae54298dc250a445a54f7a6424d72954c389069a0bac954542996b250a2a7ad33129e7155c97c850c8aa7176c23c8552a15701a485554f18b361d1aa77ca2116da27c2a76d0c9115d53ae4578e639cc6219aa74c0111161539e2bb8cb1215d040e081803c9f771a6c35d8fbb14e55396065846898b319ac62c54e3a7a214327b3c6d71ecd53862e08ad108d2179aa6fcfed0a113b563828ed51dc31c1477054dd8aca1c8aa6dc2a1053a0972a6cc5c11849535e1c489faa9ab245439454d3869a278aa68c2f512220c5c78d85990b3a24c28dfd1bf228d533e8f49204a99b0c142f554cb8ae212bca03428185021912a64c66f0a9d50e6529943913fd531e0ba8177064553164d594391371530e4d58b6d137953065069087142152fe50e9087144152f652d8a590dc222d45ac94b681af02ac06b54bb89ca0352951d2a30efd0fe61fc875aa5473cec951875aa97310c45ed54b796da2802a5acbf914b13d265ce8ba31e92216aa59c01701d952c61828308a95f0e247f083e3037a0532a56c389069a0f7aa55c9f105d62772a54c1431fc112be17d84aea94f3a144ec54a5813602544c1843b08bd528e11488f0a9431b844598cfd962e3a12595d1390b6d29be20c85c114de0d6c33a8cfd168a2344465887d1096335c57d8b2a99fb10642e088df11ba21f44258cd710022cae56984f70dfa2cac27181c70392462439984b30732064467e44b5883217042c3858914de0d6ca50867511a221f442584b4a9431bf42e090931c3e1dfc3c586a31de6221c46e949fa3120ae439b4ef388322e7459284b498b313f427b80d318b12d1637e85870b122bfc779877f168a1cda1cbc675072e3842a4ed19313f1526e1038c56a933022423e54979f82143267ec6d709ca2cac0e381c923121ccc351838506fa1e140b18cfc94bb48149cd855508e22974286525b8036176c92d5495808e1182a49c8671a52229aa48c5db08f20a62a47cb6d13ed523647689e0a9173bfc7425489836e16e2537c67328de29bc2a74cb5996a1b8aa43c09b012e16f2a42c09701320f92a41c04b13e93f3e0088fce894b129430a54819f221ca2779caff1de551fe45e8d39116a2e740df82870b7a121c54543a18cea0e84708547d81ea047a464c5db11912fb637e85870b1229cc5f68780a8f7086c3519188a8f32d64339854ea8ef00e401b861aa8eb1a8ca39c3bf0e6d3396238849e852710246728292966b0a5459a546f883619cc2f3546b837a16f291cc06d247151a6911931118ad2d3e1ab8359134d0a065a78a5905024f14a3485cf0cfa182c50081e721de2b744f65469969e293a9c1c0e10a1943bea349382969f4f1414090ef0cfa173c5a7860aa707083454b8fe2969f19f45a782a1270551a6150867d0b9e08147c8847123ad43be8778a4aa8cf356c4f754658dc2516e45d944d9ade4e165248c1f0d8543be5fc88df21dd4b3e6ad89d8a1df4c949d593b49e232924773cc99139d0a069e282811dce3c4417a835f12aa293a788c28114b2293c4f68a5b18fa173c50093c5134a199c8778f109dcf0a046efca4f287e4d0a140d3c51dce377c14082f506be2552916c5cf0cce19c4337860b0f0207fc104815d245a475a140c28114ae4b3c46e8b5927093f662ae81731ec9377e14089fd14ae29444e992cf11ca1dd47ec8347071e377a7ecd2cf11ca1dd414089fd0eca27a417a89d31dce173c52893c51fb243bc5d6820d040a475c456847100de03740a8832301820e1c08089bb05be0ef41aa83dea59f0a044fe8a432872) (ReplayFast.packedGroup 6 0x4f1432190ab0be248e4902806f229a4e0c2838533076a0c841029165007a11b48d745f18bea17c45d6558d85ea017c1b187172b1a560c36e957d0d1632fc04190ab2b1e177c0ef81d915b6423c5f783cb01ce0442ac7c2f50dba5544202928b23ba2dbaabec2f51cae394c9d7957d0dd6142c07093fd007e2b6aabed57d0e955636ac6945f0a5a4df2ac6c2f506c6395ca758e53275e501c5fad38301c22fd4902558ba87e2932ac4c1731b2d4f1e00993228e2f017c38b864306c64f1aac3ce492642282c50d8dd109be10ec3898c1f11a223544258c0f1a72321428c85bd018603d40d88137273d42ce85986148127024c8b25585a642293ca25d44b14361b4c8db52df85ee024a81bccd7181e280c2c190368e2f1c5c96f86492b0e293296fc7172b064b7c51a95852b0f560cabf5585aad628d2ac1c05f282e1baca7dc74b27961d1ca7d8d9b059e2e22ac0d3fd12654b7e96f930b2983293c1ad94c0a5bf4b7c38b957f80be395c17a86dd0bb6501c65d810d1322113c56d855d011a094c97c938ca5bf55ac96f8a4eaafb1d1c35786ad2af70f2c6938e1b15b553765b780f529b955e68f1870ea7434e8450047178e2e55de51d8a112aeb288426f8a532ad310ec26b88488e2f55d451a805f2aea4c2c963932129ee234443e85e903ce0d8c17a8bef0642030c1c38717141655a450d4717943a1c5c506557580be55acab789ef13ea10649b4556f86da55bc51b8a07142e10ec26f84d726c2234446a884b1b56303c69c84f908be14642de80c3008603d408b81b1026e26caa85c0112a1555be1b6956f2ae7287450195718cd20d6aab7c7012ada43f620c90fd2a4955b65068e0389ae19a421d919311a2234c43e8dab19ae35bc5c1845f17b6319c0f380431c0555aea75805eaad35494468887d10962e0c642956783ce030c5f753a1a74227eaab2d565146e281c96a8c5f142d559639694bf2982421c9688cb6aac732543c6948eaac34b4c1f8555f8a5a505a5e7c41906460c8406181e7179d55760e9803eaa9f4b541f8552f871e0ef4609890b1306252c9518a02982710ec609552b93e2222c4f75057a0ae271aa0bd4170a4d53ae1b18e5705ea3f2436e91650bb64ff2328c65115f9537685a8519042e215419e82e910b5505e292899123b950461e5921125164caa9f6c5611bcd4f2e3a393cb0e953df634394dc855b3df4285405f80be0ab452553cba3c2354a8eec55523ba1572156c645278a017c14085cf279619f4718860b21de0ab44628a8f0cbe1abca0b8fc4a797017c140952b0d5a1abc994d22d1f893cce05384df071e1c0438988d11096232c1758c370f263c462e48ee29a3346349f685568c8f034ca72426f9eda287a12dc2d70d363462098c6890406182a02fc05f0502191c322825b280609bc6f385570aaa1d0425f8d2702623c4417a93289e2350440b893ca8263191c12d9403050209bc2aa84bf1a4e017c3228de70e82155c09893c50d2a3ccc45d8d6f29d6199c788551593f64e0664c89c284df017c2b28a970c8e096ca01864504de352c17a820d0756174419392db1efb4be42ae426f80be191c32293c502622a5c3448f33116a2e8c137860b03ce35e64fc8373987a2792137c13100be191c32293c504b62a5c3448f33117e1dd42fa826f059e0b341b9426f8ba60b9c11b951506e60e1c9c041318502017c3238645278a096ca01955b0d2a09bc6f385570aaa1d0425f86b51a4e0b0c0988f7d0dc2504445d87291ade199c9c24131850215544c885571c9635e4737853b026204bc0b8825d0bfe1ca2137c05f0c8e19149e2825b2806178454b85650ace1a24104860b0db6174496d855d25f24e3413752db897e11f2137c239028639bc96d826ea6531ca45b185ff2a5d2dee5bd87289a9b2d8c394860b05420eba12dcd4d00be096c2ab82810c8e19142aa95532aaa1d3c38683b72a9e2af436e85f10e523a4c05d9165068e1ba445f87752651553e6cb936b00d611f2994c5f126521ca26a6c28104b6155c3238d4d0c8954be0b78326a73f06fc4db4d4d8472050c2f095530e9e4be41db826f17f3082c9c6426f8dc22fe445a89f9100620545d189e505d60d341c48c3d295a44741bd81c9055607ec13787dd0f85096e02f8647050219149e2825b152e1a242b385652aa655543a38c7b05ce1c7caa8951526d6353212dca970d124f14104860b0e8e1d3c38f83b7273e5454169825b2a5e2fe44fc88152a9d556e2b094f2aab30eaca4d55579bd61ca2aaac3c90e9d554e1e5874eaaa3023400c847302aa1572aa7d4ad13c955367f185572a970a84aa3c17100dd191e02f95470c8e0a042e7867d1c624f1430581e721de231432f86af1e6622d45d19549151e505aaa4cf3d187a4742aa3c05f0c8a4f14156c67d0b9e0ab43058a9704163f8c1d781710aad5516238855496170f7c1f082ab030a2c2aaa1c431119155060878e1aaa7f5204238865caa7b27842e089e294db27d44fb89ef13e21704536512585d630f41c494ad03ce0df41699124aa772a5ca9cc71f293554de16b8eb0aa6b0e244f3553394921fcc4e7553186c20442a75c3730dba182c17d8d9700d2083a1b9c6db0ba2174c1b95329870e4ca2a17cb59270d50a626184bf080e0222a01c08d01161ad295bc55d27ae4fb2718c6ad1c61478626191e080bf)) (q (ReplayFast.packedGroup 6 0x283417a92e9179e3e442b2855508e22922253c2a323d23e6419042ad80be0ab452284a70b6a4f1432187171dda28fa38bc5b5055a4f1438b8a3e8edf190c1b185f11a951c5e2d58a5d0b9e50ea2dac5b500be129c1568a45148227dc51986690e2e278c17589a511a623546b78d3909ae1b0c34a876f189f461c2de4717855a28fc25385b52afa017a2dac05f055a27dc52385b50c861c5c3b289e28e2f0ab451f943f0b6b0ab45228a47094e29044fb805f146619a42da89e3134a232c58b955f25a63a122dac2ad094e192438b8a3e894f0ab44fb805f094e34cc4f18c4f0c86560c4e68a190692282426f8a45072a0bac4c78957122e34a461d88d10196034c42587f50b6a32527ccc0b901d934ce1568a3f287e313e25382ad148a27dc3808a411466560c50c85f5941243c452244e980be53ac51f44a7855a27dc52284a713c62824520805f1a52234443e884b09d228cc321804a894f0ab42538a3e89d3106462744a7855a017ca1f84e9148a28244fb87012a4623444658c0f162e129a274d43f2afe55aa253ca4714324c1c0af83b7192d0ab602f82ad278a13a425395830c8617d469989ff13aa28844f5843b07122d9c29985070a16481406d8a4d14ba3d6410188ae9a67017c15693c509d2129c32185f51dda4c844fc89e51492273c1ca82eb00be3e641db874b0dd6142c061943111a21fd46994f99a85e204c77b4eed8b9e297436e82fb05fa4a3c4398867114e53cc1a492050122079c7ac44e989d2293402f82ad094e560c274864313aa288421d85f513d627fc1c48b671f3220ca5b3ca5305be26f45c988db91b6231a419c7470d5a53f2274c05f094e17d415695830c8613a45b3883313de270c16f839f13f223ec7cc89ab217a44d446348fb8e961d1c6cc91d2906717d402f82ad0c86129cac184e916ce1c041758eed106623ec49d89c520ae271c21d956d1a513bb617583951416561c50d834706d238b642789b69067017c2fa82ad0c86129cac184e905d62d9c7168f990dda20cc35787410d5a3bb487648338e9e20cc1e483cb251648448578011288d3e6602f86eb0c860da47cc86af0e821ab475f810521d93e6602f83690c8639243a7883307920f2c70d801101e138b63a587471b320edc1e586ad1dee4a2c897949296cf27ec50e891f12be265c50692e913a254d49f8870105d60d2446887bd1876212c3fa85c70196034c8d38f9889d339244ec89e71382276c4ee838f09ae10ec26f82df16da234446a88d71096303c69c8775190a14642de88c7018603d40d889a9128a04da253c05f055a190c9e285f525ee4d0c2e78a5d235a1b72156c05f25f6557c1568a5309ae288421d8a3b0b82267c49386490472129c6ab90b3111a335c5758d391136134c14490050b79129e15692fb1f521a543a78a4d07920f2c2748d3f0abe3ecc23b84dd08a2131a156d2fb1f5217d425382ad00be135c50b843b0c920d9c5b38e2d225a2bf430e85bf258e085c36e86af05f60bf443b918d08f24e548ee8342a25b221c5ac93609c5b27d44f082eb0e021d3c1db93612af24d9446886671c8e09a466b865f0b7e2bf25b3c6950e9e28d41e483cb09d2157c7d984dd08a238b4ace44f183de13c23b7c39f0e8e1d3c37584e926b643cc285876f11a113a68be94f4855b129c33485c100be4bec7d48649055a27c48c984d711a2234c43e8d6f05261b0c50d86950e8e1d3c37583c90796142c92a92f916cd0ab61b386691c06135c15688851aad0ab634a87470e9e27e437583c907964744a8784770559129e7d48a1d146e17d44f392c912be247c4fd805f25f6192411c84a71aae221c5ac93f0894f0e5417585c10e021a543a3874f0dd60edca87850b018650c49b288d1056e1fd466b87bd0622186c27484eb03de129a7d4cfa914a628ec52d8a21209710ec8bd8be09f533ea451b8a3d142e4b54aca883522f6412c46f4fa980be4bec9d08e550bea17041c787531d7655dc3349087232624ac4b589a313da288c4df88d111aa235c175825b037e0d2c83a87f50f7a34e43ba8fa90fda07bc8fd912caaef279c52a83bd0ea64c1c75d88e513721dd41a5807aa5f74bec02f85f52b0655daaced211002221da744cef70fda0ee4744550799ae1704a3b8c0f09be1ef417982eb05e227044bb875d15ca23cca838a72988b283462289eeaaef19241b395772acb55944898953146e281c4fa89e1142e4d8426f870108760bacab6cc5f11a216144258c0f0f7a321428c85c71e655596ab9940721fb55c44fd870121f9501eab689eea5f7530497d918d280e5594acdd18d0aaa1b744c885dd0a5632ec01e5599a722295297dd2fb29834c2c52694c11469565e529869714b5565651b869714794fd604693f4ab2727fc5088a5b299726f44f593ad0c2139f62ee91dd0a5642342618e7ca5f7017c97d83672995501e17d82fd280d532e26d95652b22496ca6595930bba501c65d8991211a130c8e755938dba4c14947936b1711390e72189e0ab2312743495565aaee3954ab28a55142628f48788a22ab1b2874506884f13714d563cf935506894bee2fa92fa8b57174c2d551af841a4a848f4860a8e2f017c1b687171f824ebc0418555083e1a4c28291e88e2f017caaf836d21562eb45fa8716975b2324aa884528e2f395ca0345f58e2e017c1b182f52b1a) (ReplayFast.packedGroup 6 0x1c867428ee111b90e0613587211caa280451e8efb13da0bac60a85c1218509ae156826b148a291c98b948f1caa232c58b8bd107022862135c2ad070209aa1e8c4d906460c94988954a8703017c37c85311a6509ae29e8a6f13fe249c4b3899f142228ec52d8a2125ae4eb42e0930909be3a1446f88dd11c6212c60787bd100234e475783d10a260bc41798f6b01ea10fc2208b6f15b61d8c3b082cb0f761e0c1e680ad0716060c1c0826b0f1d34ce17a85570dba136495083231f92081ca8c4a6f9cd23954390892b12d6268c5008a3d14463bec1c785c108764a8c1db94dc8e4339543908f590dae4bca26cc0b702de03b2156cd33055a017c522948f11a2212c7168a0914de4f7c26c8c398a6230e2537ca6f0df20d1c1b7903494df136c8f586ef0a624baa156c2ad282e0ab426d8d3323d61bbc2988a6f13de27fc4fa835b13f2199c73e84b513b139f692d8e5710ce0be419186dd27fa392c73e4a6f855a14c429e938f201e12d497b804b13da27ac47f893f12ee08e453783f0a71f0ab42988d330dde136c8f592eaa5f70e3c9514ab585d21b5c55a8322a5d70bd4191817d01da006465d810d0ae2113c56d82cb011a0f32445ce6913e2280444589f4a053336c28942ad9a660ab4734805f20521be41b1836700964d0c87592eb13e140a669982ad00be40a2156c6ef055a14da71ac2eb1775379e4ee8e3513d50ab66f38e691eb20ba436b82eb055a27744f0888b13d90ab626d91eb06460c84061812b02fa036427c8adb0aea211c42581d30932302c468803f055a2eb4a7b52f3aa5e553a93dd27b25e628044ff93092862234442590bd172e26aa979c367009549ee4f7937306e24bda734ce6913dd12d625a89ef140227fc4d59309286234f63c690bc896b4bdc25a8a5b275a34f225ac2eb1caa50c4468884b0ed62eec49b896f137e12d41f84d01a86223443de84df1a013d66734927b1cd24c249798a3b27623d62979ce6925e6288496b8cb6a5e70ef47ac4d3380be34ca81ac9f7148a291c98b89b5206a523a699c6f525e61bcc2988d32a5ef284450989ad13b650d4897900a9a670d8c1b394831a664f7a979ced106c60d9c025934321d627c44f792eb9356160c631527b94b628f477d8e551dcb17047724f59aa9e170420c8ebd071e137c485898312964a8a734ca111426280c71ac58307e138b64fb8a452ac2291a6f3ca010e4354ac4fa42ada5ae4f2202fc05f055a028c39585610dd614242ab850702de020c48a865881470ab402f80a30e421d446f3472180be38d40519583055a1d4473483871efa190c9e2874b076e298c34a8a970e420a847ac91530c16354c2df86db097e47748b2834706d247a49798e2d13ee49ec50450b393e24bdc5014e2da1664bac71692f78c2226ba716c2eb1c594bae4f889c325d626aa859c9c51406135c4d6843b21654bce4f189c113ba2514975c43b09ae42ce02290b29c6b028c71a8648a3a7137cab44e3580be0ab43a88de700be0d9c15687510e960f2c53185651c6a354c8e984bf25e538d654b8567059e1ab47d989151c4638d447880111ff60a849c751e993a227ec4f3953506920bacac651d399e644b28d6cc99138144d69758a0c91f71d2c1e582cf076e23ec356916b2516484400890af0c2222c2896c01925b61572865c565152e3e44151872481470ab402f80a30c864f1482d94170dd639a47be8de7152e0a847ac92e6a11f04348b2505b8c8633a482bd5991f334f7c9a18697009627c44e1843b0b06135c16f8897a062225c3644f7d9cd23df47c84ce9a78a1dba65ec9ed13ae3d144df44e993f629545208a0d146e1c142e08cbc8147017c32483671f32028c15684e90a1e2e5ca0b86eb1bce2a5c674900f93ea278451e8a0713660ef43084ce99f5233a44fb8fdb9412278c4da93170c213ea64f68a13137e3e8620c84d701a206fc5da4ce98d2e2f3c02486970b8210648c186670e4a536c10b8bd3110e2adc59288e109fa4b3c06894c4979f27bc4ed8fa12022356a274c4e9179e28ca274c05f0c920d9c7cc80a319d227dc5048a4713c6286496984df0832135c98b8e850c22237c47189b5109636ac6078d3909f613a42304ce980c2288c77d9569142501862e086971f5233a47ed866d0cd6106426b806113e2242c4c1894b1ab63bcc46e4ce999d227727edcfa90b82460a7d4ca0322f654027ccc0a3141a28dc4f38a410b8227ec52a870505d6017c65e850f1fb6034467b900f10a132f650e92d1259232f275ed05b09ed34ce2e0804b21d627bc4e18f2d135610647a286d718e11c5e2e08ebc8b6b106463844e982be16ec06180432195028e02f8363014627dc5208a09148e28cc38283bd09d21c5c50c92d3260e106426b84df11be238c4258dab181e34e427d846102be16ec061804301ea045c0d88137136913a627480a38c921c5ca2f85b50c921c5c15691bf2a76463421580a3179f27d451e93b1140e285c38284df1825028e156805f237e54ec1b68bcf014627c44f78ce98b0635c25e7c5c105ea3bec5098bcf2a8a3e42051c5c1237e54ec17a86971ab6237c43e8cd70c2e085c56d908f03520f3404780a319ca199c3418ce92445339667294808b6b192438b805f06da16d451b471785ea017c15694170dba1bac8df8de7197e15942b38a97040e37322dac5c1055a))) (q (q (ReplayFast.packedGroup 6 0x181433386c318ce1a6c7cf43db8876137c4258c0f19ae1e5428c8afd01f61a6c75b419598be16142c085cf09ae224c1c482eb032a200c40a886d113616f41ed83b707aa1d3c34a86c887b706f426b838905d614f47f0837d04d213c41ed91871b221b22278cc3b07be032c2784195909606543e48c9491270e2417580d1069630ea418d171192913c60a682d71d350f4e021805f0a7a20c45048a192ac6523c20488d111aa212c69c8c850186290466e84d70b0216142de81bf136a0f4c1b791af05ea352c19192410b9e0ed40b884f087a72864a4788d51a7216f40df89b511a2212c64280c311ae1dd44658afb11a635bcab1840909be27dc380898f12ae278c175879506d2224c30289450cce0f4c1ed9365295e481c74d48938db617442e9889302020cfc06083b7295120c602f8c4510621d4c1104c459062017c6228d33009531164f88a01286a160c4688c0f2a0522e63028607163608240ff91d69063010c02f883106c60bd437c85371a96173c25a83ef25f24dbc191820d2a3120c602f8043106222e4481897b13e227644fd843b09ae4da44fc8409082a173c3028667219e234446988d51b5635bc69c845f18ce3a242de41958876137c3fa8c0f0f7a0c448b785190b8e172406581951dc517d621d84df0e0250c42fa88d10816212c6078c8522de14640ca8f3291731c040218831286223446228113117216fc2e78a1b13ca137c17587bc91731c04a1888d51a7223446078dab1096234c02f8db11e221b746fc82fb05fa22e2788c76b1ade137c64a84090c0a199c788843b234e135c63385bd294a117c744c8b71d113c4626f903d192a1dac38089e725920bac3ca916f081614647a785851e2136c6380943111a2303c50d89e509be40f45248993183e36c2622c043188a20c2744c2dd2009251638089449063010c4188e7da87e282a734c205159920c6501804300be20c45068a0b0b9e135c08989db13de251c4bf8db09c872c6c716d36d03aa198a6d8c43b0e0250c480388d111a6235c2c085851b562ccc3ba845f0d2a1a6c3a7878b076e1de477b80469063280c21d89ef071e017c4d68537141a1be426b8367138a507c02288311029368617a83d107df0fbc2ab4d338ea63722680ca031426276c4d683bd18eb402c77f8bd0988b31142e78df90dba0ba417d82fd114e2eec4524c45871e4c4c46887f513ca0e3c1758bb9985a26da5a2c0431416173c6fc86dd05f60bf4458494581221f242facdb1286113c62ab855d09b6124c2ba91eb0d2205f419186db05f231d430244b5811a500c3a781a526ce155c2ae84db09261a4423e85d10c090c1e1a7830684d71794188404384d6284402184b500f7294c4ff8f5b07120bac1a381bf01a20c345d18367102636844ea404384d628ec508807b00be1be42fa89bd09e2010a2faca450a6255d2021c9ff13d60e241758a3b148a294c2e08a1100be184406881bf06960edc186874f0fee1fe45d18695156e2e644098d9d024a0f9c07a804305a60b7c19f834313aa1b6c91a82fd042e08a46e9942912b21864aa186b484d709ac1b1826b00be1be42fa8a3313ea25142988a352ade53aa4a2d36111aa34e451b893d9aa226ca2fac05f0df217d4298893d128a27dc5208a190e0243c24a2d0fd2ae524f6135805f0df214c45048a031416501ca7545f584d613c617a8d3307a20fbe2ae84db092647ac8dc8574860b2b4cab38cf684d709ac27885f5172e13c41f78304909f2eec4d544f1868e27dc5208a3313c613c44ae8371139917d618283470bea27d450b89e1071e0bac427893c8beb0c141b485c10bea279c47f89d913ba25841c7870111a2235412d8c4310fa34e420d841317060d9ca8345f5873e4fcc468884b217a26ac38082eb1a010c165038367188909ae18294170a6209ac278c9f71412278c71a89b484d70c14a0b853104d60fbe1f789f513c238d44d943ef87de2344ab893f087df21f44258e43217a1ec44dc426b860a143c29e89ef120e251c50389db141a0e3c38086690b8229ec175826b11a226b443e87f50f7a0d2c0628b830bce0fbc2784305860a27dc5208a3314321c042fa4305860a1c044f789f51db60d6a182cb452862234446b884b181e1dd418286d30b8254f44898953146e262c4fa8a170f2a55944e583491d110c165a2943111a2212c43e89450dae2ee44fd89f513b22e0c18284f897730bac7214b45940e55946224945a86223443de84df2ae6285a402d4f917110e067b688de855b20243698db284d7017c07e407b84d60e0403d8347172e40d203dc26b00f627fc5088a5b275a0d8c4f592f50c220dc44de407b870209ac1568e5506c62014a1888d1109601ec4f69343217a222e1b889be80f73954a1888d70eea0d1c93d89d900f62512402c80514250e0613583811c5912d61b189ea87030d8c1b3804b111509ae1358381096a27dc5228a0913c60bac5dd8b97136912d61c0826b00be12d44ff8a1114b64eb44f5861101fa26f225ac38104d612d45008a1313da0bac5dd8b97137d12d61c0826b055a017c40286f91caa50c4468884b0a621dac80784b5127e25dc4ec83bd25f5201672a89ef120e25fc4a38a0713b60bac1de855702862ee49488801100a19cc33a88dd11ae2d1474243819c5a09ac1c089ff142228ec52d8a2125ae27ac2e08a6f89be) (ReplayFast.packedGroup 6 0x1694498863b12ea0b1c3329305092a46d2838c03720e13f5654f8fd4997b025c65e50b3953e434a486c0271219423e9f1850687331c041cc4b0f86ae2c3a786c4df1e19415e04c90cca06f2a3c95b476f99661dba12ac36b04a939ae735935c89031c14240503585fa423a2f8c5cd0be140a60d1931ea00b4f0470048f9802a23e27edc021200938ce3598e329f67386c929496d85fe25b210ec5c904393ea600a90d69f430b3cabd46598a0a19627cfc5db27293e6600d929e96a31c0c5a8413ba4d604ea7c1c6ff0a91248600989209ef3166c8ef409f85d6027a6c1c2351b053bf660e8efc9edb0d84a68464b8c1e192a7adc2eb27b53d667d9918c9e9f1c049774f338ba646aa098c5d302613c46260930e9de70bdc9204ee38e5a4c220b6c19b02d93b561fe90b680bb0a9402e4ebd8f021dfc539821d0eb53ade1758701218634a274fc77f1d621d6c2c293bc9d371b242d883e49d130eec0db91109c871b8445a8ba3187a079c1a688bf0eea1fb445d8ab7173a0bac1c48f7701a6032c4a5898312162ef421e8a171b42286a21ed20b29c207bc3358eb10efe1a6421e875a9bf3025c04c83e69b6318343048b630ba2174c2b394231151368633e8f829b2312bc11283c9249132f60db85b1205132b62c28bcf836e16da10ec69b043a185a5dec69b2252185a591c69914e50fe606584df1d5e482c0f794e500b61dfc42083f889f70efc351873c89d3160ca50423d9246258c5218a0f143e27a452c92bf09be0bac1c48705077a3a1446f88dd11c6303c3de88011a72057c2e385c926823dac0568f431da504ae525804380be010c095823d09d22e5c27d4805977a356a27dd1bf05ea53aca9d959a89d3017c021812b047a2014a0b8d010a62403c27488b909f627bc47dc9ab1f42276227dc4e9047a505c2988fdb008604ac02f8805047a505c29884e911723404807850f0d2e2f3c1de869709ae1c1439b84fb11c6439c4d444fb8d2e17048c1866b0cda106438287371646237c46e8dab20d63a3477944e9900a017c021812b047a3404a0b853107a732b4807423d808604ac40283d300be340447d8cbd022613a4622806113ee245c4ab8a0913c64c5c9698a330e0a137c4b6930709ae106446f884b1b56303c84b84fb08c23bbc11e4061988a1a5c0308a0725aa278426f8d5513ea1b3476a44e989d2279a680c5cf0cfa18147218606997b22e429b86f906ce3e6247dc05f008604ac5cb88fa91733a244fd43d380be010c09588b907a62e5e2e7867d21de181a47dd1bf05ea53ac36e953b0aaa123c1d9865519c922e640280430256017c9a183d30b9e19f445c43d3900a0f4a095c80500be04ac47d80fd06e20dbc97348fb900a293c51f8a1b264a282c26f91b689b30ef46094481877a356c2408fe08703155458d86090c1a1b6c3438894825704ac4029325070213642ab85551c9603d405d81a11a96293c9a993ab0e6e237c3d6945089b3017c20284d913f110161b1840489b3201402f804b06ce101629b86f887030e04095836305ea155c2aa86dd09b210142ef81d906490806100872902e20eba100c4950d1d04ae0218cbd00be23ec5cb836f0e3e2a5ca9d82f50df20c841918201025645925cbc8fb197a010c38d8a970aca017c5cb820d1b412e5e47d8cbd00861c7c2b3836305ea1b741918cbf01d923ee65e80430e362a5c2b2880500be23ec6808b971b62415a680c8fb197a010c38d8a97100a017c6c881e70412012c4f789d913f626ac4e181bf01a20b7c7bc807e91f7201499292c707022e5c4f283d326a613a45058c4509be23ec4fb806113e9311650c8061142d23ee1758ed51d7a106496a44e993f60bac27443d39426311452a4381900a403c1c0850f195a27e49a98bcf13ca0bac1c48d5b07a6237a1c0c8fb264a34046fc9353070227744d492cf0b0635221c0d2c705d60ef46ad838109693a261de91349bf3288c4df889313d936c61048da18c0e18342e884269b23181c3068d758ba2301a65ec80500be088437a836725cd32b67d48a54988b28f45118a471df655a261dca3713ce26e47a289d0968b32f451e48fb93de27c49718a0113b226ac2c18c1a900b010c3a8805f1da21bcca7d8536896b42cc4ee41958f6a0532021c4b506c612d40ca807b00861bbca0b407b942201ec4f5404391f60654021805f0de614c425a8347100a173c6fc86dd159a2d140f381d710ce024445348fb832a017c37985310e8e23ec9e547f78fee20144ff94cb142120164028a0a8fef1fdc50944b580be065437c85311b4212d25a2c0bf017a2da46ba44b580be1bd425a8752900b1fdca1a945711ad1fde4f68a5b140238d44df44b5968a0654021805f0df214c40248c3b13fe27ac52989bd07120bac30880d1037e135c61683b70fee1fe43a78d6f17321a548f088050d922ddc25a82d313aa349c1324c3b832a017c5a286f90a62201461d89f8900b010c0ca85cf1bf2405c36e82fb12b24dac0438804987727941758bbb136d2ee6a1f8a4e928b082c62b4831840a45823e4c697206d13c624c860487b732b469443d38fea2ee20cac3d30086562c1e98a11144227fc0ca8a5b25ae4c2474f419587a627fc4f58a11144229144cf8967124e010c5298a4d0b9e135c449805f18be16042c281950d9a0f6c436889b0b7a06f44188409082a)) (q (ReplayFast.packedGroup 6 0x3cf41548b7513d61d4494d4b758b921b4c366838f0e26234446a884b181e34e46428f710a2632b40538cda825728ec1f88a3c81db010c2bb806101da282450c89f713c604ac26cce5b148e375c25ace8504ab237c6078c9702bd04ae50489f7008615dc50c89e30f9229143a891bf147d03b6021806101da27c44ec92e313de27ec0958e5b1402375c34b91c516de085c07a815f16ea2162095c0430aee167c2d091d1079236dc8e28b6f059a03d43a485170ea221544ff8b5919ce39aa076c0430aee018409580ed1cb6375c12a89dd144628748e28e850d2e085c46f8cd70c2d095607680431cb6375c12a91c516de085c07a84df0aee145c42c8c0f156e237c7428c6484ab137c4f6870509b103b6021859f0b4212d412a875113ba495407683c91b6d09562bb859f0b421d446f38f7d04aa03b67be91bf05ea0d8c91488cd21961b747e48727197e05ec07642558ea20884920921304aa0f248d94de78b3e16843a88f3d1b32279225ac0430b42167c25a89eb1a7e0f246db8ce7149912d60218577096a010c2bb87c899cf50fca754caf964a2d6442d8caf15691f2626f870116da234446a884b181e1ef469c8b71192a321481e8f9305e60bc47b585b70eb606fc3cb80d4847b379c4f6412b808615dc03089db0256284c742823d11bd10be10b91c4847b1f24506412b825639f4503412b808616842cf8a6f0bc2282c1e48db729d501860308a43085e292c2e08a390b7e27f45078a1f025615dc17f853d047a167c2d08db50d5e3b4c4fe8ce714ad10be0308a0f143e137c4fe812b05fe14f411e8eb70b3e16846da8a57085e292c35785cf1da719f49ec93ef24b6405c4564da786ca4a0a217c061141e287c0958a4314a215dc6b88a3883a330b44d94061825615dc29e842f0d9a1b4c36a806112ae282448b8a1913ee461c1c48da7148e4c5c74290bb11be2374607880102be144c1bf837d07ea3d0c05681d11da5369e2df859f0b421d444be8da714664a6c51f4da79b32369a8c3c061143228242bb8a4519ce27da03dc6d30d9a296c6aa8a5280c301ec36986cd0aee01844f88a011aaa27ea030c07b1cb617042df857705fe39740258061230e285c50d8a210c8646de33e8da103aa197a030c07b05fe012c36686d30b8246e403086431a0246dc5274061947a018451b51b985fe012c36686d3237217042bb875324a649ac93c525399ce494a93cca3b25e628f28dcc9ef14061364509407b8b42167c2e085bf0aee49e403d8751252246e44fa89f925364742948ca1714364a6c92a51b9a3721d442df9291253e49ac94d8c1f139e292421d82df112e0f2467c529f8ea236649635291802200540098c5f003946e63a891b90b8216fc948929b112626da94dc67d0d5e4c143a451b9912642ba03dd2790b42167c2bb91b9096a170436982ff19ce01ec94d8a3a99cf1b4c36682ff2862401c468884b181e339c28952798b42167c2e086d30b7e1b342bb8a0b140e29bc357927914221d4433e929ea4f329bc50686af14060bfc26b94090876215442c8b5917ee29e422c866708124f649f78a86885f04ac2178a191412137c4fb857724f21c8452352a391ba3a1293cca190b42167c93c8a08a53f1d249c58722a4f327dc26f8eb7148a1d444be8d99147d46ce0088015002635c443b4c458d5e282a537c011002a49e225aca1d0eda53ba217c12b0aee0bfc8d9842f13e227fc97189fb096a2804537905b1a024c946aa4a6f940201844fd44b593fe167c2d0875123a236644fc442f825610bc8d9857705fe12d4537929f143a288c622870520b63404a25529f89be1c8452a8a4f1ae228f493dd05b1a0112d6095842f236615dc2cf85a1096a49ec510875124aa366450d527b89be49ec1b4929b0ea23b4493593c5253e10ec8b78c9d10ba1a543ba8749076e0f2477b8fcea53f4b2464e86950e92292433e9512a537114c69f93c90792215442c8f51149a2d645fb85cf285a405c20488c929d949ee62f9213996e28da25ac12b236616842cf842f24a61d4417f927b096a49541db92130e9149ee3a8927aa523224c4d9527b912642bc6cc89b6a4a7288444989bc885f15dc506842f14263a143e488de885f46cc5088a030aee1d44929842f09ae10ec93589c505be3b449e288970d2a1d2450583c90cfa54b2935c3711bfd10be3a885a10b3e114c505926b0e461a0c21788c91b32004493cc013116149ae2d0859f0aca159c2a68a97085e245411193d7119253a2929c751071226b40df92411036507a920c367246b14dc37b5207975223a2537ca2114de296a8efc38905d630b447489a69f6323a47d887f8a36746cc8dcc9f10aee4e4c4fd51b38aee46cc8dc8a1d0eda50628dcc70105d6137c42d885522dd46ce2bb8a0d2357135c803518787e2288a8b8c8dd1ab517d61dd8fe08257010c521812b149617044fe89631246287c50780a305fe17d488851619d5e44d43c0915981a613e289ac66d03ee2b42095c043143e283c26f89fd1d6e010c5218a1f141e028c528812b23a6444652b8d01147143f6396930684ab36dc12a4dcd85ea3732873d3b70a49435e1ab9158a06b005c81a45f18be617c2802c56120093f6e04b8fda9c670f2471950d386d64a6a7c1c4e11f05433617e9278a1870bf48d94c1da54e307285bc6a729e217540328bc50e8e) (q (ReplayFast.packedGroup 6 0x267600d8013089a1acc4ce5447938a281c3f789aca87723c40209435933222a2a17c899116d50b6a6381c0a847507c5064b6796ce2752223c6b1088e18caa0cc2350c71345637e8d150e69501e26084c50c654ba650e92e90a254c9e24d9326a7c716bc9399366a7b70b0c15f863485930b141648634860f28dc4dc830713a14f5e4a6847912914f069b38931158e18d29dec2cf0d6d4ede01f80410c6d29de2238a76a76312fc25d8c80a73b00540098f6ca72b175c2ec8f6ca727023c046870d0aa94e3e31b8633059a1ada9b3c6371a4e18ca564c641089a2b249b3538b897e12ec31953698c6a130c31b5367889a00fc31b4d2ba6164b1c38c8d2b14694c3e98789bc9b5b17046d653658ba2174c043535d8ba2174c0444e119ff6099a3e8c6fd0e721f447084cf18dfa33c2151c2a304294cfe00d8f22a63f27d44fb8a0113f6421c4ff5313a60e181424a806e85e70bcc50c530f936a26e484389b2a27344e41f053078c120a8c30251b986e238ea021d1b90126166c021496192c24fc286ac9e313da27ac86a89e08623034418852fb9236256c4c98a92a4a7244c4a9898b152543d624e86909edb010401e852a9a7b04241b492531e352d1650889bd273a27ac51d89d511f71b5c18348f99a7a43d245ccef50b82135c812841915a60a2423085bb04763f6a427c36f01f91f0e3e181fa8d73548c52244b58712205443687ed07be3c9c7b591a0812712d435c80430aee46e447c85310a3e213c98388b905ea0d8c049484fa37223e429884b50d72010c2bb8ce7109e23ea47cc4b51c921ae43a980430aee46e45d58f6d11f622e4427d2f50b9e1b7487582e926e6012c42744b58d721d4c8dc80430b3a16641b3930911f24c1c11484b50a3e1bda35ccb450d7246e4021859d0b3215dc97d85310a3e22e4873d0e715b54bee5a28e490d72010c2bb91b91eda22e4674c36319d2192437c4ce986c633a437c48b99172291c5098a5513ae26fc4f6864b008a06fc0688f4711461ecc1a48124917322e49a99325288a23846b7804b201f3d1c4e14f6d9eda04241b4903501e12d1635c91b9008615dc80785311689439e4988b6ea04f23c4924500f86ce1ae499291b9008615dc71d92c7149e4d4c51f944511be335c30a84310a5204245a2ca4f264a1fe697d94448d73010c2bb91b90d721fe4a758649204e23ee47d8a01142627b41758b4491f7403c45c804b13861fbc4d547f9a372010c2ce859906ce1fe428f94a3096b0d041a186db05f60bf41e682c7059e12d404347f986ce46e435c80430b3215dc94d86f904524c3c3fc8e5705ea2cdc729810d24811fe680788fb1402284c52a89bf13da0bac1c481bf09ae30b42dd8d390ff123ee45c88fb141227bc38290e691f74c4c47d90e6a6274c5c4da89e30c2227da873c6970b821cd446f887d19ae0a4c30a8431119214a49e9833721cd23ee38288faa61f04246d38529058e0b3c4c8908d0cc91ae60218599287e173c33e8d010dba1ae49e282fb0a9a182c54382a11fc54c261b38dfe9ffb15747fe8556a60f530451f52fb91c64bde69c92f3a73e307c2dd52efa73e4bae60f85bca53f29244db87ef139d4a6e2cc859d267d4a462b38a97180e2d8c104860c999334e4664527b8ace2a5c5b18e26a4f30b0c1324c1982123062929c9310681490601e803f06812b7e56f8712a42728f4aca8834a3731b7c03051b3a25e231a8d7d39f286d303626f8c0ca30f01ac0348690995f32bc46e51758c16020c3034f0997ee3c243c74c638b06137c87a8c6311a223544258c0f1a721e5481e815f195a2a7c3d350ef94b643bc4df513f873e3c4a877cbbb0da2305286ec53721970d9c71d505b89ae46843644d8f887e363a730c43b1cc13e4e3628d8b07cd3b4e33784d521ba1b0a75bc1bb0b6d3a56436889b0d9239f42c4858728d6468273ec8df113621b42dd873d07aa1b226f3d46b0f0135f621d8d6890f721ec6754b75997e405a55ac8b7139d136616b86c4896b11e43324433886621b2179d4bf142d09be32190a481db1c043828a5a81472c945ac91751929018607689fd00c2287c52c8a43141e137c38283bd1af90186076806113d2325c051412b8cfa43bc5cb93c50c15028e076806113d204ac52b826f1efa028c6da873f1496173c33e82232a7d028e076806113d204ac52b826f01460bca1f7ca970aad0bce5cb8a4a8447153454b871b044509be0768a5101da28e45218a1f23a6283a12acdb705ea0cfc7a88e532b0108f672b8210825701840768a0f13fa287c4f48a430e161c043e48b6d0aee16042c288d11096335c1378c95190a0bcc20480c3083228e4095899b1246287c507835f13a610ec89f412b85d22ad48d783b502e20fba076c0430aee0184076812b141228644fb89e3148213644f185770b3e16844be82a91bce263c4ab8a45291e234446a884b181e34e46428f711ed632b42d985b7014e133c0df8e94825703b42df80610256352c4ec412b81da170436680430aee01845ba8e5b1bae08f409584b520b62e5c5058a1b149e09549d944b59cb6375c2bb8a07142e12d451e412b808617042bb812b287e561211ec23d2a7a49ec4f24b75808615dc2cf85a1192e2dd26f3c751237e3df49634c978b7e352a632c6cd071e1c4c4688c0f22dd2dd62df88ff12ee27744ed953d13ca) (ReplayFast.packedGroup 6 0xfc2a694c500ee1d2c036806929fd084e01f865b04263804283850b2512157c7f682fd016a09e42cf85a10022101e1e493b884f300647fe808f04f20b9c34592bc865700fc32d832b0092101c2e6863d1966405c9db86f508463c8c84a8cbe880f00fc195865b080e3f0432c845709fe4aac2aa8ff514fe007c45293390dea4d9c3a18ef088af1be45bf94c0880f00fc19580490cb6101c22b859f0b42229437a87430e7e43b411a8fa3268922962d0859f0aee1904375854d0f3f53948578fcf2a1600443f7801c8a9b0f249064457807e196c90d854d0dea1d4434585fb05ce115c17a90ab126a563c92044578762188c03b4407807e1be42858457080e167c2d08e5121ce4a22195c03f0a663c14195465b85f64ae2311c279265d0a9e1538f168bf708b4924454d807e190437594c50e961cac3a3928b24220f2c7d094fd002231e222bc03f0df238f4285840725120bd4ac792b92481101e17e9017016a188c1a0432b807e14cc75d916d22061be43a8868b0106141c71e850b0abe036c1958577149a4e1c46888d50fea34e466e89fb146e279c47489d08657486c138874f07963c5c63d82a78e1a4ec4a4c4271a4361ac4313927718f500fe9f6803e83f707d41c482eb244d042ea0289b3118e272a01fcf4f0ea200fc5228a210876042c80189ff03f650fc2e7854d13d6405c1c488af16ce108c52e8367212907ee01f8f4f0ea2042c4ff8a21148a10ec13881fb06ce42545fa41fba9d62d9c1c489ea82173d3c3a88a4d007f3d3c2039003021650fc2e7854d0dba405c01f83670dda0caca658f232276021c947801d10e62294204845709ae0b7c46d8de8807f042c2a68049080e173c80b943f20063d3c01f81fb0e861cfc722895883f73d3c2e786dd05d2405ca1f90031dda10242118959003a21cc4528867076e1d0426b8de91fae20ba01fcf4f0c86425465f8423010e00fc924410b880e400c7a7875104e2042c1a383670dde0d8c10983b103f615dc2cf85a10e7e24a4a0992050abe24e49fc86db0bb6461463c850b0022030c05a93550cce0a9c4f089a90fde2702153c09f219e27d485189c283f73d3c3a8836320060d9c10986ef068e09c49cd82a708124ebc7e080191ca625942ae948305d21a540a193f903f62764a9e937f13c107ee13d839f27e62344465887d0fea2bec1858f2d0e0240847f08f5b077209a40e48faf206e1f8433387c722662a2c0fd42a7a7363d3c3a883b10a164a247f690170aba195c32a865b0e9e0a9c1e482e68217101c13890031e9e1d442fd86f9021615dc2cf87430e7e425422994eb0f3e3f0427f89650ab631e400f82fd22c91e7e1d88213119231e417e9165067a02d4286920527f21e7c333876d1ce1042e7a7840704e217ec37c9003204e2fd4a75807700da01a426e8bad08a24e5c63c82fd202e45948ee810b0cae555470d4c79803a21cc43b88a5114e219c1aa895c97eb3d3c13885fb0df2409c8018c7905ea2fd47299240a04f4ebc27f918c98f33d3c13885fb0092364403b806d00d213745d68451272e409c9bc928f18f20212813c3cb0792409a2fdc649212a017a138cf4f0a660da437c864900be167c2d087430e7e24a48769413045209c490244079e9e1d442039001266e0bd41b18d4b0ba249040708bef064608342fd90ab076953861a489a6a66f101c2a694e1270d4bbe69c92ee997f01dc1048267053e18322a6cf4f0a660da437c93c50a0e142c06d805f0b3e16843a1854d08a643b44ca9336880f3d3c3a8868b197e14cc1b486f90c92020c283850b01b6017c2cf85a10e86153422990ed095e08a4043833d0db6101a65fcf4f0ea232fc4f2930b264229e4a70cb5914924e7ca6750958b3e16843a190ed04520d0c19e82fd1ca132fe17a83630dba32fc84a81df007e538411483ff2156563ca72c59f0b420052a70c237059a3ee48b28e510e9d42561b182f515b6425419e54df87f64eba900c87d170505d60e081752401533e26b886b0b792c2e0e480a916154e6e9cd920529bd4de63a7805f05c644ec25f92798aba33cc78b42e3a04e349c93c427184e20b8c168516d8a6645b4073836f299e14cc1b78a6101061be27a7cf4f26f21cac9f68d9926120d9c37a805f0b3e168469f897d0022005492a91d10026542c701801ca98f348c2dd53799e9e366475d872b27da4de43a58749227615dc2d0869523a234fc4be80111f9e0054857925500260e3c00e82df118e413440a537999ce36641e594c70e8e017c35686f500220cac9bc8f16a98f0f2c1db859f0e8a474469f80111f9e005479e9211215e402400e835505d6204c4ae8fd70b9e542a44bc43b09ae225a9f6c59b2abd4e9e7e086611f82263433250618a66358a7a7d3a70b3e4fb43a384bf0aba050c3a583b700be08844fc8a4d13ca41847a753a7a98e1ad49d38746a9bb40844fb54d1931a020aa63cdc71d76531aa65c4231e461bc494454c78d2a0b3ca635427a84e1432a63c74b0b3615dc50d8a3f25e6413443654c58b3e2f0a81fcb9d09ae40faa60c68b010522164428afca28b1aac8a254bf8d5254a2a57c44d26cd52a65668f23041e01b421354a3845a0d9c69d8deea94343c450d5493a71610049b3532780864c9c0414a99953224caa41c4791e2d51ae33386052615515e3558664a89715742aa81732aa1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c0a1843b1bc230c422c903101ea00d436786d30dae13ac254861b042e0aec1a283430f4e1b6c05f873b06ca064c32e8665119e199c134838504252af66718a4084e300fc1388a4a933b1d5c9e5427184e21c3663e8e6a84e309c42b08a4c81e7083407942a7a32634bc56c42038ba6080c303427198f204d413885551322155c01f82a70a5602ec0d18e1b152a1c3425f936b15e62af47e0955a854f00fc1388555026a017c153899d17e931ee5b1806f0e520a8430342a79f820a9a63cc08f04e23e8c2aa4bf590c2143428393d10a72039406d93130ba2174c453c8672552229a4cec40927a924e61b591f08f3f278c1ca8a448c4f0f246d346259bd641521ebccf31d26555c73242a790c2292c4fc92a913c909c601f816f8aee292c3708cc9117904d609a816f0b3609c41eb8e0b0baa2a042ab9517034a40149e0427182de04d42cd899c82df05bc2e681350b3609c415392050ac2189459e930723ba13fc2934625826a09c42cd86250f3d0a9e2e686dd0aaa155c9f09021017e53cc93992fe84e305bc09a859b04e238142e686dd0b3615542ab8fd72a2e069405f8fb3200a31e2107c59b011e112c65d82a682df04d42cd816f0d621acc10785630abe31ec31381a5035244b47fe8b49003649ca313c20f026a05bc359859b0d62158c2af8c7b0c4e1e7e91d852a8c4f11247fe8a5d02a637b4020420f82de04d42cd85550aae3f04a79915103464e545a485270892010429792db00da1b7417b807682df04d40b7859b0f3e083c22393af2ab6189a107c59b0f3e00fc7d98f110ac23f5a0b7c03f02de158409a859b26162bcc34a9465149505be09a859b0aaa155c7e0816f0c4a4bfca7a416f8b362fd209ac13502de083c1eb8135041e382c7ac86a70baa2a04a8b844d200a18ca107c13515461a9c2ea859f0b4224e41078e45089a500480280b90a1905be09a816f133b382c7ac93af133932fe1e58930933b382ca8b83d78d4e09c63a3803f197d05be2cf85a1133a04d42ea86a7127239c401f8271089a05bc00c84791fe64f5a138d44f26cd05be22683fb1dda380209ac27102de173436e813507ae2cf42aa855d0ac648146cb930708464a3a59ec5cd271635b43029187262509c60b785cd026a0f5c01f85610aaa35349c58d6c82df0f5c01f816f0ac209c49ad924e84e300fc0b78561264209c434a8a4b26163d3a138c16f0ac2157c01f813507ae1d3c3cf8271167a3e841e482a724112cf652589591d162cf2138c3d7026a1e7c19982708f3f02343cf43338e9e0f241169209097618e2138c3d70e9e00fc8ee855d0666069497c80bf24620d94a86416f807e04d41eb85551f8221840b782708403175c2ec808482df15547e08557007e3714aad8201018602343cf806d08fa1a542eb84010dba0ba453e816f0cce2794394838714963a2c7bb416fa8b64b7209ac03f02de173436e81350ac24e22313c03f15e504d60b7900507ae00fca8b94f30a1a141c3a786270a7204d493b50218036075c96d84950c1540162fe80829a9b155c43094f3029e35327ebc555011e3e8e0458d6d29e53e868f780e12a193d3e37088b511762d646b7870f18d2294a0b7c03f02de158499094609e231acc5794e37a64238da0b7c3d70aaa3f0401f886102de09c6138869517eb545c3a74271a6164c84a2d86e114a2295c4fe89e909ae0e546fa416f807e0f5c2aa8fc110c2155c7008dc52a2e14e409a816f04021d3c036827092b32e8c5ac8e6b262a28ea1ebc03f0aee2fd41078f110ac24c841eb432d8d6608ac31a832d0c71083e2cf85a1133a1734107842312b13c465fa859f0b42267478885d7089a3d3c2d0859f26553d3e35994189e232fd401f85a10b3e25649b3949307f64f444308dc514964c2c37088b516b24faa5fac03f0b3e16844ce857717ea158499083d70b9a3c44995803f0aee2fd42b0932107ae17342cf86b31e2211347f84f11a6420f5c2118a4b26420f5c63786e1116a2d6438793870cce546c30543d7a6163c4452883d714ad3c4637088b516b21c3c637cce314a52fd62cf85a1133a2fd42cf85a1133a00fc78885d70b9a53448478c6f010d3c46359859f0b423d3c36e8fa1089a3c44a004fa1884614347f88f5b88024f427a7cf4f007e167c327868b2776020c226840129c53d3e35990051dda3fc2788c0b9017e509a776cf1107f610049e88dc49ce3167c2d089749cdf175c53b8014997f15843ab44478bae111a63cd38b0bb22a52107c5a10b3e00fc2e693070c1225649b3951b041e5394565822b24dd2fd6a72932a975b4a744e74213842627d219bc8e9138d084e79685ec807f00fc109859b159e4224225844914ba2a8c19b8e0a94bb477423e8ffd00d639ba4acc59f0b4252ba4a6c1bd07c124d6070898091b72d64a6748a5837e26ca3cfc74f034a3ff42ae854d8802393a22bd44d11a50cb62eb844c8657175c36e4279926a2602109c03f0cb6084c2ea86a71546405c4a684791cda0a646cc92050ea22594a714213807e196c195836906ce0d8c10985cd0c7a405ca6593b684270cac01f82131f8209e42cf85a126720cb4035855f23aa504c9d286ef0a990cb6214918528aa539213ccfc129be4ebc2eb944b25161b743a5832d0dda18da109c36306ce0da401f865b04261bbca62854d04f215dc2d0879e84f3) (ReplayFast.packedGroup 6 0x302c21d851b0056186a115c02d0552166c50189ef0dc210ec45f87751166302c45d8ab7116a280c4bf89070aee40c428986990d9e1b4c30d90711a96276a0bac16f0baa00b42cd857702ea1d5c03282cb260a2664333843104561b8450f8a0f13fa295c26f8513071e384c38c422b916a33245ac8a11232627ba0bac02d02ea283c2cd8a1f09be29440b789fd0baa1abc2cf85771b3208d479b822319da10c451c822b13a6352c4f48a9b11d108ae0b782350d5e3cdc21883c913fa00b4507859b143e167c2bb9259045627a4417882d17ee14d4226838905d62e8c605886f09ae11e46168cbb0b764f444dd80f5036204ea115c22b24de35a451c41758dc205d40b785d5005a166c35785771166302c6978cf325d134be1e488bb17ee05bc2cd86af0b3e01941118d2f046a3cdc67684311ad2285a697c16f1166302c2ea86af0aee3ef4679c4311fe1101e4e18f2d199505d60168a0d02de1b842038431079205d2203c5d50d5e3fc20bac5771166302c016859b1406146c07a816f00ca088c45e8d390d5e167c11a8f37080e33b41968da702e933b633e85530899332645a88b316b2302c7de94ee966727f497189f113b22ccc289432d941e27bc50389db1dd627120b7c16f19920cb45244cc9805a010c359863d0b9a41ca196c16f146a166c01689f90086167c19689cf199231e44f24cc985be0bac1c481f5069225749138a4d076e1d449064cbb89be1452651c02d141531e61b182f5247d0cb6320832c880f0bd42034c6f8f02442c2d942a789be216c15387c0989b0ba41a24bf593ca1b8445e8d39153e22cc60588bb156e22d45d18b25173a4b1c505891b12b6286c51a8a3f13f20dcc80c834d07120bac1fcc3f91eed2cce6518c2690e3372c974462589ae2832215c7270c4a1c8a1ffc3ff085505d663f89ac827305d409c426184c2099c10b834710e2185a228c4510ab908be1e4822f05f60d1255ec977208625ca494c6af2aa9042e0858a36915b31344d54833811a11dc78b469380d601a44a4869308f24fda3cfc3c92519137605c873a88a312ec2008ffc84e3500c228415580d611b4042815484d708148a9421394a6279c1ca89fa83471e7c4fb4153a9023e448fc4135890e16ca050cdd90e5100fe2eb85d9010d00b601f802d026a084c02f82710142022c0d185cf02a6158c9028f6504064c1c3038423041222b411b90cc82a746342aa855708e2053c0a9806f1eca080c45641a3807e00b452884d713fa084c51c81a30ac2295c380866909ba55e20d1c135007e00b45218a390b8202840468a5109ae27f41098271231a15540d193af143e218421d89e905d620cc34a8653150a355c3348887111a295c5d18aeb1b8a1ca422c80c3070e09aa419c21308a2155a050c2710142173c4948a810d5a547c90240a1805a00fc52889fd042609c451c8929011e2a043568477014215842ae88331c0a295c0a189e9076e19a49a84929826a00fc016821300be09c47e286af1579229e4fa8d5713e111460d2874e854f32b403e402d842609c409a8bf5005a017c1538e5708a2229c419c271042604d402f8e5708a200fc5c487571b3511462b08d1912510a9e09a821300be00b45fa8271007e028422882a71066229e1098271007e2bcc17a90031ca64dc4042865702a61572419c05f23a24954008801312fa0054380843b003a135c37088b511762d645fb8459081253cc902870f1f52173c98342a7807e09c4109802d026a017c2288a450dc222ec15384dd8d2a2bca228c561172e46349d78860834746342ab844f03462c32153cab71442294c21d8afd1aae135c2df8b33147502861098271026a2a0423b944b0abe114426e9396805b31bc1098271026a00fc3ab8c790d5a0284153874b1eb206a401642a7807e04d41098bf518de1d5c1388c790d5a32ec37088bb17ee529445a8b590142060c34a82a719da1b8445d8ab71ade22d45ac8903128627c44fd89d9114e2bf476985810d9a387c82d42a7842631bc01f8757106609c2050c13504262fd4637827118f21ab402f801123a234fc79e8f17184e0d340508657116a3ea45ac8ba3054d32ee6df897c98f331bc01f821315e531be09a821300be09c42b08929200634625fac03f026a084c138805f0d5e022c55ecaf312531584aad918d275e1094aa68da0914f1b8445e8d39070b33744fd4213807e166c09a859f08a615dc138821312c6266c6da8a43143e294415486af0876135c453845908120e14467c7571b31229e26b843b105a2fdc605903110de30c428d86990b7613ac0c381bf0f4d0e162b08dc51c0223249e8853908e2036c0728087122a4fa2109c577042631bc37088b516b2338c9ab421384e2158410992a70e461c9c48a817102f6156c7e08dc48427158401f859b026a15dc1388743042621841c28fc1157a504c29c86e1117a34e44538cdd1439229e6f080f505ea12a61b0833e870b40145cb421384e21cfc3a185610b3e166c2bb8135007e084c23883850a7238045bf89290b9e3f8c802817b18f50e16138803f026a15dc2cd859f0b421d0c39f821308e211e41c28fc10b9e19f436e93d905fa1cea1c2c5611b8a036c072891500de3d2c45342138ac2504c29c8abd08a61b8445d8bf7294a518c80186e11166302c45d8ab717ee22d44008b9d022615849e88dc50812)) (q (ReplayFast.packedGroup 6 0x49ba093c16f00561f241ac834d06ae22a41e589e5139e2efc0938e1a91530d1c3a786b121da22a417a9259067e04144d348a99d16233c4d447c9805a00ac0b786e5116a2e8c3e49375079627e450588a9143628d447989e524b20bd44e7924d136e12a608284a891531b944598c0b11520f2c3a78695030622fc3ba88bb1ade22d45d18b250772246c50d8a3511e6279492c89cf2a66435c3368e77037a43fca1b48f391d2224c4e789b7119f08b493f48a9807200d48a4894a8f9300b437288bf0eea22ec5b58d6f116a2c94015816f09421ac43a783b7290a27e450587c905ea049c3d389cf1236286c51a82df1e3a493426f91091d5e0f941c3838b136e1dfc0db83610f160c840f38f8720b5049ea62802d177e54ec093939303fa41dc04447c98dca22fc3ba9485094222d45d18b251236256c50d8a3513ca0dcc88481ef05d61fb488f95372959049e17a8bbf045a4e3462b835f2302049c7fd825c8f8316047de47a7807200d4841894a8b371ac49ba43ef9fb61182117c419147105be016822f02de010a117c59b00560fbc50f802d0116023caaa83c90d5e349c8618f17045e1004349459b805624a401583ef0b36286c788899c845f023c52e822f010d166e01589290b351e7e32a8fdc8e3335a44f046c193de35a44fa459b811e022c015859b0792555469390c31e2e35b40b7805f0dc222d445d8ba3156e27e43608db126ca352c0f383728d8328fcaaa8695005a4b1c30a84310d272c3429281090a75166e1f78a1a891f173c8bb43ef805624a401583ef02de023caaa8d53249d0fbe0b7802b00be166c1f7848f14910fbe045808f0d5e173c33e8e2527de496ca0a83ee891f00b4287816f00c2166c015805f0dc222d445d8ba31ade27e424781e706e6082c4e795550b430b7c34a9024891f123c0158db10812467a2cdc02b1252166a21ecb71087a29ca2cfc7c114d9166e0b7802d0a1e123c030808b011e00ac29e8a3f0b3655545ba8d2707920bd419e95310689166e26f850f0dc222ec55b92c71166302c572903d116a2c945b88b9d05522fd428dc4df1326292451a89e50b0a4584539448f805a00ac6229554887b44241ffd48523421e041c583de87670e2c3c0416fa43600ae016859f0b4200aca7288f10022004c020816f286a010a115c63d0b9a4d9a0b7c5a10b3e00ac00994e50022217c40780310b3649540168a6f0aee36d40b7897d045634fc8e88c65054e1f22115c02b0b3e168400994e5002208ac00e42a785d642ec613834d071222d445988bd117e3a2455c8b251746302c69c8775061a3dc47de80cb08821e9c07d83b90f46447c637422b805636d40b7859f0b4225f437088b51746004c00894e50456542c45485cf0cfa04acaa481e7087908ae016859f0b4229bc8e8801329ca004442f80311c3623c42cd92550aee1704454822b1e7a46fc17a8743068908ae37088b318163ef422088bf0eea22ec55b82eb069a0e245de822a84ab3cf459b8fce82df00ac0b7422391e226649ba416fa9ca16842cf80638022004ca1d402b82de00ac016804300c601943a885d50d5e16842cf859b046a3fc431a863d0dda113480b923f08f25244349936d2b2210b20bac0350f4d03762ea86412289018e01680430baa1abc2cf859b05960b1c4cc90330cc900ae0b788cf02de00b42cd81750056018c2e785dd0bb6021c6cc8223079215dc03086e1117a34e454f88bf0eea2e644598c0b11762adc45a8ba3173a029415483b30072037450c890b13e2287450b8f6b054e27746db8255138e0d843f789ae854f0bac1a68c3d0fda0a9a06ec16f005a166c0ba802b00c6173c2ee85db010e018437088bb156e22cc60588bd17321b6c1e48d9904460ecc2bb8d39153e2dac45a8b25014a16847b880f5067e1e7c1a28347042e3dac24786c106c2070c25b83ff19ca245438e815101ba0602247c4df007227ec4fb89f5138610fc75782df11e609121d9c5cf0db616fc2cd8577005a3ef450c861b042e0d1407a8101017626bc2ad8d9d0766123c32a8ce513b9018e015817500c605bc6a5802d0aee166c03086e1117a34e454f88bf0eea22ec55b88b517462e74154871900721b0450c890b0a362872360c43100720f2437088bd1a722a7c45f87751166302c45d8d6f05523dc407a822f153611045998c2d0d82279ca9a82eb0fda2ae43d34c2d868e4a0c74546c1855230b43f686c0985b32c43d346c181ea06dc1dd80f90b760f944d486c10d7e369c8d64b3389be1b844598c0b014a3eac043830908122322115c6e11166302c7b888bf0eea0e2444987ed04563dda54dc6e11166302c7b880f5007222fc3ba88bb1ade0aa452094d313c60e2417588930fda3ddc4da8fab1b4e1e9c4e684cf09621fca38cc6e1117a34e454f88bf0eea22cc60588bb156e22d45d18b9d25d23ef450c890b1296146e4ee8f6b069a0e241758c3d0fda3ddc0f380cb054e285c33e843da0be3682153c5c10879018e0b7802d0b3605d40158d990446352c2bb80610dc222f469c8a9f1166302c45a8b25173a1c2c154872d0a7a4b8c481894313f627dc4f88b3313b2145c7b58441087e03d4117851b13ea170489a8eaf054e1dfc05780628a3719f42a9901710cd08ae7d587a68057166c016817500c215dc5018a0d14120f2411585bf0db61b8445d88b3156e) (ReplayFast.packedGroup 6 0x11ac239949886e700ac05b813b065a0dcc02f91e10e8e4004996802d0976111429083810aaa4dac948871b180e459430683610dc2079c45a8ba31af10dce046844b041e11ac57443339e8e2732196c13b016e00ac0b7802d06661ab423b8d9b16d22a0489d8f7902862a5c38d83b704be10c413d866104d21b8445a88bb117a20045fb8d3906e60cb4254871913cd0cb65068a070c4a0cb42de845f09a608e47ed4333805a04ec05b802b011a0ccc93c84bb0d250cce09d80b702de41fc22586b1161a49c419d9244827702dc0b7802b02760ccc9164381805a14eca0b4333805602dc0b7813b079600ac199838100be00b4680802b02de02dc19983811c0a1a5409d810f161a10c4293802d0dc222ec55b83f90a6a2fdc45a88010e96146c84689910a7615743318379028609a436e82e90b3e2c54366953d0caf0e241c1459f948235a4519453593ea27dc2e08b148a37194c7ee43f994122f7c5034381805605bc21e833286e71b044fd4333805602dc0b7813b066606a40d2845116190cce015816f016e04ec70286b52476497c5868ded218649ca09dc011273904ae0878b48816f05bc015802d016e04ac0308e0b0d4e17543a3833308ee38bca8f866514a21e6c31d843115e611dc3328269076e27f40168a0f0276097c38d8d6913d24b8441782eb0712050c9ee4333816e00ac016812b00c205bc21e413b866628e2095c0b7005604ac09d86ad15e504ee015816f016e04ac9278f5924220f2c6a3412b816e04ac09d85cf0cfa38c209dc02b02de02dc095825f0d5a1d3c016851b00be04ec1b989f1143a285c4ee8a190b82390a1b9c02d0f4e00ac0b7825f09421c2c396853d06e61b8445a8b2516e222fc3ba88b3181622ec55b8ba3173a22f4015816f04be1ab43a783b7094214f41c08535132e28dc4f395350b820d34175901907f230f229ac4a10d5a1d3c1db825f0dc222d459288bf0eea0e045b888bb17ee20045d1853d0a6a35f44f04535869a0bac80c8389187a1fb4a56911f290a3ddc16b80cb1d6229cc0e48b85029a0dea1c0cb7109be263c5208a3329a6278c757865686e71b8445a8b2516e2137c4598c0b11762adc5ce87a712f627dc4fd89f513b23abc1a691352032016c3bf87870fce167c84882ef1d3e1d6c34d8d8e84bf1ab423b874f0e8e3d649b5808d04be1e7c540855d0cc21c7c97c81d5064d097e23b86ad011a547c3329017152e07549e692e0827727bc37088bf0eea22d45d183b713b60cb41c08373069a0bac1c494ad03ce0d9418683e105a6097c06181b1067614d409d451b816e04ac356802b08ee1d1c2ea8fea89530bac1c4837a86e7276c80489ac825702dc015816f06e627c421e805f0dc222d45d184a90b9e04ac6d08f2913b912a60168373140602dc0158a1d02de10f450c86e1117a2e6445d8ab724aa0f2c3a7869500be27c450b9189042e12a49478345067a03d408289af1b3a2774587835f138d12a650b85c1005a280c50e85db1a96390c4ee4373816e00ac0b78373005a10f402f8d00870327bc56e89da86e702dc1b98695005605bc21e86e1116a22ec45988bf164a35bc60587750a36137c3d38b7107020edc2548741079640bc8df91d112fa542c8b587c11d5e0d3432bc7ed20324684a564381816e00ac0b786e1116a2c9428d8b710f4e22ec5fb8ba306e61a543a588930702233c32b90031d71233e0b780110026542c6be801c87031b844598c0b0f8222ec55b8d8f09be22f469c88b517462c9421e918d002a176c1c08a97030610c4642948704f6352c28c86150c3a029c2e0953d198627d43ac8c3c912700ac3a5816f087a27dc4be8a33119e224c32bc5dd0cae1e7c68c92b7152d224e75c8d4b13ee53744f184af11260d944da48cf931e176c64a8d4b13c6243461e451b805a02dc015816f087a1b8445d8ab706e61a54a808a0686e700ac0b7843d00be00b43a78f59095248441e5897d0dc222ec5fb8373002229bc6be8876887b382c35385d5079625d21c0cd6711910dce2e791b6866719f4a899005236d02de05b8a4a830f03645fc40b7816e4f3c0c342a78bb224ca0c3c0b71499049e3a783cb066629fa05bca4b149202dc50d40f3a21a42a205bc02d024e28fc015816f00be233c2508ca30dc222fc3ba88bb1ade1e9c4c989f9054e0bd41b980f3016e1d3c1db843d030e0e044e78c991ffe3c721c0c35f070110f61a38357244220c44e78939152a082c06c92a0830f1a6c37088bf0eea22ec6b781871a3a11fc26a8ab51f2225121b9c127147e328c37088bb17ee35f451a42a793261b8445a8b2516e222fc3ba88bb156e2e8c5ce87a713ca0dcc1a68389054e079c21e940d1b6110f69638bbd0a350e061058380816f3df417a802d087a2a5c2b385650e3e08346e68327016e44b2467c6b528221d3a079cf7d152e1c6c079919e887b12fc2aa4187917e1dd445a8b25087a22fc3ba81b71b2a061a3e0c4410f81049e0938a4889530f2c908928b2645049e0938a4a86f30bd42544187917a34e44598c0b0b0a3dc40c385ba824f049c659837906b20d3474588a913510de6093802d0dca22d445d88b3117e2c945d18d6f18161dd4505891b12b6264c50d89f913ca0dcc26f901911261fb44db88a9139e3bdc7ab81e907723ac473b83792a6522a6532822d0f9249fc56547c9845a))) (q (q (ReplayFast.packedGroup 6 0x66e0bb819b038125662968385244924e62be8cdc921b27ec4fa8be113ed0e1698687510a5a1bb432083850212262467a8893098238f470090bf0b5a340c6f18257068523ce3818a28870b1904986852d070a4534424953915390e1698686ed070a0bd44798a9d0e3e4f9a479c52d261a1d4437686411126043408788f30a4a0bd46dd80e9121a3e4448ed3e700dd243617a849b083e020c92085ad095e023c6eb48f387f62fcc020808f079a12ba1c2c6411126190c08683852112414c035856901d636ea1c2c52d0c863f0446786411126043c98686ed0ea215dc72f85ad011e23cc28485690e3610a45359325149e26dc9d988e311ca34e43ba838520163c1a479c10d009203ac035806908524614172801b042a408c12e48cf96fe15847fb48938a5a41bc56748498a164a2405a8019159e33fc294483b8eda38323f3c7e7296920ce33591ba8fcf05bc5098a3d10961f9c0fa89d709ee284c77d84e1146211ac29889bf01a233da3f3c84b147a284c0b787e710fa2b4a3f3c6d309ed1e9e4168c0b160d1e8e106806e886b07d4334909e850b10d421c8a7484772b4436286a5050a08ec93047438e864a122cdc05d243d10be32086f4827f0da42bc82f5149204fc0c68a0d196e29042ea86410b35063617a836901ce14cc65086f904a6096419e87a7028104fe5248e570bc204fc52986ff05ea0da408984e70af2247c4af89330186039c06c8a0d248232141f48847103a15042a28c85109a2ab44238c0b181a3dc47a184ab031a03ec3d1883b05b251bc233413f8af210bc3f388e70ea2295440388df181e04fa403ce8513f51f9e52482f50af214cc5068cb715462902217ca4905ea15e42178533141a32dc52087c18baa1904a51442f86d2139c47391030ea229049648a550f821704381885918262adc1db842f0c351f0617a8369160e29048a180f5246104fe1b182f51c92450c07a8b6f027e1e9ea93942c8f3f14f42998a0d08324a9238cd38b08f91a4e0d585a88b5f1b845898bda8b5316a401585ae8d1712742b7428180560a0232bc4f90c5f138426f8a148c471b8452b42f385e6288a2cfc1fd044a098a2cdcdef045a34ea16ac2d5077240b22bac1e71c5a16fc2f545519972392429ac0e906de14cc90181408a43288c73f8c5e8a37138451844f194aa135c5098729147a05bc335866d09e2275c24b89bf037e37a45fd85bc89e308e41b684db09fa13dc06184e1065228c41038a9689b721345928bf710d61184263cfdb0b79125e7248a13147a05bc52a84d7092e28c42708f0d09ee288c592886b1c42340a24bca551c92275c5098a3d02de135c1b78093092e12a6437884d142613f427b85bd01863bec0d88806892f38bc2ea8d6f17ee3d1c6b486950862197c32e863b28da11e49b888f088e70dc4881446b86ce440c02144518b9e293a223d003172910f636d937a87b7078436d8c550cbe12543324381873e0b7c88a83de865b27cc4d289de813f27f404f89e8835f1cfc3a081ae85cf00ac33281e11cda4734047808b241d00f629285290b46169405e803d1c361abc62a42958d5a1a9c227425f8b9e3d94305820d040a475c249806e84ab0a5492d416f9426106451e414f841a181a09dc015278d049e70d88f104a902de31f90a4805b0e3c4ec402b805a00ac0b780b70086049c09d825f087904ee05b802b005a010c093813b02de175421e84771c5e5474a5f4127805602dc01680430276049c31e85cd167a1b742aa855d029e562212fc02d0086173431e844726d22b3480b955c829f00b405b80430276049c31e8b3d0b9a00ac2aa855d09b643d40a784f100dd05563208c86824f04ec093869502a9083e200844c82ab4c2c71b88992709049e093802b2aa5049e01680b7008605bc015825f02aa1d04093820f1f65055605b802d008605bc0158bc326e9049e0168a0b005a02dc021816f027600ac6e98e6f092e097c3a0832d1902049c26d91eb02aa4dac263808908d615442ba817d123a030407a833b020218e432089590f5651420aac0111ffa055478b41278d16155c2aa92f902aa0224235815100de049c7e483b105cd049e01680430c82049a173c2e70c450556008815508f90cb601680b702764c84196804302de00ac6e98e6f089a114425d936b25f23c5c2aa91dd002e136c8f5891d08e60da41b3838113662d1450b83db13c111ce05b802d00860d04317901687030d1c1b4836728b10cb697189fb13ea36cc4ff425f816e00b4021816f0056166c3a7413b805602dc3a8874b079600b405b80430056298c3538751178605bc9ba40b7805602dc12f832d027600b489d86ad08ee2da4540883302a2136c2ba951d239d04ee09d825f02de00ac994425f827627f40168a0f016e05bc015870b065a29441c0913b0d5a11dc6cd8b691502097c1db8f7902861c6c4f48431089619841c482eb2b06444413494211ad10e06196813b016e05bc015802d1f8a10f402f8d0114720f2c702874b0a36043c5868431005a283c52889fd0702264484684d71ad20de42ae86630dba212441789e9028609a417486cf1002195a1fcc8011fc10dce92f892c865b292c09dc0b7005604ec19691e115e5083e046844b041e11ac7bc432d827602dc015832d23c21d1c1b984770b9e3faa1b9c02b016e04ec1969001011a05bc1b98ae924e2) (ReplayFast.packedGroup 6 0x337403fcbfd1b8101063348e0c807701fc5c88de88063213c616831704ae392200ac57d1d09004e1d5872480230fe44558013002a00440208031044625f2018c0150026004401d88ab21f200540088013007622ac018870510cd00c61158fc500623f3c1ab803b11561ba44598b1719d900ee70d802b1d3a08ac7e280150026004409386e7116a00ec273925509c222c4020860f10c9049e0188fcf04560d5c7e2403b802a004c008803b10ee17040158e9d024e3cf4475885b0e0e219a093c60f027600c47e7822b1f8a386c00988f105ea0d148b283b706c2493485740638cfa173c80d403b84563f140188fcf00260054008803b11621b8445f877500563a74270860f1c3623c46b2840900c60bd41a29165076e0d8485792170275018e0098015002200ec458822b1f8a1b8445a8063115e00ac74e88670e0e2e8c2708f3d2a9223ac0f3885b0b7e182c33e9374807700ec69f806384563f1437088b516b200540098011219100ee00a801100261cec3ff93748063004c00a8011008223c401d950b054625f442f8873024e0fe4455801500260044475822b1f8a1b9445f8775116a2e8c88f880105fe00ac74e82390062183c03184e710ce552438383891fc2216c18680a90eb1018e1158fc50026005400880631162010470d925510cb2e2412394e68b1f2e9c66f42a38c7e163a093c239045633cc7e2403b87f222ac0158e9d047208ac7e2803b1a7e049c37f88ec807708ac7e285e100260054008803b11e21b8445f87751592248417f89410e520a8c57e825d10ca21cc00a80130022455257ec29f05c9250600a8013002224841158fc505fe1b8445f87750bc221cc01d88f1070e47fc7fd894104b924861158fc50026004400a86e1117e1dd403188b10e7600ec70d8f3d12420e1c57e90af06d6039ca16813695fb08ac7e288731981248679e8ac90e5224849ba4ac98026004400a806311622a7456495591e792b2600980150022018c4588a9d04563f141fc88ab0dc222fc3ba88b510022e8c439802b1d3a2b2457e871b10ce1c1c8924afd95920054009801100c622c42b58e2326e92b2600a8013002208ac7e2806311622a7437088bf0eea21cc01d88f1070e536c4a0ce3910cb0d94857406387f222ac0158e9d09c208ac7e288730472005400980110062386c4788867024e2cdc383834d11d60e2437288b5117e2e8c42d87752a920c3488f806301962192439c22b1f8a0054009801110e6398c69f487384560edc11c8fc51c36005400988f10022219c1a18127068a0d9447583890e764ad2432c75912f9217e11c8126837306e415743f990be219446f8b8f07f12196396942490bf005400980110aee160c664478989c22cb22c7c5cd0c6d0fe611586e11f8906ce383814703660eec2c780f907f21e223d7c12d0b1a3c0a115c7af24aa004c0088015003a08ac4be885f1156160c34b917b15fa1b34586485f8026004400a801d045625f426b87af24aa00ac74e8579198e2c1a115c013002200543d7822b10e62604564422b80c608ac4554063802a018a115c013002a004411588b10f5e495400e894110be20d44c088af0e761b7242fc01300220054787801c8457004c0088015003a0104115887709ae1ebc92a8f0d10ca00ac45588670b062504382880f9e1e1cd23d7ce1b11e22b6c79e8d190a6242bc009801500223d4c45887af06860edc30888668f5f346429890af002600540088f531162386c4788adb1e7a034400e84d710be203c1b38fcf037e0b7c0228b770f5e1eb46b78bf7102a21b46338f4708be231c90b85bb050e0a3c15e839d21093466009933c99e70d34093454388ce150a676c0150026004439c8bd10aee33267b6925499870bd48f84cbb94de3d8c5174ca38dfe1e363c68c1498ab148c0d59366904f37ac345444389c233bc0aa860f0a1e315451e89b31396135c381857d008a3374436886b1b5621146f4845f0a82105420584ab08863a444134c6f819e13e262ac4e119de106462a84f7137e2c942be8d3498cb08cc05a4c5589c2106426b84f7109a2c945fb886b1bd224e44eb4c45954628a2616c36f05ea340c78d819f28592fee26b87ef1bd220dc6d587751136485c3998f4697eb281451791cb05592fce32082f5177e4994a514919877a2f04887904523421e2c3bf838b0cda24641f14bc38b9e28a25caca65089208b431f85cd26d21f2486193b705f637b4799954096eb34dc3704b4980ba05fc2ed8b4896e301740bf85db0c162d2624c83fd227a01ba5a2c4230a1a01743054677930e00ac4d144ad96b22c9437f84e122461c3c27b828f02d2122c02d8891164a138427b848b083219da003c6ff000e02a47c19069095a119a599cdbb0a1610942b94b139e16238a587c7a71cc1184e16f84d7008a06fc2de886d10de1f546d58d6f1952117c30990248ca31bf434b86510b062c363698d54849f3a1c22485cd0c7a3dd40e9824f29512ba6034857287670e341d94add94b615f45174acba36a197255cd56702492a662a68201271645e2100c5d9040200fc0449208816b24cc05a8a98956b48c42ab855b0a3e12f43494a9b8f66048a30fc61f1ce52a566d58de89503160c5e88ae31f7929fe77d802b14db29b43178a0294df106451d4a6d8c5e37ea52ecaa7135d2676281937692eb472c52d95970e69)) (q (ReplayFast.packedGroup 6 0xbec7a943158cfa23cc6d083fd1a0214b437c87ff062a075c26e8b7f1bc50ff62e783fc91e7190c47985d11eae0ff633e8da10c0a0ff47184f5792b2282c4ac864318723cf402188f30ba23de47ab4f7d936a29045048f0f1eda3d2a7bcc6431eeb0db46614f5181862fe2479cf51044a021417e87ff26121d444ac8f3d0086293c47983671ea208940428571076e0bf43ff8f3d26a61cdc4718d391ea2089404282fd0ffe256479e804314523d44112808505fa1ffc3218c390afa4bca7a8c64318720d9c024826524920b047a890c301093db65fe8d509eaf4e7c4db8a2913ca42b4592886b25d53d3e50589b7145242b44f24f4b936a30d44f14f3d94ca190c61c85cd045a112c6bf804906ce1aaa5e0c9f313de26ac85689d89053237441784d7178220a2163c5d5058e3fc410794569e67175403286a7199a06b42d49441157d3cbe3958a27136a06cc4da834b071229044ab898f122e135c151886d10de21d43fa8dab1ade1dd464d8c4120120edc3a486950d863bd42f2905b086f10dc22c4f298f5a048a78bc2eb0f7d2be621d8af91861394619f833d1ca2005c11b4f118e4a37647324f0f944e13845044f0b939213844e24f07935a13844d84f039446139c5184efb938e30c44e64eed877a27ca060c0c101093bae3a481ad0e8d3b5e50082eb13d93b4e4fc87071451146e28d8a1294fb190453e4bb18dc22ec46014ec78b92216c0e7861a9d7310644d64ea793f627d45fd89c29d3f29544fd8a2b143a163474243bb87720eec1c592508ee71dcc6a84db9a8164402345c7270d161c926a6c3ad1a992c4e5898e849b37366c6cc8db9002138864ee8ea70b06373e01589ec86ef38841bb429f8af2317a05bc5cd06da082c05b8267053e082c6e74e698036174c7344e9d8afa370a749ce2d27163b52748c1ad0b513a261d68b629ce3190c64345f18be2352a6a4cd491d0935de218884f143a1d4496485cd1d0e18dc1668d01271e02346bb4e658e463b1c3924e6385ee0be404245ff8e4a1c9c5b185ff2631038e07183610645002e33e914715ce002c0bf825e9cc31a240a74e458ea2390e3a58749280638de26285a88f471e8c19043778b9e19f4573872302fe01bc1508b7106ed38c62e78e2c9c5f3d1c68d8d5a9c53190461c4e218d061c8c560849900c52a5654a886c9c370d9493a4e05803617647604d45937e295426b804906962e3c4df8d4514b236ac3fa8a01072a0bac56c830d03ce030c286840908b210ec83c8a469bf7296c5188e0d1bdf34248804de38b9e18143038e2d118a374e76a84bf0cbd373621180849b974da431b8ec126724cfa6dfc7530de9129634c84a50d8536d63ae84110f0136c625d866490c703940bf850889e3112ca039088895302349af449793da13cc26b84f106de213c320863d13ae39240b784a91ade22dc5278667092d13c626b89ed09e601244df8d5110da21ac437887d10961f546d58d6f1b6228f40b78cf71bd21dec27b8a4f10c6275c33380dd09e2079c320836d1c2136c64f6863d0b9a36bc4eb80b706da082c344826727b60b926d7c2df116e199c01d4d9794aa291c6cb8a131b3b010c2904d979446291c52a84d706e214cc37c91b9147a365c52385c10876102422c882f105a2e746058293001a28c26cbca231c0228c473f8c9f993e2c1a6caca7d246102ce2e084130836009c66b84e10e062f4c34b8be10f7a51dc39a81cf11ba21148348541016612ac756423ba26a19b411d4cfd8a7a3a0c6e08dc3108e33f44fd4d8f894e004a6bec84b1b8135e6436886b10962d6489091c7224535ce5158bf5144935b633584da9acf29040938a329aa7370451b483f8d2e3e2a251ccad0b66052c251883e9a9b37ac3924d478b4a004269fca05140629b48808d23186134de4f38d51135134be6a88a549a4f45bc4ee4d2181be021268ece5301093466962944492eb25d45224d0d981e212c5368657281133ce5098a050c4a0462676c2f506c6459404581a9046e47123b7c5310de214b431e88cd0c021dba66fc6a307861cda667c5c71e5d1aae924808b05c50b466b98a5684eb004411882750d560b4262ac52918aa1492664c6070c0a0834212806e998f501c9b347b78c7e1eda660c5d50d4e24844cc4c118baa023c3548cce974f22743634b95947a15f45124b918c6650a49c74b89a4e618ec5b4893096ef3a0c39a4b69835a36ba3dbc5cd23e1022636d82f705f24d3a043c4e70f6d02160428089010e004237dc5310df52cde5b484770b3215540b986a90baa38bc14c89152b212cb60158a14961b288450a89af13ba271c37f8c15225e44fa57eca2b143a279c4dc8a530af206fc37f8d0c95c7473c3a74ac986c23c6a4bec8ab216525068ab8ae302591ede2c68c1122ad00160f780050f6e0c2c0b48ed692431e6c33248f18f922e541168a65158e06a41a08449251d23ae01588eb0cbe19748e6806d236923ae015867f0d0246d48e68664916315547fa93e2915f4814a7148ab8e6a0af439c487789ae55e2439cb6b17ee32a4714845c88b7173c33e87230c0a126422d486786ce273a0e8c3cb0021060617f8389061606048ef9452838740e44e4418183a2281a0adc15b03860602432c73d0e721c0c34b8a2a90bf0d8c19142a3936a31fc520425789ae3c32111c13f146d04ee6908a18824f) (ReplayFast.packedGroup 6 0x28742c68df11d3d153631e813f08021d4c6808018896f14cc8d2449585fe100452a8495141a080c9c844ad8a6600642b08b7f01ca535224ac41907ae325450e413f880204fc8e18a5306d2467451b8ebb141a10641eb8a1d14aa257c48f92d1192a211c592884b162e21ac4688da91faa27ea09fc369233a28dc1eb8a1d092a04fc51591bf003112567e29599080312b43338401092a294c39283d7094e28dc0158a2b143a3aec732813f1bb112b62008fc507ae129c51b89d1005628ac50e8ebb11de28343cf813f0832213452f89e6894f18f47684495805628ac37f840107ae28741b48ebb141a467451b8d53027e212c91589e688e728345158a53132e247c59284ad0cad10060158a2b0ea2294c1eb8a1d0af227ec2008533141a2db446888d51096303c69c88711929100620091a5146d10060158a2b0ea2294c37f89fb0802305446887f511d211cc4e8440187ae28744f3836f1e0a088a1bac37506150c5618a801887af0da4298891114ce112c1eb81ad08021b6c69e43d78ae20f5a200c53114ce112c48881ad1a7a2b1c17d82fd17110f5e93985231bd90f4e0d693c0865714c48dc8043005e007c59b80dd002108564ac821485f3007c324419d81ce067210cc1bd0b75007e00f802b00324c2c76980a10e1e234c6b78a4f26164d4c9c242158ea63c52050c0191499007e00c802b0c82028400f81d784060a74024852d0c82075a080c64106ce0402101c53308e500be2988107005d007e00f83710086190401580191da61d4c37d8a4d146a2924a508a0a840319041b3865b0092040683c81011841075e1b3822d20f2308470281018536085200fc01f01bf006401587f6817f1904050c753190d007e0218641190e006401587528033007c00c8a97014202fc06f83ab0202081c1b692d906520be4925416d87561bc43758d8e8203007c05f802b01420f5a05fc0190aca159c54b801f008600ac31e85cd0d12181410186dd017e501c9c783fb180d02fe01580bf07f655449c740bf8e32021405f855c81bf028400f80df00560f4a06fc9f90142007c9d580b5936e282c30889e48143007c0158ed3016a293c60f93c30432286a01fc5cd24f5006600c801f008600ac32d803f0142392480b86dd0c8208b40428a7d26d21004458403f8032007c02180a10dba0bd401f40a186d200ac36d898102020cfc1958340807f007c021865b0056405c06f803f0aaa501c458403f814200fa06fc01f0086196c80b80850dba006405a83690c7a4c9c53b80df0dd610aa06fc0f10d26155c0b69028816b0da402185311c520424533803101fa39240788621202d022675589d6803300ac00f804301be075c1008019011202d21ebca49149e282c51a89b7139e02ee20c8bfa816b005c1b183d7016a02ec3208ab516410f5e0158b6f15b60cae8be875e8403037c00f8043005608042ad8ff5017e02ec1958d8319124b9a195c53725ce0a761b39102840300ac00f80df0032010c05092db08fa12ec9738641045a18e2050c4950141075e06f801f0086173480b40df803e010c06f8201053a006c4c0863d0dba075c566429d8c7a26040428ff50aaa331ca0384490b51080606f82011bd63634394420181be007c021842d04020cac042420181be007c021842d257103ae25b855481bf00ac00f804301d600fc23680850bb2037c3948dd901121b72075c02b003e010c32092e701be007c021802b290211b404280892571037e00f80430056125401f86410c7a1a3c6f582a50e4e1bb4253802b25cd00fe01f854d04021c6203bc4491c9d00fe25f86b725b6022c01f9492803f00ac76985610e56007c700914d1b8a14cc37593d107ae1ca40758b630d1203a406f80770aee396ca2e8a990ff2293a075c561003e37149e883d70e52125470085330cb23fb414e80ea8cb3007c700872b0dd615841eb86ef229a00ac9c18e4d17223f3a1ebc01f1c0214cc2b08dc527a21cac375914d00561c740ee860d07ae4e0ca40831908da021495c945e87af15849e88fed01d6376414ed0c52a1107760bd82a1063e0eba00fc72b0ac219649558b7f1b7614cc37586ef003e01241eb842503ba1cec38e8f9102e20ebc63d82a1053a080c36d826722c91cee2b092ab08461ca44c68b630dba0544800873a87af15849558fc11fea15541eb85610cb22dfc7e085550e5636ec7fa85a9005612a49558533003e1bbc3758ef1280d07762b08423084a17347608c7b0dba07740a8873a81d703ac84c95569da73b4c01593249f9f29245278a1b147e307c9a985831eb7413473e4b91810a175c0158dc51eb62e427e2c371085d399e7338a4c9f673d1c4e74fa994921bcc1bb8648886b0d2453d839f086a23427d1d197182930d661a84f71d7226ca7d0d30f137d3e0e7c194e113513e0e1a5835513813de64d489bf0eca26aa7abd0091dee269a413c8270855397e43688d11bc634264b49430805b277c69b89eb005a34248914e31937a30d45084de394a635444de48778dfe21da26ec9e71382184c4d443fd8d5a1abc008425f8856209c788403b89ae0b7c7a3889b0faa36ac01d406391e6173c33e83150c7a097c021943f06ee1d4437583fd0cfa173c4c8806320da19721fec5250a5206ac72f85ad097a197212fc3150c7a14b43ff83fd229a212471e825e87fb18f42118893017a)))) (q (q (q (ReplayFast.packedGroup 6 0x212c69c8775284630dc88089b088eb06fc4de432f9b3619f401782e70ada50fc7b285cf0dba400c1d882fd010a0cbc79186ed01e2114e077815b01160f2c0878ebe865f17f41fd86f9065e14a2173cf650b9e0b9c36e852d05f60bf471e84231ea50b9e35b943f0d02173c36e900305fa02142118f230dd60b9c356865308a62652173c2e70e9211d494546b79eca173c36e90031c7a0bf46e646a991a21f54654469394a6291451789d5161e26f22cac969094750ac38a4495961a2872239cd5f1a390fe62968f150bfa38f2164c57d144d0aae2be89c884eb15f44d841a39cfe4b2a017d43f005d027e52d9597179900be34085cf005e11cc030d01720060212017c67d013e00bc0308a5713fa27a45078e3513750186015867d03464bd42e786670cfa00ac01780610c7a068c07682ab13de27644d5870f01a22344425827509f90aae01581a3009509d632d8f24834719f40158061005e173c340863d0346037411581510a6e1b742ce8fd9251d05463a98aee805f054404f802b25260544030867d0d02173c31e802f03464f0411582c927b6515c13a84792951068e23b86a912424da2017c12d005600bc9a192f5269203b42c19373014634d20a8c09f00c200ac33e80ed0d02199c0d182ab14b6295c5088f9901ba0fe40a8822a87f311dc60842ab8cfa00ac15583f914b10aae33e802b05560fe450742ab8cce19f401580ed0e1e235469c88cb15f6234c6b788d1109614f47b2815d092a29444b1899b13fa135c66e87950b12161c251869f07861b1c155941a894729cc5c283bd029a3f8224ac67d00560fe63a98fc4834700ac4f389ed13d627a4195854f1c421db204fc02b0cfa018407686810cfe173c04f8a5b14224bd48b38a6517aa451426183f92b2605465328431045a0d944788a2115020edc70d409f805619f433380ed14e1024e9b486aa80c300ac33e801d0cce018452281a316e9018603080ed0cce50ac7ce406194b61b844598b172871007601586810b9e0184528809308e6400480b801c80c300ac33e8f6500c2027c0218a5914861a5c168409f8056158c299852f14ae29645218651143d01860a8802b0cfa1a04333804300c2283c52b8a5913fa290c94989e913761a5c06883951a2a33c404f8577076e0d1c7ec84478ae212bc0424151805619f43408f650cce48142398151092a111c296929b2039111e0158447148a291c0d192d3262e1f42223c02b088e4d0c5008a5b144627b44d28d4511a1111e01580ed0b2901ee34b92d700f505463408473005619f47b2808f0946113c2238e5b02a1196652d92d7148a565c03dca2100f651220a8c68108e63d9490281508c03280432889f0888f14b422392b28b2b1a5c6c487350aee05462ab815120020212251c667092b295c52c89fd14861a5c83e40ed81da39544ff447388f2108c457438589be1652111c50f0af20e1496841df8baa0a6466041418db60d040ef9164825b088c50681410a62287409680431456290421d800d10aa2c9464a8415081615e465b8a37181e237c4368845181a125452a84a324d6283450e8a2b0876003442a8b25192a10542058579196e28dc607886d10b22adc606895f123e11cc2d984cb0c023b4c7fc83768c03211427090690a823b1c0548eac89471d4423944958af2138438190690a823dac74280a9094505060968223008628ac5068a41092a29542be8141219633f451b414186d2125452a812d0446010c515857d141a290472480f1143a10ec8d88c0d181e030c43690c70281125624a8223025a1d446b188e71f5112561118601143a04b45208043145612545834601825a088c0218a2b141a294c2c684e1148203c48658a371aa6170420c884b18e223440f39123182a0e1c63589e681e304241b48e49206a30b4078456381ca158c284458d94a61bfc8e18385805628aa111c53304460e1453089e6870b088c75d83690a6604b42c68a1d021224445338e3d0982113c1c28743217e39246814385844614cc2c68a1d1c7a3aec48883690df242fc3a98d03070a39222c6c58d025a088c2998ebb14aa29043a98e011456139c3818c13077a27ea2c6cebb025a290401587511456294c37f8692844714cc1b486f9025a29041f88a1d044618049e28a2b0cb2294c37f868f0b191a4e60a8e13160d1a3e073936e8cb304b429983690df2088c9e28a2b14820fc450e8ebb0ea22c1c60788df1d3d088e09683f1143a14cc1b486f91d76290451b8649044617043a8818d25a229544f38659145612b438e80828cb3139c39089fa844704b429983690df219241f88a1d1482294c111802b1456063437f858d960e2cfc4f34223825a14cc1b486f914aa294c1f8822314390fc6084889284470fc42bb858d04450fc61f889fa8c4314cc37c454d9f8215322aec08312ca43022a6c9652182197224ac47310a910062a2854102c20fb4544422380be28aa09fc7270ad6388a096c3d708024b440968847162e201c52a412d892a04fc20083d725a21534375855d146e1d4c1118a0d13ce04fc2008a5507ae28744fd8d010e0a0ef474280191502237c5158d77181e03d4096455d87ae12541118a0d1d2e28722a6c3d7092a088c50689e706de28747828e97146d088e4f3836f07ae2874299916d1e0a088c515449588020f5c24a8a37096e15345068a2b14aa) (ReplayFast.packedGroup 6 0xd5c95688bb117a22fc10b821b1ade2e643ba95150d923bd433684cf01e61fdc1db83cf07520cf41a2816906c203d408f89aa8fa327ec11c89f510f63b6c4ff875113fa357445d82e19ade403a0b3c02b13e61cb44fd89f50b82240c4bd89430d321a6c3e889fd1aba22f445f8d390eea1fdc0b3839d192620cc35d878b0afe52220b3c9fb0d321a6c3e889f50b8227644a1897b13f61cb44fe8d5d117e1dd43fb88bd1a7222d45ac83570d2a0b7c01589f3120601041708c830cd619b435d83a902ce44347a085b885c30bd44a1897b0e5a357445f87750fee0e1c45e8d3903ce0c841b089ab249a06fc17047f786ae0b7c78e83e70312202a3e8c9f9047200ac30789f50ea227fc4b4843529d6276203cd4eb0031001e48184e109f21bfc389816909ee1c3c245897b051e1dfc41c87b50a820fb427086ff0a8a1504003814b00f2119a3e5d479281d1e7e336839b03ee42723b6c69f28e51d962c48b2a8ebf162468745e98d9e1b4c36b8f4885b30b642f485e703de36d239dcf6519911cae042850c835706ac9314719946629144048a088de31d443a446b789ae294a200d4771d7908ee011840080b3016411d46138e1634aa078c3d701e109862e0826080f701ec52d403d805600f2252c5c1094916ae3968d1888cb160c232459581c24f4a1c0c349070109c60d3827083bf1a9c0ef42f985f20a022c8c70519bd15c617d8c1881c70bd407142fd85ea2b220acc6a719a1038617d8158810b0384042410d821a021206dc0db0109036606c8084817302e404240bd817a02120acc2fd010902960528084802f005c0ac4111802e04420d0c9cd136a3004520418785ea061c2d285a3126206820c3c2f5030e32fc0d0c33f0ae206846a5429586aa184a0c3c187021a4d746a54187830e0124047808d25be0bd42938ddd22ca082c190853b1bfe1bac708418785ea2b24084831707960f2493e91f51bba16ac11b8187010904d64dc89a71dee26aa04fc67d065e295c5228295005e28bc50884e114a6199c37088bb117a35bc69c809f0e32359436186952b2e2bcc2bb8134813f19f41978a57148a1b844598b17117635bc0178f6502ba199c04f832f0b2a19f43ab8d9a813f294c517899f12ce249c8e58a5b2b2e027c2c886b70d89105627084151ac90a5633e832f14ae1654529802f0cce0a5429789bd08ea1d5c1ac84d70dd222ec45988bd1ade2c5c69c8c690f961bc214ac595005e3d9433f867d0cce173c71e84230e761b7401e844f052a1caa39dca53148a565c6c486f08e571cac2d192468e5700bc33f85cf236a23ac0f086648e3313842438d648b2b0cbc33e802f0ada28bc51084e714ae1b844598c0b27910ec6047808b0b5224a2197c6670cfa3d940ae802f287e0cb40778a6d05ca0ec4395832f121e28bc5138a150b2a234446988d5109635bc69c871918bd0cbe37f832e8e57284437f8a0487630b941d887219412281450185791a7d0ec61728a6d076215b438788d111a623544258d6f1a7213e401187210e33521c2c285790b02253c38c4721942a260c4a5857f0af61c668d391a118cd15b6517857914410ec617283b10e1e0cba1d8c76d05cb04b457e40ef865a04ec321943f005e3d94340867d0cce173c077930882b717f44df40ef98721c644b4804906ce15b43a983b1005a50ac36e82e905fa03bc0ad808b07961694172874f04ce1a540f3837506961a4c43b89b08e3327ac5178a11137a1bee8568b2510d6378a378cadd12e90cb609d832d0d8f14b4865432d827632e4a1f802f0cfa199c57e86c7065a139c2bc910110da21ac6078b590b2a4f22196ca2f13620cb4376c1bf11b51b1e51089dd21ca26ba26eca2b1462289c3288a1487f3277c3b289f285cf1cd4742934c827719f47b282e70276068c017943f0ea63aec1fc84dd00964f7c3009390827719f4173943f25ea068c33e802f05ce472ca1f86670276277c7b9854f11962c5c62346b78782468209dc1a3005e199c09d8a0d1412281434b88768277068c33e802f05ce199c09d4693825a26e209dd1cb0e1e2344469884b1ade04ec06891210d2628aa09dd1cb0e1e235469c813b0bf91a4e7b08a268bfb09d4774413ba39604ec3a988ee8a43030c890413b825a235469c88cb162e14c487e8e7f0e6a0af409d80c918c5068e33e802f05ce472ca1f866714aa296c52389ed146217f450985210e1e2344425912101a226fc29881a28a4328c452d89ed148e29548e5870f11a223544258d390a4233748568577122226fa2fec67d005e3d9433386930bfa38f427986b714a91a4e279867d14aa00bc33386930df21ade6fd8aec8d27275c52a834706d2184c4df44dd8d26288224ad2a51405114e73c8524865f1bb452242e7865e19f401782e70ada50fc7b284951b3614c437790350762114a24ac32f05ce50fc017867d0cce14dc09684950d8e288224ac537025a125435b872d14fe15e470688d111a6303c6b78eab1df512565228a11053e28ba197c67d005e0b9ca1f8667065e1254096836909ba291450886ed945e0a7c51044dd825a1374363ca15138e3834329c2df0ca513760968e4909ba1ade4e489df05be433c329cdf318cd13762bc8e0d11a2303c6869143018603d409e449585ce0cbc33e802f287e199c24a8afd1efa1a4c7c184dd219e0e7c46888d511ae)) (q (ReplayFast.packedGroup 6 0x27d44f8863d07ae26ac6a8886b10de2d641708871138524a603c875113f21b0685b8f3283bf27ec38a89ef00f2297c500802b13e624a44fa8ea313f23704426884b17ee23443608041086227fc0ef89990de2298c25e8cbe9253297c500807914fa27c449484a700f218f452f8a0114fa27c449486f30e2a14da494c751125129f652f8a0100f218f401585bf13f61c541eb89ab1aa221b4437884b05c22f047ba89c294bf297c4fa80790c7a16fc53e857d14ed29f64fd8a5f13ea1c544f780790c7a16fc53089ff000e29de4fc89f314e300bc10d82550c0d298603c863d0e2a34044fc4a5f8bc216fc4fd871513de01e452f89c30c82528c0708a7d0862112420c86c113e22c9c64a4a5f8da627ec38a89ef00f2106426b84f7109a2c945fb886b1bd224044d583d713e125d625e8e90925327ec38a89ef13fe1d4c01589f30af2001a051c86b0b9a028a38ac9fb125225d44e180790e2a18f44d589a59aa22606170886e92eb01e438a85cd0c7a24a4049c22d0f920d9c02480928e2b24a4024897500f21c54080900313f125d638a8f2d138625d443a89fb125235444d549758fb624a44d58c0113f524a638a8079040614cc1b48ebb07ae3c144ec89f513f627c44e1807906920b7c49487511402135c2c192fd0b661754436886f0faa35bc203900f18ce085c34a866720a218ea494c9ff101610d2414c9010e6620a238ac079121a01e41b18535009226ac38a82f506462fbc15089290c8249648208c20925327ec26b8409138637a45fb886f1aa114d61b182030a66039c724813d827a14d468b810503811c5603c89290e2a2434286490386c60bd419e8adb0352465239dc36305ea08cc481471580f20d8c4fd84d70a5a27c417a850106462fbc1c3817f0542481454e89f313fe202c2bc85b310d62d6438a8edb13f218f42e6873a925301e4486850a92430d54654490d85ea196c36e85d70109240e19e8adb11e306a408848ad9cae0212030c061231a11e4a038ff50b5121ce26b91a120b61b2c34f878b1065217631e8d008f63398c36e42e186aa01142e68b6b10e63b14600407993f60b8402189f313de01e44fb829f13e21ec442e40f18a6203c242ec9ef13e613844d58d51052a21b44e1884b17823d4427c483183ce3002003ccdd10da21ac4258b59108a001a300c4230fed0b8617082f510610b8642e8e49138601e44ec834913f60b7c300852d05c200ac4f988ad13fe1d4475d90011092108c45748ada856448c46b8775115a12b41f342e190ba270c4fd82df13b20d244fb807914021a5c170900f13fe1d4c451942b1d761dd4456460193f6217403c89f713e223c4500860105c227fa478c43b005627cc0068c0f10da4402457c10d1125217603c864310621b6c07084230c0a0cbc4fc483180f21ffc4fc425799862fe4418811f8ba2021203cc9f713ea22bc03c802b13e6047c4fd885d0ea2095c4ff89ab11df1bb4020485d93f60d9c01589f30b82418437b89ab0a5a27c42738579160e34b442a885d0d2a27e45ac877500821d244ff83b7027e166c1c38e3913b123ae79488d091cf15e46538b06823f270c03c802b13e622bc4fb89fb0c92047c3798f150a6627c458789aa8b3704fc2cd914690f31024424483f9cb6375c728456386ce344203cca01115e27dc4fa85c113f64e844ff856313e600642b0883f13e22564296914d00f2504c2048f2d08f217ac2ca887908622b5c486483f93ee412c4fa456393ea27ec4fb93a113fe28042be87030d2e1cd446f8cd711c235bc4718d3913ee280434b8ef5120625ec4a185b70b6606fc0de81b7099e26ac8d085630d8a270c336947b1ced02ce2be84e1107e237c42580b309ed22be02189f313ea27ec45789ab13de236e20c84e11eda13da458c86b1aa122be4fd89ef13ea27dc8e989f10f6314c412b80f0895b06c46814257895a27cc1b889fb0f62158c3a88f7b1fa637fc4f889ef04ae27d23d8c4ad13fe202c3d888d110e11ec625689f313fe27dc43e884b181e22bc4fa8edb0f6227645458409160e37044f8929513dd22be3218c39114d21c6a188e411cd6549410586670b9e190c3034563940212b44f989f710e2237c607856311e6229e58389f08ac727dc50084ad13e621c446f8cd713f61a5c4fa856312b235f44f74563914e27da256c3710056010c2998d11010714cc2b18019095a15847008b7f282624540ee80831b423f022a9d16d00850b8600e89f313ee27ec34b887105c2238200ec6df003200742b0855310f703843ff48719d0615f417347b193ee17844ff8edb13f6202c53d88d110fa2a2c20488d51a72234c6b78c0f27421ec44f789f318d22c1c34a89f91aa227c44d58fa5229a38f42b9806d093a124c32e8ae30db6168c2d28d3c8bd307bc2f49090901727fc076802b12d11fe636789788fef038436e47d19d063b8c382872d264a1b7c3e88dc50fee24540bd8755027d1fde2b092ba8fa3158499286cd0dbe102437088b5173a4aec333802f25e111c625982b10f150f3e20c866d05ba1dec44c8c668437175403040eba902339423880ea83e7398c19341678cda07cc7c0411f805627d44fd823905be059c3e889d9023e27fc76d8969270237dc44d838710fa2e3c5c18d5d03ce31ac4fe411f93b20bd44fd82df04721cb4481897b12861c2c3a889fd1aba) (ReplayFast.packedGroup 6 0x298c2d185770032019c984864104be4b1c17c921f0cce044410b8253244611fc255842d122e263c4ab8a27143226d427381bf054621ac4378875108a35bc5628c672342066607c8198885b28a42168a1a89572904515842d1439044617a8c89120604442ef8d4a85f328d434a8a630ea2371c2d1825f13ca1a540038a630ea2371c2d1857700320be47978a1885f328a450d939f11cd019e0ce86950de2001c53187511b8e168c1db857700320be4255806713ca29242a589cf1452286c58789b68a97135c4da8f57037e49a440c4067800e18f451b89e11eae019c40c44ab94c61d446e385a306c62eac29b85f107da192217cc19d0d2a298c2bb929e84bf1d4400c85371756097a0cec2f9033a18f451a8a4d0c824c2c3078c1f149200ac527869f139e264c4ad8ed30e1e23545ac8d39095626dc66e875f105112ae7698a49055a282c0158a4f22da4bf217cc19d0c7a4c2c3208a49149a28d44e78a290ca6010209ec36f027906769a98a4d14920be43218477005628fc7248ed3139e28a414a89b7095627940ce8a0b053e30b450d44ab939e0b7c60a839f0692234c46b8d6f0eea0f9c0de81b717990676299836f0aa2067223bc64b148d0be6524864905f24b1c9858a4d1da611dc2a5864b146a28a44db83711c1a202462188d1141610246078fd3160e12ac50d454ba6a629349858477258e3b4c5238a33144e26d41b887191c1a3f4c46a8c431a7210248808a190957446c2b8810913121d0c06d4477946a23bc514442d89ce2be2066c0cd06c6279a20ec11f0be6142a1f6c90d1f91084e0158a550d2627ec10992d11a91084e1f68561240a084c10d90030a5a04342ca8cff159d084e529802b14aa394c23c949105ea1a541098d150aee4b448ee8ace87db400c1f68e530bb6463423c842d157e3fd49e892b30b510fb607086dd07da19549e8850d23e610a21f6c27501c2400c0158a55025a453428693d1010a4ff423b93911e3216a41b390b084eb086c801802b1f8210a49d788af00da397472d943282b7565c52241198c7a152a02dc05b02b6046443688c882b7016c46a8d391191046602d8a2b1392135c29889b1008a36ac23084090faa1c2c2968d7323961c3c3338a290b9e20c4305405b8e16472c296853100b626fc13a89b9135a3374436886b10962d64890871301860e1c42f8f7880b714b438591cb00b629544e88a0d0afa011408c884b0faa448460880c306c6217c5f7838703ce448c46588d5162e34e439c85b7076e04743d491c4823321b446888df0e261c3c147897c80b714b4298815b0e16472c287805b0232058e4368d2e8233275c2968a1310961f54856912113da030c17a836310620c9202dc4d70afa0464436886b10d2212c6d58b59108a2c5c389870f00820a3c337805b09da3c2c2708735083a1a5c34e8821104a3fa202dc387004e15142a0816307da016c4bf882280b7135c85691210186217c4bb89c100b60114420845f0956119a54ac0c307ed056e0ad89ad0c4a271454a8cf282b71c2c8e584e109ee211c4268b2510962c5c5fb886b11a2056c389870f051e25f44eb901514a925f63af857d19ba257c48f897c919314c40ad88c79aa228aa2c6d3270436112446443f7870e217a100cf3d0401090e1b38753085d0336349800705d62eec50681bf073e0bfc385858d132e247c096834714562bf48918fc306ce234446a88d701222b7c1dc89d10a5a36ac69c877503e2030c06688c70a16090c2048d4f08ba0fdc2689084968b1cfc1068b730a160c8c2118e628e7f0c9439f832890bf0bd442f473f8db62d1473145a58b4a141654e83ab0a0916962d28b6301d20eb42868603084607ca2d2c73f0b4a2dec08fc5d3023d1cfe28685a5884a5202282c56b153a2d8c1068131064e1b6c73184c98846182a098ca9d041a15ac5b185050c1604c408f41158af204548a1424f8af613242d941398a622bbc78285cd0a4e16942d1873f1afe32941278231017204e2608ca2b0d2642b44f34bfb8e16399c4e7838106920e7c514912311ae1dd4a1b818911a635bc0de8bcd939e0b7c7d98c670d321a6c337867125f52f0605c86dc96471a6c5914353859e0d4a1bbc00b06ed2e4698489cc918327044e489c51182269a1d3c6f10e961a541d348fd91fa001a5c4c64117a92dfe8e28c6b052e1e6a5bac22113c92d6e1e08e1c967f12648c242bb8c360aec30a4b2b878244e2593c36121712c86296836906c6212258cc52d0df22f9c1b48848961b04f40c68e488b47168c6a34b019b8228d2579cc81021a0cec2eb863a959b1b6c8744ac98dca22d4563cb591cd52ad64988638953316742cc80109513012c0034a7d8892038253bc597235104f607385330279298658c8b50847f16cc2db8489047d297e34c86bb1bce3eea055c0ab1f7d24a658086a1222d20d669d833c8e2b072c0fc45938dc22d6c70f42e18d422c220efc59307821ce203cc0d11f45001e03c82e107ae001c0ef820197e608020efc71513de001c4fa841903be280403c82e107ae3a9c4d5400780f2173431e8a6113fe29dc4fd81df14021c544f7857d000d0b860ef8a0113f61c544f7807913e2160c66e886d10d2212c6078b17192a3ef420c843113f227d4743885d0d2a20d44ff41df805627cc0ef89fb0e2a27bc03c892913fe202c00388090af2))) (q (q (ReplayFast.packedGroup 6 0x35bc5ce89a312d6219c2588dc51a5e338c4df852f1cfd12c626b840909fe116439186671516429c63482d70962046a433c5090a162d24214483194020e2452c84f30dca22d45d18c3d061a079c0658831147a293c420c67d15ce3f7c3918b71180d20c65008a590dca22d45d18f69187a2e7452a89a3125625ac3cf81ef08d22c9462c877a90531b6c1748ab2904b356c5618c009047036c28545238a4628022a5c01b0bba152a410c5cf22ea09543fb4809a8f61a8c1df908a8ff719a42a747b1972a1ea42be8add210e289a3d4c57d145519be2e78da10cfa231430283f19ba6198a098c04124022342075c55f2af21a544a440898cde27b45dc80eb14b60fc44df8a3d14aa19a404440eb8cde27b41f889bf0262275c52a8a4f1bbe28f43f78e7f01d6350c25940eb93ae295451e87ef0aee158404485550cce3f040754719949e295442e84b28cdf0bfc9a1408984be022223bcc0108ee1f62259c66f14250fc61f88a1302622954259866f9b3a291a259c3f1149e0da44eb84b314b621741f88a4f13ae04c451183690966296c2ea8a5509ae284c51e816f1e1a3254518884d10a235bc5fb87fb000e02247a38d6911d2199c34a843113da197c6408ff12a7e0bd459a8b7f12663e7c06c44b394aa135c509870b0ea6467451e816f0cd21deca17440f9e42372a1f8ce49027a2a220c5c0e7168904c672481310a62062c50982b987ae0fc468189111c7a42fa0c5c13109e603c20b3c8fb1e8904c609889d7137e0d540df8a13008a268c495896b14aa293c26b866f00c628f40b787ef1bd220bc41b8dab173a2c943d987db0eea226c0b38ef905b604940c58ca91802485c7a380a7057207ac259840e8cdf0b7c52d82950ee6291c3348a3d0ca718f44d2413193ae26fc022852d026214a484480f50aee06fc16d87ad22b5068e6018a548263275c4df8045086204c420481a3112603d422e88370f660b6a291cd2913d90b6e0df83550245068e09883fb034504c60988449034703845518a4e826314b44df8849026253ac52741318a5a2c8417a89d71632453471e850b086201144d1892b12d61074098923914aa293c6748a5b00de135c0d18a3108fe117c3058bf71b560814437889b19da459466e85bd05b6148c2bf857b03761e0499d82a914e518e67e58dca8c6b0a5c330454b8cbe198c25f847a8a3b1a540ce8acb0c650b0e1b68e3a81fb03f461082c30bf5097e23b88a080cf097c03386950cde0cc4526429b98fe26ba051cc7f136101de337825f00ce1a54198806704be01dc14d819d14fe19bc01580a3149112ae14e8b89045a03f429b86db025e3222051ced3141628a45268a1b1b66028c880429b80ce19bc216829b136d0cc653186f10ea20f240d686f500220cc4260863885371a54033825f085a012407e89cf1492135c12f80670d2a0b7c0228355053611dc4508819116e40b498583b70de10a6e2e68e870c6a10c410b865281fb41e45c4822d06ce308436d833d0536410205bc085064501de12f8a49033a019c34a84ab00ee03f405b851d11e626fc4d289d6816f097c255807700ce03f4024919d16ae29243a9802b0a9628bc4de8a111bc6138443689a51096275471880b70059152e03384ab01fa152a06fcd391aa226da03bced300ce12ac5ab80770dea19bc3a88a490b7e282c51a8809149901de25580670df2019c29884ab16ae3b4c37a807701be19bc3a8930b0caa3d3a03bc25f00ce1a5403b87b08cdf06745274655964a212c43588d10e1e378a2f9c52d1b762cfc285451d8be61d4453186f11dd62f1428e8ab48ca7117c325caf1195112ae12f83d7095517ce3a886f2895729240ce8a4f0d2a3b4c4db836313ca12ac52686f10be60edc8048006895712ac4db45f3936e29242a8c81908ef34e46a8425f833a1a5423b8551149a1d44531825f0b2b371c2d1425f943629240ce8477147e097c0158a29136e154452680670ea21bd4587886684bf28fc0ce8a4908ee15440338a4d0ea21bcc01585310a66097a2a8ca3f033a292423b802b00ce152c2168a0b1da615445248067033a11dc2a5842d00562fec4f2884f04bd154612f82ad0a6246e451a454b949226dc6a88ac710d512ae4f28c150696235446b8d390eea1a541cf81bf24da0f9c1db86bf17d21d3a132d01100290676524872d00ce067413284ab141614cc68344ab8a9612ac50d454b84ca0f5c9a944ab833a29349a980671da6135c15689010147028c51a426584ca26da16dc2db0ce2319a132c19d0e5a019c3a98b7504ca273c0ce8a4d26a63b4c21a913f146a205440b85cd0faa36ac6b78c1f1b5d0996396819d0ea6019c11c88670de906769a980670d2a06742558367171208b43e480490db617641318265067a040410390408957019c00c819d145215f44e789b726a64a7c51a898125e50676033819d085b0da4310419d803228a49a986951416067450d8c1f22023c344368a35181e3a1c2188e18833b4d4c1eb80191452282c27093531da626dc9cf857d0b6e306c434887513ca2c5c3ba93ab27862fcc90b89ce80cf06740038067003228a42be82f9983e2c4a033c695149e06743a88a630032371c2d18067025a3aec5148a1b05f218f426b8a351e1a282a17cc19d003228fc12fca0b1452044614f8a1a80cf1a540ce87511dd6371c00884a1000e) (ReplayFast.packedGroup 6 0x36845cb8e9282c719f46d0866f118a2a3c43d414f8baa058c1a4814e82c707fc4cd89970132025c0b1897b03560f946fc83bd070e085433b41ab81ba175404c8095102a205c3ea8d6f0355085604c809b042a199c365889b0faa34947c6421592f6025c04d87250ea200742be83bd0b722044a4241638bc208e40b141ff932e03742ea8099012a0d5c37188bb1ade2dac0d5d02f168e092a06ec5d501ba053e6a5897681bb0d24027805100e201cc03a804d01ba494c11c814f02c725dc55e87d3174623a44bd414f82c6266c4cb804f00a201c40398075009a03749298099012a026c0a7821704961f645b587d515d634e440b889b20d610644bf81ab20ca267a0d5c099012e166c3a883e5205e2a7c399801c829f265c2ea8095013606ac3ec87d515d6226c22f8431029d06ae0b1899b1f1a079c04c8095012e026c17a8c6b238a0d8c56d8387076e06a4044843108be20dc3ba83dc82c7013c028807100e601d402680dd24a608e437188bb16d62af47c681e705ea06ac0b1832683570e1c3718b8d1bf105be2ea84490c7614940d5852882c7058c0618095012e1b9c45a88bd173a2c945cc812512de039c5d2897e82c71794228414f96f240ba06ec63d01ba265c4cd85d50132025404d86e7117635bc5b58bf71f1a11840f384090d1a182a06ec63d06ae266a044c5d50c76498c1a040619456386450e405d803a12c201fc5cf029d0076044801d053a01845278a55003a022452380dd1446017451e8643065a173c303860503fe08242048423084a01bc6b58d2117ee1424437803f0c19017606e8a4700c2007404482390bc217040b1816f00ba38047e0941282df288c21d8a5509ae25ac4d18a311e0639fc1ca8b07193a06dc0df88590d361a64784416394aa03745118a5b0cd237ec52a8a5b0cd2291c2e080dd1446018400e805d0a0e10242f3888115d635aa06eca4700c2293c52a801d011208544ac864314b628f433485c101ba0174283855d05261a5481f40dd94aa022403082150c8628f44ac8a5b0cd200748e5877110d635444458d1080c3295400e80890472284c2358a3100c2146c06e8a47237228f40b784d71b8230ac1e78d6c81bb02240308371003a440a030c9bf00c20074912808880c3018404486430fce058a030ca13003a02244f6915f0586010c0b7851b09ee2c944358d2e803b02241b3801d0112293c06e80610a66190402485fa818b190c12b401d948e01842798aed01120d9c52a8a01003a296c3a98e03261228f200ec0610a6626fc13a89ed0a5a13cc5768a47037e0e5402e8a01003a28f406281a38aee4cc478c40c58b820e2452a834b037e10ec49589a3034621b443a887d0fea36ac6078cd7209a1dd489a8c41018a134c77786990fda100213ac0610a6626fc0df8a4709e62bb42968275072b28c473f8b071a46068a13ac061072a293c2cd86eb00ba2e5c72b82f51ca6021442f850d0e3a09d21cac0610a6626fc0df8a4709e62bb44738a3100ba293c3a982f50442400c72986dd010a5344286406180c21f04436886b10962d642598537072a0224479816f14aa284c24b84f70086146a259c061096627b2030c6370a62157c43688d100c2296c0768c1480c3288c0448d9714aa293c32084d70baa3fbc518805d00c1157e04487e70abe1c6452d46379426022429b863710da21ac3f38b5911e643ba3e0c9ed0c6e12ce17a80890a62293c52a87c1096518de69789be8c1b4404518455f8e161d4c98445238b82285a27fc963124629d21e9d40707a50fc613483f088a31b8c45d8bf720d50c9617a83171f723c6a075c6e1116a2c943ca8d6522b2434202ec02b011200fc51e8a55003e017432080430ac2296c33484d7064a1b6c07080ed08f203aa192c02b14aa00fc51e808900ba1904021856114b619a42af801f09e6291c7298429064a142c576843b21be15dc02f4325805602241b3805d0c82010c2b085011a210c4610382f5064a0a06729808480bb00fc0158089003e01740158089007e010c23585d5228a08b43fb863726c611247378f9f1c3614da02ec02b01120d9c2b08dbe807f00ac02e8a5b050200fc04490cb149e173c01790a50c0a13fc188403f805600fc02e8a590dca22d45ac8395a96e296a140c02b05010176015805d05030a04659863f2685017654b856700560174106820926850a0601582810112190c140405d91f62d8c306403f807e00ac450403f805600fc4f6805d08a245d41048a97240a296c188834d14b10c460158a1322ea08240ff81e713da010c5438409000e3b5c1ca852311a2212c3fa92c3062238a44df44518056114202ec08913ae0d4452c403f868e00fc02e820d152e240202ed2a1065201748ba403f868e00ac4868a590112190c37a82c30a02010c01f8752921b00ac36f84b092070d644df4901868e240402e91ed254245d2480c3471b7923ee47d85611ae923ee8028a97005649ec73093429193133c2bd85b281ef3adc07b840087270e4c15a48a1805e293a258d4bd0eaa296425888c90bc22284509816f149e39648df8a3091431d5445084b091df141454848c9947a002c52748a18b36293a418c57f179d0bc62e282f10f2512c63aa89ed14b24fec76b88311426280452a86e5116a2e8c5278c1d147a04fc6ec8389061a030c45f87750fda22f469c88bb17ee)) (q (ReplayFast.packedGroup 6 0x1da6019804d20b51d9e02680331d2919e602686788ec7013481d4761806601348d04647809a00cc323475d809a00cc5f64399809a00cc1cc475b806601347644759806625421d4c04d07511d0e0198f308e33013401990da8dfb00cc82b44698066013423446a98066013483a468d809a268233fc04d1e6919de0268bc88c6f013466d460d809a42122d7c0331f2915c60198f3a8abf00cc0268eb08abb01340198f1e8a3700cc73b451580661d9a004c033001112ce0198762896300cc3ae44978066013476c446b80661d82228c0330eb51006019804d14e50f76019804d0f1d0e5602680330f150b1e019804d0f0901f6019804d00f90ae6026876884eb01343c34257809a1e0a124c04d0f01053e026877e824300cc3ac40ef8876303204cc34111e20cf2038c071101501d67318074812b48cc037407581b20c8a01cc01b23ad00de2e8867f08de38b201ac1e70d1d00ce0a78033129600dc4b5895f006a00e42c18ede806f257c019894b006a00e4015894f09ce15e45818514806700dc4ab83d712be00dc4ab8033006a24dc74688370f660b6c100893a806f02544a5814f0132183c01b803900ea16fc2e0895b12a603bc090861d0d2a06ac4b5869712bd06ae3a48747260a168a03ac037006651dc44787db0242254c0d5807528ee04844a9888d15d6053c1b380951296053c04c8033007209220d5d4770242254c4468aeb012a252c0a78099006600e449f81ab06da09265aa8f97128d06ae0a7893f28ee04844a98887173a026404a894b0c1e0d8c12b8b5503ce2b4c4a34121911e1f6c04a894b029e026430780370066048449f8e71127606ac12481e704af33bc1b18b55119906ae04c80951296053c73883470dea1dbc37b4121911e22345cc81ab128e053c04c8095129600cc01a8b81261224dc49d80d1024106ae3ed814f013202544a5803700663c545aa8643068e257c654893a829f258c37088bb17ee3a344af40dd86ca15c204cc09912a6037449f82f50ffe256a07ec5d11a95026604c8963006e00e42d740dd8132258c307803700720d346ea86e312a622d445d8ab728ee18742df869512b61b745d180e112863ed41c4809f14d620a205fc42301c102664af80bf12d602644a980370d2e2f4c55b88e11ab6250a05fc09912a600dc01c802b0ea2253c4b3895f0082234466b8bda813713043a1844e813300dc01980991276026c49f80bf12d600ac3a8894f12ce257c37f83490d52305205fc09b013223f204dc0991276257c04d8295126d026e04c80951296392461640998c86026449f836d1986173c4ad4099812a252c04c896b0d8e251c47989670c8630e447c8936813302544a58643187224dc4798967006600d4015894f0dfe06fc04b893f182a0d2c47540978c8630e41b6820b018a061c9a34095806e00e44af8e8d105a2b5c605861b0da640f203ad2af127501ce25483cd059e0b1a038c9690e0e28ba028c5d50d4e2e22027c5a3252d0086026802100662a4a026c095009a260c13a8a9f10da36aca52404d829e266c06e897306ce053c4cd80dd12e6026403a807300e20144026804f012e2d5c4ac852d0c86267c6889253132e1cb433486770356319a04bc095029e266c06e897312fe010c4c38097290e262c43588f316b2267c5b6897a812f1064027805101ba026c26d8dc0812b0ae406e8973012a267c37e80bf130603f44bb8097076e496207ec2b9012a267c6559486817f025406e8973029e266c14e899f05721cb40a7899b01ba25cc298852d12de25fc05f88f912ed025615c80dd12e6053c4cd809512ee25ec1de8705012e2fcc4c14097812e026c13a8e2b17a102560a7899b072a03744b980fd12fe440c4cb82b9012e026c04a834b12de14c412b898281fb03744b9814f13361904101804901f9025606e8973029e266c1ca86410572025c04d8095130609d426f85bb10da303c0af851301ea10c46ca409581ba25cc0a7899b012a01d4039807100a2025c026804f11e638a4929896f083203448358f4d02490e5606e8973029e0d9c4cd42b981ba25cc0a7899b0c82268c15c899f0ea2372215cc677029e266c4d186ff005603744b98097013616f44358b5910e107ce282850d084a108c7c881f28527047c28642758af2160c33b42578b0616ec4378d6f17ee40bc34a80dd12e6025404d86971326263c11685d50c7610c422f41298252038206ec0dd1336053e670948681bb01c4039804f00ea013402880dd189608e44cb814f12fe010c4c3829f052a260c078896e8497043c449414f932e01c4039804f00ea013402880dd1896053c33b86971c5e25ea0a7c07100e6013c03a804d00a2037462589970472053c0ff829512dd07fe724813c829f25dc0ff896f069e053a10ac533057107fe0388073009e01d4026805101ba312c0ff89830f4e52920ffc095013607fc809845e83ff025c04d8bf710de16ec2bb8988829f01c4039804f00ea013402880dd1896265c04a809712de2c3c4c1852d1092053c449883701ea2a6a0a7d06b10f2529206ec07500e601c4028804d009e4bec06e899f013201d4039807100a2013404d804f132e053c92986690d9622645ac952112f5053ea1f814e8357490c44c414f81ba267c4bb8099012e0e7c1a483e710263ed44bd40dd847203740a7898b02c7058c2ea867d0c0a) (ReplayFast.packedGroup 6 0x55651582bf145e00ec512866902aa0d6c513415582aa26c4320830518722852182c2bf145e13cc01d8a2517ea43c40288ed2857f05544d8803b144a08e45158419057e1d4400e8305144e38a49528e7f0fad0c1601d8a25079e135c20c890f0b82474c34b8a15230614c433584db0ece13dc6d586cf1ad2370c2188e06857f05544d88a2b007628947e28f7b144e474c50a4155857e277c1b88a2f000e28ac01d8a25121e0c140aa8751003a06fc20c84d71aa22ed44358869019e1dec58b866b0ee10c160038a2b144e0c1400e8697100a3542182c3050aee0dc4517875105f628a2182ca27060a21b479f4305807628942e082bf13be0db443e884b0609103e0288a2886e328ac01d8a25083219a43bd88b0857f034401d8a2519ee2c9443588c6849b10746a5403b8076277ca1f8a288267190c1b6820b0586028c024813317ba4a841948e6304de18241528421287e1a42049c4d71b5d00ee01d824d012600743a8807082c71a5462d403b812600741268751145e00ec50a813b1362058c502878d2179058e049801d027626c41268a2b0ea228bc29690cb1392154489f413b8a62432c724821501e100ee15f8a050076108c0b1803b08120934049801d14561d445178a271ad6444c417403b857e28141268093003a1d44517803b0c7a04645ec842d0cce079c4d88a79069623443fa8ad9000d00ee15f8a050a1e024c00e813b136200ec34a80770b9e0ec4196951080770934049801d1456135c3a88a2f073e37d43338a290b9e181401d8643139104ee1268093003a28ac3a88a2f1972272451485cf076204ec305800703aa3ed432f88990b410afe287824d012600743a88a2f05fe28ac487862f182a234446988d5109635bc69c90bd192a195c8ac8cad13621024061836909ae469c66e85bd0b0206c43b092b10dd60afc513902518ce19c43c542bf8b9a22a420741638b9a1fda051c20b0c860db41318267057e3fec635409381261cb43a9824c8127024c05186430416368451440a381263bb47418163142a2f444728775000e28ac4e49217136207fc0518e2e82c7024c0038a2b11e6272471780770146062c03140a3945601dc34b885d144d024e51589df012623cc4e480a31e8e228c3ba901f000d028e51580770d2e289c31e866e8127028c51385cd0c7a024c34a80771c4a19f428e40938146289c31e85cd0e5a058c04983712372080c5ea8a65045a1374261812f0d55137631e85cd17aa299411684c3068634049de40938c7a173404941638146289c31e872d1cfe28ac4e481631da6203a051c72d1cfe285451586970146225c4e440a394561a5c50a872d1cfe1374826886d014513765158697142a1cb473f8cb9140a135c8b78c0f1cf909363a4801d0dbe13745178a2b049a209450a86391d76129c73f8a6d1aaa289a31cc8252612254451385cd0c7a46741108638904b4c243a484dd145e28ac4e4801d1702018c4d8807712a60d8c8ce8b55119a001c0f3882492a72e044d88749003a277c4a98a270c7a3c540038eed0c2228124a9cb8112a326c49848a2b052a272226ed3090e92007426e805b17560fe226ec74912a20d8c8ce84dc92a34c243a483f900391d2651485cf129e289c19793091b36272450a82fb0aee1d2434a8a2b112f0b7c44b494f8b9e18f43a5c74b19991d263a489750cb91d2e1e98064874f1ffc514424d945a28ac76986cf1d0600746cd86c1142a289c1d38a051d7626c40df82fb0aee135c4a641c38712272412681c285f736643a382fb0e952536a638c30874f28ac5168ed306ee2894741801d0d82289c6cd8a151b321b346b883a70aee0bec3a34377983a0dda2d4c08f011616a24a5c17d075a0c8a4a4c3dd0f9a087a4a3cac51fce3ada07fc1bf06aa0b6c07f81248ab315dc2ac8e7e926f395c14042fb926e1ab40e8409985f602624a1c0e1021a45920c5c53306de062a49fc959205524ee34a86970de2007231ac635239d24de9fa83cc92570a8c44e8c68915f22bc2118b20915f2c8480088ae923301b4574490d8d4e39b2480c1fd271923ee17a8b2691f30dac94c48f1810a142238dc71b1b262452111c223143923ae297804e8bf7173464893db0bf522865d385ba826b001c1de900b0269223e2bb857d191e28b2446c4491329222e073836b04161cfa3e4c6950f9122060288a4c844f089c702487b8416457c1b68b290a061cfa0e8c3c903a121e611294da90e7173c716860a90e32d3c374483783ba182a419d4a713d920b655389b2902306dc3b0462d9a963bc43a7834506be18b411b480b8b9a45d23f3c5d10ba60362313c1090c4e47da26cc69b09b11f6e50f92bf0af200ac51647d9837a06dc0cac195029d1f2e18f831d04cd1f0625987ba8f670e744a647a793ba139c4ef43779dfa190c1bb478f9c1e2822291c523143113fe228814e81d70e540a7404d809a13fa019c033009a03aa07bc04d01ed1e2e026803314bd08fe019804d047d1e1e019804d16451e16019804d10e50b66026803305b111c6026803308e11e0e02680330f9508ee019804d047501660268058876701341d943bb80660eea3c0c04d1065001602680048eff01340198f8e850b00cc026828482370134019811a8ee3013401989188edf00cc02690d087ff00cc1ff40f3806603ca25ac033009a12d20bac04d02e9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c4ea802b007626944de884f144236e4a1f807680cf190c04e8c39137a019c508802b0076025c37d89ea813b00ac01d8067142213842b688812792303c436947080cf190c11383e30b9a2ca40288b3d023251ac5298067230e02721f1c02b00761b1c51084e70ada0f8a113c02b00761b1c51084e70ada108c11383e3a792303c43683e2844f1b1c2e6822687c700ac01d910114a5089e321822d1d81027604e84d70056314c0248475044e15b445082d31921089e2e6802b111a14b45e08b32813b00ac7cc822718a614b404e8b3285ef0bdc8cd42d58b620f9a017c02f044604c41f1869500760b5437f85511e8e37cc38943e3805e39fc111813105aa00ec37f862f0aee1d3c1db83811c4250fc0178e7f02620b5411182df00761bfc2bb8ecf0cd21c3c46988d71ade1dd464c88b70d2a1d3c1db85b10aa20f8a0fcc6490c4104c6017803b0af219bc01781311d9e190c01d86ff0c5e173c19790a50c0a38842048c1511a2212c30084948397173c1978606826319bc3048239005e00ec37f870b0b8204c41728e210cd229ec1cf88d111a6232c12d887d19ae35bc5458b83173646440f7857f07ba10043a181cb0c12252430d41cb8dfe0fac25882ef0f2504c63378609005e00ec0e581e70af204c450e41cb805e00ec2bc82ff0cde18242f08239005e00ec37f8e7f0e1615dc50e857f0af610bc334813111a6232c6b78afb09b20f743e38c6b271a0e1c0bd867103f2072c0e486910d2a21da348c74f000e1a2e1db837c8ce31c2c13d83b48cdf00bc73f80510c5d13fe06580d309fd00be0158ae1005d18262c28a1885ab16144e3402f8aee18bc337802f199a39fa017c66f0c5e161411180070c120b54015801d005e4b541de838f0e021bd41a391e703f626bc7e289c68cdf18bc2c2870b0b4239fc31c82f28b4318bc2bb82fa805f00bc08c85a1101518e601788208c5f161450d45a18b9e20842bb85a08c13199c16a8577044619a42c28a1b142e173c30386051042168673f87471c5a1ab476a45858b0615e400e802b00750b562bb85851cfe007411182d50cd24b5431e805e85ab088c00e85831cfe15dc003805f0c82271c16f921c81ff011416a842101fd1616003802b007615e42bb822309ae322c2d0866914363b3c4a785848b43478c8c9458585f6286a164c7a90d2e0b22227cecb1d0628021a8d1b5089e130c32e42738ad22a742b082730a9507fe1a881fe8ae70d949608340885f288450b8a1d05e6010459644218f4a0f720ffc1f51671070e2be85771d023f94502417d80761b8451641558f0e1fca01dca291456055407981ff145e1d4401d817d0b36277c00381c31f6d05f607981ff145e1d4421087270d1605f4217885f13bd10be0ff8a2f01e61d4421087250cce28ac0aa89c905be00ec51281f5069210bc1c48006884328ac0aa89c905be03cc0ff8a2f0ea200ec51283870842199c3418f9113be07d41a4842fa13e205444d8cfa8843055407981ff145e1d4401d8e651582056421080f303fe28bc3a88e6505fe37620ffc70b00e228ac01d8a2503fe0ab450241ff82aa272401d8a25145610d44ef81ff02aa272401d8a2514560b7c33489b1085e15461c78006885f46cc38841fb8cd20b7c89840f3803a3a0c0798a2a82cf1a7420040f382ce2814079815513920d541a489b103fe277a079c01d1dda001c0aa89c905be00ec512890f03f6289c34b88091ab623844728d6f0eea3264364866d01e507ee00e8eed000e05544e482df0076289421781fb13bd10be0b38a0502aa272429a89b10aa2485a1fcca950e25016e02d937c82cf0fe400e8167006228ac4d88155139200ec05d8a2482cf0fe44ef84f302aa272401d8a2502ce03c44d843f9803a0554514842f07f1147645b90a11eb910be01d8a25142a28ac8258d43144d1086a7589de8747352c4ef41018cb60402182d14d1b76224c2a6896527fd0afe023877d07b905560aa8a05074641844d884210c82289c515830513be00ec512930d142a412c00e8a2b1aa221d43ba886d19ae00ec5128d57057e1a5403b8a2f0de204fc1db8aa4884337241d1c155140a00ec5128a2b074628bc4ac8751142a007473f84211362080c8258a26884306fc20ec5b710d22c5c742800687471074513870b07451076515803b144a19a418289df02aa281486788d111a623545ac887d19ae35bc69c913515161024515803b144a19a4385890f18d2354420e8a290d2a26c47d28a15229a103c48c9591092619742ee85db104510762e094cf2282355c0db81bd04921e1a207c52d229a0dc671e8572860b0554502803b144a0db4182895916ae28bc51583711aa226c409e929501ce4cd412c84990ae605fc19443718cd221ac5ac8e40860b28ac50a830509ae0dc45178751000e007473f8b1286e328ac3858371144e0c141d1c40f0ea50dc60aa8a0509ae0c141b6803b144a243c2e0843b209600743a88a2f0cd2437c442858514521a543c383710df20e8c4d8813d01ce096419492a110c62a0a1d1c669037e1dcca6782dd173a2d648a090f3074609221b8c03b144a0c140aa8a05209600743a88a2f0cd20db429986eb136201240df8773299e0b4c5ce8d3104cd0c160aa8a0506da2d542178a15144e0afc517859b14510afe01d8a251456412c00e843b0b8219a486f8c8d1509) (ReplayFast.packedGroup 6 0xb627982f5005a397c4258c3481fb016c07786ef012201243758d9100f200ac01d86ff09c213cc38580fd07920f2ca92924911a2235419d884b1a7249f461a84f91a6e030c1e880c081fb03bc377805b00f200ac01d86ff067e0cf4087851f045200449238e47263a01dc22b40ef80f2016c6cd8e47012200ac01d86ff0e1601dc32a8d53263a334c469409780b600ac01d86ff09c213cc61a884b11a21c3a048c05b0a6204241b484f3170203c4533809b122101e609d805b09e602441a38079012e03ba03cc09100b600ac01d86ff09c21c2c7c18643005a397c03c884b136e13dc197848e8123024402d84f3012e0d8c077d2df01fa250a048c50f00b600ac27980071a12234446a884b1a7203bc3218d3701223d3c0f381ca81df016c0158007007613cc460942b09c2342446888d511ae212c3d68d390eea03bc3b584f7234e20c42bd840b01fe26a4048879522b21dfa077c6ff01de3e6c68540ef85d61bfc2709119073e306c7d188d111960dd44d380cb109620740f881e9234e08ec27b409d87ae080202dc05b005e03bc099811d00b600bc04e80ef003a1c2c07687351ee63054279804311a223544258d3919ba3042099c4f3008604cc01d411d91ba2d64279805b01de010c536809d0e1603b400393870096173c321919881df007404e88fd0e16090a04ec09d00b6007438580ed01de237c46e884b16b2153c3898667070e217c63580c309f2195c9728255043503be02d870b013a0bd4017801d01da1cd4551819c813b0d8c02d802f003a1c2c27980ed008600ec04e822721fa06ec1db891f148204b434989d1143a4b248e288e701de23340228719042e04740f38b4a844f13cc021802f0e1603b446f88dd1a1a2d641fc41bba1fa1cd41db869716de286407a843319b90276279805b008629b400e836305fe00bc38580ed0376190c04e8cc2837713cc021803b00b600bc099c70b05e604646b38cb72425016e00e870b09e603b411382f506c608c4021803b0afa016c00381330232359c44f88651af20f0c1e28dc30b6e3c9c1ca891f0d2628dc0dd814f0cea0d6a02dc0430e16016a118c2271a86001c03b943d0039089e544801d0e1603b4113854f0e260a3c1188201003a13cc021803b0afa138438580ed0496247c52086931822211c592884b162e21ac33f889f11561d7c1ca424b99ba21b44258dc31e9508c638584f301da00741eb812d0a620cac3fd91b9172a370c5194227803a13cc46a8d39044e0f5c0968531065646e43d88cdc844f235469c88d1109600742798201008600ec49c8c1083bf02a40b0814a8233237c471884b1a7233746a940f3829a2e14200409d8e1616fc2e785ab195e279203fc9e71352276c46d89e080f726b44d98f071dc9013e027807b023228ec04e807f01e5074e0ef88ab0801063e17a938d18d605eca59815ba2c631ca09ccdc11421027603d804f0272027454441398486010a04ec2f500f60274021407f94a6284403f815a80f701ec0c7852d053a063c529811913aa14b409c89bd1476013c3a9847717564ea20c7c07b031e2754320804f1a65063e02792d714a604e408c92cd147501ee5228119009e01ec296818f0c92341a0c7c52d0ac505464888a670aee10c46c341399d76013c3a94119827211d4027811925ae107452d4139809e04e43a98ed080f701ec52941398232013c31e865914a50466529813902a23cf408c4151809e03b452d8a4500862b746e14119809e046429881508233294c4ea86b7137a01140e98d6f17ee2e4c230843108123a1c08c8695031d074e437804f14a6056c2e6863d14e229320adcadd19b904e62968a53009e296c3a986f315de190c0ad89d51c5e27fa083cbf922c902765518a4c80cf074c11b4051808a0b6a027c051009e1adc015803b08ea019c51084e70139019e015804f00ce04e4028860f14a626f435b810301b6097c36140db8a5a00ac333930b01b61ab435780110b46092c844914d1092264484689191cae475a06dd30b0cce00ac18280db0a5a041a09cca111bc62ff465d410380ee1a54015852d060a2464ac88103020f126424988490a16197472b85db0109040e03b86950056036e20791850a9902762b6894d144101465228a4d009e26f4028886f1bc5014602889d5008a294c35b8b6b17ee117c2188999042e2482027ca53005600ec493804f148a027450884e101b6040c51d8cbb18560f3c592866b10d61e2a06dc04f148a294c015803b013a284414f8a2109c21adc09d8a3b197629bc61583cf109a19ac6b78f4709b50276526804f013a040c08385f30bb6177406d4107820e153412583fc820f00ac207914d00da124cac8865d26da1ab42d18011020e2b3a081c13b013b294c0278a45005600ec5588a20809f294c35b809d0406013c29989d51c9228ec09e89eb149a1754353854d020622dc33381590a0e00ac24983708207226c3fa88e913fd027604e888113a90276508802b14a61adc01d809d22020f5c510409d80761384436886f109635bc27b8cbb116e1024333811880cf294c03389d5137a194c52982951489013e03389d514a61adc04e89eb0c7a17340278dcb042e3c8420484b7137a01141a7864b1bd1013e04e89eb0c7a17340338e490a5a13c462a84310892001c1c48b670272013c08182310d6635fa04eca530c7a)) (q (ReplayFast.packedGroup 6 0x35601d8a2d01aa26c466288bd1a72231a0b0c6d30bc60c2206ac161140a00ec51680d50dc222d45ce83d122fe289a06ac3db0516058450280d5007628b437088b5117e1dd4147840b14da139436b880107aa277c487841107c236943ec837f13e510461db82fc88170a3c0b0803b145a281437088bf0eea22cc60588bb156e22d459280d507aa277c518885b05d2065e01d8a2d1d5e243c1e88361144e065c50a831705fa085c1db81d1255a0f841ef8da5094206dc0de82b101d5065e1e88a27007628b4757890f15ca065c20583b7067e0cf407a82171ee2058c956440b87be3694884814f072a44a415892ac832f06dc0cb83e0851f058401d8a2d140a1b8445d8ab7116a2c941ea89df14620d5c4e483d1144e17045548a6d062e042410b822923ea29a429540d5807628b40b08a0507aa277c1c380d506ae27241e88c57144e079c2e088d881ab0584502803b145a1b9445a8b25173a0a3c06a8eaf0da630cc1edc66b14550a3e45a8b25140a05a467b40d582c2281401d8a2d0dca22d41ea8113121e106406a428b8b820f6a06acb25173a13dc27e86d309ca03543ce82b905160a3c2f64161807628b40b08a2f08162d72207d1bd0109102e0b08a2f071e27ca0ecc0e7266505861ea89df192e00ec51683d513be07641ab8359139226c40b0841083b300ec51685e107aa277c51586e3116a22f445f8b9d173234e43ba82f51a9627cc207835f082226c40df81d906424e341c3840b18460f820ecc1e703b2081c2f58a29153a1024729872a88231a3c07381e7040e17ac54e8c5c881f0bd401d8a2d121e272420789b10d1e039c1b0874c881f06fc9268f13077616f2205c0c301ce31b44d843f98ba213221f8c2ef08d50f6e1e88a26872f0e5c3c141e18d4e17745518c8103c236c41ed43d193e602a41e843e393be0f5605489f284f332cc13c43d193be0bd462243c7899a1a6436141978326065c7b843c5a99a0c221bdc1f519950b3e16781ad098a00421a7cb6511e10ade82283950ced0646061860b08120c220b0caad02c1061601d8a2d0dc222d45ac8b6d13e5058601d8b9f145902a61e288bd1a7228ac054915c829b3dac1a740a981520f541e28eed14620edc45e8d39117635bc51584d70d921a547bf874e815300ec51683c5116a2e8c61e81e71f6a28bc1a682eb07120c3445f877511762adc4008b9d1456447c1f083df1dee27240b082d70d9a3b4c0c88a250b9e368433e8fdf0c7e289c05483f106f502a60b28185015205343dd8b85058e1e1c584419182ca0e24175890f03de06447d7837b030a02a40a687b90f761ed423582b90f0210442f34191921e1f943ee82750f0231820b0c389007628b41a683c5117e1dd41f082eb116a2e8c1868165223e30f4400837d16163f82079c38905d6205440987f510020c341be8fe1056e0644054816101e50f1601d8c2714590f0e36486c5051a1224124438185ae0d6a1baca470056289a1b8c5430e110d6e03e83c6817b1b743a7865f0cba544c0f08991084602f429543518b822f6c15d8948869f146c2dd432f8baa1d2a196c42511dd0cae5c281de860f1f8c3a143058dc622fc3ba88bb156e22d45d1830b21360bb45de821f0c2d06261ef818907cd0b6e3f392a0854f13442d883b307c109be0c58043144e15f44fb8a4104ab135c5894253812600ac5138a0904a618246b34253941200b452287511701092e35785a2812729040158a2701262824787802d148a1d441bb8077049626d493589cd1b7204ec50c424b805a00ac522875106ee01dc520824b11e62734a058d50849706fc015802d148a1d441bb8a410c12390c2db8c1b076e21d44f187751ce2485c4e640939482092c4da80930ea2307403b8d5110de35bc7a38b90849729040158a270e5a062c65c89e3139a092c52286ff182a0e0446988d509ae35bc69c85b31e8e23242bf82bd0235092e3a88eba812729145208d51148200ac51386ff10da21ac43787d51b562d646b78c1513c628fc2e7832f04de024c4e6424389aa353a11dc8bd1a7222cc58b87648463369488e94d8807b1094211802b065a173c36e8351007906e61cf88d10fea47ec1a5887d19d6170446b87750bce1aa48a0840d03ee07bc22887e90372053a107d38b041d089e2ec85d701b20a9a0f4c9dd142e10d44e341bb88ce43820c3c46b1d99025e63486691e8e272a02dc63d00ee4c746f9863d1c8e31a2016c02d00b6025c0c3819d9c66168a0c3c05b005a025c07ec13301fa1d3a099c6b10d6648ec008925f125a29f4295411d98f2168c08e81d10d6203f208ec36305ea02745b791c5030e319207ec1d101df112c579852a812f00b402d802b00761bfc04b91230e1e0e1c33380ef18f231ac0ea8e6b0d4e3e22077c05b0122025e01788d51a7201e446a8d39005e3372048c02b1a1100b62a8805b005a00bc015803b2246235469c8cdd00f32a9c349402d80b600b40488079005600ec27084f3012e03bc03f8ca3186903be1b386f900b600ac01d84e10aa2448c468884b09f2030c9c6890104a62b6c8e2810d03a20f242228452812f00b404880790c922f9c04b402d812201e402d802b00761384279870b01de1bbc01680fd012e23340f3855129d6184a04bc05b005600ec279807f00b600ac01d84e109e630d404b830710a219a43ba93030215) (ReplayFast.packedGroup 6 0x48d21d1cd4300310aae1d182ab0a1e350c015801d000e00649858077009e41ec73943a3855600ac00e85350a1e21ec31c80770032187a155c2ab0baa14d428782f50e7611ca155c535074603d45df82aa874700d42c29143181e21b497942ab85ea32941f6424d92b214b468842158746407a078c0f103f318240f9c9cd136a29043f78093146503c607889c7135e0a5450e40f181e21a4c0158035037e239a078c02b156200d2028cf830a5a212444980f5007a001c4e8869313ce01443d58fb5009e1d441264097868e3e0c09d81f901e100f61998e49012e08541268751007a0f6204bc02b01e207cc3a88d9b00ee3c443338ee71b160aaa01ec007009e0e3c29688491f6a204c44c91af007a040c04b42ab81020ccc07881f30ea2366c03b82ab07b3270414a89a8855700ac01a800705d60e247ab941f076e138484090d901a23374a0589a6849b2d5478a88af0c91020617a8363000e0aac4e883130d2606fc022824d003a1c141de8c77070e31ac0f3808111be339c9da42ab86c639246168333000e0f644d384d7037e093400e86971ab6238c69c85bb0aee0aac021805f16ad09367248c2d06c60f8c0f9852d16ae093432443d986c639246168333000e1b7c1ed817d07b20f8c02781f316ae0fac2f8810287d71b7c00383db02fa00ac01a82df204a486444c43e386c61d4411085f115a90f660038387071e0f6402743db8d2e38ba1ecc2f506c61d4411085ff15a90cce7248a4109ae0ccc1ed89e3185a0f644da886d1a9d0f6e4e6800707120d24789941d095a26d2199ca41000e205440988170fea35bc199807707b2278ca6e8fb50276018c02743d98faa1eb44e68e49185a0d8c4da81a106aa06fc0228ab8836b00b42878007138a2db446888d511ae1eb46d58d390eea03c44d68355008a476c07fc1b501fd0f564e5805113650f4621d8086874f0ef48ab88dd16b2237c607808723624b24a908a3287471a5c7e843138d260d544e841fb8e0227044f083bd03f50c260038fb513ca28d40c589b683e7013c01681f314110b268808a16854f1974535846f1c7a01ba149c5071c7e1274249865c851f3d1c4e0427da48621ac9794261803a00d42be870b0ea63aec2d592ef11c507fe027802d1415049e50e8a17024e280a0f9c9c5141a0a544d64197804600941894189800e27f20c2c11f03e505f600e8a5882d34eac5a84163869a43ea0aac7b30e623daa054c1f5192607fc18581690f0100d601a83e280770b7c5de83e7031206f428d8154806b28ac0548035144a50fc7694035806a26c413089c902fa058c4f94035807628b413089c902fa0f4451382f5006a28141ab86e5117e1dd44598c0b11762adc45a8b25030a02a436786cd06c24dbc19181e7070e065ca6c4261807628b401a8a05030a2fe451280a90d9a4e340f388d8830b030c01d8a2d006a281405486cf181213e201ac0a9052600d20bec44f015100d6054844f13e606145178a2b04c215a47c88a9d04fa285401a89b102c6526c4e44035807628b41308185145e05f445e8d39195a22ec5b58d6f0a0a28ac3968a9d04f615a47c88a25121e23e44e48357006a105c66e8f47253a16043c585e51f0e046a01ac185145e098401d8a2d0152141451286cd006909f601d8a2d030a28bc1308505144a02a4366817d117a34e446389b1252a102401ac035157509860c28a2f01521b3401d8a2d051e285440689b106b206fc37288b5117e2e743ba82a70a1a07cc2048a2504fa3f040248729089e3b4c1c385e70aea05641f38a2b144e191416986bd05be09844e442a781d206145178a2929aa22b418c8e52851f02a4147829385ea24dc769428f830a28bc054850d081207cc13e9481089e3b4c2488159145605f45828a2684fb289405486cd0cce2abc0be41f38a1a07cc21286032901070e2e0834d05da07bc352920b1ed62aec245867881ab17041a6920b046207dc1778733157612c41f58bde815327cc06a803b145a02a44ef81c306ae0d644e489b105ea05f41d38a250152277c39688bb11662adc58b8e850aee39fc08483170a562efc10b843117b6289a11dc2f51f22038c48e41c3807628b405489df030a28bc06a83bd0e5a243c0e18a050dca22d445988bd117e08ec5928801162e34e43ba8d5b1d0a1a5473f828f052626c417a8361062e0a9c0de82b100d601b423f879b04fa0f7c1c383230fce4794514427d877a1bf41ec8b85049209f47e642b186c20bd47c880e30f450a9e1f083e50b7a0e1c1c5838d08e20c8c0a780c3090e13f2149c3bd121e06fc63b83e50b7a0e2c1c6847109a2053a147c03b145a03540e186e511662c5c7428d5b117e1dd445e8d39047622d450283bd121e289414781bf18ee0f941c5838d08e2053c20d82870ef50a3e51280d50e5a00ec51686e511662c5c7428e7f0aee356c05489df13620bd40848317051e0d841498a27046624cc5b080d88527183c164428f862e085c084803b145a2efc5138beb1ba9070e01d8a2d01aa0ef427986e5116608ec58b8e851716070c4598b171d0a356c45f8775117a34e41de890f037e0f942de82b1054e1002145c505084a0a4a083c5d30b9a1f9c9608361020d035606a8a2517860f541d14163807628b41ac86e9117e1dd445e8d39117635bc0df803b145a243c9268f13076e0eec2dd81630fe5))) (q (q (ReplayFast.packedGroup 6 0x3ec2050c5cd0c023c8a03cc9a913ce097c147406380ee00ac00f8007009e0b94a15802f07b233742f0886b10ea0c247da87751e26270202fc01d003e013ca1580070e02158c296802f00be23fc4f189a913ba20cc1de81bf182610ec46e88e311ce1b5c275846516b2200469c80f915fe0a0c1bf8f270329017e003805b9f6a4a8a018ca89003f016c02f80430062007c096800700c6213c43f8721005a013c3a8801d1cfe0be2031c05f006207fc02d80630c92017c02180350062007c0968ed3014201e467787511d3a0072050c01f00b6094c137801c80f3017c02d8043003e04b4390803500620442031c643003e04b4018805f00b6010c01a806300ee001c03c801d0afa30a44718d39023901e602d805f008600d400f812d00621d441298cef02221c82031c077009e4c2c43b405f803e0dbc586401f8062016c003805f06da018c03b80a30102007c4ac804f01b6115c8c9401f8062282c02f80310146007c01a805b00f215fc2bd836d00c602049638077005a138402787511a9a321c37b816d00de11fc0c781e7014216d451b40a189c216d44d989131aa221b4437884b1ade13e4067876880f300c4051805f003e282c01a807919ba21b44258b008103093408c40638062016c0318ed3003a017c04093b311c634e446f8c0f014200d450d91b10545028e02f8049014502861b68043018a007a040c13101423a02031c05f06da00c401580350102013c0178063018a4c2c13e40818062017c03b805b005600d41b687511bfe1bdc29b921f0cce286c2c2808112562902040d2c70b0a139c6964061805600d202fc061009e00b40188a0b01021d4c1d1806101021d4c02d804f005a00c4505836305ea0984110883f00bd020602d8081066607e2040c061009e00ac01a805b005a00c45058363033e1a4c4e88313037e01144738a1d010214b45ab88150c921eb47c28b44833f016c018819f035e020406f8818835f271c14a89ae833f0184027850f0475018601880770032016c1f1819e80630d8c003805b00c2010c01a8707006250fc08c813d0ea2013c0169525135a1bb4506413d8dee366c29b4119808600d400e857d000e1c1c09e811905cd04f612a8a0c80c700b40038b6d11aa34e44d681bf005e16da030c03100b604f4030895900c653aa030c05b027a06bc2cd8751000e0074382836d018a0bd472981b505ce237c6078d6106da03142cd8751003a24fc1098060836b15dc74093af115a37120c5c69705ce237c471904d1a720a6a09ec1b5027a00c40e5818b009e00ac01a802f00b607cc5d5823b1f4a287414a89c6847700bc100cc9f11ce06fc349418b809e00ac01a802f000e1c0402d8e710315072e02781b5005e04f400387010062016c00e81af1ce20bcc17383a711c600d469c82130ca20a8a0dac3a3027b04f43a941af80b6339a09ec36300b604f40da852d035d06d637c943f0c92081c0fe81b50a1614247e084992b224d620dac31b050106bea1f804f005e001c3809525071e23546858d39037e3374349413d809e00ac01a80070e0200c402d813d0a5a1bac01781cb0317549446888d5181e34e466e8a5d1af6290209ec13d031631aa0c6c1af07f9062e074802b26220c641da8e53112a0a5c2a58084827b1cfc0da403186de00c40c6813d0c4214cc073818b1fa61d447248259036b0ca49888866831b00c40c6875106de33bc015837700b648a410081b50de20de41fe42018ea20bea0dac5a9035a1d1400884bd047601b434191ce831b001c01580350e0e016c027802d1412241c1c78b6d11a2234c46588d510fa303c6b78afb1a722c1c5018531036a0b0c0968625140e1e3c5c1825b20c619a462191410d2a1a64633840d016616e42bb857f0e9e10043b083b70fbe05147d78398816706f44084031a87e080402d8553006a00c40c68a6d003a15f40038705025a0b9c09388df181e5024a8280b31acd0806a75805b855632cc02d419f803a00d42be800716ee238c69c8d490bf9016e02d8d431491016e0cf83d700b5047600c89390069016e1f5819f00b61b7c6a18019006a080420283ed023a05f21ecc3d9113a33721f6c19f0e5a0fb2202c019006a001c3a8801d07ef0ef42be873d1a360f62100c201033d0fb6221857d288d0fae02d819f12b20fb21ecc4d70d924a7ca0243a38a5a2eaa0cfc19f1a86286a155cd4300ed016e0cf8007009e00b402d8a03005e14d41c789af143a0a6c435887516b21dd4a908f13142e21ec4e3405b8556190431e8e49185a016c1f6811c80b70aac1b1804f005a001c380875316aa28346a1805a8557213c1b1822116ae04743a9419f800e0aac1d18035033e013c0168a0d1bde2db20cfc50f0556067c1ec863d08090f6615583a3006a16141ec8a0d00f301e4436884b1aa50f6628782ab033e0e8c2c2853722be511c66e886d10ea212c3ba8c85254a030c20c83f70215067e0cf84a71f8a04b415583a3006a0f6403b8a0b07b7135c6dc8f0d1395089e36d822687b3067c0968585000e1b0411ac2550039067e3a882f5154600741b78007074600d438380771f161ebc46f80f5181e2b6c5b78bbf1c3208cc11a84a9079a392421893bd2a4e067c37581371c9e03621d1c2ab0b0a00ac1ec83a3025a0074003804f0ea600b42538a070cd241221ecc02b07460aac1b1850f0ea6) (ReplayFast.packedGroup 6 0x26d40df834b00f650745d494dc810700bc216805f0c91018e0288031005e00740319317010610b409d8369049a1922041c01f13c6001c97688131f6a013c4ac833280c70074017852d003e001c06783d71f06018c027875328562bbc0fd8fb5102604d2031c02f07ae033c00e852d000e018c0418077010e18f42e68aef0c52108c0f2408787ee00d2041c52d0baa2a8c3fb844902de0ce42944063803e00644678e010c723f02028c031003e290450680cf00a24e4400e4051805e00ac0ce813321122b3c531844b0892043c027822b01c2033491f4031805e007c003860f00620144015803500be018c34989e72a6a247c506852d12b2432c02780db146e06e4891406380a200c4307801f00f6018c4ed407b805e017c01580350a5a2564865804f01b6040c43b406389ae00bc307803100a2017c00389ad00c61d440278fb510d6353a031c02f0c1e007c018805100be26b40df84d700560d9c9848a0700c601e6788813d104d018e027866921c5017e1b381090a62299c488809b0ded01460188367005e007c3078007003a09343828a0d13b6010c34b803504ca26b409d853102a2281a018c01f000e012c307802f003e025c01e812d00a22832017c02f0062010c02f812d00c6280c7528a090086327c01a4063805e00c402f812d000e018c30482530469018e016804f005e00c4021803500be04b4003870714da020c17580631dca285c03c93090ea2007473f8dc280f3001c016804f003e012c3a883771435018e0178031008600d402f829f0259017e01780070062010c0418063003a39fc02f8e8511c634e46f88a5c80c700bc018808300c643740178031008629b4041800700f226bc501834b01f101e60038083071200bc0188043006a1c1c53682eb0b0a01e45068907141226b43c78a07037e0d2c0d986d90f221ef43ba8aad156e21b45de9135029901e601780830062001c02180350e0e29b41758c1b00f626d2031c007008600d43838a6d003e3e0c03180f90b0a01e460d80a1134d01e6031802d009e1d440038043003e0ddc72283b70169018e00f8043006a47a45018a09135a2c3c4e24031805e00c450185850c4a020c03180790d82282a031c02f0062280c2c28a0d046a001a018c02f003e00b4027811906d2044400e80310c8208b414e84ab020a04040978063068610c431584c3089a0edc1e993bd1eb200d473f8087024d041614e822d0c820da42e684dd26d204bc08282e2822304b4016804f005600d43a886c11f8a129c0884119805e14dc14e8537005a013c00f8031005600d43a886c123d22bbc088c07707b6286a02fca03135a0e2402f40f985d63a644d740f187124202062c38905d6212c3fa84f703023b141854083805e007c4ed802d009e020c3a880c50d822792062c01f005e276c041802b006a27744f3829f13c5020e00f8e2113ba00bc4ed8007003a1c141de8e8500962a0446f8431181e057c07a80631a4e278a031c3670c823652017c01f00c6033c062802f13ba279c71084d7010600747b98f5a8107007c4ee8e210056080401a402f818a018c0678239003e001c36f802f025a1a4ca9a8a1d04464b240df805f02fa00ac01a8afd239206cc2738b070ea2253442a88592612132c55b8a371d8e0d4202fc705077a3c02017c007018a018c067805f20c232e4017801d0ea6020c01a8e811d0a237c470887d181e335c6b78bb7160e1a5c2918a1709020b8477a8147028a1e12017c06300be32e483080c5000e00ac01a87510e0e013c0178fb51a5221ac44c88d1059221f42e08b9b0cd2310c63383c7082e135c05985b880bf001c17580c500c6033c1b3804900be00ac01a80f1261203e408889af12160a6c2918a1706960e240df886d10d621d43fa8cd716b21dd48fd830b085e40243f683e703ce07bc1db83b905a6097449d8285042e1862088c4e70e0e135c583894d103e22942e08f1681f3018c06785a080bf031403180cf003e001c00e805f0e0a03e401a80190ac218e40d1818a81f3001c00e87050afa062a078c0070ea2013c01791aa818b018c067801f148203144f140cf8406012407840c5800e0bac031801f0dbe031402480f1122e182450c89b50546033c1c484d7069606fc436886f10ea05f41ba81990fea36ac6b78775012601e4273894725da28cc1db8cf9061631a477a85e5086e1da2078c367003e19042fd81d6819f001c3828a19136a4c5c63a40c5800e4184101860909ae01e4589801c80f3001c3a89007009d018e00f800700c601e42998ebb025a00c401580350ea2013c06289e3139a024c1a4895d14650316027802f003e50ac0038707025a0da45b688d70eea327ca5589dd138e07a416f834907ce2b7c0d880c32561028e3ad854680f3007c03c90eb00c603c203cc0790b0a018c0788007003a3a1477f8134814326d438b89b280f3018c00f80070dbe28644ee89c7143a0854078817c80c700c4003802b006a1c1c00f80630c7a01e475d812d0ea2013c4b08def03d101e6031863d005601e42ea83b10d4e2a8c0f086c1121a1d443758fc1052501e650d858500f1018e21680a10ea2018c01585d507621a9c55181e10c66083c48640a1803e10b419780630662196c35881d121b2028403cc077003e001c03c83d9014627449038a368147001c1c4807702160f6434989d1037e)) (q (ReplayFast.packedGroup 6 0x23ac69b411b8dd222ec6b790a718d20b5c08d4219810e04c461f89e6842b021c09889e70dd222f469c802b216e388466e402b8446279c10a89e1010e00ac37188bf0eea22f469c88bb17ee35bc4f1953d11fe018405986950d321a6c10c85770afe1d3c3c38395076e1f14118822105be1af438a8c8284434434113421989ae300c1108219036e08aa111c06104461c1c4ec422393ce0854043802b0dc622f469c88b52a7a018442d84e109ce276c4ee822f0862088c27389dd22ba06fc08489a8845f279c10a89e1010e00ac37188bd1a7222ec55b8bf71ade278ca9e88ff17be0aec34c915d09a606dc0de876104570e54113c78118cd088e29582470aee31fc4d4402b8056021a10ac08713ce278c47f806102621ba445a88bb116622f45ac8d6f17ee302c69c8b0713ba02cc34a89e5042a3dfc2e7865d017a1d3c58d95128167135c3f986c905ae088c21c82210afe0f743be85bd016606fc7d694948447135c14487f308be11647d684c68443135c2dd8f27016508563338e0d013d084e2e68226841f1764119883480af0c5c16582fc800b015c00242038bb60a9a100c35f0621000e176800283ff04f48d741fb9da64f0a0a9c06d02a5041e2e8810683f314f42d641f38a7a15ba00bc53d002d07a629e847a82af14f40ab40358ab600d20f0c557006907662b3803483af158401a41d388da00d20e5c565006906e62ce8034836b166401a41b388f200d202cc70b003e387a02ac70b003e347a002c05500b1000e0018004806300c405041af8e06074a0d1c0250785067e2f782d883330d343cf4195804613fa0c7c0e10ae5062e1b083248303009c3b741079cc6041a0b7c5d724cd05b61af859e825f0d94097403f8d0200fa0a8cc17018904f6910801882772c4406241359d160332099cff9003d04c61a6802a825f0424098412d8aaa00d2015c12d13ba04bc015412d86b226a47458347021204c4a69812d042e08a409d8695026647f45cf80e1156e276430e8431026a48dc1de93fa82773a2c096822906b226a409d91fd01c204f44f68e790e9d04f6745835913520d1c08480dd026204b409d91fd13b208a41de813513ca2644736413b9d16085c1a383591352042409894d3076e0cd409a84310dc222ec55b8be4826b3a2c11481090a5647d454c86e127f6298401a412d868e3a2c1ac89a9021204b41a180e1026604d42958b690aee1b844598b1710660f2493e41358db60d1c74583591352042406e8131132227946f28e6c82670edc1a38e8b06b226a4084813129a61a54167852b0862130c3708b1503a222cc3668b4127f504c6116923106861b6c070844924ce0b3c295402b868e143c710813113c62f1c2878e8b068e2c5c605802b0a26145c21880f5068648c40708acd10661ac4945402b8f4e00ac41941318a1e1b846f088b301ea2c5c605834318620edc36787a717a2373a097c50f1c423a2c10b822d29a610ec37088bb11662adca2140b18dc210ec4598c0b206202c435086a3084104b60848365068104ae81280b4824f17442e9810c823b04246d3400180021f6a08cc001111d04460008626809b0004026410580020b42081c001045d040600084f481fb000443040f980024c6a078c001268103b6000929281b700044b840cf80023e9a066c00113a503160008922817700043aa40b580022942050c00114ad027600087568137000429c40978002287a049c0010a7502460008a0e810f00044f44081800226ea03fc0010c9901ee0008a4280f300043224077800228e2038c0010c9d01962ea908c80634e6401840639d1e139c0578f430f7e210c2a2405f914a16f2028ce5700560d7c17a8e53021a22b4060833f0646069492b404f841e18ca021cb59012100f62d191370e9d00c651088530019001e003880c805f2db4754401f803e01c2016c0010eae019200fc02b01d90076000862280330004525400783b2328486991ec800300c42798001008600d40038707005e007c36f80190666025c00e8e9d007a05f200ec03109e600bc00c8001003e025c021803509c201dc0034019805e00c42798001008600d40038707005a013c47980190a6204b4488805f0aee00746e18d66803300c4016804f005e23cc1b384f30002010c00f80810ea201e2007c5950e8d0006017803109e602741eb801f000e1b7c031807b000227044f089a900fe02ec01a802b02f90006003801f006200bc1eb809d09e6018c03d8f830dbe0bac00080191366269c75c838909ae335428e86d30b861714335866d09fe003a00cc00705d600bc00f803109e60f5c04e8f83005a013c0688051003200d427080f08033163400c405180c600bc018802d009e014401a80190baa086c59b844902564d9a028c007003e00c401783d7013a018c03d802d009e1b7c270805118361a542be833102f901ee4f382eb1875018e01783d7003e02747c18031005a013c003863d062a00d4270806300ef1a4c4f3953501a20bac8404063805a013c279885d00ee18f400f8051138226944d4405189c2007c7c1800705d613cc1c480c52102226c0688f47134d00c6017801f000e00c4028806313b62824175838907ae02744d68f83283e27143128815102e1f543fa8dab1ade06042e68dae80c700bc031807b0107067407e407b80c60144018801f000e278c04983890106) (ReplayFast.packedGroup 6 0x23ec07d81fd0a1a107c96080c1033604dc128818e82830d5c4e384e91385047e1ab89d681f7024c19680f78d1e0bd407383471309029602480790282098c1148ffa8127004417a83471f2223ec191832101d201bc1038b4e802303dc17a8347012603d4008868f11f60a8405291c10681029600880e711f61a3c1508a9d170e025c1d68f91022603dc04980f505ea0bfc11c81fd06ba14343fe841f0f42029406080fb0306055c0a9401181020d540669559153a047c28481890022018410a809a8283012403c8266823f02041aa80cd068e03dc04980f505ea0d04112822280230d5406680f702fa0ef408f809703c6004208fc17d01ee024c07a8355019a2efc03d83d102a503de07b808106aa03345fc820b128a047c0748e751f21024e17a809300c202d40a080cd2ab22a7436e81d301ce434c109850d012e01ec20484e723b1074e0498141019a018417a83470092074c0ad821500f2364411141d385ea050406686dd0b7e018404b84e703a6085c8a780da83a70d1c04c82f52ab22a741a0833d0352465404d88f08133089404c4141816a018403b82f5068e08e41aa807101021a3c07388fb0542084410a820f012e01ec273843b0b8242d428c824110b2135c70a409385ea0d1c104809703c61b7400880cd04f205041aa8109010100460eb82f5068e434c024822b1f22024c28689011f82107c086812d068208a4008409385ea0774049821903a60212115c0bb0e4d078e10a80e7010201241aa80cd2ab22a7410a80e903c60854073808106aa033417a834703ba0864111c0851ca6006210cc225095e0d0412e81a905820f3210ac2f5068e2fbc19182a11f220eb454e8b870a121434040841f06aa03344808447021a26740ab80c0841305f40a9894103ff0ef40c441e3a9aa00620a9c50f02a6075c07e81a79f82024a0a9c1d70a1e0bd41a3832302a614347c88fc1093600d409681a71c6e16a40f1801883d3170434c8b0881bf292437480df117902e605c8c7283b72d440eb872d017607442bb87d10e7107463918727054a04b40f08ac12a8d07167319215010902de36d85dd0bb602da0d9c1b30bb619720dcc5cd1a81059e34f8166836f028405a8001107506d63058209153a1ca40ee850c834b04444c441a199ea33fc4c4415b81de0862087c5d10846181207fc5cd0c7e389a07bc32d056103ae0628401009a09240f78b4c802306e40da8010815f18444748081025e0332051c1a702ad024e09693bf0069023e1f08069837a06dc075405386c20bd445a88b3164a302c6428517018603d49b78341026e0944033403d842a4b1c007811b05ea018400c8a491436139c2bc8053011e22ec45988bd007a2adc6058b991a720d1c1af9143001a2f5c51a866d0cd601a49cf8a3f136e064c6ed843f01ed023e00c813d0dd1014e00c82f506c21b8401ed2c700c222d44598c0b228603d4029833f03a2128451a8ed3181600348a188450af2139c336866b10b628fc4fc80af087e0bc4562892f0145003e10a866702360bd400783c900ae36dc01e8045011e1a54166923d068e024c52440c7818e0602049c019273e01a4371891b139e27e445d88bf05be35bc3ba83e707761b22047c667007a01141e48db70e9e15dc02b8019169e1ba497b88bc80db0e1c0ff4045879236dc045808f05ea018435793d90dba176c0868943068a0b1433081e900d6124c0ab8729063a0302007c2150236003c01ed30b013a366a007c5a30cce0bd403080170032003c34a86b5098612e425f803d008a1b74292852b01ea01b454e94810e52127c1c3841f0a06177c4808871117e1dd40ff406d80324b1c33382f500da0eaca4080ff0a0221c419388b5117622f40f38b9d16d62adc5cc8d39034218541ea939f0bd611542de404580321b8445a88bd164a34e45058dc1127a354a01ec4c3021214aa007c667002e00642d18061001e262450586e1116a2c94580400f8b46003c333801705ea01141af80ff0e3e0eb47fd80930dba01e402487cb249205b4286803d07f6177a049c2f5012652cc48040938dba177c201809308a503fe1af82f50e52315c191894b03fa081c54e815a808b1d3c0e884a1076e0064287806910e222fc3ba88bd1a722e645a789fb13a226e402280fe80d326dc92689ce802f168c17a80611b36005c7299003115a0434060862d0a5606940e887410976055c0348ae2802f366c17a806104461ab41fe8741125a0de4087833f06be08dc00d85dd03b6198c0f4806b038a005c0c642238b461d3c0e882f520061b742ed810d0a56149c25d80930c6a2b8c0c580d911f108862bf8020842b085452482210236085400c80ef00c2286c37085791166302c8a180f5177e273c1ab8c3e81df0744358819d01dd088610a801902360854110822305ea086492c80610dba084c13c8347044f286c37488bd1a7215e4979422385ea086492c93e50e5a29fc0308a0b0dc222f469c88b3181622d459282f509f2030c49983610446440450d4223943a04544dc42219966046a109c5d90bae0bd41b092c12462084a10cc19d20fe1d3c8c58373002108566a1811b93ca021c098802b0c1e23fc030872d13ce135c37488b5117a22fc5928d390eea085404e870b043215dc2bf857b1c42382c1db811b0cce369411089db1b8210542de81bd0ec5088601585d5260a)))) (q (q (q (ReplayFast.packedGroup 6 0x26008800302360184279870b0262023405289f514661c1c1758389146e1b8c7bb88b5117622cc45e88bf174620046678d6f156e302c69c8775187a1fb401d8009223a3124146827f077206fc1e38383058e1e7482e40098b7e30f406183891226018407d86dd01c200248fd89b30a5e042473d4009839a048400484b105be22443c386c5201a19ea07dc1cd1226285c2bc800d1f56048431b83b91ded00ee3f6838905d61c1c4898ea1177a13bc07d874300760f7414683c681f7139c50b8707038e072430d8383086214fc67a882c807712c4228803b0f85035e1c482eb0e0e2e8c4008ccf10b630f41868fe106fa13bc29f8145039232c4259879d01ad02ae17587430eb61f841c98256814b023400881310006046c03084f30dc622d445988bd173a2e8c4008c0b1a722fc407d870705d60e240558163061a17142e08a4129ba02940a491fb014e3f844da9143076e0d942919287088d03ee008800300c2046c098808d0dc622d45ce8bf1117a34e445d8ab717ee35bc5d189f713f6066406fc5c101661a6c06f40ab82360e247af82eb00c213cc5d1885b02c630f418684ef09da07bc3a184b30f3a02ac37287eb071222f445f8d390eea1fb415783e107720f742bd814c81bf135c03281e900d102ae0de80aa811b0044098800302360184307808d122627d438382eb0712020c50b86e509ce15e445a88b31746216c6058c3d061a07340068fab07ea14542e5408d80060234008813101061b9445a8ba307621754353811b00c2037c2738aa3012627c421e833681bf020c2ea86a70236018427983b10dca22d445d88b3117a2e745d1880116d6302c69c8af701be066407d870705d60e2417888e910b60c3405280a72286271c5518093087902962e187070eb214543cb87e5014a0ad207dc6a700c227c400684311546266421e8217080d037e03089fb143a23a400689d1017310c41168998814b1d6c121905c811b000c0418a1b002204c400180610af230fc524408b8af230fa034c0690b7901e61ce878080cb19ac6304045837a2f8a001c05d00f200440228065010e01dc0c48003068e0d241a580cd010204bc2978a670212244403d8431098207e400a85c1035a237c6cf8342800700440c4857d077a021c175870309e62df413280150096020446f88e311ca14bc533812f0fea335c69c8775086201ec88f8f270fda17045d9800306a1019603c8011008a04c42be87030dca22cc58b80150e6a1a544fc808d135614bc5338911098201940fc808b0127400c09486dc811b1b944598b17002a0232022c0790022075c0228577012602940408087031206fc40d900a814b004409880790dca22cc58b81d7008a15dc0498e85011a26aa049c1d7170e069c795408d837e2ec44fd4045808a0784096852f1fda525a03cc01100ba02ec04981d7153a15ac046813f052e01e438181311676311c5a886950e6647942ea82e6811b023400c4093817601740088093027e1c8c6ec82a5122a00d40bd81710e0614347e08429230a156400d83fb014a02d412a8188814b017409886e5174222cc34a8b17274e0b9c7f8827681270044215408d8262029203cc0b50312000412a40518a1a108c2fb87f6806b05ec0b8850d1f8200d2022cfc702590046008804500f23e441d583ad0ad2014404680e7101a024c03086e9116a22cc5ce8c0b05ea1a3c1b081e7017203d48a18a171a9614342df8e0881730cfc1a083cb238207041288136811b01e402280110126018405c808d01bd02e603c80931f2215a4022801101360d3c72b822700c1023617a83ad2006394c456808d0db9024e022801100ba02ec374859b0125029637288b3162e01aa051c1db00b901e647d80a500f22a7434282730ad6075c05c80fb05ea11cc729808d821a030405181570a56023403240fb953a1a1428285690136142c8c28fc11c5a463a05cc0a500f22a743428273081d029602280790a0a029454e82ff007a526c08c40a5802201e402286e903ae0294527407981723f8c03c40b9808a00442d2872905ea23ec37488bd1a7202e436e898d0a1a4bcc33382f5175e1b742bb80fb02332eb452440fb81861ba445e8b9911f60d7c62b81c503ce100c612852b13662294a3e40b985ea1b744c680fc814b22cc58b8168812722cc58b93ab03b501ae50d93ab22ad011600880190b3601ac1c3871f00a21c740228061016a024c04b8d43156201ea049c2f51546005a022c18902fa0ef43828045012e2f44472877518ee020434780e703121c145e888df10fa01dc28684091f8215d2022c17d05ea203472988ad0a1a02047e08c770232522a00bc045002d01e617a872929aa1a14074832706460d7c11e406b803202d447d808105ea1694729806b153a526c55180cd052a01ea035c72929aa4304074850c80a33e443438425051620dc286404f82b21a9c0274011868e0bd400880930ad203ec5a7805102a60264035808480a30d1c00880fb169e0bd4028844700d7394c09e4051802203ec5a78093009202942b4834705ea1b740c2815b00f205b403083cb07920144035924901720cec93e418385ea07f410c406b80d60bd4480850d083e043422380c126ee055a052c0930ad20d1c00880fb169e0bd436e8185045602ec39191f3063e24d405241538136142207dc0930ad20bd41a3868f01ce) (ReplayFast.packedGroup 6 0x845d084fb0e7a1b441e0802700f100862bb85870b1214ac07a8109135a06fc62881230ec200841df83e4811f1b8c45a8b9d17e222fc3ba88bd1a7222cc58b88bb156e2e8c5068a371482279c2e092ad011e2e847b584fb03861b443fc920b04ea19e43e78c93043d023e5928aab0b822c545d18b25173a17a439b94750d1a16bc06a91591d5e1832025c00300ba009400a81310dc622d45ce8bf111662c5c5508f7300961a5c51980bf0e0a27da025c01500ba00947b98003154204c437188b5173a2fc445f877511662c5c51b8a41100e1a8c35085890e5e1ccc2f487b30462157a00ac025002602ec02e800301fe00545508776802b04cc37088b3117a2c5c69c80c90029009600980bb00061754012800b08b604c431f86e3009622ec6b7804f0d2a403c4fd404f8cfa197c32e88c516363f7a012cbcb00ba00946ad89f5004a03940478013017601743708777116a22ec45e8b8f01fe2e745d18d6f1a7204c477a8023009e01ce39e8e7d1ed60f041df84cf00e5013e37088bb1ade3bd409888bf0eea22d4592804f0e6202fc967404f8b12161c39b86cf259e4564027410f817e0554398804f8ec23a6a013c4cf1cf90096072808f002602ec02e869d0dc222d445e8ba3100234e400a8131004a278466e869f0b121cbc39981670fbe02f44fa40258dc222f469c88b517462e7434f869d009e19b433586bb00d2008e0138023004a45a447f404f8dc2013c45a40158dc222d4422813301fe2d6c00a857d1b4641a419581ae81ff451c0ec81cb1f22388a072c05d00060394a3340f1920e280c3708583121222d445d88bd117e2e3c39a873d173a2e8c6b78d390eea39f409983bf1dea133c09889db080206640aa824881cb000c503808f00ba0394370869f0d3a241c45e8d390c4a03c4336866b00d103c645e8d39253a27140978d51135903968b98a02811f2f2c02e808f1ab627ea047c003141a004c34a86e1116a2c946a9808f0cce06cc10d408f946e013e20c877a8027006437088b3162e017400993531ab627e2009c6e111662c5c0278ed3017601749d589f916a21ce42bb81d1039607640378b6301fe004c025404f979629240278b1d00ba3b4c8828b5b0eda10043ef80bb174620049d589f9017a2d444f287250e46072c7c8404f9796000c524805d1416039405d86e1009e0d5c4e7812f0279013e45f8775116a3b4c8828b5b0eda10046f58667123628d49d589f9009e1ce42bb81d1093a1dec037841b04f60ecc04740e5979607ec02e40bf973a2e8c0cc8b250eda2d6c88285e90802157c2d79158817b0bac1c49067187902a62709158814b000c50540a3877e0b5c5de910d201a0ea204dc1cf043d01e637188b517462e741ca80a912921a9403c912a811b2714a298cca80e70e54028c7610f021b12027c4e10dc622fc3ba88b5164a00441d983ff07c20594617401189c23aba004d259177e06a403940038006023400880090cfa173c02780510db90236001800901763072004c009003101460708423021e06d403f404f8cfa013a004c0110012046c098800300a219f42e7809b011a1b8c45a8ba301461b740528389017e20a2052c5cf0dc622d45d18af7117a34e445d8bf71ade19f403089f701661a5405e8577187d028e37188b5174622fc3ba88b31816200403080a3071230f409f811903ce36847ef807f081208e437188bd1a7222ec5fb84d70116118422c8a190872354415f40a3914e27da027c0830b9e1a9c32f8159009e413c31f8999118a0fe407093a28137000c02885cf0cfa026a028c0110012046c0988003011a292437188b51746028c4fc82eb071230f47bb81e701860184800805107f2038408680c104e2055c2b581710e5101463448a9d00a1028e0458a1a811b023400180110012046c09880a3014a020c00440a58b9a1b7437288b51746079421188290712022c4f840a3811a000c2e6809b80121b74008811b02621b9445a8ba303ca108ca6b8828811b000c00480830b9a1a2454e8b6300a20794072809b1d65022e045806080cb0bb41f840098006017405d8c1d13f20ef400881311676028a001c00900ee023403d85c10022000c08d818907120bac0308707018a02d403283490696033404081a5012e0004273885b0f7e1ef43c888871132210c4018aad158a04fc89a80a507720aec34d821d01e210fc77a875a814b1704273885b110e0482032c009016a023400880030236062403b8061014a04a46cd806510d6051c297898919ea068438d824b0806264414c8202828f354404040658006004408d800900ee062404680b500f60e241758ba3061607bc032413f8e0e051c2fa40658022046c5ce91351002170417580610e0e0314667885b00ca02aa094c07b0b820e241758707018a025c00084e710b61efc3c88813110e210c55687ed02322b1489a81218a360484335878104920e543c3844117bd04862e087bf1086216c44c8887208e1294365876109061502052c009003102360088003023600240468093869203340498018811b00240088003023602943e98077016a020c00c86a70baa0ec40908093019a332c10b808c812708b404941218c1e07d406d809282330ee482c40fb833e1002052c60f0022000c08d8009031201dc5d188e901b60064049c0830d4e17541d8808d8126266201dc2690d15)) (q (ReplayFast.packedGroup 6 0x2a45ce80272122169c1778181078902366a980608097011403086e5116a2c94054801116a62e8c5ce8a490332053c917848d09ee191c3ac88d8807b000c01e8a06808b1cb40418a7e807b000c0078131000a283437288b3181622ec5b58061141600f44cc8431001a280c077819d1c1500f610b822d0119009e36a86e5116a2e8c592801102c642442e18025832a058418740178f1e3b0c4f7400f800a012c00782f502b600f433e8016801f012c00280610006009c04884e1018a0bfc03b82f502b6003c05a807b031200646cd8017122a1c740ae80e3008a020406680ad10da21ac43e884b0ef6230c56884f903d60092056c35505be06fc41885bd015a32647c988a307764c02056c4d50d361e1c28d83b31186220c789408f909605aa022c35f05ea0c8c0228c5680970bd402587ff0079012e0138003012201dc04b8001009632dc03d404b804e350c00c40458186079c27c8b2f15a100f600c8027804e0bd43ff86e1000a009c022804b05ea018445a8b25014a138427c84f70186102401e8d4b0ba2049c060827102ae0eb40b983270bf21ca2022c6e100060014030872d14fe029445a8b2509f222f469c82ff1062286c45e8d391166302c2bc9143008a04543cc408b917a34e44598c0b116a2c940368a1880970bd400280610e5a000c0ad8a7f00961b8445a88b3117a302c69c8b2500e7286c036c00d1d6a3fba02fc9f1220227ea025c003000a0bd40ad80271406012c372834706ae1edc4e2404b800a018400188b3181600342188a65138a28341ab808b000900f617b8e8904d5009e17f800500c2000c01382f5007a244c51b8a0713ea138437088b5117622f445f8b251ade34e43ba84f91062030c0258d9b1546003c00b8a3309b21c7448a832302ba038c1af805f02160e2c28d404b80060014013803d140e1b8445e8d3900c213841d88a171a8615e45f1804b105900f601e8053800a215c030404b8362014a01ec2f5000a009c17f80610e5a000c50689ef0dc222d445d88b3117a22fc4228d6f173234e43ba88c9007a366c551800f002e2824a6c84d90e3a24540f3815d01c6315c19389ad28462d3c06181bf196251fc1c58221024900f64648c0b0e0e241c53f8a0305e215e40068c050b6615040a484d507e6061a013c005000628d417f803d00c2282c37088b5117e2e743ba8da30186009c0f38f80804f0bd49b7938d00da0c9a012cc6f018d008611883950f2e1b9445a8b25027615740a7897928fe52ea00acc7728fe0eca009c1bd071a0f82005c3170212085ca5c852a800b004c05d8021004a001403b800b00f600540018091016a01740c483bd1ab6336446f88e111c621f46d58d6f1a7222e2012c00b000a01dc03d80150006024405a8013017601742be85870b1203fc04381890b821c141de8d5b05d60e2446f88dd11c21ef443e87f519ae20046b784e309ca44d45e9837d1dea0acc075400b802a001405a801301760174012800b08b6021c31f80cd1e8e228c3ba901f0311009602e8005011e032446f884b000a01dc00180911b82032446f87f5000a009c03b800301220094043805d03120ef40574025804a03244718d3911be303c46e8005004e021c03b80030122017404b8f6b09be057c84b81ff09be200404380c503123f847708f43015a170c3e04025800a000403980270006012c0484015802602ec34a801500490326012800500ba01cc047873680e700140ff805c8097021c0c48611010204bc0764027804a001403b80030122004c05d80ff1dba001402e80bb002603fc2be8c290311009600280770006024405a801300ba1a5434b869d004a0324013807311be07fc02e8013000a01ec04780870006024405a80d5000a012c04340d58faa01ec04b8a8108623cdc10b837b01b50326043807b016a0d241a58103019a036c04084d71e6e04bc218809700023dbc7de407380ba001404780030122009c039408f8e0a0622039c00500ba07fc39c805c8097000c0028091016a03140c480af0fea12d2013c087016a1a7c34e80c50afa1624397873302ce0e540c48779071218444b680f3008e0f7c3d983ff0d7e1af420d877b0a210096009800500ba02d434b8d4300f5001605d8013000a0086001800b0cfa1c8c573817f075e0a8442040158cfa1c8c573817f0b9e197c32e8297158201ba002c025002602ec02e80030e16005409886e3116a22ec4598b8f173a2c945d18d6f162e2fc4025808f0042001451989e10146009c5d0873d1cfa13ec36883c100e6133c200807d0a362cc43b081a30f9e0e6c18240278dc622d45928ba3014622fc3ba88bb1ade161c2c480c90d9e1b44398911f004e0b5c26c900d0ec5009e0138fad09ed03262c48587116a2c945d180a3117e1dd44598b17117635bc39b947500e6009a051cf6722b101ce26a9106804f494c3b0828907360b52002c70b000601740098025002a04c405d804b011e008437188b5173a2fc445e8d3911662c5c45d8d6f171e3bd403986e3117635bc77a88b5173a2fc445f8775117a34e44598b170b0e162408785870dc622ec6b78ef511662c5c6ad88b5173a2fc445f8775117a34e455b89e32a7a4ab400280a309ae01a2010c1310dc622d45ce8bf1117e1dd445e8b9911662c5c45d8ab71ade2e8c5c78a0714121e3c4ed80f11dea06649568be10862) (ReplayFast.packedGroup 6 0x2caa00ec3a503ee427a008c00f000600444ed8a071422344c50640118006003c01181310022007c01240118262003c001801d117a34e44598b17116a294c49380250022018405f805c8023003c2f4884517462c945ce84e1245e02a400888c9091a3594019864708262a3484d846b07221ee441e81ba804b000c00789eb1b0a279a011d48d1475007e37288b5164a2e8c5ac8029004a2e74011801e804b1b54012401f801e007a012c6d30b8a170c75780248077003c351949e804f003c2cb8bff0326378200fc6e7116a17a400786e1116a2d648498b9d0b2651bc0a785710b4e0bbc0c094b11575005e0018a4c801f000c00f400580ae019c18b4003800600f404880170bc20014007811b00c21c2c05a80450cfa173c01380530fa6204c417885510d6226401d827b009a0a340238349069604d404080650095011e16e806111920624027838905d61c1c03d84e1210204641ef83e70f12326c06583b701021fc402385c90f25013601e80b50e16000c002800f002e1784022867d0b9e009c0298813105e21544358899007609ec03080910fa6046c0c4807b009a0d241a581350102017c032c5cf021203740888e4b23ad017e01e800500c202d4029886b0095013616e88c9009e0e2417584e1210204641ef83e701a2032c1db8081008e09b40f682911935011e16e80c5009a0fa40708047012e04248fe8345019a085c0f88244808f138465e8fee8077018408d8091031201941c482eb0e0e02d427080c5008e1d8c26a848b090a0a1c7f785b309ee06c40df80970aee211c0408d9b02122bec40e85490286063432f803b0e9d011e048818900ca013c05a80c5008e017c28d8c4e808f2324027838905d6138406290810232034428d839500d222dc3bc80471ea901961c481bd0152034c0a2808e80bf01ec26c80b480a70014007811b007a01140c480610e0e009c00b867d000602442708b25108a13dc8568409010221cc23185410aee00040848e4a809f20c409f8afb10d1011600c803d8006003c002811b02621b944598c0b116a2e8c592801700c2011402784e1215a13dc20480530cfa173c7ef81e7187a0c2c1c38ae71fc600f402f89f110e626ac084849303e605cc0bc818d2a26197c462811d03a900f6002800f023604c437288b51746005c5928061009e138427b840900a63f7c0f38c3d007a27da029c005001e046c09886e5116a2c94030804f09c213dc91780cb117a34e44188ba30146011457a88bb1ade2924464806500a63b4c42d4065807a28fa027c00f0006001408d81310dca22d45d1804515ea22f469c88bb17ee35bc01e801700c2282450680a50cfa173c027830b03ce3f7c3fb8a6b0d2a02ca027c005001e046c001838913dd01160078005023604c437288bf0eea22f469c88bb156e22d45d18b25007a005c030872d05d21b5436b82eb05da013c051922f215a2d4c418830309ee102403288c9008a0aa416b912907be0edc15e8617147e26d40458fdf021247f40338c4c80cb005c3ff8a48809f0ba400b80031bf900f601380050106018400781310dca22d4592803d09c222f469c88b3181601ca022c55f06b6449a01ec0031416009e00b85cd001e0014001867d0d4e056458d81b9009d005e00b8077004e01ec2e0800500c2000c04884e1001e046c05a80ab008a20bc43584d7007a16f2022c017000a003c08d80450006018403b802700f6170404884e1164a13e4180885b0e0e0622022c003000a0184007811b002e01dc01380b5012213843968065102621ac44c8831119201b40de87b3073a01141f382eb070101b605a8061119220c403d80ab018a01b43b0808d04921e1c09540ab8cd6106c6d68010811b44d40fb839b163d01b6175818880cb00140018061001e046c00b8077004e02d403d809109c203145ce8b25174644d405480110f2a13dc12b84690826019418583890311009e002801700060184048802710d6020c05a804ba202025a022c0d3073a420201ec41911ea135c1e783ee804f018401e8076802f00140078131004e005c08d804500c21b94025870713e9017e2708924809722ec6b78061116a2c945a980a9146622f469c8831091a138427b8a371192012c029c5c70b9212c43c38fad0ed1012e03084e11d4227d2022c053002d00f65928dc0802f000c0078131004e1b9445e8d39116a0014503878f1412005c01e883100c100f6001800500c2241c007811b17461b5c0b184ed0d9e20044f78c3d01ae0ee40f783070156093c1ee40178006009c504878f001e04c437288bf0eea22f469c88bb156e001408d80610e5a283400b81bd0f660e742db88c9177a15fc1ad87071d41005e0018005001e046c09880270dca22d4030803d0da2005a01ec8b5117a34e45068a0700c22e744838a09174606643c7885b1d420bbc41888b5212222f469c88bb1ade2e7401e866b049e136407d403d91762adc45a8845029e09243da84510f0e052c5ef83f30a91009e0078131000a046c0308003008a00f401386e5245e22d445988bd01a22c946058d39136601b450b812f0c61009e01e8003000a003c38580450262046c025811b00c204c437288b5164a02a40088b53117a34e44228ba3173a1cb40468199029e0ae43da8839004e1c1c917883109ee23240ef841306e215dc70580ef00bd009e37288b5164a))) (q (q (ReplayFast.packedGroup 6 0xc600188fb0d1e023406a8207006a01ba003c007000500be8878b5915fe26d447b89b301b60e5a016c00306be08b45df812f02de01240c1810c800b00b40028013002d00b60018005196600b200ace470029002600480028053000c17e8317046624c406c93768027350c0014005800a004c032805300c2010c0184013800a018400986e5116a2d6473580651b361b9445a8b59015e00bc6584013800a0184009807100a6011c03280290dd222ec45988bd1ade2fdc6058d3901662c1c34a8017009e027c2e781aa8053004c029804700e20014030803d0dc622d445d88bd173a35bc5fb8ab71a7202f46ac80de8027000c014802d00fe1b8c45a8b59004639a401986670e1a173c01f91d70c0a1244009402d8dc622d45ac80aa8053000c002806106d61b8c45a8b2516b202ac105888b05b600cc333860b08122db47b189ee8047000c1b082f50d1e23ec073820501aa4594010c50d08464b0200acb592939001600a80050022005a00ecaa128cd005600280111591004e58d8039084d00462e7800d9a96000a002c0050022008c02886e311662c5c0518e84800b0034002801100a6008c028803d00aa1b8445988bf162e1dd42c8910f01b6023c009802080231b8c45a8b9d16b22fc4a4793610022170445a8b59006619cc33a88bd1a7222cc58b88bb156e341406e80330eba08fa008cd811401001600e807100a6008c028803d0b821b8c45d88b3117e2adc58b877501ba00ec88784010022001400a805e8023004400b401d803a1b8c45a88bb156e22cc58b88bd1a7200146c0801f973a2fc45ac89f7140227d44d5803b28f20e840df875d0b6d001600180050d1d007637188b516b203948c98e470023000c1af82f51ca61b7480188ad016e043410080c102e20132006c2ff000700340c48003001a021c0088093001a021c034801106920334001834b010204bc0be800100b50046001800d002205f403286c100310046008872d001a03b400680030b9a18fc5ea86950312003404380691f6a45c2006c045003a005c00e8131001a000c37188b3162e00a400f80510b9a1a9c0258f370c6600b419a93a28053000c00f808300a1007e001802301721f246ad401d826200a40988061073e1b8c45a88b3117e2d645d18fb5162e1dd40cb89fb1402032400f80588007000c030801d00ce025c03d8ab10169019e00e800300ca00ae6cd8018803b000c0158131001a0184033801d00a6011c011804f184e0e2417584e71eee22d445d88b3117e005c0398ba310022fdc60587750b9e027c84d813f0232079c305840901c2163c22e858b014e045c0ba4067803a000c03280439b36005a00ec0030056309c02188b48007017400e80b500f61a5c001405980f20164045840129920922013c0a3009e014c01380b0803b0074022c6e1116a2d640488066803b02ec02880530dc222d44598ba310022c5c06d80d101a60112008c00d00ee00440308069016a01044688669010e0074080909f03de00640328069016a19a4030807d00f642dc075407d80c201a402088cb15f6234c6b788d119ae19a406285c1015a12940c482eb00fa1d0c24b87e1013900460068087019e237400840cf80d23ed40c44011801a05f40438011031201a47da83bd1d0a204c80480ce8007000c08240eb800606da007c00f17fd0396001931e8063000c0184063801e018a016c0030059038e001813881c3000c9cc40dd801e24a206dc00f113d035e0078a7681ab000c8f640d3801e2d6a068c00f28e9032e0078b5c8193003c3b640c7801e0e1205fc0031f4102f600186b68177003c47640b980064d2a057c003298502b6007825a8157003ca9240a980061ae2052c00328d1028e00192d68143000c07c409d801e0ad204dc00f21f902460079430811f000c9d6408d80064c42045c00f220901f60078f3880f3003c4154073801e216a038c003124d01b6007873680d3000c0504067800627aa032c0030139017e00189bc80ab000c508405380062912028c00314b5013e0018a20809b000c1da403d800628ea019c00f0e1d009600189d48047000c4ff400d8006003c0118003001a009452280551481009600180250236018400686e3116a22ec45e8b9d1ade2fdc55b8d3917e200cc529913501bd00ce01280610dc622d45ac804127e10096001800d21aa00945228a410cd200ca012c00f0006003437188b5173a2fc445f877511662c5c45d8ab71ade435402e80110b8224a401d8b5b072a0f743e680252b2e294c5d08ef50c2e01442bb92d700f20e744c4809b1e263e82012c00f16b2424c02c8782801b000c007800d14764c0c5af400d804a018401e86e3116a2d640208025009a005c37188b31816020c0018061144202e4006404d80061b8c0128061149a17543538631000622cc6058a21001a10c403886328097000c21886a70baa22cc60588b51002046c0308a21209e199470b82690aee382c1db89ff001e0bac5a140478006294a012c05d004a011c02586e3116a3ed44fa404b801e009401e8d13008f003c01e80250dc622d44598ba310022c5c882876d16b6011603e87e50006003c4ff93ad017900f6001800f004a43dc5294033801e32d2014c6e3116a2d6488c40258006003c4f089eb13ce19a437188b516b2128a008c003001e004403b80a1016a0ab4048401f801e) (ReplayFast.packedGroup 4 0xd1c073868f11f60a8406a804d02ee002c7798e490041002e0018005005e00260018005068e002c17a800f00122fe44a2808d02f6458c213895502790026001800500160bd41a38015045a49645df84a906a606a41e6802d0012468c0448016801f000c002800b068e003c1058bf9128a02941fc80e90092021443c804c801f000c002800b068e0bd44818015045a49645df83b709520d4c0d4802d013246543708085089a003c459938d064602242bb8b17011a035423e806b025900561ac80be8017000c002834705ea002c109812f0f6e08b492c8bbf09520d4c31d9339003a002401e80551112013a004c003000a0d1c17a87b70dc222d40048014803b000c34788fb01aa4a02005c003003e002c1058bf9020e0294061860b0812017437088b511662c9458b84fd0039002e072805d0dc20ef445a88bb1166003c5ac8ab7162e15dc005809a803f000c17a8113000e222c02e8027003e00c2005c00300ba00141a382f51e360edc03680a90016565201ac0e3007900a678d80570952375c0848b61005100ce1ab89c4804b0d5c012401b823e006c0a080048043008409b402f81ee2d3a00dc003000a2d3c0c5805705fa006c2548dd71209007e00186e1116a22ec45988bd16b22adc58b8d39003e497447d401f800a0d6400f802f137d)) (q (ReplayFast.packedGroup 3 0x1c012803305ea032c0078387041a081404a8075006e3742006c0030012001c65980228013000c003800900c200141a3820b11160b6c006805517f202942708190801f000c0048061000a0d1c06586e1070e22d41948b250a4100360018007128a0e1c0654007800e0014012800b98fa02aa003c00900c2001c37088b5164a2d640558034800f000c17a868f11f6001c04680d501fa46140064009800a0d1c0048b4f023e0094005800f0066005400b801b00060bd4014401ba296137c3708151116a22cc5ac8b171816031c06b82b6802f002400283571385005600280090035003e1ab89d08017000c0028009169e) (q (ReplayFast.packedGroup 2 0x1ec03b85c10cd2010446888d311aa303c66b8d6f1a7213640078097000200242529143195a018c0898174801f000c032802b0141003600880188017000c05a4009800600045538080800f000c00c400580d2000e0018005000e0bd400487ff027900260058007000a0d6402f400780060014004800d068e) (ReplayFast.packedGroup 0 0xe004c001800d000a000c00580a100c2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h48 h52 h53 h58 h59 h64 h91 h93 h96 h100 h105 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z876,(R Z4089 u93 93),Z876,Z876⟩,(R u65 Z1679 65),Z2583⟩,⟨⟨(R u71 Z302 71),Z3782,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1065 6),(R u6 Z1909 6),Z2786⟩,⟨⟨(R u91 Z503 91),Z3908,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1272,Z2156,(R u57 Z3112 57)⟩,⟨⟨Z682,Z3994,Z682,Z682⟩,Z1452,(R u48 Z2387 48),Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z923 u27 27),Z4130,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1725,Z2623⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3831,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1100 70),Z1958,Z2823⟩,⟨⟨(R Z551 u44 44),(R Z3932 u120 120),(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1317 u122 122),Z2205,Z3204⟩,⟨⟨(R u71 Z721 71),Z4012,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1496 32),Z2424,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z959,(R Z4154 u120 120),Z959,Z959⟩,Z1763,Z2682⟩,⟨⟨(R Z417 u105 105),Z3866,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1144 71),(R u71 Z2002 71),Z2875⟩,⟨⟨Z579,Z3948,Z579,Z579⟩,(R (R u91 Z1372 91) u123 123),(R Z2297 u46 46),Z3246⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4032,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1544 32),(R u57 Z2490 57),Z3467⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3735,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1000,(R (R (R u36 Z1825 36) u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z457,Z3884,Z457,Z457⟩,Z1186,(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z3972 u120 120),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1404 91),Z2361,Z3321⟩,⟨⟨(R u65 Z835 65),Z4056,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 Z1610 32) u64 64),Z2541,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3609,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z4117,Z884,Z884⟩,Z1693,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3787,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1073 6),(R u6 Z1921 6),Z2797⟩,⟨⟨(R u91 Z510 91),Z3918,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1286,(R (R Z2166 u105 105) u122 122),(R Z3129 u53 53)⟩,⟨⟨(R u7 Z694 7),Z3998,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1482 32),(R u48 Z2392 48),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3645,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z929 91),(R Z4135 u53 53),(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1742 u100 100),Z2630⟩,⟨⟨(R u1 Z373 1),Z3837,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,(R u7 Z1968 7),Z2844⟩,⟨⟨Z556,Z3936,Z556,Z556⟩,(R Z1321 u122 122),(R (R Z2220 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4016,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1506,(R Z2430 u112 112),Z3432⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3708,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z975 u52 52),(R (R Z4158 u53 53) u120 120),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1786,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z428,Z3872,Z428,Z428⟩,(R u71 Z1152 71),(R u48 Z2013 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R u32 Z1386 32),(R Z2301 u46 46),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4039,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1578 91),(R u57 Z2503 57),Z3498⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3758,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1004,(R (R Z1876 u5 5) u53 53),Z2764⟩,⟨⟨Z466,Z3896,Z466,Z466⟩,Z1216,(R u57 Z2078 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3976,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1411 91),Z2372,Z3327⟩,⟨⟨Z847,Z4060,Z847,Z847⟩,Z1640,(R (R Z2563 u52 52) u58 58),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4121,Z894,Z894⟩,Z1699,Z2607⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3817,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1079,(R u70 Z1938 70),(R Z2803 u120 120)⟩,⟨⟨Z522,Z3922,Z522,Z522⟩,(R Z1294 u58 58),Z2188,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4004,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2396,Z3386⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z937,Z4139,Z937,Z937⟩,Z1746,Z2639⟩,⟨⟨(R u1 Z383 1),Z3854,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),(R u7 Z1977 7),Z2849⟩,⟨⟨Z563,Z3940,Z563,Z563⟩,(R u91 Z1353 91),Z2259,Z3227⟩,⟨⟨Z739,Z4023,Z739,Z739⟩,(R (R Z1529 u93 93) u96 96),(R u48 Z2444 48),Z3437⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3715,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,(R Z4162 u120 120),Z980,Z980⟩,(R Z1796 u100 100),Z2727⟩,⟨⟨Z437,Z3876,Z437,Z437⟩,Z1158,(R u48 (R u36 Z2022 36) 48),(R u57 Z2925 57)⟩,⟨⟨Z613,Z3962,Z613,Z613⟩,Z1390,Z2311,Z3291⟩,⟨⟨(R u1 Z811 1),(R Z4044 u120 120),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1592 32),(R u121 Z2522 121),Z3508⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3762,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1034,Z1886,Z2768⟩,⟨⟨Z472,Z3900,Z472,Z472⟩,(R u57 Z1234 57),Z2086,Z3098⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R Z2378 u112 112),Z3335⟩,⟨⟨Z856,(R Z4080 u93 93),Z856,Z856⟩,(R u1 Z1650 1),Z2568,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z4126,Z902,Z902⟩,(R u36 Z1707 36),(R Z2617 u52 52)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3827,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1093 70),(R u70 Z1949 70),Z2812⟩,⟨⟨Z532,Z3928,Z532,Z532⟩,Z1301,(R (R Z2194 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z709,(R Z4008 u120 120),Z709,Z709⟩,Z1491,Z2419,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4150,Z951,Z951⟩,(R u36 Z1752 36),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3861,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1127 7),(R u71 Z1994 71),(R Z2857 u120 120)⟩,⟨⟨Z575,Z3944,Z575,Z575⟩,(R u91 Z1362 91),(R (R Z2274 u100 100) u112 112),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u32 Z751 32),(R Z4028 u120 120),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1536 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3445⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3721,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,Z4166,Z993,Z993⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2742⟩,⟨⟨Z450,Z3880,Z450,Z450⟩,(R u32 Z1174 32),(R (R Z2061 u112 112) u120 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z631 u69 69) u93 93),Z3968,(R (R Z631 u69 69) u93 93),(R (R Z631 u69 69) u93 93)⟩,(R u32 Z1394 32),(R Z2326 u125 125),Z3317⟩,⟨⟨(R u65 Z828 65),(R Z4049 u93 93),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1601 32),(R u121 Z2529 121),Z3514⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3775,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1056 u69 69) u93 93),Z1895,(R Z2777 u53 53)⟩,⟨⟨Z481,Z3904,Z481,Z481⟩,(R u121 Z1252 121),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3984,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1440,(R u48 Z2383 48),Z3351⟩,⟨⟨Z866,(R (R Z4085 u53 53) u93 93),Z866,Z866⟩,Z1661,Z2574,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z4113,Z878,Z878⟩,(R u65 Z1682 65),Z2586⟩,⟨⟨(R u71 Z303 71),Z3783,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1067 6),(R u6 Z1912 6),Z2787⟩,⟨⟨Z504,(R Z3911 u93 93),Z504,Z504⟩,Z1275,Z2158,(R u57 Z3117 57)⟩,⟨⟨Z686,Z3995,Z686,Z686⟩,Z1453,(R u48 Z2388 48),Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3635,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4131,Z925,Z925⟩,Z1727,Z2624⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3832,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1102 70),(R u7 Z1962 7),Z2824⟩,⟨⟨(R Z552 u44 44),Z3933,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1318 u122 122),Z2214,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4013,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1497 32),Z2425,Z3424⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨Z963,Z4155,Z963,Z963⟩,Z1772,Z2688⟩,⟨⟨Z421,Z3868,Z421,Z421⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z580,(R Z3951 u93 93),Z580,Z580⟩,(R (R u91 Z1373 91) u123 123),(R Z2298 u46 46),Z3247⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4034 u93 93),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1549,(R u57 Z2496 57),Z3488⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3737,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1001,Z1852,(R Z2751 u125 125)⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,Z1190,(R u57 Z2072 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3973,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1405 91),Z2362,Z3323⟩,⟨⟨(R u65 Z837 65),Z4057,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 Z1611 32) u64 64),Z2551,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,(R Z4118 u53 53),Z886,Z886⟩,(R u36 Z1695 36),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1074 6),(R u6 Z1924 6),(R Z2800 u120 120)⟩,⟨⟨(R u91 Z512 91),Z3919,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1291 u58 58),(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨⟨(R u7 Z695 7),Z4001,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1483 32),Z2393,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,(R Z4136 u120 120),Z931,Z931⟩,(R Z1743 u100 100),Z2632⟩,⟨⟨(R u1 Z377 1),Z3839,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1113 7),(R u7 Z1971 7),Z2845⟩,⟨⟨Z557,Z3937,Z557,Z557⟩,(R u91 Z1349 91),(R (R Z2222 u105 105) u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z730 71),(R Z4018 u93 93),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,(R Z2431 u112 112),Z3433⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3710,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z976 u52 52),(R Z4159 u53 53),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1789,(R Z2697 u100 100)⟩,⟨⟨Z431,Z3873,Z431,Z431⟩,(R u71 Z1153 71),(R u48 (R u36 Z2016 36) 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3959,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1387 32),Z2302,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4041,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1579 91),(R Z2511 u53 53),Z3500⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3759,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1006,Z1880,Z2765⟩,⟨⟨Z468,Z3897,Z468,Z468⟩,(R u57 Z1223 57),(R u57 Z2080 57),Z3095⟩,⟨⟨(R Z656 u46 46),Z3977,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1415,Z2374,Z3328⟩,⟨⟨Z849,Z4061,Z849,Z849⟩,(R u1 Z1644 1),(R (R Z2565 u52 52) u58 58),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z4122,Z895,Z895⟩,Z1701,Z2613⟩,⟨⟨Z315,Z3823,Z315,Z315⟩,(R u70 Z1086 70),(R u70 Z1940 70),(R Z2805 u120 120)⟩,⟨⟨Z527,Z3925,Z527,Z527⟩,(R Z1295 u58 58),(R (R Z2191 u44 44) u59 59),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4005 u53 53),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2398,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z939 91),Z4147,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u36 Z1748 36),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z385 1),Z3858,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1122 7),(R u7 Z1978 7),Z2850⟩,⟨⟨Z568,Z3941,Z568,Z568⟩,(R u91 Z1354 91),Z2265,Z3231⟩,⟨⟨(R u32 Z745 32),Z4025,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1530 u93 93) u96 96),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3439⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3716,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z981,(R Z4163 u120 120),Z981,Z981⟩,(R Z1797 u100 100),Z2729⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,Z1163,(R u36 Z2023 36),(R u57 Z2926 57)⟩,⟨⟨Z619,Z3965,Z619,Z619⟩,Z1391,Z2317,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z821 65),Z4045,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1593 32),(R u121 Z2523 121),Z3509⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3763,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1037,Z1889,Z2770⟩,⟨⟨Z473,Z3901,Z473,Z473⟩,(R u57 Z1235 57),Z2117,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3981,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1427 u96 96),(R Z2379 u112 112),Z3337⟩,⟨⟨Z858,(R Z4081 u93 93),Z858,Z858⟩,(R u1 Z1653 1),Z2570,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,(R Z4127 u53 53),Z905,Z905⟩,Z1710,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3828,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1095 70),(R u70 Z1950 70),Z2813⟩,⟨⟨Z533,(R Z3929 u53 53),Z533,Z533⟩,Z1303,(R (R Z2195 u44 44) u59 59),Z3198⟩,⟨⟨(R u71 Z714 71),Z4009,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),Z2420,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4151,Z952,Z952⟩,(R u36 Z1754 36),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3862,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),(R u71 Z1997 71),Z2862⟩,⟨⟨Z576,Z3945,Z576,Z576⟩,(R u91 Z1365 91),(R (R Z2275 u100 100) u112 112),(R Z3235 u64 64)⟩,⟨⟨(R u48 Z752 48),Z4029,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1537 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3722,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z4167,Z995,Z995⟩,(R (R u36 Z1821 36) u44 44),Z2745⟩,⟨⟨Z451,Z3881,Z451,Z451⟩,Z1176,(R (R (R Z2062 u100 100) u112 112) u120 120),(R u121 Z2943 121)⟩,⟨⟨(R (R Z632 u69 69) u93 93),(R Z3969 u53 53),(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,Z1395,(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1604 32),(R u121 Z2531 121),Z3515⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3776,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,(R Z1900 u69 69),(R Z2778 u53 53)⟩,⟨⟨(R Z495 u27 27),Z3905,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 (R u91 Z1257 91) 121),(R (R Z2141 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R u70 Z676 70),(R Z3987 u93 93),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1449,(R u48 Z2384 48),Z3352⟩,⟨⟨Z868,(R (R Z4086 u93 93) u120 120),Z868,Z868⟩,(R u65 Z1670 65),Z2577,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z4114,Z880,Z880⟩,(R u65 Z1685 65),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z308 71),Z3784,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1069 6),(R u6 Z1915 6),Z2788⟩,⟨⟨(R u91 Z506 91),(R Z3912 u93 93),(R u91 Z506 91),(R u91 Z506 91)⟩,Z1277,Z2161,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z688 7),Z3996,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1454,(R u48 Z2389 48),Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3642,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z926 91),Z4133,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1736,Z2626⟩,⟨⟨Z368,Z3833,Z368,Z368⟩,(R u70 Z1103 70),(R u7 Z1965 7),(R Z2832 u53 53)⟩,⟨⟨(R Z553 u44 44),Z3934,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1319 u122 122),(R (R Z2217 u105 105) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4014,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2427,Z3425⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3706,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z973 u52 52),Z4156,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1783,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z424,Z3870,Z424,Z424⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z590,(R Z3952 u93 93),Z590,Z590⟩,(R (R u91 Z1374 91) u123 123),(R Z2299 u46 46),Z3257⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4037,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1550,(R u57 Z2497 57),Z3489⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3739,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1002,Z1853,(R Z2752 u125 125)⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,(R (R Z1213 u96 96) u120 120),(R u57 Z2074 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3974,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1409 91),Z2363,Z3324⟩,⟨⟨Z840,(R Z4058 u53 53),Z840,Z840⟩,(R (R u32 Z1612 32) u64 64),Z2560,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,(R Z4119 u120 120),Z889,Z889⟩,(R u36 Z1696 36),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3791,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1076 6),(R Z1926 u46 46),(R Z2801 u120 120)⟩,⟨⟨(R u91 Z516 91),Z3920,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1292 u58 58),(R (R Z2168 u105 105) u122 122),Z3167⟩,⟨⟨(R u7 Z697 7),Z4002,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1484 32),Z2394,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z933 91),Z4137,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1744,Z2633⟩,⟨⟨(R u1 Z379 1),Z3840,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1116 7),(R u7 Z1973 7),Z2846⟩,⟨⟨Z560,Z3938,Z560,Z560⟩,(R u91 Z1350 91),Z2252,Z3211⟩,⟨⟨(R u71 Z732 71),Z4021,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,(R Z2432 u112 112),Z3434⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3712,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),(R Z4160 u53 53),(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1794 u100 100),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z433,Z3874,Z433,Z433⟩,(R u71 Z1155 71),(R u36 Z2017 36),(R u57 Z2923 57)⟩,⟨⟨(R Z602 u5 5),Z3960,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1388 32),Z2304,(R Z3261 u125 125)⟩,⟨⟨(R u1 Z802 1),Z4042,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1584 u93 93) u96 96),(R u121 Z2516 121),Z3501⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3760,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1009,Z1883,Z2766⟩,⟨⟨Z469,Z3898,Z469,Z469⟩,(R u57 Z1225 57),(R u57 Z2081 57),Z3096⟩,⟨⟨(R u70 Z661 70),Z3978,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R Z2376 u112 112),Z3331⟩,⟨⟨Z850,Z4062,Z850,Z850⟩,(R u1 Z1647 1),(R Z2566 u58 58),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z4123,Z896,Z896⟩,(R u36 Z1704 36),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3825,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1089 70),(R u70 Z1941 70),Z2806⟩,⟨⟨Z528,Z3926,Z528,Z528⟩,Z1297,(R Z2192 u44 44),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z4006 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,Z2399,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z942 91),(R Z4148 u53 53),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u36 Z1749 36),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3859,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R u71 Z1988 71),(R Z2855 u120 120)⟩,⟨⟨Z569,Z3942,Z569,Z569⟩,(R u91 Z1359 91),(R (R Z2270 u100 100) u112 112),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u48 Z746 48),Z4026,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1531 u93 93) u96 96),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3441⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3718,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,(R Z4164 u120 120),Z986,Z986⟩,(R u36 Z1800 36),Z2732⟩,⟨⟨Z442,Z3878,Z442,Z442⟩,(R u32 Z1168 32),(R u48 Z2025 48),(R u57 Z2927 57)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3966,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u32 Z1392 32),(R (R Z2323 u105 105) u125 125),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z824 65),Z4046,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1595 32),(R u121 Z2525 121),Z3510⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3764,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1043,Z1890,Z2771⟩,⟨⟨Z474,Z3902,Z474,Z474⟩,(R u121 (R u91 Z1246 91) 121),Z2126,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3982,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,(R Z2381 u112 112),Z3339⟩,⟨⟨Z860,(R Z4083 u93 93),Z860,Z860⟩,(R u1 Z1656 1),Z2571,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,(R Z4128 u120 120),Z911,Z911⟩,Z1718,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3829,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1097 70),(R u70 Z1951 70),Z2814⟩,⟨⟨Z539,(R Z3930 u53 53),Z539,Z539⟩,Z1307,Z2201,Z3199⟩,⟨⟨(R u71 Z717 71),Z4010,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),Z2421,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z4152,Z954,Z954⟩,Z1758,Z2675⟩,⟨⟨(R u65 Z408 65),Z3863,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1130 7),(R u71 Z1999 71),Z2863⟩,⟨⟨Z577,Z3946,Z577,Z577⟩,(R (R u91 Z1370 91) u123 123),Z2276,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4030,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1538 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3454⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3724,(R u70 Z271 70),(R u70 Z271 70)⟩,Z998,(R (R (R u36 Z1823 36) u44 44) u52 52),(R Z2747 u125 125)⟩,⟨⟨Z453,Z3882,Z453,Z453⟩,(R u32 Z1178 32),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z633,(R Z3970 u53 53),Z633,Z633⟩,(R Z1399 u27 27),(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨⟨(R u65 Z832 65),Z4053,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1608 32),(R u121 Z2532 121),Z3517⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3778,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1060 6),(R Z1901 u69 69),Z2784⟩,⟨⟨(R Z498 u27 27),Z3906,(R Z498 u27 27),(R Z498 u27 27)⟩,(R u121 (R u91 Z1258 91) 121),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z677 70),(R Z3988 u93 93),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1450,(R u48 Z2385 48),Z3353⟩,⟨⟨Z873,(R Z4087 u93 93),Z873,Z873⟩,(R u65 Z1673 65),Z2579,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4116,Z882,Z882⟩,(R Z1687 u105 105),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z309 71),Z3786,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1071 6),(R u6 Z1918 6),Z2796⟩,⟨⟨Z507,Z3917,Z507,Z507⟩,Z1283,(R (R Z2164 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z691 7),Z3997,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R u48 Z2390 48),Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3644,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4134,Z928,Z928⟩,(R Z1741 u100 100),Z2627⟩,⟨⟨(R u1 Z370 1),Z3835,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R u7 Z1967 7),Z2843⟩,⟨⟨Z555,Z3935,Z555,Z555⟩,(R Z1320 u122 122),(R (R Z2219 u105 105) u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4015,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,(R Z2429 u112 112),Z3427⟩⟩,⟨⟨⟨Z162,Z3707,Z162,Z162⟩,⟨(R Z974 u52 52),Z4157,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1784,(R Z2695 u120 120)⟩,⟨⟨Z425,Z3871,Z425,Z425⟩,(R u71 Z1150 71),Z2005,(R Z2883 u64 64)⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,Z1375,(R Z2300 u46 46),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4038,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1560 u27 27),(R u57 Z2502 57),Z3491⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3756,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1003,(R (R Z1875 u5 5) u53 53),Z2753⟩,⟨⟨Z463,Z3895,Z463,Z463⟩,(R (R Z1214 u96 96) u120 120),(R u57 Z2076 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3975,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1410 91),Z2365,Z3325⟩,⟨⟨Z845,(R Z4059 u120 120),Z845,Z845⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z4120,Z892,Z892⟩,Z1698,Z2594⟩,⟨⟨(R u71 Z313 71),Z3792,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1077 6),(R u70 Z1935 70),(R Z2802 u120 120)⟩,⟨⟨(R u91 Z519 91),Z3921,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1293 u58 58),Z2170,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4003,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1485 32),Z2395,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3653,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z935 91),Z4138,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1745 u100 100),Z2636⟩,⟨⟨(R u1 Z382 1),Z3841,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1118 7),(R u7 Z1976 7),Z2847⟩,⟨⟨Z562,Z3939,Z562,Z562⟩,(R u91 Z1351 91),Z2253,Z3225⟩,⟨⟨Z735,Z4022,Z735,Z735⟩,(R (R Z1528 u93 93) u96 96),(R Z2433 u112 112),Z3436⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3713,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,(R Z4161 u53 53),Z979,Z979⟩,(R Z1795 u100 100),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z434,Z3875,Z434,Z434⟩,(R u71 Z1156 71),(R u48 Z2019 48),(R u57 Z2924 57)⟩,⟨⟨Z610,Z3961,Z610,Z610⟩,Z1389,Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z806 1),(R Z4043 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1590 32),(R u121 Z2519 121),Z3505⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3761,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1027 u5 5) u53 53),Z1884,Z2767⟩,⟨⟨Z471,Z3899,Z471,Z471⟩,(R u57 Z1226 57),(R u57 Z2083 57),Z3097⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R Z2377 u112 112),Z3333⟩,⟨⟨Z854,(R Z4079 u93 93),Z854,Z854⟩,(R u1 Z1649 1),(R (R Z2567 u52 52) u58 58),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4125,Z898,Z898⟩,(R u36 Z1705 36),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3826,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1091 70),(R u70 Z1946 70),Z2811⟩,⟨⟨Z529,Z3927,Z529,Z529⟩,Z1300,(R (R Z2193 u44 44) u59 59),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u7 Z706 7),(R Z4007 u120 120),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,Z2401,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3660,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,(R Z4149 u120 120),Z947,Z947⟩,(R u36 Z1751 36),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3860,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R u71 Z1993 71),(R Z2856 u120 120)⟩,⟨⟨Z574,Z3943,Z574,Z574⟩,(R u91 Z1360 91),(R (R Z2271 u100 100) u112 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4027 u53 53),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1534,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3719,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z987,Z4165,Z987,Z987⟩,(R u36 Z1803 36),Z2738⟩,⟨⟨Z443,Z3879,Z443,Z443⟩,(R u32 Z1172 32),(R u48 (R u36 Z2028 36) 48),(R u57 Z2928 57)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3967,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u32 Z1393 32),(R (R Z2325 u105 105) u125 125),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z826 65),Z4047,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1599 32),(R u121 Z2528 121),Z3512⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3773,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1051 u69 69) u93 93),Z1892,(R Z2776 u53 53)⟩,⟨⟨Z478,Z3903,Z478,Z478⟩,(R u121 Z1251 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3983,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1438,Z2382,Z3341⟩,⟨⟨Z863,(R Z4084 u93 93),Z863,Z863⟩,(R u1 Z1659 1),Z2573,Z3568⟩⟩⟩,⟨⟨⟨⟨Z35,Z3629,Z35,Z35⟩,⟨(R Z919 u27 27),Z4129,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1724,Z2621⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3830,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1099 70),Z1952,Z2815⟩,⟨⟨(R Z550 u44 44),(R Z3931 u120 120),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1312,Z2203,Z3200⟩,⟨⟨(R u71 Z720 71),Z4011,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),Z2422,Z3418⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,(R Z4153 u53 53),Z957,Z957⟩,Z1760,Z2677⟩,⟨⟨(R u65 Z411 65),Z3864,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),(R u71 Z2000 71),Z2869⟩,⟨⟨Z578,Z3947,Z578,Z578⟩,(R (R u91 Z1371 91) u123 123),Z2289,Z3245⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4031,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1543 32),Z2488,Z3462⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3733,(R u70 Z272 70),(R u70 Z272 70)⟩,Z999,(R (R (R u36 Z1824 36) u44 44) u52 52),(R Z2748 u125 125)⟩,⟨⟨Z454,Z3883,Z454,Z454⟩,(R u32 Z1181 32),(R u57 Z2067 57),Z3052⟩,⟨⟨(R u6 Z635 6),(R Z3971 u120 120),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1403 91),Z2360,Z3320⟩,⟨⟨(R u65 Z834 65),Z4054,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 Z1609 32) u64 64),Z2537,Z3519⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3780,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1063 6),Z1905,Z2785⟩,⟨⟨(R Z500 u27 27),Z3907,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1269,Z2154,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z679 70),Z3993,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1451,(R u48 Z2386 48),Z3372⟩,⟨⟨Z875,(R Z4088 u93 93),Z875,Z875⟩,(R u65 Z1676 65),Z2580,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
