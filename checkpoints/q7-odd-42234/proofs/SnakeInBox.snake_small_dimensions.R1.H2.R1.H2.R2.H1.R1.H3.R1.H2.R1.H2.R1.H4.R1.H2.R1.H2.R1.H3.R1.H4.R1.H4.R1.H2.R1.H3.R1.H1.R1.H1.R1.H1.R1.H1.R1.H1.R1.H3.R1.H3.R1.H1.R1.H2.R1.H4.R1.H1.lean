import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2115874 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 14631370824) (lf 6912598055) (lf 6912598055)) (lf 47834057990211) (lf 136904835915945)) (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 7315497029) (lf 69826572574823)) (node (node (lf 963853893275631750) (lf 12482723845) (lf 963853893275631750) (lf 963853893275631750)) (lf 1387141674136125460) (lf 122610110881991) (lf 2039929)) (node (node (lf 10805829783) (lf 14362484822) (lf 10805829783) (lf 10805829783)) (lf 851282596235411612) (lf 193520556818464) (lf 3227913))) (node (node (node (lf 73733) (lf 3408193) (lf 73733) (lf 73733)) (node (lf 97318121824421) (lf 15034171488) (lf 97318121824421) (lf 97318121824421)) (lf 7896134315035445444742) (lf 9150666052579047833768)) (node (node (lf 1319057) (lf 3342701) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 6375989319) (lf 132507192090831)) (node (node (lf 7969714099905612644488) (lf 16107044869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228177943) (lf 136903761928345) (lf 17248919741)) (node (node (lf 6509830169) (lf 17046839422) (lf 6509830169) (lf 6509830169)) (lf 8523341855) (lf 15504023779) (lf 3178773))) (node (node (node (lf 1630343) (lf 3424585) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034107016) (lf 16644866168) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119311039013063) (lf 1071986469458690250)) (node (node (lf 12013723795) (lf 3506547) (lf 12013723795) (lf 12013723795)) (lf 7583703087) (lf 62127843434569) (lf 8855513644349823500462)) (node (node (lf 120409073901723) (lf 12483354682) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 1826911) (lf 140754603065534)) (node (node (lf 12013838499) (lf 109962437656616) (lf 12013838499) (lf 12013838499)) (lf 1597507) (lf 128108474179749) (lf 3391773))) (node (node (node (lf 1286289) (lf 3490133) (lf 1286289) (lf 1286289)) (lf 1053944579064422562) (lf 8560262142083443753096) (lf 130307900350669)) (node (node (lf 810733704834072708) (lf 3441023) (lf 810733704834072708) (lf 810733704834072708)) (lf 3959857203) (lf 5839151171) (lf 141303419363505)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 140202833862815) (lf 3195139)) (node (node (lf 125905692598437) (lf 126455917625396) (lf 125905692598437) (lf 125905692598437)) (lf 5167947843) (lf 128108608643271) (lf 3506473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 128656283091016) (lf 127005338427555) (lf 127005338427555)) (lf 98531217785703672605851654) (lf 132506789388457)) (node (node (lf 1433735) (lf 3408231) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 15906480331) (lf 69826572574767)) (node (node (lf 18143619768341) (lf 14362001413) (lf 18143619768341) (lf 18143619768341)) (lf 101716973740181) (lf 122060287959190) (lf 3080313)) (node (node (lf 12819095707) (lf 15033573472) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 15101321433) (lf 3195149))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 16107913328) (lf 101716705222821) (lf 101716705222821)) (lf 44535120453701) (lf 61030211084331)) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 14027448519) (lf 132507192058031)) (node (node (lf 7969822190145161560200) (lf 17046683653) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170428463366166) (lf 1117015867454455960) (lf 2089087)) (node (node (lf 1008894837821472912) (lf 109961363914776) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139650796044462) (lf 15772475619) (lf 3211543))) (node (node (node (lf 79791760533807327459983364) (lf 3195211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 136354877866086) (lf 58827831861283) (lf 58827831861283)) (lf 119311039013061) (lf 1071985919098699946)) (node (node (lf 1677893651) (lf 3408249) (lf 1677893651) (lf 1677893651)) (lf 7583703081) (lf 62128917192781) (lf 1974385)) (node (node (lf 1286173) (lf 14362402902) (lf 1286173) (lf 1286173)) (lf 105016045559987) (lf 69825498701903) (lf 17249067257)) (node (node (lf 12013887651) (lf 15302197288) (lf 12013887651) (lf 12013887651)) (lf 5033746499) (lf 1062975421309026468) (lf 3359011))) (node (node (node (lf 1417349) (lf 3424599) (lf 1417349) (lf 1417349)) (lf 4094009387) (lf 129206375243971) (lf 16175177957)) (node (node (lf 47830433718291) (lf 1105925) (lf 47830433718291) (lf 47830433718291)) (lf 417827) (lf 22817685524) (lf 9445818464107210014928)) (node (node (lf 1548445) (lf 17046757502) (lf 1548445) (lf 1548445)) (lf 33539064504365) (lf 140202699612367) (lf 3260675)) (node (node (lf 8412490009117514285188) (lf 139650057355316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907840311491) (lf 1071984270166999206) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 14631485526) (lf 1384489) (lf 1384489)) (lf 127007083520195) (lf 136905372803273)) (node (node (lf 1695919) (lf 3539303) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 1679557) (lf 69826438324303)) (node (node (lf 1261025489527685128) (lf 15033171973) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973625493) (lf 123709622509769) (lf 141303956054201)) (node (node (lf 14966841503) (lf 15436226662) (lf 14966841503) (lf 14966841503)) (lf 1040447) (lf 141302345441441) (lf 3326221))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 101716705222793) (lf 126458870415456) (lf 101716705222793) (lf 101716705222793)) (lf 12101424440460528091144) (lf 13355938164705535475754)) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 14966972619) (lf 131407411994831)) (node (node (lf 1270046982769180699) (lf 1187975) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 136901614280857) (lf 122610245001371) (lf 210015244501054)) (node (node (lf 2885984291) (lf 15302066200) (lf 2885984291) (lf 2885984291)) (lf 4228358177) (lf 15772442787) (lf 3408153))) (node (node (node (lf 7379382255801213173892) (lf 3211601) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 139653681234026) (lf 129204361732267) (lf 129204361732267)) (lf 128106595131529) (lf 1639371844329750572)) (node (node (lf 1946361877) (lf 3506553) (lf 1946361877) (lf 1946361877)) (lf 132503030849705) (lf 132506252353743) (lf 1657386792662171728)) (node (node (lf 2214830101) (lf 15033491552) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 12913153249393488019486) (lf 141304358969569)) (node (node (lf 29140078370853) (lf 136350717116456) (lf 29140078370853) (lf 29140078370853)) (lf 13624713411) (lf 61029808365607) (lf 3162407))) (node (node (node (lf 1679533) (lf 3211615) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 129207314768067) (lf 15906676941)) (node (node (lf 2080563219) (lf 1089553) (lf 2080563219) (lf 2080563219)) (lf 12148170915) (lf 52232641470535) (lf 9445818464106941382832)) (node (node (lf 4228128799) (lf 11275477032) (lf 4228128799) (lf 4228128799)) (lf 11658617006051033448476) (lf 9371954918371161194702) (lf 3416479)) (node (node (lf 2751782947) (lf 123157785346106) (lf 2751782947) (lf 2751782947)) (lf 1026932878448541828) (lf 132506789404901) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508196) (lf 128657222615126) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 118211393151171) (lf 9150666052579048063176)) (node (node (lf 270353) (lf 3178861) (lf 270353) (lf 270353)) (lf 3154468903) (lf 5436465223) (lf 110620845065368920025317422)) (node (node (lf 101715094462601) (lf 15435874309) (lf 101715094462601) (lf 101715094462601)) (lf 846776247694688404) (lf 119311441666201) (lf 140754200232120)) (node (node (lf 6509830175) (lf 16107315312) (lf 6509830175) (lf 6509830175)) (lf 8523341883) (lf 6913024067) (lf 3260687))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 139653010145376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 114912455614661) (lf 131407411962059)) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 16040845519) (lf 140203773452495)) (node (node (lf 120407060603027) (lf 11275395112) (lf 120407060603027) (lf 120407060603027)) (lf 136351858458776) (lf 1794205) (lf 141304358887615)) (node (node (lf 6644129827) (lf 136349643374616) (lf 6644129827) (lf 6644129827)) (lf 175926021685280) (lf 128108474425509) (lf 3162395))) (node (node (node (lf 630801) (lf 3375445) (lf 630801) (lf 630801)) (lf 129205167055019) (lf 7969930299079227113608) (lf 16175177963)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026295952) (lf 8855446076609772716176) (lf 1657386792661942320)) (node (node (lf 10805813403) (lf 15436144742) (lf 10805813403) (lf 10805813403)) (lf 855787295844221082) (lf 140202833862875) (lf 141303956250849)) (node (node (lf 125905424130211) (lf 117659824472116) (lf 125905424130211) (lf 125905424130211)) (lf 15235375299) (lf 1612349146651181094) (lf 3375401))) (node (node (node (lf 647185) (lf 3375457) (lf 647185) (lf 647185)) (lf 11879686315) (lf 1679437) (lf 62129856929895)) (node (node (lf 118207768879251) (lf 11274616837) (lf 118207768879251) (lf 118207768879251)) (lf 837768498751226002) (lf 1540282755446358086) (lf 679987)) (node (node (lf 4228112407) (lf 12483436602) (lf 4228112407) (lf 4228112407)) (lf 12685107373) (lf 9371954918370892693662) (lf 3547567)) (node (node (lf 6912548903) (lf 131953878499386) (lf 6912548903) (lf 6912548903)) (lf 56629748359235) (lf 136905372803303) (lf 3391797))))) (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687883331) (lf 128108608430249)) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 14027432139) (lf 62129856897103)) (node (node (lf 963857191877664902) (lf 12483338298) (lf 963857191877664902) (lf 963857191877664902)) (lf 1387137825643986964) (lf 122609976533143) (lf 3080313)) (node (node (lf 12819112095) (lf 1785873) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 1585320401457250336) (lf 3260681))) (node (node (node (lf 172037) (lf 3440961) (lf 172037) (lf 172037)) (node (lf 101716168335525) (lf 1867994) (lf 101716168335525) (lf 101716168335525)) (lf 8486430125394151096454) (lf 9150666052578913616040)) (node (node (lf 1450129) (lf 3244399) (lf 1450129) (lf 1450129)) (lf 91277957943850287122169894) (lf 7449731143) (lf 132507192090799)) (node (node (lf 7969822190145161576596) (lf 16107217008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 170428463464486) (lf 1117015867454570696) (lf 2105533)) (node (node (lf 87046200935750735069642768) (lf 92369177608216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 15772459235) (lf 3195157))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 17047519358) (lf 1400875) (lf 1400875)) (lf 128107668906183) (lf 1071986469458690218)) (node (node (lf 12013756563) (lf 3539315) (lf 12013756563) (lf 12013756563)) (lf 3288703017) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 120409073868947) (lf 13422362631) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 53332690001999) (lf 140754602934462)) (node (node (lf 15235063971) (lf 117659019165736) (lf 15235063971) (lf 15235063971)) (lf 4765294659) (lf 1062977070778040516) (lf 3178785))) (node (node (node (lf 1417361) (lf 3539285) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 1663051) (lf 130307900350637)) (node (node (lf 810733705035423876) (lf 3473791) (lf 810733705035423876) (lf 810733705035423876)) (lf 3557187619) (lf 5839151123) (lf 141303419347177)) (node (node (lf 1319069) (lf 16643981319) (lf 1319069) (lf 1319069)) (lf 4094124085) (lf 122610245099727) (lf 3219847)) (node (node (lf 125906229469349) (lf 128654940913716) (lf 125906229469349) (lf 125906229469349)) (lf 5167980613) (lf 131407277777095) (lf 3522857)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 131954818023496) (lf 783718705347707014) (lf 783718705347707014)) (lf 98531217821735768159698950) (lf 136904835899593)) (node (node (lf 1695879) (lf 3424615) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 14027432133) (lf 69826438324327)) (node (node (lf 18143619751945) (lf 14362386518) (lf 18143619751945) (lf 18143619751945)) (lf 103915996995749) (lf 118761685827734) (lf 3080313)) (node (node (lf 14966579355) (lf 1867793) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 17248821471) (lf 3244301))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 101716168319113) (lf 16644784248) (lf 101716168319113) (lf 101716168319113)) (lf 40136939708425) (lf 59930565173291)) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 14966989007) (lf 140203907735759)) (node (node (lf 1269787) (lf 17046741118) (lf 1269787) (lf 1269787)) (lf 1396149972701069334) (lf 14967070923) (lf 69826438225983)) (node (node (lf 1008894837687255184) (lf 117657945423896) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139650796044446) (lf 15504007363) (lf 3227927))) (node (node (node (lf 79791760605864921497911300) (lf 3244363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702001000833058) (lf 139653412798566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107132035269) (lf 1941613)) (node (node (lf 29139004465171) (lf 3424633) (lf 29139004465171) (lf 29139004465171)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 2214830107) (lf 1785863) (lf 2214830107) (lf 2214830107)) (lf 105016045559979) (lf 69825498701855) (lf 17249067249)) (node (node (lf 15235113123) (lf 126455112319016) (lf 15235113123) (lf 15235113123)) (lf 5570617411) (lf 1062977070777794724) (lf 3178789))) (node (node (node (lf 1679493) (lf 3473751) (lf 1679493) (lf 1679493)) (lf 7315234859) (lf 129207314784459) (lf 132507057823917)) (node (node (lf 2080579607) (lf 1089543) (lf 2080579607) (lf 2080579607)) (lf 417811) (lf 186922480205844) (lf 9445818464107210014896)) (node (node (lf 1302559) (lf 10200743953) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 140202699612319) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 109963645616186) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125907840344261) (lf 1044962122311188646) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 123159664394326) (lf 26940786663461) (lf 26940786663461)) (lf 118211393167559) (lf 136905372803241)) (node (node (lf 927837191354318982) (lf 3359083) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 15906480325) (lf 69826438324271)) (node (node (lf 1261025489527668744) (lf 15033475168) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846777897163571364) (lf 136904298930391) (lf 136904835801273)) (node (node (lf 8191210140627843104918) (lf 15704342545) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341871) (lf 9445746397715736690848) (lf 3162383))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 128105521225897) (lf 128657893703776) (lf 128105521225897) (lf 128105521225897)) (lf 1477220814650114056) (lf 13355938164155175485482)) (node (node (lf 5570224147) (lf 3482023) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 16040714443) (lf 131407411994799)) (node (node (lf 1270046982769172498) (lf 10200743943) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 136901614182553) (lf 122060489179290) (lf 1720444884026638398)) (node (node (lf 6644080675) (lf 126454038577176) (lf 6644080675) (lf 6644080675)) (lf 4228259873) (lf 8634112179769926238370) (lf 3424537))) (node (node (node (lf 7379454313395251101828) (lf 3244369) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431523) (lf 136355548954736) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013001) (lf 1639370194860736556)) (node (node (lf 3556974613) (lf 3539321) (lf 3556974613) (lf 3556974613)) (lf 132503030833321) (lf 8265082710607389065360) (lf 1657386792662171696)) (node (node (lf 4093911069) (lf 1867783) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 12913288357382309134366) (lf 17249018097)) (node (node (lf 10773096719422698307588) (lf 139649252048936) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 15235326147) (lf 56631493189671) (lf 3211559))) (node (node (node (lf 918828892453732484) (lf 3277151) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 981897982156300482) (lf 15906676909)) (node (node (lf 5838659603) (lf 1187973) (lf 5838659603) (lf 5838659603)) (lf 12148170899) (lf 52232641470487) (lf 9445818463007429755056)) (node (node (lf 6375612447) (lf 12080021521) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 8265145767599913156766) (lf 3449251)) (node (node (lf 56627600613411) (lf 15302344762) (lf 56627600613411) (lf 56627600613411)) (lf 1026932878649892996) (lf 136904835916005) (lf 3260721)))) (node (node (node (node (lf 1597603) (lf 3309885) (lf 1597603) (lf 1597603)) (node (lf 1333088032240467976) (lf 131955757547606) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 127007486173379) (lf 9150666052579048063144)) (node (node (lf 401425) (lf 3195245) (lf 401425) (lf 401425)) (lf 7449468971) (lf 6376005711) (lf 110621361578709332567638062)) (node (node (lf 119307280507017) (lf 15436128358) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163456660) (lf 136903762043033) (lf 136904768684216)) (node (node (lf 2214830105) (lf 16643981329) (lf 2214830105) (lf 2214830105)) (lf 69823216705583) (lf 6913024035) (lf 3293455))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 8560081976655523119240) (lf 15436906598) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502125765) (lf 131407411962027)) (node (node (lf 10403094675) (lf 3391859) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 8781650092566125297862) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 12080021511) (lf 120409073885339) (lf 120409073885339)) (lf 136351858360472) (lf 1843405) (lf 141304358756543)) (node (node (lf 87650737709102135901454371) (lf 139648178307096) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 125909316706469) (lf 3195163))) (node (node (node (lf 630813) (lf 3391829) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 8560226109437932765320) (lf 132507057873101)) (node (node (lf 99516339626131) (lf 3359103) (lf 99516339626131) (lf 99516339626131)) (lf 1080961228892078224) (lf 712787) (lf 1657386792527724592)) (node (node (lf 10537361557) (lf 15704342535) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 123710025195679) (lf 1157564758855909600)) (node (node (lf 125905692565667) (lf 14631206964) (lf 125905692565667) (lf 125905692565667)) (lf 1017924579749298371) (lf 1612345298024710182) (lf 3408169))) (node (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (lf 11611234469) (lf 7315497035) (lf 69826572574827)) (node (node (lf 118208171548823) (lf 11275378728) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 1540282755446358038) (lf 203416228479026)) (node (node (lf 6375596055) (lf 13422362641) (lf 6375596055) (lf 6375596055)) (lf 12685107357) (lf 1843297) (lf 3383707)) (node (node (lf 3154436131) (lf 136351925076026) (lf 3154436131) (lf 3154436131)) (lf 47834058006599) (lf 132506789404873) (lf 3424565))))) (node (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 15302459464) (lf 127004935774371) (lf 127004935774371)) (lf 56630687948871) (lf 136905372803301)) (node (node (lf 1695889) (lf 3539297) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 13758980293) (lf 62129856897071)) (node (node (lf 963857191810515078) (lf 13422362629) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916265447603) (lf 122060287959238) (lf 3080313)) (node (node (lf 14966595743) (lf 1786001) (lf 14966595743) (lf 14966595743)) (lf 516155) (lf 1585320401457250336) (lf 3326217))) (node (node (node (lf 303109) (lf 3473729) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 15436824678) (lf 128104447402149) (lf 128104447402149)) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 7449862223) (lf 140203907735783)) (node (node (lf 7969822186296669536392) (lf 16643981317) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170428463464470) (lf 1008925627905540248) (lf 1941693)) (node (node (lf 725166411895472272) (lf 98966247473176) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866527) (lf 15369789635) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3490121) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 128658296356966) (lf 58827831877675) (lf 58827831877675)) (lf 119310502125705) (lf 1071986469458493610)) (node (node (lf 801725406134829203) (lf 3252619) (lf 801725406134829203) (lf 801725406134829203)) (lf 62125695672361) (lf 53331750395977) (lf 9372026984762097385646)) (node (node (lf 837756402579759250) (lf 13422878792) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 69825498701911) (lf 1153061708313116862)) (node (node (lf 11476983971) (lf 14631108648) (lf 11476983971) (lf 11476983971)) (lf 5570601027) (lf 1062977070778040484) (lf 3211553))) (node (node (node (lf 1679505) (lf 3359063) (lf 1679505) (lf 1679505)) (lf 3288703019) (lf 1486230763086635074) (lf 15906726093)) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 5570600981) (lf 141303419314385)) (node (node (lf 12684861589) (lf 16644104312) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 140202699612375) (lf 3227907)) (node (node (lf 125906229502117) (lf 131953475846196) (lf 125906229502117) (lf 125906229502117)) (lf 11953832472922519257092) (lf 131407143526599) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 1035920284480454790) (lf 136352864600136) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 113812943986883) (lf 136904835899561)) (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 1712333) (lf 61030076833871)) (node (node (lf 1261025489527685140) (lf 1785861) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 99517816152213) (lf 999917878962077846) (lf 141303956185305)) (node (node (lf 12819095703) (lf 1867921) (lf 12819095703) (lf 12819095703)) (lf 516143) (lf 141302345490641) (lf 3260685))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 17047437438) (lf 128105521160357) (lf 128105521160357)) (lf 44535120437257) (lf 61030076801067)) (node (node (lf 3422724115) (lf 3408241) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 16040730831) (lf 140203907735727)) (node (node (lf 32437673631771) (lf 1187847) (lf 32437673631771) (lf 32437673631771)) (lf 101716973658265) (lf 14967070875) (lf 210015244632158)) (node (node (lf 1335331) (lf 14630977560) (lf 1335331) (lf 1335331)) (lf 139650795946142) (lf 15504007331) (lf 3277079))) (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736874783114616866) (lf 131957099724906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128107668906181) (lf 62129722712141)) (node (node (lf 1946329107) (lf 3449251) (lf 1946329107) (lf 1946329107)) (lf 97318524526761) (lf 101553310987325458780586000) (lf 62129856946225)) (node (node (lf 1946378261) (lf 1785991) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 69825364418639) (lf 17249067233)) (node (node (lf 1351717) (lf 128654135607336) (lf 1351717) (lf 1351717)) (lf 6644359235) (lf 1892455) (lf 3195173))) (node (node (node (lf 1417373) (lf 3490135) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 120410416439491) (lf 16175177933)) (node (node (lf 47830836387863) (lf 1106053) (lf 47830836387863) (lf 47830836387863)) (lf 3959840803) (lf 22817570836) (lf 8892402629997261095088)) (node (node (lf 2214846491) (lf 10201735192) (lf 2214846491) (lf 2214846491)) (lf 4094074925) (lf 140202699579599) (lf 3326211)) (node (node (lf 8412526040113556504708) (lf 117660227125306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 918844288368394372) (lf 1071984270166769830) (lf 3440943)))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 15302574166) (lf 22542605918217) (lf 22542605918217)) (lf 127007486189767) (lf 132506789159081)) (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 1941709) (lf 69826438291535)) (node (node (lf 119307280507029) (lf 1867781) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571348) (lf 123709622509721) (lf 140754200363224)) (node (node (lf 1318945) (lf 15704662122) (lf 1318945) (lf 1318945)) (lf 8523341855) (lf 1859683) (lf 3211535))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 128105521160329) (lf 131956428636256) (lf 128105521160329) (lf 128105521160329)) (lf 1477224663142154248) (lf 131407546245323)) (node (node (lf 5570256915) (lf 3506545) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 14966972615) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 10201653272) (lf 120407194837147) (lf 120407194837147)) (lf 101716906541208) (lf 1843419) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 128653061865496) (lf 2886000675) (lf 2886000675)) (lf 4094042145) (lf 130307766132963) (lf 3490073))) (node (node (node (lf 237585) (lf 3293521) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 139654083887216) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906121) (lf 1639371844329504812)) (node (node (lf 3557007381) (lf 3187075) (lf 3557007381) (lf 3557007381)) (lf 797232803100295312) (lf 8855378520966094717072) (lf 13577312605488510795824)) (node (node (lf 4093878293) (lf 1867911) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 123710025195735) (lf 17249018081)) (node (node (lf 95119098552483) (lf 102266661453876) (lf 95119098552483) (lf 95119098552483)) (lf 13624729795) (lf 61029808136231) (lf 3227943))) (node (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (lf 7315234853) (lf 1053955576194228418) (lf 8855504637150434525356)) (node (node (lf 5838725143) (lf 10200743941) (lf 5838725143) (lf 5838725143)) (lf 12550824099) (lf 47834326425623) (lf 811091)) (node (node (lf 2080595991) (lf 12080783412) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 9371954918371161194654) (lf 3482023)) (node (node (lf 3154452519) (lf 126456320278586) (lf 3154452519) (lf 3154452519)) (lf 1630279) (lf 128108608659657) (lf 3309873)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1333091880732508168) (lf 136353804124246) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127008023044291) (lf 8855486620552901755048)) (node (node (lf 663569) (lf 3244397) (lf 663569) (lf 663569)) (lf 4228243495) (lf 7449747535) (lf 132507192090855)) (node (node (lf 119309428007063) (lf 15704342533) (lf 119309428007063) (lf 119309428007063)) (lf 4228276263) (lf 136904298930377) (lf 1153058409375531192)) (node (node (lf 53328528777241) (lf 16644186232) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705567) (lf 7181459523) (lf 3326223))) (node (node (node (lf 1237127) (lf 3375433) (lf 1237127) (lf 1237127)) (node (lf 8560118005452542083208) (lf 15705342058) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128106595147973) (lf 131407411765419)) (node (node (lf 12013707411) (lf 3424627) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 1712209) (lf 9372026984762366017742)) (node (node (lf 102815008776339) (lf 12080701492) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 1843357) (lf 140203773386943)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 175926021586976) (lf 130307766132933) (lf 3244315))) (node (node (node (lf 630829) (lf 3424597) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 8560262138234951729288) (lf 132507057873069)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 680003) (lf 132507192107241)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 846779546229620890) (lf 140202833862871) (lf 3162371)) (node (node (lf 125906229436579) (lf 123157382692916) (lf 125906229436579) (lf 125906229436579)) (lf 1613893) (lf 1612349146650951718) (lf 3424553))) (node (node (node (lf 647215) (lf 3440993) (lf 647215) (lf 647215)) (lf 12684992683) (lf 5436448837) (lf 62129856929871)) (node (node (lf 118208171532435) (lf 12080021509) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834773) (lf 1540278906820018198) (lf 1859763)) (node (node (lf 6375858207) (lf 13422960712) (lf 6375858207) (lf 6375858207)) (lf 12685058221) (lf 53332689952801) (lf 3178761)) (node (node (lf 56628003266595) (lf 139650460008506) (lf 56628003266595) (lf 56628003266595)) (lf 56630151028807) (lf 132506789404841) (lf 3473717))))) (node (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 126457259802696) (lf 127005338443943) (lf 127005338443943)) (lf 98530627489893313900199942) (lf 132506789388489)) (node (node (lf 1302663) (lf 3359079) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 1679563) (lf 69826572574799)) (node (node (lf 1253401) (lf 13422862408) (lf 1253401) (lf 1253401)) (lf 101716973740197) (lf 999917878962077846) (lf 3080313)) (node (node (lf 10671579287) (lf 15033171985) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 193520556703776) (lf 3178765))) (node (node (node (lf 565253) (lf 3506497) (lf 565253) (lf 565253)) (node (lf 101716168335497) (lf 15705260138) (lf 101716168335497) (lf 101716168335497)) (lf 1646665) (lf 61030211084387)) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 14027448523) (lf 132507192058063)) (node (node (lf 7969822190145161576584) (lf 16644087928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170427658059798) (lf 1117015867454570648) (lf 17181802684)) (node (node (lf 1008894837821505680) (lf 102264782405656) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015844126878) (lf 15369789603) (lf 3162391))) (node (node (node (lf 79790579942186610048679940) (lf 3162443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 131956831289446) (lf 58827831894059) (lf 58827831894059)) (lf 128106595147913) (lf 1062978719843958954)) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (lf 7583703085) (lf 62127843418185) (lf 9372022478413690945710)) (node (node (lf 981871590655615122) (lf 14362001415) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 53332690001951) (lf 140203706269886)) (node (node (lf 12013854883) (lf 123156577386536) (lf 12013854883) (lf 12013854883)) (lf 6644342851) (lf 1044961022799544484) (lf 3277089))) (node (node (node (lf 1286277) (lf 3408215) (lf 1286277) (lf 1286277)) (lf 3020251173) (lf 120410416455883) (lf 15906726061)) (node (node (lf 1677910035) (lf 3539327) (lf 1677910035) (lf 1677910035)) (lf 483379) (lf 22817685572) (lf 141303419314353)) (node (node (lf 1286293) (lf 17046683655) (lf 1286293) (lf 1286293)) (lf 4094124061) (lf 122610245099679) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907571876035) (lf 1071984270166999238) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 139651399532616) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 118210990497987) (lf 128108474212521)) (node (node (lf 1695903) (lf 3506535) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 15906513101) (lf 61030076833839)) (node (node (lf 1261021641035644936) (lf 1785989) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916265447589) (lf 122060220711062) (lf 141303956185273)) (node (node (lf 14966579351) (lf 15435874321) (lf 14966579351) (lf 14966579351)) (lf 516127) (lf 15101272273) (lf 3293453))) (node (node (node (lf 1613957) (lf 3195205) (lf 1613957) (lf 1613957)) (node (lf 128104447385737) (lf 15302656096) (lf 128104447385737) (lf 128104447385737)) (lf 1477224663142154308) (lf 13355938164705535475786)) (node (node (lf 5570207763) (lf 3441009) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 13893198023) (lf 140203773485287)) (node (node (lf 1270031589472165906) (lf 1105937) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 136901614280873) (lf 14698504347) (lf 210015244632126)) (node (node (lf 2617548835) (lf 123155503644696) (lf 2617548835) (lf 2617548835)) (lf 4228358193) (lf 15772442819) (lf 3375385))) (node (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082665643) (lf 136355146301546) (lf 102816082665643) (lf 102816082665643)) (lf 119310502109321) (lf 62129722712109)) (node (node (lf 3556941843) (lf 3473785) (lf 3556941843) (lf 3556941843)) (lf 132503030849709) (lf 101553901283135817486237712) (lf 62129856716849)) (node (node (lf 4093878299) (lf 15033171975) (lf 4093878299) (lf 4093878299)) (lf 105015911276715) (lf 69825364418591) (lf 141304358969585)) (node (node (lf 29139809902627) (lf 131952670539816) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 61029808365639) (lf 3227941))) (node (node (node (lf 1679517) (lf 3539287) (lf 1679517) (lf 1679517)) (lf 4094042157) (lf 129207314800843) (lf 16175177901)) (node (node (lf 5838675991) (lf 1187845) (lf 5838675991) (lf 5838675991)) (lf 12550840499) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 2214846487) (lf 11274616849) (lf 2214846487) (lf 2214846487)) (lf 4094074909) (lf 140202699579551) (lf 3350935)) (node (node (lf 1368103) (lf 14631256122) (lf 1368103) (lf 1368103)) (lf 8412634141899923931268) (lf 1071983720075411622) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3195197) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 126458199326806) (lf 26940786663433) (lf 26940786663433)) (lf 127008023060679) (lf 136904835670185)) (node (node (lf 139273) (lf 3457387) (lf 139273) (lf 139273)) (lf 7449485359) (lf 1695823) (lf 69826438291503)) (node (node (lf 101715631349911) (lf 1867909) (lf 101715631349911) (lf 101715631349911)) (lf 828761849185206420) (lf 136903762043081) (lf 140754200363192)) (node (node (lf 2214846489) (lf 16107044881) (lf 2214846489) (lf 2214846489)) (lf 4228341791) (lf 7181492323) (lf 3244303))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 136354475212896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142137864) (lf 130307900334283)) (node (node (lf 82814444134824463330082835) (lf 3539313) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 16040714439) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 11274616839) (lf 102814874558611) (lf 102814874558611)) (lf 136351858458792) (lf 1794253) (lf 141304358887647)) (node (node (lf 3422871587) (lf 131951596797976) (lf 3422871587) (lf 3422871587)) (lf 175926021685296) (lf 128108474425541) (lf 3522841))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 139654620758136) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443769540) (lf 132507057873125)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080961229026328720) (lf 8855446076609906966672) (lf 13577312605488510795824)) (node (node (lf 10478020867438799962132) (lf 15435874311) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 855787295844221098) (lf 123710025195727) (lf 17248952545)) (node (node (lf 99517145063587) (lf 109963242962996) (lf 99517145063587) (lf 99517145063587)) (lf 15235342531) (lf 1612349146651181126) (lf 3309863))) (node (node (node (lf 385041) (lf 3342687) (lf 385041) (lf 385041)) (lf 7315365933) (lf 1053962173398221003) (lf 1957999)) (node (node (lf 84023517438318590189256710) (lf 10201636888) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824083) (lf 52232641372183) (lf 811059)) (node (node (lf 6375596059) (lf 12482723857) (lf 6375596059) (lf 6375596059)) (lf 12685107381) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 56628003282983) (lf 128655343566906) (lf 56628003282983) (lf 56628003282983)) (lf 47833655337027) (lf 128108608659625) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 1333091880732491784) (lf 139652339056726) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 127008023109831) (lf 9150634525732254580904)) (node (node (lf 1187977) (lf 3309933) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 5302214727) (lf 140203907735787)) (node (node (lf 6789122479188201341064) (lf 15704563818) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3422871575) (lf 136904298930329) (lf 2105581)) (node (node (lf 6509830173) (lf 17046683665) (lf 6509830173) (lf 6509830173)) (lf 8523341871) (lf 7181459491) (lf 3522835))) (node (node (node (lf 1368199) (lf 3408201) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123400) (lf 16107995248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 110514274869385) (lf 129207851638955)) (node (node (lf 10403111059) (lf 3473779) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 53331750412361) (lf 9372026984762366017710)) (node (node (lf 120407194820755) (lf 12482723847) (lf 120407194820755) (lf 120407194820755)) (lf 94902964506261946789871642) (lf 123159933714588) (lf 140754603065566)) (node (node (lf 11476967587) (lf 102265856147496) (lf 11476967587) (lf 11476967587)) (lf 175925887369248) (lf 130307766132901) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 3473749) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 8560262142083443769480) (lf 15906726117)) (node (node (lf 702645114753925252) (lf 3408255) (lf 702645114753925252) (lf 702645114753925252)) (lf 434227) (lf 679955) (lf 141303419363561)) (node (node (lf 1286299) (lf 16107044871) (lf 1286299) (lf 1286299)) (lf 855786745484361882) (lf 140202833862863) (lf 3187075)) (node (node (lf 99517413531813) (lf 15302295604) (lf 99517413531813) (lf 99517413531813)) (lf 4899512387) (lf 13208364209366475784230) (lf 3457321))) (node (node (node (lf 9961593105864873607174) (lf 3473761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 7315529805) (lf 62129856929839)) (node (node (lf 711652314142883974) (lf 12080685108) (lf 711652314142883974) (lf 711652314142883974)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 1851570)) (node (node (lf 10805829787) (lf 14362001425) (lf 10805829787) (lf 10805829787)) (lf 12685058205) (lf 193520556818512) (lf 3211529)) (node (node (lf 6912532515) (lf 117661166649416) (lf 6912532515) (lf 6912532515)) (lf 56630687899719) (lf 136904835915977) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p2115874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc28780bf0a720512545c53915152f4620a85e6979f17ec2f44bcd8a822eb25e5c3e70b8d2f2658984ea908722cc4214bc78d4e179a5e2c64b0b852f0e2ca81ef0bdd2f061fa85ee977f07bc1914bbd87322dfa5ddc29707792e6e5cd821a97731c1c59b8b0711912ede1438072976b2cdc4844bb387221cba5d8c59503de17a25c3c3310e312cfe1988716962f16a42f34ae595ca175a55ec77b10ca13e2547c681162d086e4928b3f151e23f410d8909004a008c16f83030ffe1ddc4308b368fb71a7c55e421b960623d428d8719160623d428d8a8f11fa0094011833311f20b7c18187f90ee21f6c38a80250042086a59fc925167e2e1c3aa8910970f2a3c47e802500460b7c18187f70ef6236c5c38baf8a8a2eb259fc92512122c0c47a851b151e23f4072802500460b7c18187f70ef6236c2848541175a2cfc4944bad87221cc25d4c54516fe2e5e56f84f8968323344344a95952a13e259ec8dd10c92a3e5cb8b0311ea0cc45478717168224a456589110e3214844828b3710b61dc459e4b41960623d41c8833116821c62547cb97175a2a3c494874f124200940108ba911f20b2410f87db0ee2216c59b4a8f972e0e443aa8a8e975b2e1c58188f506620e4438d8b418a3e2a3e4888b37151e2dfa10dcb4104352eae164821e972f242458188f50662146c38c871b004a00843a98921175223e4164821f0fb61dc442d8b969753183448a4ba783c618242e2481791ae205a5cec37f06fa2e725d2c59717470ffc2eb4ba18b461bfa5cfc14301892c46012802305be2c425b3c49b16cd2c0e5818b9b12492e7633680729737009c0118b998e0e2e2c4644b97804e008c276479d8b4217a23b7c07f0ede1e723b5c7990ed621cc2a84b0381de2c0a5cac6cf0b092e4e26585849723221c46e883c971f1bf43214b8d828614ca5b8cb7109d92d3e42d88d910f52c0e4848b030a262e3259ec83f0fb6009c0128021169e086c21b88f909962cf2581c0e5160624225c6cb8d12212c0e5818b8d804e008c01081a102261ec45c5c77110b613b25c4c3cf08452e1e3a4892896072c0c4884b8582860d7a3f1c7790fc52e0e34a872c8fbb23343ee4b818a921cca5afc66d16bd2b96572888e96ff15143984b7d8ada2dee35c873e96f3105c2f34b778e5a2dd657d887896331d0458c874296e70acc0494b7190ba161c5b7c77310f92a3e54788da96db17e438a4b6b87ea175a5b4cb6510412d9e24e872c96cb23643fc4b6395de1cb25a7c02700422d3c21b84cb12412d862aa850896bf19bc0394b5d94e61f623dac8830f692b7656e872e96b71a043974b598aba1d0a5abc6110e29143620b850c8bbf1a2c2ef4b559006237440f4b538ee6232a5a8c8cb119a208a5a7c5f90c2624640fc88f8969b208c5a5c77311961c125a4c61716092d1e0c883ac968b1cc4252872e96870bbc1ac47bb91ae1eea5a0c025004207e410f8919059217e44904b3f8aca243259ec61312412cee46d873096730ddc1ac4b37804e008c26d84ea966b1ff410d87df8eea1f7a599c56308de14ca598c67300e52cbe3528740964f144c5934b2d8a2e1c52595c77111112ca62a08508964f15742844b258b4a1722578caf10fbd2c8e2b3850e964329ac4014b1f95ae0bfa58ec363068120063bc88009637144c56a4b198ade1ab40494b139626216a58bc77b11b61cba58ac6690de52c4e3b888c90e0d2c4638488c911b21fe41814b0f8eee2182586c30316172184584c8830ffd2c1e46c885a960b0cbc38d4b038a1215544864b018d022bfe3858afd8e5e231c57dc8dd11b52be656788c695ef1b6446588cd115d2bd637e831295e715942874af19166233a577ca6b11b51f5646287d495db1dec4074aeb804a008c18147e1908a1f823cac07f0ec61e52574c5f30e292b9e4688ae5886621163bb88448f731d7c3dc812e95c7197c3934ae1880a13e425285d68ec71d8c3dd812e95bf21a456ec8cd11c12b6e20b85ea906f231441b4ad98d4a1bc256bc70915572aac3fc4ad58eb21c52569c4170a2e142a568c7bf0fd322943f44acf91ba221a566c49100e52b2e3a8851f0e312b2616f88db11c21dec3b987f7103e201c18083b902120c92563c5c70b8a124c3358072958b171c2e2849307d92afe25b8abe95871aec25b80929583081430085ea912723744494abf856e024a55ec74f0e7d2aee2d6801c957319e45184ab7849e0d6a55ac3a50746024a559c4e707ea0f741ed4ab18b5a1bfa557c5a70dfd2ab6355874b0e7d2aae46c88c895531c1451b4aa781ea03cc5504aa590122a8e459888c954307fc1008a6194c2002254fc2ff039a172254ec0c10dfd2a6e0778324953307e41914a9789f613a454aca8f10c92a4e3b887f906012a462d486fe951f1dec42c4a8d8b92170c30681e6951714dc0394a8985ea0bdc00e4a878c861924145848900e52a163a4874295071e543c4c05f0ec61e22540c6790bb129fe3ae800894fb16bc238864694f716bc2d8801c94f3002402f875d11aa1e1a53bc709064629d64638a7391ba200a538c7490e7d29be3a4874094db2194535c77b14d3231c38146658cce19940394a6787321cba532c4170a0910362068a6388da0f6a530c07f0ec2235c3ca4a5f8f2a01fa52ec8b911ba231a52dc3d307a2190252cc02b0176056c0a2808100e5) (ReplayFast.packedGroup 6 0x327e5f98589131226842a08c9f0eea2672654cbf916df2dbc3814c9f993e2644653897d17f21d9e3b38878994f029404f8ca5882e17fc28b845e993f1a0439688db0ef621e44638bf912fa327c381899d1916328e28b871a993f1a0439688db0ef621e45fc897d118e327c4ba8ca10e0a2672650c331152e25b264fc6810e5a236c3bd88c70fee028c04f82df0e0a26746458ab303de07e44b88333047625b40e68c2781a60c0a5fcc4cb0afd2fce5fc8588965707e437d85d9165622ea559c391175a0c8c45cc8e1100f2334403486591c2203e466888a8eef2fcc384458b8b5219022c4c0850102162c2c485788eeb1c1c46387678ef6236c5d6458b810202142c485730a5626042c58541126223cc3ba86fd0eee2674407876705e6007443287068ecf267437e82dd0a8224c4479870710ca2a243b3486589b6231c464877b0ee2219442d8ab309f11d9e4ce84db0a82020c031897904ba1c1c46387670ef622e461389950c8e327632f898c984f167c613480f933a0b744c08541035a0bd417889790e0e1d9e4ba84db125a23bc46388c90ef61dc4407886510b613ec27c84e718be02a407a83c301aa00243b287670f7a04bc4ba838519370d8c1a1477793121d243bb87490e2e260426d898d130217cc3058605132225f44cc8c9987fe30de26584f910ca1dec43c857e8eef1bf44c0898909b61c4c61b8521167e0ccc4be897118fa26342e385c50cd20f74325899909ce0b244308c3f0eee22d263ec06311e607040f34c379302136c4b6852518fa25d4177897918d2325c61b4c7d89b631f45fe4c9790da220c4054775810202142c485730a5a162c2a0877494bb29746134c958ef622e437d4c93802e00642d94c8f90ce236445d47758dfe323c4ce87490eea314e2d0898c8eeb16544c0898909b6021449888f3132226342d285a7084a0074649897d0a4a0ffc27c886510d61dec3ba8859111a317c06380c5023a1c5c3068c530bb5324e052809f0a42182c4b6845b03420f742738c9190b61dc443d8580991f260438184db126223cc46388c90ef61dc4432885b09f6317c07280c7018a31ae635801d0b4a2632635c5a713192aee49888f30b562aea2c4c5890b1529b6634896c8b1726042c5899d14da136c2a08c8f12da1c1c63588c6991f028404f8c6598ca0482643c1a10e0e16045b7cb6f1195162e0428081190e162c3a48578990f1c6453689810a82028404f8c870b16323c4b68121018e1c544c0898d09b6182c2f9897d13220ffc54aca9518bd323e6478c8512e9323e26d8331065e25b44b880ef09f621943bd87d90e2a322c4be8045131a17cc3028991133207e4646c2c90439322e305898c990f29b44c084db0a82021404089890af21d246438975066225b4644c0ef034213ec432877b10f21602643c7150142027c03088f305f632144b68121018e038405e8c5f0dfe0b7c43087770ffe0c041b0898d0b6a1c9a642c4db01a631f462f4a9783421602536c541010a02044988a6d0af2321c4ce8749190a32240814a6d81ca260426d8541152e29b44ce4a978a82162c642897501ca260426d8c8912da034c54b4c8992ea03944c084db0142027c0408931020a0b7c00b80b9017e0304094833312e23224405877710da13ea644c08300c60c9c19281f907060e441c28991134225e43a0835f0d5e097a642c0a1013e02044988c85190e267408183310251321e072898109b629b653684fa990b03944c080c709b62a5a641cb3d118d32062e1898c98ff117c4be4c7d98d62162638cc71060131ee04180630e821cfc3938c7b069609740e481cb0dfd31ee04280650c8a190c29583d908e531e6041808106ee0e9a63bc0a501461a7c32c86ee98eb0b243694c7389b6139a638cb3d0fed31be33d872c98db0fd422d4c6b8ef62194634c0ef09f5319e33b873e98cb031c631c70311921dc442d8c5e98c30cbc38b4c5f89b613a262ec4db18b71bec52eca5d0e11316623a853298af1d2c3934c55802e00642d986fe90530ee43bcc7791051314e0fc897098a31a2c2eb4c4f8cf6312a626c9a1189715143964c4986ee0c62623c0ef12d931161738324988707e42ec4c4189961b4261fc4cb0db530f634585d898770c8c10983b6987313843af4c3785ba30d60778c33870a0c92618c1f90bb530be26e84df14f130b617882f3003930ae2fc87530e2d30a640188dd0f5d309e17386fa984b0e44611c32315ba201a610c3910651307e00487d30ec3235c3b04c1d83420efa541ca8300fd09ce1398c1b84da0eda60cc3f509f9305e26d8c1581de13f2609cb91085d30461c780f5181f0b7c1924c0d8c6618c423d846498171a2c5d94c0983320e3c1de4c078bb229ae5358886980b0d8c1dc4c0383420442600c53513092ffe170836305fd2b6605280a30e962b623c3c78700bd2ff628b8521130225b45fdc4db14ff034c274475f8ebe29fa5fcc55513092fde1ff84f897eb1c0c0698bf391a22c3c2744bf181a60c025f7c72f0e6212942a588a780fe1a643cd8875114d211e46a884697db0f4424283f097d71dec46d8a6697d3030407f4be7891e122c2e14bc7883e2f1a5f2c53d00e52f8e24883ec97c3006c20e85e70bd61aa41054bdf945e144c50a4bdd89220fc25edc6a90de12f6601e80410a1e25225ebc5a10b8d2f56022811297a7)) (q (ReplayFast.packedGroup 6 0xb7c0fc8325101222cc44685dd195633ea57fc931010a00646458422957718fc2994a7b919a2102465c5a91985200e2cb868b18850c464c285351312260463589a10622162463e850f01ca0e4453d85cd125a025404280650e0e232c46388cd11ba2384401872f06520c9433b829f03de0b9c5f785ef12f218946668aba94f70c444cc8c6b134226142c48c7d0a1e03941c880830102018c479893113222bfc391871f075a1c1c46588c7119a2374470880318161cbc19289950cee0b9c661897914f603e468c4aff932226846828afe995b20ac4064c7d98d60c444cc8c7d134232b433b8b00995b26146568703119e232c45988cd111a23846628cf78cd22632662c99107ea020c03188f3126202146058995198616542d785db084607e46624cc38dfe19043218471039233da63ec9850b12020c03188f312620214032841d18fa1bfc5448d1d0a6611d432c869d0c86072412e4c7d8bc217946564c779546175a635c311133226142c4808500ca1d2c63b8d0f0e7e264433b8cc30e06233c459888d0bae17641fa85050a1e2e7c0f780a3013e020449880ff03f204744b8823f0c1226325fac0ff173f006405f8c5890b721f46884311930a16240418081010a01945fa8c7d0622216c66683a690b723cc4988c6a862331f442d8bf50e06233c459888d010602041d685b11262020c2d4820f132216bc4798a7b0dfa165438089850b12028c04f8081010a34a428783f50846176c28c844303f225c411f823b06720c445cf83a69a5323cc4988a7b0dfa26142c48083010202fc29983a70c7218fc39f872306b931f65fa8703119623344708c7d0d92162469389a10e8e33cc4c64d279a461cba692c63f06bd348e340867b132216a44ca4c7d9a460e0c690838512f12fd65fa86ff0b12143c07282dd0e06231c46e880318fa0c941c18d211a470e444d04d218b121dc43a14c7d8a1e039416e8c3312f12fd64c2858911e624c4042806517ea107420b83ed0dfe2a244c68c2d1a3a14cc23a865f0b8617242fb8c7c9a3b02040308caf818605125fac3f5130a216c2c4808100c2264438188cf1166223437f8bf500320f542998145131a34746574d1f8cf2175a68ec65f19a12fd64c883f50e0224c404284230a32110c4b68d1f0dea2fd468e4d1f8146027c2ed81ef03f225c411f823b060e0ce268ec975185b23cc4988c2d0dfd346e5f486fe99671a04580c703119623344708bb290b71624284885b13421c0c46588cd118e237440188e101ca0e4419282dd0e5e2c0433d8cb29a33020449880ff17d2345e05f835890b716244c2853513121c0c46588cd10fa231c46e88031046233c459888d1192236442d85050a12039468b80f91a320c941c183850e861dc44bc4d1991e624c416e86f905be0b9c274897512f2031c1bb86ff06320f5c0e1801c9a2f0204498808500ca25b407f8be9003202fc299847507ea06842c384cb12fa105c4c886ff0b2a18e42eb87470d9e0e0c1de4d158cf22652689c4cb1a2306842c34d0f8e961a9439f4d0d89f2175c685caa310d53426211801900360f5c683c2f90dfd341605280a30cee1a2c3778659132932ae05280a30cee1bbc655865913221a2c4ca4d0387720edc0d082c912da0ccc4b84d0190ca1cb267fc12112d933f62f985e899f71a044cc4cf991c61b64458c8b3116133de544825c98f3018c03087490e4e1d0c63c838106921bfa67ac083010a1c7c32f8ae90d8133ce04180850b4616843604cc7998e13e2678c2f30dfd33be33480a501461d4c30286f296132184584830096272c4c2734ced8d020ffc5cb872c99d703bc6348391192e0c92674c0ef01a60b7c62f832514e62162673c3610e4d339619085dc99c71bdc1914ce1864a2a9c19147978f2e01fa66fc0ef19bb0ffc27e4cdb8be2170a66cc66918ad335e304897099ab2dd42c04cd391720c92667c5871103220c4404ccd8032050c62c4ccb88b225f23b8c7490e961dc23bdc1e306751dc639185890106020403180610e8e1dc41ab83590ee6051c00b8ccb0dfd1dce0a18ccd0dfd1dc63a6899d0b121d1c391806500c2262438f853f05ea24c44798a890dfa0b744cc8589010a020c0318cd10d82097c1ad852f131a1c1c4658773115e21f4464877110b6231c3bd88030cee162466783dd07ce0f3c273897d09b6132c4c085870db2143c1d980e5064933462388a7d06aa14ca667c5c30bc60f6a666c085010624c44798abb14f61b02665c63b04bd33266238324998f2cf443c4cc58c2a25c2661c6a50d3e26442cb8994998315043ba4cbf8d021cb265ec8650bb932ee37b85d899731b4465bc8db196b23744554cb3932a2a444c84caf932a327e33c85970bad31ee16f82fe97e703942854b3b8e921b6c36c864b0cee19e463d89948b1301940308589167615742b2853e96771504032806113422fcc29f852b0a5a327c4cc8caf1676028c05286590dde19dc6598cb50ef6236c6584cb5918e1c0c4ce860513192cee65986590106018c39186df0ea61914320899d03961bf4381825d118e0d643bd8383167532ce32c80a5014632b433b86f30ea62d8c4ce4cb187221cca657c99513422c5439686770d16264465685f1131932b605280a30de21c7c3764cab814a028c3a985f90de12c5605280a311b61dec4638703133a1d4c4c686051629) (q (ReplayFast.packedGroup 6 0x235441943ab85ce0e641a1406f80de01b433a43a9875602341d44add9972299a445cadd1115323e4e38a35147227c4640c2c907160eda5f2c53b17c908ae116822b08c131e62a1858517b3126427c4b1980de01c41c04ac5958a2ad601785c6891f123c269430597b225341824a5985ce1b761c283228cdb184c630430598f22a243a78b190e9e2a245ab8c7917b20c1435682a90e7e157436e866c917722ec37d47db885215fa36ec60514450c165448c79060a024a185c1d90b890c163a7856f0e7e19dc0c687db151231e455a838319022d5c52c850f07ea2e2421183d70dfe0b7436e8c5706160c145ce87170c26323a572c04515c91b7633b86690dba1c5c1978c8f947628f44e4859718d707e442e85d697b331e4544874f09de15943a1873f0fb62f64356809303120634299850f0a6e31aa645c6691445320663c8a890e9e1a946878b6d0bf21d042b785010bda2dce01f8b7298ff1ab41d1874098f315b45564c7781a626b25abc51716ad31ae1ea8474982f25340494b9d8c0a172a59dc6f302d20a0c1c0466d8dd61bc433684d2951313bc0324a6d92ca024a52ccd090a1d236e00c801b1a0d1e4e46a879290d30f4423a48618df6323c27c4841922e2e744ef47f985c20bfa188c98d10821fe4032898509b614d44c48311132213bc052809f1262021452c897d07fe21a44d088610a8a331a434c8410ff216245388cf319ea31e242ecaa50645210646d8749130a16243a18383062226443fc899900ca14d44c48c6b108221a444548418ff226644c285351312236c3a485890e860e0c188899100ca31ac420885d10d3233454448418ff226644c285351312236c3a485890e860e0c188899100ca31ac26d8a89119a21a442084f907fe25f42908a6c9513263445788230e92197c39383611a061c5c305860d12fa25c426582c91675210603284db09ce0f744c2853513121624032831113221fe44cc88db0e922a242a1884112fa14844b68869014a027c60b83f51916116a60bcc1700c92106434884109b624b404a88ef09960ffc21784fd0bba0f7c5534bfd83420ee246dc065130a14d44c487f918ee25d463f88e111b6233446e885d10f22ff4430897c98ff01941888991130a14d44c487f91342151463eccbf133131de0328311132226144d087f90a6a26242a289990d0232c426d80a1013e238446d88cd11ba2174434887909d213ec2c08ca1018e0424072811f12d931ae4cc84db1322020c04289950d8219e453889a10a8a1cb447088db119a237442e886910f213ec430858112fa14844b6810918bd31363a78714985b237446d8bae97eb0b2436d4b5b814a027c1fa83ff19952c560fc85dc95ff0b2436c4a898cee1a0439f89a094b3182c230845f07ce1092465c2ef0dfd0c464c6831115fe30044c485a9130a0194041806311e624c432f85c309b60f74273885911ba236c46586770d5e3132446c8cd10b921864cc89a10a8a2fe2188caff062226540328985014a027c29a89890e2a136c3a487531342266433d85450e5a238446d88cd11ba21a443c84f917f20fd463f431198a60c423b3c1a10ece1602188c3110ff333bc4c6431180ca261457f84db0a6a26244ca8083010a2664188874913421b0c2a2867b0bce1cb41fa8b9686232bfc4c6871706220cc43fc85c7101b0c1c37f47f980ca13bc4c285350a4a18d61f38c2c8623162403289850a6a262457f898d0e2e266426d84ef010602144ba83110e4e192c31a896d0a4a034c5fe886111061ffc3fc85c70876179c3618743070633a23fcc1cd06061dce16e86fe8c6b018c4798931010a1484199897d12e20b2461f88af119a217427383dd0b8e079c00d81bd084217aa188c06509b60d8439285c30b8a0f740e684e710c2220c3ff8c7a80cb1624040893113020c444ce87730a3618d42878d1b13021624188899d130a18d43b980650b462632032c50f0a360204498808500ca2fd231ac981062226743b985171262021431a83d718a6108a31ac3f5130a26042c4808311e624c404286ff0c6a14cc68e835106aa2a241778d21083a0f3c4ba89910ff2192453e86590d891fe64d08981062226743b9851b12da261406986ff05ba145c4be85351312265434587f9162a2eca3fcc9a10d16165c4cc84cb0bae222444388d911ba1fe445583030da2073432585c9131918d64c28981062226743b985170106018c4798931010a01941ea847507da18d464e8cc28c6b145c498808507aa108c03284750bc618d46404773862226744c289810b12020c04088f31262141440687490e860e9c3b986ff06a22d6c544477381060c444ce880d0e9226144c085890e86020404289310e7e0e9c28287150bc61bf41eb84230c221dcc36086390a651ece46687b2901b26842c4898513020c444ce850507ea1424050809f01060204031806111e624c403283ad07222234391871f0ea62664406871b14b21bfc2ca85e11a4e348c4c88bef98ee238a52cc0c117d204a407082ef05e2296400e8b5b87aa14ca406c999134203943878c6b064a203441588e717de2d6c4c84bef91e60194653841d07da2fba635c2df05ce25d44bc83311a312fbe406882b11ce349c640488d8b122604188899d0a1214141c887190e2a223457fc5f3131922361fa80e5010224c44c88aff01fe0cc4199897512e2) (ReplayFast.packedGroup 6 0x365e26584349b2b17fc38a4d93813a02642c24c17930a305a214c88109f210a42bf4d9186c6363e16488e88ceb0f94004883088530f3424c84e909ce033c214847d0ce9363617087c89b171d943de467587ca20b433a875f0b3610226c4c7ab0f2d361e3e488de9b0b1eec52f4d83945a28846c0c545142135fe17383229afb09443224d7b8ada15bc00a44ab895612d422f4d799ad60f5c285415d84b605726bbc4c909862a0a6bac18b028d35ce022821e9ae308242f7465b84b6196c3214d6f8c9224bc12e4d6d896a12c41ed4d6b808200f42854c3d8b2e30f26b4c6790c5d2ad60168ab49acf0e643984d6593ea0b9c6b1c399068115c62b884b90aee02340c786c50bc6142a6adc4b90d8a2f860468578957316c42bac2f10dfd15c62ba808f0ae125a604580870af1259636f86e30c8125862d786fe92bb063c08249598b56179a4aacab91465254617886ff03860c4a029c09f00a52536005800d05f1252607789ac928b010401f85ee89eb1f242ed84f5064d23b60df88ec92830c5c18a828703d124f62ff871a92730e141db493588e20f6a498c60b0e3524be320827f0c9123b613d81e691d30b9c1c281f9064623765aa83b691b307e410e8c690091235e2d58be0803b248c00e48d592162352466c9131199231649388c4918724ac46148c1923e230245fc907117d22f647f88bc917723dc45d48a59236229244dc9171135220e47d888290eb240c43a486d921e21b2049c8f3012521564798854909323c4424403b805200ea018c8eb0061207600f881c83db00b40f642a5854a356a029c02900a5013e014804e80a300a40284049812e0122023c097008d012e04b804a809300cc02440478066011a025c0330095024e4768092802b005404940138026024a008c011012500764b0801c91ab252400e48cd92a20072462c9650039230e4b4801c9183257400e48bf928a007245ec93d003922ee49a801c914b256400e489b92aa0072441c939003921d64a0801c90db253400e485592620072424c92f00390226044801c810f021c00e40418082007201fc03f003900ee01d801c806300c400e481d91d20072045c08b003900f601e801c80bf207402f4009903a00223c2c81d0f0901fe43a807e907321d442a478d914a1e323b6c8a50ed91da645287689057229441c47f3914a1fca3c1c8a50f051d9646287648f9f23143e747ab918a1eaa3c0c8c50f01204646b889a8fdb235c42447e591ae1f923e6c8d70f991e8e46b87a28fa323543e847a791aa1e9a3ccc8cd0f311f2646c88ba82af23640ab47c191b220420ddc8dd037502de41580b68f6f20ac3db479f910621b237dc8c30df51e6e46086fa8f3322f437d4791917e1bea151c7ed054506ee3e481ba82af1f040ab40b78f3e02da03fc79b00fd1e363cc807e80bf1e4402f478b8f16017a3b6c78d00bd00263b680088ed31da400447658eca00225f0c01517c12a9e01a8aa6954300dc5504c55818631523aec0250eb9351e2d18d46908319a44204d618cf22e922efc5970bbd1c76199871c9a330ccc68c4b3985de2ce2561c041158503de01a80f68597026c16541a38132068a0e9c02503a5080e01b8202880f00e4203440b8072102a204c03908110f9601383e4899b02742664ac18b5a2b02024c0210091011e0108046899f0274267404b8042012a06bc02301ad328e3058ca283db09ec0f64d5b8146356a247c0a5091d2e260208b8897c700bc5f14bdd805e2f725f4c03d17d1109602084248843010421044238082108a029c03b00a5136605284d889a7029426944d7814a135a26ac0a509a9037e01580de81c300ac07042d581460b5216cc0a305b10b6e05182da834b02840d241a9814206a2027c03b009d06ae05081aa80a300ec0284abf80822afa07fc03d01fd040e01e8102820300f4080420b807e082a082c03d02090fb601783ec81c700ac07142d781460b5a0d3c0a1034d083601f820c841f00fc10743f1805e0fc21f7c02f07dd0fce01783f283d300b40f441eb805a07aa0f3c02d03cd34860158d2090d312144344bed805e2fb26afc60d0e3535760eb81df04bd1d762cc859b0012074c3ae88d50f95356e13c82d69ab31bac25686f29aaf17ac0f78c229aab11bc2d486b10c8122ce1e785ea912f22cc44b4d5387ce2f5a6a8c04d0251353e0f783f50bd5353617f87fb919a1fea6a5c1e10b89225646c88949a930fac2e54d478cc2190424285c29a8b062c1ac465b8cb619740394d438cca1c9a6a0c25706ad1e4e3c9807e9a7f09fc12f4d3d87fe32aa69dc4910b9134e6150829f064534de1d08d358a961cc23b5c76b00fd1e3e02f88750f1d34ce5a588ae9a630b7c0778327192e13fa697c1ef1a5b039419347618ec200225c7cb8f06ad34ae14a8293064534a63408c4a9a4f1be4634482f91ae20ba691c6170e2d1c7630b85210e39348605d815b01c107b60df81ec9a3b071c0e283569a37097c1ab4d19809a14840934d1795be31a2684c5210e35341635787469a0707fc2cd85d899f71a2c3964cf584b60d5a679c2ef06ad33be1f385c299970bdc68b4cc7881e1412662c5650e8d330e0ca8584995732ac2eb4cbf8c1a1c5a65ac6d1110f32d44434cb98c2e328a655c6f509f9329e470872c82bb0d7c1ab815d150d328603f87930ef920ce32586da8ceb)))) (q (q (ReplayFast.packedGroup 6 0x1d9271dc70711922d941b587c105c21c9c1b08343068238346c2c4df019e1dda1f0c4dd07c2139a1b4c2e107160d8c7168d8506d238d43978e3b0a8a15242a58e4d0ff220044698e4a9c9b36141b48e3b0a9615242a2838b1c6a1cbc17083631c5a30ec725c7071c8f0b844b1899b1c8e1fdc5398aed064a362405883429c8f0b841b58301019e391a61dc8c711a629cc3bc8c3a9c8f258c4cd8d891c8e20126c4c3251a72362407b4e478f820d0c70683409c870f742e44e3b9c6a359a5b3cb670afd38d647087fb1bbe0dac1708aeb11ce1de446f87c116a60e2c1b18d63076e0d0c1a087f906020af40d880cf0e0604bc4b187e98f7a1efc3b287e91c6209321b4c2e112de24dc4e8838b06c60da4383872f0e6223242a5854916ca1f041b5830106860d040678e0c9c43033c2754d859c42361471a83111c7615042a2872b1c7e0cf4188867705c21c9c1b08b190a721fe41c087f716ca0a0c5768821068604ac721867717fa0edc1648e469c871bac377861109a6129c2994e3b9c4238d471d88e11acd390628b8d949c6b38d46b383110a96390c71fce411c7e39263398a8a9c7f390429c8b5f1c7d390e19e8727163214e41c08727050614e418883610e5615142a08677067a39245b2882117fa0edc72182c91c8a391a724c727050614e4188836103a2073c33b82e1067a0dac18080cf01a6390c7228e47059219ec34483b710421f041a1834115a304bc568824c9c8f01a44db8e291435391630286ea9c8701a450a8e291361390648b865f0cd2247c33d89229c7f199451f867b147938f630587149c771fec5ff4d8594ce388471d85450a92152c1c588e10ff60dac71e88e70ef20d8c1dc83b701320b246c289530cd2257a71ec8e10ff60dac46f87c1100e0b84393836106020d0c06780d3025e1ef43d580f7064938ee710872d1c6b238447387791c6938e62908d949c6f145c23042bf8da61b4415f8d769c6b1fec403838b06c60edc3fc8e33842635fa718c4dd0b3a1e62717c8b110bd38864b888fb1c4a15042a289c3151614e429b82e1067a388433b872b06c638a44d18e2d81a62ff4715cb69060138a628d85090a0a03ec07c81450a6612bc1ea84751ad61994713c5b104aa190a710c8fb12e238942a58a8b04c60e2c710872e9c4b0e2c398836991ce1de446f87c111c21fec1b1838b0ff2358c1b48e209c47136c27d4d6386c606641dc436986d20b841338d629c4323843fd836b11be1f04170838b06c60d0c1a087f9060202ac0d88e1f825e1ef43e781d29c3b136c3cc4e1b833e16021b5c2e106d6386606a83009b0b239c3bc88df0f8223843fd82e107160d8c1a1834106020edc055812f0522361270bc015002200fa70ac63108f618ca1a2c7bb0fca09341a280ab025d384e2d186630b91384602284369c1f02ac0a68e0d85361e520d9c1b313b5382e0fc8ab2836706cc5104e098d3a179a6c8c51b0e2a17cc3028a311b2228d2701c5f30c0a37365188681146906ce0d98a2c9b970f3c2874b0d8a361c542f986051496364452a41b385c2372c4e28b0d1b9a152c2a4890d1296260c51187071192231c5838b6515f6382c3cb8e030f92139c27483c7019e1d940d98bfe9bbf0b846ef4e039296243426e84df0eca073c5ff4dcd8e0e231c57d872d144619dc6e68a2718de1a2c5148a250b4217c45bc8bc717ce378a586c2e11c06359c2a58549121a252c4c18a2b1446382c52f87931c1e26b40698e09161a29fc0e8885f10c6210c400830106d61e1c7068517140201141f184c5086d38262a4854b0a821bd426e84df1c11383e28d8e0d8e2a17cc3028a2514521a045334e09929624343b081cf0f76260c17080d3060638243fb87ff0a2e2bb458787b5140213b45ea83e3033a1e2409783690755382e1cd872f0cee1a4c6e68a269c13260c4a5890d0e2a1424282860b0be603941fa8a01144a01146f885db021e1edc4484e07839e07446174b0d81a62c3453f4e039456238c45888e11446380c2f986050c1628945148a010d0238162658afe9c07260c4a5890d0ff6223417087150a36145c4d68a0101a60c0c18081cf03a20dac53f84ed1bfe0f8c3c34e0187ba17cc5eb4dff89ba137c3af4dfd97f227026fdc05f114137e653983249bef0f0c2054df5931e255c5414beb8d161c145f588c69be71a2c5334df183ee07cc5304def839a2ffa6f6c68b16c537ae4708b531bd31c0c5154de7898a15fa6f2c5c70b860a240f34de38cd21ba25f3cbe709a537864e88daf14a5377e1b48ddd83a20bfa60ec2c91839376e55188e314cd376626588e31baf22c457f4dd5938e36e45184dd3949a132c5044dd18be618146d684cb148d10a626d88e111ca22345a084290f312af655e88c69b9f22042bf4dcd8b46197c3208727090e370a6e5ca2d13b6360c6e389c49b930f740e68bd69b8f0b845d6839906c6238447387fb100e1de461d87f89b8b168c32f87270b8612446e1c1690a7d370600d81bd158936fe26d8cec9b7b2dfc5fe8dbb8ef2239a6dccd67073207e445c8d7e9b6f165c6dac3ff1a1936ce3348db18c0a17126d7c2c9076d36b62f9860b140d36ae1cc83249b53165c34587c911be1cb26d3c4b7084136962d085f30bcd368e1648c3e9b43193c3c34d9f8c9e1e226cec707118e2bec6b34d9b8b42170a6ccc2e71b0d) (q (ReplayFast.packedGroup 6 0x30ee01289d314ae0b841b1870511922d945ff838518751fa605480f6804b052c01287e9191d391e2908930991f271c4c3894f05c20cf43a98a3507160d8c64788231042207c3fd87c115f6377c3fc834306821cc414dcb450e5e073c0bb829b14be19ec7234eb58b8a172430583ec97df1a541fe8bef17053ace27084f89d63026c36c4e63813a35da712cb3d107938362f9871a8fd3009417087e912de24dc1c583631c4a15042a48545138639544d1851b0a120394731832516ca1f04656836b1c1a239c39747e9804a1fa40a54eaf8a361c6a756c3f51d57136c27c4ea98bfe2de23f4c75316de3aa447088df11ce1f043bc8ea30fd1380e41a8406927b148449e47e98ff60b844af892107160d8c6b183b706021fe41a183411bbe0af405581cf0fd2380a754c2e11d52359c2a5838b06c60b2439783b70d1219ec41188210ff61f046ef83010ff20d0c1a080ab029a073c5684ea985c2257c4cb89b707160d8c3988b7f0e5e2d1450d851b1cc62d943e0836b1c193a9e26586d89d4b1c7c3204a658a2e2992751c38b1c6b0d8c6d74aa98cae170a012c02511c22d4c71a8aa89d43172474fc8ed0c8d3a7647685c49d37035462f4e35804a2bbc71a89d09d3305bc1924e978be2168433485c49d2b0d8c5fe4e93898e19343684e918b621bfa6fbc4351bee38425e0c1ef17813a3e0c580c49d0b1f044104d97807200cc6cb894294eb0e640fc870514ea35fa012c025146e3a146b34e8d8bea2de2742c987129e3a1438288c916ca1f041cc872f168a0d8c706c2e106020d0c1a080cf02ee3832745cb4b1025391e3f2824c804b359c170854b0a921514012896f11f224dc4e887070732299c6c288c9118e2c1c5b28a731b1235fc69c80d314fe297c18181af1cd900960128b6f87323952012cb6f0a8a15242a580250732299c1b18e46804b0b8438288c714e60e640128035006e0caa012c70511922d940124e898cbe1722743c5090a1e103c2944e5585c239525b7c09d0132266c5b785869d0b1c1c555836a9d0703946d5c2e71b5529de0fc8a7692eb25d40088015002622f2740c175016204ba73fc295043939f625f83fb086939ee0be854314bd39e6469870695af2b5c1804e778026220a73ac013118939ce05484e309f539863458a489607008c0108b03021d395e21b897a9c931ffc3da810e9c8b16a42f44e3f8ff2377c53cc1cf14f138ee27180b109f538ce0b885809c5318b41264e0385c20dac18080cf025d2d9e26f80cf09d12cee55187908e4b128c27c45518a9a2e5c5c141b38a922d9a0a5c1b3029627a44de855113ce0e6439289de964b16a42f74b1993ca1a044f0479d81a2044a392c97511fe277419e8d9106c21e74392873111c2239c40387791c660eda392c97511fe364458c83610a8215144ec8b25134a2a2c39281a105060ee440f882715f6220439785870cee39144f284cb0cf6275c72b89e28f3b25d447f8d9106c227743ce873111ca239c4408779076e0b244f286690c0a2cec6d9c4bd0afd1e764ba88ff1b222c641b085410a8a2764545872505062c944d281a10772208c40f88270fba2bec440872f0cee39144f282c90d0208644f081ef0b0e132c6d6879c964b364454582870e4a14e428d8e291c7a1c5428284b70be62e2459284229b2339243934551867a0e2c2a84c4583422692576c5190a120394622482981520c922a8c97511fe26f44ef8707118e234c57d87790e5e19dc71f872706c22c6454583b704fa0a0c16489e50dd61bbc30385f109a62784253868b0c8a278a064c79314be0324736877681930344064878707c21d821b4c5451c45052e1b48a39138e261c4a782e1067a0e2c1b1882902960c043fc8a2f01a607344d78d911426136c2a8872f11c2239c3cc87790b2a36cc64745519c0639842d085a314621a2c519414b86c60e2c17087f70ffe2d945768afb161e20841a183410e5e1cc41dc8177053612940a587930ede1f0c43b81a317f61542414ca3715de28e451b838b06c628bc4c3894f067a1cbc3988aa91052234c3348779191d20a625283630e0e38ec4698173105139c60bd83249cdf28d433d8a329cdb137426f87609cd7168c2e24e698b42369420e8ac49ccf1e4c3cb876507c21e1a732c76502ea1ef40974e63900a237c192873101ca2ca272ec0f30ebd00960128bfe86d30da40d94e5795c6197c2d1860b0b8a0a1c5454b0d87ba2c4a1b4c36905c20e1458689bb1cab0d8c7164b0d870a274c72b8a57133e259c49482e106c62c3450f84db1cba0dac6ef87f9060207340e780cf1caa290c2ca833d1cbe398671e88db1589397e30285f314aa363c5254e3d8a4238f272ac36305c21e6464a8813104621641a18d631ca939761b182e10fee1ffc5b28a7315da2c3c410832506460d0c6b183b9076e03cc0f8814b0586395672a812e961b2c345214e5b89b6287a72ccb0918bd395e4cf896712520b8438388c911a62c1c5b287c10ef20dac6ef836317fe0c040e780cf1caa0e146b1812f068539563de87bf0eca0f843b64e538a32105c2854e51812e026c10f4e4d852e0a7c10c4e4b8e0e23245838e4a804b1c1c4638afb0e6215242a5872f11922d941b587c1160e073c01282e11b0a393426e84e71c9f0f1c3e44e4d8ed21d943df8797025e0a6c1a34e4b8f261e5c3c383e11b0a) (ReplayFast.packedGroup 6 0x221c3ba88c49e4f2d341dc4f258d5a1aac0494f238bce3c862f586a904153c7e48d8ae9122d3c76033802b005204a409280fb034d2ad60348029005a08f412082a705ad221e55a800f001a002c48b860d1106181400e85f3114a1bf4016806b1d6a197c48f86790b2e192c16481f9110e176278dcb0909d93c6628d8f1786661c62788cf1112253c560fc82189e27181448b4c7189b6034c6388c689e2314d44364f0f825204940c081a69933136c64c4f0d8cb21902785cb7517f12ad637e8ab5122d3c261508a829e0f06242994f058592220a781c5c9122d3c066db891e9dff165c6864efd8d6235ba77dc189074d3be647f82ef10e93bde077832510161e7c7114ef58aca21b2565c1830e85198e3a48719005600a40058acb0cc6146c779c95d023e3bc60c281a68cc729c43a182b7074e06340c1811e8cc3198c33080729ddf07e42cc832701e61d925c8cb9108693bb60fc80ef07fe011460a886b10de1f7c3db8cad043a04441d983289dd7100c2028a609dd30df41bf8072959b1c9c1be837f15992ede39385c502d22eda773c3251dcb32b437d4ee3879e1092770c32515272a4c4024edf870a27f276ec35904fa0d7a76dcd330da13b6614c81b5049534fe5a1835d055e34fa76bc1e30b893b561928ec9071e1e4a769c989002600444664e098b523822768c0390f1205f2443c8870da53b3e5398c95064a0c8c2cc80e701d62a82585cb0b09d13b362b686b90e8d3b2e0c380fe82fb12840be8a5e9d930c9414e83269d8f13841fb84fc9d8b183c026845c9503165c5404d6f8dfa35ba761c013002a00f272bc4b71711243e29a8985121d392604e80971cad243e4878be49b8f034c56b424d8362099c1264b69819e1d92011c0230042086c5758e4911e92af63db886e951f16743b043458e0a136c55e4177829605dc1a2479b961e1e6a1a2c535138905de0bb814b1b8e0b847618a8f0a3e144c29a834513560d8c7518b6917e12a3e76185350eaa288c1c58e3515d2207c5478a24868b0b842a7854d1296260c1c583631c6a208c410881f0ff61f0457d87f90602377c1a1839b0e5e073c0a68a5f0cf60d12761c53514510fbe21e83cf07dd3ac629a890e9d4b203c5a082ec9d17136c634417785c205dc4e889cf07160d8c577872f0cee19ec34089cd139616a44e4865f0c86090c74583409d1b22c43684e0f813a3ac21cdc39b0d121cba598c671166137de1f1842e9bc3162405080a50b2536b601c803509f933e633d872e98771df4024477f8b2e1f2214dc5a11d1905de170877f02ee30ec4b1899b07160a6a61dc70511a61de4751417785c2294c4af899707160d8c38288c9118e2d943e08afb06020d0c1a08b450e5e05dc707477f8efe0e2c71a8dbb0e611dfe6ce8a5285371dfc1b188231042207c3fd87c115f6377c3fc834305360d023bfc3631bc10bb61ff81c98bae1bd427c414b987627a44ee89bd02960cf4176875313ca0e2c164877f0a82152c2a4854513b627646d689d70996072467c872e83931d4c4f284cb137a27641648973127627a433b86890cf61a043b789e313c220ec2d48ea50dfe11bc2388df7134a146c1d48509018203ec45e89750392071c15c8643050a0b6a6fbcaed008a208c53d8df69b5b145c28283f5082e278458ac6810e5e23844078b148eff27741c5873111c622c44de82c90efe132c61f86d90c9619dc33d868113c627842d4864311da277c2f985c48eff0e2c39888e70ef226f416483bd03320edc1b2836715da238c45888e10fba25cc49d88fd13ae36b436c84c91aee1e243bf804903ea08726d6cdad13bd2bb60d083bc85db30ec4f48973127623f44ee89bd13ce0bb438188c711a2234c5398afb11021de41c58d9d168a1cbc5bf854b15da3b0617383251b123ade26f80a90eed2bb61c581a119860ef41b38365057a297c3c484c50b0d0bb661d89d713ce27744f48707118e29cc57d82ed134a0e643988b7f0a822bb44ec4e9d83f235fa176cc3b13ce277438388d30ef2231c57d88cf154623243e08b0713d225cc49d88fd137a052c3ad86c9071606846618731168a1cbc5bf83bd06ce0d942a582bd0192297c3b78003000e0bb43dd883b115204bc2038347049206e40da85db0d31397e2cd81f30bb136b633b867b0d02278c4f085a90cbe17d474e864299870e2c5fe4c3b804a052c61d8a4313a61d4c52a82c906c63b044e983630ff207341708a39198615043a98a55133e259c4948bf113763adc411881f100e3b0c6d68a510cbe168c72f85c49b5b22341708301019e0dac3fc81cd1c62325471f84e70b2a165c1ee83e31b5a171a761c4db143e146c28480e518653ade4e98e07859224e2661ccc3148538063c0878a9987274c3a98a5505920d8c76089d306c61fe40e682e10602031c5f889bb0ea629541648e0114a2197c2d185c50e1a1c3c305893900a6283c4138129099622046614e0193a60dac1b182e106021fe470381cf039a033c6ef82c91d86267c4b389291d6e325443e8597111a292c70084e69d87207c49c4e0793a60b241b1899f12ce24a470384c90afe3afc49c4ec196ca208449c4ebf8ef22212712ce25085d3ae62bf81730b0d34ee2d18d3b1d713af626484810da13aee0e68e429d73168c2e485c50dbe181c52d83ec9d6f15fc26487871bfe1d7c647c59d1929))) (q (ReplayFast.packedGroup 6 0xce416f8029005a068438388c711a2234c53987b50ef22ad419183bd03de0aec11b8883042e2ca60698112956b0e3447888eb071e003c006800b0f62231464381a10e0e2344440858709361e3443983911eba154a3d8ceb11226041c4798067001e0034035800b1ebe23546ba87b112561d2472a88750a7e159439f8743074a2afc07f850e8f63002c007800d1ebe23545948517120e35d4758891301a6068416f87b11c5a03ac073836106da0dbc55a87271ec2248c33489169ec3132c7b18586956b003c006800b0ea61c34388801d156a220c1648bd5077a1ed44134b299d62244c005800f001a3d7c46a8d7505be3d84716836f06da1d244958753003a034c0d087b101ca03ac0738f63165216027b1c2df11e223ac00f887d10f2221444687fb100e2bec3bc83030646247c1de81af0582399a7b0c10705f63d6448b4d75885a019c007800d00160e0c1c2839110ea24ac3a487410e8615942b6856f1aea024c158835e8f633ac4489800b001e003406981a105be10b4033806b021a1ec43d78b6514e60c04192836106c60e0c1c8887512560d643a487430a5a14fa7afceb112263d7607781a101a604343d88b0717f53d6e1b68ed09613034c5848bfa9eb31c6438a860d066934c60fc83ff1a613d4653988789e9f082c2f44f41841617ba348c6910f250e861d0832502f61cc2799c3a101d60c92641c707190613f240cc02f005a18242e5476d8eda20621fbc3f714c10e761cc88f111d61c1c4638afb14e62dfc1ce872f168a3b0277bc90307320b9c2a28ef69e633bac2cd87c89e0717b448d4ef997ee2292719c5471c65358e07a84fa9a6b29cc1934c078b322a9a5ecc14110d92e060fc8c06965719e42cb8b2a929b0e246b1439d873a34d248fc6871701221e343854d0e65054e1de8153076d10b616e800f001a002c799801d1e62233c45888c714e610b47a7832303de1bf40178029005a221c36886db05760b2447d823b122e17242fb865f114a19e448f48878dfa00bc0168f02898f1d3439f44c1858234e436c442d801e00340058f31118e29cc16e88cf11623ccc00e86fd005e00b42168f031e9910b64a682dd001e00340058f31118e29cc7a78325110e244c77c8f5101ca23443da88c9160e3ccc00e88f111d6007c5ec88d50a123d0428888bb120e131c2608a5f0f12066c0688113085a13b25ecc94d05ba3cc44638a731e9e0c9444389131df23d444698779167a232458388f111d6007c26d8f551eae1e1c3c9849b17b13d5e23e8c729eab3d0c1dc815118bd3d0e0aa8c5e9df30394007800d001603d40758f42910f3d4416e800f001a002c79888c714e63d3c19280e506462534799801d11d6007c44384cb117e3adc77c8e6301ea03ac46a88f71ea714642844ef99e9e003c006800b1e62234c3bc819f07720d9c1b78ef89d6f07bc0348029005a0a3c0fa820105ae23ec48d86030475221e007800d0016221c4628f3111a222047a882dd118e29cc7a7832501ca0c8c4648b65160e3adc799801d0dfa23c4475802f005600a400f802d0b0e15fc0ca81730342067c47b811f1ea634ac16483b511f60cb445e82ff035e399c2528f031db53d4e007800d00163cc446788b11e66007437e802f005a3c0c36d4f519e9e003c006800b1e62234c3bc8f33003a0b1c7a983b69e9f0034005800f072224ac4a683830e861d3448987470cee3cc446788b11e66007437e802f005a3d3c26588bf122e171c2e4860f0c9631d44414f4f872224ac4a683830e861d3448987470cee003c006800b1e623ccc00e8f3b91a2220446788b10db20ecc2c34f298d0e1524396494d929a24ac2a08f28929b1bf4017802d129a3c0e3258f02929b003c006800b1e66007416e88f111d6007c79888cf118e234c4588a730ef23cec1c18325129a3d3436986db077a0edc24e816f02a63d4c3c98e630f863d440d1494d805200b4007800d00163cc44638a7305ba0e0c19181ef05763ccc00e82c911f608dc1638d2b064a064446888810a823d4447b832d129a0e8c049855f122616042bf819f1e9d3d462a0800f001a002c44388c501de321c46a855d12253cee7a8800f001a002c79888d11102233c45885411e6600743a086770da61b4479d89131c36003c006800b1e62231c53982dd1a563ccc00e82c71e9d3d4679888d1110215043a689131c360b74007800d00163ccc00e8f31119e22c44638a731e9a1d344898b3d11922c1c7a882c7187e1b6c261886d00ba150447888eb0aca242c26d84fb09f203d452f882f09ce0f0c1f24f53801e0034005836506da3be27a8c2dd001e00340058f33003a3cc446788b1118e29cc7a6874d1226234444085410afe3d3e007800d00163cc44638a731e66007416e88f111d6007c26184c91cc61e1c76a80f51dea23527a6c2c11a721b4a7a5c6bb01253d2626585869e8b2d844364eb7801e00340058887118a3adc7a24f47819e0c027a2c2dd1e62231c5398325001e00340058887118a361447f82ef070a240a7a1c8d511ee3d0628a8508873f0e7c79fcd390e5d3cf612c86429e77003c006800b0ab221b2799c6fd005e00b479989169e732eb45a2876a9e6f0b740f78f3587220c8a799c6690b913cc6007800d0016221c797c70311893cb60c8818b06b52b2e7788acb034d3cae0728195023d3ca6007800d0016) (q (ReplayFast.packedGroup 6 0xe3419181ef04023adc48d886d0a82343a474c8fb05be0e744858eb11226003c006800b118a1c1c4648b651c32148c4638a731822234c3bc8b3d030221d42168069005200b44748325064603cc0f78bd9183e06bc0ff82ff12360d84301823b10da150468782a505ae0e8c1ab486d8c06136c27c83f510da17b41d28f4a983f136c38388c7167a23c4475801f1c96150c27c8eeb1837100460f820297b30db460d82fe91d30e747588523084e0b7c4858913001e003400588c50e0e232426d88c714e6304459e818110ea23c4475801f07061f340798321105613e41fa886d1e622292436c02f0052003c006806b0016180c22d886d11d215ac2b48f4b012629e610385ec91d31d1c68786b909ad20ae1c18707119e2a8c4648b07085a23c44758069001e0034005854109ee39ec4368c731056246c3a38f4b0d761abc0a0825f06bd20ae475801f0bb6166c1e387608f9b0b7c1ce890b1d62244c38388c916ca386426d88c714e630444698b3d160e23c4475801f064e388c27e8e7b0a861eec3cb8131106e02dc63983c31542102205bc0cf016d198e0ca81a7030617860bf8ab484db0dbc0cf8f268303003c006800b042e23dc1ce826d03021784493833311060d8c3a487151e26007416488e91e3d178617d806900ce0cf41c08363070a0e74485821711ee00ac01487071e4e231c0ca8a731aea0482136c39d1216019c19e8363042e23dc16f800f001a002c1368707124e148448385e1100a2c1c5b28e190ff20c0406786630666220c63983e307be29e22f0c21711ee09b43838927070a0cf4033802f001e0034005802d1afe198c3898333110613060fc891b08172f5c48b426d870a0e74485821711ee232446788c7160e2d944218a73182235fc1368521120e0d8c3fc81af05be0c040678e191d62244c1ce890b00ce0cf410b88f711e223ac007800d003e002c33183331106377c0fa82151cfa399a136c36311922d943fc839d12160e144638a731afe06bc0f78c1105be38644698779167a3ac448984db11e223ac014800f001a007c005802d118a148c1db82bb04da34ac1098e4b11f6150c11d84f90c061014452439d9d62244c10b88f7001e0034005882b0a36231438388d30ef2102c481838506c60e74602892b032a3c12205c00f001a002c2f08bd905be085c47b8eb10bc203ec007800d001620ac28d88c512261c1c4648b651c32234c3bc88d11102231c53988cf10862c1c28c890702d613bc17d802b005213041c18183064a0c8c08f8337042236143e6836d081513062f0808d085a01a4006835f06b2097c1b08d77072224ac2b784c10e8535de10b88f705be003c006800b1056146c462870711a61de44638a73156a0c940ca87cc8983085c47b8eb10bc203ec16f800f001a002c415851b118a244c38388c916ca0c0406782ff1c32234c3bc88c714e6233c55188b10a32241c0b5856f0e8e1d2c0c986770d5e00740ca88a509962ad41df8d0315fe13046bb4b95801e003400587491e5d2ad6216800f001a002c1dc8c0506c22ad2415c21711ee3ac42f080fb00ce00a401581211de214222f0c5e112560e447588913042e20ac005800d001e178449583911d62019c0d3821711ee0b7c0158029024203941928807195a238446987310e5e1504797892b085a003c006800b0a0a2e544608ba1122d2e56345867b1236248c3a98f62905713bc47b82df11e223ac007800d0016146c46287071b0a231c57d8a731a6e1cbc5a28d888bc3003c006800b1dea085c47b8eb100ce069c4798f1d06c23b1c2f089270a361d2453887430f072afc28245e186de0db410b88f71d62244c16f82fb005600a401687010f061c1c15d83b5118e29cc192832301ca07bc090811f0a320cdc2f0823a8f53380402345e181ca0b7c38388c714e634ac4688881119e2a8c21688f111d6003c006801f00161bfc28785950bc20fd421188a5092e2ab40ff85d71c9600740bd8b948f071c042778eb11226085c47b82df05f600ac01487071192233c46388d111a62c1c4218a7311021de41928323077a03940cc8121023e146419b890704223614205c8f111d6007c07b87a90f5a1e243c1882b098a379c1f183e1008e1d8421881ff0942102a78eceb100ce069c78283831d8e1c8c3a14d778e0a234444088cf154623c4475801f07660b1c6bb8e4b0eba161425085d69e0b3ac410b88f705be00ac014800f001a002c782832501ca048428d88c50e0e234c3bc87cc9e0b003c006800b100e32b441188d3076e3cbc007800d0016146c1828f1d003a0ccc78247cd9d62244c1dc8199076e13bc10b88f705be0bec0158029001e003400580e50242047c28d8337118a08443838d851192231c07b8b6514e61ea417f83230f9a09b40d781d29ecb1e243d44f4b8d723d2a763c42d00d2003c006800b07060e1443a83571d8e1d1a7b1c42d0e0e249c38a85e10dfd3d8615b83ac9ebf09641d1835e94f323c4475801f03a229e270cc36f1c311ec6475801f064206bc3d8454d8a9a0fec27c4f3f87220b7c79f4f5d832a0482602c38518093b1e15880930d6a097a6bac4ef05be10b4007800d001603940828187064a06341c28ab586b221d20c0c02b0052002c0928129030204123d8cec70ec1085e007800d001621b410b85351225085e007800d00161ec446282fb020e) (ReplayFast.packedGroup 6 0x3c005800d042e0c1446a4217801e002c00683f7114a007c47f842d005600b418b833111760cbc4418067042e244c28e89070817136c7764217801e002c00683f7114a007c47f842d005600b418b832f110607e419888bb01de0ca4403821687ef007c47f842d005600b418b80670e2600bc205439d900a2c1c639421790460c641b08bfc80cf002c006800f003e23fc03382e700d701ac43a4181803e23fc216802b005a0c62033c00f001a002c0338093870a21d400f88ff00d710b4015802d1891019e00f88ff085a00ac007800d001600b40338807195a208c4698705124e0c5c18c832f06620d8444188bb07720edc16481a11246244c3ac89170c0a1c52033c00f001a002c033882316a63cbc0338323064a039400f88ff085a00ac007800d001600b418b832f0662220c45d81f901de246c46a8ad3120e3d144138881001e00340058913034201ac7a4801c80d71d4c5b64067864a039400f88ff085a00ac014800f001a002c016831906c20ee40ca8121117603bc0d089130016003c0068f4511a9007e049892b0722007c033806b11ce1de4331406b873a242c049892b1d622ebc4894067803e01ac1ce890b1d62244c049892b0a8a0e4410b88f700ce00ac014880b100e1e7c4118e2301ca1304090401f873a242c7588913012624ac2a28391042e23dc16f88f111d600ac014801f0302178438389270a42241c26d83f7100a202c4038b0716ca1e7c440882311c23d54711854d1bce2f6439980e501ea1e2408f8a5f032a2eea1fbc2df1d62085c47b8181012624ac035839100ce00ac014832501ca047c0ca81a702fe0fdc473877915690fde7588067030200ac10b88f700520b7c1ce890b012624ac1c8832501ca047c0d3817f032a03cc1918c1112261784383892709b61484483806b0a8a10b447888eb001e003400f800b177a1ccc43a8d3906b22ad41b088230ff62d0417f854d09f206bc1fb45e180d6024c49583911d62085c47b82df00ce00ac01488c711a629cc3bc832501ca047c260c1950bc2069a0c0c39d12163ac448980931256003c006800b03021ec41ce890b1d62244c049892b0a8a0e4410b88f705be00bc007800d001600b429083330e26241c44184db0f9a130419147cd9016201c3cf88e117ee13e4399891b07ea19dc2f647b1873a242c7588913012624ac1c882df03de0c8c403832191c22eba035c09312560e4410b88f705be00ac014800f001a002c3d8808d031a060c08f806b03de082c1918333195a39e4462406b8f62060c10b88f7005200ac0c6811f011a3ac41ce890b012624ac4898069001e0034005806b05aa0ccc0c0c8c50e0e30b4463406b8f62060c10b88f7005200ac0c68121023e05ac0478eb1073a242c049892b0722244c2a282df11e223ac007800d003e002c0c0890706420ccc388888300d6136c33b873311c223943fd8807168222044748e19064615346f381f515051ec6758839d0126085c47b8067005600a400581a7020a0eb47b08121023e024415482b303020c84388806b830201ac4834321873a3ac42914181873a242c7588913012624ac2a28391042e23dc16f82fb0052003c006800b005a148446283370e0e08ec26d88c70c062bec5398b3d114a1ccc19185d509f101ae1ce8eb1042e23dc007806b084e1084269818111f60ccc2914181812624ac1c8839d12160bec007800d0016084419b87130bda1bc4452801d07fe2c52049c39d12163ac4489821711ee00ac014800f001a002c0c0887506421ec43e68809101622c43cf882b09b60e8c1d28093020a048408f852106661c4438989071106082c436873f0a8212d45fb8f0290db003c006800b0cee3c94702801c905721b475883210f62085c47b802b00522b2c090882b023d2b2e3e68cad11a6002c1ce895d172a1d0a415c71110561d0a436c7cd10161e7c758800b001e003419087b1073a242c10b88f7005600a40828121023e148438889070e821d0c26d8f4b0a823be23e6ceb10016003c006818110ea0c843d8839d1216085c47b82df005600a43e68121023e14843888333120e220c033806b10da0e0c1d183a50a7e0c8c049856903f21cfc35c891a90db136c007800d00161d043a18677097215044158f4b0126229435b8f009057019c035856b0a7d1f36190800b073a04144ae818d15091ec6033874915950c86005800f001a06047588913118a0e744858707118e29cc469877910da198c60f8b3d11922d9458382df11e223ac00f84db1c320c841938e2309fa1f3473d8c5f019e31cc3d883e31eb60bfa190c39d1216002c007800d030221d47588913118a1c1c4638a7311a61de44368663183e2344440821711ee00ac01480e501e60c84090882b032a1602331ceb1042e23dc16f8067005600a419280e50cc6048260fc21711ee0b7c0158029071a34ac76483bd01ca3d72436c39d12163ac4489800f001a002c462870711a222044638b3d14e6085c47b82df05f621b41088337183e31e41c681f5064531e616f839d12163ac4489870711922d944748e19118e29cc60888d111022c1c005800f001a060443a88f111d6007c52f8e4b0f12000c0f88f5706460c9c415857e983f136c01580290a8631e47958e2291d30db46ee486d873a3ac4291890b001e003400588c50e0e231c59e8a73030221d416f88fb11d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5a34bc4a50e490e4e1c986970e5d2eae0228baa9e570f745e2449b893612943684f2587222a6a78fc2c9077d3c76069896c9e270b9c6194f0587ae108a363c271076d16d64c680650b42169404284ef084a168c2da86c713320c444ce8991132a029404f87031192233c5838aa31ac225f422d898587ba31ca363c0a50146020c04286690dda1bcc3a586c68b6b0c444ce85a11322168c4ca8595014a028c2da8703119e2a8c4c289990c0e25f403283ff0bae314433b89a10e961bba4c2c311133a16844c88f050e06233c55188c9160e22bc2d385a510aa029c2d189950b2a24b447786790bae01944c285351ac2100c4c4897d18e6183c75e83e512e220b472f875e9e23050c1ae4f0586222d2c4ce4db589b636d2071c52101c53c0e0d08cd49e030f4c1f84ef9841e08ea77bc2c909961b644578de1901e310a697c7c9100a2a6a632c3ad06ad2b6668e820a8b1316246328ad912f1319638588c714e6028404f82e7070a0c940728c6495b313bc77c8701066e0bbc4c687718b421bfa2c4cef7134216244c4874d1bc1162677b89a1010a020c04084ef1df20cb44ba8d2f06c625e41b7836d06c21c144638a731822233c45882df0b12263456c89990b423c0432585c504461dc439c85e89e031c144638a73119e22c449688ef1e9a398c76d86db0cee0ebc5df85e88b132b644cc82df125a23bc39385890c961cfc7a686771cc61b42697c705118e29cc4648b6505be028c050809f11ee0c040e680c7047634bc0904ef98142027c0408ee89def1c2c4648b071dee039404f80a101de25b477ac12118fb031c62f4c5385d207c479a4c4798fa2644629898d0e0e231c57d808301020214623865f0cd226544cc8c6f0a8a3bd2623cef70e0e23245838c4699ff028404f84db09d6031c0698cfe988f170c1ee80e50142027c26d84eb018e04846234ef7810602040428703118e2cf41b48ef5982e14d44c44ee9824e04a405c81049d8f0f7466bc4db162531f6052809f1d8e1c0c46788c715462bec59e898d039225f426d84f907ea117c3038c7c83932cf457d892d014a028c04a88ef07fe2fdc27f81c90dea138c27086770d021a2c34a87310bb626644ca81790cae37c466b86ec9d8f151460089889d8714d460b4eb7840a08ea759c42507ae0f543204cf386ee33ca742c9fd100627da49cc38505ce24e474283409d630bbc189837586e60dd4039416585e2169c18b83130b8a171c0b28493051601ca748c76f11513a263008b0483932b3c59e81c89cfb0cbc198804e9cf3169c2e44e17892a05a40394a878a7a2a1c5358e0186f21c9a6eec2070bd136560c780fe9b231cbc5a2802f052e297a6bcc06905d21d926bbc0d51c362d3c62f4d7592da004c00a8011117535ae16f83229a8713244204c798cf2278a60fca1b1c6a27b25f2c9bd13c227946c789d49777285c74e89ec976f11345f14b95841e071c748423784761c4c11b4b5f858e2a0a566c3c31d65002e0058acc96a3002c7744b3180163b0a58fc00b166119860058660962b002c6a14acb80162eda563c00b1b212ad60058e168cb7002c32d415d80160572044c00b011125a60058968810f002c043403d801600f2045c00b011500fe005803e951b002c6b54041801601024a2c00b12892a2e0058d78950f002c5f24a6b80162d7a495c00b1515249e0058ac69247002c5464073801601ca48dc00b150d19960058664922f05a40af835a922729ac6b0490b890a11ca483c28305ad240e130828c91ff09ec12e48fb82be051a47bc2df163d23ce5778c0a91e30c5418c832f03d123ae4758167062923ae1bf832f03d2059c18c486d8cf62eca420c5450afd20ae27e84a109f503b607684fb02e60432413c0ef0219206628e8d948f9b16a43598f3c8f631abc3a047958e961d023acc4230a1d198e1c187428bc32d041b4454d8d161cba260c2bb076d10b60d0810c87ef066454142178e961d0a0dbc4db0f91060626d84fc80d712e432040678d6a15a43a3402f82e205cc398402d85921c145a883b680571d1c36f8742801f0a74007402988ca18ca00fc1b7035e0bfa007c293076d00362d18e88801710b4479802b005a007c47f80291246245c18c800b11f6210440c400b801e002c006802f114a07e4033402f922e00a4491802f005a17c45eb406985d6137c3e44067801e00340058067118a1c1c4638a7300d2007c47f8d7f00d5024e2c3849b099d00a60148eb1122500a6007800d0016019c4628069003e23fc0158029005a1c1c46388d314e61de40c08361076e0ee415d82c9032a068447d88f7065a047c11b80e503de0ca2034c00b001a003c0494067803e23fc007800d0016019c1c2806a80cf003c006800b00d2007400f88ff085a00ac0168317066222ec18c836100ce085c46a85130a2e244c48381a109960ee4667882680d3003c005800d003e23fc216802b005a0c5c19888bb063201a4495837707ee242c77b8f1087ef007c47f842d005600b418c800b001a003c1bb890305ce0e4418b833111760cbc441836100ce23c447585130a2e244c48381a1008a330c4118821103e1ecc40387c115f604440898d7f07420d0c5a280e701a207d43ca406980ce10b4015802d003e23fc18b871100d2003c006800b07ee0e0c1c288750e8231fc3a18f250d3e097c0c5835e87ef) (ReplayFast.packedGroup 6 0x26360d08c9114fd10b6069842c8353069c0d48161009a04924c4c4db10c21bec2028403195a33824c2c56d13031ad439f497d856e1b024bcc2df01de034c0d08a9b185204324b8ca93153525b622e845f09160fc24a2c04d048124b615a806380c2018a0bbc72902ed009617d80248d7f0b7c63845b58be616d235ec6bd01221afa47fc6f71af122ce01c8eea82ef0bec0bb48558cae34ea012c72900491dfe01b8df08b6b0a6c7344589923237d2188c59718a105f601c817c820716b46b840a58d5e2c92051c4af1e9502860df88fe813f02fc765409580c2004c0088015114902165e8808380c2004400a8013128902060308b7280c7004c55a406180c625f44c685b500c2182c30786070bea26744b8899913220b2438288cf11621f7c45981f9043207342e483dd089a24b2032c1e70b910186031897d06222674030870711922c1c0408519130226140328311133a0184383806312fa020428c898116a626342da85c30c960252040c065062225b40428083010225d44ce870711922d9416f898d0b6a034c61381cd0b8e0f745c54061862226740428083010201944ba806312fa029404f846108be0f7438388c9160e018420b89810b12040c67f406186222634031897d014a027c23083dd125a0214041808100ca25d44ce870711922d941f3845f05be028c05080611dc61dfc19c88550242031c0708303002e073477c48558b6a03e442a8f7b0dfd24b60428083010201944ba899d0e0e232419b8b8b1e5e3c72477c10d0f6e218a3bfc98d00c625f430780a3013e020c7a646358b2e2e02085c2e70efd01960858aef00ca23bc188899d180226244c6806312fa16d4052809f09b61c1c46788c711622cf431a85c30b8e116c3258cf7193a078c1fa8999132a25c427c8c4f059215044d086d30e3e319a31ac98d00c625f42da863491df0c444ce898d00c625f42da860f0c0e17d438589711332264446488cf059207e458388b10fbe086445981cd130a1722459c64b193a345436948a391660fb234bc2f50dfd018e188899d00ca136c58680628b7f19e476d406380c60192183c51b06621c6a031c311180226242da898d00c6170c67b899909960c1c4c88427180233dc4cc899d0c9613bc2da852309b61c0c62388cf118e26844588b3d0da219dc2f383f509f2150438f873e860f018c4c68c01131216d42e1864b19ee32744cc89950393132c33c8cb51ac1018e031810b86222672031ca89131a042c2fb85f1133207244b88c011312132c21385b500c6021418381e70e0a006c0de88cf084222c42f7867715fd0c1e4c085b50142027c0408703118e29cc37f82dd05de0bcc186830712f2041408f838519910726085898d0bee25c42f889990b6a17243258d331802368c4c4410b951226044c685b5132207244cc810b14d22b3c6b08995193a1722085cc0113122a244c0899107fe07244cc84cb131a1c04213862103c61c0c4678843086a16fc0e68085010602044ba870311a222044648b650e020b7c1818c011312161c7c1810b12d90726544898113220ffc4c685b50d92182467b8971039217240e6870b03f224b447788cf118e1f7c5518a73167a176c2ee86f50dee165c2cd86971c9a1a6c77788a2839330044c4898d0a8a1c2c46788c7154607225adc6f71e692cd60228b35184d02560428083010225d44648b0717f625b45ad899918be035463983dd09b613bc5b388cf15461c04457898d0b6a24b4052809f012a23bc7bf89791f0a3e0c68f865f0dee0f1c4ca8e330b2e3c242cf836d13221d9437f8eb70f160bdc1f188551f0225f27c2c98d180226242da808312e20b2461f86d312fa19dc7c2865f132a19e44c886ff0bea3ddc2f44f858cee26342da85c30b9217d447689910c8634525adc8c9160e300463983dd09b613bc380898d0b6a19a42e185f10c0e26442918b5a9a3f23245838c7307ba0214041808112ea2fec4b684ef0e0226347c1865f0cd2265468f89989f07263460085b50b861724307822d0a463cba68fc8c9160e300463983dd09de233c5518701131a16d4052809f1e12171c0ec8d1f13221bfc17b88550b12148c7c0c41108b5347e4648b07180231cc1ee84db09de233c5518701014a027c5ad8d1f18da148a784cf09131938ce4648b0718be035463983dd119e2a8c5b2898d0b6a0bfc0e685c70b92197c3348995133238cc4b88f098c1e17dc4be8d61132138ce4c685b51802262463983dd039a17243348999115e21f4411892d012a23bc0e882c917ea0edc3698f57098638cc7844f7f96ca0b841b187c9078e0b841ee898d0b6a24b404a88ef05fe07342e385c90cbe26542cb89910bee17d44b8897d07c638fa7bec51b02513d3611f8f4d041d3dee4c680a3013e07640e3823a970715245c14317865a0c5a75bc98d0bee028c04f81d91d6d3de61c88d6a9eef071c1054f6d9eda082a0f4c1bf03d11db63b683709eeb32840234f7384b6190a7b8c0e515e53dbe3bc8e069edb071c37f4f6b85be0c9a7b4c7490e292f3e3528bce9ecf0b7c54d4f6384e209dc1df4f5d88fe161a7adc26f05953d36051809f048206f411f4f4b87aa108a7a2c6890db12f565ea82ca9e631b143214f2f8142027c0308129024e02e40704b5f85822d7a5adc8c7167a232458380a1013e2d6c62f84fd018e039409047258be6)) (q (ReplayFast.packedGroup 6 0xadc6be8d0aa07f405481ec8650a99320e46188d5118222fc64188a495cb293c5068a4913a228744dc85970d160ffc5724ae794ae283c4e98a4b143e26ec1ff8707008a2b9a81dc50f0a0a146c04f4c8389b6320a742c9f51d0a26fa81cc6c30105121624283d107d92e264cc8b890a1d40de4fd8a5702ee279a5ddcbbb138540d651a8a31146640544e3503393f6279c1708342a06327b40bb89d8a05f29445078a55143e292c1ff84db0b2e19e4686502d94ae293c5068a1d149215341ff8865062140ae58188f4a0533fc44f68c69134d326e1708c9aa04f27f45288a1f149627a452b82e1204b165c62e5023829627f2810c3631b8d407e4348091074d407643483d10115311e62389e0a0370f3c210444b8896122c26950198c023d0280bc3510dfd40560fc8a80a027201c60750038176400a595c4db16554046225848b07e534c652389cf141626dc6988a1aa01f0e8c1d28012a01b272451d8a3d0a9a2194401500b8e621cbc7f086811fc53fde16f87050602234c3bc8ff701a629dc4d1500993f6371c4d35007856e0abc321500593a6292c53b8a56a007056c0a2500193c227644f18d6113ad3ffe048808f074d3ff64e589f51c6a27827fdc125024e05840704ff98b2e17627fbca3113ea278474a89b29feb27e44f28a351caa26da7f9c4db143539de73b89c69fe3136c4f64fef889a3fb621e85049fd728f450a8a3b140a0ffc1884e619cc2293a7f4ca3d0d1628ea7f3c70314913f9619783129f9b3f3450a4fe39462151450b4fe194aa286c2a28a349fbf0b641464fdd87fe28627edca4b1462285c4e58a451366313c6dd8f889fb333dc6b04fd794363bfe52a8a47149a3f543458efe9a0329545238d0114993f5652383ff14153f4e51e859714753f4650e8545146d3f3e048808f07593f362a28a2e9f970c4c18c832d01bd3f262d386969f8f0b7c53b4fc5900a232438189b91ece28727e1c4491f83122c1f64fbf95420c8a0c3c187017e04127dec1291abe014a7ddc5a10a16142425a8f049f7307dc34785d88587004c16149918b2e26427dbc37d0cde1c9a624c2ef18913e3e7c783189f6b1bfc17882f300813ece2d085e70bde17dc1054fb181fa143a7d7c5a10bee07645624fad859234ca795c8b110861b44795842e9f57077c18d4fa98a0a142420f80fb13311ea60cf81a10f5134ce6998c3e9f4f17bc2f685a10c453e962d085f70bd13e8e5f6845a9f4315bc2b680629e9716847a54f9f8d5a1e527cec015083216427cdce5513653c2635c8f089f3310740204f97906e1e2a3cec41d0bdd11de24384768587004400a88c284e709cc161821e8337066c3ce4f95802a004400988d4969b2d347c44f9383c6272a7c8c16701bd35ee11f823d05020b5a3e8c5ad0b5600f22c8cd7b0a1d0a66092811f02b2069c2c8873e84cf06bc14c82670fa12dde5bb85829f1f0bcc17888c29f1b03bc2164df789b62182348c6930d2136de7ab8df699071a2c6db46e789b6320a371c6e70dc60a323e8c2030fa2074a7c5cb3f170e148430e4d4186f235025acc74d16b134063458d0118793e261648aec9b4f17a46d385ea9f0f013c22c4f8586fa0c627c1c59718b53e062f785e90bea10827bfc6bb0e813dee2cb8a5c9e9b0d740c481469e9717d40424f2f86f60de40394e1786f62c7a543c757150d229e3978b45114d1b1e13b86c680c3018470b4e7d80c239f2758c0611d612a1e0308a8682cb01840b2400b80c2002a5a8c06116a12c7e0308b1e8cc301843304b1580c22c52565c06115952b1e0308ac68cb7018432d415d80c20572009c061002500460308010802b018400a4d7b80c235ea535c06114d52b0e0308ac2924f0184493404f80c2013a028c06100a12afe0308abe80e70184039491b80c2246a332c0610cc923ee1ae8357031223ea78ec4dd09be2a82784c4150bd93be603080630022005400980410bd92f3e3528bcf0bce10540404eef8cb21912096c78b025a1e5a775c5a50b4e2312765c06116a21c9c14483189ceb018400a8e7494db01842b4856b14d93ade1c88a549d1f1bdc1934e7783f228c2429c391064913562c9848d09a91e0e030855d16b21cfc1d2878286eb01841ba485185160a2418d41fd909e214442987930f1207f406687649cd301842ff845b08ae14840274e4d80c219943214e338a0a143c28c80fe925701844954e2580c20de44954df580c2005473b4df18966368e2998af31af3057c4ce4d71817203fa6a2c1911a8912fe1fe84bf0869354637e85eb12b234ee15a820a9a53389427e4d1f8a8a33aa12ec6470c820ac412e487580c2004c008801510e9342e3208d0b0c8934561c28ce09a1716c4157825c99ff018429b853916a22c5267bcaa311c634a2676c54519d913fe1ff8d611a1613fa664c6fd031e3a3a65ac5c30b9611842d3804d03cd327625783d508e5324630085e895b7180c56d4c7985ee0bd445e4c718d761d1a4cec1871339319e2f885e898a317d42f44c478d16278a3e8c7d10f953006026852697a31aac39f4b8b84860a32167c2cf0ddd08c60308231009d2dce1998d50967703bc4d2432b87320b9c1954b318a26141255ac2e713a92a4e2438474951306341d349a18a66057c0a2499d817e05124ccc06100222cc24cac9e518f22782241c4a70906135a4c8cb3b193d) (q (ReplayFast.packedGroup 6 0x26f2870c9e121bf41e44de50dd948a363c4e650db8b6e1bfa1cec39d0e921c9c2488bdd12560a1c2db8eb49a6334c44f24ffd941240544e04fdf870a3ff260fcc1f138518f6295874721261adc31e8fdea1b329cc83c50d79b1e270a86ac39d0c162f8a7f6c31906260cc406f439d97ba2f8c2fa860f0c0e0e7486a8fed206d435629a83dd1fda408c866814b137e27d43408b130dea2e027f6c53520d90e765ee8be30c1e17d41ee8fed21aa27ec52489d1143a0e7483c50d58e06231c5398cd7216542763bc8e34a0f307e452c4c3585ce30d269accd711a9320669a885897d71c0c4638afb167a41846408beb1fe132066f98beb13d627d44f6854517ed2fae1c590791acd05de866870511a61de40bb8beb137d05de0bb8c8113792fae1c88dae95f3052c57c870494eb2fac53a4e9d81de36aa6edc9fb149e2744524868b1bb6200a6f6cded13ea3a7484e4ded9bda29d64fb8a75139937ce5188df313e1434e8628a56a1a30e2c4f550458e62411434590c698df359c63789f6a07f27ec1cc903ea19f421c5b150cd93f205dc4f250cb93ee05dc4f150c9829627c257ccaf91d09431e1c589f4a17f27dc4f589f5217e27e27e8cfd114ad43164fd83992059427e84f872c98df31bc4fc4caf82b232ba861d01311c101ae237806aa18315144f650bf9ac227b27eeca451412374c7ee842ea17b0e1464d50bb94622e8c50150b9942e31a44d942718db209c43684f1f9e3e272a609ca0d146e292450e8a5309960ffc60985dc95d72bac47e50b7954630c285ac337023d42ce4f68385177542c65198a81146142be6c98986a15b0b244e450ab85ce1f22854c201214f03cc4594b3b96762762852c0b90079428e32082b10c8d428653389f2a13f42743408d6713f142766b389f49afb1adc6be509b8d6e09443215099827e021a84bc6bb040e17ba84ac2f11561424e2598868a123299c74ec3991d3a2382847c5b104aa191a83fc385068d2ad616f8ab4a0c32864519904516fd41561c589f2a08b0e2c4fb4451802205121a9c45120fe0f441e9835320a641542e09061125641141d6508da10e1cbc432908ca10f421c340867b1489423639788e311621b645238a0b14362e945265087948e1a2c526505588a241fc1a9905307a60f4482a849107e6185c830892b06f20eb484481eb0dfd2e365c6808aa0ff124482a8bdd0b6e170475a41eb85de07aa82ac451092241541e883cf06a6414c83f85c107ce24ac29a8379158e422400a908d09b21d6c84387390975423682a845106a6414c83f85c112560de48448c570759422615782a905194186843901686a70f4c1e88647200e296c1a985330322418283fc49107e6113483f9055079e11441ee908b12560de429a9088a11741c482650898eb61c9a826d04d1429421e1d18569002941fe82a83d307a21144495907f210b095c323507f88a212441f986150bf6404482a83cf07a241fc1c1900d1485405e80b8532a107335c50f50818976005283fc3a3074a00542b486ab097541161549044a0fb0eb4829c19120a541ee37f82f705ea2a327e3ca451f8e2732802c9e905be401283cc54d1fc507ae17a81eaa0bb1bf42d8905ca0ef00444ba80951bea3f1c46250718aca1412820c2ef208141562288bdd17c6181c82a853520e141d680382570c86191c23786c4a0e341c45ee5073831a2662838c92b20df0de43ad8ac6a07f295c52789d1149240fc529506d8eb6002a835c92b06f22b1a82acbdd17c6181c30785c10b6e41542284349869e0d24146505587460b64495904586f241141464fed8aca3fb2828ca77139940c68188a1e8e7714ac32084b90d8911461d4873b20a216dc2e08491203e402475a8450a0972d547c4501f8a561cf432044518a6a11427fdc31306360bcc06f44518e764024825873b20a216dc5f18bb708a217d4307860720aa401c1c183dd066e0e9c5448183024e3a744118ff51ff61c144fd901f13a141561c186ff15720b7417988a5118a29dc441504b8e763fb4804c01908e2412a7f6cbe3176e3fb239dc73b07513f160c885630102005415b85ee8e7741447e2801b003240242db873b0dfe002c17c4ffb9192231c5838a7318e62eea7e2d00920a217042db849117c62edc75a84510bea183c3038fc507513fde17882f315193f160c8838307ba15942ac873b0dfe14e4563800b1de20d847fb80c1017a0cdc5f2811f1f893fde1c18105066e2f947fd8fc59f8a2d947fb879aa0134154804479b93f6293c50e8a4913ce136c639859705c21e6a78dc9fb1372279c06982e11e3541a60b381690631419e4f680ef134d400680089e4a01341442e085b717c62edc228843d0bea183c3039008a0cb40dc0a590639fe22c4a80fce3513cd40262488eb50a0a24ac29a8539203e414c1c181a7074e024415782a910d20a34299836116a204ac4ce8be502420b7c80483430f823f1280fd0532006407c29950618972005282fccf11572021a82ec0c5010d3a764038b530e0a27ec4e88e9d1491416e283899d0a6541660908334a0af16542f78fd2a0ab00641e8904aa0a7023c0c488690a6541462488bed17ba3c0400c90470a660ea400d80190e761c9c827cb511a0d413666b8a40a097411c299504985ce3172823c15f03120512822c34f0dfd410e321834f174141061ba83189a17) (ReplayFast.packedGroup 6 0xfb4310908507820f3c299814110b61bfc16e83550e8e0a3433b82bb059a005424b82ef067a21345cd8b2b15ee00a44cd8a1d154e304a595ca531fe62c4a42dc4850a660504842826306f20f7457986ff01ca1d1c16e82ef06aa19dc14682bb059a2e2424b884d867a216c4268af7940e28c47f384cb15ed2136014892512c6266c5068a4f13ce28dc2cb84cb0db222bc456888d0ff6201c407901300d238647648d03071e399a014c7031192233c4698b0716ca22544588aa30ef22bac36986d91c1e11fc58984ed0dea1764014815502a20efa014c78f00be1fac44f884d1db200a4329485b932e24844af8a53148e28d44f287091192233c46388d316ca2a8c53987791c32340c7648c091c950c867ec85c10b6e01ac24883dd20ca18343058eb500a6121400c83cf0a66057c0a08073210a41b429a8379034e2b1c386870f0dfe40ec77482dd1fb634c442d8eed06422caa776ce5b1dd90c867ee83209657271c5958a3290b73f6c50f8a1313fe26ac7ee84cb10b534c67f08d30a0db0dd41778feca0cb3f64806c92b0a6a41ba7ecc5c100d61244303848507da0f3c299815f028201cc1bc8ac70dca1b7c5db86e29bdb4104177827b2215349634f8a5a9a03165c2ed434da10a095c297846f04a63b741a6835a976f093c840473b808200f428345558a66094c76e82f7203910f62f985ff07e50e7613e864680d701ac296852b0a8212441a98bb7073a15942b185670aaa113421e860b0c2e17fc2858f01133243c45a7873b21da2fba5a7c557125515561ce85670ac615942aa806b176e14b4295854109220d4c1f983ed0b6e17cc306801521e224ac2ab873b169e2fbe52589d314a227f480a8aa520f12d3e39d8bad11c22394403880f11020b3c5fc90348e77273c52381f91a010e7603584910e7624ac3a4872706f20e7400c801b07a6413a4b4cb4f18e525764f589f1193227d239dcbb700d61244495853512d22f841e9895d07e6185c2ff873b15c9257629a892b12d20f4c00d8be1176e01ac2a083dd0b8217cc306860b0e7640bc843895d04c21cb4470880f05b20a341b090e71d0925765db806b0be615043058535125625a41e98be10e7640bc3068053003214e4296835307ba0de459c8ac701c22574386870f1a4925a6296835321de094c76e82f712d12ede035849107ef181430883f2859f27ac4e09079140d01ae03583f70aca0d4c296892b176e44642ab82cf0a6a15045f78a410a821c0c4638afb18de290a5f7c3e717de17dc8368ded206d0ab615882ad0bdd37b6811814b219a27ac65489f097df2fbc51b8a53141a295c5fc8b7522012fbe5f78703118e2bec8808a391952283a5f7d0cf14a90fde1ee904d059e14d44958bb707a60f3c2a0835307ba17041f383f70ad215ac00a8ae70d763dfc2f78723055a4432573cae7146e28745248a5319322832573ccd71436284c225cca913fd0fde5db83e70a6a0b3c03583cf003615041a983dd07ee1d6c00590650bee40bc88a8a6921890fde29a892b0a5a15042ab91171f6640bc8438b63146e293c50e8a4914a63f6450642cf80d60b3c1a9852d12562edc22591190aae12441fb83f30bf629042a0911114850fde03582cf06a614b44958bb7089644642ab828f04c614d42a083e70be22b9c4928963133628dc5278a5714922834822859717de23944408de71c360fdc2c04ae78be218245db806b06a614b4495844b2232155c2a08ded059e17c430483530a5a24ac5db844b2232155c4e98a4b156f27f438190d9118d155e1bc8ab688970b3c29a8539125601ac5db852d09220d4c2ab42cf8a6a24ac5db85690ad61d2c22580150d5a0b3a2abc55707e617ec30a8ae5a01a290a2abc0190a820f741f386090be2148c7788557222a231c38190d28aaf014c1bc8b4301c20cdc0948ae70eea2b92035cbb707a6006c295849114fa01ac8518557223200542b58d3504ba09f488d90f1223a0fcc301912187ba447e8369064a23b1d6c571511b92ca1c9a69ac25712552ede296835307ba43bc5db8bdd1256436c12982f7118a2a3469a425385ea094c1af51198ac6159c00a511789721b0a2abc5570ab6005288acafb167a41145078a1f1496396c5fb5113870a27ca888caef208b41143965107a20e2822887c9e3146610b44da41eb83d61b8a886c2a70519442e1ba835683d707ac1ab5109802a083415c5107948a28647f5c4db17ed08961278225051933de50a8a3f14863fac67b8a2ea20b29145288a09143228cc526908719ee2e8a87bcc4313913cc63a78c7e9a4b421c092872d21ee3f6a298c6fd0a62349267ac2f519e90d3617b834d01123cc2879c2f521e5440e26d8da8a203421c39650ff82820d7a87ec2f70dfd43ee25a84b90bdd1a5e2d68696a1f30bd487a4fdb9fb6292a87bcfdd11c13f6e52383911fb53bb652589d3141e287c77689ba99db28245268ced1465089611282b8a1eb02240458087207123be07788eea1e7096c1af500d87224032878c64121461b12877d0d517b943b682a900ca1d7052c4f94be181222f82874cfe92141439e8438a6711c2239c3bc8fdd148e381c4e54fdd94f6203c81a8fdd062230f48738fd51435439e4078ffd03f20ffc4e150e593fa292c52a8d8f13a540c68119031029627ac4df89f113ea27e41ff8cf703f21a042ee50e39886)))) (q (q (ReplayFast.packedGroup 6 0x203c3e0889511620fbc2ec8d031d260fe41fe820114ea21740f18a531336258c49285c91dd6029c3b2884b08ca18bc327812d06860d842514a7593f6266c49289e7112f0b9c64d8c3302ea02c4550484d8192219438188c715f62b9c1cc884c90cb06cc42ec539163d1b7e44b88e2819300a433486df0192168c0f985c88193032433481b30c12376a064c669036614d4304885d073229d44c789571232272c5228a310e0e367484888c9118e15142a585490d262c1c5398c531256098c0648ec090bb3a14432884c8dbf14d433481b30c1200a442e86690b46172436f8ac7050e24aa42ecaf910b935b606e831a99cb16642eb4cc189361284457880f062118d64fa89bf0c6a27da641c50f08861422623c3ff19ca34f20fbc1f71cfd00a62de802890bb2ad45248a4f13a227ec40181f907322172573d0870e5d23561c88a56917b0b7c81246e58ad22f420d9c06b0366168c2e481f320d61b7c698834d9256168c83a834c8dbf168c30486df11da190a0d9c1b3201917060f0892a89472b1c0ddc5350eb506ce3048607150e06cc2ca86fd0b4a169c2dc85c114ae230c0dd8c49018e429406c87770a523eec72d41bb94ae283c38588cf1546231c4618143190627a44e98a5114963ee446180a712ce24a44cf835f048606ec80281f918620e3c7fc84a307f229822e0c1b30b72169c2d28a870c0e18242e08eeb0286311c6248b39214a03641c185291f7640b22e0c1b3150e181c66085a70b4a1bf42e08f050a6e333457388d48b83023c048808b028624ac1d68edc836701ac2e481b3149629442cb88bd150e295c304806b0b9207cc4f48705118e2cf44678aa30c0e283c51c89d3149623b40f38287158e0d5437286df118636142e08d6d1b95170647681e7050e0d544618c830b81372e1e08929133e125c23684bb07ea10642ed8a1f1cb61dfc2a38bf6836701ac2e481f30c1206cc623ca49149e27444f38c3d83f2200c16f8aa51e6906ce03585c9036622f60ed892a8367182403585c903e623b40f3828706aa33040d9435585ee3c420f9c1e5125506ce03585c9150e181c30481e7050e2b1c37286df0e0a232446788c711a22c1c5518afb11020d5446088bf114a212440e8883119a22f41888c3d0a9a0e540d981f286ab079c14388ed039a0d542e08383202e14bc1ae82dd0e0a231c5398afb11922d945838bad0e5e2d146238fc716ce309c345898f12ae3f8c27783a11b1117060f3828111da17040a0910886ab11b425d841906aa3f8c3ba435587220d52698c47107b6190425b90f0950b0bbc0a18a849a53103c1ed4d25a10e2c02206c40d0115337603585c899070e0c80245c191da17040f34c13802239d25f5c4db19b92ede3518f3c9713028c2874759802a26643ac4b2b88de1a8432041f396ce0fe43bf41bb839e0b8c0f981ba95fb11b400a48d58b4a169c64188d50a8a2332573c44d0a1d2a16299848706ea240e5a1835d055e097a1aac355141228644e683ff0e1229dc46786f7216d215622686fe8b830a1c1ad444d8b4a169c01e435586aa1c121f7ca490622293a035c491005210f403543538d864062035c06b09220f741f7844d00d60d4c01487430e4624ac682874721261ae40158c710b8217d42fb8be305b2006c48185b7802a0504299444d805212442db83f30c0617ec29a844d21de0f3c29c806b07a214cc4ce8019028a2c8c89045b78a6a00a422690ef079e14e403583d10a66267400c814516460f742f885f7223d1136035849107ba41941f7c3ef07e61134282904c87ef283c51c8ea714a90fc60f88e4a83d73f345d6402980d60d4c0f58a8503d601ac248802907e60fc430b83f717da14cc29c80191e0216dc0a2808f21e21b8e8768a428b6f124401483f303d6185c5f6892b1e02421457241eb805212441f9844d07de0f74845802917da1244035853903d60fbc1f9844d20b60f7482641eb80522fb424883f100d614cc49590111e020fbc1a98379210a05040f5861b0d7a12ec00a82cd044907ae0148bed09220fc40358533028224ac1bc83f320220fbc1a986150e4e1b7c5db81ea805301ac1a986e3150a00a486a806b0dc614e41e8853309220fdc3068019028a023416c801b011e24ac2e085b721e20984827828c8dc700a486a83e7079e0f441e0801900d60d4c1ee85390a6a14cc095899d028a023c046817f0dc6368c42a874721b619dc36082dd165629f41218ae7124a266c5248a0d143a28dc60983ff0996136c64c8d2915ef150c5534ae7a0c61c0c46487c120fd21561f3852300320f743048d250e96315c029874500160d8433b80e102423c6c38288cf1546335c19046e38052435400c853907a201ac2998145011e14d41f385b707ba2bdc37190f10eb62b9c0058fd117d6409a371c02921aa170400d83d11256006429c806b0a66051404686e310aa29f413e87268dc717042db82610922341c82786e300152bde01490d507a214e40358533133a372a42dc3991dbd21364fb89fd181627d231ec05321690d563458afc8643270c50b8a1903f23fe2014c06b06a60c8454283211fb217042db835312560de4014860f06aa18f4842435586a624ac03585550a5e0c8401483e71fb201ac1a985330286436c17a874701160224360402992560de413183210a6a3f642e085b700d612441a983dd090a) (q (ReplayFast.packedGroup 6 0x1b02847c9f513f227ac4f6891313ed422e299908f213142062cb8ae69be312dc6f8507f881e38ca83bc0bf173e121c2994f878b4a3c1423a8da28a4f149c7c34f159e2a26fa838c1e11c2539ee2cc859b0ec222cc73d84f886d70dac523506f882641c231ac63513ea27e433c89f68b731bf42dc83129fcf04ac1a34f1b8b4641ba6b4c5971ad10dae50d8a4d06d6273a130ce130b9209841464d15880a100c4ce4c59880a3c6a4cec2e71a29116617381b688a33fcc85542ed990641c44ce840f18b100ae064845908a20bb422c8607019200ac2b4855914da1ab4334874b18ae24ac29b82831fcd3c1e83c8a48986341e45528c3089eb0e9c66242ed88b2032417684518e9641aa176c4590c0e032401585410ad215ac2b285590cd21d2c62b892b0a6e0a0c26987030dde233c4638aa3167a19dc3568f9500220254009801505da22fa015c4590c0e00a406486690a6a1d2c6858c57204e24ac29b853905060a1c26985c90dde1694356802b202e11d4783415982fe0564228436b8b2e13d20e7cbff1bbe25341b581cf1c9509862d38260a0e7168c803906f8c8602842e44e01925619bc700445988b22902777c2af0a563bba685c74b1a1513d64638a73119e2a8c46481f905ce13d222cc0c908b2404e495866f06f2315a7fbc5651fee404a816d06f14092aee20983971c65187e5178a15200a26c222cc53501922aec22c861f0c2a40b42b28703118e29cc7e9892b1f6e27cc51d90df05c2416e62e8a14a05b187c30a80c915761c0c4638a7308b23f4c4958fb71fee2ad462e90b29fef20ec64186e500561ab4839461f81922aec30f902d0ad215ac82d8ff6a0df28ec7f58a14a0db27fc4eb906589b62b9a831c9f513da27ac7f88bf69fef24ac3378ff6a0b71ab481fc0131e5140b60648abb2026187c38188cf154611647e9892b0cde409c7fb8677147628145d18a14a04f023c04886ab074e1d1280cc01900360f64683501788a2005462c50138aca20ec372802b0d5a1d647fdc565031a06247fd8532a02328ec806d079139140160d088269ff7320c5c4415d8746057404444598cb2116430a80c90d3e2aec29a86e51fef24ac29b82d31fcf134c3774d0b8d3e1cfa55dc74b019114c60a18abb06a9116622c892b01921a7c71385310e961b9439f87410ad614ac6858f29802a3b06008889a8a63032434f8e2704ae29f4321864508de14c41c183a3074a41da298c5310055116622c80c89077159439f44598e9633fa18ec0f900790a76293845882fb1a143658eb914bd03260648ec082df05bc0d140c9819205f430c84271316254c51f8a3b148214d45178fe71fa628f438188c9119e231c5518afb06222a0467d854d1e52152c14e876f107606cc18e87c89fcf03240be8535147628fc3408a410eb61c1c4638afb14ce27cc7eecf011e793f6e37c8e189fb3120c26b84ad0c813f1e12b83549e7b14dc79787269e37100c5534f118df213a2780c5390cc93b660ef8ffa9be7299c8608df29da70e0c6794cc7998e3fda767cb6518f505f60be8ec18192290a649c2f506b93036157835895cf0b8464a47ed849e0d5a278c0151da50e5e64990fc82fb2b9c27883970c2a0324495853504c61c0c4638afb21d21c0c4638afb119e2a8c46488951fa60cf44c58a3b1fd2281451e8a2f0e5e3fe42eb8cfb0a920a741fc817d0fca1fb476c8c0c89e303242788a409ceb24ac295852d06f2095c84286fd06b913c63ba80c91482032427885351f9913c651d853509e227cc2778703118e2bec8508a2f0a9615243958e749cff0d8c1db4e7594e6254c4c5891505ce3cd478e8ecf1d8137d64f682e113b1376e4f882e113b9372e37a8b129a53027404c8586985f359c4ea4bb7813a025c4bf83ff08692cae27684e701aa30ba57cc08b08e907560ea825505190e5e1cb8ae78192290255bc56704b200420aec5b105ea057234ac695080a175a2c1c1990b052aae402907894eb16bc2388d2894bb026404d83bc926b00446fa48658b5e24d2426c25700e5170601c80370bb50e5e06483971476272438188c714e613c483c89f289e31964495825706f229f41aa889b0b620bd467a8b2b176e0d740c4801283d309ec0f44397872e032451e44a381ca141a1cbc0c911e628ea0fec19f0b0d06ce25084f10796101a0bbc36f077103260648a57005205dc2d1865f036617244fe81cd03e627a43838aab17fd05de0bb84a3019207f43078a0f149629442cb817714aa295c4b38929133e27a438388c9119e231c4698b650f822a8c5398779193e2a041fc83fd10ca27f45ff8a5d05c20d8c0d78ad7001e02bc3b08a5f072e225a0fec1fd02ee128e25183ef8a6e2d420fec0c902ee29544e982c914ae18842138a4b14a2165c33c89671252267c4f48707119e234c4588aa30ef22bfc3698c9f150211fc24c864b0c9e06cc25189fd20460d8452e82e11c6a15ec1e58ad7071207f426641778192295c33481b31496182455b89d2819300a4064886507de168c32f85c902ee292452986810b8227444fd8a530946299c1c5884d11ce42744f3417780520fbc32f85a30b92170401483ef0cbe168c2e480c910ca128c1b08177109b0a1c32f85a303ba2d44235825c87df03248438865005221345248a5313f640fc52782e70732183c2cb8a67141a238446f88e3100e) (ReplayFast.packedGroup 6 0x35e41c889cb14623744164908c9af3421c69885971af223846f98bac85b7197c16d45b987de08cc39185b887df0fbc563420d8a6a083409190db1db2185c7f490ed8a362dba7cdcf9b14612b261b18ac8a1d33adc7fa50db8246436c30b8a3b190727cc5028a43145e28541cc8c82a1cf1de46024b6f93e6277c5218a2f16de26c2870ce551351437e0a589f4a1b714d476cd0eb041b048c29a820d0c2e3b6451d8cf7a1b2436c67b420d841a28ea86dd0db19fe1d545028a431f9a36fc50a50dba1b228fa76cc123065e185c7f485370a7224ac28d8b511db1320e26d8ba8841b048c86c861d041a14d486d8c830a2e08d428283d5095e434e29b847490a30a2442890d30625083609190d9041a33fc3aa90db93e636e64e48a431f9a36e286cc75321ab3edc49550d3817a037a5ddc8af0db12a961908aa51775237646e8d6aa19f222480a4897870a225a148c291024543168668a54a18328fc3408a429fdf2bec7f750a1943e2c244dd508194362c244db4d79901e35e41904ffba1021d0a7f7d0a114853bfe843867914a12e465c885d69a63441450c86f519d9331e50d8ff31fc23bfa16dc5a30b9234c40f281dd04ba11bc16d8cf101110b6e3628f1a85233fa4386874305da1cfc7fd8985056e1d62106c61d0246145c282840f0826331c6418fef15721bfc11a8291041a429431c863f07520ae416d828105060c62840c73f1ffe25f2272c4db09c92aae4e78451155541965aa9078a0b706f401f4ba987fe2ea27f4c5090a0a028c11a4fdf9fd2290a6bcc807101e35e23c8c7910df62a8c6568d7997460b3a176c73f05da1d0a31acaad18250bb66f8897c846b35e42994123824608d452786350056294c0648535146e3f7c108860f141a0bb43d48df10d8225f415882ab0e8624ac391871f208f078414647a98996292433c899b124a1ea2176c123005608d429a8a3714a618d47ef860f141a132c1088a49149e19e44cd892505da1ea650e8ba507fe223c4078845110222bc21a8e9304e21ea42c34fe78c9a1e1a7efc12313a200ac529823513f63e145274f8785c238d43bc86fa9f0b29247838f15954a405211ac6350052048c4fd802b14a629242d1865f0b9207cc4f38363046a363c4e84ee19ffe3312760c89311552e7e07980cf1dc118d60918a4089cb0b9c3cc436b8ce6076c2e4423392561c7c0f285c8829b291c7f98a4d21022792091c02b04661884064814d09ca00a409190910cee24ac29b85390ce62e7c1b581e506fa172437e8ec086d718d43828ab5119e231c4698aa314e61de4190852706d631742cb8fde9d83169418c8b8b200614ca759cbff13c5341e4e589cd0b2e270c83289bc973f42447594637859218da5a5c9f113aa10b44d34233819200ac0a684e50c1e00a40919091125614dc33981e10b921bf42d28b4b171614cc09590031f0a08ca5c5c4b308e92d2e6f88f8694eb291c409d079139d149e52290791399115650c8a9b1369109651981a1136908ce84783850e062d2c467908f10262a8c64d9000824700ac0a680c909ca0bb4014892b0ce608cc091837d03ca172437e85a50b4e16e43a383190676430406c808682470324015814d0a6a139417682330a7214dc19b8621005203243a38fff09ae048c823853308ea098600d85a51a0d048e0648747003241dc23a84250a66149c69081890532069c22a8122846724ac33980290c1e07842e4873f0e8e1c8c1c1908904c20aec11985b90e062d2c467908f10462a8c73f900085db03245c58cc50a6e14e453a86211ffe0bb253ac73f0e4624ac0f08a7489cb00ac0a684e52122186406485370a722e7c759cdf105d9311621689b08c37285c33c8a1a89cb1394015861b12560df40ef814d019229d45cfcfd313e60b9c82d4ad189b6285253ac92b0e7e33145c5871f218113960a680c914ea1c7c41d84e494eb14e429b802b029a18640648a750122023417684e5a09a3f4c55a89f315a20d8c2724ad198ba2762272c4e50e090bb664182ed0a322e7c07f4a758a7214dc0a680c915a2405c5c5904d13e624ac53a836113be1c1455a84e5918e3f4c56b84e515cd2e2e7fd8cc495a324ac064808f074e2e2c3a24145811e006423681450a6518de73f83bd188a27720a6c02b029a186c2d1865f005217240e681f30e0a233c3ef8637118e29cc4648b6517fe438231bc9f513f226fc1648f14829b05340148235a0e224aa0a6c535019208d435b86b51256199c0a689f30e0623243e082e7222618dc2388a7d0a66090c7f3463795723b0482f863921150a46641863701fa26620a6c92b04c614e43128eb3162a1c0c1b088c911a62d943e08779156a27cc88983430682277c17f8ad7036202ac0a683b707720a440b68ad09d6724ac3338b8b8e4629d638288c911a62d943e0877913e6444c14e463794ea00f46414235819200ac30c823501921c0c469877911921f045b289f31256199c39f87470e460e0c14ec9df05c22ffc1b18e7f039a0d0415d8b8a846b18dc67f80c9125614dc38f872303be01ac71390c5011e135c7598865010e0bcc18c831301b208d414e50c583be1d1c860d089074d18de67f8fef14ea320c6628ab9151200f417980bf0dfe14cc31b892b0e46077c84450b586c62792855ca4d15fe273242ad07710a9427625b84b307b6022a848c08f011a))) (q (ReplayFast.packedGroup 6 0x3f8c47084db168242e26deca150d02299c4708807186a26c23eccc83022209845c481231b7a168c32f85c30b8a0fac0e68fd91eea3b9429090c511da190c323867709663b8c22f8043029627c44f689bf0a8a0b246588afb0fb2087a7bacf751ff63f0c58c868107163e6a7fdc9f113da3fc44d389d50a8a26327e1c65f0b4617140e68a6710b6238441f87fb16822ffc3714dbd8222048c6de8ee521d52e561708b949eeb2b444fc4c83824609846418d799dce35e2684c3311a113b9e2d1865f03e617126bcc1111485320e08882610246408c6bc8ee51906168c32f91229907044409190231af23b946418a4a9dcb0ccc6844b91943e292c4b3899f14a228e452a8a0f0cf2165c1ff8d61099640bc5c8880f0a86151c45783f705920b047ba4e1d9fa61f226a4c45111bd2bd63908d4916a11b8e4ee89a501de0da2272cee518690986371875517120444091892b0e461c7c1308e1d06623abc27281e515ea1712272c9f31486421c7e98a6711c23b9c2728a169dcf0cc46848cf69c3b0984371871f0e4624ac29b87551712048c70e81e50b8a172c37e85a51fca0c4c18c83ed009e1c440ad8533090621a4257845e9c3b09843718755171204440918e1d13e6290c843885b1dce28bc582ca6711ce1de44728881136206847c4858709962724502851716093b9e8438a6711ca2204470880711be3f4c51a8921132e291c4db8a4d03420b9c71880690b020c8c7998549154138763aa8a4313e6421c50a8a6711c22d04403910509b6151463489b09af326144fe4b958716299c70e883e95a30e2c7fa4985943e26ec58489e884c324ac371871f0a6e1d545c48111024609844c28ad12046432c0a590df13aa30f44df4ad1866607842e285cb0b4a391c1f64985a1d60ccc7578a4313e6421c7e98ab514ce2384568879884c30444371871f12561d545c481231dce09844c281e12046052c4fa8d7913a926162e285cb0b4a2f8c28b85090a0a104c4c24261956a09840a581e10b8a16545ca4ee782221b8c3aa8b6e8dc714d40888b89024614dc29c892b0dc62b1c1f78b1f050e2b2c2e585950b4a1c545f185170a422e52371c11102461b8c59f911b21d51b8e08881231b7a31843714dbd82222dba5cacab504c2216c41f84db0f92325446f8859201613a44dd80d313d12e260918b8908a71d4c29a8d1f1b7a1d4c32c87271256436429a8d1f05061bac35186f3050e1c5c38a833508a62e5411d4b898a6a2e226e8c753158e19a459d85a512560a1c1418b9d1f861bca5c4c75302462e2468f8dbd8a421c5268fc5370a7224ac53587270506134a5c4d0d90ea6048c5c48b570e2e0cd429b853912560b4c53584d38de635642694b89a1b22ad408887530246098442d8b89158e19a4495871505060a1c29286f308922e725c4d0d90ea6052c176cfd30a7224ac53582d30e4e1bac1b0867705da27644ee89a51b7a27a2176d0a10e5e23843fd87990602136c06989aa84c327c44f68ff113fa347c4d341118e9209846e881230e921c5413082ed0e2e29c43a182b707062e2435a83a70a6e14e449585352012135c58a866506c2422c31c8acb02220ccc85a4111956a1494088883f1dce2752088cab5107e3b9c4ee811113493b9e4b889b0907f20fc4ec4b898e923fec130d0d90e9229c43a182b7074e06241304b3b8a6e19a456546e59dce2cec4d883631caa25c450942618dca342c29982610a6e14e4846847514d6006c1ec904f18ad2616893823485db1cfc1768743130a1adc5c4512d8e7e1d0c37286ad171144ae16488dca24f41dc4348475089a449a894c42315e5449e24485c29873138c61c416583ba0592671c9af19c626d24b8c0d312e12dce2908b7299c715146d44c6d83f2338c621411189b606840778c35100a202c58387b50f3e31cc08884fd07ba010c6364b0986c60b84584512581b20c52891c5c30b8a12140f081d904b9448640387990b2e149a88fc485223b428c0508646a2370ccc38b51158662391a888ce630b0d44367ff8746a21716942e1510983821712882cc35135d3b661998e4684c314cc24384751db209825aacb55186943be3a88714a1cb0fd425e8456a0cb41947c44b898a2e1d640c4818d171214ca70ece1d11c1436e17387c9100a3c926c6cd671b1a237a6cccd991acd056e05d815b01bd4166199871aa06336ac4e94df39dbe0a464dd8e5513d1083624a848d0de5048e09182910c0a08343a48ac7005224ac1438e131ff520fe4f68a131caa26aa148c5351be6048c1068a710e921d0c15b83830cee416430b861305222ad47fd83a71512060c29c892b162a277c51d8a3f107e0ccc4f98a2f1d9f39544d8483f86c2098c1088953140a28bc50a83ff09962e7c72c80c72062010c5c884350eba3b3c41f5059824608343a490591ff614e458a8361216b27cc51f8a3b1b1e2722840c9f913ca42d41709080a11b315476c50599be6048c1068a710e921d0c15b8611060a342c02985370a720e9c544818303123b6407090310e264162818c719023e149276cc019171614ca6f9c123041a1d2486c8dd199fe3fea5f2c53712562d441448726841b14d4091820d0c1a182c3028029198e3fa43868ac707de0d8449582871c26437c8728be5029635e64df8c3d13ed331e302860d0c1640c430586050c1a00a416d8cc717de) (q (ReplayFast.packedGroup 6 0x114e7778f9e8713290c32f8a5083ab075447040238a6a008a0dccbf11361008e3cd854100461bd437b845312ae28c448c8a1713ea0d8c1c48a4b218e359c6bb88e111be2d043e0836909f20d0c1a083cd1c763a040dc8d8a871327d451885410e920e245238b09136628ec1768e3d1396281c1b18bf91ede2212229c4bf0dea150422989ed13fa27cc6e88ad113f1114e25f8be10b2e165417d84531ab6052c3728a15143218344c2c65f160a028432146e5897e0bec229814b0dea165c37b86e5030a26143068d0919da29424c2ca431a2e28fa372c2fb029626145b7860d1eea2c246714453897e0bec6e88fd321d6184c22944bf8ad615a42cb85950a820e243a486e5097e27cc4fb86f110e91b9650a8a190de23e5225fc5950b2e1d245c886e5097d2e465c884f08dcb1d242cb85950dca0d8c5ca82ed0de243745264b958e9228fc6c789c90e3a326450246e580220054009801d113638f464c8610897f1d2437284be972328bc3788a328dcb165c2ca86e50de22c244da46f18cbe1adc80387408dcb2c244d844bf961235d2247c6f1091e1baa1c4c74f0b2a37447e9869f0cb21b92011c79b0046285c26d89f50a820e246c68a4a8713285c2b58569012a0a3c4fa8a310a8212fc3a48a47161226cc51d8e3d05da281c1c489ca8dcb407c3a043899aee0b8426d8ae710c23e1c43c87f707f60e246f38ddf0b1112fe6e88a3a842b1d3c356874080471e6c2a08215004627b47f889f9097e1b944fe8ad18d0225dc48082df072232c4470880716823044191832509f208040ff90a68dcb15043a489ed13e638f4176906313d626fc43583ff216d12fe2a089a7190a27b2011c79b042a0b842a082fb0046052c25f81850dca27fc50d897f143e24244a38a1309961a0450a8d671b1a0d8c66388e111c6239426e8d090ff6203c45888811a62176474982711c36007c7a346e5897e041c26d8d8d1722290c6638d08830b14840268617095615e40c781851a3112fe17d898515a21a045ca40238f3608542a0856b004612fc50d874906c6285417690d6897f12fc1b184db0e9238f417686e51faa0ffc68686770cf21d0486e865f074e168c8034fd59b1e2702372c9cf1faa30c2308c011002a004c45f44bf85c20e144a9891513162622011c79b0a820bec30882e1004612fc4b589330d7f0e144c44611870a20fa25fc3630d7d0bb61998cbe842b08546e889f2842b0bec10a814b0c260bb43a9871d1a3d0bb617082fb1ba2052c3a9885b0c26114c17642159ba21e6c3728611189a28542a082e106c6254c517902d140a24544c589c91aee219c435886f07fe2c1c5b2884315461de417f88e91b6e176c4a68787001e085425f87928dcb15ac2b482e106c61b945098f9513563e7c1c18e2c8dcb136c17082fb070a1b926e8c7530c0a374438a4c4d8ea6184c88d46118c2214846264ffb89c2100c4304f478f0e3d1c3af4fd981aa13a23cdc11113f60bec3cd4e7b8dea39ea7e2c72921d53f0e394900a92e30b7c4b84faf85ee3eba793c41d1e4d32be2d7905c816f0b9405b483b8d9232ba244c6af107616a43d88b7d0e7e15bc2444fb78eae3edc48745598d5e1d4439f85590b52157c3a08191091302042f78083055e1924803848919393efe19280f501e63efa15fce0f057d23665fb88d88533400c14c4fbd9e5e413a6c8c09b1b213ee653e908a8aa310142a84d1f8a6a347a7d7c6fd21f1240e17789029c8f391c7de4ecb80e23b2a69fc2ef1a7d08ce11983ee9f371d2c8134ded80e237b2793c5ab1f893bfe00d8fae9dcb165c7dc4d51803635426d1c5651b452f3e2fd8bce9cd70b7c61940b789be02da0aec6b702b932be2e68efe98a31684628465b8b62196a42dc33d10b50dae2d3836a98f305fc657490b85de31e2145c3d11215018614580609cb33af41f24e378712066479347d98e0623245b28bff039a234c3bc894d11a222044678aa305c20d8c56b80cf118e251c4bf89090fb228545828a1915ce327c54084dd003e1d8441a8a5f036636fe261857e9af321742e54b058cbe39aa3cdc1110246279c582879a9713035472c4b0f8a8e06642c04b0586c60b8450e8a410b46197c2e285c3039a0f7417f87ff161e31ca3ecc685001e17623cdc111143a136c4f38a4f1492165c57387f706c61fe40e68a4110ba044409185cb07ba1e6a347c92512c6292451b8a1d13ce295c7e884db05c20d8c1c58d6711c2237c4728b410f321f0444083690b32166c8198e1b1d0238ec6c5463f8d1e08047fc42618a8a33ea0eacab50f310446091826103aa3b9c4f9811104c2048c5c4853503aa3b9c3ec863f1b7e28bc6bc885b1fd2146c51d81230d022c126dfc26102462e240ea8ee7147d35e613081d5024635e231fc5170a121c6c11a8e7d09062fb423041d582462e2413085350fb204440ea8fe91a1243b2118d0d1140643844eb422b93fa37cc51c41d58a6a145c28485050e361c5411a840f090611ac6df8bed1c6e046419a8231045624ac391871f03aa0a3439d863f153936fe2d1865f1d6a1bfc0608c8383820be23eccb8904c2320c3ec81231a1228fc51d8d17942a3f346df8a049a13168c32f85c3223e17123ecc1230fb2342409182610fb23b9c6418111171228fc77189f513e227b47f889a70d02151468b8cb09dc7216c6de900b142e) (ReplayFast.packedGroup 6 0x8c5c883c687ef132c07443c7989618341fb8859159e0f1a1fbc4db1fb2312c1ff84270c1a0f1c4478891108a1e7c6568db71fd630442a18dd1133e259c4948a5516be0fda1e3c99f12520ffc10f8ba30bba0f1c7f58af719550f1e2ca886b1ba229542658f2a80971c040118663035223840258b9118963b6450740e996be1b62025c21109b62e441e380d30342154442c8863159e2cf43db8801043e36b4581842d022603a4025877d0ebe166c17185d9035e309a2a8cbfb078f312c4dd41a98cc6329c67683c713d21b244078807035226f487181f916b506a626d8b4113ba15145fb89d70c1613e41fa836901ca1b8c199804d0a423464762845f03520fac04784d6878f33b41e3880f043e28e44c38911100e136c2a888ee878f203c10f8ca719da2d0453d888d166e22ac1e383ff1fd634f45db8af70bb9087e2018ce483a31df43c3804903a2087a1e3c4db168236b44468b37101e139c5b383c719ee01642648ebd19c622d44e98881108122ae4468b37101e2d0453d88ab07fe3fac5d18d3d176e17742a18c069157198c6538ced161e203c68182df0c1a136c5a08dad111a2cdc40384e716ce317c1ee83c71a2e19d40638099032a3af46638b7311560ec45078afb123e3efa587c7b31f1a223459b8b41100e136c4dd896b0a8a2c3a68bc75f105a19d472c84c9199e22d267bcd030ce90f1e20183c70bad331e4078b41100e1fec6088c7b039a171c2ca85d70bb22b842018aa0994f198c6638ced1682201c44684db194e198a676c70100462e443314ce3901e397c40381f9182217746b5838d1165331e6e889e4994f2cdc6e8899714aa3f845874c978ad632161d2874297530b7c5f84b918e9241aa46cc27518f5198e4ef88d90cc6290c51d8fcd2182329c50a84db131624545c88a3a972b2d7c3bc83bc833b06742c041fd83fa1e2255ec42d157a388a5c8c80716822c3e27c8405080623be16f83911f7d198e46c870100461d2479e864b1e023f4c51e8a3b142a28bc4ef8a3f0cf207245028663139231d4457880f21ed198e3a4871d0cc626c2068c1a1161e398c06888ef18bd198e4bc866319092c2616086d28cc71504331415d82ba0bdc0a18f5e95530e8c4c8d00f074a3ca24aec5210c2e4162324c4710b6d057635b825902ba16bc238864891b31c0401186f18ea6380225fc807168230446b58325215213e20c2c0f5214d008e0c289fb0046287452b8fd11492136c2a88d6711c2201c5a084f908060e2c524899b124a325a11ec1e302cb059411e4023830a008c4f38a49097e16542cb8a41149e139632f81f31dce00a42e444bf830a008c4f382850de228dc5298a1d09b627ec52489631336139409180290a8229b43cd828f137212fc4e8832d0b7113964fd82e7143a136c7738a4f1f0a274446c84e51371236610881e3065a059411e804d0f531ea4506423d848208f4153820e904f068461a8c29104d204e295892b0e3e35f2378c18514810a163a590d483ab168c55441858222150401181d50dea06144ab8a311232263c50b89f513c2436452386f11496359c47088e511ce201c5a088810ef20da427c8d431c360f340798a3b050a272c6298e070eca0d943c546f192ba27820c2c1d50dea008c0c289ed13aa27cc86c89f902221504409418583aa165c37b86f50222150401188d90de206144c88cc71dce294482288e1050a44824c8ca15147e290c82a8a2f175228145c88db8830b04444f4814b13be278c6638d09030a3dd2378c1110ad215ac378895d8e9233fc1f78fd28de3165c2ca89df13c625d43a486f091b343646e889de83ab04442a0802303aa285c4fa84db11b2366452548d993c21d241f78a3a83ab008c0ea89d513da27c44bb89011fe204442a090d913f223644fe868107221ccc4708b41101e0da427c840508062a9c2ec48d993e61d241f7481393e225746449115134d17862f088e083ab008c0ea88d90222150440989d9143e286c5d688e1100e41e44e182851dc6061467b48138046236408885411612204c6ea8a3890272c24011811103aa23644c884db10b615045ca8cc71dce204c5f78bad0aa223844728807168222041b484f9215e086c650c403192f0b9c7df481394aa204c45c8bac972b2c2401188d91b712c26011811103aa23644c88b09050b0cbc0888be1198e078c0b2820f0472241c16b8313050a1bf476b4b09804604440ea88d9132215045848cf7172306146de8a42961329546a48bac9323136c2a089e9156a361c61748d983aa04442a085690ad61d2446c89d907de285246cc8d913ba0fbc5174905865e348a46cc8d919fe0fbc4828f8b13212aae3cd89b09323136c555879b12d624cc4d18d75051e12fa482c32f0e2e185c26d8a3f193225ec4828a0905ce26443e48ffb080a2b4643388891c4626265538a8091b3136c4b9893b13ca25d414784bf137a1e6c4d282ed13bd1e6e6348c9718691a3e3d080d6897f0b2483c88091016201c3ef8aa30f3e208c57088d9181232820eac1110a8212fc86c89e913b230bc26d81d4897f04442a085690ad6436447e8973127627644ba821507062ad44c440238a6a008c52484bf0b2e293c520859513f61e6c17d868f14da1b9632f909b12551afe5398b3d182235ac27c81ff116512fe0118a1d13f61e6c52482e112c6266c49285410d7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33546b344bb9be627f21ebc60d1a110d2609481110a82012c28d83331abe0f5c5219101210e2384407834907ea142c072910111c2201c6d589f28833303c4ef43d7948628bc51d8a3f0c4a1a044f98d6711c6239445888811c1e245450284cb1bce386c56e82711bf6194a0cec901127e26fc4d382c918ea3e240d0819d0db23d8c1ca8e6287a7052c1cbc9eb1c0a26fa152c0631af5070e86389b313c239544fa41a9952614ca094c53103520e5c0948a4315ca012c28b8a3b0a36070c2a0823684a728cc2128dd30b0908de5178a3f147a26c450281ed8342132c42e41c38096146c1cb85370a7224ac0e18f2f01be0fd40f641c3a10e0e440e141ed8a36145c028903b0a1e03fc046818d06b6094c6f681ed054a083c11b42cd897614dc26c41298a6206a40258129059a15042b380ff0a160fd4521910111c2203c84383499fa6175c51d42cd8a122d6c04f80ff0a66023c549422588ba0f4c4b641cba07a0c420e1ca3b147a222c18841298a6206a45728af70a6206a402583331d5e185c78b86bd02521bf40e183d70a0a4464495852d0e46093c1ae41c38dfa16cc0e181cb044a158c2b38013125614b4391871f21123b72112c5050a12108c07d872301223192094c04b06663abc78b86ff05ea2a34112856722321c7c1998539125614b407081a70aae0b341a4822f0251089617a8a8d0a0a14241ea841901f6266429b892b1f7a1c7c29982cd06a208920d4c7e70352169c2d285310096146c28b87590a6e14e44958be31e5e2c7c56383550e1a09ec2e547599182233400e88c3114a022c0448087117622fc3ac81a10996150442ec58516ea33ea3f3c1a90b4e16943f3853100962a340a1885d0ac6159c008890b11063d62485c5a50b4e2a340a1885d0ac6159c00880f91f7638f4441c92b0e46093c1aa485d8a0a142483b84af0a6506a602586ff05ee0bd416e87e70a622edc0d4851b0a2e24c4441911910ba1504835870d125614b42e28557039a0e0c491488385ee0bd4460890b1106230c61e88a49263145c29b8fbd158e1c346f2901d07da14cc1e7903a83532edc02586ff05ee0bd416e87e70a622a346038541223214e4495852d163e155c0d4838305520d2419a81cd1262248e49189e91496274c50789bb03f22cd2491c92311c223944078881206a329c3becbf91ffa281a0d4c04b176e1f9c37f82f505ee301c2b18539163e14dc26b8a8d0352182c1f3877c994f291c4f289cf187a29320d4cbb700a6012c37f82f705ea2a343f38c072232150416e85310a6e14e44958fbd0a5a0384778824f06b604841c180e5035228d451c89551cee308a0d4c7e719a6248c5258a5513a6283c0d483251c0a22c44044c07951a14142848b5b079e0f5407d8de50a6614dc29c8fbd1a42069c563870f1c8d2ede3068b918a7224ac58f8d4a96b7141428483d5156f027c299469b855608fa298c69b00962d6c7ee86fd1722050c3918b3306ba2adc2984b918b6216bc44d4b5b9fba1bfc5ad82f705ea226a5b9c5170c2e1c525b4c2f505ee2a345adc71f1cea3342581c49d210922d66ae81e89157078c7f2406f99760c8a025c04b21b222ac45a87010046012c0378b02961f0bac3b2406f85de0ddc3a4872700de24ac5f2827f06aa3fb2581c8ab116a2b94380802300962bde1bb82ef1fca2a560ef892a9247421c399491f89b62a52455c04b11561d2467f48ab8e02008c02588ab0b5e16c4177837712563f1c6a08089010e0eb245ac70100461f9c02548ab8e02008c465804a8fcf0bbc1f783771722198c38f85370a7224ac0f98fed1d62050c1aa870f1672093c83e85ca8cc7168c32f81f30497172403585c480971c0401186631722012c50f866313b2285c4a3897f12121c04011833d1ba206a41c882df0d3628642cb854d11c2237c47387fb100e38c444a80690ef238646b58bd9040207fc3b287e70f16092c70a469b8b46197c83587231256095c8429075093b14bc1ad404b8cc61c04011804b13c22e4438080231496127433b8dd1210e15462d1865f1a6a190a24eca311496374452385451aee263c4ab891909b6312c1c882df11c22394473888d0ff6201c5a088810ef230446b5832509f2350c5ec80f30f1612740fd8765078631ca24ec91912ae398c2bf43c785c619d2025c6630e02008c0d4804a869b136c16f8c11192a0c043cb85990b362da20e8cd930afe1274748869a835319dc6e88b9103a2295484385a30cbe06a20e8cb911ba219dc33c868110760e242d181a983521904321848504ae096c49141a98cbe168c5c8860b0b860f9c1a6404b83522384331804b0e02008c5d98b911471034676e825e80971c040118663172206a447085510cc6012c0d488e1115e03441e384cb18961b6416489d281a3012c0d488e10cc61c0401183c711c2312c4e982c912ce24a450788af10fa208c63a86d903a226ec0d086e31ec603420e8c8af05921b6425e8c750c96208c604860b020e14843be83dd12560744131857d0dc60efc422c36f1cc5074645782c90db2132470781f91aee31cc42c885f159e29cc3ef821f1a063dac72e81d08efb32d42e185cb08c20a1c13d836b0b4a0d5401d404b8cc61c040118b9100951b8e1c682c10779012e02581a911c2154662589e8878f374452a8fe11d6e1cca025c66303522384457804b0e02) (ReplayFast.packedGroup 6 0x15564858081157e17a21a7c48b069e168453a434f8076122c34b834e86a718bc36f872e869f43f42aa86ff06a214cc29c834f21ea0f541a982b7056617ba1a7c34f124639340438f608aab00fc37f83510a7214cc49183d5114900ee378803a893b06ac0c9403f807e01042f541e98836298a0c3c015002600f201dc48b0076127429b8f2f030e107c282850f0a2e332c2068a6a830f14dc0c385a9199a10320c3c92b0a6e2a3437f8ccd05ea3ebc0c38f990aaa07a4452440d8b5616b401e41878dfe0bd47cc903a8077122c01d81870dfa16ac2d6808b02863b744954187891600ec048808f152617fc04286770cc607bc48384150a72230c0d38ac10dfe14cc0c382dd05ee346420683dd184a287c4dd8c7301de32020f5ca15145e3f3448a895313be10a40f54a9380761274535c48b151a0244047853707e61bfc17a82f71f5e427420d8afd059924c616f89de914b17ac2f382b50d8516de30082070bd500ee24e848b14ea00ea2abc4111aa107a64958a8d07b614bc2ab835280772a3437f849d00760b7429b8f2f03d2116c49844d79cde28e20e2c5e90412071487f8ef888b728f4521867b147d00ee24e848b0c0222942db85ab0b5a16a429b8bdd09ae3334020803b08b516de452848b0c021bfc5468faf082229ac2f582070b6d2a3629b8f2f125614e43328257160525b62a2896c914b127424588a514eb16a444d897d8a6e333244dc5ad0b56226a452c48b0c02127429c86ff05ba0bd417b82ef114a248c4be8a6b92560f5429785e70aae1b0a4bec48b0c0216dc10385e90cee24c648a893113bd25b65cb8c4a926328545178a431f9a254c2148c4a92471994668490b8bd624b42f3449d891616842f9849d1f921bfc17b803d1f3217ac2f381291aa2081c25984710d85233624585f30e2e2ba42d0852506620bb4466801b1bca1bfc1f488f4919b168421088cd1589127624585f30b42127433180911176230a483c4b3095e179a461c5371e5e2b62331c5e9096e17aa309c6131c2e170a24ec48b0be6168446188bb120e198c24e49078be61684495828907ce3ebc37f449d9fba197c582872311da127432348c39186122c2f985a10a6e24ac37f828911eb0fb480d8d50919b416c2f548c3891622fe2f988bb8b422e42452c421007e17aa445c53302860d443ac86fe910712cc7e4853302861d6484e44a98952164a42ec1f918451f9e2d285a701111d662d285a701151af617b8b848c27171c6f288ed0c2519261c882df0c3b07e43408c2283b335ec10781d91a3a241c12042b984860ae2309c2f506ad07a61778b4306ae04ec0a181e91fd916e600d8de4891714d4025445d8eaa3f72144c5c70512170a088c08d011e1922025c04b00521594088874f1fee44b438a43d382b60c62088c04b0052159408885650e9229c47ee8743192e25f455f84b302510d265d0806706a22cca16dc91512a6262c541403d808200f428740298052436402582db005237443a98b571a3e184c8754311981a0d7216dc6f1005107b61b08f8e83871bcc37482ab05a9067629c8a6a825340ec299412783de073411d40b58a0a14240518ab6805304a405a8127005228bc0ce89fd1dbe292c52a89d320ca26ea0cec0b50052049c09481110a82427c47088e7100e1de435e861d03d900a605a81290052408c52a834917dd00a605a8127009e012c09481110ace158c2a0909f11c2238c47288e7100e22c4440877903861af40f680290a2e182c773819d0732149c16783f503950b3e22f845d0916135a0cec68110ea27c4147819c805304a405a81270222150484f88e70ef200a40f6ca31218e272c7c489b28053049c0258129016a04442a0909f11c2201c47188b103860b3c4728881101e1a040f680290d020b3c1f782db0e1a40d474285271d4e0c4416483f517e640c20f6cee7206a132c2c28e050342268a0e1d0c521920cd40e18ca30d020f4a093c0b5025207b40939023222a290a093c1ed0096146c05a81290222150484f88e1100e16e487583310e36049c35eca7513f1049e84f88e70ef2238440381270c3b40344f94127a18e272c4fa82c91b560ef407281950a16111c09345b9825204442a0909f11c2203c0f680b50096445486285b90296432c86f9015137d16e62b185a30cbe14ac87841ed8096146c05a812903da408c52a8bef06621c6c30e83498b4613920f6c0b50252012c0f6861d060e43aa0f6c04b0a3607b4198871b005216e20f6c129016a04442a0909f11c2201c16788e5110243145fc90c8816b04a402581ed0a2e2d241a48b6f0252012c0f6851716920d2411586170222150455a909f11c21fec05a84d993e226bc4ee836317e102d684f88e51102237c3e088e109b2070c54b80b48b671f2c0e940b58f6640ac4038ab5134e269449989b507320d8c1d58d7f1cd6386c7188da91d0202d40ff8d8a89b3168c5c843498c2e08de1998eae83db04a40888541069207b451784d9148608dc51d41ed80a20f5c0f6823d8c1a0cbc11e41ed83da27c451c89af13ba359c1c58ac883db43a425d8c6f11ce1de4472888111c622c44709087038616cc12981ed046308c44f545b38ff62ad44d389a511ea25ac49989b513520e14559836317b2386474981ff1c623d1a26cc12907ae0d24088854109b2290a298cf031acd13664d881a113e6)) (q (ReplayFast.packedGroup 6 0x284c50a81cf08950f3605e80c10e06231c59e85411d560fd42b58569079a1684485806b04652b2626583fb187e29e661e858494d729644f843cd8e06231c59e8eab07ea29cc35d89f305ce444c62e832303de415a0e7c5a10bea242c0a6c4111f6903061d182ef1672050c66540bd8aca053405e80c1149e28dc4f380230746294c52486790b2e15042b28a1d1aee136c4cd8963124a109c1478d0d08060ae45838895148241ac39b83cd09f621ac43788b1154632b454081ef039e20b6201840509b63b540ff8c11105a22cc72c8e20879b2c1c33c84db0b2e343420184051336258c492828f154e03d45408a5f101e20bc4578e5918e50ae633c84db0b2e343420184051336249456840c1817a030452689e5148e1c1c46482df0aca165c7f987c8818315042b2814d084e02f409289230182285c484897f128e284c50c89ed13b21c0c2cb83631ef6232446388d109be13745b288811c361f642bf860f099238fc68340c1924602f426d85410e06232446788c711a22c1c3e08aa3167a220459b8eab1c4636b485780c113c626544f0821f1ff2101455340c194e63a6c0608a451a2a27da060c541167a388c06084db13ea0d8c1708ae715ae0f342cf80cf0eca1ef4740838518c9073e17282e3039e1d7c3268da084132a9c27d41cf8da618c415d82b8824b28fc51e870311a2220485788c7167a233c5518915142a28ec7558e230183316454040bd829a1aec49180bd14a6279c4fd8363148231440f7820713a20e1489540bd92461aec0a685650ad615a42a081cf0bea31442d081ef040e08244858ab5066e1c1453588c714e62cf456486ff087e10ec05e80c1064604941c29028839f28fc2a0870311a2220485786bb145e277c51e8703118e2cf414781cf0c06081c2f683f51d5628520e7c8d30ef2233c45888c916ca24544a98a1513e627246bb894d1bbe073c73188f58cfa2bfa31bc60314f105362b28541124618dc011908f0e06231c59e814d220e34646548a070b2e41b231bc9230aca15045ba85a10ad215942b581030a8224ac29c85371de219cc37f82dd11ea01ac31b85c9141a294c51b89e713f607345fc83631a9a21f247ac5a1160623d46f246378aca15ac29185410bee1c0c02988c711a2234c59e88810ef20cdc774908120520e1431b8af696eb29043edc703209a231c4688b3d110228bc5ba8a0b0fb61172491c3a3124534665188a031fd6284a606c019181a405a68bc18919f7334c2994cf7874a1d1a676c04d047517ee2fd802a99cb0ce411c4ce399e200fa66ac5f50b420a22669c4af07aa06a2668c1dd1cf11fb61d187ec959317d45eb8c51037a2b22666c9950c652b262fa85a118a22b247a5447d88fa15fa665c6ff198f16ac2d68088997707947094cb59886273a655c13f0a65329e2d1828899030e3c5504293899619e46548e931d4e327c54085870f120a4c1fe817314bd31be2ea842e823f014c08f4c6593c2326c4fa41db8b4e076c2e24c4b87461d1a61ec19916bd30de76086d0981b04fc0d44c078b5616b404345bd8e0a2902035c5bd00d52fce0478189035214cc00d85ab07aa3d02581c6bb040e17a458185ec97bb1c2c4638a7314b107a62d581e9002907ae2d581ea976f081c7d24b97949e28cc5048fad13992e165208a05145e3eb44e44b75948228146548a2e96d3434c11a4b5b833e0ee25abc2ef20820dcc13d835c96ab0f544ac4b4f870a2d547c44b358d724432581c5ab084124b64968ee895ef37f44e34ae58ad215ac00a492d82c6069a34dc5a3026a04fc330910905f10a96152892d0d351cf61d3873d031214cc80c81a88d671acc6ee4ab78842242a0f3cac51bca079c03883ec9527241c1ea890a887b122c21e806a869f35fc4fc41c5807607143a48c968207006c00984210d76040a0e2c03b069e122c0e285f30ad22a4a0dcc1b913bd071601d834f0ad2122c0e28ab700220e8c56ec7491efd2b66198893c838b16b417a8013201e1aec0e24ab780760d3c2b4848b156e168401f890b1196005456183cf0bd22b261038de4956f00ec1a7856909162a4e3a4903f14eb0e8c7bf4a6b8d7602242088958869f29d41a7848b0be6122c01d889b207e00ec535848a94eb122c01d889b002229ae35c8a7091370e8c638434f869e00ec24586f10b561684044808b207d1bc601f81eb0aaa31c400a41eb8d72106c2f3403b891600ec0f585ab0b5a16a437881410322156a112c5a1082e145c112850b0e36046402746f1891607ac2d0889b028616a42d686fd0de2389418846f1875a034236fc51d0d2f1d5438a455b811a021c17b80d087e712441f941eb8de207aa1afc4b50972179a0f5c48b0d2e122c36f803b11961bfc16e835f0ab6159c0c88a8d14d617cc0f58a4294d700ec36f835f0ace156c24590fd010e023437f82dd1196150436188a50bd20fd4208820b172207ac50f8e5b1472295461b8a0e88bb286c7f984f886bf122c37f90fd00760d7c535845d1fba15e43868b6894d7122c01d90fd21ea40e429a85791e4e248e2968b4e887b124c21e435f8a6a0d7a461c501083a41ea1afc5791f32242a068c0d106bd0a9e15582a70bd11b7e01d848b012243ec25a84b90bce18047b641b9926206e232ec2570cba190a01dc5350de200ea317cd6b13b90d3e17a8ab1091500ee01d8fcf069d) (q (ReplayFast.packedGroup 6 0x29cc16f8fbf01ea03cc4648b3d071a39ec0db421595ca15ac2b4801100261c0c4678aa3109220742b28f950a82231c59e8e2301e63aac202840301ea2a8454088c114e600c44ce8875207e197c73a4063809a2b942b585690022004c53685651f2a085443a82e700c6317400e85950d4a020a031c2e715ca15ac2b480110026018c02085651f2a0e143838c5d11a616543bc80830bd640fc39b85f7158e24d41b08dae842b15ac2b48ae50022004c02082150e6e41ac81f421580263ecc81f41858b52180435940bd89b6232446387c9167a166c75581851c45013602682af017a085222ec65f19ba2c1210ac45d0a821594147804d02ba008c38188c7167a234444090af08a629cc10a89211436291c1c284051941085601c85410aca0a3c026815d00461c0c4638b3d11a22204857845314e6233c4588215142e242450983851afe42cc2e985d5128a171c4ff87d90c1e285210ac0390a821594147804d02ba008c38188c7167a234444090af08a629cc4648b07166e123c68a870311a222042a08e1b118e2cf471188c9160e2cdc469877914e62d94147838505ce35fc07980f50bf608544f045fb80720d8c5ec8e35003e306c725448f80723454518445d8a821594147804d02ba008c38188c7167a234444090af08a6234c3bc8a73119e2a8c4648b6508ba3aac50b8909128e284c1c282e720f235fc1928e1b03fe123c2e3c21513b1123e173838506c631ec180894d17b202a4725875d0d06175a229cff1120227d44f684f909f603cc07a88b30b360ba462e42af8d6e114a10ac81319fd073e1b28e62817b01342d486b7017a049e15785391c9902f602688130f6101362b480bd0d5a013424582150e9e17e415982a916da17b4247844117b5013605e8565039e00ac2e38923004617ec4f68a17050a276455a83630e0e0e146e388c9118e29dc4d58b6514e6341c0268bff1ad60b4409345fb839e15944918023017a0a3c2a0828509b61c1c46385fb167a24744c98a4513ee278c711838501e61afa2fdc541017a1ab40e7802b12461d2c14284db1192231c4688881215e17f42cb862b0bf62cf47558403080a136c6d68b07166e29cc31b899d13a918de2cb8ae713e518ae4ee8ae713e117f646388c913c227d41708ae71c3a165459d45fb9b66378a2e3c0bd039e00ac35685690e96123c1548f9e839f02f40e785f10b4215a42b585551f3d073e05e8285017a15ac2b28541039e17ec2fe86ad156a27cc50a84db0b8e3e7c2ca8bce839f159405e8569039e17f44f98ab5066e18ac52089df204226c2315c0530aca148c2b5892c8bfb0e8c7cf41cf8bfa2c0a060c79b134502f605e81cf147e28f405e848b0aca15a40e280c10a8218ac56c8637142a136c55546379fe227c44f68c89134d18ae35d89f3142a28bc502838505ce18ac43e8bf88c57136c4038b410f320c8c7558595178111f67318bf481831aec2a080c10bfe27cc23e8ab5142a0e1426d85c70b2a17a44ef90ad03de0d8c46e45c7870a218437d83f5195a2efc2f6447d8a821aec1038c9112ba2ad42ca863707ea0e146fb883e8183030450a8a0513e611f44ef8a2f139242b41b184cb1c0e24e4412862b0c5a3a3223ec4db13e6277c4e483851f0d073e245856b0ad217cc2d0855515b904164408bf88183180458140bd818202f42b28923004502f62b280c1017a15040e78105142e24244bf89471426286450d861b0e06233c46888b11546220464f8e1b128a0f0e4ff8a170e06234444088cf154622c44648b07128e25fc48483211a06078c225860f09ce0f7423e83c30b8e19d405387e6928b386c2658de71d4e0ff453c444b89ba37fc7368835089636fc203444b8996379c138878682cb078c38388c7167a42e4196804d02c9041605e80c105f60a3c2a081050e06256c4c98a33148a136c46388d1167a220427d8eab17ee386c202844a820b159406080bd05f60a3c2a08105132e257c51a8ff3148e1c0c2cb88cf118e23445518b3d11022b8427d8eab17ee386c225c4030e06234444088c7167a31a407a80f314be1e8c41780d7179211f41f24105839e159406080bd051e150426d87031192233c46388d1160e22c459e8881166e13ec7558dad215e04142cb8a3101ea25141fd41058aca03042a08703118e2cf44688881215e23245838b37119e2a8c45881cf017a0a3c2258703118e2cf475584db09f623245838b37119e2a8c0828945884e1c0c4688881118e2cf446788b109b60bec51890b91c3620dc261867d15fe1b644e582bb03c6183c1968944906f136c38188c7167a13ec07980f518d236b47558a5f0f2e1e8c41b80d708122b345e4444b89b636b475584fb1a3203d408283fb9c36281c6f383fb1592193c2c443cd89c61be46408fbe839f159450a8a3d039e28fa184c45113f1073e0608703118e2cf42a08e231d5623245838b3709b6234444090af119e2a8c7e98a3b020b2b84082412193ea2b844c4410588062622060c0bd01820f344fd8a530896159450e84db146e15ac2b485410b42073c2918a0d09961bfc1c2879b137204844e88053059204140ca85851d7e0ef2090c5f716050416179810502420c24774444b94820f362b280bd01821c0c4638b3d14e6232435d8541079a286c4fc8eab07ea0e1422882e717860c8a1e6c0bd0aca15ac2b48541079a) (ReplayFast.packedGroup 6 0xaac24787e71f921bfc04482dd20fe24ac575826306f219cc14681e10c42184c1ee8b1309da392437a85c10527438c06a8c43139a273c14989c0891f0e8c6628677012200c40ae897d113602347e985d707ea2bcc2828e3301fe186408d811d054a43da138c031016e002444d802b08a2114c38388d11102231c53988cf154622c44648b6507460574147890912fe251c50c89d91436165c30d82df0bae0c8470c8c4b05621af450a87e7041227fc26589451d260ff41388ed11ce20fda229c0311136057404680911222261c5098a35146625544ee870505be165c4be88c9119e231c3e48069154629cc26e90b10bae0fd45798e3301ca280c19283fd19011146018889b00560e8c0ae8009142e28c466287070cee0ac415588cf116202444be8a47011a28ec7e4808920fe281c26586d10c9624ac7028379051a07844e541b78a8616642cd876101e62fac37385cf05c5049617181b68243249c0f0807282070c7c2ed40a58a8e358a004c031014a0024015c6ad0056040a004c4ef014a00240118125057204844fc8703149a291c2cb845111910ae62d186e4824313bc05280090046049415c80310246114c38188c9118e2d945398121091e13340e68eb303c6149a266cec71af1123e26d8f7a824313bc05284db00461c0c4638b3d1b5a23245838b37119e2a8c458828f12ee42fc4fb84270b2e19e4570821f05c6048427d445393ea29144ab898f1232136c147870307f7231c53988cf116223241c282e70dba0c943e480f301ea16742cf87610fa6297c10184c311e90ae627780230062048c4f887031192233c4638b65154629cc15c8ee7160a37bc4ee42b9946228d44f88987122228cc2478c9e824b13bc0528009004628bc38188d1110234a414784ef014a00240118a2f1476136c38188c7167a36b44648b07166e29cc09289f30263150c1c2899d000a15a2092c28f09de029401184db0e06231c59e8dad11922c1c59b8a7309f234542294009814a00c40048a3714a6290462582b107461af43f380b71492057452784ef051e04942a3813113a2433c4f389d112c6249426d8b0716ca3f640cec2c90cf20b7c80a88e9101e398c5dd4131949e084410487a8824b0e8c35e87e7016e279c0ae8a4f0b2e19e44b18925051e36d415c8d77141a2d9410489d1024a0b7c80a88e9111e398c6e741259e2a304205bc2ef06ee15aa004c125074600c462582b10d7a1f9c679867702ba0cf426d80a5051e1c0c46488cf118e234c58388b115462cf459b8dad07f618dc10f8009132e28d452689e50a8e150c2cb8ff9174a3a6c3c685d714161efc27b8209026202dc3bf89ce8013136c38188c7167a36b44648b07166e233c55188b116ca0e8c35e87e719e605741478e0f001228cc4f185470a863a6c4f1819d1a060db472540098e06233c4588e0f1546087c26d88c7167a36b44648b07166e0a3c2cb8ba515c20024171c5470ede20c472c8cd680132e942cb821f13ba42ec3e4820905c60b944e3800918ea2bfc42b864d099918de147898f148a28c452389e10a8e150c74d83f7140e08244e5862b98ea2bfc3278e6287ef3a4c1fb43fb814a136c38188c7167a36b44648b07166e23444408a73119e2a8c09283a30062312c15886bd0fce33cc33b815d051e13ec27c90af07f618ac4f18c111a06429a315c1b71ff10fee38188d1110242bc4638a731462291c4f082df18221c0c46888811c3629144648b07166e233c4588b65051e0fec10489cb11d2398c57f412587460574052828f0c5619dc1588cf3024a3f4c38188cf1546136c4638b3d147617645d185d715c228bc51f854709b61c0c4638b3d1b5a233c4588e0f0f2e1c0c46788b11c1e13dc551821f09b6231c59e8dad11922c1c59b8a7311fe20b44ef462b87460d360188746833b29cc1a689e2824b13bc09241038e96040c154819d0dd517ee38588cf118e2a8c539821f1339171e2418fa28ad71fb449542098c1e2e420dbc403080a0f3410441038d5a1d2c3a240a5812213bc35d803118e20acc046889b055e018c0db80a51482150c2a3809109de1aec159806307060a3c08180a70ad3150c2a384db0e0e232446388d3160e1f045398b3d0ef22cdc6d68f5514ba1e343c987bf025e27cc1738d7f067e30d42b48786867f0d941db8265067d15a63c687a50e0e23245b28b0700ba1ddc73380d7035e2ffa2b2ca5d16be1e241b283b68207024427786bb0566018c1c185cd051e023466380890bde06b408183f5084e1b9c5cd870311a61de44638a73119e1f7c4648b07006a03cc0778f5514ba01fc3cb87d70f0201244f98d7f040609cc73342af803216ac10a85ee814b13bc0188c7105661aec44d8091055e00640318a410d761c1c4638b3d1d560fd40529057209227ca157c4db09de31c415986bb113602340488cc70bde0fd410a84f900c61e7c46885bc836f13bc0188c7105661aec04881b700320aba0dbc031113631c415981b70d7602340488215055f018c517421587aa26820dbc6bb0bde168451740638b423e02026c5f30b42242a018c0310e9201342b585690022122c0e288750aca3e5426d85410f3635d471c88cd207d00c602685690ad6018c04a8a6d09e215a42b585651f2a004c5728011109220740188541042a007438388c7167a388c755840508060a144ba8707118e)))) (q (q (ReplayFast.packedGroup 6 0x1c0c46788c71162210c59e8a2f1c1e365c81f8a15147a245450289df092e136c13680a507ed00fe09c82f5007e022a104c0c7189103fe77c81eb041203fc00b8143041614cc66985ec841300c40f5821501162a140a1853703be3ac41048b56842b16b4102866283d307a41ae88b518920c4c104c0c7065a16f446887b50c3d07a6177813b0286069c7e5822d045e0c54774815a804f00c46878027147d075e50e89e712f226e20aec2df18b9009e00480311a1e00ac1c183a502ba14cc495853715fa41341318475004e28bc52084970e061f6c46488cf11a62c1c42187791b2e28544c58a3d140a3d542a3867f07c62a0a0aec3a502860d445548139807e03fe558808a807f0fcc0f4401d80260072015c0310e8e1ae44be802b01fe3f242fa85a11196082401f83e70c2503fe01580310e8e1ae433b8d0f001202dc0a08b39035224ac1e08263147e109c8268a151482136c01387030eee233c4588a2f1c1e3af44ef80d500be20c41f240b78d7240fa015c0310e8e1ae44be86770e86343c004802b1f92168400e81410ab614cc49583d10e3e1c8c2e4827b06b500762d08c1309e200543088ab7003a1c0c26585f7119e375c49a402b8062002481f8141167224ac1318a3f209a28bc013816b14821c0c3ed88c714e600ac0ca857d03263cec072841880571c0c46488cf11a2234c583884311021de46cb85870dc6132c73189ff1d36275a004c0310012122c35d8a708013002407f8a1d00561adc66280b70b46197c80340b781fe2902015c0ff016e27ec1c282e7006200ac5298009143a28dc0468091149e29040ae81231492165c33c81d7033a2da40d48af30a120fd421d8519137239544f38fb51dd604e458f85cb03c631ac4e841d79492048c5278091141a132c0eb8b692251075e33c808d012200642d289a108c621a42e1864b186e35a20aec08d012231c435d815d0b420acc2f782af1f4a2da40d48fb5066e014c28482990a51067600c907e82bb02340488c710d76105c1598af3055e2da205bc0ff006202dc4f3800907461d1c15582b1113629240ae8a4f143a02444be802b14a628dc4b18925051e023416f81d70ffa21fc70c8a411f922314495907f06f219cc1468a0d03c2132c4e88eb90339075e018889b01fe00241d1874705560ac4524815d149e28740158a531546123c80a89d112560de43399046824f168463340ff84e20244018802b01fe1adc093812303ae33141c182b3055240241528215148e1c0c1738a77118e273c539832501ca2bcc2848423088a146411d8a951fe908561528031012209c401580ff0d6e049c15c81d7198a0e0c15982a9201200c40918703118e29cc19c8703118e29cc1739079064a03945798509084608544e4433994620b9c19280e515e6142421182150a32272c5a689b2854b00c4138802b01fe0ae44f942158a32111411f823b152a0ce20ebc031005603fc00482b9142906ce5f684830b8e300422b4127806200ac07f86b718e216a4093402b9a1e00aa07fc031012209c40d983c3051e023407f895f124228d452389f9149a0e142cb82e70e0629dc46488c711a61f043e48a730ef20d3c19281ff01ca37fc57985090fde08540d484230256146419f89b705962bb207fc271036600c41e18123011a024407f8a3313ee29141738703070a29dc46388d3139a29cc3bc8323064a07bc0728af30a1208540d484230a3211144da84251caa0ef44f182bb0476078c0eb8c55011103fe381827103660f0c4678aa31192225401880910246023422980ff0896113464f83f517a62bcc2318869054911364638a7311921f04046809114620b9c19280e515e6142410a81a9084604ac801851918ca0d0c4d98fb506c22d3437e8f930631085600c82148897233c55189f5193e0fd42258af305ba215207fc8cf15460e0c3a3838501fd0a9683b844d178a35a207fc6770246023404889f50b2e327c5c083f5137e2bcc282907701fe046c08e82a488a7231c53988cf154600c40488123011a27cc2298cc505660aa451d8c9f07ea2bcc282907701fe046c08e823f2019114e018809113e6231c53988cf1546048c0468a3b193e0fd4579850520ee03fc08d811d054a4032228c38513e1112e46788c7154629cc64f832507ea3dc21e1c1b304e20234048803118e21aec1c182b3055e2da40d48af30a12400c1fa84170a52112c51f8a2f078628f2225c5a11f4a1bfc7da8c790c790f0e38188cf108622c409583c3140a132c22584351c0a010c4e4832d0531112e46489f3119e210c3e0812b099610d402182e705320d1c196862917090f0e38388c90f8227cc64d89de836709c40048031142627b4228812303650c8638188cf1546327c4698779116223245b28597128e25fc48487d905c2253470c83fd07ed06ce50b8a1914361c0c4678aa3150207bc64f88d30ef2234444087b5116223242cb861b128e242419082e71a061f247368835142a0e1422989d903c6066c15d8ea702a606cc1e1419b9212251c736883512fe08e411d832d008601444d58427033606cc22544538e06232417387c909ba231c53987c112fe24243ec83fd112d1146046809118e21aec15982af00c62852138c451006202dc44d802b07460574004808d0122114c38388c9119e23445838b651162210c551888104e233144be86770562) (q (ReplayFast.packedGroup 6 0x1b0467b8094819b00740188707119e2a8c4638a73039e2cf407f88c9160e2cdc45880090302125c0f58e0f019a08bc4f08913024b327c10f8a8104020492117c70711922c1c4698779119e22c424b88c7167a29cc5b281fb9eaa383c59b84db014a0b7c6b583f7042a2f64326878916be017c52f86d9077a20c40fd857d16562b3472c40cd9c1e2cdc26d80a5045a3f6462f89e1019a087c5508a80845b383c59b84db014a0e3452f82150c9a367a10ace0f166e1b4c3688f5716bd07ae0188009003a1c1c4648b07119e22c455188c714e62cf407f81cf0302125c59b88d30ef223444408b650d9219dc33c867f132a263c16f8c111d361e5c3ea81eb042a1d1c1c18d6b17b2080c731801f0b0e0ed436d421591d211f20f5c62718b9060659b84db0d921b0467b80130022005404a897510920b7c48986790b2e327c10f8a8115c208040c041cf946222f44ee4181954e20b20a6c6c119ee40fa07fc039006a06044a3402794ba0b841b1894d193639fc5738ad701560b042ce859f14c1007601380311a1e00744af89211436294c4fc8a4d070a3fcc173870718ba232446388d30b3a167c58387c114e61de461a83251eaa03cc3b2875f0f7a1e847408c9b0107035c3bb401d8106293c01389fb070a0b9c50e8a371336258c49280310012343c59a80ff003a073c1f780b705b227441648215029a22bc45688b7100e1f043bc86dd064a0edc1de81ef01ca0d840ca81eb0e72064c0958135068e2c7c121892b03ca0a320a6c9d1059227ec2d0822d0db2132c50685f5029a17aa116c9d105920e140f7820b038e06f46bf8805100e2c1c41183b71f120d844dc8319018e037411784ec842b0b241c28031001200740b586770cfe19f40f58a5f03de35fc40488071162208c0a985650992193436d41cf949e27ec1c282e709b6266c4b1892502d6279c05b836313a22e245cf82c91c6a3e1c49c88250b3a167c122862d11621d7c0e741e98c9e0b1436941cf9fce0afa09cc7930ebe03cc4154083845a0b9c01380ff006200246878b35003a08b41c2870711a61de44638a73119e22c40b585cd0dba0c940f78037173607ac33b808307de02dc39c81e90272073c4e141398e0e231c539832501ca1b7401b88d30ef2297446788b111921f04583816b09b63d5409c83fb048e085437141e98e0e234c3bc8a5d119e22c44648b07142628cc03d89c71eaa03cc2ce859f1c0e31d43b283650c9a1e2a041c70711a61de40b585cd016e020c0f48c1f13b107a638388c714e61b7401b88d30ef2297446788b111921f045b28b0709b63d5409c83fb03ea07a44de408393ba38d44e3401d8b42004400980830de219dc2fa801c845b03fc2d08773045908be58f8e42845b00240138031166a21d40b589f713da24fc48089f11fe21c1c4698779118e29cc46788b111922c1c07f822d1eaa0c8c0f780b7137e07d40f586770c5508b646788b10b420e0c3a38677016e26fc63a83970c9617d458685c2842b0d1c0ca812b0325073e1648daf03ea2bfc0a981ce83d7002401887471f4a2fca0f4c36317fe38d40ebc267068103fe0188d0f147e03fc52041b38a863aaa07fc02701fe28f209cc38512b624744e690ab1b5e07d40e740ff8b9a1c1c46488c711a62c1c3e08a730ef228544f9898b12a628bc48a911309b63d54173832506460fec62e80f3048e07ec2ce8e65068d01ee509845913e100ae01c80350dce251a013c0311a1e00240158383074a009c83585a10e72020c7a58497016e232c19b80ff027201ec51a8a1b13ca25e44db413983ae28da07fc0530a463ba429c81a680f7148c19b87051192231c4698b0714e61de452e807b123a256c50c89cd13c62e5c7aa8c111ad61b1c0fa83f080f71c14469877911922c1c19e8a5d00f627644ee89d711fa26f47aa81e91f5901ee38288d30ef2297446887b5119e22c44648b0700a603fc03d867f05821b4c36c83bd02a6193432781951dd240ac3c487c50272132c0d089a88273284c5fd81a281ff1c14469877914ba23443da88c714e6233c42188c916ca2c1c02980ff1b2e04e41648b4d1b5e0ef40a9836d032a06647748a5f205626a43c4864d1f5904e652e89c3138223e47aa8c1105be297c5ec878907c6335a07fc911129e284c4e3862f09b6304416f8c0f03e2297c3e480f3151d02de2fb88ba804f00ac1d28009016e00c46878a3f027200c4687802b074a009c07f8383067a06cc17d8a41142a262c51e891513921c0c46488cf11a62c1c45887791eaa31d40f4cdaf0c9a193c3b641b38062343c01583a5004e03fc09c8383142a29044a98a2f122a272449889df0e0609b446488cf118e2d944588a7311d22bfc6b58c1103ea398a09cc0311a1e28fc52080311a1e00ac1d2802701fe00241c18427067a173438188cf118e234c4588b3d0ef204e417d903f142a262c4a98a3d145e2724856849709b6029433f8daf02a60ef441b807f0afa206c36d864f06e104e60188d0f00560e9401380ff00120e0c38188d30ef2231c53988c916ca2c1c4c5903f142a254c51e8915139224c44ef84971eaa304433f88e907e20c8a07fc0090062180c77c81eb082a08540d98b8c804f00ac1d28009016e00c4687802705de00ac1d2800901fe0ddc1778523001207a431140278062343c51f8a41004e00240158383074a) (ReplayFast.packedGroup 6 0x1b0427881410a66334c49590931646141407d8a2f004733542944007800e0494018802b00460024098c5a91a0a1abc0a68a40805700c400381250056018e35a910c805700ac09289ed000e00c417381310b461c1c46488c716ca29cc36e81ef00c6048c2728b051bde2762031cd050d5e40240314131942a00ae0038031024a059435781230056168c32f8ec70b8500ae00381650d5e04940158703145e27cc4698779070a29740984165824a001c0048031069a059409181810b4626120c0c125145e1c0c469877900560e0c52e89f3026304c451d4165824a001c00485a902ca197c4c2806b1e3505960038031069a002409283a703062a2480483830b521c1c4638a7302ca17a40f78d6b1afe06020b2c70711a61de44638b3d14e6233c45885a90062342c0b289f305ce1b7419281ef01e617bc1fa84211d56180c2b48d2b03ea34e41de89cf0afa1b620c0d05f13a9059638388c9160e231c53989f114d630d40f789af0bde108422184471de9053632f907300d62612098c703118e2cf403788c9160e2cdc53991131afe17ec10085d502623aaa09ccc33169504460818c1302220e9409c8cf682071ad4081873e827305048798a8d010e18ec35e4125800e049409c906b0b461ce45464139800e049435a8009132200c40048743207e04440a090f3010e24ac3918fc6824b001c2a88031000e1d1c39f8aa9020711bc495871f04ae191207fc78b0f0e1d9409c80f31d9103b62d6894081d3078c2e540838b42232a013c6ff01d214ca00ec27b04bd001e00e80270046001c8098a5280fb325c31a40078062002400e802700461b240248497143a136c5248a4f146e266c4b1892500fa20144338889115a029480a89d1000e279c1bb82ef0cf2327c31f8d03043e020c4598149014e0bac7e58fbf1aba3b4a003ca4f149228dc26d80a5006200243648049092e266c4b1892505be001c43188011c32020a074c1430eb1020e33c80950c7e398c52f86d10c9a1e22003c49709b63f6416f80a50cf208b4003407d80462874583807d010503360f1832d0625020e4f38a4118be031c49581e51891001e33c8fbf06460014003821f0402399c40788af012901f65838a490cf228744cd892500fa21ac4378aa3195a327c31f8d0318222d9c459407d943a136c5838a371fb2125c52486790046266c4b189250062029452080ff070601f440488b11546025410a863f1cc61934074407d85be2d9458386791f7e087c448880f0ef222bc0fd40498d8233dc6094027801200c4013804900fa2932024c027001200c40248a1b00fb404c0414049804e00740248031024601f42cb870711920c241428ab518b9020e7cd82850e96085c39e873e80fb136c523874b050a17f43834049803a009c03d80490e0e233c551863f2026136c38388c7167a02944648b07166e233c5518597132e409417582e91166040c27e407ba026291a024ca35050a073a013c01d004e28cc50c8a450e0e231c59e804900df10140d940498e0e231c53988cf15462914519807b1a06087c0248201071a01ba024c4db118e2cf405288cf11622324522899312b6247452f87970ec223fc024806880f728cc26d8707118e2cf405288c9148a264c4ad891d006219dc3428a5f0f4601ec3a38383010617542e884fd063e1f2203dc707118e2cf446788b105be3174024c1b70179009e364801d0062012409180271212251c50989ed0c36285c19082e7070a1c0c4ec8aa51f06233c46884dd11622a8c3da88811a06327c5408e6d03de285441a81e303360aec75386d90986101a013c7030056232403d80270e06233c45886791c1e136c2cb88c7167a2a8c570821f1502244c4648b07166e080455382e31c45009e38188c9160e2cdc4698779118e2cf453988cf11621f0401584db131e27d41fd838505ce02946bf807d0cfe0b0437181f51eaa009c70e86d90afa272c1fb89e102ca281a03dca310b2e01ea024c6c9003a00240188049121225fc509861b142e1c0c2cb88cf11a22e0455187b513862a0410080ed092e03344ec82ef06ee28540f18c490626031c19689ab034204340758f1d0eed0336364861b142e284c38188cf116202545518d0311922d944a3897f12120b7c70c80cd1c9503b63608cf71f29033638188d11102231c5398199071e303c0bd8580812b0b1c32786d28093033400e814d00562ee438588c9119e2a8c4638b3d11a21ed407684db14e622c402486790b2e2e94570812480932ee438588c9119e2a8c4638b3d11a21ed407684db11a61de44588b0705f60cf436480090062263c04a80a5092e01240c08f55042a1934327876d16be0eda0c0c37705de0e0c1168b390292067c7a181431e3e078c7e5404989b61c2c4638b3d014a263c469877914e6233c3ef88c9160e0ddc17782fb067a00c433b867f14be1e5c3d188170f021f543a383831eaa020c0c08daf169a0dc413b82731f5a01220c0c9cb0406078c174831315360cb44d940838e16232458388d30ef23d5426d88c714e60c8c19482eb01de020a076c4db06ee0bbc3648a31130e255481a90b10b2e087c570806903c62a846248313018e0cb407689ae829b0074015814d092e1c0c4648b07166e231c59e8a73119e2a8c4588a2f1476244c092c6791c1e04920a6c6c9001200c40a640ff8e8e31cc1ee8882812b))) (q (ReplayFast.packedGroup 6 0x3a62033c59d0f91018e2b18417114901360f285c4809317dc76b403f8f922ec419140318d761cfa003c535000d009e3008c60804741a47f6400987aa1082003c007091600c43a48a710e861abc01f8023016e0022011c5f30b422b1c29b80611595002601880070e921d0c01f8189004e0e0c2458a710d5e19dc5bd8d0f038a0024829873d035214cc495853917ca0064241837d1fda0b7401189051cd1008e51780490a4a1c543008a3f142a008c4d8404986622cfc18d8601018e28fc50a8a051392317c7178e04807f009c003848b00621d245bd80090057013481f4027800e122c0188a710d5e1d243a18d171585008e4e4904b1535001e01380310046018c0118027005628dc0038009006227ec098812318260e145208ee71a12279c0c38e551371008e01380070062029c0158031000e002460980b7198a085c36080271482168437f803f15e614140118da2807f168405b8cc50bc6105c20e81a9158a3ed409f8c82804f00ac51b8007001200c40888a4f00fa294c5208fc90092019c01f8af3149203942cb8679004e119c23684b31e5e2be48528cc506aa050c07c838304be02d44dc40279f9200fc52480670a0a2bcc0478a530a66222c0138143013e331437e8e330236047484e8a0d00d6076477b89d08093001c7e48031001200ac03e8111182625f402481411f3214cc5798505004724ac43480fb004501f63a5807c816b2d5c4f382df085a37e43d7407b8cd61bb201ec5a10be2179a015c03d0056001c01880a7069201ea053cdf11dc101ee01e802b000e00c4556808f001241ac7e4803f00ce2bcc28280e500f6067428c8e33214a027c5f485330dfe034449585370e46118c2ca838316ae0d5438382431192231c468889514e61ed48878c0f199901ee0038031005600f4033850515e600247e4803f155a029c08d811d01f21d6404586ff119611b44958a6305ba0b34445826307ba01ac383867703b223244678b0716ca210c5518e4915d640d42768b130dea02d465a807a816b1c1c4688881119e2a8c42188b11b2e0a4c5038e051395019e25b84af1116331201fc41f0d723eca01ec02b000e00c4004803d1666019c0818efa807b00ac0038031011e002401e8df109e900f601e802b011e001c018803f1576029e29480b4807f00ac003803f0a3241ba01fc0310056001c01e8703119e231c5518a73007e0e0c0538af30a0a039408e8115181e277c1bb82ef0629029e0188aad07ea28f451d8c9f147d00fe015800700622ab401e8703119e2a8c30c8fd30012331433b84b7147617645798505188607bc08d811d1af6272201ec007006200ac20f8af301ca3b341c1808f00122cd401e809f1ae21c1c463892b0a6e29cc5ab8418807b107c2828af3011e03e428c803e805700ac0188009000e05340928135024603f4804818d15e6142449584230876329c018800700120534015812501fa402409a818d15e6108c0c3870711922d9401e819b030100f600380310012053407e818d00560494804813515e6108c0c38707119e2a8c495866707ea389c10781b320be165401e89f30bae059201ec0310012001c0a680fd026a00ac49586671c4e083c0929009031a2bcc211818703121ca40b58d0b07060fd40d9905f195e031c3bb84dd0b2a00f4053870711a21ed48158881118e29cc4678aa30c4a04e40b285db0b820a7c0db8d29039e07442528aa0839f001c0188009029a03f40c6802b024a402409a8af30846061c38388d1110205ac68587b5205624ac3338e27007a029c107818907060fd40d9905f195e031c3bb84dd118e29cc09c81650b2a233c55185db036e34a43418f1c836f261c51a8683154105964698779118e29cc0188009000e053407e802b024a402409a818d15e6108c0c383830246342c5188a4713660ce40d082bb077904e637c897713f227d43418f1d064503f60188009000e00ac0928135024605343a1871f0272168c58284e51a12170c37f818707ce070401e869b0a7203f424e4139805600c40038cc5001204940a681651b462c8c23880e501f6066c3838ab5118e234453987b5027105960158031000e33140048125029a05942078187033606ce38388c916ca06020cdd05f157218e4655803c830f03ec7a94181956a27cc26c89df22263b3a0b2c13500561c0c0038031118e29cc3a18009024a048c0a68fe91e0a028c211852913e6006400d892b0e3e083c7dc86ff014209e417c901102b30cb411c413580620024003802b024a053468286af0b5212241c19009031a2bcc49585370e461c7c20b83ed20be41cc4f9870711a61de44648b650f820a72015c007006200240a6802b016f06340c48cfb15e500ae0048007198a00c410b86c1005605340b28b6903522bcc284812b02b204fc09a84170bca3e64294857501c21c1c31e88c90f8202dc4f990bd13bd05960048007198a00c410b86c10056053420e85ab1b462c8c282909301ca03ec29487071256335446386ff14e60b7461989f2829b00440c341259256199c12b837906aa29f40928cf5007900ae0038009006225f40158125874a403c00a803c805700c40048007198a085c360812502821d0c38f897d081a14cc849892b0e460d6c13d85c919a62c8c07d80e516721c1c46887b5005631144ef412593322b0c579402b8012001c6628031042e) (q (ReplayFast.packedGroup 6 0x34445b8836f110a0f8c5ca4419997e288a206c48b1449101e16f8c26880b292c4e9907913f9100673b8c8c87fb096c64942e38a160b8c28243fb86be242a1fcc50f0a12105c29443f78b5200545498efc81171bf417882f321e9022633d8a52810f021c045808900290fc635486a700290fb6599815f0cca35521ecc00714210f560038a288787001c51543a799da33921cec2e713d90dee33b8d5686ab15bc2b6801486a300d401b8f6a869f00542af8980836f06dc1a6c53d163d0d263ef8843191a353c219433f8b8a170c1118491114509fe2d1865f0b86059e2488aca826f144c34b40db8a7a2c5205fc64512361bbc1ec84d108e502e67ff874109721d0a011c0bf067e059c06d85cd0692008c3a48755028e0bbc1bb834f02b602e418886ff04fe0eb40478d451f62142428b8f04817f0d24011801702ce1d5417780bf17420d3205fc349017e04fc0b38755028e1d2406d85cd1b060ddc17788ab009e008c3a9813701760c5438787110a7e1234248846117423bb48808fd711c223945a0880f11021df468c40bf828e0ddc17788ab009e0d24011801702ce1d5437f8ba1069a04dc05f80bb062a312438787110b7614fc24684611f750d361bb834d1205036e1a482ef0dfe036c2d08a2481b70bbc01186ff0692005c0b38755028e0ddc1a7815b01b60d4448185a914490d46038853e869f0d24011801702ce1d54177837711e20d36038806d0a7d0d260b3874900750cfe011801705de0ddc59c80bb1bda23c213fca11144228b414289ac81bf1ccc3408a288047059c3a4814705de0ddc38f803b11f6008c0df827b069e037c13f83398b4a1bfa06fc34f01be01cc18a88f109221c3c8854167867207140b3433986ee1c9c24a81dd05de005c13f8b1500e634fc05d8eca84ff01b4475416786ee1c9c24a81dd05de23ec13f80730046059c0df88f0828f0bbc1bb833106260c540e280dd01b20ce413d8073028e1254393414785de0ddc198831501b20c4c0e280dd067206fc1a7827b00e61d543a48349069a360c0a3808d04be199423485af0c8219dc65888e1111a0bbc1bb8331062a03740e280d906720c4c0df827b0e921d541a680c7067d051e177814706220eb45a1434f811602240438010869b0bbc198831501b203740e2851b069a022c04385770e750d3617786ff151616bc07d814712050ce6177837706710d263a48102867f317c50843399e9a33ca19bc4ab059d077617783770e4e2b8c58f867302be41a40ee89028643001c51242c39ae63aec70841f786fa1c9a0f5c65f0b463a820bcc8c714e607e44678aa30bb21bdc193832302f216642ee8e5f167a1f7c62380ef01e622cc3af8c3b03ed05362fb85a10bd5005600a82c280832c7c339865f06f6346a015c1eb036d005600a8ec309e100560088c130e06231c57d8bad0a8215140a68f94802707e43978c2311c21bdc6f04011864200440098015008200aa161c2c3000e305a190c48b182d0c7e03682571c99019e27080668613144428642eb859e12b422f42e38a06063c4854231941e15ec118803b14010b660038a00859b105c6528ea9095a2292162c5a11b4a0afe69d85ea85731244834853e81830b9c06089c31c16285a060c2e719d6030470589b28567287c4dd879b13f90ac60b181a480c301840b485af0b9212441e8839d00e50abe4c18007133d0aae6e788e4837b369420e829b0b4217cc2da81bd0446079a154c00713590a9664e8640853b16040d089ac853326bc61a89f0852716b46038cc701163be2142c545175e23844038b4104f109ce2d5827284f3349c7924273879e3c8a138c007144109b625e8ca484cf136c50942458a8a2dfc56f8eaa8467396c117c007027d08b61c88ede845735fc8338328842f25245084215842a077474b42158ea608542d085f918c21c5c10b83cf101a2f5a10fc85b1afd085e2d08f21007908562fc85a119c5083e16f83631c5630120fdcdbb1d2907ae333890e83b3122c51641d1949607e47b541cf87f20ff453041b78e4e0de448741b38b3e1f220cecf67185240120cdc6010e2d065665b8a66831b241c23a41818dfa0f6a0b8c573000e15e20b2c4950a7d032600380c8827f136c50841258b4217d42e141238246290c28f833114aa38345f74123818e04fc5218a2d147229544e9802915b204941ee8122827f287c6318a56827312b425c8592826304d42e18091055604c437441358b863564379813188922f9a092c0290b4208ca091c2110af6283c09889d300a6132c0928bf90b0e15040d089bb0662048c45888431c0a10bc33b83f51b4a122c6c1851b0a0904c6364875b07de28b2092c4cb0af621f443f8a7b116210bc70283f50cee28b46d28028824721fc42f84ed09ce161c0638e5b032a3df208ec7550e4e046e29d8b50822b28b401d8edf065e27a419989bb13fa0d8c4b88a1f13d20b7c4dd803b13fa0d8c5f887f714e639ac0728b61045504464dd81a121b22954088803b13fa30d44138807018e208c7c483b913a60d84197831b03c6290a088c03b1dbd040e0e28a2c81fb080c3e987d70ec201fc2708543080213e2068c5a30cbe342406884b70bc61b1405190a281a3168c320864307aa028c24285f70b923ed447640b7800e27ba05ac5a30cc217240f281dd04ba029e243807280c7001c031407d82e2) (ReplayFast.packedGroup 6 0x78c1118cfd156a19dc1158281184e27944ea83850506001c148846114cd0a0e55a8c2713b50a064d28bff134d08ae20b87ff1102005c11589f913d6344c4d3422b8cee08ac56187490ade1d0c1c1800713b62d944108e95135908ae3fb8afb045a299c1484223882e1684306841d158a078c0e68eff010e107c11b813703de088c0cd8d5f0a0210243a486ff05ba030c0d4822b16ca26b420389da8457201479a8a2c841b3e8488b40e385e63e6415f4017802e038a05fc27d050602fa00bc0170bf2122a0fdc22d13da284c4d589d903f62eb20e1c22d13b6288472a89ee826b0e2c4f740c5818a021a08fc74103221cfa08ac9fd05c227a200bc0170cde24ac071c135144500a608f8524802f038c3a9872702d21c540e1807316a23cbc14186f30dd635642c7867709a6145c29084410502001c0148e090d5217ac00b86ff038e0be200bc1ef000e005c606820b045a150408a873511c2201c11540e38ea61c9c0b48715038601cc5a88f2f05061bcc3758d590b1e134c07184410502001c0148e0907e21aa46038cc91819070e3a9816900e214ec24681c301be19b41c041358ea6181433481350e2e1c9c0b4828300e612442468b9d0452070a09ac6690c0a1d4c37987150e4e163c106816909a601cc2248287173904c609a81310b890b8e28b85ff082e299425c82e288c31bfc16e88e5110227a42bd814b075a30944d281ef03422b6c7a489d688bf058c26a445d8b46003422e82b8857f0afc2f3425d85e2097222cc32d1ad90fbe003875b07dd0c7e842831f09660a2a22bc9b10bfe28bc1428a150a2e105c5a4804f066d05960b2872685570aac6b34453800e288a226c9d913b6151400389e8889717846274423874e108a223c051048316841204337866e1412167c5170c16329420b829b095a0b3a1bfc5a103c6012458f87211ad904763aa811d069a0dfc58f42d58c1a3182140cdc30e4d04c6098828105a911162d08cda88870bc417980868237046c3a6834c816b001c3a6853e8017077432f8ae3001605a405a434d869a1c9a026c673009910e621c8fc0860b157c18241e78b42379438b83351c720b140f3841b203510ce3a18741212210ae25c817084bb0bbc179825d07a2021a212c5a30cae36c2211c5a30cbe2b8c0b48073050e018475a4195832a3812204c5a90be63424582865f0046170c24280df1d3d0eb63008236874f121c24881ea860b158400a42f785ee021a175c01b0b5a369a16bc28b0966190a161c6630bd6369c80d85b8856f1a843518014856718541d342a785de0d720cec6430966191a088c9e9033a08cc50f80230af604420cec9e90d9215ec0ce8a0f022a17fc56c8517082e013c11282eb0bcd06764f4819d060e17cc521419d8996109c02889bb1a2621f443f87dd14f622c452189e90d9217cc2d0819d13a60906024832f03c619cc12082a705ad06761648bf50c960b0a088c2b30222360a08ac617056e27a436f8a39060a0ccc08a89bb0a2e034c50f819d01de08b455e81c51b050c1630b82b70dbe28e4516848b007624f425d42b78c2e0cbc38b875514720cbc65c8a1f056e360c014893d02210ade1978cb9143e136c0ec893d1972008c159426d90a207da06fc1c50046276c0e280df144108c665c805081bf037c0e282310e921c7c3a982b7145a09b43b389ac84db28a44d680d3060a2894300826d09da0f746cd8a2284db06844318b070f6e21ec0898d130b0e010c1368a00860b034c0d0894b130624342a585490d020e4416f8e2d06de0db418284e910c62c1c3bc887b0dc64442182cf1d18450ade06f81c50666146c6af8a2281bf07141188749004604fc06f8d830849037e0e2802301be276a0c4c35d06ae06241d640df838a08c43a98749027e28841998d8305be24344c18a29142228b46bb839101be2c1c5b28c73175e238447288e7100e2d04440877909f22b345fc8d430afe2f6424c88ef1f2e102206fca2910f6237c5fc80df140224f45124231838a008c15b84210462108c626842084630c1478c8b7309de28841188a2d07222eb447088e511ce22343d987fb100e22043bc902b1c36379c8578581034206644d282df181e2d9c5ec8f6501ed108615b81c5084210ac38e8f1914420ccc5008cbf086510ee5fc8a1a8867285451f8c99147510ae21081c5004610cc5b98a21135a276c0698a01144a28a40d08d13099621f45b887b30ff6203c0898ba9144610ac1b08ae3193e289a219c2b708470714011842288430adc011819b066610840e28423827e1092210c1c5056e2dcc2108a2d0722108a212c9db144226344d644238e6228845008f0b145110865be8419074a0e8c00a441996fa1d0c7bf856f00290ade2a081c50046106439f8743056e0e0c1d28015157e2ab42108a21027e276c21189ad05da288a211c10701a629fc42c8863160e068453987b70ef221ec514810d06a240ac21244218a822dcc78c84210df2143c5108a01145226b40728d131ea20c92210c42110c62c1c3db877910f6108c51489ad144210b40d0902b006a10960bd83bd17fa161c371826f1089108e4f289a513ba344c4eb442193b629fc4d64419838a28b40e280231b06276c510854b0a920e4416f8419145231344d68e2d06c2322c393441987222dcc500894b130624342658419066626b406981a11c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c38b87550e9227c44fe822d0342112428b89eb00a2344c43e8879110a201c57d877919f23e241de89f7137e0aec2d486ff1e6e08fa112c01713f20b3c11289d5060e2cfc1988ad913da1c6c4f5851f13e2132c3a489fd108230b443c422586920b7c167851b075a1c543a489fd045a08ac112809e84570b3c28d87150e9208b41d6837b05f6005c231822b13e50d261a4852105e30bc44f94349869e1c6c199871505f60bc41a4437b8a3e1a5a178cd0905e10d3e4f682df059e240449f85211c721a5c3a489f113fa117c5d743498eaa1d247e289fc8637152c2c1430d8be63422029c5ff00a50be622186fe85ef01142d087df069237245d542f58a3e2e1a179c60515a90bc601489ee85270a1414942e3a23a092a167c48b13dd036e37b85d3064d02fe00386590d3e14f4487853b017e036a162c4a5052e1e4a161c5171692013c7208ca50bfe105c19b858d16610ac62a5802f0b010aae17280cf06050a4e05b89fc850716ac2d690a483f71ca40fd427389c20f32136c01b07ed094e00d8272846b376c26c4143810e156a09ec6af0b15021e09e808681b3036404340e18286021a061c0c3010d02ee05d80868033006407041e788261464283402d937e00b44fc41df938a18745124013802627820ebc391145900461aa8c850021040654e8100835327c44d7879b142506363a8817f074a0e8c1a7417f8ea21d0c3a086b7060902163598084828f2e840a2c2f505ed021600a86b10109018e1ea8a548077018c01d817f031a1c3451f89e515b2051c6848144831b00ec4f283311c1a28fa01dc2fb147e28a42f983d514aa00ec8668ed91a1200a20bfc3d514aa066c5148029038a33fc8664145805228a2094c2ed0be6168471e8b3f03ce370416140f981f21f42091c22b0051044600d841d0589027e2ff841706f62de2045c1910aa9018e2458a2880a70b8c5bc4029925600a40a2812306fa014c0ef832f1fca0c6c1798f9080a724ac0a28123005214d429c80170916001c01d80630bfe014c0bf808b0a12141404f8cfa81170df4389870d04d9018e0a280170916048c003803b0a6a018c04586ff0b2a00a417d82b100a6115c0888a3880a7001c029408b800e1bf4178808b057e10440294063828a048c245806301db1bf4071c2f101c5018e0bf848b1562018c048841f041604a425985ec80c7005c24586ff052616ac2ca817f00c624ac0a281230a6a001c014803b16d206a420480bb1d961c44076417f80c605140148535002e001c01d854114862eb44728881145e094c2c082f9034226da0a2c0290a6e14d429c892b002e122c003803b0be6168433985c303b622ec02786ff028a0d7c0bf88a5059e0f3c5f14145800e06341e78145114906360c68087018614ca0bfcbe1222e3d3a091c5350052001c01d8b6e805311a4495848b03ae0df401486fd224a0a4a014c92b03ae0df400b848b08d2254429a8461000e1bfc678808b02460fcc014851b1f32141429581808053005c245892b03ae048c29a800708c200ec014805380a6290a091c5f30099014e00382ab05f228fa014c92b03ae0df4003803b0a72005c24586ff011614d4230846900520c6c0298145045a066c300837f114a290c1fa8a15048a28ba029c0c7002e15045f0911700a6066c300837f0bce0fd448f8a1480a72f8488b8541018e048c7bb8bad19fa17bc47283f51102247c517843b13fd00a60eb892b19e21bfc234853508c214e45f281df061a014c787851b1de611a429a84610a6e005c245800700761c3414189a1046a14cc0bf802883af14d4230801709161734003803b08ce08441d686011176290c00382ab147e2ad44ef89f3045a33e447088071ad6237c3e087fb06c6075c63d44698a6a1184003803b002e0ccc1988467845a118e0a5846320450be64f98a43145e281433d82f8855728cc4fb8dd314321514155446393ee27c44fc89bf13d619ec6ec8cf888c3005c245800700762b644ae822d156a018c0a589f113aa240449f89ed20464334220845f8a8a10a2031c017091617fc532822500c511264d389f1050a27b2220ccf920c1102652189f3081228d44db82b10a121504298440993e6290c5028a2f08b60be60ca89c8856329544fc8a1b136e3fcc86d42938b5616b4043428385062d54149818c852310744ac428389661b0c5c5808d198e2a4a0cdc333033500c63a18b7b00620a061d2801484e338f44d6423d8eaa06da11bc6811849004e2e689bd13d22c641c88012834b1a0416f8391184607e44e24139834a0ac409c4231834a060e0c184d4834b135422f81a483d715b45e8418f8d6a1adc00a40d18b2e289a051c0df002e168c32f822b0be6122c06884230e921c343aa818f0cbe168c05181eb1cae19020c7c5050a16063c2b8857709621902068c22b002e008c00587490e1a03445d085050a160bcc6ca422b81be083e2d1865f0b862c14684848500463a7a06fc2230916183409b8a210c1a08dc111822b01be122c4ed89ad0342034c10789ee8457183411b823d065e08c2111c22301bf183409b80de844716843068237002e088c2f58da50b6e2b0417180511a120904106850f11b62a740434223844618342d08cfd046e105c33b841d158a078c09b8ab5045627c426c87f715f609c45338a388457005c3068237082e168420e8ac5039a) (ReplayFast.packedGroup 6 0x182c081804f0142042c0d4818d038e030400989c50076109c08f40c19946182c06041c7866a328a0dec8e111c6203c4588ee503d22a0a0c6c1030c16013c05081a9021606345108a111452289c10b844a831b042c305804f014206a401d8427031a271c08f89dc8353168c582865f11da170c16b8646831b1484050810b1b06182c0818bad11c223944468b411102284463983dd0afe4394755411d91ca22044708b41111a31cc59b8d43159a2d9c1e384288233182c596410b8c161b7a060c5a10231028602785350215013e305804f1dce00a2027c023222a182c04880a10b2a168408e8103047e028c0278bb3144a238440780c10a2e2dac19b40c1827e360c06040a185f20474305802301224454027818d0142040a0c6c517081e0cda050c22d145204fc6c18441035223944408d83053902462d18b050cbe44742e1828b07d60f9c04880a1031906460a286fe820706440de8103204506f60ec81c7037a17fc5488557088506f60e381d91486066e2f9820e8323290c0e3875505b106363218647096611ca0b8c677047e0a942f3411f842200a40e3806314422804305839105be308c0ef81ef0b4217ac04f83f5048a284208cc417059a229408c835f03cd018e11f8063011e071a05cc82f07c90236048808d02e2226a031c0290cee08bc0c68063023e066c5388a6f0e9206440b8809106be3c242d6820b084202e20cdc45b023e063411f822f0cee16846d28415145a04de538808b14dd047e33b822f031a018c1678a711ed229bc3a4819102e2024425a835f0bda16b4105819b0a49020625a8a7080c708bc03187170e920b3a031c1bd031a018c11f822f0cee04dc04089bb09ae0aa452140819ed21d245388a6f023e2df42808080859f08fc0e342a981be168414d8da513a617a450783f503de011426584350fc232320dec18d045e19dc11f83310a363da452185a1037a17a20c6c063047e06e4003818c80c708fc031429396ba323211fc029046328a433d8a26845f00a4117818d944a00a40c68a28845f17cc0148a22838f00a451641b99076292a0c6c679144d04462f98110830717cc6cd41818b521bfc22180e308e2107421e818082ff05143b84139882e04e2032c0710ce2019209cc5a10bea17ac15f81c7155d045e3b885f111ae0512085c14b038a028a068c2f711c5004e3948012811f1d44085845305e643bc38c860b01a2023c59381170271023e229875101a2042c179803b05ea43bc305860d15d2001c0bf808f0306289455a87290cf2165c1198790830708f4229408f811e08fa0bfc08f03062862047c4530ea2042c877860b05e606340bf865f0b4602e4803808e8307114c3a880d1021643bc30689c315d2285c179803b202a224411e8cad216504e62ae850509521352068c453021643bc305875105e603440c6817f0cbe168c7ff9007060a08c2068c453021643bc305875115d20bcc068855d030606e484881388307042c3a8878281a31d44085845315d2001c5128453021643bc3068007138a03444d58453045e08f408d80a31bea27641b18bf101a62c2a068c453021643bc30580071402114c068823d014503461ff8c310ea2042c2298ae9000e0344512408f860a0054047818283731d147ff823082171d4400387290af6144c28f851d0466042c1c1829301460b3c2ac81b905522f7c4d882e701de0c94697880b0b2a1e7c60a8c6907ea15045bd86ff08860fcc23b83da8553046c0dcc2f10526042c28f857b05522f7c0dc80a28553147c15441b9956a0e0c54d880513be2d941b181b885e30b3c2d085f30ea21c9428e851f066a243c339833e859f144c0038a11000e289428e8007059e280216cc00b08450b3e1ff85130e5208cc28f800705b221bc65682930146147c003834e85270a4c39485130466147428f8007059e223c3cf8a11144a28041ff82d9842e13f2167c10b074a0e8c00a8751060a1cfc355818d05260e0c28e851f0a260b3c50d8a47136e282c2058ce9139e400416a8a3e859f1474149851302160e8c3a883050e7e063433b800705b20b3c4ff42d98a3a0a4c289810b07461d44182873f031a001c28f872904660e0c33b82d905e229141e6886f174632b437b845485e3358451242cf944a28445d28a268217144c28e851f0ea205fc167810b05260bc43a18541000e0c845148217144e13fc500410b82160c1a16cc51d05b1042e1a480a3059e05fc39485130466147428f800706fa0f3408588891ac228021e6ca0919be26d21bec8670216289a183c3210ea20c1a1a4c007145205fc0038a2706fa001c1a48a2486fb1d445974349859e144c28f85970e5208cc00383490df632b4051834f986a26b21a4c2e701450bc63a88f3105e10c1e7bf82f1860a1d0a167c51307b10a4e3a8803114ea0c12008c74f1e6207ac008423f800e289a115c7790d8d020604085ec844f159c2b18014844b22e45de41fd8296028a0d9c2e9036503e6285850501f603e41fd417d8d061b2c0fe817c83870b7c1d040b78eaa2062051c2cf014617cc4f940a3844a269c05189ed052627c434b851d05e1028e1158225134e005c16781370146145c72084170e920cdc73e804f044e2b6c2d480290385028e112813713e202dc00b89f9134e27ac689887915f627f41168cf913ee028c4f9422b844a269c00b89f9059e)) (q (ReplayFast.packedGroup 6 0x8be008804d19c108a602680110ed508760268011114d0856008804d0d2104b602680110259083e0268f1c841701343b64203802236420f9c04d116507a60088e6c83cf00446ff41db8022013472541d58022398a0ddc011009a36220dcc0110ed1069e0088760829f00443b2414780221d7a09bc011009a297a098c011009a1e5a091c04d00221e4a087c011009a1dba081c011009a1e3203fc011009a01fa07cc04d0f1d017e026805e81a701343c540b7809a1e2204ec04d0f0d02660088428810b00443ae406b850a2692029c2e713f500e630185a9010900de02680110f820b9c5338d67073236ac1cf83a1094a362403f80b301621fac3e483ab068e09a4714403586820d1c0a78e8080230274008810312c500ce30184170a3203e2008c099129e004459e8053016e251a008c7af0072250c02989470022255c01b80350132253c019893315b224ec16f8327100e23840358baf12cd02de01a80d2806700cc01a8c02813300444ab8039016e250a01cc953026e00444ab8099126617cc01c837b129d00e6008895700a6251c01980350072132c087843107ba060c03589670896197c4ad410f806a20f459e80d386d2027204dc3310be60dfc59f4099884e041c0288053128e136c008895712a617cc04c893b042a09044af893705ee21ac6d6409989b600cc01a80d3021e1ebc59e8dac80a7254c4a5801112ae17cc2d080530245004604c8947028e026c01b8039034e16542cb895b12a6197c00885dd0cee06e44b3868112be18142128b1b0dd61c5c38a8229026106e63a0873f200e0d520d3c5c112a600464488cad0fc602644a38147013600dc0198035034e24ec16a8937064e0ca417380a3191a0e444af801112cd051e4b1809d020700dc01a8b211841026e04d8963006e00d438288cf118e2a8c081409b8136254a09bc01712bd026e04d809d80d6259a04dc13701361ca449b8099128e00dc01c809d12be181458d814b014606e42ef895b0cbe075421288ed0b46191c1e88146837324ec0d3c891195a0d4204ec037006600e404e4137806e00e400b87490046257c4b3893f0d0232f4533410394e63a3c2e0409d8d02177444887e31919026e04c80df128d02664a5809912c600d401c86e681331734245409785d22c3a040c68b03960f241a94079874a0d6467a8961010d01de51a8401138d01d622689dc80b328a400b8a2a80af18042d486af0bce020409b405586aa3ea2010c04d004200cc541404d809a076c0d3899a809b01344b781db1336025c3008103130e0abc04c809d00aa25fc0dc8585110a1de40dd4055809a25bc0ed899b00f201dc03a805900aa015c06f82da812f0abc026896f03b6266c04d809701320cbc199897312d60e441de88230f662ca20ecc60f03c60c4c37e8bcb088506e62a282ae809b01340ed899a809b01340d3c48b1305013602681a703ce266a0d3c1a703d2266c108809b012e02740ec81f3132e06e42d085f512f61c1446788b10fbe210c10e81ef086a39241fa83dd0b92192c36a86771f4d07660ec899703e7015c03c805900ee015403a8e9705b507660dc85a103b107a602681e78052260a0edc70711a61de452e8391055d069e0e681a683b3026c04e81a70e0a073446785c5116220ca0ddc39114b9069e3828af11ca101364c585a9034e197c2e181bb009a09743b84091960a07cc32f85c3223a024424241bb8422069c4c581c704fe16a432f8b05035223b400386430d3a06ea0e3c27f002e1d24027819a834f069c0dcc05700b201d403b807900aa0b6a0d3c5f30bea25ec2f88997133616a404d8097013a1c2446788b10fbe210c7288437039a0f7441985c88127024c2c041038eaa1c5a00cc019145903260e687f881170d7c045406b800e252a025c3c51c9d00660038a43000e069c525806b0a6a24ac29c801906d6012c0dc848b03ca078437e85a514ae27a44e982df14ee408c1c180e11db901ae00380c900d6040a0d3c0070b42069c29a81150be206e649580190511069e00388bf0205045e0a2835c80d71834064404b80322c7c2e5401989220f74003853500321bf42d085bb0096295c08589e900d6420a085cb510632031c5cc406b8a6a001c00c85a10096295c1ee8b99003201ac495867303b6001c06380d3022e26ea00cc06b125619cc0ed80070a6a092c5c8804d050e09ec08189d313d2295c81182df00320d74085835a822f1bf42d28be3063a1464062852d0a11042e1c1814514ee0f3c6a88a4a8033001c0e280190a6a042a00cc0e1000e071452b824b02760fa403981e513d207844e983e70e12231c53988c9160e00640a083dd150e069c58984ed0466034c08b89bb0c7a03940e8418d85fa3c4208ac1151459047e33b81ef18a1045608a83ef14850456085875b13d2408c08a821113fa295c52a892912ce1c1c46488cf16ca22c45518bff039a290c08f8a4b038e018452881b91ef602546ff85b280c32b8c13f800d00c206320e3ca43039a166c0d78a810bb229441c4867704fe003452d818d8c1e2f8a08fc9fd06c623245b28301019e231c53985f704fe29440e3811f035e087a08fca731252259c0c6811e838f234c3bc8b530582003c1c3867f048e0a8a0c6c7611cda323a08fc5cd04221f4c101821e82171d6c521906b1459030637e82dd153d02862d488ca809f) (q (ReplayFast.packedGroup 6 0x426511811b036e276c03389ee817f0bac23240ab81e607ca042c0850bb2175c0d78c1103e5019e1c283630062234c3bc83b905c223245b2830102a2019c71a8bd917fe1f041a08c9b036205b40558e1e80cf28a41b182e1067a02fc1c280311192231c469806700fa2d94539877917fe0c0452c8f1317b20edc00782130152042415140bf802628ac38290e711a5019e4f788c911a61de44638a7316ca0d8c0098a2b05c21b2403385410372343c05f8a2514420e1403e820114ee150c5ec82db076d06e64f782e106c623245b2830111a61de44638afb0f8228b409a854f076e0ee464d8151040602ac3b140bf93de1d5c2a088c714e6343c05f8a25144e3c4c2cb84f315cd019e4f788c905c20d8c5b2830117fe234c3bc88c714e62bec48682451ace28845168757017e289c0338a591e26301461a81af01e605440b781b90f8d09164f78245002628ac277870513de0d8c17086c91192231c4698b6514e61de45ff8301129a0e1452c8f1317b20edc74a8213001e02a4151c0f705961fcc3d64245802628ac1b182fb070a0b9c364890d14221c1c71b88c9118e234c5b28a73167a1de45ff830114b22f641db81cd1ce607bc0d78213001e0aec4e282cb01fa0acc3f785cd048a0a8a158c4170a1d0a266f58730811717c404541eb874a0e8c00a86ab0cb22ab4258864506961c9a0e2c1eb18fe00541aa8c848003001400081c4840308041c6832280fb234c3bc88c714e60e3c03e83b8850b0374167892684e7234444088c715f60ac2138c14f109500264838008838b0bc41f24183891616840e2865f05c612140c1423d9d3a0e647998225873609ca111c0e706ca0d9c125416182c206aa0efc5f305ed076629a8012837b071400941a98cee2c5c03141a58d1207d4611418b844a36aa0b9c48b002505c60d38e028253006c20d8fb2823316941e885c28223151400c80070025023e18f907080b328b41c88013145615ec3ab8a2905921c1446388d315f61de41de817317661a24343822880771a046364031802637a2011cd371b763022009ca230026008c3a480188047004c3aa8a210062008c09a808f14222dfc470880f0076183419781e300b22bd40ec40598c1a078c5828a27065e284400b870100b2004c5008d61144a0dfc223403b802600c401181350eaa28840478a1116fe239c3bc80a30e0201644e28f89135a4454500803b0329023e01880230146004c3aa870100b21ca406f89c5011e280401d8195144100ee00b870100b2018c340819b144900c638080590e52276c01880df138a023c01d86491449023e06f8017009d00ee2d0803101be00ec4e289db00261d54510870100b2280470286ff116e1de475180a30222051201dc0170e0201640318681144a17cc0d44031802e00c451285a10be600ec33b80631a8e197c0b8403b8062289439480130eaa360c50889db144200ec09f839105be32c44b688e107ea201c5df814c80771ca400987551b06288400b870100b2271439688e3116238140278a008063276c3808059034a1c0402c86810b9a1ca400987551b0628445108285196226b44708ed9168204fc15140138e0200c400c83910076023c512805900261a0406f82d50e5e085c86189da811f00ec4d680310032023c5088285144217cc1c8870100b209fc11e8a2701460bcc67c408f8be600ec4d6803100320e4438081191402016411181c7138a289c17b88e319f100ee047803b1449023e17680310032004e2e689c50e02016400b81df0c92028c01180128063005c018403b82522ba2018c031144a0bd40478a21006200ec4d6818b0e860a2451283831452018c50881bd138a0b544bc89da837b3e240de881e80770a245138a250b2e023c51082ed1c7a271401d8a0080632ba401881298a3604a2018c18b0e8600c405187250be616841c1808f144228a44d68271142239544ed832f01c61bfa138c1a105ce2a6c5a78807138a208c16a8c0513b5062e13885a10be6022c5978a2904e21c942d085f3011615040478a210e8210642158a110252062c4a489ad060a0b5417e4305935a17cc2d089c5066a2d3c0518b43061e0dd45eb84930b8909c62a080170512289c5128597011e2884514806305ea10cc1c18305138a06f477b881f14023e24138430585ea28440478a2105da0b544d6821705fb2af44ed42f58512018c5148a270b2e023c510811914023bdc06f89c48513023c14441df85ce0e640ef42f391c2201c74e42f180be20c201dc03b00c63bda175c847013903e607c889f0ca50b8e32f82e285d30cb47d54293946a280c52c89af138e0114149406b80d6276216dc07f0fea0b2a16cc20505d501962fb806485af165c3408cc10e5a238446f880f112a175c24f8d688113018c04442cf8b4a169c06c40898112293a166c771083a0512162c68516110a062638b590d6e1ad4140409981321cc2157c3c31fa10aa60cf81990f720272152c285145d0a8e5128bf714010a761b78b5a8513371430682d8837b2b3c5398c6c812f048c04e40118022025a026c011009a06f208ec011023905f6026801102f909ce008804d1e7109a602680110589073e008804d039d05e6008804d02f103f6008804d01f902f602680bc84bb013413940ff8022013407f424b802201347334245802230e2120c04d097d08fe008804d16bd) (ReplayFast.packedGroup 6 0x28040f78b931c0a32340cc819f0cfa0082042c0851f65021e033817f13dd021609483cf002a1dc406083a506c23cb43a34079944e00c446887b511922d9416f802b1442019c4f7890d0d721aec00a83a502860f0470c80d3029e06cc09f841d06aa143c07280fb085a26b2036c5a1005601e412f807100da0de405a872680f3023444d88c3055901962d086af027a1f34321825b1f6612bc64e828b00ca351a017c5a11a1e022c0174047802636145154005802628ac0158a21145a24340238597000a01e451487050cf2193c32688cf118e22c45518a73193e0b7c7c183cb0c7e40546818085016602bc6078ad7071e0dbc1d781d50db102160a387cb013a074c1b788f680f3019c4f782df0109001616f8597002628ac0158a2100ce27bc486808514521c147c186790b7e01e446488cf0992130c00280af112a22c456b8d69012a0dbc05f4085802628ac3a581c518ba284203cc5970e0a19e42df88c9119e13242618895154635a43188c9f15020f2423281b504e1011e0098a2b0056288403389ef145a24345138047014228a438288c9119e231c4698b65116229cc3bc82c500f20e0c1d183a5053a305c24b82df181e35ac5ec80e503fe021404387c904ba28447ce81450219021e2cc85d1028e1b44264809c810b1c1446380b301e232540ea85d11db501e65168a27008e021416f80791446197c05440798056004c5158a2100ce27bc0508a290e0a233c45882c51546243433b86b5031e1b44369808702d601e426484c3047e0f0409b82dd06de2b5c0658d03034d02160158a2d002628ac510806713de289c0508a29008e1c1446788b111922d944868f2f08f2021433b818f0da21b4c0b584c3047e0b7c70c4085945a1c8c3a04047944e019c4f78a2d008e280405b8013145600ac510806713de243438288cf11a62a8c3bc808f010a0e0c1d183a5053a0edc1dc86c7182e0b043668199092e340c0ed4085811e004c5158705144e021416f806713de3cbc23c88c916ca243417f827511922d9470c80f8810b004c51587050c96021416f80a980ce27bc05e8b8e810b192c0098a2b00ce27bc39388c7167a29cc4678aa311922d9448686770e6e063c03c82dd15ae0bfc13a8201023628440bc808509c602a462d80db09f9046e0c38c76811f004c515802b14421c144688881118e29cc46788b10c96289c03389ef121a0d841b6836f011e046c33b818f02d601e416e820103aa1b641da858682370d840098a2b00ce27bc38288c9160e2e3c0c680bd802628ac03389ef04b21c144638a73121a1d1c2a08355040202f4508408f944e019c4f783a5031e192c51185a32085011e3258013145600ac5108a2d121a1c1c46788c711a222c44218a731102011c1b0836d18ae28a4265858707620ed4753817d1ad612046374047802628ac0158a210e0e234c3bc88d11102233c42188b1144e28b408d808f00ba13142408f5d1a2215fc21b842f03320ffc250855310e221dc4088785021e011c15e83b705422bfc328411b802628ac0158a210e0e234c3bc88d111020a740cf838302363d24514411b8d3e1e52047c0131456243404740b79452028634f874b03d61d02047c70711922d9446c80f8806731dc0198a00810f33d40a2835906ae021c12c8c1680b3154c081887280ab132c3818d3311a20ed4667403b9f9227ba017c74b165d00ae01789db00ce27bc015815100b2226c047803b135a145402a4059802628ac0b6802f13b6019c4f7802b011e1c144638a730d92054401d89ad0a2a0a045ac84c721220e0c55f84a3181d00ee01789db002628ac015870511922d945d483610e9a0d34511402b945a004c515816d005e276c38288c714e63de40f7802b138a00ec0db8a24807700bc4ed806713de023c51182cd029900ae0a8808f002628ac01789db145a0e440b68705118e29cc16f832501ca19245128309026a16a47bc81ef0422019c4f784ef0d9200ac02c8b630cee06c43ce817f0c4500be0098a2b02da02dc4e28705119e231c5518a73005e0284512811b145a0e4401d402f816e271408d802e8143028409a8a2d0237046c5114135802628ac0b686c904622c02086cba1144500be4f78013145605b438288d30ef2231c57d82c9011e13bc2bd8a2d026a089401783bc816f05b405b8a251446046c0db8a2c8213065c075810c816f288c0b6801314561c0c4638afb0d92078c2fb811b160a28b41188bb2811f023c4ed8a23023628b40dc8013145628440b68707118e2bec67c8a27121e335c1ee8cba811f004c51581b902da284438388c9160e234c3bc8f55118e29cc57d88cf1162019c4f7857b181e30447b380b708f23d5c797808f02de1f0c511834d0e9a28b4443812305823d12047c013145605b403389ef0e0e234c3bc81b9118e2bec1de82c9138a04245168cf9144e288c32f85a3011e243a05bc013145605b4508870711922d94469877903720b7c5ec88c714e63d9c6088b071eaa2bec2bd890d016e1f140d183bd047e221c0d741b983721d340eb41b9870605443a181d682eb0e141b182df1192231c5b287c114e638647358a590602007c1a180cf02ea04bc3e487bd09ba053a0b6ca29150e27bc033816c836f004c6598a2a836319dc722823082a305440d7ca2d02131d3408441518a820e440a8416d9f6e276a0a8c0130511)))) (q (q (ReplayFast.packedGroup 6 0x640de80a3002e373453388e10fba01da01cc1d9145d002602e810703b206f4051800909de00e402180190716005c65c8a3500a205cc30082e7000200a40c283ed1af600540f7816b1e6a22e4112403980860174083832f037a076411a87f714e62bec00b8a350146376c11e80188013005c00481d91426017408381bd08a20a6440388e100863f0c00c40098086011c00b81d9142600640de80a30c02017408385a9001200e41d482990202201c4708a671ace000433b81a90a8217a420882052132064c0b181aa801306142d481d914260064300805d020e06f405182d90532201c4708a670dfe16a400b81bd0cee06a40048d6e80bb076451781d9135e017403681bd12ba0c34023406d83b201b450989af00ba257450181bd014628c402183ff00320e2c0e58a3307ae28ba036c05d03b226bc1d6817280bb010c0ec805d00cf06f40fe40658302000202ec1d9135e05cc56c8a2f0336011a02accff000100760df801c8097010c00c404780520002021c007000101060708000807706641ca83b88063028c4fd402b85a60a3200fc67f1611004e2d88f728003000401888c715f62ecc0158a21000200ec2a2801f13b600c44638afb1a6e004c5128393170604c43d581230fde1f2c469877914e623245b2872b0d020b7c7bc8c0f15322f640ff82cb03a60ef418181a10fd100ee01888c715f62eb4000401380020e440094033820e10b407283f88027004c000802b1442007c4ed8031118e2bec398854116fe28445398c0f01ca0fe400080131456007c4ed8031118e29cc469877911922d940158a2105be2f6457d8f3f16fe1cbc5a2829d1a6e2434083802f8376000c0ed401f802628ac534800115f60e440158a21000234dc01789ad003e1cc43978b45005628840d0801314560bec38388d111a61ed44408779077a0ee414b826904de1fbc40a884f06e2016c0aa85870d9e2f54267402f85f600040838391002628ac000802b14421c1c46388d315f629cc3bc8d37175e1cbc5a2802f0eee00cc3d0803b01ae05545ad403b815a20a2019c7a702461fa414f8328805f1be426f81ba803f004c515802b144200041c587071192231c46888d304e62bec53988810ef2299c6b38b7f1446001433b838b0056288448681a119860ef42c3836506ce0aec14b8269097a075404e8a29098a19a450086070dd900165a282e7006e000c0dd4001944600044ed8013145600ac510890d000a27bc00f836116a211e438382e7070a232446388d30f8229cc3bc8f1306820d0c1dc83b704ca02c4154401f945a3364514801f0dfa0b74221802f005628844d681a1002628ac1c2890d0e0e231c46888d314e622043bc8f13077a1b8c1dc80e5042e03ac163836703aa16142a08e86805f3364514802b005e27140f18459163e05942e483e9016900be0098a2b005628841c283c1121a0b243828a771192233c46388d3144a2c1c458884314e62cf43bc8a591c0e30240a981ef03ea07c41b281d515fe19dc628879d0bde2804508813f07ea36dc07f401f802628ac3858a2d003e26b406689c5118e29cc83c802e803f3364514802b144224340d0801f138a078c18c845d018e289c1c28031119e231c46888d3154629cc3da877914b23c4c08981090dc60ef40f780e700860aec11d85f70c1e289450081ff039e327a00fc02b1442004c515838516990016516800113b6288c0ee874b1452004c015837705de28ac38388cf0fbe00144d680cd138a0b2400f81cd043207e4017c7711449007e1bb82ef063203741678b1f05721722002c013145600ac511800113b60ddc510870711a61de41778a2d03ba1d2c514833d121a041c0d0801f000a09bc1de83831686056c624877b0629007e0158a210342041c0098a2b0e0e234c3bc82ef077230741c189c51686078c1e940058e0e234c3bc81a10dc6234444087b511922c1c2c38d1309861324105815509da3c44084804b017204da000ca2d000a28940338a23008e019401d8a23163e052432f8a27002628ac0158a2100ce27bc0178a290062234c3bc88d11102231c53988cf116223245b28b0705be015463d807d039a007c00082c717b223a40198d33070627140468a01008217dc6a98144803f0b7c18080cf00562884514805d099215fc2c38541003e35ac1c183b30e8e19dc36b401f9452243400f800f0936092a02ac013145600ac5108a230062234444088c714e6233c458836d0002132402a858714020ec41da8d6b023e1b5a000c0131456288c01888c714e623245b28b070b420b7c0158a21121a027406980870f9e0f040008147036604fc20e806d138a053484b81ef1a5a1642036c02b1442004c51582111f5a04e450040018006033c15584df09d6074c7d6800080cb004c5158005144a288c516808b00ca11e4036836d1b0a01e2036c03111922d942d082df18f60c040e680cf0b8a01e42fb88e91389019603389ef00620bec032806d11922d947978727016a1c9c48b815f07461ce41ae80850289022e033803b144500ce0098a2b00562884163836d11d234cc18080331389011e0028a25144628b403389ef005e28a417d864b008e0194513864f0c9a00ec03cc2fb0056288403389ef00ca289c0178a290062234444088cf0fbe22c44648b650b4201b403c8087010a0a3c046889b176e0a6c3ce8541138a) (q (ReplayFast.packedGroup 6 0x1c8c03981e1049e00aa06ec60901a201ec05980410b4a170c248809a80f7182401980b9015e046423a8b8b00e6129c169807a80b7004406d80850046011c01882110b2e1ca400b8057009e192c53388e111be239c71887990f822254034877900b60d841b1827706ce1c9c01480b9015e01340f180730d9200ac02f82431c29016e1cc83ab0682016c123826b049219340a782a9025a15242618b7680b7137c1a08343048e09ac12481e7029e1fbc44c87bd059619541dd805b033204ba06dc0850046004402e872900ce217206bc03500fa440a068c5a70615033e2d085f71a9502fe05c80d0812f0ddc18a831302b6033a008c04300320b7400b8047012e004403380bf10b22bec2a68771004502fe32780450df2192c27383dd088a008c2a6822b11cd025e37c86f705ba005c023847908f61204273885915f6224c3b88023010a15345338633070600c41218f2f06ad004600c801700ae192c033809700520044364804d03ba02fc01840118df2013c32a805f1132227c44e819f018220e447088e5111a2204273809307be004204bc0190df2015c027864b05c20b9406b86c9012e017c470888d1fb1035e01880d5809a034e39380af1e5d033623f848112d2210202fc05f11421952064c5f10199027619c8040812f0bec027872f1a6e2d1406080cb0d26025c04e87bb019203541b7813302ae2082065c72f0d26032a068c0af00e5033e1538311003903364018022819734dc5a2813680130bbc84a86ff017202bc2d58073008201c400480d90506021c03c40c98052013c3978b4501821a4c04b81770139030669b82150e5d02fe17080290e4e02bc5a84097833e066404b40bd81ca0ac2000c52b000102e629c8000816f14bc00040b58a5a0002059c13b000102c60a08000815f14dc00040ad8ace0002055c535000102a62378000814711c400040a188d6000200dc5ab0036107415f402d805a00c204fc0f50155026e304812080e301c45ab40918b460242047c2b5041901262d08048811b2c44027408b879e10e2043c227000100ce2998000800f001c0194085800e398203ec007055d014e003805280f3001c1fc4077800e0452036c0071e0d01ae003863c80cf001c46a4065800e40da031c0070675017600389d080af001c51b404f800e2492026c0070eb5011e0038a4e808b001c5294039800e283201ac007143900a600389e6804f001c4dc4023800e292200bc0071481003e08788a880130dcc12782a6800f012c0118009002e00e40de80a306c60e1401382110052001c55a81d9142a28fc7e68915054a2ef40c58ab31362238446f88e701ea03cc5a087c10ef20d0400781b512ba281407e86811d49008e0de80a3070a00d40118d67008a2382011c0290e52009c00381d9037a360c011818312ba20fa022c039000e06f455a88071e6a07bc3fd803501460d8c1c28027005207646b381fb11ce01143bc84c0806b002401c81bd01460d8c1c280270422001c55a870102222ef40c588df04362acc3e08341036a2ef4473877906c6003c4708b41031603cc07a838509b600d2022c60d037a028c19980c9047100e602580070052076403a801713ca06f4013800900d630bc4ae88e5020a275a01ac24101f900a601485cd02e500a62068027037a07640038043075a037c5b7402783b2010c0038066804700240148d80800f05cc0038023006a180401340358cee005c03185a905220be2013c027000d008e0038023075a009e03280468047011c0038017058601440de80a30b52008c197860100ae061437f80191af6110c53381ef083a09b4470880706560394591800080470194003c04b037a028c00380171436009c4e18009004626ac56c89ff032a018c1868a148047002400b8a1b037a028c1c5839d034a0b2401187291f12208c410881f00021f7440387c115f600a410f8dab14ce33e45a285a903de19dc09b85e90f761f942ff803513fe09345d54027800e002401386010e92006401c8ad913561d9c6c080291dce285201cc0071d120764292809b1429001e00080090222001c00c81bd0146359c4708b41111a00e401485a919fe425437f8443008a0134495872318fa0ba2026cead057d011601484710b5210f443285e3125e24aa01cc0070032002408881bd0146359c4708b41000e00640048111037a028c26d8e8b1b3200a42ca89b10be60242004c043007200240ec8017146a06f4051805d020e01145098299100e2384405879f01de114400c8d6714ce11047e18d8319fe1c3c0d48267183100260ec8009037a028c021814a808b012c0de80a305ce07642288009138e005c51a805d008a01340f7804f14ce23844718807064a03945698a0303be28ba027c67700c616a467e8a2e809b0764004805d002e28d40de80a305ce011422881071846018c2d4809f052501165188e77046d00e60ec8a2f008600640ec8039142606f4051838b00ba00244e38911008a28c400b8a351b9a3f0c16488e111c6239c40788b10ef231d436c83bd02a61b1c23f819701f2165c34a804c808b07640228c2b146901162f980430032076401c81bd01460e2c00489c700ba1b2402781c7140603442204039837a076402e8009138e041c01c8ca3140601142f985a1002e28d417b87fd046a038c3b8404583b200244e3805d0072328c50180450086) (ReplayFast.packedGroup 6 0x1c1c4638a7311922c1c00680070cd2008402a800d0cd2021c03089fd080a2964789860903c6032416881ef01ca08ec0ac8051089e10fc285406185de0ddc05a831080ab1c1c4638a7311921f0400680070cd201344fe8405045a0b9c3048ba703c6034403d85a5025602ec0f68342809b0034003866905de0ddc06e80b9015e01cc0f28c490626042c03183dd059e1722010ca1f004203841ee82ef19a202e4057809d18be01cc06380708037003400386690be2168422283dd017202bc66b809b143e04e400d8be2804308cc27340118e06231c57d8bad0e0602ac010802f007613bc00686c911a61de44638a731192152c2a48391181601a439780c10196246434987ef00221be40f481bb18a6068406d40118d262464464806911a61de44688881160e152c2a481b3034e02e4057877709ce0f8403983df0022098c2c4403b8eea23cc7f1402f91e628c2010c00d000e19a40558e970be211140e68021005e1c1c46488c715f629cc01d877100be21a45e680459d2e07042d08669006602e405780c30136035201dcbad1a6e2d942a2854900ea0e4403482df080e06ec397402f80420034334844507ba17c4024802d0e0e231c5398afb11922eb45838bb50a8a270c1c88c53019607a42734021801a19a422283dd0be202ac1c887071192231c57d8a73175a1cbc5a28693004227740ae81c304510086024802104ce00b6076877080432c1c273401f8df2013c01381a11846080406d81ff03d21fc2003c007002d00460cf815501260efc1dc884f052a048a003c007148500260a3868f09d5001e3ba80071fbe2c02003c011003e152c2a28541015628f40048707118e2bec5d9870711a21ed44ef854b0a9215142a0872b0d26001c38388c9160e277c5b2803911a61de44638a73122a24c45ec802e801302ac00489f320aa1c1c4638fef1192231c57d8a731b560014072810700f1004600f854514290036055804d005a034c00880ab009a00b45718169001600340328021070100b6006801680430a1c030400d81560134008802100aa19dc005870511a61de44638afb11922d94583865f15c605a41b085a3001a01dc022803b14ce034c4fc890113aa0e0401c826304fa0a1c0ce80610d8a00b414781d51e75015632f8ae302d2168c321864104fa029a022cdcd176500e67ed8fd8804302ac03b8b01015601dc0068a3f0d0228ea006c011015601342d480390042002c13f85f50bee1c140a588cf1162003433b80d3072e27e2006c65f0c86190447684850019008657780ab00ee2ecc51f80ab00ee1a243438677007200442d4804d0e06232446788c711a2234c0228b65108629cc4408779072201544ef89311ef22f6414e81ef01be17bc50283f5099610bc21a831b07c60082040c08d11f90116055807700722ebc50a4039802202ac0268077003e002c571827f13ba17dc01289f1074e3cba00fc0ab145d0046059801f0046004402280ab00ee0224026804701d2023c47188b111be2384407803909de165c02b804f00ce01a42cb8c4105ae327c0408d0302e1023e53380ea8073011c0088057006a01f406b826103920254029401f815601dc059808900ae03a407388e111c6201c458801f0b4200440228c751882017401c8adb0536019c0f7808f017a0ca200fc0e711ca220447188b111c22d0405580770166011c0448011008a015c01a807d09b6386c00f409583ba0474014401f809e025400f86d1014a0752075c0d3006103a6059801681cf02cc05580770112033e033872e816702ac03b8d250e0603a40558077118e2bec43680b301ce02ac02680cf13ed03a605980e7015601344fc80cf815e02e40398b1f019e07dc0a540e78156013405980d381a602e458f40b38e0e231c57d80b281c70e7c10e40e1a09227f206fc4171649036e1de8f5b0771020e3328082801f003c34c40cd83ca0822059ca3d148621b451f40b1816602c415b40c98c1203a2059c0b3018a196c02040c5814616bc32040a98dfa16bc020835c80b716a4358805a8107020c32040998c821974041c0a100e5017e2d08bc680b702a4320404b8c12032402e401d802e182406885c50dfa169406240118156012c0668011008e016c02f8029010600c400b801d0c96110c06a8045073233e447088e5100e220404c854100fa1074741850e81ab16842f882530b85026602b809917f203b42fa80388133015c32580350132136c06d83dd10f204945fc8038819b016c3b88016813300d426d8c7301b62162041c05f002e016c041802880bf1ca432580990062035402d80470022007404c8031002e17c42d0805d00be235c0c8405f80ae00d403e84db019a036c42c87f71fb21b2402788e900bd036e57d8c950c4e1cb204cc025003b005c02d85a10e52192c2fb801d0b8601340b3408b817201ca01ec057009e00d403e8098803b016c00b864b0bee168400e803d0bd2088474b403d85761ca433b86e100ce1cbc473877919ce0eda00ec64b002e016c06d8011007a19dc74b81cd003a005c2fb85a10c96170c1ee804900521ca4033872f184623840f7888d0ff60bfc1b08363006206246398145006a10740a6403d8bee168437685c3011600f206dc5f70b421aa410382d10bda1bb404585c280b7004400b80470c96008c06d805b01ae1ca4069804d0057037404380b9015e))) (q (ReplayFast.packedGroup 5 0x3400386690156019c00888e111be1fec40387c1001e00c402980090052052c1b18c9b1cd60bfc180812b01ca0734063801c8013000c02380190022238400780531c6200c4003800d101e012c47387791682201c44688df00ce02ac02b804f0cd20bec00d805d00da314c7898445005a0f7401a807d1eaa09e426d80f30011006e36482110092078c5d38023010a165437e87c9003e0a1418b400f800e003400180190022238440387fb111a237c03380ab001e00a47bc82df181e0394010805d03f2008c74b801b039a1f24203830309b6009c06380350172394c01b8ef100d5008616f802b0079003e003800d0006011c00c801111c2203c02588e5110202ac02b82ef001e009c04b8a9700c615040284011800600640558057000e00340678baf175a021401a8541006d003e05c80af00e607941428c48800702ac0018a3314a2003436483910e0e232446388d315f629cc3bc8b7f002227dc5d98b451a6e0b9c69c80050246003c53b81a10fde036a008c003015600345288a3307221c1c4638afb16fe28640038011148a00844f182df00564142010c0030156294451983910e0e231c57d8b7f143201340308086802319a43b8814500560352001c0030b2e1bdc37a8007001a0084008822d005e292c38385f1006e232446380ad14e60fc401f402f802200840018597000e003401787071192231c3e08afb17662eb43168541006e27846b2836313e900de33485f1088a1dc402f8869008900be11684ef0b3e165c37b8595001a19a40558ba70e0e23244638b070f822bec5398bb3168a1a4c316802d005e24646b289f51a6e00dc1118852805b17c401640118006165c00680070e0e232458380110036292a008c0ab000e000c37a80110e0e234c3bc88c714e62bec4648b65160e02042cf85970dee00e40178bad13c20e4469b8549073e0a745ec81da8073006c00640218006165c00680070cd200845258a1f1d8e1112010c003001a001c33480ab007611141ee8dca80371bd4334844507ba139a008c0b9015e1ddc06680728007001c00680ab002224a451c870711922c1c5b2801b004227a401c8041000605d44fe400389de292c38388c714e60b7c10088cf154623245b2892900aa00ac4e981d114ee23a4621838f0d1a04c40ed87ab190e000c07b402b81a619a401540559496150402889d303a2310c0bd84a500b101065258a390e0e231c53982df04022cf44678aa3125219a450f806f01c2034c02a8e23068a3fac201809f141e08bc0d686070706019437f85a500821c8c1ac40658dfa33bc0a240559496150402889d303f2074427b8d0080a319a406e40218036) (q (ReplayFast.packedGroup 4 0x3436489fd120227c438388c715f629cc79a832516fe07bc00489f514ee08045d6870711a61de42a4854b041e0042004c69d024d001e2d1800b0122181c4b280a1090a32ec04540018002005a002c0af0006003432c80b11e5e0ff40028007168e09640549006800f3cbc1ad82570115001632c80b11e5e02fc01982570146045a000ca430006189400686c9015600040028007045a28bc55a8707118e29cc57d88c901022ecc69b8b45001227cc00787c9041e0c8a008c5490a96040c03f87ad0fea036c0d087e90eed001e001800d0e0e231c57d83910cb21cbc33b8013017202bc03980991e5e095c05440058156000438388c714e62bec46487c1001a000c32c86250d92173434e85a90c86090c002822d156a2ecc0038d371a720872003c9f1163a2772002c003001a196434e85a901720262000c7031192231c57d8bad0156003436480010006001c1168a2f0c4a00244f98bb305ce02bc05c807304c6152c2a4839302461fbc2a2870714ee231c46982cb14e61de41de81a10009003e2e88bdc801327d438182e71b3a231c2a58afb14e6038a003c65901620ddc15380b9015e2132000c00d00061964055869d0b52016c78680c50c8602842218b510172000405b80830132095413d825107520c6400a80d9214a05840c940038006) (ReplayFast.packedGroup 1 0x10c0018001001a02ac0028007001200a400c803100160092004c00d000600040028007015600240a5800b8c122c140f080be801302ac55a822d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115874 : (runProg 6 (evenMask 217) (s2115874,get4 s2115874 0) p2115874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h42 h44 h45 h50 h52 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115874 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z916 27),(R Z4104 u45 45),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1757,Z2682⟩,⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R u6 Z1924 6),Z2811⟩,⟨⟨(R Z524 u91 91),Z3911,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1292 u28 28) u58 58),Z2201,Z3052⟩,⟨⟨(R u71 Z717 71),Z3996,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1528 u96 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3615,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z978,(R Z4132 u45 45),Z978,Z978⟩,Z1794,Z2698⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3817,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R u7 Z1976 7),Z2835⟩,⟨⟨Z575,Z3931,Z575,Z575⟩,(R u27 Z1339 27),Z2269,(R u126 Z3199 126)⟩,⟨⟨(R u32 Z758 32),Z4014,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u27 Z1553 27),(R u121 Z2516 121),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,(R Z4150 u50 50),Z1003,Z1003⟩,Z1830,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3840,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1172 32),Z2017,Z2855⟩,⟨⟨Z622,Z3952,Z622,Z622⟩,(R Z1450 u61 61),Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z826 65),Z4036,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1640,Z2583,Z3452⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3713,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1056 u69 69),Z1851,Z2785⟩,⟨⟨(R Z472 u106 106),Z3883,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 Z1223 57),(R u57 Z2078 57),Z2894⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2418,Z3319⟩,⟨⟨Z884,Z4057,Z884,Z884⟩,(R u42 Z1698 42),Z2623,Z3514⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z4108,Z937,Z937⟩,Z1769,Z2686⟩,⟨⟨(R u71 Z309 71),Z3786,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R u70 Z1941 70),Z2815⟩,⟨⟨Z528,Z3919,Z528,Z528⟩,Z1298,(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z726 71),Z4000,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1537 32),(R u110 Z2462 110),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3619,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z988,(R Z4136 u45 45),Z988,Z988⟩,Z1800,Z2704⟩,⟨⟨(R u1 Z370 1),Z3825,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u71 Z1991 71),Z2839⟩,⟨⟨Z579,Z3937,Z579,Z579⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2275 u106 106),Z3211⟩,⟨⟨(R Z790 u96 96),Z4020,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1582 u91 91) u96 96),(R u121 Z2525 121),Z3424⟩⟩,⟨⟨⟨Z163,Z3663,Z163,Z163⟩,⟨Z1022,Z4155,Z1022,Z1022⟩,Z1836,(R Z2752 u125 125)⟩,⟨⟨(R u42 Z425 42),Z3859,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u32 Z1181 32),Z2025,Z2859⟩,⟨⟨Z633,Z3960,Z633,Z633⟩,Z1455,Z2390,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z835 65),(R Z4041 u50 50),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1653 1),(R Z2592 u122 122),Z3477⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3719,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1065 6),Z1884,(R u126 Z2790 126)⟩,⟨⟨Z478,Z3896,Z478,Z478⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z2906⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3978,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1486,Z2422,Z3323⟩,⟨⟨Z894,Z4062,Z894,Z894⟩,Z1725,(R Z2642 u123 123),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,(R Z4123 u45 45),Z951,Z951⟩,Z1775,Z2690⟩,⟨⟨(R u71 Z313 71),Z3792,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R u110 (R u70 Z1949 70) 110),Z2820⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3923,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1309,Z2254,Z3097⟩,⟨⟨(R u71 Z732 71),Z4004,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2480,Z3380⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z994,Z4141,Z994,Z994⟩,(R Z1821 u44 44),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3829,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u71 Z1999 71),Z2844⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3942,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1417,Z2317,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),(R Z4025 u50 50),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1590 32),(R u121 Z2532 121),Z3433⟩⟩,⟨⟨⟨Z189,Z3690,Z189,Z189⟩,⟨Z1034,Z4161,Z1034,Z1034⟩,Z1841,(R (R Z2775 u50 50) u62 62)⟩,⟨⟨(R u42 Z434 42),Z3863,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1196,Z2045,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3964,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,(R Z2404 u45 45),Z3296⟩,⟨⟨Z856,Z4045,Z856,Z856⟩,(R u65 Z1673 65),Z2607,Z3498⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3752,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),Z1895,(R u126 Z2796 126)⟩,⟨⟨(R u27 Z486 27),Z3901,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u121 Z1251 121),Z2181,Z2910⟩,⟨⟨(R u7 Z694 7),Z3982,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1506 u62 62),Z2429,Z3331⟩,⟨⟨(R u27 Z900 27),Z4082,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1744 u106 106),Z2674,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z973 u28 28) u52 52),Z4127,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1783,Z2694⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3810,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),(R u7 Z1965 7),Z2829⟩,⟨⟨Z561,Z3927,Z561,Z561⟩,(R Z1320 u122 122),Z2258,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u32 Z749 32),Z4008,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u27 Z1547 27),(R u57 Z2502 57),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,Z4146,Z999,Z999⟩,Z1826,Z2738⟩,⟨⟨(R u65 Z396 65),Z3833,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u71 Z2004 71),Z2849⟩,⟨⟨Z613,Z3946,Z613,Z613⟩,(R (R Z1424 u91 91) u96 96),(R u126 (R u110 Z2365 110) 126),Z3246⟩,⟨⟨(R u1 Z811 1),Z4029,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2571,Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3707,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1045,Z1847,(R u126 Z2781 126)⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,(R Z1214 u96 96),Z2063,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3968,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1477 u125 125),Z2411,Z3307⟩,⟨⟨Z875,Z4053,Z875,Z875⟩,(R u65 Z1685 65),(R (R Z2616 u52 52) u59 59),Z3508⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3758,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),Z1905,Z2807⟩,⟨⟨Z504,Z3905,Z504,Z504⟩,(R Z1263 u91 91),(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z703 7),Z3988,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1516 126),Z2433,Z3339⟩,⟨⟨(R u27 Z907 27),Z4086,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1749,Z2678,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z4105,Z921,Z921⟩,Z1760,Z2683⟩,⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),(R u70 Z1935 70),Z2812⟩,⟨⟨(R Z525 u91 91),Z3912,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1293 u28 28) u58 58),Z2214,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),(R Z3997 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,(R (R Z2459 u46 46) u64 64),Z3355⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3616,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z979,(R (R Z4133 u45 45) u50 50),Z979,Z979⟩,Z1795,Z2699⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3821,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1132,(R u7 Z1977 7),Z2836⟩,⟨⟨Z576,Z3932,Z576,Z576⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2270 u106 106),(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨Z761,Z4015,Z761,Z761⟩,Z1575,(R u121 Z2519 121),Z3413⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z1004,(R Z4152 u50 50),Z1004,Z1004⟩,Z1833,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3841,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1174 32),Z2019,Z2856⟩,⟨⟨Z625,Z3955,Z625,Z625⟩,(R Z1451 u61 61),Z2387,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4038,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1644 1),(R Z2588 u122 122),Z3469⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3715,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,Z1852,Z2786⟩,⟨⟨(R Z473 u106 106),Z3884,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u57 Z1225 57),(R u57 Z2080 57),Z2896⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3973,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u32 Z1482 32),Z2419,Z3320⟩,⟨⟨Z886,Z4058,Z886,Z886⟩,(R u42 Z1704 42),Z2626,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z945 u91 91),Z4109,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1772,Z2687⟩,⟨⟨(R u71 Z310 71),Z3787,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2817⟩,⟨⟨Z538,Z3920,Z538,Z538⟩,Z1300,(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4001 u50 50),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1538 32),(R u110 Z2464 110),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z991,(R Z4137 u45 45),Z991,Z991⟩,Z1803,Z2707⟩,⟨⟨(R u1 Z373 1),Z3826,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u71 Z1993 71),Z2840⟩,⟨⟨Z580,Z3938,Z580,Z580⟩,(R (R u27 Z1348 27) u59 59),(R u110 Z2304 110),Z3231⟩,⟨⟨(R Z791 u96 96),Z4022,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1583 u91 91) u96 96),(R u121 Z2528 121),Z3425⟩⟩,⟨⟨⟨Z164,Z3665,Z164,Z164⟩,⟨(R Z1025 u5 5),Z4157,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1837,Z2753⟩,⟨⟨Z427,Z3860,Z427,Z427⟩,Z1186,Z2028,Z2862⟩,⟨⟨(R u6 Z635 6),(R Z3961 u45 45),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1456,Z2392,(R u126 Z3292 126)⟩,⟨⟨(R u65 Z837 65),Z4042,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1655 1),(R Z2593 u122 122),Z3488⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3721,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1067 6),Z1886,Z2792⟩,⟨⟨(R u27 Z480 27),Z3897,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R u42 Z2141 42) u44 44) u58 58),Z2907⟩,⟨⟨Z686,Z3979,Z686,Z686⟩,Z1487,Z2424,Z3324⟩,⟨⟨Z895,Z4078,Z895,Z895⟩,Z1731,(R Z2644 u123 123),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4124,Z952,Z952⟩,Z1777,Z2691⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3801,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),(R u70 Z1950 70),Z2821⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3924,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1317 u122 122),Z2255,Z3098⟩,⟨⟨Z735,Z4005,Z735,Z735⟩,(R u32 Z1543 32),Z2486,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z995,Z4142,Z995,Z995⟩,(R (R Z1823 u44 44) u52 52),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3830,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u71 Z2000 71),Z2845⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3943,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,Z1421,(R (R Z2328 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4026,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1595 32),Z2537,Z3434⟩⟩,⟨⟨⟨Z190,Z3691,Z190,Z190⟩,⟨Z1035,Z4162,Z1035,Z1035⟩,Z1843,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R u42 Z437 42),Z3864,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1202,Z2059,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z3965 u50 50),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,(R Z2408 u45 45),(R u126 Z3301 126)⟩,⟨⟨(R Z868 u50 50),Z4047,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u65 Z1676 65),Z2610,Z3500⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3754,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),(R Z1900 u69 69),(R u126 Z2797 126)⟩,⟨⟨(R u27 Z490 27),Z3902,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u121 Z1252 121),Z2183,Z2911⟩,⟨⟨(R u7 Z695 7),Z3983,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2430,Z3333⟩,⟨⟨Z902,(R Z4083 u50 50),Z902,Z902⟩,(R Z1745 u106 106),Z2675,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z975 u28 28) u52 52),Z4128,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1784,Z2695⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3811,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R u7 Z1967 7),Z2830⟩,⟨⟨Z562,Z3928,Z562,Z562⟩,(R Z1321 u122 122),Z2259,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u32 Z751 32),Z4009,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1549,(R u57 Z2503 57),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,(R Z4147 u50 50),Z1000,Z1000⟩,Z1827,Z2739⟩,⟨⟨(R u65 Z399 65),Z3835,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z2005,Z2850⟩,⟨⟨Z616,Z3947,Z616,Z616⟩,(R (R Z1426 u91 91) u96 96),(R u126 (R u110 Z2369 110) 126),Z3247⟩,⟨⟨Z814,Z4031,Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),Z2577,Z3443⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3708,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,Z1848,Z2782⟩,⟨⟨Z453,Z3880,Z453,Z453⟩,(R Z1215 u96 96),(R u57 (R u42 Z2067 42) 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3969,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),Z2412,(R Z3315 u96 96)⟩,⟨⟨Z878,(R Z4054 u45 45),Z878,Z878⟩,(R Z1687 u105 105),(R (R Z2618 u52 52) u59 59),Z3509⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3759,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),(R u6 Z1915 6),Z2808⟩,⟨⟨Z507,Z3906,Z507,Z507⟩,Z1269,(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z704 7),Z3991,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1517 126),Z2435,Z3341⟩,⟨⟨(R u27 Z909 27),Z4087,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1751,Z2679,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R Z4106 u50 50),Z928,Z928⟩,Z1763,Z2684⟩,⟨⟨(R u71 Z303 71),Z3764,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),(R u70 Z1938 70),Z2813⟩,⟨⟨(R Z526 u91 91),Z3915,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1296,(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z3998 u45 45),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2460 u44 44) u64 64),Z3359⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3617,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z981,(R Z4134 u45 45),Z981,Z981⟩,Z1798,Z2700⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3823,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),(R u7 Z1978 7),Z2837⟩,⟨⟨Z577,Z3933,Z577,Z577⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2271 u106 106),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨(R Z786 u96 96),Z4016,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1576,(R u121 Z2522 121),Z3417⟩⟩,⟨⟨⟨Z161,Z3658,Z161,Z161⟩,⟨Z1013,Z4153,Z1013,Z1013⟩,Z1834,(R Z2750 u125 125)⟩,⟨⟨(R Z417 u105 105),Z3854,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1176,Z2022,Z2857⟩,⟨⟨(R Z627 u69 69),Z3956,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),Z2388,(R Z3261 u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z4039 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1649 1),(R Z2589 u122 122),Z3470⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3716,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1060 6),(R (R Z1874 u5 5) u45 45),(R u126 Z2787 126)⟩,⟨⟨Z474,Z3885,Z474,Z474⟩,(R u57 Z1226 57),(R u42 Z2126 42),Z2902⟩,⟨⟨(R u70 Z676 70),Z3974,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1483 32),Z2420,Z3321⟩,⟨⟨Z889,Z4059,Z889,Z889⟩,(R Z1716 u50 50),Z2632,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z948 u91 91),Z4110,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1773,Z2688⟩,⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u110 (R u70 Z1946 70) 110),Z2818⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z3921 u45 45),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1303,(R Z2221 u123 123),Z3095⟩,⟨⟨(R u71 Z729 71),(R Z4002 u50 50),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u27 Z1539 27) 32),Z2469,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,(R Z4139 u45 45),Z992,Z992⟩,Z1812,Z2713⟩,⟨⟨(R u1 Z376 1),Z3827,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z2841⟩,⟨⟨Z583,Z3940,Z583,Z583⟩,Z1415,(R u110 Z2306 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z792,(R Z4023 u45 45),Z792,Z792⟩,(R (R Z1585 u91 91) u96 96),(R u121 Z2529 121),Z3427⟩⟩,⟨⟨⟨Z187,Z3670,Z187,Z187⟩,⟨(R Z1027 u5 5),Z4158,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1839,Z2756⟩,⟨⟨(R u42 Z428 42),Z3861,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1190,Z2033,Z2863⟩,⟨⟨(R u6 Z638 6),(R Z3962 u45 45),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2399,(R u126 Z3293 126)⟩,⟨⟨Z845,Z4043,Z845,Z845⟩,(R u1 Z1656 1),Z2594,Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3722,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1889,(R u126 Z2793 126)⟩,⟨⟨Z481,Z3898,Z481,Z481⟩,(R u57 Z1234 57),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z2908⟩,⟨⟨(R u7 Z688 7),Z3980,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1492 32),Z2425,Z3327⟩,⟨⟨Z896,Z4080,Z896,Z896⟩,(R Z1741 u106 106),(R Z2645 u123 123),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,(R Z4125 u50 50),Z954,Z954⟩,Z1778,Z2692⟩,⟨⟨Z315,Z3803,Z315,Z315⟩,(R u7 Z1118 7),(R u110 (R u70 Z1951 70) 110),Z2823⟩,⟨⟨Z557,(R Z3925 u50 50),Z557,Z557⟩,(R Z1318 u122 122),Z2256,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z739,Z4006,Z739,Z739⟩,(R u32 Z1544 32),Z2488,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,Z4143,Z997,Z997⟩,(R (R Z1824 u44 44) u52 52),Z2729⟩,⟨⟨(R u1 Z386 1),Z3831,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2846⟩,⟨⟨Z610,Z3944,Z610,Z610⟩,(R (R Z1422 u91 91) u96 96),(R u126 (R u110 Z2358 110) 126),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4027,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1601 32),Z2568,Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3694,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4164,Z1037,Z1037⟩,Z1845,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R u42 Z440 42),Z3866,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1210 u96 96),Z2060,(R Z2882 u52 52)⟩,⟨⟨(R u6 Z650 6),(R Z3966 u50 50),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,Z2409,(R u126 Z3302 126)⟩,⟨⟨Z872,Z4049,Z872,Z872⟩,(R u65 Z1679 65),Z2613,Z3501⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3756,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1076 6),(R Z1901 u69 69),Z2802⟩,⟨⟨(R u27 Z493 27),Z3903,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u121 Z1260 121),Z2185,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z697 7),Z3984,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2431,Z3335⟩,⟨⟨(R u27 Z903 27),Z4084,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1746,Z2676,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z976 u28 28) u52 52),Z4129,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1786,Z2696⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3813,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),(R u7 Z1968 7),Z2833⟩,⟨⟨Z563,Z3929,Z563,Z563⟩,(R u27 Z1333 27),Z2266,(R Z3103 u123 123)⟩,⟨⟨Z752,Z4010,Z752,Z752⟩,Z1550,(R u57 Z2505 57),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3652,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1001,(R Z4148 u50 50),Z1001,Z1001⟩,Z1828,Z2742⟩,⟨⟨(R u65 Z402 65),Z3837,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1168 32),Z2011,Z2853⟩,⟨⟨Z618,Z3948,Z618,Z618⟩,Z1428,(R u126 (R u110 Z2371 110) 126),Z3257⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2579,Z3445⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3710,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),Z1849,Z2783⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,Z1216,(R u57 (R u42 Z2072 42) 57),Z2886⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1479 u125 125),Z2414,Z3317⟩,⟨⟨Z880,Z4055,Z880,Z880⟩,Z1693,(R (R Z2619 u52 52) u59 59),Z3510⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3760,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2809⟩,⟨⟨Z513,Z3907,Z513,Z513⟩,Z1275,(R (R Z2194 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z706 7),Z3992,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u126 Z1525 126),Z2444,Z3351⟩,⟨⟨Z911,Z4089,Z911,Z911⟩,Z1752,Z2680,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z4107,Z931,Z931⟩,Z1768,Z2685⟩,⟨⟨(R u71 Z308 71),Z3784,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R u110 (R u70 Z1940 70) 110),Z2814⟩,⟨⟨Z527,Z3916,Z527,Z527⟩,Z1297,(R Z2218 u105 105),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3999,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1536 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3618,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z985,(R Z4135 u45 45),Z985,Z985⟩,Z1799,Z2701⟩,⟨⟨Z368,Z3824,Z368,Z368⟩,(R u71 Z1142 71),(R u71 Z1988 71),Z2838⟩,⟨⟨Z578,Z3934,Z578,Z578⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2272 u106 106),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R Z789 u96 96),Z4018,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1581 u91 91) u96 96),(R u121 Z2523 121),Z3422⟩⟩,⟨⟨⟨Z162,Z3661,Z162,Z162⟩,⟨Z1019,Z4154,Z1019,Z1019⟩,Z1835,(R Z2751 u125 125)⟩,⟨⟨Z421,Z3858,Z421,Z421⟩,(R u32 Z1178 32),Z2023,Z2858⟩,⟨⟨(R Z628 u69 69),Z3959,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),Z2389,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4040,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1650 1),(R Z2591 u122 122),Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3718,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1063 6),Z1880,(R u126 Z2788 126)⟩,⟨⟨(R u27 Z477 27),Z3886,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1229 27) 57),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z2903⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3977,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u32 Z1484 32),Z2421,Z3322⟩,⟨⟨Z892,Z4060,Z892,Z892⟩,Z1722,(R Z2641 u123 123),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z950 u91 91),Z4112,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1774,Z2689⟩,⟨⟨(R u71 Z312 71),Z3791,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u70 Z1947 70),Z2819⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z3922 u45 45),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1306,(R (R Z2222 u105 105) u123 123),Z3096⟩,⟨⟨(R u71 Z730 71),Z4003,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u27 Z1540 27) 32),(R u110 Z2472 110),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z993,(R Z4140 u50 50),Z993,Z993⟩,(R (R Z1820 u44 44) u52 52),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3828,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2843⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3941,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1416,(R u110 Z2311 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4024,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1589 32),(R u121 Z2531 121),Z3432⟩⟩,⟨⟨⟨Z188,Z3689,Z188,Z188⟩,⟨Z1032,Z4159,Z1032,Z1032⟩,Z1840,Z2757⟩,⟨⟨(R u42 Z431 42),Z3862,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1193,Z2034,Z2869⟩,⟨⟨(R u6 Z641 6),Z3963,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1465,Z2401,Z3295⟩,⟨⟨Z847,Z4044,Z847,Z847⟩,(R u65 Z1670 65),Z2606,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3724,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1071 6),Z1892,(R u126 Z2794 126)⟩,⟨⟨(R u27 Z484 27),Z3900,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u121 Z1249 121),Z2170,Z2909⟩,⟨⟨(R u7 Z691 7),Z3981,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1493 32),Z2427,Z3328⟩,⟨⟨Z898,(R Z4081 u45 45),Z898,Z898⟩,Z1742,(R Z2646 u123 123),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3599,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z4126,Z957,Z957⟩,Z1780,Z2693⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3806,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),Z1958,Z2824⟩,⟨⟨Z559,(R Z3926 u50 50),Z559,Z559⟩,(R Z1319 u122 122),Z2257,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u32 Z745 32),Z4007,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u27 Z1546 27),(R u57 Z2499 57),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z4144,Z998,Z998⟩,(R (R Z1825 u44 44) u52 52),Z2732⟩,⟨⟨Z391,Z3832,Z391,Z391⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2847⟩,⟨⟨Z612,Z3945,Z612,Z612⟩,(R (R Z1423 u91 91) u96 96),(R u126 (R u110 Z2363 110) 126),Z3245⟩,⟨⟨(R u1 Z806 1),Z4028,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2570,Z3439⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z4166,Z1039,Z1039⟩,Z1846,Z2780⟩,⟨⟨Z442,Z3868,Z442,Z442⟩,(R Z1213 u96 96),Z2061,(R Z2883 u64 64)⟩,⟨⟨(R Z656 u46 46),Z3967,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1476 u125 125),Z2410,(R u126 Z3304 126)⟩,⟨⟨Z873,Z4051,Z873,Z873⟩,(R u65 Z1682 65),(R (R Z2615 u52 52) u59 59),Z3505⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3757,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1077 6),(R Z1902 u69 69),Z2806⟩,⟨⟨Z496,Z3904,Z496,Z496⟩,(R u121 Z1261 121),Z2188,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z701 7),Z3987,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u126 Z1514 126),Z2432,Z3337⟩,⟨⟨Z905,Z4085,Z905,Z905⟩,Z1748,Z2677,Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R (R Z977 u28 28) u52 52),Z4131,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1789,Z2697⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3816,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),(R u7 Z1971 7),Z2834⟩,⟨⟨Z574,Z3930,Z574,Z574⟩,(R u27 Z1336 27),Z2268,(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨(R u32 Z755 32),Z4013,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u27 Z1552 27),(R u57 Z2506 57),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3653,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,(R Z4149 u50 50),Z1002,Z1002⟩,Z1829,Z2745⟩,⟨⟨(R u65 Z405 65),Z3839,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1170,Z2016,Z2854⟩,⟨⟨Z619,Z3951,Z619,Z619⟩,Z1449,(R u110 (R Z2377 u106 106) 110),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4034,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2580,Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3712,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),Z1850,(R u126 Z2784 126)⟩,⟨⟨(R Z469 u106 106),Z3882,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 (R u27 Z1220 27) 57),(R u57 (R u42 Z2074 42) 57),Z2890⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3971,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1480 u125 125),Z2416,Z3318⟩,⟨⟨Z882,(R Z4056 u50 50),Z882,Z882⟩,(R u42 Z1695 42),(R Z2620 u59 59),Z3512⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3761,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),(R u6 Z1921 6),Z2810⟩,⟨⟨(R Z521 u91 91),Z3908,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3995,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1526 126),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3352⟩,⟨⟨(R u27 Z913 27),Z4103,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1754,Z2681,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115874 ok2115874)
